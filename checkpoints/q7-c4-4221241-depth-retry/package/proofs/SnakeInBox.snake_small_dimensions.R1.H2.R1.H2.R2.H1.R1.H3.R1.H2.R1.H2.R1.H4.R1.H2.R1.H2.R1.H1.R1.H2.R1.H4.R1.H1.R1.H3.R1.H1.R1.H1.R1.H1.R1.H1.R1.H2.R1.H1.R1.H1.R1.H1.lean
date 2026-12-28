import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2754795 : Store4 := (node (node (node (node (node (lf 155655) (lf 136901614280857) (lf 69826572574823) (lf 139648178307096)) (node (lf 1946361877) (lf 126457663250566) (lf 1121530463204868280) (lf 1946361877)) (node (lf 86440483642843358226989070) (lf 119311441649815) (lf 3490073) (lf 86440483642843358226989070)) (node (lf 15906218125) (lf 140202833862863) (lf 3490135) (lf 15906218125))) (node (node (lf 11074183301) (lf 68723570810925) (lf 7584210993) (lf 131951999451166)) (node (lf 2080579607) (lf 15906611405) (lf 139104127525053) (lf 2080579607)) (node (lf 1351717) (lf 6376104027) (lf 3195179) (lf 1351717)) (node (lf 12819226767) (lf 123709823844560) (lf 3408231) (lf 12819226767))) (node (node (lf 9739988966106397196292) (lf 139100905971869) (lf 811059) (lf 2064508)) (node (lf 1261025489527685140) (lf 14966972559) (lf 8523849841) (lf 1261025489527685140)) (node (lf 6912532487) (lf 68725987057693) (lf 3408183) (lf 6912532487)) (node (lf 1080961229026328720) (lf 128108608413863) (lf 3375481) (lf 1080961229026328720))) (node (node (lf 82209907429036952849072140) (lf 104466222612656) (lf 9224480056518695862450) (lf 139653412798566)) (node (lf 981886983818403986) (lf 679955) (lf 3326211) (lf 981886983818403986)) (node (lf 1532079) (lf 69825498701915) (lf 3227975) (lf 1532079)) (node (lf 6936804533563976614036) (lf 991337) (lf 86871082516496) (lf 6936804533563976614036)))) (node (node (node (lf 1204359) (lf 4228358203) (lf 13503521126143398363182) (lf 117658213859356)) (node (lf 1946329093) (lf 1695949) (lf 8389615675) (lf 1946329093)) (node (lf 999903581552459926) (lf 9076770979996205891734) (lf 3440925) (lf 999903581552459926)) (node (lf 4228259887) (lf 122610245099679) (lf 3342685) (lf 4228259887))) (node (node (lf 2617434119) (lf 11658900734476825231388) (lf 132507192107185) (lf 1474612)) (node (lf 5838675991) (lf 5436465223) (lf 1139548160517701820) (lf 5838675991)) (node (lf 434213) (lf 104576584825608357357961242) (lf 3326251) (lf 434213)) (node (lf 1450033) (lf 7315677221) (lf 3178861) (lf 1450033))) (node (node (lf 24740957921293) (lf 4228243487) (lf 2056437) (lf 131955757547606)) (node (lf 119307280490633) (lf 62128917192721) (lf 8523751521) (lf 119307280490633)) (node (lf 3288653833) (lf 105181121531399715726917660) (lf 3522871) (lf 3288653833)) (node (lf 3557187603) (lf 9076870068535266394278) (lf 3506553) (lf 3557187603))) (node (node (lf 936845489248256136) (lf 12617973936) (lf 17114800375) (lf 138555109113976)) (node (lf 33537319477269) (lf 6241689621) (lf 3547567) (lf 33537319477269)) (node (lf 4094042157) (lf 69825498701903) (lf 3244363) (lf 4094042157)) (node (lf 9002857884217955877012) (lf 1941613) (lf 136349106503696) (lf 9002857884217955877012)))) (node (node (node (lf 2483101701) (lf 94905178124558541550665754) (lf 132507192058031) (lf 136349911810076)) (node (lf 99516071190675) (lf 1679437) (lf 17114833147) (lf 99516071190675)) (node (lf 18144022437905) (lf 123709622509721) (lf 3440927) (lf 18144022437905)) (node (lf 7449600047) (lf 140202699579551) (lf 3490145) (lf 7449600047))) (node (node (lf 13355786375) (lf 139100906021045) (lf 1085498367919587504) (lf 136351522422836)) (node (lf 5838725143) (lf 5302181903) (lf 69826438225983) (lf 5838725143)) (node (lf 12081004709) (lf 9224371956933029675162) (lf 3244337) (lf 12081004709)) (node (lf 7583703085) (lf 1603340847951921188) (lf 3285391) (lf 7583703085))) (node (node (lf 918828892453707908) (lf 12819325087) (lf 2056439) (lf 126458870415456)) (node (lf 972878684850651272) (lf 132505178595473) (lf 8121098337) (lf 972878684850651272)) (node (lf 1333122667527847972) (lf 139103322218701) (lf 3326269) (lf 1333122667527847972)) (node (lf 12148170899) (lf 7584161895) (lf 3391869) (lf 12148170899))) (node (node (lf 12013756563) (lf 1630279) (lf 17114783959) (lf 12013756563)) (node (lf 51129237020685) (lf 186923151294484) (lf 3244301) (lf 51129237020685)) (node (lf 7315365933) (lf 52232641437727) (lf 3244369) (lf 7315365933)) (node (lf 4228177943) (lf 8389500973) (lf 98966247473176) (lf 4228177943)))) (node (node (node (lf 4630814725) (lf 1548349) (lf 140203773452463) (lf 1294366)) (node (lf 1237015) (lf 7315628109) (lf 17114816699) (lf 1237015)) (node (lf 53328528777233) (lf 123159866687640) (lf 3408169) (lf 53328528777233)) (node (lf 16040468655) (lf 12986944728738600452128) (lf 3424613) (lf 16040468655))) (node (node (lf 1122313) (lf 12684992669) (lf 1007715) (lf 1835104)) (node (lf 118207768879239) (lf 16040730831) (lf 1148555360443547838) (lf 118207768879239)) (node (lf 385063) (lf 6241869853) (lf 3473717) (lf 385063)) (node (lf 16174686383) (lf 13208364209916567371846) (lf 3359091) (lf 16174686383))) (node (node (lf 25840603750407) (lf 17114325151) (lf 2056403) (lf 139653010145376)) (node (lf 10404368998033204142098) (lf 132506252353681) (lf 3195139) (lf 10404368998033204142098)) (node (lf 483375) (lf 1008927827197264028) (lf 3326271) (lf 483375)) (node (lf 1387141674136125460) (lf 7584161895) (lf 3383707) (lf 1387141674136125460))) (node (node (lf 1677893651) (lf 1468229558850871302) (lf 1121531563521933528) (lf 1677893651)) (node (lf 846763051944411276) (lf 1540282755446358038) (lf 3375385) (lf 846763051944411276)) (node (lf 12684992677) (lf 140202833862875) (lf 3490133) (lf 12684992677)) (node (lf 170428463366166) (lf 132507057627309) (lf 126454038577176) (lf 170428463366166))))) (node (node (node (node (lf 141838207991812) (lf 16711622809) (lf 62129856897071) (lf 86871887822876)) (node (lf 29138736029701) (lf 647245) (lf 2056315) (lf 29138736029701)) (node (lf 86441664369572614550798358) (lf 9076798002144061571270) (lf 3522841) (lf 86441664369572614550798358)) (node (lf 8707709976289488437388) (lf 123710025097375) (lf 3539287) (lf 8707709976289488437388))) (node (node (lf 1543577607) (lf 68723570810909) (lf 7584194609) (lf 136350046027806)) (node (lf 47830836387863) (lf 14832738445) (lf 1139548161054703836) (lf 47830836387863)) (node (lf 3557138469) (lf 8255152219) (lf 3244331) (lf 3557138469)) (node (lf 16040583343) (lf 843875) (lf 3424615) (lf 16040583343))) (node (node (lf 84122371432583) (lf 1564735) (lf 679987) (lf 2080894)) (node (lf 1261021641035644936) (lf 16040714383) (lf 8523849825) (lf 1261021641035644936)) (node (lf 11678310534) (lf 8389369933) (lf 3424567) (lf 11678310534)) (node (lf 1466419) (lf 127008828350631) (lf 3408249) (lf 1466419))) (node (node (lf 114910844559497) (lf 12752224440) (lf 16980582645) (lf 136355548954736)) (node (lf 981886983952621714) (lf 5839151123) (lf 3350935) (lf 981886983952621714)) (node (lf 12483674284) (lf 53332690001999) (lf 3342663) (lf 12483674284)) (node (lf 9002857885867424759972) (lf 8121098345) (lf 1179664) (lf 9002857885867424759972)))) (node (node (node (lf 9798992004) (lf 4094124083) (lf 13503584177088541343790) (lf 123155772080156)) (node (lf 3557007381) (lf 1794253) (lf 8523833435) (lf 3557007381)) (node (lf 999903581552427150) (lf 9076798002144061472918) (lf 3490077) (lf 999903581552427150)) (node (lf 7449485359) (lf 140202699612319) (lf 3211615) (lf 7449485359))) (node (node (lf 4764917767) (lf 12685107381) (lf 132507192074417) (lf 123157382692916)) (node (lf 5838659603) (lf 6376005711) (lf 1139544861982818492) (lf 5838659603)) (node (lf 303109) (lf 14967087323) (lf 3522863) (lf 303109)) (node (lf 3288719377) (lf 6644342821) (lf 3195245) (lf 3288719377))) (node (node (lf 42333143965709) (lf 8523341871) (lf 2007267) (lf 136353804124246)) (node (lf 828746454143238280) (lf 12396716473473078771788) (lf 8389599345) (lf 828746454143238280)) (node (lf 7046750217) (lf 139103322218715) (lf 3359035) (lf 7046750217)) (node (lf 483379) (lf 9076843046387410583718) (lf 3539321) (lf 483379))) (node (node (lf 1543675923) (lf 630853) (lf 16712130791) (lf 139654620758136)) (node (lf 51129505521685) (lf 186923151409220) (lf 3383707) (lf 51129505521685)) (node (lf 7315267629) (lf 69825364451415) (lf 3260747) (lf 7315267629)) (node (lf 9002857885867424645268) (lf 8389533805) (lf 139647641436176) (lf 9002857885867424645268)))) (node (node (node (lf 4630585349) (lf 12819341499) (lf 140203907735759) (lf 138548935098396)) (node (lf 99516339658901) (lf 7315529805) (lf 16980599003) (lf 99516339658901)) (node (lf 53328528793625) (lf 136903762043033) (lf 3522847) (lf 53328528793625)) (node (lf 91277957943850287122137102) (lf 140202699514015) (lf 3514795) (lf 91277957943850287122137102))) (node (node (lf 11208417415) (lf 12685058221) (lf 1085498367919390896) (lf 138550545711156)) (node (lf 5838659591) (lf 6375989263) (lf 14093884496544365527102) (lf 5838659591)) (node (lf 11544076420) (lf 1810525) (lf 3375413) (lf 11544076420)) (node (lf 7583703057) (lf 1603338648525766692) (lf 3342703) (lf 7583703057))) (node (node (lf 1171471) (lf 17114325179) (lf 2023635) (lf 131956428636256)) (node (lf 1269787) (lf 132506252353741) (lf 1729451534465237088) (lf 1269787)) (node (lf 1333122666856742920) (lf 123709890863261) (lf 3211583) (lf 1333122666856742920)) (node (lf 102266662445202) (lf 8121032807) (lf 3416479) (lf 102266662445202))) (node (node (lf 14161240211) (lf 56630687948871) (lf 16577781975) (lf 14161240211)) (node (lf 85837127663781805736280084) (lf 1761367) (lf 3522833) (lf 85837127663781805736280084)) (node (lf 11879686309) (lf 69825364418591) (lf 3375445) (lf 11879686309)) (node (lf 170428463464486) (lf 13429788193594314162220) (lf 1245208) (lf 170428463464486)))) (node (node (node (lf 10000343173) (lf 33539064504349) (lf 1080995317645164718) (lf 117658348077086)) (node (lf 17044108140563) (lf 14832771277) (lf 2072701) (lf 17044108140563)) (node (lf 53328528744465) (lf 136354006220952) (lf 3457321) (lf 53328528744465)) (node (lf 12819226791) (lf 123709958095064) (lf 3457381) (lf 12819226791))) (node (node (lf 1677795335) (lf 16980091053) (lf 1007699) (lf 1884262)) (node (lf 963857191810515078) (lf 14966972615) (lf 1148555359906676926) (lf 963857191810515078)) (node (lf 319495) (lf 6510321741) (lf 3506485) (lf 319495)) (node (lf 11879686289) (lf 13208364209916567371814) (lf 3391859) (lf 11879686289))) (node (node (lf 87420906365063) (lf 1144019321196232862) (lf 2056371) (lf 131956831289446)) (node (lf 10404369013426501148690) (lf 1728595) (lf 3227907) (lf 10404369013426501148690)) (node (lf 163831125229612) (lf 1135028616763637916) (lf 3350935) (lf 163831125229612)) (node (lf 1387137825643986964) (lf 8121032807) (lf 3441023) (lf 1387137825643986964))) (node (node (lf 1946329107) (lf 127008023109831) (lf 1121531563521933496) (lf 1946329107)) (node (lf 990895282651873428) (lf 1540278906820018198) (lf 3408153) (lf 990895282651873428)) (node (lf 11611185293) (lf 123710025162959) (lf 3539285) (lf 11611185293)) (node (lf 1396149972701069334) (lf 131957301805228) (lf 131951596797976) (lf 1396149972701069334))))) (node (node (node (node (lf 1106053) (lf 136351858458776) (lf 69826438291535) (lf 98966515908636)) (node (lf 1677893637) (lf 745551) (lf 8523849851) (lf 1677893637)) (node (lf 86441664369572614550765582) (lf 8191327264458147414166) (lf 3162395) (lf 86441664369572614550765582)) (node (lf 1433647) (lf 140202833862815) (lf 3359067) (lf 1433647))) (node (node (lf 2617319431) (lf 68723570745373) (lf 111225344864161882050265136) (lf 138549069316126)) (node (lf 1677910023) (lf 15906480269) (lf 1139548161054703804) (lf 1677910023)) (node (lf 368677) (lf 6376087635) (lf 3260715) (lf 368677)) (node (lf 16040452239) (lf 1884387) (lf 3457383) (lf 16040452239))) (node (node (lf 84122371432581) (lf 4228341791) (lf 1666398938913718322) (lf 123159664394326)) (node (lf 1261025489527685128) (lf 8781650092566125265038) (lf 8523817073) (lf 1261025489527685128)) (node (lf 3288653861) (lf 6241755165) (lf 3473719) (lf 3288653861)) (node (lf 434227) (lf 131407143297191) (lf 3449251) (lf 434227))) (node (node (lf 792713258540826760) (lf 12752224432) (lf 16712114357) (lf 138554572243056)) (node (lf 1286173) (lf 14698602707) (lf 3416479) (lf 1286173)) (node (lf 1417261) (lf 69825498701911) (lf 3162443) (lf 1417261)) (node (lf 9002857885867424759956) (lf 136905372803303) (lf 117657408552976) (lf 9002857885867424759956)))) (node (node (node (lf 1089541) (lf 8254890043) (lf 140203907735783) (lf 126454307012636)) (node (lf 3556941829) (lf 1794255) (lf 8523833403) (lf 3556941829)) (node (lf 18144022470681) (lf 9076798001593970114710) (lf 3522845) (lf 18144022470681)) (node (lf 4228243495) (lf 140202699579599) (lf 3318163) (lf 4228243495))) (node (node (lf 4765048839) (lf 12685107357) (lf 132507057660081) (lf 126455917625396)) (node (lf 2080563207) (lf 6375989319) (lf 2089087) (lf 2080563207)) (node (lf 3557072901) (lf 14967070875) (lf 3178801) (lf 3557072901)) (node (lf 7583703087) (lf 7315431461) (lf 3342701) (lf 7583703087))) (node (node (lf 9887797121270329483268) (lf 8523341855) (lf 2007251) (lf 138552827412566)) (node (lf 972878684850667668) (lf 132506252353743) (lf 8389599329) (lf 972878684850667668)) (node (lf 3288637449) (lf 123709890977949) (lf 3244349) (lf 3288637449)) (node (lf 417811) (lf 9076870067985174806694) (lf 3187075) (lf 417811))) (node (node (lf 3422724115) (lf 5167947781) (lf 16712130775) (lf 139654889193596)) (node (lf 51131384602653) (lf 186923151409172) (lf 3178761) (lf 51131384602653)) (node (lf 4094009381) (lf 52232909938719) (lf 3293515) (lf 4094009381)) (node (lf 4228276247) (lf 7584194605) (lf 85772107743256) (lf 4228276247)))) (node (node (node (lf 2483200005) (lf 12550824091) (lf 140203907735727) (lf 139648446742556)) (node (lf 99516071190661) (lf 6241755205) (lf 16980598971) (lf 99516071190661)) (node (lf 18143888220177) (lf 136904298930329) (lf 3244321) (lf 18143888220177)) (node (lf 11879702695) (lf 9371954918371161194702) (lf 3375461) (lf 11879702695))) (node (node (lf 13355901063) (lf 12685058205) (lf 1085498367650955440) (lf 139650057355316)) (node (lf 118207768879251) (lf 14027448519) (lf 1148555360443678942) (lf 118207768879251)) (node (lf 12080947332) (lf 6510321755) (lf 3391797) (lf 12080947332)) (node (lf 11216124826914795126800) (lf 1603340847951675428) (lf 3457393) (lf 11216124826914795126800))) (node (node (lf 25840603766799) (lf 12819226783) (lf 2023603) (lf 136354475212896)) (node (lf 32437673631771) (lf 123709085556881) (lf 3162371) (lf 32437673631771)) (node (lf 1333122667527847944) (lf 139103322218653) (lf 3244351) (lf 1333122667527847944)) (node (lf 1482805) (lf 860263) (lf 3441021) (lf 1482805))) (node (node (lf 1220629) (lf 56630687883271) (lf 2039929) (lf 1220629)) (node (lf 85837127663781805736280076) (lf 52232641372183) (lf 3178773) (lf 85837127663781805736280076)) (node (lf 12685025453) (lf 105785658228184424664121374) (lf 3391829) (lf 12685025453)) (node (lf 170428463464470) (lf 139104396091597) (lf 117657945423896) (lf 170428463464470)))) (node (node (node (lf 11074084997) (lf 68723570860085) (lf 1974385) (lf 123155906297886)) (node (lf 1677910035) (lf 15906513101) (lf 68726792364093) (lf 1677910035)) (node (lf 10625756950164884652056) (lf 136354476007576) (lf 3522857) (lf 10625756950164884652056)) (node (lf 11745419407) (lf 123709958095056) (lf 3539301) (lf 11745419407))) (node (node (lf 1677795333) (lf 16980091037) (lf 1007667) (lf 1966192)) (node (lf 1253401) (lf 16040714439) (lf 1148553160883421374) (lf 1253401)) (node (lf 843815) (lf 8389402717) (lf 3522869) (lf 843815)) (node (lf 16174686381) (lf 13208337187768711561254) (lf 3539315) (lf 16174686381))) (node (node (lf 96217938927759) (lf 12819341497) (lf 1859795) (lf 136354877866086)) (node (lf 120407194837147) (lf 712787) (lf 3252619) (lf 120407194837147)) (node (lf 1433773) (lf 1826911) (lf 3547567) (lf 1433773)) (node (lf 11363464594523139899412) (lf 8121098345) (lf 3342721) (lf 11363464594523139899412))) (node (node (lf 3556941843) (lf 127008023044231) (lf 1121531563521802424) (lf 3556941843)) (node (lf 990895282651824268) (lf 119311441748167) (lf 3424537) (lf 990895282651824268)) (node (lf 15906218149) (lf 140202833862871) (lf 3359063) (lf 15906218149)) (node (lf 12416622745) (lf 138554371571884) (lf 136349643374616) (lf 12416622745))))) (node (node (node (node (lf 1204357) (lf 1531963) (lf 69826438291503) (lf 1277980)) (node (lf 3556974613) (lf 181425459019852) (lf 8389615707) (lf 3556974613)) (node (lf 855771350710796430) (lf 9076798002144061571222) (lf 3244315) (lf 855771350710796430)) (node (lf 3288719399) (lf 140202699612375) (lf 3277149) (lf 3288719399))) (node (node (lf 4764803079) (lf 11658900734477227884572) (lf 132507192107241) (lf 139648580960286)) (node (lf 47830433718279) (lf 1695823) (lf 1139548161054572732) (lf 47830433718279)) (node (lf 3557072901) (lf 8255168603) (lf 3309867) (lf 3557072901)) (node (lf 8781505959783715618958) (lf 7315677253) (lf 3539303) (lf 8781505959783715618958))) (node (node (lf 79174032212100) (lf 8523341883) (lf 2023669) (lf 126458199326806)) (node (lf 1261025489527668744) (lf 1712209) (lf 8523817057) (lf 1261025489527668744)) (node (lf 2617548809) (lf 8389369885) (lf 3506487) (lf 2617548809)) (node (lf 3959857203) (lf 9076870068535266394310) (lf 3473785) (lf 3959857203))) (node (node (lf 936845489248256140) (lf 12752191664) (lf 16980549813) (lf 139654083887216)) (node (lf 33537051025429) (lf 6241804357) (lf 3514795) (lf 33537051025429)) (node (lf 3288703013) (lf 53332690001951) (lf 3195211) (lf 3288703013)) (node (lf 9002839869819446395028) (lf 16108036326) (lf 131951059927056) (lf 9002839869819446395028)))) (node (node (node (lf 1409359877) (lf 8254906427) (lf 132507192058063) (lf 131951865233436)) (node (lf 83417800140907063963435012) (lf 14631420108) (lf 8255135803) (lf 83417800140907063963435012)) (node (lf 18144022470673) (lf 136904298930391) (lf 3408159) (lf 18144022470673)) (node (lf 4228243471) (lf 122609976598687) (lf 3440993) (lf 4228243471))) (node (node (lf 10134560903) (lf 16980091067) (lf 1085498367919587536) (lf 131953475846196)) (node (lf 47830836371463) (lf 7449731143) (lf 8523735103) (lf 47830836371463)) (node (lf 99517413499013) (lf 14698569883) (lf 3211569) (lf 99517413499013)) (node (lf 3288702993) (lf 1603340847951921220) (lf 3244399) (lf 3288702993))) (node (node (lf 95118293082253) (lf 11732696719070832476190) (lf 2007219) (lf 139652339056726)) (node (lf 972878684850667656) (lf 123709085573265) (lf 8389533793) (lf 972878684850667656)) (node (lf 7046733833) (lf 139103053766813) (lf 3277117) (lf 7046733833)) (node (lf 12550840499) (lf 1908841) (lf 3219847) (lf 12550840499))) (node (node (lf 1812127763) (lf 565253) (lf 17114783975) (lf 1812127763)) (node (lf 33537050976269) (lf 186922480205844) (lf 3211529) (lf 33537050976269)) (node (lf 4094009357) (lf 69825364418639) (lf 3342667) (lf 4094009357)) (node (lf 3422871575) (lf 8389501005) (lf 86871619387416) (lf 3422871575)))) (node (node (node (lf 4630683653) (lf 9224227824150620029082) (lf 140203773452495) (lf 98966650126366)) (node (lf 810733704834072708) (lf 7315497029) (lf 17114816731) (lf 810733704834072708)) (node (lf 53328528777241) (lf 136354476007638) (lf 3375401) (lf 53328528777241)) (node (lf 12819243183) (lf 1843297) (lf 3391845) (lf 12819243183))) (node (node (lf 13356032135) (lf 16980091061) (lf 1085497268139327664) (lf 1753174)) (node (lf 118208171548823) (lf 14966989007) (lf 1148555360443678910) (lf 118208171548823)) (node (lf 1368103) (lf 8389369947) (lf 3424565) (lf 1368103)) (node (lf 11879702673) (lf 1892455) (lf 3482023) (lf 11879702673))) (node (node (lf 43432789811215) (lf 17114325167) (lf 2056419) (lf 138553498501216)) (node (lf 50029859676187) (lf 132505178579089) (lf 3187075) (lf 50029859676187)) (node (lf 1333122667527831560) (lf 139103053652125) (lf 3277119) (lf 1333122667527831560)) (node (lf 1387141674136125476) (lf 66528037642343) (lf 3359103) (lf 1387141674136125476))) (node (node (lf 29138736029715) (lf 1468220762757849094) (lf 25233924200) (lf 29138736029715)) (node (lf 85837127663781805736230924) (lf 1540282755446358086) (lf 3227925) (lf 85837127663781805736230924)) (node (lf 15906250925) (lf 123710025195735) (lf 3473749) (lf 15906250925)) (node (lf 170427658059798) (lf 139104396091565) (lf 123155503644696) (lf 170427658059798)))) (node (node (node (lf 11074117765) (lf 68723570860061) (lf 62129856946225) (lf 126454441230366)) (node (lf 47830433718291) (lf 14027432077) (lf 14020088513050138345532) (lf 47830433718291)) (node (lf 10625756950164884619280) (lf 1794139) (lf 3162411) (lf 10625756950164884619280)) (node (lf 16040452263) (lf 123709958062288) (lf 3359079) (lf 16040452263))) (node (node (lf 1677860873) (lf 139100905971885) (lf 811091) (lf 2031736)) (node (lf 10330320810210796666888) (lf 16040845519) (lf 8523849849) (lf 10330320810210796666888)) (node (lf 6912532487) (lf 6510321693) (lf 3359031) (lf 6912532487)) (node (lf 16174686353) (lf 131407277777095) (lf 3252619) (lf 16174686353))) (node (node (lf 113810124972175) (lf 104466222612656) (lf 1728691) (lf 138553901154406)) (node (lf 981871590655615122) (lf 745555) (lf 3293443) (lf 981871590655615122)) (node (lf 1532077) (lf 53332690034775) (lf 3211591) (lf 1532077)) (node (lf 1387141674136010772) (lf 925801) (lf 83572547584016) (lf 1387141674136010772))) (node (node (lf 29139004497941) (lf 117661570228358) (lf 1121531562716496056) (lf 29139004497941)) (node (lf 52231030448159) (lf 122610110881991) (lf 3473689) (lf 52231030448159)) (node (lf 15906349229) (lf 123710025162911) (lf 3408215) (lf 15906349229)) (node (lf 16711622837) (lf 1957999) (lf 138548666662936) (lf 16711622837))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ce139836305ed 0x7860f0844f03d5 0x58a337c2dd05f1 0x165a129c25304ae) (w 0x112425446718ba6 0x21c0ec44a98956 0x7f40f244ab838a 0xe341814673846a)) (q (w 0x17642be467588e2 0x19e62ec853e8cef 0x3040fa867b89f2 0x174233ec087038a) (w 0x4e40f945d18ba6 0x1374291815b0496 0x12d233fc00309b6 0xbe2340c45308b2))) (q (q (w 0x7140fa46838886 0x1a1e16e82ec8d0b 0xc2a2ebc5d90bad 0x762182c30508a6) (w 0x119c334430b80fe 0x9540b1445388ca 0x120c259425184a2 0xee61d183b884ab)) (q (w 0x18fc344c3150c71 0x129a346c5f30d17 0x17642b9468f8922 0x171428446918afa) (w 0x11a432146938a6e 0x111c23f469588fa 0x964083447f8902 0x1a5e11b868e8903)))) (q (q (q (w 0x8dc34cc4670d1d 0x13ac2dc84448d37 0x14de2e285368b73 0x1a7631c83110c6d) (w 0x164234fc5d30ae9 0x56406d45918b26 0x1a86231847c81b7 0x1292351c37f060d)) (q (w 0x14fc0f946a58922 0x1aa60e281da8d4f 0x1aae234846d0c9d 0x1ab623284630c65) (w 0x113e227845b0949 0x15b2285c4e70a15 0x56c14385270b1a 0x1ac6236847c8d5f))) (q (q (w 0x18a2359c63f0c6e 0x1ade31f86b588ca 0x1ae62338237094d 0x14a60ad84e30a51) (w 0x170a35dc44d0611 0xeca35ec5350ba6 0x119c25346bf8882 0x5cc0b146c18482)) (q (w 0x1b162e985348d87 0x1b1e1ab83f50951 0x1b262bc85930a75 0x1b2e31f83130c6d) (w 0xbbc2cd85b70aed 0x164c2bc46cd8766 0x1b3e1f484a88af3 0x167a368c69f0b85))))) (q (q (q (q (w 0x149c0ad46d38bb2 0x1b56234847c8a4f 0x1502360c3550d81 0x71429a81f509ca) (w 0x8f413446d78d52 0x14de29b85d48db3 0x75a2eac5c50ba9 0x65412f46db838a)) (q (w 0xcb41ca46dd8336 0xcb608581070576 0x150a1cac4910969 0x16fc26d45438b8a) (w 0x1b8600185230dbf 0x8c6118823f02c5 0xa1c00186df0ad1 0x1b8e1b282f68dbf))) (q (q (w 0x1b9606e834f0661 0xeca373c1c503e5 0x138c27046e98252 0xbac21f83ae89c3) (w 0x138e27285750b2e 0x151c272c5930b01 0x165e09481508aeb 0x1bae19f808b05d9)) (q (w 0x11ea376c31908f1 0x50a377c46503fe 0x1bce25e86f18336 0x66c37ac0370285) (w 0x1be626786488def 0xc6237dc19504c9 0x12dc224847905fe 0xf041cb846b0dee)))) (q (q (q (w 0xdc23586f3078a 0x5dc21746f3878a 0xbfc25a442f886a 0xbfc22484788def) (w 0x58a37ec4bd096e 0x15d40fb46ff8932 0x140e27485028e03 0x9a4133823904a1)) (q (w 0x181604086048e07 0x136e26e84db0005 0x190a26ec4eb0d4d 0x110c17646a78de6) (w 0x66c37d46f383b6 0x1a9e26186a68df7 0x10c421a829d07f9 0x1c161f5863c87fb))) (q (q (w 0x16ca383c03f0189 0x13a428e47098a52 0x152627485488a3b 0x14f2385c0870d51) (w 0x1b740a144e989d2 0x1b76370815a8a7b 0x7ca291c52302b5 0x15a414346e18882)) (q (w 0x1c3611581628ad3 0x11e22dac5b70b69 0x190423184910dee 0xf141e0846b0c86) (w 0x14d42e984fa8def 0x1c3e04086068a6b 0x76a0bcc17903c9 0x93433e4711810e)))))) (q (q (q (q (q (w 0x21c302467d8142 0x1c603881d28c0b 0x1bda0e9c1c303d1 0x1c5635387138992) (w 0x11ea38bc0a103f1 0x188238cc46308d6 0x1c7633e871b8216 0x18bc38e81130e35)) (q (w 0x128437d471b83fe 0x5840ff80710662 0x118424980370286 0x10c41fa828f0926) (w 0x11ac17f83010e36 0x674231827b078a 0xdc0a181950336 0x1a9c37b87150e32))) (q (q (w 0xbfe1e083c30be6 0x11e2180c67b0189 0x118c1e0846b05fe 0xbfc17e847885ff) (w 0xbf61e0846b08c6 0xa17fc69f09f5 0xff2198c4d709aa 0xdc0a1815d032a)) (q (w 0xf0e33283c50782 0xf0a218c24d0e2d 0xbf635382fd0e26 0x45c30982350a79) (w 0x128611a86128787 0x30403a808103ca 0x7dc0e181ff0786 0x13ac27384f90a8e)))) (q (q (q (w 0x2a417d857d0b02 0xb7401b813704e2 0xf0e17e864d0be6 0x1c2c17d86770a65) (w 0x146a26ac2dd0152 0x139e27f84d78b6e 0x1934094827109a9 0x17cc1e1863305fa)) (q (w 0x135638082fa8787 0xf0c35680a9038a 0x4dc138864d05ba 0x3021e1c2fd0be6) (w 0xbb228dc2ed05fe 0x1a9c1e142ff85fe 0x13f62e284fc8787 0x192229ec491096d))) (q (q (w 0x118c376457d8992 0xe5c23582fd0786 0x14fc0fb42fd8782 0x14121e1c0a109d6) (w 0x80c23d44eb8b9a 0x141617e83c108d6 0x176428b453f8d5a 0x37606e80fa8b03)) (q (w 0x264058832d0c49 0x6740cd84b709aa 0xdc13881370286 0xf14235864d038a) (w 0xb7429f8449072e 0x3ee28284630c9a 0xc4c0cec20308fd 0x3ee17e83c101f6))))) (q (q (q (q (w 0x199a196c2330e19 0x9fa282c4c3099e 0xaee37e84bd0576 0x9fc15a84350a09) (w 0x66c15d819d0626 0xbf437a8195006e 0x3ec23583c1078a 0x9fe18a819c81f7)) (q (w 0x11ac01b86f10575 0xde32183c50782 0xec215dc51d02a1 0xcb217ec1db0882) (w 0xf061338263036e 0x94a1e2c3470d0d 0x141613182690376 0xc3c358453f846a))) (q (q (w 0x116c0b981e28cf7 0xbb2353c177094a 0x35c35746ad868e 0xf9423d40d581aa) (w 0x5d40e040d788d6 0x1ac613382630332 0x1662376c4650cf5 0xdec18145998baa)) (q (w 0x9a40b981e08bab 0x1bd601f85e28de3 0x8b6116823902c5 0x78a37bc3850971) (w 0x1bf60af81cf0266 0x1514259843d03f5 0x16942e285b70bb6 0x6e413341fb8b46)))) (q (q (q (w 0x7ee0fd83ba8b47 0x49424f85990761 0x6f4128459987e2 0x16922e2c26304d2) (w 0xdfc1cf45a58b6e 0x166611285988bb7 0x1c36166837b073d 0x1c4e1bb834d0735)) (q (w 0x166a2c0c5810b3d 0x6c066459b8b6e 0xf9423f459f819e 0x6560ca82668b6f) (w 0x1c56119832d04a2 0x98c13481bb04a1 0x6dc02e81a68e33 0x8cc196871504a2))) (q (q (w 0x5dc134405d8e32 0x129c15081a787f6 0x740f04715894a 0x1b44176401b8036) (w 0x1c6e1ed863a8da3 0x7aa361c1970d85 0x1c76119826902e6 0x7940f581cf0d85)) (q (w 0x1a4433741eb84d2 0xa741d046878d0e 0x138627080028d23 0x3cc07b804901a9) (w 0x68c2194049821e 0x12238fc1b904ce 0x15c02a80d5044a 0x142428881050206))))))) (q (q (q (q (q (q (w 0xe8c1dd4055821e 0x3560bc81e680af 0x1e00380050175 0x17ea05dc3a30779) (w 0x12da081c5df0366 0x6cc2f141798dfe 0x94413345098c7a 0x1c860cc86fe8bbf)) (q (w 0x1c8e11d822f02c5 0x144a392c08b0d59 0xefc25a45138aba 0x12e420a86fe8e4f) (w 0xf8c31e4729897a 0x8cc0de826887c7 0x8dc0f582628e57 0x12ec22884bc8e5b))) (q (q (w 0x7c0bd81328977 0x1c610a8070803f 0x1a9a0bdc0930ce5 0x137c0014215847e) (w 0xe26c8002897b 0x56a26cc51f02b5 0x14940ad44df8a42 0x64e295819282b7)) (q (w 0xa1a108c54b0421 0x159c143451f8aca 0x14962b582868a43 0xa1a295c56d050d) (w 0x161419442878ade 0x152e2dd84448653 0x842222c5bd0889 0x176419442118bb2)))) (q (q (q (w 0x152e2e9854a8653 0x1432280c5930a01 0x1574279450d8aba 0x64e2ae819289e7) (w 0x147a26cc5cd09b1 0x173c2d5451f8b9a 0xe2e780028abb 0x148226fc5cf09bd)) (q (w 0x16fc27b45218b9e 0x15862df856089ef 0x14920adc5b102b5 0x163425e45258b62) (w 0x14ae2c6852a897b 0x15422acc55b0ab1 0x119c10a45518ab6 0xbf609482fc842b))) (q (q (w 0x75a2adc1290769 0x4ca2b2c1290d7e 0x3560f380d5003a 0x159636286710ac9) (w 0x129a2b3c54903e9 0x7620bfc3fb02fe 0xa5c357456b8d7a 0x15b61d883b302d6)) (q (w 0x1c820bfc17f0945 0x98c25c84bb02ea 0x11c41c8825904ce 0x161612b82668adf) (w 0x16360cb81a100c9 0x73c2c9c02103c5 0x65c0b185ab8dfa 0x1cb41348263042a))))) (q (q (q (q (w 0x7e00f80fc8b63 0xb7c36f45bb83c2 0x5f41fd45bd85c2 0x129425381e30542) (w 0x12e22dfc45108aa 0x119c2d845cd8922 0x5f409945b1846e 0x116c0f181e50042)) (q (w 0x792010c4a9094e 0x58a2d5c1cf0b56 0x136a0dbc1bb036e 0x1bc06c41bb813a) (w 0x36609e805680df 0x124c1c482e50dc9 0x1e405284e08713 0x173e06380c5010a))) (q (q (w 0x174e04e80790181 0x173c01e803b09c1 0x7340fa45cf8ba6 0x17322ecc09d0ba7) (w 0x26c060467388e2 0x964311409b80f2 0xa3a353c11304ca 0x14f433982bf070e)) (q (w 0x38c07c46bf88e2 0x7a430881d1069e 0x38e23380750102 0x19e4176844303e9) (w 0x30427d84f90d3e 0x188c07180f98142 0x1a9c35f824304b2 0x57c0be818102ee)))) (q (q (q (w 0x129c150833307f6 0x132433584910d4a 0x119c20e84d10c96 0x1a9e1d385b881c7) (w 0x1afe03a812103d1 0x1b961c882590ce5 0x3120b9c1730265 0xa8425346fd8142)) (q (w 0x38e11b80e28e43 0x992397c13b03ed 0x2940dd473184b2 0x1cce05081f48377) (w 0x824127815b0aad 0x1cd612182648aaf 0x38c26884cf0cd1 0x19a61fb86a481c7))) (q (q (w 0x94a39bc2530ce5 0x1574297473987ee 0x5ac14981b507e6 0x147c2d483f28527) (w 0x6d426c852c8a3f 0x14be00b83b48a5b 0xfca2aec24703e5 0x72c2ae473b82d6)) (q (w 0x3140a481f68abb 0x74a39ec5030a92 0xec42a581d38242 0x11041de473f8ce2) (w 0x6240c381f88e83 0xfbc13584e28e87 0x138e01583bc87df 0x62e0c5818700ad)))))) (q (q (q (q (q (w 0x11dc1d8859b0b8d 0x9ac2de47458746 0x12823a3c2ed05e2 0xa427144a1846e) (w 0x1d2628185ca89c7 0x53422082930761 0x1524062873d0e86 0xe44312414d8a06)) (q (w 0x8dc39f42938c86 0x110c220843d08ce 0x96439c86208e7b 0x1ce623386730d4a) (w 0x186239fc20f049d 0x14ba3a5c6430722 0xfc0a6452f8256 0xa5414c83b4829b))) (q (q (w 0x7a422d84a68e9b 0x1d4623382370e9f 0x14a639d85290b59 0xa1a14cc299075d) (w 0x1d3a3a9c3350676 0x103425d474f88ce 0x19b432f82930eab 0xffc06c47578cca)) (q (w 0xa4c12c87570976 0x4ca149c66d0c4a 0x540a9475787ee 0x4ac01e81568eb3) (w 0x1d7626386428eb7 0x1d7e26b85c708ed 0x190200fc01f0ea1 0x4841da476188ce)))) (q (q (q (w 0x190434786428ec7 0x1ce611b87388ecb 0x1a5e32186970c81 0x1d9e28085c908ed) (w 0x133426387610d2d 0x1d8610481f48d2f 0x1da62f581bf0ccd 0x7d23b5c0a103ed)) (q (w 0x17341f482430e7a 0x1cf611b84710d4a 0x74e0a881d30ed5 0x1a941c682a1051d) (w 0x16942e3476d8656 0x8fc334476f88ee 0xa84352423f88ce 0x119c3b687388ee3))) (q (q (w 0x1b4c1498643046e 0x1cf2149c4770b82 0x190432184670eda 0x30403a80810942) (w 0x152428182930142 0x131c23b85cb0b86 0x1ce634b80e3099a 0x1a5c07184cd0525)) (q (w 0xb12149c7390226 0x17c168840f04f6 0x131c149405f871e 0x1ca40de82648527) (w 0xf8414942c584b2 0x182412086988527 0xb4619e833f0c9a 0x10341c7c0d90c8d))))) (q (q (q (q (w 0x103e1f0839507fe 0xe3a168c33305a1 0x103c25d846f07fe 0x534062438f87c2) (w 0xa3c1c9861b0142 0xe3c1ae832b0732 0x140c33886d30b22 0x172c2e185c10b92)) (q (w 0x94c16883e108ee 0x1a941508649047e 0x193434d8467046e 0xf843b7838e829b) (w 0x74a168c23f04a6 0x140c28e80c100ea 0x172c09e80a10a92 0x12dc23784770c8e))) (q (q (w 0xa3c1c984130c36 0xa840a682d10656 0x124411f86a504a6 0x193423382370d36) (w 0x5361f08649099a 0x5340e9c4c70c9d 0x74a0a6c29301c6 0x179411a81bf0e62)) (q (w 0x44c08d86090c36 0xa4c324814d022e 0x94c39440e381c6 0xec421c849e829b) (w 0x19c40b5816702d2 0x94c0bc41678ba2 0x18fa0bcc1bd0372 0xc040fc40e381c6)))) (q (q (q (w 0x36415783bc83a7 0xa4e09e83a307aa 0x72c0e682490db9 0xb46050876b03f2) (w 0x4940a8816b0761 0x152428e867105a2 0x1c22168c5a70b42 0x72c124840b024a)) (q (w 0x1dac0fc80d902a6 0x13fc33c86d309ae 0xc0609e80a109f2 0x103425a84570791) (w 0x115c1e3438f87ca 0xe3c20680fb096a 0x15242d340fb87ca 0xda41b08568871f))) (q (q (w 0xe4e26e851686c3 0xc0636982930601 0x532207c4d702a5 0x68c19644dd8e56) (w 0x17638c805d0782 0x9dc28085cf0ac5 0x10c414983bd0a8e 0x190c02e861905a2)) (q (w 0xec37a813d09ba 0x18ec1d183cf007a 0x11940ff847b07ca 0x28430c443188da) (w 0x984121825903a6 0x74e0a68233037a 0x137626185b10c81 0x10c409e81d30c86)))))))) (q (q (q (q (q (q (q (w 0x7fc23d83e50c76 0x74e071846d08ca 0x10c60de81b902c5 0x13e227fc4c30941) (w 0xc2e781cd0786 0xef413b855f0ac6 0xf401d82d10526 0x13e213bc13d0746)) (q (w 0x28413b80c50602 0xf3c20e863b0e96 0x8fc129427787ca 0xc0622d81e685a3) (w 0x11940ff827708f5 0x74e0e980e308da 0x74c07181ff09b9 0x94c20c84ba83a7))) (q (q (w 0x1bd213bc233065a 0x133c32043c38a0a 0x137631e867308b7 0x1686199833d0ec9) (w 0x168407c80750e39 0x90c12982590c32 0xf9c321827709ba 0x11940ff846d08f6)) (q (w 0x18f213bc1d301c6 0x74c13b84dd8992 0xb2428285e284ef 0x31427e858f0732) (w 0xb2632183c30b42 0x284164823708b5 0x11941ae863d0e96 0x16c433242c983fe)))) (q (q (q (w 0x9dc16484c90986 0x74e07181ff03a6 0x9de30c805d0bc5 0x189c301853f0bc1) (w 0x9a42b787688593 0x18541c8814c8787 0x107416483c3046a 0x6fc13443c38e56)) (q (w 0x116e30185e1046a 0xf0c22d84ff0b89 0xf0e08d8113022e 0xb242b7805d0bd5) (w 0xb2426486208593 0x116e08b81130236 0x116c264805d0bcd 0x46c0ff83c30592))) (q (q (w 0x11b40e981170226 0x67c0a140e381c6 0x7920cfc3cb078e 0x68c20d41d38b26) (w 0xb2639086a48347 0x11e21e1c415096d 0x38c31b43cb88d2 0x74c3ab81e281c7)) (q (w 0x74e2288455094a 0xc0a07cc0f90c35 0x214178445b870e 0xdc1e444fd84de) (w 0xde23484ad078e 0xaf61df82bd0501 0xefe236831308f9 0xf1e12982330de1))))) (q (q (q (q (w 0x11a1e4c4670e59 0x33406780970012 0x10340bc40978b3e 0xaf425a44ad88de) (w 0x13fe169828e857b 0x1c8c13084290d49 0x98a130c53d082a 0x19ba29fc72b04a6)) (q (w 0x74c2df456f8162 0x33401780d083a7 0x164e16882608b1f 0x98c25d81990459) (w 0xbb22cfc70304b2 0xbea192c321064a 0x19e42e045a18152 0x173e18a839a8b7f))) (q (q (w 0x12ea2f0c6c903b1 0x170423b45e5882a 0xb641ce45e78cee 0x11bc20684b48c43) (w 0x104c1c084ba8ccb 0x1a660fe82628d2f 0x12a2184c4730611 0x159c2c146f1847a)) (q (w 0x1c26167839e8acf 0x33238cc4e90b39 0x79238ec203062a 0xc3c351472183fe) (w 0x1cb60e287328d47 0x1502399c203077d 0x11ac23c47398a96 0x1d5e0e2854a8e7b)))) (q (q (q (w 0x1d9623583e508f1 0xc1a396c24d0e59 0x1a8201ac303006a 0xc3c23c43078406) (w 0x68c25c476988da 0x1db623481a3896a 0x992390c4650e41 0x7f41e444298852)) (q (w 0x1a4634884a88edf 0x11da3b9c1c503b1 0x65c219477587c2 0xd617280348eef) (w 0x1de623e823703a5 0x7da3bdc2430211 0x92c35746838d06 0x234270477d848e))) (q (q (w 0xb9422d477f80fa 0x2cc397445b88e2 0x7dc01682fa8e5f 0x172c2e085490cee) (w 0xaa413c47818166 0x151c272866e8f07 0x1d9e3b380c089cb 0x1b523c2c3eb0761)) (q (w 0x1d240634787862a 0x1e2601f80c68e93 0x1e2e23b85bf03ed 0x10343c6c46f0a79) (w 0x119410083be8f1f 0x1e4623486ee877f 0x32a3c9c46f0971 0x94c2d147958072)))))) (q (q (q (q (q (w 0x14fe29f872b065a 0x1b3a2d1c40d006d 0x6041fd46cf8432 0x3f625480fd054a) (w 0xe82152c4150e45 0x112c01b42b7856e 0xde1f2840d08f6 0x1a921fdc3e50b45)) (q (w 0xd4434845a387ea 0x1b1e11e86c68d23 0x1a923cbc21904d1 0x11a4350479988c6) (w 0xde23780368f37 0x1cc205dc3d30175 0x11bc07d479d837e 0x1a8e23686a281f7))) (q (q (w 0x1d123cfc4690971 0x124416443d387a6 0x1d160ff83c88593 0x74a166c2cd09fd) (w 0x119c01041d3888e 0x3661ea80d88043 0x164a1f7c34307dd 0xe8c37444ff88ce)) (q (w 0x1ba637a85f28b27 0x111c20b83810969 0x15ac23b46f58892 0x1ac27186dc8ad7) (w 0x76c0eb81890412 0x13a437381f702a2 0x4f40e285490a3a 0x5440b481d68f43)))) (q (q (q (w 0x71428e84e90f42 0xe4c0a847a1827a 0x4f41ea818b0322 0x1ac25e439381b2) (w 0xecc0fb801709c6 0x1b14338867903b6 0xe8c0e285190a2e 0x138e09e83d50252)) (q (w 0x13a43d0800f03b5 0xb8422247a1838a 0x107c39d84bd090e 0xec42b68013052e) (w 0x9c3d0859d0766 0x16a4271815302a2 0xef4149852709b2 0xe4c1d1813d07aa))) (q (q (w 0xb8606c8129038a 0x147c24485bd0889 0xb7c2224297852e 0x5ac1708297091e) (w 0x16741d983b1083e 0x54406c82930f42 0xf541de8153004e 0x77a14bc3a3027a)) (q (w 0xccc10c82ed0d92 0x1a0a170c4a3094a 0xeca1c9c6790cee 0xe6a20fc1db0e32) (w 0x82c0f9431b8636 0x1b841dd44458412 0x136605480c2890f 0xdd2271c4910f25))))) (q (q (q (q (w 0xc321bac5210b16 0x7da172c47105ca 0x23a28fc0ab039a 0x33227ac33109ea) (w 0x1702066c0b50122 0xe4e05487750726 0xe6a2b6c5e70cdd 0x2cc27a42b7856e)) (q (w 0xc322c5c0a90156 0xe722dec47106fa 0x1bda2f3c2d306a6 0x19c417e468384b2) (w 0xbc01883048d93 0x93405881f8805f 0x28c1b682f88dc3 0x1c662b182788def))) (q (q (w 0x9c042879389c2 0x26e04d80c50182 0xc042826d05dd 0xb413c855f0a42) (w 0x26c07f81f90bb2 0x140c34f86770b42 0x170c2e0836d0a92 0xb7423b856d0b96)) (q (w 0xdbc357409b8146 0xcc427640a386d6 0x3fe2348394818b 0x1982136c30f0d41) (w 0x9a2198c46908d6 0x9d43a344ed845a 0xa3a290c293077a 0x14f42afc32b057e)))) (q (q (q (w 0x1a9434d82a1029a 0x8fc168823708ce 0x1b4c03a85208bb3 0x170c2e081e90d3e) (w 0xf4c23b81210256 0x11c42fe85f5027a 0xe8c2ec845508d2 0xb443c785f907aa)) (q (w 0x1a941f4869b0666 0xa3a290c23708ce 0x14f42e684170656 0x1a9434d82a108de) (w 0x17322ecc23708ce 0x1a6c150853d0abe 0x157e11b84670d4a 0xeea3d0c4d10bf5))) (q (q (w 0x152436981f70882 0x11dc09e85cb0b82 0x54435f82ec8777 0x172c2e1851d0d3e) (w 0x9940d48477027a 0xccc11b846705ba 0x17d42fd83d708aa 0x17f4290869b08e2)) (q (w 0x17642fc855f08d2 0x157e26885f687af 0x11da2ecc5210f41 0x7a403a86bf8da2) (w 0x1b4616e846708aa 0xe543d0c381051d 0x17642fb86d10696 0x5f434d82a10666))))))) (q (q (q (q (q (q (w 0xf7411b84670d4a 0xf5c12985210bf6 0xcac1c6828e82fb 0x9a22ecc471072a) (w 0x17d40be85fd03fe 0x5dc34d82a10bb2 0x119c35283d704a6 0x7fc38a417d846e)) (q (w 0x1766248823708ce 0x157e2fd834b0abd 0x169c28e86e902a9 0x19c09e80d90206) (w 0x105c15c82c30bf2 0x17f41ee855f051e 0x6040be83ff0bb2 0x17ec1eb825302ee))) (q (q (w 0x1a6c35282a10a42 0x11da033c467046e 0x4a40ed41038b7e 0x606152853c82fb) (w 0x382152c3110741 0x13d2039c073065e 0xd7c2b442c380d6 0x2a40fa432f86c6)) (q (w 0x1a7c37943d7838a 0x11dc2e585c309d2 0x14860a183cc87bb 0x157e2b4856104f1) (w 0xaee3ba82bb0b95 0x1c5a2d3c13d0dcd 0x1b1436445bf827a 0x1b2604380c28bb3)))) (q (q (q (w 0xe4a368c469096d 0x4f40aa4393827a 0x169c25780d88de7 0x12be28b86790da6) (w 0x145e09e812902a2 0x168238ac6c50e15 0x1a823d1c1f70886 0xcc0a146a1862a)) (q (w 0x2ec17a81f88287 0x145e1ea85168f4b 0x7ca062c0c50081 0x1d062a486d30e82) (w 0x152409e87a50725 0xe4e2e086d30b96 0x1e9e223845503c5 0x16062cb858100ad))) (q (q (w 0x1ea607182f30631 0x1e123d5c12903ad 0x148a3c2c3a30252 0x27433f47ad8376) (w 0x1ec60e381d68f5f 0xece095826f0765 0x4fe09f82750175 0x136a3d9c36f050d)) (q (w 0x13823dac5230276 0x1e8a04fc09f014e 0x960548027004a 0x30a378c3550de1) (w 0x5523d1c03b014e 0x1ede13c8027005a 0x15b417b802b0585 0x11dc2e0867705ba))))) (q (q (q (q (w 0x3c09581568f73 0x138413a82fa8257 0xa64175409f813e 0xabc205429984d6) (w 0xf4c0a280570176 0x62c2d685b30e76 0x14942c3834880af 0x51614283488177)) (q (w 0x1b7a292c26b05d5 0x157c2c3c13d0a3e 0xc9414a826f004a 0x152417682ef09b2) (w 0x170c34f85cb0a06 0x19bc16e85a1055a 0x11dc2e086770152 0x2141568792804b))) (q (q (w 0x1244360432580f2 0x1b0601f815689b3 0x54a3ddc03b0185 0xec17d802d805a) (w 0x1bdc12740a7814e 0x12c414381cb0aa6 0xa640fb80030322 0x4fc1c980d9013e)) (q (w 0x172c2a483a3027a 0x1b4c2e186710d3e 0x19bc16e85a1055a 0x11dc2e086770152) (w 0x1e60128079010a 0x137c0518553049d 0x49404d81890532 0x7e422081cb02aa)))) (q (q (q (w 0x4ec3c0803b014e 0x14742a48079064a 0x170c338869f0b96 0xb742d082ad004a) (w 0x170433b80a90cde 0x8dc010402588ee 0xee12c84e28043 0x153a03cc191049d)) (q (w 0x1ca204dc22702b6 0x17fa04fc2c50472 0x17dc30085ed09b2 0x72c29340a78be2) (w 0x3642dc8125080e 0x56e36983a307a6 0x131414783f50bf5 0x12f40ad8793054e))) (q (q (w 0x120c24983e90156 0x8dc35c86010952 0xac2f885ff00ce 0x7f40108640858b) (w 0x941628629064b 0x170433b82f70ada 0xe4e13782dd08ee 0x7f404982350b75)) (q (w 0x18a426cc6070963 0xe4c1e284e38be6 0xbbc1768333004a 0xb7423b85c30d3e) (w 0x16ee262862e8a9f 0x180237bc23704d1 0x19e2f885ff00ce 0x1852394c4b10c25)))))) (q (q (q (q (q (w 0x19c25886130d36 0x1d3c1f487628c27 0xd1436f474f8952 0x1d6219cc0890672) (w 0x8dc3a746df801e 0x1d6625f85fe8e9f 0x1d3c3ac84bf0e51 0xba41998075004a)) (q (w 0x170c33881d50a9e 0x1d43a7472988ee 0xd1c32082e90666 0x11dc2e186710e52) (w 0x56a394c1d50a9e 0xeb43c982870916 0x1384175815304d6 0x4f43c9415b897a))) (q (q (w 0xbdc162856c8917 0xbac00b85c10cee 0x1ca423b85c30d3e 0x126c0ea854f05ba) (w 0x6ac29142c5804a 0x7cc02081cb0357 0xc27784db02b6 0x90c12881650916)) (q (w 0x1dea001c1a904ca 0x73c0e881f301c2 0x54409081e90386 0xa9c1c180030916) (w 0xb141a8834b051e 0x152404c85f70bde 0xb0c07285cb0a3a 0x170c34f82eb002e)))) (q (q (q (w 0xb7417b802b0e52 0x8dc233856d00d6 0x7542a780750ade 0x11dc2e08677004a) (w 0x1060fe86f68007 0x1040d4879502ad 0xc0fe81e10242 0x7542a78075046e)) (q (w 0x172c28e856d0132 0x12fc320400388ee 0x1aa2001c00301c3 0x172c274815b8252) (w 0xabc20441e988ee 0x12340f984b3027a 0x5660ac82470396 0x312001c0030c51))) (q (q (w 0x5bc0ab82c380c2 0x1234259416f82d2 0xac40b78227048e 0x15343c18793055e) (w 0x13140ac42c589b6 0x714091867e82b3 0x54409e82c48707 0x12fc08e822702d2)) (q (w 0x15340ac838303ae 0x136c2b185b30a2a 0x7a4045808d0efe 0xc2b781c50156) (w 0x19dc2eb82f70056 0x152428e84e909e6 0x11dc2b685cb0b82 0xe263802505ba))))) (q (q (q (q (w 0x5660d881ad0a45 0x5a61a183370ad1 0x54a0d5c1af0355 0x148c0d58187018a) (w 0x8743d841ad89b6 0x122410f849e835f 0x516141814483d3 0x51210fc2c302a9)) (q (w 0x164c2b28793093a 0x22c33882e90ab6 0x5163bf8589011a 0x148a141c48f0b71) (w 0x98a161c1510272 0x3f430142c5847a 0x3f430a42e98c4a 0x99417482590cda))) (q (q (w 0x18941aa86028813 0x19b41aa8614891b 0x1872247c48d04b2 0x1024247865904b2) (w 0xe9c21281a904ca 0x89c20e820d0b72 0xb0a106c21909a6 0x5bc106821d035a)) (q (w 0x1e4c3c182af0562 0x75c0a2829705d6 0x1d4045811d0252 0x177428a854d02b6) (w 0x9427084db0ac6 0x147405980b10156 0x1a7c2e584f309d2 0x171c2da86d30b86)))) (q (q (q (w 0xb7423b85c1038a 0x23409386a8823b 0x56e0c48522828b 0x172c27481450239) (w 0x11bc341411d88ee 0x148c0e5828282df 0x49414384d30806 0x3641d182bb0532)) (q (w 0x136c3698793027a 0x148a106c4e10bba 0x72c0f681ef0326 0x185c22386828327) (w 0x190435c84a30c6a 0x18ac34d865683db 0xccc24181ed0cb2 0xeb41d482eb0b72))) (q (q (w 0x170416e80c502ae 0x170c34f85cb0a3a 0x1820f6c3e908ee 0x18a2030c0f101d6) (w 0x3c606580eb83fa 0x1d404c802500ce 0x19dc17b811d0a9e 0x11dc001856d0b82)) (q (w 0xe4a0f7c03905ba 0x170433b82f7023a 0xc2b682dd08ee 0xeb40f781568507) (w 0x64c0f6806105d6 0xac4269842507da 0x2c410682a9055e 0x1a7c2e584f30a3a))))))))) (q (q (q (q (q (q (q (q (w 0x171c2da85c30ce2 0xbdc08e854f0f72 0xb7423b85c10cee 0x13842ee84db0006) (w 0x15b405580250166 0x1e4c20580d880c3 0x16e20c9c4e10b66 0xa3a0f6c1f3041e)) (q (w 0x19040f7c34b06a2 0x18ac0208656841b 0x83414140418bee 0x19dc17b811d0082) (w 0xc16e84770b82 0x5ba106c0250ada 0x18d430b862d0922 0xed419981210ea2))) (q (q (w 0x104320820d05d6 0x108c06c8793054e 0x1840d484d30842 0x170c338869f0162) (w 0x4742a780750da6 0x11dc2e0867705ee 0x13842ee800305ba 0x15b405580250166)) (q (w 0x4e40f485228083 0x55c0aa8125075a 0x32e0fe80ca80c3 0x18401c80f10be5) (w 0x17442e5851d0132 0x2cc05584db00ea 0x1ee41a382eb0ada 0xb7423b85c30d3e)))) (q (q (q (w 0x1e4c0c5819281e3 0x62e39885ee82df 0x83631481fd04d1 0x8340c5c18b0c01) (w 0x6d406d80f4841b 0x1a9a026c11f009a 0x6ac0e581e90912 0xa141068219009a)) (q (w 0x3c40d4816702de 0x132c1a383ef05d6 0x172c28680b10082 0x1b4c2e185d10d3e) (w 0xbdc08e854f0f72 0xb7423b85c10cee 0x145428384f10006 0x2cc05584db0a62))) (q (q (w 0x138a020c0250ada 0xbac1998089004a 0x4742a78041002e 0x15b42e0867705ee) (w 0x11dc2e1869f0006 0x8a4108404185ba 0x136c2a68226809b 0x9bc0b881c9038e)) (q (w 0xbf40ed81df067a 0x4a437582ed05de 0xd3c1ab828e81b7 0x1e3a078c60f01fa) (w 0x18ec30c80f584b2 0xa3c1a780dc81fb 0x3f430a86270d8e 0x864153864101e2))))) (q (q (q (q (w 0x2c414b81d70f26 0x1bac3698003038a 0x36c046807d00ea 0x19dc17b856d0056) (w 0x172c28e84e90b82 0x1a7c02081290ce2 0x134416e84770b86 0x36e02084cd0082)) (q (w 0x2c40f8806f0099 0x16a42d684eb0aa2 0x5ac0c3873b0a52 0x54c220843909a2) (w 0x5409583b30a5e 0xcec19f87b9001e 0x153c0208025066a 0x172c28e856d01b6))) (q (q (w 0x11dc2e085c30ce2 0x18bc07a8616802b 0x7f402e404d8c5a 0x17631a85eb0c4e) (w 0x8dc037c1fd03c1 0x174026c641009a 0x176058812100ce 0x4c412981fd04cd)) (q (w 0x1dbc336404d809a 0x594033804d0c6a 0x54c0d48187036a 0x464062805d02ae) (w 0x158c03a87830732 0xac26d853109c2 0xbac13787b90162 0x19dc17b80150d3e)))) (q (q (q (w 0x14742e185c90b22 0x17042a7806b0b96 0xc02080db08ee 0x1362b682dd004a) (w 0x111c14787230b45 0x120429e84bb0582 0x18cc317861704b2 0x7f419681e080bb)) (q (w 0x37402e863481bb 0x10f4194806701a6 0xaec0c281f30242 0x64c18f83ff0322) (w 0x15c2c380d9027a 0xc058804d04e6 0x172c2a4809900ea 0x138413580410da6))) (q (q (w 0x1a7c00a82eb04de 0x19dc17b802b0b86 0x9416e84770b82 0x36c2a7856d00d6) (w 0x104266804109a2 0x56013802c8007 0xbec014802302a5 0x122c0fb4015802a)) (q (w 0xb74058837105f6 0xba2015c07d038a 0xb612c861d091a 0x129c30683550ca1) (w 0x124425c844708de 0x1074321802d0c82 0x714094829709a6 0x17741ae82190da6)))))) (q (q (q (q (q (w 0x22c03a86770056 0xc841a4402b8efe 0xdac3d9402d8e9a 0xb4175826b0056) (w 0x1624045812905ba 0x1d4c292402b8efe 0x136c0158363065e 0x1aa40eb807d0efe)) (q (w 0x7140a287810252 0x15242e0800305ba 0x1a7c2e584e90a3a 0xae23b85c30ce2) (w 0x4e42cb81890dcd 0x87411084bd0a4e 0x4a435481d700fa 0xac0e281450f02))) (q (q (w 0x172c2a4851d09d2 0x17da015c2dd08ee 0x1ec19c402d8636 0x13605585d28083) (w 0x138400c801302a5 0xf1c13140578a3e 0x72c2dc405d83fa 0x5242ae81aa80d7)) (q (w 0x7b2062c4db018a 0xec31640db8396 0x16e201dc6170c6a 0x6440f940dd8e7e) (w 0xee41de840b0882 0x37402640f1827a 0x15c270813900da 0xbea00bc559002e)))) (q (q (q (w 0x3a4080405784f2 0x1064196406d81ce 0x37612c84bb04c6 0x1aa073c23504c5) (w 0x6243db406b8912 0x4fc057806d05f6 0x1abc2b084db00b2 0x182a02cc56906ea)) (q (w 0x1b62fb862b0962 0x93c1d38209093d 0xc9c1b58559002e 0x4f42af871906da) (w 0x428f804d0272 0x172c28e85490b82 0xbac17683ef0ba2 0xb743ba85c30d3e))) (q (q (w 0x55200bc003055a 0x72c0fc812502b6 0x1e0409d8015004e 0x5c04784f509ee) (w 0xbac137858b05f6 0x9401582dd05da 0x1a7c2e5851d0a92 0x1dd42e086770b86)) (q (w 0x1abc1228374802f 0x1364016408f8efa 0xd7423a82f30c52 0xac19e83330006) (w 0xaea00bc017004a 0xb60d685230272 0x17041d383f100d6 0x136c3ba85cb0a3a))))) (q (q (q (q (w 0x172c28e802c815f 0x127a016c4db0eea 0xec40168439044a 0x147400a80af03d2) (w 0x170c2e886710b96 0xb63ba85c10cee 0x1d0c0fc818f043d 0x12b40c540af8272)) (q (w 0x3d630085fb0bf2 0x3d407ec06f0c51 0x2bc17a80f10203 0x86407480ef0596) (w 0xdb4193849f0996 0x14742a4802b0ad2 0x1d436985cb09e6 0x17441d684bf0242))) (q (q (w 0xfbc19785af0ae2 0x1ac26d85230006 0xb409285c10756 0xbac356807b0112) (w 0xd1c3ba85c30d3e 0x2be16e8025002e 0x18a4065832d01e9 0x7cc0c480610072)) (q (w 0x12fc24f84cb087a 0x18609c8185068e 0x3bc10f81590201 0x264030821901d2) (w 0xacc1b8829305f6 0x4e405782ad0556 0xc01584db0a46 0x172c279851d0a92)))) (q (q (q (w 0x48403a86d30cee 0x17041d5806b024a 0x22401683ad097e 0xbac01286ad00f6) (w 0x5c1a382dd0d3e 0x1863ba85c30ba2 0x1d0c02c836d0aad 0x9c24f8155099a)) (q (w 0xbec0fc843d055a 0x18405987810276 0xeac1d6806b097e 0x1ec044802d024a) (w 0x5c1a386ad05d6 0x1524012800305ba 0x1a7c2e585130a3a 0x19dc2e183ef0ba2))) (q (q (w 0x5e3ba85c10da6 0x4055858700ad 0x1edc0c48526805b 0xbec0e581f9024a) (w 0x1e0409d8015027e 0x158401684db0166 0xd8c1af832f0a56 0x19dc2e5851d0a92)) (q (w 0x15e3ba85c10da6 0x18ca02cc4a10d31 0x29c02c803b8076 0xab42af836d06d6) (w 0x1ec17d813d0486 0x4055851f009a 0x1e92000c35d05ba 0x36409e80db00f2))))))) (q (q (q (q (q (q (w 0x197a026c6d30746 0x16c4312866d01ba 0x13401d806703fa 0x15242e0835d05ba) (w 0x15a202cc7750b96 0x155402c837106da 0x154c02c406184d6 0x62404784df06da)) (q (w 0x7e409282ad0f6e 0x5409f82fb0396 0x136c05987810276 0x1b4c28e80610ac2) (w 0x9ac13780570002 0x170c34f82ed05d6 0x15242e0867705ba 0xac00b87750b96))) (q (q (w 0x28a02cc0250006 0x72c0fc81250496 0x2cc3c0813b002a 0xdac1b7856909b6) (w 0x9ac02b800100b2 0x19dc17682eb04de 0x17042a4851d0d3e 0xb743ba85cb0b86)) (q (w 0x5c012802b0006 0x134309803a8003 0xd9419f87530ab2 0xac16e836706c6) (w 0xccc00b835d004a 0x15242e080030002 0x19a01dc7750b96 0x41998025064a)))) (q (q (q (w 0xac314802b002e 0x5c19285fe809b 0x5e01280010666 0x540e1812103c5) (w 0x19dc2e5851d0f02 0xb426d40158b82 0x5402082ef04de 0x7f41a285690ac2)) (q (w 0xac16e85f700da 0x41908333004a 0x170c34f85cb0a92 0xec3ba85c10cee) (w 0x8dc001804d06de 0xc6a00ac01708ce 0x5c00a802103fa 0xccc1ae847505e6))) (q (q (w 0xac31480030002 0xe11982528003 0x17c200ac3a30761 0x5e30285ed0116) (w 0x1b72010c3ff0975 0x2ea012c07d011a 0xa741ce402b852a 0xd341a9828e805b)) (q (w 0x10612c879e8077 0x13620b846f0729 0x199a02bc3790f41 0x18f202cc6530f0e) (w 0x19e32080618982 0x8b411c841507f9 0xdbc013855e80d7 0x15fc061866f05f6))))) (q (q (q (q (w 0x302013c2dd09f6 0xeac177406d8a6a 0x1ee2b3866e80f3 0x2260a0827509a9) (w 0x98a047c16d0135 0x1b4c14b409b84a2 0x107c299826f0147 0x4a41d184af03b6)) (q (w 0x49c1c140a7838a 0x2be38082f88157 0x54c14b838f0189 0x7140948517095e) (w 0x2cc04440bb827a 0x29c046807d0176 0x18ea03ec1c505ba 0x1a3423e808988d6))) (q (q (w 0x952046c46308ea 0x8f413184a70486 0xcec2af82af0c0e 0x1bac1768333066a) (w 0x19dc2eb85790dc6 0x4a40ed85330a76 0xd940e2846305ba 0xb1430340b38166)) (q (w 0x1a1c03d833f0486 0x2ce1b281c50166 0x2c430c85c509b9 0x8f4131824300f6) (w 0xd94059808b0c0e 0x1f60e2807d011a 0x1f4046c2030be5 0x165428e80a280fb)))) (q (q (q (w 0xe8c09483b10b3a 0x5dc35240a3838a 0x1b64131864304a6 0x80c2318607047a) (w 0x2ee21581788167 0x1c8c1298419096d 0x32e04580b2818b 0x118c35283e905f9)) (q (w 0x36411d80c481b3 0x1db2062c4910c76 0xa3419584b5084e 0x1a94164868f06b2) (w 0xf9a06cc49108c6 0x36411d825304c2 0x13a42cd80c5076e 0x190c375857b0aee))) (q (q (w 0xc1c23d86a10d16 0x80c231847505ba 0x28a059c0b301ca 0x1b34170826f07d2) (w 0x114419883a30252 0x32c23182dd0166 0x173203ec07d0be6 0x2ce24884b7057e)) (q (w 0x18a2062c3c90c51 0x8dc31440cb8e42 0x80c2d8862881b3 0x99a03ec07d0be6) (w 0x36e12984b70332 0x1c2a06ec11b0e0d 0x140c27480c3028e 0x71433780af0b06)))))) (q (q (q (q (q (w 0x2be04382dd0152 0xbba072c11b0f11 0x1b142bc802704d6 0x1c2a013c70b0a76) (w 0x150436280e98252 0x9a078c3d701df 0x2a404382dd0252 0x21c057836b014e)) (q (w 0x3d60ff85b0804f 0x1f401381018c52 0x7fc11b81d2804f 0xdcc126807a8237) (w 0x13a42cd82fc80f7 0x18d208ec57b0aee 0x1734321411b8236 0x3c412180af06ba))) (q (q (w 0x2be080807d004e 0x2a40e280ef03ed 0xcc409e811b01df 0x9c03e80af08d2) (w 0x77c36782fc804f 0x98c0bb825280fb 0x2be11e86d90d4a 0xc62078c315060d)) (q (w 0xbcc23d84790406 0xe5c01383cf08c6 0x47e23a868c8237 0x52c38585350185) (w 0x40404380ef0252 0x11e408f80270152 0x9c1e784630236 0x9c1ea808881df)))) (q (q (q (w 0x431f402781de 0x2c403d4089804e 0x9e013863e80f7 0x222077c1fd0b61) (w 0x1e32013c02707c2 0x10c413440898832 0xa5a08dc4670b56 0x19c426b85a50766)) (q (w 0x4a41d185410a8a 0x12c024411f838a 0x754102404981ee 0x8ec12980888097) (w 0xf8400040898e46 0x4961fa843681ef 0x169a093c3f702c5 0xf5400a412b823e))) (q (q (w 0x29e1ea80a6802b 0x75a098c57505f1 0x118c16441238246 0x5061c382e4827f) (w 0x1bca0a2c46d04d9 0xf443c2414987b6 0x5561ea85808297 0x28a04fc259013d)) (q (w 0x4a414b40a387aa 0x47e1ea811e82b3 0x49a035c23d00d5 0x49e25384a9092a) (w 0x56e36984d702b1 0x17ca0b3c1a70949 0x4c4370416f8e1e 0x18a2098c3730162))))) (q (q (q (q (w 0x7a0bbc6070116 0xf2a00fc24106aa 0x19c403e418788c6 0x1a3a03ec1290d8a) (w 0x65c0b141898112 0x63e1ef863c8317 0x64612581390dcd 0x19aa0c9c1c50f55)) (q (w 0x199a0ccc6630992 0x6660cc84c709a2 0x3720d3c50101c9 0x57c12d41ab8152) (w 0x94c0c0415d82ba 0xfdc3cc41818476 0x6b6234818104a6 0x147427486df02f9))) (q (q (w 0x4a405180150b3a 0x5609e81c507aa 0x1fc08b806d02f9 0x28e0ff877880db) (w 0x49a0dac3790cc9 0x1fc3b941278e46 0x18f41ec863a8387 0x1361c0804c838f)) (q (w 0xeea0e4c1b90e45 0x1fc3b341d38802 0x6ce0d986c083af 0x3020edc74908ed) (w 0x4e43da41df810e 0x76429b849e8273 0x786111808b068e 0x10c20f4c3730add)))) (q (q (q (w 0x17142ef81ed8456 0x178439241f18e56 0xe142cf41f38116 0x6560cd8194840b) (w 0x1d9a0cdc34b0735 0x8ec25442098142 0x9c325420d87ee 0x1c8c0c28048841f)) (q (w 0x1ba40ed40498432 0x6560ca8142830b 0x11cc181845d0799 0x18c4053865c8423) (w 0xb6c35f80a78cd6 0x110c0ec8628843b 0x170c274869f05da 0x29c10c84770b96))) (q (q (w 0xc0c223845102ce 0xe52053c1c7043a 0x5dc053421d88e2 0xae40ca8211043a) (w 0x1c341bd839f056a 0xc440a28097051e 0xd2c1aa83510666 0x29e15a828e812f)) (q (w 0x19e42e084770c7d 0x7140e3813d03ee 0x74c31641458c76 0x51431a86310c5e) (w 0x80c0f7870d038e 0xe7c05383050132 0x51618883510696 0xae422686690835)))))))) (q (q (q (q (q (q (q (w 0xc0c129825704ba 0x5142388673043a 0xd44188839f014e 0x7ba0a2c0970696) (w 0x1e2a0a2c14506f6 0x1a4c0244195838a 0x188c045810f03b2 0x7140ca86110bd2)) (q (w 0x40c0fc40498432 0x18d43188617049a 0x50c1e786fb0092 0x2e4108819f026e) (w 0xae422e8099016e 0x1341cf8303060a 0x7bc153837b04f6 0x25c101814508e6))) (q (q (w 0x126188833306aa 0xa3a026c2190325 0x172c274804d0d22 0x1361f082b708ee) (w 0x18fa04bc4630e65 0xe6c1bb8097009a 0xb4c2dd404d8622 0x13431a8631051e)) (q (w 0xe6c15b837706fa 0x25c1888049054a 0xa9414782d50093 0xc441cd8377056e) (w 0x2de16781ee809b 0xc441cf837b051d 0x122081c34b06a2 0x134081804d016e)))) (q (q (q (w 0x1361bd87088093 0x66a024c0ef0091 0x1f42a040b786ee 0x88c0e140ef8e5a) (w 0x31c01187468207 0x942060c4fd0182 0x5840e0410f8476 0x884091413782be)) (q (w 0x50e188839e8247 0xc320a2c3db08ed 0x12ec22c84130502 0x50a0afc4710972) (w 0x56c29c414386fa 0xe6a0adc1c50a66 0xc3c18141618536 0x1b0c134419588da))) (q (q (w 0xdf40ca419b84c6 0x37605080dc832b 0x10e02280430015 0x1752022c22303e5) (w 0x107a0cfc47304f6 0xab42af41c18746 0x70609481c08387 0x1ce20e3c6b1096d)) (q (w 0x74e0e6851f05c6 0xfea092c2d70249 0x4e20ecc7650896 0x161427641f38396) (w 0x17140dc822c8423 0xd4140421f8e06 0x1a0433a422188b6 0x872112c2b9056a))))) (q (q (q (q (w 0x53210ec413071a 0x9f4184414d88e2 0x84c0ba818a8453 0x62e37480c282eb) (w 0x83a109c3e30c7d 0x118c3b2423988c6 0x9060ff86ec8477 0x892125c3550c41)) (q (w 0x118c0514225871a 0x5660e281588147 0x62a0e0c3d50381 0x2f40c2418b817a) (w 0x6d624b81b4830b 0x10340da82cd085d 0x2127c71b079e 0x4642f140018e36))) (q (q (w 0x42c069805b01e6 0x88c185405b8212 0x3ce105876081a7 0xa3a037c09500dd) (w 0x107a084c2cf05aa 0x54c0ad8013001e 0x71409e84af0db6 0x864007c1290746)) (q (w 0x16dc2e283cf0c76 0x42e18a820304fe 0x42c314820103e1 0x5a42cc86068217) (w 0x12f426d817b0a4e 0xecc0e583bd04ea 0x101c338854b0b4a 0x7ec2a08545080a)))) (q (q (q (w 0x93405883730dc2 0x121408581d30c32 0xe8c01382dd0c82 0x11fc09e8455079e) (w 0xc5423a847d0d66 0x80423287870c86 0x11fc235863b07ce 0x119418a820108fa)) (q (w 0x4f40e1410b8c52 0x168417c8343066e 0x19dc176872f03ee 0x13ec27c869f0cf2) (w 0x21c0e280a905ba 0x15e40b487468233 0x1c2c13c853b0ac2 0xbe409e8147055a))) (q (q (w 0x19e433b81f70b42 0xf43d181c505ba 0x9c32081190186 0x5f208cc0870152) (w 0x71404381190a66 0x39e0ff80e68233 0x21601e80850185 0x18a40ff81f100cd)) (q (w 0x9c07b863f0232 0x4f406b863a8187 0x30c30c813100ce 0x7fc35b82dd004e) (w 0x3dc31f81190c52 0x30e29f862880cf 0x46431481ff0232 0x4c632180f70c7e)))))) (q (q (q (q (q (w 0x51e1bf81610bb5 0x5620b4c20108f9 0x1504362817d0106 0x5ee2a285a509ae) (w 0x5520e1c1eb01cd 0x9bc0ad4155827a 0x74e1f286ee8397 0x7ae24b838b0971)) (q (w 0x7020fdc4490601 0x70a100c08b038a 0x70e11a846503fe 0x142105c2710b79) (w 0x6842c68069053e 0x146196823302ea 0x14140df857d0c9d 0x10c02881fd04d2))) (q (q (w 0x24c32280950122 0x6fc260864880d3 0x1e1c13486410c9e 0x7f4028806901ea) (w 0x10c04a809308ca 0x10e0fe83c10122 0x99a028c23704c5 0x46a034c26303da)) (q (w 0x46e0fe80f5846e 0x5d631481fd0a7d 0x90c12c85bf0c35 0x7b619686288343) (w 0x7f623784970971 0x5520e6c1cd03e5 0x18ec0d4817907fe 0xde10180370422)))) (q (q (q (w 0x190c03d821f0c31 0x80c0228607006e 0x1b2c16e80270c82 0x18a40e2863d08ea) (w 0x1ee2618642806f 0x1a2c10180370a7e 0x11d436580270c82 0x11a403d40378c7a)) (q (w 0x1b2c0138641006e 0x3a01bc4750d16 0x55628b81a90f2e 0x18e20bcc2030216) (w 0x18a405186410986 0x16dc31d817902aa 0x28e101847f079e 0x88c10081cb03b9))) (q (q (w 0x714094860702ee 0x119435b82110c82 0x1a5423480bb0f36 0x11fc31d80a30c86) (w 0x80c23a863d0b6e 0x150c02a4037806e 0x28e261865280ab 0x2ee2f987a90c71)) (q (w 0x9040bcc0670c6d 0x14fc32185f30176 0x13942df40bb83fe 0x28405d86b306e6) (w 0x17cc31d86430c32 0x14fc23280d708ea 0x1cac03482510486 0xdc314863d03fe))))) (q (q (q (q (w 0x5f40e581c080d3 0xfc29640bb838a 0x14f42148798807f 0x35e23481ad0302) (w 0x5ac0c88445007d 0x12bc0bd800f02a6 0x4a41ea80150a2e 0x2ea007c13d038a)) (q (w 0x5ec2d3403f810e 0xfec03d416b838a 0x190404380bb0c76 0x18ea03dc44b08c6) (w 0x1cd40b541ad801e 0x103420a863b045a 0x14c1ae81048383 0x44c050806501f6))) (q (q (w 0x5ac30c804f0c76 0x6fc121825904a6 0x1eac0ad863a809f 0x99422b821907f6) (w 0xe401e804f0da2 0x13e0df81c1038a 0x18ec29c813d081d 0x1ac1fd87ab079e)) (q (w 0x1b4413284570432 0x1bf2029c129038a 0x14c12c86190226 0x13e0df81c1009e) (w 0x186431b874b013d 0x14e32180dd0356 0x1e7412187170c31 0x1dc041813904ca)))) (q (q (q (w 0x5f409181af0432 0x144436285430f56 0x178c0df804f0a1e 0x190c23481c500a6) (w 0x1c5427d404f8252 0x57a027c129009e 0x1d2c12c805b01f6 0x28428586370c32)) (q (w 0x1b429d80990152 0x1fc111834101a6 0x130c321804f0c0e 0x13e034863d038a) (w 0x12cc0fa81bb06c1 0xbb4121826b0876 0xccc13284fd05e2 0xffc20881270e46))) (q (q (w 0x3041b4839880a7 0xb1c3038117067e 0x17c14784350712 0x18642f1812500a6) (w 0x15e42c8872d01ca 0x14ec33c85d70a02 0x3c0be863b0a66 0x35c32181c5010e)) (q (w 0x13c32081190c6e 0x3e034863d00f6 0x14ea029c3e50359 0x21c0be85e3034e) (w 0x190c029800f037e 0x714027864101ae 0xdc2f9863d00d2 0xc3c0988636801f))))))) (q (q (q (q (q (w 0x76405d863a809f 0x18e43218087009e 0x1a431e800f0be6 0xc3c0bc404f806e) (w 0x17cc033804e80b7 0x454303405f806e 0x178c3748713017e 0x1a8c16c828f0132)) (q (w 0x1cb430c85db028e 0x14cc29d86790a02 0x1da4386844d02fa 0x14c02f8637010e) (w 0x18f42f981c500b6 0x18e4027803700d2 0x110c28d400f801e 0x1b1403e817d0666))) (q (q (w 0x13e04381df09f6 0x7d4079818d011d 0x1bfc10b405383ee 0x182202dc16304a6) (w 0x4bc037405f81ee 0x1a6013863680cb 0x1912035c0270c8d 0xb541d0406d804e)) (q (w 0x1de013860880df 0x13e02781130c31 0x191203dc46b03a5 0x65203ec5f504fe) (w 0x1fe235837d0e4e 0x190c10185b700c1 0x19ec224844d00fe 0x17cc101819d0c72)))) (q (q (q (w 0xc4c18785f680c3 0x18c1d0406180c2 0x84400380470076 0x130432182050dea) (w 0x5dc38e858f01a2 0x11ac23e846500ea 0x13043418642800f 0xd7433780b10c32)) (q (w 0x11ac17683330b9e 0x4742ec857f05ba 0x11241f58637000e 0x1194314847f079e) (w 0x1842f9846b08fa 0x1a34007808d0c72 0x25c036400788ea 0x1c32085f301e2))) (q (q (w 0x7340fc400788d6 0x11940b4406183ea 0x1b6267800e80c7 0x25c3204007800e) (w 0xc1c01386ca80ff 0x20e23584750c82 0xe28280030781 0x1e2f980070105)) (q (w 0x116c1c380350579 0x214273875a806b 0x1c4c026828e8107 0xe341ca406f80de) (w 0x19e40304085882e 0x94c04184f902ca 0x1d4284818b0486 0x190c0e1800301ce))))) (q (q (q (q (w 0x1bbc1e780670c0e 0x18a40ff807b08d6 0x9da030c0070152 0xd1c28d8115021a) (w 0x2a403082dd0102 0x7fc2d88641000e 0x18e412086370c52 0x38c00340618c52)) (q (w 0x18a2033c62900c2 0x1b4030407b8f22 0x1904013806680c3 0x284027406180c2) (w 0xe443a5818f009f 0x107432180ff00d2 0x1862033c00700c2 0x10740c786e5009e))) (q (q (w 0x20609f828e809f 0x13e003804f00c1 0x104121811701f1 0xd3c19581fd00ee) (w 0x224199813f051e 0x19c20b804f0312 0x1c013808708c6 0x3c321849100c2)) (q (w 0x1a418786388083 0x107400740418082 0xc3c31c804109ba 0x1374321404180d2) (w 0x202027c0410476 0xd604280350112 0x1a402781870922 0x18da027c04108d6)))) (q (w 0x11ac0c38491006a 0x62a01ac041004e 0x5fc04c833305fe 0x13422c82db060a) (w 0xa3c0cf827b06f6 0x33c0b7010e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15436030039),(1,140200082055313),(3,16711999512),(7,2039920),(10,7248601141),(11,98966516727829),(13,846777897163235461),(15,1139534412930850964),(16,140202632265839),(18,2140061028622279024646),(19,2072663),(21,37480242601799905253564444),(22,1067476821644902605),(23,999917878961578119),(26,140204713124071),(27,16711360624),(29,123709890871453),(31,6912647193),(32,139104932913369),(33,75263528292709869007544406),(34,562995036955230237),(36,139103322169497),(37,136351858229301),(38,1013428677844263057),(39,139104932913249),(40,139100973105333),(41,93696326087411108552081430),(42,423332035543855894541315772022686742642705),(43,140202833862860),(44,616567892894381771112538046560),(45,9408686252190030200986),(46,1148521271220445332),(47,117658214146076),(48,16711999540),(49,1121531561642467481),(50,846776247359053957),(51,42041784868922298113239347097099477017),(52,2072790),(53,139103657705574),(54,16711131233),(55,8302025743849005228177),(56,12081062043),(57,116010960257179),(60,1531278304634773524),(61,140204444549172),(62,9187523501475093987352),(63,136903627317372),(77,103366442451103),(81,1080987064395079792),(83,119860794851527),(85,93696436754366401194639366),(87,1148557009576460445),(89,1148557009710866622),(93,6912647188),(97,140203907285044),(98,139100570157108),(101,1121499673254854708),(102,7969961814929628668051),(106,9002839869819446263945),(108,16980090932),(109,9408965512750993629356),(112,16912474233),(113,99512312578073),(116,20669964313),(117,12416393268),(119,626464155484422621926177054740),(122,139104395657397),(123,991319),(126,846766900167999540),(128,16980582452),(129,1387177408263856153),(132,123709689569425),(133,136904298405940),(135,139101040255135),(140,5838905369),(141,139104395632793),(143,20871700533),(149,57181517365301),(155,131953946140816),(159,1148557009912176828),(160,1148538315932745878),(161,1148541614467711129),(162,25233924199),(163,1013428677844246687),(164,1333132017067753480),(165,1603350194404778037),(166,1148550411030552748),(170,828732157404700725),(172,1612451401232195588),(174,139650795937950),(176,1013431976446271693),(179,76473782561672414241456312),(183,10470227989),(185,11879620740),(186,140203907031092),(189,1400676112518234137),(192,1148557009711145149),(194,5313207285960015028244),(197,1261087062178840596),(199,1966185),(200,170432825565231),(201,20670021685),(204,139654621692001),(205,103366576767141),(208,93701159823486683441709081),(209,77078245480486929828659406),(217,10920981455570968190993),(218,1148550411634614491),(219,12483698833),(227,77078245480486927143993488),(228,139104395698353),(235,36573843204818238504640534),(237,4464580457792821952520),(240,4612235516959112183837),(244,188025011888159),(245,1148553159608090783),(246,12685000756),(247,139103322218702),(248,132503500660895),(253,1130504673687797908),(260,4464580457793224646676),(261,9408852905719623761991),(262,139104395952301),(263,139104865665144),(264,140200082014365),(265,16644964457),(266,1139511872942645421),(270,1148557009375387855),(272,631423777459952433327488295118),(274,1148536666665394383),(276,8523368657784918950023),(280,139100905971886),(284,139104664338552),(285,1139547611097522392),(287,1148557009375109293),(288,136904298913973),(293,9335137992517186986129),(295,9408924968808736563305),(297,17114325164),(347,123709823844559),(356,1148557009576632508),(358,132506252427473),(360,1148557009375191221),(476,1612349146718330950),(477,544996035031523350),(479,136903627546777),(481,9408965512754818957487),(482,1531292598621413396),(483,1148522920689442964),(489,66527702081572),(494,4464580490780049965076),(497,16107118697),(536,16174760113),(551,139104060145843),(553,134702322122872),(575,136904768684216),(579,108210298332288151586324518),(596,139104060407996),(597,169328817643545),(598,140203907670193),(600,120958427046041),(605,140203706269886),(619,3481897),(628,3547445),(638,186923150942213),(639,9408979023553701019829),(640,3514649),(641,3547417),(651,69825901010992),(654,3547433),(656,74357719596934552016502918),(670,1148557009711120574),(671,140203907285173),(676,3547447),(680,3350845),(693,4464580473187864035348),(711,972878684850651271),(717,3481957),(723,170431215026229),(725,1098981675722277045),(734,9408852905719624155286),(738,132503769120927),(748,1878060425221152788),(754,1148550411030347951),(755,1085491220154261661),(818,1148555360108077278),(824,3416421),(825,1148557008100319422),(827,3383639),(830,571986291881926681),(832,140203706269907),(833,1148555360443572383),(834,170428463489046),(836,136903761535072),(838,119305065463832),(843,1148550411231813822),(845,140204712886453),(846,119307280056406),(847,3416405),(852,169328347742228),(853,136905774579798),(858,16712114228),(860,139104999932085),(861,9076901584935490994326),(862,3088693),(867,139104395829405),(868,1261037034399776776),(873,3383655),(874,1148554810553467064),(875,279252316371206164),(876,139100570386589),(882,140204712845471),(883,170428463489062),(884,10201726985),(887,136905708339381),(888,139104060448925),(892,1080981566702493782),(898,16107151469),(901,169328347742233),(904,1387137825643986969),(909,15436030057),(911,1085497266528518319),(913,16980091054),(917,132503500660909),(918,1396185707030241305),(923,1148557008100319404),(926,1121530463204991192),(928,130881457452319483045068838),(930,139104932503700),(931,12544200344170508894212),(938,1148550411634589886),(939,1878068121400131637),(942,17046642785),(943,19932323944),(948,1121530463204942039),(949,1396143374825938969),(952,9408979022452847386812),(953,169328817643540),(955,8892402629995650343087),(958,4685878361574743728172),(963,9408961008054606168217),(967,1148557009375518910),(973,1148557009912266936),(979,1112492474403037348),(982,2140029502324100751364),(983,6287861431433265575005095307821060),(989,1261021641035644935)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2754795,get4 s2754795 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2754795 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xd4404380ef0c31 0xf3c31c8067028e 0x1c030873d00d2 0x13c020823b08c6) (w 0x190201ac0350c86 0x3a020c03500da 0x11421d81e107d6 0xd43208061038a)) (q (w 0x13401d806e808b 0x176428c81b30bc6 0x10740c787050252 0x18e4303800f061e) (w 0xd4320800700c2 0x1040308007010e 0x18201ac637008a 0x1e01a80070232))) (q (q (w 0xd600383e708fd 0xee01383c50c81 0x18a2020c1ff0a7d 0x724131404583fe) (w 0x1e4388404d84ce 0x172c2748441087e 0x13e04385c30d3e 0x18620a8777096d)) (q (w 0x882033c0930c51 0x18a2036c28d070e 0x8940a1406f83a2 0x1e60f1862880ef) (w 0x18a2040c1e70c51 0x8ac314408383ca 0x2261198628810b 0x18a2046c0910c51)))) (q (q (q (w 0x119c314408f812a 0x24e0e786288123 0x18a204ac1d50269 0x754038409788a6) (w 0x27e395862880e3 0x18a200dc01b0c51 0x8c431440a9842a 0x2fe2d58628816f)) (q (w 0x18a2060c0d50c51 0x1a6c31440d3847e 0x35e071862881ab 0x18a206ec3c70c51) (w 0xb4431440e389fe 0x39e35c862881cb 0x18a2077c7450c51 0x33431440f1877e))) (q (q (w 0x3ce3d38628819b 0x18a202ec05d0c51 0x75400b40f98962 0x7e00f8628802f) (w 0x18a207dc1f10c51 0x7ec31440ff8482 0x3d607a8628820b 0x18a2089c11b0c51)) (q (w 0x14431440438086 0x196032862880a3 0x18a2031c0630c51 0x1bbc31440038006) (w 0x1060208628822f 0x4417784430e21 0xc4403640118026 0x46605287ba8027))))) (q (q (q (q (w 0x7140fb81910f59 0x47607480448237 0x54c0d8803d0235 0xe94230403d82a2) (w 0x694083807100e6 0x4fc11e8723045e 0x2cc29e81eb051e 0x7dc0d0861b0132)) (q (w 0x4f402281c50ed6 0x11d411c80070c8e 0x5ec32784910d56 0x1c3238045038a) (w 0x1140e2817a80e3 0xf2039c0070c8e 0x14e426b800f07b2 0x27405280ab023a))) (q (q (w 0x1cc37381f7048e 0x4f402281c500e2 0x3a01ec0070c8e 0x166c01e864d0296) (w 0x1c32380450a72 0xf43858044807b 0x170201ec0450252 0x64a038c5cb0e82)) (q (w 0xe1c25a40738d7a 0x190204ec471092e 0x115404040ab804e 0x4f40384081888e) (w 0x90c01083b880e3 0x862e080710da6 0xa02fc05f0c21 0x3e4308400381d6)))) (q (q (q (w 0x7da038c333068e 0xada056c13b015a 0x2ce144828d06b6 0x3e61be81610285) (w 0xfcc11385510b59 0xf410185f4820f 0x13408785c4807b 0x1934260800e809b)) (q (w 0x1c32381550202 0xe5c03e83cf007a 0x92087c64b017a 0x2ec1f882450492) (w 0x5408f812b015a 0x19340e286830c36 0x1b543cd80630892 0xf3c087864f0d56))) (q (q (w 0x191c05e803d00fa 0x192c18a8397000e 0x65c09b8162802b 0x36402182690152) (w 0xf407780510226 0x1be432640258c96 0x10e00a8645004a 0x104028c4c30c9d)) (q (w 0x193400a86450086 0x66a012c64b004a 0x30406840438126 0x18e03184550d6a) (w 0x191c012808b0175 0x193203ec64b000e 0x14636c821100a2 0x1912049c00f0c95)))))) (q (q (q (q (q (w 0x182401e801500a2 0x191a028c64b00fa 0x6a432580070a2e 0x8e4057405180a2) (w 0x2a4267864c8153 0x5432280510c9e 0x1f4304864b007a 0x71a00ac0250126)) (q (w 0x1a12012c1050102 0x178a014c6e70052 0x1aa201ec185022a 0x14a028c4770d7a) (w 0x15ac2e5810d0a92 0x28423b80510412 0x124034407d838a 0x18ea054c5f30127))) (q (q (w 0xfe31f8007007e 0xc8c3ab40ad8152 0x1d1c1d782e70056 0x2941f4804f025a) (w 0xe5c30380530de2 0x1440e2856b054e 0x19c434f85cb0a92 0x21c05684770b86)) (q (w 0xa2015c49b0152 0xb7c3a3826b0efa 0x3b417882ed0032 0x7142b5816d054e) (w 0x1a7c2e5854900a2 0x1b9432184770b86 0x2a4043807d0c32 0xac05680690936)))) (q (q (q (w 0x8c00887ae8033 0x86c00c81db03ae 0x1a7c37286430056 0x18640b6854909d2) (w 0x15ac02885cb0b86 0x71424d847700fa 0x2a404380ad00d2 0x1b22008c0ad07c2)) (q (w 0x151c36b8501029e 0x284043872d049a 0x93c1f140198c32 0x190c1be867304a6) (w 0x6601386370032 0x8e1e784630ed1 0xa601386370426 0xa4015c04b0099))) (q (q (w 0x18dc011863f0032 0x1242f980bd004e 0xa3a00cc0270c6e 0x17a4363824b06ee) (w 0x19f408681110c22 0x1a402485fd0022 0xa61be87368047 0x124011802b0c45)) (q (w 0x7bc10680290cd6 0x107400780690022 0x86400b87728047 0xd441fa86c70952) (w 0x6423b85cb09d2 0x1f430c40178046 0x8c00c80870936 0xae1a5828e8053))))) (q (q (q (q (w 0xe74216804b04d1 0xa41bf802b0952 0x11d400884ab0432 0x6423b85cb09d2) (w 0x5c03485f30046 0xf9c23c40118126 0xc3c003846308da 0x12a2008c0110c7e)) (q (w 0x3a200bc351005a 0x6423b85cb09d2 0x24c03480110be6 0x4407f863e8023) (w 0x5bc01e86068033 0x4643a340238be6 0x1a7c2f9816f09fa 0x11dc2e585c30a06))) (q (q (w 0xccc00c809307c2 0xd2c14782a706aa 0x29c186402986a2 0x18641bf8017073a) (w 0x31c0c581110132 0x8c2f1801f00ea 0x172c28185f30dd2 0x18f200bc3e108ee)) (q (w 0xdec14784c507ea 0x12a400b8109073a 0x124c22c845101b2 0xa406a864301ce) (w 0x18dc04980110032 0x130c0554011804e 0x662658652802f 0x12fc00fc0f10ca9)))) (q (q (q (w 0x23c07580d08047 0x8c06d86588053 0x36404481ed0c82 0x7400d81050102) (w 0x6e04780eb0052 0x6a00cc1750031 0x12e200dc6370d3a 0x190a011c37d01ba)) (q (w 0xae31f8029897e 0x414040802301fe 0xc440688641003a 0x3ac047801b018a) (w 0x334005401b8c6e 0x20a011c31101d6 0x1962016c09101b2 0xb432084bf0032))) (q (q (w 0x3ac005808d00de 0x7c31b801b0046 0x6631b801b0046 0x24406c877101a9) (w 0x117c09080788037 0x3241148157089a 0x1c7a00fc0b90072 0x198c16683a10542)) (q (w 0x7b4014866b0982 0x6e4134402381fe 0xb626086628053 0x4cc05f80f30d75) (w 0xb4014809f02c6 0xc407f80050cd6 0xdf41bd828f0046 0x2e4067802f06ee))))))) (q (q (q (q (q (q (w 0x3ac02483110c82 0x52400f86608053 0xf8401c84bf0ebe 0xa3c01182690352) (w 0xbc1bb837d06f6 0x19042c780b9019e 0xa407580490622 0x6631b80190c72)) (q (w 0x224032401f899a 0xa63ae80188047 0xb6248801b02cd 0x364014847101c6) (w 0x3ac00f86410122 0x3d40cc401f8c6e 0x64261864101d6 0x18dc078801f0cd6))) (q (q (w 0x133c0ba86628053 0x3c400c80d90c82 0xbe00f86370052 0x3ac32080970059) (w 0x5d40788663099e 0x6400f8029005e 0x7e05580198c6e 0x1962014c0a30ccd)) (q (w 0x17401484c1099e 0x3dc31f401f803e 0x97a016c0190053 0x740b9813302ba) (w 0x17407e80eb01a2 0xbc18a802c805f 0x5cc134401f803e 0x26a017c0fd01d6)))) (q (q (q (w 0x7c075802f0046 0x190402e802a803f 0x7e00f80eb01ea 0x3ac00f80430195) (w 0xc54031401f81fa 0x99a011c02d01d6 0x74023402b81d6 0x6dc2c780d1004a)) (q (w 0x7b4129802b0372 0x7c042808901d6 0x641798023062e 0x1c0dc83e6803b) (w 0x196a012c1ed00f6 0x94133402b899e 0x22400e825301d6 0x130432c401d803e))) (q (q (w 0x3643208023003a 0x36432084cf003e 0x3c3354025803e 0xc632c84cd005f) (w 0x130c25f800f0ca9 0x7c06c86410062 0x76012801d0046 0x18fa00fc0f70031)) (q (w 0x8e00f80eb0f0e 0xa44058805503f1 0x15c3118243027a 0x17c2f4807106ba) (w 0x1ad40d18683038e 0x2cc01184470892 0x19c03a82f301d6 0x9c055801f076e))))) (q (q (q (q (w 0xc00e841d0032 0x7c1cb80bd0d1a 0xc085866a8007 0x7c0174003803e) (w 0x1ad402c40238006 0xc01181750cc6 0xe00f839701d6 0x8e00c800f0051)) (q (w 0x83c012c4c10c81 0x8c00c82f3003e 0x404012401f8006 0xe0018023003e) (w 0x6405584cf0c71 0x18fa001c0370006 0xc1db80190002 0x3ec260865a8003))) (q (q (w 0x1e1c33081e90c3e 0x15cc33b86b501d6 0x1ac32080750076 0xb4003860d05e6) (w 0x64000801d00ce 0x1ac26186408007 0xc328801905e6 0x7601680070002)) (q (w 0x7433080410055 0x1ac32080030ca2 0xbcc000802d000e 0x107401a40018032) (w 0x133c01b86890406 0x1fc00a4003806e 0xe00184750156 0x60a00cc29b0865)))) (q (q (q (w 0xc4403b401d837a 0x8e238806c803f 0xf0a012c31101f1 0x11c4009402984ae) (w 0xae0b881068027 0x199420684570a41 0xbe07b8636805b 0x182018c4710301)) (q (w 0xb2425180b70536 0xd6048849107ea 0xa0418e80b50281 0xcfc1ee40238046) (w 0xde09483e10116 0xf4c0a2802b00e5 0x58c3c782070c1a 0x254094801d04a6))) (q (q (w 0x1b1c14884910052 0xfd425482a30036 0x11c4018801b006e 0xe1c33280228037) (w 0x11d4005801b051e 0x18ea005c21d0922 0x1b4c2e5851d02b2 0x3438d84770b82)) (q (w 0x133401386370016 0x532005c63909a2 0x34c01a828f070e 0x18dc10e84710016) (w 0x64254400b804e 0xa3c1fa8031095a 0x2c006c40d013a 0x2e0138637043a)))))) (q (q (q (q (q (w 0x72006c21d0019 0x37c151805b012a 0xd436384a9089e 0xa4372828b07ea) (w 0x6601884710922 0x50413883b90c75 0x152436981f50132 0x71423b85cb0b82)) (q (w 0xffc12180e50e36 0xa3c1c3809d0ce6 0x14004821d0032 0x9c31b800b001a) (w 0x190c31c84cd0c82 0x18f2002c639098e 0x1631c800509a2 0x172c2a4813d090d))) (q (q (w 0x12004c5c10da6 0x132c320400b8022 0x82a006c00b0c7a 0x661dd80210132) (w 0x4e00f8013051d 0x1a5c25c8497051d 0x187a00dc47106fa 0x169c0fa85f90142)) (q (w 0x152400d824304b2 0x4c0e284770b96 0x4e38d8005001a 0x11c425c84590031) (w 0x141be84bb07fe 0x17e4081860c8033 0x90c00c401b8cbe 0x13a42f3801b0b4e)))) (q (q (q (w 0x9423b85cb0a92 0x2c002837d0026 0x4e017871b001a 0xffc04c86810b79) (w 0x8400481f904e2 0x172c2a4837d027a 0x10c40f682648013 0x342f284b90932)) (q (w 0x66002847106fa 0x6412180090c75 0x4c002871b08ee 0xdf40174009805e) (w 0x1400680090eaa 0xf3401985bc8027 0x1034340846f005a 0x661be866508ae))) (q (q (w 0xa3c16983f90865 0x6f4017801904f6 0x6d4009825304ae 0x34004840d000a) (w 0x2c0708642800b 0xc2f94005800a 0xe002863f007e 0xc06b4009808a)) (q (w 0x3600180c28017 0x3fa009c00300f5 0xc08b40198006 0x600180008037) (w 0x142fe800b0ca9 0xe00780018002 0x11b400383e70035 0xe0008003083a))))) (q (q (w 0x54322800b0be9 0x5c00084750006 0x4432040018c72 0x1431f40038002) (w 0x18dc0008019000b 0x6007863f01ee 0x600084c10005 0x1c004800d07cd)) (w 0x432140038026 0x400180048003 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h32 h36 h42 h44 h58 h59 h64 h80 h96 h100 h106 h114
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u50 := (R (R (R Z4106 u36 36) u100 100) u114 114)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2754795 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1436,Z2811,Z3939⟩,⟨(R u42 Z472 42),(R (R Z1814 u97 97) u100 100),(R Z3104 u128 128),(R u42 Z472 42)⟩,⟨Z745,Z2205,Z3437,Z745⟩,⟨(R u85 Z1112 85),Z2416,Z3722,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1518,(R u64 Z2868 64),Z3977⟩,⟨(R u27 Z518 27),(R u101 Z1939 101),Z3204,(R u27 Z518 27)⟩,⟨Z883,(R u37 Z2278 37),Z3519,Z883⟩,⟨(R u85 Z1169 85),(R (R Z2487 u80 80) u128 128),Z3786,(R u85 Z1169 85)⟩⟩,⟨⟨(R Z163 u36 36),Z1545,(R u57 Z2927 57),(R (R Z4112 u36 36) u100 100)⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1999 101),(R u64 Z3266 64),(R (R Z588 u28 28) u44 44)⟩,⟨(R u27 Z956 27),Z2345,Z3574,(R u27 Z956 27)⟩,⟨(R Z1231 u84 84),Z2630,Z3858,(R Z1231 u84 84)⟩⟩,⟨⟨Z377,(R (R u96 Z1654 96) u128 128),(R u121 Z2945 121),Z4153⟩,⟨(R Z669 u69 69),(R u57 (R u42 Z2074 42) 57),Z3327,(R Z669 u69 69)⟩,⟨(R u85 Z1066 85),Z2385,Z3645,(R u85 Z1066 85)⟩,⟨Z1335,(R u50 (R u20 Z2662 20) 50),Z3897,Z1335⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1449 21),(R Z2829 u53 53),Z3951⟩,⟨(R u42 Z477 42),(R u101 Z1889 101),(R u57 Z3112 57),(R u42 Z477 42)⟩,⟨(R Z773 u80 80),Z2220,Z3454,(R Z773 u80 80)⟩,⟨(R u21 Z1131 21),Z2421,Z3749,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1526 u32 32),Z2889,(R (R Z4038 u36 36) u100 100)⟩,⟨(R u27 Z522 27),(R u37 Z1959 37),(R Z3208 u128 128),(R u27 Z522 27)⟩,⟨(R u50 (R u20 Z898 20) 50),Z2299,Z3525,(R u50 (R u20 Z898 20) 50)⟩,⟨Z1182,(R u50 Z2548 50),Z3810,Z1182⟩⟩,⟨⟨Z261,(R u27 Z1570 27),(R u121 Z2931 121),Z4129⟩,⟨Z606,Z2031,(R u64 Z3272 64),Z606⟩,⟨(R u20 Z995 20),Z2353,Z3579,(R u20 Z995 20)⟩,⟨(R u57 Z1245 57),Z2642,Z3863,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z404 u80 80),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u121 Z3026 121),Z4165⟩,⟨Z683,(R u42 Z2135 42),Z3339,Z683⟩,⟨(R u21 Z1078 21),Z2390,Z3665,(R u21 Z1078 21)⟩,⟨Z1339,Z2753,Z3915,Z1339⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1470,Z2839,Z3958⟩,⟨Z488,Z1905,(R u121 Z3132 121),Z488⟩,⟨Z782,Z2256,Z3463,Z782⟩,⟨(R u21 Z1144 21),Z2427,Z3762,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1533,(R Z2907 u128 128),Z4047⟩,⟨(R u27 Z531 27),(R u37 Z1971 37),Z3231,(R u27 Z531 27)⟩,⟨(R (R (R Z931 u81 81) u84 84) u114 114),Z2325,Z3547,(R (R (R Z931 u81 81) u84 84) u114 114)⟩,⟨(R u20 Z1195 20),(R (R u50 Z2563 50) u58 58),Z3823,(R u20 Z1195 20)⟩⟩,⟨⟨(R Z298 u69 69),(R u96 Z1582 96),(R u121 Z2935 121),Z4134⟩,⟨(R Z617 u80 80),Z2047,(R u64 Z3281 64),(R Z617 u80 80)⟩,⟨(R (R u20 Z1011 20) u28 28),Z2369,Z3604,(R (R u20 Z1011 20) u28 28)⟩,⟨(R u121 Z1271 121),(R u50 Z2648 50),Z3874,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z449 65),Z1765,(R u121 Z3037 121),(R u65 Z449 65)⟩,⟨Z689,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3375,Z689⟩,⟨(R u21 Z1085 21),Z2400,Z3691,(R u21 Z1085 21)⟩,⟨(R u27 Z1358 27),(R u50 Z2771 50),Z3923,(R u27 Z1358 27)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1500,Z2850,(R (R Z3969 u36 36) u100 100)⟩,⟨Z512,(R u37 Z1913 37),(R u121 Z3144 121),Z512⟩,⟨Z792,(R (R Z2271 u100 100) u106 106),Z3509,Z792⟩,⟨(R u85 Z1159 85),(R Z2457 u44 44),Z3778,(R u85 Z1159 85)⟩⟩,⟨⟨Z141,(R u96 Z1540 96),(R u57 Z2923 57),(R (R Z4105 u36 36) u100 100)⟩,⟨Z547,(R u101 Z1987 101),(R Z3260 u128 128),Z547⟩,⟨(R u27 (R u20 Z941 20) 27),(R u42 Z2336 42),Z3568,(R u27 (R u20 Z941 20) 27)⟩,⟨(R u96 Z1217 96),(R Z2615 u59 59),Z3833,(R u96 Z1217 96)⟩⟩,⟨⟨Z317,(R u96 Z1589 96),(R u121 Z2940 121),Z4140⟩,⟨(R Z640 u5 5),Z2057,Z3319,(R Z640 u5 5)⟩,⟨(R u21 Z1050 21),(R Z2377 u106 106),Z3612,(R u21 Z1050 21)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u20 Z2654 20),Z3881,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u42 Z463 42),(R (R Z1788 u33 33) u36 36),(R Z3099 u128 128),(R u42 Z463 42)⟩,⟨(R Z718 u80 80),(R (R Z2193 u44 44) u59 59),Z3432,(R Z718 u80 80)⟩,⟨(R u85 Z1107 85),Z2411,Z3713,(R u85 Z1107 85)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z2795,Z3933,(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u96 Z1439 96),Z2813,Z3940⟩,⟨Z473,(R u37 Z1873 37),Z3105,Z473⟩,⟨Z747,Z2217,Z3439,Z747⟩,⟨Z1128,Z2417,Z3724,Z1128⟩⟩,⟨⟨(R u1 Z90 1),Z1519,(R u64 Z2874 64),Z3978⟩,⟨Z519,(R u101 Z1940 101),(R Z3205 u128 128),Z519⟩,⟨(R u20 Z894 20),(R u37 Z2284 37),Z3521,(R u20 Z894 20)⟩,⟨(R u85 Z1170 85),(R u57 (R u50 Z2490 50) 57),Z3787,(R u85 Z1170 85)⟩⟩,⟨⟨Z172,Z1553,(R u57 Z2928 57),(R (R Z4113 u36 36) u100 100)⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z2000 101),(R u64 Z3267 64),(R (R Z589 u28 28) u44 44)⟩,⟨(R (R (R Z983 u81 81) u84 84) u91 91),(R u42 Z2346 42),Z3575,(R (R (R Z983 u81 81) u84 84) u91 91)⟩,⟨Z1235,Z2636,Z3859,Z1235⟩⟩,⟨⟨Z398,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R u121 Z2973 121),Z4162⟩,⟨(R Z670 u69 69),(R u57 Z2080 57),Z3328,(R Z670 u69 69)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2387,Z3651,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1336,(R u20 Z2665 20),(R (R Z3906 u36 36) u100 100),Z1336⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1452 21),(R Z2830 u53 53),Z3952⟩,⟨(R u42 Z478 42),(R u101 Z1891 101),(R u57 Z3117 57),(R u42 Z478 42)⟩,⟨(R Z775 u80 80),Z2221,Z3456,(R Z775 u80 80)⟩,⟨(R u21 Z1133 21),Z2424,Z3752,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1527 96),Z2892,Z4041⟩,⟨(R u27 Z528 27),(R u37 Z1960 37),(R Z3210 u128 128),(R u27 Z528 27)⟩,⟨(R u50 (R u20 Z899 20) 50),(R u101 Z2304 101),Z3543,(R u50 (R u20 Z899 20) 50)⟩,⟨(R u20 Z1188 20),(R u50 Z2551 50),Z3811,(R u20 Z1188 20)⟩⟩,⟨⟨Z262,(R u27 Z1571 27),(R u121 Z2932 121),Z4130⟩,⟨(R Z612 u80 80),(R Z2032 u36 36),(R u64 Z3275 64),(R Z612 u80 80)⟩,⟨(R u20 Z999 20),Z2358,Z3589,(R u20 Z999 20)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2644,Z3864,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u1 Z408 1),(R u50 (R u42 Z1729 42) 50),(R u121 Z3027 121),Z4166⟩,⟨Z684,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3341,Z684⟩,⟨(R u21 Z1080 21),Z2394,Z3666,(R u21 Z1080 21)⟩,⟨Z1340,(R u50 Z2764 50),Z3917,Z1340⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1475 85),Z2840,Z3959⟩,⟨Z497,(R u37 Z1908 37),(R u121 Z3137 121),Z497⟩,⟨Z784,Z2259,Z3467,Z784⟩,⟨Z1154,Z2428,Z3763,Z1154⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1537 96),(R Z2909 u128 128),Z4048⟩,⟨(R u27 Z532 27),(R u37 Z1973 37),(R Z3237 u59 59),(R u27 Z532 27)⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),Z2329,Z3563,(R (R (R Z932 u81 81) u84 84) u114 114)⟩,⟨(R u20 Z1201 20),(R (R u50 Z2565 50) u58 58),Z3825,(R u20 Z1201 20)⟩⟩,⟨⟨Z300,(R u96 Z1583 96),(R u121 Z2937 121),Z4137⟩,⟨Z618,Z2051,(R u64 (R Z3288 u32 32) 64),Z618⟩,⟨(R (R u20 Z1013 20) u28 28),Z2370,Z3608,(R (R u20 Z1013 20) u28 28)⟩,⟨(R (R Z1282 u81 81) u91 91),(R u50 Z2649 50),Z3875,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z450 65),Z1782,(R u121 Z3039 121),(R u65 Z450 65)⟩,⟨Z694,Z2170,Z3399,Z694⟩,⟨(R u85 Z1103 85),Z2401,Z3707,(R u85 Z1103 85)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2777 u53 53),(R (R Z3928 u36 36) u100 100),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1506,(R Z2855 u117 117),Z3971⟩,⟨Z513,(R u101 Z1933 101),Z3158,Z513⟩,⟨Z795,(R (R Z2273 u100 100) u106 106),Z3512,Z795⟩,⟨(R u85 Z1166 85),(R (R Z2484 u80 80) u128 128),Z3780,(R u85 Z1166 85)⟩⟩,⟨⟨(R u20 Z149 20),(R u96 Z1541 96),(R u57 Z2924 57),(R (R Z4107 u36 36) u100 100)⟩,⟨(R Z564 u91 91),(R u101 Z1995 101),(R Z3261 u128 128),(R Z564 u91 91)⟩,⟨(R u27 (R u20 Z944 20) 27),(R u42 Z2340 42),Z3569,(R u27 (R u20 Z944 20) 27)⟩,⟨(R u96 Z1222 96),(R Z2616 u59 59),Z3835,(R u96 Z1222 96)⟩⟩,⟨⟨Z331,(R Z1605 u91 91),(R u121 Z2941 121),Z4150⟩,⟨(R Z644 u5 5),Z2064,Z3321,(R Z644 u5 5)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2380 u106 106),Z3613,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u20 Z2656 20),Z3883,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u42 Z466 42),Z1808,(R Z3100 u128 128),(R u42 Z466 42)⟩,⟨(R Z720 u80 80),(R (R Z2194 u44 44) u59 59),Z3433,(R Z720 u80 80)⟩,⟨(R u85 Z1108 85),Z2413,Z3715,(R u85 Z1108 85)⟩,⟨(R (R u27 Z1367 27) u59 59),(R (R Z2802 u114 114) u117 117),Z3936,(R (R u27 Z1367 27) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1444 u84 84) u91 91),Z2823,Z3944⟩,⟨(R u42 Z474 42),(R u37 Z1879 37),(R u57 Z3106 57),(R u42 Z474 42)⟩,⟨Z749,Z2218,Z3441,Z749⟩,⟨Z1129,Z2418,Z3733,Z1129⟩⟩,⟨⟨(R u1 Z91 1),Z1520,Z2882,Z3979⟩,⟨(R u27 Z520 27),(R u101 Z1941 101),(R Z3206 u128 128),(R u27 Z520 27)⟩,⟨(R u50 (R u20 Z896 20) 50),(R u37 Z2287 37),Z3522,(R u50 (R u20 Z896 20) 50)⟩,⟨(R u85 Z1171 85),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3789,(R u85 Z1171 85)⟩⟩,⟨⟨Z178,(R u27 Z1565 27),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4124⟩,⟨(R (R Z590 u28 28) u44 44),Z2009,(R u64 Z3269 64),(R (R Z590 u28 28) u44 44)⟩,⟨(R u20 Z990 20),(R u42 Z2347 42),Z3577,(R u20 Z990 20)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2639,Z3861,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R Z400 u80 80),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R u121 Z2976 121),Z4163⟩,⟨Z671,(R u121 Z2102 121),Z3331,Z671⟩,⟨Z1076,Z2388,Z3661,Z1076⟩,⟨Z1337,Z2678,Z3908,Z1337⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1456 21),Z2837,Z3954⟩,⟨(R u42 Z479 42),(R u101 Z1895 101),(R u57 Z3118 57),(R u42 Z479 42)⟩,⟨Z778,Z2222,Z3458,Z778⟩,⟨(R u21 Z1140 21),Z2425,Z3756,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1529 96),Z2901,Z4043⟩,⟨(R u27 Z529 27),(R u37 Z1969 37),Z3211,(R u27 Z529 27)⟩,⟨(R u50 Z903 50),(R u101 Z2317 101),Z3545,(R u50 Z903 50)⟩,⟨(R u20 Z1189 20),(R u50 Z2560 50),Z3817,(R u20 Z1189 20)⟩⟩,⟨⟨(R Z270 u5 5),(R u27 Z1572 27),(R u121 Z2933 121),Z4131⟩,⟨(R Z614 u80 80),Z2045,(R u64 Z3276 64),(R Z614 u80 80)⟩,⟨(R u20 Z1001 20),Z2359,Z3601,(R u20 Z1001 20)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2646,Z3866,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u1 Z414 1),(R u42 Z1730 42),(R u121 Z3028 121),Z4167⟩,⟨Z687,(R (R (R u42 Z2140 42) u44 44) u58 58),Z3351,Z687⟩,⟨(R u21 Z1081 21),Z2395,Z3668,(R u21 Z1081 21)⟩,⟨(R u27 Z1353 27),(R u50 Z2766 50),Z3918,(R u27 Z1353 27)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1490 85),Z2841,Z3960⟩,⟨Z499,(R u37 Z1910 37),(R u121 Z3138 121),Z499⟩,⟨Z788,Z2268,Z3471,Z788⟩,⟨(R u85 Z1156 85),Z2429,Z3775,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1538 96),(R Z2910 u128 128),Z4049⟩,⟨Z542,(R u101 Z1985 101),(R Z3258 u128 128),Z542⟩,⟨(R (R (R Z933 u81 81) u84 84) u114 114),(R u42 Z2330 42),Z3564,(R (R (R Z933 u81 81) u84 84) u114 114)⟩,⟨(R Z1206 u32 32),(R (R u50 Z2567 50) u58 58),Z3829,(R Z1206 u32 32)⟩⟩,⟨⟨Z308,(R u96 Z1587 96),(R u121 Z2938 121),Z4138⟩,⟨Z621,Z2052,Z3317,Z621⟩,⟨(R (R u20 Z1014 20) u28 28),Z2371,Z3609,(R (R u20 Z1014 20) u28 28)⟩,⟨Z1288,(R u50 (R u20 Z2651 20) 50),Z3876,Z1288⟩⟩,⟨⟨Z459,Z1785,Z3052,Z459⟩,⟨Z695,Z2188,Z3412,Z695⟩,⟨(R u85 Z1104 85),Z2406,Z3708,(R u85 Z1104 85)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z2793,Z3930,(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1507,Z2859,Z3972⟩,⟨(R u27 Z515 27),(R u101 Z1934 101),Z3178,(R u27 Z515 27)⟩,⟨(R Z800 u32 32),(R (R Z2275 u100 100) u106 106),Z3515,(R Z800 u32 32)⟩,⟨(R u85 Z1167 85),(R (R Z2485 u80 80) u128 128),Z3783,(R u85 Z1167 85)⟩⟩,⟨⟨(R u20 Z155 20),(R u96 Z1542 96),(R u57 Z2925 57),(R (R Z4110 u36 36) u100 100)⟩,⟨Z565,(R u101 Z1996 101),(R Z3262 u128 128),Z565⟩,⟨(R u27 (R u20 Z945 20) 27),(R u42 Z2341 42),Z3570,(R u27 (R u20 Z945 20) 27)⟩,⟨(R u96 Z1223 96),(R Z2618 u59 59),Z3841,(R u96 Z1223 96)⟩⟩,⟨⟨Z334,(R u96 Z1633 96),(R u121 Z2942 121),Z4151⟩,⟨Z648,(R u57 (R u42 Z2067 42) 57),Z3322,Z648⟩,⟨(R u85 Z1060 85),Z2382,Z3620,(R u85 Z1060 85)⟩,⟨(R Z1313 u58 58),(R u50 Z2658 50),Z3892,(R Z1313 u58 58)⟩⟩,⟨⟨(R u42 Z469 42),Z1811,(R Z3101 u128 128),(R u42 Z469 42)⟩,⟨(R Z723 u80 80),Z2198,Z3434,(R Z723 u80 80)⟩,⟨(R u85 Z1109 85),Z2414,Z3716,(R u85 Z1109 85)⟩,⟨(R u96 Z1432 96),(R (R Z2804 u114 114) u117 117),Z3937,(R u96 Z1432 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1447,Z2824,(R (R Z3949 u36 36) u100 100)⟩,⟨(R u42 Z475 42),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3111 57),(R u42 Z475 42)⟩,⟨(R Z771 u80 80),Z2219,Z3445,(R Z771 u80 80)⟩,⟨(R u21 Z1130 21),Z2420,Z3746,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1524 u32 32),Z2886,Z3980⟩,⟨Z521,Z1958,(R Z3207 u128 128),Z521⟩,⟨(R u20 Z897 20),(R u37 Z2290 37),Z3524,(R u20 Z897 20)⟩,⟨Z1180,(R u50 Z2547 50),Z3792,Z1180⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u27 Z1566 27),(R u121 Z2930 121),Z4126⟩,⟨(R (R Z591 u28 28) u44 44),Z2011,(R u64 Z3270 64),(R (R Z591 u28 28) u44 44)⟩,⟨(R u20 Z992 20),(R u42 Z2348 42),Z3578,(R u20 Z992 20)⟩,⟨(R u57 Z1242 57),Z2641,Z3862,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z403 u80 80),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R u121 Z2979 121),Z4164⟩,⟨Z677,(R u42 Z2122 42),Z3337,Z677⟩,⟨(R u21 Z1077 21),Z2389,Z3663,(R u21 Z1077 21)⟩,⟨Z1338,(R (R (R Z2696 u84 84) u100 100) u114 114),Z3914,Z1338⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1462 21),Z2838,Z3957⟩,⟨Z480,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3124 57),Z480⟩,⟨Z779,Z2255,Z3462,Z779⟩,⟨(R u21 Z1143 21),Z2426,Z3760,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1530 96),(R Z2906 u128 128),Z4046⟩,⟨Z530,(R u37 Z1970 37),(R u64 Z3220 64),Z530⟩,⟨Z926,(R u101 Z2320 101),Z3546,Z926⟩,⟨(R u20 Z1194 20),(R (R u50 Z2562 50) u58 58),Z3821,(R u20 Z1194 20)⟩⟩,⟨⟨Z287,(R Z1577 u32 32),(R u121 Z2934 121),Z4132⟩,⟨(R Z616 u80 80),Z2046,(R u64 Z3278 64),(R Z616 u80 80)⟩,⟨(R u20 Z1005 20),Z2365,Z3602,(R u20 Z1005 20)⟩,⟨(R u121 Z1268 121),Z2647,Z3868,(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z417 1),(R u50 (R u42 Z1732 42) 50),(R u121 Z3036 121),(R u1 Z417 1)⟩,⟨Z688,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3352,Z688⟩,⟨(R u21 Z1084 21),Z2399,Z3670,(R u21 Z1084 21)⟩,⟨(R u27 Z1355 27),(R u50 Z2770 50),Z3919,(R u27 Z1355 27)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1496,Z2849,Z3964⟩,⟨(R Z510 u106 106),(R u37 Z1911 37),(R u121 Z3143 121),(R Z510 u106 106)⟩,⟨Z790,(R (R Z2270 u100 100) u106 106),Z3508,Z790⟩,⟨(R u85 Z1157 85),Z2435,Z3776,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1539 96),(R Z2911 u128 128),(R (R Z4104 u36 36) u100 100)⟩,⟨Z545,(R u101 Z1986 101),(R Z3259 u128 128),Z545⟩,⟨Z936,(R u42 Z2335 42),Z3566,Z936⟩,⟨(R u96 Z1216 96),Z2594,Z3830,(R u96 Z1216 96)⟩⟩,⟨⟨Z309,(R u96 Z1588 96),(R u121 Z2939 121),Z4139⟩,⟨Z622,Z2053,Z3318,Z622⟩,⟨(R (R u20 Z1015 20) u28 28),Z2375,Z3610,(R (R u20 Z1015 20) u28 28)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2652,Z3880,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z462,(R (R Z1787 u33 33) u36 36),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z462⟩,⟨Z697,(R (R Z2191 u44 44) u59 59),Z3415,Z697⟩,⟨(R u85 Z1106 85),Z2409,Z3712,(R u85 Z1106 85)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z2794,Z3931,(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1510,Z2863,Z3974⟩,⟨Z516,(R u101 Z1935 101),(R Z3183 u58 58),Z516⟩,⟨(R Z802 u32 32),Z2276,Z3517,(R Z802 u32 32)⟩,⟨(R u85 Z1168 85),(R (R Z2486 u80 80) u128 128),Z3784,(R u85 Z1168 85)⟩⟩,⟨⟨(R u20 Z158 20),Z1544,(R u57 Z2926 57),(R (R Z4111 u36 36) u100 100)⟩,⟨(R Z586 u28 28),(R u101 Z1998 101),(R u64 Z3265 64),(R Z586 u28 28)⟩,⟨(R u20 Z946 20),(R u42 Z2342 42),Z3572,(R u20 Z946 20)⟩,⟨(R u96 Z1228 96),Z2626,Z3854,(R u96 Z1228 96)⟩⟩,⟨⟨Z335,(R u96 (R Z1653 u80 80) 96),(R u121 Z2944 121),Z4152⟩,⟨(R Z666 u69 69),(R u57 (R u42 Z2070 42) 57),Z3325,(R Z666 u69 69)⟩,⟨(R u85 Z1062 85),Z2383,Z3644,(R u85 Z1062 85)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u50 (R u20 Z2660 20) 50),Z3895,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z471,(R (R Z1813 u97 97) u100 100),(R Z3103 u128 128),Z471⟩,⟨Z734,Z2201,Z3436,Z734⟩,⟨(R u85 Z1111 85),Z2415,Z3718,(R u85 Z1111 85)⟩,⟨(R u96 Z1433 96),Z2806,Z3938,(R u96 Z1433 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
