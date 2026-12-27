import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s2728055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125358687682646) (lf 57349) (lf 57349)) (lf 4058562945784431820814) (lf 7449747535) (lf 2056403)) (node (lf 44533509398537) (lf 1499191) (lf 999917328870719638) (lf 3162371)) (node (lf 119857237680274) (lf 95509714830349899516968988) (lf 1144036915530088654) (lf 3326269)) (node (lf 10847144907794660253702) (lf 178125984538628) (lf 1908965) (lf 85771570872336))) (node (node (node (lf 10000343173) (lf 138555109113976) (lf 10000343173) (lf 10000343173)) (lf 35737416572945) (lf 53331750395921) (lf 9372063017957162926262)) (node (lf 10403111059) (lf 9076653869361651826838) (lf 16846151899) (lf 3195149)) (node (lf 4362346525) (lf 139100905906333) (lf 1859683) (lf 3293511)) (node (lf 26940786647049) (lf 15503843527) (lf 16980484325) (lf 126454307012636))) (node (node (lf 4765048839) (lf 11879653521) (lf 6107619411) (lf 17114816731)) (node (lf 12147990677) (lf 1116998273120764072) (lf 139103322218715) (lf 3277083)) (node (lf 29140078370853) (lf 11732696719070832541742) (lf 1044961022799544484) (lf 3277139)) (node (lf 385069) (lf 127557309071496) (lf 17114718439) (lf 100066832859176))) (node (node (lf 9731907719) (lf 1482805) (lf 120960373522580) (lf 1139548160517701820)) (node (lf 2214780949) (lf 33539064504349) (lf 53332690001999) (lf 3326251)) (node (lf 125906229502117) (lf 35738154827808) (lf 8781695141208057757862) (lf 3178861)) (node (lf 15906250925) (lf 7315628109) (lf 1071986469257216176) (lf 105565330604086)))) (node (node (node (node (lf 1106053) (lf 139652339056726) (lf 1106053) (lf 1106053)) (lf 12819226791) (lf 7449862223) (lf 1728691)) (node (lf 97317584773257) (lf 34088551858214) (lf 6376104027) (lf 3252619)) (node (lf 33537319477269) (lf 103916399665309) (lf 53332555735073) (lf 3309887)) (node (lf 127005338443943) (lf 1876165) (lf 2040041) (lf 123154966773776))) (node (node (lf 11074183301) (lf 106114751783081) (lf 1712335) (lf 136905708339384)) (node (lf 3556941843) (lf 136901614297269) (lf 68725987057755) (lf 3211535)) (node (lf 4362346513) (lf 1564735) (lf 15436906723) (lf 3244363)) (node (lf 468400752277356552) (lf 15503777927) (lf 16980484269) (lf 1376296))) (node (node (lf 10134610055) (lf 3959857203) (lf 1794259) (lf 68727732019293)) (node (lf 3691175955) (lf 8254890043) (lf 15101305037) (lf 3227941)) (node (lf 55528088969221) (lf 140200686117047) (lf 61029942616135) (lf 3195229)) (node (lf 1433773) (lf 181425459019852) (lf 17114718383) (lf 125355600674856))) (node (node (lf 11342520453) (lf 32988906012708) (lf 52232641470487) (lf 69826438225983)) (node (lf 17593662603272) (lf 35738221977629) (lf 69825364418639) (lf 3260721)) (node (lf 1026919682362613892) (lf 106115691389089) (lf 1908841) (lf 3309933)) (node (lf 15906349229) (lf 14832771277) (lf 1007715) (lf 126456051843126)))) (node (node (node (node (lf 1409359877) (lf 138553498501216) (lf 1409359877) (lf 1409359877)) (lf 8781505959783715618958) (lf 14966989007) (lf 16712130775)) (node (lf 3422724115) (lf 101717107957927) (lf 6376087635) (lf 3326211)) (node (lf 51131384569877) (lf 106115557138589) (lf 53332488618016) (lf 3195205)) (node (lf 127005875364007) (lf 13758931077) (lf 1941613) (lf 1277980))) (node (node (lf 1105927) (lf 11879702673) (lf 1712333) (lf 8389615707)) (node (lf 3556941829) (lf 106115288703145) (lf 53332555702301) (lf 3277077)) (node (lf 10625756967207516209168) (lf 69823350956087) (lf 486445941139456068) (lf 3178833)) (node (lf 101716168319113) (lf 13356277897) (lf 1135037413527748780) (lf 1753174))) (node (node (lf 13356032135) (lf 11289668611578937106450) (lf 14698569875) (lf 68727664902204)) (node (lf 5838921751) (lf 12819341499) (lf 16980353229) (lf 3260711)) (node (lf 55528894275589) (lf 1144019871287689390) (lf 61029808136231) (lf 3342685)) (node (lf 3288703013) (lf 14631420108) (lf 1144045712428351662) (lf 100067638165556))) (node (node (lf 9887797121270329483268) (lf 103916265447573) (lf 51682885648406) (lf 69826371108926)) (node (lf 2147647496) (lf 68723839311901) (lf 123710025195735) (lf 3227955)) (node (lf 56628003282983) (lf 106115288670369) (lf 66527500738601) (lf 3244399)) (node (lf 3288719399) (lf 15906480325) (lf 811059) (lf 117660629778496)))) (node (node (node (node (lf 2483200005) (lf 139653278580836) (lf 2483200005) (lf 2483200005)) (lf 35737416622097) (lf 16040845519) (lf 17114783927)) (node (lf 3025491222364862709779) (lf 7010591510958326464662) (lf 14967087323) (lf 3227913)) (node (lf 103914654638229) (lf 139101174472861) (lf 123709958095008) (lf 3342661)) (node (lf 1384489) (lf 56630687883271) (lf 68726792233005) (lf 105563585773596))) (node (node (lf 1543626759) (lf 12953460909) (lf 15101206673) (lf 13946306041455445753914)) (node (lf 10537312403) (lf 864792845495992488) (lf 12839492374438441861148) (lf 3293463)) (node (lf 123708011454609) (lf 11732417495893935570990) (lf 130307766132901) (lf 3293521)) (node (lf 8560081976655523119240) (lf 114362498449544) (lf 61029808201775) (lf 2031736))) (node (node (lf 1140924421) (lf 12550856883) (lf 14832672917) (lf 139104127525053)) (node (lf 118209782145171) (lf 1548349) (lf 9298167940976811278492) (lf 3195179)) (node (lf 125905692598437) (lf 292768064666468384) (lf 495453140528185382) (lf 3293535)) (node (lf 7315234853) (lf 7315529805) (lf 16040730801) (lf 126455917625396))) (node (node (lf 1216014781417381894) (lf 846777897163571348) (lf 135804653068487) (lf 1148555360443547838)) (node (lf 1270064576834265106) (lf 68723570745373) (lf 140202833862863) (lf 3195197)) (node (lf 30239724199943) (lf 869299194305052832) (lf 15638257833) (lf 3252619)) (node (lf 3154436111) (lf 8707854109071898083468) (lf 2023651) (lf 136352327729216))))) (node (node (node (node (node (lf 155653) (lf 126458199326806) (lf 155653) (lf 155653)) (lf 11879702695) (lf 6375989319) (lf 2056371)) (node (lf 1771031555610981269512) (lf 34638307680279) (lf 1108007568553951382) (lf 3187075)) (node (lf 119859250954395) (lf 106115557187765) (lf 1843297) (lf 3162431)) (node (lf 10847144912193109417990) (lf 1679557) (lf 15638241449) (lf 1179664))) (node (node (node (lf 11074084997) (lf 139654620758136) (lf 11074084997) (lf 11074084997)) (lf 11215908654132681343016) (lf 1513254010252525584) (lf 2039929)) (node (lf 7748434236364146507923) (lf 9076653868811560468630) (lf 14967070875) (lf 3260685)) (node (lf 6509830173) (lf 7084401006900703232156) (lf 6913040483) (lf 3342663)) (node (lf 468400752277372964) (lf 13893165191) (lf 15906676941) (lf 136349911810076))) (node (node (lf 10134560903) (lf 12953460881) (lf 5839151123) (lf 17114816699)) (node (lf 12147925125) (lf 1531963) (lf 123709890977949) (lf 3326241)) (node (lf 55528357437477) (lf 106115691405495) (lf 1062975421309026468) (lf 3293523)) (node (lf 483373) (lf 647245) (lf 16040911055) (lf 105564391079976))) (node (node (lf 11342520455) (lf 33538661834789) (lf 14765555860) (lf 139104060407996)) (node (lf 1543675913) (lf 68723570860085) (lf 69825498701911) (lf 3178801)) (node (lf 125906229436549) (lf 106115691421873) (lf 9076843046387410583718) (lf 3195245)) (node (lf 12684992677) (lf 6241755149) (lf 130857723101360) (lf 117659958689846)))) (node (node (node (node (lf 1204357) (lf 125359358771296) (lf 1204357) (lf 1204357)) (lf 11745419407) (lf 7449731087) (lf 1126035161941164210)) (node (lf 7674638247921714299016) (lf 34088551858198) (lf 6241869907) (lf 3260675)) (node (lf 51129505521685) (lf 139100906021045) (lf 53332622934096) (lf 3326271)) (node (lf 100616656707719) (lf 1613957) (lf 16712016041) (lf 125353990062096))) (node (node (lf 13221666949) (lf 11879702697) (lf 14027448465) (lf 16712007864)) (node (lf 29139004465171) (lf 106115288719529) (lf 53332555816989) (lf 3178773)) (node (lf 6509830161) (lf 35738356244535) (lf 1876069) (lf 3260747)) (node (lf 92919941079177) (lf 127008023109831) (lf 15906480301) (lf 1474612))) (node (node (lf 13355835527) (lf 3557187603) (lf 1728659) (lf 68727732019261)) (node (lf 5838659603) (lf 4228341811) (lf 16980386013) (lf 3162407)) (node (lf 29140078338053) (lf 140200686117039) (lf 61029808365639) (lf 3244381)) (node (lf 1532077) (lf 1695949) (lf 16040714415) (lf 126455112319016))) (node (node (lf 11342585993) (lf 32988906012692) (lf 47834326425623) (lf 69827176546398)) (node (lf 2147663892) (lf 68723839311925) (lf 12913153249393756520526) (lf 3309873)) (node (lf 1026919682631049348) (lf 106115691323553) (lf 66527500755045) (lf 3342701)) (node (lf 15906218125) (lf 15906513101) (lf 1007699) (lf 136351656640566)))) (node (node (node (node (lf 2483101701) (lf 139653010145376) (lf 2483101701) (lf 2483101701)) (lf 1450033) (lf 16040730831) (lf 16712130743)) (node (lf 5570207763) (lf 101717107957911) (lf 8255168603) (lf 3350935)) (node (lf 51131384569869) (lf 139101174472885) (lf 123710025212065) (lf 3227973)) (node (lf 127005875298439) (lf 15369543813) (lf 68726792429645) (lf 92369446043676))) (node (node (lf 1543577607) (lf 106114751766697) (lf 14027432081) (lf 8389615675)) (node (lf 29139004465157) (lf 136902151184565) (lf 68725987057693) (lf 3162391)) (node (lf 106113677893777) (lf 69823350956079) (lf 486445941139456036) (lf 3211601)) (node (lf 101716705222793) (lf 14027382921) (lf 1957999) (lf 1835104))) (node (node (lf 1122313) (lf 12282405043) (lf 14832787653) (lf 68727664771132)) (node (lf 47832446984211) (lf 12685107379) (lf 14832738461) (lf 3309863)) (node (lf 10773348923201055662084) (lf 1144019321196298414) (lf 495453140528414790) (lf 3162463)) (node (lf 4094042157) (lf 1679437) (lf 16040960233) (lf 105565196386356))) (node (node (lf 9887797121271134814221) (lf 101716973625493) (lf 47834259308566) (lf 140203773386943)) (node (lf 1270046982634954770) (lf 33538661785629) (lf 140202833862875) (lf 3277107)) (node (lf 30239321546759) (lf 7121298999747529801888) (lf 15638257893) (lf 3285391)) (node (lf 4228259887) (lf 15906611405) (lf 679987) (lf 123158187999296)))) (node (node (node (node (lf 4630683653) (lf 136354877866086) (lf 4630683653) (lf 4630683653)) (lf 35737416605737) (lf 8781650092566125265038) (lf 16577781975)) (node (lf 10134659219) (lf 9076653869361651925158) (lf 16846135515) (lf 3293449)) (node (lf 121506840682645) (lf 103915996946589) (lf 1013431976714698912) (lf 3162439)) (node (lf 26940786663461) (lf 1468220762757849094) (lf 1639378441399468076) (lf 117658213859356))) (node (node (lf 2617368583) (lf 11879686289) (lf 1712273) (lf 17114833147)) (node (lf 12147925139) (lf 1116998273120780468) (lf 12839492372788972978204) (lf 3326231)) (node (lf 105563922071696) (lf 11732696719620923932726) (lf 130307497435301) (lf 3342673)) (node (lf 8560118005452542083208) (lf 1044949476048404616) (lf 1648386740300070990) (lf 2064508))) (node (node (lf 2751537157) (lf 12282388627) (lf 14765670596) (lf 139105000063196)) (node (lf 118209782145159) (lf 35738222026805) (lf 1826911) (lf 3244331)) (node (lf 99517145063557) (lf 35738289143856) (lf 131407143526599) (lf 3318163)) (node (lf 7315365933) (lf 5436448781) (lf 15906513073) (lf 136351522422836))) (node (node (lf 1216014783430647814) (lf 828761849185206420) (lf 122609976533143) (lf 1148555359906676926)) (node (lf 120407060603027) (lf 95507501207548606221221916) (lf 140202699612375) (lf 3244349)) (node (lf 56628540203047) (lf 869299194036617376) (lf 16712016103) (lf 3187075)) (node (lf 7449468967) (lf 1695823) (lf 2023635) (lf 138551351017536))))) (node (node (node (node (node (lf 155655) (lf 136353804124246) (lf 155655) (lf 155655)) (lf 12819243183) (lf 7449731143) (lf 1859795)) (node (lf 2951623176328392572936) (lf 30239992635415) (lf 1108003719927611542) (lf 3195139)) (node (lf 1286173) (lf 106115557187741) (lf 53332690051153) (lf 3211583)) (node (lf 100617059377319) (lf 15369609413) (lf 16712016101) (lf 100065222246416))) (node (node (node (lf 13221568645) (lf 139654889193596) (lf 13221568645) (lf 13221568645)) (lf 11215841098488869093392) (lf 1513262256791076880) (lf 16712122600)) (node (lf 1220629) (lf 106115288719541) (lf 9224371956933029675162) (lf 3326221)) (node (lf 53328528777233) (lf 9298023808194401632412) (lf 194620404039779) (lf 3162443)) (node (lf 468396903785332744) (lf 15503909063) (lf 15906676909) (lf 138548935098396))) (node (node (lf 11208302727) (lf 1466419) (lf 1522266157846519826) (lf 16846119099)) (node (lf 810733704834072708) (lf 4228358203) (lf 16980353243) (lf 3178789)) (node (lf 29139809902597) (lf 140200686117051) (lf 1062977070777794724) (lf 3342675)) (node (lf 483375) (lf 745549) (lf 16040911023) (lf 117659019165736))) (node (node (lf 92918464454789) (lf 29140480991253) (lf 1761367) (lf 2089087)) (node (lf 2214780937) (lf 68723570860061) (lf 69825498701903) (lf 3211569)) (node (lf 810742502202318980) (lf 106115691421857) (lf 9076870068535266164902) (lf 3244397)) (node (lf 11611185293) (lf 3984911095072614285324) (lf 130857454665904) (lf 123157516910646)))) (node (node (node (node (lf 1204359) (lf 126458870415456) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 4058707078566841466894) (lf 17114800375)) (node (lf 1204243) (lf 30239925518358) (lf 8255152219) (lf 3293443)) (node (lf 33537050976269) (lf 139100906021021) (lf 53332622934048) (lf 3350935)) (node (lf 127005875314855) (lf 15369543813) (lf 1908905) (lf 138548129792016))) (node (node (lf 13221798021) (lf 106114751783057) (lf 15101206735) (lf 2056315)) (node (lf 1946329093) (lf 136902151184567) (lf 68725718605853) (lf 3195157)) (node (lf 6510092321) (lf 69823350956091) (lf 59930162520133) (lf 3293515)) (node (lf 101716705222823) (lf 127008023044231) (lf 139104127590605) (lf 1490998))) (node (node (lf 11208417415) (lf 3959873587) (lf 14698602707) (lf 68726792364093)) (node (lf 3691175943) (lf 4228341787) (lf 15101304989) (lf 3211559)) (node (lf 55528894341157) (lf 140200551866551) (lf 61029808365607) (lf 3277149)) (node (lf 1532079) (lf 1794253) (lf 140203773452463) (lf 138549740404776))) (node (node (lf 756683911430455428) (lf 29140413874196) (lf 52232641372183) (lf 69827176546366)) (node (lf 1476558856) (lf 35738221912093) (lf 12913288357932669026382) (lf 3326257)) (node (lf 1368103) (lf 106115557171361) (lf 57731273498665) (lf 3162479)) (node (lf 8707709976289488437388) (lf 14027432077) (lf 1007667) (lf 138550679928886)))) (node (node (node (node (lf 4630585349) (lf 126459138850916) (lf 4630585349) (lf 4630585349)) (lf 35737416622121) (lf 14966972615) (lf 17114783975)) (node (lf 1812127763) (lf 105015777091735) (lf 6376087579) (lf 3178761)) (node (lf 2213753419977885646860) (lf 106115557073053) (lf 123709890896033) (lf 3260741)) (node (lf 1035927981531660455) (lf 1630279) (lf 68726792429613) (lf 98966515908636))) (node (node (lf 2617319431) (lf 11879686313) (lf 15101206733) (lf 8523833435)) (node (lf 10182836931262867980292) (lf 136901614280873) (lf 68725718491165) (lf 3211543)) (node (lf 123705863938193) (lf 69823216705591) (lf 468429893160960036) (lf 3244369)) (node (lf 6789194545579406164104) (lf 15637995657) (lf 69826438291535) (lf 1867876))) (node (node (lf 1140924423) (lf 12550840499) (lf 14832787605) (lf 68726725247036)) (node (lf 47832446984199) (lf 16845889723) (lf 16980353181) (lf 3326247)) (node (lf 99517413531813) (lf 1581121) (lf 495453140528414758) (lf 3211615)) (node (lf 7315267629) (lf 5436448837) (lf 16040960209) (lf 117659824472116))) (node (node (lf 9887797121271134789636) (lf 103915996881045) (lf 51682885550102) (lf 1148555360443678942)) (node (lf 1270064574820999186) (lf 68723570810925) (lf 123710025162959) (lf 3309875)) (node (lf 56628540153895) (lf 869299194305118384) (lf 15638257893) (lf 3309935)) (node (lf 7449485359) (lf 14832738445) (lf 67076786634802) (lf 125357211287616)))) (node (node (node (node (lf 4630814725) (lf 138553901154406) (lf 4630814725) (lf 4630814725)) (lf 26941055115281) (lf 1712209) (lf 16577781943)) (node (lf 10403094675) (lf 9076653869361651925142) (lf 14832853147) (lf 3326217)) (node (lf 1318945) (lf 139100905971885) (lf 123709957996704) (lf 3211591)) (node (lf 22542605918217) (lf 1468229558850871302) (lf 1639370194458083372) (lf 123155772080156))) (node (node (lf 2617434119) (lf 106114751733905) (lf 15101206673) (lf 16980599003)) (node (lf 99516339626117) (lf 1116994424628740264) (lf 12839492374438441746460) (lf 3195163)) (node (lf 123156108116112) (lf 11732696719620923932718) (lf 1062977070778040516) (lf 3162451)) (node (lf 8560118009301034123400) (lf 127556637982856) (lf 1648378493358686254) (lf 2080894))) (node (node (lf 2751602697) (lf 12550824083) (lf 14765670548) (lf 139105000063164)) (node (lf 100065692762246) (lf 35738222026781) (lf 53332690034775) (lf 3260715)) (node (lf 125906229469349) (lf 35738289143840) (lf 9076870068535266394310) (lf 3195235)) (node (lf 11879686309) (lf 6241755205) (lf 130857723298000) (lf 138550545711156))) (node (node (lf 95667176464518) (lf 846776247694688404) (lf 135804653068439) (lf 1148553160883421374)) (node (lf 120409073885339) (lf 95509714830349899919622172) (lf 140202699579599) (lf 3277117)) (node (lf 56628540137479) (lf 869298094524989600) (lf 15638257833) (lf 3219847)) (node (lf 4228243471) (lf 5436465223) (lf 2023603) (lf 139650862661696))))) (node (node (node (node (node (lf 141838207991812) (lf 138552827412566) (lf 141838207991812) (lf 141838207991812)) (lf 16040468655) (lf 5302181903) (lf 1859763)) (node (lf 2951695233922430500872) (lf 34638307581975) (lf 1108007568553853078) (lf 3227907)) (node (lf 51131384569883) (lf 139101174472891) (lf 53332690051105) (lf 3277119)) (node (lf 96218610196615) (lf 13758931077) (lf 15638241449) (lf 117657408552976))) (node (node (lf 10000375941) (lf 11215908654132681342992) (lf 15101206735) (lf 16712122552)) (node (lf 1946329107) (lf 101717107974313) (lf 1810525) (lf 3162383)) (node (lf 53330676293661) (lf 9298010295745849426076) (lf 15504023779) (lf 3195211)) (node (lf 468400752277372936) (lf 14430036103) (lf 16980484301) (lf 139648446742556))) (node (node (lf 13355786375) (lf 3691421747) (lf 1761491) (lf 2072701)) (node (lf 1237015) (lf 4094124083) (lf 14832853149) (lf 3195173)) (node (lf 55528894308389) (lf 106115691372719) (lf 1892455) (lf 3178845)) (node (lf 163831125229612) (lf 745551) (lf 17114718415) (lf 123156577386536))) (node (node (lf 9731907717) (lf 33538661720085) (lf 52232641470535) (lf 69827243663423)) (node (lf 2214764553) (lf 35738221977645) (lf 69825364451415) (lf 3244337)) (node (lf 1026915284316102788) (lf 106115691389105) (lf 9076870067985174806694) (lf 3260781)) (node (lf 15906218149) (lf 14027432133) (lf 129757943038128) (lf 125356540198966)))) (node (node (node (node (lf 9798992004) (lf 136354475212896) (lf 9798992004) (lf 9798992004)) (lf 16040583343) (lf 14027448519) (lf 16712130791)) (node (lf 1543675923) (lf 34088551759894) (lf 6241869851) (lf 3318163)) (node (lf 51129237020685) (lf 106115557138605) (lf 53332622835744) (lf 3178821)) (node (lf 100617059360903) (lf 15369609413) (lf 16712016041) (lf 139647641436176))) (node (node (lf 7231862348606289805445) (lf 12953460911) (lf 15101206733) (lf 8523849851)) (node (lf 3557007381) (lf 136901614297257) (lf 68725987057741) (lf 3227925)) (node (lf 53330676293649) (lf 35738356211759) (lf 59930162520101) (lf 3342667)) (node (lf 97318121808009) (lf 1035945575865442438) (lf 139104127590573) (lf 1572928))) (node (node (lf 13355901063) (lf 3691405331) (lf 14430134419) (lf 68727664902236)) (node (lf 5838659591) (lf 4501284810151336230938) (lf 123709890863261) (lf 3227943)) (node (lf 55528357404677) (lf 140200551833775) (lf 56631493189671) (lf 3293533)) (node (lf 12483674284) (lf 1794255) (lf 140203773255855) (lf 139649252048936))) (node (node (lf 42333143965709) (lf 32988905898004) (lf 51682885648454) (lf 69827176415294)) (node (lf 2147663880) (lf 68723839311917) (lf 12913288357382577635406) (lf 3195187)) (node (lf 30239724216359) (lf 106115557105825) (lf 66527500754985) (lf 3211631)) (node (lf 1433647) (lf 14832738501) (lf 811091) (lf 139650191573046)))) (node (node (node (node (lf 2483134469) (lf 138553766936676) (lf 2483134469) (lf 2483134469)) (lf 26941189333009) (lf 16040714439) (lf 17114783959)) (node (lf 3422740499) (lf 105015642742935) (lf 4501428942933745877018) (lf 3211529)) (node (lf 3394345040695296950284) (lf 139101174472877) (lf 123709958095056) (lf 3293509)) (node (lf 1035923583082487942) (lf 56630687948871) (lf 59930162339885) (lf 100066027552796))) (node (node (lf 4764803079) (lf 106114751766673) (lf 1843409) (lf 8523833403)) (node (lf 99516339626131) (lf 136902151184553) (lf 12839366271999406604316) (lf 3277079)) (node (lf 123708011454621) (lf 69823216672815) (lf 486445941139210276) (lf 3260753)) (node (lf 8560118009301034123428) (lf 127557309087940) (lf 69826438291503) (lf 1884262))) (node (node (lf 2751537159) (lf 12148170899) (lf 14161584277) (lf 139105067180253)) (node (lf 10256777044238822162438) (lf 9224227824150620029082) (lf 139103053652125) (lf 3162411)) (node (lf 95119098552453) (lf 35738356260913) (lf 468430992672604198) (lf 3244383)) (node (lf 4094009381) (lf 6241787981) (lf 16040960177) (lf 125356405981236))) (node (node (lf 918820095555379332) (lf 846777897163571364) (lf 122609976631447) (lf 1148555360443678910)) (node (lf 1270064576834273307) (lf 68723570810909) (lf 140202833862871) (lf 3178813)) (node (lf 56627600613383) (lf 869299194305118368) (lf 1908967) (lf 3342703)) (node (lf 4228243495) (lf 15906480269) (lf 2056439) (lf 126456722931776)))) (node (node (node (node (lf 2508919334607006007301) (lf 139653412798566) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 35737416605713) (lf 53331750412305) (lf 16577650871)) (node (lf 12013707411) (lf 9076626847213796245654) (lf 14967070931) (lf 3178765)) (node (lf 2214830097) (lf 139100905971869) (lf 123709823778976) (lf 3227975)) (node (lf 26940786663433) (lf 14430101703) (lf 1639378441399271468) (lf 125354795368476))) (node (node (lf 4764917767) (lf 12953460905) (lf 1728595) (lf 16980598971)) (node (lf 10537312389) (lf 1116998273120780456) (lf 15101305051) (lf 3244315)) (node (lf 1351717) (lf 11732696719620923899950) (lf 1062977070778040484) (lf 3227987)) (node (lf 8560118009301034107016) (lf 127557309087880) (lf 1648386740299874350) (lf 98967321215016))) (node (node (lf 9740061023700435124228) (lf 837769598330101906) (lf 14094467220) (lf 139104999932092)) (node (lf 117657878806662) (lf 68723839311931) (lf 69825498701915) (lf 3309867)) (node (lf 125905424130181) (lf 35738289045536) (lf 9076870068535266394278) (lf 3228003)) (node (lf 12685025453) (lf 7315497029) (lf 130857723297968) (lf 139650057355316))) (node (node (lf 113259362508934) (lf 846777897163456660) (lf 1108007568553951430) (lf 9408965512754617893054)) (node (lf 102265051635858) (lf 95509714816837451367415836) (lf 1008928926708973774) (lf 3309885)) (node (lf 10846928735012546469894) (lf 1613893) (lf 16712016101) (lf 3309947)) (node (lf 7449600047) (lf 6376005711) (lf 2056419) (lf 123159664394326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x209e1cb84e108dd 0xa6614c85fd0541 0x9fa150c2530539 0x19ba05ec0bd02b6) (w 0xd2c0e748298c5e 0x17ac3374345868a 0x185c27e847e9057 0x15c02d8006905b)) (q (w 0xcdc0b78288905f 0x1b1436d8153038e 0x1a0434386830d12 0x181c2af4831800e) (w 0x180433a48338bfa 0x17b414548358bf6 0x20e62f98470906f 0x196c41dc60108b9))) (q (q (w 0x20fe123828a907b 0x120a420c63b0cb5 0x18bc32948438c2e 0x9f40d88278908b) (w 0x12042fd8486908f 0x121e27a839f0903 0x30c424c38b08bd 0xba4057826a9097)) (q (w 0x1b42427c5f3109b 0x16843eb46d18ee6 0x148c2a948518fba 0x215631d865e90a7) (w 0x210242bc5890c55 0x1df439348598b42 0x1d343b9876690b7 0x217621b85168ecf)))) (q (q (q (w 0x19da42fc31310a9 0x187431d83490b82 0x1eb43db87bb0f7a 0x218e2c7862a90c3) (w 0x21961c485a10a79 0x19aa433c3a50909 0x21ae23788698bd6 0x1972436c38308b5)) (q (w 0xe9c240486f8c76 0x21ce198866e90e3 0x202a43ac2b510c5 0x1df435e48778ad6) (w 0x21e62fe82788d7b 0x7e60fe81f90511 0xdf20fec38308c5 0x10dc28f487b847e))) (q (q (w 0x21fe123826c90fb 0x17b4124866b0681 0x163c30986289103 0x220e2d086628b1f) (w 0x1cb2347c68f0d71 0x71c1e486df0eb6 0x22160c5829e8d73 0x9e2443c6130c4d)) (q (w 0x222e05d888984ae 0x101e203840b10d5 0x3a205c23f06e9 0xc4c32f486b874e) (w 0x129c16c865e911b 0x1b8208ac117022a 0x1172370c1c70d26 0x186414e488f888e))))) (q (q (q (q (w 0x5541a283749123 0x17c429a48938626 0x225e18f865e912b 0x73a44cc5a9039d) (w 0x135422e489b8c7e 0x1aee34986ba913b 0x135e26b85a70cc5 0xe0c26980b908c5)) (q (w 0x22860c28298913f 0x1182451c34d039d 0x5741c4827d0c12 0x229e2c88662914b) (w 0x19ba454c4cb0a31 0x1b7c0e348ab8c6a 0x22b630686268dbf 0x1742457c4cb10a9))) (q (q (w 0xfc42ee48b1882e 0x114407d84a49167 0x16a411a85e6916b 0x22e62fb865e916f) (w 0xa7a45dc82b08e1 0x8fc0de48bd8c3e 0x194a460c58d117f 0x9aa461c4b305ee)) (q (w 0x126c30548c5848e 0x232626981fc918f 0x232e20e80530781 0x1502466c3310511) (w 0x10c41e048cf8712 0x91c14448d18706 0x23562f6865291a7 0xa2246bc5f304d5)))) (q (q (q (w 0x216c3b748d98652 0x21ca46dc5bd0792 0x18ec33a48dd8bda 0x23863bc868691bf) (w 0x73a471c0070db6 0x1ca2472c30b063a 0x23861e4800711c2 0x9a2473c2f10ca5)) (q (w 0x17a429948e9848e 0x23b6129827a91d7 0x6fa477c4e308dd 0x18fc305406580ca) (w 0xc840e7425d84ba 0x1a4c348430d861a 0x1a7c3bd87248d23 0x2222349c0750792))) (q (q (w 0x18b433740b7816e 0x51c0d148898652 0x23ce12c81ce91e3 0xdda47ac33111a5) (w 0xb641bc48f78686 0x17940f085dc91f3 0x23f62ee85b111f7 0x11d247fc643039d)) (q (w 0x1892480c4e301a2 0x1074288460f8c1e 0x1a2434380069207 0x8241018374920b) (w 0x17941f585b0920f 0xb6432949098bbe 0x243602e80ee9217 0x3aa487c6e10eed)))))) (q (q (q (q (q (w 0xf7c3274911818e 0x644479829c9227 0x245e1298276922b 0x245412c82d50c15) (w 0x19b216ac191039e 0x238c0e349198652 0x1b6e36d81c691c7 0x14c248dc5f10511)) (q (w 0x1ca41e4491d8bd2 0x247e18181ce8e53 0xc2618d8309039d 0x20ba18dc1e304f1) (w 0x14fa343c6890d0e 0x48c3cc46898b5e 0x17b4337482f825a 0x1a0c34080069243))) (q (q (w 0x1a0e091850c8d03 0x11d2491c0d108e5 0x3340774925818e 0xb5e12c82d6924f) (w 0x19da494c0a501d5 0xab43f1492b8c76 0xcb4487492d8fe2 0x19ac33781ff0b7a)) (q (w 0x24be123828c921f 0x24c623985f30519 0x18a2499c3930a81 0x2c407849358552) (w 0x24e646a826a926f 0x230a49dc24504d5 0x91414e48c38c5e 0x24fe1c98462927b)))) (q (q (q (w 0x2506225825b0c15 0x108a4a1c0d11261 0x120a4a2c75b0e72 0x216c3aa4947888e) (w 0x247a42dc4ef0792 0x78c192491f861e 0x252e1bf84629293 0x117a4a6c4cd0f4d)) (q (w 0x4841b0494f888e 0x17c4299495185e2 0x177a4aac26d12a7 0x154a4abc5e507d6) (w 0xee24acc4730bde 0x174c0f6495b8872 0x72c1a8495d8472 0x2406f495f8392))) (q (q (w 0x13d423f400b8016 0x364227848492c3 0x36400749638c3e 0xd2427b867892cb) (w 0xc540e749678c3e 0x1df43884305860a 0x9da388c733062b 0x25a60e5825502ce)) (q (w 0xa7a4b5c13706f9 0x1ae24b6c04f00a2 0xdea4b7c5b50b6e 0xd1c1824971845e) (w 0x23da4b9c37b06fa 0x8e411781cf060a 0x10bc28f48f792e6 0x10b427a851c92e7))))) (q (q (q (q (w 0x13c4261851892eb 0x16cc1ca85668987 0x5b4063829e8a33 0x9e4168894892ef) (w 0x8e40e7494984f6 0xddc1be8343068e 0x25ee0c8829a92f3 0x25f630c83490535)) (q (w 0x9fa4bfc37f0a69 0x19724c0c0210046 0x10dc2f249838b42 0x1a4400349858b02) (w 0x261e27884808d23 0x15cc4c4c61b0ac5 0x8bc48f498b8a4e 0x263e0c9829e931b))) (q (q (w 0xdf41bd8347123d 0xd4616883509323 0xa6a451c34f1145 0xd3c33b8993841a) (w 0xa7a4cac6190c76 0x265e12982a10412 0x26662fb863f039e 0x25ea4cdc5230aa9)) (q (w 0x265c1a8497b8c3a 0xc6c13d43518542 0x267629185568637 0xd46129835104f1) (w 0x267e1a486190541 0x2656129899511c9 0x59a4d0c8ff0ced 0x9ec22f89a38712)))) (q (q (q (w 0x10dc2bb83be934b 0x26a6265845c934f 0x26ae18b8307039d 0x26b60e481cd064d) (w 0x269a4d7c62f0cd9 0x172447f49a78752 0x25e24d8c67d0cf2 0xdf24c6c991131a)) (q (w 0x150a4c8c30f0472 0x19f24d9c65b0bfe 0x189233dc67b0bee 0x184c49a467d8c22) (w 0x267e152899e926b 0x24522c7c2af0b1d 0x13a420349158c3a 0xb5630e82d4880f))) (q (q (w 0x1a440c2471101 0x1a14003468d8d1a 0x1e34580068d0b 0x71a345c6d7038d) (w 0x1b740e346d78db2 0x1b663788250838f 0x94236ec6f304a1 0x1bd412846ef8dde)) (q (w 0x1bc639283c884a3 0xf22379c7270791 0x1cb41e446f58e56 0xf2639783c88e4b) (w 0x1112393c7430889 0x1d04222472b8e7e 0x1cbe3a284448e5b 0x1492222c73d0889))))))) (q (q (q (q (q (q (w 0x1d74292473d8ebe 0x18e63bf86388a4b 0x1a9a381c77b0e05 0x1dec35946a78ef6) (w 0x1b2e3bd86ca8d67 0x1d4a38dc77b0e35 0x1dec3b6473f8ef6 0x1a2e3bd868a8e83)) (q (w 0x1112378c77b0de1 0x1df435044458ef6 0x1ab63be86ac8d43 0x1be2363c77d0d8d) (w 0x1df43a446f98efa 0x1d163be87628e87 0x1b5a342c77d0d09 0x1df437746d78efa))) (q (q (w 0x1bce3be86f28ddf 0x1a62292c77d0a49 0x1de435746998ef2 0x1b263bc86c88d5f) (w 0x1c4a367c7790d9d 0x1de438f47138ef2 0x1b663bc86d88e3f 0x1cf2395c7790e55)) (q (w 0x1dcc38a473d8ef2 0x1a8e3b986a28e2b 0x1cda374c7730dd1 0x1dcc00347378ee6) (w 0x71e3b981c6800f 0x1a6a37ac7730de9 0x1d6c38b469b8eb6 0x1c863ad87208e2f)))) (q (q (q (w 0x1d3a39cc75b0e71 0x1d6c3ac47498eb6 0x1a363ad868c8e9f 0x1c9a392c75b0e49) (w 0x1c3438547278eb6 0x1b5638686d48e17 0x1c0234ec70d0d39 0x1c3435247018e1a)) (q (w 0x1b0e38686c28d4b 0xa62376c70d0dd9 0xac4449470d922a 0x1d662f8826c8ea7) (w 0xf423adc14712a9 0x14da3aec8350b8e 0x2254134475f828e 0x13e41e84763828e))) (q (q (w 0x11242d3875d0edb 0x1d76265845d107a 0x118c225838b001d 0x238a3b9c4cb08ba) (w 0x5143bcc24b0492 0xf023bdc26f04d6 0x1df621b85810712 0x160421b838d0781)) (q (w 0x20d630e85628eff 0x197a3b6c4f30ed9 0xc9413c483d83d2 0xc9630186430636) (w 0xd82321c8a31121 0x16341df489385d2 0xf7c35c4895886e 0x2456299853503aa))))) (q (q (q (q (w 0x94c4aac15b04f5 0xbac1788794936b 0x26e62168516936f 0xd1c1bd49bb89f2) (w 0x26fe1bf8460937b 0x9544e0c02904ed 0x17a4327496992d2 0x78444d49c38a66)) (q (w 0x238a44dc6630cbe 0x19e24e2c17102ee 0x79c0b349c78c76 0x180c13b82790052) (w 0x9e24e4c6630cbe 0x73a4b4c25512d2 0x241211bc237045a 0x50c36f49cb8192))) (q (q (w 0xcdc14383350346 0x22ae26f88aa939b 0x3c24e7c6010909 0x5d44cd49d1815a) (w 0x3bc14381a693a7 0x275e06488e093ab 0x19bc253862d0cbd 0x8dc3c249d98a16)) (q (w 0x32434689cc846f 0x2754075805b00ae 0x35c00386b6939b 0x1e14099879693b7) (w 0x277e127828a93bb 0x5bc36d49e18192 0x279615287ac93c7 0x14324f3c11d06ee)))) (q (q (q (w 0x25dc07549e989be 0x185c4e349778346 0xcec0e2833e93d7 0x1eb41a487bc8677) (w 0x27b61528916867f 0x197a4f7c5f30515 0x71c37e49f18c7e 0x1ac24fac2ff13e7)) (q (w 0x12ac4f449f7800e 0x14cc0a4838093d3 0x2944bb49f98a62 0xa9448b8279027e) (w 0x27e24bbc61f04a6 0x29c08b49fb8bd2 0x27fe060845c93fb 0x3a500c44709aa))) (q (q (w 0x29c0754a038186 0x1a1c36d4a058192 0xd7c195832f13aa 0x1a1e502836105da) (w 0x155a503c1db13e9 0x282e2918a0982ea 0x20b2506c3a30771 0x1344436482d873e)) (q (w 0x2846053868c941f 0xa32509c5ed0511 0x48c3c84a1582e6 0x2866152829c942f) (w 0xa344e5c0cd1395 0x93c05a80ec9437 0x6940a48a1b0506 0xe943d042838d5e)))))) (q (q (q (q (q (w 0x3c06388708d5f 0x29405d80c301d6 0x95c305487188ba 0x207c06e863b0a52) (w 0x11fc24183a5074e 0x1bdc17d4a1d888e 0x28861648a1f8d16 0x66c36d82830511)) (q (w 0x17a431985330342 0x71c3834a238bda 0x289e1628a25867a 0x288632a8a210c9d) (w 0x2114329863110b5 0x1b7c162866c9453 0xe02515c72510b6 0x6a4516c53700b6))) (q (q (w 0x28c612685f4945f 0xb94519c6330ca5 0x28de30b867e946b 0x19b251cc0db12c9) (w 0x19c251dc1f303ea 0x178a51ec1f303ea 0xd144f54a3f8b66 0xafa520c86f0b52)) (q (w 0x290e13f827d04a6 0x15c077803d0349 0x167c3a286e4948b 0x7541ec8a47844e) (w 0x1bc43b0859e9493 0x29360ea83d91497 0x285a527c05b0349 0x28043c84a519402)))) (q (q (q (w 0x294652887ba9403 0x28ea525c1d51495 0x284e0f981f11426 0x89c529c68b0dc5) (w 0x295e00d853694ab 0x296621186f10e61 0x296e30d83a508fd 0xf5429885230f6e)) (q (w 0x137c2238a4d14b2 0x167a526c3ff09b6 0x185c50e4a5d83aa 0x29744fc85230f7a) (w 0x108c39983150e8a 0x3c252fc3ff09b6 0x2974052813f145a 0xc543a28279122e))) (q (q (w 0x297c3998253054a 0x28b618983ff0846 0x9f42fe82531439 0x4fc0d080f1014a) (w 0xf6429885370a46 0x136c5268a2d07aa 0xe7c1e84a1d8626 0x117424084c5145b)) (q (w 0x1c62526c447141e 0x6c52fc3810d22 0x94c152827894c3 0x2940638a4c94c7) (w 0x174526c0f101de 0x143426d8a1d14cb 0x6845264a1d8a22 0x29641ea83d90a6e))))) (q (q (q (q (w 0xffc26d84df14ca 0x29962e088de949b 0x299e3f487ef0c36 0x187c3de8a650f6d) (w 0x29744fc852314ce 0x108c39983150e8a 0x251a532c3ff09b6 0x299c077861f018e)) (q (w 0x14c429b85230342 0x136c53283d507b2 0x3bc0cf828c94cb 0x29ae00d80f094d3) (w 0x1a140a4805b0a6e 0x17c453480c9019a 0xc543a28a5d13f2 0x13ba536c4230e66))) (q (q (w 0x334537c6850eaa 0x17c40a48a690192 0xf541ec85310a6e 0xffc5328a6d078a) (w 0x29c630b894694cb 0x88407787fd018e 0x28745268a6500ba 0x294428684db0a22)) (q (w 0x290652087ee943b 0x291406b86bb0791 0x29360c888e48d77 0x299616586d90db5) (w 0x2392526ca4d103d 0x16f43364a73841a 0xdd418789b094eb 0x155a53bc2a50692)))) (q (q (q (w 0x212c51c4a798be2 0x1eea53dc447128e 0x1bb41e44a1d943a 0x28ec0e98593044e) (w 0x211426f84e50c9e 0x27941b94a7d8c5e 0x1ebc4f2c33f0622 0x29fe096811d142e)) (q (w 0x2a060f981f1051d 0x384066801f1209 0x1cc296852f01ca 0xb1c35085f50516) (w 0x29544f086e50dce 0x7e0ea8a27044e 0x33400381490349 0x278414786fd01ca))) (q (q (w 0x7140f981f105f6 0x28a43188491003e 0x1ce0ea859310b6 0x288c0cd81f30511) (w 0x193c4e181d30bda 0x2784222452d8caa 0x18cc329801f144e 0x7541138a550dc6)) (q (w 0x241437d401f8b26 0x694329814905f6 0xa2407280cd0bda 0x7cc0f889e1051e) (w 0xf1c00f86fb838a 0x29fc29681d500e6 0x48c096812b14fa 0x2962039c21304c2)))))))) (q (q (q (q (q (q (q (w 0x164c26f851107fe 0x2d2296c62f0c9e 0x35c00086b905ca 0x1bc437a86ab0d6e) (w 0x17407880ef011e 0x14441ff82610a5a 0x21140e98a3b09be 0x14b6317864f0b26)) (q (w 0x84c1ab8a3f0cd9 0x148c2fa43578c5e 0x28ac12686ab8b7a 0x1cb439287750d72) (w 0x3c4077808f0dea 0x14b41ab8a7d00ba 0x28ec0e985910b26 0x18bc42284df0c9e))) (q (q (w 0xd5e28883ff083a 0x1654296c1d30ca9 0x288e16f8a328d6f 0x1ce432785930845) (w 0x89c52a86eb0c66 0x28ae28883ff0d6e 0x108c39986ef0be9 0x3bc0d2808f0a5e)) (q (w 0xbea377c26101e2 0x1be4342807113fa 0x15c21187330d42 0x1cd421146a180b6) (w 0x3240a480cd120a 0x1a8407781a50dde 0x18c424884950c9e 0xffc130885b1452)))) (q (q (q (w 0x247432746ef8a22 0x1bba48ec59307aa 0x1adc51581c503e2 0x1bbe0398511123a) (w 0x24741ff89450dbd 0x108a4a2ca230a22 0x8544a247118e22 0x1bbe03986b70dde)) (q (w 0x2d2297c52f0be9 0x186c4a3494593ee 0x216a4fbca71103e 0x27dc29185f50922) (w 0x136c3198653058e 0x1b7429749f7818e 0x2b448280cd148a 0x1244514864f05f6))) (q (q (w 0x1d3c37b84ef0c62 0x1b7c34581c70db6 0x3bc047826113ee 0x174110821701e2) (w 0xffc1ab891d0dde 0x287435b80730a22 0x28f41628a5480e7 0x290a1abc8451052)) (q (w 0xf1c00f46dd827e 0x288437587390846 0x1bea00fc6b7044e 0x4b4091801f0d6e) (w 0xd5c53f891d0256 0x1434285812d0256 0x98450e86b700e6 0x299c3f6401f8426))))) (q (q (q (q (w 0xd5e01f855680e7 0x1ade0fa81f11335 0x93434280cd14d1 0x1bae1138a550dca) (w 0x9fa377c5230a65 0x154a37dc2a5123e 0x29aa3a7c4030812 0x23c34849f780b6)) (q (w 0x6840a480f101de 0xc4c18887a493fb 0x28861898a62943b 0x1b9a1abc03d06ad) (w 0x28043dd4a2b920a 0x17c452485329403 0x3bc5348a810342 0x299e1ea8380947f))) (q (q (w 0x26262bb83a51311 0x17042f24a6b903e 0x29fe291853094fb 0x293a52bc14914ad) (w 0x1d843b5868113fa 0x1fec472827c93fb 0x299a37dc2530df6 0xc4c48b4a4f862a)) (q (w 0x29437d4a83854a 0xf1421146fb81e2 0x13f41e84a85878e 0x21bc520849907e6) (w 0x1f843f7831310aa 0xd241ba4a418fda 0x1bcc25880b4950f 0x23c11386e50d5a)))) (q (q (q (w 0x1bec07780f103de 0x4fc0e881a10292 0xf8429b46ad84c2 0x29c25d46fb87ba) (w 0x1bd4482874d1513 0xce43364a8b8e52 0x28ec11385bd0386 0x17a438386ed0eea)) (q (w 0x14cc37a83c90e4a 0x1ab437d8a4b0dde 0x1ab627284890a0e 0x2141f1810f0d25) (w 0x23c0a489db0072 0xe437d86ba8073 0x87407780f1011e 0x122427286ad00ba))) (q (q (w 0x111201cc5070a0a 0x12ea049c48b0126 0x148c2de83c3078e 0x1d0407680930bea) (w 0x1a4e15287ae888b 0xb2c22280c70542 0x1d0c337866b0652 0x295437286e30c6e)) (q (w 0x187c0e881a1044e 0x75452342a1947a 0x187c349829a8597 0x264342444584a6) (w 0x89c52a86e5059a 0x1a4e18a8380859b 0xb340e183390e0a 0x16c02b80e701ca)))))) (q (q (q (q (q (w 0xca4222816d034a 0x17c42f485ef0cde 0x1bec16585330a6e 0x28f4091812b0542) (w 0x299420086aa81cf 0x1d04049866f0cd6 0x3c43718637011e 0x6841138a5501de)) (q (w 0x24e51e826103a2 0x10042de8a4f0edd 0x14dc2f489f70cd6 0x292404986ef0a66) (w 0x223a049c50f147a 0x17407882a1814a 0x3340648684859b 0x89c07786e5088b))) (q (q (w 0x1aae0e881a10292 0x17c44fb89d714d1 0x1bec52585330a6e 0x43c03a46ad948a) (w 0x1a7c03d808507c6 0x32434286810d52 0x1aac07780f1019a 0x1ab40e881a10292)) (q (w 0x141c282848909ca 0x684141828e810b 0x74411386e70336 0x52411386e5088a) (w 0x1a4c3b7410f83a2 0x1c541c042278b7a 0x89c1e384bb0e9a 0xa340cf80ed14ae)))) (q (q (q (w 0x39414381a4844f 0x17a4337866b044e 0x1bbc29985370be2 0x4ac08786fb0596) (w 0x16f2072ca130246 0x241433587710802 0x291406485e913ee 0x28fc37785330a6e)) (q (w 0x43e5098a490d56 0xc4c4ec832913cd 0x39407387ed0fc2 0x7c283850904c2) (w 0xe601c87ac81cb 0xe601c8a130109 0x216287810f0125 0x24e13e86030cbd))) (q (q (w 0x129c16640e78626 0x39400f8039010a 0x2161f08a4a8073 0x71c25886b10169) (w 0xb641ae832d0d72 0x3c4052808f1486 0x4fc0d0814901de 0x4b41aa819904c2)) (q (w 0x1394244821b042a 0xcb43b78a7481cb 0x1bbc2f486b90de6 0x21407286fb0a66) (w 0x85400f848909ca 0x1daa072c0390436 0x89e52e810f8dc2 0x19aa05ac4ab0169))))) (q (q (q (q (w 0x1ae420089f90bd2 0x1b843588719016a 0xd741968227038e 0x2940478a4305b2) (w 0x6840a480ef01e2 0xd540cc8261027e 0x143c1eb821b042a 0xcb44554283825a)) (q (w 0x243a042c227010a 0x21429986ef0bd2 0x17a41138532810b 0x1004338866b065a) (w 0x143c14183d7010a 0x854096801f01ca 0x19ba01cc0390436 0x216a042c32d0c6e))) (q (q (w 0x12c44a240e58912 0x1c35880b50792 0x3c406480cd0d22 0x39c3dd40b581de) (w 0x68407880a50f5e 0x12ea073c4a7027e 0xe0405387130e96 0xa84075428394c2)) (q (w 0xcfc50c42a1894e 0x31c129861f0f5e 0x14d2150c2a11482 0x3ac2f8824f14c2) (w 0xb2e37d8a4514d2 0x1dac16787010601 0x12340ea8a5d044e 0x1ab452b80ad091e)))) (q (q (q (w 0x7c407886fb016a 0xb2c0d28285050e 0x29745308536816b 0x1bec52289050eca) (w 0xa1607882cb0192 0x2b452e87670975 0x2d41e3828514ae 0x2d637d826101e2)) (q (w 0x7cc19e81c30dd5 0x297429985f10512 0x67c00389fd0e0e 0x32405a805b00ba) (w 0xa8452286fb0596 0x7c01c8a5101ce 0x294253888e816b 0xa16291835681cf))) (q (q (w 0x68407880e7003d 0x392150c0b5025a 0x297429b40e58df6 0x1ccc18a87450702) (w 0x1bec072850f0846 0xb2e077805b01cb 0x1da44fe87491511 0xf1c141853714ba)) (q (w 0x3ac02d819f0596 0xb2e37d8a4501de 0x2974166c6ef0305 0x1a44342876b0d9a) (w 0xc060d280f1011e 0x15dc1d2843b0775 0x29aa1f1c81f0f1e 0x196c2ff863b149a))))))) (q (q (q (q (q (q (w 0xb641ae44458cc6 0x27ac32f8329091f 0x14dc1bf83e30c76 0x1cc3dd84450b22) (w 0x129c26d8403133a 0x24ac53982a280e7 0x197c16c835d0652 0x14dc1bf83e30c76)) (q (w 0x94c3dd84450b22 0xff44ce87ad0c3e 0x67c07280730a1e 0x2914253830100a6) (w 0x85416580c70df6 0x60a039c12d0442 0x297429187610d96 0x27dc0d285370a6a))) (q (q (w 0x291437d807300b6 0x4b401c801f0542 0x1b6a039c0b5042a 0x9fc16c835d0656) (w 0x32406680a5120a 0x6840a480ef01e2 0x39610d8215027e 0x1dac52e8a5f0a6d)) (q (w 0x143a150c6fb0d22 0x12ec1e3848914da 0x2b452e87690e92 0x16c4fb80f10a6e) (w 0x1bec16580c90542 0xa0415f80e5148a 0xe400f819900e6 0x2d4110812d06aa)))) (q (q (q (w 0x143c200866a8073 0xcb41ae407389ca 0x39622389fe816b 0x2862150c6490a5d) (w 0x23c4a242cb84a6 0xf8e07287908603 0xe4222c4a70966 0x16a40b3401f803e)) (q (w 0x141602b89268073 0x29ea00fc01f0f69 0x640d245098c3e 0x192602d868c8a5f) (w 0x290a296c1d50a59 0xb32349c7a70182 0x50c0ed81a3148a 0x1c1438386d70da2))) (q (q (w 0x167c4fd8072859b 0xbfc25584b10e4a 0x1b7c37b870f0ec2 0xb1416683410d16) (w 0x1c62166c35f06c2 0x1bbc51781830daa 0x76c0d186fb148a 0xb361b082cd0286)) (q (w 0x1a7e0a4805b0351 0x1aae2448a850a1d 0xf0c1eb84ef0a1d 0x1cdc3a486ab0976) (w 0x1bdc37e86ff0e7e 0x18ec08a46ad85fe 0x207c2238866822b 0x1eb430f87bb022a))))) (q (q (q (q (w 0x266c08881071222 0x69c02e86ad0226 0x7040ff833303ee 0xd841af82c504c2) (w 0x41e1308445059a 0x324088c19d0519 0x1c3c3468a2f049e 0xbbc34f868b0dbe)) (q (w 0xa0a089c4af0c9a 0xc5407587330d56 0x14dc37d8a2f050e 0x1a7c0a181db0346) (w 0x1a1c35641158a0a 0xcc402e8113022a 0x41c28289d5065e 0xd841af82c504c2))) (q (q (w 0xf41804107803e 0x44e0d380ef01e2 0x159208ac61f0595 0xf8a0e0c6170b82) (w 0x10541e84283894e 0x18f4143c485128e 0xe0c32f84470bee 0x31c3dd844708b6)) (q (w 0xb2e44780a501d6 0x1ebc16583130f75 0x41e08384a7088a 0x3c40d480a50db9) (w 0x41c09182828597 0xa0e194866e820f 0x143426d844710e1 0xb2e0cc82ca859b)))) (q (q (q (w 0x1fba166c1070599 0x1a1426f80c914e2 0xc5606384db0de6 0x278a222c13f0a6d) (w 0x17451481a705f2 0x281448287350846 0x144428683ff0a0a 0x1ec04146ab946a)) (q (w 0x20e121878480f7 0xb36166812307c5 0x290a1f1c4e50cdd 0x29c406380eb014a) (w 0x7dc0d1813f0d26 0xb6417786d70666 0x6641b0835f1446 0x7c3d7850d09b6))) (q (q (w 0xffc48e84230e66 0x1a4e08385110a1a 0x1a82356c2f106c1 0x28a437982f9092a) (w 0x9843498a350d5a 0x1742118733003e 0x144428683ff123a 0xb641654693820e)) (q (w 0x247428683ff1452 0x41c00f86930a22 0x299c1ea87108d27 0x14dc0fb8a0687ab) (w 0x27d2350c2c50346 0x1cdc54284ef0666 0xbfc37b86fd0e7e 0xb141ff86a10286)))))) (q (q (q (q (q (w 0x1b3c343818285ff 0x14d40fb86db0a46 0x1cea343c35f0346 0xf6c03884230d4a) (w 0x3e400386c080e3 0x1c408b8095092a 0x4fc52180a501d6 0xf5417f82ed0d0e)) (q (w 0xb14165805700ba 0x9841b0835f05b2 0x14341ff869f0332 0x41c00f87af0a22) (w 0x18c427740078d26 0x60a038c8450ca6 0x1a140e282c513c2 0x14d42ca852305f6))) (q (q (w 0x1be434f81a31386 0x8dc4ee89e4812b 0xc5426f828f0f2e 0xbec16182c50de6) (w 0x98404a8143033a 0x17402b83550d3e 0xe940e040958df2 0x1fa43368a6b0aee)) (q (w 0x7ec0b7864b0a42 0x14d40b681f702e2 0x1bca0e0c1a31386 0xffc355833b13d2) (w 0x1bc211bc50d0a22 0x8dc10085bb13d2 0x1b5c0e0819d133a 0x25dc04a8a3505f2)))) (q (q (q (w 0x1e41cd807105b2 0x1b2c38d873f0e82 0x1ccc39887030d4e 0x15c02e83d50846) (w 0xd5428683ff0d3e 0x44a038c511123a 0x5bc03d407984c2 0x1ad439980d70846)) (q (w 0x28a408686850d52 0x69c01e808f00f2 0x1a7c03880ef01e2 0x144448e850d07fe) (w 0x29ac4f587ba80e3 0xca4290852302da 0x290414585f5051a 0x124424980eb0122))) (q (q (w 0x1a14379831509be 0xffc211873309b6 0x3244e68a6e80f3 0x674146828901c6) (w 0xf6429885370be2 0xf5402b8079078a 0x1e634f83ff00ba 0x1ee4bb83550f5a)) (q (w 0xc4c28480790fd9 0x1e61aa84db00f6 0x251a03dc6370cd9 0x3bc063827d0bfa) (w 0x6a409f80f1014a 0x5d430d881c812b 0xc4c28487ed128e 0x3bc0d380c7012a))))) (q (q (q (q (w 0x143403884db00f2 0x41c00f80070a22 0x7e26a8790800f 0x1c622f83ef09b1) (w 0x1e618e85a910dd 0x1c04ac12d0f5d 0x111c41683d081c7 0x1e4426384d30f7a)) (q (w 0x43600382cd0246 0x178c1bc85b31231 0x16443c1843b0486 0x474500862f0c9e) (w 0x2872089c12b0246 0x48c08982d9108a 0x41c00380e3021a 0x1da42ce40078f6a))) (q (q (w 0x1ddc2de40e38e4a 0x4362b887b4820f 0x17042af4007800e 0xb7c05a41138aee) (w 0x85410d86de816b 0x8de199835e8383 0xb2e2e281910abd 0xd2453b82391361)) (q (w 0x182422e42cd8c32 0x1e00387b085f7 0xd0217fc34706e9 0xcac1ae43158e0e) (w 0x164c327433b85be 0x85410d86b90683 0x18bc27284df06be 0xf564398a230662)))) (q (q (q (w 0x26921edc5ff0cfd 0x212c12b80bb0636 0xe9c06d84848927 0xe0c1dc44958c3e) (w 0x13ec02183d10862 0x185c416847f090a 0x21ca277c3a7088e 0x1c3dc45098c5e)) (q (w 0x14de04286b8800f 0x26c22ddc8dd0515 0xd144d0464b868a 0x14d2343c239045e) (w 0x30453146938a46 0x1dd42de46a18622 0x1a9e126828a8d4b 0x15b44e984050aad))) (q (q (w 0x255a354c1750a46 0x170434385770b82 0x1ab61c1845e8d57 0x19aa358c44714b5) (w 0x175c32e46b58b66 0x10a421883d08baf 0x1b0631f865c8d77 0x1972365c5c50ac9)) (q (w 0x12cc47346d18b52 0x139426f87288dbb 0x170c1d085648dcf 0x1bb6253850c8dd7) (w 0x144237cc56d1415 0x12cc28646fd8842 0x8e411781ce8dff 0x1c0e03c83448e03))))))))) (q (q (q (q (q (q (q (q (w 0x212a1eac62f07a9 0xe1c1e04707888e 0x1c4605d8a028e1f 0xefa2ddc3310b75) (w 0xeda389c0610876 0xd7a38ac3bf004a 0x2ec22f471b8662 0x1cee4e082788e6f)) (q (w 0x189239fc0430771 0x1d0e30887418b12 0x36c2404745800e 0x18bc335474b874e) (w 0x1e3e15986268ecf 0x216e2d384d11081 0x21c6060830904f1 0x1d1400389350fc5))) (q (q (w 0x189246ec0070b12 0x246600388e78c1a 0x112400783a307a1 0x1be440149278896) (w 0x1c74022839b0dd6 0xfec21486f3077e 0x3c1e889270062 0x112c22483830716)) (q (w 0x12a422e84630bf6 0x3041ea84a7095e 0x200431786dd0f36 0x1d143f888dd025a) (w 0x1d1440389191012 0x11721eac0070b12 0x17dc2fd865f04e2 0x9f236ec6250c56)))) (q (q (q (w 0x59c1db86eb88b2 0x17942d48659082e 0x212c2fe86dd0bce 0x1be621486250bf6) (w 0xf4437c821306bd 0x1b741988a0f098a 0x239c31288090bf6 0x1d143f8812d0332)) (q (w 0x162400383d511ba 0xacc31543d5800e 0x1c2c4800707aa 0x1cec01c8276800f) (w 0xe62fb85fd0cba 0x17d213bc6b706bd 0x1d3c28743d58922 0x1be6020839a8dbb))) (q (q (w 0xa223a2c0530371 0xa323a7c32f02f6 0x1a344e588dd82fa 0x154a48cc6df0db6) (w 0x1b74493c40107fa 0x87e10f83608dbb 0x11fa49ac1850535 0xbac328495789f6)) (q (w 0x268620a83ae92ef 0x118a4d2c6191255 0x168432d49c18996 0x26ac38089bc939b) (w 0x263a4eac979060e 0x1704343498f8c3a 0x168c2f346878c2a 0x2766011893293af))))) (q (q (q (q (w 0x27764c8834506ed 0x59a4d1c38b1345 0x14fa4f1c27b0636 0x83c4c949e58a4e) (w 0x279e22384849327 0x65a4d1c9a308c5 0x135442a49eb809a 0x101c20649f58632)) (q (w 0x10361c4845a880f 0x65a4fbc9a304f5 0x27ee14c89f98406 0x179a4fec4cb0cc5) (w 0x13742864a01886e 0x14b41b04a038952 0x13d44dc452d85de 0x281e21b851c940b))) (q (q (w 0x182a505c2b110f5 0xe2c22d4a198a4e 0x28a60918510943b 0x48c517c0af01d5) (w 0x290609680ea947f 0x290e05f838b08c5 0x157228dc43d0a35 0x170433a4a458742)) (q (w 0xb245184a478c2a 0x13e627c867a8593 0x51c3494a498b8e 0x29361c4845e9497) (w 0x198a527c1e702c9 0x186c4334a518632 0x295e18c865e90cf 0x296e05782f704d5)))) (q (q (q (w 0x287252ec3890a89 0x2132533c4470996 0xe7c242484d848e 0x29ae308848294d3) (w 0x239a536c2e906b9 0x13544474a6f8b12 0x15ee2bd860e94e3 0x1172307c24714b5)) (q (w 0x16cc2a9407180e2 0x11fc027848294e7 0x29de308844714eb 0x23d221ac43507a1) (w 0x138c2844a7b82ea 0x2a26174826a8a13 0xf02546c447141d 0x2945264a8f8852))) (q (q (w 0x2a4e11f85e69523 0x118a54ac4470819 0x112c22e4a978712 0x2a6e22388669533) (w 0x2932360c5a10d81 0xcc41ad4a9d8896 0x13cc32084a4953f 0x1044209867a9543)) (q (w 0x2a862248aa09547 0x116c552c6010cb5 0xa2a1f3c3e707d6 0x2a9e12383eb8662) (w 0x177a554c4290bc9 0x2312555c5e70826 0x135422d4aad814a 0x2ac61c483b6955f)))))) (q (q (q (q (q (w 0x2ace1cf84290b02 0xee255ac5cb0bbd 0x2a8c2f14ab78822 0x20b6223882c9547) (w 0x14f255cc44d0905 0x293c29e4abb8c0a 0x2af63028a4f8a82 0x7f255fc4370781)) (q (w 0x7ec2df41fd8992 0x2b0e265845a9583 0xa7a562c18d053d 0x1b3c0c14ac78c0e) (w 0x114407d80a28307 0x2b26153827881f7 0xa32565c2eb06b9 0x8ac2ef4acd9072))) (q (q (w 0x2b3e331830d0b8a 0xeba568c61d0535 0xedc1e08417008e 0x170430a856495a7) (w 0xcd419b86b895ab 0x2b66016816495af 0x154c2ab81fb02fd 0x10d6213843495b7)) (q (w 0xa2a4d2c8a31349 0x2b7e0688add9072 0x196c0f482d1039d 0x1de41354ae18cbe) (w 0x185c22689568ef3 0x2b8e17a865292af 0x2b962ff83190cb9 0x54a436c4c910d9)))) (q (q (q (w 0x1a3436480d5142a 0x195250ac6df0db6 0x2b9e17a826903b2 0x354146804108e5) (w 0x2bae1fe839c95d3 0x2bb619884e31175 0x2552154c2a9110d 0x36c44248878186)) (q (w 0xa9c1298886910b 0x25562c88532910f 0x29324c5c3a51315 0x21a42384aef888e) (w 0x2bc602e80f090d3 0x1704579c6151255 0x2bde37a872c95eb 0x19aa57cc155036d))) (q (q (w 0x215a57dc62f09c6 0x62436542b38566 0x124e22584928d97 0x25c257ec11f01e1) (w 0x27744c8891f068a 0x26462e38aa892e3 0x229a4eec157037d 0x2944a548a785b2)) (q (w 0x2aa62e489aa9297 0x12ea57fc4e30a19 0x4b42864b0187ae 0x132c43e4b0389c6) (w 0xff42f588ee960b 0x10742874b0780e6 0x11d428c88689613 0xa6414d80c70c0e))))) (q (q (q (q (w 0xd8228cc4e30c3a 0x104c2e84b0b825a 0x26a2586c5df0bce 0x2c460528b0f888e) (w 0x2c4e09b84cd10f9 0x29aa548c4471521 0xa9c4da4a6b888e 0x26762b5899c936b)) (q (w 0xa1258ac56b1335 0xfa41f34b178ad6 0x221630f888487cf 0xc92365c5790d95) (w 0x15ac37743258c76 0x2636152898c9633 0xd02355c6150d55 0x15b44e9434187ae))) (q (q (w 0x2c6e2b6869293a7 0x2b3a4fbc31b13ed 0x17e42b24acf8af2 0xf5c48e45618ac2) (w 0x15bc2b888148acb 0x2c760a3887e923b 0x284258fc1551505 0x20ec44b40ad815a)) (q (w 0x9b241dc4d50182 0x15c0d2489782a2 0x8ec2f34a1182ee 0x5d41464b218b52) (w 0x2c9639c87689647 0x147a1f8c3f10cc5 0x32c23944398872 0x28ac1124b278886)))) (q (q (q (w 0xb1416382889457 0x7cc48d85549653 0x344076491b83ea 0x18ec30c860a9657) (w 0x16a418e8662965b 0x3bc0478a60965f 0x32c2384b3181e2 0x1bcc3aa84ec9667)) (q (w 0x1d56388845c89db 0x2cd6069824f0519 0x1ef259bc0d11599 0x1ef259cc7b109c6) (w 0x4943c84b3b908a 0x124439641258f06 0x1cb61298ac88923 0x19aa564c129043d))) (q (q (w 0x19b259ec63509ce 0x1c8c1ce4837906e 0x139c27486b8967f 0x2d0e30284609683) (w 0xf5e28783d70a19 0x2d16109841d0bcd 0x6025a3c67d0f89 0x1fa25a4c68d0da6)) (q (w 0x1d325a5c7e70ad6 0x2d3658086f58dea 0x2d3e0f381dd0bc1 0x2d4602f86810d29) (w 0x5fe36d86cf02fd 0xd741b0832b0381 0x2d5609386fe96a7 0xde2182c30512d5))))))) (q (q (q (q (q (q (w 0x17c42aa41338266 0xcdc469496b851a 0x3642414b5782f6 0xfc25acc44f0c3e) (w 0x51c13643ef87de 0x2aa6554892a87e3 0x2d6e0de8023036d 0x12da08fc11f0f21)) (q (w 0xde25aec6f10e8e 0x245a0f0c1e903c2 0x13743944b5f854e 0x18745624b6189c2) (w 0x118c01083b8958b 0x3441454b638716 0x138c4144b65848e 0x1ca438f839c96cf))) (q (q (w 0x2da64b7866c8e53 0x29825b5c175166d 0x5d44784b6d8152 0xa6c4f5829c96df) (w 0x2dc6334828e93d7 0x15825b9c6150ced 0x1a4459f4b75872a 0x2dde317864e967f)) (q (w 0x249615183951249 0x14f22b3c61d0ace 0x17d256cc53f15b2 0x1cf42fa4b798886) (w 0x2dee06984708e7b 0xae015809d001d 0x248a04ec9210511 0x27be068828993de)))) (q (q (q (w 0xa6a4bfc97f08c1 0x11b41474b7d84a6 0x14ca5c0c99d16ff 0x1ae25c1c1d703b6) (w 0xb9c3704b8583fe 0x15b45b74b8785b6 0x5d453c88cc96df 0xca406382a2919b)) (q (w 0x2e26096835e94f3 0xcc44668b7f0139 0x184c312409d82ea 0x2dfe3178650919b) (w 0x9a25c5c4a912dd 0x4fc1374b8d828e 0x2c40548918971f 0x2e4e4e586da9723))) (q (q (w 0x3aa5cac02902c9 0x1a443974b978192 0x2e6e05488e09733 0x19aa5cec24904d1) (w 0x6a25cfc4e50b6a 0x26725d0c1430436 0x1b820bbc1770732 0x19240784ba383f6)) (q (w 0x1b6c0b989048c93 0x32c0678690974b 0x18cc1718650974f 0x2eae194867a9753) (w 0x1a0a5d6c12d1595 0xd44984baf8966 0x1b325d8c0d1006e 0x1b7a5d9c1810dae))))) (q (q (q (q (w 0x24fa5dac333065a 0x5b4147493f817e 0x2ee62f48554976f 0x1bf25ddc4dd0d71) (w 0x13741e446fd895e 0x7dc0ff8554977b 0x234c0cd8268977f 0x33c0764bc186b6)) (q (w 0x1040d34bc380ae 0x2ed20d3c39d006e 0xe642394bc585da 0x16fa5e3cba70d22) (w 0x17d25e4c99d080a 0x10143b34bcb891a 0x2f3e274846f179b 0x6a25e8c5950ca1))) (q (q (w 0x1040d24bd380ba 0x2f5e18989c897ab 0x17d25ecc1370f65 0x15441474bdb8a9e) (w 0x9ba5efc83717bb 0x27cc17e4be185d2 0x946346825093e7 0x2f8e173814d04dd)) (q (w 0xeda5e8c2ef17a1 0x179a5f2c577086e 0x60c36d4be78b02 0x64e0c985628307) (w 0x2fa61a18347039d 0x16442224beb853a 0x14ba222c6630126 0x640d4452f8022)))) (q (q (q (w 0x15dc56a4bed8022 0x85e10b86da97df 0x2fc60a082e704dd 0x20c25f9c6350791) (w 0x2fd60a382470282 0x1f825fbc6190545 0x85a5fcc7970632 0x16042a24217843a)) (q (w 0xb8c5ce421d8b42 0x2fee19786da973b 0x1f725fec5ed0c9d 0x2ffe3ef87d710b2) (w 0x26ca600cbef1039 0x168444182d9171e 0x2f5601b8bd49807 0x11cc01e80330349))) (q (q (w 0xd244e34bd597aa 0xbcc1374c058c32 0x17045b94c078282 0x18641a4867896e7) (w 0x15660ba85589813 0x1f7c3e88c050fa5 0x302e2ff853c980b 0x277a606c5730a79)) (q (w 0x16bc0b240d381a6 0x303e0ba839c93bf 0x28c2606c5271819 0x30143ee4a318c66) (w 0x301618f88548fbb 0x5d42d98bab1701 0x91c5744b8193a6 0x2f665ec87909757)))))) (q (q (q (q (q (w 0x1512608c185123d 0x16962c181590b4a 0xc4c13f823f0ea5 0xc4c381840a8ea7) (w 0x26ac11f89bc9827 0x2654396487b90f6 0x26f61ab8ada932b 0x9a260ac2eb0ca9)) (q (w 0xb9c36f4c178bda 0x16842a24c1985b6 0x16cc33d4c1b8b06 0x307e2c68a00983b) (w 0x3086120858d0379 0x24d2611c2df06b9 0x15407749359146 0x8ac11a81ce984b))) (q (q (w 0x2d7e0ae8b5e984f 0x19d2614c52315b5 0x30ae1d78415082e 0x271c495841909fd) (w 0x10dc2c685e4938f 0x30be4d58374985b 0x30c6173814d04d1 0x31c3d7833f1121)) (q (w 0x170411a85de9123 0x94c5624c338af2 0x34c0fb8180986b 0x2b4c6164c37966a) (w 0x6d261cc23f0b1a 0x9a261dc8e5040a 0x28ec1ad4c3d83b2 0x160c2d08c0a987f)))) (q (q (q (w 0x5ac0db4c0b939a 0x33c3464c4196b6 0x10bc1c383b89887 0x7fc0ed8a1e988b) (w 0x30ee13a8c3a943f 0x30820acc1590d11 0x17142af468980d6 0x311e06880ea9843)) (q (w 0x8ac624c5cb0bc5 0x14fa625c8e50cb2 0x73a626c5a10b06 0x9e413f825502aa) (w 0x31460fd866c989f 0x314e2d183850a89 0x30fa62ac2650a69 0x103c1d74c3f8666))) (q (q (w 0x1582207c3bd0782 0x2e9c1e44c578b66 0x316e2fc854098b3 0x3a62ec12f0845) (w 0xd42ab4c5f92da 0xa340fb8a2698c3 0x1672631cb65144f 0x10c42f3410f821e)) (q (w 0xe641cb88e098cb 0x319e0be88e291c3 0x54a62bc39518ad 0x31a6135826d05ce) (w 0xd7a635c68d1769 0x228c4e342198432 0x31be02c8ba698db 0x9ba638c059126d))))) (q (q (q (q (w 0xca447c4c738026 0x31d60eb89f291f3 0x2fa41ba4c77858a 0x31e6155823f0b52) (w 0x2fd263dc30d0cbd 0x81444d4bf5828a 0x198c2c8875e98fb 0x148c0a3853298ff)) (q (w 0x2436095890c9903 0x179a578c12b15e1 0xb641374c838876 0xa6c48389ea990b) (w 0x301e603877a990f 0x229e13788a70eb5 0x1582644c5850c49 0x16a41a24c8b8b86))) (q (q (w 0x323e2e185e4991b 0x277e29e89df0a81 0x170457a8c8d0bbd 0x58c2a04c8d8d0e) (w 0x2aac1e8438d871a 0x14f431e8701070a 0x16844c186c10bfe 0x2aae2e68af28a83)) (q (w 0x1f9a579c5410f69 0x15dc6464c918b42 0xc5c1a28aaa991b 0x17457e4aab9356) (w 0x15062c085409927 0x1eb258fcb1f17d1 0x6146204c9581a2 0x7bc6034c418556)))) (q (q (q (w 0x32663608700992f 0x18f464dc5c307a1 0x7741f789830bbe 0x14fc56c853d03c6) (w 0x1fd43fb85a10a4e 0x15a40cc85710ade 0xfbe1d08c8a83bb 0x323a29fc5a91865)) (q (w 0x22643314c338852 0x197c2ff863f0596 0x3f607e84a49917 0x26922e1c5c31489) (w 0xc341908a458b92 0x1bbe2b686ee8643 0x315a647c5cb0bb9 0xb2c0e74c5782da))) (q (q (w 0x70264ec5ff0c7e 0x15cc4f242c38586 0x17362e689a493cb 0x9a264fc68d1831) (w 0x15c07748819102 0x328e0f185429943 0x30d2652c14104d1 0x16046294c35854e)) (q (w 0xfbe2bb83ee98a7 0x1d4a525c56d1495 0xac460947538562 0xb2e30e82ca9827) (w 0x89a2e1c5770b85 0x4dc47b422783aa 0x21ee155887a91ef 0x246a4cac2a71329)))))))) (q (q (q (q (q (q (q (w 0xa04448491b82f6 0x30ee1388c3a9123 0x320261bc005186d 0xbec13c4c818ada) (w 0xbee18f80c109aa 0x2262448c6651121 0x226632f86630c7e 0x172c2f24ca7861a)) (q (w 0x18f41e84ca98852 0x313226bc65f09ae 0x2b4c2ee4c4d82ba 0x184c15686269957) (w 0x17dc30182a28c4f 0x32be09080ea995b 0x274a658c14504d9 0xc2c4b44cb38b66))) (q (q (w 0x32de27983d0996b 0x239461381850379 0x313a65cc72d0616 0x15ac3e54cbb91ca) (w 0x2bd265ec91d0f92 0x207a65fc0791146 0x1f9a660c7cf0ade 0x2b62661c7c10ae2)) (q (w 0x78e29389e503c6 0x14fe57a853f1145 0x331640c856b103d 0x1f5e3eb856b0fb1) (w 0x19c243bc8771019 0x181c2d982a30652 0xe5406385630ac2 0x138c30e88ef08e2)))) (q (q (q (w 0x331e2a4846e8ac7 0x27c647289f1039d 0x89a664c5ff0cbd 0x51c4534ccb85b6) (w 0x3336125826c914f 0x3aa487c073121d 0x33c0754ccf8196 0x9bc0a8877899a3)) (q (w 0x122c2374cd397c6 0x2bae390872515d6 0x122c66ac0cf08e1 0xd7266bc72515d6) (w 0x11241e84cd9976a 0x149c2ba886499b7 0x277c01489c090cb 0x149c2ba8389119e))) (q (q (w 0x16840f188829383 0x13441e841e38ae6 0x112c44e4573898a 0x135452849df8172) (w 0x2aae555885494a3 0x26ac66ec5c50bc9 0x3386014846299bf 0x1ee21c9c3931266)) (q (w 0x4e421c49338af6 0xde4116889a99c7 0x326c46f87bc845b 0x136c26284d10c3a) (w 0x326e2538b030a1a 0x6861b081a104dd 0x339630e85771915 0x3c464d81a105b2))))) (q (q (q (q (w 0x21543f74c9b8f56 0x1e5c1af833309aa 0xb6c17481c11832 0x684065868d05b2) (w 0x2f0c07880eb00b6 0x210264dcc9b0fa2 0x1ea241ec63b107a 0x138c4304c9b9936)) (q (w 0x1ebc2a386470a1a 0x151c323886099cf 0x90c66f8c8a90c3 0x107430e87830aee) (w 0x2bc443084e30a1e 0x322e55587bc90c3 0x339c25388610f5d 0x26aa430c7a91936))) (q (q (w 0x325e16c8bf9192e 0x197a430c8610f59 0x138c18c822d1112 0x7c64587830f22) (w 0x48c095811d012a 0xca449e409590c2 0x143a116c35d04d6 0x9141514861960e)) (q (w 0x20ac2028b849113 0x11c423a88690882 0x24f6271808507ae 0x9ac5f481911111) (w 0x187416c83171356 0x1e7417481a09113 0x2e1626584d50fe6 0x180c14f85a905a9)))) (q (q (q (w 0x197c33182d58c02 0x68416c861d1992 0x31c1608b850f5e 0x2543d4862301e2) (w 0x3ac3d687ab1266 0x2e162b8875a8343 0x27f466482d50cbd 0x1de216ac4cb0c3a)) (q (w 0xa74194835b042a 0x9ac1378245028a 0x2fc43d982d505b2 0x78c3fa42d58c3a) (w 0x1fcc0ee84cb114e 0x25431182c105aa 0x1eac49980c71786 0x132c21c878283bb))) (q (q (w 0x68408e80950f66 0x7760ee80ed00ba 0x20e42398403167d 0x1ea20f1c5f30496) (w 0x132c21c41dd83ba 0x1f943f081290f0a 0x2540d0811d03ba 0x149c2ba88ce8343)) (q (w 0xb56062845c83bb 0x18f42248941143a 0x226c0c88cac8aeb 0x1eca5f8c3790cbe) (w 0x22245f84c8b812a 0x16bc5c287b497e3 0x26ac0e789fd0b22 0x31c5f883470686)))))) (q (q (q (q (q (w 0x27043c545af8996 0x78c13681470872 0x16bc076805d00b6 0x1eac5e184cb0a8e) (w 0x1743c141e38f52 0x4e42d7c0f10f52 0x24cc64581e3023a 0xd5464b41e38342)) (q (w 0xddc63e837c8f17 0x2fc664a80ea9383 0x132c3c589c1023a 0x1f4415e87e51786) (w 0x188c0d081e30f82 0x5aa04ac0951266 0x6860db8b5b03ce 0x73a0f1c1c70629))) (q (q (w 0x79c0db4205840a 0x180c1b58be90cba 0x6341558ac50532 0x31e42f3431590f6) (w 0xfbc2b9478b847e 0x2c0c3d3493399ca 0x2b1625384d50f3a 0xd72499c18d1265)) (q (w 0x29e60908caf14f2 0xd8407882130e89 0x31e609687b28e8b 0x634137813f0e8a) (w 0x1ff446b856298fb 0x1eaa46bc7d30fe6 0x24cc16c88d718fa 0x1d1246bc18d0a7e)))) (q (q (q (w 0x24ec53c4745971e 0x20cc492493b85d2 0x19ac19485b30ac2 0x138c2b185eb1056) (w 0x235c04a45638c3a 0x1d1416c89329067 0x4745824745831a 0x2543d787ab0e8a)) (q (w 0x306466947459066 0x235e2be80949067 0x249616e82ed0dbd 0x1de23a2c8d70e89) (w 0xc5246bc26f029a 0x47407580c71112 0x1d142be87ab10f6 0x5429a4095812a))) (q (q (w 0x169c5528a0e862b 0x25604a87ac8b4f 0xa8a07bc6bd01ed 0x924135474584b2) (w 0x16cc5ba89ee9113 0x3445db80d1106e 0x283e2218b489267 0x2ec40eb82c51765)) (q (w 0xa3459588c503ee 0x344123887f16ca 0x2c1662b886894f3 0x3125bac901159a) (w 0x118c300844b14ae 0x2e3e1c484cb081a 0x29e25dbc0b9001d 0x344123887f0222))))) (q (q (q (q (w 0x2542a38b2b0f56 0x4460688aa6812b 0x2b342388337141d 0xd82507c0d115be) (w 0x315e173826f03a2 0x2dd627180d116e9 0xa3463ec04108e9 0x135463d40d581aa)) (q (w 0x624653879698f7 0x132c42e4c8b831a 0x326e302845c992f 0x180c31686b50acd) (w 0xa0e31682830bfe 0xfbc44e84490a01 0x146a2b3c4cb10ba 0xe3c1e8451b826a))) (q (q (w 0x1ad60c88ca6871f 0x18143d682cb194d 0x2540528577113a 0x25405787910996) (w 0x6342b14cad8f66 0x168411581a099bf 0x13545678ca71916 0x337c2bc87970576)) (q (w 0x32b404a80af0af2 0x704621893c8577 0x339416c83610436 0x1e644178ac5010a) (w 0x140c33287970f26 0x4b41ae493d89c6 0xca416c87af159f 0x1ad414185190cbe)))) (q (q (q (w 0x51c5e9428389c6 0x8c43f38cc30f0a 0x17742f285a10426 0x143c2e2841d0aee) (w 0x1f843e08ca7025a 0x138c49e84d50506 0x2bc15d82c10f72 0x32b404a80a90162)) (q (w 0x3bc02b8b3e8507 0x15e23a8869080a 0x135432f86011139 0x4dc4e042bb8632) (w 0x29415d87908a33 0xa0e1418095015e 0x328215dc43f08e1 0xa0c3d5493d819e))) (q (q (w 0xc43b987f28507 0x6642bc8b4916ea 0x159c3f949c18a8e 0x15a420281a68acf) (w 0x138c5ba847510d2 0x1c7436f81d30ace 0x2fd4342868d04d2 0x5b44e087c302e6)) (q (w 0xa3419b83350f32 0x151c2328b65154e 0x5ce12380d10cca 0x5ca0d3c0d115d9) (w 0x29405780b10152 0xcc42bb893282e7 0xa0c04a81730fa6 0x22a444e879c82e7))))))) (q (q (q (q (q (q (w 0x240423a811d09b6 0xd4020843f01de 0xa340cc8b491756 0x2d9419b824701a2) (w 0x51c0a08a148acf 0xb6418c82690f26 0xc6428c4141848e 0x2f642bb8b748a33)) (q (w 0xcdc19a814106ee 0x159c15e8b650652 0xa0c14080a50a8e 0x25405480b1015e) (w 0x31f4507414182e6 0x1eaa0b9c0d1159a 0x7020a0c57b0282 0xa0e1b0835d065a))) (q (q (w 0x135441e85cd18f5 0x2ec45a442bd8c76 0x1ef415e879086ef 0x25604a80af0282) (w 0x2bd41948b650f59 0x2560a080950f7a 0x5061e583cd09fd 0x11c215ec0950f55)) (q (w 0x1f0e27385cd8882 0x234a454c44316f5 0x1d8a4e0c33702de 0x254c5c64a0f85b2) (w 0x1d8c05289be92a7 0x252c1374a15914e 0x41a4a5c1470ec6 0x2fa438641078dc2)))) (q (q (q (w 0x2bb61238b8c8e1b 0xe242c08abb1499 0x2cc44b4abb8b42 0x9bc1258a6096f7) (w 0x1314224845a9757 0x2fd60578c4697a7 0x310e1408c95147d 0x2c8a63ec9f50f22)) (q (w 0x131442a4b23848e 0x2ab616c8aac9917 0x322a63ecc7d0f5d 0x1eb430c89c71552) (w 0x19942818465067e 0x16441bf8a7e9917 0x196455184fe9943 0x322a27fc67b098a))) (q (q (w 0x227263ec7af18fa 0x2c8a645c0eb014a 0x17bc4bf4cad81a2 0x1f5c650443f887e) (w 0x21645ff884108b6 0x172455484ff0bf6 0x1f6438081cf068a 0x191c1898317060e)) (q (w 0x2dac3d444ff991a 0x32343db87ab1826 0x1ea4659867a92ff 0x1edc3da8c130e06) (w 0x32344bf84db0f56 0x119428184ff1306 0x18643d647038c76 0x25fc1a289c692ff))))) (q (q (q (q (w 0x21bc26285a90e06 0x140c23284ff10aa 0x8fc158837489ff 0x25fe2c085dc8e07) (w 0x150a5b5c0d11219 0x72c1a946eb8dd6 0xd1455443538392 0x11243054aa9862e)) (q (w 0xc8c169860a97ff 0x112442c883d0a52 0x18ec57a89c7098a 0x16a40ef85e28647) (w 0x197c63d8322991b 0x271c49584c50b92 0x104464643238c76 0x32362d683d09257))) (q (q (w 0x295a650c0af07e1 0x2bc5204a5789aa 0x302c31e838e9967 0xdb443e4c0b939a) (w 0x1d7e1bf875e9987 0x3396300859108c2 0x18042f889550cb5 0x51c2658a15171a)) (q (w 0x27f4672865e92ab 0x229c052895505b2 0x132c66149558996 0x330e300845a942b) (w 0x1ee43da857112a9 0x2946014ce58f52 0x2e542304c0388c2 0x1c0462445438a86)))) (q (q (q (w 0xc8a183c3071356 0x237a5cac6191146 0x171c30c89a51256 0x269626589ba9257) (w 0x2a0c152873b02cd 0x24a2624c31304a6 0x132c43e89a9023a 0xc4c4df844499cf)) (q (w 0x339a222c88d0c02 0x223430087ad01a2 0x26fe2658b2f1892 0xf42522ca4513e1) (w 0x20ec4d280ff1542 0x1d7405d885b0996 0x291207fc2bf196a 0x1ef407f84cb165e))) (q (q (w 0x26a430489f681ff 0x1634654475d8996 0x22664d58898934b 0x5646138ab5039d) (w 0x160c2d085ff0c7e 0x8fc55a89aa82b3 0xd2e1a584f893ef 0x1dca27cc23f1859)) (q (w 0x182c12f800d013e 0x97e310863d0892 0x135e3cb8bf909ad 0x72411f858d1881) (w 0x1dce42d8cb68c43 0x4ea522c6cf0ee1 0x8ac120889b061a 0x21f442e8419185a)))))) (q (q (q (q (q (w 0x564605430d8996 0xd2e2e7834a82b3 0x27bc4ac83291839 0x26c06245cf81a2) (w 0x10344dc8cda9137 0x10be21785169543 0x178a55ac1851355 0x2a945614bf98ba2)) (q (w 0x2a96265838f191a 0x8fc55482ab150d 0x2cbc4f84a878c32 0x173c26d84749553) (w 0x2f5434645cf81a2 0x924125801b0382 0x2e343b1826f0be6 0x5fa60ec571028e))) (q (q (w 0x32d62f98c8d9862 0x49c1748c1d1125 0x33a60918796983b 0x14425a9c92516a5) (w 0x8541af4ceb8962 0x2d4e5a9832f19db 0x7041af8bc506c1 0xd82677c9e90e4a)) (q (w 0x31f427f4cf1924a 0x296402c869099e7 0x3c46678cd10792 0x143c1eb89e9015e) (w 0x129c63f4cd189c6 0x31fe1eb850d14c2 0x2ce267acc7d0f79 0x16444a94cf798fa)))) (q (q (q (w 0x51c32f884105b2 0x298450749538c76 0x11c45ea808f18fe 0x129c45380a5087e) (w 0x51c2b883d70a1a 0x1ef427f87d2941f 0x13fc3d74c7f99ea 0x31fc3de84ff84c2)) (q (w 0x10fc070847098ff 0x51c2b888a7014a 0x10fc26a8a16887f 0x285a21fc4e3141e) (w 0x2fc250bc7ab1076 0x2cbc2228c49014a 0x15c428684a70f56 0x1ea421f8a1709c6))) (q (q (w 0x1ecc3da8c7f0f5e 0x1e4426a8952887f 0x1ea42b88c1d0f7a 0x1aa42df4445887e) (w 0x1b5c3db876f13a6 0xca4195821b15ea 0xb640f7835d06c2 0x1aa63de88551552)) (q (w 0x136c5238b810f6d 0x49c35484a70a1a 0x1ef441d863b0f22 0x271a354c7a90f56) (w 0x2e543e8495397fe 0x18641298952938f 0x32fc45185290c76 0x119441e89c70f5a))))) (q (q (q (q (w 0x1e4636483d86aa 0x13143d687ab0c32 0x1aa43de8465107a 0x2c5203cc43f088a) (w 0x4b450744458336 0x2c62354c4e30f52 0xd84669822704ca 0x15dc35a8562844f)) (q (w 0x1ae41768ac884cb 0x7bc2b1cb0714b2 0x14341eb84a71552 0x1e4c09389e90a1e) (w 0x138c04287bf1076 0x50c18a8ba08d6b 0x17d404b8a6504a2 0x1f4413287d90a46))) (q (q (w 0xccc01f87911076 0x18d445588ef08e2 0x2c1c6778b4d0882 0x143c28683d7094e) (w 0x15c427180850c8e 0x4b40d386a90d6a 0x1e63da843f00f2 0x143c1eb89e90ac5)) (q (w 0x1eca04bc4e3010a 0x333c324407980f2 0x7046784251815a 0x5dc067805684cb) (w 0x99412880050002 0x111448a4005810a 0xd841ae832d0cd2 0x6744ce40578a46)))) (q (q (q (w 0x3ac0788b1908da 0x249433180ad0b22 0x13a40bb805705b2 0x30ca002c00509ce) (w 0xccc67640578aee 0xc4c1c4854284a3 0x220c2ff8601062e 0x300a132c5a1139a)) (q (w 0x10fe4e686010712 0x143c222c41d12fd 0x9943e9883b105e 0x18b433585b3087e) (w 0x31fc27185a1139a 0xc1e183857284cb 0x19ac2d98c990bc5 0x168418389830c5a))) (q (q (w 0x107426a882f09c6 0x994253850d0a16 0x2b62132cc7f09c6 0x220c2ff83170626) (w 0x1e2183c5a1139a 0x9d4230426584ca 0x16843ef83891366 0x220c4e6860110b2)) (q (w 0x84c58485e284eb 0x19ac2d9812d06c2 0xb644e6862d0b42 0x10fc13a84e31106) (w 0x84c20e8be684eb 0xb6421fc3610a22 0x129c2d0801f024e 0xba421f401f84ea)))))))))) (q (q (q (q (q (w 0x7c43787a7024e 0x9d425384d50b42 0x14340938790803f 0x1354253801f09c6) (w 0xca4551401f84ea 0x171c1b0835d0426 0xb642d087df07a2 0x11862e588e4887f)) (q (w 0xd8410989030bc5 0x168421f83d108c2 0xb6426884c5094e 0x144221fc275003e) (w 0x5840e785cb088a 0x180c1e887df0dd6 0x260c360886f0bfe 0x129c2d0812d087e))) (q (q (w 0x7c13a84d1098a 0x99413a84a71606 0x73a00fc7b300f2 0x13141e840798462) (w 0x996661865e8463 0x7a13ac17512d5 0x2f145c4443f8a06 0x2a12222c12706c2)) (q (w 0x306439c868d18e2 0x32c4558333025a 0x3012230c44108e2 0x1bd425d44d189aa) (w 0x2e345d587628977 0x16c5d34563828e 0x192602d89d08b97 0x142a334c05b126d)))) (q (q (q (w 0x1a92354c50d18ba 0x138c43046a599ae 0x19ac0ff85bc8d6b 0x1bae2f5882b0d83) (w 0x11bc238803f0e51 0x1374255850c8deb 0x20ae1aa8c7c8f7f 0xc8a41ecc7d0ff9)) (q (w 0x240e3de87ad0c32 0x1e441a784d5194d 0x1442481c7ad1206 0x10742098c0b094e) (w 0x160c11f8a930bbe 0x138c41e44138b42 0x14445a28360907b 0x21644c184a705b2))) (q (q (w 0x160c4a9c5a10c76 0x48c4fa879092ff 0x2a434849b38f5e 0x12ac54549c78162) (w 0x14341eb847507fa 0x108467544ab8a1e 0x1a5c02f84ab16c2 0x4405389050d0a)) (q (w 0x1d4c4fa87948843 0x1e6426887d28957 0x2945d884210956 0x66432380eb01de) (w 0x10fc63e89b301a2 0x1d4e0938bf48957 0x143423884411601 0x119c5ed47958a1e))))) (q (q (w 0x137431c85bf12b2 0x1dbc3a3879509c2 0x2d2434286810d1a 0x2a4197832b1762) (w 0x2d94077828d0162 0x66432380d11482 0x1d4c1238665087e 0x18e6255812d0956)) (q (w 0x10fc0cc86470841 0x13443c8474781de 0x2ec43a384d18f56 0x18e40688a4101de) (w 0x12ae255812d0956 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,23112447895150289841539966594761671149822857707549),(3,1026920227353051177),(5,14362534021),(15,1139533862302326871),(21,108312298430598),(28,76473671809121789301661864),(43,15503843504),(50,70124486732194071404748933),(56,9298167939327006572692),(57,572024229395554336),(60,102266461061265),(61,69826370846779),(65,869294795519344656),(66,69825297129531),(73,9335043396581295685780),(74,1139537711398051893),(75,38386973832963680746340381),(78,38387232159450402621153321),(86,222653050953734),(90,572025876515348512),(91,846777897163399315),(94,6936804533563372576901),(105,47832917008403),(106,423386197420032007),(113,4021840617514677665836),(114,120960708944029),(115,14429167637),(123,1769964135472398363),(125,8080475631340185878675),(126,75566055071195379099197597),(127,626472621691947239200766886014),(131,4095636594410358423596),(134,125352446599209),(135,4021840609816753848364),(136,572004985794388021),(137,1148553160413692070),(138,7932969250889076744342),(143,10469253137),(146,85771571437601),(153,7121298999746992775313),(160,123160269340877),(172,1139548709803753641),(185,38387158331941710465400836),(187,4464575992130506661895),(191,17531416839961858464342022),(193,30829748465705265861550086),(201,74357498236005667501957255),(208,586853704731351957705168593062),(211,572010484829003831),(224,1819489987478298665),(227,220455974060076),(238,15504023716),(240,1067459227310989472),(241,4648863265240792809516),(252,30239925592079),(254,15101173908),(258,105015844151468),(267,1783457341564592145),(268,292768063793922065),(270,139103590449316),(271,292766964148076561),(275,11327987024612126935276132092973844360765928374278),(278,4989928379746658507590548987314196),(280,139103053660364),(283,571992890025566240),(296,571992889958408224),(302,9335160511064274591891),(303,345768926657647279279565553580026075988148),(306,139102986469564),(314,4058752127205888040982),(315,31435871794158843363450912),(321,14905541204448148529184),(322,468430992873545735),(323,9076779987195460681878),(324,391851654649405462),(332,855785096552431766),(336,37782953708079925550268453),(340,16711606453),(345,16711688373),(349,116004785676310),(350,139103724535895),(353,1819557058157355049),(356,441397847553171511),(357,1044962122311065775),(358,1148539963723669685),(362,8117513247320467193988),(363,9224227824150620070042),(381,139100570427549),(383,7121289990349184696495),(384,1918587497101152796676),(386,8301904129064263073949),(387,9335097462319429984424),(388,103915996954781),(390,1139534414675968169),(394,3837377684772436910085),(397,828761849185280148),(400,1148557005885464733),(401,631425893670441573736114536628),(402,77078282130749907755303060),(413,562985691509088288),(415,106115690905654),(416,563017030409265229),(418,140200686117036),(421,1148541613930717359),(424,628947895979257966596365402260),(425,139650796011693),(427,468430992672219143),(443,2069021197763733339731811289341956),(454,1044961022799421573),(455,125908712800453),(457,1044961022799741061),(484,224306412503116),(490,549493036985049138),(491,53332622811168),(493,9408947493957323702462),(497,572024229395554366),(499,16980254925),(501,571992890495352854),(503,15503843494),(504,454892702778335252),(515,38387453479846891496267846),(517,869299194305118377),(518,15369732306),(519,8560325195776425787526),(521,9335083931725915234336),(528,20605001543811407516614683644557074438),(535,123709958095053),(538,15101280465),(540,123709823385745),(543,1139503072822435927),(546,14905541222040670175261),(560,21103462059577327352525080593586102278),(576,122060220711062),(579,123709488226454),(583,103908211408928),(584,1801492083522560018),(585,101167217836179),(586,118211594346631),(597,77078355597926642947383351),(605,4575211414528572620828),(609,1013430327111319709),(616,140204711510044),(619,76472675585859310594736156),(630,4649011904371877331020),(631,17114521735),(636,130856984780969),(639,631425891271923440256723640384),(642,30239321489415),(644,4686035998007800373303),(652,9335065932172424052893),(653,1013431976714281105),(658,216060880781411),(662,563000535318634528),(663,468396903785209861),(667,314465183056012789434441646124),(671,1148557008704037033),(672,139103590424764),(673,4787215711312213245700121644335272),(684,4058752127206894788649),(688,1071984270166769830),(689,31435797894589808457883654),(690,563007134804615245),(691,344393838267511770313994286348103279853572),(697,16980353230),(698,626472017155227952436745765020),(701,2040039),(711,16711606441),(722,125907236135081),(723,16980345037),(727,92368640671764),(733,572008834085085206),(737,135255434215631),(741,1842020079101992969),(742,51683154124822),(743,9408307908583805730871),(747,1139548160718766257),(775,68723168157725),(784,8412584592957033013417),(787,16711688375),(801,9408668240540568223894),(804,22542136090629),(805,1148553159809441964),(820,29139809861637),(829,140203706269886),(830,16712007895),(832,213856219611140),(833,53332622934045),(834,216055242866692),(835,140203236270257),(836,101166412513425),(837,213858904293420),(838,222652312633348),(839,3318039),(840,224851335888900),(841,468430992873914404),(844,3252489),(845,3318025),(846,3350793),(847,468429889805295621),(848,106115154485405),(849,3285261),(850,2251600034186537881833422933557294),(851,34088820334614),(852,101553347939368098071150657),(853,140203236368577),(854,14094540948),(855,968383331761438748),(856,15503966423),(857,3186967),(858,572010484829118496),(859,468430992873758767),(860,3320765255823988736044),(861,1786065),(862,3219739),(864,110621398517228527652814911),(865,3350817),(867,3219749),(868,3252517),(869,1108012515215138985),(871,3252519),(872,139104999669933),(874,3350823),(875,216057927548972),(876,14646976032994075500562),(877,217707194990636),(878,3837386691975785865248),(879,222105241501740),(880,224854020571180),(883,1783495277937418316),(884,3285297),(885,13503588675189469765710),(886,121502545199136),(887,486445391383175204),(888,213861052039244),(889,216060075294796),(890,30831076793430702073430092),(892,1468220762757849127),(893,468429892825489444),(894,563003284902903825),(895,563003286043754525),(896,12953534641),(897,869299194305093801),(899,14429888645),(901,3350847),(902,8523265057949247438998),(903,1044949476517675141),(904,12147925126),(905,127556637565063),(906,127557309087877),(907,3318085),(909,571992890495336480),(911,3252551),(912,3318087),(914,222657145061452),(915,1824007332880343058),(916,3763541157889266212870),(917,1787978535861379090),(918,846777347407683732),(919,1837518131762454546),(923,115461875736723),(924,3318097),(925,846777897163571333),(926,14647264289761727758386),(927,936857587298787463),(928,2040054),(929,2040023),(930,9076653871010919268502),(932,3318109),(933,122060220588167),(935,463906499438460975),(938,120960373399686),(940,54429382639636),(941,3984965149811403989012),(942,9335065912380409315476),(943,7268503610982702424105),(945,3837377668281373466665),(947,69827377872990),(950,140202833862860),(953,1148557008301711566),(956,18135842856281024290144260),(957,18135842856281025699545094),(958,15369773192),(959,125909181988997),(965,76473118316730334515224745),(967,136905708019893),(991,436899197472735261),(993,69825095983126),(1003,8486529193585601749044),(1006,67102024384000181699788852),(1043,463924093772251215),(1044,69827377741886),(1045,9408978994406978412597),(1046,17114521807),(1047,105563586043937),(1048,21103522817663573781386730943262277636),(1049,122105234316143551899140102),(1050,8560329705973257527462),(1051,572017629976780822),(1052,51682885394454),(1053,16980025501),(1054,76471642077250996264239157),(1055,34088551882774),(1056,140204713017564),(1057,1148539965200285846),(1058,69827377725500),(1059,6936791021115222950025),(1060,14094073989),(1061,14094344325),(1062,35737819324445),(1063,45634095063069),(1064,1067452076055625780),(1065,495453140528439366),(1066,140204712886460),(1067,2039992),(1068,140204712960220),(1069,17114833101),(1070,15101313244),(1071,1148557007965921461),(1072,4685909895568966672416),(1073,16711614633),(1074,16980435173),(1075,127008023134358),(1076,572017632124526614),(1077,118210855846020),(1078,15101214925),(1079,140204713017532),(1080,828761849185288349),(1081,572024229194113079),(1082,16711590057),(1083,8486529217774857560160),(1084,1112492474403037332),(1085,1139516820879122592),(1086,15101296800),(1087,30240126828564),(1088,787363113913812902760973451300),(1089,139103590645948),(1090,7932928714643804070023),(1091,100617462030469),(1092,32989308690452),(1093,103366442524819),(1094,1139548159443738805),(1095,14765711508),(1096,9408668240540567339031),(1097,292763116058705949),(1098,123708347064456),(1099,454892702778163205),(1100,139102986444974),(1101,810733704968315012),(1102,139102315061396),(1103,13758603411),(1104,7010591510958125162646),(1105,140200551833772),(1106,8449599681043237249172),(1107,76472675126447617643716628),(1108,51682885427219),(1109,69825498669118),(1110,17114800312),(1111,140204712927420),(1112,1144045712428294318),(1113,1071984268623323333),(1114,9224371956933029240979),(1115,1139538263033618601),(1116,139104798605500),(1117,572008835561537558),(1118,7932928714643804045462),(1119,8560158546095726968968),(1120,869295894495019144),(1121,572025878662783005),(1122,32989040254996),(1123,9076816019291618558130),(1124,13758603412),(1125,127556502822921),(1126,16712007863),(1127,127558718603428),(1128,15570935944),(1129,34088551882790),(1130,68725651243059),(1131,30527590793274302167826436),(1132,105007051849766),(1133,4095636601008770613294),(1134,463901001544548359),(1135,1148557009711120606),(1136,31133160660864922755940356),(1137,2140029502323630850052),(1138,139100905971886),(1139,17114800360),(1140,32989040255012),(1141,554002134774620196),(1142,828762948898160788),(1143,572010484829143110),(1144,3837377660034230853670),(1145,100617327853740),(1146,571992890495377446),(1147,1013416031379972253),(1148,869291495843684413),(1149,130857454665901),(1150,9298230997419579539660),(1151,140204578291884),(1152,572010484829044791),(1153,5172640914298796330198522464223260),(1154,218254266122244),(1155,869298094524981415),(1156,9298230997419579277484),(1157,103912238432348),(1158,53329065590801),(1159,314473645979557527896218501152),(1160,10133700628),(1161,563017029805252677),(1162,2109620692289712716710386317246500),(1163,846777897297813668),(1164,255033179546539802133392408580),(1165,468430989786751023),(1166,1035953266741813289),(1167,106115557138606),(1168,69825297104947),(1169,47834259308599),(1170,1819489987679600669),(1171,468430992672694351),(1172,9999482902),(1173,1148557007093473463),(1174,9187442420738211446838),(1175,30240126844950),(1176,391851654179504150),(1177,8560329651539981877303),(1178,631423775762676315618001911977),(1179,29139205685253),(1180,563000534983155732),(1181,74355690162263947768733716),(1182,47831507533831),(1183,125908846616709),(1184,1126035161940942995),(1185,47833453879334),(1186,1918587496001439842308),(1187,135254830145686),(1188,623979815286658158755778363540),(1189,8117035822322813411369),(1190,1144038015242321948),(1191,14430011540),(1192,68723839205405),(1193,77078356097894921062064160),(1194,9335065868394574553129),(1195,140202431144134),(1197,1013418780964036744),(1198,72241914774010535626440844),(1199,139650863194285),(1200,9076811512392852299974),(1201,118210789040275),(1202,968374535333134468),(1203,9408965501208202059959),(1204,8412562077158187901096),(1205,4058752127205888016406),(1206,9076694401758298259591),(1207,38387490413869084560539692),(1208,1148524020201070752),(1209,123709823754400),(1210,123709488226464),(1211,563017030878896181),(1212,869298094525046944),(1213,8523251547150365376687),(1214,9408708773487305965734),(1215,77078356084351136831119392),(1216,846777897163235461),(1217,139105000005820),(1218,130857253478576),(1219,1013430327111630998),(1220,127008761372838),(1221,127008962699430),(1222,106115154485408),(1223,8523224525002509566087),(1224,140203303493808),(1225,9076874545743393079471),(1226,9408978988915058090132),(1227,9076626847213997645974),(1228,76473819184913246393303190),(1229,495453140528439334),(1230,544992186539229222),(1231,1148524020133961878),(1232,1035950524204638342),(1233,990886487297138836),(1234,113811266068649),(1235,127008693616775),(1236,139103322128532),(1237,139101174472878),(1238,1135011022027219100),(1239,69827377872958),(1240,1148553159809417388),(1242,824258248953725061),(1243,810733703222796349),(1244,123709958095055),(1245,140202833838287),(1246,727940178971584252433408524311),(1247,76472970819338938034225239),(1248,571987392802971689),(1249,4612172464368527310884),(1250,31131979875570177766735876),(1251,224853684822022),(1252,76472970796818191319736488),(1253,218256749289476),(1254,139105000005852),(1255,1130538760830238870),(1257,495452590638030889),(1258,1139516820946346144),(1259,1044961021591658672),(1260,1044961022799061125),(1261,3173083187703512612868),(1262,70124486732196270763475077),(1263,16979828883),(1264,4161200147),(1265,68915560935102388437680260),(1266,129757876101284),(1267,135254360244374),(1269,609136019573626447386241253544),(1270,869298094457921700),(1271,47833453936695),(1272,1139531664151920812),(1273,37479061866046405432672284),(1274,140204712665245),(1275,76473265998777012165517481),(1276,1035925232349929606),(1277,569509848836932696514374058118),(1278,139104060448956),(1279,120960373399709),(1280,129757943177392),(1281,563003285842878496),(1282,123709823836367),(1283,15101313184),(1284,3837386691973973729321),(1285,869298094323605664),(1286,936862535100989575),(1288,468430988847120391),(1289,69822679752751),(1290,1139534413736419513),(1292,9224480049372071608498),(1293,1787959291991605252),(1294,14765670533),(1295,274855634311405921422960656412),(1296,1139516820879220884),(1297,68725651284027),(1298,4648867771589467684908),(1299,311980235037594166445973274646),(1300,53332488618013),(1301,121332028120386467543837097988),(1302,119861197504711),(1303,29139205857302),(1304,563003834994483255),(1305,68725651243067),(1306,68725651234845),(1307,9408965508355497582782),(1308,118209782145156),(1309,69827176046639),(1310,69825296998447),(1311,53329870954518),(1312,53330676203540),(1313,14765236357),(1314,3006759),(1316,140202833731774),(1317,463926291520200745),(1318,15369650324),(1319,70126147164355531113824388),(1320,139104060186781),(1321,167679415926828),(1322,2361444477154332344336),(1323,139104999710877),(1324,405368501919383568),(1325,68723033915421),(1326,129757943210148),(1327,342311506039324676),(1328,342311506240749574),(1329,869298094457921684),(1330,19042574141505591390339090),(1331,139103322169477),(1332,1108003719927685270),(1333,136904097587350),(1334,292768064196575261),(1335,2089209),(1336,139102650605716),(1337,1076417492459208774),(1338,1108007568553951367),(1339,136904097587335),(1340,3763527634444456624148),(1341,4685936901221664596009),(1342,1148545463832150192),(1343,486445941273698372),(1344,30239858483222),(1345,1139516820879220900),(1346,184724061036560),(1347,1148557006153900201),(1348,292763116192899092),(1349,307037240588845604124800106500),(1350,16980304077),(1351,127557241962632),(1352,15369691157),(1353,1062977069368484009),(1354,15369732311),(1355,15369732244),(1356,14765162643),(1357,15503909014),(1358,15369142419),(1359,571992890830938160),(1360,1031448024625938636),(1362,1139536614907396302),(1363,571992890495377430),(1364,139102986346670),(1365,1148557008704340161),(1366,103913848496181),(1367,139102315380893),(1368,127558718456006),(1369,15369691343),(1370,9334921799941246754983),(1371,1004416529646256264),(1372,1108007568822427798),(1373,16980418708),(1374,70126147096801536703266948),(1375,127558449922184),(1376,1648386740299874343),(1377,139103322128580),(1378,76776124606958068031823900),(1379,9076820502547864535190),(1380,35738154803217),(1381,562985691710398496),(1382,423386197419933718),(1383,53330676531260),(1384,8523251547150365376678),(1385,8818588628804915822788),(1386,1148545463832068262),(1387,38386715538020300621275180),(1389,727940178971584252433408524294),(1390,423386197889835030),(1391,51682885484599),(1392,1139548159443722414),(1393,563017029805056045),(1394,1139540463332106397),(1395,563000534513369133),(1396,391858251249369095),(1397,8214628457660128986473914811645958),(1398,454896551404675113),(1399,15369691284),(1400,53329065574417),(1401,1139538262027108452),(1403,3320801288470640820242),(1404,70124486754715918436475046),(1405,572025879535558743),(1406,15944260919304),(1407,572010485164728352),(1409,572010485164728385),(1410,574473998380395573308752715798),(1413,53330676514864),(1414,9372008966515296960686),(1415,139103322169492),(1416,139103322169365),(1417,15101075613),(1418,544996034964398118),(1419,544992186538844167),(1420,544994935452770340),(1421,463926291520102436),(1422,454893802491289620),(1423,9334921801040758481065),(1424,1139538263033618577),(1425,463901001746030614),(1426,2990417),(1427,5839044627),(1428,33539064520742),(1429,47832446959624),(1430,9408979012556504359090),(1431,139102986346669),(1432,342311506978865158),(1433,51682885648403),(1434,47832447107091),(1435,51682885427238),(1436,139652338819167),(1437,139646366089276),(1438,69826371084375),(1439,3763487110841554223108),(1440,38386900045993434027507756),(1441,124809335308436),(1443,1121523861839069224),(1444,30829305680793252013326340),(1445,8486529194685113376822),(1446,37480131907819716311875612),(1447,1071984268623061157),(1448,1475820599486753849348),(1449,14905261975772418277405),(1450,563003286044024861),(1451,572013781216305199),(1452,122060220588179),(1453,8560118009301034123397),(1454,3542193746400837730332),(1455,1031427681043259561),(1456,1783478785128718412),(1457,120960239321221),(1458,47832917008437),(1459,572025878663061566),(1460,314473646016419480950440149036),(1461,436896996302069777),(1462,342311508388257798),(1463,3800484172986658979881),(1464,4685972946511357853718),(1465,140204511649982),(1466,8560329651540653170743),(1467,69827377856604),(1468,549493036447842323),(1469,454892702778236933),(1470,9076653869361651949734),(1471,69827377856572),(1473,468429893160902701),(1474,4464598510126361813012),(1475,1842007985816510510),(1476,53330676531248),(1477,2576175538225075449395465706487852),(1478,454896551270432809),(1479,9335083949319712571524),(1480,255033179546553315131432206357),(1481,2140070035821533782020),(1483,30238717411347),(1484,3320801288466613714948),(1485,27203708975707365268570116),(1486,68723436593188),(1487,572024229798355023),(1489,1842033274382549031),(1490,143617668984422448746939432964),(1491,224855966539780),(1492,68726724976693),(1494,563003284097843253),(1495,68725987065885),(1496,47832446869511),(1497,30829748429675369062522886),(1498,1819524072808636460),(1499,86321663099012),(1500,554003234286264358),(1501,240189082819664412155060797484),(1502,15052980065543490486348),(1503,468430992672546863),(1504,19647332235249081842548777),(1505,47831507435527),(1507,15089900570890291265540),(1508,906210194384828244073138995238),(1509,441403896880578610),(1510,572025878461669447),(1511,572025877991931983),(1512,563017030409134125),(1513,16980336836),(1514,3837314625581896466439),(1515,76472970796820940098805928),(1516,106113677393948),(1518,4095641094161963606038),(1519,4685936904520669257750),(1520,292763115253374996),(1521,454899300049461268),(1522,127008694124740),(1524,106115691372716),(1525,74356059178275094828253334),(1526,468400752277233669),(1527,140203236311206),(1529,1837538475210555468),(1530,391843407708028957),(1531,9408695262138332397718),(1532,76775497444674020832575662),(1533,14610114074992253001772),(1534,68726725247027),(1536,9408974493560760926310),(1539,18135842856279375626797062),(1540,1148555358832697527),(1541,1139536614571753641),(1542,129757876101316),(1543,98530332310453589293457414),(1544,7121294493398921978023),(1545,1148557006153883817),(1546,563009333223759925),(1547,67623992074276),(1548,1819489987679658030),(1549,1139536612960837796),(1551,129757473013929),(1552,9076843046387410395302),(1553,562985691710447648),(1554,17593662578695),(1555,12483698857),(1556,727940178971597763232290635782),(1557,77078245480481431196590214),(1558,130856984641705),(1559,9334921800491069735086),(1560,454899300049502253),(1562,1040432131384615062),(1563,10847144930335655264275),(1564,69521536626559029465325737),(1565,626455393059973521956687487112),(1566,490925348289396781),(1567,572024227247915055),(1568,4706083587042524787242653369860265),(1569,436896996302168093),(1570,1013422629388877957),(1571,47832447057940),(1572,76472970675218252400263336),(1573,76472712488368409553576105),(1574,1139536614974202025),(1575,6936804533563708219540),(1576,572024227046481959),(1577,15369609380),(1578,31435797993673398306627605),(1579,292763115857379348),(1580,3320805789321354469380),(1581,1112516666678870180),(1583,74356280539203979342659716),(1584,3837386691973973352455),(1585,2555799030972009993923365389565974),(1586,129757943013552),(1587,255033179546521786635035754500),(1588,722987208486467894123423760388),(1589,38385793133245025526792196),(1591,1842020077893984265),(1593,270245116042616837),(1594,37479061866046405432614940),(1595,37479061875055253954797596),(1596,15032918049),(1597,139104999555229),(1598,9408978941629749002293),(1600,486445391383273513),(1601,129757942775953),(1602,103907405889556),(1603,4990042273254063605149242020479144),(1604,16712122597),(1605,1139526164982005782),(1606,16782821947026167265237107175562993670),(1607,1062977069368598703),(1608,1139541010067259446),(1609,22541934690321),(1610,12214525975),(1611,16980386014),(1612,1139536612759666865),(1613,15235514516),(1614,76473819464163364680687788),(1615,19647295310230786880356356),(1616,454892702778335261),(1617,8707894651363545030829),(1618,270245118056177705),(1619,139102986289309),(1620,127557241798831),(1621,8707908164362658513092),(1622,463918594066391081),(1623,35736074240020),(1624,238718270792957957),(1625,436884901539848214),(1626,16783187047731402508026675650149801990),(1627,1148541615004565708),(1628,626467784365166144965158535304),(1629,9334881263145949929620),(1630,1035953269896061033),(1632,9371981909726180876393),(1634,9371981942711529709673),(1635,4095650118955552137298),(1636,139103456428220),(1637,307042075775556673538286297134),(1638,29139474219027),(1639,47830903455763),(1640,38386973832970828041682973),(1641,30527775292244086690578438),(1642,51682885648391),(1643,1002762262897964964169179054156),(1644,14905541204448148553760),(1645,14161658060),(1646,1044962121103048879),(1647,70126220757662195010773079),(1648,120959433744517),(1649,123709823656081),(1650,9335169519364047437877),(1651,139103322128406),(1652,819740900598399009),(1657,631425891714645298025752879168),(1659,76472453733990239484510261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728055,get4 s2728055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154459f80b114f1 0x1ef231cc041080a 0x10fc0cc863910d2 0x18e606884751152) (w 0x15443758a450301 0x6643de8869080a 0x11d40208471087e 0x1c84369474781a2)) (q (w 0x7dc3a34753873a 0x3442558adf159a 0x12ae25584651672 0x163444c88b71881) (w 0x129c209c413047e 0x1d1e287850d083a 0xeee2c383890775 0xa9c18e893511c9))) (q (q (w 0x306a18ec61904a6 0xbea3cac15d0712 0x2c45a842fb854e 0x11c407580ef0886) (w 0x1f4a454c4750732 0x10fc63e87d1150e 0x269426b49358956 0x21846688899047e)) (q (w 0x143425387ef0fc2 0x11040588a8a89af 0xf5c286847101d6 0x107420987ae92b3) (w 0x135c287850d094e 0x104e21f84ab126a 0x12ac3e88747087d 0x1eb2209c4130fa6)))) (q (q (q (w 0xca419144d78956 0x119442a82d9159e 0xc8e30c83550a06 0x11d420f803712b1) (w 0x107e28788a901de 0x3c452c805911c1 0x1d1e1cb80af0f7e 0x110442786dd1699)) (q (w 0xc8c26b484f8bde 0xc8e209850d094e 0xdc21084431289 0x3ac23884750022) (w 0x32442f048a981de 0xd842fa8213044e 0x11bc19985b30a96 0x12344558b3d08c2))) (q (q (w 0x16346688b4d0882 0xf5c3f786b5010a 0x143420f80cf083a 0x24d632381990a1e) (w 0x148c19982270be9 0x1ed404288ab08c2 0x54418a44618f7a 0x11842874315926e)) (q (w 0x1186286848d07ae 0x6c40d585f9158d 0xe241dd85450a7a 0x10742c684610b42) (w 0xe540678935018e 0x32c3a38b4d08d6 0x10fc0cc84ab083e 0xe5c286850f07ae))))) (q (q (q (q (w 0x191c427846f0c8e 0x6ae286850f07ae 0x25c3928a3d0889 0x25e35a83d70f7e) (w 0x1cd45c18ac91509 0x107e2fa86d914ca 0x104c19181ab0f55 0x2cf419985bc8357)) (q (w 0x1dd45a684459156 0x207c35a8cd719a2 0xf5c0d587d90646 0x191c209850f0a1a) (w 0x1d644de41ab857a 0x3c42368ba70026 0x12ec36780af01d6 0x13742708b610792))) (q (q (w 0x191c67b87dc8647 0x138c26d84ab08ca 0x12c448144138356 0x140c23286470646) (w 0x138c255843f0332 0xc8e20983550356 0x33c04080131455 0x3c462b81f30496)) (q (w 0x2b3c137826b01d6 0x240c44982e9015e 0x140c23283230a22 0x138c255843f0332) (w 0x2ce420983550356 0x1edc3d581ab08ca 0x304c3f04081857a 0x11542948b2c8357)))) (q (q (q (w 0xc7413c8b5f0cbe 0x18ec0d582a704a6 0x1b7400e8c588357 0x1ed42918b190a62) (w 0x21042c884d10f7e 0x151c0d5826112fe 0x22a421f84ab0102 0xf5c13081990c8e)) (q (w 0x10fc040850d094e 0x226448386888357 0x4f437683130562 0x1f841898a0b1076) (w 0x204255843f0a06 0xc4c58f87028647 0x10fc04087af0827 0x1f9a191c32308c3))) (q (q (w 0x11bc199854b083e 0x12344558b3d114a 0x2d34060831f0882 0x1ad404280970f2e) (w 0xf5c28784ab0fde 0x22a4065850d094e 0x20413081ab0646 0x6ae323843f0332)) (q (w 0x2b3c19488a111c9 0x197a18fc2a705b2 0xc7c48b81551332 0x129c06381ab054e) (w 0x191c191850d1152 0x204130843f0332 0x55448886428357 0xc743968917014a)))))) (q (q (q (q (q (w 0x135c18fc2a704a6 0x6ac59c843f0102 0xc7442a41ab88ca 0x1e8404b881e8647) (w 0xc8c45480c7186a 0x129c13081990c8e 0xbec0d584610a1a 0x25e21f808109ae)) (q (w 0x135c04b831f1671 0x206040843f08ca 0x1ebc155811d13a9 0x135c040812d087e) (w 0x25e3328cf28103 0x6ae06886391599 0x27dc21882311815 0x1f5c42885411526))) (q (q (w 0xbee2b585690c8e 0x12ec2f285b31679 0x14341eb8cd1083a 0xc7e27188610a1e) (w 0x191c11f87bd05f6 0x20415e8569087e 0x2a42b342fb812e 0x207c05280b1015e)) (q (w 0xbec3f487d914f2 0xaf421f8199012e 0x20f463e81aa85f7 0xbee17d87d30fc2) (w 0x254c191c56b0f69 0x107e17d80810ad2 0x151c66281a71695 0x2945a1853c88c3)))) (q (q (q (w 0x2fd45208ac50712 0x2042b4850301a2 0x2cf42a488ee891b 0xf5c66884bb0882) (w 0x1fbc27186b51606 0x191c23085a1091a 0x123620f808105f6 0x12343e881a70fbd)) (q (w 0x3ba20fc2fb083e 0x2a4197828d06ee 0x91c53c883f0162 0x107c3f487d901a2) (w 0x10fc0cc82fb057a 0xdde33284fe85f7 0x1e543fa831315e5 0x15ac0408569087e))) (q (q (w 0x104446f441f8102 0x15cc2fc8c4b0b8e 0x18ec62688591306 0x2042b5843f0f6a) (w 0x10fc3ca84608823 0xbec208841f0102 0x30dc3a989228823 0x138421089450886)) (q (w 0x3bc45480111762 0x66432380d101d6 0xbec3d68261087e 0x111437a42fb8822) (w 0x33c57587750dd6 0x2c0c454850f07ae 0x1fd2208c6b509c6 0x6aa210c7f70ad6))))) (q (q (q (q (w 0x10844158cc509c6 0x1e020d5c0810fae 0x1ebc5498a510876 0x6ac2d081230256) (w 0x6ae0408569087e 0xbec0d5841f0f6d 0x16845288ce88357 0x2040d587e11696)) (q (w 0x2dd43d641ab85f6 0x6ac15e83770f7a 0xbec09680810ad2 0x331408e831e8357) (w 0x8fc04b89d50fae 0x191c21084130556 0x6ac0408569087e 0xa6c55a8540812f))) (q (q (w 0x2cf217dc2ab17d2 0x12ea18fc441198e 0x218428683d719a2 0xbec3d7437789c6) (w 0x169429e85f90c0e 0x10fc04b85a10712 0x25e0d580810ad2 0xbee554822b19b9)) (q (w 0x107e22580bb08b9 0xaf42098cdf0ff9 0x25c29f80810ad2 0x336a04bc43f0356) (w 0xa440d68b2d1322 0x2bc49d41ad90b6 0x140c23289028523 0x25c1aa81ab0502)))) (q (q (q (w 0x31c11644218cca 0xba414880eb035a 0x10fc30c8421015e 0x4b429481ab0ad2) (w 0x6b604b80810fae 0x2cf418f83330d49 0x143c1eb83771156 0x331427186b51606)) (q (w 0x4b432387d7035a 0x197a0d6c0970102 0xc74596899508aa 0x1042116c2530c76) (w 0x8b466287b50ad6 0x14a409681ad04c2 0x20421f81990c8e 0x22020d6c0970356))) (q (q (w 0x1c2c2f081d10b66 0x10741098a3d176a 0xd841ae83c90e4a 0x1efc35a850f07ae) (w 0x8b6271812705d2 0x216c262892b07a1 0xa462d0885910de 0xc763ef80af17c1)) (q (w 0x4fc18e822d0f55 0x19840528c84845b 0x140c56285ff1686 0x4fc148822d0f56) (w 0x15a41c4821d0a7a 0x168404b81ab0102 0x6140db422d835a 0x2d7c18588e5184e))))))) (q (q (q (q (q (q (w 0x6b411682a702ba 0x6ac0408569087e 0x175a116c2bd035b 0x6f465c8c3b193a) (w 0x13c021895f0ac2 0x30d429f861d001e 0x634153825315a2 0x1b2c1d8845e8523)) (q (w 0x112c05d8cb91976 0x221c153861d0522 0xd540408569045a 0x10fc0d581ad012e) (w 0x25e63980f08103 0x217426d82bb19cd 0x7c64a81ab8996 0x18f46548500835b))) (q (q (w 0x8b6446885f045e 0x1f82148c0d10355 0x328c2a142bb937e 0x1ed44aa87aa8617) (w 0x7c65e831d8f52 0xe242c08caa863f 0x31243d743778b42 0x6b418f8b2f0763)) (q (w 0x7c21b83770996 0x132c2d341ad88ca 0x1ed40028790863f 0x1ea407f82510f6e) (w 0x6b41aa831d1076 0x21f408e8377197a 0x119400f84cb086e 0x11c1db40058c46)))) (q (q (q (w 0x2043d9401f8782 0x310412f85008103 0x119444c8773039a 0x8fc26585290c46) (w 0x2aa207fc419000a 0x30b445b80ff045a 0x8fc2c6843710ba 0x204265800508ca)) (q (w 0x2f7c4f740ff8f5e 0x32320d6c0d10662 0x214c33583990bda 0x736199832d1336) (w 0x11d42378b171969 0x32c471422d8aa2 0x22ec2db8c31162e 0x21633880851242))) (q (q (w 0x225a12fc12114d9 0x21649080850162 0x132c42e87730f79 0x3fc0408355061a) (w 0x30c4635430d800a 0xc7623888390886 0x14d458c83df044d 0x3064419814d01c2)) (q (w 0x11ac34685f5176a 0x155c1cc831d0196 0x6b40e68667045a 0xc54199832d0a46) (w 0x217443e84db023a 0x146c3c141ad8a46 0x11a407541cd8f22 0x18b413182670bea))))) (q (q (q (q (w 0xb6416d865f122a 0x148c1af835d0d6e 0x89c09481cc844f 0x21426d84e909ce) (w 0x191c0d6825f0996 0x22844f840858996 0x1eac0638c95054e 0x6ac2c68437116e)) (q (w 0x30b20d5c3290996 0x19c41af85b30426 0x217443e84db023a 0x132c0cc80850356) (w 0x3fc18680050102 0x11d2042c3230f6a 0x2cca07fc0cf0732 0x5644e641ab8886))) (q (q (w 0x6c41e041598996 0x2140ac8080835b 0xb5a002c7b7000a 0xaf400240858686) (w 0x736198893282b3 0x2cbc14883b10575 0x89e04084cb02b2 0xafc04982cb11c9)) (q (w 0x26a43ae89a30c0a 0x24e2658b2f0aee 0x3c402989a70e21 0x21f408e8093014a) (w 0x56426580050c46 0x24e11383550102 0x142be843705f5 0x24c0ac80810996)))) (q (q (q (w 0xa9c30e8b7c8103 0x21940024093831a 0x294c11240058102 0x18dc19a866e8103) (w 0x89e223847e82b3 0xf2c21885d1169d 0x5bc5d2422d8392 0xffc2f7846e82df)) (q (w 0x5bc50d425f924e 0x98e12380a90162 0x1fc2148c17b1335 0x130442e42bb800a) (w 0xbee094878285af 0x144151430d8f5e 0xdde27882d6863b 0x6f40da853902d5))) (q (q (w 0x26ac4e686208763 0x18f4260888d0cbe 0xec403180de87af 0x228414d800b04b6) (w 0xd941b789ab030a 0x223432f865b062e 0x1c3406380e88763 0x103429485748823)) (q (w 0x104416b849f0843 0x1e1c3e280af00ba 0x47444687d50f36 0xc5c1bb83b10272) (w 0xc5e31e84c10cbe 0xc5c15e84490841 0xc5e31e84c1111a 0x143ed840d19c9)))))) (q (q (q (q (q (w 0x29fc40043b1911a 0x15bc561840d06fe 0xec440287c51006 0x18741eb865b0b22) (w 0x130431383170bf6 0x302218bc3770c7a 0xdb432f437789e6 0xc5e31e84c1062e)) (q (w 0x295c18b84c110f9 0x188444c43178c7a 0x9921d8c4cb0826 0x2a0c18989fd0a76) (w 0x10545b143d78996 0x132c5508b8f084e 0xf5c55284118796 0x143dc4421862e))) (q (q (w 0x132c5eb443f8c4e 0x65a1ebc2a507ae 0x2fac14f81c910ce 0x3430f844f01b2) (w 0x2bc453444584b6 0x1156402879b0ae2 0x200426586270a32 0x10fc22287d50f8a)) (q (w 0xe7c23f444587ae 0x11a606289a888c3 0x2002235c44714ce 0x11ac3ea87c508aa) (w 0x111426586270a32 0x3a222c3d7087e 0x2a3424a8a2d12c6 0x115618b844714ce)))) (q (q (q (w 0x132c4d480a5114d 0xab440285710faa 0x11a2235c44b1002 0x197c13286010716) (w 0x1f142358b13142a 0xf5c22284cb08aa 0x1804185443f887e 0x16b432d89fd0bfe)) (q (w 0x132c208838f07a2 0xec418b83d7087e 0x22844d5430b8842 0x19b218bc2ab06ca) (w 0x13d423043659772 0x2d6438a800e871f 0x13d4213839f0e96 0xf5e2fb89ce8763))) (q (q (w 0x46077801101d5 0x10460be83991285 0xf220a7c14f0a65 0x288c36d44218dfa) (w 0xbd4652443f8a5a 0x115625483c8888b 0x3bc01a80370aad 0x2a041af4461962e)) (q (w 0x93401a88e288d3 0xa2c147801101de 0x11fa235c9e108d2 0x1c02246c5fd0c12) (w 0x27ac1bd849f84b2 0xac448f8c4e8957 0x13062bf8a4e8977 0x50c37781d50345))))) (q (q (q (q (w 0x1346198866c8287 0x211226bc5a113c9 0xf845ae44ff936e 0x146e19888368a33) (w 0x25ca298c4030d71 0x1be42a945398992 0xadc431453b8aaa 0x11042738cd4856f)) (q (w 0x2bc05484b70d1a 0x3b229fc7490162 0x1c7c29d4543806a 0x159e27a8a748a93) (w 0x25f22bac4f114e9 0x94c152899f009a 0x15fe05486848afb 0x148c5df86b706b1))) (q (q (w 0x34c5b2894486b3 0x148c5df827681a7 0x169646a8b8c84ef 0x1b722d3cb390a19) (w 0x9ba2d6c5230ada 0x33822ebc0af05ee 0xe2455e4621805a 0x1aec1e04639949a)) (q (w 0x198626383d08cb7 0xb6016802908bd 0x1982333c8f317d5 0xeac4b0466189a6) (w 0x12fc1e843ab8c36 0x1a26223886c8cd7 0xd82352c48707a1 0x143235bc1db03aa)))) (q (q (q (w 0x112c39b46cb977a 0x2c4171816e8deb 0x21fc47484450152 0x2d4a0b7c247051a) (w 0x309411246f9815a 0x1b5c34686e5019e 0xd841ae81f30dbe 0x1cb6513828a8e1b)) (q (w 0x6da39ac4f11571 0x131c22e4737847e 0x1d2e1bf8a4a8e8f 0x27e014809f001d) (w 0x13623a9c5ab18c9 0x2ac23acc3cb079e 0x184c3a045858b0a 0x1d7600480c48c27))) (q (q (w 0x1742267c4cf07a1 0x1923b9c5dd045e 0x127c1ba4065847a 0x127e3b985e6847b) (w 0x1d123b9c43113ad 0x32623a2c61f0686 0x182a3bac22f1356 0x168c60647878942)) (q (w 0x1efe09585108f2b 0x15023e8c35711b9 0x2acc2b947d39356 0x185c46f47d7952a) (w 0x4ce12181328fb3 0x1f662e384fd0fb1 0x1d9a360c6c10cdd 0x2114162864f143e)))))))) (q (q (q (q (q (q (q (w 0xa7a3edc62f1052 0x1f7630f825b01b2 0xeee03183a30775 0x29dc535809b001d) (w 0x20ae26483d08fbf 0x19b23edc1230fb5 0x4b43ed4833977e 0x20ee25987db8a1a)) (q (w 0x12923aec00d0eb9 0x2b3a015c45b0056 0x74c1af44a58662 0x4b4198846b094a) (w 0x2b8410788de83a7 0x20aa107c63b0cf2 0x28e454d446b897e 0x2c42bf483d8716))) (q (q (w 0x97e1fe825e8aff 0x77e16881df0409 0x4c43f4205836a 0x1e6a168c9370162) (w 0x1f563ea83fd815e 0x26f2420c0150701 0x213e23a846f0bde 0x166e34587610b35)) (q (w 0x4d609a84cd0871 0xf1625e83c50971 0xf4221cc451118d 0xeb40c944518b86) (w 0x5844f641938c3a 0x263a0b0cbe9123e 0x190c1a843ad81b6 0x1d721a8c2530636)))) (q (q (q (w 0x112422f845b098e 0x102424488da8973 0xd6c337866d03ea 0x2114317897707c2) (w 0xf6435c448985d6 0xd841ae865503e6 0x2bf225ec52d1446 0x24f44824643815e)) (q (w 0x2b04429466f8c92 0x1040694851933a 0x27bc623828f0022 0x3841ae40d381a2) (w 0x17a4539867e90b3 0x754328462d8c5a 0x1d9a1adc2ef06b6 0xb5a33fc82903fe))) (q (q (w 0x132421742d789e6 0xdde3208376885f 0x1dca226c44d0ae9 0xd1c0b045758b02) (w 0x1dce2fb8c9c82c3 0x50a430c1c91881 0x2a466641438ada 0x11a6197846890c7)) (q (w 0x1eda230c56b08c1 0x8fc57c43238646 0x24e0c6809317d2 0x6da432c43714f9) (w 0x1e52433c23f0556 0x96c07d4795870a 0x21be45189b081f7 0x21ba440c2ef1591))))) (q (q (q (q (w 0x22cc47e486f8c32 0x23fc101855e910f 0x106a101c6150bfe 0x139c360442d885a) (w 0x22865f987770792 0xbd45bf81d911d1 0x229e0e88532914b 0x22a61528be90535)) (q (w 0xb1616382c50515 0x2f32163c0b91531 0x42c42248b38806 0xffc3b341098212) (w 0x7242e8410b8802 0x23f460f84190b62 0x15ec44a85850366 0x18942fd886d086e))) (q (q (w 0x1e3c3d544018b16 0x22de2668a428f1f 0x103622484bf0819 0x1cde158815d0e6d) (w 0x277245dc55110d1 0x57c0df48c780d2 0x23764d6890682bf 0x22f246fc6bb0771)) (q (w 0x2b45cb48bd84a6 0x4843248b530d1a 0x3c402c82248c93 0x1a2c34680ad0dc6) (w 0x32438d8a13124a 0x74c16e82ed019a 0x334324812d094a 0x15ac53f41d383a6)))) (q (q (q (w 0xbb60c688be85bb 0x172e07585cb01e1 0x86e10d82ef06c1 0x7ae0f583f70b61) (w 0xfde2ca8b8316fd 0x1dda324c4e30cfd 0x1c6442046e39746 0x24f45308b310b96)) (q (w 0xe461c884628e33 0x1e238dc99313d5 0x1a438740798476 0x22fe2c588e68e1f) (w 0x23be30289d91579 0x28a2479c6b716fd 0x12f428848ff8966 0x193a25ec4b305e2))) (q (q (w 0x193e257850b07b2 0xf420afc06902bd 0x49c25e4903885e 0x241e4dd8cb6897b) (w 0x24460688b71166d 0xc4c3ba89690e01 0x220c4e44775847e 0x249648f87aa9107)) (q (w 0x30e2495c4030aa5 0xc4c3d54935886e 0xf761ee89129277 0x2462489c0050f75) (w 0xf7c38c49438192 0xf4229ac5350a66 0x25122b3c44d0ace 0x20f41de452f8a5e)))))) (q (q (q (q (q (w 0x13241c84719874a 0xc9619287aa8723 0x1dd6189877506f9 0x1eaa4a9c5511201) (w 0x17452a42b38566 0x212605f884892ab 0x202440f8cad0f9d 0xa426049598fde)) (q (w 0x16241c48a4d119e 0x17e42fd87b50983 0x117a467c2610e82 0x20e41f880a50e96) (w 0x20c64143f189c6 0x14d42c8812b0f0a 0x51c291856d0dde 0x17ec65683f10196))) (q (q (w 0x239c3a08959119e 0x215c15685890af6 0x15ec3db82b3056e 0x2bb2041c2b70f52) (w 0x2dbc469821311f2 0x1f14496880302ea 0x17ec26080831002 0xd542bd87410bf2)) (q (w 0xacc42b82b704c2 0x270459489548107 0x2dbc57681a503aa 0x5d40a3856d1902) (w 0x162433e8082834b 0x189430888028107 0x17ec26045358af6 0x147a260cc890bf2)))) (q (q (q (w 0x161447e456d8992 0xf4420c84150996 0x281c28f84990ada 0x16243f2856d886e) (w 0x15b22c2c0830c4e 0x2c8c3e3456d8b12 0x15ec406474b81a2 0x1d2e3a187ff0e96)) (q (w 0x20c15b85850ada 0x32843d040838566 0x1fa22b6c2471902 0x189c0a3856d0dde) (w 0x17dc52b857b119e 0x2fd43c9456d8e82 0x16442b68b470f82 0xdb42fb865d14ae))) (q (q (w 0x162408e88570e82 0x984260456d8c4e 0x4dc2eb87968983 0x1d2c3f24585828e) (w 0x233c1f887b68c4f 0x1ea43a085fb0af6 0x1e5c0d287a08e97 0x1d2a406c79f0f26)) (q (w 0x20e642b82ad192a 0x1f1440081a50a69 0x4dc31388390fc6 0x25641aa82f7101a) (w 0xab433e857b11ce 0x1fb229ac58910ae 0x1f3440b881d034a 0x14d457687b4834b))))) (q (q (q (q (w 0x189c64a83f08a6b 0x1f9c3f4892d0b0a 0x25642fd83550a6a 0x19f42bd874111ce) (w 0xfc62c48857055a 0x20343a581370c4d 0x15ec473895906aa 0x162433e87c501a2)) (q (w 0x215c15683f10f82 0xfc43e0824714b6 0x19f41568959034a 0x130442b857b11ce) (w 0x162404183550ada 0x802041c2b3056e 0x7e42db817b1236 0xb444e541a5866e))) (q (q (w 0x5ec5098200855b 0x7e619b81f90b6e 0x190427d88b510d5 0xcf417188c48403) (w 0x1c9447087090162 0x17ac22083970c9e 0x2d9423881ab08ea 0x91c068828d02f6)) (q (w 0x5be0a3816e8567 0xa2c16281f718e9 0x1d7c23142c5851a 0x319a1f8c4a70c9a) (w 0x91c41f828d03ee 0x14d61d183b68983 0x4f22b6cc110e6d 0x1960ad80bd00ca)))) (q (q (q (w 0x296c17b84b311a9 0x189e15287aa8b0b 0x16c2384c24b16f1 0x28040af870f118e) (w 0xc2c155823f0b1a 0x2374333415f886e 0x2fa430f81150532 0xc9c16989ea8ccf)) (q (w 0x8f464342d3935a 0x31140108390847b 0x13d4278847b07a2 0xc9e18588f70cce) (w 0xb4a23dc3f30b61 0x178c2bb871b04a6 0x10dc185836f1402 0x15dc1d287148ccf))) (q (q (w 0xec42e885e48e1f 0x13d411343b1886e 0x1c562e888b1044f 0x106e1cf84f50835) (w 0xf4427884bf0a2d 0x1c542f185ab0836 0x2fa41a4834700fa 0x25e411e813906d6)) (q (w 0x10dc387861f0012 0x1c542f1451782be 0xd1c1b181e90e6f 0xd8e30f843717d2) (w 0x12ae117836f0955 0x178c33381c90e29 0x199e1bd861f086e 0x7a423d832710b9))))))) (q (q (q (q (q (q (w 0x12ac33343278616 0x12ae47b861f06c6 0x259c33d86030e35 0x199e30f834909ee) (w 0x58c3bf802111d9 0x12ac0f4832705a6 0x23dc30f830b047a 0x57c21b870f0cce)) (q (w 0x58c1b1851682c7 0x10dc387815f0cce 0xf441f985e282c7 0x121c39a851f0ba2) (w 0xa541a3836706d2 0xb4e21b870f0c3e 0x4e403e841b0cd5 0xc2c23d83f303c2))) (q (q (w 0xbdc5bf407d8012 0x1d1423b8a1c83c3 0x13c41e885ab039e 0x174c03e885d140a) (w 0x240cb816305a6 0x10dc387858102be 0x1c3c30f83b10e6e 0x133c28f407d886e)) (q (w 0xc9e09b84c312ea 0xd8e289842f0cd5 0x32f43e7875b1031 0xfe42c8875a86cf) (w 0x205c0578391004e 0x32f41c387cd0f4a 0x1e4c3ad879e86d3 0xd9e65e836703c2)))) (q (q (q (w 0xe421d8c0a50721 0xd9c2c883f9004e 0x15d41c383690762 0x1d6a1b3c4370e1e) (w 0x1e9c3e78819015e 0x13c41b383d086d3 0x1eac0af836310ba 0x10dc19389ad06f2)) (q (w 0xb4c152830b00fa 0xe7c113407d82c6 0x147c278882a844f 0x58c03e83710a3a) (w 0x1f630f8437044e 0x1f427b83771205 0x1d4a03ec61f044e 0x1aac1d741638472))) (q (q (w 0x10bc2648b630a02 0x2421b83cb079a 0x29241e8423980fa 0x2afa169c34906ee) (w 0x118c1d780210aee 0x10dc1e884bf16c6 0x2f92193c38b0012 0xdc44fd43638742)) (q (w 0x2ddc3dd436786d6 0xbc06187ab06d2 0x16440f585b103ce 0x178c4c28569076a) (w 0x129c00583670bca 0x268420b851d10ba 0x22dc1698009086e 0xc9c1b1815f0616))))) (q (q (q (q (w 0xa944c0402f8716 0x211416c82f70f56 0xc2c3c887bd0f76 0xbc5b183b9094e) (w 0xb4c21b88b70716 0x147424c851e805f 0x1f411c802e82bf 0x1f617b8b3a805f)) (q (w 0x1e4403e898d0f55 0x129c589830b0f76 0x94c4f1407d90fa 0x2bc5ec4239854a) (w 0x16bc05282390f56 0xc9e08e858d0b02 0x1df402280430531 0xc6c11c800f17d2))) (q (q (w 0x11615282530926 0x1143d580af0b5d 0x11405285ae808b 0x140c09c811d17b2) (w 0x96c14b80a2808b 0x3c0d0810306ea 0x18c25d81cb03d2 0x114c1df84590b62)) (q (w 0x2b4c20b885d0712 0x307c65480570832 0x114155823f185a 0x10dc1858503064e) (w 0x1f409c83d11626 0x634433404585a6 0x16c40e481e70ba2 0x8fc2c68c2d183e)))) (q (q (q (w 0x27b416a407d8616 0x28e1df806d001a 0xea42ad8941001d 0x16c40f381e90146) (w 0x217425084491626 0x1f418588fd0c3a 0x12fc67183cf081a 0x214380407d886e)) (q (w 0xb4c03e8a0106de 0x128c250843702be 0x16c203ec4bf10ba 0x1f42e8849f0392) (w 0xb4c21b830b11fa 0x338c193840d079e 0x140c02284bf02be 0x28b2022c02f086e))) (q (q (w 0x187c06c89630e6a 0x36c22686a480fb 0x1f400740a38c3e 0x11601780450146) (w 0xd1c38085ab17f1 0x28e1e5834317d2 0x226c280857d01bd 0x2c4c21781fd0136)) (q (w 0x1eaa06fc3cd0796 0x112c4364103859a 0x7f4280899f018a 0x1a2406f8b13085e) (w 0xbc02283cb079a 0x116317890a805f 0x2e1206fc6a10f55 0xc4c44141cb8b22)))))) (q (q (q (q (q (w 0x102a11cc2a50826 0x76413742998556 0xb4e17a8b7f03b3 0x1b9a16ac56d16bd) (w 0xbe4172896f0a92 0x15ac28888450682 0x18bc40188010a46 0xc9e27284df09c6)) (q (w 0x364007806506e5 0xa941298885022a 0xb941948b6880cb 0x2114032834105f2) (w 0x1143db87b50a22 0x163404982d5064e 0x48c31782a5047e 0x2c942ce404589be))) (q (q (w 0x2bc4032c3d90846 0x298c0528b770a22 0x194c29582d905f2 0x139402287a9000e) (w 0xbc091868309c6 0x1e0a022c62f0f56 0x144408e83730486 0x2ddc57881db00ca)) (q (w 0xb6453180a502c2 0x1ea400386530a56 0x1394271862f054a 0x2f45ac800e8127) (w 0x2ce43c888850622 0x24c26d8253054a 0x1eac02287db0cca 0x111c24a8754808b)))) (q (q (q (w 0x107c310800e8127 0x12cc3508790817b 0x1ecc3dd87ab008a 0x1a1c4fc4045805e) (w 0x259208ac3750e06 0x16c4045814100ce 0x17942f1858103d6 0x82c033c13d0876)) (q (w 0xc3c48f836f0b92 0x15f44be81150622 0xd244b882cd133e 0x50612982a51026) (w 0x25c41668067133d 0x1c041878311054a 0x834105818f0606 0x166436b4067923e))) (q (q (w 0x10142df876f0de6 0x17a431885550aae 0x12cc32a8653146a 0x330441287a7103e) (w 0x7bc4bd818500ce 0xa940b6891f17d2 0xc4416c814104a6 0x25f43de4067861e)) (q (w 0x19e12982a500ce 0xd242be811512f9 0xbc02280670f7a 0x1163d58253054a) (w 0x10c43a985770145 0x18400740678692 0x4f462f843b0772 0x46c22c80391116))))) (q (q (q (q (w 0x1dd411c873b0a82 0x11420983131442 0xbc3d582a504a6 0xb601681688073) (w 0x9e1c5802708bd 0x31c022c7d501d5 0x65c007829f0fba 0x112051c6030bee)) (q (w 0x1ffa022c0c701b6 0x28c02289470b4e 0x10ec2f185d10832 0xb40f6802700ee) (w 0x2fa403383470aee 0x18042fb83430e02 0x10ec09e4027823a 0x275401385e7005b))) (q (q (w 0xd0c38083470fa6 0x1354002865d094e 0x9e5f485a90cc6 0x9c14a82870f61) (w 0xd0c3808067000a 0x197431e86010bee 0x9840178be90b52 0x2b9409e40278072)) (q (w 0xbb40c683b3106a 0x21ec3c58b0d0876 0x16a401382ab0b1a 0xd0c0178be90e02) (w 0x9e1a389ab068e 0x18fc32b87010bc5 0xa4c23f860b0832 0x15cc2148a69073e)))) (q (q (q (w 0x8f430f84471132 0xa642a085290c3e 0x144014045804e 0x1de00287b080cf) (w 0x1da051c0050ffd 0xf7c5b64045808a 0x2c406b80ec822b 0x1c5c1c088410006)) (q (w 0x167c3b087690d66 0x1bbc1ef85631706 0x148c0a38a4b1422 0x135405081008237) (w 0x72a050c49d1536 0x200426a865d0faa 0x21444c80a10f8a 0x98415e82990a82))) (q (q (w 0x21436881ce810b 0x170c0b183d0810b 0x2142ff863d0ee6 0xe402285770c3a) (w 0x10ec03f4045804e 0x8442f282a30092 0x17140c880570c0e 0x15e2bb861d0596)) (q (w 0x1f1440087d51709 0x46c3db407f84c2 0xa0465e87a90f6a 0x15c01c80050c8e) (w 0x1140138299045e 0x125400740278a82 0x301a022ca1d13be 0x2bc51780f10066))))))))) (q (q (q (q (q (q (q (q (w 0x202c3e4879f0246 0xf7c5088a6080af 0x92c05785330f42 0x2e343b1826f0be2) (w 0xc5446b4085828e 0x148c09180af08c2 0x21604287cb0f26 0x1e740a380af04dd)) (q (w 0x32f402b80850f8e 0x26ac0f7831905b2 0x16441d2807e80af 0x64415e85df0ac2) (w 0x98402b85770b8a 0x15e4d5822f0632 0x15a03fc0051001 0x15e01c8027005e))) (q (q (w 0x15d46548231060d 0x26ac11780570b02 0x226c55d4057804e 0xc5c0c2886116b6) (w 0x15c155858d10f6 0x9c18c89ab045e 0x2e2a013c03904c2 0x1c1419c4057895e)) (q (w 0x2c45cd40858dae 0x94460c82828143 0x46e2f689768203 0x270c3ad80a507e1) (w 0xbbc3704141828e 0x46e08d826a82c3 0x58e4a584a70b49 0x1e5a003c0070f55)))) (q (q (q (w 0x7a42d8416996aa 0x95c05d827c831f 0x72e26e85cc8177 0x2f020edc2eb1189) (w 0x11243a341eb848e 0x82e475897683df 0x20fa108c0d10f61 0x5b456a423d9396)) (q (w 0xa4e05480ea8507 0x194214ac2f70ca1 0x1b6a14cc2f5187a 0xad43d5426384c6) (w 0x2254035813a8547 0x21f408c875d1342 0x17ec265845d0cbe 0x15ec33e86250bee))) (q (q (w 0x280208cc8750b16 0x81e10381c90b62 0x179444381b3157d 0x81c2e841b3886e) (w 0x21b4031877d0366 0x10042fd89a1082a 0x215c08c86250cfa 0x20c2c588bf0af6)) (q (w 0x6ce45f87bc8233 0xe2420684350781 0x1f843078798840f 0x129c26687ab09fe) (w 0x6cc15b885d10ea 0x1eea0d9c1190b1e 0x46608c81b3192e 0x10c41c281ad18a5))))) (q (q (q (q (w 0x6ce26a8a42835b 0x2d8a152c3110f55 0x184411342b59856 0xade270850a844f) (w 0x117a15ec73b0f55 0x2b436f42cb8c02 0xb364798bb4815b 0xe6a16ac57710c9)) (q (w 0x3043d542ed87f6 0xbbe25989388183 0x143212bc2570f55 0x3dc34b43038952) (w 0x4840578c5681ef 0x25dc0e88c16860f 0xc4617386b706c2 0xc4e0dc82730379))) (q (q (w 0x1eaa0aac1550f55 0x9e43d5427b84f6 0xc3e18787aa84f3 0x1eaa13ec27d0f55) (w 0x984062427f84fe 0x9c613887aa818b 0x1eaa061c0c30f55 0xac43d5427384e6)) (q (w 0x56e0ad87aa8563 0x1eaa18ac8470f55 0x94c3d542a7854e 0x95612a87aa84a7) (w 0xb020aec15d0f55 0x98415c42c184c2 0x59613081648573 0x1eaa0b5c26102d5)))) (q (q (q (w 0xc243d54317922e 0xc9e4cf87aa8613 0x1eaa18dc31b0f55 0x23943d543419292) (w 0xd1e4cb87aa8687 0x1eaa1b1c9b50f55 0x124c3d543679442 0xdae42587aa86d3)) (q (w 0x1eaa1b7c85f0f55 0x1c443d5437190e2 0xdde4b887aa86e7 0x1eaa072c0e50f55) (w 0x98455e4379911a 0xe1e38387aa8703 0x1eaa1c8c7550f55 0x2d7c3d543a1986a))) (q (q (w 0xed643c87aa8763 0x1eaa05bc0b70f55 0x98404a438d871a 0xee64f887aa812b) (w 0x1eaa0d0c2610341 0x98444d42a98552 0xf3620f87aa8797 0x1eaa1f8c6f50f55)) (q (w 0x15f43d543f39116 0xd461a887aa87f3 0x1d72200c2610971 0x22a43d5440b84c2) (w 0x105645e87aa8827 0x1eaa20dc26111dd 0x24c3d5441f8eea 0x2ee05d87aa8127)))))) (q (q (q (q (q (w 0x1eaa05ec0bd0f55 0x98431c42398472 0x10be4ff87aa84c3 0x3b2189c3130f55) (w 0x42407744359396 0x11360588cb08213 0x2eda0b0c2df02c1 0x1a2403e42df9486)) (q (w 0x3c2238a1c88a7 0x114e2298447092a 0xf4223bc73f13cd 0x28741e584870056) (w 0xae34484470bee 0x159c06e8735050d 0x121c4c383d0850f 0x11f442e43a7874e))) (q (q (w 0x287400783a7874e 0x1a242298447050e 0x13c40158ab888f7 0xf3404d848707a2) (w 0x3623d8689001a 0x290c0078689074d 0x2e4143800d0172 0x1a242298447001a)) (q (w 0x1302006c44708ba 0x5340a888c505c6 0x1e42015c24704da 0x1ed43dd802b015e) (w 0x2bc17b89388057 0xac3cb87ed050f 0xe9e11f8c1e8057 0x63c1d3813b0a39)))) (q (q (q (w 0x123444a806b062a 0x109c27a80c70056 0x129c266808d145a 0xf44243809b15de) (w 0x132c264807d097e 0x2c6c3da418f801a 0x14741b680bb027e 0x63c1b482bf0f52)) (q (w 0x31c22f837f0056 0x89c21384f5088e 0x129c266808d00fa 0xf44243809b15de) (w 0x3426584c9097e 0x12fc1e883ab0f6e 0xae223800d0992 0x1f622383ab0f6d))) (q (q (w 0x1eb43da89d30f51 0xac06e8043112a 0x187c1cf84871566 0x1f603e8447071e) (w 0x16cc216804901b9 0x13d4243802b00fa 0x111c1c7861f073e 0x3425f84c907a2)) (q (w 0x2b345828474801b 0x126488896a8057 0x19d203ec1d5114d 0x23630b864109f6) (w 0x1f8a05dc30b0f5d 0x1eec3d980bb001a 0x1fec01788108177 0xcdc05d80050fda))))) (q (q (q (q (w 0x160429e40bb8666 0x59206ec3850b46 0x14f422f802903ce 0x63e2fc85fb18b6) (w 0x1672113c2eb02c5 0x194c4bb831587c2 0x1cc35c436985d6 0x161c0ae8544870b)) (q (w 0xe3e2c0865a82bb 0x7fe0fd81ff11a5 0x2e745d481470629 0xbcc5c943158386) (w 0x45434942f385c2 0x148c2b5853310fe 0xeae2f68650822b 0xbba1e6c3e909b1))) (q (q (w 0x10ac50642ef85ee 0x10ae3df8780884f 0x1e22216c6430f19 0x10b2229c79d0c86) (w 0x114c21580530b0a 0x10ec21483d1098a 0x14c20e83e9086e 0x16041c483bd076e)) (q (w 0xbbc3cb43b7894e 0x286430e887f0fda 0x126c52680a5013e 0x1e5409f84d90892) (w 0x143ac83af03ba 0x27e28183b708ca 0x48c28888cb01e1 0x2bbc052879105df)))) (q (q (q (w 0xfa625385810712 0xfa41fe82ef0f35 0x129c2c08389013e 0xbbe26580a2813f) (w 0x7741f4c13f0bad 0x20443ce8759075e 0x77604f82ef076e 0x1792186c30d01e1)) (q (w 0x5941e881af082e 0x316c29e802303ce 0x10dc2c083890bf2 0xff63be84c9081a) (w 0x4e4526802100d9 0x268449a851d0836 0x1df421b85810712 0x10b629384508857))) (q (q (w 0xc36029806b0619 0x1b428e80890bc9 0x3c54e80a5061a 0x160421b8ad31342) (w 0xff4216842b0712 0x7743be840d0992 0x106c526406d876e 0x2261c480690042)) (q (w 0x16040ee877d00da 0x18bc2c8829480db 0x210c2fc88130a7a 0x342238389128e) (w 0x6be0d7816483bb 0x126426c83e918a5 0x2241e581dd052b 0x1f5c4088aef0b02))))))) (q (q (q (q (q (q (w 0x27c036800d0f3a 0x2bbc04d81dc861b 0x2340f088128137 0xa42a285910baa) (w 0xf3424c809b001e 0x20443ce830d0782 0x1b4577800d0fae 0x1b62c08389013e)) (q (w 0x203c3d188c31045 0x19f4046809b9042 0xe3c1e085450baa 0x16041c480210052) (w 0x26a04fc00d15de 0x27c1e587df1086 0x26e223800d15de 0x27e00687d70529))) (q (q (w 0x18a411681ad02c9 0x596629858114de 0x594410809f0f45 0xf3462983c10046) (w 0x26c24c847909b2 0xe2400683a50fae 0x26e03683b70b02 0x208409f85d70f45)) (q (w 0x6bc2f0409f80da 0xa420b840f169e 0x16842b980950d76 0xe2404f8bd31576) (w 0x1b440283b70b02 0x129c49c409f8136 0x87441082f7015e 0x1b41c487a3013e)))) (q (q (q (w 0x4640c7874080db 0x177204fc5810712 0x105c04f87590b42 0x15ec20783af0766) (w 0xe241db809b00da 0x1df426c406d8b02 0x984302806301ba 0x102c2008a4d1576)) (q (w 0x16041c4806d0012 0x112c1c980c480db 0x1b422d84630c0a 0xf42036c5810712) (w 0x3c06e8063151e 0xb1c30284490702 0x16041c4845b127e 0x10a41dd409b80da))) (q (q (w 0x112c1e88381001e 0x14d204fc5810712 0x2932062c3d10852 0x131c062809f176e) (w 0x1604036809b09a6 0x2241c7409f8712 0x1b404d84c7013e 0x3a036c5810712)) (q (w 0x7bc30280c5071a 0x160406088c9149a 0x2261c4806d07e2 0x1b404dc3f1001d) (w 0x10c400f409f8712 0x18141b540c5818a 0x31404f40dd871a 0x160403680dd0712))))) (q (q (q (q (w 0x4660928510813f 0x1e743c48c930f8d 0x1f8a08cc41d0232 0x4620b2cc950422) (w 0x2934052840d0112 0x3c00f843b094e 0x116c1f8858101ba 0x27c224838900da)) (q (w 0x5742ed83128233 0x7c02380510232 0x29341f880dd001e 0x1604036809f0892) (w 0x4943c440478712 0x14c0788119823e 0x10340448047077a 0x10ec2248a4d014a))) (q (q (w 0x37404f800f003e 0xe242c0806d07e2 0x4741be882e803f 0x13e027831c808f) (w 0x2cdc48088bb02e5 0x1b605884e301a2 0x3442b781750091 0x2262fc83da8093)) (q (w 0x109a04fcc8f0685 0x29c2e540dd80c2 0x24f44e340a78cde 0x138c434411f8b96) (w 0x576166835c824b 0x1c2c23880d10671 0x5ce46d88a10882 0xe120c7c161043d)))) (q (q (q (w 0x12bc25481d5016a 0x25dc0968c3f06c2 0x6b631782eb108a 0x2d520d7c4df0605) (w 0x18c428884bd07fe 0x5fa0eac4b30ca6 0xb6c444417f8082 0x7860e888e883bb)) (q (w 0x1b5c2f4871d0a75 0x2ee203dc07b0cda 0x234a0f8ca3b03e2 0x20fa0bcc33702f2) (w 0x2b9a01ec8d3007a 0x20c41142118bda 0x8760068809000a 0x17ec22582b5001d))) (q (q (w 0xf9c0fe886d0816 0x26ac16b834b07a2 0x22bc4fa836f1556 0x3410e863b0996) (w 0x17dc3c787b8843b 0x3403b84cb06f2 0x26e420c84f880ef 0x1034552421f8996)) (q (w 0x26ac10681a0845b 0x140431e865f06da 0x16341d3823f09f2 0x87c116885d10fa) (w 0x132c006821d0cca 0x2c8c40d41a180ee 0x1ec40b28005012a 0x1dc00682810106)))))) (q (q (q (q (q (w 0x234a03bc1a10f52 0x4020d0c33718a2 0xa6a106c6690d1a 0x13a42034205840a) (w 0x253a085c10b0b6a 0x334340421d8042 0x2844106421f8192 0x1dc18587e2841b)) (q (w 0x35c001805e80ef 0x9863b6885c845b 0xad6265829590b6 0x1dc3f88331091d) (w 0xb742e18066859b 0x17dc31e837f07a2 0x332432f82650b22 0xc7c08e82cd13fa))) (q (q (w 0x2024265880110fa 0x99600f87e3056a 0x5740b08a3b046d 0x1bf40d787250792) (w 0x1ea20aec62f025e 0xa9413f41bf837e 0x8be117837c846f 0x31626284590189)) (q (w 0x1ea20ddc1bb0f51 0x5b449842b59182 0x3442ae855f072a 0xa3c1ca8282859b) (w 0xb34044832913de 0x22630a85c101a2 0x202a105c1470415 0x7c43b4283803e)))) (q (q (q (w 0xb5e2048106859b 0xc0e2f6892109a2 0xd7418381f30ef1 0x3c407583610066) (w 0x812185c0af05d2 0xaf40108343030a 0x56c153825306c6 0x81609087908043)) (q (w 0x31e4102813505f5 0x816266842e826b 0x1e6a17dc8570f71 0xf7416e430d800a) (w 0x7c3da42dd8b26 0xc7600687b08627 0x1eec15487b9000a 0x1ea400f8006863f))) (q (q (w 0x1ee418f87b3000a 0x73a18fc7bb0552 0xec40aa852904ba 0xd1c1d08343062e) (w 0x8400780d9089e 0x187c18f82a7110a 0xaa43dc80050f62 0x204a010c2530f76)) (q (w 0x143f1425d801a 0x2d8405383c88553 0x1cc0d78536814f 0xc7e2c687a8835f) (w 0xa4219cc2530825 0x7d40f842918b6e 0x46e175811a83e3 0x21420fac5851075))))) (q (q (q (q (w 0x18bc61f43438ad6 0x27e32c809e868f 0x1182085c3970215 0x5040b1434b8a46) (w 0xd8e2c587a88283 0x1ea2119c2330f51 0x55c3d44235846a 0x5560aa87a882af)) (q (w 0x1ea2114c2290f51 0x160c3d4423f847e 0xdbe2bc87a886db 0x1ea2157c2af0f51) (w 0xac43d442ab8556 0x90612087a88563 0x1ea2115c22b0f51 0x18c3d4406b80d6))) (q (q (w 0x56e0ad87a880c7 0x1ea2153c2a70f51 0x61c3d44185830a 0x6260c487a8830f) (w 0x1ea20c6c18d0f51 0x6c43d4406980d2 0x62e0c587a88363 0x1ea2151c2a30f51)) (q (w 0x6d43d441b7836e 0x6f60de87a8836b 0x6520dcc1b90f51 0x6640cb41958332) (w 0x59e0cc8166832f 0xb0215fc199057d 0x66415c42c18332 0xa4e06482928333)))) (q (q (q (w 0x20ca15cc23f0379 0x5ec2aa437d8b6e 0x1934299438183fe 0xe16136826f0be2) (w 0xdea1c4c2eb1271 0xe3611f837b8556 0xe3e094888119b1 0x9a42b185f317a9)) (q (w 0xe4e169808484d3 0x24140e08315087d 0x1dac3bd80a90d1a 0xbac08f893d0cd2) (w 0x20651d8080823f 0xa3c12681fb0605 0x10140b941c18516 0x2bec480864f02b2))) (q (q (w 0x138c2848b670c92 0x2f440e0428b8c5e 0x706317833109a2 0x9b2106c8630419) (w 0xc0e05880ed0026 0x8c0d887dd001d 0x6c615582b88047 0x6ec568815717d1)) (q (w 0x25c18541578556 0x48404bc0af05d2 0xc2e15883748573 0xe8611a822b039d) (w 0x11622384d50089 0xe960c682ab12f9 0x24ba11bc0c1046d 0x17bc06889230a9e)))))))) (q (q (q (q (q (q (q (w 0x9ac00c8152874f 0x1b5c1718249173a 0x1a7c52f43af8d8e 0xfc07643b18ae2) (w 0xd241bd4037806e 0x26e1c3809a807f 0x14a412d87871459 0x20f4241800f13ce)) (q (w 0x187c1c583831472 0x290a1bdc447092a 0x131c10043b38cc2 0x80641683b312ae) (w 0x232113c571044d 0x236451b43b78bb2 0x156450485b30be2 0xdbc38c43bb82ea))) (q (q (w 0x116406e813c877b 0xdec04d40dd8ae6 0x73c12c81568137 0x6ec119822902d6) (w 0x55e1b7818d037a 0x111c24a801f0135 0x22c0f2816a8137 0x90402580510372)) (q (w 0x26004843b0e26 0x1e72012c0250439 0x8240cb404b955e 0x96c06c87dd053a) (w 0x22e11a81be80a3 0x6f20cbc14704d1 0x23c20ddc18d06de 0x6c43f41bf8ae2)))) (q (q (q (w 0xb8c444401d803a 0x11cc201847083cb 0x8ce1b1862a843b 0x8d619985b7135d) (w 0x214c3b38bbf0a61 0x18bc291896f0cda 0x16540a685328483 0x9a627180fe84b3)) (q (w 0xc3c49281850671 0xc7c0c581b0853b 0xfb42f1433980c6 0x20620f6c5ab03da) (w 0x624610437b803e 0x1b8c1a143cb86de 0x80a1a1c99d10a6 0x183c3d0420391f6))) (q (q (w 0x1db450343db903a 0xfd41e843dd8a72 0x19ec33c895d0c82 0x17ec300867687cf) (w 0x19ec27983d110da 0x106428043e99492 0x14e428e815f11fa 0xfb60ad827a82bf)) (q (w 0xa9c0c580db0829 0x54c364876481b7 0xfd662b894282a7 0xda21fec48b1795) (w 0xab4075415382a6 0x794087811a855b 0x18cc0a98b9c8237 0x1bf408d80b103c6))))) (q (q (q (q (w 0x7cc1d786e5044a 0x4b41888b0b06ba 0x164c60a415385d6 0xd2c1cd8ada844b) (w 0x55404543698a46 0x5600a86928117 0x6d614b81df0369 0x77e0758c6f01e1)) (q (w 0x24242f289850059 0x24ec1bb89250b92 0x3a016c30f054a 0x6f214bc06300d2) (w 0x6261b7822b0312 0x120430083950775 0x2c8c06386170906 0x6760ce887e86ef))) (q (q (w 0xa3c146824d1449 0x93c047828c875f 0xb542bb8202811f 0x80e21b85c116e6) (w 0x1b6a127c2e31465 0x85408f428d886a 0x47e0968b0b0622 0x91c3a783f51481)) (q (w 0x8c41074215825a 0x83e30b885b0fb2 0x8520eac2f103a9 0x4b416888c505b6) (w 0x1f942c28796842b 0xeee51f87a48463 0xfd640e8853102d 0x28b2093c12703a9)))) (q (q (q (w 0xecc100886b113e 0x18b43db41d5905a 0x4b41ae83290ca6 0x1302100c4b305ee) (w 0x2cc0558ae7146a 0x1f843fb8247118a 0x1e4417b84b30402 0xe540ea87bb0f66)) (q (w 0x185c4a3847f018e 0x8c2055c20f088e 0x16cc19483f5107e 0x754320808d0cf2) (w 0x11fc0638a2d072a 0xc7c00f89470ea6 0x185c055823f0c96 0x236358820f088e))) (q (q (w 0x1c2055c9cb125d 0x7541c882570872 0x11fc294886b06e6 0x2ce00f838714ea) (w 0x23410784470c2e 0x7c191408d8d62 0x2ea2046c6b1011a 0x2042071c1c301c6)) (q (w 0x24a423141c38776 0x80620e8511094e 0x8043f980970f39 0xedc09e8119007e) (w 0x1a41e0843b0d76 0x31c00781d50716 0x251c53a847f16b2 0x2342238617063e)))))) (q (q (q (q (q (w 0x25e1b98350807f 0x36400780c307d9 0x94c15380db012e 0x185c046803f0206) (w 0xddc1ed403f801a 0x1fb41bb881c811b 0x25c0468230812f 0x24740ea803f041e)) (q (w 0x185c358801f08fe 0x1e62046c03f088e 0x25e2c2879f044e 0x23441f382d91271) (w 0x28b40528029094e 0x19041658a1d004a 0x25c32583491812 0x3c0ea838b0386))) (q (q (w 0x29d423f8b59018e 0x234416801f128e 0x83c01f84470c2e 0x1ac405940258f66) (w 0x9410784470c2e 0x216c3dd4025801a 0x9427e84fb07a2 0x14c18f83c08053)) (q (w 0x107423180a501e2 0x136c286850f094e 0x13f427d83d10706 0x16b452c403f804a) (w 0x161425486af0f3e 0x31c24281d50052 0x118c05280eb15e2 0x143428784a7152a)))) (q (q (q (w 0xf4c26d84470c2e 0x13ec1e88383007e 0x11da014c02509fa 0x75446482df0866) (w 0x1e443c1838309a6 0xf4430b81230256 0x3a01fc4fd09f6 0x3041e6886b08ee)) (q (w 0xe0c356845b07e2 0xfc0148387151a 0xf4427b84470c2e 0x1ecc01284fd09f6) (w 0x2312012c02509ee 0x202014c87f18ea 0x19c201fc0b502ba 0x3a046c33703fe))) (q (q (w 0x25e30f805180a2 0xcc40f5803d193d 0x2e3408740b39382 0x31dc1364103888a) (w 0xd5c06b411984d6 0x18441b186248387 0x7ae157862a83ab 0x7fe11482ab05fd)) (q (w 0x30ba100c7430f71 0x6c4590818517d2 0x8fc18f843b00d6 0xbd436d420f8556) (w 0x8c64e5822985c6 0xe2c1e7839f11bd 0x212034c3b300d2 0xabe27388290cfe))))) (q (q (q (q (w 0xb2e068824718c5 0x96c155829702ad 0x1c2448c4157874a 0x7c1ee815e84b7) (w 0x4ac61242df886e 0x13540ff8ca685ef 0xc8442a41ff8632 0x211428c865085ff)) (q (w 0x133442e43218c5e 0xd741998cd28693 0x2ed410c435185d2 0x164482868d0db6) (w 0x164346838e8433 0x2b245da437785d6 0x15410c438b86ba 0x63464d855e80ab))) (q (q (w 0x86618f86190b82 0xd8a17fc4d505fd 0x183431288ad0332 0xe7e254824e871f) (w 0x240418181cb11c1 0x138c0d5824701a2 0x91c61886b8874b 0x89625782248767)) (q (w 0x23821dbc0e108e9 0xeee25785070356 0xf064e182670ca9 0x2002100c2010f61) (w 0x254c56643cd803e 0x344092c4e3024a 0x20c3dc43cf8fc2 0x80408883d38f5e)))) (q (q (q (w 0x32cc64587a687b7 0x204c09687410bf6 0x1ee410080d1104a 0x1ee41e9836311ce) (w 0xfec1d943e787b6 0xcbc22e8661044a 0x1e9c05288190bf6 0x1d04565833b1406)) (q (w 0x4b46218a41003e 0x80406883d31026 0xf9c3dc8a6f0f72 0x5ac0dc422587b6) (w 0x3c0e4822b030e 0x6cc4ef8c7b052e 0x33c1a8416b803e 0x5ac3cb80af1966))) (q (q (w 0x7c3a087e70bee 0x1f94096820106c6 0x1fba0b5c7b907a6 0xd543f6816b071e) (w 0x5ae1e982250f72 0x1e140788ccf06ed 0x11740188009014a 0xb1c2fd8297001e)) (q (w 0x129c00f87411486 0x138c37f8aff0f2e 0x1ee4096820106c6 0x29bc3f7400987a6) (w 0x8943f2816b0012 0x253422e40098f72 0x197a0b5c0a5015e 0x17dc26589a9155a))))))) (q (q (q (q (w 0xd8c3dd86250bf6 0x76a0e4c0090f72 0x239c2fd811102d6 0x1ee41e983630c4a) (w 0x1eb40e482010012 0x263dc836303d6 0x20c3fb8cad0fc1 0x2410087b90af6)) (q (w 0xd540cc82fa82d7 0x1ee4309800902d6 0x5ae1a3877a8013 0x2ca2036c06d14f1) (w 0xbf436681c50302 0x87c06486f70d0a 0x2aa0ccc1d7058a 0x9aa055c6db1766))) (q (q (w 0x272c35f41c990b2 0xb3c26f883f01ea 0x6431b8159066a 0x9ac05480af11d2) (w 0x19c40e4019848e 0x3d618687a480cf 0x2b9c36d8a250479 0x1fc20f5c247049e)) (q (w 0x324059407780ee 0x79414640b3954e 0x154c0bf85548403 0x87e0c2829a82ff) (w 0x9aa03bc077100d 0xb5c4d742258756 0x1da211ec0851052 0x2ea418a83e10a7e)))) (q (q (q (w 0x329c66483ca851b 0x1e4430d84d50632 0x943f742c58f62 0x181c1d642c78fc6) (w 0x6c40db80230326 0x6341b7823f0556 0x207c01288028047 0x12441e386ea8327)) (q (w 0x2bdc15041b18e56 0xbd42ca8b7e836f 0x1dc437386c08543 0xb4c0f2823c859f) (w 0x2ea428c824e85af 0xbf601287bc85f7 0x943f8430d8f62 0x2e6416443158ffa))) (q (q (w 0x1eb218cc9e11156 0x620ffc7bb03fe 0x91c5c842e385c6 0x12a40db80e2865f) (w 0x9245ce8ba9049e 0x7c41998b8881c7 0xf464f81c8836f 0x91c0d2833107d6)) (w 0x250a0e4c0a90162 0xf8c2470e9e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16979533911),(3,1026874047126208553),(4,983093),(5,14362534021),(6,1843415),(8,2147663877),(10,3837386693620959092741),(12,4685909876875389755445),(14,37936842579973),(15,229),(16,12281937972),(17,1040449724376080424),(18,17114521721),(19,1144053406526529657),(20,307028474695958181911736844308),(21,70126220505419381507285014),(22,77077581158981455400271924),(23,123708011634809),(27,4764893191),(28,106115153993780),(30,34088551882759),(31,21104030036372684855894208736691290144),(34,139102650818717),(35,6936804530813720600609),(36,4686017986907825692713),(37,9335061423075439149084),(39,9076694405056833142919),(40,609136020495963651068765700137),(42,314456417163075816075772960777),(43,314474553005990655443782287404),(49,9195020328),(50,4021840612566875078672),(51,1035945570361876582),(52,118208037167144),(53,9731907624),(54,38387158345452509347618856),(56,9298167939327006572692),(57,572024229395554336),(59,1013427572224737344),(60,12483698833),(61,2576138397908276654113774499119148),(62,468429893160804397),(63,1139536064412590180),(64,38387896039554180803002384),(65,2040001),(66,2361467000100808409132),(68,9408884439713913167927),(69,8560118007649551155240),(70,572008833413980207),(71,30239120072723),(73,120960708960308),(74,139103723774005),(75,69521167556555818396581929),(77,14429904948),(78,38387232159450402621153321),(79,76473118375285377283366964),(80,3320765255823652986886),(81,1139533865389334624),(83,1967628967365717279495651229696029),(85,2068949397241713069117247093522436),(86,2140029502324369170438),(89,4685765758938132062212),(90,572025876515348512),(91,846777895552704564),(93,4686031507602916499503),(94,120957353115700),(96,10537312308),(97,10000310324),(98,1139538263905837191),(105,391847256132943900),(106,423386197420032007),(109,968374534258720808),(110,76472823227354355984408711),(111,106115154288692),(113,309514329445662026716647170066),(114,120960708747316),(115,14429167637),(122,963856090486743068),(123,1193503383168974875),(125,8080498149338322731155),(126,75566055071195379099197597),(127,56631157776391),(128,14905541204447678767136),(129,2535571094356827459098052686889001),(131,4095636594410358423596),(132,4686035960620042592264),(133,572025879065714767),(134,125352446599209),(135,4021840609816753848364),(136,572004985794388021),(137,1148553160413692070),(138,36573806527515519193743366),(140,307028474880416613800310177812),(141,309515235771033296773925142548),(143,37782510923156367098683433),(146,4685936918815998140438),(147,68725986828317),(153,869299194304897169),(154,532513),(160,4612172464368526991401),(161,463926289976598566),(167,3984965149814423920645),(169,311998672521564486079806349352),(170,95118829191208),(171,77077544423121493894275112),(172,69825297080375),(173,90718635196456),(174,4686035998007196393489),(175,628949710843925095912455143584),(176,1842040971433844782),(177,4612154448317998604329),(178,14362787863),(179,1026915284114505769),(180,55011880739619910873260086),(181,2576175524320841905651567187623942),(183,4612140912229879193622),(185,172881887503316793744001486635043828219950),(187,4464575992130506661895),(188,571987392802971655),(191,2231322579063310783884993268908072),(193,30829748465705265861550086),(194,100617059360808),(195,96218475716648),(196,1040432680737505320),(197,100616522227752),(198,127005875298344),(199,123617277034373528068292625),(201,1035897191648772182),(202,1035927981531652137),(203,31435797944138200921841705),(204,168797002947956995498287926625187429138436),(206,2029380561430907093001),(208,572024226576769071),(210,4685941425712012869679),(211,572010484829003831),(213,6308945939),(214,572025878662881333),(215,21104030036372685446239567487525290016),(216,990472030819489647053821861906),(217,16979828869),(218,472950223541218124266982146088),(219,4685941425714831564847),(220,8560081975006121230376),(221,8523224525002375233576),(222,8560118009300832550952),(223,4464566958540355608614),(224,38388006918205595376345110),(225,688326097714452092432729432082),(227,220455974060076),(228,38387232159438307322142741),(229,53332421566486),(230,8560329651539981901879),(233,572010483352526877),(234,16711868456),(236,490925348289355796),(237,562985691240636436),(238,35738087759892),(239,1842020078497988625),(240,270246217769164845),(241,4648863265240792809516),(242,68723436593172),(245,311998672226267956615124992004),(246,8781573520375263109284),(247,14698127508),(248,255035295277427114023133044740),(250,572025878663118877),(252,572013781216280623),(254,15101173908),(255,869281048067227688),(256,309501634506926831462602833924),(257,140203236532414),(258,123709152272436),(259,127558718595208),(261,37782916828106973918961705),(262,314468205850118612482676523040),(263,1139516820878925864),(264,563017579560869933),(266,3800466164085841895444),(267,1783457341564592145),(268,9408879930064355098664),(269,562985690569449504),(270,47834259382294),(271,74355948497810652570968104),(274,563009331076177940),(275,4612231009511999447081),(276,1783494176009527342),(277,11879702568),(278,5639163528149804608873601035214854),(279,869298094524981408),(280,37781182613461273925574660),(281,16711614504),(282,572025879065534511),(283,869295894159401012),(284,1139531664957300788),(286,314474552673773600288448823340),(287,12953460776),(288,2576175536109455283082613892792364),(295,68725651234869),(296,571992889958408224),(297,12282388532),(298,12550823988),(299,12013690932),(300,4612154448320548741165),(301,166074910855755261218143567635769282887684),(302,139652406165600),(303,468430991934496847),(304,140202833838284),(305,17531453764976303055118357),(306,9335065928873150455894),(308,572013784035155975),(312,103916265185332),(313,101715899752500),(314,4058752127205888040982),(315,3837386693622905561120),(316,846777896961998900),(317,828760198978109492),(318,846774597487591476),(319,846777896022474804),(321,15033204832),(322,468430992873545735),(323,68725651185693),(324,391851654649405462),(325,4686036000757250711607),(326,2576175533691234645904442595287061),(328,4685941425715099918383),(329,30240126795795),(330,140204712927452),(331,9799016488),(332,563017027187785773),(334,9076667382909312073768),(336,572025878931218477),(337,136901613223976),(338,106115556941876),(339,101717106917416),(340,1139528365683712054),(341,106115288719400),(342,1787959292192882708),(343,314474552268048816757071593516),(344,106115287646248),(345,2555893126203350765299277368844341),(346,869295894293446696),(347,436899747228942415),(348,4362510365),(349,1139528366354800704),(350,846777896961876020),(351,1116998273120780329),(352,1116998273119723561),(353,1819557058157355049),(354,9335092938919599472668),(355,819724409534857270),(356,441397847553171511),(357,38084373339593559413006380),(358,1035951067718557792),(359,119688342164338246664437836),(360,30240126795781),(361,572025875709927444),(362,140203236532400),(363,314474552673773598089358458900),(366,4612235524109293625421),(367,1135034664547434656),(369,4686035998005921243189),(374,1468287283748200454),(375,1139532216121892960),(377,18438148129687273929367556),(379,53327790481415),(381,37782474043186165320163356),(382,14429438073),(383,140204712583325),(384,1918587497101152796676),(385,29140413759493),(386,8301904129064263073949),(387,35737685041181),(388,103915527053364),(389,7121298999746991915048),(390,8456708182),(391,106115557072948),(392,562985691106353184),(393,100),(394,864760405808562240),(395,846777897297674292),(396,21103482349413059160205988926800838660),(397,828760199582089268),(398,1843286),(399,1908776),(400,38388006891177951170625564),(401,126459139006569),(402,77078282130749906077515828),(403,1148524020133707828),(407,31131979925116371207553045),(412,106115154108456),(413,562985691509088288),(415,106115690905654),(416,623979815286658157105034461236),(417,2555883222985489329609869976092716),(418,140200686117036),(419,572025876515356719),(420,15101313181),(421,544992186538917895),(425,139650796011693),(427,468430992672219143),(428,31435871794158843229233184),(429,563017027993190445),(434,4685968447862754230310),(435,1139516820878950452),(436,443777058048177936718159668127330583511072),(437,14093951028),(438,15638241320),(439,15638257704),(440,828760199649271860),(441,10000318516),(444,1139548159443738676),(445,17046683748),(446,4686022491058282971183),(448,3837386691972967079983),(450,37782769240639186508480532),(451,14429495348),(452,563000535318700052),(453,14905541204448148455441),(454,869299193969377320),(456,120960373014580),(457,2576175524018721153735848651767828),(463,563003285842649141),(464,12483698728),(466,38387195238940658176024629),(467,463925193283657781),(471,38083524748825525051768854),(472,299612017688223169881420480518),(474,1112492474402766900),(475,423386198426525717),(476,1139531663682142260),(477,2535556245424434216754303077720068),(478,1040449723704606760),(480,37782916828106975730901013),(482,1567320846489067548),(484,224306412503116),(486,14362116182),(487,58035154528358814697840704),(490,549493036985049138),(491,138003139313814),(494,17114603680),(497,572024229395554366),(500,140203706294462),(501,571992890495352854),(503,15503843494),(505,103366442246196),(507,4686036001857030864941),(508,1148524020133584948),(510,53882311630898),(520,56630687752199),(527,1139516820946157620),(528,123315045723609250320875537),(540,9076816019291618295955),(543,14610384306913283522592),(550,29140413915141),(554,15053106167432971141196),(564,292764215503224854),(565,15101305038),(576,122060220711062),(580,4686036000755103023157),(586,118211594346631),(594,572010483352567863),(616,572024230267854903),(619,139103724937380),(630,4649011904371877331020),(631,17114521735),(642,30239321489415),(644,4686035998007800373303),(653,572017630178107414),(658,216060880781411),(662,563000535318634528),(663,257507245719818253582884552710),(669,98531513050719486512644174),(671,1002769818758124531896023425045),(672,139103590424764),(673,21441953300487),(689,31435797894589808457883654),(690,563007134804615245),(697,16980353230),(701,2040039),(703,216057591799814),(706,68725986730013),(717,4575283477618826264620),(722,4612140932571314167849),(733,572008834085085206),(741,1842020079102066708),(743,9408307908583805730871),(747,68723033800733),(775,68723168157725),(777,2039991),(787,106115288719412),(804,572025878663061551),(807,563017030140936269),(816,14832746653),(823,14647106630235101306898),(831,69827377741871),(834,216055242866692),(837,213858904293420),(838,222652312633348),(839,3318039),(840,224851335888900),(841,468430992873914404),(844,3252489),(845,3318025),(846,3350793),(847,468429889805295621),(849,3285261),(851,34088820334614),(852,101553347939368098071150657),(856,15503966423),(858,572010484829118496),(860,3320765255823988736044),(862,3219739),(865,3350817),(868,3252517),(869,123314012683421475182051360),(871,3252519),(874,3350823),(875,216057927548972),(876,14646976032994075500562),(877,217707194990636),(878,3837386691975785865248),(879,222105241501740),(880,224854020571180),(883,1783495277937418316),(884,3285297),(886,121502545199136),(887,486445391383175204),(888,213861052039244),(892,19647073895251010994216966),(893,468429892825489444),(894,563003284902903825),(902,1764730585858829741031511661101060),(911,3252551),(912,3318087),(914,222657145061452),(915,1824007332880343058),(916,3763541157889266212870),(918,38083524775852071021019158),(919,1837518131762454546),(924,3318097),(926,14647264289761727758386),(928,2040054),(929,2040023),(932,3318109),(935,463906499438460975),(941,3984965149811403989012),(947,69827377872990),(950,140202833862860),(956,18135842856281024290144260),(993,69825095983126),(1000,3837386691972967055367),(1043,463924093772251215),(1044,69827377741886),(1046,17114521807),(1047,105563586043937),(1048,21103522817663573781386730943262277636),(1051,572017629976780822),(1054,127008023027895),(1058,69827377725500),(1060,14094147717),(1062,35737819324445),(1063,727940178971566247381821734952),(1067,2039992),(1070,15101313244),(1073,3557064723),(1077,118210855846020),(1078,15101214925),(1079,140202632208556),(1081,572024229194113079),(1087,30240126828564),(1095,14765711508),(1096,9408668240540567339031),(1097,292763116058705949),(1099,454892702778163205),(1102,139102315061396),(1103,13758603411),(1105,140200551833772),(1106,572025875844210733),(1109,69825498669118),(1113,69827377619015),(1115,15100780677),(1116,139104798605500),(1122,32989040254996),(1124,13758603412),(1126,16712007863),(1128,15570935944),(1129,34088551882790),(1133,4095636601008770613294),(1136,31133160660864922755940356),(1137,2140029502323630850052),(1140,32989040255012),(1146,571992890495377446),(1150,9298230997419579539660),(1151,68725986951197),(1154,218254266122244),(1155,1148541615004680396),(1156,9298230997419579277484),(1158,53329065590801),(1159,314473645979557527896218501152),(1161,8322490455),(1162,2109620692289712716710386317246500),(1164,255033179546539802133392408580),(1166,1035953266741813289),(1170,106115557081140),(1171,468430992672694351),(1172,9999482902),(1173,4058752127208774164559),(1175,30240126844950),(1177,8560329651539981877303),(1179,29139205685253),(1181,139101174472756),(1182,47831507533831),(1184,1126035161940942995),(1186,1918587496001439842308),(1191,14430011540),(1192,68723839205405),(1197,1013418780964036744),(1201,118210789040275),(1206,9076694401758298259591),(1211,563017030878896181),(1220,127008761372838),(1221,127008962699430),(1230,544992186539229222),(1235,127008693616775),(1236,139103322128532),(1239,69827377872958),(1245,140202833838287),(1248,571987392802971689),(1250,31131979875570177766735876),(1251,224853684822022),(1253,218256749289476),(1257,495452590638030889),(1261,3173083187703512612868),(1263,16979828883),(1264,4161200147),(1267,135254360244374),(1271,47833453936695),(1273,37479061866046405432672284),(1281,563003285842878496),(1286,936862535100989575),(1288,468430988847120391),(1298,4648867771589467684908),(1302,119861197504711),(1303,29139205857302),(1304,563003834994483255),(1308,118209782145156),(1309,69827176046639),(1311,53329870954518),(1312,53330676203540),(1317,463926291520200745),(1324,405368501919383568),(1325,68723033915421),(1326,129757943210148),(1335,2089209),(1336,139102650605716),(1340,3763527634444456624148),(1341,4685936901221664596009),(1348,292763116192899092),(1352,15369691157),(1354,15369732311),(1355,15369732244),(1357,15503909014),(1359,571992890830938160),(1363,571992890495377430),(1371,1004416529646256264),(1375,127558449922184),(1387,38386715538020300621275180),(1389,727940178971584252433408524294),(1390,423386197889835030),(1393,563017029805056045),(1396,391858251249369095),(1398,454896551404675113),(1399,15369691284),(1400,53329065574417),(1405,572025879535558743),(1407,572010485164728352),(1409,572010485164728385),(1413,53330676514864),(1415,139103322169492),(1416,139103322169365),(1417,15101075613),(1418,544996034964398118),(1422,454893802491289620),(1427,5839044627),(1429,47832446959624),(1434,47832447107091),(1435,51682885427238),(1440,38386900045993434027507756),(1444,30829305680793252013326340),(1445,8486529194685113376822),(1447,1071984268623061157),(1448,1475820599486753849348),(1450,563003286044024861),(1451,572013781216305199),(1456,1783478785128718412),(1458,47832917008437),(1461,436896996302069777),(1467,69827377856604),(1469,454892702778236933),(1471,69827377856572),(1475,1842007985816510510),(1476,53330676531248),(1478,454896551270432809),(1486,68723436593188),(1487,572024229798355023),(1491,224855966539780),(1492,68726724976693),(1494,563003284097843253),(1495,68725987065885),(1496,47832446869511),(1497,30829748429675369062522886),(1498,1819524072808636460),(1501,240189082819664412155060797484),(1503,468430992672546863),(1505,47831507435527),(1507,15089900570890291265540),(1508,906210194384828244073138995238),(1511,572025877991931983),(1512,563017030409134125),(1516,106113677393948),(1518,4095641094161963606038),(1521,454899300049461268),(1526,468400752277233669),(1527,140203236311206),(1531,9408695262138332397718),(1533,14610114074992253001772),(1534,68726725247027),(1536,9408974493560760926310),(1543,98530332310453589293457414),(1548,1819489987679658030),(1553,562985691710447648),(1556,727940178971597763232290635782),(1571,47832447057940),(1578,31435797993673398306627605),(1579,292763115857379348),(1584,3837386691973973352455),(1588,722987208486467894123423760388),(1610,12214525975),(1623,35736074240020),(1634,9371981942711529709673),(1637,307042075775556673538286297134),(1645,14161658060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1fea154c2a90fd9 0x76411242bb8576 0x75c43f41d985ea 0x78454f41d7918a) (w 0x7dc4d741e185ce 0x2451d81bf03f6 0x1c9c16441bf8c5e 0x60436686d30a4a)) (q (w 0x137c4f088d3007a 0x6060ac83350032 0x28fc5bd82f31189 0x662112c247015e) (w 0x231444b8119007a 0x2d22164c24710fe 0x9aa179c8d3007a 0x3c2124c24905c2))) (q (q (w 0x2bc51780338066 0xce01980ea85c3 0x1ffa1a8c5f118a9 0x29c43d3407780ee) (w 0xb445a843639012 0xcc116437781e2 0x2002116c0eb01e2 0x20c21c7c819004a)) (q (w 0x92417082d10526 0x21fc1238123044a 0xb240c08028844b 0x1bc08b4181844a) (w 0x1afc37380f90962 0x1be09182ad06ee 0x1bc0cc81510f69 0xcdc0bc863513c2)))) (q (q (q (w 0x6040e281a1011a 0x21fc462813f09ae 0xb143f8406f848e 0x5b41f78573111e) (w 0xcd436d89cb125e 0x2bc05880a505e6 0x1be3db806f0152 0x23426d86b10f61)) (q (w 0x1f8a037c7b700de 0x1e42046c7f1004e 0x31c51f87af03fe 0x1994037808d1536) (w 0x1be3dd87b70012 0x1dc046c00d0f65 0x1be004830d00de 0x136c07580e70a19))) (q (q (w 0x39e54d86b1018e 0x3e609687b70f62 0x3e408bc08d0f61 0x4b4073406f80de) (w 0x5b44c587b481cf 0x244c03740f9925e 0x29c43d0406f8012 0x1e420bcc0a5015e)) (q (w 0x2bc0c0c447113a 0x1bc0ccc1d7014a 0x14c1de87ac80df 0x71654d80c701da) (w 0x253c44e883d0f2d 0x111c0e280a5015e 0x1be3dd806f0f6e 0x25603380950f61))))) (q (q (q (q (w 0x1be3dd800900de 0x9ac3fb82d90a81 0x21fc40a81450166 0x11940c98179163a) (w 0x2ca0a2c009048e 0x2e32059c247089a 0x28fc07c815913e6 0x1ac404680c709b6)) (q (w 0x5144e082471536 0x1be03780b300de 0x66403782fd0011 0x1ebc01387ac80df) (w 0x12a013c009004a 0x39c3f282b9107a 0x1edc0138447001a 0x2404a87bb00de))) (q (q (w 0x24bc0ce8b2a8097 0x12c3dd406f81a2 0x32416888e28097 0x48c12481d7019a) (w 0xc6204ac0af147e 0x91c46280290232 0x99c00c4029812a 0x5340a88029065e)) (q (w 0x15ac29187d1022a 0x1ed4004824703f2 0x9c00f8009061a 0x2400287b10096) (w 0xd7416d81f08033 0x9e1988aa703c2 0x9c10a80a506c5 0x1194096884d05a2)))) (q (q (q (w 0xda2014c009004a 0x31a404ac5230dba 0x8b406b80590496 0x1a3c39086c90d9e) (w 0xcc36f86db0d36 0x77462b80eb01e2 0x602019c12d0012 0x11940db8033014a)) (q (w 0x1f9a059c2b90052 0x277c54a800f092a 0x111c3c884d50366 0xae4059856b01cf) (w 0x12c00c80290012 0x3e660c838a8167 0xb1c15c80450f4d 0x119401280290166))) (q (q (w 0x11600c80090096 0x9e09682d1004d 0x1a5c07780f900bd 0xd2c2bf89db0d1a) (w 0x2c4054801f1002 0x9c09681b70066 0xf32013c009000a 0x2400280270ad6)) (q (w 0x9e022804b0032 0x1d3c17382db065d 0xcac1974033848e 0xd841ae88e903a2) (w 0x1d3c09682150066 0xbfc4044033848e 0xcc154800501ea 0x9c00480b38572)))))) (q (q (q (q (q (w 0x9e00c804b008a 0x116004856f0419 0xae4022814701cd 0x640258a7b025a) (w 0x7c03f40e7804e 0x4b4022814700ff 0x6402580e70012 0x125404b4045804e)) (q (w 0xae43d384471092 0x11940128029058e 0x2405980090a8e 0xd5401382c1008a) (w 0x12c00486230032 0x9e00280768033 0xd92014c009011a 0x15bc2db81710176))) (q (q (w 0x1540e180e8808b 0x92c5da80810d1e 0x224c1ae85ed0be2 0x21341838a890492) (w 0x15605782e90242 0xf2431a83d510e5 0x16d42a6842507ca 0x24aa03bc8f5048e)) (q (w 0x134403d86710bd2 0x4a4168407b8662 0xf1403d859b00ee 0x1d2400e8897002e) (w 0x30645c3868d0e72 0x6944f0803d03ba 0x7840e4887f118a 0xa423282470662)))) (q (q (q (w 0x2b6c2da839a802f 0xc0c2f8801d82fe 0x1a3c001800101ae 0x1b5c36686df0e42) (w 0x150c2ab400183ba 0x1a3403bc03706ae 0x463485f10496 0x77436f868b0d8a)) (q (w 0x276c5a880ec8003 0x17c4125814b00ee 0xb9c094826b04de 0x72000c00118ae) (w 0x1b5c36686df0e42 0x15400b8000803b 0x202a000c02908ca 0x40528b0f1522))) (q (q (w 0x3b401a899c8003 0xde00e8285006e 0xa423281dd17c6 0x1eca03bc5230012) (w 0x5c00080771622 0x64014846500aa 0x1c7c3ab40018096 0x154c201853b09d6)) (q (w 0x19b433885e90c6a 0x7200bc5b70666 0x5c000401d97c6 0x12c00c802908ca) (w 0xa0408882648003 0xdb410340778012 0x148c0ee801c80f7 0x336c1768c28803b))))) (q (q (q (q (w 0x26a446486cd0e3a 0x200400e80a50afe 0xa5c007803100f6 0x1543cd89df116e) (w 0xa400480a300ee 0x5a00ec009000a 0x24014801d000a 0x602580190002)) (q (w 0x642a3800d0599 0x1fc02580090002 0x12c00480010ad6 0x1e7442480508003) (w 0xae4223861f092a 0x29ec00685470fca 0x5e004807f0052 0xf7c2b18ccb0761))) (q (q (w 0x292c50888630dde 0x1140148017028e 0x416080090ade 0x6401483550c46) (w 0x972000c0090096 0xa544044017804a 0x5c051800505de 0x1eec00c80010012)) (q (w 0x272c01a892e8003 0x8a40f280ab0402 0x6c439e4017918a 0x1dbc00b8003112e) (w 0x79411486d7038e 0x684462824705a6 0x1ec2001c0010c5e 0xe00187b7038a)))) (q (q (q (w 0x14843db89890f61 0x24bc0b681b10bea 0x71c36d80cd0ede 0x91c05480ab0dae) (w 0x18bc0d082e3114a 0xe00080030162 0x1ec43d780230f59 0xe4a001c0030f6e)) (q (w 0xedc35a401783ca 0x5ca00cc4e31166 0x5c00c88db073e 0x192457d88290c9e) (w 0x18bc001806d09c6 0xe00081ad0002 0x763d380250f35 0x8e00480030619))) (q (q (w 0xa6512803d0155 0x7aa018c01f02ad 0x2ec406a80ef0a0e 0x2a449781f71692) (w 0x29e45b280d10162 0xc43d6403d848e 0x1edc01e87bd0f5e 0xc600080030046)) (q (w 0xb4419580a90e19 0xc445d682eb14f2 0x8643d6403d825a 0x29425387b70f7a) (w 0xf40f181e5049e 0x2eb4585831103e6 0x8c01882eb025a 0x802001c0010006))))))) (q (q (q (q (q (q (w 0x148c44b87d100be 0x229412381f90ad6 0xab409583130012 0xcbc34586db0d2a) (w 0xb8c452824703f2 0x225c1c089188047 0x941bd856b0a46 0x79439680c90f62)) (q (w 0x8c12388c503ae 0xdb452e40318012 0x28c4254872e807b 0x1f4419781eb138e) (w 0x331429182590702 0x1ec40128aef06f6 0xc405280b10152 0x2401182470a8e))) (q (q (w 0x148c1be80368047 0x7c2a387b50646 0x8c00482d303ca 0xc600080030c5e) (w 0x22ac1e485930781 0x5fc04286e100ae 0x2d2c3f3852306fa 0x18bc0048b9f0a8e)) (q (w 0x11607d8a2c806f 0x2324007896301b2 0x1ebc19c87b100d2 0x93c25780e28097) (w 0x12c3f382a1006e 0x294054801f0f22 0x2e7c01185850062 0xc600080030c5e)))) (q (q (q (w 0x227c05c804512c5 0xce4034800f1472 0x7418a82c70f62 0x42c280230062) (w 0x38a00ec0090006 0xe3c2b585230dba 0x12bc09f8591007a 0x93c5ce8ba90152)) (q (w 0x252011c00903ca 0x1c8436681530ad6 0x6b401186df0dae 0x2c2c188803303e6) (w 0x74175812d175a 0x7600480030002 0xf2411484a91089 0x5c05889c7120a))) (q (q (w 0x6ac414864f074a 0x2e7c32484e3035a 0x311a00bc62f04d2 0x138428384af0142) (w 0xc0c0e582b303d6 0x24bc0bd817d048e 0x1152011c01701a2 0x6ac0794031895e)) (q (w 0x13742208631092e 0x141c1dd8474806f 0x97c287403d8396 0x17c456d404589c2) (w 0x4c287826d08da 0x77c5d387310846 0x12a401886f10daa 0x3ac06780f1095e))))) (q (q (q (q (w 0x2ff4136404b808a 0x4e02c801300ca 0x4c5d3842116a1 0x144426e846d0686) (w 0x5c022804b0a1a 0x32c06780f103ca 0xc4a009c00901d6 0x8c009804b8ad6)) (q (w 0x5441c240138012 0x14601886910626 0x1b342a985b90dad 0xe5c413884f0bde) (w 0x141c07f81ab00a2 0x76400981e50046 0x560a880148047 0x17c12580f70131))) (q (q (w 0x119c076801516a2 0x561cc84dd08da 0x108c01b86bd0e65 0x54285856514b2) (w 0x79400b85850686 0xada00ac00903b2 0x148c00a8037924e 0x4c09580230626)) (q (w 0x4e004804b03b2 0x2c44e38ba705ed 0x5401886ca802b 0x318407740158dfa) (w 0x271c5e38ba70bde 0x12bc254803111c2 0x8e02280a90162 0x137452c85650625)))) (q (q (q (w 0x54011850d0a22 0x240258013008a 0xf042c988e0802b 0x2a405883130686) (w 0x2b8a022c009049e 0xdc022404b8422 0x12c189856b0a46 0x5407081cb007a)) (q (w 0x2400b80130162 0x4e001801d0002 0x4b4011856b02a5 0x79412780090066) (w 0xc4401981f303c6 0xbac0968bad1616 0xc00e80170026 0x4e08b80038002))) (q (q (w 0x563d7802f0f59 0x2453c801d8f66 0x1ecc18f82de8047 0x2ecc01a80ef023a) (w 0x229419a8337125e 0x11943238b6501a2 0x88c04381308067 0x1a8c37486c300ea)) (q (w 0xffc25b874d0ea2 0xa432882fb07c2 0x17ac23a82990596 0x2ba402080ef0916) (w 0x2d2401a803b03d6 0x344019892f03ee 0x2a400e824716ca 0x401180b1015e)))))) (q (q (q (q (q (w 0x8e00480130006 0x229419a830304b5 0x2d9406883a716ae 0x2400e862f048e) (w 0x76416588c4803b 0x12dc1e182fa8053 0x271c3828751067a 0x7ac1fe80290afe)) (q (w 0xc0c497817d02f6 0x2d9406883a70c1e 0x13b42384029848e 0x12b425a8891043a) (w 0x296c14382450be6 0x1fcc40987e50556 0xe32019c009002a 0x1fcc3f2833f17b2))) (q (q (w 0xa40048033002a 0x40098023003a 0x4dc1ee40138006 0x5601787ef0f2e) (w 0x1f0c23780cf0739 0x761e384e70882 0x122429f8bd11769 0x2dfc1f0862f0f6a)) (q (w 0x129c54b82eb108a 0x8e05282eb108a 0x1c8c3a8801d096d 0x8c0ee81d90dc2) (w 0x21145bf83e1068e 0x1ef2014c2b905d6 0x1eb426687b70432 0xca410140338f22)))) (q (q (q (w 0xcc3db87bd16ca 0x1eda01ac0a5015e 0x2e414b800f134e 0xae40198791017e) (w 0xa43d9803514f2 0xa600080030026 0xc84291835107f9 0x2417587b50646)) (q (w 0x2a5c231837f0a8e 0xce08580a5094e 0xd605782eb108a 0x1ae427380ff0ef1) (w 0x764137810f02a2 0xf84085823503ba 0xd4175884516fe 0x1ef44838348806b))) (q (q (w 0xde3c881fd099a 0x3f201dc0a5015e 0xf441d084db0c8a 0xe541d181b908de) (w 0x2afc1df818b08ae 0x10dc14b800f11a2 0x1e4445b80b9063e 0x4fc15c80370f5a)) (q (w 0x9ac13784a70be6 0xbac01d81db0712 0xc01480350f66 0x1ecc18e80010026) (w 0x6b43d940038006 0x22ac1f187248027 0x2e7404286df0b26 0x1ed40a381bf0282))))) (q (q (q (q (w 0xa6004810d0c5e 0x1ecc01482a10f69 0x2bb2009c013003e 0x91c226816f0462) (w 0xa600f89c10f6a 0x418e80030026 0xabc2c982408027 0xa840a08b9d047a)) (q (w 0x51c2b88227037e 0xbac0b540358012 0x1f9c01787f48077 0x76408d403d803e) (w 0x1140198022808b 0x25dc1a382b907c2 0xd401e82eb108a 0x8e00485030c5e))) (q (q (w 0x2704452833504c5 0x8e0118b6500de 0xce5e181d90075 0x17cc3e18bcf0641) (w 0x14fc080810301c2 0x25dc1a3828d07c2 0x2bc31782eb108a 0xc0118000806b)) (q (w 0x90411e40238026 0x15c40df875b0b26 0xee00481e503b2 0xa0c324801705ad) (w 0x79401982af0076 0x2412019c06f03b2 0x2e7411e86db02ee 0x202c0a381bf0542)))) (q (q (q (w 0x2c40048035003e 0x1c7c00e40358152 0x6432782cf11b6 0x192457d84e3002e) (w 0xa401a40178c5e 0x4c0118033002e 0x22009c0030002 0x1eba00bc013061a)) (q (w 0xbd400482cb002a 0x15c411381630bae 0x561898009028e 0x82c2d283e1032d) (w 0xc00a80008033 0x6200ac013002e 0x6617580090ae2 0x7c175811f1015))) (q (q (w 0x5c00180010032 0x1bec0cb4019802a 0x242b881470b4a 0x8e00c87ae803b) (w 0x6a449e8905042d 0x1e0c02e812b126e 0x8c19f81330f66 0xb6417a82cb0f22)) (q (w 0x175c4318b9d003a 0xc00081470ae2 0x5400480170026 0x600f87b50032) (w 0x1ef43db86150225 0x260b080308007 0x2e22009c2b1046d 0x4b41ad83e3007e)))))))) (q (q (q (q (q (q (q (w 0x4a00ac62f0662 0x49414540138002 0x874607401781a2 0x24142218b35164e) (w 0x2caa00cc0d10e3e 0x14ba00ec0d10212 0x404d40238002 0xce00082048053)) (q (w 0x9e201ac00104f5 0x4313403b8002 0xfe000830e807b 0x9fa022c00104f9) (w 0x4060404b8002 0x156000827080a3 0x9ca02cc0010185 0x412b40658002))) (q (q (w 0x1b6000825280d3 0x24ea037c00104a9 0x418b40758002 0x1ee000830880ef) (w 0xc9a03fc0011249 0x418d40818002 0x21e0008340810b 0x1b62046c0010649)) (q (w 0x41b340958002 0x266000836a812f 0xc0204dc0011289 0x400340a18002) (w 0x28e0008370800f 0x392052c0010579 0x41bc40a98002 0x2be00083868157)))) (q (q (q (w 0xed2058c0010721 0x405b40b38002 0x2e600083b8816f 0xfe205dc00107e5) (w 0x420f40bf8002 0x24e00080928183 0xdca01cc0010071 0x405e40c38002)) (q (w 0x3260008238817b 0xa92066c00101bd 0x404f40cf8002 0x35600082a2813f) (w 0x8206bc0010561 0x40ad40218002 0x37e00082a681b3 0xc2a070c00102a9))) (q (q (w 0x401640e38002 0x22e000808a805b 0xa7206dc00101b5 0x543d640018002) (w 0x1e4426a80a8802b 0x543dd87ad03a6 0x1ebc3d8801f000e 0x29400740158f66)) (q (w 0x129c04940a58176 0x29416c8021108a 0x1b400380df01b6 0x36401a4093803e) (w 0x24c00a40e580b2 0xa43ff40938f62 0x15ca00ac0150126 0x2cc0558459156e))))) (q (q (q (q (w 0xa5c4f3848107ae 0x35c03a80bb10d6 0x35c15a4029815e 0x3c014804d0127) (w 0x1d405d80af052e 0x8fc071402981ae 0x364025404d80ea 0x18c0c380928097)) (q (w 0x36c00080a48127 0x606b806d0c3e 0x12a014c0290f75 0x52025c00f00b2) (w 0x24c0e740298052 0x14401d806f01c2 0x2dc00980d9001e 0x1e44009c0d7019e))) (q (q (w 0x1edc19182908077 0x164c35887250dbe 0x137c27282f905ca 0x21145bb87b509b6) (w 0x7c25981230a1a 0xa4000803b0f5a 0x2ec0254001802a 0x1c00087b2802b)) (q (w 0x1ee43d887b3003e 0x82437680b88003 0xc7c0358353037a 0x8fc06b8665041e) (w 0x7540004029809a 0x1d0c000403b8f62 0xec00387fe8003 0xaea000c01f0002)))) (q (q (q (w 0x1fe201dc465034e 0x12e06884e30b76 0x402580170075 0x15c39c86a88077) (w 0x16d41fb864f176a 0x148c4148767065a 0x12e31784e30ad6 0x1ee423280210551)) (q (w 0x243a026c0010076 0x1f9c096804b17a2 0x7c31784e30fc2 0x5742548a588097) (w 0x193c0398b030a1e 0x18bc00084e3025a 0x214115890880af 0x1e642d980510146))) (q (q (w 0x138c0fa8767063e 0x7c06f806d0c8e 0xec02580570002 0x2f2025c04d0002) (w 0xd418f81bd00c6 0x8ac0c280df00da 0x1440518aff094e 0x1e8c06f806d0002)) (q (w 0x1fe43f5812d16aa 0x138c01d804d0096 0x354119403b8002 0x1fea01dc03b0097) (w 0x16a40b34057834e 0x1fe400287fa80b3 0x192410d81ae80d7 0x4271862f0c9e)))))) (q (q (q (q (q (w 0x13401d87af025a 0x1be0428166809b 0x1ce02a80c50cbd 0x129c3a082d91171) (w 0x15e5818057094a 0x27c32e80590089 0x26422e85730852 0x1cc0614059803e)) (q (w 0x17dc2fd85fd00b2 0x15c3f6874110ae 0xec0008589119a 0xd7201dc7af009a) (w 0x1432004c50d0012 0x2419686e10062 0x7bc5e883d107f6 0x5a43f380511192))) (q (q (w 0x4b433f85090c5e 0x4309801f09c6 0xf3a004c03b009a 0x15ec3fb8589119a) (w 0x2602680010012 0x138c06080290279 0x1d402380d70002 0x35c009823f0f76)) (q (w 0x2084024881c8027 0x14092881a8053 0xaa014c0d10052 0x138c06880290aee) (w 0xae15487ea8053 0x32404b80dd0149 0x33441080750182 0xac036803d0072)))) (q (q (q (w 0x2423280130052 0x138c5d740138002 0x5c00040298f46 0xe43d640178026) (w 0xa201dc009002e 0x5c01d87eb019a 0x20c00080090026 0x2f740e040018012)) (q (w 0x26198851b0512 0x43d9401381a2 0x17d422089148003 0x1a3404a81490d3e) (w 0x2c9c10e839c802f 0xa649e80cb0886 0x34428280110031 0xee00680008033))) (q (q (w 0x38a023c56f0139 0xc1201fc03f06a6 0x35c09b80cf045e 0xec3d84049847e) (w 0x14c10981ba8077 0x31c09a80ef06be 0x63414d8329053e 0x13603680df0c3a)) (q (w 0x325418980090f59 0xec3d789130076 0x19c1b781cc8013 0x20dc14789ef0aa2) (w 0x119415480d10662 0xc4c009803a80af 0x37c06b80088027 0xec010805680b3))))) (q (q (q (q (w 0x6ac04a85f480af 0x1ae45a086db0882 0x148c16e82350216 0x4d402680b50f6e) (w 0x2f4400983550012 0x15c189803b0c5e 0x140c01387ba80af 0x2b5c353402788ca)) (q (w 0x1eb418982910d72 0x148c16e810b07ee 0xec18987c30c5e 0x1ce03f837480cf) (w 0x24cc02983290312 0x1e443db801d06de 0x1eb411f80010092 0x2401d8c9500ce))) (q (q (w 0xca42e280728093 0x24242d989af0f6e 0xfc02485690ad6 0xc4c3328009047e) (w 0x1eba01fc01f0c8e 0x126000802f805e 0x15c0138057007e 0x1ee401d800100b2)) (q (w 0x165c0a78684807f 0x236c2de81070ede 0x1040fd85f1049a 0xfac3e1828f0806) (w 0x27844f7851b15ba 0xaa406880470662 0xc4c2b884650042 0x6ac00b40418076)))) (q (q (q (w 0x148c16e810b1682 0xec31783130ae2 0x8a00bc6df0db6 0x241402d80f10cde) (w 0x1c8c00b80290306 0x15c449e86e10db6 0x94405a803b0626 0xc4c3178bd1026a)) (q (w 0x4e01f80410026 0x4c01d80270001 0x9e5898790802f 0x10f409c857702bd) (w 0x9c00e805d0f06 0x191c23286650f6e 0x19c3d6801f0002 0xc4c2b88009192a))) (q (q (w 0x4c00b80490076 0x1bc01a4009807e 0x243dc4013803e 0x132c02a865e8013) (w 0x13443d640179352 0x1eec47e862f0b66 0x17dc2fd886d002e 0x215c21b85890e82)) (q (w 0x600f80010012 0x2400080830f5d 0x2c52000c0090c26 0xc32004c0011792) (w 0x1ee448980178002 0x7f44dd8cda803b 0x9e26680510066 0x10e2014c6610151))))))) (q (q (q (q (q (q (w 0x3c22e807100d2 0x20b401484ef0186 0x191c00680af088e 0x441188050c2e) (w 0x5c00e85470a52 0x63c35c4029803e 0x2eea01ac4a90062 0x1bf401a850d0a5a)) (q (w 0x148c19d82770dba 0x10fa01ac12f0ad6 0x17c34e86990062 0x9dc0778011006a) (w 0x344291812d0dba 0x1eca01ac56b0822 0x41401a8051006e 0x1f405640358002))) (q (q (w 0x254465783590676 0x15ac29182f10242 0x34420880350f22 0xa4189801d0f5a) (w 0x2344a0401d8f72 0x8400e400f801e 0x1b41a7821e8053 0x3a01ac61901be)) (q (w 0x43de400f8186 0x3e30c800e806f 0xa6c0638929010d 0x28c007818b053e) (w 0x191c01b8619006a 0x14a41aa80e50052 0x4d406f806d0a8e 0x1da00ec01f003a)))) (q (q (q (w 0x10c45180e1036a 0x3c0c5829f0536 0x37c03680e50146 0x2c2007c0350c32) (w 0x2fba014c3ef0cc2 0x2cdc23a816d072a 0xd6068808909b6 0x743d687b706de)) (q (w 0x5e3dc8037002e 0x4294800f103d 0xd5400e804d003e 0x3e3d7804b002e) (w 0x38c031808b0689 0x35c18f802d002a 0x3e01b800f047e 0x5628a8a0d08d5))) (q (q (w 0x5d41478bbf075d 0x4a00bc00f0002 0xcc45b82bf0c12 0x760078b1300a2) (w 0x11a400c821b0db5 0x1c068812d0676 0x2d82016c01f001e 0x3002019c8ff0aca)) (q (w 0xe540b68175005a 0x4404d8b27011e 0x3440968a41127a 0xb600f800f000e) (w 0x152c3da8143002d 0x1edc0ba85cf04ea 0x3442b48577002f 0xee00f800f000e))))) (q (q (q (q (w 0xec01a891d002d 0x1c00280d1005a 0x5e00f800f020a 0x24341108bed0141) (w 0x1eb201fc00f15e2 0x24f437c4017802e 0x3440968a41005a 0xb600f800f000e)) (q (w 0x645d785710065 0x20bc03587f50f32 0x7c00780070c46 0x1e842d982748067) (w 0x10ec12180350bca 0x1e7c3c0803b0ae2 0x1c0198b6b01a2 0x1cb2019c01f001e))) (q (q (w 0xf6432a8bfd05f2 0x23fc5d783ff14b2 0xb43dd80330966 0x140688b6b0396) (w 0x401b8017000e 0x29a016c01f001e 0x2ebc2b283ff09ba 0x1e5c2b8812311fe)) (q (w 0x5c01687e70056 0xdc0128623000e 0x5e3d9801f001e 0xdc012ca6f0f71) (w 0x1a4a00bc0170057 0x66c4e280f10036 0xca45c48c23033e 0x86c036816d17ee)))) (q (q (q (w 0x1c06580c7025a 0x6e00f800f0ae2 0x8c00485cb0eed 0x4b449e82770036) (w 0x1c3da85710196 0xa2004c01f001e 0xc5f786050752 0x73a00dc0010f6e)) (q (w 0x2d3c34681a30586 0x3c4022805b027e 0x5b40c8802300f6 0x1edc2e085770036) (w 0xfc3c1843b0012 0x24f403687b50ae2 0x840828051025a 0x3c00380cb006e))) (q (q (w 0x15942884009803e 0x1b8435c80310037 0x148c13b85f50c66 0x8e00785710436) (w 0x8c39484af0035 0x8743da800f0ae2 0x26c2218091164e 0x2450180eb0022)) (q (w 0x1c096893d0042 0x1e007801f020a 0x1e42004c021002d 0x5c0048127000e) (w 0x1ecc00b80390f5e 0x2bc00540078056 0x20405f80c30026 0x1b453787f9007a)))))) (q (q (q (w 0x1be46234009801e 0x2e00787ed0f4a 0x34c19d801917f5 0xa008c00f0f2e) (w 0x3c3d687b513a6 0x17240ca801f0002 0xb541f485290b66 0x25441ae82130652)) (q (w 0x2c10d801105e2 0x47418e8005127a 0x3c537801d07ba 0x1c01b8025003e) (w 0x1ebc09c87828003 0x4740b280ef00ba 0x4007800d07ba 0x112000c007006e))) (q (q (w 0x171c2f181e703d2 0x2174437846b0476 0x10dc03681fd0eda 0xe0c22c82608007) (w 0x19cc03c81ec800b 0x228c02a80650eda 0x13c4b6885d069a 0x184002895b002a)) (q (w 0x9c09d80030186 0x430c806d07ba 0xe1aa8007006e 0x4001802f0011) (w 0x7006e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h42 h44 h56 h58 h59 h64 h76 h79 h100 h106 h108 h120 h122 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u12 := (R (R (R Z3919 u15 15) u76 76) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4125,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1154 u151 151),(R u37 Z1961 37),(R u121 Z2940 121)⟩,⟨Z372,Z1341,(R Z2218 u108 108),Z3317⟩,⟨(R (R Z666 u69 69) u79 79),Z1526,(R Z2434 u79 79),Z3604⟩,⟨(R Z959 u17 17),(R (R (R Z1734 u33 33) u36 36) u42 42),(R u120 (R u100 Z2685 100) 120),Z3896⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4165,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1199,Z2026,Z3050⟩,⟨(R u65 Z443 65),Z1392,(R u101 Z2316 101),Z3373⟩,⟨(R u12 Z789 12),Z1546,Z2488,Z3649⟩,⟨Z1001,(R u100 Z1797 100),(R u120 Z2790 120),Z3954⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1227 120),(R u57 Z2076 57),(R u121 Z3143 121)⟩,⟨(R u106 Z504 106),(R Z1446 u76 76),Z2358,Z3446⟩,⟨Z894,(R Z1579 u15 15),(R Z2591 u122 122),Z3703⟩,⟨(R u21 Z1044 21),(R (R u100 Z1870 100) u108 108),(R u120 Z2837 120),Z4018⟩⟩,⟨⟨(R u100 Z174 100),Z1288,(R (R u106 Z2168 106) u122 122),(R Z3209 u122 122)⟩,⟨(R u12 Z566 12),Z1506,Z2387,Z3525⟩,⟨Z927,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2643,Z3810⟩,⟨(R u85 Z1106 85),(R u37 Z1913 37),(R u120 Z2908 120),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4132,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1166 85),(R u37 Z1972 37),(R u121 Z2944 121)⟩,⟨Z396,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2278 37),Z3322⟩,⟨Z683,Z1532,Z2450,Z3611⟩,⟨Z969,(R u106 (R u100 Z1752 100) 106),(R u120 (R u100 Z2690 100) 120),Z3909⟩⟩,⟨⟨(R u65 Z69 65),Z1213,(R u120 (R u100 Z2043 100) 120),(R (R Z3102 u108 108) u122 122)⟩,⟨(R u12 Z462 12),Z1424,Z2332,Z3384⟩,⟨(R u12 Z794 12),Z1553,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3665⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z1801 100),(R u120 Z2794 120),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1242 57),(R u121 (R u106 Z2096 106) 121),Z3166⟩,⟨(R u12 Z515 12),(R u21 Z1456 21),(R u106 Z2366 106),Z3491⟩,⟨Z899,Z1586,Z2600,Z3743⟩,⟨(R u85 Z1060 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2841 120),Z4026⟩⟩,⟨⟨(R u100 Z183 100),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2183,Z3231⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z1512,Z2399,Z3548⟩,⟨(R Z933 u81 81),Z1638,Z2647,Z3816⟩,⟨(R u85 Z1111 85),(R u101 Z1933 101),(R u57 Z2923 57),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4139,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1180,(R u101 Z1986 101),(R u121 Z3028 121)⟩,⟨(R u1 Z414 1),Z1369,(R u37 Z2287 37),Z3327⟩,⟨Z690,Z1538,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3633⟩,⟨Z980,(R u106 Z1756 106),Z2753,(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨Z88,(R u120 Z1218 120),(R u120 (R u100 Z2049 100) 120),(R u57 Z3111 57)⟩,⟨(R u12 Z473 12),Z1431,Z2344,Z3417⟩,⟨(R Z801 u15 15),Z1560,(R (R Z2562 u58 58) u178 178),Z3689⟩,⟨Z1029,(R u100 Z1848 100),(R Z2804 u117 117),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1256 u17 17),(R u121 Z2109 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z522 12),(R u85 Z1475 85),(R u106 Z2372 106),Z3503⟩,⟨Z903,(R Z1603 u79 79),Z2613,Z3749⟩,⟨(R u21 Z1077 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2858 u117 117),Z4034⟩⟩,⟨⟨(R Z270 u5 5),Z1326,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1516,Z2409,Z3557⟩,⟨Z943,Z1649,Z2662,Z3821⟩,⟨(R u21 Z1130 21),(R u101 Z1937 101),(R u57 Z2927 57),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4147,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1190,(R u101 Z1998 101),(R u121 Z3038 121)⟩,⟨(R Z429 u137 137),Z1388,(R u101 Z2304 101),Z3353⟩,⟨Z709,Z1542,(R (R Z2484 u108 108) u128 128),Z3641⟩,⟨Z989,Z1785,Z2773,Z3946⟩⟩,⟨⟨(R u1 Z99 1),(R u120 Z1223 120),(R u100 Z2055 100),(R Z3129 u53 53)⟩,⟨(R u106 Z492 106),(R Z1441 u76 76),(R Z2352 u42 42),Z3428⟩,⟨Z823,(R Z1574 u15 15),Z2580,Z3694⟩,⟨Z1038,(R (R u100 Z1866 100) u108 108),Z2825,(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u12 Z152 12),(R u121 Z1274 121),(R u106 Z2161 106),Z3204⟩,⟨Z554,Z1500,Z2379,Z3519⟩,⟨Z922,(R (R Z1627 u28 28) u160 160),(R (R Z2619 u59 59) u179 179),Z3755⟩,⟨(R u21 Z1083 21),(R u37 Z1908 37),(R u120 Z2895 120),Z4043⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R Z1337 u122 122),Z2213,(R Z3260 u128 128)⟩,⟨(R (R Z644 u5 5) u15 15),Z1520,Z2416,Z3599⟩,⟨Z953,(R Z1656 u128 128),(R u120 Z2680 120),Z3854⟩,⟨(R u21 Z1141 21),Z1957,(R u121 Z2936 121),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4126,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1156 85),(R u37 Z1969 37),(R u121 Z2941 121)⟩,⟨(R Z374 u136 136),Z1353,(R Z2219 u108 108),Z3318⟩,⟨(R (R Z668 u69 69) u79 79),Z1527,Z2435,Z3606⟩,⟨(R Z962 u17 17),(R u106 (R u100 Z1749 100) 106),(R u120 Z2686 120),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4166,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1204 u56 56),(R (R Z2034 u36 36) u56 56),Z3052⟩,⟨Z455,Z1393,(R u101 Z2317 101),Z3376⟩,⟨(R u12 Z790 12),Z1547,(R u57 Z2490 57),Z3651⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z1798 100),(R u120 Z2791 120),Z3958⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1228 120),(R u57 Z2080 57),(R u121 Z3144 121)⟩,⟨(R u106 Z505 106),Z1447,Z2359,Z3475⟩,⟨Z896,Z1580,(R Z2592 u122 122),Z3704⟩,⟨(R u21 Z1046 21),(R u37 Z1873 37),(R u120 Z2838 120),Z4019⟩⟩,⟨⟨(R u100 Z177 100),Z1293,(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u12 Z567 12),Z1507,Z2388,Z3545⟩,⟨Z929,Z1634,Z2644,Z3811⟩,⟨(R u85 Z1107 85),(R u37 Z1914 37),(R (R u120 Z2909 120) u128 128),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4133,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1167 85),(R u37 Z1974 37),(R (R u121 Z2945 121) u122 122)⟩,⟨Z402,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2281 37),Z3323⟩,⟨Z684,Z1533,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3612⟩,⟨Z970,(R u106 (R u100 Z1753 100) 106),(R u120 Z2691 120),Z3910⟩⟩,⟨⟨(R u65 Z70 65),(R u120 Z1215 120),(R u100 Z2044 100),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨Z465,Z1425,Z2333,Z3412⟩,⟨(R u12 Z795 12),Z1554,Z2541,Z3666⟩,⟨Z1018,Z1808,(R u120 Z2795 120),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1245 57),(R u121 (R u106 Z2100 106) 121),Z3167⟩,⟨(R u12 Z516 12),(R u21 Z1458 21),(R u106 Z2367 106),Z3498⟩,⟨Z900,Z1588,Z2606,Z3745⟩,⟨(R u85 Z1062 85),(R u101 Z1889 101),(R u120 Z2842 120),Z4027⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2185,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1513,(R Z2404 u15 15),Z3550⟩,⟨(R Z934 u81 81),Z1640,Z2649,Z3817⟩,⟨(R u85 Z1112 85),(R u101 Z1934 101),(R u57 Z2924 57),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4140,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1182,(R u101 Z1987 101),(R u121 Z3029 121)⟩,⟨(R u1 Z415 1),Z1370,(R u37 Z2290 37),Z3328⟩,⟨Z691,Z1539,Z2465,Z3635⟩,⟨Z982,(R u106 Z1758 106),Z2770,Z3943⟩⟩,⟨⟨(R u1 Z90 1),Z1219,(R u100 Z2050 100),(R u57 Z3112 57)⟩,⟨Z476,Z1433,Z2345,Z3422⟩,⟨Z817,Z1562,(R (R Z2563 u58 58) u178 178),Z3690⟩,⟨Z1032,(R u100 Z1851 100),Z2806,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨Z141,(R u121 Z1265 121),(R u106 Z2148 106),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z528,(R u85 Z1478 85),(R u106 Z2373 106),Z3505⟩,⟨(R Z906 u17 17),(R Z1605 u79 79),(R (R Z2615 u59 59) u179 179),Z3750⟩,⟨(R u21 Z1078 21),Z1905,(R u120 Z2886 120),Z4035⟩⟩,⟨⟨(R Z271 u5 5),Z1328,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3257⟩,⟨(R (R Z639 u5 5) u15 15),Z1517,Z2411,Z3559⟩,⟨Z944,Z1653,(R u120 Z2674 120),Z3823⟩,⟨(R u21 Z1131 21),(R u101 Z1939 101),(R u57 Z2928 57),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4151,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1193,Z2009,(R u121 Z3039 121)⟩,⟨(R u65 Z434 65),Z1389,(R u101 Z2310 101),Z3357⟩,⟨Z710,Z1543,(R Z2485 u128 128),Z3642⟩,⟨Z990,(R (R Z1787 u33 33) u36 36),(R (R Z2775 u53 53) u56 56),Z3951⟩⟩,⟨⟨(R u1 Z100 1),(R u120 Z1224 120),(R u120 (R u100 Z2056 100) 120),(R u121 Z3132 121)⟩,⟨(R u106 Z495 106),(R Z1443 u76 76),(R Z2354 u42 42),Z3430⟩,⟨(R (R Z824 u76 76) u79 79),(R Z1576 u15 15),Z2586,Z3696⟩,⟨Z1039,(R u100 Z1867 100),(R (R Z2827 u53 53) u56 56),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u12 Z155 12),(R u121 Z1277 121),(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R Z3205 u122 122) u128 128)⟩,⟨Z558,Z1501,Z2382,Z3521⟩,⟨Z923,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2632,Z3756⟩,⟨(R u21 Z1085 21),(R u37 Z1909 37),(R u120 Z2901 120),Z4047⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z1338 u122 122),Z2214,(R Z3261 u128 128)⟩,⟨Z651,Z1521,Z2420,Z3601⟩,⟨Z954,(R Z1657 u128 128),(R u100 Z2681 100),Z3866⟩,⟨(R u21 Z1142 21),Z1958,(R u121 Z2937 121),Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4130,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1157 85),(R u37 Z1970 37),(R u121 Z2942 121)⟩,⟨(R Z375 u136 136),Z1355,(R Z2220 u108 108),Z3319⟩,⟨Z671,Z1529,Z2437,Z3608⟩,⟨Z967,(R u100 Z1750 100),(R u100 Z2687 100),Z3902⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4167,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1205 u56 56),(R (R Z2036 u36 36) u56 56),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨Z459,Z1421,Z2325,Z3380⟩,⟨Z792,Z1550,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3661⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z1799 100),(R u120 Z2792 120),Z3959⟩⟩,⟨⟨(R u65 Z117 65),Z1235,(R (R Z2086 u33 33) u42 42),(R u121 Z3150 121)⟩,⟨(R Z506 u76 76),(R u21 Z1449 21),(R u106 Z2361 106),Z3488⟩,⟨Z897,Z1583,(R Z2593 u122 122),Z3706⟩,⟨(R u21 Z1050 21),(R u37 Z1875 37),(R u120 Z2839 120),Z4024⟩⟩,⟨⟨Z179,Z1296,Z2170,Z3211⟩,⟨(R u12 Z570 12),Z1510,Z2390,Z3546⟩,⟨(R Z930 u81 81),Z1635,Z2645,Z3813⟩,⟨(R u85 Z1108 85),(R Z1931 u166 166),(R (R u120 Z2910 120) u128 128),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1168 85),(R Z1983 u167 167),(R u121 Z3026 121)⟩,⟨Z406,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3325⟩,⟨Z688,Z1536,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3613⟩,⟨Z971,(R u100 Z1754 100),(R u120 (R u100 Z2692 100) 120),Z3916⟩⟩,⟨⟨(R u65 Z71 65),Z1216,(R u120 Z2045 120),Z3105⟩,⟨(R u12 Z470 12),Z1427,Z2339,Z3413⟩,⟨(R u12 Z796 12),Z1557,Z2547,Z3668⟩,⟨Z1020,Z1811,Z2796,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1248 57),(R u121 Z2102 121),Z3178⟩,⟨(R u12 Z520 12),(R u21 Z1461 21),(R u106 Z2368 106),Z3500⟩,⟨Z901,Z1592,Z2607,Z3746⟩,⟨(R u85 Z1066 85),(R u101 Z1891 101),Z2850,Z4032⟩⟩,⟨⟨(R Z188 u76 76),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2188,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1514,(R Z2406 u15 15),Z3551⟩,⟨Z936,Z1644,Z2651,Z3818⟩,⟨Z1128,(R u101 Z1935 101),(R u57 Z2925 57),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4141,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1187,(R u101 Z1995 101),(R u121 Z3036 121)⟩,⟨(R u1 Z417 1),Z1373,(R u37 Z2291 37),Z3351⟩,⟨(R Z692 u142 142),Z1540,Z2476,Z3637⟩,⟨(R Z984 u81 81),Z1765,Z2771,Z3944⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1221 120),(R u120 Z2051 120),(R u57 Z3117 57)⟩,⟨(R Z484 u42 42),Z1435,Z2349,Z3424⟩,⟨Z818,Z1566,(R (R Z2565 u58 58) u178 178),Z3691⟩,⟨Z1036,(R u100 Z1854 100),Z2823,(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨(R u12 Z146 12),(R u121 Z1268 121),(R u106 Z2150 106),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z532,(R u85 Z1488 85),(R u106 Z2374 106),Z3506⟩,⟨Z920,Z1606,(R (R Z2616 u59 59) u179 179),Z3752⟩,⟨(R u21 Z1080 21),(R u37 Z1906 37),(R u120 Z2888 120),Z4040⟩⟩,⟨⟨(R Z272 u5 5),Z1331,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3258 u128 128)⟩,⟨(R (R Z640 u5 5) u15 15),Z1518,Z2413,Z3560⟩,⟨Z945,(R Z1654 u128 128),(R u100 Z2676 100),Z3824⟩,⟨(R u21 Z1133 21),(R u101 Z1940 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4152,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1194,Z2011,(R u121 Z3040 121)⟩,⟨(R u65 Z437 65),Z1390,(R u101 Z2311 101),Z3359⟩,⟨Z777,Z1544,(R (R Z2486 u108 108) u128 128),Z3644⟩,⟨Z992,(R (R Z1788 u33 33) u36 36),(R (R Z2776 u53 53) u56 56),Z3952⟩⟩,⟨⟨(R u1 Z102 1),Z1225,(R u120 Z2057 120),(R u121 Z3137 121)⟩,⟨Z502,(R Z1444 u76 76),(R Z2355 u42 42),Z3443⟩,⟨(R (R Z825 u76 76) u79 79),(R Z1577 u15 15),(R Z2588 u122 122),Z3697⟩,⟨Z1040,(R (R u100 Z1868 100) u108 108),(R (R Z2829 u53 53) u56 56),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u12 Z158 12),(R u121 Z1280 121),(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R Z3206 u122 122) u128 128)⟩,⟨(R (R Z559 u76 76) u79 79),Z1503,Z2383,Z3522⟩,⟨Z924,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2641,Z3767⟩,⟨(R u85 Z1103 85),(R u37 Z1910 37),(R (R u120 Z2906 120) u128 128),Z4048⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R Z1339 u122 122),Z2215,(R Z3262 u128 128)⟩,⟨Z654,Z1524,Z2425,Z3602⟩,⟨Z956,(R Z1658 u128 128),(R u100 Z2683 100),Z3868⟩,⟨(R u21 Z1143 21),(R u37 Z1959 37),(R u121 Z2938 121),Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4131,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1159 85),(R u37 Z1971 37),(R u121 Z2943 121)⟩,⟨(R Z376 u136 136),Z1358,(R Z2221 u108 108),Z3321⟩,⟨Z681,Z1530,Z2439,Z3610⟩,⟨Z968,(R u100 Z1751 100),(R u100 Z2689 100),Z3908⟩⟩,⟨⟨(R u65 Z66 65),(R Z1206 u56 56),(R u100 Z2042 100),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨(R u12 Z460 12),Z1422,Z2329,Z3382⟩,⟨Z793,Z1551,(R u121 Z2516 121),Z3663⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z1800 100),(R u120 Z2793 120),Z3960⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1239 57),(R u121 (R u106 Z2093 106) 121),Z3158⟩,⟨Z512,(R u21 Z1452 21),(R u106 Z2362 106),Z3489⟩,⟨Z898,Z1584,Z2594,Z3742⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1879 37),(R u120 Z2840 120),Z4025⟩⟩,⟨⟨(R u100 Z180 100),Z1305,Z2181,Z3226⟩,⟨(R u12 Z576 12),Z1511,Z2394,Z3547⟩,⟨(R Z932 u81 81),Z1637,Z2646,Z3814⟩,⟨(R u85 Z1109 85),(R u101 Z1932 101),(R (R u120 Z2911 120) u128 128),Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4138,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1170 85),(R u101 Z1985 101),(R u121 Z3027 121)⟩,⟨(R u1 Z408 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2285 37),Z3326⟩,⟨Z689,Z1537,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3632⟩,⟨Z979,(R u106 Z1755 106),(R u100 Z2693 100),Z3917⟩⟩,⟨⟨Z87,(R u120 Z1217 120),(R u100 Z2048 100),(R u57 Z3106 57)⟩,⟨(R u12 Z471 12),Z1429,Z2343,Z3415⟩,⟨Z797,Z1558,Z2548,Z3670⟩,⟨Z1027,(R Z1817 u97 97),Z2797,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1251 57),(R u121 Z2106 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z521 12),(R Z1470 u157 157),Z2370,Z3501⟩,⟨Z902,Z1597,Z2610,Z3747⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1895 101),Z2852,Z4033⟩⟩,⟨⟨Z262,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1515,(R Z2408 u15 15),Z3555⟩,⟨Z941,Z1646,Z2656,Z3820⟩,⟨Z1129,(R u101 Z1936 101),(R u57 Z2926 57),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4146,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1188,(R u101 Z1996 101),(R u121 Z3037 121)⟩,⟨(R u1 Z420 1),Z1384,(R Z2299 u173 173),Z3352⟩,⟨(R Z693 u142 142),Z1541,(R (R Z2482 u108 108) u128 128),Z3639⟩,⟨(R Z985 u81 81),Z1782,Z2772,Z3945⟩⟩,⟨⟨(R u1 Z92 1),Z1222,(R u120 (R u100 Z2054 100) 120),(R u57 Z3118 57)⟩,⟨Z491,Z1438,(R Z2351 u42 42),Z3427⟩,⟨Z819,Z1571,(R (R Z2567 u58 58) u178 178),Z3692⟩,⟨Z1037,(R (R u100 Z1865 100) u108 108),Z2824,(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨(R u12 Z149 12),(R u121 Z1271 121),(R u106 Z2152 106),Z3192⟩,⟨(R Z538 u15 15),Z1496,Z2375,Z3517⟩,⟨Z921,Z1608,(R (R Z2618 u59 59) u179 179),Z3753⟩,⟨(R u21 Z1081 21),(R u37 Z1907 37),(R u120 Z2889 120),Z4042⟩⟩,⟨⟨(R Z295 u69 69),(R Z1336 u122 122),Z2209,(R Z3259 u128 128)⟩,⟨(R (R Z642 u5 5) u15 15),Z1519,Z2414,Z3598⟩,⟨Z946,(R Z1655 u128 128),(R u120 (R u100 Z2679 100) 120),Z3825⟩,⟨(R u21 Z1140 21),(R u101 Z1941 101),(R u121 Z2935 121),Z4072⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4153,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1196,Z2020,(R u121 Z3041 121)⟩,⟨(R u65 Z440 65),Z1391,(R u101 Z2313 101),Z3372⟩,⟨(R u12 Z788 12),Z1545,(R (R Z2487 u108 108) u128 128),Z3645⟩,⟨Z995,(R u100 Z1796 100),(R (R Z2777 u53 53) u56 56),Z3953⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1226 120),Z2064,(R u121 Z3138 121)⟩,⟨(R u106 Z503 106),(R Z1445 u76 76),(R u106 Z2356 106),Z3445⟩,⟨Z883,(R Z1578 u15 15),(R Z2589 u122 122),Z3701⟩,⟨Z1041,(R (R u100 Z1869 100) u108 108),(R (R Z2830 u53 53) u56 56),Z4017⟩⟩,⟨⟨(R Z164 u36 36),(R Z1282 u81 81),(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R Z3207 u122 122) u128 128)⟩,⟨(R (R Z560 u76 76) u79 79),Z1504,Z2385,Z3524⟩,⟨Z925,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2642,Z3769⟩,⟨(R u85 Z1104 85),(R u37 Z1911 37),(R (R u120 Z2907 120) u128 128),Z4049⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R Z1340 u122 122),(R Z2217 u108 108),Z3263⟩,⟨(R (R Z665 u69 69) u79 79),Z1525,(R Z2430 u79 79),Z3603⟩,⟨(R Z957 u17 17),Z1712,(R u120 Z2684 120),Z3871⟩,⟨(R u21 Z1144 21),(R u37 Z1960 37),(R u121 Z2939 121),Z4124⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
