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
private def s2727481 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11275624488) (lf 57349) (lf 57349)) (lf 468400752277356552) (lf 1794255) (lf 811059)) (node (node (lf 9887797121271134789636) (lf 15772074038) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1450033) (lf 14698569875) (lf 2040033)) (node (node (lf 47832446984199) (lf 138555109113976) (lf 47832446984199) (lf 47832446984199)) (lf 136902151184567) (lf 53332690001951) (lf 3309885)) (node (lf 123156108116112) (lf 12953575585) (lf 66527500755045) (lf 12886081552))) (node (node (node (lf 1089541) (lf 15302156388) (lf 1089541) (lf 1089541)) (lf 483375) (lf 14027432077) (lf 17114783959)) (node (node (lf 2951623176328392572936) (lf 14362894422) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1466419) (lf 118211661586583) (lf 3178761)) (node (lf 13745371906056) (lf 12819341499) (lf 1144037465621479630) (lf 3227975)) (node (lf 55528894341157) (lf 1679557) (lf 15638241449) (lf 1572888))) (node (node (node (lf 1105927) (lf 11274838056) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 14027448519) (lf 17114816731)) (node (node (lf 14161191059) (lf 123159664394326) (lf 14161191059) (lf 14161191059)) (lf 32988906012692) (lf 16846135515) (lf 3293463)) (node (lf 33537050976269) (lf 106115557187765) (lf 15504023779) (lf 3277139)) (node (lf 8412526037914533249156) (lf 13893165191) (lf 68726792233005) (lf 98966515908636))) (node (node (node (lf 1122313) (lf 123157382692916) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 15101206733) (lf 69827176546366)) (node (node (lf 10537312389) (lf 15301697636) (lf 10537312389) (lf 10537312389)) (lf 34088551759894) (lf 15101305051) (lf 3309867)) (node (lf 3468267126628559306774) (lf 69823216672799) (lf 57731273252903) (lf 3162479)) (node (lf 100616656707719) (lf 127557309087880) (lf 16040911023) (lf 11274616862)))) (node (node (node (node (lf 548871) (lf 12215148598) (lf 548871) (lf 548871)) (lf 101716168319113) (lf 1053962173398220994) (lf 2023651)) (node (node (lf 918828892453707908) (lf 1572931) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751783081) (lf 14765670596) (lf 1144052860462039232)) (node (lf 118209782145159) (lf 136901614280873) (lf 69825364451415) (lf 3277119)) (node (lf 417827) (lf 7121298999747529801888) (lf 15638257893) (lf 126453501706256))) (node (node (node (lf 1409392645) (lf 1925155) (lf 1409392645) (lf 1409392645)) (lf 10994736881380318609442) (lf 15906480269) (lf 16577650871)) (node (node (lf 7674638256168252850312) (lf 15302418532) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959873587) (lf 1108007568553951382) (lf 3260685)) (node (lf 32437673631771) (lf 16845856923) (lf 53332555735073) (lf 3195211)) (node (lf 99517413531813) (lf 1613957) (lf 1925227) (lf 15033171992))) (node (node (node (lf 1543626759) (lf 125355600674856) (lf 1543626759) (lf 1543626759)) (lf 7315234853) (lf 13893165199) (lf 68727732019293)) (node (node (lf 1220629) (lf 15772336214) (lf 1220629) (lf 1220629)) (lf 103915996881045) (lf 14698569883) (lf 3277083)) (node (lf 3394471143134332092428) (lf 106115557138589) (lf 59930162520101) (lf 3277149)) (node (lf 56628003282983) (lf 127008023109831) (lf 15906676941) (lf 13087506460))) (node (node (node (lf 22541666164741) (lf 15772057652) (lf 22541666164741) (lf 22541666164741)) (lf 3154436111) (lf 1843409) (lf 17114833145)) (node (node (lf 1237015) (lf 139653278580836) (lf 1237015) (lf 1237015)) (lf 135802505322647) (lf 16980386013) (lf 3244337)) (node (lf 18144022470681) (lf 11732696719070832541726) (lf 495453140528414758) (lf 3309935)) (node (lf 127005875364007) (lf 745549) (lf 16040960209) (lf 548894)))) (node (node (node (node (lf 1335429) (lf 1597475) (lf 1335429) (lf 1335429)) (lf 8560118005452542083208) (lf 7315529805) (lf 1859795)) (node (node (lf 9961593105863934074886) (lf 15302393956) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 106114751766697) (lf 14765555860) (lf 3227907)) (node (lf 117659959222406) (lf 1531963) (lf 69825364418591) (lf 3178821)) (node (lf 1466531) (lf 680003) (lf 16712016103) (lf 139647641436176))) (node (node (node (lf 10000343173) (lf 16644333688) (lf 10000343173) (lf 10000343173)) (lf 1925293) (lf 7449747535) (lf 8523849851)) (node (node (lf 1812111379) (lf 1925187) (lf 1812111379) (lf 1812111379)) (lf 12550840499) (lf 6376104027) (lf 3260687)) (node (lf 10404369013426501156891) (lf 68723570860085) (lf 436900847076114464) (lf 3342667)) (node (lf 125906229469349) (lf 1630279) (lf 1007723) (lf 1925144))) (node (node (node (lf 10134560903) (lf 136350717116456) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 1712209) (lf 68727664902204)) (node (node (lf 29139004497941) (lf 125359358771296) (lf 29139004497941) (lf 29139004497941)) (lf 846776247694688404) (lf 53332555816989) (lf 3211559)) (node (lf 8117414155484147122316) (lf 139100905971869) (lf 468429893160960036) (lf 3211615)) (node (lf 56628540203047) (lf 15637995717) (lf 69826438291535) (lf 126454307012636))) (node (node (node (lf 11342520455) (lf 12886392886) (lf 11342520455) (lf 11342520455)) (lf 4058562945784431820814) (lf 6107619411) (lf 2089185)) (node (node (lf 17044108140551) (lf 138553901154406) (lf 17044108140551) (lf 17044108140551)) (lf 9076653869361651925142) (lf 16980353181) (lf 3162419)) (node (lf 53328528793617) (lf 106115691372719) (lf 131407143297191) (lf 3219847)) (node (lf 1384489) (lf 876623) (lf 1941681) (lf 15301640222)))) (node (node (node (node (lf 1597575) (lf 14362632278) (lf 1597575) (lf 1597575)) (lf 368675) (lf 7315628109) (lf 16712130791)) (node (node (lf 113261375774854) (lf 16644571256) (lf 113261375774854) (lf 113261375774854)) (lf 11879686289) (lf 51682885648454) (lf 3293443)) (node (lf 18143619751945) (lf 4228341811) (lf 123710025162959) (lf 3293509)) (node (lf 55528357437477) (lf 1728707) (lf 136904835915945) (lf 1335320))) (node (node (node (lf 13221601413) (lf 17046986878) (lf 13221601413) (lf 13221601413)) (lf 1532067) (lf 5302181903) (lf 8523833403)) (node (node (lf 3025491222364862709779) (lf 16912449603) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 6863008549520194945170) (lf 6376087579) (lf 3277077)) (node (lf 120409073885339) (lf 68723570810909) (lf 1013431976714698912) (lf 3293521)) (node (lf 125906229436549) (lf 12027736546106338197510) (lf 2056427) (lf 10469228572))) (node (node (node (lf 11208351879) (lf 12886376500) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 15101206735) (lf 1139548160517701820)) (node (node (lf 99516339626131) (lf 136354475212896) (lf 99516339626131) (lf 99516339626131)) (lf 34638307581975) (lf 68725987057693) (lf 3162411)) (node (lf 52231030448159) (lf 69823216705591) (lf 1062977070778040484) (lf 3178861)) (node (lf 88859811120685952352403462) (lf 127557309087940) (lf 13503516619794991923246) (lf 138548935098396))) (node (node (node (lf 11342585993) (lf 123157516910646) (lf 11342585993) (lf 11342585993)) (lf 16040452263) (lf 1794259) (lf 16980582593)) (node (node (lf 47830433718279) (lf 16912449643) (lf 47830433718279) (lf 47830433718279)) (lf 106115288719541) (lf 69825498701915) (lf 3178813)) (node (lf 53328528744465) (lf 140200551833775) (lf 9076843046387410583718) (lf 9663963152)) (node (lf 26940786647049) (lf 1679555) (lf 1007715) (lf 16643981342))))) (node (node (node (node (node (lf 155653) (lf 12080021539) (lf 155653) (lf 155653)) (lf 97318121824421) (lf 1925327) (lf 679987)) (node (node (lf 86321394720901) (lf 136351656640566) (lf 86321394720901) (lf 86321394720901)) (lf 26941189333009) (lf 14832787653) (lf 2040001)) (node (node (lf 84022336846697872777953286) (lf 139654620758136) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136901614297257) (lf 69825498701903) (lf 3162431)) (node (lf 1335331) (lf 106115557105825) (lf 57731273498665) (lf 13087408144))) (node (node (node (lf 1409359877) (lf 15435874339) (lf 1409359877) (lf 1409359877)) (lf 876591) (lf 14832738501) (lf 17114783927)) (node (node (lf 6493974569610265067656) (lf 15033172035) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3691421747) (lf 135804653068439) (lf 3211529)) (node (lf 17593863946248) (lf 16845873339) (lf 1843297) (lf 3293511)) (node (lf 55528894275589) (lf 15369609413) (lf 2040041) (lf 548888))) (node (node (node (lf 1543577607) (lf 13087604776) (lf 1543577607) (lf 1543577607)) (lf 3288702989) (lf 14966989007) (lf 17114816699)) (node (node (lf 10403111059) (lf 125358687682646) (lf 10403111059) (lf 10403111059)) (lf 29140413874196) (lf 14832853147) (lf 3326231)) (node (lf 51129237020685) (lf 106115557187741) (lf 8634112179769926238370) (lf 3342675)) (node (lf 8412526040113556504708) (lf 15503909063) (lf 13429720636300764741676) (lf 100066027552796))) (node (node (node (lf 13745036271623) (lf 125356405981236) (lf 13745036271623) (lf 13745036271623)) (lf 3288719375) (lf 1712333) (lf 69827176415294)) (node (node (lf 12147990677) (lf 15772450916) (lf 12147990677) (lf 12147990677)) (lf 101717107957927) (lf 16980353243) (lf 3326251)) (node (lf 3468267126628559306766) (lf 69823216607263) (lf 56631493189671) (lf 3211631)) (node (lf 127005875314855) (lf 127557309071496) (lf 140203773452495) (lf 12080021534)))) (node (node (node (node (lf 9518817198302440767492) (lf 1572899) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6789194545579406164104) (lf 1679437) (lf 2023635)) (node (node (lf 17043571204103) (lf 1597632) (lf 17043571204103) (lf 17043571204103)) (lf 11879702697) (lf 14765670548) (lf 3162371)) (node (lf 100065692762246) (lf 136902151184553) (lf 52232909938719) (lf 3309887)) (node (lf 811043) (lf 1597507) (lf 136904835916005) (lf 15771762704))) (node (node (node (lf 2483200005) (lf 1335403) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 1695823) (lf 2039929)) (node (node (lf 7674638256168252833928) (lf 15435874371) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405331) (lf 1108003719927611542) (lf 3162383)) (node (lf 50029859676187) (lf 9224227824150620029082) (lf 53332622934096) (lf 3244363)) (node (lf 95119098552453) (lf 15369543813) (lf 893035) (lf 15301640216))) (node (node (node (lf 2617434119) (lf 126455112319016) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 16040845519) (lf 68727732019261)) (node (node (lf 15944596496403) (lf 136353804124246) (lf 15944596496403) (lf 15944596496403)) (lf 846777897163571364) (lf 9224371956933029675162) (lf 3178789)) (node (lf 88521223397525) (lf 139101174472885) (lf 59930162274341) (lf 3293533)) (node (lf 30239321546759) (lf 118211393151111) (lf 15906676909) (lf 117658213859356))) (node (node (node (lf 22541666230281) (lf 136351522422836) (lf 22541666230281) (lf 22541666230281)) (lf 7449468967) (lf 1712273) (lf 2089213)) (node (node (lf 17044108140563) (lf 15435915366) (lf 17044108140563) (lf 17044108140563)) (lf 135801968320663) (lf 15101304989) (lf 3260721)) (node (lf 53328528793629) (lf 11732696719070832476190) (lf 468430992672604198) (lf 3342703)) (node (lf 127005875298439) (lf 876621) (lf 1958121) (lf 1597470)))) (node (node (node (node (lf 1597573) (lf 1335363) (lf 1597573) (lf 1597573)) (lf 8560118009301034123400) (lf 5436448781) (lf 1859763)) (node (node (lf 9961593105864873598982) (lf 15436611686) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879686313) (lf 1761367) (lf 3252619)) (node (lf 18143619768341) (lf 4228358203) (lf 69825364353055) (lf 3195205)) (node (lf 1859747) (lf 811075) (lf 1908967) (lf 10469212184))) (node (node (node (lf 11074084997) (lf 16912449571) (lf 11074084997) (lf 11074084997)) (lf 1433763) (lf 5436465167) (lf 8389615707)) (node (node (lf 5570207763) (lf 1597547) (lf 5570207763) (lf 5570207763)) (lf 12148170899) (lf 6241869907) (lf 3178773)) (node (lf 10404369013426366930962) (lf 68723570860061) (lf 53332622835744) (lf 3178833)) (node (lf 125905424130181) (lf 56630687948871) (lf 1941739) (lf 16643981336))) (node (node (node (lf 11208302727) (lf 138549740404776) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 53331750412305) (lf 68727664771132)) (node (node (lf 29138736029701) (lf 126458870415456) (lf 29138736029701) (lf 29138736029701)) (lf 846777897163456660) (lf 68725718605853) (lf 3227943)) (node (lf 8117414157133615890572) (lf 9298023808194401632412) (lf 486444291670442020) (lf 3293535)) (node (lf 56628540137479) (lf 13356277897) (lf 69826438291503) (lf 10469859356))) (node (node (node (lf 92918464454789) (lf 12214362166) (lf 92918464454789) (lf 92918464454789)) (lf 12819243183) (lf 5839151123) (lf 2089153)) (node (node (lf 30238650343447) (lf 139653412798566) (lf 30238650343447) (lf 30238650343447)) (lf 9076626847213796245654) (lf 9298167940976811278492) (lf 3195187)) (node (lf 18143888220177) (lf 140200686117047) (lf 9076870068535266394310) (lf 9663873040)) (node (lf 26940786663461) (lf 745539) (lf 15906513073) (lf 15435874334)))) (node (node (node (node (lf 1335443) (lf 15033172003) (lf 1335443) (lf 1335443)) (lf 483373) (lf 6241755149) (lf 16712130775)) (node (node (lf 44531361898505) (lf 16913006716) (lf 44531361898505) (lf 44531361898505)) (lf 106114751733905) (lf 51682885648406) (lf 3318163)) (node (lf 144128933447761928) (lf 4228341787) (lf 140202833862871) (lf 3342661)) (node (lf 29139809902597) (lf 1859779) (lf 15638257833) (lf 11274616856))) (node (node (node (lf 11074183301) (lf 98967321215016) (lf 11074183301) (lf 11074183301)) (lf 1053944579064430754) (lf 7449862223) (lf 17114833147)) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 4501428942933745877018) (lf 3162391)) (node (lf 102265051635858) (lf 68723570745373) (lf 1859683) (lf 3342673)) (node (lf 6641602578041397330052) (lf 12027736550504384708614) (lf 1941613) (lf 10469269532))) (node (node (node (lf 11208417415) (lf 12080144436) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 1712335) (lf 2089087)) (node (node (lf 10537312403) (lf 138553498501216) (lf 10537312403) (lf 10537312403)) (lf 34088551858214) (lf 68725718491165) (lf 3195179)) (node (lf 52231030431771) (lf 69823216705567) (lf 1044961022799544484) (lf 3195245)) (node (lf 100617059377319) (lf 114362498449544) (lf 13503584176538449985582) (lf 139648446742556))) (node (node (node (lf 756683911430455428) (lf 125356540198966) (lf 756683911430455428) (lf 756683911430455428)) (lf 12819226767) (lf 1728659) (lf 2072801)) (node (node (lf 47832447000599) (lf 16913358972) (lf 47832447000599) (lf 47832447000599)) (lf 101717107974313) (lf 53332690034719) (lf 3195197)) (node (lf 106113677893777) (lf 1144019871287689390) (lf 9076870068535266164902) (lf 10939924496)) (node (lf 468400752277372964) (lf 1794253) (lf 1007699) (lf 16912449566))))) (node (node (node (node (node (lf 286725) (lf 12080930868) (lf 286725) (lf 286725)) (lf 92919941079177) (lf 1794243) (lf 67076786634802)) (node (node (lf 95118293082253) (lf 138550679928886) (lf 95118293082253) (lf 95118293082253)) (lf 26941055115281) (lf 14832787605) (lf 16711950529)) (node (node (lf 84023517546408279781031942) (lf 139654889193596) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115288703145) (lf 53332689936415) (lf 3211583)) (node (lf 303139) (lf 12953559217) (lf 66527500754985) (lf 123154966773776))) (node (node (node (lf 2483101701) (lf 15436374118) (lf 2483101701) (lf 2483101701)) (lf 483363) (lf 15906480325) (lf 16577781975)) (node (node (lf 7674638247921714299016) (lf 15033983072) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3959857203) (lf 1108007568553951430) (lf 3178765)) (node (lf 17593863929864) (lf 16845889723) (lf 53332690051153) (lf 3342663)) (node (lf 88253503491431971867082756) (lf 13758931077) (lf 16712016041) (lf 1597464))) (node (node (node (lf 2617319431) (lf 117659019165736) (lf 2617319431) (lf 2617319431)) (lf 7315267629) (lf 16040730831) (lf 16846119099)) (node (node (lf 12013723795) (lf 126458199326806) (lf 12013723795) (lf 12013723795)) (lf 32988905898004) (lf 16846151899) (lf 3195163)) (node (lf 3394345040695296950284) (lf 139100906021045) (lf 1876069) (lf 3178845)) (node (lf 1368103) (lf 14430036103) (lf 13429788191944845393964) (lf 12886179868))) (node (node (node (lf 22541666164743) (lf 126455917625396) (lf 22541666164743) (lf 22541666164743)) (lf 7449485359) (lf 14027432081) (lf 69826371108926)) (node (node (lf 12147925125) (lf 136354743648356) (lf 12147925125) (lf 12147925125)) (lf 101717107859607) (lf 14832853149) (lf 3178801)) (node (lf 3468267126628559273998) (lf 11732412989545260630046) (lf 61029808136231) (lf 3244399)) (node (lf 127004935774343) (lf 647245) (lf 140203773452463) (lf 12214255646)))) (node (node (node (node (lf 1106053) (lf 1573027) (lf 1106053) (lf 1106053)) (lf 8560118009301034123428) (lf 5436448837) (lf 2023603)) (node (node (lf 43432789811215) (lf 14362869846) (lf 43432789811215) (lf 43432789811215)) (lf 106114751783057) (lf 14094467220) (lf 3187075)) (node (lf 117657878806662) (lf 864792845495992488) (lf 69825364451359) (lf 3326271)) (node (lf 1351843) (lf 565315) (lf 15638257893) (lf 136349106503696))) (node (node (node (lf 4630683653) (lf 1925283) (lf 4630683653) (lf 4630683653)) (lf 1417379) (lf 5436465223) (lf 136905708339384)) (node (node (lf 1204243) (lf 15436636262) (lf 1204243) (lf 1204243)) (lf 92484965266054652776169490) (lf 1108007568553853078) (lf 3211535)) (node (lf 10404224882845128286226) (lf 1548349) (lf 436900847076114464) (lf 3260747)) (node (lf 125905692598437) (lf 15369609413) (lf 909419) (lf 15435874328))) (node (node (node (lf 4764917767) (lf 11275165736) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 14966972559) (lf 68726792364093)) (node (node (lf 29138736029715) (lf 138552827412566) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163571348) (lf 1810525) (lf 3309861)) (node (lf 121508719730843) (lf 106115557073053) (lf 486445941139456068) (lf 3342685)) (node (lf 56628540153895) (lf 127008023044231) (lf 9298226494919463764140) (lf 123155772080156))) (node (node (node (lf 9740061023700435124228) (lf 138550545711156) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4228243471) (lf 15101206673) (lf 17114833089)) (node (node (lf 30238247673875) (lf 15772467302) (lf 30238247673875) (lf 30238247673875)) (lf 7010591510958326464662) (lf 16980353229) (lf 3309873)) (node (lf 18144022437905) (lf 11732696719070564040734) (lf 128108608413863) (lf 3252619)) (node (lf 6715398561535624495238) (lf 647235) (lf 1958097) (lf 14362001438)))) (node (node (node (node (lf 1204359) (lf 1597603) (lf 1204359) (lf 1204359)) (lf 8560118009301034107016) (lf 6241755205) (lf 1728691)) (node (node (lf 113809185431687) (lf 1572971) (lf 113809185431687) (lf 113809185431687)) (lf 106114751766673) (lf 52232641470535) (lf 3260675)) (node (lf 13745439023113) (lf 4094124083) (lf 105785658223678075989245982) (lf 3227973)) (node (lf 1351717) (lf 1614019) (lf 15638257833) (lf 245784))) (node (node (node (lf 13221568645) (lf 16912769148) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 6375989319) (lf 8389615675)) (node (node (lf 1812127763) (lf 16643981379) (lf 1812127763) (lf 1812127763)) (lf 12550856883) (lf 8255152219) (lf 3195157)) (node (lf 10404369013426501148690) (lf 33538661785629) (lf 53332488618016) (lf 3211601)) (node (lf 99517413499013) (lf 56630687883271) (lf 1958123) (lf 16912449560))) (node (node (node (lf 13355786375) (lf 139649252048936) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 53331750395921) (lf 563017030879117372)) (node (node (lf 10182728842672787832836) (lf 15033262176) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1499191) (lf 68725987057741) (lf 3309863)) (node (lf 34636831121431) (lf 1564735) (lf 486445941139210276) (lf 3318163)) (node (lf 88858040197222780681601030) (lf 14027382921) (lf 61029808201775) (lf 15771861020))) (node (node (node (lf 9731907717) (lf 13087719478) (lf 9731907717) (lf 9731907717)) (lf 12819226791) (lf 12470404365078690807826) (lf 17114603713)) (node (node (lf 47830836387863) (lf 16643981419) (lf 47830836387863) (lf 47830836387863)) (lf 9076653869361651826838) (lf 1826911) (lf 3227955)) (node (lf 53328528777241) (lf 140200686117039) (lf 9076870068535266394278) (lf 85771570872336)) (node (lf 22542605918217) (lf 12175328519692063703106) (lf 1908913) (lf 876574)))) (node (node (node (node (lf 1597587) (lf 15033720928) (lf 1597587) (lf 1597587)) (lf 876589) (lf 14027432133) (lf 16712130743)) (node (node (lf 44533509398541) (lf 17047224446) (lf 44533509398541) (lf 44533509398541)) (lf 12953460905) (lf 47834259308566) (lf 3326211)) (node (lf 144128933447761928) (lf 8254906427) (lf 140202699612375) (lf 3162439)) (node (lf 55528894308389) (lf 1613893) (lf 1908965) (lf 12080021528))) (node (node (node (lf 13221666949) (lf 100066832859176) (lf 13221666949) (lf 13221666949)) (lf 1417261) (lf 7449731087) (lf 16980599003)) (node (node (lf 10403094675) (lf 17046683715) (lf 10403094675) (lf 10403094675)) (lf 33538661720085) (lf 14967087323) (lf 3211543)) (node (lf 119859250946194) (lf 11658617006051033448476) (lf 6913040483) (lf 3162451)) (node (lf 8412526040113757855906) (lf 14430101703) (lf 68726792429645) (lf 10940022812))) (node (node (node (lf 13355901063) (lf 13087703092) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 14027448465) (lf 69826438225983)) (node (node (lf 12147925139) (lf 139653010145376) (lf 12147925139) (lf 12147925139)) (lf 34088551858198) (lf 12839366271999406604316) (lf 3244331)) (node (lf 2287540397372235497486) (lf 34638307647519) (lf 1062977070777794724) (lf 3309933)) (node (lf 96218610196615) (lf 1044949476048404616) (lf 17114718439) (lf 286750))) (node (node (node (lf 9887797121270329483268) (lf 126456051843126) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040583343) (lf 14698602707) (lf 2072769)) (node (node (lf 47832446984211) (lf 17046683755) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297269) (lf 53332690001999) (lf 3244349)) (node (lf 123708011454621) (lf 106115691421857) (lf 9076870067985174806694) (lf 98965710602256)) (node (lf 468396903785332744) (lf 1925325) (lf 1007667) (lf 17046683678))))) (node (node (node (node (node (lf 286727) (lf 12214255651) (lf 286727) (lf 286727)) (lf 101716168335497) (lf 1925339) (lf 2056439)) (node (node (lf 112710479126669) (lf 139650191573046) (lf 112710479126669) (lf 112710479126669)) (lf 1369121227842879504) (lf 14832672917) (lf 1843393)) (node (lf 118209782145171) (lf 136902151184565) (lf 69825498701855) (lf 3244351)) (node (lf 319523) (lf 12953526449) (lf 66527500738601) (lf 125353990062096))) (node (node (node (lf 4630585349) (lf 876579) (lf 4630585349) (lf 4630585349)) (lf 876603) (lf 13758931085) (lf 16577781943)) (node (node (lf 7674638256168252850316) (lf 15301640259) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3557187603) (lf 999917328870719638) (lf 3195149)) (node (lf 1269787) (lf 12550824091) (lf 53332690051105) (lf 3162443)) (node (lf 88255274378863047984037892) (lf 1876165) (lf 1908905) (lf 14362001432))) (node (node (node (lf 4764803079) (lf 123156577386536) (lf 4764803079) (lf 4764803079)) (lf 4094009381) (lf 16040714439) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 14362173526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101716973625493) (lf 14967070875) (lf 3244315)) (node (lf 3394471143134332141580) (lf 106115557138605) (lf 59930162520133) (lf 3195229)) (node (lf 30239724216359) (lf 15503777927) (lf 16980484325) (lf 10469531676))) (node (node (node (lf 13745036271621) (lf 12080472116) (lf 13745036271621) (lf 13745036271621)) (lf 4228243495) (lf 15101206733) (lf 9408965512754617893054)) (node (node (lf 810733704834072708) (lf 138553766936676) (lf 810733704834072708) (lf 810733704834072708)) (lf 105015642742935) (lf 15101305037) (lf 3211569)) (node (lf 1318945) (lf 11732696719070832541742) (lf 495453140528414790) (lf 3285391)) (node (lf 100617059360903) (lf 630851) (lf 9372022478413690945710) (lf 1572894)))) (node (node (node (node (lf 1204357) (lf 548899) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 6241787981) (lf 2056419)) (node (node (lf 9961593097067841052678) (lf 15033958496) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 12953460911) (lf 120960373522580) (lf 3195139)) (node (lf 117659959222418) (lf 1116998273120780456) (lf 69825364418639) (lf 3350935)) (node (lf 1368227) (lf 581699) (lf 128108608659625) (lf 138548129792016))) (node (node (node (lf 2508919334607006007301) (lf 16643981347) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1532077) (lf 6376005711) (lf 2056315)) (node (node (lf 1543675923) (lf 876611) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 1794139) (lf 3244303)) (node (lf 10404368998033204142098) (lf 33539064504349) (lf 53332622934048) (lf 3293515)) (node (lf 99517145063557) (lf 15369543813) (lf 876643) (lf 876568))) (node (node (node (lf 4765048839) (lf 15771959336) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 8781650092566125265038) (lf 68727664902236)) (node (node (lf 15944596496389) (lf 139652339056726) (lf 15944596496389) (lf 15944596496389)) (lf 828761849185206420) (lf 68725987057755) (lf 3162407)) (node (lf 6936696433977169445004) (lf 139100905971885) (lf 486445941139456036) (lf 3162463)) (node (lf 56627600613383) (lf 8486466157489704943750) (lf 1957999) (lf 125354795368476))) (node (node (node (lf 9731907719) (lf 139650057355316) (lf 9731907719) (lf 9731907719)) (lf 7449600047) (lf 1728595) (lf 2089209)) (node (node (lf 47830433718291) (lf 136354877866086) (lf 47830433718291) (lf 47830433718291)) (lf 9076653869361651925158) (lf 14832738461) (lf 3326257)) (node (lf 53328528793625) (lf 106115691405495) (lf 127008828350631) (lf 3187075)) (node (lf 8486285992611741450374) (lf 745551) (lf 1941713) (lf 15033171998)))) (node (node (node (node (lf 1335431) (lf 14362001443) (lf 1335431) (lf 1335431)) (lf 385069) (lf 7315497029) (lf 1126035161941164210)) (node (node (lf 95667176464518) (lf 1925312) (lf 95667176464518) (lf 95667176464518)) (lf 12953460909) (lf 52232641372183) (lf 3285391)) (node (lf 18143619768329) (lf 8254890043) (lf 123710025195735) (lf 3260741)) (node (lf 29140078370853) (lf 1630403) (lf 16712016103) (lf 286744))) (node (node (node (lf 11074117765) (lf 17046683683) (lf 11074117765) (lf 11074117765)) (lf 1925295) (lf 7449731143) (lf 8523833435)) (node (node (lf 5570224147) (lf 16644595832) (lf 5570224147) (lf 5570224147)) (lf 12282388627) (lf 6376087635) (lf 3227925)) (node (lf 120407060603027) (lf 68723570810925) (lf 15101304993) (lf 3244369)) (node (lf 125906229502117) (lf 12027664488512300269574) (lf 1925347) (lf 17046683672))) (node (node (node (lf 10134610055) (lf 100067638165556) (lf 10134610055) (lf 10134610055)) (lf 12684992653) (lf 1513254010252525584) (lf 68726725247036)) (node (node (lf 10182836931262867980292) (lf 15772418144) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 34638307680279) (lf 53332555702301) (lf 3326247)) (node (lf 52229017165847) (lf 34638576148511) (lf 1062977070778040516) (lf 3228003)) (node (lf 88859811084653856798556166) (lf 14027366537) (lf 13503584176538450182222) (lf 136349911810076))) (node (node (node (lf 11342520453) (lf 117659958689846) (lf 11342520453) (lf 11342520453)) (lf 11745419407) (lf 1761491) (lf 2072825)) (node (node (lf 30238247673863) (lf 16644923512) (lf 30238247673863) (lf 30238247673863)) (lf 9076653868811560468630) (lf 53332690034775) (lf 3277107)) (node (lf 53328528777233) (lf 140200551866551) (lf 8781695141208057757862) (lf 9663922192)) (node (lf 26940786663433) (lf 1695949) (lf 1071986469257216176) (lf 1925150)))) (node (node (node (node (lf 873787397950718084) (lf 15301640227) (lf 873787397950718084) (lf 873787397950718084)) (lf 385059) (lf 14832771277) (lf 17114783975)) (node (node (lf 1771031555610981269512) (lf 14362001475) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 12953460881) (lf 51682885550102) (lf 3350935)) (node (lf 17593863946260) (lf 4501284810151336230938) (lf 140202699579599) (lf 3211591)) (node (lf 55528088969221) (lf 1459208065340948484) (lf 15638241449) (lf 12214255640))) (node (node (node (lf 13221798021) (lf 12886278184) (lf 13221798021) (lf 13221798021)) (lf 3288703013) (lf 4058707078566841466894) (lf 16980598971)) (node (node (lf 12013707411) (lf 17047249022) (lf 12013707411) (lf 12013707411)) (lf 32988906012708) (lf 14832853203) (lf 3277079)) (node (lf 33537319477275) (lf 11658900734477227884572) (lf 106993846205060452603936802) (lf 3227987)) (node (lf 8412490009117514285188) (lf 15503843527) (lf 68726792429613) (lf 92369446043676))) (node (node (node (lf 13356032135) (lf 117659824472116) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 15101206735) (lf 69827176546398)) (node (node (lf 99516339626117) (lf 126459138850916) (lf 99516339626117) (lf 99516339626117)) (lf 30239925518358) (lf 12839492372788972978204) (lf 3260715)) (node (lf 3468132018089646800910) (lf 69823216672815) (lf 1892455) (lf 3342701)) (node (lf 127005338443943) (lf 127556637982856) (lf 16040911055) (lf 1335326))) (node (node (node (lf 9887797121271134814221) (lf 12214689846) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 8781505959783715618958) (lf 14430134419) (lf 16980385985)) (node (node (lf 47832447049751) (lf 17047576702) (lf 47832447049751) (lf 47832447049751)) (lf 106115288719529) (lf 69825498701911) (lf 3277117)) (node (lf 105563922071696) (lf 12953575601) (lf 1908841) (lf 100065222246416)) (node (lf 468400752277372936) (lf 1695939) (lf 811091) (lf 11274616867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241e1d984fd0931 0xbb6176860d05e9 0xb4a17ac2af05e1 0x198a06fc0df035e) (w 0x242e1b089098c62 0x24361288253029d 0x127a487c5fb0cc5 0x147c25249118a02)) (q (w 0x141c48549138c42 0x245e26a852e922b 0x8a41af81c705b5 0x1a4c36586dd034e) (w 0x2c34586910d1a 0x18343098574834f 0x246e2fe82dc9233 0x180c24d491d8cc6))) (q (q (w 0xf406d801e923f 0xb72490c4890916 0x188425449238546 0x249e3188652924b) (w 0x24a616882090599 0x12b2495c0ff0939 0xef4253c4a70c16 0xea424644ad8a32)) (q (w 0x2442497c0e5125b 0x14f42b3491181ea 0x24ce3b887289263 0x165c49ac6190c59) (w 0xe9c2e38556926f 0x1e6c17f87a09273 0xf0c255493b8f3e 0x1e8418587b2927b)))) (q (q (q (w 0x17ec32f493f8f36 0x12224a1c4991283 0xf1425349458742 0x1a5e34b86b0928f) (w 0x1b12358c58111a1 0x1af408146c58ee2 0x252630682cc8207 0x9a6136826905b5)) (q (w 0xb0a136c3a10921 0x1a6c360494b8546 0x1b843aa872e8d37 0xbca360c22907ea) (w 0xacc166494d83c2 0x7a4a8c0dd129f 0x10f44a1495381ba 0xf1400f44398872))) (q (q (w 0x250e1aa82f0887b 0x1b8e114869f0dc5 0xbc24aac4770915 0x18042a849578c46) (w 0x256e278848a92b3 0x257627284ef0811 0x257e1ef841d07c1 0x8ea361c69f0d85)) (q (w 0x22dc00f4961849a 0x36c24848b79062 0xbb24b1c3a109de 0xddc11d496583b6) (w 0x10f61cb843c86ef 0x8a24b3c6370cc5 0x79410946e18dc2 0x111c2f349698b36))))) (q (q (q (q (w 0x12f4211840892d7 0x120409b84ca92db 0x25c6487849a92df 0x1fae3ef87eb003d) (w 0x20244b9c62905e5 0x84a4bac18f0322 0x25e62d38977853a 0xc1c0f682350571)) (q (w 0x194a15cc18f0616 0x24824bdc4d90672 0x3944a9492192ba 0x257615182c092a7) (w 0xd4c1f1803305a1 0xe8424884ed083e 0x11e423d8409003e 0x130430b497d8c2a))) (q (q (w 0x7c20482b312ff 0x123424583a90742 0x12424a9c95312fa 0x7c27783a101c2) (w 0x248423c847b0812 0x2606277826c92fb 0xf8a4c1c4790812 0x122a4c2c45100c2)) (q (w 0x156a4b6c48d12da 0x6743d58987874e 0x118c1f14989832a 0xb6a4c6c3a11317) (w 0x38c4c1498f8546 0x8ac11a89531242 0xce415f492183da 0x1e74151898912a7)))) (q (q (q (w 0x1e6c103898c9307 0x19e43d049839306 0x194a33cc9830f6a 0xc043d049838bfa) (w 0x18b433c879f1313 0xc2417e89208cf3 0x2486316818f060e 0x18bc31e897b0f69)) (q (w 0x199c1aa82da931b 0x1ed419c89270f6e 0x25b424584cd09c6 0x185c150879d0f62) (w 0xae43d0496d88f2 0xb8c3cf896d017e 0x102423c898d0c2e 0x1e4c490879d0cf2))) (q (q (w 0xe5c1df862d12fa 0x17c0e2818f0c32 0x1ec42b785710ada 0xfd449987628573) (w 0x1a422b8c5d905c7 0x2c36e86798eda 0xd141a7823a92db 0x2c33c872a869f)) (q (w 0xa8c15f467987ea 0x26462fc854e931b 0x12624c9c2af059d 0x1cc10a499589fe) (w 0x265e0ce855080e7 0x31a34ec69f0d39 0x1dbc393469f8566 0x266604083f50d4a)))))) (q (q (q (q (q (w 0x253a4cdc2b50c2d 0x6740fd40d981b2 0x18f631e8616929f 0x127a4cec6430475) (w 0x48a4cfc4ff01f6 0x1a4400549a181ea 0xcb432946918d26 0x268e03581228d27)) (q (w 0xb2a4d2c4170c9d 0xabc43449a7855e 0x26ae0ef823a9353 0x8a24d6c29b0711) (w 0x16ec327496d92da 0x1b7636e8228935f 0xfd24d8c5f90a99 0xd0411d472b8e56))) (q (q (w 0x26d612882cc9367 0xb824dbc2a105a1 0x5d43e249b981e6 0x26f62fe86629377) (w 0x1a2e346868b0015 0x14ba346c3611371 0x3ec24e49bf82ea 0x270e074849e9383)) (q (w 0x14ba2dcc5b91339 0x3dc091499d89ea 0x26860b789a0938b 0x47a195c2b50655) (w 0x3d43f249c78192 0x272e15182de9393 0x18641cb83bf1241 0x15be2b7856d00be)))) (q (q (q (w 0x15b430c83090c59 0x127430182de9243 0x273e1d7855a939b 0x18b22b7c2370add) (w 0x24842b781ed05fa 0x15b402f818f0c32 0x248606981248adf 0x267c4e8c6831119)) (q (w 0x274e1d882b90786 0x17c0c7839712f9 0x21dc48887e492fb 0xae41d883c313a6) (w 0x274e4c182c08573 0x22724eac0f30f71 0x1a0c15c89d78cde 0x25ee318897a8573))) (q (q (w 0x15b430c83010c59 0xefc4be49d98572 0x227444b897b0f8a 0x226a4bec66f13b2) (w 0x25f633b897d0d06 0x27324ecc3af0921 0x15bc42c49cd81f6 0x186431682b90602)) (q (w 0x227215cc97d0ada 0x5ac297456d8d06 0x25f623b84a88adf 0xc9e19483270c2d) (w 0x14541fa89330ea1 0x24ce1a389b28653 0x12324d9c39d0921 0x18042a749db88ee))))) (q (q (q (q (w 0x17fc2b349dd8586 0x4ac36049df893a 0x15042bc41298252 0x432095c6190b16) (w 0x1292007c00f001a 0x145c25249e18a32 0x11fc25549e388fa 0x279e314810713cb)) (q (w 0x24ca4f4c107116d 0x8ea4f5c34b11f6 0x1c4a1a6c343069a 0x27b639a87138ee2) (w 0xb2a4f7c0f50fcd 0x27c611782b1037e 0x27ce2e885d30d81 0x15d24fac5ff0ad5))) (q (q (w 0x144448549f78a82 0xcec2df865493f3 0x173c1d8857c93f7 0x241428887fa93fb) (w 0x71407482f293ff 0x280e26684909403 0x1272502c1e905dd 0xdcc17749f593ea)) (q (w 0x9cc4b04a078c46 0x282602a857892c3 0x2a505c4290111 0x187c2ba469d8d3a) (w 0x283e28b84a6941b 0x1624508c6250af1 0x7ac1794a138a82 0xdee190837a942b)))) (q (q (q (w 0xd4a1bbc37906ed 0x6e41674235846a 0xbd413a82f286f3 0x14f42b44275855e) (w 0x28163138a04942f 0xdea50cc62705e9 0xb3a1bdc2f504ea 0x11b405549b5936a)) (q (w 0x286e29e856a88db 0xdee157837b0599 0x28761b9862305e9 0xb3c24683a7037d) (w 0x44400a810e943f 0x446274848a821f 0x28862e483a30aad 0x2422511c6310cc1))) (q (q (w 0x94c0df4a258a22 0x179a513c18d006e 0xe5c1e745e78b6a 0x150e1cd8542879f) (w 0x7ba0f6c18f03d9 0x16cc2e641ef831e 0x6fe0c681be8b9b 0x7020ddc18d0375)) (q (w 0x6340e141c1831a 0x6f60c681bc8387 0x28724b5c5b512d5 0x6344b04a1d85f2) (w 0x17162d585c492c3 0x7522e1c5ab0b85 0x61c0ec41d5830e 0x75e0c381d683b3))))))) (q (q (q (q (q (q (w 0x11d2156c1890559 0xe3c1db44758722 0xeee1c783ba876f 0x6921dcc38f0771) (w 0x16b42ed41a5830a 0xe7e1c6839e8bb7 0x17622ebc5ad0bad 0x16bc29f45d98b5a)) (q (w 0x25a603889688a7f 0x10e24f8c23913e1 0x13642b744398a1e 0x27ce2d689f29453) (w 0x2a0d3c185034d 0x1a3c00546998d32 0x2e34a800a8d1f 0x8a234ac6d90451))) (q (q (w 0x1b7c11446d98db6 0x1b6e37a82ac8453 0xab236fc6f70559 0x1bc415646f38de6) (w 0x1bc639383f4855b 0xfd237ac72907e9 0x1cbc1fa46f78e5a 0xfd639883f48e4f)) (q (w 0x11d2394c73f08e9 0x1d0c23a472d8e82 0x11d639e84748e5f 0x1c0a29fc7570a7d) (w 0x1dbc35547038ede 0x1aee3b786ba8d57 0x1c72367c76f0d9d 0x1dbc3a7471d8ede)))) (q (q (q (w 0x1cf63b787608e63 0xab234ac76f0d29 0x1dbc37842ad8ede 0x11d63b784748de3) (w 0x1ad2353c7710d4d 0x1dc437d46b58ee2 0x1cfe3b887468df7 0x1a3a3a0c7710eb5)) (q (w 0x1dc436c468f8ee2 0x1bce3b886f28db3 0x1ada37ac7710de9 0x1db436946b78eda) (w 0x1c563b687148da7 0x1b6a390c76d0e41 0x1db439446db8eda 0x14fe3b6853e8e53))) (q (q (w 0x1aa238bc7670e2d 0x1d9c37546a98ece 0x2e3b3800a8dd7 0x1bda114c7670451) (w 0x1d5438c46f78ece 0x1c8e3aa87228e33 0x1d2a39cc7550e71 0x1d543a947438eaa)) (q (w 0x1a663aa86988e8f 0x1c32393c7550e4d 0x1c3c36b470d8e1e 0x1bbe38786ee8daf) (w 0x7a1ffc3ff003d 0xe5400f43998732 0x1c3e408801e872b 0x7a3a5c8b3003d))))) (q (q (q (q (w 0xe5c00f438b8716 0xe6e1cd801e872f 0x7a1fcc3f9003d 0x210c00f4405880a) (w 0x1d4e454801e8e9f 0x7a3aac88b003d 0x22fc00f47579176 0x1d86450801e8eb7)) (q (w 0x7a3b3c875003d 0x1e9400f476d915a 0x1dc6452801e8edf 0x7a3d2c85d003d) (w 0x1f2400f47838f06 0x7600e8408803f 0x10223e4c8150811 0x6420440138026))) (q (q (w 0x102641687c88033 0x1c3a2a1c1930a85 0x20ac3a5470f8306 0xe2e409838a8e97) (w 0x14fa1cdc1930735 0x20043a7453f8316 0x1d4e41087528e9f 0x1d5a3aac80d0ea9)) (q (w 0x20e43ad4757906a 0x1d8640c87608eb7 0x1db23b3c8090ecd 0x1e643b7476d904a) (w 0x1dc640e87708edf 0x1e0a3d2c8050f49 0x1ef400f477b8ef6 0x1e0e0ce89dc803f)))) (q (q (q (w 0xafa3e4c19d0aa9 0xf8a408c19d12b2 0x204e234859d074e 0x4c00c801d116d) (w 0x189c2bc481591ee 0x255a421c1e3105b 0x169c1f0485d86ee 0x6bc167487588d2)) (q (w 0x22861ce848e9117 0x2296139827b0145 0xac4454c03b0595 0x17e432748ad93e2) (w 0x73c4b648b38a9e 0x22b416648bb8392 0xa3411d48ad8562 0x184055428d852a))) (q (q (w 0x7c40ca8a270402 0x22fe0768690852b 0x1b824abc3550711 0xb641ac81fb0332) (w 0x13e44b3495986be 0x2776067812492cf 0x14ba4f8c1cd142d 0xb640ff4a2b89f6)) (q (w 0x3b433c4a2d8246 0xd84079891c945f 0x61c0c281fa9463 0x2204404828c9467) (w 0x22b41464a358efe 0x1a644ac428d870e 0x47c034806501da 0x2c35f48ad945a)))))) (q (q (q (q (q (w 0x5ec3e14959820a 0x3dc34e477f8efe 0x1a4032869c945b 0xaa407682dc946f) (w 0x72c0e386e30d3a 0x8040ff819f0332 0x3b415582dc9473 0x28ec51b8a389477)) (q (w 0x28e60e386dc946f 0x14ba51ec2f90fc9 0x280408f4a3f89f2 0x8841b64a0183f6) (w 0xdcc3fe436986d2 0xbe44d3436d8fca 0x290e30182dc9483 0x2916064819505a1))) (q (q (w 0x28fa523c00b0d71 0x109c0444a3f89a2 0xf1406e8394884f 0x153c0cf839e9493) (w 0x3245004a4b8a9a 0xbe44d382cd032a 0x512500c629055e 0x38c24541458196)) (q (w 0x11dc527c4f1149b 0x294e072875494a3 0x295607680cb023d 0x14f452bc1cd0ad5) (w 0x13d4074891c94b3 0x18941e184a50956 0x2976211881494b7 0x2512489c3bd1225)))) (q (q (q (w 0x3942454a5f89da 0x298e065869894c3 0x4c00c801d0ea9 0x299e2fe82da94cb) (w 0x61416f811703f9 0xb7a534c1870312 0x643ad4a6b8396 0x2aa536c8ff0026)) (q (w 0x1ee2537c08300ea 0x2aa538c16f02ea 0x1d4009845d88ba 0xbe417840838106) (w 0x29d61ad866294e7 0x29de03280f10245 0x6140c5854f103d 0x22fe07b88be94f3))) (q (q (w 0x35c0904a7b85be 0x67c53d82d70556 0x269a16bc6b703fa 0x21cc2a882f9032a) (w 0x29ee1c68393114e 0x251a53ec3c30fa1 0x39408f839501d2 0x122c24480c901ba)) (q (w 0x150c159861694ff 0x23cc476810b0c76 0x129425483c3078a 0x4243ad463b88ee) (w 0x2a0e07982dc9503 0x295409180cf1459 0x194447c4a2d824a 0xcf2542c5ab0b62))))) (q (q (q (q (w 0xc5c34a8a878df2 0x1b7416b82da9513 0x18d42a781f903e6 0x1c22545c5fd0bf2) (w 0x2a36189836b0452 0x122a547c53d03b1 0x16c45444a918192 0x193a544c6570c9e)) (q (w 0x29343e24a938b62 0x18cc1944a9588ee 0x198254bc9270ca6 0x1c9c19486e10626) (w 0x1554034839e9533 0x181254ec2011537 0x18d43294a9f8552 0x27a2551c3331543))) (q (q (w 0x11ac53749e98212 0x9841328660954b 0x9841328664954f 0x87411182869553) (w 0x2aae0788678843b 0xb4c16882af061d 0x48c02581fc955b 0x5bc3fd4aaf80ca)) (q (w 0x17143a086e69563 0x9142088ab3850e 0x1bc43ac85c4956b 0x16ac1228411156f) (w 0x2aee03481fc9573 0x29c255bc5ab156d 0x2ada528cab114a2 0x299c5534ab1848a)))) (q (q (q (w 0x197a533c26104be 0x17e429e8abd8bb2 0xa1c34a86e4957f 0x2b0e01685549583) (w 0x2b1622b86f10e65 0x292a563c35905b5 0x1cd438986f50726 0x7cc16d4ac988ae)) (q (w 0x2b2e2a685550c02 0x2b2439d86ef0439 0xd64560421d88ae 0x18941e184a4959b) (w 0x153429e87f3159f 0x11dc55c8ac9081a 0x141c27c87e90fea 0x171255cc42f09ea))) (q (q (w 0x188431d4ad1848a 0x292c27d853d0ffa 0x1c4c3a08ad1043a 0x10bc27a84570e6a) (w 0x65454d8124843b 0xb344d38ad10192 0xabc17c87130e82 0x10bc22b821d0e6a)) (q (w 0xabc31d421d8696 0x49406482d10c1a 0x155429e819503f2 0x87420684110a9a) (w 0x8761a584f51572 0xf141de801d0729 0x122c24684a709c6 0x202423b892f14be)))))))) (q (q (q (q (q (q (q (w 0xaa4563463b9102 0x1d642a8869503e6 0x1714407838d0726 0x1c6a54dc5ab156e) (w 0xe34016839f0d3a 0xe4c0cf86789573 0x2ae42a685550b5e 0x2bc07b8a9b14f2)) (q (w 0xabc17c82cc8cf3 0x19e627c86789537 0x28b423b8a4f0fb5 0x19b43af88bd106e) (w 0x51c06b4a2d8b8a 0xca434584b90d66 0x16bc1c9819f151a 0x2ae42a685551596))) (q (q (w 0x3cc33c8a2d14f2 0x2bc54d863b01ee 0x49409180c901d2 0x274142828308aa) (w 0xaec1a5821d00d6 0x14d4297842f09ea 0x2b242d78a4a813b 0x1cd4389874115a2)) (q (w 0x18a44be421d88ae 0x18ec5668aca945b 0x48c06480e9145a 0x8fc0fc8aa7024a) (w 0x15342aa8a790bf2 0x8741f5840d0822 0x25f4314863a949f 0x48c06480e90cf2)))) (q (q (q (w 0xa141418455024a 0x13d427c8a4f00d6 0x19ac443463b885e 0x13ec33587fc8cf3) (w 0x25f2527c42f043a 0x19e4091862901d2 0x1034208855503f2 0xb7a33cc4f5149e)) (q (w 0x492527c12303ee 0x1a42aa8ac7805a 0x3b407b868f033e 0x29e45258601149e) (w 0xfcc389874115a2 0x87622b821d0e6a 0x1d4634787510a29 0x293c07680f701e6))) (q (q (w 0x155453c8601033e 0xfa420684110a9a 0x10bc33c821d07ce 0x19e6310897c843b) (w 0x1ac091889d01d2 0x14d404e863b043a 0x276528852f09ea 0xfd210ec195136d)) (q (w 0x153c08285af0d86 0x16bc2a7463b955e 0x26de335889c8d87 0x1b6e18c86db0db9) (w 0x1982564c5070ff5 0x18042b54acb8bb2 0x48c52788f103ee 0x129407483b10786))))) (q (q (q (q (w 0x1d5a566c47712fa 0x24bc569c109020e 0xca256ac47712fa 0x2b544424aab9556) (w 0x2b3427a89050c42 0x27456489050c42 0x276528852f09ea 0x16f414386ef07e9)) (q (w 0x193c55382410b56 0x18c449384f90a06 0xd2451e838894a3 0x1f9c564c36d147b) (w 0x2b360b7816714e2 0x2b5e130825f05c1 0xe4c56083150c09 0x9041c8880f115e))) (q (q (w 0x18c44938a51154e 0x3dc017869094a3 0x151c2a481170226 0x1a9c30282dd00fe) (w 0x28ec37386e9062a 0x91454682871582 0x2c0cf81fc805f 0xb8437f811701ee)) (q (w 0x98412f833d1476 0x18cc25b802f0442 0x9142de8329152e 0x98416d407f94d2) (w 0x9042fe8a8b03e6 0x151e32b864f1166 0xbc5468a3b08e9 0x2b0437286350ca6)))) (q (q (q (w 0xbe2de8245050e 0x67c19e86910df9 0x3dc2fe81fd0ca6 0x2a2e17082db022e) (w 0x884130825f1476 0x91403f83ef005e 0x2a4a03fca690a8e 0x1fa403f45478b56)) (q (w 0x5bc0bc8a51159a 0x151c14082bb02ea 0x1b0419980d680ff 0x1afc08280070002) (w 0x2bc37886f70d66 0x453d88888003 0x294403581250246 0x14d421785470576))) (q (q (w 0xcb455384f90a0e 0x193c2de89270482 0x14f430240018c62 0x2a6415486bf8bb2) (w 0x29ee39387690d82 0x2a4e0c3818503f9 0x29ee37b872d14f5 0xe4c2a8821d0c09)) (q (w 0x2a4c55c8a7b0722 0x48c06480af01ee 0x4528806b024a 0x2a9c19682410b7a) (w 0x249c28384f90c9e 0x14d421785470c62 0x16fc12086568003 0x193c2de8456843b)))))) (q (q (q (q (q (w 0x2b0437686350e72 0x10bc10e8547050e 0x1bcc3024a518a6a 0x2bc2a484570e6a) (w 0xaec092812303fa 0x1f40a2833c8de7 0x1cd435386fb0d1e 0x1f6034806508ae)) (q (w 0x3dc348873708ad 0x7f437980ed033e 0x12e4327807d0246 0xca454b8633096e) (w 0x1fa421785470576 0xca633988bc828b 0x13ec56244b99112 0x12e42178547028a))) (q (q (w 0x26c432741458a6a 0x512353c5bd081a 0x874528822104be 0x51603f85350d4e) (w 0xa1c1cf87190dd9 0x6140c5821f0aa2 0x1a9c10e8145000a 0x115a0a2c07f0a6a)) (q (w 0x2abc55c46f393da 0x1524302454b8a96 0x291e52380d693db 0x19e4479862512f9) (w 0x29ee33c889c94a3 0x67c1c884b71555 0x294429e85510c0a 0x193c329854b062a)))) (q (q (q (w 0x3a427a85470c6a 0x1b7c4f6454b815e 0x33c34880f7155e 0x12dc54b864f067a) (w 0x1be428a83f30c66 0x1a5411486dd0e8e 0x151c15d854b0dc2 0x2a3c2a8454b815e)) (q (w 0x2aac36a819f03fa 0x21ca36fca930e4e 0x1b7c3a3c8bd143a 0x13ec07980f11572) (w 0x3a40578a7b0a96 0xa0c09281231526 0x4353814500d6 0x13d403f8535085e))) (q (q (w 0x1fe04e821d0a8e 0x2aa418987dd1581 0x2ab20a2c9271212 0xfbc017454b832a) (w 0x1bb439c845707da 0x8742a382871512 0x28ec25c8a8a805f 0x874110826104be)) (q (w 0x5e40b78175005e 0x5145668a690d4e 0x14bc295816f02f2 0x2742a3821d00fe) (w 0x15aa017c2810576 0x97c50b407f809a 0x14f42a7409d84ca 0x25d44f582d2828b))))) (q (q (q (q (w 0x10ec2b3421d85f2 0x1c6c1cf43ed886a 0x1b7e0348ac68973 0x49409180af0d39) (w 0x226a376c1f9033e 0xd243ec4975936e 0xd2c54d49b78696 0x1fe025807e94a3)) (q (w 0x7e43008ab50a9d 0x29ee0918a4f15ae 0x2b42545c40d073d 0x2ad453c4a8f8822) (w 0xf0c5084a99843e 0x2ab64798a118b26 0x58a563c53d0a99 0x67c56141338266))) (q (q (w 0x1a2c3768aba82c7 0xb4255dc7590ebe 0x226c4068897069e 0x2a2a10ec2af043a) (w 0xd2c4d34ac38e26 0x23e444a8ad985f2 0x3a4064821c95b7 0xa1a10ec123024a)) (q (w 0x10cc0484add8dce 0xa1c10d836702ca 0x1abe38386af0dd2 0x1c24143821b06cd) (w 0x24435586970dca 0x2c40b0815f0866 0x47c03486af0d22 0x115a048ca770246)))) (q (q (q (w 0x21c20b0c3ef07d2 0x1a5e44284338cfa 0x1ad437a84d701ad 0x97405782870dce) (w 0x2b6c10e8123024a 0x65411f81f9033e 0x10642aa421d8576 0x32c26f46af882a)) (q (w 0x1cac37b86910e92 0x86c1b286608d6b 0x1da455382870bb2 0x1c9c2fc87090dde) (w 0x153c2d786f707ea 0x8743578ab1028a 0x87628184b10a4e 0x22e4377c67d1111))) (q (q (w 0x106c0a189988e13 0x2b6c4ac80490142 0x25660578195033e 0x25643578ab10c75) (w 0x48c0928a93015e 0x140c10e806b050a 0x149c29284b10a0e 0x12cc0598474843b)) (q (w 0xf941f784de850b 0xa14302853d0bb2 0x1f9a1f2c73d0242 0x3a417a863b85f2) (w 0x197c1aa831907ca 0x1b9431c873f0cc6 0x2b6c1438ac10dce 0x6540c2823f03f2))))))) (q (q (q (q (q (q (w 0x2aca17acaa90c52 0x18ec17743e5848a 0x1a3a31dc2af0c52 0x2b04373831b0172) (w 0x1c4c1cf431b850e 0x86c1b287050e7f 0x46408b8a790636 0x7140fe806900ca)) (q (w 0x16bc33183550c76 0x155430085f90bfe 0xbd435783e50a9e 0x2aa40ba816f02f2) (w 0x1b6c21886be85eb 0x1cf414286630cbe 0x4943728639015e 0x2b6c1438ac10246))) (q (q (w 0xaec0ca823f03f2 0x2b0c3b1431b9552 0x1b7c32f84310bb2 0x5142a785550bf2) (w 0x2aa455a8a990636 0x3244aa431b8a66 0xc6c03581250c77 0x133434b821d05ea)) (q (w 0x1a3a10ec709005e 0x1b9c17ac0f701da 0x7e40cf82870246 0x293a18dc185047e) (w 0x18042d786df145e 0x2ac453c854f0aaa 0x20235fcaaf0d5e 0x24c050841b0286)))) (q (q (q (w 0x1a3c34586ad0d4a 0x48c09280f701da 0x8fc0fc819f0636 0x141c28186bf030a) (w 0x50e29385250962 0x7cc0fc82d705c1 0xbd411f82870dd2 0x8fc0cf82870dce)) (q (w 0x176439f876285af 0x1d2438b839e8837 0x58c20d83ef09be 0x106e16f81f70242) (w 0x106c08b82d903f9 0x18042fc86630cbe 0xf940a2854f0aaa 0x5e453482d70d5e))) (q (q (w 0x176208bca6702ea 0x1a4432f87650862 0x2abc07685f90dbe 0x29ec0a2854f0aaa) (w 0x299c55a8a990636 0x2a3c55f8a4a85af 0x1bb455d871b0ed6 0x259a18dc40f03e6)) (q (w 0xc6c0fe86bf05b2 0x48c54980f701da 0x14cc16b806b08a6 0x8745338143022e) (w 0x45e01782bb0e12 0x16ac56886e30ebd 0x16c42d6865e8287 0x19ac33e889c843b))))) (q (q (q (q (w 0x1b9c17a82de85af 0xbd656082870552 0x241218dc3bb087d 0xb5c44d83bb8ce6) (w 0x106e31d811e87cb 0x2ae42a8463b899a 0x293c08f86010556 0xf92352c6af155e)) (q (w 0xf0c2b94117822e 0x1bb62ee85930d7f 0x1cfe06484cd12a9 0xf723afc53d00fd) (w 0x19ac41b495988d6 0xa1405b81209333 0x19442a4860508ea 0x1b9456083190626))) (q (q (w 0x149c1438909043a 0x18c455384cf02f2 0x114c55e40b7847e 0x20414380a10a4a) (w 0x1ae439e86a90dd6 0x35c024875f0d66 0x48c09280af148e 0x8fc0fc819f016e)) (q (w 0x18c455384d909aa 0xd5451e8a94816f 0x5bc2938a711212 0x1364266828102ce) (w 0x4141ad8908850b 0x1bd436c869b0a06 0x14f40ec86d10daa 0x58c2a885ab048a)))) (q (q (q (w 0x4940578a470dbe 0x18c455381fd0246 0x16fc2aa4163955e 0x1b943888287073e) (w 0x14cc218865e8633 0x16ac36145258a06 0x16fc12086508d87 0x2b041ac8908945f)) (q (w 0x2a9c0bc8527050a 0xb6456542858c62 0x7f40918163039a 0x1b943b1828700d6) (w 0xa1429286f10dea 0x135415d80b70d86 0x28bc55384d9099e 0x11dc52640b78c62))) (q (q (w 0x2282142c7c702c7 0x1eec2a8847701c6 0xcf2450c1850316 0x1b9c1138a850df6) (w 0xfd217ac28705ea 0x3dc34e87250636 0x98c56b809d1476 0xbd4111826104ca)) (q (w 0x5e42948527159a 0x135432382810576 0xa1445080b7099e 0x7cc11f84cd09b2) (w 0x287443f41f3833e 0x114c3788a9511fa 0x19244f642f58142 0x14a64d886508637)))))) (q (q (q (q (q (w 0x14a2324c2af14e5 0xab419e839f0636 0x20417a82870442 0x1c5c35486eb0dfa) (w 0x1adc07b804908ea 0x35c52386b30d72 0x48c09280e9015e 0x133c26a82bb03e6)) (q (w 0x136414288a1016e 0x67c0fc823f099a 0x2060578a468093 0x1ee206bc03f0729) (w 0x98c09941f382c6 0xc64282822104c2 0x1a7434586c907ea 0x22840f980eb0016))) (q (q (w 0x1b4c374400b8d86 0x14f412281d9050e 0x7f42a8855504be 0x2e00580690dbe) (w 0x114c082808d0141 0x1b4436a86f50d36 0x1b7c2a8853d03b2 0x4940578a470052)) (q (w 0x2c035828303fa 0x2e36188a10576 0x1bc428280910a65 0x1ac03486c30632) (w 0x98c0ae40298246 0x7cc058802904c2 0x48c08f8069148e 0xaec5668aaf0016)))) (q (q (q (w 0x7ca005c8a10502 0x136445086a501e6 0x26445174029899a 0x5bc0f9408d8b7e) (w 0x2dc024800b0052 0x133c26c82851142 0xbc266811709aa 0xa60b187ce8017)) (q (w 0xbe266800b09b2 0x1d4a024c1e905ed 0x24bc24583c501ba 0x24607484770956) (w 0x492050c67d1121 0x2c60328aaf148a 0x239a05bc0651389 0x5bc3f841178142))) (q (q (w 0x2c01781168267 0x41c4978752805f 0x7f208bc4770212 0x141c474415d8056) (w 0x1fc408b852f143a 0x1fc208bc89110f6 0x56c09a41f981e6 0x1b1c39b814702c2)) (q (w 0x1a4417082430482 0x1ac0fb8a471582 0x47c15482ab00d2 0x7e456b8a4f0246) (w 0xaec05b852f0a6a 0x45c453881f11c2 0x7400c8752822f 0x4cc08b41358026))))) (q (q (q (q (w 0x802005c00b005e 0x2b52017c19f00d2 0x12c04041178c52 0x28cc0ff8123024a) (w 0x51e0b187c28103 0x7ec0648195059d 0xbbc07481c5023e 0x56e17c82af0c92)) (q (w 0x24220b0c1630fb5 0x7cc0b0819f8a0e 0x18a40ad835506e6 0x133426c8a95028e) (w 0x122452484aa828f 0x11dc314892f0916 0x19220adc80d10e2 0x56c34b81618c52))) (q (q (w 0x7e6072875683ef 0x7de0fb80e90835 0x4240838a5312a9 0x4920adc87102b6) (w 0x13340ad42438192 0xd2c41a89ea82b7 0x7dc1b88a0104c7 0x1a5c0a384cd02b6)) (q (w 0x15ea0a3c00b028e 0x47a0adc6210bba 0x11dc24580c913aa 0x7de26c84cd02c6) (w 0x32408f80f30fcd 0x1fea141c4770916 0x47c07982858cfa 0x7dc14189550192)))) (q (q (q (w 0x152a0a3c4cd028e 0x7de09282010192 0xa0e23b80e3091d 0x5bc0ba84cd03e5) (w 0x63406b4147828e 0x1ef423b8a7e81af 0xab629784f502c6 0xbd607484f5094d)) (q (w 0xf1418cc11f0a5e 0x32406e875508a7 0x11d623b892f0916 0x29920fbc1f103ed) (w 0x51c23a4529912e 0x3b433c888688eb 0x13d437a868f09f2 0x114c1c5454b81d2))) (q (q (w 0x39406e811f0a96 0x115c39a89550192 0x14bc217806500d6 0x29643b344538a6a) (w 0x18941d883c50eda 0x47c074897d0632 0x255406480e501ba 0x49218cc52f09ea)) (q (w 0x280418c46799522 0x104c51684528633 0x32408f814901d2 0x14d40178a3312aa) (w 0xcb4542852f09ea 0x11dc33c83190696 0x7fc19d8a388293 0x115c27d806b152e))))))))) (q (q (q (q (q (q (q (q (w 0x295434887370e56 0x14d4297842f016e 0x52415643199546 0x52623a81470016) (w 0x7ca049c093013d 0x27e0a4816f02ea 0x1bc20a4c5030cc5 0x1ccc3f384fb1112)) (q (w 0x14bc217806b08ae 0x51c29a86a70a8e 0x2a5c19681f683e7 0x2aaa0fbc5471112) (w 0x7dc28384fb1112 0x28cc0918125015e 0x151c297842f005e 0x2c0f985350d4e))) (q (q (w 0x103437941f3828e 0x141c4ba41f79516 0x7cc0a3852f0fce 0x194c319851483e7) (w 0x28ec0ec42ad924e 0xcf434782210626 0x15442df83930a7a 0xbc51981fb1166)) (q (w 0x1dfc564440d8df6 0x13e417087c3146a 0x1812209c6f50a96 0x2a242a484130722) (w 0x88418a86350626 0x6640fa833d0622 0xbc51982bb081a 0x1bec03580650a8e)))) (q (q (q (w 0x164c1e1815a8443 0x14ec43e8661155a 0x72413581c70c96 0x22cc2a881c504ce) (w 0xfcc28a415b83f6 0x10bc519831906be 0x7262a385350a5e 0xda44398a3f0de9)) (q (w 0x28cc55186d90392 0x10bc156833b0a8e 0x296a0e4c52f0a6a 0x1bc443988ab08ee) (w 0x72413885d7147e 0x1b640ad81f51436 0x28041108aa30676 0x23c1db82ad065a))) (q (q (w 0x1b3c38e87310e7a 0x1cd439987030d56 0x19403581f708ae 0x14bc217802f1466) (w 0x23e29a86a70a8e 0x25f41a4860d05a1 0x3a415d80810f8e 0x65409280c90246)) (q (w 0x1fa454b40818402 0x71c439415b8a8e 0x24a0e4c68f0db2 0x1cd40828457038e) (w 0x28040e486ad0d7a 0x2a8c0ad832d0282 0x12c05781990102 0x48c092820103fe))))) (q (q (q (q (w 0x13d40178a33011e 0x1a9c2a3852f085e 0xca437a40818a6a 0x23e03584570e6a) (w 0x3ac07987471555 0x13ec047812301d2 0x151c35380810a0e 0x14bc217802f1466)) (q (w 0x13e41f240818a6a 0x10bc22b87350dea 0x3b44568750811f 0x7d416f82db022a) (w 0x10442a685550c02 0x194519808f07d2 0xbc217806b03ee 0x16ac2d7854c811f))) (q (q (w 0x24c04787e48127 0xbc217806b03ee 0x1d042e241419402 0x154422b81990e6a) (w 0x56e1c983e70a9a 0xd2c08b808f1109 0x7dc049815b0282 0x10bc27a802f00d6)) (q (w 0xb44306897c811f 0x494064812301d2 0x23c20a0c201032a 0x22144be81cd0c4a) (w 0x3a40a0834b022e 0x13d4047812303fe 0x45e07982de811f 0x204047850707c9)))) (q (q (q (w 0x2c0f985350a5e 0x108c2794081828e 0x5bc3f3408f891a 0x1ff20adc0810283) (w 0x56c040816f0ce6 0x6404a80a88393 0xb4415987eb00de 0xa342358083052a)) (q (w 0x7c43fb87df0eee 0x1ee407184e509de 0x5e40b7817502ce 0xcb449389b68107) (w 0x56c0e481750106 0x2c0a3809f0102 0x206048841a8017 0xe5a041c1c505ed))) (q (q (w 0x2c4484091803a 0x14bc28387f0812b 0x170a014c02909b2 0x104404fc7270eba) (w 0x249c32784f90496 0xa426685350a5e 0x229c47086310a4a 0x1762014c67311d2)) (q (w 0x19f447341478ed6 0x2c04a81330052 0xa622883e08017 0x161446f86250101) (w 0x1292040c00b0b0e 0x2042668477133a 0x161446f83c30c4a 0x161c099800b0b0e)))))) (q (q (q (q (q (w 0x7a42ba400b8016 0x2c44640818bc2 0x4c00c8760812b 0x122a099c8c9003a) (w 0x24543f6415b8c2a 0xd240718a9b10ee 0x19cc46784d90f96 0x1ac551807c8393)) (q (w 0x49408f87cb016a 0x2c406480e30d22 0x205c15d82af1536 0xcf203ec32d113e) (w 0x28dc348835914aa 0x21da058c02f016e 0xbc38080b100fa 0x16fc395872707ea))) (q (q (w 0x193c27c80010d4e 0x7242978535124e 0x205c15d86310a4a 0x19cc46788c7113e) (w 0x2c4618587012a 0x433e88cc8003 0x1fb2000c00b012a 0x6005800102de)) (q (w 0x12a2005c5bd0c9d 0x287a03ec62913d2 0x24bc15980dd136a 0xf1408484aa812b) (w 0xef452e40b18c52 0x279c245848d098e 0x22dc08380dd018e 0x24bc157807d0162)))) (q (q (q (w 0xe841ed40b588ee 0x1474028881508c6 0x188448984a50956 0x220a05bc3c508ee) (w 0x444c40b5816a 0x7ce29e85508393 0x7de1a480e31535 0x1232110c6731205)) (q (w 0x4110428d8742 0x11dc56742958392 0xc460e6868c855b 0xf8218ac0f30245) (w 0x240218cc5930786 0x1fe448a83298cfa 0x232c0e48295016a 0x141c48240018002))) (q (q (w 0x141c29740b58ff6 0xa5600c80d68393 0xcf628184f90e4d 0xd2e28184f90e55) (w 0xda62ef83bf0af5 0xf9e47f801d14d9 0x14d21f4c4cd0a5d 0xa3c11d43f388aa)) (q (w 0x634165428f852e 0x39400f42978322 0xf14048440d81c6 0x245444d4091877a) (w 0x104e33b89d710e2 0x104a20dc0dd072d 0x104e00087e705fa 0xf82211c477125d))))) (q (q (q (q (w 0x374206445380de 0x15cc13c81ec881b 0x11ac1f042798af2 0x16dc2a1447580de) (w 0xf8401a83d88a2b 0x152606e848c8a87 0x104c2a5c5a30c59 0xb32209c0010c36)) (q (w 0x7340fd45d79152 0xf442a483968c97 0xf462118477078a 0x197a33cc05107b5) (w 0x1a0c20946978c62 0x4341888d0002 0xfb61f685328003 0xb7a209c04f076d))) (q (q (w 0x1a6445f869b83a6 0x159a352c6e10dba 0xfb4354c431085a 0x1aae0ed82ee87db) (w 0x692356c51d0949 0x188437646b98492 0x2ec00983968d7b 0x122424684e709c2)) (q (w 0xe9c0df46c980ba 0x26602b80988d9f 0x189c50a444d889a 0x1b9e0298a088dbf) (w 0x28a2374c033139d 0xea436746eb8a0e 0xb3c4da81be8d9f 0x1bce23c848e8ddb)))) (q (q (q (w 0x1bee2e581b70ab1 0x1bf62b982b90ae9 0x124238bc4770955 0x16c0f747318d9e) (w 0x10e621c843e83df 0xf6221fc0570219 0x141c3f047418786 0xe9c244474790aa)) (q (w 0x1cc639882ce8ea3 0x1dfe4d3836f12c1 0x1f7e26784f70a5d 0x1222450c5410c2d) (w 0x5d429a48a98752 0x25d6068811e915b 0x14042b7499182ea 0x3841d484908adf))) (q (q (w 0xe441c7892a933b 0xefc2b9492b8fd2 0x27162c385509363 0x27561c8838f1329) (w 0x181218bc317153d 0xe4c1c889d78546 0x1afe31286be93d7 0x7ca4f6c5010a5d)) (q (w 0x18942554a01833a 0xe340ce89c49413 0xe9c24649c58726 0x287e4e288a6942b) (w 0x24f2514c2550375 0xe3c52b493d8c4a 0x1b3c2464a2f8726 0x28de1e183de946b))))))) (q (q (q (q (q (q (w 0xb0251cc16f0a5d 0x22a251ec0d10672 0x265a522c47709d2 0x12aa4cbc393071a) (w 0xa8c5414a49877a 0x293627889549497 0x257a047c08f0915 0x159a527c3c30b2e)) (q (w 0xd845254a538b9e 0x129402e84a894ab 0xf2e1e584a694af 0x296630d847714ad) (w 0x129c221847d0031 0x186c1f0895f0956 0x1fa24afc05300b6 0x257c2bc4a5b922a))) (q (q (w 0x297602d84aa92bf 0x155a233c4670031 0x11dc52f4a65874e 0x29a622d83e294bf) (w 0x132626484c30915 0x2852536c4510a55 0x1a1c4444a718192 0x29de23b875094e7)) (q (w 0x24f253dc47b0915 0x11ec50a4a7f88ee 0x2a261df83d8950b 0x9e22ccc5990c59) (w 0x165c1e1861b12be 0x21e04380aa92bf 0x1c243398a5b1179 0x29cc45188731112)))) (q (q (q (w 0x2226278848890e7 0x116c2ce83a707b1 0x13d45364a5b877a 0x244a536c2ad0632) (w 0xf1c2b94a7388ee 0x2a3e1aa82f69517 0x155a548c47d0951 0x28a42ab4a958c22)) (q (w 0xf8a514c6110ab6 0x9ac2ed4a9788d2 0x2aa60e2856a9533 0xbc2555c61d0a95) (w 0xfec2904aad8c2a 0xe3c280849887f7 0x94c0dd4aaf8722 0x120409b80c69563))) (q (q (w 0x2ace17d82cc826f 0x264e17d81b11325 0xb7a55ac07507b5 0xa2c1094abb923e) (w 0x189c1774abd83be 0x111c02a83ce957f 0x15ca561c3d907c6 0x12c41fa4ac98c3e)) (q (w 0x189c4cd44b18832 0x177430f857a9337 0xd641af86c09597 0x2b3e01f81ba959b) (w 0x159c2b5826b03a9 0x210e2a0884295a3 0x4c00c801d0edd 0x37434f4ad58f62))))) (q (q (q (q (w 0x11642334adb88f6 0x2b7e48f82dc88cf 0x5a44ba4ae181f6 0x188423e86ac92eb) (w 0x2b8e19b86528d5b 0x25122c7c58f1085 0x92432b484389ce 0xb7a4a2c337057e)) (q (w 0xbf45554ae581f6 0x2ba606e870e95cf 0x1aaa575c0e50e1d 0x133449346ab86e2) (w 0x11c41db4aed891e 0x15a42b585d10de2 0x1c442c9871d1046 0x29e42a885bd073e))) (q (q (w 0x61c2ce8605103e 0x61400380050312 0x15fc413880f0316 0x3944454aef8c62) (w 0x2536084894c9117 0xecc388873d0bb5 0x16f450d8a17073e 0x207c53c88230aa2)) (q (w 0x140c3859d0b26 0x15fc10f818b030a 0xf461e889e68e7b 0x11dc1e880b10e1d) (w 0x2bbc0c1873d102e 0x205c577873c87a3 0x20ca1e8c3d10846 0xf461e8880b0cfa)))) (q (q (q (w 0x20ca39ec67f1065 0x222c3874af18cf6 0xbcc0f080dd15e7 0x84257ac2fb055e) (w 0x202a57bc1af0062 0x84410982c90efe 0xb9c57b870f00a2 0x2ec17d83d11052)) (q (w 0xbbc02d8af28593 0xabc57a80bb0592 0xa7440542c985f6 0x2bdc38780510426) (w 0xbec1e880bb05d6 0x5e429942e78592 0x11a43bc881b09fe 0xa742fb845108d6))) (q (q (w 0x29e42b485bb0b9e 0x207c2c0818b030e 0x2b9c41781b10eff 0x188c41b879707a2) (w 0x189c4118629102e 0xdc44b242c98592 0x60c16482cb1266 0xb9c17d82af1052)) (q (w 0x6bc10642c99016 0xbbc08382730e1e 0x25341e881db04ea 0xb9e157862905f6) (w 0x2bce17d82af1115 0x20a40c189330599 0x202c16482fb055e 0x208c3bf883695eb)))))) (q (q (q (q (q (w 0xb9c55f8a07102e 0x202c57a837103b6 0xbec3cb82c91326 0xf44573882f055e) (w 0x1334367848e8593 0x202c5288833124e 0x27da173c32d0592 0x11bc302477f83d2)) (q (w 0x19cc41b863105ce 0xb3c4058a511066 0xabc1158189059a 0xdc440542e78316) (w 0x7a4528c2ef13ef 0x2baa57ac2af0c4e 0x9d417380bb03ce 0x9fa13ac2af14a2))) (q (q (w 0x15a414085cf087e 0x61c17480bb1466 0x208c2c282e70316 0x18a416487ff15ea) (w 0x9d6573882f04ea 0x9d613a89f705d9 0x9d40f380e515d1 0xf0c509427585ce)) (q (w 0x10fe2c3881f05cf 0x202a4fbc4771429 0x20ca13ac27505f2 0x18f400e49399272) (w 0x155c06b83a308fe 0x129231ec5c70ab2 0x181432f846f09ea 0x177c31e88330c62)))) (q (q (q (w 0x7ac2b988370b9e 0x62421f83c30d7a 0x1504313818b1052 0x16144118587103e) (w 0x155c26689ae887f 0x11bc1d387510c7b 0x177441b86310c0a 0x1af62a0818b0312)) (q (w 0x1c3c11d86450039 0x155c0dc81b70b92 0x20a40c183a7130e 0xefc2ba81eb04ea) (w 0x161c40f85410ae6 0x1614411862707a2 0xb243ff8ae7105e 0x206c28087dc8307))) (q (q (w 0x126431888370ce2 0x60c30b846f0c0a 0x62435e85730762 0x208c2a086270316) (w 0x207c21f88170b0a 0xf4416487ff0b0e 0x24e41578ae7105e 0x161c40f854107a2)) (q (w 0xb243ff85851046 0x126a0c1cae7105e 0x154440f42759282 0x6141f1839d074e) (w 0x1841e8846b0316 0x7f43cb806b0ef2 0x1ffc0c18185030e 0x1ac09241838592))))) (q (q (q (q (w 0x6400e870e8593 0x182c50a43d18026 0x6240c38ae4887f 0x1de61b0891c8d7b) (w 0x1f7248ec0f30a0e 0x201c0c48187022e 0x1cb20c1c7970306 0x6a410647dd8dee)) (q (w 0x18c427f865e9273 0x25623d80949283 0xe7a4d7c1730249 0x142a8854f0b7a) (w 0x20da002c18b030a 0x202c5778a138ce6 0x1450a881e94a3 0x62c302846f0e26))) (q (q (w 0x6140c482c30192 0x14ba389c1831006 0x11bc50a4ae782f2 0x13bc27283d095d3) (w 0x10ac24883d19052 0x141ce87110de2 0x207c53c85510b7a 0x11c4413880f15d2)) (q (w 0x1eec064818b0c0a 0x6140c482c301a2 0x203e3cb81831006 0x208c3ff81e306d1) (w 0x20da1b4c5810b0e 0x17dc33985cf1282 0x208c2c287ff053a 0x207c1d385570a82)))) (q (q (q (w 0x116c32785bb06d2 0x133427583d11036 0x1814237880f0916 0x1eec064880b0316) (w 0x6140c482c301a2 0x20bc52881831006 0x123a1b4c7971556 0xe9c31e43d1874e)) (q (w 0x203c2c0881f0916 0x1824313882314a2 0x20bc16180c906d2 0x181423781851556) (w 0x6240c581831006 0xf442a0863c86d3 0x161c411881f074e 0x2b7231ec57f0b0a))) (q (q (w 0x28cc10f82190e26 0x32431e81fd00d6 0x11bc180882f0586 0x62c0c188030c0a) (w 0x1ffc0c281870312 0x1e5c405836905fe 0xc0457288068603 0xc060c481870f2e)) (q (w 0x284a1b4c16f13d9 0xc06180880b0c62 0xb0a31ec2b505dd 0x60c40181850312) (w 0x203e06489b28e27 0x62423886370c09 0x103c26f418b8316 0x206c1808af0904f)))))))) (q (q (q (q (q (q (q (w 0x1cf6180873c9053 0x126c3818365121d 0xcfc0b781130df2 0x34435e82bf0a5e) (w 0x1cf440d84ff0e26 0x8640c281891016 0x200c1808225043e 0x25c239ec7970306)) (q (w 0x14cc0b7811306ca 0x1c043818743104e 0x87c10c833f0df2 0x34427f8301044a) (w 0x265210cc1831006 0x87e292842d0bf6 0x62c35e8219057d 0x200c0c281890e26))) (q (q (w 0x62e39e87970306 0x20a210cc6270efd 0xc0441989990316 0x896341880a8317) (w 0xedc180c71d0e21 0x285c50d8005086e 0x62c00381870b02 0x1c3a002c225105e)) (q (w 0x78c083897900ee 0x207c002882314fe 0x11dc17f8a150162 0x1c4c064818b102e) (w 0x3443dd895b1066 0x1e5c23b87130192 0x62c40b81831006 0x201c0c2894a800f)))) (q (q (q (w 0x1af60c18803000e 0x29fc40f80051045 0x62c40b8477142a 0xb7c074867d1066) (w 0x1c4038189030e 0x1e40586bd0192 0x208a0c3c6871015 0x20cc002864d14da)) (q (w 0x28544ad881f14f2 0x1e5c06887bb08ee 0xafc16180610192 0x205c0c281891526) (w 0x200c00387ff0316 0x160c3881b0306 0x207c389847714e1 0x1c3ff80050b0e))) (q (q (w 0x62c40b8225105e 0x1e1c9853e800b 0x285a0c1c5811435 0x16043af41858b02) (w 0x62630c86fc830f 0x2af20c5c6291299 0x16ac25842258b2a 0x12c62c081448727)) (q (w 0x2a04ac01b0129 0x160c4f8400b881e 0x1af62c181f28a7f 0x1cc2046c23f0119) (w 0x18242bd46f9936a 0x103c35345778aee 0x16142c388de8af7 0x214403888b68d4f))))) (q (q (q (q (w 0x1c0605d89e48dfb 0x2b62381c19d1295 0x33c531470f8352 0x7414a4713800a) (w 0x1c762c08a00852b 0xc4c057807f12d9 0x7ec16182bf04c2 0x734151898f05be)) (q (w 0x90415f4731800a 0x734151873103f6 0x1cc401182c28e63 0x1cc616a88730546) (w 0x1cf60138417073d 0x7342c1873103f9 0xe7a398c19d0a7a 0x1dfe39587438e2a))) (q (q (w 0x7f23cbc1a30585 0xb7a3ddc1cf00ca 0x1ce43ae47ff839a 0x200e0e68aba8e73) (w 0x4d2403c0fb0241 0x2bc55c413591c6 0x202e00281250246 0x215240bc0ef0935)) (q (w 0x1a1c46e481b8b0e 0x106e072841a903f 0xaac16f48238916 0x3ec55d482981fa) (w 0x141c28088ce905f 0x1fb427f87fc9067 0xd844b848339066 0x1ee241bc0ff0a22)))) (q (q (q (w 0x1dd24a6c77702ee 0x5ae4a6816b02e2 0x2aca25bc4b70e59 0x154253494d855e) (w 0xf0c4f1496d80a2 0x3fc17049998c4a 0xea455a49b386c2 0x18dc284865e93c7)) (q (w 0x3d4288827493cb 0x3d4285849a93db 0x246e48d86608a17 0x1b02392c7250771) (w 0x27c600285090a1e 0x14ba509c611091d 0x4a2207c533081e 0x144f94129800a))) (q (q (w 0x22ee00288ba93e7 0x1a3a345c0050d15 0x1434e468f800a 0x1a4600286908d3b) (w 0x1b8234cc0050d31 0x1437146e1800a 0x1b7600286dc8dc7 0x1b6234ac0050d29)) (q (w 0x1411446d9800a 0x1b0600286c08453 0x2b0236dc0050db5 0x1455c4a1b800a) (w 0x1ad600286b49467 0x50a523c005148d 0x145464143800a 0x22fe00288be94a3)))))) (q (q (q (q (q (w 0x2b32352c0050d49 0x1b540eb4005800a 0x160443e46d58d32 0x1bdc3a44a6390f6) (w 0x1482413c8270e93 0x16744c34521897a 0x29c634c86e094db 0x17da53cc6910ec9)) (q (w 0x1a82546c255049a 0x752549c06d0d16 0x1dc20eac6dd0da6 0x235c00e80130032) (w 0x2ace34e83f49557 0x2ad616f86010ad1 0x11fc31481070951 0x2af60ce82c29573))) (q (q (w 0x1ee2560c5bd0d81 0x26aa566c16d02e6 0x1d1426e49ab831e 0x1a3c08144dd8de2) (w 0x1d1617d89a68207 0x269e27e84f70e55 0x2b7615180fb05b9 0x2b9628880f50935)) (q (w 0x2ba62c3829d109d 0x16dc2d9858d14c9 0x2bbe27f890895d7 0x2a2a578c29f0f15) (w 0xee2545c5b70b6a 0x175a57ac72b0e42 0x27cc3304af78c1a 0x26e60e689b895f3)))) (q (q (q (w 0x299257dc06b15e1 0x7fa532c5b70b66 0x5b40914afd839a 0x29962ce8a6495ff) (w 0x7140e682ef1101 0x299653288e29603 0x28ca581c1cd105d 0x2bec4274b05819a)) (q (w 0x18a41578b00960f 0x2c0457e88809603 0x8040ff819d10d2 0x2c1c3d84b018b06) (w 0x213c1bf82811602 0xff420184070266 0xbe4434413394ca 0x2bf41008881033a))) (q (q (w 0x213c2c18281160e 0x4ce3d8813314ca 0x7fa57ecafb15a9 0x2c060e6858300d6) (w 0xabc32481ef05dd 0x2c1e57b81be83df 0x1fda584c65d05c1 0x19cc47f81cd1366)) (q (w 0x26ce42788810266 0x98c49384cd1151 0x182c11b8af7065a 0x6fc1c282ca95ef) (w 0x26cc15781ef15ee 0x157c1bf82370462 0x19cc47f8a650a8a 0xb0c2398a329367))))) (q (q (q (q (w 0x1fdc288891f0936 0x7140e782ed01d2 0x1c74258841703f6 0x23fc2c1837f0502) (w 0x29940ce81330ce6 0x4ce4d98869109e 0x4ce099868311ed 0x674099864b1101)) (q (w 0x160c14089b310d2 0x802099c84f14ca 0xff4140819d15fa 0x213c2c184070806) (w 0x2c04578464b94ca 0x21a417c8ad51102 0x213c53281330c96 0x101c20183fd0502))) (q (q (w 0x26a455f4133853a 0x7fc10081c5033a 0x62434288d683ff 0x23b42db85b50b2e) (w 0xec42bb464b8266 0x1c9634e87248d0b 0x23b24d4c6310c9d 0x270a4d9c1330b26)) (q (w 0x235a4e1c2f70762 0x3ec24f84ff0d0e 0x187c1d8888111fe 0x23242ba85770c4e) (w 0x16d42db89b30d7e 0x101c56a813311da 0x21a22dbc3fd0806 0x2ba416581fb033a)))) (q (q (q (w 0x8c41408135037e 0x100c203864b11ee 0x7141c3838507fa 0x189c0f6800d0c1a) (w 0x16dc11b813311da 0x4cc4768aeb109e 0x2ba457d81fe870b 0x2a2c0f68aeb026a)) (q (w 0xa0442785b7070a 0x26cc1bf8387046e 0x192c47b813311da 0xff4201840715aa) (w 0xb7c30189c08267 0x4ce14e8132826b 0x18120ffc1891555 0x1c302428188e6))) (q (q (w 0x3f607e849a800f 0xf601e80bd072d 0xb6a05ec4ff093d 0x290c4e042db937a) (w 0x4cc44b437f81f6 0xe1615782ee8267 0x153a0d2c02b0349 0x58a1c3c2470496)) (q (w 0x4044fa416389d6 0x183416543fd876a 0x101e02f8a5c8807 0x19422dbc6e30ed5) (w 0x1a0c44b464b8c62 0x232626789f28d7f 0x1f524d9c19d057d 0x33435247d589b2))))))) (q (q (q (q (q (q (w 0x14aa521c0d313eb 0x16a41a5872b099e 0x141c3fb4a5d9162 0x11ac3c581790a66) (w 0x16d409985f708a2 0x235c33988ff0b66 0x1cba099c8970d0e 0x1ae42a645b38d3a)) (q (w 0x1f54493454d8aa2 0x2aca2dac32d0692 0xa9415f46b9819a 0x140c2e8865e8f17) (w 0xb0c069839e8fab 0x29965538a1a8fef 0x1a4490802f02f2 0x1fdc15282a70d22))) (q (q (w 0x23fc45885a90e2a 0x1fde0ce88970ce6 0x1cac22b84cf15cd 0x1fdc39b8a5d0696) (w 0x12c43dd85bd0b7e 0x22c42d4819d0e3a 0x1afc47b86310faa 0x16a644b867311fe)) (q (w 0xbe40f78b070805 0x2c0c484888106aa 0x21a42da800109fe 0x238c42788ed0b52) (w 0x15fc2ce85a70b26 0x19f446b88fb0266 0x225c33988ff0d0e 0x4ce3d882370462)))) (q (q (q (w 0x73e0e783b50305 0x1a420f7c26b0dc5 0x1a720e5c6dd0396 0x1942118c0ef01f2) (w 0x26fa11bc6350662 0x11409a440389b2 0x1b4209ac0fb008e 0x27622d4c1d70db2)) (q (w 0x71417045b581c2 0x1ec601c81528d7f 0xfca3fbc5f90ad1 0x13dc1fa43f389aa) (w 0xff60e983fc909f 0x21a6133826f0ad1 0xf6a041c2a10105 0x3d408f488188a2))) (q (q (w 0x1a741da849c912f 0x12d430248b18462 0x235e21b8696896b 0x1942471c50f0932) (w 0x13c0fe48ed8b7e 0x23ee382836a91ef 0xcfe19f82290dfd 0x164c37fc46907b1)) (q (w 0x27662c983d891ff 0x29764828a1d1109 0x8ea545c1eb0af1 0xbcc1b78371031e) (w 0x57256ac13305e2 0x18120aec2d90046 0x2b2a16cc5b10b5e 0x24c4704acb8b26))))) (q (q (q (q (w 0x16ac4d488f88127 0x29d631c8a7495cf 0x69a574c63707e9 0x69e0ce82a3032e) (w 0x2bae31c83130cc5 0x16242ee85411591 0x1e2e198878a9593 0x193a18ec31d0c09)) (q (w 0x2b2c3d64af18bfa 0x23de02388f69597 0x1274025804303f9 0x19f4447404391ee) (w 0x1fea47bc67b0097 0xdc5584af78a02 0x2bee33f88dc9563 0x16262a085890aad))) (q (q (w 0x24ca11dc1330475 0x4cc1a649338266 0x25860998960869b 0xd3a1bbc13306ed) (w 0x4cc42e434f8266 0x4e099801290bb 0x7200cc1330031 0x4cc147401d8266)) (q (w 0x1b2609986c8851f 0x257a048c1330121 0x4cc233495f8266 0xa56099829488cf) (w 0x40a099c1331355 0x1e7a057c7a3015e 0x18d454f410385f2 0x26ae00987a48c6b)))) (q (q (q (w 0x1d5a543c695150d 0x119c0098a9f803a 0xf9a233c46108b2 0xf62230c46108b2) (w 0x76c4994afd8b36 0x7400c89aa9603 0x2c0e2e585589357 0x2b42583c29d0711)) (q (w 0x17f415f4b0b80fe 0x4c00c8a9e961b 0x2c365868652953f 0x2c3e0c8818d059d) (w 0x8ea588c0630245 0x25d2145c28b0526 0x5a408f429381ea 0x1d1258ac0f51627))) (q (q (w 0x18444047458362 0x2342440c1250a66 0x12ea58bc8611326 0xdbc11d4b198c66) (w 0x2c760f18abe9637 0x2b660c68ad91069 0x2c6a58fc07112f1 0x2c5c43c4b1b86e2)) (q (w 0x2c8612482be962f 0x2c8e343867b1135 0xabc4da8ad506f5 0x9bc1258a86964b) (w 0x2ca63558932964f 0x2cae17783551449 0x2ca2596cb1b12c9 0x17842ba4b29855e)))))) (q (q (q (q (q (w 0x2cc607d811e965f 0x1662599c17b0711 0x6a411d45998c32 0x2cd616682d30562) (w 0x198259bc3b3093d 0x11436a4b3984d6 0x2b6656c880c9677 0x2cf62e483a30ab9)) (q (w 0xf7c1f18441079d 0x2cfe2e785768883 0x156a59bc50f166d 0x1142b54b418c12) (w 0x255e19689569687 0x294616f826714a1 0x63c1064b4595ba 0xecc5594b47831a))) (q (q (w 0x74c5384ab3876a 0x2cfe1d88b3e9693 0x8ea5a5c0670461 0x91c19f4b2f965e) (w 0x69a5a7c313169b 0x6742a741a78336 0x5e44d14b518a7a 0xb260bc82c896a7)) (q (w 0x156a5aac5df0aed 0x15e21d5c3ab0372 0x206c4744b5780b6 0x2d662f285749037) (w 0x2d6e43185871075 0x2afa5aec1951295 0xabc0f1870f1636 0x1ac4d7470f860a)))) (q (q (q (w 0x2d561df8b5496bf 0x187c11d813316b1 0x17742ef83e68267 0x26c62ef89b096b3) (w 0x2cfa0a2c5830289 0x1940914b3f838a 0x2d8e2f2821896c3 0x109a5b2c197057d)) (q (w 0x167459e40398072 0x2cf62c98b54884f 0x28025aac4151465 0x189c0404a018b06) (w 0x26c62c989b08103 0x142a0a1c2450285 0xe3c392450b88e2 0x2ca61828b288e4b))) (q (q (w 0x2bd259ac2971669 0xe3c5594af5871e 0x2d462c18b509567 0x38c278815b0599) (w 0x66c161415b86a2 0xd462c387f08337 0x1a9c42485811095 0x21542c288f289e3)) (q (w 0x23a42c088f28d4f 0x218c2c0886496cf 0x1ac635888d296d3 0x173c17b83550cc9) (w 0x3a42bc85770c26 0x189c4ca849b0762 0x16043d64b6b89fe 0x16044124b6d8f56))))) (q (q (q (q (w 0x177450648219042 0x28360c781931072 0x6400e80130735 0x2dc615382c296df) (w 0x7625b9c0ef023d 0xe8429441d9808a 0x36c23d895a96eb 0x2de601d849096ef)) (q (w 0x1f9a4e7c3af139e 0x87c2994897912e 0x225e33e889696f7 0x5025bec4370e49) (w 0x225e44b8b7f8cfa 0x1e825c0c67d107d 0x225e44b8b838cfa 0x2e1633d866b11b9))) (q (q (w 0x261a44bc89711ed 0x1c924c3c5410b1a 0x13b440a4b87808e 0x9cc11d4b8989c6) (w 0x2e2e27f83e884e7 0x173c2bb89191385 0x17ec487865f06aa 0x246631384ff16d6)) (q (w 0x142423886370975 0xcbc19a86e08c6f 0x270e0138550866b 0xb02098c6c50261) (w 0x184c55f4b6b854a 0xec42e783550afa 0x126c24f8275121e 0x1a141bf457d8c4e)))) (q (q (q (w 0x1afc07d891b0b9e 0x11cc36a437f81f6 0x11cc16c86d88d0b 0xc4c0eb86d50da2) (w 0x99c0128135048e 0x2b7416f880712ba 0xb5443982a31296 0x2cfc13a46bf81f6)) (q (w 0x2cfe4cf8abb1237 0x22da5c6c0db0f49 0xd7c3424b8f81b6 0x21cc5708abb0936) (w 0x2cfa342c0fb05aa 0x127a59fc4ff01f6 0x40416f8b91809e 0x6400e83949727))) (q (q (w 0xeb61d783ad0812 0x2e1a1d7c1e31231 0x45424f8275086e 0x2e5627f80cd01a6) (w 0x157c5ca89a10fcd 0x2e5633e889711ee 0x2b125b0c0f916c1 0x126c13a843708e2)) (q (w 0x2e5e27f849f16a6 0x2e5633e8b9510b1 0x1a125ccc59306fd 0x1a1607d8abb1722) (w 0x1b525c2cb951709 0x13f45c34b91826a 0x5c3c49b093a 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(2,2576128490155799620174094440783916),(3,14647264289761727758386),(5,563017030409265229),(7,14362534021),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(20,127556637491281),(23,3837377657284981891077),(28,108313439338637),(30,7342691439533838475398),(33,3837314625581896466439),(36,74357461157846294518423702),(37,16980377696),(57,70124486732194071404748933),(62,74961592138865116760277112),(63,468430992672219143),(64,1044962122311065775),(65,9076653868809680478247),(67,62871706577752443885592712),(70,563007134804353069),(71,9298167939327006572692),(72,8043748802220791185540),(73,125351507066948),(74,101167217836179),(76,113261375840399),(78,468430992873758767),(79,269902968788186869195566759980),(80,16980410468),(87,16321605477540953281576964),(88,118211594346631),(90,1144052852139499615),(91,1148554258850832504),(94,572010484829044758),(107,108312969494662),(108,846777897163399315),(111,6936804533563372576901),(126,423386199232012307),(129,869296445055221784),(135,14362787991),(136,139103322128532),(139,247725469846462489),(148,2150128559605231334346751075393563),(149,1121523316177813670),(152,14499546197790021615643),(153,631419546256495266526410383522),(154,391843405828792327),(155,8080475631340185878675),(160,105559626096665),(161,4575283464424686755886),(162,486445391383175204),(163,1837529677708247086),(164,572024229395554366),(173,139100570427549),(174,31434395847454166983286789),(176,7932969250889076744342),(177,123709488013469),(181,85771571437601),(193,544992186539229222),(194,544996034964398118),(195,544992186538844167),(196,9187550532977523703905),(197,7932928714643804070023),(205,238718270792957957),(207,572025878662856735),(210,10773132750418941878293),(211,21103644531929143198848045331077283846),(221,810742502202318980),(222,1026919682631073957),(223,1026915284316102788),(224,1026919682362613892),(225,1026919682631049348),(228,572010485164277791),(229,17613609726801645310645872814238875652),(231,4464575992130506661895),(234,262460819745340580137078677510),(235,10847144907794660253702),(236,10847144912193109417993),(246,819750800968704134),(247,15089936610131060293671),(249,468430992873914404),(251,106115154485405),(252,9297974246605583335548),(255,5050909320894186727920939218616524),(268,8781695141208258961583),(270,8523702366),(271,4685909891720273322016),(272,136352394887288),(274,1040432680737775752),(276,1806001728584532012),(280,15089828501747556081668),(282,9298023808193663434908),(283,68726724976693),(285,102266259734690),(289,81915763957768),(305,869298644079460476),(308,30239925592079),(310,14765629588),(313,860289795288826018),(314,572017632124526614),(316,609136625549358428175966994566),(320,549493036447842323),(321,990910128676315293),(322,12953026590),(325,102266461036706),(326,14094540948),(327,106115355779234),(329,391842306719981593),(330,981897982156251301),(331,103366442524835),(342,15503966423),(348,1121523314164293729),(356,436871705521192977),(363,2072702),(364,7181320242),(365,572008833883758630),(369,13540387581146570522690),(371,127008962699430),(374,855785096552431766),(378,118210788319255),(384,2679109),(392,4685936895723166752793),(394,247715573772001288),(395,441397847553171511),(396,127008023117960),(397,37782953708079925550268453),(398,441397847687389234),(403,1108009767241474203),(404,136352394870904),(405,9224227824150620070042),(410,14905446626656480772125),(414,122408425186410819356295234),(415,37480611392548597035008028),(421,119688342092277903713206338),(422,869298643609600157),(423,1139514621721690274),(424,1026887242540720158),(436,436899747228540953),(438,869299739899117598),(443,1148522920622260386),(444,8449437547608159715461),(445,628947895979257966596365402260),(447,70126220505415531538866201),(450,9076653869361651949734),(451,468429893160902701),(453,80273342496835),(457,15053034108739421585474),(458,887298196832829572),(459,896305396087570564),(460,950348591616016516),(461,124804368744580),(463,178125984538628),(469,1044961022799421573),(470,125908712800453),(471,70126220757662195010773079),(475,1468220762757849094),(476,1468229558850871302),(477,138551418142844),(485,999917328668999815),(487,1035945575865442438),(488,125908847050900),(498,1032316),(499,1144034165945630846),(500,121502545199136),(502,3837386691975785865248),(505,563003284902903825),(506,15053020595190753755202),(508,923326993851793540),(509,1144037465621381325),(510,468430991934283783),(511,932334193106534532),(513,563003286043729945),(514,986377388634980484),(515,1108003719927357575),(516,119860593524899),(518,99515802632220),(519,53332622811168),(521,1468220762757849127),(525,896315842521899142),(529,14429888645),(531,15369609380),(537,16980033590),(540,38387453479846891496267846),(542,968383332164452484),(543,16577765524),(544,8560325195776425787526),(550,122607224676495),(553,1044949476047986823),(558,7637744768020833730696),(560,1144038015041675390),(563,1135030815786934396),(566,8301827554674377588872),(570,127556637565063),(595,122060220711062),(598,123709488226454),(600,544994935452770340),(602,441403896880578610),(603,1801492083522560018),(604,224305472905220),(612,14698111124),(622,262472305979671133941301526556),(632,1035953269896061033),(645,50033617788953),(650,15436906723),(656,1144037465621504206),(658,572024229395554336),(660,119860593524928),(671,495452590638030889),(673,127557309087877),(675,8389484636),(676,115461875736723),(677,16712122552),(678,722988418740655753939327975428),(694,17047691390),(695,436899747228540957),(696,274854729019115366590001463342),(699,1071984270166769830),(701,563007134804615245),(702,571983915489803958286568579094),(708,129757876101316),(711,1040457421293019305),(716,136904701313193),(724,262474118076930293647676858374),(729,27204004155144888637243396),(730,125908846616709),(731,1652879341253935148),(732,1148555905367113890),(737,1639370194458083372),(738,1639378441399271468),(742,1135037413527748780),(747,846777897163571333),(748,1648378493358686254),(749,1648386740299874350),(755,1144045712428351662),(794,563003834994483255),(795,572007736318550042),(797,968325049323036694),(798,9076653871010986516646),(804,9076667383459068944534),(805,69827377856572),(828,936857587298787463),(834,314467601055266492132563820548),(837,1751936540138848260),(838,571987391796207641),(839,1769950938648330244),(840,1787965337157812228),(841,103912238432348),(842,1751958533056086060),(843,69827377872990),(844,1823994134176776196),(845,463901001544548359),(846,1842008532686258180),(847,7748447747163028619411),(850,144296838723706290810476723457673614475268),(851,9371981909726180876393),(852,468430992672694351),(853,74356059178275094828277929),(854,140202431144134),(855,468429892825489444),(856,8486529217774857560160),(858,168797668150216573936684183442075429158916),(859,3252501),(860,17614096554156082120614521895129235460),(861,3186967),(862,463926291520102436),(863,30830818381368988665061396),(864,262470492037476332793191841836),(865,58830852235300),(866,3219739),(868,68009825913684786888851607),(871,108313439436965),(873,3252519),(874,252559716987521837668862312452),(875,3350823),(876,1769972931565568044),(877,262462330902642123870004674578),(878,1783483730447679532),(879,8523224525002509566087),(880,1819512527466643500),(881,1842030525603495980),(883,9076843046387410083975),(884,1044961022799061125),(885,572025878662602781),(886,68915560935102388437680260),(887,2072643),(888,14352044320389790793794),(889,120960977502356),(890,14499618272979467206722),(891,14794766178158820032578),(892,8117396154281387950228),(893,1044961022799421613),(894,9150242661430939549736),(895,127558449938628),(896,1108003719121903763),(897,454893802491289620),(900,1015875),(902,3350847),(903,76473081355682694657548450),(905,14942159953224739758086),(906,3252549),(907,135254360244374),(908,3318085),(910,4464575992129231691817),(912,3252551),(913,3318087),(914,3763487110841554223108),(915,14942340130748496445506),(916,1787978535861379090),(917,14610298737421724516418),(918,1801489334743490578),(919,1837518131762454546),(920,3911173669917072728105),(924,2990417),(926,178128199131145),(927,14429167637),(928,1044962121573073092),(929,218258158952452),(930,1031427681043259561),(931,1144006670839177256),(932,12876304794493026664514),(933,80273342496875),(935,756685010740740136),(936,15369732306),(937,1026900988382969956),(938,105562915258500),(939,1134987379439861884),(941,1143994578694602878),(943,468430992873545735),(944,963850593599782998),(947,819735405523927094),(950,1035908187637710950),(951,80273342496792),(952,1008886589873487968),(956,572008833413799958),(957,657604719426961424),(959,32039854985043497856811012),(961,3984965149811403989012),(965,68723436593188),(971,454892702778163205),(978,810728206269186100),(984,66498188942734347585355909),(989,3837386660635610390535),(996,3984965149812410720297),(1002,572024229798355023),(1006,262470492332655769768214151186),(1007,563003285842878496),(1013,80273342496798),(1019,554003234286264358),(1023,463901001544704022),(1025,3800452665381587591190),(1027,391843405828882440),(1029,2804215865172004241414),(1031,14764515349),(1032,3837377668281373466665),(1033,15369773192),(1034,1117012568181407864),(1035,423386199231766547),(1037,9371972902526926135401),(1039,139650929770592),(1040,1035953269560516713),(1041,8117513257767505510534),(1043,2515281262251981717995589676318748),(1044,47832447107091),(1046,8560329705973257527462),(1047,423386197419933721),(1049,139652338819167),(1051,69824827285535),(1057,15101214925),(1063,1010191112170186332089059213378),(1070,77075810226508334890238102),(1076,468430992672546863),(1081,1491011),(1082,123708347064456),(1088,59849059631501881341321236),(1092,139102315380893),(1093,828761849185247365),(1099,16979255316),(1104,9224480049372071608498),(1106,7047444454062500708488),(1108,14765670533),(1110,436899746758762521),(1112,1012666085185398941849200246788),(1113,4612172464368527310884),(1115,1116972980930379896),(1117,2150190453584585897409895756611588),(1119,14647012062339038109700),(1124,21104030009139818081447655068085469228),(1131,572025878461669447),(1137,572025877991931983),(1142,563017030409093165),(1147,2072672),(1149,14462814841979846115358),(1151,127008694124740),(1155,463924093772251215),(1156,69827377741886),(1157,572025878461472799),(1158,6383316631413488566420),(1159,69825297276990),(1160,436896997308620825),(1161,140202162667727),(1162,572025878662799391),(1163,563003286044123168),(1164,70126220757660545743331415),(1165,574473998380395573308752715798),(1166,572010482681241625),(1167,51682885394454),(1168,238708374114467845),(1169,34088551882774),(1170,1148539965200285846),(1171,69827377725500),(1172,6936791021115222950025),(1173,5839020087),(1174,14094073989),(1175,14094344325),(1176,495453140528439366),(1177,869298644079460514),(1178,136904768807096),(1179,16711999672),(1180,70124486754715918436475046),(1181,101708449775640),(1182,127008023134358),(1183,101712878960664),(1184,572025879535558743),(1185,9076626847213796114495),(1186,563000534513369133),(1187,122060220317831),(1188,1112492474403037332),(1189,30240126828564),(1190,846777347407683732),(1191,3837377660034230853670),(1192,103366442524819),(1193,562979093835186205),(1194,14765711508),(1195,7121271971551084273725),(1196,1044943978355630216),(1197,139102315061396),(1198,32989040254996),(1199,9187519004480523124904),(1200,105015844151461),(1201,13758603411),(1202,7010591510958125162646),(1203,69825498669118),(1204,1040432680804884615),(1205,1144045712428294318),(1206,122060220211335),(1207,9224371956933029240979),(1208,572008835561537558),(1209,7932928714643804045462),(1210,238707824627228694),(1211,8560158546095726968968),(1212,869295894495019144),(1213,572025878662783005),(1214,135254830145686),(1215,9076816019291618558130),(1216,13758603412),(1217,68725651243059),(1218,127556502822921),(1219,15504023716),(1220,136901614297112),(1221,127557107744904),(1222,32989040255012),(1223,34088551882790),(1224,436878302859436054),(1225,1031424932129874068),(1226,572010484829143110),(1227,468429891080462377),(1228,127008694296791),(1229,9224412492627606724791),(1230,14765236357),(1231,4685909891719534927897),(1232,436896994691325960),(1233,184665178586136593),(1234,563017029805252677),(1235,119687567288493311217205314),(1236,69827377856604),(1237,981897982156111924),(1238,58337681405931763667304593),(1239,130618134431408136),(1240,135255434215631),(1241,454896551270432809),(1242,828761849185280148),(1243,869298644079050780),(1244,3800308532600386084889),(1245,864776896871931929),(1246,69825297104947),(1247,436900847075696665),(1248,391858252256043033),(1249,3837377684772436910085),(1250,544991084745760809),(1251,81915763957782),(1252,819702964561322007),(1253,30240126844950),(1254,391851654179504153),(1255,1044961022799741061),(1256,16711860310),(1257,563000534983155732),(1258,69825498636355),(1259,549493036112338997),(1260,127007553274052),(1261,14430011540),(1262,144131132672245765),(1263,4058752127208035762198),(1264,9076811512392852299974),(1265,114362498031749),(1266,69826371084375),(1267,118210789040275),(1268,9150553435095270719608),(1269,67074706038837),(1270,572017631654305817),(1271,105558954942487),(1272,2576128491667288936085707345477676),(1273,314470321470415540720478142508),(1274,1182079702824601934320332160512943456423944196),(1275,15369691284),(1276,572025877991710751),(1277,4612235513113438691357),(1278,9076838540034976899143),(1279,1144052852139483223),(1280,463926291520200745),(1281,13154549853),(1282,8523251547150365376687),(1283,9408708773487305965734),(1284,1040449725517054102),(1285,1067447680156934276),(1286,127558852305022),(1287,1013430327111630998),(1288,127008761372838),(1289,124809335308436),(1290,15369650324),(1291,495453140528439334),(1292,8523251547150365401238),(1293,3910970979345934680080),(1294,1148524020133961878),(1295,1026887239990681641),(1296,127558718603469),(1297,69827377872958),(1298,572025877991768095),(1299,125355601207437),(1300,70126147096801536703266948),(1301,436899747496984607),(1302,122060220588182),(1303,468430990592106537),(1304,572008833413799961),(1305,342311506240749574),(1306,945850491023433876),(1307,1044962121572974728),(1308,436900847075713049),(1309,34088551653395),(1310,562979093835128857),(1311,572010485097168925),(1312,869298094457921700),(1313,144296838723706290810587421937615168020501),(1314,139103322169477),(1315,19949194611137382822494212),(1316,1108003719927685270),(1317,279253417023758361),(1318,139102650605716),(1319,1121523315238346888),(1320,2555846072391271383468504592400406),(1321,1076417492459208774),(1322,571987392802840601),(1323,1108007568553951367),(1324,136904097587335),(1325,15369691343),(1326,76169447894168094276288566),(1327,16980304077),(1328,120960373399685),(1329,8486529194685113376822),(1330,38387896255731911054688272),(1331,69822679752751),(1332,127557241962632),(1333,247725470047715335),(1334,15369781412),(1335,7674638256169058181253),(1336,262463237744553761983627837444),(1337,17114521807),(1338,69825297080351),(1339,15369732311),(1340,1652857348336697348),(1341,14765162643),(1342,968383331761438748),(1343,15503909014),(1344,76774722469722402436710526),(1345,279253416822431769),(1346,15369142419),(1347,32038784983802034472189980),(1348,1044962121103302852),(1349,74357498236005667501957255),(1350,1071984268623061157),(1351,9076622340864584368191),(1352,1108007568822427798),(1353,19948751844240868136501252),(1354,1062977070777917636),(1355,127558449922184),(1356,1648386740299874343),(1357,869298094457921684),(1358,6571768138067424754081498210271257),(1359,1135026966690889852),(1360,68725651243067),(1361,68725651234845),(1362,792721505884708997),(1363,69827176046639),(1364,752158319288533062),(1365,1008926177124515936),(1366,9076748448252428738710),(1367,53332152967199),(1368,98967322140813),(1369,262474421489161483201370275844),(1370,4058752127205888016406),(1371,37480722203628425615786028),(1372,122060220588179),(1373,423386197419933718),(1374,454892702778335252),(1375,8523251547150365376678),(1376,20771398479259925572409333558976823340),(1377,8818588628804915822788),(1378,32039854998555396720312336),(1379,486445941273698372),(1380,140203236565190),(1381,1148526767771533336),(1382,85764121763857),(1383,887308094182588581),(1384,727940178971584252433408524294),(1385,9298127387684947132540),(1386,74356059178275094828253334),(1387,30239858483222),(1388,100617461981308),(1389,99516138307731),(1390,391847256133115929),(1391,423386197889835030),(1392,423386197889835033),(1393,563017029805056045),(1394,572004986935042073),(1395,138546988802140),(1396,123315119627687931564097602),(1397,69825297096763),(1398,7748515297857360601148),(1399,572025878663061566),(1400,68726725247027),(1401,100617462030469),(1402,32040297760945562395926534),(1403,1134975282328625239),(1404,2576168108166508387948204992708652),(1405,1144053406526062688),(1406,1040445876421034153),(1407,139625333820366856),(1408,58337644489923968843964578),(1409,1044961022799356068),(1410,2804215876716876439558),(1411,7121298999747529744544),(1412,4685972946511357853718),(1413,727940178971584252433408524311),(1414,563000534983155748),(1415,101167217795220),(1416,144128933447737351),(1417,139627533044989972),(1418,391830211957825556),(1419,67706081564503874487107636),(1420,4612109407376003186714),(1421,869299743725289634),(1422,8523251547150365376681),(1423,869295894495019143),(1424,490925348289396781),(1425,1843324),(1426,76775866172376166591283348),(1427,274855635860932423614562992156),(1428,74356059200793093166407842),(1429,4989928379747691980159077558444063),(1430,477900472504155614534926876822),(1431,609136625549358421578226122914),(1432,391843406298685460),(1433,58337681405931764137042065),(1434,6936804533563708219540),(1435,572013783364001814),(1436,572024227046481959),(1437,252559716987521837668862337028),(1438,15503843494),(1439,70126220505421030774726681),(1440,1112516666678870180),(1441,3837386691973973352455),(1442,171519926963817816548030520643245450666006),(1443,1044936280432255139),(1444,17614360195764928077432756408097587204),(1445,123615875086315979421130761),(1446,37480611392548597034950684),(1447,37480611401557445557133340),(1448,486445391383273513),(1449,436871705521209361),(1450,418872699906048006),(1451,74357498236005667501695111),(1452,1076487319165960318),(1453,8412526037911579992116),(1454,90713400713236),(1455,184663529318678545),(1456,391835709717291015),(1457,9408884439714383716527),(1458,270245118056177705),(1459,9371981942711529709673),(1460,8486529193585601749044),(1461,32989308690452),(1462,1035953266741813272),(1463,124809201172684),(1464,29139474219027),(1465,391830761445163027),(1466,119860593467584),(1467,16979828883),(1468,120959433744517),(1469,4685909895568966672416),(1470,4095636590559383044100),(1471,139094730743833),(1472,16979918888),(1473,2072600),(1474,9335092931773445365785),(1475,252569087675446006927650267140),(1476,1139547059999326328),(1477,995365343147515936),(1478,6641535013599545688116),(1479,9150292207624044707960),(1480,138849662396972275202629149292962311643140),(1481,423386197420032007),(1482,9335092931775525740569),(1483,21103644608690191306068116804829650966),(1484,8522967767039405907993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2727481,get4 s2727481 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2727481 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103c023842d0d69 0x142c1b481230a66 0x1ff407a816f1222 0x124c47e88bd1066) (w 0x34c5ca86470cd6 0x26aa44bcb85112e 0x19ac4374b8589da 0x2e1244bcb95112e)) (q (w 0x11c424d4b8589c6 0x3525cdc509172b 0x1ace3d1868b0d66 0x2e0a07ec47301f9) (w 0x11cc24d4897912e 0x263a057c6b3015e 0x12625cec35f038e 0x27f6487866513fa))) (q (q (w 0x107620e84450031 0xb12080c10114d5 0x11160ce8811101e 0x26ca0a3c6e3028d) (w 0x2a5450a480f8546 0x29ae2e383a70b3a 0x2a5616282a71465 0x2e7e27184790911)) (q (w 0x28323ffc2a30ffd 0x18541774ba18b26 0x3fc4014ba38c16 0x60403c82129007) (w 0x5d45984ba583b6 0x2ea607d8b52974f 0x2eae18281a90595 0x2eb607f80fb0f29)))) (q (q (q (w 0x1f225d7c25f1435 0x59c4e34bb1873a 0xbfc2d38b469767 0x1b4c3b24bb5853a) (w 0x2ede0e689cc8da7 0xe625dcc0bb01cd 0x9ac3604bbb8812 0x2efe26b8534977b)) (q (w 0x2f0616480cf0461 0x25c61b080ff12e1 0x7ea5e1c8370fdd 0x1dca0ecc20103b2) (w 0x12625e2c79302ee 0x1aca5e3c38f0722 0xa5c40246b381fa 0x2f2e41b87e69793))) (q (q (w 0x2b123a4c74909bd 0x87c1fa8b971782 0x5d451f840f0a66 0x142c3f34b9789fe) (w 0x14bc299821f0e92 0x1e845cb84ff081e 0x191c38483e5112a 0x1e840a0867d1702)) (q (w 0x2a54408421f8cfa 0x8c2384c19d1366 0x1a44ee4a9580d2 0x2e5e034892093bb) (w 0x2dea5e0c21d11f9 0x9bc2ec4b7b89fe 0x17ec48785d98cbe 0x126c0268af48cbf))))) (q (q (q (q (w 0xd8c332490f8932 0x2f3627f82d68ccb 0x2f3e06980cd0d39 0x127c21684d10d69) (w 0x1346299852f081e 0x13444d38455177d 0x1a4434786a300da 0x1e52268c0230196)) (q (w 0x1edc35ac4ff12e2 0x1b4c0eb49718cd6 0x9d421b85650cbe 0x126c10f81f105ae) (w 0x99c07d849f009e 0x25c407d8ae11576 0x75e33584931066 0xb5e2d083a707b9))) (q (q (w 0x1f9a0adc2fb02b5 0xecc41346d38cfa 0x1b4c149850b1222 0x2f04299852f081e) (w 0x2e0c3358647178e 0x25c633e8858904f 0x19f44494827904e 0x209e413889715c3)) (q (w 0x11c2688473148d 0x47c24d849f0046 0x270a268cbc70246 0x20ca4e1c9210346) (w 0x2f344134a478cd6 0x10ce0eb8432904f 0x2acc03080cf0239 0x11cc2d3849f0426)))) (q (q (q (w 0xa2c0ed80cf8936 0x27bc17d8345069e 0xd163238ad90cfa 0xa2c31f85f10cb1) (w 0x3743aa81e1019e 0x28fc4f78345129a 0x2e0c33e889d0f8a 0x191c56c8af305f6)) (q (w 0x103c10f882702b6 0x19ac219852f099a 0x33c33e8894819f 0x56e28087e4819f) (w 0x33e2498a47019d 0x7c432389c909a1 0x209c15d8b83043e 0x75c0ad81d710fe))) (q (q (w 0x75e33e89ee82b7 0x78c387857d1139 0x2e0c33581d715c2 0x2b6410f82fb019e) (w 0x291c0ad88270c8e 0x33e5c18b7f0926 0x48a0adc5810fe1 0x158424f41d79722)) (q (w 0x374245421f9576 0x33c47b428b88f6 0xf8c02a83d8819f 0xd3e072876e868b) (w 0x10ce22d84630025 0x134607c83b5093d 0x234a31fc473102d 0x5a409146598cf6)))))) (q (q (q (q (q (w 0xcae1b7832a8cf7 0x78c17d86270709 0x19dc33e889886df 0x18e41ac8662870b) (w 0x205e33988fc8e1f 0x1b0e470819d0d85 0x209e1e1859b0af1 0x22521bcc0e506f1)) (q (w 0x16142b34817902e 0x1d2c1d486c891ef 0x4c00e874a8d93 0x11dc252494d8032) (w 0x27be55684a89393 0x16bc2d685850ad1 0x18a41de89c8948f 0x1b22556c87f118e))) (q (q (w 0x11dc4be89c914b2 0x1b263148ab91056 0x213447b83c311d5 0x16bc2d6889505fe) (w 0x23d431489c90762 0x1ec424846c98d92 0xce43e980e102fa 0x22541968a6110ce)) (q (w 0x133408484a10e96 0x2b9c330835513de 0x16b42d885ab0ca2 0x1b2455c88f90c52) (w 0x231c40b86291392 0x1d2a250caad10fe 0x28b40848107148a 0x1286250887f118e)))) (q (q (q (w 0x23e2364ca5f1299 0x145c2d686c90d2e 0x205c25084f50a32 0x141c3fa44a1918e) (w 0x128446a865b1782 0x165c2b944a1902e 0x71e0e381ca8d93 0x239a0e5c68111b5)) (q (w 0x12623d8c8db1026 0x205e354842f0bfe 0x34c0e388bf05bd 0x285a415c2a3019a) (w 0x8e409d494d83a2 0x27be079811e8277 0x2592516c0cf1119 0x5b43c04a4585fe))) (q (q (w 0x6c09d4a598fce 0x2c6c024823a8277 0x2ab61de84a48093 0x2ab256cc06112f1) (w 0x1ac57f4aad8a32 0x25f425e809095cf 0x41c1ca47018e02 0x8c08f4aff8212)) (q (w 0xed44e640238246 0xfcc1fa49cd83a6 0x11ac14c80aa9723 0x15042c585728533) (w 0xcdc5b2458b8c32 0x2be35980ae96cb 0x15aa359c4cf07e9 0x61c0918045008e))))) (q (q (q (q (w 0xadc08380c6830f 0x1854252447f88fe 0xa0c00f4bbf8c1a 0x1032141c4cd09b2) (w 0x2cd25e0c0c9174e 0x21125e3c3051266 0x64c2bc4bcd8002 0x206431283c3031e)) (q (w 0x147c28e89aa9033 0x2f4e067885e97a3 0x1b725a3c29d168d 0x7ea5eac3b70e42) (w 0x9160cc8145048a 0x1b025ebc5931031 0x6345364bd9886a 0x104c2b341938326))) (q (q (w 0x38c1a944138ad2 0x6441168bc9059e 0x8b64028239031a 0xb721a9c625104d) (w 0x104a536c2a306c2 0x165c13c4bc98e42 0x2f760648a0297b7 0x295a5edc61917b5)) (q (w 0x145c52b4bdf8a32 0x2f8e2fd849c97c3 0x2f9617d81e10415 0x26ca347c0cd0d1d) (w 0x20cc2974be79306 0x2fae00087b697d3 0x2fb629e858307d9 0x240a5f7c16f0ff9)))) (q (q (q (w 0x116c5464bf18ada 0x1e425acc29516b2 0x28d25f9c3e308d6 0xce41624a358c16) (w 0xfc5bc4bf581a2 0x2fde1d38a2896f3 0x285222ec17b08b9 0x10cc1f14bf797ee)) (q (w 0x2fee01d848c97f3 0x2ffe23b8bfd807e 0x2ec31480510215 0x11842568aad07b6) (w 0x210c270809107ce 0x47a230c4771072 0xbd60ba888105ea 0x1f6c27683391209))) (q (q (w 0x1d6c05d80db0e02 0x252c44386290162 0x32423b8839058a 0x1d6c1e282f489db) (w 0x21bc07180dd0fb6 0x1edc23088dd09da 0x32453b83a7032a 0x2a02276c9f70076)) (q (w 0x2d5c13c4701820e 0x13bc272801284f3 0x1e440b380a29103 0x11342668b530a5e) (w 0x11dc2528b7909ea 0x9341e1803301d2 0x40e081bd0456 0x189451388550926))))))) (q (q (q (q (q (q (w 0xf244f0444d8f6e 0x11dc42143c98c4a 0x27844cc83e693c3 0x11dc22688dd0792) (w 0x1af61ce86bc889b 0x289e47484770912 0x1232230c48708c1 0x65451384610d7a)) (q (w 0x23cc42a88e908ee 0x113623b8bfd089a 0x702230c03f13b5 0x23745ff86bd97d6) (w 0x113642a8493089a 0x13b442a84930d79 0x11dc5fd46bd97fe 0x1d6c28c83ca944f))) (q (q (w 0x139c27080dd07ce 0x289c0e08489091a 0x210c14a43cb88ee 0x1d6c4a385190a2e) (w 0xfc0e0847701ba 0x113435e88dd0796 0x12b414a41c189da 0x704245828d09c2)) (q (w 0x113435e88dd0796 0x1d6a0e0c4ed08ee 0x12a41e2860d018e 0x31e25e84c3094e) (w 0xf2e4798b6703e5 0x23a423b8195127a 0xab41e5444d873a 0xf2a35ec8e9097a)))) (q (q (q (w 0x15da4a3c8e9032a 0x110c22583e1040a 0xa544a382ad0b36 0xe8424586bd0122) (w 0xe7423b81951072 0xf2c4744295807e 0x2fc4276844c8797 0x5a44e38294889b)) (q (w 0x2d7443780e30fb6 0x2bfc44387b70ffa 0xa54064844d01d2 0x13b45f88839007e) (w 0x2ec50942958382 0xf9c3ad8827097a 0x118c0198051040a 0xab41ec83df08b6))) (q (q (w 0x2d9c3128a7f0786 0x31c248444d8afe 0x48c09280e90192 0x118c1f388dd02f2) (w 0x11dc1ec845b08d2 0x8ac4b58a8c818f 0x1af42a481c28d7b 0x1d6c06383c307aa)) (q (w 0x1e403887b70f22 0x169c23b80610066 0x74c5aa8534818f 0x1edc44381791296) (w 0x934109868905fe 0x2b42a4886f0386 0x23cc31581950eb6 0x1f6a1eac1c511ba))))) (q (q (q (q (w 0x139438c8b0d066a 0x2de41cf886f099a 0x9ac1ea8021035e 0x153c2b58931082e) (w 0x14f45cf89050aa2 0x118c479879107ce 0xf0c1e2845108d6 0xf8c54b83b1077a)) (q (w 0x23f42d380c707be 0x11344748477032a 0x2fc427681c1052a 0x25440f0875a818f) (w 0x20e459482ef0383 0x2b640914295855e 0xa543fe82eb02d2 0x20e40d481af1636))) (q (q (w 0x7dc3ed82f901d2 0x2c5406486ec852b 0xbe415787fd001e 0x233c14a81f70fb6) (w 0x10fc1774295818e 0x324542875b00b6 0x6e458d87fd162a 0xabc41c8295036e)) (q (w 0x233c0fb87db05f2 0x15044164295818e 0x2c74062875a866b 0xbfc2c78b1b00ba) (w 0x53a02ec839035a 0x28a062c0bb0186 0x3143ad805100ae 0x934129879102f6)))) (q (q (q (w 0x17442a81bb15ce 0x3a43fe82930fb6 0x117404c414f90de 0x8ac12682530146) (w 0x6ec17f89ac8133 0x5b43c880991636 0x59c030800f0ffa 0x3a441c811f0242)) (q (w 0x24144378bf50fb6 0x2660ca88cf019e 0x28e17f8b1b160d 0x1e441f98ab31221) (w 0x59c0be817b11ba 0x6ec0a788f30146 0x1f6c47e88390386 0x654067890517ea))) (q (q (w 0x28e43787fd0a16 0x1a44299842d0e55 0x18c41983f31222 0x5ec09188dd0f22) (w 0x22f447e816702fa 0x18e46787fd0a16 0x3140a984c30279 0x8bc1298063121a)) (q (w 0x2fd43ed80e90146 0x65446780cf120a 0x26406980cd0192 0x2d52007c00f10de) (w 0x23cc1e58b0d076a 0xb140d982ff163a 0x65415f82a70542 0x2c341c9865080c7)))))) (q (q (q (q (q (w 0x2154021869d0133 0x247c24e843500c6 0xafc2fe8603054e 0x33c4828195117a) (w 0xcb443780e9119e 0xa5400782511636 0x31c010883917e2 0xa9c45888f280c7)) (q (w 0x127421a80990102 0x180c48f8a13069a 0xafc26687db0bfa 0x18c2bf8b0d17ea) (w 0x20e4010803f0076 0x33c4828195117a 0xcb443780e9119e 0x18e0638295001e))) (q (q (w 0x127445884350131 0x180c153891f01a6 0x26615f82c50bfa 0x70c0dd805d11e6) (w 0x3c196825100c6 0x22f4074829510de 0x233c0678905032a 0x2acc479400f818e)) (q (w 0x18fc20781e30046 0xbb407a850b1222 0x59c1c087fd1066 0x17617f88cf11fa) (w 0x594216809b1589 0x24440918533081e 0x3d4285850102de 0x1741c4835506da)))) (q (q (q (w 0x23f414e868711ba 0xbfc16a88cf117a 0x944596834c80bb 0x1f6c41c82ff00ba) (w 0x33c482886f17ea 0x26202ec195119e 0x71447981fd022a 0x155c17b80490afe)) (q (w 0x194424785bb0c16 0xa842fe80c91426 0x2c6c0de8acf099a 0xd0c58682bf058a) (w 0x22f441c832d04a2 0x24144378bf50fb6 0x12642a8195019e 0x1ff43c880f515cd))) (q (q (w 0xda43fe406382f6 0x54c26684eb11ba 0x2ac40dd803b0133 0x316427852e8147) (w 0x2fd43ed80630131 0x2660ca80cf120a 0x4f642a82c9103d 0x20cc030846d11b9)) (q (w 0x1ff407a891f0242 0x324161813d0f22 0x18c051824d0132 0x17442a8ab10092) (w 0x6544378bf50fb6 0x12646780cf120a 0x32459289b51469 0xabc07a8169023e))))) (q (q (q (q (w 0x1ff40fb87db05f2 0x70202ec049119e 0x2c6c4b282ed1266 0xbe402e81a9035e) (w 0x31c41c800f0092 0xe245d98b34801f 0x2c7c182820303ba 0x221c06388cf01f6)) (q (w 0xc144a8875b001e 0x2c543ed4049835e 0xa8416680c901c6 0xd543fe80fb05ba) (w 0x221c06388cf0092 0x28ca024c305001e 0xf2c258805d882e 0x18409a822511e6))) (q (q (w 0x65408f81230196 0x31c46788e901f6 0x2fbc40f406397e2 0xd243ed830500c6) (w 0x6c402488391266 0x1522024c00f110e 0x99c0eb406388f6 0x33456e82df17de)) (q (w 0x22f434388dd1296 0x1a940f882a301f6 0x33406983370662 0xb7c4a5898d04ce) (w 0x241445e88fd15ba 0x65415180fb019e 0x31c467804910de 0x71a024c00f110e)))) (q (q (q (w 0x2d9406680d30662 0xa8c16f894b131a 0x22f447e886f0133 0x3ec0678905032a) (w 0x1bc1ee40a390aa 0x2f04542406f878e 0x1e44235806f0eb6 0xe9c34388dd16a6)) (q (w 0x15fc353881b0372 0x4f6051885501f6 0x176a0a7c3a700c5 0x2ad456b806914f2) (w 0xecc41481fb03fa 0x54e07d8bb7039a 0x2372037c46b00dd 0x1bc3c8868716a6))) (q (q (w 0x1d6c020815311e6 0x6e42ce83a7029e 0x233c07d8195117a 0x2d4c47f88dc82fb) (w 0xf1c2c9806f0f22 0x127421a8af48367 0x16f425781bd8936 0x15442aa8b590bfe)) (q (w 0x6fc0d9839d0742 0x65447e800d0082 0x164c2af88e910aa 0x12bc08081bc8367) (w 0x2d6430085ff0b7a 0x1b3c1d085510aaa 0x164c2af8195073a 0x6d4031875a837b)))))))) (q (q (q (q (q (q (q (w 0x2d4c54b88dc836b 0x6d40df803317e6 0x23f42c981b3037a 0x23a407d80cf120a) (w 0x233c051813d02fa 0x73c0a941b390aa 0x5f447481b311e6 0x28c42a8195117a)) (q (w 0x221c02488cf027a 0x3e5f880c7001e 0x115a024c47b0919 0x28e29a852f085e) (w 0xe2007c00f1139 0x294416e403984a6 0x3e00787b6818f 0x83209ec5171521))) (q (q (w 0x5f61828153853a 0x122a0d9c3c311fd 0x8fc16241b589ca 0x2fc1cb41bd8482) (w 0x100427941c18076 0xef400941c787ee 0x107c4d540918122 0x26aa0ebc4bd0886)) (q (w 0x3407341fb89c2 0x8be2e786968407 0x21aa039c29b00e5 0xe844d5423f8d06) (w 0x11dc1e481b31332 0x296c42181fa8367 0x11dc0d98b6914ee 0x7ee26286168367)))) (q (q (q (w 0x90605d80bf0952 0xf62126c5c90b11 0x75e15683c303ae 0x13943e081770a69) (w 0x11ac231877d1356 0x29dc52d84cd08a2 0x1df40bc812482ef 0xf8c03080790f3a)) (q (w 0xe9c4fb80c902ee 0x75c43285851076 0x5de2bf83a714ee 0x1df40ebc1790245) (w 0xc6403080790f3a 0x94623b893d01d2 0x1df43f181710a65 0x13d4128845108d6))) (q (q (w 0x5dc5b48b5b055a 0x5dc0d9886082ef 0x21840b8853482ef 0x114423584690efa) (w 0x14d20d9c4cd0fc6 0x172c2c4425182f2 0xd0e28387e2852b 0x1a6a1b6ca310f39)) (q (w 0x5bc299407f80fe 0xfdc1fd43818a0e 0xf2e0b787e28727 0x198a1eac91d0f39) (w 0x2c9c34b43dd8bb2 0x242449383130c9e 0x95c04443138c62 0xf9e4b8886c84af))))) (q (q (q (q (w 0xfee2fb86730bcd 0xbca21fc3cd1411 0x113631482b7020e 0xb5e03883c105ad) (w 0x2c442b83d50fc5 0xd843f143d588ee 0x188427a886f1212 0x25c443684ab094e)) (q (w 0x11dc0588857078a 0x21d44dc883a88bb 0x21941b083d510c2 0xf14310862510de) (w 0x1e7423b80b110ae 0xf5622e87e300a2 0x1f8c058836d10ad 0x11dc1ea8a5709ea))) (q (q (w 0xf6c0d9848886db 0xdb44378bd10742 0x117402883d514ae 0x2e320d9c477078a) (w 0x8fc42c436d81c2 0x201404843d58c56 0x13bc4df87c088bb 0x28e43f1446d899a)) (q (w 0x133427a879d093b 0x146427389aa895f 0x12be25e84af10c2 0x122a262c2470aa9) (w 0x1f8a257c477095e 0x1e9455c8857123a 0x12bc3ce81b30752 0x5d418944af90c2)))) (q (q (q (w 0xaa45de44ed8a5e 0x1451182dd05c2 0x28e22a4c4ed09f2 0x13343f185558a0e) (w 0x1e7443084af0922 0x16264348660895f 0x14342e9824b1581 0x288c56386531546)) (q (w 0xe743f183611212 0x18a4431848d10ae 0xf244328aad13ee 0x13843e089ab0856) (w 0x219c42d84cd09d6 0x18c41ea886b02ee 0x11dc257811110da 0x9b4088c4770916))) (q (q (w 0x21841a1846c84db 0x1e74088826d09ce 0x170c29e86348223 0x288c396886513e6) (w 0x143ae80ed0c4a 0xcf42a484a90dee 0x13b412584f509f2 0x124c433885b1352)) (q (w 0xdb2136c79d08ee 0x13643e0833d8366 0x249a1eac1110687 0x13b2136c3d504da) (w 0x18a425484f50686 0x11dc433826d10ae 0x21843ce840b0222 0x1f0421f836c8687)))))) (q (q (q (q (q (w 0x14943ea817510ca 0x44423b86310686 0x210c1f388610f3a 0xf2c3ce434388ee) (w 0x10fe26c84ec87ab 0x278443083d5023d 0x3243ce834301d2 0xcf408843438222)) (q (w 0x80e00a8202867b 0x140c4d4841104d9 0x2e1429788ad10da 0x215c22e8401099a) (w 0x129c23b84a90c52 0x444064811f01d2 0xd0c19e87c102ea 0xf4265426d8f3a))) (q (q (w 0x1174136803d8912 0x201425384a90c0e 0x47c074834308ee 0x3243ce87c102ea) (w 0x446088833d0406 0x44427a843f07cd 0x1e74433833d0f82 0x218434388588223)) (q (w 0x21ba088c11104db 0x218219ec1110cea 0xd0e3ce833d0796 0xf563e084d907cd) (w 0x11dc0d9836d0915 0x133419e886107aa 0xea457f8a7e8367 0xdb6069868e867b)))) (q (q (q (w 0x9ca1eac42d102d 0x252a127c321049e 0x9ce49080d3004a 0xc863d380d10f95) (w 0xf74575826f0b6d 0x18c428489e51212 0x1176013839e887f 0x127c24c85ff1615)) (q (w 0x3ac078869088db 0x12be06788b881d7 0x152631383c71515 0x1a7a240c48112fd) (w 0x163e15782cd05ca 0x7a410c827d05ed 0x288400e42198c4e 0x26c400e427d888e))) (q (q (w 0x10962ad8559084a 0x1914416827d0ae9 0x1504157847b0c2e 0xb1c212427d8c4e) (w 0x9f42c780bb1432 0xc9c1918645064a 0x1504313847b0c2e 0x1bec11d427d855e)) (q (w 0x9f400d854103d2 0x8ec1638b0283d3 0xabc05d821905e6 0x15040f4827d0036) (w 0x96416842198c4e 0x86459781b70ab2 0x189c00d827d03d2 0xe5a0f4c2af0a82))))) (q (q (q (q (w 0x15cc0c781eb0756 0x7a42a086270aea 0x155c2f483d88433 0x15241d583a7072e) (w 0x7a42a081930432 0x189c1e68a8a83d3 0x7a62c681e88433 0x2c6c49981b71481)) (q (w 0x96608486de836f 0xabc4da885d06f5 0xc8e1d6855684fb 0x123424484e50405) (w 0xad44b0432588f2 0xd3e06e834e864f 0x26ba14ac3a70529 0x2d84348437b81a2))) (q (q (w 0x190c09943ad93ba 0x2a6449841338c1e 0xbfc35543cd8306 0x17e45298666884b) (w 0x9bc34b44478c5e 0x9dc0f645499212 0x15dc227862700b2 0x6340e040598ae6)) (q (w 0x9de1b88a448383 0x1b222acc3471755 0x11f45f0455b8c32 0x1be2c9806e8aeb) (w 0x51a0dbc371036d 0x160c12241478b5a 0x9f6587827c848b 0x61a2c7c0cd16e1)))) (q (q (q (w 0x56c3f941878b02 0x23c42c088e682b7 0x2c6c14e89388b6f 0xdbe5a381e306de) (w 0x172e58d82ff1639 0x176614e82ff0419 0x19141a681390655 0x9361d1824c8273)) (q (w 0x18f209bc2b7026d 0x161c429432b86ee 0x117c227437791ce 0xfd428483dc88bf) (w 0x26322f3cae90ed6 0x17a619b864b0492 0x234a11ac22b0469 0xbba307c8d11402))) (q (q (w 0x51a30bc2f91636 0x14ac4f9826f0862 0x29ea315c9090d2e 0xc242cc462f81b6) (w 0x10d621a88d68613 0x10c6218842f0d2d 0x1fea2ccc0cf10a5 0x1ac3c7463d94aa)) (q (w 0x2cc18e8a3a8c87 0x1b2c34a868b0552 0x2b1c01582490a9a 0x1d4218ec53d03e6) (w 0x54a331c47909c2 0x1e3a0a9c3050362 0x1e4091868982f2 0x159413a468b80c2))))))) (q (q (q (q (q (q (w 0x1abc1e888e68d1f 0x2acc22a852d099a 0x48c01180c91526 0x11bc238816f023e) (w 0x3f424d849f0ff6 0x3ec45c88f915ee 0x1740f94455939a 0xb8607d82e080bb)) (q (w 0x25e2296c59f02a5 0x1a1c46d87b50d16 0x167e17f82ed01d2 0x190e23586430249) (w 0x1d43ab814f0375 0xe9c0378295130e 0x214c2c288f106ee 0x187c4cf890480df))) (q (q (w 0x1d5c26082b31142 0xeac20d86f3110a 0xe9c2a0883503d2 0xf8a03ac4790762) (w 0xddc2bf83a700de 0x344321406f88d6 0xf4443684e50fb2 0x11e44c3803b0372)) (q (w 0x53e126845b153e 0x6ec0f48ba91109 0x11a446d8179029e 0x1bc3c78295130e) (w 0x214c2c288f10f6a 0x11e4450414f86ee 0x8ec54f82b50c8a 0x20d431380811362)))) (q (q (q (w 0x20612682950a82 0x1ed40378ba90f1d 0x16144788081110a 0x1be2bf837710a6) (w 0x236c3318a89153d 0xe9c126814f00de 0x161447883770afe 0x20413c406f90a6)) (q (w 0x18941e1854114fe 0x23c403788cd029f 0x214c2bf83770b0a 0x71427a8aba80df) (w 0x2cf422d85df00b2 0x198c59f88da80b3 0x1ed407d8059153e 0x22140a788cd049a))) (q (q (w 0x150456489050102 0x1f6427283d080b3 0x21b40dd89910076 0x198c23c88db00ea) (w 0x1ed44428a9f01f6 0x261c14a8081049a 0xf0c1df83c7119a 0x98c520405980b2)) (q (w 0x20621983da80eb 0x2f920a7c2af12e5 0x6e613b875700a2 0x2a0a0f4c581158d) (w 0x2a54092427986c2 0x10a42e64295823e 0xe1c325437784b6 0x4fc18944298b7e))))) (q (q (q (q (w 0x133c31b852f124e 0x13fc2a4413f89fe 0x10ce27a849c8627 0x27a0f7c1ef0ed5) (w 0x10443938769079a 0x219c329864f0496 0x12760bb811110b6 0xd541b98a8310ad)) (q (w 0x13ec24e85fd088e 0x129443283b10fc6 0x14bc29a842f055a 0x5dc23b81b30866) (w 0x44443786210f3a 0x5de1f3823f0686 0x1d020d9c3c708a5 0x1c6c22e423f8b2e))) (q (q (w 0x2d84519880b052a 0x18443748a288687 0x13fc31883dc87cf 0x219c29287270ed2) (w 0x133c318855f10b6 0x14bc44b886d09aa 0x9b443783cb09fe 0xf2c088885e8797)) (q (w 0x2162088c79d10de 0x266a088c1110ce6 0x18121e5c23b0b72 0x20e29e8a170106) (w 0x193a217c0231565 0x10ce26a852b0822 0x10ba223c3690f39 0x5bc48880f50c7e)))) (q (q (q (w 0x133c3ce84538a02 0x2194433844709aa 0x124c5e9886d0222 0x4440bb885e8223) (w 0x44613687e310b2 0x282a0bbc0f5093d 0x2c24417425b84b6 0x1024048426d81f6)) (q (w 0x2a42108088888f 0xd1c127827b114a 0x21a434a40899266 0x171455b875912ce) (w 0x27d2054c53d0962 0x24cc088424f86ae 0x105620a89a484f7 0x2bcc03a80dd0371))) (q (q (w 0x1d5a03ac29d1326 0x222c13180dd03ba 0xb7c15082cb059e 0x1ed407d852d038a) (w 0x6e60d88305019e 0x24cc5e3895103f1 0x122210c305106a 0x15dc3ab841b07a6)) (q (w 0x8940ef85e100ee 0x16dc14e89690842 0x12618288350afe 0x1e409181730f1d) (w 0x5ce2cd897700c2 0x1a2c0ca829d0415 0x2c8c02488db08aa 0x1ed40f880fb0372)))))) (q (q (q (q (q (w 0x167a105c305019e 0x20d415785591636 0x33c478820b110a 0x6e403a88848417) (w 0x27fa03ac0cf0362 0x77c21041b9819e 0x2c543fd41df83ca 0x1f6406487b503cb)) (q (w 0x33c41a8bc701c6 0xabc2ac85ca844b 0x11560f287d887a7 0x59c1c48173136d) (w 0xd5402786d50046 0x2b7c24f882f01fa 0x157c18281f11172 0x4ca07ec7b501f6))) (q (q (w 0xdd42f286670b36 0x3f427a81b90c3e 0x894115825d0512 0x20d40ef83d3110a) (w 0x9b41dd40fd819e 0x7144788049156a 0x82c06787b501f6 0x1082024c07501fa)) (q (w 0x12444281db03c2 0x12606780fd0416 0x15ac2ff89950f61 0x198c23383da80eb) (w 0x1ed40fb845481fb 0x2a6c06481e48267 0x7dc3ec88351266 0x22120b9c7b5110a)))) (q (q (q (w 0x1eec02e41338266 0x15520dcc8e70962 0x1ec41e881df899a 0x5a42a2812300c2) (w 0xb3c0ca81b90ff6 0x3a409980c90196 0x185c17689050c16 0xabc17c8835140e)) (q (w 0x1ed444281f70fb2 0x124c04a810c8267 0x23c409981e714ba 0x5cc1158371140a) (w 0x221417c82af00de 0x2e2c46d410d90a6 0xec423d80fd091e 0x15141bc80750eae))) (q (q (w 0x464367810d0372 0xb3c0ca81fd00c2 0x7dc3ec80c90196 0x4cc0f381c50f6a) (w 0xbe41578a0511e2 0x1bc115888506e2 0x1d5a03ac17310a6 0x3740fc40fd812a)) (q (w 0x1ed403a81e4821b 0x1d644281f70fb2 0x1d603a86831201 0x2b4c0868461059d) (w 0x4ce46682af0212 0xbcc59284070219 0x11dc3148133143a 0xbe41578075119a))))) (q (q (q (q (w 0x5a43fd4075910a 0x3cc5894133823e 0x1f643da81738ff6 0x2220dcc0c901c6) (w 0x1e3c03088a5006e 0xd2441a8ae70246 0x5a4079837d04c6 0xb3c3fd87b5136e)) (q (w 0x6e403a8853059a 0x3240b9403780ea 0x1ed454187fa8113 0x24bc3ab417386aa) (w 0xdc15081728373 0xacc0dc403780ea 0x119c27941738c2a 0x27041d883db083e))) (q (q (w 0x11bc23b84bf119a 0x105c1a141b98f6a 0x12320f2c5510a9e 0xd24019803f0372) (w 0x4340b982cf059a 0xdac15482de807f 0x13fc28081cd05c2 0x1a407d849b170e)) (q (w 0x1662c680588373 0x20bc38584950371 0xfc07e41b98e26 0x5cc37c403f80ea) (w 0x6201fc03f021a 0x1bb207ec57517be 0x4cc03080c91026 0x1fec0798169062a)))) (q (q (q (w 0x58c3ec800d0f6a 0x43601f80750c1a 0x43407e80890519 0x1d43da81630fb2) (w 0xbd2044c477007e 0x38c3ec83c5074e 0x124c46d80010192 0x236c00089f70f6a)) (q (w 0x1ed442984930112 0x32c0dc4089807e 0x2ad4091811f04de 0x22e40e68bb705c2) (w 0x43646d817501f6 0x17fc16f81f503c9 0x32c3768b870542 0x48c08f80690192))) (q (q (w 0x434478805911ce 0x214c45c88db02ea 0x1663da80fb00de 0x19d448288370ff5) (w 0x10404488cd00b2 0xfe03a803f001a 0x16641a828f0711 0x59c0bd89a30f1d)) (q (w 0x38c16682b100b2 0x3ec01f89b70fb2 0x214c01b8089119a 0x1dfa01bc0750f6a) (w 0xcf41ef403f805a 0xd7459d40598786 0x13fc471890e80d3 0x122c23c852880df))))))))) (q (q (q (q (q (q (q (q (w 0x2dd2044c0e31302 0x436245849108f2 0x286a099c565133d 0x1054519416380d6) (w 0x386070892c82d3 0x7f20b9c1bd1435 0x3dc0d3894b022a 0x263c3ff835901da)) (q (w 0x10cc00241a7839a 0x1631885e91212 0x9c20dcc273117d 0x9a42e981d114ce) (w 0x25bc21e41bd86be 0x25720f2c6410a3a 0x1c2c069836b0662 0x10cc3938ab308a6))) (q (q (w 0x127c2fd84710766 0x74456e849b0c7e 0x7e615180fb05be 0x124204cc19d0131) (w 0x82e266864d1762 0x248c16f82671691 0xf041ec42258546 0x54e580815284c7)) (q (w 0xd2449983831749 0x1cc0c0426985f2 0x260a039c1af01be 0x60651e833909b2) (w 0x10b402384530e49 0x1f7c4888533081e 0x5bc01181230a02 0xa06153828084e3)))) (q (q (q (w 0xb862c983c30a85 0x113a17ac5191391 0xbd218ac3bd0a32 0x173c51142f5877a) (w 0x2bfc1cb83d88687 0x2421aec109020e 0x18a408389e7027a 0x134c21486c086eb)) (q (w 0xde659b835b09b6 0x4421bec6310d25 0x924162438383ee 0xeee19b864b0493) (w 0xd2a0a9c1530e89 0xcec19989f31792 0x160429a89270016 0x227c46288c30a7a))) (q (q (w 0x140c27c84ff0c62 0x1fac03983888783 0xabc0c58161020e 0xd5457c407385f2) (w 0x1cc005833b0666 0x1fcc3f88535124e 0x54c1e0837d0fd2 0xa742d38bb506de)) (q (w 0x141c0ba863105f2 0xb5427f84a109f2 0x115c39c85c28017 0x14d416480738822) (w 0xcec54d80c91352 0x43298545065a 0x13fc281800b0e8e 0x4443438175137e))))) (q (q (q (q (w 0x1dda005c6310cb6 0x14d40b38389053e 0x26a4164824b00e6 0x2a6c14b80c9036e) (w 0x43298545065a 0x18c432d82f90e8e 0x58628184ff0a0e 0xd2406f8ab90fd5)) (q (w 0xbe441987b90316 0x141c0b084f5055e 0x1fd427640df8cb6 0x44400580df0aaa) (w 0x2c4206848a8017 0x2de41cc40df88ee 0x1034167848b0516 0x133426c82af05f2))) (q (q (w 0xf444bc81be82c3 0x79c1768ba300a2 0xb341678b1b1266 0x3415782f9136a) (w 0x5bc5b98270836f 0x5840db80c901ea 0x1f4c3de80df0f96 0x133426c81f70f72)) (q (w 0xda005c1110016 0x108201bc8cd0092 0x18a4157818b084a 0xb5403a82f9006e) (w 0x1e4a005c1110016 0x1e52024c11103ee 0x10cc31540758a0e 0x249c19d8333027e)))) (q (q (q (w 0x2c9206fc4d90c62 0x2c43b7834f020e 0x1e9c31484770846 0x1ebc024807501be) (w 0x1e8c32d811105f2 0x24244ab89268093 0x2c02487b480eb 0xea40728a028017)) (q (w 0x175c318832d0ca6 0x252024c2af05f2 0x1dc405d82cd1652 0x207415782f90092) (w 0xabc40e861700b6 0xbe405d82cc8093 0x2cac46040df855e 0x1fbc3b8810900b6))) (q (q (w 0x37c2eb82af05f2 0xabc17c8049068e 0x2c540fb87cc8093 0xbe44a480c90fde) (w 0x9fa02dc6291182 0xf4206fc057045e 0x4fe3768927099a 0x14f403a83791211)) (q (w 0x54c58b82690d62 0x1dc405d813f0b4e 0xb543f7851101be 0x235445182af05f2) (w 0xd0414788d301d2 0x1f3440e893304ba 0x1d619681110692 0x1d41d480e515d9)))))) (q (q (q (q (q (w 0xbac460805b065a 0x182c314862705d2 0x1263d481110092 0x298409f80dd0ee1) (w 0xbb40f38653099a 0x2b5458d82770c16 0xbe419683471266 0x1d6318881d055e)) (q (w 0x13d4288897d1181 0x19241aa87ef1212 0x1ea4024807500b6 0x444343800b11b6) (w 0x12633988dc8017 0x1d8c37a85c10db1 0x15a42b584370bb6 0x194c55185f90c66))) (q (q (w 0x1f6c47984d90cae 0x23f445e86a7120a 0x97450281db0ce6 0x7140c789331636) (w 0xcb402482af05f2 0x1ff202dc3470692 0x136431488cf0ade 0x20e448287db0c2e)) (q (w 0xd241a3805b140e 0x16e02482af05f2 0x1a1c02d800f1481 0x19f4088800b0ce6) (w 0x1e6c5a887aa8017 0x1d601883fe80b7 0x231206fc40f0e91 0x33c460413f819e)))) (q (q (q (w 0x58620b8b0482a7 0xc06981050241 0x1aec38c839f08ba 0xe1c2e287590eba) (w 0x1eec0a284170e12 0x1fcc29e819d1402 0x13c42aa87e10fe2 0x16e02d87ac820b)) (q (w 0x62e258873d03e5 0xa7c235817b14dd 0x1f443c4876d036f 0x67402e84b0837f) (w 0x1d4c0db878680bb 0x1940df805d0f9e 0x26720dfc0cd16a6 0x1f843a78555099a))) (q (q (w 0x48c0df88550f7e 0x6fe2788991023e 0x1ee43f5829f1549 0x59c0b781790eee) (w 0x1e120b3c991037e 0x25d457387cd036e 0x59c42387ef0ee2 0x1b743a18a0082cf)) (q (w 0x16fc484836306b6 0x16c28380210b7a 0x1e6c3d687950ede 0x1ed43d587a90f6e) (w 0x3a4084810702ce 0x59e16a84930942 0x2cc35b802d01a9 0x181436e82c31402))))) (q (q (q (q (w 0x254c484836306b6 0x67429e85070b7e 0x1eb43ca805b0c62 0x1eac3d487b70f36) (w 0x1eec02e40d58f6a 0x155202ec0cd033a 0x32402e87f30416 0x1d4a0dbc9b3157a)) (q (w 0x6dc3e780e10162 0x17455e41b78302 0x6fe47888e700bb 0x6dc474805d11e5) (w 0x10a44f9405d837e 0x133c34b81b794ea 0x1554283853d09aa 0x21043f0884b1092))) (q (q (w 0x13c402e885510a6 0x183c059816880bb 0x14f430287bb157a 0x23444698631033a) (w 0x17446d88dd108e 0xa8430a82b701aa 0x13c416a84930942 0x1e2c553816280bb)) (q (w 0x674122894f03fa 0x211c46888d30c62 0x2ce27888db11ba 0x1e2c046863114c9) (w 0x29d45f680a882c7 0x5bc12284b10832 0x1fec4788105016a 0x253c4cb84a102c6)))) (q (q (q (w 0x13c40ce81fd00d6 0x23404e8a1a8153 0x2a448288f30f16 0x6744a781fd00d6) (w 0x7f204ec4f10942 0x2b144f9806b032e 0x1354267869714ea 0x155428383810faa)) (q (w 0x23a446f87f10c62 0x2cc04e88a711ce 0x6da04ec4f10942 0x14f40c284d5099e) (w 0x212c42485550a0e 0x215442988410fc2 0x13c425080b3013a 0x1c8402383b6813b))) (q (q (w 0x174436e81fd0306 0xa94484808306c6 0x67428385bf0c06 0x1e5402d80d50c62) (w 0x1ea43db879b0f5a 0x71404e87b50f56 0x13c40b3805d05ee 0x18a4005867d0d0e)) (q (w 0x16e16a84930942 0xd9202ec4d51191 0x1ae2041c6d90e0a 0xb94255409d81a6) (w 0x1e0c064820a8153 0x2f9a059c19d1166 0x281206ac445099a 0x4088410586e2))))))) (q (q (q (q (q (q (w 0x59e308893c82c7 0x5a63408683111d 0x2a20c2c68310e1 0x6140b486190572) (w 0x6de4d087fa8153 0x17b43aa83a5047d 0x62410c89b10a52 0x164430c861108fa)) (q (w 0xf0c4f3868302d2 0x2a42bb4189830a 0x1d542a185ed126a 0xf0c4f381890162) (w 0x2a634181850b22 0x267430889b11101 0x7ac48c418981c2 0x79e21b8146837f))) (q (q (w 0x6fc3aa83e90c5d 0x1f140c487e702de 0x2a444684ff0806 0x6140b485910c32) (w 0x2a634186771136 0x6140548989126d 0x5a61ae893c8153 0x2a40c2c66f0ad9)) (q (w 0x6262f683e08153 0xb540958bdb00a6 0x2bf2029c5410152 0xc32095c3a1083e) (w 0x37416841bf8d06 0x39418641eb8566 0x13dc5ca41f78922 0x8be20e83e08417)))) (q (q (q (w 0x1f9a11fc6810f51 0x19dc44d823f122a 0x1a0c054866f0ada 0x91634187a0847f) (w 0x257a0dac4790369 0x59e05482d502ce 0x14e2cb80530b15 0x6de0e581b71199)) (q (w 0x72e1e386e707bd 0x165c23185ed03fd 0x9760098bba83ff 0xb441968927036d) (w 0x8fc030856d0066 0x19bc0ff83e30eaa 0x72c5ed83bf0cee 0x11dc23d84850906))) (q (q (w 0xb5430a861108f2 0x18b418383090152 0x6de26686190b2e 0x1dc43b0899f1419) (w 0x1234031841b03ff 0x7fc1cb42698762 0x2f40c241ff8762 0x8fc1848bcd01d2)) (q (w 0x742618adb111e 0x9a41d083a703fe 0xec41df83c3078e 0x18b4183823f0152) (w 0x6dc49786190b2e 0x18b4183888e817b 0x20fa134c6190b2e 0xc1c184823f0002))))) (q (q (q (q (w 0xe9c30c85970c5a 0xb54087427780c6 0x1b3a087c4930152 0x5340f681eb0456) (w 0x19a42f1808f0aee 0x132400e8b3f0ada 0x9a413b810f0d3e 0x5403180dd0742)) (q (w 0xc2411f80a905aa 0x43e05e81b70b2e 0x8fc0548b3f0309 0x8bc51b414d8b2e) (w 0x101c02884bd0aee 0x21143a78167055a 0xc2411f80530002 0x5342cb8619125e))) (q (q (w 0x1a0408780bd036e 0x18b4183888f0222 0x1a0408886190b2e 0x2f61d481f680a7) (w 0xb1c4c38ba70001 0x22408687c50192 0x8fc054883f08b6 0x165c31683070612)) (q (w 0x2ea444640018c32 0x1440b3883f0f02 0x2a400081b307c2 0x18b41838309047e) (w 0x613486190b2e 0xa2c000839b17b5 0x165c3168307017a 0x2a416a83090c32)))) (q (q (q (w 0xf0c1e381fe8003 0x14c14580bd0002 0x165c31683070d02 0x8fc05482d50c32) (w 0x194a000c1110612 0x6412e4053899e 0x223c59f888c8113 0x15b4341823f0152)) (q (w 0x26ec59840bd8cde 0xf0c05e410d911a 0x81c0c4410f8b2e 0xc34087855b0af2) (w 0xaec05482d50d06 0x165c30c862d0002 0xf8410381be821f 0xb5422584430aee))) (q (q (w 0x18b405480010576 0x18641e184a50b2e 0x295434187e6829b 0x5345b786ad0ada) (w 0x8fc05480010786 0x165c05e414d8c22 0x43205ec10f029a 0x32409584ef0786)) (q (w 0x226a087c28d0912 0xc34316412b8cee 0x4ae341812a829b 0x59e1a98207149d) (w 0xa3406480db0219 0x1dc2bc81ff08f6 0x72c11f80a9040e 0x1a0c49b81670742)))))) (q (q (q (q (q (w 0x262c30c8597017a 0x43605e85970742 0x8fc05483a1021d 0x4343088683017a) (w 0x53205ec683111e 0xaec05482d50c32 0x1a0c05e85970002 0x22fc49140018d02)) (q (w 0x2f619c86508153 0x43619b8b210ca1 0x14c2087c82b0db9 0xd24088414d82e2) (w 0x62630d82f482cf 0x14aa0d9c67310a9 0xa7c04341b789fa 0x3d4138408782f6))) (q (q (w 0x175c08841bf8c7e 0x24245c088528397 0x11c44eb41ed8366 0x164c170816883ef) (w 0xd5441e845100b6 0x1e6c0f6891d0702 0x1a0c428865b1002 0x6cc34388470a0e)) (q (w 0x16e2668a7708ee 0x1a1c42385550f35 0x1e6a02dc05b0366 0x16c4228599037e) (w 0x1a1c4238507109a 0x25d202dc7e10366 0x14040df416981d6 0x38e07181108367)))) (q (q (q (w 0x4420dfc4d913a5 0x133c29741ed8566 0x81e06788f883ff 0x84a098c1310d45) (w 0x442115c20f058e 0xb2c08841a98352 0x8fe1678110845f 0x44212ec2cd0221)) (q (w 0xd1c088426985fa 0x9de168811084e3 0x39a13fc2d30221 0x37408840e78576) (w 0x396072811081bb 0x442147c3050221 0x24a408841af835e 0xace17d8110852f))) (q (q (w 0x442157c2af0221 0x6c408842b18562 0xae615d830c8363 0x70a0ddc2bb0375) (w 0x25408841c38576 0xb1e4978110812b 0x28a2165c40d0221 0x108c08842cd8576)) (q (w 0xb464118110859f 0x442169c41b0221 0x36408841038206 0xb861d5811081b3) (w 0x225a141c2830221 0xaec5dc42e58576 0xa2e145811085d3 0x442175c6ed0221))))) (q (q (q (q (w 0x18c088417d82fa 0xbd64a8811080c7 0xc9213ec27d0221 0xaec10142f78576) (w 0xbe630b81108407 0xf9a0a7c14f0221 0xdc08842fb8576 0x7ae0f58110806f)) (q (w 0x44215dc2bb17ed 0x22fc09041118456 0x66e069819a8457 0x19540ca832d04ed) (w 0xc164ce8b8e85fb 0xc1e3f88a550f55 0xc264ce80db07f1 0xc3600d89e106e9))) (q (q (w 0x2c43aa84771151 0xc36186868708ee 0x1ed2192c6790e2d 0xf400e434194aa) (w 0x39c25684a70036 0x11dc30388a905d2 0xe4117403d93c2 0xc3c2fa80a504ae)) (q (w 0x129c43a847500ae 0x3f41e2896d0c1a 0x288a01cc68708d2 0x111c25540a586c2) (w 0x2ab407e810b027a 0x102428b84ca81fb 0x42c1ca84ad0276 0x6209dc0fd0c0e)))) (q (q (q (w 0x4f61e284ad141e 0x14e4343803902fd 0x22a44f0830d08d2 0x4f425184770912) (w 0x22a424480e70276 0xc3423b80fd0c36 0xf4548403993c2 0x2ec256801d0a2e)) (q (w 0xe44f080150516 0x132c22f80188073 0x14e41f0814b0bd6 0x128c028805708d2) (w 0x278423b83c5027a 0x1d5201ec6070072 0x267401e813b8d0e 0x36c07e803901b6))) (q (q (w 0x278418684770072 0x89201cc4770916 0x25740f483310b56 0xa8c16181a10346) (w 0x1f6c52a87b8807b 0x1eda01ec03d01a2 0xf601e879514da 0xf43fd83411209)) (q (w 0xf418388e8807b 0x34419c89d2807b 0xf43e1879f110a 0x29543fc403d90e6) (w 0xf43d988831206 0x3f617e8552807b 0x4a4360850d1631 0x1a3430182a903a2)))))))) (q (q (q (q (q (q (w 0x3f42df85bd05ba 0xf45df842b10e6 0x11dc074848d073a 0x133405680910a32) (w 0x13ac3eb87b311ea 0x2ec4fb88e50a7a 0xd8427489010c62 0x29cc48184ad0ff2)) (q (w 0x138400e81891106 0x6c01c84e706ea 0x2c8c05287e681fb 0x25c18a85cf113a) (w 0x1e414b8687046a 0xf45df801510ea 0x11dc074848d073a 0x62453984590a32))) (q (q (w 0x133427580ad0122 0x7425680bb13ee 0x139c00d837509c2 0xc3a00ac03909d2) (w 0x5404a80978d0e 0x3a4246839d007a 0xdd40c48a7308ee 0x133427580ad0036)) (q (w 0x7425680bb13ee 0xe427484e709c2 0x7ac0ca81f2802b 0x22143188693073a) (w 0x54443887b14c6 0x13a4266803d01fa 0x6241ba80ad09d6 0x27dc07483c914e6)))) (q (q (q (w 0x2ec00d848d073a 0x139c270801d095a 0x224a00ac4770072 0x741e480150d0e) (w 0x11dc01c84e709c2 0xf6c4b68074802b 0x2943f8403d890e 0xd841a1407591ce)) (q (w 0x1db402b87f3062a 0x209401e848d0752 0x13a447888f310fa 0x29cc23480150072) (w 0xef428c83c9095a 0x25623b8aad0c52 0x288c1b0853f0fc1 0x29429f8852814b))) (q (q (w 0x2f5447b407580ea 0x288c4fd835b06c6 0x221441e853d0c62 0x128443d87c30fca) (w 0x25c175407580ea 0x25e44388550ffe 0x220c3fc831110a1 0x1ed203ac09700ea)) (q (w 0x1eac3cf87b7014a 0x14401e887500ea 0x42c00b800d0082 0x13ac27484cd0926) (w 0x1a0423480150072 0x3a452d8a730856 0x18341de8519095a 0x25423b8aad0c52))))) (q (q (q (q (w 0x117c02b810a807b 0x12b400a803d0b9e 0x2ab431483bd0a32 0x1a1c294401588ee) (w 0xe427084e7002a 0x2aec48d849e802b 0xf61368ab48073 0x3ec1bf865d0071)) (q (w 0x14623180868083 0x44c348840f0e55 0x1a1c46d405781a6 0x16742ab40759136) (w 0x1572043c3a30b92 0x2fe204ac5a10362 0x9bc4c740978b3a 0x5840f940a584d6))) (q (q (w 0x14f42c0854f1296 0x3f6339888c815b 0x42e460891d0fd9 0x13ca094c5fd0ca1) (w 0xce40df413d883e 0xc8a0b0c9010297 0x5fe2798b6f0b8e 0x6263c982510ee9)) (q (w 0x6c63c7837b0f69 0x1f343c2837b0f51 0x7ae5e28534837f 0x62403081b10302) (w 0x116c0bf84e3037e 0x114420f846908d6 0xe9c1ef83d900c2 0x1f0a0c4c4cd0b3a)))) (q (q (q (w 0x189c4a588850296 0x285406481c11142 0x65427984790982 0x71c1e78987049a) (w 0x148c0c48493019e 0x13342aa87b88363 0x4920e0c793037f 0x1f6a112c535130a)) (q (w 0x7063e281c10ce6 0x5fa0a5c0c90295 0x16741d38a5f173e 0x5d4112422f94b6) (w 0x52c11787b5046b 0xe9c4fb80c90382 0x52e29184cd0b3a 0xc843e582350f4d))) (q (q (w 0x16741d381b10296 0x13a40a9414b899a 0x6c60ca8bf482a7 0x1ea40e383cf130e) (w 0x54c0c488db0f9a 0x296409241538296 0x6ec03c86870383 0x285401982550192)) (q (w 0x18243058b410aae 0x204c030859d074e 0xcc00e8396838f 0x64c2a089871362) (w 0xbcc4a58870846b 0x2a340dd8209040a 0x1e40e041bb832a 0x14dc05341c180c2)))))) (q (q (q (q (q (w 0x96c0e0807b0be2 0x2fc06481bb0aba 0x64c1cb8a850176 0xe9c2ce84691586) (w 0x8d41e784490d0e 0x204c33184e7038e 0x285203dc18902a6 0xe9c03b803105f6)) (q (w 0x2fe34387a0814f 0x54c40980a700f6 0x16ec05e407b8b3a 0x182446e85570c62) (w 0x11dc1d3897d124a 0x6c421340bd802a 0xba405e84bd09e6 0x236c4fb859d014e))) (q (q (w 0x543d487cd045e 0x2f20a9c14b00f6 0x157205dc9f70176 0x2ec202803b0bde) (w 0x54c1f1813d097a 0x5411788db0f9a 0x64c0a5807b13ee 0x13ca01dc59d074e)) (q (w 0x184403880871026 0xbdc50a8a6b0576 0xe9c01d800d0406 0x273c073400d8b3a) (w 0x1224248861108f6 0x362ce83a7001a 0x21c0388a690031 0x184423c82cd0732)))) (q (q (q (w 0x64c24485b50c5e 0xee006859d074e 0xb341cc845b05ad 0xe9c0c9847b0112) (w 0x116c131407b8b3a 0x5e411240878032 0x1dc41ec846b0ef6 0x32406d83970ede)) (q (w 0x13340c9807b142a 0x13bc272808709d6 0xe9c2ce800d0076 0x1ec053809680f7) (w 0xe9c006803b09ca 0xb841ff400d8b3a 0x6d43088089010e 0x64c0718981142a))) (q (q (w 0xe9c00680630b3a 0x1224234817e8077 0xfe41ff839907b2 0x18c2ce8193072e) (w 0x1ee01d83a7001a 0x21e04384630689 0x2261708611058d 0x2241d3808700f5)) (q (w 0x1ea203dc59d001a 0x5ac29a409783d6 0x1e145af8846814f 0x114404b80a70f9a) (w 0x285406486630076 0x10141a2846b099a 0x18c0c9859d0112 0x11e41d3800d0912))))) (q (q (q (w 0x17cc08840a780f6 0x15402f80a7012a 0x64c0448405068a 0x1ec23c8a1500c6) (w 0x1561d3859d001a 0x494566816b0f09 0xf7c0308451012e 0x324331803b00aa)) (q (w 0x11e424484cd142a 0x1ec202834508d6 0x3403181930112 0x1ed2006c3a70b3a) (w 0x1a3c342403b8d12 0x13fc07d882f133e 0x73401e405581a6 0xa5201ec0fb0b0a))) (w 0x2f3a02fc3ad0196 0x3dc29516c2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(2,21104029996758604189170456233704349749),(3,14647264289761727758386),(5,106115153993780),(6,229),(7,17047003262),(9,119860593524869),(10,1843415),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,17593863946245),(20,127556637491281),(23,3837377657284981891077),(27,76170222711481077169332276),(28,70126220505419381507285014),(29,1134986279256858657),(30,38387859348748908074704921),(31,32039854985043497856811029),(32,70126220505428727356121113),(33,3837314625581896466439),(36,123158255353952),(37,16980377696),(40,923344037020311688),(41,563017030140911676),(42,314466089639593440526574231573),(43,1182071540700742911100902374766373612128714758),(44,8560329699924936769672),(45,12953387048),(46,2576175538225075449395465035399212),(47,1012754941233068545756077727769),(49,13154541620),(52,16948995741288587545664319651470974980),(55,2576175536713881281387383289954380),(57,4021840612566875078672),(58,16912449632),(61,123615875086331373792002073),(62,74961592138865116760277112),(63,3837386691972967055367),(64,981893583572369541),(65,32038858770779428822024222),(67,127557980160135),(70,563007134804353069),(71,9298167939327006572692),(72,981902929958592674),(73,125351507066948),(76,2535563674272599466825920662413334),(78,2150158270771006118239077379776518),(79,269902968788186869195566759980),(80,16980410468),(81,12396648917279309037584),(82,61026586763311),(84,119988322846223092274110468),(86,299612623073407133235145809926),(87,232759022629158868273273552900),(88,118211594346631),(89,37782916828106973650526249),(90,1144052852139499615),(91,1148554258850832504),(95,1843224),(98,8275485590898055752009130818682912),(99,311992928684886119410523422742),(103,2072663),(106,4612154448317998604329),(107,108312969494662),(108,846777895552704564),(110,10000425012),(111,20605184110272963916698429520840228892),(112,14094147717),(113,10537312308),(114,10000310324),(115,702643465285042229),(117,14647012049144898576388),(126,17114513494),(128,391843407506776071),(129,869296436532379672),(130,8523265057949247488175),(133,8265105185166896586777),(134,563017027187785773),(135,17613609726801645568909298694829056021),(139,247725469846462489),(148,68726724984883),(149,2039932),(152,9777179714920376401947),(153,314470321470447071964445335577),(154,391843405828792327),(155,8080498149338322731155),(156,66195809909387146512580765),(157,123704857116804),(158,9298167940976811319452),(159,139103657705574),(160,105559626096665),(161,4575283464424686755886),(162,486445391383175204),(163,4095636594410358423596),(164,572024229395554366),(166,3579091739247529680913),(167,7932928714642998607924),(173,1035953266741813278),(174,31434395847454166983286789),(176,76171476761267483099504660),(177,8412152194057900466201),(179,106115556941876),(180,119988322805677499877629956),(185,32038674280817944810389520),(187,423386198426509337),(190,8560158537849188417588),(192,563003283292266521),(193,544992186539229222),(194,2039934),(195,36573806527539157284364295),(197,97927455969281793736343561),(205,238718270792998917),(207,572025878662856735),(210,10773132750418941878293),(211,2576128494387962280986937770975257),(212,95119098552372),(215,92919806599220),(217,4612163453320041848857),(219,436899747228942415),(220,119988322814696793961603095),(222,572013781216280623),(223,8154163511946989764633),(225,1026915284114505781),(228,572010485164277791),(229,846777896961876020),(231,4464575992130506661895),(234,262460819745340580137078677510),(235,436862909226819592),(236,727940178934492593807220351012),(239,995365343147057177),(242,631415919036265032420110344324),(243,4095636590562067726380),(244,544994935452770372),(246,12013690932),(247,13540410107939457957927),(249,468430992873914404),(251,4501446956782230888501),(252,171523084265777587851144282796035953565721),(253,9076816020391130185906),(255,563003286044237856),(259,8322375767),(261,53332421566486),(268,8560329705974398378119),(270,8523702366),(271,3874280177923510427670),(272,136352394887288),(276,1806001728584532012),(277,119988322814681399993368580),(278,1135012671562997812),(280,15089828501747556081668),(283,68726724976693),(285,102266259734690),(287,828760198978109492),(288,74357276821027540949966995),(289,81915763957768),(290,2039832),(292,490925348289355796),(295,9683596925539969813449526631342597677736429527044),(300,8523364137141049639047),(302,846777896961998900),(308,136901614297140),(312,106115557072948),(313,247727118711201797),(314,572017632124526614),(315,846774597487591476),(316,571987392601514009),(317,869298643609600052),(318,74356022284786945529905204),(319,846777896022474804),(320,549493036447866899),(321,4361203381411245748106015319760948),(322,12953026590),(326,14094540948),(327,106115288604724),(329,391842306719981593),(332,779210706197250184),(342,15503966423),(343,12282388532),(344,12550823988),(345,101717107875892),(348,864792845495894069),(356,436871705521192977),(357,81922609283100),(359,14429495348),(360,8117513257766230212660),(361,896305396288897076),(364,7181320242),(365,572008833883758630),(369,13540387581146570522690),(370,139103723774005),(371,127008962699430),(372,702644564997996597),(374,855785096552431766),(378,103366442246196),(379,120409677684789),(380,609124836751513567388557918260),(384,2679109),(386,9150575938799622209656),(388,8117490719426792824966),(393,572025878663061551),(395,441397847553171511),(396,127008023117960),(397,37782953708079925550268453),(398,9683608126280673479743481142049248843134893465606),(402,9076766472547482501255),(403,860288146155643045),(404,136352394870904),(405,631423775873361286408464285858),(410,8560329707622524969126),(414,1040449724644516002),(415,37480611392548597035008028),(421,119688342092277903713206338),(422,869298643609600157),(424,1026887242540720158),(436,436899747228540953),(438,14499438108649850052614),(443,138554371768461),(448,572010484358963225),(449,106115154288692),(450,2072696),(451,468429893160902701),(453,80273342496835),(457,139653010940109),(458,887298196832829572),(459,896305396087570564),(461,124804368744580),(463,178125984538628),(471,70126220757662195010773079),(475,1468220762757849094),(476,1468229558850871302),(477,572025875709927444),(485,631419243840500862888850063522),(486,906210194384796718875747663942),(488,125908847050900),(490,468430991934496847),(494,13503588686185123004494),(498,1032316),(502,3837386691975785865248),(505,563003284902903825),(506,15053020595190753755202),(508,923326993851793540),(509,584377824726676274136057512110),(510,468430991934283783),(511,932334193106534532),(513,563003286043729945),(514,986377388634980484),(519,53332622811168),(521,98531513050719486512644174),(522,68727664648261),(532,4686036001857030864941),(535,17614360255194815450199050153248342034),(536,69827377635407),(537,563017030140936269),(538,69827377619015),(540,38387453479846891496267846),(542,968383332164452484),(543,2576175536713881254364135654137900),(544,8560325195776425787526),(550,968375087236694163),(553,262474421747429417079835713561),(558,178125984538633),(566,727940178971566247381821734952),(575,968374535534575763),(576,9076816019291618295955),(592,7181353014),(599,8322211907),(600,544994935452770340),(602,441403896880578610),(603,1801492083522560018),(604,224305472905220),(610,3984965149812410785837),(616,463922444504342535),(622,262472305979671133941301526556),(645,50033617788953),(650,15436906723),(656,1144037465621504206),(675,8389484636),(676,69827377741871),(677,16712122552),(678,722988418740655753939327975428),(682,572010485164269593),(696,274854729019115366590001463342),(701,563007134804615245),(702,571983915489803958286568579094),(708,38387896273771601955930159),(711,29139474259987),(724,262474118076930293647676858374),(729,27204004155144888637243396),(731,9298194966416557285481),(748,8560158545545971155108),(755,1010197459362812227416389943362),(756,572025875844210733),(791,14765236371),(794,563003834994483255),(797,968325049323036694),(798,9297731038475702411289),(799,51682885181459),(805,69827377856572),(812,139103656788064),(815,13503588675189469765710),(818,572017632124198943),(829,139627533044989960),(838,571987391796207641),(840,1787965337157812228),(842,1751958533056086060),(843,69827377872990),(844,1823994134176776196),(846,1842008532686258180),(850,144296838723706290810476723457673614475268),(852,468430992672694351),(854,140202431144134),(855,468429892825489444),(856,8486529217774857560160),(857,1010196854899879905402200621122),(858,572010484828921880),(863,30830818381368988665061396),(864,262470492037476332793191841836),(865,1026879545892315177),(866,3219739),(873,2072606),(874,252559716987521837668862312452),(875,3350823),(876,1769972931565568044),(877,262462330902642123870004674578),(878,1783483730447679532),(880,1819512527466643500),(881,1842030525603495980),(885,572025878662602781),(887,2072643),(888,14352044320389790793794),(894,9150242661430939549736),(895,127558449938628),(896,9371914363979785339006),(897,454893802491289620),(900,31435797894589808457883654),(902,3350847),(903,69825297080375),(906,3252549),(907,135254360244374),(910,4464575992129231691817),(912,3252551),(913,3318087),(915,14942340130748496445506),(916,1787978535861379090),(917,14610298737421724516418),(919,1837518131762454546),(920,3911173669917072728105),(927,14429167637),(933,80273342496875),(937,1026900988382969956),(938,105562915258500),(939,1134987379439861884),(941,1143994578694602878),(943,468430992873545735),(944,963850593599782998),(947,819735405523927094),(950,1035908187637710950),(951,80273342496792),(952,1008886589873487968),(956,572008833413799958),(957,657604719426961424),(959,32039854985043497856811012),(961,3984965149811403989012),(965,68723436593188),(971,454892702778163205),(989,3837386660635610390535),(996,3984965149812410720297),(1002,572024229798355023),(1006,262470492332655769768214151186),(1007,563003285842878496),(1013,80273342496798),(1019,554003234286264358),(1023,463901001746030614),(1025,3800452665381587591199),(1027,391843405828882440),(1029,2804215865172004241414),(1031,454896551404675113),(1032,3837377668281373466665),(1034,1117012568181407864),(1036,127558852304982),(1040,1035953269560516713),(1051,69824827285535),(1076,468430992672546863),(1081,1491011),(1088,121509860581509),(1092,139102315380893),(1108,14765670533),(1112,1012666085185398941849200246788),(1113,4612172464368527310884),(1115,1116972980930379896),(1117,2150190453584585897409895756611588),(1119,14647012062339038109700),(1137,572025877991931983),(1142,563017030409093165),(1149,14462814841979846115358),(1155,463924093772251215),(1156,69827377741886),(1157,572025878461472799),(1160,436896997308620825),(1161,140202162667727),(1162,572025878662799391),(1163,563003286044123168),(1164,70126220757660545743331415),(1166,572010482681241625),(1167,51682885394454),(1169,34088551882774),(1171,69827377725500),(1173,5839020087),(1176,495453140528439366),(1181,101708449775640),(1183,101712878960664),(1184,572025879535558743),(1185,9076626847213796114495),(1186,563000534513369133),(1189,30240126828564),(1190,4058752127208975163439),(1191,3837377660034230853670),(1194,14765711508),(1196,1044943978355630216),(1197,139102315061396),(1198,32989040254996),(1201,13758603411),(1203,69825498669118),(1210,238707824627228694),(1212,869295894495019144),(1213,572025878662783005),(1214,135254830145686),(1216,13758603412),(1219,15504023716),(1222,32989040255012),(1223,34088551882790),(1224,436878302859436054),(1230,14765236357),(1231,4685909891719534927897),(1235,119687567288493311217205314),(1236,69827377856604),(1241,454896551270432809),(1244,3800308532600386084889),(1246,69825297104947),(1248,391858252256043033),(1249,31435797993665150559920133),(1250,544991084745760809),(1253,30240126844950),(1256,16711860310),(1258,69825498636355),(1260,127007553274052),(1261,14430011540),(1263,4058752127208035762198),(1265,114362498031749),(1266,69826371084375),(1267,118210789040275),(1268,9150553435095270719608),(1269,67074706038837),(1270,572017631654305817),(1271,247715573772001300),(1272,2576128491667288936085707345477676),(1273,314470321470415540720478142508),(1275,15369691284),(1276,572025877991710751),(1278,609136323133165828765366542398),(1280,463926291520200745),(1283,9408708773487305965734),(1286,127558852305022),(1288,127008761372838),(1293,3910970979345934680080),(1295,1026887239990681641),(1297,69827377872958),(1298,572025877991768095),(1301,436899747496984607),(1302,16980295872),(1303,468430990592106537),(1304,572008833413799961),(1305,342311506240749574),(1309,34088551653395),(1311,572010485097168925),(1313,144296838723706290810587421937615168020501),(1315,544994385696464934),(1316,1108003719927685270),(1317,279253417023758361),(1318,139102650605716),(1322,571987392802840601),(1323,1108007568553951367),(1327,16980304077),(1329,8486529194685113376822),(1336,262463237744553761983627837444),(1337,17114521807),(1338,69825297080351),(1339,15369732311),(1342,968383331761438748),(1343,15503909014),(1345,279253416822431769),(1347,32038784983802034472189980),(1351,9076622340864584368191),(1353,19948751844240868136501252),(1358,6571768138067424754081498210271257),(1360,68725651243067),(1363,69827176046639),(1364,752158319288533062),(1365,1008926177124515936),(1367,53332152967199),(1369,262474421489161483201370275844),(1373,423386197419933718),(1374,454892702778335252),(1375,8523251547150365376678),(1378,32039854998555396720312336),(1379,486445941273698372),(1381,1148526767771533336),(1384,727940178971584252433408524294),(1385,9298127387684947132540),(1390,391847256133115929),(1392,16980426854),(1393,563017029805056045),(1394,572004986935042073),(1395,184664628830322705),(1399,572025878663061566),(1400,68726725247027),(1405,1144053406526062688),(1407,7932987261437885997188),(1416,144128933447737351),(1421,869299743725289634),(1432,391843406298685460),(1433,58337681405931764137042065),(1435,572013783364001814),(1436,572024227046481959),(1438,15503843494),(1439,70126220505421030774726681),(1441,3837386691973973352455),(1442,171519926963817816548030520643245450666006),(1445,123615875086315979421130761),(1446,37480611392548597034950684),(1447,37480611401557445557133340),(1449,436871705521209361),(1457,9408884439714383716527),(1458,562979093835259945),(1459,9371981942711529709673),(1461,32989308690452),(1462,1035953266741813272),(1467,16979828883),(1469,572010484829118496),(1470,4095636590559383044100),(1471,139094730743833),(1473,2072600),(1476,1139547059999326328),(1480,8275532635339816171544027934752785),(1481,423386197420032007),(1483,238713322386694149),(1484,8522967767039405907993),(1485,69825095983126),(1486,571987392802971689),(1487,16980336836),(1488,15503483006),(1489,950363987329343654),(1491,3579060193705750372372),(1494,5838921751),(1495,3910970979345800421392),(1498,106115154387107),(1505,1008876141962518583),(1509,105561639804983),(1511,15089733919008555704326),(1515,15503482966),(1516,2150170653798176453410861072367660),(1518,13154099221),(1521,67625804152854),(1523,4612140932571314167849),(1524,1144031959606591520),(1526,3800484196078147936288),(1527,1143983581094486041),(1530,562979092895604761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2727481 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9d2044c50b08a5 0x16c41f409589fe 0x126c07d836480b7 0x15c42f384710e1a) (w 0x29e27c81fe812f 0x75205dc50714e9 0x144c1fa40bd809e 0x97c3fb40cb8a1a)) (q (w 0x17f44a24111954e 0x54e12584c48297 0x263a0b5c69d0971 0x10e20bfc35f1672) (w 0x62621885d10a1e 0x1ea2018c03113b5 0x28943db4193833e 0x540c9419f8f6a))) (q (q (w 0x1ed41aa819f0f4e 0xdcc3db87950cfa 0x233a0cfc7a10327 0x85402d40fd81fa) (w 0x6d60b3827e8363 0x16a0ddc21100b5 0x3fc55d41c192f2 0x71e00688d081ff)) (q (w 0x51a0f5c00d0d61 0x10540f441ff8876 0x343f842038b7a 0x84600a88dc840b) (w 0xfd210ac0cf10ed 0x104427e89a700be 0x194c31986570a5e 0x13640ba805b0a6a)))) (q (q (q (w 0x89600a877080bf 0x2032117ca0102c5 0x203211ac3950d0e 0x9361ca88350cfa) (w 0x9462bf88191041 0x1a7212acbd70729 0x4941fa80ed0056 0x1d6c053c0a70246)) (q (w 0xfec0bc86730856 0x1e41eb807f0ef6 0x1d9c10782a300c2 0x1d2c0be85d9053a) (w 0x8cc0c780d70716 0x169c11a87710eda 0x16ec2de880d072a 0x7cc1178ac700b6))) (q (q (w 0x94412a876d0a7a 0x1dc41ca839d049a 0x20320bec753046a 0x20c4117c3950d06) (w 0xe543cc839502fa 0x1bc471843e82fb 0x9363cc83948467 0x16f42ff82331741)) (q (w 0x1f242a888250496 0x8ce0ce871d1022 0x92e0648ba70595 0xcb40b3805f003d) (w 0x2c3b3824b04ee 0x22dc06787570466 0xe741c5874b0d06 0x1d4c1ca819101ae))))) (q (q (q (q (w 0x5f411a8771049a 0x7e1ca880d03e2 0x1e407d81d70ef5 0x2ed4107876700c2) (w 0x63c06b829d0b4e 0x7c02d824d072a 0x203411a877102fa 0x19bc418401f872a)) (q (w 0x15fc41c8a0d1042 0x2cfc1d7880880bf 0x22dc410858700b6 0x7c2bf805f045e) (w 0xe543a9817d049a 0x7e1d382350ee2 0x276a02fc629151d 0x19f43ab40d78192))) (q (q (w 0x169c02d417d8eaa 0x4e611c81388323 0xa0a0ebc2af05f1 0x174c4a6422f803e) (w 0x30606082408467 0x27a11ac5ad0ae1 0xe343bf409f8b56 0xfe1c6803e8473)) (q (w 0xf32088c2650221 0xecc0c442418b02 0x61e29e81868313 0x352125c3ef087d) (w 0x169402d40b38166 0x956148805a849b 0x16a0d5c1ab00b5 0xa2402d41a98352)))) (q (q (q (w 0x96e14d805a84af 0x16a12fc29d00b5 0xc0c02d42638b2a 0x9b6185805a84cb) (w 0x16a13ac2ff00b5 0x1e402d4277851e 0x1c6038805a80f3 0x16a0d7c1af00b5)) (q (w 0x76c02d427f8566 0x7760ee805a83b7 0x16a0f1c1e300b5 0x1dc02d41ad835a) (w 0x826104805a80ef 0x16a0f0c1e100b5 0x84c02d420d841a 0x16e107805a8427))) (q (q (w 0x28aa0f8c1f10571 0x97c109420f899e 0xa260f185788507 0x90e00f824313b5) (w 0xa2e0c8807912b1 0x5e41ef80610485 0x2aac3b7828b0ef6 0xe5c00f81910dfe)) (q (w 0x90e1ff840507f2 0x1d52147c5d30b11 0xa5645b82918d06 0x15a214bc00d0ea5) (w 0xa5a052c0a503a2 0x189c14442978b0e 0x28341cb85728513 0xa6e3ad839b0bba)))))) (q (q (q (q (q (w 0x1c5403587370145 0x1c743dd839f1016 0x14bc27a82ad0eda 0x2cc0ce85bd0c9a) (w 0x2e5c006875301aa 0x22dc0be876f052e 0xedc12040a38522 0x2b438f8763014e)) (q (w 0x3dc1b683f307da 0x1d9c09281230ef6 0x9d403080790a7a 0x1d4c106805b0eda) (w 0x6340c782511032 0xe2c121800d0322 0x5f43b784930e96 0x28c12f8291116e))) (q (q (w 0x29e326854e8147 0x63616182c50c02 0x8040fe808d175d 0x8060ed834c831f) (w 0x1d54051816f0fd5 0x98c14d40a38ede 0x28e051822484a3 0xafc38486030085)) (q (w 0x1d2c0d987ea8087 0x28c3b0817d0ede 0x20a051c13b0ee2 0x187c128413b8776) (w 0x1554339875a844b 0x543b8822f0ede 0x1d543f5817d0146 0x896112875a845f)))) (q (q (q (w 0x8bc3b088370fd5 0xa24116839684a3 0x9443b3800b04fe 0x16043b68225045b) (w 0x191c1cd857f052e 0x94614a80a302fa 0x5f4323839b0459 0x89413182950146)) (q (w 0xa4611c854c845b 0x1d9c14bc00b0ea9 0x9414ec8070537 0x1d843b780a3034a) (w 0xa720d2c295045e 0x6940f9818b007e 0x1bc436687110522 0x28c3a5838b0e4e))) (q (q (w 0x18c4101853d0852 0x944116876d0312 0xa54117876102fa 0x3ec36d41a58ede) (w 0x174c24d89090c7e 0x11c44f285090c0a 0x1d2c3188429034a 0x8b43b6853d0146)) (q (w 0x1d840be876f04a2 0x142c3f541a5845e 0xa463b7822f0ec2 0x1dc40bc8203085d) (w 0xec4145877b0dfe 0x17f430182ab1382 0xa440c8801f0e96 0xa540be822d0eda))))) (q (q (q (q (w 0x1dbc117876101f6 0xfcc01f831c853b 0x1dec3b881791662 0xec41d9828b0dfe) (w 0x28c00f874b0716 0x7441fe82910322 0x1db407d829d05be 0x5f43b78251045a)) (q (w 0x90200fc22f0ec2 0x127c21d820305c6 0x3ec00f89df17c6 0x694148874b0716) (w 0x1dbc128822d0eda 0xa54117876102fa 0x7e14a80a30536 0x1d9c14a80a3052d))) (q (q (w 0x6963398754807f 0x10cc3878437012d 0x2bbc1898941133e 0x8b641b863109fe) (w 0x1d6c01e8b990ed9 0xa541178761034a 0x102148c76f003e 0x1dbc11787610b26)) (q (w 0x54c54340418eda 0x10544d4864b09b6 0x2a720a9c6310b7a 0x16fc04681990e22) (w 0x143c0a989f10de2 0xd6402089e50d2e 0x1d6c01e829106be 0x94400f803f034a)))) (q (q (q (w 0x5f4051874b0716 0x1dbc14a822f0ec2 0xda00fc00d0ea6 0x6440d8403f84ee) (w 0x94161404184be 0x8ba046c0d30242 0xce0198209089a 0x2c6a051c2750505)) (q (w 0x9d40dd8abf0356 0x78c13a8a0682a7 0x66613a82ee82fb 0x272a0d2c0e30369) (w 0x17fc07d89c10ac6 0x6d606787b48357 0xbcc1aa861313f9 0x78c2be80e905da))) (q (q (w 0xbc0b542098c4e 0x134090402f8b0e 0x18c3b84047808e 0x7ec048404d859e) (w 0x1dc438b8515056e 0xe8457f833d0952 0x2c4314881d0752 0x22044ce416b88ee)) (q (w 0x1ab427281e483f7 0x223a0f2ca7303f6 0x98c02c422f8ce6 0x1360b5804c80b3) (w 0x70c11d82b502a5 0x84c0dd825504ae 0x18b20a9c26303c6 0x34026424d849a))))))) (q (q (q (q (q (q (w 0x932026c4770162 0xbdc043425184ca 0xc601a8030810f 0x94201ac8890f99) (w 0xc9c10942518c3a 0x10a12ac2ed05e6 0x98c1094043833a 0x161c4a7425783c6)) (q (w 0xa0e36c88fa84cb 0xcaa148c33116d5 0x9540dd42978c46 0x1a5c4348bd88377) (w 0x14f44f986611262 0x6842a742558c62 0x13fc268429b8b7e 0x153c15e8654853b))) (q (q (w 0x75a154c5ff0bf6 0x75e138827b03b6 0x1c40c881e10145 0x3fe28080fe83b7) (w 0x50e0a182a51579 0x27ba138c00d11d1 0x7bc120427b82de 0x7a0f7c1831262)) (q (w 0x4e00e80190026 0x9fc0f08109029d 0x7625984b48033 0xb5443981b9023d) (w 0x9e01381f2829f 0x6e63fd816f0f69 0x84a0f0c25b1665 0x96c03c81e10402)))) (q (q (q (w 0x2d2c09241f384ea 0x93c13d4201823e 0x222109c2a31506 0x184c1444241881e) (w 0x1dc112424f82fa 0x334034422580e2 0x3cc08b80230246 0x1a60b7827b1496)) (q (w 0x7d44a5427b8546 0x22141b9889a83eb 0xace1988aa08557 0x7a115c22b0db9) (w 0x4600d8011002e 0x5e3ec89910f69 0x6e26e89450d81 0x79421e89630121))) (q (q (w 0xad60088a7303f6 0x23a15cc8bf1395 0xad416881ed0902 0x129428a843d05a6) (w 0x23e00682cf14ae 0x27e10d809f046d 0x1e8200bc01711b5 0x5c33987c50302)) (q (w 0x25f425280e9056a 0x8bc33584770c42 0x1884156808e802f 0x19ea047c01108ee) (w 0x19ac047421b81e6 0x15a00bc015002e 0x49409180cd01e2 0x196c1f2405782de))))) (q (q (q (q (w 0x3c633987a0811f 0xf8a15dc3c313b1 0x32409280610322 0x14cc26684510922) (w 0xe8407884f50a5e 0x5c28f851d0026 0x1f3c5f68ac4857f 0x133c3e387d314fa)) (q (w 0x12ac15a808f0302 0x32408f82c901d2 0x14cc2668a770922 0x13d423b86210a5e) (w 0xe8415f80f10816 0x5c28f851d0026 0xc242328324811f 0xe8427782b51302))) (q (q (w 0x5e40b787b90eee 0x1474009862102ea 0x7a15ac0110a3e 0x38c09e843d064a) (w 0xe84146848900c6 0xad404782cf14be 0x146c23b862101e2 0x5c28f851d0026)) (q (w 0x5c28d822f0022 0x252c5a6895c802f 0x1dcc0b8879480c7 0x24ec3cf819303c2) (w 0x17c4de408f8f42 0x1994360405f8542 0x2d3c16140f193e6 0x1454060413d8582)))) (q (q (q (w 0x292452f8a770026 0x30623b82e901ce 0x79418289811029 0x4423b80b71226) (w 0x39e52a87e6816f 0x1224454833d0181 0x44314847712aa 0x49e093815e8183)) (q (w 0x292425484c71029 0x24044bd822082bf 0x7863eb88d90cfa 0xa3627784e50025) (w 0xad619883370db9 0x13bc00942bf917e 0x4405b8a7303ca 0x1fe452a89030027))) (q (q (w 0x1f205bc1e10f66 0x11dc1fb839303f6 0x10041de808080fb 0x7960fd80770752) (w 0xa540af80db08fd 0x11dc03e81e513d2 0x220c314867303b6 0x2de44c81e1016e)) (q (w 0x18a40608a491711 0x1ecc07480f31106 0x278c4f441e188ee 0x138c5c480911492) (w 0x1ffc44186290182 0x1e34235831911de 0x78408d806100d6 0x5d423b80b70ff2)))))) (q (q (q (q (q (w 0x297c3d980d111b2 0x3440b080110fae 0x58646c87b30fae 0x7ec182847f0529) (w 0x25f4524815f0a42 0x11dc058807d0c52 0xf6c030811a80fb 0x7ec1d483bd08b6)) (q (w 0x220c03e80e913d2 0x240c3fc816f14aa 0x58446c87b30026 0x1e2c45d81fc8237) (w 0x184477853d0536 0xf6404082bb0afe 0xea420083bd08b6 0x220c03e89e903f6))) (q (q (w 0x24040ce87f914aa 0x4c1c288e51206 0x34c45a88f5001a 0x1ecc0b0811b019a) (w 0x4411d4013816e 0x2de008834c80fb 0x2c6a048c0110121 0x4419e411b8022)) (q (w 0x58600883ca82bf 0x7ca0f0c0110879 0x4402c41f38022 0x54e008815280b3) (w 0x75a0fdc0110485 0x4414b41d78022 0x4e00a80128023 0x8ee15089431379)))) (q (q (q (w 0x1b02121c9150ff1 0x12040484295882e 0x39c44e4297856e 0x934438826d127e) (w 0x4c341861b04a2 0x18bc4b1829681cf 0x1f14070801f13ce 0x7c40ce80b117ea)) (q (w 0x11dc31685151122 0x168c30d8001001a 0x4c073812b0d06 0x4c3378013048a) (w 0x24242a480828027 0x2d12070c5090a16 0x93a073c0fb0546 0x8940a9412b84c6))) (q (q (w 0x5f415b81f184ea 0x19b4480417d8cb6 0x6b40b042259132 0x4e609c807c82c3) (w 0x240a0d6c1791621 0x4c4658225106e 0x13542de82a8844b 0x140410f80890936)) (q (w 0x8940b780f5023e 0x1ecc47a800d11ca 0x4c46588ef0ff2 0x87e1c289008113) (w 0x14043d984030fad 0x4c10f88cb0ff2 0x5ec1298298844b 0x19c0d8878d0386))))) (q (q (q (q (w 0x84069811d00c2 0x18fc11289171566 0x3d447a89110a16 0x1fe428087b302de) (w 0x232c477825f0322 0x220c10f889904ea 0x22600680130112 0x2ec4f9833711d9)) (q (w 0x88208ec6311282 0x1fe43d9888314aa 0x94c0a841b19132 0xa3405b811b0186) (w 0x41455f82f301b6 0x1bf437582b70fae 0x2cf4106890300ee 0x189c0f1867304ae))) (q (q (w 0xb9448081b104ea 0x22640c8825f0112 0x2263fc80131196 0x240c59b891707e9) (w 0x240403d86730fbe 0x23d445a88ef0cfa 0x1ecc0b780f51132 0x4c46587f90a02)) (q (w 0x178409c40b78112 0x205404283770bee 0x5ec028842b0156 0x1e341fa846b053e) (w 0x48c573807b00c2 0x1f7c3eb800d122e 0x6c433989030dd6 0x2dc17285931202)))) (q (q (q (w 0x22d40b785010112 0x1fe407a889911ea 0x1463d980131196 0x2264028868711b1) (w 0x2160f1891880a3 0xaca044c0df0a5d 0x82c55940ab899e 0xa8c07d899f011a)) (q (w 0x7a05bc4ff0c7e 0x127a03bc07700e2 0x18fc55940c38226 0x195a06fc4d50a4e) (w 0x2742082c8b3057a 0x2aea09cc0510026 0x4ce27f80950266 0x2274128887101f6))) (q (q (w 0x19bc341888f1126 0x1a0409c80510002 0x1a0c449415180a2 0x202a0bdc0510002) (w 0x1104030812301f2 0x245c2a8839d010e 0x6742d180010026 0x224429e81510b06)) (q (w 0x19dc44d817b001a 0x1a0c340888f09fe 0x223c0a0813900a2 0x602886830d02) (w 0x1e84000818500a1 0x1eaa000c0510d06 0x15435f4013801a 0x1b742d482b880a3)))))))) (q (q (q (q (q (q (q (w 0x1b1a02ac2d510e6 0x13e4491812f117e 0x18e43878359063e 0xac48e82d510e6) (w 0xb0406680d1131a 0x4fc478402b8546 0xa445ee82b2810f 0x1b7414180a8825f)) (q (w 0x2a615182b3128a 0x8aa09cc67f1119 0x2f42b4413f8522 0x4e446640bd8ace) (w 0x4a609482c08273 0x20c48481ff1445 0x5540ab89088283 0x221a0a8c1250242))) (q (q (w 0x9620aac877002e 0x83401982190c26 0x98c12f82750146 0x5c462403383c6) (w 0x5c46640a391e6 0x2144424157920a 0x5ee249808700a2 0x1ca425b83ef0cbd)) (q (w 0x10c41378234830b 0x10cc34b8909099e 0x18c428385550702 0x70e3ee831a8363) (w 0x7fe19b85bf0c95 0x8363b2834b07b9 0x8661dd82910281 0x87e2d6894111a9)))) (q (q (q (w 0x1ff2110c9d51145 0x2232112c7ed002e 0x2372115c89d002e 0x234a122c8c1002e) (w 0xc5a126c8eb0366 0x93e51d89670b66 0x290a128c3310055 0x70c04f42538546)) (q (w 0x1e2c11b82b3099e 0xd8c511409f854a 0x5c47e41c38ba6 0x5c45e4237918e) (w 0x33c46d4257913e 0x85610a888484b3 0x4a2136ca2d1135 0x69a094c3370492))) (q (q (w 0x69e00081cd148e 0x91e4ae82471295 0x134c06589f30d2d 0x18c432586530b7a) (w 0x14f414d40cb8672 0x9ac1338a228493 0x18c40008aa704ca 0x9be32c88f084d7)) (q (w 0xa0e152832f0581 0x7c209cc1391181 0x29343ed41f1889a 0x5c57d428d919e) (w 0x230a14bc1570272 0x16a14cc8e9002e 0x2b84478405b80f2 0xa7e33e888c80f3))))) (q (q (q (q (w 0x1552142c2850fcd 0x3a4142816f0c76 0xa1603c829f14fe 0x13d44428a310ff5) (w 0x233444d82ad0066 0x1fba142c079050a 0xade52a82a9802a 0x54447803310f1)) (q (w 0xa1409c82b700f2 0x55413d8224850b 0x3f41158033052e 0x14ba13dc2850146) (w 0x3a427a811f0e7e 0x162142ca7f055a 0x227c1e189e700ee 0x9ec15bc8731156))) (q (q (w 0x71417387f084f7 0x1da15cca551396 0x226a0a9c153089a 0x5ec15dc2590d0e) (w 0x5ee249808704c6 0x65401d825b00b5 0x39c33a898d04b2 0x13c091849f02b2)) (q (w 0x71413386d5026a 0x2b7406980cd1396 0x12bc10386bf01f6 0x21c0bd890504c6) (w 0x9ec067889b0926 0x2d8c0b089868077 0x9d40be8ba30a82 0xec10a82ab03c6)))) (q (q (q (w 0x5ec48282631136 0x9ec0678493010e 0x22a40ef87f28077 0x256c3dc405b88ee) (w 0xa34073ca5508ee 0x124c12380c901a2 0x1f920b0c03b002e 0x18402c887902de)) (q (w 0x3a400a811f0242 0x57c3e1405994fe 0x32406889db12b6 0x6620cac47700b2) (w 0x65403c411b8236 0x18f40ab416182c2 0x46c44d41958926 0x22140f182890c26))) (q (q (w 0x58413183c3032a 0xec11e80790c4a 0x21c172829e80f3 0x1fea0b0c0790237) (w 0x13c091849f02b2 0x3344e586d5026a 0x1afc07d8add01a6 0x13e46688b9042e)) (q (w 0x5f40088b6300f9 0x226c0f1826304ea 0x5ec482804f042a 0x1e40438161119a) (w 0x26ca008c03b047a 0xae410e870f067e 0xaa407484f51322 0x2e741518a7f055a)))))) (q (q (q (q (q (w 0xee0088ae114aa 0xa5c00b8bef0509 0xec2498017113a 0x344073403b95c2) (w 0x13e01d82470192 0x252c06480d10519 0x4401d8197009e 0x30201dc0170926)) (q (w 0x7c2aa8b77099a 0x11dc02d80b10fe6 0x13e01d887d04de 0xd202dcb7f0509) (w 0x21e4154815f12ea 0x29fc00a80e900b6 0xd601d804f08ee 0x1c040188b9f0101))) (q (q (w 0xf0c00b8a7f02be 0x124c01a80a302aa 0x11444f140318076 0x1fec5a983810f1e) (w 0x540748ad311b6 0x124c0ab83c314fe 0xc44788195110a 0xd608d80318022)) (q (w 0x267c0cd8b7d0129 0x18fc151810101f6 0x9840b9403b89fe 0x2af413282a5137a) (w 0x3448c88e7038a 0x447c82c90b26 0x137a027c8cd09fe 0x2e6c297840f0e9a)))) (q (q (q (w 0x19408a8119179e 0x7140ce858703fa 0x164c006891911ce 0xec10a804f01a2) (w 0x22e4043801109fe 0xd40008031119a 0x272c0fa88068023 0x1a1c12c403b81f6)) (q (w 0xd4466889b0022 0x29c2008c3e50062 0x91c07b80ed04e6 0x3444c881750506) (w 0x93a018c2d510e6 0xa8c4ae8063027a 0xc601882d510e6 0xc412982bd0055))) (q (q (w 0x1fc05681a10346 0xb5443985810a7a 0xae00082a3037a 0x892018ca550fe2) (w 0x2b40d080a50426 0x9c413981870a7a 0x157c0188b6717de 0xc616a88730002)) (q (w 0x68c1cf83010825 0x238425881e90b02 0xfc41f585ad0b5e 0x5c00680310b56) (w 0x6fc06040318002 0x135c39540358f86 0x5d451f855502d2 0x5d41f689c30da6))))) (q (q (q (q (w 0x28429e85810942 0xe02027c001001a 0x1dc36981e10052 0x13c01a8b7703ca) (w 0x1bbc00880310322 0xc633e822a8053 0xa6067829f0052 0x28bc07981a70449)) (q (w 0x406785850ffe 0x4441528a1a806b 0xbc1c382c9157a 0x51420b87091466) (w 0x280429e87bb0b1e 0x3405089c5033a 0xa401a84a10b0a 0xc400080cf0022))) (q (q (w 0x540254029819e 0xd606781388063 0x17441db40318062 0x1b8439180bd15a2) (w 0x60a025c6d90da2 0x11e0238121008a 0xc2027c04b0ebe 0x5c10840298052)) (q (w 0xec455481ba8063 0x49425580610322 0x3444c8817501d2 0x2b4c11d405b8c52) (w 0x224266801d133a 0xfb43fd80b50aaa 0x18a402d87d90372 0x14f4015888504ea)))) (q (q (q (w 0x226c00685b711ce 0x196c47c88b90abe 0x11dc24980010022 0x4440a1401d8052) (w 0x51420b802f1466 0x67450087bb0b1e 0x742c2800d11ce 0xa400080111172)) (q (w 0x1fec0dc8240803b 0x233427f802b91f2 0x1d40088029003a 0x1404015401d8052) (w 0x4400e81570ff6 0x19d444d40118052 0x74482801111b6 0x1144e540118052))) (q (q (w 0xa4402a813f117e 0x1a00ec95d056a 0x740018797030a 0xad436c82290ec6) (w 0x257415183bb0522 0xadc3fa863102fe 0x1643f640038022 0x1fb2001c0030fe6)) (q (w 0x181429d87f31422 0x1d8c4e581c5030a 0x1b6411486dd01ee 0xa8c06687f500aa) (w 0x18c40bf82510bd2 0xe008800301a6 0x1fb43f380330fc9 0xadc0d880030fe6))))))) (q (q (q (q (q (q (w 0xa4409d40038022 0x10d40618b7a800f 0x2ac04b401d89fe 0x10cc003801d046a) (w 0x13fc18989411212 0x275410f81b300a2 0x4431885230006 0x1f6c00b87ca8007)) (q (w 0x1a400182248053 0x7c2015c2b70546 0xbe13a81e305ce 0x233c022c00d02f9) (w 0x8ac0158155005e 0x2a2015c0030146 0x48c28085270a8e 0x99c36a81351726))) (q (q (w 0x3ec06980cd1396 0xa8c35f892b15ba 0x1f9c02287e4805f 0xac3f9802f0ffa) (w 0x4aa022c0110006 0x225443f88fd0762 0x1140d9824d1222 0xac0088523005e)) (q (w 0x1b409f40038006 0x160429e879700fe 0xa8c0de82d510e6 0x5e410280010bd2) (w 0x1a5436e86a1029e 0x245416a887304a6 0x9442f482a3037a 0x1a92015c9150fea)))) (q (q (q (w 0x160429e8797014a 0x3b407e801704e2 0x25741238291018e 0x8dc16a88730546) (w 0x1cba017c0010056 0x2a45e78635099e 0xa6c052807f04a6 0x27dc1388b670a7a)) (q (w 0x34c06680fd002e 0xa8c2af802f0192 0xac11b82d510e6 0x3414c402f8002) (w 0x94c19b898d0342 0x2a0c1ab811f03a2 0xbc0b780f3022e 0x8dc16a88730546))) (q (q (w 0xa3c027402b8056 0x157c3f8815b0a7a 0xeec148800d0942 0xc318802b0002) (w 0x16f4082402f8022 0x1b8c02e896707ea 0x14f414780bd0106 0x1f542af8a6310f6)) (q (w 0x242022c6310002 0x279c083804f826e 0x1fb40f2898103f6 0x27a028c7e703b6) (w 0x7fc02282b309aa 0x1ee4028887310f6 0xbc06480cd001a 0x1f5401584a10302))))) (q (q (q (q (w 0xbe00880030c62 0x2445381d50305 0x17da004c0f1071e 0x192c44885bb04be) (w 0x34004833703fe 0x1a5c22885cf0322 0xe0405d820f09aa 0x5bc2aa81c30a0e)) (q (w 0x1f5401584a1005e 0x4400186310002 0x36c02789e68013 0x7940fd870112c6) (w 0x55407e801703b6 0xac00480290456 0x2600180110302 0xfd415a84cf124d))) (q (q (w 0x1c0698bcf0d22 0x18fc4848433016e 0x87c18984ff0366 0x18c414e89d50faa) (w 0x1a4438340078a46 0x16c4113828106d6 0x135404e8b308053 0x7e405484fd0a4e)) (q (w 0x6ac56e892b0052 0x74c151808d0416 0xa607d89cb03a2 0x32451983d10125) (w 0x158431f84cd08de 0xda41f582d91662 0x6cc0b789110a02 0x3ec4e581d30052)))) (q (q (q (w 0x1aca014c0070546 0x18fc096402b89aa 0x13dc23886330976 0x149c06f849e805f) (w 0xf5429940458416 0x1804568404f89fa 0x9429982c3092e 0x804118873308ae)) (q (w 0x133c01586f10dae 0x47c07c812509aa 0x2bc41614051809e 0x96033802500e6) (w 0x941188b911525 0x14d427b849703de 0x1c02780510a5e 0x3bc07c81250522))) (q (q (w 0x812012c001023e 0xa401280518b02 0x247c04640258002 0x8140d1818c80ab) (w 0x1b6202cc02b0d3a 0x17fc36885670baa 0x1641d9890708da 0xa429384d10c7e)) (q (w 0x16609480250522 0x2e2013c1a3004d 0x2a4c03682a70262 0x125c24a8121004e) (w 0x1cd2013c3b509ee 0x2b1422b802f0d8a 0x7bc013852b0af6 0x4a414880070302)))))) (q (q (q (q (q (w 0x1aa40db40278002 0x81429e8027005f 0x4a4012817900b2 0x6b2012c00100a2) (w 0x9e0698bcf0462 0xfcc013802b0189 0x17fc5a18122804f 0x2acc5e788b10462)) (q (w 0x34c26a84cf0056 0x812015c04f019a 0x14d427b8ac50af6 0x13c013802b0a5e) (w 0x9e0008051004a 0x7bc08285bd1565 0xacc06680d3040a 0x52c571402b8002))) (q (q (w 0x14f4017802a809f 0x11402782050b02 0x34c01381130416 0x1fa40008007004a) (w 0x1fd400180090022 0x1c141b38164804b 0x14cc549836d0136 0x8c08f83b50c7e)) (q (w 0x140411382230246 0x3d40b78911155e 0x1c01480250366 0xe00880030012) (w 0x1fbc004c6870fcd 0x12444740238006 0x9e00a88c6804b 0x78c13a833502a5)))) (q (q (q (w 0x230443c82630786 0x2232014c8d3111e 0xa4015c687002a 0xa6011800314aa) (w 0x124414584e50121 0x1f3406487851302 0x61c065804702da 0x92402586e30ebe)) (q (w 0x5ac468812f0a7a 0x228c2af81eb001a 0x295443c81c31182 0x44014802b0002) (w 0x3f2014c0230006 0xa600180290062 0xc014802711a9 0x1a641da83dc804f))) (q (q (w 0x1b8c37084350ed6 0x5dc02a810d0053 0x11cc1ad8363043a 0x289428886030722) (w 0xbe07a863115ca 0xc634386711139 0x8c013802f004a 0xee2001c0030022)) (q (w 0x11c45cd849901f2 0x1c9a011c3ef0a12 0x1b842de89670292 0x9ac059878b0106) (w 0xd4431887f1033a 0x7fc3f840278002 0xbc50f8026805f 0x1284000800d0fde))))) (q (q (q (q (w 0x26415f880e805f 0x27ac3f882a30336 0x2382022cb9d0c62 0x3402286c30b0e) (w 0xbe01780458002 0x544300845d0aa1 0x42c3819d157a 0xad42de871501ae)) (q (w 0x161c13580d50166 0x21e400688d102d6 0x1284460800114aa 0x6c2023c02f14aa) (w 0x12600089c50e3a 0x13e562806b00ad 0x141c0068049114e 0x5bc5cb84cf0472))) (q (q (w 0xe04218855509aa 0xbc52a84a1008e 0x5144b38294805f 0x50404187d51402) (w 0x67413581ff0f16 0x10c402740478c62 0x141c1c084d5099e 0xbc00140498aaa)) (q (w 0x952017c0110056 0x1e2c0a080e10b7a 0x161c13581ff0166 0x2242027c001033a) (w 0x13c00680518d0e 0x271400688a6809f 0xd6408740578002 0x2b7401d8b9d0bd2)))) (q (q (q (w 0x13e3fa8057009e 0x8740bb8b650051 0x247c239835b06c6 0x2b94512851100aa) (w 0x18c402b804f01ea 0xa601780030022 0x1e0c2de82550281 0xa44094858704d6)) (q (w 0x1c10c404f8002 0x38402781c70626 0x87c01d81290522 0x1b740e786908077) (w 0x9ac0ff878b0282 0x87c00688d1033a 0x13e06680d30002 0x83411a87210045))) (q (q (w 0x13fc003801d0866 0x1e31883131282 0xec0038045009d 0x28044684007843e) (w 0x6c0068147082a 0xd6c1b18b65086a 0x142c4f6891f093e 0x289428882930092)) (q (w 0x87c318800701ea 0x4401780290442 0x3ac5a940078006 0x14d4282872b158a) (w 0x2cc32685bd0a5e 0x161c5cb820f01aa 0x95c11b800d0532 0x914112816f0002))))))))) (q (q (q (q (q (q (w 0x1c00180110056 0x7600380308037 0x6745f386af0085 0x1f9a011c0010b0e) (w 0xa600387fd0ce6 0x1c00881b30049 0x1e00d8029003a 0x14cc03d873b08ad)) (q (w 0x22bc46a850102de 0x2b9c00383f107d6 0x6c001802901ea 0x24543cf4003803a) (w 0x1ea400b87b70066 0x952003c0030f2a 0x24242de835b00a6 0x1eb45b682490c96))) (q (q (w 0x18c43d787a3000e 0x1edc3d487950a0e 0x340098001002e 0xc3d080150006) (w 0x36c093847e8023 0x7c3b9875f0116 0xd8c0ed81f30096 0x24243cf808f06aa)) (q (w 0x1eb45b6853d1216 0x1e840c887af000e 0x141c0f2800d0026 0x5c3db87a90f2a) (w 0xcb400180010f4e 0xce43c98331066e 0x1e9c00a80110006 0x2e0c3da40078006)))) (q (q (q (w 0x1ea2003c003000e 0xe2008c003017e 0x13fc042879f175a 0xc00381910022) (w 0x19cc00187a08037 0xc00d801d8f6e 0x5c4107811c8037 0x1e840f987730f2a)) (q (w 0x25ec0cf84330f26 0x1e8c00981b50c62 0xc00d87ad0322 0x96008800709fe) (w 0x14f43cf81f70009 0x4c01286310312 0x1ebc3d184ff036a 0x44001801b0f5a))) (q (q (w 0x16001801d000e 0x764218814d050d 0x1b4434a86e5028e 0x1e2c0ff826b0db2) (w 0x1a5c00187af033a 0x142c380110a0e 0x41c02f40078002 0x7f400f8abd038a)) (q (w 0xe7c22e8021005a 0x193428380071402 0x2cc05880270b7a 0x443d1847701aa) (w 0x1ebc13586e30e36 0x161c0ff819d0f16 0x5c3db80050f56 0x6e16a80010006))))) (q (q (q (q (w 0x1e7c00ec9150f29 0x5c3db80110036 0x2e0a00dc0030f4e 0xc00d87b50006) (w 0x17fc053401b801a 0x674125806f000e 0x1ebc0238023066e 0x13fc21985870f46)) (q (w 0x6d43188011000a 0x1e00080030036 0x1740c7817117d1 0xad438a80070316) (w 0x196c1898941008e 0x1e2c24987af0f46 0x161c0118337033a 0x6c0da80050022))) (q (q (w 0x1eda003c0010006 0xb5400380218ce6 0x2ba003c0030f42 0x27e4577803902ba) (w 0x1eb42c9802109fe 0xa8c08087310e06 0xce43d080070f3e 0x6d43d785870046)) (q (w 0x1400d80110006 0x600180130002 0xe0f680dd047d 0x1600082770349) (w 0xb5443981330459 0x4001400781f6 0x148c10f80068007 0x400a804c800f)))) (q (q (q (w 0x4e000823e8023 0x38a00dc00104b9 0x406e40218002 0x9600080e48047) (w 0xac2013c001055d 0x40b140298002 0xb600081ca8057 0x40a017c001059d)) (q (w 0x406c40318002 0xee00082f48067 0xda021c00104f9 0x400540378002) (w 0x11600083828017 0x59a023c00104d1 0x413b40498002 0x13600081ae8097))) (q (q (w 0x6a2027c00104fd 0x401f40538002 0x660008018807f 0x6a000c00103ad) (w 0x247444240558092 0x24743f340578ff6 0x16644787a110e2 0xb601d802d003d)) (q (w 0x4e012804d0025 0x7c01181070085 0x9c02780190026 0xac3d040138c52) (w 0x164447888d0026 0xbc00f4013801a 0x9602581c08047 0x92017c67d0f69)))))) (q (q (q (q (q (w 0xb201dc07103ba 0x9c31480190002 0x7401740018096 0x15a00cc0010f3e) (w 0x4c00c80010cfa 0x14c01d807c803b 0x7c010801b0052 0x1240198005009a)) (q (w 0x24743dc80058096 0x6c00287c28037 0x56c11940058002 0xab439386e10fe6) (w 0x140c19d83330b7a 0x1fc43fa84f509f2 0x247429789271352 0x6e00684d902ea))) (q (q (w 0x136400d81c90fc9 0x4439800502ea 0x160098019003a 0x9200cc02100a9) (w 0x643e6821b00c2 0x9e434682a1038a 0x21e43f787a90096 0x1600980050002)) (q (w 0x3a40e68a7f0f59 0x141c1b0877905b6 0x66006802b0f2a 0xbc408481070045) (w 0xc401386290326 0x4c01580190f3e 0x234a00cc00d000a 0x28c44dc84f5055a)))) (q (q (q (w 0x643d487ef06c2 0x4443c4005800a 0x1e9a002c019000a 0x21da008c0050216) (w 0x4c00280110016 0x220c1218900800b 0x232c00988d90002 0x1ecc46c802b000a)) (q (w 0x4c33e800d000a 0x434180128003 0x16249826c8003 0x6cc3f340118002) (w 0x1e8400cc8950027 0x2402008c0110002 0x4249867d007e 0x240401e88f08037))) (q (q (w 0xe200ec1b5019e 0x13fc07d801d0b26 0x2c194401d836a 0x124c00d801d042a) (w 0x240200dc0010022 0x13fc201401d806e 0x1ecc005879e803f 0x7e00f87d68043)) (q (w 0x400386b50001 0x2c3f240078036 0x1c010821f0366 0x8e00080110036) (w 0x8c4418045003d 0x4400d80070042 0x1e00886830002 0x2f0c0004011911e))))) (q (q (q (q (w 0x2c43c4001800e 0x4400388d90002 0x54000c0110d06 0x340288000800f) (w 0x1a1c003888c8023 0x2fc00040078002 0x1c5e58870802b 0x7e027804b0037)) (q (w 0x148c01a801d0009 0x1a1c00d401d8926 0x29d4078401b8002 0x400485110a16) (w 0x2b943f44021800e 0x27b43fa40238722 0x10a401040258b5a 0x18c429e82030312))) (q (q (w 0x1c00880250046 0x29d42a481e68043 0x1c28889ed02ee 0x8c2ff84288047) (w 0x4010800915ca 0x224a010c011000e 0x2434385110412 0x400d80210b02)) (q (w 0x7c00e8011000e 0x2600a80070002 0x2444c86870001 0x148c01a82ba8013) (w 0x1e00380010926 0x5400885870041 0x2262003c009000e 0x1a0400080070d0e)))) (q (q (q (w 0x5c3db40018002 0x1eda003c0010f4e 0x12c02040098002 0x3c025800300ee) (w 0x1e82001c001113a 0x19cc44a80050026 0x4001801701fa 0x19cc338888e801f)) (q (w 0x2b2a001c003001e 0x127c40181c50762 0x1e545d6850101fe 0x1ea40048003000e) (w 0x2c3d040078f3e 0x152a005c0070f66 0x1c311800b008e 0x1ff2003c0bf0012))) (q (q (w 0x23f406789050366 0x3400180010056 0x1a1c44e4009800e 0x400488dd0002) (w 0xac00c80048003 0x4339800d0006 0xe000822f000e 0x186710001)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h36 h42 h44 h56 h58 h59 h64 h76 h79 h100 h106 h108 h120 h122 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2727481 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3982,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1895 101),(R u57 Z2927 57)⟩,⟨⟨(R Z272 u5 5),Z4060,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1182,(R u121 Z2109 121),(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨Z532,Z4165,Z532,Z532⟩,Z1427,Z2389,Z3603⟩,⟨(R (R Z825 u76 76) u79 79),(R u128 Z1642 128),Z2649,(R Z3903 u32 32)⟩⟩,⟨⟨⟨Z35,Z4002,Z35,Z35⟩,(R u21 Z1050 21),(R u101 Z1935 101),(R u121 Z3037 121)⟩,⟨⟨(R Z375 u136 136),Z4084,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1235,Z2211,Z3351⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1475 85),(R Z2432 u79 79),Z3645⟩,⟨Z901,(R u106 (R u100 Z1749 100) 106),(R u100 Z2689 100),(R (R Z3925 u32 32) u76 76)⟩⟩,⟨⟨⟨Z88,Z4020,Z88,Z88⟩,(R u21 Z1078 21),(R u101 Z1985 101),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z441 65),Z4124,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3428⟩,⟨Z688,Z1527,(R u121 Z2516 121),Z3703⟩,⟨Z933,(R u100 Z1798 100),Z2773,Z3944⟩⟩,⟨⟨⟨Z141,Z4041,Z141,Z141⟩,(R u21 Z1131 21),(R u100 Z2048 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨(R u106 Z503 106),Z4142,(R u106 Z503 106),(R u106 Z503 106)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u106 Z2356 106),Z3524⟩,⟨(R Z747 u143 143),Z1572,Z2604,Z3818⟩,⟨Z970,(R (R u100 Z1869 100) u108 108),(R u120 Z2839 120),(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3986,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1029,(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121)⟩,⟨⟨(R Z298 u69 69),(R Z4065 u32 32),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1213,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u128 Z3313 128)⟩,⟨Z558,Z1435,Z2394,Z3610⟩,⟨(R u21 (R u1 Z847 1) 21),Z1653,(R u120 Z2674 120),Z3911⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4006,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1941 101),(R u121 Z3041 121)⟩,⟨⟨Z404,Z4088,Z404,Z404⟩,(R u57 Z1248 57),(R Z2219 u108 108),Z3376⟩,⟨Z621,(R u85 Z1493 85),Z2450,Z3663⟩,⟨Z920,(R u106 (R u100 Z1753 100) 106),Z2700,(R Z3931 u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4026,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1083 21),(R u101 Z1997 101),Z3166⟩,⟨⟨Z459,Z4128,Z459,Z459⟩,Z1331,(R u101 Z2320 101),Z3446⟩,⟨(R Z697 u142 142),Z1538,Z2548,Z3746⟩,⟨Z943,Z1808,(R u120 Z2791 120),Z3948⟩⟩,⟨⟨⟨Z155,Z4045,Z155,Z155⟩,(R u21 Z1141 21),(R u120 (R u100 Z2054 100) 120),(R u128 Z3291 128)⟩,⟨⟨Z512,Z4147,Z512,Z512⟩,Z1386,(R u106 Z2367 106),Z3547⟩,⟨Z778,(R Z1576 u32 32),(R (R Z2616 u59 59) u179 179),Z3824⟩,⟨Z980,(R u37 Z1875 37),(R u120 Z2888 120),(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1039,(R u37 Z1908 37),(R u121 Z2942 121)⟩,⟨⟨(R Z323 u5 5),(R Z4071 u32 32),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1219,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3321⟩,⟨(R (R Z563 u76 76) u79 79),Z1447,Z2401,Z3632⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1677 1) 37),(R u120 Z2678 120),Z3917⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4012,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1064 85),(R u37 Z1961 37),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z411 1),Z4092,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1268 121),(R u37 Z2278 37),Z3386⟩,⟨(R Z642 u5 5),Z1507,(R (R Z2459 u64 64) u176 176),Z3670⟩,⟨Z924,Z1765,(R u37 (R u21 Z2720 21) 37),(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4031,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),Z2011,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z471,Z4133,Z471,Z471⟩,(R Z1339 u122 122),Z2333,Z3500⟩,⟨Z722,Z1545,(R (R Z2565 u58 58) u178 178),Z3752⟩,⟨Z954,(R u100 Z1847 100),Z2823,Z3954⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4050 u32 32),(R u100 Z177 100),(R u100 Z177 100)⟩,(R Z1154 u151 151),(R u57 Z2076 57),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z517,Z4152,Z517,Z517⟩,Z1390,(R u106 Z2374 106),Z3553⟩,⟨Z786,Z1584,Z2639,Z3868⟩,⟨Z989,(R u37 Z1880 37),(R u128 (R u120 Z2900 120) 128),(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3998,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1045 21),(R u37 Z1913 37),(R u121 Z3027 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z4076 u32 32),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u120 Z1224 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3325⟩,⟨Z576,(R u21 Z1458 21),Z2413,Z3639⟩,⟨Z896,(R u101 (R u65 Z1703 65) 101),Z2682,(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4016,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1069 85),(R u37 Z1971 37),(R u57 Z3118 57)⟩,⟨⟨(R Z429 u137 137),Z4099,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1282,(R u37 Z2291 37),Z3417⟩,⟨Z654,Z1519,(R Z2483 u108 108),Z3694⟩,⟨Z929,(R Z1788 u36 36),(R u101 (R u85 Z2746 85) 101),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4035 u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1111 85),(R u100 Z2042 100),(R Z3209 u122 122)⟩,⟨⟨Z491,Z4138,Z491,Z491⟩,Z1358,Z2345,Z3517⟩,⟨Z734,Z1566,(R Z2589 u122 122),Z3810⟩,⟨Z962,(R (R u100 Z1865 100) u108 108),(R Z2829 u56 56),Z3959⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4056,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1168 85),(R u121 (R u106 Z2096 106) 121),(R u128 Z3303 128)⟩,⟨⟨Z521,Z4158,Z521,Z521⟩,Z1421,Z2385,Z3598⟩,⟨Z795,Z1597,Z2644,Z3898⟩,⟨Z1001,(R u101 Z1890 101),(R u57 Z2923 57),(R Z3978 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3983,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1016,(R u101 Z1896 101),(R u57 Z2928 57)⟩,⟨⟨Z284,Z4062,Z284,Z284⟩,Z1188,(R u106 Z2148 106),(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨Z533,Z4166,Z533,Z533⟩,Z1429,Z2390,Z3606⟩,⟨Z830,Z1646,Z2651,Z3905⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4003,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1052 21),(R u101 Z1936 101),(R u121 Z3038 121)⟩,⟨⟨Z400,Z4085,Z400,Z400⟩,(R u57 Z1239 57),Z2215,Z3352⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1482 85),Z2435,Z3649⟩,⟨Z903,(R u100 Z1750 100),(R u120 (R u100 Z2690 100) 120),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4021,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1079 21),(R u101 Z1986 101),(R u121 Z3144 121)⟩,⟨⟨(R u65 Z443 65),Z4125,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3430⟩,⟨Z689,Z1529,Z2537,Z3706⟩,⟨Z934,(R u100 Z1799 100),(R Z2776 u56 56),Z3945⟩⟩,⟨⟨⟨Z146,Z4042,Z146,Z146⟩,(R u21 Z1132 21),(R u120 (R u100 Z2049 100) 120),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨(R u106 Z504 106),Z4143,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1369,(R u106 Z2361 106),Z3525⟩,⟨(R Z748 u143 143),Z1573,Z2610,Z3820⟩,⟨Z971,(R (R u100 Z1870 100) u108 108),Z2849,(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3987 u32 32),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1036,Z1905,(R u121 Z2937 121)⟩,⟨⟨Z305,(R Z4066 u32 32),Z305,Z305⟩,(R u120 Z1215 120),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3317⟩,⟨(R (R Z559 u76 76) u79 79),Z1438,Z2395,Z3611⟩,⟨(R u21 (R u1 Z849 1) 21),Z1659,Z2675,Z3913⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4007,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),Z1958,Z3052⟩,⟨⟨Z405,Z4089,Z405,Z405⟩,(R u57 Z1251 57),(R Z2220 u108 108),Z3382⟩,⟨Z622,Z1496,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3665⟩,⟨Z921,(R u100 Z1754 100),(R u37 (R u21 Z2710 21) 37),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4027,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),(R u101 Z1998 101),Z3167⟩,⟨⟨Z460,Z4130,Z460,Z460⟩,(R Z1336 u122 122),Z2325,Z3488⟩,⟨Z698,Z1539,Z2560,Z3747⟩,⟨Z944,Z1809,(R u120 Z2792 120),Z3951⟩⟩,⟨⟨⟨Z158,Z4047,Z158,Z158⟩,(R u21 Z1142 21),(R u120 (R u100 Z2056 100) 120),(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z513,Z4148,Z513,Z513⟩,Z1387,(R u106 Z2368 106),Z3548⟩,⟨Z781,(R Z1577 u32 32),(R (R Z2618 u59 59) u179 179),Z3825⟩,⟨Z982,(R u37 Z1876 37),(R u128 (R u120 Z2890 120) 128),(R Z3968 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3991,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1040,(R u37 Z1909 37),(R u121 Z2943 121)⟩,⟨⟨(R Z326 u5 5),(R Z4072 u32 32),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u120 Z1221 120),Z2170,Z3322⟩,⟨Z566,(R u21 Z1449 21),Z2402,Z3633⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1678 1) 37),(R u120 (R u100 Z2679 100) 120),(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4013,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1065 85),(R u37 Z1962 37),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z415 1),Z4093,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 Z1271 121),(R u37 Z2281 37),Z3412⟩,⟨(R Z643 u5 5),Z1510,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3689⟩,⟨Z925,Z1782,(R u101 (R u85 Z2736 85) 101),(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4032,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),Z2020,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨Z473,Z4134,Z473,Z473⟩,(R Z1340 u122 122),Z2339,Z3501⟩,⟨Z723,Z1550,(R (R Z2566 u58 58) u178 178),Z3755⟩,⟨Z956,(R u100 Z1848 100),Z2824,Z3955⟩⟩,⟨⟨⟨Z179,Z4051,Z179,Z179⟩,(R u85 Z1157 85),(R u57 Z2080 57),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z518,Z4153,Z518,Z518⟩,Z1391,Z2379,Z3555⟩,⟨Z788,Z1586,Z2641,(R Z3895 u76 76)⟩,⟨Z990,(R u37 Z1882 37),(R u120 Z2901 120),(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3999,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1046 21),(R u37 Z1914 37),(R u121 Z3028 121)⟩,⟨⟨Z360,(R Z4077 u32 32),Z360,Z360⟩,Z1225,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3326⟩,⟨(R (R Z586 u28 28) u140 140),(R u21 Z1461 21),Z2414,Z3641⟩,⟨Z897,(R u101 (R u65 Z1704 65) 101),(R u100 Z2683 100),(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4017,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1972 37),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z434 65),Z4100,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,(R Z2299 u173 173),Z3422⟩,⟨(R (R Z665 u69 69) u79 79),Z1520,Z2488,Z3696⟩,⟨Z930,(R Z1789 u36 36),Z2753,Z3941⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4036,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),(R u120 (R u100 Z2043 100) 120),Z3211⟩,⟨⟨(R u106 Z492 106),Z4139,(R u106 Z492 106),(R u106 Z492 106)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2349,Z3519⟩,⟨Z740,Z1569,(R Z2591 u122 122),Z3811⟩,⟨Z967,(R (R u100 Z1866 100) u108 108),(R Z2830 u56 56),Z3960⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4057,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1169 85),(R u121 (R u106 Z2100 106) 121),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z522,Z4159,Z522,Z522⟩,Z1422,Z2386,Z3599⟩,⟨Z817,(R Z1603 u79 79),Z2645,Z3899⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1891 101),(R u57 Z2924 57),(R Z3979 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3984,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1018,(R u101 Z1898 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z287,Z4063,Z287,Z287⟩,Z1194,(R u106 Z2150 106),(R u128 Z3309 128)⟩,⟨⟨Z538,Z4167,Z538,Z538⟩,Z1431,Z2391,Z3608⟩,⟨(R u21 (R u1 Z836 1) 21),(R u128 Z1647 128),Z2656,Z3909⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4004,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1053 21),(R u101 Z1937 101),(R u121 Z3039 121)⟩,⟨⟨Z402,Z4086,Z402,Z402⟩,(R u57 Z1242 57),(R Z2217 u108 108),Z3372⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1488 85),Z2437,Z3651⟩,⟨Z904,(R u100 Z1751 100),(R u120 Z2691 120),(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4024,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1080 21),(R u101 Z1987 101),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z446 65),Z4126,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2316 101),Z3443⟩,⟨(R Z693 u142 142),Z1533,Z2541,Z3742⟩,⟨Z936,(R u100 Z1800 100),(R Z2777 u56 56),(R Z3946 u32 32)⟩⟩,⟨⟨⟨Z149,Z4043,Z149,Z149⟩,(R u21 Z1133 21),(R u100 Z2050 100),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨(R u106 Z505 106),Z4145,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1375,(R u106 Z2362 106),Z3545⟩,⟨(R Z749 u143 143),(R Z1574 u32 32),Z2613,Z3821⟩,⟨Z972,(R u37 Z1873 37),Z2850,(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3988 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1037,(R u37 Z1906 37),(R u121 Z2938 121)⟩,⟨⟨Z309,(R Z4069 u32 32),Z309,Z309⟩,Z1216,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3318⟩,⟨(R (R Z560 u76 76) u79 79),(R Z1441 u76 76),Z2398,Z3612⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1666 1) 37),(R u100 Z2676 100),Z3915⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4008,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1061 85),(R u37 Z1959 37),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z406,Z4090,Z406,Z406⟩,Z1256,(R Z2221 u108 108),Z3384⟩,⟨(R Z639 u5 5),Z1500,(R (R Z2457 u44 44) u176 176),Z3666⟩,⟨Z922,(R u106 Z1755 106),(R u37 (R u21 Z2716 21) 37),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4028,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),(R u101 Z1999 101),Z3178⟩,⟨⟨Z462,Z4131,Z462,Z462⟩,(R Z1337 u122 122),Z2329,Z3495⟩,⟨Z707,Z1540,(R (R Z2562 u58 58) u178 178),Z3749⟩,⟨Z945,Z1811,Z2804,Z3952⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4048,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1143 21),(R u120 Z2057 120),(R u128 Z3294 128)⟩,⟨⟨Z515,Z4149,Z515,Z515⟩,Z1388,(R u106 Z2372 106),Z3550⟩,⟨Z782,(R Z1578 u32 32),Z2630,Z3854⟩,⟨Z983,(R u37 Z1878 37),(R u128 (R u120 Z2893 120) 128),(R Z3971 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3992,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1041,(R u37 Z1910 37),(R u121 Z2944 121)⟩,⟨⟨Z333,(R Z4073 u32 32),Z333,Z333⟩,Z1222,Z2181,Z3323⟩,⟨Z567,(R u21 Z1452 21),Z2408,Z3635⟩,⟨Z883,(R u101 (R u65 Z1692 65) 101),(R u120 Z2680 120),(R (R Z3919 u76 76) u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4014,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),(R u37 Z1969 37),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z417 1),Z4097,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1274 121),(R u37 Z2284 37),Z3413⟩,⟨(R Z644 u5 5),Z1517,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3690⟩,⟨Z926,Z1785,(R u101 (R u85 Z2742 85) 101),(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4033,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),Z2026,(R (R Z3183 u58 58) u190 190)⟩,⟨⟨(R Z481 u42 42),Z4135,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1341,Z2343,Z3505⟩,⟨Z730,Z1553,(R (R Z2567 u58 58) u178 178),Z3756⟩,⟨Z957,(R u100 Z1851 100),Z2825,Z3956⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4052,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1166 85),(R Z2086 u42 42),(R u128 Z3300 128)⟩,⟨⟨Z519,Z4156,Z519,Z519⟩,Z1392,Z2382,Z3557⟩,⟨Z790,Z1588,Z2642,Z3896⟩,⟨Z992,(R u37 (R Z1888 u5 5) 37),(R u128 (R u120 Z2903 120) 128),(R Z3975 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4000,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1048 21),(R u101 Z1932 101),(R u121 Z3029 121)⟩,⟨⟨Z369,(R Z4078 u32 32),Z369,Z369⟩,(R u120 Z1226 120),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3327⟩,⟨(R (R Z587 u44 44) u140 140),(R u21 Z1462 21),Z2420,Z3642⟩,⟨Z898,Z1712,(R u120 (R u100 Z2685 100) 120),(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4018,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1076,(R u37 Z1974 37),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z437 65),Z4101,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1305,(R u101 Z2304 101),Z3424⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1521 u32 32),(R u57 Z2490 57),Z3697⟩,⟨Z931,(R u100 Z1796 100),Z2770,Z3942⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4037,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,(R u100 Z2044 100),Z3231⟩,⟨⟨(R u106 Z495 106),Z4140,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2351 u42 42),Z3521⟩,⟨(R Z745 u143 143),Z1570,(R Z2593 u122 122),Z3816⟩,⟨Z968,(R u100 Z1867 100),(R u120 Z2837 120),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4058,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1170 85),(R u121 Z2102 121),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z528,Z4160,Z528,Z528⟩,Z1424,Z2387,Z3601⟩,⟨Z819,Z1635,Z2646,Z3901⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1892 101),(R u57 Z2925 57),(R Z3980 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3985,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1023,(R u101 Z1901 101),(R u121 Z2935 121)⟩,⟨⟨Z288,Z4064,Z288,Z288⟩,(R (R Z1206 u32 32) u56 56),(R u106 Z2161 106),(R u128 (R u120 Z3310 120) 128)⟩,⟨Z554,Z1433,Z2392,Z3609⟩,⟨(R u21 (R u1 Z842 1) 21),(R u128 Z1650 128),Z2662,Z3910⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4005,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1057 21),(R u101 Z1938 101),(R u121 Z3040 121)⟩,⟨⟨Z403,Z4087,Z403,Z403⟩,(R u57 Z1245 57),(R Z2218 u108 108),Z3373⟩,⟨Z618,(R u85 Z1490 85),Z2439,Z3661⟩,⟨Z906,(R u106 (R u100 Z1752 100) 106),(R u120 (R u100 Z2692 100) 120),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4025,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1081 21),(R u101 Z1996 101),Z3158⟩,⟨⟨Z455,Z4127,Z455,Z455⟩,Z1328,(R u101 Z2317 101),Z3445⟩,⟨(R Z695 u142 142),Z1537,Z2547,Z3743⟩,⟨Z941,(R u100 Z1801 100),(R u120 Z2790 120),Z3947⟩⟩,⟨⟨⟨Z152,Z4044,Z152,Z152⟩,(R u21 Z1140 21),(R u120 Z2051 120),Z3263⟩,⟨⟨(R Z506 u76 76),Z4146,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1384,(R u106 Z2366 106),Z3546⟩,⟨Z777,(R Z1575 u32 32),(R (R Z2615 u59 59) u179 179),Z3823⟩,⟨Z979,(R u37 Z1874 37),Z2858,(R (R Z3966 u32 32) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3989,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1038,(R u37 Z1907 37),(R u121 Z2939 121)⟩,⟨⟨(R Z322 u5 5),(R Z4070 u32 32),(R Z322 u5 5),(R Z322 u5 5)⟩,(R u120 Z1217 120),(R (R u106 Z2168 106) u122 122),Z3319⟩,⟨(R (R Z561 u76 76) u79 79),(R Z1445 u76 76),Z2399,Z3613⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1672 1) 37),Z2677,Z3916⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4011,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1062 85),(R u37 Z1960 37),Z3105⟩,⟨⟨(R u1 Z408 1),Z4091,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1265 121),Z2276,Z3385⟩,⟨(R Z640 u5 5),Z1506,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3668⟩,⟨Z923,(R u106 Z1758 106),(R u37 (R u21 Z2719 21) 37),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4029,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),Z2009,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z470,Z4132,Z470,Z470⟩,(R Z1338 u122 122),Z2332,Z3498⟩,⟨Z718,Z1544,(R (R Z2563 u58 58) u178 178),Z3750⟩,⟨Z946,Z1817,Z2806,Z3953⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4049,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1144 21),Z2064,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z516,Z4151,Z516,Z516⟩,Z1389,(R u106 Z2373 106),Z3551⟩,⟨Z784,Z1580,Z2636,Z3866⟩,⟨Z985,(R u37 Z1879 37),(R u128 (R u120 Z2899 120) 128),(R Z3972 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3997,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1044 21),(R u37 Z1911 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R Z4074 u32 32),(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u120 Z1223 120),Z2188,Z3324⟩,⟨Z570,(R u21 Z1456 21),Z2409,Z3637⟩,⟨Z894,(R u101 (R u65 Z1698 65) 101),(R u100 Z2681 100),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4015,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1068 85),(R u37 Z1970 37),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z421 1),Z4098,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1277 121),(R u37 Z2287 37),Z3415⟩,⟨Z651,Z1518,(R u128 Z2477 128),Z3691⟩,⟨Z927,(R Z1787 u36 36),(R u101 (R u85 Z2745 85) 101),(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4034,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1110 85),(R (R Z2034 u36 36) u56 56),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z484 u42 42),Z4136,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1353,Z2344,Z3506⟩,⟨Z731,Z1565,(R Z2588 u122 122),Z3769⟩,⟨Z959,(R u100 Z1857 100),(R Z2827 u56 56),Z3958⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4055,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1167 85),(R u121 (R u106 Z2093 106) 121),(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨Z520,Z4157,Z520,Z520⟩,Z1393,Z2383,Z3559⟩,⟨Z792,Z1592,Z2643,(R Z3897 u79 79)⟩,⟨Z995,(R u101 Z1889 101),(R u120 Z2908 120),(R Z3976 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4001,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1049 21),(R u101 Z1933 101),(R u121 Z3036 121)⟩,⟨⟨(R Z374 u136 136),Z4083,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u120 Z1228 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3328⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1470 u157 157),Z2425,Z3644⟩,⟨Z899,(R (R Z1734 u36 36) u42 42),(R u120 Z2686 120),(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4019 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1077 21),(R Z1983 u167 167),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z440 65),Z4102,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2307 101),Z3427⟩,⟨Z674,(R Z1524 u32 32),Z2511,Z3701⟩,⟨Z932,(R u100 Z1797 100),Z2771,Z3943⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4040,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1130 21),(R u120 Z2045 120),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨Z502,Z4141,Z502,Z502⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2354 u42 42),Z3522⟩,⟨(R Z746 u143 143),Z1571,Z2594,Z3817⟩,⟨Z969,(R (R u100 Z1868 100) u108 108),(R u120 Z2838 120),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4059,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1180,(R u121 Z2106 121),(R u128 Z3306 128)⟩,⟨⟨Z531,Z4161,Z531,Z531⟩,Z1425,Z2388,Z3602⟩,⟨(R (R Z824 u76 76) u79 79),(R u128 Z1641 128),Z2647,Z3902⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1894 101),(R u57 Z2926 57),Z3981⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
