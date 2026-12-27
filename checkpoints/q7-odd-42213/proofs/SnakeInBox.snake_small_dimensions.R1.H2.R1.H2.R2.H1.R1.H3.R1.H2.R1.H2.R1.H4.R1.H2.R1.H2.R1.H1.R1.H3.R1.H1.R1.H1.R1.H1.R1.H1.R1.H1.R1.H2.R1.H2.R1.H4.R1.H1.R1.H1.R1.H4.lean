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
private def s2727481 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080021528) (lf 57349) (lf 57349)) (lf 8486322024707295297670) (lf 127008023044231) (lf 16712016101)) (node (node (lf 11342520453) (lf 876579) (lf 11342520453) (lf 11342520453)) (lf 3288719375) (lf 13893165199) (lf 2056419)) (node (node (lf 47832447049751) (lf 123159664394326) (lf 47832447049751) (lf 47832447049751)) (lf 34088551858214) (lf 6376087579) (lf 16980582625)) (node (lf 53328528777233) (lf 1135011022429847708) (lf 53332690051105) (lf 3293509))) (node (node (node (lf 1335443) (lf 92369446043676) (lf 1335443) (lf 1335443)) (lf 128104984289447) (lf 876621) (lf 1941613)) (node (node (lf 7674638247921714299016) (lf 125355600674856) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 26941189333009) (lf 15101206733) (lf 16577650871)) (node (node (lf 17593863929864) (lf 15301697636) (lf 17593863929864) (lf 17593863929864)) (lf 136901614297269) (lf 68725987057693) (lf 3227913)) (node (lf 1859747) (lf 69823216607263) (lf 486445941139456068) (lf 3260753))) (node (node (node (lf 13221601413) (lf 11274616862) (lf 13221601413) (lf 13221601413)) (lf 385059) (lf 5436448837) (lf 13503516619794991923246)) (node (node (lf 12013756563) (lf 136351522422836) (lf 12013756563) (lf 12013756563)) (lf 3959857203) (lf 14832787605) (lf 16846119099)) (node (node (lf 3394471143134332092428) (lf 138555109113976) (lf 3394471143134332092428) (lf 3394471143134332092428)) (lf 12819325107) (lf 16980353181) (lf 3195173)) (node (lf 99517145063557) (lf 4026925088) (lf 61029808136231) (lf 3195245))) (node (node (node (lf 10134610055) (lf 12080021539) (lf 10134610055) (lf 10134610055)) (lf 4094042157) (lf 1695823) (lf 1941681)) (node (node (lf 12147990677) (lf 15033172035) (lf 12147990677) (lf 12147990677)) (lf 32988906012708) (lf 423386199232135190) (lf 69826438225983)) (node (lf 3468267126628559273998) (lf 4094009373) (lf 52232641437727) (lf 3211569)) (node (lf 56628540203047) (lf 15369543813) (lf 66527500755045) (lf 9663963152)))) (node (node (node (node (lf 155655) (lf 14362001432) (lf 155655) (lf 155655)) (lf 26940786663433) (lf 13356277897) (lf 16712016041)) (node (node (lf 95118293082253) (lf 16643981347) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 1712209) (lf 1859763)) (node (node (lf 118209782145171) (lf 15772336214) (lf 118209782145171) (lf 118209782145171)) (lf 101717107957927) (lf 14832853147) (lf 3162371)) (node (lf 6509830169) (lf 4228341791) (lf 53332622835744) (lf 3227975))) (node (node (node (lf 1409359877) (lf 13087506460) (lf 1409359877) (lf 1409359877)) (lf 101716168319113) (lf 745539) (lf 13429788191944845590572)) (node (node (lf 1543675923) (lf 136350717116456) (lf 1543675923) (lf 1543675923)) (lf 3288702993) (lf 15101206673) (lf 136905708339384)) (node (node (lf 10404369013426366930962) (lf 139653278580836) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 136351858475188) (lf 12839492372788972978204) (lf 3211535)) (node (lf 29139809902597) (lf 139650796044470) (lf 486445941139210276) (lf 3277139))) (node (node (node (lf 1105927) (lf 1597470) (lf 1105927) (lf 1105927)) (lf 1433773) (lf 6241755205) (lf 16040911023)) (node (node (lf 15944596496403) (lf 13087719478) (lf 15944596496403) (lf 15944596496403)) (lf 3959840787) (lf 14765670548) (lf 68727732019261)) (node (lf 121508719730829) (lf 16845856923) (lf 69825498701915) (lf 3211559)) (node (lf 125906229436549) (lf 680003) (lf 128108608413863) (lf 3162479))) (node (node (node (lf 13356032135) (lf 548899) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 5436465167) (lf 1071986469257216176)) (node (node (lf 17044108140563) (lf 15435874371) (lf 17044108140563) (lf 17044108140563)) (lf 101716973740197) (lf 1108007568553951430) (lf 69826371108926)) (node (lf 2214846493) (lf 68723570810909) (lf 105785658223678075989245982) (lf 3309875)) (node (lf 88859811120685952352403462) (lf 56630687948871) (lf 15638257893) (lf 13087408144)))) (node (node (node (node (lf 9518817198302440767492) (lf 876568) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 468396903785332744) (lf 114362498449544) (lf 893035)) (node (node (lf 9961593105863934074886) (lf 17046683683) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879702695) (lf 1513262256791076880) (lf 16712130791)) (node (node (lf 117659959222418) (lf 125359358771296) (lf 117659959222418) (lf 117659959222418)) (lf 105015642742935) (lf 14698569883) (lf 3252619)) (node (lf 1335331) (lf 8523341879) (lf 1013431976714698912) (lf 3195211))) (node (node (node (lf 2483134469) (lf 126454307012636) (lf 2483134469) (lf 2483134469)) (lf 8560081976655523119240) (lf 1794253) (lf 15906676941)) (node (node (lf 3422740499) (lf 12080144436) (lf 3422740499) (lf 3422740499)) (lf 11879702673) (lf 12470404365078690807826) (lf 8389615675)) (node (node (lf 119857237680274) (lf 138553901154406) (lf 119857237680274) (lf 119857237680274)) (lf 4228358203) (lf 14832853149) (lf 3162391)) (node (lf 55528894341157) (lf 4228358177) (lf 1044961022799544484) (lf 3293533))) (node (node (node (lf 4764803079) (lf 15435874334) (lf 4764803079) (lf 4764803079)) (lf 1433763) (lf 3984911095072614285324) (lf 9372022478413690945710)) (node (node (lf 29138736029701) (lf 126456051843126) (lf 29138736029701) (lf 29138736029701)) (lf 12148170899) (lf 1761367) (lf 68727664902204)) (node (lf 8117414157133615890572) (lf 4094124061) (lf 53332690001951) (lf 3326247)) (node (lf 8412526037914533249156) (lf 1728707) (lf 135805189808295) (lf 3309935))) (node (node (node (lf 13745036271621) (lf 14362001443) (lf 13745036271621) (lf 13745036271621)) (lf 11611185293) (lf 7449862223) (lf 811091)) (node (node (lf 30238650343447) (lf 1597547) (lf 30238650343447) (lf 30238650343447)) (lf 103915996881045) (lf 1108007568553853078) (lf 140203773386943)) (node (lf 53328528793625) (lf 139100906021045) (lf 140202833862871) (lf 3211583)) (node (lf 100616656707719) (lf 14430101703) (lf 1908967) (lf 136349106503696)))) (node (node (node (node (lf 1597573) (lf 17046683672) (lf 1597573) (lf 1597573)) (lf 101716168335525) (lf 127557309071496) (lf 1941739)) (node (node (lf 2951695242168969052168) (lf 11274838056) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 16040452263) (lf 14027448465) (lf 17114783959)) (node (node (lf 144128933447761928) (lf 136354475212896) (lf 144128933447761928) (lf 144128933447761928)) (lf 9076626847213796245654) (lf 53332555816989) (lf 3326211)) (node (lf 811043) (lf 69823216705591) (lf 8634112179769926238370) (lf 3342667))) (node (node (node (lf 10000343173) (lf 138548935098396) (lf 10000343173) (lf 10000343173)) (lf 385069) (lf 1794243) (lf 9298226494919463764140)) (node (node (lf 14161191059) (lf 125356405981236) (lf 14161191059) (lf 14161191059)) (lf 11879653521) (lf 14698602707) (lf 16980599003)) (node (node (lf 51131384569877) (lf 16912449643) (lf 51131384569877) (lf 51131384569877)) (lf 8254906427) (lf 15101304989) (lf 3293463)) (node (lf 88255274378863047984037892) (lf 4161241136) (lf 61029942616135) (lf 3244383))) (node (node (node (lf 4765048839) (lf 16912449566) (lf 4765048839) (lf 4765048839)) (lf 1925307) (lf 15906480325) (lf 1958097)) (node (node (lf 10537312403) (lf 138550679928886) (lf 10537312403) (lf 10537312403)) (lf 6863008549520194945170) (lf 51682885648454) (lf 16980484285)) (node (lf 52231030431767) (lf 68723570860061) (lf 69825364451415) (lf 3260715)) (node (lf 56628003282983) (lf 1679557) (lf 9076843046387410583718) (lf 3219847))) (node (node (node (lf 92918464454791) (lf 15301640227) (lf 92918464454791) (lf 92918464454791)) (lf 15906218125) (lf 14966989007) (lf 2056439)) (node (node (lf 47832447000599) (lf 16912449603) (lf 47832447000599) (lf 47832447000599)) (lf 846776247694688404) (lf 6241869907) (lf 17114833121)) (node (lf 18143888220177) (lf 139100905971869) (lf 9371954918371161194702) (lf 3178821)) (node (lf 127005875364007) (lf 14430036103) (lf 15638257833) (lf 245784))))) (node (node (node (node (node (lf 155653) (lf 12214255640) (lf 155653) (lf 155653)) (lf 1384489) (lf 8486466157489704943750) (lf 136904835899561)) (node (node (lf 11342585993) (lf 1925155) (lf 11342585993) (lf 11342585993)) (lf 7449485359) (lf 16040845519) (lf 2056403)) (node (node (lf 47832446984199) (lf 125358687682646) (lf 47832446984199) (lf 47832446984199)) (lf 34088551858198) (lf 4501428942933745877018) (lf 2072801)) (node (lf 6509830173) (lf 1135011022027194524) (lf 53332622934096) (lf 3342661))) (node (node (node (lf 1597587) (lf 98966515908636) (lf 1597587) (lf 1597587)) (lf 101716168335497) (lf 647235) (lf 68726792429645)) (node (node (lf 7674638256168252850316) (lf 126455112319016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288719377) (lf 1843409) (lf 2039929)) (node (node (lf 1269787) (lf 15772450916) (lf 1269787) (lf 1269787)) (lf 136901614297257) (lf 68725718491165) (lf 3293449)) (node (lf 1351717) (lf 96114251522628260181950494) (lf 486445941139456036) (lf 3293521))) (node (node (node (lf 11074183301) (lf 12080021534) (lf 11074183301) (lf 11074183301)) (lf 876591) (lf 6241787981) (lf 13503584176538449985582)) (node (node (lf 14161240211) (lf 138550545711156) (lf 14161240211) (lf 14161240211)) (lf 3557187603) (lf 14161584277) (lf 9372081034554964132026)) (node (node (lf 88521223397525) (lf 139654620758136) (lf 88521223397525) (lf 88521223397525)) (lf 12819325083) (lf 9298167940976811278492) (lf 3227941)) (node (lf 125906229469349) (lf 1597507) (lf 495453140528414790) (lf 3244397))) (node (node (node (lf 13355835527) (lf 12080930868) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 5436465223) (lf 15906513073)) (node (node (lf 12147925125) (lf 15033983072) (lf 12147925125) (lf 12147925125)) (lf 32988906012692) (lf 135804653068487) (lf 69827176546398)) (node (lf 1318945) (lf 8389107757) (lf 69825364418591) (lf 3162419)) (node (lf 56628540137479) (lf 15369609413) (lf 57731273498665) (lf 10939924496)))) (node (node (node (node (lf 286727) (lf 15033171992) (lf 286727) (lf 286727)) (lf 26940786647049) (lf 14027382921) (lf 1908905)) (node (node (lf 918820095555379332) (lf 16644333688) (lf 918820095555379332) (lf 918820095555379332)) (lf 4228243471) (lf 53331750412305) (lf 1728691)) (node (node (lf 118209782145159) (lf 136353804124246) (lf 118209782145159) (lf 118209782145159)) (lf 105015777091751) (lf 14967070931) (lf 3187075)) (node (lf 6509830161) (lf 8523341883) (lf 53332488618016) (lf 3293511))) (node (node (node (lf 2483101701) (lf 117658213859356) (lf 2483101701) (lf 2483101701)) (lf 101716705222793) (lf 12175328519692063703106) (lf 13429720636300764741676)) (node (node (lf 3422724115) (lf 138549740404776) (lf 3422724115) (lf 3422724115)) (lf 3288670225) (lf 1728595) (lf 2056315)) (node (node (lf 10404369013426501148690) (lf 15435915366) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 136351858475176) (lf 12839492374438441746460) (lf 3178773)) (node (lf 55528894308389) (lf 139650796044462) (lf 130307497435301) (lf 3178845))) (node (node (node (lf 1006706695) (lf 14362001438) (lf 1006706695) (lf 1006706695)) (lf 1417379) (lf 7315497029) (lf 16040714415)) (node (node (lf 29138736029715) (lf 117659958689846) (lf 29138736029715) (lf 29138736029715)) (lf 92484965266054652776169490) (lf 14094467220) (lf 68727731888189)) (node (lf 6936696433977169445004) (lf 9224227824150620029082) (lf 53332690034719) (lf 3227943)) (node (lf 6641602578041397330052) (lf 811075) (lf 131407143526599) (lf 3211631))) (node (node (node (lf 1122313) (lf 1597475) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 6375989319) (lf 1007715)) (node (node (lf 30238247673875) (lf 15436636262) (lf 30238247673875) (lf 30238247673875)) (lf 101716973740181) (lf 999917328870719638) (lf 17114816751)) (node (lf 53328528793629) (lf 68723570745373) (lf 123710025195735) (lf 3178813)) (node (lf 100617059377319) (lf 56630687883271) (lf 136904835916005) (lf 117657408552976)))) (node (node (node (node (lf 1106053) (lf 1925144) (lf 1106053) (lf 1106053)) (lf 468400752277372936) (lf 1044949476048404616) (lf 909419)) (node (node (lf 113261375774854) (lf 17046986878) (lf 113261375774854) (lf 113261375774854)) (lf 12819243183) (lf 15101206735) (lf 16712130775)) (node (node (lf 117659959222406) (lf 126458870415456) (lf 117659959222406) (lf 117659959222406)) (lf 7010591510958326464662) (lf 9224371956933029675162) (lf 3260675)) (node (lf 303139) (lf 4228243487) (lf 1859683) (lf 3244363))) (node (node (node (lf 2483200005) (lf 10469859356) (lf 2483200005) (lf 2483200005)) (lf 8560118005452542083208) (lf 1695939) (lf 15906676909)) (node (node (lf 10134659219) (lf 13087703092) (lf 10134659219) (lf 10134659219)) (lf 97318390276241) (lf 1761491) (lf 8523833435)) (node (node (lf 119859250954395) (lf 139653412798566) (lf 119859250954395) (lf 119859250954395)) (lf 4094124059) (lf 139103053766813) (lf 3211543)) (node (lf 55528357404677) (lf 4228259873) (lf 1062975421309026468) (lf 3342685))) (node (node (node (lf 2617368583) (lf 876574) (lf 2617368583) (lf 2617368583)) (lf 1532079) (lf 14027432133) (lf 1958125)) (node (node (lf 10182728842672787832836) (lf 12214689846) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12550856883) (lf 52232641470535) (lf 68727664771132)) (node (lf 34636831121431) (lf 8389107771) (lf 69825498701903) (lf 3162411)) (node (lf 8412526040113556504708) (lf 1859779) (lf 9076870068535266394310) (lf 3342703))) (node (node (node (lf 22541666164741) (lf 14362632278) (lf 22541666164741) (lf 22541666164741)) (lf 15906218149) (lf 7449731087) (lf 811059)) (node (node (lf 47830836387863) (lf 1925315) (lf 47830836387863) (lf 47830836387863)) (lf 846777897163571364) (lf 9076798001593970114710) (lf 9408965512754617893054)) (node (lf 2214846481) (lf 139100906021021) (lf 140202833862863) (lf 3277119)) (node (lf 127005875314855) (lf 15503843527) (lf 15638257833) (lf 138548129792016)))) (node (node (node (node (lf 1204359) (lf 10469228572) (lf 1204359) (lf 1204359)) (lf 92919941079177) (lf 647245) (lf 1958123)) (node (node (lf 2951695242168969035784) (lf 13087604776) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 16040583343) (lf 15101206733) (lf 17114783927)) (node (node (lf 17593863946260) (lf 138553498501216) (lf 17593863946260) (lf 17593863946260)) (lf 9076653869361651826838) (lf 68725718605853) (lf 3350935)) (node (lf 1351843) (lf 69823216705567) (lf 1876069) (lf 3178833))) (node (node (node (lf 11074084997) (lf 139648446742556) (lf 11074084997) (lf 11074084997)) (lf 368675) (lf 1925339) (lf 1957999)) (node (node (lf 10403111059) (lf 126455917625396) (lf 10403111059) (lf 10403111059)) (lf 797232803100295312) (lf 14430134419) (lf 16980598971)) (node (node (lf 2213753419977885646860) (lf 16913358972) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 12819341499) (lf 139103322218653) (lf 3277083)) (node (lf 99517413531813) (lf 4161241120) (lf 57731273252903) (lf 3318163))) (node (node (node (lf 10134560903) (lf 17046683678) (lf 10134560903) (lf 10134560903)) (lf 1053944579064430754) (lf 13758931085) (lf 1958065)) (node (node (lf 12147925139) (lf 139650191573046) (lf 12147925139) (lf 12147925139)) (lf 1482805) (lf 51682885648406) (lf 16980353213)) (node (lf 2287540397372235497486) (lf 4094074925) (lf 52232909938719) (lf 3309867)) (node (lf 30239321546759) (lf 15369609413) (lf 9076870068535266164902) (lf 9663873040))) (node (node (node (lf 9731907719) (lf 15302156388) (lf 9731907719) (lf 9731907719)) (lf 8707709976289488437388) (lf 16040730831) (lf 2023651)) (node (node (lf 47830836371475) (lf 16913031292) (lf 47830836371475) (lf 47830836371475)) (lf 846777897163456660) (lf 8255152219) (lf 2089209)) (node (lf 2214830105) (lf 139100905906333) (lf 1008928926708973774) (lf 3195205)) (node (lf 127005875298439) (lf 15503777927) (lf 16712016101) (lf 286744))))) (node (node (node (node (node (lf 286725) (lf 548888) (lf 286725) (lf 286725)) (lf 26940786663461) (lf 14027382981) (lf 15638241449)) (node (node (lf 756683911430455428) (lf 1335403) (lf 756683911430455428) (lf 756683911430455428)) (lf 4228243495) (lf 14966972559) (lf 2056371)) (node (node (lf 84022336846697872777953286) (lf 126458199326806) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 30239925518358) (lf 14967087323) (lf 2040033)) (node (lf 2214797329) (lf 1564735) (lf 53332622934048) (lf 3162439))) (node (node (node (lf 873787397950718084) (lf 100066027552796) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716705222821) (lf 745551) (lf 68726792429613)) (node (node (lf 7674638256168252833928) (lf 11275165736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288703017) (lf 15101206673) (lf 16712130745)) (node (node (lf 32437673631771) (lf 136354743648356) (lf 32437673631771) (lf 32437673631771)) (lf 136901614280873) (lf 12839366271999406604316) (lf 3326217)) (node (lf 29140078370853) (lf 140200551866551) (lf 468429893160960036) (lf 3342673))) (node (node (node (lf 13221666949) (lf 12214255646) (lf 13221666949) (lf 13221666949)) (lf 876603) (lf 7315529805) (lf 17114718439)) (node (node (lf 7748434236364146507923) (lf 139650057355316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959873587) (lf 14832672917) (lf 2072701)) (node (node (lf 121508719730843) (lf 139654889193596) (lf 121508719730843) (lf 121508719730843)) (lf 16845889723) (lf 1826911) (lf 3309861)) (node (lf 125905424130181) (lf 565315) (lf 495453140528414758) (lf 3309933))) (node (node (node (lf 11208417415) (lf 12214255651) (lf 11208417415) (lf 11208417415)) (lf 4094009381) (lf 6376005711) (lf 1908913)) (node (node (lf 810733704834072708) (lf 15301640259) (lf 810733704834072708) (lf 810733704834072708)) (lf 29140413874196) (lf 122609976533143) (lf 69827176546366)) (node (lf 18144022470681) (lf 8389107741) (lf 105784551419033653416149022) (lf 3227955)) (node (lf 88858040197222780681601030) (lf 15369543813) (lf 66527500754985) (lf 98965710602256)))) (node (node (node (node (lf 548871) (lf 15301640216) (lf 548871) (lf 548871)) (lf 57727649128457) (lf 14027366537) (lf 16712016041)) (node (node (lf 918828892453707908) (lf 16912449571) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449600047) (lf 53331750395921) (lf 1126035161941164210)) (node (node (lf 100065692762246) (lf 138552827412566) (lf 100065692762246) (lf 100065692762246)) (lf 105015777091735) (lf 16846151899) (lf 3195139)) (node (lf 123705863938193) (lf 4228309039) (lf 15101305041) (lf 3342663))) (node (node (node (lf 4630585349) (lf 123155772080156) (lf 4630585349) (lf 4630585349)) (lf 6789194545579406164104) (lf 1695949) (lf 13429788191944845393964)) (node (node (lf 5570207763) (lf 139649252048936) (lf 5570207763) (lf 5570207763)) (lf 11215841098488869093392) (lf 6107619411) (lf 8523849851)) (node (node (lf 120407060603027) (lf 15772467302) (lf 120407060603027) (lf 120407060603027)) (lf 136351858458792) (lf 15101305051) (lf 3277077)) (node (lf 55528088969221) (lf 139650796011694) (lf 1062977070778040516) (lf 3244381))) (node (node (node (lf 1543577607) (lf 15033171998) (lf 1543577607) (lf 1543577607)) (lf 1532077) (lf 7315628109) (lf 140203773452495)) (node (node (lf 15944596496389) (lf 123157516910646) (lf 15944596496389) (lf 15944596496389)) (lf 12282405043) (lf 120960373522580) (lf 68726792364093)) (node (lf 8117288054694580748428) (lf 1548349) (lf 53332690001999) (lf 3260711)) (node (lf 8412526040113757855906) (lf 1614019) (lf 127008828350631) (lf 3244399))) (node (node (node (lf 13745036271623) (lf 1335363) (lf 13745036271623) (lf 13745036271623)) (lf 12685025453) (lf 7449731143) (lf 1007699)) (node (node (lf 47830433718291) (lf 876611) (lf 47830433718291) (lf 47830433718291)) (lf 103916265447589) (lf 1108007568553951382) (lf 17114816703)) (node (lf 18144022437905) (lf 95509714816837451367415836) (lf 140202833862875) (lf 3277117)) (node (lf 96218610196615) (lf 12027664488512300269574) (lf 15638257893) (lf 123154966773776)))) (node (node (node (node (lf 1204357) (lf 16643981336) (lf 1204357) (lf 1204357)) (lf 468400752277356552) (lf 127556637982856) (lf 876643)) (node (node (lf 1187857) (lf 98967321215016) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 1712335) (lf 16712130743)) (node (node (lf 18143619768341) (lf 15033262176) (lf 18143619768341) (lf 18143619768341)) (lf 9076653869361651925158) (lf 1810525) (lf 3293443)) (node (lf 319523) (lf 8523341871) (lf 6913040483) (lf 3260747))) (node (node (node (lf 4630683653) (lf 15771861020) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123400) (lf 1794255) (lf 16980484301)) (node (node (lf 10403094675) (lf 117659824472116) (lf 10403094675) (lf 10403094675)) (lf 11879686313) (lf 1794259) (lf 8523833403)) (node (node (lf 981886983818403986) (lf 16643981419) (lf 981886983818403986) (lf 981886983818403986)) (lf 8254890043) (lf 15101305037) (lf 3227927)) (node (lf 55528894275589) (lf 4094042145) (lf 1062977070777794724) (lf 3162463))) (node (node (node (lf 2617434119) (lf 1925150) (lf 2617434119) (lf 2617434119)) (lf 1925295) (lf 14832771277) (lf 16040960209)) (node (node (lf 10182836931262867980292) (lf 15772074038) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12282388627) (lf 47834326425623) (lf 563017030879117372)) (node (lf 52229017165847) (lf 33539064504349) (lf 53332689936415) (lf 3195179)) (node (lf 1368103) (lf 1613893) (lf 9076870068535266394278) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 15033172003) (lf 22541666230281) (lf 22541666230281)) (lf 12684992653) (lf 4058707078566841466894) (lf 679987)) (node (node (lf 30238247673863) (lf 16643981379) (lf 30238247673863) (lf 30238247673863)) (lf 846777897163571348) (lf 1794139) (lf 17114833145)) (node (lf 53328528793617) (lf 103915996946589) (lf 140202699612375) (lf 3326271)) (node (lf 127004935774343) (lf 13893165191) (lf 16712016103) (lf 139647641436176)))) (node (node (node (node (lf 1335431) (lf 10469269532) (lf 1335431) (lf 1335431)) (lf 101716705222823) (lf 630851) (lf 1925347)) (node (node (lf 97317584773257) (lf 117659019165736) (lf 97317584773257) (lf 97317584773257)) (lf 1450033) (lf 1712333) (lf 16577781975)) (node (node (lf 13745371906056) (lf 139653010145376) (lf 13745371906056) (lf 13745371906056)) (lf 9076653868811560468630) (lf 68725987057741) (lf 3178761)) (node (lf 1368227) (lf 69823216672815) (lf 59930162520101) (lf 3211601))) (node (node (node (lf 13221568645) (lf 286750) (lf 13221568645) (lf 13221568645)) (lf 483373) (lf 1053962173398220994) (lf 69826438291535)) (node (node (lf 12013723795) (lf 12080472116) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 14698569875) (lf 17114816731)) (node (node (lf 3394345040695296950284) (lf 17046683755) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 12685107355) (lf 16980353229) (lf 3293467)) (node (lf 95119098552453) (lf 34088887386144) (lf 61029808365639) (lf 3342687))) (node (node (node (lf 11208302727) (lf 11274616867) (lf 11208302727) (lf 11208302727)) (lf 1417261) (lf 15906611405) (lf 1941737)) (node (node (lf 99516339626117) (lf 14362001475) (lf 99516339626117) (lf 99516339626117)) (lf 29140480991253) (lf 47834259308566) (lf 1139548160517701820)) (node (lf 3468132018089646800910) (lf 4094074909) (lf 69825364451359) (lf 3326251)) (node (lf 56628540153895) (lf 1876165) (lf 9076870067985174806694) (lf 85771570872336))) (node (node (node (lf 11342520455) (lf 15435874339) (lf 11342520455) (lf 11342520455)) (lf 3288719399) (lf 14966972615) (lf 2023635)) (node (node (lf 47832446984211) (lf 17046683715) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 6376087635) (lf 2089185)) (node (lf 53328528777241) (lf 1135011022429913260) (lf 1144037465621479630) (lf 3227973)) (node (lf 6715398561535624495238) (lf 127008023109831) (lf 1908965) (lf 1335320))))) (node (node (node (node (node (lf 548869) (lf 1597464) (lf 548869) (lf 548869)) (lf 22542605918217) (lf 15637995717) (lf 2040041)) (node (node (lf 9887797121270329483268) (lf 1925283) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3154436111) (lf 8781650092566125265038) (lf 1859795)) (node (node (lf 84023517546408279781031942) (lf 14362173526) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 34088551759894) (lf 16846135515) (lf 139654890193120)) (node (lf 53328528744465) (lf 4228341815) (lf 436900847076114464) (lf 3211591))) (node (node (node (lf 1089541) (lf 10469531676) (lf 1089541) (lf 1089541)) (lf 97318121808009) (lf 876623) (lf 59930162339885)) (node (node (lf 1204243) (lf 15771959336) (lf 1204243) (lf 1204243)) (lf 26941055115281) (lf 1712273) (lf 16712016057)) (node (node (lf 50029859676187) (lf 138553766936676) (lf 50029859676187) (lf 50029859676187)) (lf 101717040857256) (lf 12839492374438441861148) (lf 3326221)) (node (lf 55528357437477) (lf 140200551833775) (lf 486444291670442020) (lf 3162451))) (node (node (node (lf 13221798021) (lf 548894) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318609442) (lf 5436448781) (lf 16040911055)) (node (node (lf 1220629) (lf 12214362166) (lf 1220629) (lf 1220629)) (lf 3691405331) (lf 14765670596) (lf 68727732019293)) (node (lf 121508719763613) (lf 12550824091) (lf 53332690034775) (lf 3162407)) (node (lf 125906229502117) (lf 581699) (lf 468430992672604198) (lf 3342701))) (node (node (node (lf 13355901063) (lf 12215148598) (lf 13355901063) (lf 13355901063)) (lf 7315234853) (lf 7449747535) (lf 1712305)) (node (node (lf 1237015) (lf 15302418532) (lf 1237015) (lf 1237015)) (lf 32988905898004) (lf 135804653068439) (lf 69827176415294)) (node (lf 18144022470673) (lf 68723570810925) (lf 105785658228184424664121374) (lf 3277107)) (node (lf 88859811084653856798556166) (lf 1630279) (lf 66527500738601) (lf 100065222246416)))) (node (node (node (node (lf 548883) (lf 15435874328) (lf 548883) (lf 548883)) (lf 468400752277372964) (lf 127557309087940) (lf 1925227)) (node (node (lf 17043571204103) (lf 16912769148) (lf 17043571204103) (lf 17043571204103)) (lf 4058562945784431820814) (lf 1513254010252525584) (lf 17114800375)) (node (node (lf 117657878806662) (lf 139652339056726) (lf 117657878806662) (lf 117657878806662)) (lf 101717107859607) (lf 14967070875) (lf 3227907)) (node (lf 10805805200) (lf 4228309023) (lf 15101304993) (lf 3162443))) (node (node (node (lf 1409392645) (lf 125354795368476) (lf 1409392645) (lf 1409392645)) (lf 8560118009301034123428) (lf 1679555) (lf 16980484325)) (node (node (lf 1812127763) (lf 100067638165556) (lf 1812127763) (lf 1812127763)) (lf 11879702697) (lf 5839151123) (lf 8389615707)) (node (node (lf 102265051635858) (lf 136354877866086) (lf 102265051635858) (lf 102265051635858)) (lf 1531963) (lf 16980353243) (lf 3293461)) (node (lf 29140078338053) (lf 4228358193) (lf 1062977070778040484) (lf 3277149))) (node (node (node (lf 2617319431) (lf 15301640222) (lf 2617319431) (lf 2617319431)) (lf 1925293) (lf 6241755149) (lf 140203773452463)) (node (node (lf 29139004497941) (lf 125356540198966) (lf 29139004497941) (lf 29139004497941)) (lf 12550840499) (lf 14765555860) (lf 68727664902236)) (node (lf 8117414155484147122316) (lf 4094124085) (lf 69825498701911) (lf 3309863)) (node (lf 8412490009117514285188) (lf 1630403) (lf 131407143297191) (lf 3285391))) (node (node (node (lf 22541666164743) (lf 1597603) (lf 22541666164743) (lf 22541666164743)) (lf 12684992677) (lf 5302181903) (lf 1007667)) (node (node (lf 17044108140551) (lf 1925187) (lf 17044108140551) (lf 17044108140551)) (lf 101716973625493) (lf 1108003719927611542) (lf 17114783983)) (node (lf 2214846489) (lf 103916399665309) (lf 123710025162959) (lf 3309885)) (node (lf 127005338443943) (lf 12027736546106338197510) (lf 16712016103) (lf 15771762704)))) (node (node (node (node (lf 1335429) (lf 16912449560) (lf 1335429) (lf 1335429)) (lf 97318121824421) (lf 127557309087880) (lf 1007723)) (node (node (lf 26939175854089) (lf 100066832859176) (lf 26939175854089) (lf 26939175854089)) (lf 11745419407) (lf 15101206735) (lf 17114783975)) (node (node (lf 13745439023113) (lf 15772418144) (lf 13745439023113) (lf 13745439023113)) (lf 9076653869361651925142) (lf 68725987057755) (lf 3318163)) (node (lf 417827) (lf 8523341855) (lf 15504023779) (lf 3293515))) (node (node (node (lf 4630814725) (lf 136349911810076) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034107016) (lf 1925327) (lf 16980484269)) (node (node (lf 12013707411) (lf 123157382692916) (lf 12013707411) (lf 12013707411)) (lf 11879686289) (lf 1728659) (lf 17114833147)) (node (node (lf 1286173) (lf 16644923512) (lf 1286173) (lf 1286173)) (lf 4228341811) (lf 16980386013) (lf 3277079)) (node (lf 88253503491431971867082756) (lf 34088887386144) (lf 1892455) (lf 3211615))) (node (node (node (lf 4764917767) (lf 16643981342) (lf 4764917767) (lf 4764917767)) (lf 1532067) (lf 14832738501) (lf 1958121)) (node (node (lf 99516339626131) (lf 136351656640566) (lf 99516339626131) (lf 99516339626131)) (lf 12550824083) (lf 52232641372183) (lf 68726725247036)) (node (lf 52231030448159) (lf 68723570860085) (lf 69825498701855) (lf 3244331)) (node (lf 30239724216359) (lf 1459208065340948484) (lf 8781695141208057757862) (lf 3187075))) (node (node (node (lf 9740061023700435124228) (lf 15033720928) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15906349229) (lf 14027448519) (lf 67076786634802)) (node (node (lf 47830433718279) (lf 16644595832) (lf 47830433718279) (lf 47830433718279)) (lf 828761849185206420) (lf 6376104027) (lf 2089213)) (node (lf 6509830175) (lf 139100905971885) (lf 140202699579599) (lf 3350935)) (node (lf 100617059360903) (lf 15503909063) (lf 136904835915945) (lf 10469212184)))) (node (node (node (node (lf 1597575) (lf 10940022812) (lf 1597575) (lf 1597575)) (lf 97318121824393) (lf 745549) (lf 2056427)) (node (node (lf 6493974569610265067656) (lf 123156577386536) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719401) (lf 14027432081) (lf 16577781943)) (node (node (lf 17593863946248) (lf 126459138850916) (lf 17593863946248) (lf 17593863946248)) (lf 101717107974313) (lf 53332555702301) (lf 3211529)) (node (lf 1466531) (lf 69823216672799) (lf 59930430971973) (lf 3244369))) (node (node (node (lf 11074117765) (lf 1335326) (lf 11074117765) (lf 11074117765)) (lf 876589) (lf 1679437) (lf 69826438291503)) (node (node (lf 14161207443) (lf 15772057652) (lf 14161207443) (lf 14161207443)) (lf 3691421747) (lf 14832787653) (lf 17114816699)) (node (node (lf 3394471143134332141588) (lf 17047576702) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 16845873339) (lf 14832738461) (lf 3178789)) (node (lf 125905692598437) (lf 4161142816) (lf 61029808365607) (lf 3178861))) (node (node (node (lf 13355786375) (lf 11275624488) (lf 13355786375) (lf 13355786375)) (lf 3288703013) (lf 15906480269) (lf 1941713)) (node (node (lf 10537312389) (lf 14362894422) (lf 10537312389) (lf 10537312389)) (lf 33538661720085) (lf 51682885550102) (lf 2089087)) (node (lf 3468267126628559306766) (lf 8389107765) (lf 69825364418639) (lf 3178801)) (node (lf 56627600613383) (lf 1613957) (lf 1908841) (lf 9663922192))) (node (node (node (lf 9731907717) (lf 15436374118) (lf 9731907717) (lf 9731907717)) (lf 4228259887) (lf 16040714439) (lf 2023603)) (node (node (lf 47830836371463) (lf 17047249022) (lf 47830836371463) (lf 47830836371463)) (lf 34638307581975) (lf 8255168603) (lf 2072825)) (node (lf 2214830097) (lf 1135011022429913244) (lf 1843297) (lf 3260741)) (node (lf 8486285992611741450374) (lf 118211393151111) (lf 15638241449) (lf 11274616856))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a44a3c38f0775 0xfa42a684d89293 0xc4c33f831a9297 0xc6e16683168627) (w 0xe7c4a6c6ad0dcd 0x254633686e6929f 0x13a24a9c55109bd 0x253a4aac6990aee)) (q (w 0x14742c249578aae 0x1bc039801092b3 0xe740eb830092b7 0x1cfc3ab81b9048e) (w 0x1c24387870b0e22 0x1a242ea495d8022 0x19bc181495f8cfe 0x136a4b1c6e712c3))) (q (q (w 0x36401249658cea 0x259e26384c9008a 0xc0a4b4c6830991 0x25b6080896b857e) (w 0x1b4a4b7c69909d9 0x8a417a49718d5a 0x40426e497385f2 0x13ac33e84f092eb)) (q (w 0x13c62b783f109d7 0x38c4bbc3df0995 0x25ee06782e292f3 0x25fe33a897d86ba) (w 0x1d324a9c0f312a5 0x16542e1474d8f9e 0x260e3ec87909303 0x26162fa86910d51)))) (q (q (q (w 0xf744c3c62f0b59 0x262e1fb84ee9313 0x13644c6c66d0dc5 0x26461ec84c6931f) (w 0x1b9a4c9c3f909d5 0x178448849958722 0x26663998104932f 0xbd24cdc1bb04b5)) (q (w 0xa1c180499d8cfe 0xf6426742878516 0x267e15f82e48517 0x19bc16086e30745) (w 0x1a3c349890e9343 0x269634a86a89347 0x1c5c39c49a78c1a 0x1d6c3dd87968e2f))) (q (q (w 0xc6239cc2470856 0xb4417a49a983e2 0x36c01249ab81b6 0x11bc239898e935b) (w 0x11ce30686a888df 0x1d72306c3f90049 0x13223aec2470e36 0x1a6c18b498f8966)) (q (w 0x26c64a884d8935f 0x1cd24d9c6730b49 0x150426447358faa 0x14c429f843c936b) (w 0x10542298416936f 0x222c47b80249373 0x14fc06c84ce91ef 0x153c2c449bb87b2))))) (q (q (q (q (w 0x7cc34f85da937b 0x27060f58312937f 0x13324e1c3a504b5 0x70c1ee82f90d16) (w 0x18361e7860c938b 0xc624e3c6b30dcd 0x144a4e4c67d0d16 0x1d6c12349cb8d72)) (q (w 0x273623f86508eb7 0x273e28284570879 0x4b625e812d0a25 0x924e8c95109b5) (w 0xc62424c83f1092 0xda436949d38d42 0x26dc4b349d58a42 0x26b607189ac92cf))) (q (q (w 0xb8a4dbc6fb121d 0x7cc46589d7857e 0x276e29086d293b3 0x22744eec1ab05cd) (w 0x117421e49d993b2 0x10c26584cf096a 0x16c410c82730396 0x276448183dd0b5a)) (q (w 0x67445a80cf06ba 0x276634886a91212 0xe0420c803b05f1 0xf64267853d08aa) (w 0x12d425b843d004a 0x141c34649df8d16 0x9421e82d113c3 0x132c26483df07b2)))) (q (q (q (w 0x133a4d6c9ad13be 0x9429f83d901be 0x259c25a84b7087a 0x278e29f828a93bf) (w 0x10624f2c4b5087a 0x1b4a4f3c48900d6 0x273c26449e98a2a 0xe4418049cf8996)) (q (w 0x2004190880293d7 0x27be4f5881893db 0x20344f8c3dd0b61 0x10624f9c1a30356) (w 0x27de1ec89f5893a 0x27924fcc2bf0601 0x94c4d6896701c2 0xb824b3c1fd0492))) (q (q (w 0xafc4d6c9f306d2 0x88c4fb49e59002 0x27ba4f2c9e50ffe 0xafc4f288170dea) (w 0x205a4f2c80103aa 0x20624d6c6ff135a 0x19bc36949ef8de6 0x205c29089ad13e7)) (q (w 0xc8c3ff835d0dfe 0x1aa440089e51006 0xc941908966935b 0x205a4b3c6a9033a) (w 0x279635586b913aa 0x206437983850601 0x14bc40b836912e2 0x204c4e784c90a2a)))))) (q (q (q (q (q (w 0x12d434682bd1002 0x14144f589ee939f 0xb641ef8341098e 0x200c4e780b7004a) (w 0x279434682bd0612 0x20044d6843d096a 0x1aa44ef87f712ce 0x67434883cf07e6)) (q (w 0x173c2e4806903aa 0x921a0c8130b9a 0x132427680450166 0x12cc283850d098e) (w 0x26b60bb87f88b9f 0x273e21589830f95 0x27be1ca89e58c82 0x26524fdc1a3041d))) (q (q (w 0xefa4fec9eb0cde 0x28060bb89ff872e 0x1d5c501c7d50e1d 0xddc12d4a058022) (w 0x280c3c94a0786e2 0x282621580111407 0xbda505c3650da5 0xafc170499b9336)) (q (w 0x283e3ea8792941b 0x168a501ca030855 0xb3417b4a118cd6 0x28562a784d89427) (w 0xb5e16b86bb0d19 0xdce1b9837b04b5 0x31238cc71b0e31 0xb4c346471b85a2)))) (q (q (q (w 0x286603f8418942f 0x96a50dc1ab041d 0xe444fc4a1d85a6 0x288635c868c943f) (w 0x288e148821d03f9 0xf02512c6bf04b5 0x3e426f4a2786be 0x3cc08f4a298a9e)) (q (w 0x28b6244858a9457 0x28be388870f0021 0x47a518c34d0da5 0x1d743e94a3380ea) (w 0x28de073811a946b 0xc5a51cc44b0d9d 0x28760ce81f9143a 0x96a51dc2cd05e5))) (q (q (w 0x28141234a3d83de 0x28fe31086ce940b 0x91a520c3211425 0x19cc18047578eae) (w 0x291633585a09487 0x96a3c9c7930855 0x24fa1b7c37506de 0xcfc4cd43758df6)) (q (w 0x25124cdc61f0d0a 0xbd2523c6fb0dfe 0x22413d4a4984de 0x29360c485889497) (w 0x256a527c3211475 0xc1a387c7110e1e 0x19bc373471181e2 0x1c2c384801094a3))))) (q (q (q (q (w 0x1c2e1cf87108e13 0x161205fc0bf0d19 0x3e426e4a5382fa 0x295e07384de94ab) (w 0x1612512c61f1449 0x3d408f4a598a8a 0x28ae0b88a2a94b7 0xc1a52ec0c70235)) (q (w 0x6745114a5f871e 0x298607988449447 0xa34320838b1469 0xc1251ac6e30dce) (w 0x14542644a63857e 0x259e1f9896694cb 0x259a533c6c5148d 0x17240348691079e))) (q (q (w 0xc9435449678b9a 0xc12534c5c90d22 0x16c2535c4dd0cea 0x19d426e4a6d87ca) (w 0x259e12a896694df 0x7f4538c3210d51 0x6743488a6912ce 0x4824b3c5c900d2)) (q (w 0x75450f4a6981a2 0x6741e789de94e7 0x254c42249df80d2 0xf9c1fb8a731196) (w 0x27cc1714a738682 0x1a3415e82e294eb 0x236a53bc4b50d7a 0x277a53cca730df6)))) (q (q (q (w 0x29ee53983f306ea 0x29cc53ec6fb1075 0xafc1af897b14f6 0x29cc523834114f2) (w 0x275635689d492f7 0x249a539c3e5099d 0x129c20c83dd13ba 0x48403580750fe6)) (q (w 0x20e4067835d0312 0xd042e483f313be 0x25ec0f988ab1276 0x27a42634a798dfe) (w 0x27a6355868307b2 0x31c1ee89dd105d 0x10f428384c9098e 0xf3c4ef882113d2))) (q (q (w 0xfcc341861f06be 0x27a653c897b03e6 0x29ee44e854f1159 0x29fe25b82d50d19) (w 0x153c540c6fb1189 0x2a1607c8a6a9507 0x7544bd88af116a 0xfdc4b3834107ce)) (q (w 0x1484541858492f7 0x22fc4ef81891046 0xfcc4b38341116a 0x280c4ad4a8387ee) (w 0x29ec49e889111fa 0x10641ec843d14ee 0x140422384890a9a 0x162c2c2806b01da))))))) (q (q (q (q (q (q (w 0x48408d813f0282 0x33c29089d913aa 0xfdc4b385cd079e 0xd040c4897b0646) (w 0x1a4435483f306be 0x29f209fca830b92 0x20ac34684ab142a 0xf9c4ef813f13d2)) (q (w 0x25ec18483f70b9a 0x172434886a907e6 0x28541ba413f9506 0x187c484868d0956) (w 0xfdc2e683e7027e 0x1a44354897b0612 0x29e4461413f8b92 0x4fe37f8967027e))) (q (q (w 0x123a0a0c2bd05ed 0x13b21a0c7bb0f46 0xd1c34645c98966 0xe5c37343498692) (w 0x10ac4c187b68b9b 0xf024b3c56912b7 0x9bc1c0497b8556 0xdfc12683829307)) (q (w 0xe0e382891c86ff 0xf5426749d9827e 0x27a625984ca93bf 0x280e1b2817b0781) (w 0x17324ecc6fb13b1 0x19c42e145cd8ac6 0x49c39c4a7789ba 0x9341d54125824a)))) (q (q (q (w 0x165c2ec41278492 0x13a253cc6910bd6 0x15ac2744a7d8ade 0x12ec2774a838972) (w 0x2a263508109150f 0x1dea545c10911ed 0x2a363ce877b8fb2 0x2a3e03380690631)) (q (w 0x2a4631e863f0e71 0x1752549c6710b8d 0x158c4a74a958b2e 0xdac31286d4952f) (w 0x1a442f586a886d7 0xbd419d89829533 0x2a4c26e498385ee 0xe401d82fa9527))) (q (q (w 0xc4403281fc9537 0x17c2ec4a9d852a 0x2a8634482f2953f 0x4222fc45f0119) (w 0x77449747198e32 0x2a9634b85d49547 0x13aa553c56b09d5 0x1a742ec4aa98ae2)) (q (w 0xeaa555c5970bd2 0xe9c4e14aad8676 0xc6c14a83189387 0x1aec12d8aaf859a) (w 0x16542e24ab18cf2 0x2ad634f831a9567 0x2ab618d8aaf1559 0x171a524ca4905ed))))) (q (q (q (q (w 0x2ab417a4ab78b2a 0xf740e74aad859a 0x105a55cc2f70996 0x44255dc4a30be2) (w 0x1322088c1130036 0xf6c2d641138a6e 0x1ab43724abd8c62 0x2aee1fd8aba957f)) (q (w 0x2092560c6ad0b99 0x20c2561c8d906ca 0x1df2562c93106ca 0x2532507c42b141e) (w 0x9c40e74ac78ac6 0x67454e403f807e 0xfe0cd803e953b 0x1b0a16cc19f05b1))) (q (q (w 0x186c32846c38c3e 0x100e1e784028ca3 0x7f22ccc3d30b31 0x67410041fd833a) (w 0x7fe0ce81fe8403 0x73a31cc6190c71 0x66c0e541cf8336 0x7460cd81d08397)) (q (w 0x7320e9c19b03a5 0x186c4e641cd8336 0x2b2634986a8939b 0x18aa316c6110c59) (w 0x1844314462b8c22 0x7960ca81e48c53 0x79a0f4c19503d1 0x65c16541e7832a)))) (q (q (q (w 0x12c61e484b08597 0xfba1f6c3c707d9 0x64c0db43ef878e 0x190e3098642836f) (w 0x19021ebc3c507ad 0x64c0dc46418c26 0x269e19189a68373 0x11ba50ec69f1439)) (q (w 0x10e42e7446f8abe 0x2a463098a908b9f 0x25724d0c2bf1341 0x1c54008495d8326) (w 0x1c3638680108e2b 0x91a008c7130021 0x1d5412347138ea6 0x91e3ac82468ea7))) (q (q (w 0xb2a3aac7650595 0x1da416547598ece 0xb2e3b182ca8ecb 0x10aa3b1c78f0855) (w 0x1e5421547678f22 0x1e3e3cb842a8ed3 0x12c2215c7990855 0x1e9c25847918f52)) (q (w 0x1cc63eb87308963 0x1e123a3c7d70e8d 0x1f5c3da47858fae 0x1e5e3eb87c88f2b) (w 0xb2a389c7d70e25 0x1f5c3b142cb8fae 0x12c63eb84b08ec7 0x1f023a0c7d90e81)))))) (q (q (q (q (q (w 0x1f6438647998fb2 0x1d4e3ec87528e1b 0x1c823b3c7d90ecd 0x1f543a147218faa) (w 0x1d2e3ea874a8e87 0x1e223bec7d50ef9 0x1f543aa47898faa 0x1dfe3e7877e8eab)) (q (w 0x423d0c7cf0f41 0x1f3c12340118f9e 0x1da63e78768848f 0x1cba391c7bb0e45) (w 0x1eec39e472f8f76 0x1e063dd87808e7b 0x1e8a3c5c7bb0f15 0x1eec3d847a38f76))) (q (q (w 0x1c563dd87148f4f 0x1dd23c7c7bb0f1d 0x1ddc3a847758eee 0x1c963bb87248ea3) (w 0x92393c7770e4d 0x10cc012477791e6 0xf461e880248867 0x921e6c3cd0049)) (q (w 0x23c401247a990d6 0xf0e1e180248f63 0x921e7c3cf0049 0x10bc01243d387a6) (w 0x10e621c8024885f 0x923dac89b0049 0x23ec01247bb91ce 0x1f2647f80248f83)))) (q (q (q (w 0x923e7c8df0049 0x23ac01247d59192 0x1f6640380248faf 0x92403c8e30049) (w 0x1fa4012486b9166 0x9641480248fd3 0x10f2011c0230879 0x6421e482990de)) (q (w 0x7e00f843c8033 0x1dda21ec8871051 0x6842cc4777910e 0x1ea60c887a88b33) (w 0xf0a3d8c8850f61 0x6841e943c390da 0x1ed642f87b487a7 0x1f023ddc87b0f75))) (q (q (w 0x224c3e447c1911e 0x1f3e43987ce8f93 0x1f5a3eac8670fa9 0x1ff43ec47d790fe) (w 0x201e43b88068fb3 0x1fa2414c86310d5 0x207c01247e38fc6 0x1fa650e8312804b)) (q (w 0x25b22e7c6790b9d 0x6ac2d4486b871e 0x6ac4d982e090df 0x12dc1ef83d09137) (w 0x22ce29b84c9099e 0x23261ae835f1071 0x237e16182c11409 0x238e17382e30352))))) (q (q (q (q (w 0x128c2fe83dd0831 0x7c01188f691cf 0xc0a475c9370032 0x1762478c38f0202) (w 0x23ee0f988f38d3e 0xbd247fc39f12d9 0x1a1435f8a490702 0x26ce4e189ae92db)) (q (w 0xf0250ec3970775 0x182c20b4acb86ba 0xd7450e4acd8946 0x98c2258738959f) (w 0x2b462d185a50c22 0x15862b0855b0f1d 0x2b4e1cb838f11b5 0xb3456ac1c105ed))) (q (q (w 0xd7c1b2882295af 0x27240f883d095b3 0x2b6e1ea85a09393 0x175256ec3651291) (w 0x2b863228adf83e6 0xbca571c3d50999 0xfc0a84ae58086 0x2ba60d185a495cf)) (q (w 0x28160ec81df1409 0x271a575c0eb145d 0x33409049c78a92 0x2bbe0ee8ab295db) (w 0x84a578c54b0b09 0x258a579c11f05fe 0x83a57ac39f01e2 0x1cda57bc1950326)))) (q (q (q (w 0xc0a57cc1070022 0x2bf60758afb858e 0x46a57fc5490b09 0x19d41814b0181d2) (w 0xdb4123876c9607 0x2c1e008872c960b 0x23257fc51915fd 0x6b41eb445b88b6)) (q (w 0x19ac584c5a10b46 0x2c3607084c89617 0x2c462598b0f8a82 0x2c4e07580c90235) (w 0xe34579870f0ead 0xf041b083bf070e 0x2c12387cb1315ee 0x7742e34b1384d2))) (q (q (w 0xf0a58bc595162b 0x23aa58cc0db01c6 0xfc44aa4b1b88ae 0x2c7629e899092ab) (w 0xc0258fc0c90e29 0x76c1824b218cde 0x6400f87c89647 0x5f440d4b25927e)) (q (w 0xe6c3734b2782e2 0x1bc077811e9653 0x2cb62d189289657 0x64c0cc85a310f1) (w 0x2bae07a8aea965f 0xc0a598c10b0f91 0x155c42b4b3381e2 0x185c3688938966b)))))))) (q (q (q (q (q (q (q (w 0x185c3674b378c22 0x2cee03983d69673 0x19da59ec2150b52 0x1ac43694b3f858a) (w 0x250a1acc3591683 0x42c5454b35966a 0x9fc14186e49517 0x9fc14186e89687)) (q (w 0xbe4166832a968b 0x1541084b4785f6 0x21625a4c06f023e 0x1efc3164b4b82e2) (w 0x98c2228b4d8ec6 0x1cc1084b4f8c22 0x2d363088b4c96a3 0x2c9e5a58b11164d))) (q (q (w 0x2d0a5a5c2631699 0x2c8613f827d1642 0x1e6a5a9c0350b51 0xc025aac48f0ec6) (w 0xf2c5844b578732 0x123c3ce877b0ece 0x1a741fb84e896b3 0x2d76131862c96b7)) (q (w 0xfe41f880230799 0x132426584eb0a5e 0x219c2598979163a 0xb145ab4b5f91aa) (w 0x1efc2d28713040a 0x18b443483c50796 0x1e0a5abc611169a 0xd45b0c3d70e32)))) (q (q (q (w 0x6b45044b63878a 0x16842d486150796 0x3d45ab8b2f16c6 0x2c22504c5490152) (w 0x1e645ae8b590c2a 0x2d66247879d0ef6 0x2d7a5b2c6a10b91 0x31c0738b6513d6)) (q (w 0x82c1028121023e 0x11142d085a90ce6 0x2d7a5b3cb590882 0x39c50485c90d42) (w 0x1234090811f018e 0x2d9c03a82a70542 0xa8623285450a92 0x216a504c6f711b5))) (q (q (w 0x2d642a58b5f8dee 0x39c2e4454b88ca 0x82c504811f0d42 0x152c22084450b52) (w 0x824182454b8a8a 0xd40904b67823e 0x6b403985a916d3 0x2d9c07580f50e1a)) (q (w 0x2d745978b090ce6 0x1e74214877b0f32 0x15a25b5c48f16b2 0x3d4078870d0f6e) (w 0x19cc0d68b6701d6 0x11142d085a9165e 0x2dac20e841f0882 0x17222a5c4650a96))))) (q (q (q (q (w 0xaac2a54b6d8d32 0x2c9c2c2858b0542 0x10ac1c5875c8543 0x152e469829f0776) (w 0x1d5a5b7c6150b45 0x21625b8c3370eaa 0x19043724b738aae 0x2dde33985c696eb)) (q (w 0x47c5b389310412 0x13a407383e707ee 0x1f025bcc4b30b92 0x25e45bdc10b0212) (w 0x1a6446c84b30b92 0x1a645bc8545128a 0x15141508b73128a 0xc1a150cb270b0a))) (q (q (w 0x2ce2593c27f04fa 0x1b143834b398c22 0x2de62bf86df16e7 0x18945bec2610dad) (w 0x2e061a98b4096ff 0x188c2208a450d9d 0x2ce41a0875a9707 0x2e042c58b8308ca)) (q (w 0x2a36546848e970b 0x64c0cc85a507ae 0x2dfc14f8b85000a 0x6242c58b8308ca) (w 0x16762ce867696ff 0x2dfa583cb0701a9 0x2d1a150c2a10556 0x6242c24b7f8346)))) (q (q (q (w 0x2362150c2a1170f 0x15c2e34a099412 0xa0c13e8ab29713 0x2e362ca85a29717) (w 0x2e3e23584710b85 0x2da25c8c78307ad 0x2a438c4b6980e6 0x82c0d68121023e)) (q (w 0x2e2602a8b889727 0x2e560d680350b49 0x16825cbc44107ad 0x6b45a94b998b2a) (w 0x1c245c98b5096a7 0x123a5a8c7bf0f8e 0x2d325c9c425083e 0x2b442d1823d089a))) (q (q (w 0x112422685a89737 0x2e7e0648528973b 0x1e4c3b48a2f0f5e 0x2e8e063898e9743) (w 0x11345a54ba58242 0x11245b2854a974f 0x147c39680d48a97 0x168430a8739048e)) (q (w 0xd341dd838b0a96 0x39c06380a9168e 0x82c0d6811f0242 0x62410182db0346) (w 0x13dc2a282a5053e 0x1f2c5ba454b8aa6 0x185439c87670716 0x2e742d18b8d0cd6)))))) (q (q (q (q (q (w 0x31c195814096eb 0x152c09082fd13d6 0x2dd40d1820b040a 0x13dc2a98ba7165e) (w 0xa7c0c482a10406 0x1d743e34141854a 0x2ea63088b5d0a97 0x2eae30b86130dc5)) (q (w 0x1b8a5d6c51901a9 0x1ce42338b090cd6 0x1d743968783175a 0xeec1c58ba9048e) (w 0x31c0548b47069a 0x82c0d6811f0242 0x80c16d81a30326 0x162422182a5053e))) (q (q (w 0x271a5d6cbab0312 0x2e9e5d48ba70716 0x168c5c6866b1469 0x168a5d3cbab174e) (w 0x1b8c1c5866b1752 0x110c5d384670dd2 0x1f143c083d6974f 0x66459785a516ba)) (q (w 0x110c5d68ba7000a 0x62415081410b12 0x2c220a0c2a5053e 0x1ad437286410b2a) (w 0x1ce43e5877d0716 0x1b9a584c7670f26 0x2ec61c58baf8d6a 0x2e9e2c48bad174d)))) (q (q (q (w 0x2ec43988557020d 0x2ea45ab811f0f7e 0x16942d0820b16ba 0xf141e5841d0852) (w 0x108c434800d001e 0x62414f82a50282 0x2e8458087188283 0x1cc627b89670856)) (q (w 0x3243be87ad0a51 0x46a3d6cb6307ae 0x2d8c2d249679746 0x2d9c08d8673058e) (w 0x19a25abcb9d1692 0x24c432285f1094e 0x174a5d1c9450fe6 0x19142f88bad87ee))) (q (q (w 0x31c28a898e9767 0x2ede2ca8b88976b 0xe241dd833302bd 0xcce5958a2f0eae) (w 0x82c0908bb50541 0x18545cd4bb98312 0x1cc65ce84f70e62 0x1e641eb8b5d0b51)) (q (w 0x1e66247879d0ef6 0x2e745a487310b12 0x2e7a5cdc11f00e6 0x2d743e28b510f4e) (w 0x2e6c21287ad0b52 0x47c08d80730412 0x1e625a8cb9d1692 0x2e340f44799973a))))) (q (q (q (q (w 0x1f1c3a48b5d1737 0x48405487190e1a 0x1e642c44b9f8422 0x129c20947318e62) (w 0x1fd42f883f70f33 0xd4409d4bbb9266 0x1c9c3d380870a52 0x2d745d487c70f8a)) (q (w 0xf5437b8bba8277 0x2e7409dc13b0b52 0x174c2c985a29777 0x19142f883f70c42) (w 0x2eec4a289311746 0x2adc14e8a090d42 0x15542358af9015e 0xccc57c4a09884a))) (q (q (w 0x2e7409d88589747 0x2adc5d180e9015e 0x28242c4846308d2 0x45c3988425084e) (w 0xa945cf806b0412 0xa7c5a88b9d1692 0x7a209dc1890556 0x2d742ca87bf0e8e)) (q (w 0x2da410885a90b4a 0x2d245ce813b00e6 0x6240a082a11772 0x214c3ab413b853e) (w 0xbec1a683bb070e 0x3d407880c7145e 0x6b408f812101d6 0xa9414f81a30416)))) (q (q (q (w 0x2d745b085a88e63 0x28265ce87190f8e 0x109427b8b6b0b11 0x2d743e287a70a52) (w 0x2da409085a9019a 0x2d440758a0900e6 0xcac3988b49173a 0xa84101813b05fa)) (q (w 0xa7c15581890282 0x1cc637b88908277 0x1bdc47e4a09911a 0x504504813b11f2) (w 0x162423386e28277 0x18445b741418aa6 0x189413086d09413 0x1854165867696a3))) (q (q (w 0x1cac2588763048a 0x2a458380d501ea 0x82c0d6811f0242 0xb2e1c583ba848b) (w 0x28245ba87390d9a 0xb6c0c48141048a 0x2d0c29085170a3a 0x2c32122c6ad16a2)) (q (w 0x2dae4138b5d8966 0x2b8e25980e115c5 0x64c0cc881d0b4a 0x1676363859c96df) (w 0x1622363ca450da1 0xdba522c569091e 0xcdc2ce4b7583f2 0x1c4c1a983bb0d8e))))))) (q (q (q (q (q (q (w 0x14741eb8a45084e 0x14542908b6f0a2e 0x12c43bf87a10f2a 0x2c1c395872d01de) (w 0x47c09080a901aa 0x6b40c482ab053e 0x145c16d825f0416 0x14845b58b6f048a)) (q (w 0x2a458342458a2a 0xccc23485888963 0x1c6457c842b0aaa 0x11c1e6472d8312) (w 0x2e7e5ae881a8eff 0x145c28e872d01d2 0x14542908b6f16d6 0x1cb60c48b491412))) (q (q (w 0x1d4c38b8389020d 0x7a41dd87490e9e 0x16942d485950d9a 0xc0398b690422) (w 0x14845b7872d1412 0x1cb60c48b490a2a 0x2e8e1a983890775 0x62428a872d12cd)) (q (w 0x19cc1c383008e5b 0x4842d2875b0412 0x28242588b610e2a 0x2d8607582a5053e) (w 0x16a417f86cd0775 0x2d840398b690422 0xa945a4872d16ae 0x147416d8189053e)))) (q (q (q (w 0x14542908b6b16de 0x4ee150813b048a 0x2d42122c28102b5 0x20ba140c6251422) (w 0x145409d852116ba 0xfe406d87ba8543 0x12cc27789790992 0x1a845a8c0e70e5b)) (q (w 0x2d5e28a8967119e 0xeec38a83510eb5 0x24a4090839100e6 0x1cb42648699018e) (w 0x12cc47288791242 0x259c07a80eb01ce 0xa7c1528b11105e 0x296a396cb570a2a))) (q (q (w 0x1cb44934a5b80de 0x2d5e0b8884e8e5b 0xa8609d82a10e5a 0x42c08489790f75) (w 0x1cb635085c90966 0x7745b0c0330421 0x1a74039891f0242 0x39c07585c90e2a)) (q (w 0x2da652d88e510f2 0x47c16380730e29 0x24843ad8b6916ce 0x2d9e52d88e510f2) (w 0xd444938b11105d 0x2d9c1c383bb06a6 0xa7c0c4872d119e 0x6242c28545054a))))) (q (q (q (q (w 0x2df209dc13b0542 0x5641d142a184c6 0x3a4199472d8aa6 0x2cf40d681410746) (w 0x1dc4396858908d2 0x1ce438987530ef2 0xf041df833115ee 0x1cb60708b468667)) (q (w 0xe4c5cf4b119076 0xd8c4b383bf0666 0x2b8c2d043338782 0x1b2c19986151066) (w 0x147428b85210d9a 0x2e6a199c3c10a2a 0x69c134820f1692 0x1dc43b987530e9a))) (q (q (w 0x2c2c0a0474d95ee 0x146428f878f0c5a 0x1dac3bc87bf06da 0xe8c57b87130eb6) (w 0xefc1e083310e9a 0x7a43a887828e9b 0x2d24571cb8d167a 0x69c134820f173a)) (q (w 0x8523a6c3c10e9a 0xcca585c1ad00e6 0xcce28a852116d6 0x1c541b680c91601) (w 0x2c06389875b0ed6 0x9a41078b9d15c5 0x1d345958b01034e 0xf041df833115ee)))) (q (q (q (w 0xf54263474d9616 0x184430a85a10966 0x13dc5c9858895c7 0x110c2b485889603) (w 0x1e9c58085290836 0x1db43b787950f42 0x262a3b7c36d0ed6 0x216437b89330966)) (q (w 0x4e451b88450d42 0x84c03a876f1566 0xa341ca8393050a 0xefc19882db0472) (w 0x152c31641398782 0x10745b585a106c2 0x4e43a683c50796 0x145416d833315c6))) (q (q (w 0xf041df833115ee 0xcce10383048273 0x1c5459e82c701d6 0x2bdc389875b0ef2) (w 0x68c396454b9616 0x2dac2a58a091066 0x147429086cd06c6 0x152e1a685150406)) (q (w 0x46c3ce8b010f59 0x2e7459e82ff0ef6 0x69c134820f0b52 0xbfe52d8b0b15ee) (w 0x1e6c3de84231489 0x1d7428c870f0a3e 0x2b8c17f876f0e26 0xe441c780750a96)))))) (q (q (q (q (q (w 0x4e452d8af3071a 0xcc457b851505b6 0x4e609d83c1077e 0x20ea17fcb5d1049) (w 0x155c4a6454b96ba 0x1dbe07187c08e5b 0x176a3bdc0c70241 0x2dfa3d6c6990c8a)) (q (w 0x1ef60908215018e 0x291625980e10999 0x5c40be8515173d 0x2b9c5a341398272) (w 0x2b9e1c286e695c7 0x13aa3bfc19b0efd 0x1614580c0e70a8a 0x1ef610187bc967b))) (q (q (w 0x2d1a5a4c5530dcd 0x2db4073811b018e 0xa1410781a31622 0xd341b18753072a) (w 0x80c1e083bf1702 0x2ce42c2854515ee 0x2e0c247879d0276 0x4e42c5858508ca)) (q (w 0x2d9e1b283c09623 0x2c4603a813b1622 0x41a5b4c393077d 0x2bcc14287570e6a) (w 0x2ce457b83bf1702 0x484054821300aa 0x5641df4735823e 0x47c10a81a70e6a)))) (q (q (q (w 0x4ec58887358b0a 0x11045464af38272 0xa145894a8d972e 0x2bdc1078a090b52) (w 0xe545824b118662 0x2e4c24785690842 0x1dac3b687950f42 0x2bdc58881a706da)) (q (w 0x7a21b6c33108ca 0xf2c2ca874b0e1e 0x28242d282850eae 0x15a61df8af7041e) (w 0x21c24787270f49 0x10742474087888e 0x4ac39d87a10022 0x21c09e80af0a02))) (q (q (w 0x68c5a380c70236 0x2a341b683610ad2 0xcc43de806f00ea 0xb6c1e083bf069a) (w 0x11945858af70406 0x15a2008c58b0b0a 0x68c2d48b1104d2 0x1d40638a8d168e)) (q (w 0xd340ac87bd0236 0xb6c1e083bf0712 0x2cac2328b0b0406 0x16142c5813b0022) (w 0x1b92043caf30272 0x3c418240af8d6a 0x132c22b85428257 0x21e0c480868273))))) (q (q (q (q (w 0x1a6409ecb5112cd 0x8c1e741598312 0x2554274801f06db 0x12cc298853f12f2) (w 0x248c43d8b67105e 0x14542c285450d32 0x249a0acc18902b2 0x21c09d81590dee)) (q (w 0x24a41cb884e82b3 0x4ec0c483bf02b2 0x1f143154087810e 0x1f4c320413b8f1e) (w 0x247c34e813c82b3 0x4f604385e70bca 0x14542598a5909d1 0x247c1fb869d027a))) (q (q (w 0x2d5c04385e70bca 0x1332043c0870bce 0x4f6343859315b6 0x1de436883530e25) (w 0x16a42d183d70cd6 0xa9414f80730416 0x2d1c5ba88ca888f 0x2d4c25881a301ea)) (q (w 0x111c08f81210422 0x188409e85d503aa 0xb6c2f886450cd2 0x21c443989090406) (w 0x20ac070890711ba 0xaac3f584a7053a 0x2d8c0d685a4888f 0x4845c480a90962)))) (q (q (q (w 0x283a280c595023e 0x2adc55983d708da 0x1cc10582090b4a 0x111c48285950a02) (w 0x241c46e887105b6 0x19142ea44478bce 0x24140ea85018be2 0x4f40d18b8d041e)) (q (w 0xf041a686cd168e 0x145c41580e1088e 0x179c10185210a3a 0x111e37b890c827b) (w 0xa341df413d827a 0x1e243e68643053e 0x2bbc55b846d07da 0x24144658a5b03ba))) (q (q (w 0x1b7c2f386970d36 0xa7c1528b848ad3 0x1c3e2f385850556 0x38414289fb168d) (w 0xd8c03a882b170a 0xefc39a8b67069a 0x2434387c70f0782 0x15a409e85850dee)) (q (w 0x4f62f388710406 0x1d6a165c3530595 0x1ce22b4c29f054a 0xf041df8363072a) (w 0x5043c782cb0ad2 0x1c9e356851d0a2e 0xa9414f85e7174d 0x179c5a58b088e6b))))))))) (q (q (q (q (q (q (q (q (w 0x2d1a3b5c2a5053e 0x68c3b6c0e106f2 0x1e5628f8b9d1056 0x1cd427b85530ed5) (w 0xe543a647358e4e 0x1e5439a83bf0722 0x80c16d8727121a 0x179c48388dd10e2)) (q (w 0x1cd61ca83be8e4f 0x281c32481f90ba9 0x232c34f85f1168e 0x4844f58905018e) (w 0x81433985930b2a 0x16a42d081a30416 0xaac5a78b590882 0x155c5bc890d0022))) (q (q (w 0x16142c584650a92 0x80c09e890f0e4e 0x179c46e88731212 0x1c3a09ec0871206) (w 0x179c2c288710406 0x240c09e8515088e 0x1b6c5a34447810e 0x68c1058121018e)) (q (w 0x2d3c5ac84410b52 0x119446e82030556 0x14542c285490b16 0x155c008890d0bce) (w 0x2de42f385150b0a 0x240c09e8447121e 0x7c3e74011810e 0x4f648480230032)))) (q (q (q (w 0x212a223c68b0991 0x46043801102e2 0x174a043c7730745 0xfdc32284f30d0e) (w 0xe1c1dd470f8be2 0x188c367472786a6 0xefc14f82a50e72 0xe4435685530a92)) (q (w 0x1bca3a6c9951702 0x174c54e876b8d02 0x1a7432287ad0e1e 0x2a2c276470f87ee) (w 0x292455c47738d42 0x1e564bc82d101b6 0xfe427486991669 0x1dcc195879511ee))) (q (q (w 0x12cc4bc888b0a8a 0xfe408584ee8f5b 0xfc458d47bd8d42 0x2a2426484cb0a1e) (w 0x23dc08480db018a 0x25e416687730f7a 0xf6420847eb8966 0x15d402d88eb093a)) (q (w 0x1a644aa84e909de 0x265248fc3f90966 0x247c4a189678d5a 0x235c195879511ee) (w 0x12cc4bc87ad0fd6 0x44485888b0406 0x283e37b89408f5b 0x1b7252ccbb10e71))))) (q (q (q (q (w 0x1ca404846bb8d76 0x1ca638588568123 0x105c39485f11545 0xaac3f884a700f6) (w 0x1e5447b83f9077e 0x25e446b832b0722 0x283c4a184b30fd6 0x242c44582030f5a)) (q (w 0x16542d247298022 0x1fae3e886408f5b 0x132a387c5f10e1d 0x12cc5ad4a8d87b2) (w 0x2a8e31d86e2953b 0x1c2a55cc78d07d9 0xfdc20b4adb83ba 0x12744754af38be2))) (q (q (w 0x5c442b4b09892a 0x2d52008c0110e52 0x19242ed472988ce 0x2c4e2ab85849623) (w 0x282a58dc01f0efd 0x15243c74a0b8a42 0x15243c94b2b8aa6 0xfcc2ed4b358aa6)) (q (w 0x8c5924b4f8c8e 0x14542c24b25927e 0x2d5e3568a0a96a3 0x2c5a5acc63b0dd1) (w 0x12342c54b178bc6 0x2d9e290858496b7 0x2dae0cf819b05e5 0x2db627986870bb1)))) (q (q (q (w 0x2dbe07080e30049 0xdb23a6c6ad0e99 0x18e21b6c3f107f2 0x27433482f904e6) (w 0x15144ca409d828e 0x115c298836d09d2 0x25e40708b9f0996 0x206c41f88550966)) (q (w 0x1bec42c885b0d5a 0x216a0a3c6930dfe 0x1bfc37d885916ae 0x51e1908845028e) (w 0x52e17c803f0295 0xdbc0a482b10145 0xb4405d809d0296 0x121403d87c9013b))) (q (q (w 0x13a427784170906 0x115c2988b2506da 0x25e4070854b0996 0x24fc449883b0966) (w 0x1a4c10187f5094e 0x4437d86ff0d4e 0x1ec04e87d48293 0x105c2be8483090a)) (q (w 0x14fc1b684e909de 0xbfc43380e10a62 0x12cc4bc882511aa 0x2743e0414b894e) (w 0x15f4241848500f6 0xdb427484ef082e 0x14c44ab888f1276 0x384265898f07b2)))))) (q (q (q (q (q (w 0x25e434982030afe 0x20e204ec4a70966 0x27422bc557129e 0x1a4c101857f0296) (w 0x1f9c4ab87f2813b 0x1bfc37d8149013a 0x440a386a70642 0x8c00f83cc813b)) (q (w 0x384298853f0996 0x209446a82ff10ce 0xd941dd41498966 0x236c523838f0297) (w 0x2d5c46c494f8df6 0x2de62ab896296eb 0x2dd45bec39f01e2 0xf3a4a7c6ff129e))) (q (q (w 0xe3c5bc4b7f81b6 0x51c190894e96f3 0x25e204ec011013a 0x1bec00841478966) (w 0x2dbe06d8b6e929f 0x941e785310879 0x258e1c88962970b 0x2e6e3e48b570f81)) (q (w 0x2e9e253807f082d 0x17642e9829903f9 0x2ee625384168533 0x16c0424bbb80f6) (w 0xfc424a84ef082e 0x12cc34982030292 0x1bfc5ba4149828e 0xc844a788db0292)))) (q (q (q (w 0x27404a80110d4e 0x141424a857c8293 0x8a5bac4e9082e 0x2ef6418892d0a62) (w 0x2c5c494870b109d 0xfc45c28bbd03ba 0xf645ba83e707ee 0x2dbc04284cb131e)) (q (w 0x25434982030afe 0x115a5c2c1470966 0x263c5cf854b01c2 0xfe4277805b16ea) (w 0x12cc349857f170a 0x152e2cc868c88af 0x150c1fb843b0b9e 0x132c4c783d916ea))) (q (q (w 0x2e6c01082d101b6 0x12cc349857f010a 0x152a2e7c137028e 0x176c175843b0a1a) (w 0x125432c898f0afa 0x16c032841716ea 0x173c1fc84e909de 0x80c2bf86ff08ae)) (q (w 0x1bec25980950d26 0x18742cc44578d4e 0x105c01e840e8a97 0x4422b81488b33) (w 0xe441df409d813a 0x115e06d84ca8293 0x2742e7c6070d51 0x173a04ec0110d26))))) (q (q (q (q (w 0x2b9417a46a78d26 0x101c22b83ce95cb 0x2dd60a384b307f2 0x1b0a5c2c05b0821) (w 0x1ab43714b9b8a0e 0x2760c4809c973f 0x2ef6070836f05e9 0x4446583211349)) (q (w 0x2efe0088607013a 0x12d41e883f50279 0x24125e0c873096e 0x1741f68b4f162e) (w 0x12543b384170f0e 0x4f45e0804908c2 0x12d41ec83df0f9e 0x1324267867d096e))) (q (q (w 0x237428a851d0a2e 0x21c4070874d120e 0x282c415890711ba 0x2efc0c489030d5a) (w 0x24344a7890f013a 0x1bfc0088607013a 0xa8c5b4409d8022 0x1d365c583be827b)) (q (w 0x13f433b494f871a 0x3c41c7830289fb 0x2e3e5c78588962f 0x2ae25dfc05907d9) (w 0x170c559875d00b2 0x8c24a7c595129e 0x7841804ab980d6 0x78c1824bc1871a)))) (q (q (q (w 0x1d6c3ab871515d6 0x119c23185c29787 0xc525c7cb8f178b 0x19a25e3c1eb074e) (w 0xf025e4c5f30c8a 0x7ac18a4bcb8552 0x2f3e2ba84e8979b 0x2eca5e8c267036d)) (q (w 0x17cc5704bb38d32 0x297e0788a5e95c3 0x1b7c2e989d90ba9 0xd7c368468f8d1e) (w 0x1bb41a286c293b3 0x2f4e1ee81ce8ddb 0xeb22c3c48d0b0d 0x24a1d4c3a904a6))) (q (q (w 0x1362049c48500c2 0x17454f43ad8a8a 0x2a7e01d8a6c890b 0x73a5e9c3df17a5) (w 0x13325eac2f71492 0x71c2d74bd7896a 0x4fc2ea4bd98c66 0x15442c44bdb8ba6)) (q (w 0x165c2d74bdd82ee 0x17ac2cb85ac97bf 0x2f8e25984ee97c3 0x11d25f2cbd3099d) (w 0xfdc207446f88de 0x2f9e25984c688eb 0xbda5f4c3dd098d 0x42c5f14beb97ca))))))) (q (q (q (q (q (q (w 0x145c2a3858497db 0xd8c15083c097df 0xf241e38a548543 0x2fce2cb868c97e3) (w 0x162a5fac3df098d 0x33c08d4bf782fa 0x46a5fdc17d17f3 0x2d41e14bfd8312)) (q (w 0x14242888bf50992 0x30065f888dc97ff 0x300e06f83df099d 0x209a602c0f1108d) (w 0x37c15f82e306ba 0x2d458c83c31162 0x19da603c4c9018e 0x25c0484c098d5a))) (q (q (w 0x47c0ad83630ea6 0xefc1dd8ba3164e 0x3447688690846 0x246078816f071e) (w 0x25d61e483c712e9 0x211a048c091108d 0xfcc2e9497592ea 0x30362f385a49817)) (q (w 0x303e1e483c71429 0xf2c1e48335167d 0x304e1af89489823 0x2eb260ac2611751) (w 0xf1c2704bad8d3a 0x641e144e18792 0xd944b84c178046 0x306e2a885849833)))) (q (q (q (w 0x13ba60ec1ab0f59 0x6ac6064c1f8d3a 0x132a606c3cb078a 0x9cc0e54c2187ba) (w 0x262e34e898a9847 0x2c561e583c71629 0x1052612c98b11d1 0x150436e4c2787ee)) (q (w 0x30ae0b885849853 0x30b605a80df0785 0x30be067836905c5 0xafc618cb17108d) (w 0x48c0484c339162 0x24647c88c7100a 0xeec2d38c111829 0xf2c1e28869077e))) (q (q (w 0x30c587441d883a 0x107412283be9823 0xcac0d181c311ca 0x3c419e82f505f2) (w 0x48c4238133071e 0x30405a88c70d46 0x306402882702f6 0x302099c3dd0b69)) (q (w 0x2443628bff1822 0x30646388051866 0xbd417c81c10655 0xafc4be42459632) (w 0xcf412288b1083b 0x2ffc09b8135068e 0x3041e188050d46 0x12cc60040c1918e))))) (q (q (q (q (w 0x3044138541180e 0x24646388050122 0x4c2060c0c717f9 0x23742598bf50a82) (w 0x1bd447e83c3181e 0x4042a884e0826b 0x1c0409a88e0848b 0x4d604888f517fe)) (q (w 0x137219ec3f109dd 0x13b21a3c3c9078e 0xcf401144e18d26 0x1a4c05d80c311de) (w 0x14f405a898e8e03 0xafc59947018e02 0x2cce2a0898e92fb 0x4d440287011801))) (q (q (w 0x24447a8bff118e 0x1c0615f8c2e826b 0x301e2598139131d 0x300209cc1390991) (w 0x1c044588b19180e 0x1c0640288f9104e 0x12cc46e8245108d 0xf0c6168977118e)) (q (w 0x23a458a8898980f 0x4d460387009823 0x301e47088c717fe 0x23f446e857709c1) (w 0x2a340118957048a 0x301c06180bb108e 0x231c4778701185a 0x23e404888f517fe)))) (q (q (q (w 0xefa061c8e1026a 0x17d44dc41358556 0x18ec2e1424587ee 0x2ffe4b388fc8e03) (w 0x23d2603c3f711b9 0x30c0488c158e0a 0x30e1cf897c8123 0x30b6274806709d9)) (q (w 0xefa1ffc3ff09d5 0x30b261ac38f02ee 0x7a61bc6930966 0x13bc27584790972) (w 0x19434984171372 0x255c4234c3980ba 0x1bec37f88fd11f2 0x16ba61dc70511c2))) (q (q (w 0x30e42ec4c3d8c5e 0x30ee61d88c69873 0x7a61fc06509dd 0xf742d644a18942) (w 0x310e0ee8a1e9883 0xb8a622c54f12cd 0x312615f8c4786ba 0x211a625c975118d)) (q (w 0x7c4aa88fd0aae 0x132428a85090b0a 0x62425988ef151a 0x31c62588dd0122) (w 0x2c72625c80517fa 0x30146254c4d8966 0x1062602c8c7100a 0x14242644c4b892a)))))) (q (q (q (q (q (w 0x2fc404e4c4f8a22 0x2fc45f388dc98a3 0x2382629c5850a2a 0x1a0c6164c558e06) (w 0x301462a4c578cf2 0x31660638c2098ab 0x209a62dc17b0775 0x128c1b285910286)) (q (w 0x313c423816f143a 0x2374616869911fa 0x143c284880517e2 0x22c2288c8f90a22) (w 0xe3c29c8b5d12fa 0x237400d88470262 0x3154288880517e2 0x231c0488c0511c2))) (q (q (w 0x4c60b783ba8123 0x17c1e84511871e 0x27c401d840f096e 0x128c47383dd17d2) (w 0x12cc5f44bf190da 0x1bf45ff88f8980b 0x2ffe2c885450e06 0x2fa262ac3dd099d)) (q (w 0x2fc62fe8bf10d0e 0xabc389832f04b5 0x6dc334873f056a 0x1884133863b0512) (w 0x16942d085c30b8e 0x178458a88990c16 0x25d446e8af311d2 0x21a4477886d078e)))) (q (q (q (w 0xf2c1e2800711da 0x1322003c4a305b6 0xf0c58c8c5d896e 0x1c01e807d18bf) (w 0x31864638bf111ca 0x2374631c4b31315 0x201408f8a5501ce 0x22642f38b1511d2)) (q (w 0xf1c003806b18c2 0x58c5f888e50792 0x1e46384a317fe 0x103c4028a55180d) (w 0x179c58a88e90be2 0x128c1e483c71132 0x1f40408c5e962b 0x1c58a860b0832))) (q (q (w 0x2fc447288c70946 0x209c56e8846800f 0x2c5629b88f90a72 0x30425f8c01f182d) (w 0x2ffe2ef85e90bfe 0x1e0038b15118d 0x308258ac8ef17e1 0xe441dc4bf1896e)) (q (w 0xafc6188804980f 0x1e46380071162 0x30261e583c91811 0x304634e83f70bb5) (w 0xafc60bc3910605 0x1e0038c149863 0xb822fbc5f70d51 0x30e414c4c1586be))))) (q (q (q (q (w 0x30e62fa83f70d26 0x17844a74c5f8b2e 0x1f2c47281e70c86 0x1d4c44c81c30e92) (w 0xd34130820905f2 0xefc5938511023e 0x2de458b8a5f058a 0x3140738847071e)) (q (w 0x2c640a383c305a2 0x3447688690846 0x30ec47a88c70122 0x134400388e10312) (w 0x141400f44238966 0x7d42648a8d169e 0x1784474869d153a 0x70c47285a50bbe))) (q (q (w 0x23d41e583c511de 0x253e0d184b31876 0x253c44c8c2118a1 0x12cc00388e1118e) (w 0xfe420a494f8846 0x31445ff81c717a6 0x1c47088c71132 0x17846124a5f8846)) (q (w 0x297c0e188e50b4a 0x2ff409080e700d6 0xf140d1894f018e 0x62461d88f50796) (w 0x253e259800711c2 0x14542a28c570a25 0x12542c58589162a 0x1f44dc84170912)))) (q (q (q (w 0x238404883f90c16 0x23840c484b3000e 0x30b2048c423000e 0x27c4629867b0a8a) (w 0x22646288bff07ba 0x624463894f0122 0x108c259800711c2 0x231c61988c71802)) (q (w 0x24606389d6800f 0x103a211c541098d 0x12542fe88c787ba 0x1c402494f87e2) (w 0x297e2598954800f 0x13b258ac3fb0ba5 0x1a1c2d64b178972 0x16c461185ac969f))) (q (q (w 0x128c20c4b798d0e 0x13642a8884697ff 0xa2a600c3c9078e 0x1a8418e4c238a6a) (w 0x30ce1448642984b 0x131a61dc6950b9d 0x7cc18c4c518a6e 0x315e218857c98a7)) (q (w 0xf241e3855109b1 0xe1414e83b898c3 0x319e344831898cb 0x7a2567c169159d) (w 0xc7c17a4c698e96 0xc7c0e18a1298d7 0x31b61af83ba9427 0xc12637c07f0821)))))))) (q (q (q (q (q (q (q (w 0xabc11a4c7192ca 0x1a7c18a4c7383de 0x11fc02f840298eb 0x174a63bc40f0832) (w 0x13dc2154c798d2e 0x1a7c50b4c7b889a 0x191434b85da942f 0xe641ce873898fb)) (q (w 0x320602381ca98ff 0x170c2e3828903c9 0x26b60c489ac9907 0x1aee12d83730d75) (w 0x6400f80230fb1 0x36c38d4c859026 0x124c2504c87896e 0x32264b283028943))) (q (q (w 0xbac16c4c8b81f2 0x5945fc42d9816e 0x237e46f82e285d7 0x2f3e34c84b9179d) (w 0xdf24c8c5351321 0x13721bec24904a6 0x2fe6081830500b2 0x2742646c46307dd)) (q (w 0x1f82647c3910a9e 0xaac03583e71772 0x324657b82110b8e 0x21840c981971829) (w 0x158c1cb89d09927 0x21745098878992b 0x30ea64bc5e50bc2 0x152c05f4c998642)))) (q (q (q (w 0x326e28a8970817f 0x18f43b184ad07d9 0x1e1443e85c50b8e 0x188c1eb87790be2) (w 0x19dc43c8b2f0b4a 0x140cb81950bfa 0x21a40cc81930016 0x2e35685df1102)) (q (w 0x26a2434c0e315a9 0x5a41dd48818216 0x1e5c32149a986ca 0x2acc1eb83e90ef2) (w 0x21f42d28623156e 0x17f42f88879165e 0x6640c98005032a 0x2a22002c5df0482))) (q (q (w 0x1ef43d4424196ea 0x1443884b30482 0x12120c00b0322 0x9040a388710016) (w 0x1437b888c800b 0x1e8c5c7848e8017 0x18b42f887c510fa 0x8ec0cc81890b12)) (q (w 0x64c0ca821100ea 0x168c2a7844b0bbe 0x17f443c80110b4a 0x21743fd800b1122) (w 0x32640cc81930c16 0x2232005c0050bbe 0x2c43a80050e06 0x2e43487a8800b))))) (q (q (q (q (w 0xb3418c81f101b6 0xe41194011863e 0x3254448423b8382 0x8cc41e81bb1386) (w 0x1ea4085805b10e2 0x220c0c883110476 0x2cc073831f000a 0xc54032800a8477)) (q (w 0xb3400880b30476 0x3cc64a4011863e 0x21c4120c83d0477 0x4434d86a11122) (w 0x2fc08740118ff6 0x26bc18a806503e6 0xd344cd83bb070a 0x284c18f82cd0322))) (q (q (w 0x1a6c0b784d10022 0x1fec41e823b1122 0x4418f82cd05ea 0x8ec448869b178e) (w 0x1fec18f82cd107a 0x1ea40e0822e817f 0x2abc18a81090526 0xc7c440800503d6)) (q (w 0x2a3cbc2cd0d42 0x1a8418f88810212 0x2e05f8871059a 0x21a618f82cd10d1) (w 0x3141a18a4904b5 0xc6c43487a90976 0x1a8444087970016 0x220c0c880bf10e2)))) (q (q (q (w 0x2e008831f059a 0x136a008c2410ff5 0x7e454a40bf8a8a 0xe9c51b831c8637) (w 0x7dc12088910d36 0x36c40e87a902f6 0x31c16680e301c2 0x18842d141f78ff6)) (q (w 0xc6c33488790483 0xaac3f08649094e 0x6640c98af7053a 0x192418d43438d3e) (w 0x1a7c1a185e710f2 0xfdc555479790fa 0xd0c4cdc5e710f2 0x1464c888903f2))) (q (q (w 0xd0e438800b10ba 0x1f324d7c5710b91 0x6546484a138f12 0x179451bc1990326) (w 0x217464c80051112 0x7dc1a1887d0016 0xd0e2598c2083ef 0x21740028c97146d)) (q (w 0x326444481f70016 0x1464c88890f2e 0x22320fbc00b10ba 0x288401147979312) (w 0x16b43bf83db0976 0x13a2510c62f0b5e 0x19dc37184ab0a8a 0x191c510888d0d5a)))))) (q (q (q (q (q (w 0x7ec2e988910c76 0x65c4cd83f71766 0x165c34f81991106 0x179443e85e710f2) (w 0x16b428a8a3e9337 0x19dc25583dd17d2 0x65c32288910d5a 0x8a510c5970332)) (q (w 0x18c43d4825b0d82 0x27c42d681c9038e 0x7dc441819107ba 0x174c1f985d503f6) (w 0x142f388790b2e 0x22242f2887d0d3e 0x646005885d1932 0x1bf443a85511079))) (q (q (w 0x19dc26c86ad1122 0xf9c0c8868d0956 0x6640cb8a210ba6 0x179443e85970d3e) (w 0x179c43c899b10e2 0x2224002800b10ba 0x143cb82cd1932 0x21f42f388790b2e)) (q (w 0x2224005885d0bca 0x263426d41919932 0xf742d2887883ef 0x6640c9841907aa) (w 0x1f840358005094e 0x65410887fb00ea 0x2c42e81910326 0x2e03a8120800b)))) (q (q (q (w 0x65c0ca812b1079 0x163fd800510ca 0x1e42095c68713e1 0x153c37141918ed2) (w 0x153c4ca41958d5a 0x7be0f78b108333 0x4823cac4b70f29 0x14649479782f2)) (q (w 0x1f861ee84cc8f53 0x1a3a41ec1711835 0xc8c354485d8c8a 0x31c4ef48658d2a) (w 0x21e62a7858490eb 0x2e1a43ec4430a51 0x19b450a48838a9e 0xc6a444c14108c6))) (q (q (w 0x44398431b8d3e 0xf02008c7a9111a 0x17bc42e47318312 0x2246259811290bb) (w 0x26d4446498d818e 0x33c40e84b30f52 0x4443880c70ff6 0x65c172800510c2)) (q (w 0x1600288610326 0x1382008c4b318b1 0xc7c56b41938966 0x13862f08ab6832f) (w 0x2eda3d4c5e11565 0x1a445ed47fb8bc2 0x218634b8ae0903b 0x2fb2438c69117e5))))) (q (q (q (q (w 0x1a84440488d8d42 0x266e2f98c729103 0x7ba4efc61118f5 0x1adc4b641ef8be6) (w 0x28862f08b8c92db 0x4f23cac0210f29 0x61409a413d82e6 0x28fe2f18aee946f)) (q (w 0xa0254ac5e30f59 0x29245f5428184be 0x175c33d85da9557 0x176e2218b828baf) (w 0x2ade454807d11ed 0x267a543c0b3150d 0x33458f4ad58356 0x8c58d40cd800a))) (q (q (w 0x2b862f08c1c95af 0xb4577c44b07ad 0x1e4c3be83d695ef 0x2c6e0da82e49623) (w 0x2c7e0ef806f0421 0x31c2597c1dd0609 0x3b426e4b7583ba 0x290c2e24b83895e)) (q (w 0x472521c28304fe 0x1a6c3464bc781f2 0x2a45b14bdb8d6e 0x2fae0028121023e) (w 0x22b25f6c0ed09b5 0x1edc2b34c598bce 0x23f449e85678ece 0x2dfe0718b7e8f6f)))) (q (q (q (w 0xb1c1824c738992 0x3e46384c7b81fa 0x155c2a8890e9923 0x325e2a7885a9927) (w 0x1a32649cc931096 0x2742375c6ef0dd6 0x1bbe0808563073e 0x32663ef81811035)) (q (w 0x32640b581750fb9 0x1684133862c82d7 0x1b7264cc6710b4a 0xb34635453b8a76) (w 0x32760c28bca98d7 0x327e02d805f09d5 0x2a0e34e83f71505 0x1b8a637c3df18dd))) (q (q (w 0x136a650c6b30ab2 0x1b922adc0f30ab6 0x1e341f7496192c2 0x15642af87389947) (w 0x1a1c2664ca5800a 0x32a60b7811e994f 0x110c2c24cab81e6 0x1451a4cad8b12)) (q (w 0x4960028124946b 0x238a548c0051521 0x1450248e3800a 0x2b460028ad0940b) (w 0x1c32384c0050e11 0x1438c470d800a 0x28be0028a2e8e33 0x1d6a38ac0050e29))))))) (q (q (q (q (q (q (w 0x143ae475b800a 0x1d5e00287568ebb 0x1d4a389c0050e25 0x141234753800a) (w 0x2be60028af8848f 0x1ce252cc00514b1 0x145b84739800a 0x15a6002856896e3)) (q (w 0x2d8a582c0051609 0x145d04b63800a 0x2c1e0028b069743 0x2ea2258c0050961) (w 0x145754ba9800a 0x2f0e0028bc295d7 0x237a63fc00518fd 0xe5c0984005800a))) (q (q (w 0x237e06c87b48263 0x123a301c60310c9 0x1d9c39c879d0552 0x1e761ef84148553) (w 0x32be38a874f03cd 0x32c646785e111a1 0x21f43d7c7690f5d 0x32d60bb83ba9967)) (q (w 0x14142be4cb7872e 0x32ee277847d1973 0x1d6a65ec5fd13e1 0x28bc3e64cbf8e2a) (w 0xfdc18785d69983 0x330e2fa898518c6 0x3316139826b0cd1 0x1c7603b87090e39)))) (q (q (q (w 0x331e3ab874b03c9 0x8c00c801f100d 0x1c642154cc9922e 0xf041c385689997) (w 0x60c5b34ccd8776 0xc1433985c496cf 0x1a8408484ec999f 0x6ac1724cd18976)) (q (w 0x335622a841099a7 0xf645468bf50072 0x3366311873899af 0x5e60b681791035) (w 0x149251ec19d1479 0x266266dc7630f56 0xc7c51d49998e1a 0x7d420085d899bb))) (q (q (w 0x151c3c94cdf8d3a 0xa0c3204ce18a9a 0x33964e186f299c7 0x1042629c69f18a5) (w 0xf7c2678ce78072 0x1a04344834a99d3 0xafc07c830299d7 0x158c07984da99db)) (q (w 0x17760f985dc99df 0x187430c85ed1881 0x33ce389877899e3 0x2c5256fc69f15bd) (w 0x1dda58ac61d0c36 0x2b9417a868d0172 0xfba67ac61d0c3e 0x1c4267bc7930f12))))) (q (q (q (q (w 0x1864620471183ba 0x7741094cf98c3a 0x25342ae8a9099f7 0x5b408f4cfd8dca) (w 0x33fe370830682db 0x187c25986a10d19 0x175a680c2cd0c3a 0x27445f4d0387ce)) (q (w 0x328e38c8ca29a0b 0x295a683c6ad0d9d 0x20d252bc31d07ce 0x2952684c93b1852) (w 0x2352685c3050cea 0x7540f983e7150a 0x2eb448485d50ba6 0x3322686c61b0c3a))) (q (q (w 0x32042d64d0f903a 0x18641278c818b5e 0x1bbc42a4d118c3a 0x345607e84da9a27) (w 0x7f268bc5f10bad 0x2b0442a4d1980ca 0x34761fb89089a37 0x207468fc705122d)) (q (w 0x2152690c61d0c36 0x12ac3464d23872e 0x2422692c61d0c3e 0x1c0c49d83f71a36) (w 0x242268dc6fd127e 0x1a7c34e88d51a26 0x1bf449f861d0ba6 0x2152689cd1b0c36)))) (q (q (q (w 0x349e1df8d1b82ee 0x3492694c55110a9 0x522692c8bf059a 0x34ae46a885502ee) (w 0x174c63c869f127e 0x245c14e861d0c36 0x2d41e74d2d9a26 0x6240a44d2f808a)) (q (w 0x34ce2a784de9a63 0x24fc69aca0110a9 0x34de6898917053a 0x179c10781ab1a49) (w 0x34a426c8cf11246 0x7541f38d21126e 0x186c30e86970baa 0x175458a81fd1a3a))) (q (q (w 0x245c6968d370d2e 0xa7430e861b1a26 0x27fa58ac255114e 0x17c458a4cf182de) (w 0x187430d8ade962b 0x17c449f8d2b15bf 0x344e58a8917053a 0x349a68eca510601)) (q (w 0x1a5c3798d21870a 0x186c30f89171a26 0x35c3bb4d13853a 0xd9417d883501ba) (w 0x24ec1c283b9069a 0x187c34b86f90de6 0x7d4689829d0c36 0x37658a8217043a)))))) (q (q (q (q (q (w 0xefc183815510a9 0x37449f83911a3a 0x295206ec29d03aa 0x204c10ec0f91606) (w 0xf9c49f89090722 0x17542eb86970d3a 0x37630e861b01ba 0xd7449d853b1069)) (q (w 0x187c1dc834d06be 0x2c0e14e86190a77 0xe4449f86970de5 0x349630d861f070a) (w 0x344c06e8b03117d 0x37658a85f91a4a 0x2b7a581c4b318a1 0x2c5406e88d50bf2))) (q (q (w 0x24fc1c889b081bb 0x1a7c2ee49b18d2e 0x345a2eec61d0c36 0x27f449f4c518c36) (w 0x31440ea822118f2 0x187430d85dd11aa 0x177606e8545162a 0x17c42e88d0d1025)) (q (w 0x17522e8cb150bba 0x242446a85d11362 0xf9c2f883f715be 0x2c5406e85450bba) (w 0x1fba06ec61d0c36 0x61440945d18572 0xefc15c87ef0bbb 0xa742ee83be9363)))) (q (q (q (w 0x177669185d18ba2 0x31c17a822505f1 0xec440980f90236 0xe3c42a49fd869a) (w 0x24fc34d88d515bf 0x177614e89b10bba 0xd341ae835f1a11 0x1bca58ac6190c3e)) (q (w 0x314630d861f0ae2 0x245c6288d23127d 0xee41e083851a36 0x31462ee829d162a) (w 0x14ec69186fd127d 0xee229dc29d0c32 0x1bca684c29d162a 0xe14691893f0af6))) (q (q (w 0x187c628853b1a12 0x177421d84370c36 0x31460e087768a77 0x187c37986fd0af5) (w 0x177421d84370c36 0x10dc1c283b8886f 0xb3418a4437853a 0x301c46a831f0877)) (q (w 0xa7421b893f18ca 0x10de29d88bf0bba 0x10522bdc4d7060d 0x1a341138a8f0986) (w 0xb346358a3b19ea 0x130e30e861f063e 0x27f614e89fd1361 0x2152632c033036d))))) (q (q (q (w 0x23544fe82bd11e2 0x22fc21b834d0986 0x10de48485dd0a76 0x130e13282690b45) (w 0x26c614e8adf1361 0xb344408c510465 0xb3418c8109063e 0x17744d888d5063e)) (q (w 0x10de21b853b117e 0x39c42a8ca91025 0x1fba4d8c2cd0632 0x1ddc4098079030a) (w 0x5ec409407981ae 0x2a6c17d8079106a 0x2b7c1dc83bf069a 0x8ac11389b111aa))) (q (w 0x14ec45f843700d6 0x2d7203cc29d0bba 0x33e449140d78a72 0x5bc42a422b8bc2) (w 0x14ee1468738886f 0x17761a7835b0eb9 0x4d8cd311a3d 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,1491011),(5,184665178586120209),(8,15369691157),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,702641815212294172),(31,125355601207437),(60,1058473467660542118),(67,120897230824728158263427102),(72,81917643251765),(73,122607224676495),(78,8412530502476195242009),(87,69826370846779),(95,122601385639958),(96,81920126033942),(97,571987392802840601),(102,14942159953224739758086),(107,123709488013469),(110,15772475569),(136,14362787991),(137,139103322128532),(146,2150128559605231334346751075393563),(147,17047216301),(149,127558718480548),(150,9224371956933029240979),(152,69823015149593),(153,129757943210148),(154,34087612186641),(156,9298167939327006572692),(157,269902968788186869195566759980),(158,3154370577),(159,1121523314164293729),(160,572024229395554336),(163,14429888645),(164,69822679744544),(165,68723637747741),(172,1837529677708247086),(181,85771571437601),(182,139625333820366856),(188,85764121763857),(200,262470492332655769768214151186),(201,136904097587350),(202,572025879535558743),(203,824258248953725061),(204,572024229395619895),(219,10773132750418941878276),(220,10773348923201055662084),(229,810742502202318980),(230,1026919682631073957),(231,1026915284316102788),(232,1026919682362613892),(233,1026919682631049348),(242,10846928735012546469894),(243,10847144907794660253702),(244,10847144912193109417990),(247,1108012515215138985),(251,572017632124526614),(254,819750800968704134),(255,1035923583082487942),(256,1035927981531652230),(270,391851654649405465),(277,1058473463901921383),(285,69824827088921),(288,1067410293070250020),(290,1121523315238346888),(291,1806001728584532012),(320,563007134804353069),(323,30239925592079),(325,14765629588),(332,609136625549358428175966994566),(336,68725651120160),(340,2150158271677774314969489413120046),(357,69827377455136),(363,9335160511064274591891),(364,837771247731761301),(373,238707824627228694),(383,8117535766419792642076),(393,855785096552431766),(397,8781695141208258961583),(409,2029367050631890780169),(414,1108003719927685270),(416,1824002384541089808),(417,15369691284),(419,5839020054),(420,1108009767241474203),(428,68725651234845),(437,4612235513113438691357),(438,70730204196258027511496836),(439,8633927506343123763357),(441,9335106447525364908189),(442,16712032382),(446,138551150149807),(447,138551150149788),(449,139654687866976),(468,17047216310),(470,122601385640006),(481,80273342496835),(486,887298196832829572),(487,896305396087570564),(488,950348591616016516),(489,124804368744580),(491,178125984538628),(502,1468220762757849094),(503,1468229558850871302),(511,999917328668999815),(513,1035945575865442438),(526,30240126771225),(529,139102315380893),(533,15053020595190753755202),(535,923326993851793540),(537,932334193106534532),(539,15770853401),(540,986377388634980484),(541,9076653869361651949734),(542,119860593524899),(547,14765416596),(555,115461875736723),(557,887303695062114436),(559,1067447680156934276),(567,38387453479846891496267846),(569,136905707946153),(570,1044962121573073092),(578,9076843046387410083975),(592,1053966022494265479),(600,19949194611138482535448580),(609,468429893160902701),(624,544992186539229222),(629,122060220711062),(632,123709488226454),(638,549493036985049138),(640,1148553160413692070),(648,32989040074777),(669,2251609936497372893390938420232236),(677,15436906723),(685,409875400349704217),(688,122407650373614628820762655),(691,2555846082366163931527589801771038),(692,1819512527466668073),(701,3505273226209220026406),(707,3579091739247328362513),(716,127557309087877),(718,37782953708079925550268453),(740,135254830145686),(742,69827176357919),(743,16712122552),(744,129204495917118),(747,1071984270166769830),(749,563007134804615245),(750,1842030525804879918),(763,1121531562649125033),(769,136904567087273),(774,968383332164452484),(788,1639378441399468076),(789,1639370194458083372),(790,1639378441399271468),(796,1135037413527748780),(800,1648378493358686254),(801,1648386740299874350),(808,1144045712428351662),(839,9408961004756541432034),(851,16711868600),(861,626468995135826796303411855517),(865,1144052860663316666),(867,4612172464368527114300),(885,1148549311787319474),(886,138555311210687),(887,69824827285535),(896,1076417492459208774),(900,1751936540138848260),(901,571987391796207641),(902,1769950938648330244),(903,1148544913472413864),(904,3800308532600386084889),(905,1751958533056086060),(906,1823994134176776196),(907,3318039),(908,1842008532686258180),(909,7748447747163028619411),(910,19948751844240868136501252),(912,3252489),(913,3318025),(914,3350793),(915,68723436609568),(916,33551602609418087808122896),(918,572025878662856735),(919,3318037),(920,53330340872217),(922,69822209974304),(924,262470492037476332793191841836),(926,3318043),(928,3219749),(929,3252517),(931,3186983),(933,3252519),(934,3837386693622704234528),(936,3350823),(937,1769972931565568044),(938,14646976032994075500562),(939,1783483730447679532),(940,14757656497436332810258),(941,1819512527466643500),(942,1842030525603495980),(945,14352044320389790793794),(946,14905230450026009223186),(947,14499618272979467206722),(948,14794766178158820032578),(949,9408947493957323702462),(950,9335169493521698947229),(951,9297974246605583335548),(953,74961592138865116760277112),(954,3350847),(955,129202415255684),(957,81915763957768),(958,3252549),(959,108312969494662),(960,3318085),(962,3187015),(964,3252551),(965,3318087),(967,14942340130748496445506),(968,1801489334743490578),(969,14610298737421724516418),(970,101167217836179),(971,130618134431408136),(972,1044943978355630216),(974,127556637491333),(976,3285329),(977,3318097),(979,3318109),(980,544996034964398118),(982,468430992873914404),(983,12876304794493026664514),(984,80273342496875),(986,756685010740740136),(987,628911624662493794067850821662),(989,1026900988382969956),(990,118211594346631),(992,1134987379439861884),(996,1143994578694602878),(999,963850593599782998),(1002,819735405523927094),(1003,1035908187637710950),(1004,80273342496792),(1008,125908847050900),(1009,657604719426961424),(1012,70730683699002957085638806),(1013,1819515279198765102),(1021,544992186538844167),(1027,1008886589873487968),(1038,9187550532977523703905),(1044,810728206269186100),(1054,436899747228540953),(1060,80273342496798),(1070,140204444541154),(1072,1148544913740587177),(1074,136904768413865),(1076,100617462030469),(1077,47832447229983),(1079,3984965149812410720297),(1080,9224493560170953719986),(1082,14764515349),(1084,572010485164728352),(1086,12839492372788973019164),(1088,7932928714643804070023),(1089,572010485164728345),(1092,4685909891720273322016),(1094,118210789040263),(1096,139103322169492),(1101,3837377668281373466665),(1113,1139534411655708806),(1123,127558718456006),(1124,138548934582325),(1135,6198813155830516449320),(1137,2150098844208105591415721020260358),(1139,15369773192),(1141,1117012568181407864),(1144,47832447205407),(1145,8560329705973257527462),(1147,1116972980930379896),(1149,8560329705973257527465),(1151,572004985123282975),(1167,1148554258850832504),(1187,32989040082975),(1188,32989040074781),(1189,463924093772251215),(1190,69827377741886),(1191,15369691343),(1192,69825297276990),(1193,436896997308620825),(1194,140202162667727),(1195,572025878662799391),(1196,563003286044123168),(1197,12950091770787864870978),(1198,1416241616446957777358985134688689933623803908),(1199,1071984270166614182),(1200,572017629976780822),(1201,69825297047574),(1202,51682885394454),(1203,69827377741879),(1204,16846127252),(1205,34088551882774),(1206,9408969982265559056532),(1207,1148539965200285846),(1208,69827377725500),(1209,6936791021115222950025),(1210,5839020087),(1211,14094073989),(1212,14094344325),(1213,32988100558865),(1214,279253417023758361),(1215,45633289560089),(1216,495453140528439366),(1217,76169374120719644240347284),(1218,16711999672),(1219,1139538264443338948),(1220,139103792046306),(1221,127008023134358),(1222,139103322169365),(1223,14765711508),(1224,15101214925),(1225,122060220317831),(1226,69827176415287),(1227,8412724170455587283040),(1228,163424406791147737239764647940),(1229,1040432680737775752),(1230,1112492474403037332),(1231,30240126828564),(1232,787363113913812898912548536350),(1233,136905774579798),(1234,136904768422071),(1235,16711606441),(1236,68723637739549),(1237,103366442524819),(1238,794657),(1239,1148553160010948758),(1240,9187536964442468515865),(1241,631420148985217471730276384918),(1242,139102315061396),(1243,136903559987286),(1244,127557107761288),(1245,13758603411),(1246,572010484829126688),(1247,8781695141206178586793),(1248,7010591510958125162646),(1249,9408893424920318804130),(1250,8449599681043237249172),(1251,69825498669118),(1252,522466313918402277334697787524),(1253,9335052421375286984858),(1254,1144045712428294318),(1255,13540387581146570522690),(1256,572008835561537558),(1257,7932928714643804045462),(1258,572025878662783005),(1259,32989040254996),(1260,68727664902197),(1261,563017030140657693),(1262,454896551270359060),(1263,15053034108739421585474),(1264,9076816019291618558130),(1265,13758603412),(1266,274854729019115366590001463342),(1267,127556502822921),(1268,14430011540),(1269,69822679760934),(1270,1121498015665127448),(1271,2576140874392781259207890914787391),(1272,127558718603428),(1273,68725651243059),(1274,127557107744904),(1275,15570935944),(1276,34088551882790),(1277,743151116342337574),(1279,69822209851423),(1280,69825498316831),(1281,68722698199065),(1282,2150190453584585897409895756611588),(1283,9335106447525834768546),(1284,58830852235300),(1285,68727664812061),(1286,32989040255012),(1287,140204376555640),(1288,554002134774620196),(1289,3006791),(1290,572010484829143110),(1291,9224412492627606724791),(1292,1044949475913769093),(1293,3837377660034230853670),(1294,69823015157791),(1295,69822679785510),(1296,544994935452770340),(1297,833265998501306502),(1298,1148555905367113890),(1299,68723033899040),(1300,4685909891719534927897),(1301,436896994691325960),(1302,114905475416096),(1303,1787965337157812228),(1304,103912238432348),(1305,184665178586136593),(1306,38387896255756103330676780),(1307,34087612129297),(1308,563017029805252677),(1309,846777897297813668),(1310,8634116660276118233255),(1311,495452590638030889),(1312,1121496924677243028),(1313,3837386668333064380454),(1314,990910128676315293),(1315,16711139452),(1316,828761849185280148),(1317,71333560125763489279221905),(1318,53332622835737),(1319,1121499673590669476),(1320,69825297104947),(1321,436900847075696665),(1322,391858252256043033),(1323,609126650398519927660924878935),(1324,2576128491365168170659189658861612),(1325,247720521641435143),(1326,81915763957782),(1327,17114521807),(1328,819702964561322007),(1329,30240126844950),(1330,14094073949),(1331,16980582526),(1332,238708374114467845),(1333,391851654179504150),(1334,1044961022799282309),(1335,47833453846550),(1336,1121531562716225717),(1337,125908846542981),(1338,563000534983155732),(1339,4058752127208035762198),(1340,1121523316177813670),(1341,9371909852130196578344),(1342,9076811512392852299974),(1343,1126035161940942995),(1344,136901278285876),(1345,127008694296791),(1346,391851654179504153),(1347,1108003719121903763),(1348,118210789040275),(1349,9150553435095270719608),(1350,14094540948),(1351,9076694401758298259591),(1352,314470321470415540720478142508),(1353,3837386685926659637270),(1354,463926291520102436),(1355,572025877991710751),(1356,136904701681848),(1358,15503966423),(1359,1044961022799061125),(1360,1022420481855627428),(1361,131400163344478),(1362,9408911461862038323366),(1363,1013430327111630998),(1364,1148541614467629206),(1365,8117396154281387950228),(1366,76775866172376166591283348),(1367,9076626847213997645974),(1368,5132071146352543551689834926194838),(1369,495453140528439334),(1370,8523251547150365401238),(1371,9150242661430939549736),(1372,8560081976655523119113),(1373,127008693616775),(1374,127558718603469),(1375,69827377872958),(1376,69827377684511),(1377,1135007172124975158),(1378,1135033560404377661),(1379,572025877991768095),(1380,136904768676024),(1381,29140279623709),(1382,123708347064456),(1383,69822545387549),(1384,17282012711237326575327518455906025508),(1385,139650191056927),(1386,454893802491289620),(1387,8634058124478226407589),(1388,98966516506685),(1389,4685936895723166752793),(1390,68723167977501),(1391,15771099191),(1392,4464575992129231691817),(1393,5030602148861385268364493989322900),(1394,846777897163571333),(1395,105011884277854),(1396,743151119899574340),(1397,14647012062339038109700),(1398,144131132672245765),(1399,178128199131140),(1400,436899747496984607),(1401,127008023117960),(1402,572008833413799961),(1403,178128199131145),(1404,212945636025492529259076435972),(1405,34088551628819),(1406,34088551653395),(1407,572010485097168925),(1408,118210788319255),(1409,139103322169540),(1410,307041168527758110209454997532),(1411,19949194611137382822494212),(1412,136354073288824),(1413,3837377657284981891077),(1414,120960373399709),(1415,139102315258013),(1416,32039854985043497856811012),(1417,572010485164277791),(1418,15771082805),(1419,1108007568822427798),(1420,99515802632259),(1421,454892702778163205),(1422,16980263117),(1423,3837386660635610390535),(1424,69822679752751),(1425,247725470047715335),(1426,1144034165945630846),(1427,30239858483222),(1428,572024229194063903),(1429,122408425186410819356295234),(1430,76775201828339497806086180),(1431,463901001544704022),(1432,76774722469722402436710526),(1433,139102650605716),(1434,119688342092277903713206338),(1435,16912310332),(1436,8389484636),(1437,11953832471271372431369),(1438,7932991717753814777879),(1439,549493036112371767),(1440,68725651243067),(1441,69827176046639),(1442,69825296998447),(1443,9150431836806961201300),(1444,572024229395554366),(1445,37480722203628425615786033),(1446,37480722203628425615786028),(1447,1062977070777917636),(1448,121502545199136),(1449,3984965149810598518789),(1450,32039854998555396720312336),(1451,69827377766429),(1452,131400163115070),(1453,436899746557460497),(1454,120960708944029),(1455,16979574814),(1456,3837107435808439205893),(1457,342311506240749574),(1458,122060220588182),(1459,68725987065885),(1460,26391433445407),(1461,103366442524835),(1462,609136625549340423124380074134),(1463,99515802632220),(1464,262462330902642123870004674578),(1465,139654621560957),(1466,3800452665381587591190),(1467,468430990793400358),(1468,70126147096801536703266948),(1469,9298127387684947132540),(1470,572010482681241625),(1471,896315842521899142),(1472,8389361723),(1473,47833453633555),(1474,936857587298787463),(1475,53332622934041),(1476,468430992672219143),(1477,468430992873758767),(1478,486445941273698340),(1479,3837386691975785865248),(1480,224305472905220),(1481,184724061036560),(1482,3837377684772772552709),(1483,178126320082948),(1484,486445941273698372),(1485,1144052860663341242),(1486,468429892825489444),(1487,69827377872990),(1488,168797668150216573936684183442075429158916),(1489,68723436421151),(1490,990910117669183496),(1491,127556637565061),(1492,37480722140567033904218156),(1493,8523702366),(1494,1071984270166999255),(1495,69825297104955),(1496,8523595835),(1497,140203236540631),(1498,14429167637),(1499,468430992873545735),(1500,127556637565064),(1501,127556637565063),(1502,70728949664524332602507421),(1503,1468220762757849127),(1504,56628540227631),(1505,144296838723706290810476723457673614475268),(1506,468430992672694351),(1507,391843405828882440),(1508,9408902454111483855017),(1509,32988368994321),(1510,74355948497810652570968233),(1511,140202431144134),(1512,10773389459995748507652),(1513,108313439436965),(1514,68915560935102388437680260),(1515,120960977502356),(1516,1044961022799421613),(1517,9408979012556504359090),(1518,53332153073695),(1519,1062977070912282788),(1520,1121526065091354820),(1521,135254360244374),(1522,990886487297138836),(1523,14765711556),(1524,15369732306),(1525,2804215865172004241414),(1526,423386199231766547),(1527,563003285842878496),(1528,15369142419),(1529,9224480049372071608498),(1530,14765670533),(1531,436899746758762521),(1532,391858251249369095),(1533,436878302859436054),(1534,53327991848980),(1535,127558449922184),(1536,6510272579),(1537,14765236357),(1538,15369732311),(1539,69823015346224),(1540,69827377520690),(1541,9076870068535266394319),(1542,544991084745760809),(1543,69825498636355),(1544,1071984270166909094),(1545,562980193548099613),(1546,68723033915428),(1547,69822679760918),(1548,69827377725469),(1549,436899747228549151),(1550,3837386693623106936873),(1551,1040449725517054102),(1552,15369650324),(1553,15101173908),(1554,7932955736241568268438),(1555,1044962121572974728),(1556,1139548160517439645),(1557,436900847075713049),(1558,1108007568553951367),(1559,562979093835128857),(1560,69822679785494),(1561,1648386740299874343),(1562,53330005327903),(1563,136904097587335),(1564,75264266387692935362035880),(1565,16711614647),(1566,1139538264443338916),(1567,9076766473646993891463),(1568,129757943210210),(1569,572013781216305193),(1570,572025878663061559),(1571,29140413816852),(1572,30240126771220),(1573,127557241962632),(1574,16980304077),(1575,14698111124),(1577,8523224525002509721750),(1578,15369732244),(1579,1144037465621381325),(1580,9371702663459204046949),(1581,34088887230489),(1582,14765162643),(1583,75264266387694584629477544),(1584,53332152967199),(1585,15503909014),(1586,10773132750418941878293),(1587,9076820502547864535190),(1588,14647174191377277050886),(1589,846777347407683732),(1590,68723637919776),(1591,114362498031749),(1592,423386197419933718),(1593,8117513257767505510534),(1594,8523251547150365376678),(1595,8818588628804915822788),(1596,9408911461862038323398),(1597,47832447107091),(1598,1148545463832068262),(1599,2576128490155799620174094440783916),(1600,71335183677961894102401192),(1601,727940178971584252433408524294),(1602,119860593524760),(1603,99516138307731),(1604,423386197889835030),(1605,423386197889835033),(1606,1468229559052197894),(1607,572010484828921878),(1608,423386197419933721),(1609,139652338819167),(1610,69824827088918),(1611,1143967638042107934),(1612,110016824845891427021455428),(1613,121504558719036),(1614,32988368936977),(1615,122060220211335),(1616,69826371084375),(1617,30830486412040401280090116),(1618,2576128491667288936085707345477676),(1619,124809335308436),(1620,17044108132360),(1621,47830836387848),(1622,53332622811168),(1623,252559716987521837668862312452),(1624,8486529194685113376822),(1625,2515281262251981717995589676318748),(1626,53330475188255),(1627,69825498415135),(1628,1144037465621504206),(1629,628947897160025248592247275670),(1630,15369781412),(1631,262463237744553761983627837444),(1632,1652857348336697348),(1633,1121527164602867895),(1634,1071984268623061157),(1635,262460819745340580137078677510),(1636,1008926177124515936),(1637,262470492037476332790507159556),(1638,14905446626106859135008),(1639,4058752127205888016406),(1640,122060220588179),(1641,454892702778335252),(1642,995408230879887496),(1643,115462479855749),(1644,20771398479259925572409333558976823340),(1645,262472305979671133941301526556),(1646,846777347407683748),(1647,8560329705974398263431),(1648,119687567288493311217205314),(1649,1648378493358686257),(1650,5172633493308538258687149508755618),(1651,936857587298771077),(1652,120960239321221),(1653,1022421581635739802),(1654,391847256133115929),(1655,572004986935042073),(1656,69822209843225),(1657,1463728156904374316),(1659,262474119257666047147430658054),(1660,15772483813),(1661,3837386668332997222408),(1662,21104030036374498170841165133007650847),(1663,4685972946511357853718),(1664,129207046168757),(1665,1071984270166507591),(1666,71032804054553521914454041),(1667,69827377856604),(1669,3210048751038498021398),(1670,9076856557736383815705),(1671,5050909320894186727920939218616524),(1672,1058473471150293160),(1674,423386199232012307),(1676,819750800968704151),(1678,572008833883758630),(1679,16712032352),(1680,129205434851376),(1681,15771623487),(1683,129199126331440),(1684,129199126601815),(1687,7342691439533838475398),(1689,572010484829044758),(1690,129201139884080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2727481,get4 s2727481 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2727481 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204a4fec4b31211 0x29324d8c29d1362 0x6245134a4d8a9e 0x1c1437f89171276) (w 0xc8440988bf053a 0x1a5435489b111aa 0x248a4d8c9b111aa 0x2ddc4f54a2789c2)) (q (w 0x1c643c64a9b83ba 0xb1c26b846d07da 0xc1c372804d0056 0x33ec4f58a9b041e) (w 0x1ab40ee839112ce 0x2eec1e649eb8bca 0x2dde2078ba71512 0x42416a83ab0639))) (q (q (w 0x2e9e350825904aa 0x28641fc83df0eed 0x2ddc1fc8ba70eee 0x27ac46a86df110e) (w 0xaec25487031276 0x24dc48b8255049e 0x24b403c88a71362 0x12a6477829d01ba)) (q (w 0x12a448485cd10a9 0x245c381893b0d5a 0x12a414e8d348953 0x1dde14e8d208953) (w 0x221e14e8adf1a4d 0x26c61f581031525 0x2d5467c83e9144d 0x16142c48cad0a2e)))) (q (q (q (w 0x24b4477860f0312 0x2d7445f49eb81ba 0x242441a835f0a2a 0x27ac5b383c10b0a) (w 0x1bcc2a288130312 0x221c46a869b0eee 0x24ec04a829d0c3e 0x1bf448b861b0dee)) (q (w 0x1e415d84a9127e 0x248a443c255049e 0x2d5467c8bc50b2a 0x16242c28cad0a2e) (w 0x24b4477860f0312 0x1bcc2a2881301ba 0x77446a869b0eee 0x179437b893b110e))) (q (q (w 0x374496861b0c3e 0x1bf448b8095114e 0x1e415d84a9127e 0x24da03cc255049e) (w 0x12a449f80790df6 0x2560c483be80f3 0x1d5a03cc66500f1 0xbca254c1b70e86)) (q (w 0x151468e47778cfe 0x27ae0ee8306910f 0x347250cc23b10a9 0x7741c88a9b0af6) (w 0x17410f81fe8af7 0x289e0348c3e843f 0x186411082170b5d 0x2eea10bc0790c3a))))) (q (q (q (q (w 0x1a412782bb0cca 0x37403c824f83fe 0xf9c56642bb84aa 0x95410f81d509c2) (w 0x248c06e892d00f2 0x1f4a549c2bb042e 0xa343218adf8eba 0xf041df83310986)) (q (w 0xa7430787ef0316 0x1384559846d0b2a 0x8841158a93122e 0x24b415d82171246) (w 0xae403c81d501ba 0xd4c1de4a938576 0x11343708a91169a 0x162c2c4826709ee))) (q (q (w 0xf5424485a50b42 0x23bc0c58415082e 0x165412a821f053a 0x1fbc27083e70c7a) (w 0x8841158ab30572 0x85c491807903aa 0xaec06e892d1526 0x1b8456689168dc3)) (q (w 0x85c49184e107ce 0x1e410f81d50576 0x85e06e892d04aa 0x37412a88650401) (w 0x1e41108217126e 0x17441c883748443 0x1e411081f111aa 0x9541278217126e)))) (q (q (q (w 0x16ba03cc0dd00f2 0x1b4206ec61d0c32 0xe4437442178d5a 0x66468f42218a9e) (w 0x1a5434988d51212 0x1bec49f86ad0d52 0x272127c6ff1276 0xc9446a88a70332)) (q (w 0x1ab412788130642 0x1bec49f86ff1276 0x24fc526881284ab 0x1e437d86690912) (w 0x25c215dc6190c36 0x96612c82d914ca 0xb8216cc5171521 0xc8c45383758356))) (q (q (w 0x12cc34682bd04b2 0x22fc1af82bb1212 0x1a9430f859b04aa 0x24fc30e893b049e) (w 0x27f212ac6fb0dfe 0xba446a868d0332 0x93c352861f0642 0x24fc37f893b0d5a)) (q (w 0x248c06e861d0df6 0x283446a419984aa 0x22fc688835f0646 0x248c06e81a30332) (w 0x93c37f893b04aa 0x68c17340dd9a3e 0x37630380dc8333 0x93e06880cb1785)))))) (q (q (q (q (q (w 0x46a12acaeb0ead 0x2f442d0425981d6 0xb0417042bb8b4a 0x174607384da85d3) (w 0x1a962a9863d0dc5 0x32fa370c0350961 0xefc57e863f0502 0x23bc3078391157e)) (q (w 0x1c4c3df49fd8596 0x69c1528214949b 0x22fc1c28c6c94cb 0x187c34c8b5d0de6) (w 0x3e4641461f8c36 0x2a4e2ca87fb09ae 0x16942d080cb17a1 0xa403683d70e32))) (q (q (w 0x2424549811f0236 0x1d143a7877d0c3e 0x2e3c3c7842b0f26 0x8ac67c89230b2a) (w 0x14742908545106a 0x162c2c485150a2e 0x24dc0c488ef0c1e 0x1a5c6864a9381ba)) (q (w 0x1c1c3f78a93125a 0x122425184a7122e 0x186c101860b0cd2 0x37436280790c32) (w 0x24245ee88549527 0x14842a288350c3e 0x6242c585890a2a 0x1fec5f58ae08c3f)))) (q (q (q (w 0x215241ac189023e 0x20d445f809d1956 0x20d649180dd126e 0x1b4c2a3835f1a09) (w 0x2d5435785170b0a 0x176c5c7883500ea 0x19a42fe89230b2a 0x186c2f2861f0912)) (q (w 0x1e447786190c1e 0x187e06e89370312 0x24242448d290b11 0x24b42f88bb30cd2) (w 0x15fc0c487070c3e 0x1e430e86190c36 0x2a4c45380dd0d8a 0x28142b482128c3f))) (q (q (w 0x2e54477860f0e2a 0x48453287fb0152 0x165406e8937023e 0x215669183ba906b) (w 0x235468088bf06be 0x20d4037807313fa 0x204c49688a70596 0x20d450c8908906b)) (q (w 0xfac27048359026 0x10dc41a41df83be 0x17f42f889231026 0x1bf4334893f0bbe) (w 0x2a4c30f89170946 0x204c03c86190c36 0x22fc58a8854886f 0x19a42fe8a19013a))))) (q (q (q (q (w 0x229c03c86190c36 0x245c0c486f7127e 0x204c21b893b0e06 0xbc2278ba08c3f) (w 0x26c109812100a6 0x154c15580750132 0x162c2c487ef09ee 0x183c30f8489094e)) (q (w 0x1bdc49f88a711de 0x24ec38189170312 0x2422017c813086e 0x24b42448bad137a) (w 0xbc2ef85e50cd2 0x1e430e86190c36 0x62437b893f114e 0x10dc49d8703122e))) (q (q (w 0xbe40980dd126e 0x2352029c5151749 0x46c07580e716ca 0x183c59a8ba1145e) (w 0x154c2a284f711de 0x248a04cc54f1212 0x11242268cf91732 0x14c038806d0132)) (q (w 0x153c4848bad125a 0x129c2c585890fde 0x186c30586690912 0x24fc03c861d0c32) (w 0x1c0c48b81890dee 0x8ac49640539276 0x37449b861d175a 0x153c484861b0bbe)))) (q (q (q (w 0x177c33484890b12 0x24fc48b818900a6 0x186430d86f70e06 0x10dc017893b00f2) (w 0x75418a402f9026 0x1e6252859080a7 0x2663ab81db145d 0x1b3a04dc4af145d)) (q (w 0x1c6206ec6af09ee 0x1b420edc0ed01ee 0x31b2115c6b106ae 0x148452944378312) (w 0x1440278d0a889f 0x1d4c3a444a581f2 0xe2c3ad460f83ce 0x37c5394619872a))) (q (q (w 0x18760ea83068c37 0x1ce230fc66b0b89 0x259447847ef88ce 0x1ce2409c5510202) (w 0x14745ad48358a8e 0x229e0f189b090ab 0x22fe142828d0b89 0xee44fc820505c1)) (q (w 0x4f4245873891ab 0x23be2448410827b 0x472478c18b0269 0x84a484c06f01ee) (w 0x84e1f7805100b2 0x46a48bc3610c31 0x24b60b7892381e6 0x76c38c83eb09b9))))))) (q (q (q (q (q (q (w 0x1d663ac8676926f 0x24ee270846d0c85 0x2e7a49fc4fb0ced 0x157c26c89b188da) (w 0x1374235821293fb 0x286631286d08427 0x84410a827d03d1 0x2a4e02c821094e7)) (q (w 0xc1a58ac6b10da1 0x170450d4b5b8b82 0x2dde1ae82e696cb 0xb9a3b2c7150ec9) (w 0x28625cac35b0362 0x128c2074a1986c6 0x175a5d3c5f1174b 0xd4c58a4b5996b2))) (q (q (w 0x2eb66348756962b 0x1762558c02f1561 0x2b9c18b4bb383f6 0x2d82573c6790d56) (w 0xcc10a4b618052 0x185433b4bd18052 0x17c463e46158c2e 0x6941ad82e6987f)) (q (w 0x1ad635a8b2898a3 0x2572594c6b30855 0x25760d582bf034a 0x17a4322859718f1) (w 0x33d634d831c98d3 0x33e631785fd0b69 0x1d5a174c35705d1 0x19da67dc3890726)))) (q (q (q (w 0x19bc3674d018672 0x231437b88c29a0b 0x343661f880e9a13 0x15a2688cc3f1261) (w 0x1445494d138582 0x15402682109527 0xc52549ca9309ba 0x24f268bc19f033a)) (q (w 0x1c0c45b4d1b8dee 0x34862f485ac9a3f 0xfba07ec0fd15f5 0x165c6904afb83ba) (w 0x96e017825a9a43 0xdca3f4c02f0fd1 0xbc1b74373805e 0x270e01789c286df))) (q (q (w 0x26ca503c02f140d 0xbc00c49b3805e 0x7e017801e8033 0x2ef2011c02f0045) (w 0xbc1b64bbd805e 0x30e60178c3886db 0x128262fc02f18bd 0xbc35d44a1805e)) (q (w 0x2b5e0178ad68d77 0x28f2672c02f19c9 0x2ce449c402f805e 0x20140548998947b) (w 0x2cfe3588b3e9a47 0x1d6a692c0191051 0x8c3ea4d27871a 0x8c3e04d298032))))) (q (q (q (q (w 0x126c2498b249a57 0x34c62fc840e9a5b 0x3496011801f1a49 0x6fc69ac6330b5d) (w 0x18cc2da4d378bfe 0x1ed20dfc5ff037e 0x320a69cc0190046 0xd7c36b4d3b9712)) (q (w 0x34fe33782e09a7b 0x34ae00c801f1a55 0x35061a7835b0eb5 0x1b4a6a1c3651041) (w 0x18bc2da4d459a7e 0x66c17b4d478bfe 0xd6c39c4d49833e 0xae430582349a97))) (q (q (w 0x353e1a983ba9a9b 0x47a5e6c9c31799 0xad412d4d5180da 0x182c1188d53855e) (w 0xbae07982ea9aab 0x23ba6abc1c319b9 0x23be090858900d6 0x926acc63b1301)) (q (w 0x356e00c8023003e 0xb82281c6af0a05 0x34e26aec35b0362 0x7c6944d39803e) (w 0x314e1668c529a53 0x3f46afc28503cd 0x68c1204d6198f6 0x1b9467183b88483)))) (q (q (q (w 0x358e5a183b899c7 0x35326b2cc931239 0x19242ea4d4d8106 0x359e07c811a8c93) (w 0x35a631785ff0b5d 0x35ae372863b0ba9 0x96a2fbc6910bed 0xbd417d82cf0376)) (q (w 0x18c41ed85b4859f 0x96c01786489adb 0x35c616e85a49adf 0x100a6b1c3951ac5) (w 0x35ce20a841908ee 0x16d26bac63b0bad 0x71630281c507c2 0x123a6bbc67b0b61))) (q (q (w 0x2a3c1e74d798316 0x35ee02785c6951f 0x18aa100c2910401 0x6741174a4d949a) (w 0xfa46654d7d8336 0x78c65f4d7f87d6 0x35d61f38d749b03 0xb8c172835b0371)) (q (w 0x361615183be9b07 0x29a2693c3871a4d 0x192412d4d8780e2 0x362601582e68c93) (w 0x1fe26c5c55110ad 0x66c6b4486b90d6 0x2a8e551881c9ad3 0x168a4aec1a912b9)))))) (q (q (q (q (q (w 0x28ca6c6c5950356 0x61c0054a33830e 0x363e1a682e68017 0x16c26c8c6470bad) (w 0x21ea1f0c3e10392 0x68442f85e7187a 0x24a261ec5df0336 0x193c2ea4c5998b2)) (q (w 0x36562f3880c9b27 0x365e45c85e71129 0x233a6ccc1a3133d 0x3cc42b4d9b8c5e) (w 0x367e03a87969b3b 0x36426d0c0f914c1 0xbc6c94d9187e6 0x2c92017c69704b6))) (q (q (w 0x302a6c9c6450c8e 0x178c5c64c0b8c8e 0x368e1c883ba971b 0x14ce35c85330db9) (w 0x15a26bac1d51ae9 0x17a45ef432f865e 0x1a043558aa297bf 0x369638a8d409547)) (q (w 0xb824d0c9a105c1 0x1bc08f4da792ba 0x193e327831a9b53 0x116a0d2c1a505c1) (w 0xa4410f40418082 0xa4618f8c52843f 0x364222dc5fd1ad9 0x11245b14c538be2)))) (q (q (q (w 0x30762f18c1c9adb 0x302a6b4c1a11ad1 0x98c5d44c0b8be2 0x156e256855a9753) (w 0x2db2672c69b19c9 0x20144cc4b6d8d3a 0x328e1e38ca29333 0x26f2167cb6b059d)) (q (w 0xf1c67b49bd82ee 0x35fe1e38d7e99ef 0x2b9a521c1e11485 0x246b046858d0a) (w 0x35862f18d8c95cf 0xbd251acbab1469 0xde40708541088e 0x36360ce8a06888f))) (q (q (w 0x261a6c8c6011251 0x284c32049878bfa 0x126c24980189427 0x36b60bd811a9b57) (w 0x1fda6d7c1a905c9 0x104a6d8c1830312 0x8d26d9c11f00d6 0xdc45038d5303d6)) (q (w 0x281c1674db598d6 0x21042f3884e859f 0x36566ca87fe9b6f 0x36e645685e51265) (w 0x36ee49485e11265 0x36f645c85e11175 0x1ba24cbc9971225 0x1a2431d831d070a))))) (q (q (q (q (w 0xf9c07385d90bae 0x153c34f8a1509b6 0x37062dc84d89b7f 0x370e40685e1101d) (w 0x21ee43d85e110fd 0x68444986451549 0x641e94aa5833a 0xba6e2c01f0046)) (q (w 0x250a169c68905a6 0x1bfc42b4dc7948e 0x37262a784db01e6 0x16226e5c6ff1231) (w 0x334c4924dcd991a 0x222a6e7c8c11152 0x1bfc40a4dd18dfe 0x37562318b549ba7))) (q (q (w 0x1bdc6e38dc91ba5 0x371e3818dcb0d8a 0x1bfc6e386751b9d 0x37261a78ba89b8f) (w 0x2544371814113dd 0x372e16182e493df 0x46a6e7c0ed0235 0x6d40024dd381ee)) (q (w 0x13626ebcb9505ce 0x1e2c3c78c8d09f2 0x376e07b84da9bb3 0x37763c78dd909f2) (w 0x7a26efc6190775 0x17b44c441e9809e 0x26d24c4cdc70b2e 0x133a6e3c0d9096e)))) (q (q (q (w 0xf945368de18086 0xf0410582e694db 0x1a162a786849bc7 0x2d7a6f2c34f0ad1) (w 0x350414f83bf0c32 0x214c62887151bc6 0x1cc07688471086 0x248c48481210236)) (q (w 0x1622491c9231082 0x6244914b5f9112 0x2f7c0d5880c9247 0x1b741a6826f05ce) (w 0x119c52c4bdf8c6e 0xefc4e386e9053e 0x14545ef87e9070a 0x1a142c28589195a))) (q (q (w 0x204440288190a9e 0x26b43ff86f718a2 0x2544236853a8fd3 0x136c26f81f7095a) (w 0x14ee2a78bb1195a 0x14ec5efc6f71031 0x39c4d68811100a 0x20041968c510fd2)) (q (w 0x200c4c486a30ffe 0x1bdc48e453b9246 0x1c0c42647e98e06 0x210a491c53b125a) (w 0x17b44f84989925a 0x3942644c518b2e 0x1ae425a8a7f17ea 0x379e07988429bc7)))))))) (q (q (q (q (q (q (q (w 0x328a6f4c0f31081 0x1c0c4054deb80a2 0x21a29dc9230a76 0x14f44754087848e) (w 0xa4c12d49238a5e 0x5041ca8d4a8527 0x19b4256895105c6 0x36fc5d88cad0cea)) (q (w 0x14f46ad4d4b8a9e 0x20ea6f6c5410a5e 0x14542a0882d1106 0x48414e8ab89bdf) (w 0xf246a54ab98782 0x216c2a78bab1b7e 0x352e49681f30312 0x213255cc1991571))) (q (q (w 0x352e37b892d1a96 0x36fc33684ad13dd 0x23140c4854f195a 0x352c45e88b1116e) (w 0x14ec0f985b70dee 0x175c4af8a5693df 0x254437183850c76 0x1a7c2a78dbf0cda)) (q (w 0xf4c1e788fa92bf 0x27be38189ee91f7 0x1d6a52bc5f90a75 0x27ba6a5c35106c2) (w 0xb42d249ef94ae 0x27bc4968844805b 0x7cc2f9895e93df 0x36fe16082e294af)))) (q (q (q (w 0x202c4018a5717bd 0x14ee4f7853b0e06 0x258431d8d030439 0x27be07c861d01f2) (w 0x1d2425786150ea5 0x99419881e7195e 0x275c142802b094a 0x267c6768305178e)) (q (w 0x3e417e8007057e 0x340e6ba81f683cf 0x20a26baca2918e2 0xccc0f34df181b2) (w 0x262407c82bf133e 0xcce29d85b7178e 0x30c26f9c0d911ed 0x97c1e04df581f2))) (q (q (w 0x35d26fbc35b05ce 0x33b26bac54f01f2 0x21ac29d4df9871e 0x1fe2199c3331002) (w 0x1aac6b5453b91fe 0x1322435c6790d02 0x8ec40d48ff8d0e 0x7c01183cc9ad7)) (q (w 0xf8e1f283e3087a 0x257a1f2c23b1099 0x6241dd4dfb83e6 0xf9638183e49bfb) (w 0x137c0fb846d1bd5 0x153c06580d1022e 0x21f42568a14822f 0x76c3c687b3191a))))) (q (q (q (q (w 0x220c08b811f01ee 0x323600381890b12 0x33c2db86c514ae 0x21ba6f5c54f01a2) (w 0x1884317884f1b6e 0x1a146b686dd1082 0x220c08f80e701ee 0x45c06581890476)) (q (w 0x35ac2a083730b6e 0x17c44af819d03f2 0x1bc6514117819e 0x137c0fb846d023e) (w 0x22a46ce81890a9e 0x32c06885b7022e 0x33c2db86c5191a 0xcb46f5854f01a2))) (q (q (w 0x45e19983e51bd6 0x210a0fbc0f71b51 0x45e08b83738476 0x45a1f2c0f9191d) (w 0x10f41e741178dfe 0xf7c1ec84b7096a 0x106426483f307f6 0xf42342c5f5082e)) (q (w 0x12dc2ec8485033a 0x133c01e84090d0e 0x1a442fa86850992 0xeec1c585688d0b) (w 0x45c3f44c8d8782 0x35b62528cae9ad7 0x32b402884631741 0x156c41e811f0b12)))) (q (q (q (w 0x216c079817112a6 0x134449e88fd1926 0x34408b86c50dee 0x34926b5cd6b0666) (w 0x1bf44624d9d8a7a 0x36de37b88c49b53 0x367208bc1171ad6 0x12b426d4d9d8a5e)) (q (w 0x12126ffc5591bd7 0x132455d867d0d0e 0xccc06388b30be2 0x45c40585370ffa) (w 0x1c2439580d28667 0x12bc68a48b3900a 0x1ba44e387289a2b 0xe5c5ee8cad11e2))) (q (q (w 0x295c3ff87f9135a 0x153c08b8811100a 0x1ca429d88028e53 0x45c40088190666) (w 0x348c25784da8667 0x75c4fc453b9166 0x1bdc1994729873a 0x380628f87389a47)) (q (w 0x114e229847b003d 0x133a23dc1031645 0x21d41734b23818e 0x56243ac1ab1136) (w 0xafc1ba41598eba 0x17f45a78c209c07 0x2d8a5a7c62f07ba 0x131a702c2e70586)))))) (q (q (q (q (q (w 0x38262978e07896a 0x2fea705c0cf1acd 0x21ea706c2fd1b42 0x8c261ecc3d1ad2) (w 0xafc5974e0f8c16 0x384606389b4965f 0x359a5bac10116e9 0x314c5924e1382fa)) (q (w 0x40407c87f89c2b 0x3866079885a9c2f 0x386e063892d10b5 0x3876297853d1991) (w 0x2a126bec60b1af9 0x2cc0724e1f83ba 0x388e21e83d09c43 0x1ce2712c0f9023d))) (q (q (w 0x352c6664e278512 0x38a628f858a999b 0xe34715c29f077d 0x245c1e04ccd999a) (w 0x2bfc3c78569077e 0x38be11d880a9c5b 0x10ac5aa80710e31 0x33c0908dcf1ba6)) (q (w 0x153c2c48cad15fe 0x1ff40be881e9ba7 0xe7c08089d0903f 0x38ce1a6897a9c63) (w 0x1ea260dc1771835 0x352a71acb8d040a 0xaac47883c1117e 0x38de0c1878f16aa)))) (q (q (q (w 0xa242368a1307dd 0x29441808a150b82 0xe4408189510dd2 0x2882081c54f191e) (w 0xf046eb8ba905ba 0x1ce41b08c9c85bb 0x11b6444830196aa 0x1d94509c07314c9)) (q (w 0x2bfc2364c8f96e2 0x153c5d88589195a 0x38be717884c88db 0x2132715c3951c55) (w 0x332271cc82d02d2 0xe646d34e3b87b2 0xe6615f847b1a2a 0xb8423d8baf12b9))) (q (q (w 0x2eac15f8d150732 0xac6158825a8733 0xd454981531331 0x29441618965022a) (w 0x6ac1ba82e70cea 0x1f6a0a9c3991136 0x13621ccc7f70302 0x218a1e3c3c70792)) (q (w 0x22241a0495d96d6 0xeec2c48cad0c32 0x153c1e082a50556 0xf0448b80948683) (w 0x2d1404a49178306 0x22b453d846d072a 0x229444c84d10dee 0x2ebe3ff89998306))))) (q (q (q (q (w 0x1acc6d3c5cd1081 0x16142c488891966 0x229444c86c5195a 0x134437b8a7b115a) (w 0x29ec0bb884094f7 0x361c5c94a7b975e 0x6246a087a30e2a 0x136c07689c7072a)) (q (w 0x1ebc2944d87895a 0x226a3d7cb9d0a53 0x226e0d583751c0a 0x2e82702c07303b5) (w 0x76c08d811f00de 0x2bb60398aec9c7b 0x260271fc07314d1 0x2d7c7164e4187d2))) (q (q (w 0x32b45d58e2d9762 0x62c5aa4e438306 0x1b1429485850b06 0x83c3a881e89c8b) (w 0x19040d38a650fa6 0x1d923a8c995146a 0x19dc10780b1035a 0x54c3a885950b82)) (q (w 0x136402b83b30762 0x2c61ca899509b6 0x35041d78b651bb1 0x16141ca85e70682) (w 0x2eac49e41538b12 0x19ac2ca8a348683 0x2e7422485a1034e 0x38f421545a1889a)))) (q (q (q (w 0x1f1c5cb8c988ea3 0x136426f81db0f06 0x1464576875108c6 0x16142c483411032) (w 0x179c1e38e43195a 0x28cc2474a358306 0x1d443cd81db0b16 0x28d23a8c7630856)) (q (w 0x134436286f71926 0x35e42c1479b94f6 0x1e6c7224a358b0a 0x299637b8341078e) (w 0x1b8c3738bb10161 0x160c0c484fb1032 0x12b41e385e70b12 0x20642e687f896cb))) (q (q (w 0x29942c284fb0dee 0x1fae6ee87ea8b9b 0x54c64786770b2a 0x2ec44e38ca11c56) (w 0x156c07c80ed10b6 0x179c2c284fb0b9a 0x136c02b8341078e 0x29945b284ad09b2)) (q (w 0x32820a9ca7b0dee 0x2ec435989c70162 0x12b40a981891032 0x1bdc53d85e714ca) (w 0x254c42d40b1878e 0x162444484631032 0x2b8a0a9c0b10dee 0x17362a080e106f2))))))) (q (q (q (q (q (q (w 0xccc407863d1c81 0x62440c87f70b9a 0x1a8c058815302c6 0x1bdc3cd8a7b0bce) (w 0x1114220886e8163 0x16842e685831002 0x58c0c488190fee 0x1a8c058841b195a)) (q (w 0x1bdc3cd8a7b0bce 0x4845a58b528163 0x179c3a880731616 0x6ac3b688c482a7) (w 0x11042d443338346 0xccc3d7858b088a 0x24f441d818902a6 0x15342a3881911fa))) (q (q (w 0x1b1437b80b10a9e 0x1e6c53d85e70d46 0x60c2a78e2c8163 0xe2c1ca830082a7) (w 0x16245aa82ab077e 0xc060c4854f15fe 0xc04199c54f16bd 0x203411d884e8603)) (q (w 0x2c437b89290837 0xd8415283c08163 0x153c0c18cac8b43 0x1d4631d86688b9b) (w 0x19023b6cb79098d 0x25443cdc6e3051a 0x15c67b47af8cda 0x328a437c4d909b6)))) (q (q (q (w 0x47c064806f126e 0x2bb40ed84dd0236 0x412532c42b1113 0x76432141058586) (w 0x2b8e68982e094f7 0x2d2e2a385190b09 0x165c4998b8f1c6d 0xd042d681530b26)) (q (w 0x1bdc31785fd175e 0x162465683c707ba 0x33820a9cb4b0162 0x2bb42a68a650136) (w 0x171c3e98a7a8137 0x12bc26987190b86 0xf9c26b8db289a7 0x170c53d85c689af))) (q (q (w 0x134c44487d309ae 0x26c28f858b0912 0x164c2cb8933163e 0x24f42d681a315da) (w 0x33e45d788fd1032 0x2d2c37b862f0bfa 0x54c1ee854d0a9e 0x87c18e409b8162)) (q (w 0x104c33d86890b2e 0xf742fe85ad0cd2 0xe1431d80e707ce 0x271c65084db09b2) (w 0xf946598897095a 0x1bdc31788ad0666 0x2c436288a50ffe 0x29ca0a9c489078e))))) (q (q (q (q (w 0x76c0d18b8f00e6 0x33e433880f701f2 0x206426c84df07ba 0x1ecc5af84630e8e) (w 0x1b1443e85290f56 0xd041e38cad0b12 0x4841738800843f 0x1b74063834d05e2)) (q (w 0x68c3408ca700d6 0x17f467c85ad0826 0x12b426c83e707ba 0x145437b862f043e) (w 0x54c2c484890b0a 0x1614656809b0162 0xb9c68441538b12 0x30a406380e1069a))) (q (q (w 0x16b40d18681194e 0x15041ee85fd19f2 0x1b1437b862f1076 0x2c404d81530a9e) (w 0x2664410409b935a 0x173418041538ffe 0x23a440788311256 0xf742d685971b72)) (q (w 0x54c6d885e50bbe 0x2c431786f70136 0x3841bd81ca82a7 0x1a046538c2901be) (w 0x15041ee8cf90b5a 0x177c058862f02a6 0x204c42d409b8136 0xeec13f82a88163)))) (q (q (q (w 0x54e57f835d1596 0x1e846a08bcb1725 0x1ccc39b87170ea6 0x271c5a282a8843f) (w 0x2eac35a83971402 0xdee1c387528603 0x134e06880cb0e31 0x137c23185191741)) (q (w 0x147e2c48585195a 0x147c670848d1c51 0x28bc386871f00ee 0x1fe2246c0290192) (w 0x38c43fc451f9026 0x1bdc2c9c8190a9e 0xfbc3c5874e8b9b 0x17341f2885a8e67))) (q (q (w 0x104a2e6c6f71026 0x19da39bc60507ba 0x16f402b821f020a 0x328426d84d9072a) (w 0x32cc25684fb138e 0x1624402830102a6 0x2ec45af8cad0b0a 0x348c40786f71032)) (q (w 0x20442e686c505b6 0x12ac2e889c8820b 0x26c2a58a7f17b6 0x200c34d86b70ffa) (w 0x2f3450341538b9a 0x1a6c166831f06ee 0x7cc4e18c74843f 0x355c66e81530376)))))) (q (q (q (q (q (w 0x21a418f87fd043e 0x173440182cd0136 0xb3c06d87d882a7 0x1ff418989c103e2) (w 0x1fe210fc869063e 0x87e10f80e7192a 0xaa454883610779 0x252c31f8589195a)) (q (w 0xe144e389510dd2 0x20444028bb1043e 0x26c18f84470fee 0x54c40c85cd1006) (w 0x351a10fc1051002 0x203a180c1c307ba 0x200c04d821f14ae 0x20040a988190b9a))) (q (q (w 0x15443fc4105820a 0xcc29d4105820a 0x54e1d882e305c2 0x259426f89d107d6) (w 0x182c0418bb8843f 0x2e240a943bd87ce 0x87c33a867112a2 0x54c1de84d882a7)) (q (w 0x200440786f71032 0x5dc2e6809b1a46 0x4140c1818b0fb6 0x87e18f844682a7) (w 0x87c0a9854f17bd 0x200c08281830fee 0x1c72082c5cd0136 0x46c08f84af01a2)))) (q (q (q (w 0x137c1f583c709b6 0x12b40688ba082a7 0x16141e384db0236 0xfa465943bd995a) (w 0xbae175855b12a6 0x137c24580510779 0x54e2c48153023e 0x4845aa80711afd)) (q (w 0xef61f480cf1696 0x12b44bf8b8f1965 0x12bc583453b8ce2 0x137c0148051091a) (w 0xf1c08f811b09b6 0xb746cd86688ba3 0x16f41e08677053a 0x361c26c83950c76))) (q (q (w 0x12b427d89c71942 0x2ec43058dd31966 0x32b41e388db0666 0x16140a980f70912) (w 0x1b1410183410b12 0xe5416e86768e8f 0x2ec44e38d870b2a 0xd041e3885b109e)) (q (w 0x29a40da802c85bb 0x32b416e85888f43 0x319a16ec58509f6 0x16b4114821b0cf6) (w 0x18bc1ee87370b6a 0xbac244860b05ba 0xf9c07b874701ce 0x3b41de8cb309aa))))) (q (q (q (q (w 0x26c10185cd02a6 0x16246568341078e 0x1b141f481050b0a 0xf1c362853b09b2) (w 0xd042c28589195a 0x2d1448b4153820a 0xf1c5a5846d0f1e 0x2e4a16ec333195a)) (q (w 0x2dc43cf84c3193a 0x2312175c6770eaa 0x1bdc0a983bd86e6 0xe543204153820a) (w 0x32cc236c9c71942 0xccc6ee8dd30fa2 0x24ac45d86f71266 0x16242c28cad02a6))) (q (q (w 0x348c08286c5078e 0xf1e37b8c9282a7 0x233a0a9c15309a2 0x13641ca85bd05d6) (w 0x13ec4e38ca1138a 0x32cc0708379095a 0xccc5d882dd104a 0x32b42c485cd11b6)) (q (w 0x174407685850a2a 0x54c16d86f70682 0x414362809b0406 0x27046c6831285d7) (w 0xc7c1a68dfd070a 0x7c46ab87ba89ab 0x19743308a21046a 0x48436e806b0c42)))) (q (q (q (w 0x36c0d181bb1562 0x31ac51d8b6b018e 0xbac18f886909aa 0x16142e8851501ce) (w 0x80c36286f70682 0x54c16d81050136 0x13562a8884485d7 0xbaa29dc60513e1)) (q (w 0xbae60084d1078e 0x80c3628a610ba1 0x54c16d81050136 0x173426a85cd11a6) (w 0x20c416e893289ab 0xd042e880e70522 0xb6c10186c50dee 0x135410f82eb020a))) (q (q (w 0x13441e3809b02a6 0x213a082c1050312 0x204c42841538bc2 0x36ec0818cb085bb) (w 0x164c40141038b6e 0x329c2d642eb8dee 0x2ff46f783dd018e 0x177c2bf80f91c16)) (q (w 0x16e450a4341820a 0x374c29484ad1942 0x153c1998883195a 0x18bc1a088d311b6) (w 0xbac00386c50206 0x23121a0c6f7020a 0x1bdc1a088af07ca 0x35b408f434185d6))))))))) (q (q (q (q (q (q (q (q (w 0x344065838d060a 0x3e415f81e712d6 0xd0400388d11176 0x26c10182eb022e) (w 0x26c1808102822f 0x40e08b86f7020a 0x2952175c51f1005 0x2c1c2578ae70e66)) (q (w 0xa4252854d091a 0x3e408d811f0ba2 0xb7437b8d75127a 0x177c04d82030d8a) (w 0x174216ec2db020a 0x1b14422855101e6 0x234c16d809b0406 0x1c08b82eb05ba))) (q (q (w 0x11b443741038206 0x3dc6ec87d10f5e 0x220c2e88589195a 0x137a08bc3330a9e) (w 0x40a16ecc710b76 0x37046504103935a 0x374c29442eb895a 0x153c5af8585195a)) (q (w 0x12dc06d84c88603 0xf1e00c83d08683 0x328417583950fd5 0x16246568301138e) (w 0xccc5d58c0f1106 0x36f437b8dbb0a9e 0x4146e181890d8a 0x23a4495811685d7)))) (q (q (q (w 0x36ec11d884f0bc2 0x62417582db0dee 0x26c10186c51b86 0x18ec4d042eb820a) (w 0x18643ba866904be 0x1e3c244829d168a 0x32b41e083bb0856 0x2b3c5a583330b12)) (q (w 0x2eac607818306ba 0x33c5bb43018a9e 0x2002236c819118a 0x11b4180837386e6) (w 0x31c55c43018346 0x30a465381eb069a 0x20ec0c485410d76 0x11b63408819118a))) (q (q (w 0x329c36e80c71b1d 0x37bc3fb448d8d02 0xdcc2bf848d0a82 0x68c37b830108da) (w 0xf740df8cf90b5a 0x18bc08181050bbe 0x6fe04d82eb1ad2 0x281c6a981eb045d)) (q (w 0xc7c0e18d5706e2 0x26c1758d69037e 0x6fe08181050bbe 0x196c11a42eb9a46) (w 0x23ec033805b0bae 0x19e0f9831f0522 0xb3c0f784090995 0x19c25b80db1b6a))))) (q (q (q (q (w 0x19e434831f0d3e 0x207c3fe81171125 0x87c033886d110a 0x80c36282eb05b6) (w 0x1bdc2db81050bbe 0x19e04d8103037e 0x26e0cd81a10a75 0x1fa2081cd890241)) (q (w 0x19e38180671c5e 0x41620c805f081d 0x6208bc0e30fb1 0x19da0dfc495093a) (w 0xfac26f41ef866e 0x12bc5f6421f81ee 0x1e60c68078859f 0x2142175c2290831))) (q (q (w 0x244a180c8d11292 0x296c06643718e06 0xdce0bd8dad199a 0x27ba236c3510775) (w 0x38ac3ab448d8722 0xc7c34f843a89ab 0x2a4459443b83e6 0xab4389875e8a77)) (q (w 0x16e62b884e88b27 0x145445e8b5d1065 0x2cdc51e89d906ca 0x185c3088d1b1272) (w 0x6ac50445bb920e 0x17622dec5e91242 0x175a2e6c3f70bf2 0x170a2e8cb6d0de2)))) (q (q (q (w 0x276445e45e98bca 0x197625984e88cb7 0x1b9235dc5450dd1 0x214c1cb86130c2e) (w 0xe5c63645bb8b76 0x17d42e946f182de 0x10e466884028e67 0x17c01c84350a0a)) (q (w 0x131c20784190a86 0x684343865f1842 0x31444f8845b0b6a 0x18c42a1474787ba) (w 0x133c34384b50b5a 0x33123bac3dd1842 0x924216849d0ca2 0x7fc093831c8ca3))) (q (q (w 0x2cc124863317c2 0x3940e5801b05aa 0x1aa419387470086 0x49e3ba83dd0df6) (w 0x16b402186330395 0xf74093867b1aee 0x21c420141278eea 0x10d428285070326)) (q (w 0x2cc05b84c70a86 0x20402f83cf096e 0x197c318840f0832 0x26c382877507ba) (w 0x100c28284ec8137 0x106423b849d0046 0x8a400d80b3082a 0x70c35484c701ca)))))) (q (q (q (q (q (w 0x16b42da867b0d0e 0xf7404d81c517c2 0x49a04dc7050eea 0x16d433d86a905de) (w 0x1c143ba83dd0b5a 0x75c04c409b8136 0x49e31089d88133 0x13620e2c7051235)) (q (w 0x75e5e284650ce2 0x1a32097c257025d 0x236a23bc19f0342 0x1f7a3a3c85b128e) (w 0x4ba3bac18502de 0x152c6f1412f8042 0x1ebe03388728f57 0x1b923e8c3f109d1))) (q (q (w 0x15bc3e847eb8c3e 0x5b603a816c8fa3 0x15f22dcc6990b71 0x142e27584ef0a16) (w 0x2a1c2e4850506d9 0x42c08483cc903f 0x47c014811a9067 0x78c1f58a848053)) (q (w 0x6ce0d985a283c7 0x21b61b183531949 0x21be1508b810ead 0x21c61ee85fd09ad) (w 0x29625382b70149 0x1a442cb85eb0ba5 0x6961b381a490fb 0x3752442c68b1519)))) (q (q (q (w 0x156c4a98bdd195a 0x145c21548898aa2 0x153c4418cad1167 0x1dc41d186ad0282) (w 0x23ee0c4875d0ea6 0x47c02780510b8d 0xa8c5aa47fb8ff6 0xb5408480c4922f)) (q (w 0x2c9c1df494b8976 0xb140278cbe92a3 0xc0c1838029023e 0x13a24bfcafd12a2) (w 0x13a24ccc67f0d16 0x924d0c3cf07a2 0x270628a8521148a 0x32da4e2cbc90e0d))) (q (q (w 0xd7c65b49c986ba 0x43e059810e93a3 0x68c33781270b69 0x27be1af82e705c6) (w 0x17624f8c09d1139 0xfdc504c19d0342 0x349250ac8730d3a 0x22d251ec5770aea)) (q (w 0x1e243ab4a4580ce 0x98c1074a5787da 0x1b92530c1a7171a 0x12cc23b4a658722) (w 0x29ee2268cda94e7 0x159235bc6b714e5 0xe444b0495b92b6 0x2a162f88a1494e7))))) (q (q (q (q (w 0x1ada55cc5150dad 0x15dc21e46b78d32 0x18bc2d94aff8aea 0x256a2d9c1a10336) (w 0x66c65e495b8c7a 0x2dbc17c4b4b8342 0x2efc2e14b5390c6 0x3841c04b5f8b8a)) (q (w 0x67c125895d05ee 0x92e43182570336 0xd341af836516a5 0xe060cd801d033e) (w 0x17324aec16f1091 0x25741dd45cd8d3a 0x7400b8021070a 0x12b42ac8dda92bb))) (q (q (w 0x33c06585250e2a 0x10f25a9c7a701a2 0xc0a5b2c5350a5a 0x4725b5c2bf073e) (w 0x17d414c4b77809e 0x14845b784cc9727 0x1a445c944cd8a2a 0x2e5e2b78c2c9727)) (q (w 0x13725d0c56b1859 0x1b840904baf8cda 0x32c38646e1823e 0x22fc5c583b69773) (w 0x33b458343b78b2a 0x3f617e800701fa 0x2b44105825f0951 0xedc1e083bb0672)))) (q (q (q (w 0xce62ca8003001e 0x6dc10386431565 0x1c4c35687d30e7e 0xcd40018b050eba) (w 0x165445f874c836f 0x6dc36485a28953 0xcd426184a9160a 0x19dc30a84ff0672)) (q (w 0x47c08d80cb0156 0x27cc1ba41b78b2a 0xce60c5897a866b 0x2e3a27fc09d1031) (w 0x173a364c5950bc6 0x19f42e7474d933a 0x349c1dd48bf8996 0x3e416e854d0f1e))) (q (q (w 0x169c31286230312 0x1c1448e818917de 0x1b6c1ea89450f5a 0x236c26484cb069a) (w 0x219433e89a3133a 0x23f449e86090d52 0xc942fb89330b2a 0x3e46d642dd9252)) (q (w 0x11cc4d1869511b6 0xb7406380e11076 0xb760e183250346 0x2312239c17110b5) (w 0xb764a1881905ba 0xbb41788bd3117d 0x322a176c94304de 0xd0c04e42f18aa2))))))) (q (q (q (q (q (q (w 0x206456982f1121e 0xc8446d82ef115a 0x125466242f1918a 0x216a45fcad71b26) (w 0x29743a642f185e2 0x1d36462894301f2 0x274564859b1b21 0x30ec46d49a3921e)) (q (w 0x22b440c89a30e9a 0x231416e82ed05e2 0xb7640c81891286 0xe0a176c16f10b5) (w 0x74216ec94305ba 0xbc62678c55008e 0x74430083dd0ed9 0xb9a178c2f10086))) (q (q (w 0x6623a6c0cf06d2 0x206441d80cf06ba 0x25141af8d448333 0x14540d181990a82) (w 0x1db60238de08333 0xbc24d1c3dd16f1 0x6664a182db0332 0x28324d1c9a31841)) (q (w 0x6fc20c4ab386be 0x2efe55988da960b 0x132a5e2c5311649 0x2f360238bc98086) (w 0x299c4a14bdb8966 0x68c4d38bbe97bf 0x6644a18bdf128a 0x16c086419985ba)))) (q (q (q (w 0x1f4420880b30d42 0xdb45928d2d09e2 0x12cc44989910a5a 0x23bc580811a85bb) (w 0xda44a248ef82fa 0x36440f883b0a7a 0x1a843de87c90166 0x224c173899f11b6)) (q (w 0x23ba40fc0c70966 0x36c41d87c907f2 0x247440f88c501c2 0xf740d1881905ba) (w 0xd0c02180c7180a 0x23be298883a903f 0x62580c1091661 0x27a598c53f0a62))) (q (q (w 0x28cc2c287f502c6 0x1db42a280930a2a 0xec07384b309d2 0x734124826b07ee) (w 0x22b4268809d03a2 0xfe40c869d007e 0x24e34e83fd14f9 0x2c9204fc4b31321)) (q (w 0x2474049809f1506 0x2a5201fc4b3007e 0x12cc26381cd87aa 0x131416e426b9252) (w 0xb740e684ca85bb 0x24a425981a304d6 0x2f3401f8933115a 0x13fc0e8403f8966))))) (q (q (q (q (w 0xfc48e8bdb039b 0x73201fc8ad09a2 0x2f6c40f88ad09a2 0x9ae2598bc8839b) (w 0x2c943e4856f07fd 0x132c29a852d01b6 0x12cc13581d1098e 0x15ac4c88ad684d7)) (q (w 0x36c3e489930ade 0x9ac02381d10966 0x207c01f81cd123a 0x14b42788ad685bb) (w 0x9ac16e84c9151a 0x12cc01f81cd123a 0x3143e4403f903e 0x13ac27683f90cfe))) (q (q (w 0x1eb20e6c5050a12 0x262c135c9331b76 0xf5449484b30346 0x141454e826a85bb) (w 0x68c13543ff9252 0x86c2eb44ff9252 0x17e423c8483082e 0xdb456b84ff153a)) (q (w 0x224c1ec84c907fe 0x11c1ea84b30346 0x9ae135892887ff 0xb760cc881f05b9) (w 0x20ec0b28a5d07fd 0x216c6cc88c501c2 0x39c41988db1032 0x11c1ff80c705ba)))) (q (q (q (w 0xfc40f81991126 0x31c0e684ce808f 0x61c08f812101ce 0x128c24e8b25123a) (w 0x596259840f092a 0x73612489cd1989 0x102c0e6845703a5 0x1fd43e4816507ee)) (q (w 0xec041807d1032 0x59630584b300d6 0x2c9470486a30e0d 0x10645ff83f1093a) (w 0x11c3058165082a 0xfe0cc881f007e 0x11e13482630781 0x2d8a0b2cd65059d))) (q (q (w 0x12dc22b41cd8896 0x3441ab809885bb 0x267c50681a50196 0x24f446282bf060a) (w 0x19c4a281a311fa 0x104a1ffc8ad01f2 0x190a205c3fb00f6 0x333c59380731982)) (q (w 0xfa463d820f0422 0x104e07c8e1f03ba 0x2472205c4a70815 0x102c3fa8a33174e) (w 0x33da205c3fb0be2 0x136c26e845788d6 0x19c431184f508f6 0x16942d488bf0ce6)))))) (q (q (q (q (q (w 0x68c1ea8bd307b2 0x24a223dc5f10b6e 0x132c61083d50b4a 0x243a27fc4ab0ce2) (w 0x24a23b6c03f0162 0x24cc5d383dd08f6 0x68c47e893d0826 0x80c07c8067128a)) (q (w 0x13fc26e8a9307ce 0x3e4063876d123a 0x66401f890f0346 0x104c176811a8827) (w 0x104e01f890f01f2 0x26ac3f0834d1571 0x18843e484b701b6 0x7241ee8d210816))) (q (q (w 0x25142098db918b2 0x1a8c19580f900ce 0x243c10183ff05fa 0x2cb20e4c199007e) (w 0x1b44462866b0386 0x115a1ffc1a3141a 0x13ec5d784db17f2 0x1b5c36884490cda)) (q (w 0x19ac2d3440b8b3e 0x2b9c06a44138da2 0x129408f8bc702f6 0x1cbc3a48d5f0002) (w 0xe1c1828d270ea6 0x35607c8303071a 0xd8c312840b0825 0x178455980f901aa)))) (q (q (q (w 0x104e23989508817 0x1e3c66d87391a4e 0x374224836306ca 0x24f468286d10b4e) (w 0x23140e1892911fa 0x72445681a31566 0x11ac16286730cde 0x3e44b2867509ba)) (q (w 0xfc4878067128a 0x11cc51640dd8332 0x894566891d138a 0x20ec070897305ea) (w 0x25141a686cd06ca 0x104a112c621118a 0x13dc3ae8567071a 0x89428886d313be))) (q (q (w 0x11ac06e86250c46 0xb144b284dd07ce 0x102c15e866f0cea 0x1a8c47e893d1b76) (w 0x23140e1892901f2 0x243c03389451566 0x22b40d18199007e 0x89c33440dd8392)) (q (w 0x9ac1ea8bff18ee 0x35430584a30b6e 0x24a449e86210c4a 0x251455988c50386) (w 0x66401f890f00ce 0x24740e488ad0346 0xd8c06a42258eda 0x24f411283ff1442))))) (q (q (q (q (w 0x2acc46281c31252 0xfc4878067128a 0x72445681a30332 0x182c5d240d581ba) (w 0x169426e83d507ce 0x247406a86730cea 0x70c49480dd0eda 0x7244568ab3118a)) (q (w 0x19c4a281a301f2 0x3560cc803f121e 0x2dfc3e484b70995 0x128c5ff840f00fa) (w 0x1a8c383860b1126 0xf54462890f00ce 0x72633985a501bb 0xe146a687750775))) (q (q (w 0x7246dd843b03e6 0x70470d8c6b069a 0x243c0d188c5063e 0x354415641c98b36) (w 0x1d4c38a876101ee 0xf041dd827f0eb6 0x11ac27b87b6844b 0x5bc08a896509ba)) (q (w 0x34411283ff8312 0xb0c16082e71a8a 0x24f445681c906be 0x19c4a281a311fa) (w 0x226a0e4c675121e 0x33ca205c5e706be 0x2c2c1eb8285066e 0x1c22209c20f0772)))) (q (q (q (w 0xf5c3bc87130592 0xd417681208593 0x23f449e82c900e6 0x68c01f890f1526) (w 0x24f4209829f0cea 0x6642f386730b4a 0x1e0459d44138346 0x115e1da85690dc2)) (q (w 0x3b416787850425 0xb243b2877903b2 0x115c1078b0b07ae 0x102c209835306ca) (w 0x7242f385a51526 0x23f449e86250c46 0x243c03389450346 0x35446d8199007e))) (q (q (w 0xefa0e4c6750ce6 0x24b41d1421385da 0x1d4c38a87710156 0x84c19b82850eb6) (w 0x2a4c10a820f00e6 0x19d40d188fd127a 0x36e41ee8d208593 0xbb41dd440b8406)) (q (w 0x1efc3898353066e 0x19c4a2893d0c56 0x7240cc803f121e 0xb3c26b84dc866f) (w 0xf7425385fd01da 0x1d5c1af83b50eaa 0xcdc2268b810da6 0xb24155829f0fea)))))))) (q (q (q (q (q (q (w 0x243c0338945127a 0x19d433780d5007e 0x18840e489290816 0x239c48e43378332) (w 0x11c10a818900d6 0x68c2058337054a 0x72449486210332 0xffe33a83fe866f)) (q (w 0x3dc1d1856112c9 0x1d6c3a987150ee2 0x11c1e083bb04fe 0x3514068844d07fe) (w 0xd7c16182c105ce 0xcdc45681c3118a 0x23f449e81c91252 0x243c03389450346))) (q (q (w 0x72606a8199007e 0x1d5407680ab0235 0xcde14f83b50eae 0x302c3188bd71649) (w 0x165c20583dd07ff 0xb246dc8c590d3e 0x38463588ad066e 0xd4c1b288c51076)) (q (w 0x276428a834d06c6 0x19bc0e48d050da2 0x243c0338945127a 0x35446d8199007e) (w 0x165c2d583fe8393 0x22b46dc840b0d3e 0x31ac0e38be48593 0xd341b2883b01c2)))) (q (q (q (w 0x68c60a88c511b6 0x1c4a19bc067128a 0xf5c1098779050a 0x2c2c5ce820f0b52) (w 0x145419b892918b2 0xd4c1b1893d0d9e 0x20ec0708c6b115a 0x35446d834d06ca)) (q (w 0x68c0e48c15118a 0xfc4878067128a 0x31642d143378332 0x14e462a43ff9252) (w 0x1dc41d18c1b123a 0x83c10982850ea6 0xe8e45681a3127a 0x165c60586311789))) (q (q (w 0x36e420582c90d3e 0x19ac36583ff0746 0x38463588ad066e 0xd8c1a983651076) (w 0x231406a88db069a 0x25140d181c9182a 0x66401f890f00ce 0xcde17683c08593)) (q (w 0xd3419b42c98592 0x59219bce1b18d6 0x1d6c0528715031a 0x1bc03a82850fea) (w 0x2c2c10a820f00d6 0x71c138892918b2 0x22b448788fd127a 0x14e45f240a58346))))) (q (q (q (q (w 0x22b42058c5882cb 0x1b3460d88fa8747 0x11c1e0891d06a6 0x23f449e82ed02ca) (w 0x18841d1820f050a 0xcdc0d188ad0426 0xffe033894511b6 0x11c1e083530149)) (q (w 0xcdc10982ed07fe 0x2514501883b11b6 0x20ec070890f00ce 0x231406a82c91406) (w 0x25140d181c9182a 0x66401f890f00ce 0x1614232848e814b 0x6340a842138b16))) (q (q (w 0x188c109891d0a72 0x3840e382711252 0x111410941518fea 0x5440b2891d0b16) (w 0xaac2b487a301c2 0x1b341da8c6b115a 0x236c49e834d06a6 0x305446280e101aa)) (q (w 0x19c4a281a30392 0x2940cc803f121e 0x596655885a82a3 0x188c67b855b10b5) (w 0x21c42358929036e 0x2c1c16784af09ba 0x1bc0398e190236 0xe8c3fa84a702ca)))) (q (q (q (w 0x23f449e82030556 0x2940d181c9182a 0x243c03389450c42 0x59609b8199007e) (w 0x70421d80dd04d5 0xe140b288ad0386 0x72460a88c50776 0x243c03389450346)) (q (w 0x35446d8199007e 0x164206ec2ed02a2 0x15140a8c539031a 0x222416784a7123a) (w 0x24b40378073160e 0x1fd442d8cab02de 0x23f449e88ad0556 0x25140d181c9182a))) (q (q (w 0x66401f890f00ce 0x266a0b2c137014a 0x2884655893300d6 0xc7c4948bbd10b6) (w 0x224c06e81650386 0x72460a88c5059a 0x243c03389450346 0x35446d8199007e)) (q (w 0x36ec140822481bb 0x80c0e1843b1252 0xeec1c288fd127a 0x3342b44165928a) (w 0x3240b288ad00de 0x32ac5d1892d0052 0x5ec47e893d01e6 0x20ec42d894506ca)))))) (q (q (q (q (q (w 0x305446280a501ba 0x68c06a88db0392 0xfc4878067128a 0xbf43a3403f8332) (w 0x106138804080df 0xf0201fc03f1031 0x2c5a052c36502fe 0xfdc5d340d58ad6)) (q (w 0x59629884c881bb 0xb9a0bfc3d51839 0xf3a0c6c26104be 0x368a0ccc043016e) (w 0x5cc09a41b786ca 0x10b421a8542826b 0x9ae30088c68393 0xa061b683f10031))) (q (q (w 0x141423c84551a49 0xbb62968d248593 0x39219bc6ff1185 0x424414436d8026) (w 0x100444643a38216 0xffe0638118876b 0x3492205c6fb1181 0x24c06e8a8307b2)) (q (w 0x264417640dd8966 0x3746de8c05129e 0x143434640dd8966 0x2cc05b84ed05db) (w 0x10ee3188d208827 0x2a741fb82c9081d 0x208c0c0858a8593 0x12743f28d250a62)))) (q (q (q (w 0x253c28a8489094e 0x61c0904181980a 0x1ac04188010fca 0xd0c06381810832) (w 0x22ec2f2889507ba 0x177c1ee8c050592 0x1f940c3811e8303 0x2bcc03580831002)) (q (w 0x115e259898b01ce 0x1f9442181750b11 0x151422b8489094e 0x6046de8d97153a) (w 0x60406e88b68303 0x60651e896e81bb 0x162a22bc1890b15 0x128c3f288b702ea))) (q (q (w 0x14544218489094e 0x11ee0c3858a88e7 0x348226bc6930cb9 0x155c42144fb8c66) (w 0x160c58188b689ff 0x230452284490882 0x11061ea88c3066e 0x1b72286caf51001)) (q (w 0xe5c37445618ca6 0x37452245678aae 0x167e36283371182 0x2914602894f1b39) (w 0x16a636283371182 0x16ae2ab81710b11 0x29142598c4d0301 0x60636283371182))))) (q (q (q (q (w 0xa02300c42d18ad 0x34bc4e5466d989a 0x12cc62684c70502 0x230452283f910c6) (w 0x14544c786c5066e 0x4a40ae46cb8b0a 0x79469d8009011e 0xa9c1e0408f8b8e)) (q (w 0x1d2c3d58137011e 0x1da43c984c30e76 0x32b431f88af1522 0x26045c7850d0d6a) (w 0x5d42be84f50a0a 0x167c45e88b10afe 0x22ec2ca83f107ce 0x1f942d488b907ee))) (q (q (w 0x291427185451086 0x1b7c36283371182 0x604462408f9a3e 0x230452284e5011e) (w 0x1b2a047c6c5066e 0x5d437b88c50aae 0x2304522808f1a3e 0x1f9442186c5066e)) (q (w 0x5767048280811f 0x5d614e8a011085 0x26b46788209023d 0x2c5c07388011086) (w 0xcdc4608a450d42 0x2a6c457866d0d8a 0x16542e38863112a 0x22e468f86f7118a)))) (q (q (q (w 0x22ec2cf83e70b52 0xcdc4608a4507ee 0x90411841818d8a 0x182c15c80830cd2) (w 0x171c31d81d50302 0x16541f3859f1302 0x230452283f71176 0x16a445c86c5066e)) (q (w 0x8c20c0c08f094e 0x20c15c860b15d2 0x7940ea84e083cb 0x20c20c83d50b2a) (w 0x16a445c859f0c16 0x129c1fb88bb07ce 0xcdc4608a45011e 0x5d46db41e58d8a))) (q (q (w 0x110427a8a9082eb 0x28845cc8281034e 0x18ec33486210c6a 0x1bdc46285e91762) (w 0x218c4588d1f02ea 0x22ec2ca83e70b3e 0xcdc4608a4507ee 0x129c2d488b90d8a)) (w 0x22540c08545011e 0x8f83ca 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,1491011),(5,436871705521192977),(8,15369691157),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(20,17593863946245),(22,3837377684772436910085),(23,631419546256495266526410383522),(31,17047003262),(32,108312969576589),(35,7315234848),(41,9076653869361651925031),(51,16979533911),(55,1143983578611638304),(60,1013431976714281105),(67,311992928758686608703401328670),(71,1139538262429696052),(72,81917643251765),(73,1040455223410835663),(74,53330475089945),(76,2150098843603716459575852614696964),(77,9298280539214772478108),(78,8412530502476195242009),(79,15101255885),(82,68722698199057),(87,69826370846779),(88,1143983581094928439),(95,122601385639958),(96,81920126033942),(97,571987392802840601),(102,14942159953224739758086),(106,1108009218089869462),(107,123709488013469),(110,968372884052189236),(126,215420307215128157227577294852),(129,2213847997219260760069),(130,127557309071495),(135,117657878831238),(136,14362787991),(137,139103322128532),(139,815233455969320984),(146,2150128559605231334346751075393563),(147,130300517498933),(149,127558718480548),(150,9224371956933029240979),(151,10940022939),(152,69823015149593),(153,129757943210148),(154,34087612178449),(156,9298167939327006572692),(157,269902968788186869195566759980),(158,17614238560735380151424580822768017425),(159,1121523314164293729),(160,572024229395554336),(163,14429888645),(164,69822679744544),(165,68723637747741),(168,1013431975908974737),(169,1026887242541228062),(172,33551602663459632861003820),(174,9335020887380460077218),(178,120410617389204),(181,85771571437601),(182,184664628830322705),(188,85764121763857),(191,887265758219247657),(198,29140346839060),(200,262470492332655769768214151186),(201,136904097587350),(202,572025879535558743),(203,824258248953725061),(204,7342610376390283010182),(210,562979093835259945),(217,3984965149814423920645),(219,572025875844038685),(220,10773348923201055662084),(223,14631444613),(226,138555176222816),(228,1135030266232430748),(229,810742502202318980),(230,490930293943975942),(231,1026915284316102788),(232,1026919682362613892),(233,1026919682631049348),(235,3837386685927398170694),(237,15089828501747556081668),(239,4464575992130506661895),(241,463918594066161671),(243,30830818381368988665061396),(244,10847144912193109417993),(247,549493036112404539),(251,391835709717291015),(254,819750800968704134),(255,1035923583082487942),(256,1035927981732978822),(265,12396648917279309037584),(267,69827377856572),(270,391851654649405465),(271,463922444504342535),(272,572017632325853239),(274,144294180267719673645361034118545182703620),(277,68726724976693),(285,69824827088921),(290,1121523315238346888),(291,1806001728584532012),(293,138550814466100),(295,144296838723706290810587421937615168020501),(298,2150098843603716468584700197396484),(300,247715573369307155),(301,102266259734690),(309,136904567292102),(320,981902929958592674),(323,30239925592079),(325,14765629588),(328,1040432131384615062),(329,860289795288826018),(332,609136625549358428175966994566),(336,68725651120160),(340,2150158271677774314969489413120046),(344,837766849014022289),(349,722988418740655753939327975428),(356,70126220928824274249482292),(357,69827377455136),(359,51682885181459),(361,631419546256301607894142754978),(363,9335160511064274591891),(364,21104030009139818081447655068085469228),(366,13154820243),(372,68723436593188),(373,8560226106688281059493),(374,9076816020391130185906),(376,1121517265575280805),(383,8117535766419792642076),(384,1035927976698937373),(393,855785096552431766),(397,8781695141208258961583),(407,1819557060908818473),(409,572010484829118496),(410,4612140932571314167849),(411,136901278269492),(412,53330340814865),(414,1108003719927685270),(416,14765432979),(417,15369691284),(419,5839020054),(420,1108009767241474203),(428,68725651234845),(437,4612235513113438691357),(438,810733704834072711),(439,851279847053607069),(440,139103656788064),(441,32038969437725924230635542),(442,454896551270432809),(445,14499618258134516482092),(446,138551150149807),(447,138551150149788),(448,10939768893),(449,139654687866976),(460,702640713216827416),(465,7932924209393097015348),(468,17047216310),(470,122601385640006),(474,127008022913159),(475,3837386693622570016800),(478,1144013267237503001),(481,80273342496835),(483,65894242622850079749456006),(486,887298196832829572),(487,896305396087570564),(488,950348591616016516),(489,124804368744580),(491,178125984538628),(496,1044961022799421573),(497,125908712800453),(498,572010484828921881),(502,1468220762757849094),(503,1468229558850871302),(511,671053938342150152),(513,1035945575865442438),(517,140199813120052),(521,74357276821027540949966995),(525,125352849211479),(526,30240126771225),(529,139102315380893),(533,15053020595190753755202),(535,923326993851793540),(537,932334193106534532),(539,563003283896442905),(540,986377388634980484),(541,127008962617540),(542,119860593524899),(547,139100570427549),(551,563003286043729945),(553,1076480171736342663),(555,53332488618009),(557,15369609380),(559,1067447680156934276),(566,34088820146205),(567,38387453479846891496267846),(569,121510062096436),(570,1044962121573073092),(571,137455463973027),(573,436899746758729745),(578,9076843046387410083975),(582,8560329651539981819929),(592,123709689569415),(594,391843405828792327),(596,468430992873742368),(600,19949194611138482535448580),(609,468429893160902701),(614,63475837468670134038831197),(617,15089733919008555704326),(618,119688342092256459813625888),(619,136904097587398),(624,544992186539229222),(629,122060220711062),(632,123709488226454),(637,127008962543789),(638,549493036985049138),(639,810717758425391156),(640,1148553160413692070),(641,4612109407376003186714),(645,76775866352537745550262422),(646,6641399875368852553759),(648,32989040074777),(655,53332152868888),(660,307041169708493860410606764060),(665,1139540462795194525),(669,1033125767164584837124),(677,15436906723),(685,50033617788953),(688,1139548160719028412),(691,69826371133471),(692,1819512527466668073),(701,4685941425714160394281),(707,3579091739247328362513),(713,32038674262801896899411984),(716,127557309087877),(718,37782953708079925550268453),(720,24741763350557),(725,572010484358963225),(729,139103590449315),(732,1148541614467727558),(733,876630),(734,8597223128693425479721),(740,135254830145686),(742,1040455773166313638),(743,16712122552),(744,631419546256445733528854118550),(747,1071984270166769830),(749,563007134804615245),(750,1842030525804879918),(756,4464607518428148318249),(763,136904701313193),(768,139653010940109),(769,136904567087273),(774,968383332164452484),(775,262474118076930293647676858374),(778,7181320242),(780,1819524075560099884),(781,125908846616709),(782,91813382119446),(783,554003234286264358),(788,1639378441399468076),(789,1639370194458083372),(790,1639378441399271468),(796,1135037413527748780),(800,1648378493358686254),(801,1648386740299874350),(804,609136625549358421578226122914),(807,9408884439714383716527),(808,9371990951015598104741),(813,810716660591591531),(814,135254830145734),(834,1121523315573915796),(839,9408961004756541432034),(850,572024229798355023),(851,16711868600),(858,69825297080351),(859,140204712845475),(861,122604070223934),(865,1144052860663316666),(867,4612172464368527114300),(868,3800484196078147936288),(885,1148549311787319474),(886,138555311210687),(887,69824827285535),(888,572025875709812761),(896,1076417492459208774),(900,1751936540138848260),(901,571987391796207641),(902,1769950938648330244),(903,1148544913472413864),(904,3800308532600386084889),(905,1751958533056086060),(906,1823994134176776196),(907,3318039),(908,1842008532686258180),(909,7748447747163028619411),(910,19948751844240868136501252),(912,3252489),(913,3318025),(914,3350793),(915,68723436609568),(916,571987392802971689),(918,572025878662856735),(920,53330340872217),(921,9187586565073077551302),(922,69822209974304),(923,1031438677166071944),(924,262470492037476332793191841836),(926,3318043),(928,3219749),(929,3252517),(933,3252519),(934,562979092895604761),(936,1062977069368344687),(937,1769972931565568044),(938,14646976032994075500562),(939,1783483730447679532),(940,990388907281733631615105925138),(941,1819512527466643500),(942,1842030525603495980),(945,14352044320389790793794),(947,14499618272979467206722),(948,14794766178158820032578),(949,9408947493957323702462),(951,9297974246605583335548),(953,74961592138865116760277112),(954,9663946777),(955,1112492474403037348),(957,81915763957768),(958,3252549),(959,108312969494662),(960,3318085),(964,3252551),(965,3318087),(967,14942340130748496445506),(968,1801489334743490578),(969,14610298737421724516418),(970,101167217836179),(971,130618134431408136),(972,1044943978355630216),(973,110621398517228527652814911),(974,127556637491333),(976,31435797993665150559920133),(977,3318097),(979,3318109),(980,544996034964398118),(982,468430992873914404),(983,139102583545977),(984,80273342496875),(986,756685010740740136),(989,1026900988382969956),(990,118211594346631),(992,1134987379439861884),(996,1143994578694602878),(999,963850593599782998),(1000,1108009217821393103),(1002,819735405523927094),(1003,1035908187637710950),(1004,80273342496792),(1009,657604719426961424),(1012,16979574880),(1013,4685968447862754230310),(1015,2251609936497483573855380341899308),(1021,299612925378856203508879925255),(1027,1008886589873487968),(1033,53332152868895),(1038,9187550532977523703905),(1044,810728206269186100),(1049,7932987261437885997188),(1050,17614238573116594006839822205619388460),(1054,436899747228540953),(1060,80273342496798),(1066,563003284902903825),(1070,140204444541154),(1072,1148544913740587177),(1074,136904768413865),(1076,100617462030469),(1077,9261310487120478986302),(1078,2576175536713622981926657091674158),(1079,14610384314611676856352),(1082,8117035822322813411369),(1084,572010485164728352),(1085,1035953269560516713),(1086,1121527164602982598),(1088,7932928714643804070023),(1089,572010485164728345),(1090,13758783636),(1091,1004372540053184550),(1094,118210789040263),(1096,139103322169492),(1101,31435797894589808457883654),(1107,468430991934283783),(1113,1010196854899879905402200621122),(1124,138548934582325),(1130,2287666511357753573417),(1135,6198813155830516449320),(1137,2150098844208105591415721020260358),(1139,15369773192),(1141,1117012568181407864),(1143,1144035816084848668),(1144,53330475032593),(1145,8560329705973257527462),(1147,1116972980930379896),(1151,15235514516),(1156,391835709247488007),(1163,262470492148165809932798926895),(1167,1148554258850832504),(1169,1139547059999326328),(1174,47830836387860),(1179,1012666085185398941849200246788),(1181,906210194384828244073138995238),(1183,441403896880578610),(1187,32989040082975),(1188,32989040074781),(1189,968374535534575763),(1190,69827377741886),(1191,15369691343),(1192,279253416621113366),(1193,436896997308620825),(1194,140202162667727),(1195,572025878662799391),(1196,563003286044123168),(1197,172881887584468717800025651669693069017118),(1198,105014299688985),(1199,70126220757660545743331415),(1200,572017629976780822),(1201,69825297047574),(1202,51682885394454),(1203,69827377741879),(1204,16846127252),(1205,34088551882774),(1206,9408969982265559056532),(1207,1148539965200285846),(1208,69827377725500),(1209,6936791021115222950025),(1210,5839020087),(1211,14094073989),(1212,14094344325),(1213,32988100558865),(1214,279253417023758361),(1215,262463237892168246970890264598),(1216,495453140528439366),(1217,76169374120719644240347284),(1218,16711999672),(1219,139103590695108),(1220,810695765172363284),(1221,127008023134358),(1222,139103322169365),(1223,14765711508),(1224,15101214925),(1226,69827176415287),(1227,8486529217774857560160),(1228,122060220711091),(1230,1112492474403037332),(1231,30240126828564),(1232,74357129229031411410845828),(1233,8560320673483221794948),(1234,136904768422071),(1235,16711606441),(1236,68723637739549),(1237,103366442524819),(1238,794657),(1239,1148553160010948758),(1240,572025878461669447),(1241,77075810226508334890238102),(1242,139102315061396),(1243,136903559987286),(1244,127557107761288),(1245,13758603411),(1246,572010484829126687),(1247,8781695141206178586793),(1248,4361203391989789400602839052197981),(1249,1148522920622260386),(1251,69825498669118),(1252,572010482547023901),(1255,13540387581146570522690),(1256,572025878662783007),(1257,7932928714643804045462),(1258,572025878662783005),(1259,32989040254996),(1260,68727664902197),(1261,563017030140657693),(1262,454896551270359060),(1264,9076816019291618558130),(1265,13758603412),(1266,274854729019115366590001463342),(1267,127556502822921),(1268,14430011540),(1269,463904850170945558),(1270,1121498015665127448),(1271,8560320682276428357652),(1272,68916667739741308687400985),(1273,68725651243059),(1274,127557107744904),(1275,15570935944),(1276,34088551882790),(1277,743151116342337574),(1278,572025877991931983),(1279,69822209851423),(1281,68722698199065),(1282,2150190453584585897409895756611588),(1283,1139514621721690274),(1284,1108013067185733795),(1285,68727664812061),(1286,32989040255012),(1287,140204376555640),(1288,554002134774620196),(1289,3837377655635714449413),(1290,127558852304982),(1291,9224412492627606724791),(1292,68727664844845),(1293,3837377660034230853670),(1294,69823015157791),(1295,69822679785510),(1296,544994935452770340),(1297,833265998501306502),(1298,1148555905367113890),(1299,1108003719927357575),(1300,4685909891719534927897),(1301,436896994691325960),(1303,1787965337157812228),(1304,103912238432348),(1305,436871705521209361),(1306,12396648918379894784076),(1307,34087612129297),(1308,563017029805252677),(1309,846777897297813668),(1310,9408843898519966613556),(1311,495452590638030889),(1312,1121496924677243028),(1313,468430989786751023),(1314,1139528365549494324),(1315,16711139452),(1316,828761849185280148),(1317,71333560125763489279221905),(1318,32947139744644019507281964),(1319,1121499673590669476),(1320,69825297104947),(1321,436900847075696665),(1322,391858252256043033),(1323,262469283111634195767028449286),(1324,2576128491365168170659189658861612),(1325,247720521641435143),(1326,81915763957782),(1327,17114521807),(1328,3837386693621563334694),(1329,30240126844950),(1330,69827176546359),(1331,16980582526),(1332,238708374114467845),(1333,391851654179504150),(1334,1044961022799741061),(1335,47833453846550),(1336,1121531562716225717),(1337,69826370789398),(1338,563000534983155732),(1339,4058752127208035762198),(1340,1121523316177813670),(1341,269902968640626434001976442908),(1343,1126035161940942995),(1344,136901278285876),(1345,127008694296791),(1346,15503482966),(1347,1108003719121903763),(1348,118210789040275),(1349,9150553435095270719608),(1350,14094540948),(1351,609126650177158998776142250116),(1352,314470321470415540720478142508),(1353,3837314625581896466439),(1355,572025877991710751),(1356,136904701681848),(1357,4685941425713019543593),(1358,15503966423),(1359,1044961022799061125),(1360,1022420481855627428),(1361,75869282704328803736100958),(1362,127558852305022),(1363,1013430327111630998),(1364,1148541614467629206),(1365,8117396154281387950228),(1366,76775866172376166591283348),(1367,9076626847213997645974),(1368,626473526762809314453939830934),(1369,68723168157732),(1370,8523251547150365401238),(1371,9150242661430939549736),(1373,127008693616775),(1374,127558718603469),(1375,69827377872958),(1376,69827377684511),(1377,1135007172124975158),(1378,1135033560404377661),(1379,572025877991768095),(1380,136904768676024),(1381,29140279623709),(1382,123708347064456),(1383,69822545387549),(1384,17282012711237326575327518455906025508),(1385,139650191056927),(1386,454893802491289620),(1388,98966516506685),(1389,4685936895723166752793),(1390,68723167977501),(1391,1652879341253935148),(1392,4464575992129231691817),(1393,122105418761066291059302436),(1394,846777897163571333),(1397,14647012062339038109700),(1398,184665178854596613),(1399,178128199131140),(1400,436899747496984607),(1401,127008023117960),(1403,178128199131145),(1404,212945636025492529259076435972),(1405,98530332310453589293457414),(1406,34088551653395),(1407,1148540514956050595),(1408,9371914363979785339006),(1409,139103322169540),(1410,1044954973471834245),(1411,19949194611137382822494212),(1412,136354073288824),(1413,3837377657284981891077),(1414,120960373399709),(1415,139102315258013),(1416,32039854985043497856811012),(1417,572010485164277791),(1418,8389492795),(1419,1108007568822427798),(1420,99515802632259),(1421,454892702778163205),(1422,16980263117),(1423,3837386660635610390535),(1424,69822679752751),(1425,14765555733),(1426,1144034165945630846),(1428,123315119627687931564097602),(1429,122408425186410819356295234),(1431,463901001746030614),(1432,121509860581509),(1433,139102650605716),(1434,119688342092277903713206338),(1435,16912310332),(1436,8389484636),(1438,7932991717753814777879),(1439,563003834994483255),(1440,68725651243067),(1441,69827176046639),(1442,69825296998447),(1443,9150431836806961201300),(1444,572024229395554366),(1445,1876131),(1446,37480722203628425615786028),(1447,16980418708),(1448,121502545199136),(1449,67294743390343628106073905321132367893),(1450,32039854998555396720312336),(1451,69827377766429),(1452,70126220825214540153864254),(1453,4095641094161963606038),(1454,120960708944029),(1455,98531513050719486512644174),(1456,468396903785209861),(1458,123709890871459),(1459,68725987065885),(1460,26391433445407),(1461,571987392802840598),(1462,70126220933327874010955926),(1463,99515802632220),(1464,262462330902642123870004674578),(1465,139654621560957),(1466,3800452665381587591199),(1467,175654130839355399),(1468,70126147096801536703266948),(1469,9298127387684947132540),(1470,572010482681241625),(1471,896315842521899142),(1472,8389361723),(1473,47833453633555),(1474,936857587298787463),(1475,53332622934041),(1476,468430992672219143),(1477,468430992873758767),(1478,486445391383175204),(1479,3837386691975785865248),(1480,224305472905220),(1481,75264155684695099590377606),(1482,55528894341140),(1483,9076811512392852299911),(1484,486445941273698372),(1485,1144052860663341242),(1487,69827377872990),(1488,9076811514592211124359),(1489,68723436421151),(1490,127558449938628),(1491,127008694124740),(1492,4575283464424686755886),(1493,8523702366),(1494,262474118076966323544475885574),(1495,67625804152854),(1496,8523595835),(1497,74357498236005667501957255),(1498,14429167637),(1499,468430992873545735),(1500,118779396986059571631013892),(1501,127556637565063),(1502,6789217068525882196125),(1504,56628540227631),(1505,144296838723706290810476723457673614475268),(1507,391843405828882440),(1509,32988368994321),(1511,140202431144134),(1512,468400752277233669),(1513,108313439436965),(1514,68915560935102388437680260),(1516,1044961022799421613),(1517,14429757573),(1518,53332153073695),(1521,135254360244374),(1523,14765711556),(1524,15369732306),(1525,2804215865172004241414),(1527,563003285842878496),(1528,15369142419),(1529,9224480049372071608498),(1530,14765670533),(1531,436899746758762521),(1533,436878302859436054),(1534,53327991848980),(1535,127558449922184),(1536,6510272579),(1537,14765236357),(1538,15369732311),(1539,69823015346224),(1540,69827377520690),(1541,135255434215631),(1542,544991084745760809),(1543,69825498636355),(1544,1071984270166909094),(1545,562980193548099613),(1546,68723033915428),(1547,69822679760918),(1548,69827377725469),(1549,53332488675359),(1550,463926291520200745),(1551,1040449725517054102),(1552,15369650324),(1553,15101173908),(1554,7932955736241568268438),(1555,1044962121572974728),(1556,1139548160517439645),(1557,436900847075713049),(1558,1108007568553951367),(1559,562979093835128857),(1560,69822679785494),(1561,1648386740299874343),(1562,53330005327903),(1563,136904097587335),(1564,9187519004480523124904),(1566,1139537160501665897),(1567,140203236311206),(1568,129757943210210),(1569,572013781216305193),(1570,572025878663061559),(1571,29140413816852),(1572,30240126771220),(1573,127557241962632),(1574,16980304077),(1575,14698111124),(1576,15504023716),(1577,15503843494),(1578,15369732244),(1581,34088887230489),(1582,14765162643),(1583,9187519006129790566568),(1584,53332152967199),(1585,15503909014),(1586,10773132750418941878293),(1588,140203236565190),(1590,68723637919776),(1591,114362498031749),(1592,423386197419933718),(1593,8117513257767505510534),(1594,8523251547150365376678),(1595,8818588628804915822788),(1596,9408911461862038323398),(1597,47832447107091),(1598,1148545463832068262),(1599,2576128490155799620174094440783916),(1600,71335183677961894102401192),(1601,727940178971584252433408524294),(1602,119860593524760),(1603,99516138307731),(1604,423386197889835030),(1606,14905541226988136898592),(1608,423386197419933721),(1610,69824827088918),(1611,1143967638042107934),(1613,121504558719036),(1614,32988368936977),(1615,122060220211335),(1616,69826371084375),(1617,3763487110841554223108),(1618,2576128491667288936085707345477676),(1620,17044108132360),(1621,47830836387848),(1622,53332622811168),(1623,252559716987521837668862312452),(1624,8486529194685113376822),(1626,53330475188255),(1627,69825498415135),(1628,1144037465621504206),(1629,628947897160025248592247275670),(1631,262463237744553761983627837444),(1633,1121527164602867895),(1634,1071984268623061157),(1635,262460819745340580137078677510),(1636,1008926177124515936),(1637,262470492037476332790507159556),(1638,14905446623357140467741),(1639,4058752127205888016406),(1640,122060220588179),(1641,454892702778335252),(1642,995408230879887496),(1643,115462479855749),(1644,20771398479259925572409333558976823340),(1645,262472305979671133941301526556),(1647,8560329705974398263431),(1648,119687567288493311217205314),(1649,110621398517228526578942012),(1650,77078245444448234050519202),(1651,936857587298771077),(1652,120960239321221),(1653,1022421581635739802),(1654,391847256133115929),(1655,572004986935042073),(1656,69822209843225),(1658,9408695262138332397718),(1659,32040297760945562395926534),(1660,139103590449316),(1661,1783483730783207455),(1662,21104030036374498170841165133007650847),(1663,4685972946511357853718),(1664,441397847687389234),(1665,574473998380395573308752715798),(1667,69827377856604),(1669,3210048751038498021398),(1670,1148526767771533336),(1671,5050909320894186727920939218616524),(1672,9408974493560760926310),(1674,51682885427219),(1675,1107989974287311011),(1676,819750800968704151),(1678,572008833883758630),(1679,139100301295668),(1681,139103724535895),(1682,981897982156111924),(1684,981897982156128310),(1685,1135026966690889852),(1687,7342691439533838475398),(1688,1040445876421034153),(1689,572010484829044758),(1690,1044961022799356068),(1691,125909249401001),(1692,981897982156013608),(1694,68726725247029),(1695,67623992074276),(1696,1819512527668027438),(1697,756690507694317608),(1700,101167217795220),(1701,1819512527667970077),(1703,68723637968928),(1706,6862949995027451101320),(1707,1031427681043259561),(1708,1076417492459233350),(1709,981897982155915292),(1710,55528894382125),(1711,10847144917140509089798),(1712,486445391383273513),(1713,69827176136751),(1715,391843406298685460),(1717,9335092931772841107481),(1719,609136625549358421578226147490),(1720,31435797993673398306627605),(1721,8560325195776425787526),(1722,70126220505421030774726681),(1723,1112516666678870180),(1725,3837386691973973352455),(1726,101166882300067),(1727,262474421489161483201370275844),(1728,17614360195764928077432756408097587204),(1729,88255274419400942389723140),(1730,34088014839825),(1733,1116958684795887703),(1738,1026913082138239000),(1742,1139532215585505332),(1743,184663529318678545),(1744,100061396803607),(1745,69823015346208),(1746,262463237855265752722788368388),(1747,756674564574601256),(1748,123707138752564),(1749,123709689569413),(1750,15944596504596),(1751,238718270792957957),(1752,10469777441),(1755,139100301541428),(1759,32989308690452),(1761,1035953266741813272),(1762,124809201172684),(1763,16979828883),(1764,37480722140568683440119854),(1765,29139474219027),(1766,98531217871284160153518086),(1767,391830761445163027),(1768,16979878008),(1771,262473816140686350512724017158),(1775,14905541226988136923168),(1778,14905446626656480796713),(1779,810695765172363287),(1780,756652568838610967),(1781,51683154124822),(1782,139103053660188),(1784,6641535013599545688116),(1785,9150292207624044707960),(1786,572004985123282969),(1787,29140078297108),(1788,391843407708020761),(1789,70126220757662195010773079),(1790,53330475188249),(1791,69825095983126),(1792,17614238568165740544017971682778382365),(1793,454896551404675113),(1794,123615875086324775648419849),(1795,14765744324),(1796,16980336836),(1798,3579060193707361017881),(1799,792726454291169416),(1800,139102315061269),(1801,3579060193705750372372),(1802,9371986440818833801342),(1803,5838921751),(1806,1139533865859792992),(1808,810733704968315012),(1809,65894242622850078675615876),(1810,391843406298685448),(1811,2251609936497372893390938084573223),(1813,69822142816288),(1815,123153825923159),(1817,103906600550417),(1818,36574064813484140019458089),(1820,123155772080161),(1821,1008926177124458592),(1823,238713322386694149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2727481 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c203886302b9 0x1b1419b88c1148a 0xcdc4608a45189a 0x1224674408f8d8a) (w 0x5c42c285890a2a 0x142c08588011052 0x143445786a11512 0x1b7c2bf808f148a)) (q (w 0xcdc4608db71a3e 0x210a0aec8430d8a 0x13fc0ae417582e2 0x20020aecd1f1b6e) (w 0x1bdc462818196fa 0x13a20d3c8431a3e 0x29140d388af0d42 0x23c36283371182))) (q (q (w 0x1ef46748828834f 0x5c42c285151512 0x210c2a28495011e 0x23040ae8a45034e) (w 0x200468f86c5066e 0x23c0c088ae811f 0x69c2bb88c51086 0x1b1419b88c1148a)) (q (w 0x2914259815d1a3e 0x23e36283371182 0x2320aec79b0dcd 0x23c461408d84ea) (w 0x7962008c1e834f 0x1a8416a81090631 0x1f41fa87368483 0x22bc0c0884284eb)))) (q (q (q (w 0x210a0c0c4b30f7a 0x1514462894d073e 0x230c27784eb0d32 0x1ef445783f9011e) (w 0x1c4444a42a78966 0xe7c0c088b7159a 0x1a6434e88c51176 0x12cc3de88af07f2)) (q (w 0xa9c421805b1002 0x1ef428688ae8303 0x60461685451086 0x11cc26344018966) (w 0x231451e83d90822 0x16c0c08c2d0802 0x60625983f9054e 0x37c2153c3971299))) (q (q (w 0xa9c421440181be 0xa02153c3370a8a 0x12cc546844190c6 0xf7c05e882889eb) (w 0x132427a85070d1a 0x152c34984b30996 0xa9c0c98c3709ae 0x11cc3038418817b)) (q (w 0x38845fa80450072 0x30dc0c980bd0802 0x2c5a05ec4b3054e 0xe42a18e210a0a) (w 0x11cc04d841908ba 0x30141ee81810802 0xcdc36286930686 0xf3a04dc5fb0e0a))))) (q (q (q (q (w 0x135c61b81930166 0x26e04d80bc854f 0x6042008e2118c5 0x2f604d84b317ea) (w 0x17bc05e84c50591 0x1c2c45740bd8136 0x191c2eb81d5061e 0x210c692833d08fa)) (q (w 0x2a342648a9d0a0a 0x26c2f786a9017a 0x26e40084b30d26 0x145429f8a531045) (w 0xb266158842817b 0x11ce28a85451002 0x22dc2b785351a49 0x12cc264850508e6))) (q (q (w 0x22bc5be884288e7 0x6041ef882919a2 0x11ce45b84731002 0xc0c18382c51c4d) (w 0x259c2a48c7f157e 0x13d62ab8c2a88fb 0x11cc26785151086 0x3362239c801116e)) (q (w 0xd642ae863f04d2 0x253455f8b990da6 0x22bc1ea8843073e 0xd0c35088b90996) (w 0x118404988bb0fa2 0x14e429688231a4a 0x37445e88b10a2a 0x230c356809b1182)))) (q (q (q (w 0x132425984730226 0x44e145809b8966 0x14d445b84ff0179 0x26e400809b0226) (w 0x2a443158595167d 0x1a7455f87911176 0x1da463f87c501d6 0x1524595847d09da)) (q (w 0x341c4b382690a8a 0x12cc26888bd1162 0x60420040bd9002 0x1484134c8230227) (w 0x25c2239c09b0517 0x2e1a05ec473017a 0x1a8427685450516 0x26c25980bd115e))) (q (q (w 0xa2e45b8801087e 0x22ec41181e50801 0xa2c0a086a502fa 0x200404d84b30d5a) (w 0x12cc4c881a7116e 0x46c0ba880083cb 0x794073809f116e 0x5d604d80c71002)) (q (w 0xdb2089c1130135 0x111405e41e58036 0x2fdc46185531a0e 0x10d428a8d9d0b0a) (w 0x13b435088af0882 0x46c07384eb0966 0x208c0be809b018e 0x2f640081750226)))))) (q (q (q (q (q (w 0xa2e2638d2f0a25 0x13b433c8441017a 0x5d4259886309d6 0x208c0be811b01ce) (w 0x44c0f280c71002 0x113c0d340bd8136 0x44c41180bd0a8a 0x15bc69240bd9002)) (q (w 0x11467341138ad6 0xa0427884931c42 0x22dc04d88631a4a 0x11609b8175017a) (w 0x58c1b28a1d1085 0x14b40ba81130b22 0x230c05e88b7008a 0x2f445b84a3011e))) (q (q (w 0x37f2022c09b04d2 0x9841df409b8722 0x6241c8897f0136 0x208c29081a6817b) (w 0x60420084c88227 0x100426741758966 0x44c0c0c18107b2 0x15c445b8a3d0a2a)) (q (w 0x263a089c045118a 0x9a62598bf5054e 0x208a1b6c0451b51 0xdb445b85210302) (w 0x5d20c0c1a70a2a 0x356437941758a2a 0x1af456c83bb070a 0xa0446188bb1172)))) (q (q (q (w 0xf9c0478a9d180a 0x5d4411817b0cba 0x9a446080dd0302 0x200443185150226) (w 0x44e02288c50d32 0x318a0bac0451501 0x32fa0c0c3df1066 0x69e2ca8b8b0ff6)) (q (w 0x75a1b6c0d11771 0x9b414941d788c6 0xa4e116826d8676 0x29a4068802b133d) (w 0x2024067882a8677 0x1c4c3df86288803 0x3a40778a2e887f 0x14ac20f852681d3))) (q (q (w 0x107e03388f881df 0x110634f83fb1765 0x1c6a239c4bd13c1 0x11f616682f5061e) (w 0x7e418d829b0639 0x2af4011431b8d3e 0x302c01144ff88fe 0x11662d885af08b2)) (q (w 0x1b0447984ff0ba9 0x165c16684b70d1a 0xbbc22c44ff8d3e 0x13fc23e80b3156a) (w 0xd2419f86c1068a 0x165c34f84b70d1a 0x2f6412d4345859a 0xd14010859703f2))))) (q (q (q (q (w 0x96c1778d348693 0xb34059831b0632 0x165c1a483450042 0x9dc17c431b8d3e) (w 0xc6c32481c70b5e 0x1a7c01083450692 0xf3a18dc2cd0b2e 0x174c0ce81fb07c2)) (q (w 0xc6c2cb869f0baa 0x16b432a840e868b 0x11041f083dd079e 0xc6c2cb8b4b068a) (w 0xa7c043431b8bda 0xd260b7881a868b 0xb3452489b31559 0xf8e1f185ac88b3))) (q (q (w 0x132c263853103c9 0x13dc4f2447d896a 0x1b9c372828308e2 0x11343628b370772) (w 0xd7c4b886ad13b2 0x207434384ca89ff 0x129c32c80850072 0x142e2f8840f082a)) (q (w 0x29208bc0db022d 0xf7427d40a58556 0xf342f8841489f7 0x111439c450d879e) (w 0xf041dd86d704fe 0x29aa293c2a11702 0x1e5a295c051009e 0x10c42bc4553819e)))) (q (q (q (w 0x7dc5174431885a 0x11344e7459f95da 0x1ab44b886d119c6 0x11c435686d309ee) (w 0xba2d4cabf129a 0x37f2017c6810d7e 0x1bf443b86298702 0x1ff231ac6b7111e)) (q (w 0x19c447838112ba 0x1ff41c2863510e6 0x138461989808c6b 0xa402c80fc8c93) (w 0x3e410e8d67060e 0x195608a83ba81fb 0xc12336c699135d 0x1bca352c3031abe))) (q (q (w 0x1aae355866b0e02 0xd8c1dc82630da1 0x25341468b9e8773 0xa5e14b81fc851b) (w 0x66235fc5371c39 0x1a4439941998336 0x12e625c8ba08d97 0x56221fc611087d)) (q (w 0x178c53041598c26 0x11666a484588dc3 0x2542373c0cb1b95 0x90c48b4701871a) (w 0x2ce443742438552 0x1c1e2f087fa8553 0x69a293cb390a4d 0x54c42841a78bc2))))))) (q (q (q (q (q (q (w 0x24c42f0892682a7 0x196e308865a8e23 0x25fa21dc3db0875 0xd8c64e472f86c6) (w 0x1cde31a89c28e67 0x57224bc497090d 0x2ca43e9842b0ab2 0x1abc27b86d28e77)) (q (w 0x1d9612f85a28e8f 0x17da3b4c0d918b9 0x11ac4d8476d864a 0x119c2328b9e8ee3) (w 0x46c68a8b068f0b 0x5c408f852b0052 0x22aa295c5210aa2 0x30c42c479180ce))) (q (q (w 0x1e6e11184168f2f 0x300a3d5c39113d5 0x340457e47b78a72 0x1c4c38482c5015a) (w 0xcc13382bb0e7e 0x2b62ca87ad1732 0x1c2625a852d17d1 0xf9c27580e7060d)) (q (w 0x6fc20847e19536 0x1fee16689d2837f 0x333438a80cd04b1 0xab212cc17b15da) (w 0x3343af812100e2 0x2c846a587130e2a 0xd8407a80eb0292 0x62404d80bd06a2)))) (q (q (q (w 0x1c05e80f504b2 0x17845cc409b85fa 0x16142a285c8817b 0x5260c486a10226) (w 0x96608d8e050241 0xa9615283630781 0x22e432484a915bd 0xf9c08d80c70686)) (q (w 0x25bc27488bb01ce 0x16142a28465153a 0x37422b82a11702 0x114462840b0d32) (w 0x62445e81130966 0x115e41e884281bb 0x85a40fc0dd116a 0xa3241ec6250986))) (q (q (w 0x1514164486f8a9e 0x11d62fa84748593 0xc0a205c40b1189 0xadc158487194de) (w 0x131c178812a8563 0x1a1c54f8b788257 0x22bc6228a80856f 0x5d445a8705116e)) (q (w 0x2532178c9a7066e 0x145c0a0878f0c32 0x256445888bd1106 0x6243568a190a9e) (w 0x22d419b8705116e 0xcde351840b02ea 0x6241ee8b510255 0x1bec46288b50a9e))))) (q (q (q (q (w 0xbc419b88b90bf6 0x200438288b702ea 0x60c290858a8257 0xbc6023821682eb) (w 0xcde4118ad918b5 0x23141de80451169 0x102e5608842877b 0x22da1dec3bd1001)) (q (w 0x53c28a8c1b0a72 0x2b64112414f916a 0x8c4138826f029e 0x17e410188b1117a) (w 0x2e8c654806b04ba 0x5bc04788c30052 0x1b451745fb916a 0xacc1df87e519f6))) (q (q (w 0x32a401485fb053a 0x2cc05d884302de 0x22c445e80e70212 0x29c12e880103e6) (w 0x25c025871c8567 0x31c0a7812302b6 0xa408d827104de 0x1ac14e8231066e)) (q (w 0x22d46f3811f077e 0x230c2fc82031162 0x12e0b78385011e 0x210c02583f70ba1) (w 0x29c16a82b319ea 0x17e440081f3077a 0x7cc1fd8c3e8097 0x2046aa4097877a)))) (q (q (q (w 0x12c04b8829037a 0x12e0f98863049a 0x13941f384df1169 0xbc67289bf0a8a) (w 0x17e41698cf501ce 0x218c02589c303e6 0xbe1de8645077a 0x46c025c029160d)) (q (w 0xb3c0c48b6703ee 0x379c37e8545116e 0x22c463c86810de6 0x22d440085f10c8a) (w 0x4ac4608a451186 0xbc44a869f077a 0x48e37e88b6812f 0x26220a7c1f70312))) (q (q (w 0x56e45a88b1160e 0x129c33486211629 0x280c3f2829d0ad2 0x22f438a815b014a) (w 0x230c2f886451162 0xef409588c1148a 0x14a052c02f112a 0x6b4414821105aa)) (q (w 0x53c052802700e6 0x25c1f383fb1706 0xef434f8801065a 0x230445a88950bce) (w 0x1bca013c02f0256 0x14e34184ab075a 0x285a04bc52117ed 0x165c27d825b144a)))))) (q (q (q (q (q (w 0xf9c02985ed0c9e 0x1a7c431864518d2 0x9c45c88b5077a 0x28f424e8598804f) (w 0xef438785f107ee 0x22da029c027005e 0xe8c33688010292 0x9e1de802700a6)) (q (w 0x200408982c90e1d 0x3ec09440538246 0x2d54234816102be 0x32b43ad85170e7a) (w 0x2e8c2c28bdd16ce 0x15441df82ab053e 0x230c37e88b702ee 0x22f402988b5148a))) (q (q (w 0x230444a825d1162 0xe1439b88430256 0x23041de802f004e 0x102c46140278256) (w 0x22d409588c1148a 0x2d9c025402f808a 0x3cc49683eb059e 0x1160c489530aa2)) (q (w 0x22c402280dd1169 0x11645d808f1186 0xd94025c5270b15 0x11442140538a42) (w 0x1bf445b8801004e 0x35fa013c02f118a 0x111436740458052 0x112052c51d0b06)))) (q (q (q (w 0x5c44a980f3059e 0x3cc26f40dd8aa2 0x4a61c687128247 0x52645b84571001) (w 0x3e40a4852b1085 0x9c45788b11002 0x23042688a451186 0x14a013c8b70256)) (q (w 0x207c46140538306 0x9c45a8113011e 0x117a013c801116e 0x17943f0408f84f2) (w 0x9a089c39103ba 0x9e01788c50dfa 0x1444078816f0e5d 0x1b0469b8d6e805f))) (q (q (w 0x33fc648412b8b2e 0x10f4140414981f2 0x162413087ee829f 0x2d144e386b5195a) (w 0x5dc1df8a1d0ace 0x11ac2e1415b872e 0x5862248a3882bf 0x1dba0dec51509e9)) (q (w 0x3ac5e1424d81b6 0x12e45cb801e84df 0xace712809c84f3 0x2c42164cb61160d) (w 0x60420a42d3806a 0x25b4013433787ee 0xeb606f89768747 0x18fc0f08a43051d))))) (q (q (q (q (w 0x1832143c39d050e 0x4b635e8575025a 0x25ac18282851b01 0xfd4207439d857e) (w 0xda429089f2877b 0x37465143f5985e 0x1624656846300a2 0x47c2a88bef12a6)) (q (w 0x18e2205c1710052 0x15bc32e444988ba 0xfc42b7848688af 0x115e1f8845688bb) (w 0x2afa22fc2490c71 0x35414044b98c76 0x13ee35081091512 0x1322288c26705cd))) (q (q (w 0x149e25987bd16de 0x14a2295c0390865 0x19c4824529995a 0x174603389008b07) (w 0x1eb22f6c0671205 0xb622fcca2115ee 0xaf417042d98a3a 0x68c09584b50d1a)) (q (w 0x194c32385af07c6 0x2364466835f103a 0xc9401386ff0e0a 0x219c2f585970d22) (w 0x65446d412b9532 0x233440e863b0df6 0x236446585eb0b2e 0x1bfc0958c5f0e0a)))) (q (q (q (w 0x38ac6a08c8c8257 0x20743298c40857b 0x27622fdc5eb0b2e 0x49c640464f8cde) (w 0x49e18d80270b2e 0x1ab409386331881 0x7142cb885d123a 0x4ac38285eb0dfe)) (q (w 0x49e09586030bf6 0xb8a095c3630eb9 0x145419a45eb8c9e 0xf02301c8750bf7) (w 0xd7c0c48603041a 0x14542448684841b 0x9a329c5850b12 0x1a1c4c5465d813a))) (q (q (w 0x330c32c84748cdb 0x1a0e46688770302 0x71448e8ac11099 0x1a0c48086ff0df6) (w 0x27440146838e0a 0x1af65b388248d6b 0x1b0624a849d1a51 0x88c44b86b5064d)) (q (w 0x2bcc1ec8d2918a6 0x1a0c09386c108ea 0x232c34885ef0d52 0x282c17f802688eb) (w 0x11d4282884513a2 0x236c3568683153a 0x34a217fc8cb0df6 0x106420b83f307b2)))))))) (q (q (q (q (q (q (q (w 0x88c02e829688eb 0x34a43238c53090e 0x1a4420786a907b2 0xa5e2f786c108ea) (w 0x121e02f8b7f064d 0x278c28a8db10b09 0x1af235ac54f099e 0x1ad401c83cf01b2)) (q (w 0x17c1f984091a52 0x219c2f78475052e 0xbfc37d88db0a9e 0x175a14bc6c10d06) (w 0x1f40fa84170cb2 0x38435ac3fb064e 0xeb43b484c90872 0x17bc35488670a62))) (q (q (w 0x276a367c4b50d22 0x1b3e36788251586 0x1bec46d86ad052e 0x1b3a14bc6830d8a) (w 0x236c35686830d8a 0x117c33446cf8df6 0x88c51181fd08bf 0x191c629847500ba)) (q (w 0x10c436785790d82 0x49c34886a90df6 0x1b14341857f0bde 0xa5e14b82ff09a2) (w 0xa5c17fc6ff11b1 0x10c65158858852f 0xff632383fd0bad 0x300c3438c0b1661)))) (q (q (q (w 0x7ec4af4475875a 0x17bc3488a7083f7 0x6042854579852e 0x13441fb83b5150a) (w 0x17bc35483230d06 0x212a1dac2970d22 0x1bfc341890d13a2 0xed61da8579004e)) (q (w 0xed42f781fb052d 0x17bc4af41fb8d06 0x1b0634183b5052e 0x22c1a5827b04b5) (w 0x22e06c80b506fe 0x8c0458c4f0189 0x125425386670cbe 0x624329408b896e))) (q (q (w 0x1dec34183b50a9e 0x2a8c045841700d6 0xf7c1ec81d1079a 0xc2c18783090a16) (w 0x1b040ce81f9027e 0x1bfc093818903f6 0x17bc35483230af2 0x1a0c2a782970d22)) (q (w 0x27443fc408b876a 0x9c0458817018b 0x22e37f86830af2 0x22b40c4820d0241) (w 0xc840138a4710ca 0xa5c2f786910d52 0x1bec09389290d06 0x17ec264413f8116))))) (q (q (q (q (w 0x219445681271252 0x1aa4190802706be 0x291c14b85ef0d22 0x1f220fdc6fb0116) (w 0x7ec34384b70882 0xa5c2f7813f018e 0x1d3209fc6fb0116 0x11d441d41fb8356)) (q (w 0x4fc43288ad03f6 0x29c401381271252 0x291c34885ef052e 0x22c40c86fb0116) (w 0x196420b408b8df6 0x29e45c9805d024f 0x4fe2cb808b05fa 0x7d466f8ceb1aa9))) (q (q (w 0x2a1c171850d069a 0x1414287898f018e 0xf7c23c8b250752 0xbf46138245082e) (w 0xafc34885f51126 0xfc3b680270116 0x2c920fdc3f7153a 0x120c2648a8d0a0a)) (q (w 0x88c3e485d7150e 0xfdc0fd807d0102 0x17d43548a9d0966 0x115469841fb8d22) (w 0xe3c42d420d87b2 0x7ec487881919da 0x7ee045876d004e 0x9ee17e8341064d)))) (q (q (q (w 0x18e214bc2fd064d 0x172c334427784ee 0x105c1f98b2508e6 0x129c4bd87f48613) (w 0xc2e2c6891d0312 0x2c942988a031075 0x105c18483f3053a 0x1b6c4a282770616)) (q (w 0x206417c8a8d069a 0x12dc14b82d101b6 0x31440fd88ad04f6 0x1a442fa86a9007e) (w 0x62415942778116 0x1ac40c8705123a 0x22c0fd88ad04ee 0x385213bc03f18a2))) (q (q (w 0xdfc0fe85310a7e 0xbf436d827706fa 0x1aa40fd827b0036 0x9de04586910bea) (w 0x9ee16880db05f1 0x1a442fa82970d51 0xfc13b827b03f6 0x1ec3e442778116)) (q (w 0x38c193407b80fe 0x5d448e407f899e 0x25142c681758912 0x115441d8b251c12) (w 0xfcc286807f1662 0x224c20c841507f6 0x2c940ba88ee852f 0x299c2c68945092a)))))) (q (q (q (q (q (w 0xfec20b83d90567 0x7ec14b83df0a1a 0x22c17e86910d52 0xc262fa889304ee) (w 0x20ec26480e1064d 0x12545928175096a 0x105c1ec86ff128a 0xa5c1ef850d07f6)) (q (w 0xbf434886a903f6 0x17d444982770116 0xf420bac7050612 0x131c03f8687090a) (w 0x17d4354808b05fa 0x115415942978d22 0x5d4449840d052e 0xbe214bc1fb04ee))) (q (q (w 0xc9c0c282b39c66 0x121c265868b1032 0x224c04582fd081e 0x1a442fa86a9007e) (w 0x1ec3fa81fb115a 0xc2614b827702ea 0x22b401f84c50565 0x1aa40fd82fd064e)) (q (w 0x1a442fa84850d12 0x206403d87f5030a 0x9dc18483df0f92 0x1a120fdc08b02ea) (w 0x243c07c81fb07fe 0x16c40c8c63030a 0xa5c18483df0f92 0x5d4035807b0fea)))) (q (q (q (w 0x37aa03dc08b04ee 0x1bec03d41758a8e 0x9de1af89d683f7 0x175c14bc453082d) (w 0x311403d42b3882a 0x32dc3fc43098df6 0xd7c37d807b0617 0x205a187c325004e)) (q (w 0xc3e187834b8dfe 0xc3c1bec7051015 0x1aec274430f930a 0xfdc2eb863b0722) (w 0x2db21bfc08b0d22 0x30c450f80e703aa 0xed615f88d48753 0x12d40b243ff86be))) (q (q (w 0x22c184837c82cb 0xe440fd43099012 0x28444ec440d8116 0xe3c0bb8c6c8883) (w 0x175c073861c88eb 0x19b461c448789de 0x3462285c08b05fa 0xcf45138a2308be)) (q (w 0x321432383fd0932 0x1f6c0708a8d02ca 0x1ab450588f10fee 0x1bec35484b300f6) (w 0xc3c17e86910ffe 0xc241be86c50116 0xff62cd840d0bde 0xeec0bb83ff1081))))) (q (q (q (q (w 0xff4013835f06fa 0x5de045830f081a 0xc3c17e8c5f1019 0xd2c0bb83090116) (w 0x17d409f887c82ef 0xc266d58598827f 0x126c24984a1078d 0x714218890c861f)) (q (w 0xfec2428414878f 0x127432c8d0e87fb 0x6471143ff8bea 0xd344b883c6881b) (w 0x1ac03d803b05f2 0x31143e743c782ee 0x1ec04583c70f82 0x71460c882c878f))) (q (q (w 0x103429f83c70863 0x1bec03d83ff0832 0xff45c983f30dfe 0x12cc25b84c1097e) (w 0xbf43458687096a 0x1a442fa876d0116 0x28a455243c78a2a 0x2dfc1ffc8070f9e)) (q (w 0x117e1f384cb05ba 0xffe1f383ff079d 0x27c40738d3303f5 0x7ea242c1770eda) (w 0x20b41b2849392e2 0x321c2428499838a 0x8c29785310a12 0x117c1ec83dd07fe)))) (q (q (q (w 0xf9c1f983f707f6 0x14542fa81770116 0x126222fc3c712f2 0x121628a852f0a62) (w 0x8c24cc6ff0391 0x126e16e83d9090a 0x191c13d8cc517a5 0x7ec4b8834d092a)) (q (w 0xb740e2876d0bea 0x8c28a849b0a82 0x126e16e83d9090a 0x8c1c78483090d) (w 0x227454e85051082 0x1db40bb808b013a 0xf741ec86910bea 0x350c455448785ba))) (q (q (w 0x22c17e81108943 0x9245e9411189a2 0x175c0a281fd04f6 0x1ec37a864d0272) (w 0x1c6c62780231aea 0xf6424d84870222 0xbf400d82dd01b6 0x17d43b681770116)) (q (w 0x7ea088c45f078e 0x17d40bb808b1aea 0x175c14b8c26828b 0x2a74513805b0a0a) (w 0x27444e87b50a16 0x25e43b68177027e 0xf1c0a285f50d22 0x9c382811108be))))))) (q (q (q (q (q (q (w 0x51624a801e827f 0x314c00f41fd88aa 0x105c1ec805d0493 0x12142fa81fd081e) (w 0x117c088813f100e 0x1c1401383c712f2 0x1ec1c88a368223 0x5dc04587ed0df6)) (q (w 0xfec44f85f51776 0x12d47038979079a 0x4fe3b688770682 0x19602d80650565) (w 0x1a1c26383d90491 0x17d409f86910bb2 0x105c4dc814483fb 0x4fc2fa81fd00ba))) (q (q (w 0x201c3438978827f 0x22c17e813f1726 0x1fa09fc3410eda 0xfec09f407f87be) (w 0x1aa403f8341100e 0xbf43b686910bea 0x3e4060413f8116 0x174a060c1770116)) (q (w 0x133c34384b508a6 0x30404e41458992 0x384c04540c182ee 0x258c03d41fd82ee) (w 0x2a7437d80e70a8a 0x20840fe889d0a16 0xbbc0708c510182 0x1db40458145018e)))) (q (q (q (w 0x3062fa86910d52 0x22740a2c22103f5 0x51404e41fd8116 0x1db40bb808b03fa) (w 0x17428585d70c76 0x304135841700b6 0x17609f85f50eda 0xd0402e83d31725)) (q (w 0x1a442fa86a900fe 0x17604582fd0eda 0x1741fb83fb07fd 0x1c14088834100fe) (w 0xbf434885f50d52 0x9c3b681770116 0x1fe00f840c80bb 0x243404ecb571055))) (q (q (w 0x4462188d750183 0x22c0b284c90a2a 0x1bec03d86ff02ee 0x3040c48d66827f) (w 0x20b40bd81b68183 0x31c06c80c1038a 0x5dc04583f7027e 0x1ec25e85f50dfe)) (q (w 0x88c09341fd8df6 0xc9c0fe86cb0bb2 0x17416d808b05fa 0x8c2fa86910d52) (w 0x2074218807a824f 0xeb428a86590d1e 0xf7c20c84b5098e 0xfec1ff80810032))))) (q (q (q (q (w 0xc9c09386ff07ee 0x17416d808b05fa 0x5dc2fa86910d52 0x88c3ce850c83fb) (w 0x7f450485d903ea 0x22c17e8127064e 0x1a44354805d05b6 0x49e3488c0b0bea)) (q (w 0x175c20b8223064d 0xb6c17e848308f2 0x17d4354808b00ba 0x7f634883f709d2) (w 0x2cc1e68a2706fd 0x1ec4c78be717ea 0x7f46e28bcf0a0a 0x1a441fb898b09d2))) (q (q (w 0x7f634381a10bea 0x1aa404582fd0d69 0x17416d85f50d22 0x144c05a83cc8443) (w 0x44205ac4c717ea 0x5dc04585150a62 0x259c04541118dfe 0x4fc08880b50a8a)) (q (w 0x17d46e2822103f6 0x7f434381a10d02 0x12543cd40b5824e 0xbf419383f318a6) (w 0x1aa402e82db0116 0x2d605a85f50d22 0x3e4088cc3103f5 0x49c0fe80b5121a)))) (q (q (q (w 0x1bfc02e81770116 0xfdc06081fa816b 0x131c063820d0a7e 0x5dc0458127951a) (w 0x2d41ec86ff038a 0x243431d8144827f 0x4fc34384b3103a 0x1bfc0e285f50116)) (q (w 0x51619386a8827f 0x22c17e8691027e 0x4fe2fa805d05b6 0x6862e682230489) (w 0x2dc06086eb00f5 0x12dc54680c701b2 0x88c04085d907fe 0x207437f81770116))) (q (q (w 0x26140d083d907fa 0x27d434885f5016a 0x1ee05a85f507b2 0x5dc04583d9024d) (w 0x1ec34380b50dfe 0x174088808a80f7 0x5dc03d890101f2 0x6842fb407b8116)) (q (w 0x124a03dc0b500f6 0xd7c1ec84c70a2a 0x4fc05a807b0d0e 0x1a440a2407b80ba) (w 0x17416d808b05fa 0x176382807b0bea 0x1b4203dc1d518f9 0xc94013408b86d2)))))) (q (q (q (q (q (w 0x3061c88c6c816b 0x2fa420c84b7061d 0x116a088c3dd0e12 0x49e24e83db05d6) (w 0x300a094c3870251 0xa2c264413f8a82 0x1b0a0a2c6b90a5e 0x1a4c22b4177867e)) (q (w 0x7ee1fa87fe8343 0x102a0fec4cd004d 0x2104106c2cf01e6 0x9162a888408443) (w 0x14fc29889551a71 0x2b9401342498966 0xa5e066875a84d7 0x336a159c5f11821))) (q (q (w 0x155c0ad42eb8abe 0xbc6178861882b7 0x832187c0df11bd 0x1d444c0420d8aa2) (w 0xc961f38407080a 0x2a3466b8a870f69 0x16c66a433f8966 0x2f8c1ec833f098e)) (q (w 0x12cc4aa86991a72 0x35c013433f979e 0xbe1c7802e81af 0x2102070c0e1004d) (w 0xe5c396437f93a2 0x22ac37d88ad1082 0xfce2908a74878f 0x25c2168c2d1004d)))) (q (q (q (w 0x62409043fd86be 0x101628b858487ff 0xfca203c6230dad 0x19c49c43f386ba) (w 0x5ec0678df68817 0x276412f8d3e881b 0x11e1ad80470782 0x10c66ad83651a55)) (q (w 0xbbe11882ef0469 0x9a0ddc1bb004d 0xbdc01342f385e6 0xbd617a802685ef) (w 0x9a190c321004d 0xbec01342f985f2 0x39616d80e485f7 0x9a06dc0db004d))) (q (q (w 0x70401340e381c6 0x114e4b980268383 0x9a18fc31f004d 0x70c01342cd859a) (w 0x71e0e380268387 0xc9a196c2db0659 0xb6c194432785b6 0x72e16d81ca8653)) (q (w 0x74a0e8c2db03a1 0xde401341d385b6 0xdde1bb802686f3 0x9a22bca3b004d) (w 0xdbc013445f949e 0x11e6520802686df 0x9a241ca49004d 0x281c01344859306))))) (q (q (q (q (w 0x124e5578026890f 0x9a24dcaa1004d 0x65c01344bd961e 0x12fe5a38026832f) (w 0x9a260c795004d 0x2ef401344cd92f2 0x142e5b780268a13 0x9a286cb5d004d)) (q (w 0x2c6401345799556 0x166616d8b788b1b 0x9a0a3c147004d 0x2dfc013459b98e6) (w 0x173643480268b97 0x9a2f7c777004d 0xa4401345f59562 0x17de6ab80268523))) (q (q (w 0x9a2fdc99d004d 0xf840134447888e 0x187616d8d6a87c3 0x348a31cc9c1004d) (w 0xb6c710464785b6 0xd061a080268c9b 0x9a329cbd5004d 0x26ac01342dd85ba)) (q (w 0x196e16d865a8cb3 0x11f222cc459004d 0x45c013447d85b6 0x79616d81e4822f) (w 0x9a18dc31b004d 0xb6c15b46678ff6 0x19b65388026856f 0x9a293c527004d)))) (q (q (q (w 0x934013427b84f6 0xb6e16d89a2849b 0x9a340cb0d004d 0x3446d7402785de) (w 0x68c1a682f885df 0xd4c09546838daa 0x1a1625983ac8257 0x373a344cc031be5)) (q (w 0x23d42cf468f8192 0x325442b468f8d1e 0x30c406469181ce 0x36421746b5909e) (w 0x27c27d46b99806 0x12cc5fa46bb8042 0x15141c089a08d83 0x5bc1cb894d143a))) (q (q (w 0x1b2c38187c08d97 0x212437e87c90fb2 0x12cc3de86a10d82 0x2e145f146bb8d76) (w 0x1b2e06188168d83 0x13ac010828b0045 0x2fd432680e509e2 0xa2e04f84b30cf2)) (q (w 0x284046804105e5 0x2eec030832b0cca 0x327c33f84eb159a 0x106251827907f2) (w 0x13ba046c39f157d 0x9e408680d5029e 0x15ac28940d58fa2 0xf34278812f087a))))))))) (q (q (q (q (q (q (q (q (w 0x4be06a8679021a 0xfe42788aa7003d 0x1644020818e829f 0x2fd404f86bb0946) (w 0x53c27384b3098e 0x2fd426380e5025e 0x1aec25980d50d26 0xa2c58b4041813e)) (q (w 0x2cc27880230ad6 0x10404f801b0682 0x144c24b801e8083 0x164420b81430cae) (w 0x139c02d80610946 0x27c25983f9029e 0x35f2097c6790082 0x2124678885f053a))) (q (q (w 0x1f2415f832919a6 0x1f643dd87d5079a 0x1a4c34c84c7025e 0x31c35d8c050966) (w 0x10406c80d71806 0x12cc02080d901aa 0x12cc264809f0d76 0xd5c308839c8083)) (q (w 0x6c40da89d7017a 0x206a04fc2bf05ca 0x27c067883b0186 0x1fe45b58818813f) (w 0x1b2c4a2409f813e 0x24a204fc09f10b2 0x29d204fc09f0d6a 0x200c46c80cf06d2)))) (q (q (q (w 0x27e003809f104a 0x235c4a180c310ad 0x169a04fc09f102a 0x1ab467e40d58d06) (w 0x1574281412f858a 0xb140f081250e72 0x188c181870b0cea 0x118400380d50c4a)) (q (w 0x132c1ea809f1332 0xa042b784b301ce 0x205449a8515014e 0x24942ca8539106e) (w 0x250435680b30686 0x13c442b839f0a6e 0x68446b8a5f1286 0x14d427d852d0046))) (q (q (w 0x205a06ac0210082 0x1dd46d1412592e2 0x252441d4125824a 0x114c1a6812510b6) (w 0x27c4cc8acd0106 0x12cc07384cb07aa 0xa040d08a5f0ade 0xd0c28a8539014e)) (q (w 0x14b401184f10166 0x14dc29a802109f6 0xcac26041258082 0x132c1ea809f024a) (w 0x68452f84b301ce 0x14e4053802109f6 0x13c405983430a2a 0x14dc29a852d0046))))) (q (q (q (q (w 0x68c3d641258082 0x1ab451883d504f6 0x236c4678cb111b2 0x145404f80d5024a) (w 0x13ec05385390a6e 0x39c0498a5f0342 0x8426583d50686 0x14b401184f10166)) (q (w 0x27e25980410a6a 0x24cc4988ac512e1 0x14e429b8515013e 0x14b4011809314be) (w 0x27e25980410a6a 0x13142088c9f0a55 0x249c046884e81ab 0x11741cf84b8811b))) (q (q (w 0xf7c3eb806110a2 0x234443f80d50996 0x10429b89311266 0x13c452f84a3013e) (w 0x1a841f8856f0126 0x2102049c4b30fa2 0x49655f839f147e 0x2340928a3f1155)) (q (w 0xe8452b85e8811b 0x1ab455f836b0736 0x211446c88970b2a 0x2342dd88cf104a) (w 0x2cbc1958652811b 0x22a20a1c8db115a 0x23446b885715b6 0x49440b408d8286)))) (q (q (q (w 0x23440688031032 0x12402d80d5159a 0x1344086801d0026 0x10429c85370a2a) (w 0x118438284a3013e 0x13c4073894f14be 0x1a8433f83f10ade 0x23604984b30fa2)) (q (w 0x18ec24b80610219 0x15bc278809f011a 0x12cc3e886a107e2 0x1ab421886d280c3) (w 0x34ac1e785b9164a 0x18400f8b650032 0x14b429a8539013e 0x12cc02085150a6e))) (q (q (w 0x253428d895a8083 0x25c2030c971157e 0x1861b280610a46 0x25c410b874714f5) (w 0x31c468184de811b 0x27e0a48cce8127 0x326a06ac2630ec9 0x17f42d6410d869a)) (q (w 0x180a092c3db0c62 0x1134315414386be 0xd7c36989d9029f 0x6860a08738831f) (w 0x6c630281c30b69 0x53a0e1c5fd1609 0x8f4174822b0356 0x9e65be884a829f)))))) (q (q (q (q (q (w 0x380213dc4550a85 0xfcc4a0428b8a32 0xd064eb88d685e7 0x150c6e2862f07c5) (w 0x1fdc23d87dc86d7 0x1fcc2a98816873b 0xf6e4b8891c873f 0x20b43f685531015)) (q (w 0xe661cc858a87c7 0xe74035839f07ea 0x12541b5852f07c6 0x122422a84a3094e) (w 0xf7420a840f00d6 0x20921cec5150bfa 0x1a7c4cf88d907e6 0x3084063819917e6))) (q (q (w 0x68c2a184b50a0e 0x7242018c510876 0x15fc1ce84d100ce 0x145427a881a8333) (w 0x162c4f38120873f 0x37b44f7883887c7 0x31c4a785fd07ba 0x31c1f944318686)) (q (w 0x3134704836a87e7 0x10ee4a785fd07ba 0x205c21ec17d07c5 0x31c21883f30876) (w 0x14542fe83dd0686 0x10f440443f38afe 0x6641f984011056 0x66628a85fd07ba)))) (q (q (q (w 0x1d321f9c5370ba1 0x100c62884018346 0x246c416880b0392 0x7260cc83f3073a) (w 0x10c604187750241 0xec13980c70396 0x19f46bb85ad1842 0x1ac2fe83dd0cf6)) (q (w 0x8c1e7427391ce 0x165c6288c0b0076 0x5ec412443d9696 0x86c18c899f0242) (w 0x68c66281cb0452 0x1ac218421b80d6 0x19842c780a28453 0x16d40478229010a))) (q (q (w 0x2cc05b80c70436 0x31dc5a583cf17e2 0x12041ee85fd0946 0x14d4139843d0806) (w 0xe740e488e70e12 0xe415b8c20810b 0x27ba047c3dd0102 0x2145f88817018e)) (q (w 0x724473808f079e 0x17f41ee8b4b07e6 0x22a042c199073a 0x24742d686ad0c42) (w 0xf742e4896f0cf6 0x72a045c0410966 0x100422d40a3844e 0x22c05bc5050a86))))) (q (q (q (q (w 0xd0c2fe808f0c9a 0x202c416843b1236 0x7260cc80850082 0x22e1a180b30115) (w 0x10c10dc65f0b69 0x9ec282808b0872 0x246c41681c90832 0x2141a180410876)) (q (w 0x17f41ee8b4b0332 0x20dc4ea8942810b 0x1062045c9411232 0xf7401c80430436) (w 0x22a0ccc3430bfa 0x66432682a712de 0x12cc02083431696 0x10421d80b68117))) (q (q (w 0x194409381ca816f 0x116c2fe86fb0d52 0x250405b8836824f 0x106401d8127102a) (w 0x138c2a1827b08b6 0xfdc21d808b0a0a 0xe742fe83dd0082 0x1d3440a403b810a)) (q (w 0x2144a081a3106e 0x331405186688117 0x2c24021847f1ae6 0x2d3c31789230c3a) (w 0x17f41ee808b1c12 0x2144858815073a 0x145453a40438076 0x2504045c369019e)))) (q (q (q (w 0x205441b804319f2 0x1262021c08507ba 0x10c02e84030e0a 0x150a01dc39d0076) (w 0x1a1c03e812511ce 0x11f46108b4f05b6 0xf7401d801303ca 0x29b4072403b8bfa)) (q (w 0x131c2678687096e 0xee2fe83dd0076 0x49403e8c4b003d 0x1a1c25a859907a2) (w 0x2d2c263861b0ed2 0x10e01d85fd07ba 0x16641e8849504e9 0xf745a584b700fe))) (q (q (w 0x12541de40858bfa 0x61c1f140a3803e 0x201c20784a70fc6 0x31c06c83cf0fb2) (w 0x14545a580851842 0x14fc29880a30a72 0xf742fe803b0086 0x21404781c2810b)) (q (w 0xf7401d80430a62 0xf84219403b8bfa 0x594343807f0146 0x2d2c07089e31842) (w 0xf7401d82dd0bfa 0x131c251836a8087 0x10bc21983d1081e 0xb742fe8b4b079e))))))) (q (q (q (q (q (q (w 0x21602183dd0076 0x23e051849d0209 0x28e1f086870999 0x28c1ee808f0109) (w 0x202a042c5fd0076 0x5ac2c5408f8732 0x1fb46cf889e816f 0x122404780b7105a)) (q (w 0x308406387090086 0x10e408284a70a2a 0xb745a585fd0146 0x12d41ee803b098e) (w 0x198c01340b7810a 0x17c03480b70362 0x2d2c0518439020a 0x21425a8c2105ba))) (q (q (w 0x9e1ee85fd0076 0x4840bc816b0fd9 0x10540358489011e 0x31c3848043004e) (w 0x12d426385151842 0x21421c8105094e 0xec16e8b4b0146 0x1fa013c3dd0bfa)) (q (w 0x27a01dc4b7096a 0x10e07c85e503ba 0x19a202fc67b0ed5 0x32412c407f8c96) (w 0x7dc26940858b3e 0x156c06e408f84b2 0x28e17883ba813f 0x369a05bc6fd1159)))) (q (q (q (w 0x22743c880b70d5a 0x153411040b78082 0x2dc44f8791114a 0x47c028871881bb) (w 0x10ac6f484df0052 0xb3c2c28cad0a2e 0x6243c88899114a 0x91406e80b7113e)) (q (w 0x3763ff80b7113e 0xab2082c12b1795 0x7ec44f41258916 0x2e8c4204127816e) (w 0x29c0d388a082f3 0xc3c3da80291842 0x172461688a301ce 0x22644528a9d0d0a))) (q (q (w 0x29e06e889d0966 0x162465681250485 0x1d7c0538545080a 0x9fc02381790e26) (w 0x1ffc0c484370782 0x1a641af81271042 0x227c44c88a5115a 0x29e06e889d016e)) (q (w 0x145c13182cb0341 0x6246b183c10a3a 0x1ab41af897113b2 0x49e2a48404824b) (w 0x2dc44f837f014d 0x22b4124850c814f 0x2264452884102b6 0x227c05380dd113a))))) (q (q (q (q (w 0x11945b340a7816e 0x1b4c357858b00a6 0x208425081798a42 0x22643ff8189014e) (w 0x29e36280b7113e 0x227c44c88a502b5 0x15d40a240b7816e 0x217c19f83f90502)) (q (w 0x12cc05388ab163a 0x22b2053c0dd113a 0x29e42080a7016e 0x2de05386ff1151) (w 0x2dc1e38705113d 0x19b2053c0a71152 0x16466340b78d2a 0x5161a78dbe81bb))) (q (q (w 0x2d7a0ccc25f1419 0x1b943a9866b0f0e 0x9f430f40af815e 0x1dfc2d741a19686) (w 0x27e402a896a834f 0x1d241c6837a80ab 0x2405486a512d6 0x1c645c84009857e)) (q (w 0x70e38a82bc8363 0x4243ec41c99c7e 0xa4c18a41cb9102 0x7ee56087f883cb) (w 0x157c237421b902e 0x2062110c7850c7a 0x370a10dc0670436 0x17340e54227804e)))) (q (q (q (w 0x36540e5c31f0522 0x8a616682270636 0x27a20e5c2cd0395 0xac452542458072) (w 0x151418685c88493 0x20244a682f50d42 0x1fdc166821b01c2 0x1b4c1a6836506be)) (q (w 0x9ce35686df070a 0x202a13ac5b7044d 0x86c16c880901ae 0xd941af83530fee) (w 0x18213ec6df100a 0x160466d81690436 0x9f41dd8217089a 0xee431e827309ee))) (q (q (w 0x2044402894d157e 0x18635686df070a 0x72c25f89fb014d 0x20240708b430512) (w 0xd8c10d87f702b2 0x13fc1a6836506a6 0x253455f85a908e2 0x1b7c3518811100a)) (q (w 0x20220e5c80f0d5a 0x72c27f821b0452 0x1b7c1c2880500c2 0x1bf465a880a80c3) (w 0x126a114c35f0397 0xc7c43081bb069a 0x8a418d8d950396 0x1ff44e18385044e)))))) (q (q (q (q (q (w 0x72e03088190ff2 0x29c09a82490fb5 0x1ff40e3836f0bee 0x1bf440541c78c66) (w 0xeec114c9ad044f 0x71c139c35f0493 0x71e3fc89a90fee 0x9f62c585db0425)) (q (w 0x9f432186cd1c69 0x1bf44058595171e 0x1e943e9875f055a 0x12a41df812b0e26) (w 0x203412e88110452 0x9241a983a5038e 0x1ff44e181cb101e 0xe140308819074e))) (q (q (w 0x1ff418f8508838f 0x72e16687f7074e 0x72c0538135038d 0xe144d4824906be) (w 0x71e03088190ff2 0xbe42f884a71989 0x29c09a87db01c2 0x9243fb81cb069a)) (q (w 0x270c3fc83851352 0x18440c86450ffa 0x206413981c7059a 0x16e2030c38500c2) (w 0x1cc090413587ee 0x72658f81c8838f 0x72e083800300ed 0x28c0958b430e69)))) (q (q (q (w 0x2154093878f0856 0x29a051c6ad0316 0x59c3f64237846e 0x59e0b5884d105a) (w 0x31c20b5c233014d 0xe1c12a41018202 0x7546854233871a 0x3e42e985d507ce)) (q (w 0xc1c1f3807a8493 0x92402f8385043a 0x17e34b864501f2 0x265a03dc1ab0881) (w 0x11c40ac4249804e 0x19bc5288a6504ab 0x103413f800484e7 0x46c1e0804d0776))) (q (q (w 0x9f6067835d0242 0x25ac02a80330a75 0x121c0f581e48527 0xb340cb826b0072) (w 0xdba01cc1c1063e 0xb3468b831503d6 0x1bf44264197863e 0x796114816f0312)) (q (w 0x5a60bd81690ff1 0x8a60b483490fed 0x26b4426816f1015 0xac66d88e38854f) (w 0x79410d80d71011 0xade0b7821b854e 0x15e216dc44710b1 0xb3417a8539032e))))) (q (q (q (q (w 0x1564175419781c2 0x11340cb8385129a 0x212c1a68971042e 0xb3407080d705ea) (w 0x211c429857f026e 0xadc0f2885b05b6 0xade29c8680832f 0x65e15381970cfa)) (q (w 0xb6e42b816f1029 0x65e0cb82a70e0a 0x8a2175c0671055 0x58405e4197832e) (w 0x21b404641618c46 0x1b944a6863f0c7a 0xb3c517408d8d5a 0xe2c65287571616))) (q (q (w 0x58404683950766 0x1ab40bd81df1432 0x86c114408d8bca 0x77e0cb832105b6) (w 0x149210dc027109d 0x1d743d3873b084a 0x86c0468a190c32 0xe2c4b88217089a)) (q (w 0x211c42983950762 0x1e2046c16f0d5a 0x212c046894d0a8a 0xc7c053853901ae) (w 0x5a411482a7135a 0x77c0b7885b0eea 0x65c19082db03ca 0x19c06b884a811b)))) (q (q (q (w 0x77c0b7808d10b2 0xc84153822905b6 0x104425408d832e 0x1bfc42b806701af) (w 0x9c32e416990b2 0x5a44268067014e 0x5a642c86ff10ae 0x6ec2a582d704b5)) (q (w 0xa4424384570bee 0x212408484bb0926 0x5a418f88810072 0x215c033884b0d42) (w 0xb3442c883f0dfe 0x345c31a83aa8073 0x10448e416984a2 0x77e03388ca832f))) (q (q (w 0x21667080850855 0x267c07580f50399 0x6ac6b08b2f15c2 0x10440340f58cba) (w 0x13443eb80f5039b 0x1bfc47b87bb0fb2 0xfdc14c40f5814e 0xbf407a85f10d3a)) (q (w 0x69c4c340f587a6 0xf4c07a862f0bfa 0x69e60e865c81eb 0x1043e78ac1107d) (w 0x1c0c44741e5879a 0xf3437e87c903ca 0x15245d8871283cb 0x86e3168b4d0f7e)))))))) (q (q (q (q (q (q (w 0x86c222844d0b15 0x1ec40c484a9171e 0x1eb413385950786 0x1eec1ea87d7017a) (w 0x1adc0f288070f92 0x2a141e6888f0f9e 0x285461e40bd879a 0xf3444780bd0bbe)) (q (w 0x177c50a887a817b 0x94654283cc8437 0x1d9c148c7470809 0xe041e082ad0ec2) (w 0x13a214cc1890952 0xc94449869915fe 0xf0414c829d0146 0xf640c48381171e))) (q (q (w 0x2e6413386210c46 0x1f5c2ca87ad034e 0x1ec405e821b04a2 0x201c1e683d50786) (w 0x1f3c25987bb03ca 0xd7c04884c8817b 0x2b2437d80b51736 0x95c4d386090faa)) (q (w 0xf3434984b308ee 0x69c05340918d8a 0x79440383d50122 0x222c02e87d70f76) (w 0x2461e687cf017a 0x222c04886ff111d 0xf343fe83cd017a 0x2f63fe83cc8123)))) (q (q (q (w 0x49e0a0812714b1 0x20fa0a0c6ad0a9e 0x1ec403387c1041a 0xf340f288070122) (w 0x307433641a7817a 0x1f241f288670d2a 0x17430386fb0fae 0xf341ea81a71116)) (q (w 0x79440380bd0f76 0x33d443341a78122 0x6740cf80e701f2 0x47c0358e0e84a3) (w 0x188c0a0889304a2 0xe1414e826304fe 0xe0431487310d8e 0x1ec403387c10312))) (q (q (w 0x6743bf83d50786 0x201c05e87bb079a 0x69c053809103ca 0x222c37d88928283) (w 0x1f52131c3cd0282 0x201c133c9a707ca 0x29c05e809103ca 0xf340a0888b034e)) (q (w 0x1bec445414184c6 0x177c4498aa510f6 0x178c13380a6834f 0x794403805d0fae) (w 0x69c05e80910f76 0x219a131c3cd0282 0x179c0538d751bf6 0x69c13188f710f6))))) (q (q (q (q (w 0x24405e81410bbe 0x79440383cd0f76 0x1a840b4409187ba 0x1bfc43388f7065a) (w 0x2c0c403865d01ea 0x29c3fe825709a2 0x374205ec0910b66 0x1f0405e80f58f5e)) (q (w 0x309457587d4817b 0xe1419880710eae 0xf0404a87e30986 0x1ac118829d0572) (w 0x1ec408d812101ce 0x27a20a0c1890786 0x12a40a04169818e 0x201a0a0c5950312))) (q (q (w 0x86c0b481410e06 0x182c37f87d711ee 0x6740cd819f150a 0x134404885b30f76) (w 0x2f605e87fd0f82 0x3d20a0c705100d 0x23aa05ec7c1017a 0x10bc3e080670dfe)) (q (w 0x3d605e84330872 0x31c28a8b3d17f9 0x6241e789e9098e 0x201c05e83d10fb2) (w 0x1f3c3e080911606 0x182c05340bd81ea 0x5a630b865a81eb 0x293203cc53900f1)))) (q (q (q (w 0x24431c419d8c22 0x2e605c8412833f 0x4ea0d3c61313c9 0xf14588413b8c22) (w 0x95e1e282d283cb 0x682088cb4b0221 0xd7c2f541a18506 0x99e2f0864884c7)) (q (w 0x882141c6ad1ac5 0x1654383422187d2 0xa9e30480a68533 0x29a15ac2b5014d) (w 0x17fc05341bb8376 0xb5e2f980a685a7 0x29a16dc323014d 0xabc05342b98572))) (q (q (w 0x20e04180a6855f 0x29a03ec07d014d 0xc7c05341c18382 0x7ae0f580a685e3) (w 0x29a0f6c1ed014d 0x7cc05341f583ea 0x20604080a683e7 0x29a111c223014d)) (q (w 0x7c405342198432 0x2d605a80a683e3 0x29a117c22f014d 0x8d4053422d845a) (w 0x29e11880a6846b 0x73a0ffc20303fd 0x80c0e841cf8406 0x8c6101832a83a3)))))) (q (q (q (q (q (w 0xc9a186c2030659 0x62434742038406 0xeec130897e861f 0x145c578431f877e) (w 0xc960f985d88647 0xc9e048877b13d1 0xcae07a80830f31 0x61c20a806b064d)) (q (w 0x33243ec832b0fc6 0xf3c04880f5174a 0xc9e2198439085e 0x3052196c2d30b61) (w 0x26943ea43318c9e 0x1bec40387c9188a 0x86456487cf0e0a 0x86647b82a7017a))) (q (q (w 0x151c029850b0995 0xf0c0c485850a9a 0x24405e83d103fa 0x9c3dd4053900e) (w 0xa8c1608086867f 0x30543988dfd041a 0xc9c19587cf0fc6 0x9c0e981d104ba)) (q (w 0x2443d88c851566 0x10e421783cf0346 0x1b7c403819b0866 0xcfa0cdc0bd06be) (w 0x1a7c19241d18bce 0x134410d832684bb 0x2a941e785d28437 0xa8e3e483d30c8a)))) (q (q (q (w 0x1f241af89710179 0x2f9c28a80bd0df6 0x1e7c10943258122 0xf5c5f5877d00ea) (w 0x2a743eb8ae1163e 0x188c36685850a8a 0x1eec301807b0356 0x1f640e88e3f004e)) (q (w 0x84e19288f7017a 0x332a19fc2d70545 0x375c02580cb0a3a 0x165414c8b8f0f42) (w 0x9fc148833f0fae 0x1eec10d83c11bfa 0x1f2434c819b065a 0x6241af8213024a))) (q (q (w 0x2443d883c30afe 0xc9447b80bd07a6 0x133a0cdc1cd0fb2 0x2f407280250116) (w 0x2122012c7d90122 0x14e426780c7125a 0x1f3c3ec8091004a 0x1ccc6ef40258336)) (q (w 0x19d4549408b830a 0x21220e6c2e11136 0x2f43ec87b1041a 0x94403819b0f9e) (w 0x66e2f18602804b 0x28bc2b4814f0551 0x1f1c47180cb0e2a 0xd7c04781f71c7e))))) (q (q (q (w 0x86e34b833e8427 0x2f437d8c450f91 0x7fc10c42e18282 0x5dc18a825308be) (w 0x10e434686ed0d86 0xc8437d824b07a2 0xb843ea82cd0d2a 0x17405e86c507a6)) (q (w 0x2b220bbc02511ee 0x1f3c01282a7016a 0x50210cc8f702ee 0x5dc10c80270cba) (w 0x50601287d911ee 0x9ca0bbcb430b25 0xc0c18382c50512 0x12cc04884ca8433))) (w 0x11943a3804a84a7 0x2738b16 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,1491011),(4,262474117966281354402810994707),(5,436871705521192977),(8,15369691157),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,80273342496821),(19,229),(20,17593863946245),(22,3837377684772436910085),(23,4612163436275464134681),(28,824226905019629593),(29,14161658060),(31,17047003262),(32,1843415),(33,38387859348748908074704921),(34,17614360255194815450199050153248342034),(35,68723033874464),(37,309514329667076999896671682592),(41,554646104482597580083246301209),(42,34088551882759),(46,2040039),(47,77077581330136376671658009),(48,860288142531305496),(50,8560329701575210754183),(51,16979533911),(55,1143983578611638304),(60,123709957578897),(61,4612172464368526991401),(62,9195020328),(63,8707908152267560583343),(64,9195003944),(65,9731907624),(66,1182071540866896432860565192209923202076614681),(67,311992928758686608703401328670),(69,122106193817080500435755025),(70,12281348129),(71,123615875086331373792002073),(72,108311694327940),(73,70126220505419381507285014),(74,53330475089945),(75,563003285104205849),(76,2150098843603716459575852614696964),(77,4685950429612732555289),(78,7895909094916935655510),(79,32040334685963855008620569),(81,38388006936217795735076881),(82,563017030140936269),(83,8560081975006121230376),(86,9683608126280673479743481142049248843134893465606),(87,21103725760616665366321801553984733228),(88,1143983581094928439),(90,136901613223976),(91,136904768413748),(92,9076816018191837995155),(94,80273342496892),(95,122601385639958),(96,572025875844210720),(97,571987392802840601),(98,572025878662783000),(102,14942159953224739758086),(106,468429893160804397),(107,15100198942),(109,10000425012),(110,262464748901864310168371920935),(112,10537312308),(113,10000310324),(114,702643465285042229),(116,14647012049144898576388),(119,1567320846489067548),(122,1908776),(126,3210012722241076428825),(128,423386197419933727),(129,2213847997219260760069),(130,123617277219021112790482961),(134,121508719485053),(135,117657878831238),(136,1044961022732632200),(137,67103315660587294345584681),(139,81922609283096),(145,423386198426509337),(146,38388006936217794929664025),(147,172884214057987323003660170750971936604192),(148,1751958533391704108),(149,1842040974185308206),(150,631415919036265032420110344324),(151,21104029989324616059761416218450690079),(152,69823015149593),(153,129757943210148),(154,1148544913673740498),(156,9298167939327006572692),(157,32946918338680239438708780),(158,17614238560735380151424580822768017425),(159,16979828869),(160,80273342496888),(161,563007134804385833),(162,3959857172),(163,14429495348),(164,4685972942113311342617),(165,68723637747741),(167,13429792686745225437225),(168,1013431975908974737),(169,1035953266741813278),(172,4095636594410358423596),(173,572015433302425631),(174,13503588686185123004494),(175,4058752127208774164559),(176,4612235524109293625421),(178,14698127508),(179,123155772473377),(180,8389484597),(181,8560118003803140194344),(182,184664628830322705),(186,53332421566486),(187,314473646126955815360006520848),(188,4612122903879153352733),(191,887265758219247657),(192,1040449724644516002),(198,29140346839060),(199,13429792702690895503404),(200,262470492332655769768214151186),(201,136904097587350),(202,572025879535558743),(203,139652406165600),(204,270246217769164845),(205,4612149944718371233833),(206,4021840609816753848364),(207,532358347629451407802459988020),(208,572014334193311791),(210,562979093835259945),(211,33551455035463848864268334),(216,2804215883863232135172),(217,3984965149814423920645),(219,572025875844038685),(220,10773348923201055662084),(221,95118829191208),(222,995365343147057177),(223,981893583572369541),(224,90718635196456),(225,2576128482901322207637952239026180),(226,138555176222816),(227,184665178586120197),(228,172881056776406523951808351626602993623058),(229,46196027622603199355924068726632161286),(230,257522056758380141951727247396),(231,1026915284114505769),(232,5387052824449145184297),(233,1026915284114505781),(235,468430991934496847),(237,15089828501747556081668),(239,1139528365683712054),(241,463918594066161671),(242,3911115110478942609412),(243,30830818381368988665061396),(244,10847144912193109417993),(245,100617059360808),(246,96218475716648),(247,549493036112404539),(248,100616522227752),(249,127005875298344),(250,127004801294376),(251,391835709717291015),(253,69827377684504),(254,63475837256996001871011892),(255,1035923583015108649),(256,1035927981732978822),(257,101717039816745),(262,4612163453320041848857),(265,170158797496146441489959374241965334069273),(267,69827377856572),(268,38387490409350090360979478),(269,77077544053793885434921000),(270,391851654649405465),(271,463922444504342535),(272,572025879065714767),(273,101716033871912),(274,144294180267719673645361034118545182703620),(275,17113546776),(276,1277985),(277,68726724976693),(278,6789194543930004275240),(279,8560118009300832780328),(280,136351858475049),(281,262463237929061735117839589380),(282,8560118009300832550952),(283,8560118009300698333224),(285,69824827088921),(288,968375087236694163),(289,262470492148165809932799000625),(290,118210654445701),(291,1806001728584532012),(292,1035951067718557792),(293,138550814466100),(294,1134989028707237940),(295,144296838723706290810587421937615168020501),(296,9408695251137108058135),(297,968355293544104068),(298,4095636603756207259692),(299,3911115110478942609429),(300,123615875086324776118198292),(301,102266259734690),(302,8560329705973257527336),(305,68726724927508),(307,110621361619237330831917126),(308,1121518367771648162),(309,846777896961876020),(310,105016045478050),(311,144296838723706290810476723457673614516228),(313,37782510959200007927332896),(314,66527500754968),(315,68723168157716),(316,7895778474032449904665),(317,9298167940976811319452),(318,32038969428713777173569540),(320,981902929958592674),(321,69827377463343),(323,4685941425712012869679),(325,2150175606465101724096830399414301),(326,69827377741871),(328,563003285842657312),(329,18740379584585983353618453),(331,2150098843603384418175927833501702),(332,4464575992126815543303),(336,68725651120160),(337,74357498235961682741461118),(338,68722496970784),(339,16712015912),(340,1783494178089844768),(343,11879702568),(344,15033663521),(345,130857387614374),(346,11879686184),(347,123709152272436),(348,11879456808),(349,722988418740655753939327975428),(350,14905541226987667136544),(356,2109534022582507853443204684857350),(357,69827377455136),(358,12282388532),(359,51682885181459),(360,12013690932),(361,15638241320),(363,15638257704),(364,2576175538225075449395465035399212),(365,136901614297128),(366,13154541620),(372,68723436593188),(373,1139528363938881564),(374,9076816020391130185906),(375,238718270792998917),(376,101717106917416),(377,76171476761267483099504660),(378,846777896961998900),(379,828760198978109492),(380,846774597487591476),(381,846777896022474804),(383,136901412487222),(384,1035927976698937373),(388,1044958823239434373),(389,69825498415128),(390,136351857418281),(391,982999349021063519964391251993),(393,855785096552431766),(397,127008962437172),(399,32038969469258818404950038),(400,136901614297140),(401,563003285842427935),(403,7932829615108083712040),(404,136351858475061),(405,108864805675048),(407,1819557060908818473),(408,68726724927524),(409,572010484829118496),(410,4612140932571314167849),(411,8560329699924936769672),(412,53330340814865),(413,247727118711201797),(414,1108003719927685270),(416,9150404781666843664404),(418,2555846072391160698499912951996446),(419,5839020054),(421,16711122968),(428,68725651234845),(438,14499438108649850052614),(439,851275997957562420),(440,139103656788064),(441,32038969437725924230635542),(442,454896551270432809),(443,139100905906228),(444,139100905775156),(446,16710893592),(448,10939768893),(449,139654687866976),(463,8154163511946989764633),(465,9408969982263881269300),(468,574474001885821943895132921909),(470,14094147717),(474,279256165937225769),(475,3837386693622570016800),(476,68727664525357),(481,80273342496835),(487,896305396087570564),(488,950348591616016516),(489,124804368744580),(493,9371954864486903152700),(498,572010484828921881),(502,1468220762757849094),(503,1468229558850871302),(506,563003283292266521),(510,69827377725493),(511,53327991832584),(514,563003286044237856),(515,563005484933161020),(517,68177841971287),(518,29140078272537),(525,125352849211479),(526,30240126771225),(527,68177841807427),(529,139102315380893),(533,15053020595190753755202),(539,563003283896442905),(543,4575283477618826264620),(547,139100570230836),(548,1135037413527888044),(551,563003286043729945),(555,846777897297674292),(556,9076626847211917049908),(566,34088820146205),(569,9076816019291618295955),(570,563003283426680863),(572,1121496923536261172),(577,828760199582089268),(578,76169374120717993496444980),(579,1139514621251829812),(582,8560329651539981819929),(594,391843405828792327),(596,468430992873742368),(600,19949194611138482535448580),(606,139102315061300),(614,14093951028),(617,15089733919008555704326),(618,119688342092256459813625888),(619,136904097587398),(624,544992186539229222),(634,572010485164269593),(638,549493036985049138),(639,4686036000755170132021),(640,1148553160413692070),(644,6789203555527171481652),(645,81922609283100),(646,120960708747316),(648,490925348289355796),(655,53332152868888),(659,990910127802843164),(660,20605184110272963916698429520840228892),(665,1139540462795194525),(677,15436906723),(681,238706724847099912),(685,50033617788953),(688,1139548160719028412),(691,69826371133471),(701,4685941425714160394281),(705,1139537163924217958),(707,3579091739247328362513),(710,81922609406004),(717,8117513257766230212660),(718,37782953708079925550268453),(719,982950687764323439362969903122),(720,24741763350557),(724,38388006936220543708807228),(725,572010484358963225),(733,876630),(734,8597223128693425479721),(740,135254830145686),(741,896305396288897076),(743,16712122552),(744,1139533865389334624),(747,1071984270166769830),(749,563007134804615245),(750,1842030525804879918),(757,563009331076177940),(758,1139536064412590180),(759,1112492474402897972),(762,626473526762809309505466318900),(764,97927455969281793736343561),(765,1112492474402766900),(768,139653010940109),(769,4612154448317998604329),(774,968383332164452484),(775,262474118076930293647676858374),(778,7181320242),(780,1819524075560099884),(788,734155465248194585),(794,140200551669881),(800,1648378493358686254),(803,139103723774005),(806,702644564997996597),(810,279256163923714069),(812,103366442246196),(814,8412152194057900466201),(819,7932928714642998607924),(832,120960373202996),(836,9150575938799622209656),(840,1116975729239588951),(851,16711868600),(853,631423777164660360175984369734),(860,8117490719426792824966),(862,6715317473098133651510),(863,139103053660256),(864,9076766472547482501255),(868,3800484196078147936288),(880,463926289976598566),(883,29139474259987),(887,69824827285535),(888,572025875709812761),(896,30239724142614),(902,1769950938648330244),(904,9298194966416557285481),(905,1751958533056086060),(906,1823994134176776196),(907,3318039),(908,1842008532686258180),(910,19948751844240868136501252),(912,3252489),(913,3318025),(914,3350793),(915,68723436609568),(916,571987392802971689),(918,572025878662856735),(920,53330340872217),(924,262470492037476332793191841836),(928,3219749),(929,3252517),(933,3252519),(934,562979092895604761),(937,1769972931565568044),(938,14646976032994075500562),(939,1783483730447679532),(940,990388907281733631615105925138),(941,1819512527466643500),(942,1842030525603495980),(945,14352044320389790793794),(948,14765236371),(952,69827377619015),(953,74961592138865116760277112),(960,3318085),(964,3252551),(965,3318087),(967,14942340130748496445506),(969,14610298737421724516418),(971,9297731038475702411289),(977,3318097),(979,3318109),(980,544996034964398118),(981,572013781216206870),(982,468430992873914404),(984,80273342496875),(987,15100780677),(989,1026900988382969956),(990,118211594346631),(996,1143994578694602878),(999,963850593599782998),(1002,819735405523927094),(1003,1035908187637710950),(1004,80273342496792),(1009,657604719426961424),(1012,16979574880),(1013,4685968447862754230310),(1027,1008886589873487968),(1033,53332152868895),(1049,7932987261437885997188),(1050,17614238573116594006839822205619388460),(1054,4686036001857030864941),(1060,80273342496798),(1066,563003284902903825),(1077,9261310487120478986302),(1079,572025878663061551),(1080,391851654649405462),(1084,572010485164728352),(1089,572010485164728345),(1090,13758783636),(1091,1004372540053184550),(1094,118210789040263),(1096,139103322169492),(1101,31435797894589808457883654),(1107,468430991934283783),(1113,1010196854899879905402200621122),(1124,138548934582325),(1137,2150098844208105591415721020260358),(1141,1117012568181407864),(1151,15235514516),(1156,391835709247488007),(1167,1148554258850832504),(1169,1139547059999326328),(1174,47830836387860),(1179,1012666085185398941849200246788),(1181,906210194384828244073138995238),(1183,441403896880578610),(1187,32989040082975),(1188,32989040074781),(1189,968374535534575763),(1190,69827377741886),(1193,436896997308620825),(1194,140202162667727),(1195,572025878662799391),(1196,563003286044123168),(1199,70126220757660545743331415),(1200,572017629976780822),(1201,69825297047574),(1202,51682885394454),(1203,69827377741879),(1204,16846127252),(1208,69827377725500),(1210,5839020087),(1214,279253417023758361),(1221,127008023134358),(1222,139103322169365),(1223,14765711508),(1226,69827176415287),(1231,30240126828564),(1236,68723637739549),(1238,794657),(1242,139102315061396),(1243,136903559987286),(1245,13758603411),(1246,572010484829126687),(1249,1148522920622260386),(1251,69825498669118),(1252,572010482547023901),(1255,13540387581146570522690),(1256,572025878662783007),(1259,32989040254996),(1260,68727664902197),(1262,454896551270359060),(1265,13758603412),(1268,14430011540),(1270,1121498015665127448),(1275,15570935944),(1278,572025877991931983),(1279,69822209851423),(1281,68722698199065),(1282,2150190453584585897409895756611588),(1285,68727664812061),(1286,32989040255012),(1287,140204376555640),(1289,3837377655635714449413),(1292,68727664844845),(1293,3837377660034230853670),(1295,69822679785510),(1296,544994935452770340),(1303,1787965337157812228),(1305,436871705521209361),(1306,12396648918379894784076),(1315,16711139452),(1320,69825297104947),(1322,391858252256043033),(1325,247720521641435143),(1326,81915763957782),(1327,17114521807),(1329,30240126844950),(1330,69827176546359),(1337,69826370789398),(1339,4058752127208035762198),(1341,269902968640626434001976442908),(1343,1126035161940942995),(1345,127008694296791),(1348,118210789040275),(1349,9150553435095270719608),(1350,14094540948),(1351,609126650177158998776142250116),(1355,572025877991710751),(1358,15503966423),(1364,1148541614467629206),(1369,68723168157732),(1371,9150242661430939549736),(1373,127008693616775),(1375,69827377872958),(1376,69827377684511),(1379,572025877991768095),(1380,136904768676024),(1381,29140279623709),(1383,69822545387549),(1384,17282012711237326575327518455906025508),(1385,139650191056927),(1386,454893802491289620),(1390,68723167977501),(1393,122105418761066291059302436),(1398,184665178854596613),(1399,178128199131140),(1401,127008023117960),(1404,212945636025492529259076435972),(1405,98530332310453589293457414),(1406,34088551653395),(1408,9371914363979785339006),(1411,19949194611137382822494212),(1412,136354073288824),(1413,3837377657284981891077),(1417,572010485164277791),(1421,454892702778163205),(1423,3837386660635610390535),(1424,69822679752751),(1425,14765555733),(1431,463901001746030614),(1432,121509860581509),(1433,139102650605716),(1434,119688342092277903713206338),(1435,16912310332),(1440,68725651243067),(1441,69827176046639),(1444,572024229395554366),(1449,67294743390343628106073905321132367893),(1450,32039854998555396720312336),(1451,69827377766429),(1452,70126220825214540153864254),(1453,4095641094161963606038),(1455,98531513050719486512644174),(1458,123709890871459),(1459,68725987065885),(1460,26391433445407),(1464,262462330902642123870004674578),(1465,139654621560957),(1466,3800452665381587591199),(1467,175654130839355399),(1469,9298127387684947132540),(1470,572010482681241625),(1473,47833453633555),(1476,468430992672219143),(1478,486445391383175204),(1479,3837386691975785865248),(1482,55528894341140),(1487,69827377872990),(1489,68723436421151),(1490,127558449938628),(1491,127008694124740),(1492,4575283464424686755886),(1493,8523702366),(1494,262474118076966323544475885574),(1495,67625804152854),(1496,8523595835),(1498,14429167637),(1499,468430992873545735),(1501,127556637565063),(1504,56628540227631),(1507,391843405828882440),(1511,140202431144134),(1512,468400752277233669),(1517,14429757573),(1518,53332153073695),(1521,135254360244374),(1523,14765711556),(1525,2804215865172004241414),(1527,563003285842878496),(1530,14765670533),(1533,436878302859436054),(1534,53327991848980),(1535,127558449922184),(1536,6510272579),(1537,14765236357),(1538,15369732311),(1539,69823015346224),(1540,69827377520690),(1541,135255434215631),(1542,544991084745760809),(1543,69825498636355),(1545,562980193548099613),(1547,69822679760918),(1549,53332488675359),(1550,463926291520200745),(1553,15101173908),(1556,1139548160517439645),(1558,1108007568553951367),(1560,69822679785494),(1562,53330005327903),(1567,140203236311206),(1569,572013781216305193),(1570,572025878663061559),(1571,29140413816852),(1572,30240126771220),(1574,16980304077),(1576,15504023716),(1577,15503843494),(1578,15369732244),(1584,53332152967199),(1585,15503909014),(1586,10773132750418941878293),(1591,114362498031749),(1594,8523251547150365376678),(1597,47832447107091),(1598,1148545463832068262),(1601,727940178971584252433408524294),(1602,119860593524760),(1604,423386197889835030),(1608,423386197419933721),(1611,1143967638042107934),(1614,32988368936977),(1616,69826371084375),(1618,2576128491667288936085707345477676),(1621,47830836387848),(1622,53332622811168),(1623,252559716987521837668862312452),(1624,8486529194685113376822),(1627,69825498415135),(1628,1144037465621504206),(1629,628947897160025248592247275670),(1634,1071984268623061157),(1636,1008926177124515936),(1638,14905446623357140467741),(1640,122060220588179),(1654,391847256133115929),(1655,572004986935042073),(1656,69822209843225),(1658,9408695262138332397718),(1659,32040297760945562395926534),(1661,1783483730783207455),(1670,1148526767771533336),(1672,9408974493560760926310),(1678,572008833883758630),(1694,68726725247029),(1696,1819512527668027438),(1703,68723637968928),(1710,55528894382125),(1715,391843406298685460),(1720,31435797993673398306627605),(1725,3837386691973973352455),(1727,262474421489161483201370275844),(1729,88255274419400942389723140),(1730,34088014839825),(1733,1116958684795887703),(1744,100061396803607),(1746,262463237855265752722788368388),(1750,15944596504596),(1752,10469777441),(1759,32989308690452),(1761,1035953266741813272),(1763,16979828883),(1764,37480722140568683440119854),(1766,98531217871284160153518086),(1767,391830761445163027),(1778,14905446626656480796713),(1786,572004985123282969),(1787,29140078297108),(1788,391843407708020761),(1791,69825095983126),(1793,454896551404675113),(1796,16980336836),(1798,3579060193707361017881),(1800,139102315061269),(1803,5838921751),(1813,69822142816288),(1815,123153825923159),(1821,1008926177124458592),(1823,238713322386694149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2727481 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9cc1b2850b04a5 0x940cf83c30b0a 0x201c3ec8189017a 0x86c3e4419f8082) (w 0x1f3c37788488437 0x92c1e74253833e 0x94c3ea82f104ba 0x17843eb821b04a7)) (q (w 0x1b141e985df03a2 0x7460a08025017a 0x2f436283d304a5 0x86e10d82d7004a) (w 0x1f52129c1e50575 0x48412ecbc7011a 0x1f640128c650056 0x2faa139c19f0f9e))) (q (q (w 0x1eb42fc825704ba 0x1de4129800104e6 0xf0c3c787630e8a 0x165441e80250f62) (w 0x1f5c11086ad02c2 0x1f3c05e81d10436 0x94e3ec8141033e 0x253416780f916e1)) (q (w 0x156433b863f09b6 0x20f412984ad1942 0x165401287b10d5a 0x1f640e8821b0fae) (w 0x94e0cf87cf017a 0x67c3e7855b1091 0x584022425d8fb2 0x1f8c5d28807030e)))) (q (q (q (w 0xb1c52a83e70656 0x2443d8866f0cea 0x86c3eb825d01ea 0x1f3c07c8141017a) (w 0x2b2022c7d9033e 0x61c6b3885504ae 0xcac5d287e3100e 0x1ec41e183e707d2)) (q (w 0x97407a80250122 0x11418281e1114e 0x74410d87d701f2 0x67c3e780bd0fb2) (w 0x5844e78266808b 0x29dc5d784df08e2 0x1ec41e180f9008a 0x86c3eb825304ba))) (q (q (w 0x1f3c05e87d903a2 0x14a022c141033e 0xbc412583cf174a 0x24407a80450faa) (w 0x943ec80bd0d8a 0x7ba022c19f0f9e 0x7f404384ab0d62 0xa441e0804b01aa)) (q (w 0x83436483810c52 0x12a437e880700a6 0x2443d883c3011a 0x2f43ec81d1004a) (w 0x1654022819f0f9e 0x1f2434d82a30fae 0x1eb2056c7bb0faa 0x12c105851d03ca))))) (q (q (q (q (w 0x5d408f80290782 0x1b2431a82510702 0x1ec41e1880700a6 0x2f43ec81d1004a) (w 0x1140a0819f0f9e 0x17c43eb808d0dfa 0x1eec01287c9015a 0xb3c3ac404b8faa)) (q (w 0x5843c78ca5095a 0x1d6c35685950442 0x2c8c09040ad848e 0x2ffc1e7806b16ca) (w 0x17c43ec8091174e 0x153c199815c8123 0x1a7c6058091100e 0x1d743e980ad0fae))) (q (q (w 0x23471582cb1432 0x941e987b10786 0x5040cf87cf0fb2 0x2f435687d5008a) (w 0x14a025c7bb0096 0x1b1437e82310496 0x1a8c01287d9017a 0x1140cf87cf0282)) (q (w 0x286410c405385fa 0x246356839114ca 0x3e402987c90086 0x1f3c05e80450096) (w 0x1eec3ec8141033e 0x1b9c0e44043804e 0x249c0d585e3008b 0xac172404b804e)))) (q (q (q (w 0x29a015c0d1023a 0xae4029c1f305ae 0xd74081827c815b 0x40e0bd80bd819e) (w 0x96a0bac8f91272 0x1a220cfc2b5055e 0x12cc2a089b50f7a 0x796033881683a3)) (q (w 0xba417180330371 0x1d043a983570582 0x37c06c804283df 0x14b429a8c8483fb) (w 0x179c58581b08417 0x14402b811c8363 0x141405984ce80a3 0x1f40408cc9100e))) (q (q (w 0x103c20a849d092a 0x2ce5e78cc880af 0x8660a382dd100d 0x152c16a82ed0501) (w 0x604276880717c6 0x21dc1ef83d91066 0x86e25987bd0d42 0x3322123cb311805)) (q (w 0x92e07089e302ca 0x91c5e785310259 0x179c0a1412d94be 0x94e37d891884a3) (w 0x7d61fd81f50bad 0x104212bc2d7066d 0x31341ec84c704f6 0x297c2598bcf1992)))))) (q (q (q (q (q (w 0xfdc2a5847284bb 0x9c35f82d10272 0xfe42cd860d0b96 0x1a6443b84cd04ba) (w 0x15a12eca5f0966 0x2f3c5f184e91c76 0x3d452f84b30d32 0xf6420480b280af)) (q (w 0x277448840b394be 0x99e067835d004e 0x8641fc805b17c5 0x1a64059826704e7) (w 0x9f4133825c84fb 0x2fd43264267905a 0x974059827284fb 0x86c10c40b38d32))) (q (q (w 0x77444381128433 0x2a3c44681408227 0x38c5ed84788437 0x9ce15386a884bb) (w 0x862148c6ff1235 0x86625987bd004e 0x74a151c2db04e5 0x1a405380a104e2)) (q (w 0x129c5dd82b900c6 0x37d446640138026 0xf601e824480c7 0x7fa034c4231059) (w 0x4241208317052a 0x1a5415140a185aa 0x8dc100816a814f 0x7360d581cc83ff)))) (q (q (q (w 0x8060f982d70469 0xde01b8035133d 0x136a120c3571b7d 0x2afa122c4dd08d6) (w 0x1062138c3950c7e 0x7d214ac0f50102 0x4020fac0f50c8a 0x9c49341018aa2)) (q (w 0xad60dd822e8547 0x24a215dc0270e21 0x6402142e1804e 0x221200cc023003e) (w 0x6200fc2d501ca 0x115a011c5730ada 0x70417b42ed8376 0x7c40858666864b))) (q (q (w 0xddc176410b85e2 0x3c418f42ed85e2 0xc7e17e8007071e 0xcae0dc87430f85) (w 0x200a196cdf704dd 0x24fa19bc189011a 0x5d441c433f89f2 0x5bc18f4175902e)) (q (w 0x63e195818e8687 0xcae495834310a1 0x98e120819d04c5 0x6743a181b90661) (w 0x6e60238ba319f6 0x21c358818f05d1 0x215413180d10372 0x9fc0f78761055a))))) (q (q (q (q (w 0x62402387310776 0x188c69e418f86be 0x306c221809e8373 0x327467d41ef97ba) (w 0xa641f68c828663 0x9b411643498b2a 0x5c440b426d8622 0x32b404f431190b2)) (q (w 0x12ec03283d0813f 0xfdc09a8aa90612 0x1caa032c2d71506 0xcc06982930252) (w 0x67c15a40098012 0x7cc63a83a51386 0xce16b82cd05e2 0x34e1df8de50775))) (q (q (w 0x4a640b834310b1 0x179c489831b1221 0xa140f441358bca 0x67e0d58a1b042a) (w 0x2a616380a90609 0x84a0f4c3571681 0x6243988047053e 0x2f041968bfc8427)) (q (w 0x6210ac189057e 0xd940bc42858a5e 0xa4e609882c82f3 0xcec4eb834f0429) (w 0x7402142158312 0x209200bc021002e 0x205a00ec8cd07ea 0x2092010c83917f6)))) (q (q (q (w 0x5e215ac007017a 0x5ec15a41798306 0x1ac1164183904a 0xd0c426422d853a) (w 0xa0215ac915119a 0x91c096860d1376 0x2522182c01714be 0x236442c88391192)) (q (w 0xd7c6d889468613 0xc0218dc8251036 0xeec1c286d30d56 0xc6c29083691b62) (w 0x2334149884c8603 0xf9c18283090602 0x1bdc259869909d2 0x7600e88028527))) (q (q (w 0x9da149ca9d0525 0x2655981790012 0x166c16884730271 0x152c30685cb060a) (w 0x9c0a38c2d09d2 0x1bdc25986990603 0x2a741498309802e 0x54c23a8cb08527)) (q (w 0x92437b82bb004e 0xa4e54e83090526 0x4ee11e813b0455 0x1fda010c0211235) (w 0x145429084cf14ba 0x20b211ec4890b16 0x8f4470880b017a 0x106425381670042))))))) (q (q (q (q (q (q (w 0x9418283df0102 0x30b42748cd101ce 0x12cc34c80f50b92 0x134414985bb0dee) (w 0x11642e584f2804b 0xc9205ec0170966 0x2f4084804301c6 0x9416682f10216)) (q (w 0x192012c6990526 0x1040124065802e 0x20140bc87f6804b 0x59e128882e817b) (w 0xfd411ec2511019 0xc14010816782ce 0x9c2e484e901ce 0x1bdc01284b30d32))) (q (q (w 0xa4e12889108043 0x1bdc010891b004e 0x2a741804021804a 0x1bdc00b84b30d32) (w 0x205a010c0410042 0x88c18b4025989a 0x741c2801f19ea 0xc143fb8c131352)) (q (w 0xa544fb840f09ca 0x1fe407a83d9093a 0x642b88699004a 0x7601085770aea) (w 0x9400fc0270479 0x842bb85750032 0x9ec360401d803a 0x131c07081170c1a)))) (q (q (q (w 0x31341ec8a8d05ba 0x12cc34c801d028e 0x15dc2ba80190ae2 0x31f200ec0170042) (w 0x3d420c422383e6 0x133c063812100d6 0x16142c485150912 0x641ec801d0a8a)) (q (w 0xa5601085770aea 0x13bc182816702e9 0x133c063811b01ce 0x1a642c28515180a) (w 0x313400e85450966 0x15d400c829507b2 0x1b020b3c0210aee 0xc144f186b9093e))) (q (q (w 0x206c3ef83d90a7e 0x1a640be818702e2 0x5c2bb85750032 0x18343608042830f) (w 0x131c16e80e104f6 0x51c62683d9151a 0x1a6400e818702ce 0x15d400c85710966)) (q (w 0x7600b80210aee 0x20c41685530fd9 0x202c4fb830500d6 0x15c400e80f500ae) (w 0x842bb85750032 0x202c29f826680af 0x313448d8293180a 0x742bb85750032))))) (q (q (q (q (w 0x15e02b80210ae2 0x7402b824b0165 0x7601085710aee 0x8616580a302ed) (w 0x15e35080a10f91 0xe441da80551b49 0xdd40ce40a38e52 0x2e2408340b3834a)) (q (w 0x61e32f853282cf 0x275c20b834d1612 0x31c55b860d11ae 0x4fc07a81d10ed2) (w 0x1454125c017131e 0x272442b42678dfe 0x20dc37b827b9286 0x2e2133c6ff04ce))) (q (q (w 0x313460280190a96 0x12cc32680e5067a 0x1a244f188ea8173 0x12cc48f8955025a) (w 0x14544a180e5802e 0x99c4a08521106e 0xa560c480c08527 0xa4c16ec9d110ad)) (q (w 0xd02149c2671282 0x2f8c4f18a8b018e 0x2554182812d11d6 0x12cc65b89430d32) (w 0x9dc46d4301802e 0x2b2437d80c705b6 0xa4c28a82a7131e 0x15144ca884484ef)))) (q (q (q (w 0x5c3568269014e 0xa4c28a827713a2 0xb6e073896284ef 0x20e406c860d17c6) (w 0x31c52388d91892 0x263c5fa80a70a8a 0x5c34984b304d2 0x99c14982770a2a)) (q (w 0x300c180885684cf 0x10a134c35f106e 0x20ec46d80d90f7a 0x12cc1af89d113ae) (w 0x30744274277818e 0xf5437d827710a2 0x2f9c4c78bf5180a 0x1484134805d0966))) (q (q (w 0x235a134c51504ce 0x74449280c715aa 0x145441b8027131e 0x746134894104ce) (w 0x12cc4c7827d18c5 0x5fc2634277826e 0x9dc4978027124a 0x99c28a84b303a2)) (q (w 0x9a437f893083a3 0x2f9a13bc1d100ba 0x1454133827702fe 0x74437f82a284cf) (w 0x21320e8c26704d2 0x1c141af880b0262 0x1c1437d891c84cf 0x74437f81c504ce)))))) (q (q (q (q (q (w 0x17400d80a084cf 0x10448c42698d26 0x2e20e8c26703a2 0x263c2638bf50302) (w 0x2e600b86a10966 0x23aa133c6f71285 0x9de19e84ed0a1e 0x9f629f85310031)) (q (w 0x297c096853f0031 0x1dca072c01701ca 0x12cc2168601048e 0x10d41f881be825b) (w 0xa4e123808107be 0xbca13dc27b1231 0x2464067827b0dee 0x1504125427b902a))) (q (q (w 0x92c1fe89408497 0x9ec41b80e51286 0xcf4491424b83a2 0x3c446b86a10172) (w 0x3c6259881501ce 0xa0419e8c6f1515 0x1a8405c852f1246 0x2bcc4978b2f11ae)) (q (w 0x1ac03a87f1094e 0x92c42b80f10232 0x33c48c817d0966 0x5c41b8c4d102a) (w 0x205441b80cf05e6 0x252c0a040759232 0x9dc65c82470d12 0x4b435085c9067a)))) (q (q (q (w 0x462078c4b30f7a 0xfc424a841100d6 0x39c545824707be 0x5c406188d701e2) (w 0x2054072894310ae 0x2502078c0751232 0x3944da894305ba 0x12cc03a80f1018e)) (q (w 0x5c12d40759232 0x3c600b836e81cb 0x121a096c0171385 0x5c2844141802e) (w 0x92e00b8280848f 0x17d212dc0170b35 0x5c0c04277802e 0x9ee00b860c8303))) (q (q (w 0x9b210dc0170435 0x5c12b426d802e 0xa0600b832684af 0x1d200bc0170065) (w 0xff40e240338082 0x1d637f8705123a 0x216446c8ad312f9 0x1ba151c0a70dfe)) (q (w 0x2112037c35f07fa 0xa8c03788db13a2 0x1be03a8189014e 0x1da416a84730af9) (w 0x2dec0218193067a 0x21644e48839075a 0x1ef42bf8693128a 0xcd449440758966))))) (q (q (q (q (w 0x80c03a835f07fa 0x17401386a90a96 0x1bc30386ff0d26 0xd7c02083da80df) (w 0x74403786ff038a 0xff440b406f8066 0x202a03ac8190dfe 0x1bc03a41938082)) (q (w 0xcc37d803303a2 0x1be2b188568067 0x1ab44b88a7b0da1 0xcc037890a80eb) (w 0x74637e891880df 0x7440198d8b1215 0x3612037c06f1286 0x28bc38a87570c32))) (q (q (w 0x24b442b420380e2 0xa8e40a80331216 0x7260d585e30391 0xd7c03887150115) (w 0xeec64e86188117 0x1b6036820285bb 0x7260c480cb0391 0xd3c036821f0e39)) (q (w 0x3cc65b811f06b6 0x191c49781c910ae 0x344037893511ea 0xa8c01389250196) (w 0x624019890b1286 0x7cc4af41c9902a 0xbce6bf84de8407 0x2504180cac110ad)))) (q (q (q (w 0xcc48589430392 0x1c0c56089408393 0x250c0e4891910ae 0x1bdc0e4c0331216) (w 0x7cc47f85d4860b 0xc2607a869b0c8a 0x88c49789591afd 0x137c202893507ce)) (q (w 0x72406580d101ea 0x3cc151818900de 0x205442b8df911ae 0xcc48583051282) (w 0x162423189528447 0x161428e808f0856 0x62420288570446 0xcc485893511ea))) (q (q (w 0xc144a0881500de 0x282a037c1c903a2 0x236a0e4c7390d62 0x7462908e0d10f2) (w 0x1612111c6ff1219 0x1f402142a38a52 0x357439c43058102 0x14740dc4317857e)) (q (w 0xa5405388ca8373 0xa56019806f0446 0x1bc14a87051201 0x1bc01989b70066) (w 0xc6e0138902852b 0x174482819b0066 0x1bc111835f052a 0x118418b42958066)))))))) (q (q (q (q (q (q (q (w 0x373c04541b98372 0xc5e6fa88d88117 0xea045c08b07fd 0x134c264842b08c2) (w 0x4c3f3808b018e 0xc1402189f70092 0x14740138c030ed2 0x21e441284050a2a)) (q (w 0x234c46681d10a9e 0x1c37d82a70182 0xa5437f8705062e 0x624031401380de) (w 0x1bc14a87050026 0x24a40dc80188027 0x9c1c689e302ca 0x1c9c1dd883b018e))) (q (q (w 0x6245fd8bfd17de 0x247449e835f01f2 0x1c0098a4711b6 0xa5403787050df6) (w 0xbca009c06f014e 0x10145fe80d10196 0xee2a788790a3a 0x1bfc4988ac110a1)) (q (w 0x12614a806f00ba 0x70a031c28311c5 0xec71f80ed01ee 0x1bfc037403b8312) (w 0x4c01d804b0117 0x2eac14a81890092 0xee14a854f181e 0x12e01387051221)))) (q (q (q (w 0x12c00985e30285 0xec04581c50092 0x1bec499403b80de 0x50c4a2404980ba) (w 0x4c17086ff0bc6 0x1bec037803b0092 0x1bbc46c401380de 0x154464b403b90b2)) (q (w 0x12601980131012 0x2512025c0271019 0x202417e808b0076 0x200a019c0130066) (w 0x4c019803b814e 0x259c40c403380de 0xec02480330026 0x1bc37d801300de))) (q (q (w 0x1bc009834a8067 0x203c0cd804a8077 0x1bc009835f00ba 0x4c1be80330076) (w 0x154307401380de 0xee32a82e28067 0x20e2024c5831261 0x3ac051406f85d6)) (q (w 0x3742e2408b9862 0x7ac18a40a38b86 0x37603389448183 0x53c2268b530f89) (w 0x7446d40eb8456 0x371c02141439196 0x24cc00e8904829f 0x251400e890c8337))))) (q (q (q (q (w 0x6460c8859c8373 0x70e3e68b3502b9 0x65630981951229 0x216a0e2cc0f11c1) (w 0x24720e8c84b003a 0x93a14ac901003a 0x64409d424f857e 0xba411581e90a2e)) (q (w 0xe5404a413b8582 0x369401d41918342 0xa1c1c88c1700aa 0xb8606580d1057e) (w 0x9be15f8bc104dd 0xbae483801d1279 0xbce46e801d11f9 0x236218bc0671235))) (q (q (w 0x14442f541df83be 0x9944cf432586ce 0x664603426593ae 0x14f4142419986b6) (w 0xc9e1b88930850b 0xcb6160835505c5 0x13608d804d0241 0x20ea1a0c6731ae1)) (q (w 0x72a1aac90f1666 0x72e08d8121009a 0xce1c88033143d 0xd5e494801d1205) (w 0x21321b3c16f16d1 0x56c42843698082 0x46c5da858486d7 0x318c54e80e70a8a)))) (q (q (q (w 0xdc62a0856086df 0x56c1b5836f1095 0x1c0c3f6436b8312 0x68c11782b90fe6) (w 0xefc0c28115133e 0x7541a780331642 0x287c61883290076 0x1a8c17e82bf0722)) (q (w 0x21ac1b840338026 0x233441681f30566 0x4c41cb834d0082 0x246a01dc2d706d2) (w 0xee081803b0082 0x2434117c7031201 0xc9c16b80330076 0x6241b7403386d6))) (q (q (w 0xae6009819b0567 0xae41b4c6f7121d 0x4c01981b90fd2 0x1b8c2a28a9c8067) (w 0x184c495890705d6 0xce00980330c2e 0xfdc544830504ad 0xae600388e911ba)) (q (w 0x15145ac40338066 0xe4450f83a903aa 0xdbe11d885886d7 0x15143f98079062d) (w 0x47c26f81850312 0xe3465784a500b2 0x33b406880cb14c6 0x40c03781e701f2)))))) (q (q (q (q (q (w 0x4c268840b083e 0x9f40fe830886e3 0x7d60f98c5303ea 0x40c037837103be) (w 0x19c024836f128a 0xcc268840b083e 0x2ccc41840338026 0x21420fec0c7019e)) (q (w 0x6f62598bf5037a 0x6341ad8731064d 0x206a1b8c93103fa 0xd5406184b3136a) (w 0x134413280c7019e 0x30e0198013003a 0x95c46681711089 0x10408d811d00d6))) (q (q (w 0x2092132cc6301ce 0x33c4f489b50302 0xdc42598265018e 0x2c02061c0c30066) (w 0x20663182570102 0x4c26887970371 0x21642b3803a84af 0x23640f985d70c76)) (q (w 0x6e416b83f704ae 0x134415c83710186 0xee019823f0026 0xd6c09886471095) (w 0x124019864706d2 0x2162061c0130076 0x16408f84df02ae 0x32c5318caf094a)))) (q (q (q (w 0x79c07c8ced01a2 0x55e48688f90472 0x55c0ef81f502e9 0x30c486836f128a) (w 0x4c019803b0092 0x267c0d4808a8067 0x1344495819b03fa 0xee17e80070026)) (q (w 0x1c15f82ef0115 0x177c2de408b85fa 0xec1fb836b0116 0xd0c0e8403b8066) (w 0xec061c2eb0117 0x2e201dc01309a2 0x10c27a8dc70a2a 0x12cc0de87bd10a2))) (q (q (w 0x55e01d88d1064e 0x2334081818100d1 0x12cc02082b311c2 0xec0ab84d10b76) (w 0xf470481be80d3 0x7463181811602 0x66c0a183f70026 0xec268801300d2)) (q (w 0x1fcc2448c6e8077 0x246c42c8a330b56 0x318c02080e716f6 0x4c26881b907ee) (w 0xec498825711b2 0x56c425403b8066 0x8bc46e8907007b 0x4c01d80490c8e))))) (q (q (q (q (w 0x1a4323836880d3 0x1a6009803b0092 0x1a40abc36f1219 0x314449341818076) (w 0x6a65068e030346 0xe1c065835b0131 0x33b45fe81a914c6 0x38fc49c88f901f2)) (q (w 0xebc57140998312 0x1c543a780d3033e 0x249c0d585e70dce 0x7dc71f8099004e) (w 0x23e402480330312 0xec034890d1272 0x8c03c40998026 0x5b406387f31846))) (q (q (w 0xc5c42c80f3125a 0x2514081806f0132 0x23e449c890d0302 0x4c019803b00d2) (w 0x20941cf80b88047 0x39c19e82848067 0x12cc09b8bfb0172 0x102c2dd403b8d42)) (q (w 0xeec1a7826e80d3 0x16ec1c88c310332 0xd52037c2fd000e 0x1bc1758215018e) (w 0xbf420e833b000e 0x4c00e84d10312 0x16545c7834880f3 0x1c41618d830133)))) (q (q (q (w 0x1d0c3a581cb020e 0x1d5c39187170f16 0x46c090804d0eb6 0x62400981451bee) (w 0x31c5998032809b 0x1e42688191009a 0x233a05cc15b0206 0x371c60280430f7a)) (q (w 0x12cc0198541027e 0x40c05c85e101a7 0x53a05cc0790026 0xec3de8033027e) (w 0x1a425980b9000e 0xce009802300f2 0xa0205ccd4105b9 0x12cc1d687bd1b8e))) (q (q (w 0xbcc0a181031076 0x7403c80690066 0xce009802309a2 0x6241f2833b00dd) (w 0x47c05c807680df 0xdb457c87150e3e 0x32c01389030532 0x6240c8804d01a2)) (q (w 0x19c46e815b00de 0x178418d404d8026 0x8c0098067009a 0x13600980690066) (w 0x1c1ad834f049d 0x1be15f8bc105fa 0x283412f8387049d 0x85403783c10776))))))) (q (q (q (q (q (q (w 0x2f0417e80070312 0x19c1b4406f857e 0xcc02680130173 0x4c2f280448067) (w 0x1140d580d2808b 0x310c03481890206 0x13600980330046 0x1c606803b01a5)) (q (w 0x4c0118c43009a 0x9c2f6403b8066 0x62402281ab009b 0x2372022c01300d2) (w 0x4c01d8045083e 0x15a01dc0330046 0x20ec25983ad0f7a 0x1e417581430206))) (q (q (w 0x4c2db84d1003a 0xbca022c0130172 0xc3401d8045083e 0x8c00986a30066) (w 0x7641ca87ea8067 0x46201dc5e50c7e 0x5dc38b806d02ce 0x19bc33982c30c32)) (q (w 0x2b3c1968acb0776 0x5ec20e840d188e 0x1162dd80cf06ba 0x10ac35984fd1329) (w 0x18f42df849108a2 0x57a02bca1f057e 0x299405786e90cd6 0xcea036c3910b76)))) (q (q (q (w 0x1b421f8057030a 0xdc58d803101de 0x177438a87a30f4e 0x2bf402a81451a82) (w 0xb844cf89d7050e 0x16ec15f83910332 0xab4678403189a2 0x46c090810700e2)) (q (w 0xfb201bc0010006 0x1560518c830c7a 0x5bc083802b0ce6 0x1c5c0018001006e) (w 0x1d843a4875b0f16 0x62dd81450ea6 0x1445c48b770b8d 0x19cc16187150007))) (q (q (w 0x1c4c39f80011b06 0x60a285bb0eb6 0xc57c871d0239 0xb9c33982c3035e) (w 0xd6c678818505c6 0x6000818d1bee 0x1d243ad878b00a9 0xc400040038ea6)) (q (w 0x2442000c4d1008a 0x406388910022 0x47402784e08003 0x2e540018bb700a2) (w 0x4c26885bb028a 0x2bbc2d140038b2a 0x350416f87810f5a 0x263442640118b2a))))) (q (q (q (q (w 0xc06880110262 0x11401885bb0002 0x6011803309a2 0x2d7c2b287890f71) (w 0x19ac35985c308d6 0xe5437286e919e2 0x1344000863f0342 0x442000c0230066)) (q (w 0x1c0c2e8400385a6 0x601980010026 0xcc2db80410491 0x13401180130002) (w 0x8c00980010bc2 0x238402088dc8003 0x10a018c013083e 0x1ef441683ad0142))) (q (q (w 0x233408184b30d42 0x310c03480410b6e 0x4c02680130062 0x226c6e481b0806f) (w 0x2c7c3738b8d0896 0xc401b81ab183a 0xc3400985e50076 0xcc01886a30002)) (q (w 0x65a000c0130046 0x1be44874031803a 0x4c01885d100ce 0x2162000c0330002) (w 0x449c88f902b6 0x2164188809e8067 0x1040ab40379272 0xce00080331236)))) (q (q (q (w 0x216401bc551006d 0x4c01180330372 0xcc41dd403b8002 0x12a40088a2f0e3a) (w 0x32c00189270532 0x5bc496802900d6 0x14e442c80f31956 0xec48d81031072)) (q (w 0x16dc15d893911f2 0x8c00080330372 0x5fc49340038026 0x24b40638c55099e) (w 0x246c0ba853910b2 0xcc0dc80030076 0x600980230002 0x5a40928c0f0571))) (q (q (w 0x7441540038002 0x8cc08f40119076 0x8dc03584370676 0x1cc40d1829d04be) (w 0x1a8c17e8ab30652 0x624000835f0026 0xce0fa890e8047 0x50c019801d0101)) (q (w 0xbac16b80110046 0x41fa82b90336 0x892011c0030026 0x25d419d83870196) (w 0x5a421b835f03ce 0x2112019c189008e 0x1454428885b0612 0x21c12081e9018e)))))) (q (q (q (q (q (w 0x11c13f820d0066 0x62421b81690e62 0x4001802306be 0x8e16981328007) (w 0x5a44e888470249 0x16545c7813a8067 0x188401183570bc2 0x8ac065851d0346)) (q (w 0xbcc12081e905d2 0x178404c40238026 0x1d4c3c58749031e 0x9fc01980230eb6) (w 0x5a4398804700de 0x41af8189086e 0x492011c0130006 0xee2bf8c0f032a))) (q (q (w 0x1622022c51d1165 0xaa026c54d03ae 0x35ec08f402b92ca 0x134c49b81db0ce2) (w 0x147428b80451afe 0x13e02680cb01a2 0x62402785e1031d 0x13e009816900de)) (q (w 0x13c1e483cb0ced 0xb0412081e90d62 0x834037827f010e 0x10dc0b48731008e) (w 0x8c01d835f0312 0x572001c0010006 0x1dc43e9871507d6 0xfba011c75d0eb6)))) (q (q (q (w 0x12b46ff84d901ee 0x1862027c4250ab2 0x213c27f8b531432 0x2b043568169108e) (w 0xd7c4b88217089a 0xd7c4b8851518aa 0x13c2924051818e 0xc943ae878d0f66)) (q (w 0xa0c0b48051028a 0xd7c4b88217089a 0x4840358052809f 0x60c14e88e90346) (w 0x280c081874d02f6 0x37d40278137019e 0x1bf447e404f82d2 0x2e8c023822500a7))) (q (q (w 0x3440b4835f02de 0xc2442d40558196 0x206c422853910a2 0x1a637e885a80af) (w 0x2aec428405580aa 0x37c06c83050086 0x40a02bc0571036 0x79c496805700a6)) (q (w 0xad2029c16900aa 0x2474081882d03ea 0x13c029891311c2 0x13e000800302d2) (w 0x1d42ca8341067d 0xd7c423884f02a6 0xf542db801302d2 0x31c28a8c55099e))))) (q (q (q (q (w 0x25c41108ac100a7 0x1202bc0cf06be 0x162148559043e 0x1ce46bf800d1905) (w 0x6d43a485e1000a 0x1d4c0ce86730586 0x51419282e305ce 0x8846fa827102d2)) (q (w 0xd7c4b88217089a 0x892002c0570026 0x2e8c0798047068e 0x3440b4835f02de) (w 0x24b4034400d8196 0x34426404780aa 0xc0278005008e 0x24b4426400d8002))) (q (q (w 0x13c0028047001a 0x243a002c0010006 0xc6018800d8dfa 0x400286f101ad) (w 0x1400180130062 0xa54378884c8063 0xc00080130062 0x1040064003800a)) (q (w 0x94418d4005852a 0x400180410026 0x4c4019884c801b 0xc6000800d06be) (w 0x18a019c2510025 0xc94131404786be 0x1441108052809f 0xa0c081844d009e)))) (q (q (q (w 0xcc1af897113b2 0x2392027c57f0d5a 0x1460098c0d004e 0x8a027c853009e) (w 0xe845d58123034a 0xac4b284af0736 0x3cc6778ac70ac6 0x8e3568051009e)) (q (w 0xae4848325008d 0x19d46ff89fd00e9 0x2d4c15e80b3022a 0x276414180eb089a) (w 0x33c356835f12e2 0xc0118000808f 0x65401540238062 0xec0ca80468057))) (q (q (w 0xc401181c50056 0x4a011c0030002 0x3a4519402b83a2 0x162c2aa879316aa) (w 0x1ec36686230b0a 0x179c71f83230c06 0xbcc175802706ae 0xa5401581710026)) (q (w 0xc0008013001a 0x1bf4494400d8046 0x732015c033004e 0xc603d8335089a) (w 0x8c001802b0001 0x4c2f380308047 0x2394109402b86be 0xac013835f1222))))))))) (q (q (q (q (q (q (q (q (w 0x8c00680030002 0x123a018c8530003 0x5c42c4808f0f4a 0x108447689150aa2) (w 0x3cc0b68001084e 0x8c00680030062 0x7406288188003 0x4020880b0026)) (q (w 0x2062001c0011012 0x202c009801d0616 0x3600088090082 0x34000835d0fed) (w 0x12540c380188047 0x371c182827b082e 0x205c07a80250526 0x34011834d0002))) (q (q (w 0xe00088090006 0x2ffc55d83df0085 0x2b2006c0f5060a 0x1f6c044808303a6) (w 0x58c0b98229029a 0xeec105810f0176 0x314c18e839706be 0x1a7c0f9806105aa)) (q (w 0x6c3fc8a971006 0x202c013800d002a 0x191c40b801309a2 0x24a006c0010006) (w 0x153c10188031c2e 0x400180f5001a 0x205c0fa80bc801b 0x432386fd1016)))) (q (q (q (w 0x357400440158006 0xafc0008811100a 0x1bf440580151006 0x205c00688190096) (w 0x400185b70c8e 0x360fd81e48013 0x206200ac0130002 0x202c00a801b8dfa)) (q (w 0x90a00ac0010006 0xc8c1e08ba30a3a 0x26b460d8bdd009a 0x2044402835f0ff2) (w 0x244078275002a 0xc009800103ca 0x2600081928007 0x20240f2801f0005))) (q (q (w 0x2600080130012 0x4c000823d0005 0x1fdc70882e4802b 0xe5c2ab89c914a2) (w 0x7440c80090ff2 0x6ac25980010026 0x203400a88170006 0x2601380011012)) (q (w 0x24000802b03c9 0x402580130006 0xe03388588003 0x216c42886970a01) (w 0x41bc8c288013 0x12f434582f88027 0x5600080e106f2 0x3842a089690025))))) (q (q (q (q (w 0x4ac02240138002 0xb4406d82f6803f 0x2d2401080948047 0x1c1c881890772) (w 0x3f2010c6ad05fa 0x8a012c16f071e 0x91457d40238002 0x28bc2578c7b1706)) (q (w 0x3e417e80070f12 0xc600082c88057 0x482019c4ab017d 0xbc40468a03045a) (w 0x10410c403b8002 0x2e8c14b40478002 0x415b404d925a 0x1461c88112809f))) (q (q (w 0xbd2029c00105ed 0x417c40558002 0x18e00082fa80af 0x36a037c00101c1) (w 0x407140718002 0x1e600082d080eb 0x115a03dc0010599 0x44f640818002)) (q (w 0x21e00080f08107 0x1212044c0010905 0x40a0408f8002 0x26600084bc8127) (w 0x1d5204fc0010745 0x45b840a18002 0x2b60008b068147 0x1972057c0010961)))) (q (q (q (w 0x412340b38002 0x2ee000826a8173 0x163205ec0010a19 0x40a340bf8002) (w 0x32e000825a818b 0x9da067c0010bdd 0x42fd40d18002 0x35e000865881a7)) (q (w 0x45a06cc00108b1 0x405b40db8002 0x37e0008526816f 0x1a02070c0010499) (w 0x422340e38002 0x3ae000832081d3 0xe205ac0010169 0x40e040398002))) (q (q (w 0x236000808c81df 0x6ea078c00105e1 0x417640f78002 0x40e000810a81fb) (w 0xcda083c00104b9 0x409a410b8002 0x60008016821f 0x2afc1a9836304a9)) (q (w 0x302200bc5a9129a 0x2022007c00f0142 0x44603789b50966 0x1d8414585870559) (w 0x1d4c4e3863d0f1e 0xd440f0806d0eb6 0x155c4a48d1d04c2 0x8c43fb839113fe)))))) (q (q (q (q (q (w 0x20546e188110ff2 0x4446d880071006 0x8d2036c0270b6e 0x75406b8113860a) (w 0x14468e834d01ea 0x27fc2ab8949053a 0x20543fc87f70722 0x4446d8806d1006)) (q (w 0x1b7c569872c80a3 0x203c16d898a80db 0x155c40184b300a2 0x255c40b40518ff2) (w 0x202440187f900a2 0x2df446c40519016 0x84422411190b2 0x56a010c5bb00da))) (q (q (w 0x1b60038b7d11a6 0x26c40d85410179 0x444036884510a6 0x8601380b30042) (w 0x14401082791195 0x3342010c051056a 0x10c26481091976 0x1a8406287bd01b6)) (q (w 0x10a028c4b30dbe 0x37a036c0d70176 0xe40bc89710a2a 0x40c036834d02b6) (w 0x1ec02880b301e2 0x1322028c0270b76 0x2c4c0818515017e 0x14440288470166)))) (q (q (q (w 0x146013808d0966 0x1b603880750085 0x26e03a80ef00a5 0xf2028c0510041) (w 0xf62dd805111ba 0x10c038810901b1 0x1ec07881030136 0x11c48040518d42)) (q (w 0x18a010c021007a 0x35c021807501de 0xa9c05a8ac8807b 0x38a031c021008f) (w 0x1aa433e80d3021a 0xa9c11180b500de 0x88a038c0630042 0x840388063013a))) (q (q (w 0x84023890080c7 0x259c40b404780c6 0x1a9c01380b30106 0x11c12584d70a8a) (w 0x1bc54681650132 0x1fda031c0210966 0x9c059881716ae 0x8403186ff008e)) (q (w 0x1c6083821a80c7 0x1d634986a300f6 0x1ec075826900e1 0xcf407387ab119a) (w 0x1a8c25980e304fa 0x17403189130d26 0xa42038c0470042 0xac44168021036e))))) (q (q (q (q (w 0x1d2038c06300e2 0x1c446680eb04d2 0x860108063008e 0x11c48080b31011) (w 0x2052010c0270042 0x84023c81700ce 0x1c6622802080c7 0xf940108c4500c5)) (q (w 0x1e8c51a40758042 0x20f4052861905b2 0x2e7c1c586130c7a 0x153c2f08595129a) (w 0x9c402880d0d5a 0x3c403083148107 0x200c0f9869f00f6 0x18c40a8083101e))) (q (q (w 0xe2041c0750042 0x13440ef80998476 0x1f43308234813b 0x3d4049803d0dba) (w 0x1f436c803c8177 0xabc14d82350cd2 0x34418980f50176 0xf203ec0f101fa)) (q (w 0x3c40f581f10126 0x122428a807c807b 0x62442b89bd10f2 0x843488021007a) (w 0x1d404e894111ae 0x1b7c5b980210106 0x841f2834b00eb 0x1bfc05388d880fb)))) (q (q (q (w 0x1fa03ec07500fa 0xabc13e8449092a 0x1bc05c80e30112 0x1c403e407f804e) (w 0x19f433f807e80e3 0x1fe15380b504e6 0x153c36280a70d7a 0x1c403e80750042)) (q (w 0x5431b81ce80e3 0x4e013813f0026 0x13642e086e10145 0x12b44e38ca1067e) (w 0x1e4a00ac5950a9e 0x62465682a30b3e 0x5645098a2e80eb 0x1acc65080150386))) (q (q (w 0xccc4418cad00ea 0x38ac0fb82cf1762 0x249c49c88f90bce 0x9c0c4854f1282) (w 0x1d60c485a0802b 0x1f61ca838b0ead 0x1d40c4846d09a9 0x24d4187807500fa)) (q (w 0x1d4009883680eb 0xf94010801500ce 0x4e038802100c6 0x49a00acc451005) (w 0x1ab4052886f054a 0x23400a40638a9e 0x2014010819500c6 0x1d6009801580e2))))))) (q (q (q (q (q (q (w 0x840e2819500c5 0x4c03880750312 0x18e04481ce8027 0xbfa038c34b0025) (w 0x1c430380b707ca 0x54038c0130042 0x161400f83ba802b 0x1d740228584803f)) (q (w 0x64230801f0716 0x1bc4f181651432 0x1c35e88cf11a6 0x6241468c450d5a) (w 0x2da00cc0270a9e 0x8400c801f8c0e 0x4e0388013002a 0x249a00ac1df11ad))) (q (q (w 0x6601389250bda 0x29cc4388b5b0121 0x38ba038c0f90722 0x2b42009c0210026) (w 0x6b45858677095a 0xfba010c7150142 0x3b42578b83048a 0xc40e3407583ee)) (q (w 0x296c014802a80fb 0x104009402b81f2 0x22601389030107 0x22204ec5e50af5) (w 0x2022044c0270836 0x1ce2051c0130082 0x11c42ae801702c2 0x27fc55f894d1686)))) (q (q (q (w 0x1ab450c82cb072e 0x58409740178112 0x5c0aa80910606 0x259c1c886ad1432) (w 0x3c3ab40a58112 0x33c45d180171686 0x2243568a1902de 0x4c381890c801f)) (q (w 0x29442540178106 0x20c00b890711ba 0x28c007884a814b 0x20c00b80a5120e) (w 0x1ac14e8200801f 0x39c046811f077e 0x7cc18a83850632 0x5e03d80f10d3e))) (q (q (w 0x4c00787051215 0x2b040ef400f8106 0x3a035c4d1108a 0x872006c815001a) (w 0xe440a480910b82 0x3684044806b14e6 0x3c11d8003001e 0x12416b848c8007)) (q (w 0x2584183821d0b82 0x13440ef80f90722 0x224038800e8093 0x8ec01c804880d7) (w 0x28433b4049801e 0x32943ab84ad059e 0x58413882210e72 0x5c16588510b2a))))) (q (q (q (q (w 0xc4238853011a 0x1ab450c806b0476 0x1260248089001e 0x1c61e48cef108d) (w 0x3a006c0490019 0x4c38189410602 0x3a006c00d0093 0x3c04c808383ca)) (q (w 0x189c0d9870c8123 0x69c32081590f96 0x1641448673058a 0x305c6ff830708d6) (w 0x2bf410e8a731912 0x77c07c809d0722 0x134420f80830122 0x16600780890bce))) (q (q (w 0x20e006800f03f6 0x88465282cf0041 0x2242f3859502c2 0x1d6c3ab800f0d5a) (w 0x4842cf80308043 0x1d45d68a2f00e6 0x1d743ab878d0042 0x179c0fb807110a6)) (q (w 0x28ba010c00f0112 0x2eb43c6807500fa 0x1c60fb875d0eae 0x23471582cb0041) (w 0x22456086ad1432 0x20c001806b001e 0x842001c00d00b2 0x1c545d681ad005a)))) (q (q (q (w 0xc024400d8eb6 0x9c03180528007 0x4c3828002801f 0x4e05a88148007) (w 0x9c490802f109d 0x24a400e80190096 0x9c0038925119e 0x7440c40218006)) (q (w 0xc009802d9012 0xc49d87a88027 0x75407a81128093 0xa743a987cb0092) (w 0xd8406b8c350952 0x444a4834d06a2 0xc0a182eb0bc2 0x12e00182668023))) (q (q (w 0xc0e88db10021 0x4438182948023 0x8400980e90096 0x4640b80470006) (w 0x50a009c0030059 0x52016c0030186 0x1344033840b0252 0x250a008c011005a)) (q (w 0x460018011141e 0x742016c0131029 0x50c025c189063e 0x14001802d05d6) (w 0x9f405e40058006 0x4e403c847280b3 0x247c03680430992 0x3142598a5f00b2)))))) (q (q (q (q (q (w 0x242c34c86c50082 0x16dc2a580031286 0x1601380050022 0x1ce200dc01b1015) (w 0x18e28b8045020a 0x18c2c282a11069 0x1c9c2548b8f10aa 0x6a031c5e10b2a)) (q (w 0x6e00180050a3e 0x200a031c18b00c5 0x114154401b8036 0x18c03b87250e42) (w 0x2b416384af0c2a 0x2ff4254811f0052 0x3e42ca8189171e 0xad2031c5e103c6))) (q (q (w 0x4dc031802500d2 0x92031c003000e 0x35414b402595ba 0x36b459b83b70e4e) (w 0x16541b2817b1406 0x9440d85e10d8a 0x1c07c81e300c6 0x234c0f78844804b)) (q (w 0x1bf446d4063804a 0x9403188cd0006 0x1401080110036 0x6e2a68b668023) (w 0x2464010c81310ad 0x4446b89430dfa 0x1b5a002c003000a 0x14841b281c90c4a)))) (q (q (q (w 0xe342908365080e 0x4600d8bef0296 0x9640b80670025 0x10e021809f14fd) (w 0x7ac0f880b901b6 0x18440c869b062a 0xc03d80f10136 0x16dc2a5802500c7)) (q (w 0xc52035c027000a 0x3f401e869b025a 0x3c403d81b9121e 0x7c4070403d8006) (w 0x3c403d831901b2 0x1d600189450d36 0xf0422583891751 0xd3451085a50776))) (q (q (w 0x31c02980550346 0x1d4073811b0072 0x1784254803d00ce 0x1ac04680190b2a) (w 0x1403d80f100a2 0x1ec1d380c08033 0x10a01ec69b01e2 0x7c401d404380da)) (q (w 0x31c037806d1076 0x3c403d803f00a6 0x1a6c021403b8006 0x39c52e808e8087) (w 0x10c0f88319062a 0xec34d803d0172 0x152c04d80190d8a 0x234078807b0b6e))))) (q (q (q (q (w 0x66013806b000a 0x4b407b826d0101 0x7c418c831500b6 0x1ec04d80b90086) (w 0xee01e869b01e2 0x152c00280191286 0x1601380030b6e 0x4c001893d0115)) (q (w 0x206200cc00311b6 0xbc42d403d8006 0xc0338945127a 0x1c46d8019007a) (w 0x7440440198006 0x9f4065402f8032 0x89a021cc3f18a6 0x6401788030a3e))) (q (q (w 0xc175804a805f 0x12c37e82948097 0x6400e88cb005e 0xf9c61f404b8006) (w 0x151464884df03aa 0xcac16b80f900be 0x14e106884480a3 0x5446986fd119a)) (q (w 0x12c00e800500a2 0x16200cc02f0032 0x644a1890b14be 0x1b409c402f8006) (w 0x1bdc1fb891f179e 0xbc00184b31286 0x24bc4a1890b00ca 0x8400180050032)))) (q (q (q (w 0x250a017c01911ae 0x6401789190dfa 0x152c03140198006 0x18463a402f804e) (w 0x1ec012802f03e6 0xec499402581e2 0x5c01380030a96 0x5e00c8005004a)) (q (w 0x5c4a18001125d 0x600180050032 0x5ac06781ed0125 0xa9c139830503fe) (w 0x251405a802300ba 0x42002c0030002 0x1fc48e883b0562 0x236c49e80070e0a))) (q (q (w 0x24a401f80050d8a 0x2d41538ac9121e 0x1bec01380030002 0xc1c140058002) (w 0x1405380008023 0x13c01981508003 0x7541f38d0c800b 0x154408084df16ea)) (q (w 0x400987f91c2e 0x4e405803d102a 0x21545ee83230279 0x419c83530316) (w 0xc8c6568b54802f 0x4c401401997ba 0x62009c03d0df6 0xa3a00bc551002e)))))))) (q (q (q (q (q (q (w 0x340ea829f0726 0x3fc07d8671063a 0x118c26f84d901ce 0x5c364846908ce) (w 0xbf42a88ba317ba 0xa943fc800100f6 0x11c2f380610216 0xb440a880d1022)) (q (w 0x1a6c17e88051016 0x9c000803d0026 0x3407585ce801b 0x3601e80130d36) (w 0x1edc118868b001d 0x3e000806f009e 0x3600686fd0079 0x1c0401582a50ead))) (q (q (w 0x2cc07c81890e4e 0x216a009c0270002 0x24f40338945041a 0x9c00080030166) (w 0x3405880b2802f 0x6601380030002 0x236c00b801f1285 0x5e001800d0032)) (q (w 0x447e893d06e5 0x1a8c007883b0006 0x10448788db01f2 0x444a1400f8006) (w 0x2474006800f0023 0x1fd2007c003002e 0x1a4079816d000a 0xc020890f0946)))) (q (q (q (w 0x13442d40058002 0x20ec0a58a0304fe 0x23415281f7000a 0x243c47e893d01ba) (w 0x4400080030082 0x3400b891d001e 0x4c68840058006 0x18541f381d503ba)) (q (w 0xb1c2578b830152 0x2ff40fb8029015a 0x405980f90312 0x19c003800f804e) (w 0x9c00081370166 0xaac5e880ae8023 0x2e000800b1466 0x4446980530029))) (q (q (w 0x400e80b30d46 0x24e46664011804e 0x3c0fb80cd02f2 0x2cc07c818917fa) (w 0x254a007c0270002 0x7dc2a880371b9a 0x1c00740138002 0x3400280b300ce)) (q (w 0x212007c0270002 0x113c2ed84650a8e 0x20942f3817d012e 0x3c46988cf002a) (w 0x1a8c00380b30022 0x4002801d001a 0x1e00682b5004e 0x3e00080270165))))) (q (q (q (q (w 0x1400786fb0041 0x1437d88d7001a 0x140038253000e 0xa416780ac800f) (w 0x3cc007c551125a 0x46000818903ee 0x405981370072 0xd43d64015804e)) (q (w 0x8241028a050242 0x33d41c280951a9e 0x624152807b03aa 0x179c05980ed01ce) (w 0x1f4a00bc0270002 0x5c018804904b2 0x3b40c481f70952 0x4442785e710a6))) (q (q (w 0x5e01380010166 0x30fc34383fb0085 0x2600188510012 0x1c54107832f01c9) (w 0x15c03981a3198a 0x7e401880870242 0x19142f8800903aa 0x1f7c253801710a2)) (q (w 0x213c42985e70016 0x1bc0c481f700f6 0x1400a81370022 0x400680b301da) (w 0x176c2c54009804e 0x1d7439c80450017 0x165425486770d62 0x42f38615054a)))) (q (q (q (w 0x33dc28e800a802f 0x430a85e7002e 0x2ac5c18245109e 0x46c01480ad095e) (w 0x4400a800917de 0x34059818903ee 0x30040008027026e 0x9c000800d0166)) (q (w 0x179c25480488013 0x3cc42c400b8002 0x9c000800d0166 0x2c10385f8802b) (w 0xe2005c0010bce 0x32438c878d0026 0x20e457680150236 0x2cc033818903ee))) (q (q (w 0x4003800d0012 0x4440d4013804e 0x3405981790012 0x1c00980270002) (w 0x280c1a2814a8023 0x209c152852106b2 0x44476841f18c2 0x1c17e81890012)) (q (w 0x4001800d0166 0x1e0c0054009804e 0x12a43a9875d0f96 0x1c414f83668017) (w 0xa946558ba30016 0x4dc4268001001a 0xc5c470891505fa 0x1c0468911021e)))))) (q (q (q (w 0xc0008009052a 0x134426400b804e 0x2c4168a03053e 0xc5c04682a503ee) (w 0x2448a88e1052a 0x40018007001a 0x1e37d8a0e8007 0x23d40c481f7001d)) (q (w 0x2cc07980050df6 0x215c0138001001a 0x2600286fb026e 0x148400d84070f25) (w 0x2e2cf836517de 0x249447a893501da 0x40c486fb0166 0x324005400f804e))) (q (w 0x23d449a800f0236 0x1bec0c480b3124a 0x2441b80270002 0x14003800d0df6) (w 0x1400182530006 0x437e80048003 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u96 := (R u32 Z1606 32)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2727481 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3923 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,Z988,Z1811,(R u100 Z2687 100)⟩,⟨⟨(R u100 Z183 100),Z4005,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1132 21),(R u101 Z1997 101),(R u121 Z2939 121)⟩,⟨⟨Z531,Z4124,Z531,Z531⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2291 37),(R u128 Z3302 128)⟩,⟨Z792,(R Z1550 u96 96),Z2439,Z3639⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3943,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1022,(R u37 Z1876 37),Z2753⟩,⟨⟨Z402,Z4026,Z402,Z402⟩,Z1188,(R u120 Z2051 120),(R u121 Z3041 121)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4142,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,Z1424,Z2345,Z3353⟩,⟨(R u85 (R u65 Z875 65) 85),Z1573,(R (R Z2562 u58 58) u178 178),Z3692⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3963 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1049 21),(R u37 Z1906 37),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z449 65),Z4047,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1242 57),(R u106 Z2150 106),(R u121 Z3150 121)⟩,⟨⟨(R Z697 u142 142),Z4165,(R Z697 u142 142),(R Z697 u142 142)⟩,(R u85 Z1484 85),(R u106 Z2374 106),Z3489⟩,⟨Z923,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2613,Z3811⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3983,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1078 21),Z1958,(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u106 Z504 106),Z4085,(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2196 u59 59) u171 171),Z3231⟩,⟨(R Z749 u143 143),(R u32 Z1514 32),Z2400,Z3546⟩,⟨Z954,(R u100 Z1754 100),Z2649,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3930 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,Z995,(R u100 Z1848 100),(R u120 Z2691 120)⟩,⟨⟨Z287,Z4011,Z287,Z287⟩,(R u21 Z1142 21),Z2011,(R u121 Z2943 121)⟩,⟨⟨Z554,Z4128,Z554,Z554⟩,Z1369,(R u101 Z2311 101),Z3317⟩,⟨(R u32 Z796 32),(R u32 Z1556 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3948,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1029,(R u37 Z1882 37),(R Z2775 u56 56)⟩,⟨⟨(R u1 Z408 1),Z4031,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1196 32),(R u120 Z2057 120),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R Z643 u5 5),Z4147,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1443 u76 76) u96 96),(R Z2354 u42 42),Z3384⟩,⟨Z897,(R (R Z1602 u79 79) u96 96),(R (R Z2567 u58 58) u178 178),Z3703⟩⟩,⟨⟨⟨Z88,(R Z3968 u79 79),Z88,Z88⟩,(R u85 Z1060 85),(R u37 Z1910 37),(R u120 Z2839 120)⟩,⟨⟨Z460,Z4052,Z460,Z460⟩,(R u57 Z1254 57),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3167⟩,⟨Z717,(R u85 Z1493 85),Z2385,Z3500⟩,⟨Z929,(R u37 (R u1 Z1677 1) 37),Z2630,Z3818⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3989,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1085 21),(R u37 Z1962 37),(R u120 Z2908 120)⟩,⟨⟨Z513,Z4089,Z513,Z513⟩,Z1316,(R Z2217 u108 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u32 Z780 32),Z1519,Z2408,Z3560⟩,⟨Z962,Z1782,(R u120 Z2674 120),Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3934 u76 76),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1013 u28 28) u148 148),(R (R u100 Z1866 100) u108 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z323 u5 5),Z4015,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1156 85),(R (R Z2036 u36 36) u56 56),(R u121 Z3027 121)⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4133,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,Z1384,(R u101 Z2320 101),Z3322⟩,⟨Z830,(R u32 Z1560 32),(R Z2483 u108 108),Z3663⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3954,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1038,(R u101 Z1891 101),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z420 1),Z4036,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u120 Z1218 120),(R Z2086 u42 42),(R u57 Z3112 57)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4152,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,(R u21 Z1449 21),(R u106 Z2362 106),Z3422⟩,⟨Z901,(R u32 Z1609 32),(R Z2591 u122 122),Z3747⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3974 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1065 85),(R Z1931 u166 166),Z2858⟩,⟨⟨Z473,Z4058,Z473,Z473⟩,(R u121 Z1271 121),Z2170,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z723,(R u32 Z1503 32),Z2389,Z3506⟩,⟨Z933,(R u101 (R u65 Z1703 65) 101),Z2640,Z3824⟩⟩,⟨⟨⟨Z152,Z3997,Z152,Z152⟩,(R u85 Z1108 85),(R u37 Z1972 37),(R u57 Z2926 57)⟩,⟨⟨Z518,Z4093,Z518,Z518⟩,Z1331,(R Z2221 u108 108),Z3257⟩,⟨Z784,Z1533,Z2414,Z3608⟩,⟨Z970,(R u100 Z1796 100),(R u120 (R u100 Z2679 100) 120),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3939 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1017,(R (R u100 Z1870 100) u108 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z378 u136 136),Z4020,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u85 Z1168 85),(R u120 Z2047 120),(R u121 Z3037 121)⟩,⟨⟨(R (R Z586 u28 28) u140 140),Z4138,(R (R Z586 u28 28) u140 140),(R (R Z586 u28 28) u140 140)⟩,Z1391,Z2333,Z3327⟩,⟨(R u21 (R u1 Z849 1) 21),Z1566,Z2537,Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3959,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1044 21),(R u101 Z1898 101),Z2804⟩,⟨⟨(R u65 Z441 65),Z4042,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1227 120),(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨⟨Z690,Z4158,Z690,Z690⟩,(R u21 Z1462 21),(R u106 Z2368 106),Z3428⟩,⟨Z906,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2600,Z3753⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3979 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1073 85),(R u101 Z1937 101),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u106 Z492 106),Z4063,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1282,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 Z3199 128)⟩,⟨Z743,Z1510,Z2394,Z3522⟩,⟨Z943,(R u106 (R u100 Z1749 100) 106),Z2644,Z3868⟩⟩,⟨⟨⟨Z173,Z4001,Z173,Z173⟩,(R u85 Z1112 85),(R u101 Z1986 101),(R u121 Z2935 121)⟩,⟨⟨Z522,Z4099,Z522,Z522⟩,(R Z1339 u122 122),(R u37 Z2281 37),(R u128 Z3293 128)⟩,⟨Z788,Z1545,Z2429,Z3632⟩,⟨Z980,(R u100 Z1800 100),(R u100 Z2683 100),(R (R Z3919 u76 76) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3924 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,Z989,Z1817,Z2688⟩,⟨⟨(R u100 Z186 100),Z4006,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1133 21),(R u101 Z1998 101),(R u121 Z2940 121)⟩,⟨⟨Z532,Z4125,Z532,Z532⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2299 u173 173),(R u128 (R u120 Z3304 120) 128)⟩,⟨(R u32 Z793 32),(R Z1552 u96 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3944,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,(R u37 Z1878 37),Z2770⟩,⟨⟨Z403,Z4027,Z403,Z403⟩,(R u32 Z1190 32),(R u120 (R u100 Z2054 100) 120),Z3052⟩,⟨⟨Z618,Z4143,Z618,Z618⟩,Z1429,Z2349,Z3357⟩,⟨Z883,Z1579,(R (R Z2563 u58 58) u178 178),Z3694⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3964 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1052 21),(R u37 Z1907 37),(R Z2830 u56 56)⟩,⟨⟨(R u65 Z450 65),Z4048,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1245 57),(R u106 Z2152 106),Z3155⟩,⟨⟨Z698,Z4166,Z698,Z698⟩,(R u85 Z1487 85),Z2379,Z3491⟩,⟨Z924,Z1659,(R (R Z2615 u59 59) u179 179),Z3813⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3984,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1080 21),(R u37 Z1959 37),(R u120 Z2901 120)⟩,⟨⟨(R u106 Z505 106),Z4086,(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2213,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z777,(R u32 Z1515 32),Z2401,Z3553⟩,⟨Z956,(R u106 Z1755 106),Z2651,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3931 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1001,(R u100 Z1851 100),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R Z295 u69 69),Z4012,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u21 Z1143 21),Z2020,(R u121 Z2944 121)⟩,⟨⟨Z558,Z4130,Z558,Z558⟩,Z1372,(R u101 Z2313 101),Z3318⟩,⟨(R u32 Z797 32),(R u32 Z1557 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3951,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1032,(R u37 (R Z1888 u5 5) 37),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z414 1),Z4032,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u32 Z1199 32),Z2064,Z3105⟩,⟨⟨(R Z644 u5 5),Z4148,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R Z1445 u76 76) u96 96),(R Z2355 u42 42),Z3412⟩,⟨Z898,(R (R Z1603 u79 79) u96 96),Z2586,Z3742⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3971 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1061 85),(R u37 Z1911 37),(R u120 Z2842 120)⟩,⟨⟨Z462,Z4055,Z462,Z462⟩,Z1256,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3168⟩,⟨Z718,Z1496,Z2386,Z3501⟩,⟨Z930,(R u37 (R u1 Z1678 1) 37),Z2632,Z3820⟩⟩,⟨⟨⟨Z141,Z3990,Z141,Z141⟩,(R u85 Z1103 85),(R u37 Z1969 37),(R u57 Z2923 57)⟩,⟨⟨Z515,Z4090,Z515,Z515⟩,Z1317,(R Z2218 u108 108),(R u128 Z3239 128)⟩,⟨Z781,Z1520,Z2409,Z3598⟩,⟨Z967,Z1785,Z2675,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3935 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1014 u28 28) u148 148),(R u100 Z1867 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4016,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1157 85),(R u100 Z2042 100),(R u121 Z3028 121)⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4134,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,Z1388,Z2325,Z3323⟩,⟨(R u21 (R u1 Z836 1) 21),(R u32 Z1561 32),Z2488,Z3665⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3955,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1039,(R u101 Z1894 101),(R u120 Z2792 120)⟩,⟨⟨(R u65 Z434 65),Z4037,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1220,(R u121 (R u106 Z2093 106) 121),(R u57 Z3117 57)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4153,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R u21 Z1455 21),Z2365,Z3424⟩,⟨Z902,(R u32 Z1614 32),(R Z2592 u122 122),Z3749⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3975 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1066 85),(R u101 Z1932 101),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R Z481 u42 42),Z4059,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u121 Z1274 121),Z2181,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z730,(R u32 Z1504 32),Z2390,Z3517⟩,⟨Z934,(R u101 (R u65 Z1704 65) 101),Z2641,Z3825⟩⟩,⟨⟨⟨Z155,Z3998,Z155,Z155⟩,(R u85 Z1109 85),(R u37 Z1974 37),(R u57 Z2927 57)⟩,⟨⟨Z519,Z4094,Z519,Z519⟩,(R Z1336 u122 122),Z2222,Z3263⟩,⟨(R u32 Z785 32),Z1536,Z2416,Z3610⟩,⟨Z971,(R u100 Z1797 100),(R u120 Z2680 120),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3940 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1018,(R u37 Z1873 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z379 u136 136),Z4021,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u85 Z1170 85),(R u100 Z2048 100),(R u121 Z3038 121)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4139,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,Z1392,Z2339,Z3328⟩,⟨(R u85 (R u65 Z862 65) 85),Z1569,Z2541,Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3960,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1045 21),(R u101 Z1901 101),Z2806⟩,⟨⟨(R u65 Z443 65),Z4043,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1229 u96 96),(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨⟨(R Z692 u142 142),Z4159,(R Z692 u142 142),(R Z692 u142 142)⟩,(R u85 Z1475 85),Z2371,Z3446⟩,⟨Z920,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2604,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3980 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1938 101),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R u106 Z495 106),Z4064,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1288,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u128 Z3200 128)⟩,⟨(R Z745 u143 143),(R u32 Z1511 32),Z2395,Z3524⟩,⟨Z944,(R u100 Z1750 100),Z2645,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4002,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1128,(R u101 Z1987 101),(R u121 Z2936 121)⟩,⟨⟨Z525,Z4100,Z525,Z525⟩,(R Z1340 u122 122),(R u37 Z2284 37),(R u128 (R u120 Z3295 120) 128)⟩,⟨(R u32 Z789 32),Z1546,(R Z2430 u79 79),Z3633⟩,⟨Z982,(R u100 Z1801 100),(R u120 Z2684 120),(R Z3920 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3926 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,Z990,(R u100 Z1845 100),(R u100 Z2689 100)⟩,⟨⟨(R Z188 u76 76),Z4007,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u21 Z1140 21),(R u101 Z1999 101),(R u121 Z2941 121)⟩,⟨⟨Z533,Z4126,Z533,Z533⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2304 101),(R u128 (R u120 Z3307 120) 128)⟩,⟨(R u32 Z794 32),Z1553,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3642⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3945,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1026,(R u37 Z1879 37),Z2771⟩,⟨⟨Z405,Z4028,Z405,Z405⟩,(R u32 Z1193 32),(R u100 Z2055 100),(R u128 Z3085 128)⟩,⟨⟨Z621,Z4145,Z621,Z621⟩,Z1435,(R Z2351 u42 42),Z3359⟩,⟨Z894,Z1592,(R (R Z2565 u58 58) u178 178),Z3696⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3965 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1057 21),(R u37 Z1908 37),(R u120 Z2837 120)⟩,⟨⟨Z455,Z4049,Z455,Z455⟩,(R u57 Z1248 57),(R u106 Z2161 106),Z3158⟩,⟨⟨Z707,Z4167,Z707,Z707⟩,(R u85 Z1488 85),Z2382,Z3495⟩,⟨Z925,(R u37 (R u1 Z1666 1) 37),(R (R Z2616 u59 59) u179 179),Z3816⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3985,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1081 21),(R u37 Z1960 37),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R Z506 u76 76),Z4087,(R Z506 u76 76),(R Z506 u76 76)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2214,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z778,(R u32 Z1516 32),Z2404,Z3557⟩,⟨Z957,(R u106 Z1758 106),Z2656,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3932 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1008,(R u100 Z1857 100),(R u100 Z2693 100)⟩,⟨⟨(R Z298 u69 69),Z4013,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1144 21),Z2026,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4131,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,Z1373,(R u101 Z2316 101),Z3319⟩,⟨Z818,(R u32 Z1558 32),(R u128 Z2475 128),Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3952,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1036,(R u101 Z1889 101),(R Z2777 u56 56)⟩,⟨⟨(R u1 Z415 1),Z4033,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1205 u56 56),(R u57 Z2076 57),(R u57 Z3106 57)⟩,⟨⟨Z651,Z4149,Z651,Z651⟩,(R (R Z1446 u76 76) u96 96),(R u106 Z2356 106),Z3417⟩,⟨Z899,(R (R Z1604 u79 79) u96 96),(R Z2588 u122 122),Z3745⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3972 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1062 85),(R u37 Z1913 37),Z2849⟩,⟨⟨Z470,Z4056,Z470,Z470⟩,(R u121 Z1265 121),(R (R u106 Z2168 106) u122 122),Z3178⟩,⟨Z719,Z1500,Z2387,Z3503⟩,⟨Z931,(R u101 (R u65 Z1692 65) 101),Z2636,Z3821⟩⟩,⟨⟨⟨Z146,Z3991,Z146,Z146⟩,(R u85 Z1104 85),(R u37 Z1970 37),(R u57 Z2924 57)⟩,⟨⟨Z516,Z4091,Z516,Z516⟩,Z1325,(R Z2219 u108 108),(R u128 Z3241 128)⟩,⟨Z782,Z1525,Z2411,Z3602⟩,⟨Z968,(R Z1787 u36 36),(R u100 Z2676 100),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3937 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1015 u28 28) u148 148),(R (R u100 Z1868 100) u108 108),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z353,Z4017,Z353,Z353⟩,(R u85 Z1166 85),(R u120 (R u100 Z2043 100) 120),(R u121 Z3029 121)⟩,⟨⟨Z566,Z4135,Z566,Z566⟩,Z1389,Z2329,Z3325⟩,⟨(R u21 (R u1 Z842 1) 21),(R u32 Z1562 32),(R u57 Z2490 57),Z3666⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3956,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1040,(R u101 Z1895 101),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z437 65),Z4040,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1221 120),(R u121 (R u106 Z2096 106) 121),(R u57 Z3118 57)⟩,⟨⟨(R Z669 u69 69),Z4156,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1456 21),(R u106 Z2366 106),Z3425⟩,⟨Z903,(R u32 Z1620 32),(R Z2593 u122 122),Z3750⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3976 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1068 85),(R u101 Z1933 101),(R u120 Z2888 120)⟩,⟨⟨(R Z484 u42 42),Z4060,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u121 Z1277 121),Z2185,(R (R Z3183 u58 58) u190 190)⟩,⟨Z731,Z1506,Z2391,Z3519⟩,⟨Z936,Z1712,Z2642,Z3854⟩⟩,⟨⟨⟨Z158,Z3999,Z158,Z158⟩,(R u85 Z1110 85),(R Z1983 u167 167),(R u57 Z2928 57)⟩,⟨⟨Z520,Z4097,Z520,Z520⟩,(R Z1337 u122 122),Z2276,(R u128 Z3291 128)⟩,⟨Z786,Z1543,Z2420,Z3612⟩,⟨Z972,(R u100 Z1798 100),(R u100 Z2681 100),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3941,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1020,(R u37 Z1874 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z396,Z4024,Z396,Z396⟩,Z1182,(R u120 (R u100 Z2049 100) 120),(R u121 Z3039 121)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4140,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,Z1393,Z2343,Z3351⟩,⟨(R u85 (R u65 Z868 65) 85),Z1571,Z2548,Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3961 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1046 21),(R u101 (R Z1904 u69 69) 101),Z2823⟩,⟨⟨(R u65 Z446 65),Z4044,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1235,(R u121 Z2109 121),(R u121 Z3143 121)⟩,⟨⟨(R Z693 u142 142),Z4160,(R Z693 u142 142),(R Z693 u142 142)⟩,(R u85 Z1481 85),(R u106 Z2372 106),Z3447⟩,⟨Z921,(R (R (R u32 Z1630 32) u64 64) u160 160),Z2606,Z3757⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3981,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1076,(R u101 Z1939 101),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z502,Z4083,Z502,Z502⟩,Z1296,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3209 u122 122)⟩,⟨(R Z746 u143 143),(R u32 Z1512 32),Z2398,Z3525⟩,⟨Z945,(R u106 (R u100 Z1752 100) 106),Z2646,Z3896⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4003,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1130 21),(R u101 Z1995 101),(R u121 Z2937 121)⟩,⟨⟨Z528,Z4101,Z528,Z528⟩,Z1341,(R u37 Z2287 37),(R u128 (R u120 Z3298 120) 128)⟩,⟨Z790,(R Z1548 u96 96),(R Z2432 u79 79),Z3635⟩,⟨Z983,Z1808,(R u120 (R u100 Z2685 100) 120),(R Z3921 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3927 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,Z992,(R u100 Z1847 100),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R Z270 u5 5),Z4008,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1141 21),Z2009,(R u121 Z2942 121)⟩,⟨⟨Z538,Z4127,Z538,Z538⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2310 101),(R u128 (R Z3313 u96 96) 128)⟩,⟨Z795,(R u32 Z1554 32),(R (R Z2459 u64 64) u176 176),Z3644⟩⟩,⟨⟨⟨Z35,Z3947,Z35,Z35⟩,Z1027,(R u37 Z1880 37),Z2772⟩,⟨⟨Z406,Z4029,Z406,Z406⟩,Z1194,(R u120 (R u100 Z2056 100) 120),(R u128 Z3096 128)⟩,⟨⟨Z622,Z4146,Z622,Z622⟩,(R (R Z1441 u76 76) u96 96),(R Z2352 u42 42),Z3380⟩,⟨Z896,Z1597,(R (R Z2566 u58 58) u178 178),Z3697⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3967 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1909 37),(R u120 Z2838 120)⟩,⟨⟨Z459,Z4051,Z459,Z459⟩,(R u57 Z1251 57),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3166⟩,⟨Z713,(R u85 Z1490 85),Z2383,Z3498⟩,⟨Z927,(R u37 (R u1 Z1672 1) 37),(R (R Z2618 u59 59) u179 179),Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3986,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1083 21),(R u37 Z1961 37),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z512,Z4088,Z512,Z512⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2215,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z779,Z1518,Z2406,Z3559⟩,⟨Z959,Z1765,Z2662,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3933 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1011 u28 28) u148 148),(R (R u100 Z1865 100) u108 108),Z2700⟩,⟨⟨Z305,Z4014,Z305,Z305⟩,(R Z1154 u151 151),(R (R Z2034 u36 36) u56 56),(R u121 Z3026 121)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4132,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,Z1375,(R u101 Z2317 101),Z3321⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),(R u32 Z1559 32),(R u128 Z2477 128),Z3661⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3953,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1037,(R u101 Z1890 101),(R u120 Z2790 120)⟩,⟨⟨(R u1 Z417 1),Z4034,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1215 120),(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4151,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1447,(R u106 Z2361 106),Z3418⟩,⟨Z900,(R u32 Z1608 32),(R Z2589 u122 122),Z3746⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3973 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1064 85),(R u37 Z1914 37),Z2850⟩,⟨⟨Z471,Z4057,Z471,Z471⟩,(R u121 Z1268 121),(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z722,(R u32 Z1501 32),Z2388,Z3505⟩,⟨Z932,(R u101 (R u65 Z1698 65) 101),Z2639,Z3823⟩⟩,⟨⟨⟨Z149,Z3992,Z149,Z149⟩,(R u85 Z1107 85),(R u37 Z1971 37),(R u57 Z2925 57)⟩,⟨⟨Z517,Z4092,Z517,Z517⟩,Z1328,(R Z2220 u108 108),(R u128 Z3242 128)⟩,⟨(R u32 Z783 32),Z1532,Z2413,Z3603⟩,⟨Z969,(R Z1788 u36 36),(R u120 Z2678 120),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3938 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1016,(R (R u100 Z1869 100) u108 108),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z359,Z4018,Z359,Z359⟩,(R u85 Z1167 85),(R u120 Z2045 120),(R u121 Z3036 121)⟩,⟨⟨Z567,Z4136,Z567,Z567⟩,Z1390,Z2332,Z3326⟩,⟨(R u21 (R u1 Z847 1) 21),(R u32 Z1563 32),(R u121 Z2516 121),Z3668⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3958,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1041,(R u101 Z1896 101),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z440 65),Z4041,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z1224 120),(R u121 (R u106 Z2100 106) 121),(R u121 Z3132 121)⟩,⟨⟨Z671,Z4157,Z671,Z671⟩,(R u21 Z1458 21),(R u106 Z2367 106),Z3427⟩,⟨Z904,(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2594,Z3752⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3978 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1069 85),(R u101 Z1936 101),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨Z491,Z4062,Z491,Z491⟩,(R u121 Z1280 121),Z2188,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z734,Z1507,Z2392,Z3521⟩,⟨Z941,(R (R Z1734 u36 36) u42 42),Z2643,Z3866⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4000,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1111 85),(R u101 Z1985 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z521,Z4098,Z521,Z521⟩,(R Z1338 u122 122),(R u37 Z2278 37),(R u128 (R u120 Z3292 120) 128)⟩,⟨(R u32 Z787 32),Z1544,Z2425,Z3613⟩,⟨Z979,(R u100 Z1799 100),Z2682,(R Z3918 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3942,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1021,(R u37 Z1875 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z400,Z4025,Z400,Z400⟩,(R u32 Z1187 32),(R u100 Z2050 100),(R u121 Z3040 121)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4141,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1422,Z2344,Z3352⟩,⟨(R u85 (R u65 Z873 65) 85),Z1572,Z2553,Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3962 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1048 21),Z1905,Z2824⟩,⟨⟨(R u65 Z447 65),Z4045,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1239 57),(R u106 Z2148 106),(R u121 Z3144 121)⟩,⟨⟨(R Z694 u142 142),Z4161,(R Z694 u142 142),(R Z694 u142 142)⟩,(R u85 Z1482 85),(R u106 Z2373 106),Z3488⟩,⟨Z922,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2607,Z3810⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3982,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1077 21),(R u101 Z1941 101),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u106 Z503 106),Z4084,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1305,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3211⟩,⟨(R Z748 u143 143),(R u32 Z1513 32),Z2399,Z3545⟩,⟨Z946,(R u106 (R u100 Z1753 100) 106),Z2647,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4004,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R u121 Z2938 121)⟩,⟨⟨Z530,Z4102,Z530,Z530⟩,Z1358,(R u37 Z2290 37),(R u128 (R u120 Z3301 120) 128)⟩,⟨(R u32 Z791 32),(R Z1549 u96 96),Z2435,Z3637⟩,⟨Z985,Z1809,(R u120 Z2686 120),(R Z3922 u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
