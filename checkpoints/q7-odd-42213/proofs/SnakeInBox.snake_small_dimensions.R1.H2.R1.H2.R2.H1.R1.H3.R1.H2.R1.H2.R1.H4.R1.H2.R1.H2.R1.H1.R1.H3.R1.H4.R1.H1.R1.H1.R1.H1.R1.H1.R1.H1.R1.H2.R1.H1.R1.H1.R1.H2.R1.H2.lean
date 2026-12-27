import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2752404 : Store4 := (node (node (node (node (node (lf 155653) (lf 34638307680279) (lf 68725987057693) (lf 3227973)) (node (lf 1543675923) (lf 175926223011888) (lf 1108012517094375590) (lf 3244399)) (node (lf 303139) (lf 7969930299079227113608) (lf 1728691) (lf 1335403)) (node (lf 1532067) (lf 14698586323) (lf 3350935) (lf 786499))) (node (node (lf 2483200005) (lf 4228341787) (lf 69825498701911) (lf 3293515)) (node (lf 46732801187861) (lf 55531042021381) (lf 68726792429613) (lf 3441021)) (node (lf 88253503491431971867082756) (lf 1053962173398220994) (lf 2040024) (lf 126455112319016)) (node (lf 3288719399) (lf 972894631594852500) (lf 3211543) (lf 13422649416))) (node (node (lf 10134560903) (lf 68723839311925) (lf 193520556818512) (lf 3391835)) (node (lf 1237139) (lf 1630279) (lf 17114718439) (lf 11274616860)) (node (lf 56628540203047) (lf 15906611405) (lf 68727732019293) (lf 16644472884)) (node (lf 35737416605713) (lf 119311441764553) (lf 3408169) (lf 15772336214))) (node (node (lf 11342520455) (lf 69823216705591) (lf 129757741859012) (lf 3391845)) (node (lf 14563844233) (lf 127008023044231) (lf 1007715) (lf 12214255651)) (node (lf 22542605918217) (lf 53331750395977) (lf 14093884496544365527102) (lf 13422362688)) (node (lf 1482805) (lf 16846151899) (lf 3522869) (lf 16644882534)))) (node (node (node (lf 1335429) (lf 1396149973036711958) (lf 68725718491165) (lf 3211591)) (node (lf 10403094675) (lf 811075) (lf 57731273269289) (lf 3359091)) (node (lf 1351843) (lf 972891882211803272) (lf 16712130775) (lf 16912769148)) (node (lf 7315267629) (lf 14698569875) (lf 3514795) (lf 15436636262))) (node (node (lf 13221568645) (lf 12685107355) (lf 12913288357932669026382) (lf 3375445)) (node (lf 12147925139) (lf 117111747322053) (lf 15906676941) (lf 3383707)) (node (lf 125905692598437) (lf 7315529805) (lf 8389615675) (lf 139649252048936)) (node (lf 7449468967) (lf 52232641372183) (lf 3277083) (lf 117661971955796))) (node (node (lf 11208417415) (lf 68723570810925) (lf 106993846205060452603936802) (lf 3211615)) (node (lf 1499287) (lf 47833655336967) (lf 17114718383) (lf 13422362652)) (node (lf 100617059377319) (lf 7449747535) (lf 1711436585126035516) (lf 13087719478)) (node (lf 1466419) (lf 16711885015) (lf 3522857) (lf 15301640288))) (node (node (lf 13490004101) (lf 140200551866551) (lf 129757741613220) (lf 3539301)) (node (lf 1270064576834265106) (lf 1646665) (lf 811059) (lf 1335363)) (node (lf 10920940888539839889416) (lf 12396576851988690042896) (lf 1148555359906676926) (lf 15301640256)) (node (lf 1387141674136125476) (lf 1810525) (lf 3473719) (lf 2031851)))) (node (node (node (lf 1335443) (lf 855784546461073558) (lf 121510666338508) (lf 3408201)) (node (lf 14161207443) (lf 1859779) (lf 876643) (lf 3449251)) (node (lf 1351717) (lf 1695949) (lf 17114783927) (lf 100066832859176)) (node (lf 7315234829) (lf 12544200348022960848916) (lf 3211529) (lf 16913031292))) (node (node (lf 7231862348606289805445) (lf 1548349) (lf 140202699579599) (lf 3490133)) (node (lf 14295408773) (lf 117111478853765) (lf 15906480301) (lf 3539327)) (node (lf 125906229502117) (lf 7315628109) (lf 114248139091603012690067514) (lf 13087703092)) (node (lf 16040468655) (lf 1540282755446259734) (lf 3522845) (lf 14227955796))) (node (node (lf 1122313) (lf 139100905971885) (lf 59930162520133) (lf 3440993)) (node (lf 14429905047) (lf 118211393167559) (lf 9372022478413690945710) (lf 15301640220)) (node (lf 127005875314855) (lf 7449862223) (lf 139104999932092) (lf 12214599734)) (node (lf 3691405331) (lf 16711885001) (lf 3309867) (lf 16912449632))) (node (node (lf 42333143965709) (lf 17114325175) (lf 61029808136231) (lf 3457383)) (node (lf 33537051025429) (lf 57729796874309) (lf 2023651) (lf 14228414548)) (node (lf 792726454291169416) (lf 1728595) (lf 3187075) (lf 16912449600)) (node (lf 1387141674136010772) (lf 68725718605909) (lf 3350935) (lf 17047683198)))) (node (node (node (lf 1409359877) (lf 1107989974220062870) (lf 1826911) (lf 3162443)) (node (lf 46731190509587) (lf 55531042054213) (lf 1925347) (lf 3309947)) (node (lf 55528894308389) (lf 1695939) (lf 16712122584) (lf 116559507521576)) (node (lf 12684992677) (lf 1531274456545656852) (lf 3522835) (lf 117661166649416))) (node (node (lf 4764803079) (lf 68723570860085) (lf 1585320401457348688) (lf 3424599)) (node (lf 47832446984211) (lf 125908377182341) (lf 69826438291535) (lf 786448)) (node (lf 1368103) (lf 14832771277) (lf 17114816731) (lf 12080382004)) (node (lf 1450033) (lf 9076798002144061571222) (lf 3326245) (lf 139652204838996))) (node (node (lf 40134925950981) (lf 69823350956091) (lf 13134568226422340206660) (lf 3228003)) (node (lf 14429905047) (lf 118210990497927) (lf 130857723101360) (lf 16912449564)) (node (lf 6715398561535624495238) (lf 16040845519) (lf 1720444884832075870) (lf 16644489270)) (node (lf 12148170899) (lf 104576584825608357357961242) (lf 3391797) (lf 16644866148))) (node (node (lf 11745222791) (lf 1441187619047702576) (lf 13208364209916567142438) (lf 3244397)) (node (lf 1564827) (lf 12101532530700077023240) (lf 2056403) (lf 1335392)) (node (lf 385069) (lf 6107619411) (lf 3260675) (lf 14227767363)) (node (lf 99517749035156) (lf 68725987057749) (lf 3506497) (lf 99517749035156))))) (node (node (node (node (lf 9518817198302440767492) (lf 30239992635415) (lf 68725718556749) (lf 3260741)) (node (lf 1812111379) (lf 565315) (lf 1108016365720617126) (lf 3285391)) (node (lf 319523) (lf 936859236700815496) (lf 1126035161941164210) (lf 1925283)) (node (lf 1053944579064430754) (lf 14295916691) (lf 3416479) (lf 1597536))) (node (node (lf 4630683653) (lf 8254906427) (lf 69825498701903) (lf 3342667)) (node (lf 46732801122309) (lf 97926090784102505085681668) (lf 13429720636300764741676) (lf 3506557)) (node (lf 88255274378863047984037892) (lf 1679437) (lf 2056315) (lf 11275165736)) (node (lf 4228259887) (lf 990909030104334484) (lf 3277079) (lf 16644636744))) (node (node (lf 11208302727) (lf 35738221912093) (lf 193520556802128) (lf 3490139)) (node (lf 12282159251) (lf 47834058006599) (lf 16040911055) (lf 12080021532)) (node (lf 56628540137479) (lf 1695823) (lf 1711436586065690716) (lf 138550545711156)) (node (lf 35737416572945) (lf 136903762043093) (lf 3424553) (lf 16644751446))) (node (node (lf 13490004103) (lf 69823216672815) (lf 129757741858980) (lf 3424613)) (node (lf 118757323341960) (lf 7896134315035445444742) (lf 1007699) (lf 12215148598)) (node (lf 26940786647049) (lf 44535388905489) (lf 1148555360443678942) (lf 14227767360)) (node (lf 33538661834773) (lf 14967070875) (lf 3359031) (lf 138553901154406)))) (node (node (node (lf 1597573) (lf 1396146124410372118) (lf 105181121531399715726917660) (lf 3227975)) (node (lf 12013707411) (lf 1614019) (lf 57731139051561) (lf 3391859)) (node (lf 1368227) (lf 647245) (lf 16712130743) (lf 17046683683)) (node (lf 3020201997) (lf 1744981) (lf 3547567) (lf 2031683))) (node (node (lf 11074183301) (lf 16845873339) (lf 140202699612375) (lf 3391829)) (node (lf 14295408787) (lf 125907840344261) (lf 15906676909) (lf 3408255)) (node (lf 99517145063557) (lf 5436448781) (lf 8523833435) (lf 100067638165556)) (node (lf 7449600047) (lf 1540282755446358086) (lf 3293467) (lf 14227865684))) (node (node (lf 13355901063) (lf 68723570810909) (lf 15504023779) (lf 3318163)) (node (lf 1761431) (lf 56630687948871) (lf 16040714415) (lf 14227767324)) (node (lf 96218610196615) (lf 6375989319) (lf 139104127525053) (lf 109963377180726)) (node (lf 3691421747) (lf 136903762026697) (lf 3162411) (lf 15435874400))) (node (node (lf 13490266249) (lf 17114325179) (lf 1892455) (lf 3359079)) (node (lf 12550627475) (lf 57729259987013) (lf 679987) (lf 1597603)) (node (lf 10920940892388331929608) (lf 14027448521) (lf 1148553160883421374) (lf 15435874368)) (node (lf 1387141674136125460) (lf 53332555817045) (lf 3506487) (lf 16912449643)))) (node (node (node (lf 1597587) (lf 1107989974220161190) (lf 138553297944788) (lf 3424585)) (node (lf 7748434236364146507923) (lf 1613893) (lf 1007723) (lf 3187075)) (node (lf 29140078370853) (lf 1679555) (lf 16577781975) (lf 11274813480)) (node (lf 11879686309) (lf 1531274456545771540) (lf 3178765) (lf 17046683715))) (node (node (lf 1105927) (lf 35738222026805) (lf 14967038159) (lf 3539285)) (node (lf 14295670933) (lf 125907571875973) (lf 139104127590605) (lf 548880)) (node (lf 125906229436549) (lf 7315496973) (lf 17114833147) (lf 109963242962996)) (node (lf 12819226791) (lf 12617996332616565440534) (lf 3178789) (lf 15772319828))) (node (node (lf 22541129293831) (lf 138551150198956) (lf 59930162520101) (lf 3490145)) (node (lf 14429642899) (lf 127007486189767) (lf 16040730801) (lf 15435874332)) (node (lf 127004935774343) (lf 14027448519) (lf 1139548160517701820) (lf 125356540198966)) (node (lf 92484965266054652776169490) (lf 1117012018962530504) (lf 3326251) (lf 17046683744))) (node (node (lf 9887797121270329483268) (lf 17114325167) (lf 13208364209916567371846) (lf 3506535)) (node (lf 10478164998020038606868) (lf 12101532530700077023300) (lf 2023635) (lf 14362001443)) (node (lf 92919873962120) (lf 5839167571) (lf 3195139) (lf 17046683712)) (node (lf 103915996881045) (lf 51133398294557) (lf 3375425) (lf 139654889193596)))) (node (node (node (lf 2483101701) (lf 9076653868811560468630) (lf 53332690034775) (lf 3195211)) (node (lf 46732801122323) (lf 46734143692805) (lf 2056427) (lf 3375485)) (node (lf 55528088969221) (lf 1794255) (lf 2040054) (lf 117659019165736)) (node (lf 15906218149) (lf 121510330671253) (lf 3178773) (lf 13422559304))) (node (node (lf 2617434119) (lf 68723570860061) (lf 1585320401457348688) (lf 3473751)) (node (lf 47832446984199) (lf 7822338331541218279556) (lf 69826438291503) (lf 2031632)) (node (lf 30239724216359) (lf 15906513101) (lf 17114816699) (lf 125356405981236)) (node (lf 35737416622121) (lf 9076770979996205891734) (lf 3211559) (lf 14362083414))) (node (node (lf 40134926016521) (lf 35738356211759) (lf 13134568226422340206628) (lf 3309923)) (node (lf 118209782145159) (lf 127007083520135) (lf 130857723101360) (lf 17046683676)) (node (lf 8486285992611741450374) (lf 1712209) (lf 1720444884832075838) (lf 138550679928886)) (node (lf 12550856883) (lf 14967087323) (lf 3424565) (lf 138553766936676))) (node (node (lf 13892706439) (lf 175926223028284) (lf 1108016365720846534) (lf 3309933)) (node (lf 1826959) (lf 12101532530700077006856) (lf 2056371) (lf 15302156388)) (node (lf 10994736881380318609442) (lf 5839151123) (lf 3293443) (lf 14228676692)) (node (lf 846776247694688404) (lf 53332555767837) (lf 3522881) (lf 846776247694688404))))) (node (node (node (node (lf 1106053) (lf 34638307581975) (lf 51132995575837) (lf 3293509)) (node (lf 82814444134824463330082835) (lf 581699) (lf 57731273498697) (lf 3342703)) (node (lf 417827) (lf 972888033719779464) (lf 17114800375) (lf 2031651)) (node (lf 3288703013) (lf 14698602707) (lf 3449251) (lf 15301640259))) (node (node (lf 4630814725) (lf 8254873627) (lf 69825364451415) (lf 3391821)) (node (lf 10182836931262867980292) (lf 97926681079912863791333380) (lf 13429788191944845393964) (lf 3539325)) (node (lf 99517413531813) (lf 5436448837) (lf 8523849851) (lf 16644374568)) (node (lf 7449485359) (lf 990910679573102740) (lf 3293463) (lf 138551887888456))) (node (node (lf 11208351879) (lf 68723839311917) (lf 1859683) (lf 3178845)) (node (lf 14429642899) (lf 56630151028807) (lf 16040911023) (lf 12214255644)) (node (lf 88858040197222780681601030) (lf 5436465223) (lf 1711436586065690684) (lf 139650057355316)) (node (lf 11879702697) (lf 14564384981) (lf 3457321) (lf 138552827412566))) (node (node (lf 110512261111943) (lf 11732696719070832541742) (lf 125909249589412) (lf 3457381)) (node (lf 1269787) (lf 8486430125394151096454) (lf 1007667) (lf 524323)) (node (lf 10920688686960707141640) (lf 53331750395921) (lf 1148555360443678910) (lf 14362001472)) (node (lf 29140480991253) (lf 14698569883) (lf 3408183) (lf 139653412798566)))) (node (node (node (lf 1335431) (lf 1396149973036613654) (lf 139103053766869) (lf 3342663)) (node (lf 14161191059) (lf 1630403) (lf 893035) (lf 3539315)) (node (lf 1466531) (lf 745551) (lf 17114783975) (lf 17046986878)) (node (lf 7315234853) (lf 51132995510293) (lf 3383707) (lf 2031811))) (node (node (lf 13221666949) (lf 16845889723) (lf 14967070935) (lf 3424597)) (node (lf 117110136283283) (lf 112713432342661) (lf 16980484301) (lf 3441023)) (node (lf 125906229469349) (lf 6241755205) (lf 8523833403) (lf 12080119860)) (node (lf 11879702695) (lf 1540282755446358038) (lf 3440925) (lf 125358553464916))) (node (node (lf 13356032135) (lf 68723570745373) (lf 8634112179769926238370) (lf 3375457)) (node (lf 12282159239) (lf 56630687883271) (lf 140203773452495) (lf 14362001436)) (node (lf 127005338443943) (lf 7449731143) (lf 139105000063196) (lf 116560447045686)) (node (lf 3557187603) (lf 14564368585) (lf 3244331) (lf 876640))) (node (node (lf 15944059559941) (lf 12819292335) (lf 61029942616135) (lf 3408231)) (node (lf 14698373275) (lf 40136939708425) (lf 1666398938913718322) (lf 13422362659)) (node (lf 792726454291169416) (lf 14027432137) (lf 9408965512754617893054) (lf 876608)) (node (lf 1387137825643986964) (lf 68725987057755) (lf 3522871) (lf 17046683755)))) (node (node (node (lf 873787397950718084) (lf 1107989974220161174) (lf 138553297944780) (lf 3457353)) (node (lf 1220629) (lf 46734412161093) (lf 1941739) (lf 3219847)) (node (lf 55528357437477) (lf 1794253) (lf 16577781943) (lf 13087604776)) (node (lf 12685025453) (lf 1531270608053633044) (lf 3522833) (lf 17047249022))) (node (node (lf 1543577607) (lf 35738222026781) (lf 17114587351) (lf 3359063)) (node (lf 117110136283269) (lf 125908377247941) (lf 139104127590573) (lf 14227767312)) (node (lf 6641602578041397330052) (lf 100344827939109294114897932) (lf 16980599003) (lf 116560312827956)) (node (lf 16040452263) (lf 9076798002144061571270) (lf 3227941) (lf 16644735060))) (node (node (lf 40134925950983) (lf 1564735) (lf 59930430971973) (lf 3514795)) (node (lf 118209782145171) (lf 113812943986823) (lf 15973843152) (lf 876572)) (node (lf 127005875364007) (lf 14966972615) (lf 139104060407996) (lf 126456051843126)) (node (lf 12282405043) (lf 1794139) (lf 3227955) (lf 126459138850916))) (node (node (lf 112711552835717) (lf 35738356260913) (lf 13208364209916567371814) (lf 3539303)) (node (lf 10478164998020038606860) (lf 12101424440460528091144) (lf 2023603) (lf 14362632278)) (node (lf 96768366002312) (lf 6107603027) (lf 3227907) (lf 13422362691)) (node (lf 103366241173668) (lf 68725718605853) (lf 3408193) (lf 103366241173668)))) (node (node (node (lf 4630585349) (lf 4228358203) (lf 69825498701915) (lf 3244363)) (node (lf 29139004465157) (lf 55530236715013) (lf 1941613) (lf 3391869)) (node (lf 55528894341157) (lf 1925327) (lf 16712122584) (lf 11275075624)) (node (lf 15906349229) (lf 990910679573217476) (lf 3227925) (lf 125357748158536))) (node (node (lf 4764917767) (lf 35738221977645) (lf 193520556818524) (lf 3490135)) (node (lf 1252030384766599174) (lf 8412634141899923931268) (lf 13503516619794991923246) (lf 16912449552)) (node (lf 30239321546759) (lf 14832738501) (lf 16846119099) (lf 126455917625396)) (node (lf 35737416622097) (lf 9076798002144061472918) (lf 3309863) (lf 125358687682646))) (node (node (lf 9740061023700435124228) (lf 69823350956087) (lf 13134550210374361710628) (lf 3342691)) (node (lf 14563860617) (lf 127008023109831) (lf 15973613744) (lf 11275624488)) (node (lf 8486322024707295297670) (lf 53331750412361) (lf 1720444884831944766) (lf 139650191573046)) (node (lf 12282388627) (lf 16846135515) (lf 3473717) (lf 139653278580836))) (node (node (lf 10035389090457605750792) (lf 1441187619047702576) (lf 1108016365720846502) (lf 3342701)) (node (lf 1827007) (lf 114912455614661) (lf 1859795) (lf 15435874339)) (node (lf 1433773) (lf 6107586579) (lf 3318163) (lf 14362001475)) (node (lf 103366241058964) (lf 68725987057741) (lf 3547567) (lf 103366241058964))))) (node (node (node (node (lf 1204357) (lf 1396149973036711974) (lf 68725718556701) (lf 3342661)) (node (lf 10134659219) (lf 680003) (lf 57731273498665) (lf 3482023)) (node (lf 811043) (lf 972891882211819656) (lf 16712130791) (lf 2031779)) (node (lf 4094042157) (lf 14430134419) (lf 3482023) (lf 15435874371))) (node (node (lf 11074084997) (lf 12819341499) (lf 69825364418639) (lf 3178833)) (node (lf 10182981046450943836164) (lf 97926681115943859833552900) (lf 16980484325) (lf 3359103)) (node (lf 95119098552453) (lf 6241787981) (lf 8389615707) (lf 138549740404776)) (node (lf 4228243495) (lf 1761367) (lf 3162395) (lf 139651399532616))) (node (node (lf 13355835527) (lf 68723839311901) (lf 6913040483) (lf 3277149)) (node (lf 1237127) (lf 56630687899719) (lf 17114718415) (lf 524316)) (node (lf 88859811084653856798556166) (lf 6376005711) (lf 1711436586065559612) (lf 12214337590)) (node (lf 11879686313) (lf 14564384969) (lf 3506473) (lf 139652339056726))) (node (node (lf 11342520453) (lf 12819325111) (lf 1062975421309026468) (lf 3506533)) (node (lf 1270064576834273307) (lf 8486466157489704943750) (lf 811091) (lf 1335360)) (node (lf 10920940892388331929636) (lf 53331750363153) (lf 1148555360443547838) (lf 786496)) (node (lf 33538661720085) (lf 9224371956933029675162) (lf 3424567) (lf 2031723)))) (node (node (node (lf 1597575) (lf 11437260579116744491030) (lf 139103053717709) (lf 3375433)) (node (lf 12013723795) (lf 1728707) (lf 909419) (lf 3252619)) (node (lf 1859747) (lf 12175328519692063703106) (lf 17114783959) (lf 98967321215016)) (node (lf 7315365933) (lf 1531274456545771588) (lf 3178761) (lf 16912449603))) (node (node (lf 13221798021) (lf 9224227824150620029082) (lf 17114587355) (lf 3473749)) (node (lf 12147925125) (lf 125908377215173) (lf 16980484269) (lf 3506559)) (node (lf 125905424130181) (lf 7315497029) (lf 8255135803) (lf 12080144436)) (node (lf 12819243183) (lf 1540278906820018198) (lf 3490077) (lf 126458065109076))) (node (node (lf 7305658333200028598407) (lf 139100906021045) (lf 1876069) (lf 3408225)) (node (lf 14429642887) (lf 98531217785703672605851654) (lf 140203773452463) (lf 786460)) (node (lf 100616656707719) (lf 5302181903) (lf 139105000063164) (lf 117659958689846)) (node (lf 3959873587) (lf 16711885013) (lf 3260715) (lf 2031712))) (node (node (lf 24740957921293) (lf 140200551833775) (lf 61029808365607) (lf 3424615)) (node (lf 119859250946194) (lf 57729796874311) (lf 2056439) (lf 13423108168)) (node (lf 96768366002340) (lf 114912791199944) (lf 3162371) (lf 2031680)) (node (lf 11363464594523139899412) (lf 53332555816989) (lf 3277119) (lf 16913465468)))) (node (node (node (lf 1089541) (lf 1107986125593821334) (lf 138553297895628) (lf 3490121)) (node (lf 29139004465171) (lf 55530505183301) (lf 1958123) (lf 3277179)) (node (lf 29139809902597) (lf 1925325) (lf 16577650871) (lf 109962437656616)) (node (lf 15906250925) (lf 12544200348022960848916) (lf 3391763) (lf 116561655005256))) (node (node (lf 2617319431) (lf 68723839311931) (lf 17114587343) (lf 3408215)) (node (lf 1237015) (lf 117111747289221) (lf 1957999) (lf 14362001424)) (node (lf 8412490009117514285188) (lf 14027432133) (lf 16980598971) (lf 117659824472116)) (node (lf 16040583343) (lf 8191327264458147414166) (lf 3309861) (lf 138552693194836))) (node (node (lf 22541129293829) (lf 35738356244535) (lf 59930162274341) (lf 3539297)) (node (lf 14429642887) (lf 127008023060679) (lf 15973843120) (lf 2031644)) (node (lf 127005875298439) (lf 16040714439) (lf 2089087) (lf 12214689846)) (node (lf 12550840499) (lf 8255135771) (lf 3375413) (lf 15301697636))) (node (node (lf 13691617421) (lf 1441187619047702576) (lf 13208337187768711561254) (lf 3178861)) (node (lf 10478164998020038557708) (lf 12101532526851584983048) (lf 2056419) (lf 786467)) (node (lf 96768365985928) (lf 5704933395) (lf 3252619) (lf 13423370312)) (node (lf 103366241173652) (lf 53332555767885) (lf 3440961) (lf 103366241173652)))) (node (node (node (lf 2483134469) (lf 4228341811) (lf 53332690001999) (lf 3260747)) (node (lf 46731190509573) (lf 55531042086981) (lf 68726792429645) (lf 3416479)) (node (lf 55528894275589) (lf 1794243) (lf 16712122584) (lf 125355600674856)) (node (lf 1433647) (lf 990910679573217428) (lf 3162391) (lf 126457259802696))) (node (node (lf 4765048839) (lf 35738221977629) (lf 1585320401457348688) (lf 3539287)) (node (lf 1252047976952643590) (lf 8412670172895966150788) (lf 13503584176538449985582) (lf 17046683664)) (node (lf 56628540153895) (lf 15906480325) (lf 2072701) (lf 12080472116)) (node (lf 35737416605737) (lf 9076798001593970114710) (lf 3375401) (lf 126458199326806))) (node (node (lf 9740205152082650513412) (lf 69823350956079) (lf 13134568226422339960868) (lf 3375461)) (node (lf 1777813) (lf 118211393151111) (lf 15839396016) (lf 12080930868)) (node (lf 1384489) (lf 53331750412305) (lf 1720444884026638398) (lf 1597504)) (node (lf 12550824083) (lf 14832853147) (lf 3506485) (lf 15435915366))) (node (node (lf 1204243) (lf 175926223028272) (lf 1071983720075411622) (lf 3211631)) (node (lf 999903581216882830) (lf 972891882211819716) (lf 1859763) (lf 15436374118)) (node (lf 1417379) (lf 14430150867) (lf 3326211) (lf 14362894422)) (node (lf 1499191) (lf 53332555702301) (lf 3178821) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeaa298c4930a61 0x107c1d547f5858e 0x13d410c47f78596 0x1a4432842118422) (w 0x1fe60ea82148433 0xeb23fdc5250ab9 0x138c1c747fd86e6 0x138c2ae47ff8a86)) (q (w 0x200e34f86609003 0x201628784310769 0x183c403c6a90c69 0x11dc274820a9013) (w 0x161c2c486710bd6 0x4fc1d8863b0c7a 0x178a2c3c2c70912 0x1a7c34e480b8d52))) (q (q (w 0x150c407c64f101b 0x4ec1034811887a 0x1734091817b04c6 0x15d42b885770b66) (w 0x11f2409c0030ade 0x82240ac4f509fe 0x1ab42f5855d09ca 0x18e431e85850b12)) (q (w 0x2066299854c902f 0xee240dc3730725 0x207e065881d8a1e 0x1a6c410c6a90d4d) (w 0xedc27983bc9047 0x2d415883a0876f 0x1d0c253873a904b 0x20a6277854c904f)))) (q (q (q (w 0x1e5a415c44708e5 0x1ed2416c3cf07a2 0x20b641687a3079a 0x1f3c417c3d10f35) (w 0x20ce29985509063 0x18a241ac0b3073d 0x20e631a88378d52 0x20ee1b983ab0722)) (q (w 0x193241ec69f0be9 0x2106353883f8d52 0x20e41ca48438882 0x163434484ec908b) (w 0x211e13981828d13 0x176a424c5070a31 0x1a1c31d484b8d22 0x1a0c30f484d8ce2))) (q (q (w 0x842427c30f0b52 0x139c22e485184e2 0x1444138821490a7 0x215e34f862a90ab) (w 0x10ec1c888598c9e 0x20fc31a439186e6 0x194a42dc43b107f 0x21762fc86538caa)) (q (w 0x218613e885f8882 0x9dc431c83d0bb1 0xf5c11280e890cb 0x1dcc42a8746844b) (w 0x219e16b83ba87af 0x16b4434c6910c59 0xe721cbc0f7072e 0x14cc2a745ad8552))))) (q (q (q (q (w 0x10d416c83bc90d7 0x9742ae43bd8a1e 0x21be35485f290db 0x17ca05ec5a10179) (w 0x2cc36548719016 0x13d40fb48738d86 0x16862d080be90eb 0x21de39983d10e81)) (q (w 0x81a43cc5050a35 0x142c28f45e38bc6 0x1d0405987b490f7 0x21fe253855490fb) (w 0x16ba2bec57d0b49 0x192c31045a58b12 0x16be0bd830f0ba2 0x220624b84c90305))) (q (q (w 0x220e05681d903ed 0x1542442c2d90029 0x174a443c3e90462 0xe7a2e9c17b0b02) (w 0x144410a488986fe 0x223640083aa9117 0x1172447c14f0421 0x10d440f489189d2)) (q (w 0xc1419b8306903f 0x22560c981829127 0x5244bc69f0bb1 0x177a3c6c7070f1a) (w 0x7b444cc6310caa 0x72c44ec3951137 0xf1c1e887c2913f 0x1e8c1e487989143)))) (q (q (q (w 0x1a1c31748a39142 0x11741ca88a58cca 0x22a642c8442914f 0x60a455c1490421) (w 0x21bc35348ad84d2 0x22be454839890df 0x2212458c6550c61 0x42c0b94885851a)) (q (w 0x12742aa48b38212 0x22de354866a916b 0x14ac2ae48b98cbe 0x13cc28082169177) (w 0x22fe45c8476917b 0x5ea460c53507cd 0x141428e45d18ba2 0x23160e381769187))) (q (q (w 0x3da463c8010759 0x66c26b48c98802 0x30c00a48cb82ee 0x23363ca875d019a) (w 0x1a82467c87104f5 0x1a44350484b9096 0x212e425854691a3 0x140a469c4010a8d)) (q (w 0x97410348d587ba 0x23662f9827a91af 0x236e12e88cf040d 0x20f613d883d0d39) (w 0x23762e186910bed 0x140a46fc2af08c9 0xdb418448e18a7a 0x7a2472c2a911c7)))))) (q (q (q (q (q (w 0x212e12584011096 0x2232473c4eb03d5 0x16142c486ad0c7a 0x108410385e70bd6) (w 0x1a4431c488d84ba 0xeac474c6ad0c73 0x223427284eb10da 0x1a44309488d8842)) (q (w 0xbe4328c6510c27 0x14cc2b148eb8882 0x1ab434885e691db 0x23be2ae82070bcf) (w 0x1734478c68f0ae9 0x9440c148f38006 0x23de34885c291eb 0x187247ac24f11e9))) (q (q (w 0x23c6187800311e2 0x23e62c1869d0a8d 0x110c47dc80f0a8d 0x23fe0e581e891fb) (w 0x7e2480c68f0c39 0x10841d5490383aa 0x18ac34f8610920b 0x12ce2598462920f)) (q (w 0x1172484c1cb040d 0x21042ae490b8232 0x15fe2c0857e921b 0x140a2c0c1d90125) (w 0x139c22c490f8a72 0x160c3158661071e 0x99c0cc81828cc3 0x7543fc81f903ee)))) (q (q (q (w 0x244e403869a9223 0x17ac48ac6550c79 0x246608c8166922f 0x10f248dc1db0305) (w 0x247631a858d0c9a 0xfe41b9891f8756 0x248e12e89089243 0x24961fd80a10725)) (q (w 0x110a493c5250a8d 0x217413d4929901e 0xdcc1d5492b887a 0x24be41e8546925b) (w 0x7ac498c86304f5 0x23ee47d843c9267 0x65e26e819709a9 0x60a49ac3c30a31))) (q (q (w 0x245c10549378a76 0x185e32a86169273 0x5ac17c85c78b8e 0x24f621683b89277) (w 0x1a8249fc299071d 0x150c1cc894190d2 0x118c232849d0526 0x151c27183929287)) (q (w 0x16243508631128b 0x16262ed85df0b0a 0x15d62bb85750005 0xe4a2bbc58d0bc5) (w 0x13ac2c2c5850c5a 0x16242a381eb0d42 0xe4c41c89048b1b 0xdbc26a45db86e6))))) (q (q (q (q (w 0x178e1ad84d486df 0x18b639982990e75 0x1d2a4a3c5d30d09 0x150a4a4c7530532) (w 0x7540fa494b865e 0x86610c85c2929b 0x17222e1c22d0a05 0x162c2f645c98b16)) (q (w 0x17824a7c2070bdb 0x23cc0bd458b8b16 0x23ce32884428bc3 0x13944a8c58903d5) (w 0x17362e6817a92a7 0xe4a4aac4e9040d 0x187418749579282 0x256627185468c3b))) (q (q (w 0x160c315869d071e 0x110c32882f292b7 0x257625384628ca3 0x7da4afc02b03ed) (w 0x1a1c30a49618332 0x241e48383948c2b 0x146a4b1c4b508c5 0x13942ae49658a0e)) (q (w 0x15c42b7800292cf 0x15c634385c48adf 0xeba2e2c3fb0879 0x108449049699272) (w 0x126e24d89369243 0x24de29c842f0ad9 0x2476210891d1209 0x24124b5c5330ac9)))) (q (q (q (w 0xfec362496d86e6 0x12f412c894692df 0x251e2ac855d0356 0x24ba4b8c4eb075d) (w 0x243a4b9c52504ba 0x233c484490f8712 0x7ac2728546919f 0x160e2c185d90d3a)) (q (w 0x15b22d3c6930b4d 0x217422145d984d6 0x1954333845e8d3b 0x25de1e7851e92eb) (w 0x16fa4bcc3d10a3d 0xf2428c497b8d52 0x92c050895092fb 0x24c649881e892a3))) (q (q (w 0x17624bfc37f0771 0x70c14045d98a76 0x83c48b83ae9303 0x260e0cc8252841f) (w 0x83613f88710419 0xe922e3c5c705ed 0x25041c749858526 0xe824c3c2990a92)) (q (w 0x101c4a8498986fe 0x1aa6354865e92a3 0x116a4c5c0c90429 0x151a4c6c1ed09d2) (w 0x284203881b1282 0xcec26b498f8496 0x13842b0499189ba 0x101c1c9499388e6))))))) (q (q (q (q (q (q (w 0x141c2258480932b 0x198e4688662932f 0x23460ea895f1299 0xe4a4afc0d50f19) (w 0x151a4ccc7fd1072 0x266e203895792ae 0x19b24cec84d075d 0x13410b499f8d3e)) (q (w 0x12ec2d749a18096 0x139c23b49a38972 0x269e40482f6934b 0xb1c40d8839075d) (w 0x19cc23b49a986e6 0x83c31e84e90caa 0x229422c420f875e 0x1a9e41b86a68c7b))) (q (q (w 0x18aa338c6870ce1 0x111c23b862b933e 0x18b41ca48378726 0x19aa4cfc2e906e6) (w 0x25d4318466b92f6 0x199634386648c63 0x260a343c0b1073d 0x25d60fc81f7044e)) (q (w 0xeba4bdc1550425 0x129c2a74983934a 0x117435486349357 0x111c1638299075e) (w 0x1aa60d788948c6b 0x225604a89950dad 0x7d24d6c0b30741 0x26c623189af89fe)))) (q (q (q (w 0x7e24d9c4c10ac5 0xdfc4d649b589fe 0x15fe2bf8002936f 0xbea4dcc50d08f9) (w 0xb1c10749bb80b6 0x9be13788ac937b 0x84a456c13303f1 0x6cc10b49bf836a)) (q (w 0x11d24e0c1d50ff2 0x14543fc49c3888e 0x25864b081f8938b 0x17ea483c90705ed) (w 0x9bc3fc45fb8bfa 0xb1c2238476938f 0x24464e089109393 0xbda4e3c511138d))) (q (q (w 0x1a4433749cb858e 0x12a415584608cdf 0x273605089948d23 0x26624e7c44b08f5) (w 0x18c41c7499986e6 0x159c264849a8c63 0x240430049d18ad6 0x2152480c2a5061e)) (q (w 0x27424e9c1d50192 0x143426085d9108e 0x60c1358566908f 0x13bc2b549d58936) (w 0x125c26845698ad2 0xb9e14682e689a3 0x1132172c28d05c9 0xa34171444d8522))))) (q (q (q (q (w 0xafe14582be85c7 0xaf215dc28b0575 0x42c0ac42bd8516 0x576085815c82b3) (w 0x4da0adc10b02b5 0x42409a41378212 0x15ae28587f8826b 0x146a49ac5091269)) (q (w 0xf144db49d78a16 0x1aa608486a8936f 0x128a252c48d0949 0x40c0a244a3891a) (w 0x51e0818146828b 0xa9a082c10503a5 0xa0c15241d38506 0xa9e14282ce854b))) (q (q (w 0x12fa090c1010241 0xa0c15142cf891e 0x12f624784bc8547 0x48a224c4910891) (w 0x35c1de41238202 0x12fe38688cc877b 0x2722466c50b1315 0x71c465498b890a)) (q (w 0x268e24789a29197 0xa080c1011025 0x15cc001457b8af6 0xe2bc80028ae7) (w 0x2122bcc5970109 0x172c0bd40858b32 0x5ee2e7817a8b2f 0xc3a082c5d50209)))) (q (q (q (w 0x186c18745998c32 0x173e30f830e8b97 0xc3a2eac621061d 0x189419a430f8c46) (w 0x186632083d8866b 0x11221ecc64307b1 0x1974224461b8cb2 0x112632d84488c3f)) (q (w 0x13b2310c68b09d9 0x1a5c29844ed8d1a 0x14c634c85308c47 0xcd22bcc69f0af1) (w 0x1a7c30c43358d3e 0x188634f86208c33 0x16c21ecc65507b1 0x17f42ca45b18bfa))) (q (q (w 0x2162fe80848b2b 0x165a2cfc6930b3d 0x1a4c2cc45978d26 0x15ce34a85728b33) (w 0x16722e5c6950b95 0x1a3c2da459d8d1e 0x17f634786008b6b 0x412300c68f0c15)) (q (w 0x1a3c30d41058d1e 0x180e34186028c17 0x5ea001c6830005 0x1a0c2e7417b8d06) (w 0x16ae32585aa8b9f 0x15ea302c64b0c09 0x192c2ea457b8c96 0x16e62f885b88bab)))))) (q (q (q (q (q (w 0x5218cc3190029 0xa2c00a428f851e 0xa3614680148517 0x52148c2910029) (w 0xc7c00a43138626 0x17c638a8014863f 0x5230dc7770029 0x1d7c00a46258ef6)) (q (w 0x190e3c880148c83 0x52325c7950029 0x1d2400a46558efe 0x196e3c480148cb3) (w 0x5232ec7830029 0x4c19040158e62 0x1a0e37583208027 0xc82005c00b0641))) (q (q (w 0x1c0c341400f801e 0x1136087844c8643 0x187a148c10f0521 0x41c224461f820e) (w 0x41e083860a8893 0x186a2f8c6dd0be1 0x1bc4312460b8dde 0x189637386408c37)) (q (w 0x192a320c7090c85 0x1bd432a46438e1a 0x195637186588c97 0x197232cc6ff0cb5) (w 0x1b7c00a465b8df2 0x18d62428634802b 0x189232ec1191319 0x7a2341c0cd0186)))) (q (q (q (w 0xc22345c1191122 0x9c09b468d855e 0x1a2a013c1f912c2 0x1e32345c8971006) (w 0x1fa4005800f0026 0x334061878c8d1f 0x1a5628a84808d27 0x94a34bc5ed0411)) (q (w 0x1a6623181d70956 0x7da34fc19d0aa1 0x13ec29d896104a6 0x4b40ec81f88a77) (w 0x1b9e137888a8dc7 0x12340c4832f0b5d 0x1cf2375c45b08ba 0xcd2381c733058e))) (q (q (w 0x102414b807106c6 0xa643d34335893e 0x4ac0fc47158fba 0x91c361473183aa) (w 0x1b41cb47498482 0x9a4354406d8542 0x20540ba81730426 0x1d7e0a885110982)) (q (w 0x11f23bbc8170ff9 0x144422584c102a2 0xae01581f48ef7 0x23c23bfc5ff0545) (w 0xbea3c1c37706ea 0x44422e42fb91e6 0xe3c04a84e703fa 0x1e2642b88030732))))) (q (q (q (q (w 0x159a2c6c9530b19 0x107445d47918a66 0x204e09f89c28f2b 0x222e1c380d30125) (w 0x10f2448c3eb061d 0x10743ca88bb9082 0x74410448f187d6 0x254e1f5838e91e7)) (q (w 0xfac4c6c41d0879 0x276628787909393 0xe4a45ac3e91169 0x193442b88211002) (w 0x1a3a4edc43d0c9e 0xfbc4c649dd8856 0x277e09f8476931b 0x16b2402c2d11009))) (q (q (w 0x10b434745ad881e 0x3641dc89e18866 0xdfc1e085ad0a2e 0x279609e820a93c7) (w 0xeda4f3c4930a85 0x14a42a349e98866 0x15b211dc23b13d7 0x35c3c649ed8a1e)) (q (w 0x36c4af49ef81a6 0xa1c141838e81b7 0x27c613889d892bf 0x12342cc86770949) (w 0xda42cc862693e7 0x189e0c484a486d3 0xee24fac1d503ed 0x1e424fbc37f0782)))) (q (q (q (w 0x4142e649f984e2 0x13a423b4105843e 0x279e24689e6843f 0x19824fdc1870a91) (w 0x27aa4fec49f053e 0xf423b49ff846e 0x6940d089c29403 0x280e1a88472834b)) (q (w 0x81a500c03b1401 0x111c22c4a0584aa 0x189c2e9867c940f 0x123c2ac4a09891a) (w 0xcc422c4a0b8926 0x283616b847a8663 0x111c5004a0f8982 0x284e24e854c9423))) (q (q (w 0x108c22083490ab1 0x285e017828a942b 0x27ea50cc02102d1 0x13042b649fb8312) (w 0x285e0848a169437 0x116250ec4f503f5 0x105250fc48d0922 0x21aa510c3a1067a)) (q (w 0xa32511c251095e 0x1a1425e4a258026 0x6ec0df85d0897b 0x2c007864a944f) (w 0x15723e0c7c10026 0x992514c5f31042 0x23740b542658bde 0x36c1dc45ef84fe)))))))) (q (q (q (q (q (q (q (w 0xaa418040db8a2e 0x10ac020868f06da 0x143c40283b50776 0x9ea180c2d906fe) (w 0x20842af48059452 0x28a629b855291bb 0x28ae4f789e1076d 0x11da335c66b02d5)) (q (w 0x111c2438813069a 0x98c2e84a2d827e 0x28c616b8306945f 0x28ce1b5836d0d1d) (w 0xe7c1d0833d0579 0x28de00380ad146b 0x1fea41ec83d124d 0x6dc4ea48bb9176))) (q (q (w 0x276651189d911da 0x60c47a84af0a9d 0x28ee29288fa9473 0xe8419e800b0579) (w 0x17b433a42bd873e 0x274613989d0947b 0x24be2008247125d 0x28fe211841d0ba9)) (q (w 0x23be29681cf11dd 0x16fa4a9c37512a5 0x23743264a418aee 0x290e344862891bb) (w 0x29161bf83c3073d 0x10f2523c6b10abd 0x19ac23b4a4990ba 0x19ae2438447027e)))) (q (q (q (w 0x10f2525c3570ad9 0x100421e4a4d87f2 0x2946284851a949f 0x256a529c3f90eb5) (w 0x289252ac7890462 0x822512c2d105b2 0x209252bc5f31016 0xab4184482586fe)) (q (w 0x224c15f8304855b 0x113624c844c9127 0x1266183802905fd 0x17ba0b5c21902d5) (w 0x21641c94219827e 0x7da52dc43d14b3 0xe1c147402b8056 0x10f4420855894bb))) (q (q (w 0x2986292855894bf 0x298e256840f1031 0x299626482730ac9 0x11024bdc26d12f5) (w 0x299e1ae82f30696 0x9fa534c12108b9 0xb145014a6b834a 0xa5c24f84589407)) (q (w 0x71c0e2818294db 0x29be26084d90bb2 0x128c15286050cf5 0x199c458838e8cf7) (w 0x127c14f87fe94e3 0x81a3ffc80d10ae 0x82a539c25b0282 0xd142394a758286))))) (q (q (q (q (w 0x19fc16743498692 0x29de21583b48cff 0x283a53cc4c108f5 0x9042a24a0f8a1e) (w 0x105c18a841294f7 0x165c33b84a2862b 0x105e288896a8827 0x3ba53ec4a70a99)) (q (w 0x203c21f40ef8452 0x10f441f83ac901f 0x29fe24e8458907f 0x1aaa540c0d10771) (w 0x92c3fd852511f2 0x138c47d48f98802 0x215c4e6824b1507 0x2a161fc843d0c9e))) (q (q (w 0x20fa543c063051d 0x138c41f4a8987d2 0x26d42324a8b91f6 0x2a3e1ad8302951b) (w 0x17fe2b785ff0549 0x1fd2494c9290a91 0x4c423149a5934a 0xa643184a918956)) (q (w 0x1fd441c893e8c63 0x2a5622584629527 0x10e427082f108ed 0x256c338864d0a8e) (w 0x18dc31d8807101a 0xb1c1fc83730fea 0x2a6627d8566952f 0x26fa54dc44b08c1)))) (q (q (q (w 0xdfc1dd49bf836e 0x2a7e45b898a953b 0x146a486c90d0879 0x126a414c4a71052) (w 0x9bc2b48567137e 0x2a8614c88a6937f 0xe62551c447090a 0xde441f4aa58532)) (q (w 0xa02553c3ed0836 0x7aa4fdc24513f6 0xfe44af4aa98396 0x108412e881692bf) (w 0x2aae1fd891c902f 0x7aa2e2c4210b89 0x13242b44aad9132 0x2ac64038904955f))) (q (q (w 0x20f612384071079 0x286a039c59300e5 0xb4c23d45938a1a 0x133628684cd1437) (w 0x26ca559c12d03f9 0xf1440f49b38a1a 0x144c5064ab586fe 0x29be2868a6e941b)) (q (w 0xeea55bc0a103d5 0x66c09a4ab98a26 0x219e28988669577 0x15a255ec2af0741) (w 0x18fa55fc4c7086e 0xfa441946978d2e 0x18a4403896c9583 0xa141e4838f0efa)))))) (q (q (q (q (q (w 0x2992561c283050e 0x13d428d4ac58a66 0x2b262c58668958f 0x2b2e1dc83550775) (w 0x2b3628483c30771 0x2b3e1cf833d0741 0x9ea510ca21073d 0x70c13f4a5794ae)) (q (w 0x2b4e292886c95a3 0xee256ac1cb0c41 0xeda56bc3b50096 0x2b5a06bc0d705be) (w 0xb7e284837f0786 0x12ce25982bb08c9 0x235a024c0490775 0x223256cc6750bda))) (q (q (w 0xf442904adb827e 0xbcc1b386b295bb 0x2b4a359c283050a 0xf042d64adf8842) (w 0xdac1844ae186fe 0xf7c1cf4ae3857e 0xe1c04943e587ca 0x2b9606280a903b2)) (q (w 0x5dc0b981c502b9 0x2ba60d784da95cf 0xe52575c3831579 0xb5c2414aed955a) (w 0x9741044aef8a26 0x2b5e1c28ad695e3 0x291a579c6130bed 0xe1c4334a478bda)))) (q (q (q (w 0x210e421855e95eb 0x26aa013c06b004d 0xfa45614af78a66 0x1acc24287851052) (w 0x215c30a895f0f1e 0x1e1c48286370c76 0x146c28285070f26 0xf241e7877d0ef2)) (q (w 0x1e0414382850a42 0x1372359cadd0eea 0x1acc3c544dd86d6 0x1dd608884688d67) (w 0x1df605983c51111 0xee23c2c3851279 0x2aec2304787870a 0x2ac575478f88ca))) (q (q (w 0x24f625584689113 0x21524afc53314f9 0x284a54cc2711532 0x1882509c45907d2) (w 0x54410b4abb83ca 0x2bae05981f89587 0xa6014802d01c5 0x27e24bfc51712fd)) (q (w 0xf4443d49f98a22 0x4b405481f895f3 0x9e01380e295f7 0x9ea57ec12d1205) (w 0x4c30d4aff8482 0x1ece3d9800f0016 0x2c0605480af0c35 0xedc1dc82e114b9))))) (q (q (q (q (w 0x2042f04a5d8a26 0x81c539820b04ae 0x25f628b897c9607 0x2c1609681d703e9) (w 0x2c1e0a681c502e9 0x25e2109c5150425 0xe6c15f4b098a0e 0x143423d42bf805a)) (q (w 0xb1c0b082f68737 0x14342414b0b9316 0x14944084b0d8982 0xbc09a481187f2) (w 0x118c2308199161f 0x5dc0d681729623 0xfe42928a5e9627 0x26c051857e94bf))) (q (q (w 0x2c5e1fc895a962b 0x2b61c180ad0b01 0x60a20bc26f082d 0x15442a6819d044e) (w 0x143c1c28a768b03 0x149412588d294ef 0x2c662e984bc91a7 0x48a58dc2490a8d)) (q (w 0x15ec2da80bb13ca 0x15224f2c5d10b9a 0x225c12481e9031a 0xd141534b1d901a) (w 0x1bf4163888c963f 0x40c28285070e16 0x17cc13c41038dee 0x18d61b986348def)))) (q (q (q (w 0x1bf6200824711f5 0x11da0b6c19502d9 0xb1c23b470b933a 0x20961e08824911b) (w 0x25ea4cec29908b9 0x12b4435497b8a2a 0x2c8e2538a949643 0x1bb2592c50103f1)) (q (w 0x13c44ae41038206 0x24e649c83ac8ddb 0x2c9e260850d12d5 0xaea4d8c12d1361) (w 0x13d45754b29867e 0x10842ac4b2b92ee 0xfe440d4b2d8a4a 0x2cbe1b384429037))) (q (q (w 0x1372598c3cf0a41 0xf3c46144dd898e 0x14841e881029667 0x40e37287050a36) (w 0x1c1408189d70dc1 0x1b8604a89848207 0x1882372c0eb0125 0x138c48249858a56)) (q (w 0xe4a50aca15068a 0xf243794b359132 0x1bcc28485190206 0x31457a41038206) (w 0xbe01782ba8de7 0x1122081c1030e09 0xa2408344498512 0xa26144861e820f))))))) (q (q (q (q (q (q (w 0x2b3215fc33d057d 0x2cc580461f86fe 0x22261e688888e0b 0x1bca566c50d0a35) (w 0x14cc29d46f3878e 0x1ffe20187fe8a77 0x1b2180c3c10601 0x14444df406d813e)) (q (w 0x11fc2788482937f 0x120e0ec8afa88ff 0x28da409c4871025 0x100c4fe43838706) (w 0x276628789d893fb 0x28de182802d1125 0x1e0c58a8891071d 0xbdc1b0835d00aa))) (q (q (w 0x224608180a305e6 0x2bd61f583f7061d 0x1782485c4471215 0x68c10e80811402) (w 0x82c0b381ed03d2 0x17b42e4858b1212 0x1786081813f0396 0x17840b3818703d1)) (q (w 0x4fc0e585c90b16 0x6ac5208166830f 0x204c09f8487034a 0x2804040857a8bc3) (w 0x7b422e820b0046 0x16fc44b88031016 0x111c35981cb0b82 0x40c09f84870232)))) (q (q (q (w 0x61c00c81ec8b83 0x61e35981cb0b16 0xa8c293837709d9 0xbb419786270af6) (w 0x117422d86eb003a 0x59c01c81870cd2 0x181433b85c102d2 0x28b435985d10b2e)) (q (w 0x111c09f848708ee 0x123c08c81cb0bc2 0x13b200ec1031026 0x13b21bec52f06fa) (w 0x17f429482a30f06 0x40c197861d13e6 0x15bc1ba877e8547 0xa8c297837d09da))) (q (q (w 0xbb41978189003a 0x61c334845d08b6 0x204c2478a2d0d66 0x11dc0b4803902ce) (w 0x40c223813f090e 0x61e34082ce803b 0x8742e689a3020d 0x1fec2ac818f0356)) (q (w 0x186435789e70a86 0x18dc48a880d0c42 0x74405c80830ffa 0x20e08183730d66) (w 0x63c0d5821d0b99 0x279c2a187fb0ab2 0x18dc48a880d0d5e 0x15bc16480bb075e))))) (q (q (q (q (w 0x40c359859b0b3a 0x63c10e8a2e8547 0x1abc4f385430ff6 0x40c31b8915101a) (w 0x150c0c785cc85db 0x1a24355869b1416 0x80410e82630c42 0x3c41ec437d8206)) (q (w 0x279c0f1830f014a 0x1aac357880d0c42 0xb1c144837d0aba 0x15fc17683ab0586) (w 0x1acc05d85750af6 0x104a078c1030546 0x1fec0c7821d04c6 0x203435789e70a86))) (q (q (w 0x3c43fe8637122a 0xa6c14c83730106 0x1a22041c103052a 0x2e4100857f0512) (w 0xeb43fd82c9058e 0x1acc40388210756 0x20c1c940f18206 0x3c434d86290a8e)) (q (w 0x20e1b982990536 0x874131818f1631 0x150c2a382c3058e 0xeac3fd85591416) (w 0x22c440388210d46 0xdcc041838f0c52 0x47c0f640838206 0x63e08185fe81e3)))) (q (q (q (w 0x8c41c9889903e1 0x8062a6854f07d2 0x129c4d584f708c5 0xa26315898a84c7) (w 0x18543328b0b08b9 0x24fc314862f116e 0xba151c44706e6 0x1184231802f867a)) (q (w 0x1da4176c4a71052 0x241431b8857127e 0x1d8416383fb06e6 0x1dac3b987670ec6) (w 0x141c28283cf07a2 0x146c290876509e2 0x2bd21bec6c714a2 0x40c49f8395162a))) (q (q (w 0x7b4564845c87b3 0x156605786828827 0x13ac2a389411329 0x255423a459d89ca) (w 0x11ce16384728b83 0x192421445e1888e 0xb1c1d744298b96 0x2e40e8820a8bfb)) (q (w 0x100c4a5838e8bff 0x292302c80d10ae 0x296081856f0b36 0x186606380c10cb5) (w 0x189e0e5824111b5 0x192605c80bb0149 0x2fa375c2450a8d 0x1dfe10482070076)))))) (q (q (q (q (q (w 0x251a306c60d054d 0x40c4d149478206 0x15be081856e9297 0x15ca001c1030005) (w 0x40c3c145738206 0x15fe081857e8f07 0x15ea2bac1030ae9 0x40c2e8457b8206)) (q (w 0x174e08185d28ba3 0x165a2e6c1030b99 0x40c0bd45978206 0x16be08185ae82f7) (w 0x289a082c1030209 0x40c50449558206 0x28260818b029347 0x2792513c1031629))) (q (q (w 0xf143e141038206 0x53c0ba49e5879e 0xf243d44a2d80c2 0x15ec2de8146945f) (w 0x2bee2bd85d09483 0x28042bd85bd0289 0x279451741458102 0x2c0640a8216945f)) (q (w 0x1362581c06b02ed 0x64c26c4b1589a2 0x15ec2db4b198336 0x14143ae45b78246) (w 0x296a59bc9d70a36 0x2a8259cc41b07d6 0x141c3f24aa1888e 0xdb426a4b3b8a0a)))) (q (q (q (w 0x15fc1874b3d895a 0x20401e8345167f 0x1ff421c8023053e 0x194c1c9838f0756) (w 0x1ab435788570c72 0xd1621083730d56 0x9ec140825712a9 0xd7416182f29683)) (q (w 0x82c27484749687 0x10425a2c5ed116e 0x2d1e2a785550a6a 0x25425a4c11903d9) (w 0x25fa5a5c98f09ca 0x842db497f81a2 0x117a2dbc1e903d6 0x15cc05e41e783ce))) (q (q (w 0x5ee0bd8264817b 0x99620f841b0c39 0x84437381491235 0x22b605788ac9237) (w 0x2cfa55bc23f156d 0x14545614b4d852a 0x2c41e683a49587 0x18041534b4f8562)) (q (w 0x34410b42a78c3a 0x149421080828c03 0x2d4609f89088107 0x2d4e05c80bb167d) (w 0x1fd2547c2c1151d 0x15fc3064b55909a 0x12f62e984bc8c1b 0x2c3e2318b0f08c1))))) (q (q (q (q (w 0x2d5e1c780230c91 0x22601680890519 0x2d6621088170761 0x2941f984050c39) (w 0x12c1734b5b8aea 0x2d7e12d85ae96bb 0xdba5b0c0210241 0xc7418b849707a2)) (q (w 0x8f42e94317892a 0xc5c3f4431d8466 0x208440087f4862f 0x94c0fa436f900e) (w 0x101c2ce8a42892b 0x148224bc247132a 0x242a18bc7e9062e 0x15cc2d047e98532))) (q (q (w 0x269616389a48b43 0x260e16680bb1305 0x22dc10fc21f040d 0x13d40fa4a438bda) (w 0x2d9604d80bc96c7 0x2692024c04d0091 0xb924d2c807116e 0x12241514b67809a)) (q (w 0x1fd4273847296d3 0x2cb435686390cde 0xdcc1c744738842 0x2dae20a839c965b) (w 0x24fa524ca490501 0x4640f449419282 0x86612e821896db 0x81a5b7c2990729)))) (q (q (q (w 0x10941d54b71839e 0x19da5b9c2c706f2 0xa8422e4b758b2e 0xdec2ba4b778236) (w 0x2de614b82f286f7 0x9ea5bdc3f70885 0xdcc3024b7d84aa 0x223609c888c96ff)) (q (w 0x11d24e4c9c913e5 0x2ec2ba4b8189c2 0x260e0a189829707 0x69e0d381ab08e9) (w 0x168a23ac0b101c5 0x214a001c77f0006 0x28c2ba45a38532 0xa7c198838e90a7))) (q (q (w 0x173c323840a8663 0x2e1e58f83aa970b 0x7c25c4c03f02d1 0x157a5c5c119047e) (w 0x2dfc1874b8d88e2 0x2e3e21284270a4a 0x1434267827312d5 0xfcc2028b3e899f)) (q (w 0x6450c43f3813e 0x124c2488688880b 0x1acc0518b648923 0xd34295830e8927) (w 0x2f21a6c55f0aba 0x25ae01e80bd8d66 0x876296821d0ab9 0xe6e260844b0735))))))))) (q (q (q (q (q (q (q (q (w 0x166430182c30549 0xcb420586450c8e 0x102e288821a854b 0x180e20183f10c39) (w 0x2f2322c4a708d1 0x286601e86478102 0x14be2e6852f0d11 0xe4c1ca832d031d)) (q (w 0xcb62a58466831f 0x88e10382230d11 0x10e2233c1150b99 0xe45c44b1f963e) (w 0xec01a81688073 0x128a01ac039075e 0x2d962a48039865e 0x143422584c108f9))) (q (q (w 0xb2402a82f69713 0x11e609f84789723 0x23ca1f9c09907e5 0xc5c0c148f38172) (w 0x244618b89108307 0x1aa2423c317108d 0xc5c13746a9862e 0x23d618b88f484df)) (q (w 0x271a4eac31713a9 0xc5c37349c7862e 0x1d7e18b875e8dcf 0x3a005c3170015) (w 0xc5c009400f862e 0x276618b89d88027 0xaf251cc3171471 0xc5c53742bd862e)))) (q (q (q (w 0x289618b8a2494df 0x16024dfc317137d 0xc5c20b4581862e 0xc5e18b891a882f) (w 0x88a48dc1cf0d11 0xc9422141cf839e 0x8c359857f061e 0x246e294891a8447)) (q (w 0x2e4e08881b902cd 0x24fa5cac25b0ba1 0xd1c1794b9790ae 0x20e42fe43478696) (w 0x2a360968a8c9733 0xc5a49ec1291279 0x2e6e064831784e2 0x2a6628880c91531))) (q (q (w 0x2aba532ca6513a9 0x2e7647a8aaf84e6 0x288c53284f503ee 0x111c22d4b9f8a66) (w 0x2e8e13981829743 0x13d40928ac513a9 0x15b25d2c1f703fa 0x13ee27d81d71102)) (q (w 0x7a2440c2410a91 0x61413c4ba789ca 0x17425d4c1e90b6e 0x1b025d5c233047a) (w 0x2e9c2a34bad848e 0x2ebe26488f4974f 0x7e25d8c2c9075d 0x11725d9c10d0212))))) (q (q (q (q (w 0x9cc3c84bb5888e 0x2acc0fc88f509ea 0x26aa559c12d1766 0x2ec5d84bb7973a) (w 0x2e765ce88329763 0x60a447c0cd111d 0x5c45dcc1c5038e 0x2eee2d9812282e3)) (q (w 0x60a5dec12d1299 0x9da133c26d04ce 0x6c447a42778372 0xdb459e854f09be) (w 0x132426d41b1895a 0xce412788f51772 0x14cc256854d0a9e 0x2f06135822e977f))) (q (q (w 0x1e60a58079009d 0x12bc0bb81990aa9 0x69413e4bc3838e 0x8f408e81e8834b) (w 0x13040e384d6978b 0x1f60de807c978f 0x2b0a5e4c3fb0db5 0x229422d4ac383aa)) (q (w 0x23d413388aa914b 0x51e0d481469157 0x5ca5a6c29b1699 0x111c1984bcb82a6) (w 0x1b3a5e6c80310ae 0x15d43014bcf8142 0xe541c7809b0146 0xb1c4d383aa97a3)))) (q (q (q (w 0x24240a3855e97a7 0x42448186de828f 0x2f5606489108dbf 0x1b7c3e787390a16) (w 0x17f4426898a97af 0x2f6e4eb874097b3 0x2f5e210809517ad 0x17f25eec8790e89)) (q (w 0xa4c181484d909a 0x2f864e987f097bf 0x2540ff84bf1221 0x240c4b0812b137e) (w 0x2540ea8be10a16 0x2a643a244bf8832 0x1b7c20c8bd7097e 0x286448f44bf812a))) (q (q (w 0x27c3e783fb107e 0x12fc0ff83730dae 0x1a4c4e344bf93ae 0x17141fd8a588dbf) (w 0x149424b49bf86e6 0x7dc4b088aa892f 0x1f8422384970fde 0x1c1c0ea86931586)) (q (w 0xdcc3988afd0fb2 0x5b45b144978dae 0x53c10b8267024a 0x2a43c68061111e) (w 0x1c1c0ea80c9015e 0x1494123899a82db 0x12fc0b684968e63 0x25d20b6c9d717c2)))))) (q (q (q (q (q (w 0x1a0a24bc1f711ea 0x15662ac89030256 0x1a8c2a3852507ad 0x1dc420389951162) (w 0xf5e1b9823111ea 0x113404685c30305 0x25345de8625024a 0x1b1c24b83d711a2)) (q (w 0x27042b58ac303fe 0x142c10b814f0216 0x5b42ac81d50ede 0x110a0b6cbdb097e) (w 0x267a1ebc3af151e 0x250a25fc73b0512 0x11dc2acc4e1088a 0x170e1fd89988ad7))) (q (q (w 0x101c341c941124d 0x31c3c648ab848e 0xfe441f48d18182 0x11f24a1c3730842) (w 0x17143e74975898a 0x101c2a386a30ca6 0x1dbc29286d7048e 0x7140a581749333)) (q (w 0x96c0d287e09337 0x106c1ad85af14de 0x293c221823b0832 0x193c33686a31686) (w 0x128424f85f50c22 0x261c52a88b1093a 0x1c1c1b98299127e 0x2f7a0d2c247080e)))) (q (q (q (w 0x21a41d7838f0582 0x1a6c350835b100e 0xdcc12385491252 0x1384534499f880e) (w 0x1a8c1b4854700da 0x18bc45884430cca 0x101c52a838f0c9e 0x6f413e4369848e)) (q (w 0x246c2d7825b138f 0x1aec32b864d0bf6 0x16ba50cc35b0886 0x19c411d84770282) (w 0xebc31b863b101a 0x29bc18187e10582 0xda414984511432 0x128424f82650b6a))) (q (q (w 0x106420f899f093a 0x57c1b9883f154e 0x1ac12384070e0e 0x1b5c3e781a50f46) (w 0x1d6435989990fe2 0xa841b4445182da 0x127c13285b50aea 0x107c20d83730942)) (q (w 0x2654111838e86d3 0x1a8435188690ca6 0x106c20f83690a92 0x88e123840706e6) (w 0x17441a7805f00f9 0x1aec1ad8a190b22 0x128418185730af6 0x29542a482930542))))) (q (q (q (q (w 0xb042ca880d13fa 0x193c27085270a52 0x293447d891f0cae 0x101c0af83730446) (w 0x6943d1806b048e 0x26643f886d70f9e 0x114405d80b90d66 0x17e3b7816d0eb2)) (q (w 0xf5a03ec29f1709 0x1843d188070c9e 0x1e344d4862910ae 0x2bc15f87e10726) (w 0x2e7c4d980950152 0x14cc20c8707173a 0xdcc41f84210fe2 0x69622786d707f6))) (q (q (w 0x24fc111c3671151 0x193c5e6834c857f 0x23c42108345123a 0xfec1b9825d0b8a) (w 0xd6e217868e869f 0x1fc45ce8bbf09ba 0x1ac58387e1069e 0x1b42bf82bf0f46)) (q (w 0x8c447a81c50d76 0x1b5c1fd870706e6 0x200c198834c857f 0x193c270857f10ae) (w 0xd1448e855d013e 0x26fc2e288f10842 0xcc61fd837304ba 0x1324208842f0ad1)))) (q (q (q (w 0x2efc47a82bf04e6 0x1b5c19887f10e0e 0x111c45242bf8716 0x2543f081110726) (w 0x29945d289b316c6 0x21ac208849d085e 0x288c5df82bf1066 0x14cc1fd870706e6)) (q (w 0x2e405d83310fe2 0x6961c586d7034a 0xafe21088170ff9 0x1f3a1b4c3fb0dad) (w 0x1fbc3ac86b3034a 0xdcc5cc893e834b 0x17c0d2876e87af 0x26d434c405f82da))) (q (q (w 0x7f429f812d03f2 0x96c13b41a5825a 0xccc0c885af02ee 0x1a8c464823b0a92) (w 0x22c403085fb0b62 0x2bc44a878d0c66 0x20fc20f81a5012a 0x120c36b8247154e)) (q (w 0x6461b983f9025a 0x213a13bc29312b5 0x15241998225083e 0x23240798a4f0a8e) (w 0x22c42d8864f0d46 0x225459c863310ae 0x1b5c12381a5012a 0x1f3c1fc81910172))))))) (q (q (q (q (q (q (w 0x5b43ac86b306e6 0x6463b7805f0fb2 0x69609689b512b9 0x26c458284b50305) (w 0xebc160807911ea 0x23443148061100e 0x25405783930f1a 0x1e6241870706e6)) (q (w 0x10642108ab30fe1 0x1b5c1fd8079107e 0x1fbc3ec87cf06e6 0x8964b1818280f3) (w 0x11dc47a8445160a 0xea40b981390296 0x193c5e5843d0fc2 0x18a442b8061116e))) (q (q (w 0x25405783930f1a 0x120c3838373034a 0x4b436b87cf07f6 0xcce19e82ba834b) (w 0x6443f781a500f1 0xeca02fc05f0fb2 0x26bc1124079900e 0x5dc0d688f5160a)) (q (w 0x4b4035819182e6 0x8960608654834b 0x10f21d9c9410a8d 0x193c59b83f90842) (w 0x25243a883f914aa 0x113c02f816d0eb6 0x11464118ad2888b 0x7e2041c3f90105)))) (q (q (q (w 0x21e43e94595958e 0x1a6659d851a8b6b 0x1e9a427c45d088e 0x22ac3b3486990f2) (w 0x22961b980830d9e 0x2e405d83310ec1 0x2294364879b1286 0x2d8c28d48a58d66)) (q (w 0x1a62454c3b30462 0x48400d82f7058e 0x117418784a10b72 0x1384293845914da) (w 0x17c359815f1152 0xdcc49f862f0cca 0xfe452a86111686 0x44442741218532))) (q (q (w 0x24fc31786650242 0xdcc14c85b507f2 0x260c2bf412180be 0x21a222cc7f7061e) (w 0x111402f88a50242 0x19c03086408243 0x16e64b287e2888b 0x1fca324c0210c91)) (q (w 0x1fd42dc469990f2 0x201c34c83730842 0x1b641fd893f0c52 0xdcc09087a50fa2) (w 0x4b42ca412180be 0x213e43c87dc8b73 0x1d5409c82c70ad5 0x18445b8bcb02e6))))) (q (q (q (q (w 0x2bc4ca86550c52 0x120c20385b9012a 0x1d2c3a986c5025a 0x20c427456b86e6) (w 0x1d9a427c79d0f92 0x1d82452c6cf0e62 0x229404186c90e62 0x22343f248a586e6)) (q (w 0x190c0308bcb02e6 0x22dc2ac88790f4e 0x16d41fc83930c52 0x2a4057884f114a) (w 0x15ac1b98595012a 0x15660b6805f0242 0x15ac2ac812d109d 0x1566090805f02da))) (q (q (w 0x1f441fd85db0d31 0x19045e587e3058e 0x1b642dc8095015e 0x1f6c0968483088a) (w 0x17c09085590f4a 0x11162ba82648243 0x5722acc31115c5 0x7e40d68a37009a)) (q (w 0xf440358b0302e6 0x15ae4bc850709ea 0x48602f8add0241 0x3844598b1311e9) (w 0x165428d8b630a42 0xd1c00c8b5a8b2b 0x22c449682f7127e 0x197c33388070c2e)))) (q (q (q (w 0x18d422e80b90176 0xdcc22382c71542 0x29c422e43478532 0x213e28d805e8fb7) (w 0xfec2e28859127d 0x22dc0a2898a90b3 0x18d422e809f0cbe 0x1d5436284471542)) (q (w 0x51614c86b306e6 0x2cec36988590f95 0x57c1b98145068e 0x141c088816d0d66) (w 0x21d447a819f00be 0x14820a2c1090242 0xb342bf482f905e 0xd3c48f809f0132))) (q (q (w 0x20bc21083fb137e 0x1e7c3b087a70d92 0x141428381450e96 0x16543598373109e) (w 0x5160b6805f0242 0xd3e36489bf0f35 0x26fc3e5484f8f4e 0x2a8459d888d8da6)) (q (w 0x1414427850706e6 0x4440a280950a36 0x51602f81210b2a 0xdcc3688aab0f91) (w 0xb1c28287dd0b2b 0x1e7428d85070faa 0x6420a2c05f028a 0x12ca0c8c12d1166)))))) (q (q (q (q (q (w 0x64403380610522 0xe2c0a2812d0906 0x17e02f8add0242 0x178417984b70bc5) (w 0xfc3064121858e 0x12ce2f28208828b 0x1194231802d1651 0x178c278851a8bc7)) (q (w 0x7e22dcc12d0b72 0x213e27884f50bc6 0x83e1668143041d 0x26419880bb107d) (w 0x2296210837307f6 0x22a640388b708b1 0x2f72455c9650f95 0x17f2459c7390106))) (q (q (w 0x1ccc39e8703134e 0x23264b2873c8e07 0x1d0c0b688b30e55 0x22ce02f87410e66) (w 0x250628f85050e89 0x1494396874911f5 0xe3a396c3f90842 0x25043a0463d8c7a)) (q (w 0x1d0c43b87390e5a 0x1cb645982e900be 0x44409c805102e5 0x18b431a8bd90e06) (w 0x1cf439983730e76 0x18d602f874112ca 0x185449f8b4315e9 0x18dc31d857f10ae)))) (q (q (q (w 0xd1c3fa8bd30036 0x2ec464870386e6 0x1acc21086350172 0x1ce43a0816d0e56) (w 0x17c31687330e76 0x2b7402f874117ba 0xcca0b6c05f0e82 0x13c44ae8461025e)) (q (w 0x14fc41388290a36 0x2b741c58741089e 0x17c396874102da 0x5b6509838e80bf) (w 0xdcc49f88391761 0x138435185428667 0xa7c1c7863d1162 0x11fc3f04635893e))) (q (q (w 0x2ec416489a68e5b 0x23b40db85808e93 0x209e4e889d4836f 0x245433886af1325) (w 0x109c25c83ab0c76 0x275c3a848298596 0x19c03082909073 0x4b4241819112ba)) (q (w 0x22ce4d987e08907 0xaac23449418832 0x25043fe49438952 0x24fc314880707ae) (w 0x10dc1ad494186e6 0x5d40d9856886b7 0x93c47a8bb90992 0x9ac5dc4963974a))))) (q (q (q (q (w 0xe540f2845c9327 0x79642b88030c42 0x215c48a8bb117a1 0x1ddc2f285eb084e) (w 0x26560e5825d0412 0x289c4ccc11f113d 0x100c301830f0aea 0x23a4496499f87e2)) (q (w 0xb0e21382c315a6 0x23a605c80bb133e 0x23a24cac3731329 0xb9a474c29906e6) (w 0xb9e182830906a6 0x267e09782b308d1 0x245430e85fd020d 0xa5421384250c42))) (q (q (w 0x26543bb85e50bd6 0x14940e583730412 0x96c081499584ba 0x2c7410481e913fe) (w 0x18dc2f6858b101a 0x269e0e582410c7e 0x26a62fd858b1751 0x2f4449383f11699)) (q (w 0xb0c4d486330d4a 0x9744ca80bb0172 0x26560e5824106e6 0x7ac2248983144d) (w 0x2dfc33889150baa 0x109444b8b8f0c42 0x17942f485eb084e 0x149412e82090eee)))) (q (q (q (w 0x11260e5824106e6 0xc3a112c0c70449 0x149c51386111686 0xa641d98333162e) (w 0xcce1b983f90c6a 0x2c5c0f484571101 0xfe41208897101a 0xfc22249b18396)) (q (w 0x18dc10583af0ffa 0x26c05189b10bca 0x3243ac81cb0b1a 0x9043c58373016e) (w 0x262c3f0444587f2 0x19b4428813902a2 0x10f24e8c299162e 0x26c1b984590836))) (q (q (w 0xd2c0a244598146 0xdcc1d787fd0416 0x99458f892c828b 0x18444e587a28697) (w 0x5dc58b805100d6 0x71c49e81290526 0x1c1c3bd83170fc2 0x249c48987fc8ef7)) (q (w 0x1d4c341875c9227 0x163419987dc8d07 0x9041b986830106 0x1084489468387f2) (w 0x72c0a2491387f2 0x1a842498584828b 0xdcc4908927007a 0x15122c2c3f90482)))))))) (q (q (q (q (q (q (q (w 0x203431081e908a6 0x23a41d946a1912e 0x4e40ba806b0f36 0x9e446b82090372) (w 0x97435085f50bca 0x1f243e981cb0a4a 0x1acc12083730ea2 0x249c228858491d3)) (q (w 0xa02228c4211226 0x244a49ec44310ba 0xa322c2c2410b0a 0x2844df49139342) (w 0x27561b98a929397 0xb243a4803712d1 0x2d0c40487fc806f 0x289c2ba8af504ca))) (q (q (w 0x1d261fb809b0146 0x8245a1825716bd 0x18bc08e85ed0c2a 0x1d241ca889f0c66) (w 0xa6401b83f707d6 0x2ada01bc3730396 0x72c49287499132 0x17c3ad86d91013)) (q (w 0x21143fa49fd86e6 0x572509c3730532 0x16143ae4a19835a 0xec4d486b094ab) (w 0x189c15f825d15be 0x9042c6809b0396 0x295440486db07f2 0x2956359815f06e6)))) (q (q (q (w 0x174c5a68af5071d 0x8f41198a730f2a 0x26a42f688570d5e 0x2ec31f8637122a) (w 0x2d644b688290172 0x72c0af837304ba 0x128a52cc2c700be 0x1a842f244a396ea)) (q (w 0x9041b984490412 0x112612e81cb0a4a 0x1a860e587491399 0xebc3f082c10735) (w 0xccc3ec89a70bfa 0x20c2c687f10136 0x3244688759002e 0x9043c58373016e))) (q (q (w 0x16123a4c3f900be 0x1f622c2c7f10106 0x1b5a4e8c9d10ef6 0x29be3ac8a699012) (w 0x17c120837313a2 0x161602f85850e92 0x17c1b986350889 0x211c573444587f2)) (q (w 0x4bc3fe84ab0832 0x11143ec89a7133e 0x5c063806b0e0e 0x1e2c22487f111a2) (w 0x3243ac858d0136 0x17c12083f9016e 0x2b7a00bc7a30fde 0x1fc2222c9271046))))) (q (q (q (q (w 0x11261fc824108a2 0x137c0ee890f1465 0x28b4093819b0f1a 0x1d7c0e3844d02ee) (w 0x1c1c28883170ef6 0xd2a0cdc06b0fde 0x2ec2b985750c12 0x193c3368459028a)) (q (w 0x26c431a85e50c6e 0x1634051809b06e6 0x29ba1a5c24107f2 0x17c12083730336) (w 0x5e00b87a30fde 0x11220cdcb870871 0x1dbc3e78585002e 0x275c00bc05f0fde))) (q (q (w 0x72c5e78aec8893 0xdcc3cd87510532 0x1632228c05f0482 0xcce1fc82410666) (w 0x19b419981210ea9 0x261c58b849d0c22 0x90435983730532 0x1d2a090c3f900be)) (q (w 0x114409083338696 0x5c56e86b300be 0x17c56688e88243 0x2b34341434b889e) (w 0xccc227805f0d66 0x2b74359805f0696 0x1f4a090c0170242 0x146c3cd8505132a)))) (q (q (q (w 0x1acc0af875115ba 0x21e452a805e8667 0x5c0908333002e 0x1dca090c44900be) (w 0x1d8428d85050106 0x11243a3801715ba 0x1f4200bc1210ece 0x486224877113fa)) (q (w 0x25943cf4017802e 0x42c0b7433395ba 0x2b743d3434b8212 0x2cfa228c8790893) (w 0xbda22cc2cd0596 0x1854080801b8036 0x18bc11e82330bda 0x227c1ca8aed0c66))) (q (q (w 0x16ec0a341018396 0x175c2b9880b1042 0x72c44f81ed0536 0x941ca458584ba) (w 0x225c42b81ed031e 0x83c51381ea831f 0x173c31182570466 0x225c5e68621061e)) (q (w 0x72c00b853f06e6 0x72c259844700be 0x169c2d9462380be 0x8cc09183eb01ce) (w 0x405c8579047a 0x63c0f581ed0726 0x20240e5889710ae 0x1f41c9400186e6)))))) (q (q (q (q (q (w 0x225c42b8ab7072a 0xebc01282a480fb 0x2adc0f683950726 0x17ac44b8857122a) (w 0x72c1b982090bca 0x63e4c286aa8247 0x15fc152c2a11331 0x11c455843eb944e)) (q (w 0xe3c2af81470c52 0x9e22bcc373068a 0x17ec40184a503ce 0x1ac435581790342) (w 0x2bd441481471482 0xdcc491857907ee 0x97400b853f02be 0x15cc2dd8a270cfa))) (q (q (w 0x26c05182bf0176 0xfdc1a6417980be 0x2454358838f12da 0x17942f585ed10ae) (w 0x1a9c4a941a186e6 0x9740d081790f2a 0x17c15f80bb144e 0x51c48b890482f3)) (q (w 0xc3c1a28829069a 0x68602f815f06e6 0x14ba0f3c6970ff9 0x2f140cd84470282) (w 0x162c403864f040e 0x18cc31488570bda 0x11c40a341418396 0x201c410896d0abe)))) (q (q (q (w 0x17b42b989230b76 0x227c3198629023e 0x2ec12e8373072a 0xe4a0a3c2bf0172) (w 0x47c57d41418282 0x72c576889f047a 0x97403e84b28337 0x72c1b98427084a)) (q (w 0x1e2c01b894087ef 0x27e43ac8533006f 0x106400b84210fe2 0xb344b4447180be) (w 0x12ce45984a58286 0x1e2c1b98af5144e 0x27e43ac81cb0a66 0x95c12d8afa8a5f))) (q (q (w 0x8245e281451306 0x17b42c58807116e 0x14bc1c786330c52 0x27e43ac81cb0f16) (w 0x28c04d8373002e 0x12cc2ba414580be 0x11c40a2829f04ca 0x107c3c5809b0146)) (q (w 0x27e43ac81cb0a66 0x106400b84210fe2 0x8ba0a2c37300be 0x13d4042817101ca) (w 0x4e401f87910336 0x82c1d7825504b6 0x8cc2f688070412 0x18cc31481110462))))) (q (q (q (q (w 0xdcc1ca889f15da 0x1d640e587070f16 0x5c299841913f2 0xfe02f84210fe2) (w 0x14c4073808509d9 0x188c25282570aea 0x5c29f8373088e 0x16a4459805f0396)) (q (w 0xa8413285d50b9e 0x1e8c035803f053e 0xdcc4048145006e 0x14cc20d841f0f16) (w 0x10843f889f90eb2 0xde02f8419002e 0x1f844158a73059d 0x17b445b87f11366))) (q (q (w 0xa7c1c786330c52 0x1e2c3428af5061e 0x2ec05c83eb0396 0x1d643b780370752) (w 0x106c3f8853313f2 0x10643e78421083e 0x1e2c00b805f06e6 0xfe0e58af0806f)) (q (w 0x1fc4042c9cb0dad 0x1b5a073c05f01cb 0x5c602f81458142 0xdc0b885c30dad) (w 0x23c40d0419b8f9e 0x9740bc829f071a 0x28c2bd85bd144e 0xd6a0bcc05f0136)))) (q (q (q (w 0x14cc4d984c1167a 0x8be12b8b948343 0x4e41c9862b1385 0x232c0ba83e9096e) (w 0x284c3d1806b1786 0x12bc0e38bc70fc2 0x1c1c1b98759062e 0x5c02f837314d2)) (q (w 0x1dbc0b880e7016e 0xde01b87cf0336 0x39e212825d0245 0x48e3e7808500bd) (w 0x215409484ff12b9 0x48c3f880c91736 0x1f6438380170eb2 0x17c1b98a69006e))) (q (q (w 0x174a01bc76f0f9e 0x25d40c14123938e 0x10844fc87f082e3 0xfdc073419b8832) (w 0x17c2108bce81cf 0xc5e5e7805e8467 0x1b121f5c9d70ea9 0x296436943f793ae)) (q (w 0xfdc15f80bb02f2 0x1acc050803712ca 0xfde18b823300be 0x1e744d582311255) (w 0x2ec513817915ea 0x13bc12e82bf1052 0x1e7c4eb851b0e96 0xdc1b98add12ca))))))) (q (q (q (q (q (q (w 0x8cc02f86b3002e 0x1720bcc3f7062e 0xc3c17b82f306c6 0x15bc2bf86110b1e) (w 0x2d3408082a500fa 0xea403ec1cb0d66 0x109407380bb0172 0x17c0af8373084e)) (q (w 0x1acc0bc80170a7e 0x1584237892281cf 0x14ac2f686af0c42 0x1f431f8637122a) (w 0x22ac1638829125a 0x39c0f380bb0172 0x20e40e5825d105e 0x14fc02f815f06e6))) (q (q (w 0x1f60bc8017006e 0x176c3a983e914f9 0xfac27782c71426 0x275c21089650a36) (w 0x1f400b803702f2 0x108414c814681cf 0x1f54376851a8203 0x29642c2811112ca)) (q (w 0xafc05d80b90202 0x17c0af837301ce 0x5c01b86b302f2 0x1d2a00bc07d0842) (w 0x5c073c9d715ba 0x5041874233806e 0x15d414f860915ea 0xa940a385730afe)))) (q (q (q (w 0x2ec12e842106e6 0x24b20a0c2bf0172 0x18dc3558923171a 0x20a40a080010bca) (w 0x1acc0bc815f06e6 0x2ec12e80170842 0x8cc02f807d057e 0x601b80170666)) (q (w 0x5b200bc3450699 0x215c40181e50a46 0x459b803680fb 0x51e05086da8283) (w 0x1f920b6c8310a31 0x202436d417992ca 0x50401b80010b6a 0xdc43c837300be))) (q (q (w 0x111c14c807c8003 0x146c282877280fb 0x79656e87608283 0x1292119c8b70039) (w 0xa6444e42a58176 0x226c1c943178232 0x177c45889248667 0x4f41648968868b)) (q (w 0xfae4b2876a86c7 0x146c4b2850b0ea9 0x10961b389ba87ef 0x19a432f85c90465) (w 0x72c223811908b6 0x73e40581ce8467 0xa8a213c50512f1 0xa8e174873b0c5a))))) (q (q (q (q (w 0x12dc20c8b5508f1 0xb1c29985650f22 0x11c627488a688df 0xc5e08c8299062e) (w 0x1972252c2831699 0x18cc317858b0cca 0x13b6261847e8967 0x1c5a1a2c34503e1)) (q (w 0x2cd4078452f87a2 0xf6c34745318146 0x2ec09e89388ac3 0xa842388530827b) (w 0xc3400b45798146 0x28c513860d0616 0x19c45bb801c802f 0x17942f488030ae2))) (q (q (w 0xc2e0e58119088e 0x21fc5a3833909bd 0x2d14314430d894e 0xc5a26fc3930c66) (w 0xb4c27645858916 0x163e1be876e89db 0x2c243a080850f9d 0x2c240d087f0810b)) (q (w 0x9ac0c14085810a 0x4ec10e85d08b4f 0x1abc49181e9178a 0x18fc48a85ed0b16) (w 0x15ec1998017120a 0x4f412e81190a62 0x2e41b981cb0842 0x25943d14017857e)))) (q (q (q (w 0xb045584085810a 0x87628a8b00827b 0x8ca298c4c31435 0x12741f485798af2) (w 0x1464277854f0aa2 0x1d7408c848707a2 0xdcc3d387dd0fca 0x46424385788b53)) (q (w 0xf443ce879f0e96 0x21ac2a8849d07d2 0x275c2d485331186 0x230a2bcc08506e6) (w 0x15e43a285a990ee 0x1ff432383928af3 0x172440388b1006a 0x1084334865f0cce))) (q (q (w 0xc2c5a8403586e6 0x16f612e84870b77 0x12cc0e584870ea9 0xcce08c83930666) (w 0x1acc3ef80170ea9 0x8cc01a845a802f 0x28c00b8487088e 0x1b441b981190666)) (q (w 0x153c2a8849d07d2 0x25e200bc58f1396 0x16ea00bc01709de 0x16f43a5403584ba) (w 0x1b12259c79d0f3e 0x28c36984870466 0x12741f483330142 0x13bc3e4854f0aa2)))))) (q (q (q (q (q (w 0x275c259801702da 0x15e4042858f06e6 0x2e419886c2802f 0x1cfc119c2bf0176) (w 0x1cac2c784870e5e 0x1cf439c873b13ae 0x5e0428579002e 0x1994198c4871741)) (q (w 0x7c410085dd093a 0x132c26a43338232 0x1e7c21387e48967 0x6fc2b881668997) (w 0xa940f48a090bba 0x72c09f830b0146 0x13bc3f6875d0666 0x163c1b985191186))) (q (q (w 0xc2e24381190d66 0xf443a588090d91 0x163c11883730616 0x1e7421387dc8617) (w 0x1f4a185c4cb0616 0xc2e185816d0a0a 0x1d540e5825d1261 0x272c36244278232)) (q (w 0x8c42138487006a 0x4fc46d44278b1e 0x1f543a984cb8396 0x109e2c78231084e) (w 0xccc05080350d89 0x163c1b987cb090e 0x109c0b684ef0f92 0x8c404289d70616)))) (q (q (q (w 0x21bc4b34017802e 0xd612e88db04f6 0x1cbc39f82330b1d 0x16a43a287390e56) (w 0x1cec39e848713ae 0x159a00bc085002e 0x105c13784c70ac2 0x21ac2a884af095a)) (q (w 0x5b628885330e0e 0x1b5a119c35b13f1 0x22d41c9430b847e 0x177c33288b10662) (w 0xdcc18581f10bba 0x1d040a281190b1e 0x5c3ec80850fc2 0x1b5c0508344810b))) (q (q (w 0x4641b980850462 0x1f3c00b87410fb2 0x2c444d54017802e 0x146c25384ef09e2) (w 0x1162185c017010b 0xe441ea81cd0656 0x104457683971076 0x1f8423489430526)) (q (w 0x68436b8111022e 0x21ac10083e90462 0xdcc1c5853312be 0x66c3c587e7094e) (w 0x118a072c74101ca 0x3920c9cb0f0326 0x1e8c3a087cf028a 0x1f3a00bc0170616))))) (q (q (q (q (w 0x1d64072c6d71012 0x1d042c78373002e 0x14bc28c40178616 0x202436041cd8a16) (w 0xdcc0e687110403 0x1c9438e870f0b1e 0x22c44484017802e 0x1f416386670c22)) (q (w 0x1f943f687150fd2 0x1acc17483730fba 0x73608c863080fb 0x16143a988090da1) (w 0x732185c58f06e6 0x2b0403e41cd8916 0xcae1b9848b039a 0x11bc199c26b1745))) (q (q (w 0x1d4c3ea85050912 0x12bc19586fb0fba 0xcae1858373093a 0x21ac3ee848b00f9) (w 0x1f618589650656 0x7a41ec81cb0ead 0x162c4588b431722 0x1a2c33486670c22)) (q (w 0x122c08c829908be 0x7a2195c6b306e6 0x2bd42c587db09d2 0x2e441ec857f0c66) (w 0x1a2c24686111686 0x122c08c82990656 0x26c05186b306e6 0x28411886d10657)))) (q (q (q (w 0x251a03ec07d0616 0x185c29187f51686 0x154440388210922 0x117c1f4865f0cce) (w 0x163c2108373039a 0x73614c81190916 0x1d54314882110d9 0xfa429189d5127e)) (q (w 0x73424e85550a9e 0xcac0f1823d12ca 0x10841b9848b062e 0xb1c56d41cd8b1e) (w 0x8f64b287d483c7 0x734185c75303c6 0xc5a0e6c58f00fa 0xc2c1b9848b0656))) (q (q (w 0x163c03e81cd0462 0x12fc3248bd880fb 0xa8c09f834707f6 0x1cfc35983730e7a) (w 0x259439d848b0e56 0x1f600b89d700fa 0xdcc2458bcf062d 0x1f43e4801700fa)) (q (w 0x1f6042807d0e72 0x1c442c783730401 0x1f4387871d13ae 0xdcc0a2858480fb) (w 0x64c0cc830c810b 0x129c2258b0f08c6 0x215c49286d68327 0xdcc0cd87f50c6e)))))))))) (q (q (w 0x1f640c987e10f9e 0x1d04392838b010a 0xdcc537801700fa 0x1f43e787410b1e) (w 0xd0c0cf85ae802f 0x2160e58ab680fb 0x23320c9c8211415 0x66e133818303b6)) (q (w 0xd8a0e6c82112cd 0xf144bf42018176 0xc2e0ea88ac8547 0x242a112c0c90449) (w 0xa1c3c1430d890e 0x50f 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6235476935654773530689),(1,6287759922768338584462920419164164),(5,119860593524869),(7,119860593524871),(9,119860593524883),(10,810728206269186100),(11,1139509673046237269),(13,99135754459968184181366789),(14,59488956659663841706005026728650768388),(19,68916741616796748334940308),(20,118760477474949),(21,103366241173637),(23,995412079304810661),(26,4685896368825353822246),(27,9150346227178059522133),(28,1639370194458026028),(31,11437553318590417379350),(36,9076770979996205637767),(47,6235476935654773530676),(54,250091696365813772688004620293),(57,14315015698960621871108),(60,15237433991083321770006),(62,512560070679870683213390626860),(65,38388006895679902000422967),(66,11363577191111229612061),(68,7342691439533838475398),(82,19949194611137382822494212),(86,959366236768223379),(94,243207025469734916),(107,999917878962151559),(109,74961592143371466979074180),(114,9149967911612603359285),(115,16710697014),(119,119859452272786),(120,11363649242107861958661),(128,1416234810301584857626251977925713067604508692),(129,28317776298909169624835092882556359134184931999748),(130,262462330902642123870004674578),(131,218259904036963),(144,76168562193723186725183573),(145,8296297841557608422543782725386257),(154,810742502202318980),(155,1026915284316102788),(158,15237906891035434999890),(160,16711139392),(162,136345146531861),(163,1143983580289343509),(172,819750800968704134),(173,1035923583082487942),(174,1035927981531652230),(181,13023869716791220813832),(182,1148557009844928695),(184,74357461319977529968476322),(188,139654687866982),(189,38085074311363111413989420),(193,102266259734690),(195,1783494729120989230),(199,14130777971496369930290),(200,1139536611954204808),(201,227057674838110),(203,15973613741),(205,1121496924207546530),(208,1148557009845280969),(210,9335083936124767641762),(211,13208337187768711503919),(216,9335178513917307953314),(219,631425893818114609917518667938),(230,1860056471401119795),(231,15237452002731508555814),(233,11953940565911115702276),(241,314467903397401870129397424169),(242,16710697024),(243,28412966877252667945926678),(256,26297162171439285639913479),(262,2398355982998929981462),(263,257522661221316971963724513287),(264,104465886920854),(265,1040435979809603750),(268,314468205850118613582657953800),(270,1071983717189468310),(271,886458763716739087169086742566),(273,1535780805421899793),(274,10134519862),(279,14905446628856175190060),(281,1148557009845059767),(285,1711436584052023325),(286,136904499314788),(305,139103590383780),(306,119687567288493311217205314),(307,105015642783906),(311,1148522920622260386),(315,15385471835326009483324),(323,32039670540121858879045636),(324,12581143384562709635110),(325,887298196832829572),(326,896305396087570564),(327,950348591616016516),(328,124804368744580),(337,122060220833975),(338,3800421137435417001991),(339,2150187984958800258232302042628102),(342,7969930301278451204229),(349,954875284611965060),(350,564566552341255224669725327508),(351,38386973832974677137874966),(353,314474552120465865215484370999),(359,1648386740299874350),(367,1121518367436087431),(369,963883583378350214),(370,1035941177416278150),(371,69521204585161854402232454),(374,9335174023513498091720),(381,31435650392705809278074888),(384,9408956488511255027847),(389,125906363785349),(390,13134545706772720951337),(391,15053020595190753755202),(393,923326993851793540),(394,16913244372),(396,932334193106534532),(398,15089914069593136472110),(399,986377388634980484),(400,119860593524899),(406,76473007717346079250292900),(408,13134568225872583925796),(409,140200551743650),(410,126035128835749417312296977),(420,13208337187768711651407),(421,11812544675),(422,8276168942867201469388755357417534),(423,7379269634470957350932),(429,140204377366732),(436,136345952165973),(439,124826276812127629019258942),(445,14647106653327127003140),(446,16980582464),(449,8412688192242479177875),(461,140203236565190),(473,309521885785499995704404811836),(475,999917878962077846),(478,1148536666665328775),(491,31133566511758590756855830),(498,986407079945396372),(501,16710942784),(505,262471398990104467994314973190),(507,16710942774),(514,10920940888539839766533),(517,9408695262138332397718),(521,257522057164172478927826354196),(523,9408979019151762096290),(530,99135754568056224505733137),(532,311992929976338370547801489474),(546,314474552489432276284576596023),(548,139654687866952),(550,15436906723),(552,16711139400),(556,2150190460839210870385628521054212),(563,119687567306487366009823269),(568,257522056684620191652565516308),(569,314474552969101674194794111049),(570,972894627567829125),(572,108202919607636518030991401),(575,130857387475110),(577,139103590326441),(585,3136189716049103593478),(586,9297996782198054027428),(587,7047471485557815918740),(588,972891882211819653),(589,1148555905367113890),(593,32947139744644019507281964),(594,262470492295739760873408970758),(601,129756332417199),(606,33551602663459632861003820),(613,38387195094810625283891241),(614,1148544913740783817),(615,140204712976559),(616,1144045712428351662),(622,140201625723056),(623,18278994567684829549106728632414552084),(630,127007486189734),(637,631423777164660392066855305378),(663,1121515615501746216),(664,1108012517094449353),(669,140204578349204),(684,68916741666350639430566020),(692,140203706269886),(693,616563056158162221608379687076),(695,1751936540138848260),(696,3481897),(697,1769950938648330244),(698,1787965337157812228),(699,1860020734655873062),(701,1823994134176776196),(702,3318039),(703,1842008532686258180),(704,9335178522162974015650),(705,15385147558008749203476),(707,31133308234815862091358230),(708,11400650838089163833364),(709,3547445),(710,4612100396326377136148),(711,2072640),(713,1148555359436914878),(714,8412287309745652146246),(715,1751958533056086060),(716,14352044320389790793794),(718,37782326446705681365180436),(719,3186967),(720,3173137230899041058820),(721,107598235323379625314820132),(722,3514653),(723,1148522920018280610),(725,3318043),(726,9335025395928628043977),(727,262470492037476332793191841836),(728,3547421),(730,16711139424),(731,51177306242105847302383458256748167174),(732,9187509989583680348329),(736,886458763938104537795170590758),(738,12987079838376353505309),(739,10957834394281592782856),(740,3547433),(741,14499618272979467206722),(742,1783483730447679532),(744,1819512527466643500),(745,1842030525603495980),(746,14942340130748496445506),(748,1148553160883421371),(749,38386973855493776128655380),(752,108202919607636520111628361),(753,8449626715836416032917),(755,3137847),(758,3547447),(759,31434469665959508711882760),(760,756685010740740136),(765,3547457),(766,12618036865013211799574),(767,1396163716931960851),(768,1108003718115508390),(769,119688268305299409180672066),(770,15385147574503101579341),(773,900800198816596040),(777,3449161),(778,3481929),(779,3514697),(780,10134519904),(781,954843394345042004),(782,14610298737421724516418),(783,1121518367436087446),(784,1878068121400131634),(786,80273342496832),(787,4686035980413466746918),(796,3449175),(798,267426484283635825972804730948),(800,1134987379439861884),(801,1143994578694602878),(802,139103590449316),(805,963850593599782998),(808,31435650392705809278091332),(809,3514721),(810,819735405523927094),(812,1035908187637710950),(813,80273342496864),(816,126034501659974905484714052),(817,3121509),(818,3481957),(821,31133566412661804285370376),(823,3449191),(824,3481959),(829,32946918275626545650696196),(831,1765480330611507246),(835,990910679573217413),(836,1860053722890649650),(837,126034354072493372836585513),(838,8449581680390435315848),(839,136354073264332),(840,125909249663177),(841,136351724003460),(842,1040455772025577638),(844,138555176239228),(846,176478126571600),(847,1139548160584810669),(848,37782068178780599597047837),(852,105015844151461),(857,67),(879,77078171409751418980286596),(880,990910679572062229),(881,1031423831812767891),(882,7748474781954932375699),(883,9408663734191759048854),(885,14020088513049064382509),(889,127008023060627),(891,1855518784765788208),(894,4612235510914549817373),(897,649855940775864581857919540781276209951488083643489992710),(898,99515802632276),(901,257522661627167870579594543126),(906,9371972920119111884869),(918,1117023562760503398),(920,38388006841633956350369812),(954,129757741613093),(955,38386863152510234679238678),(958,120960709206197),(959,93702007797182400056147986),(962,1108005919353659542),(963,9076798003793396162710),(964,1032498818955718821412696924228),(966,136349240836228),(967,8449626707038980866180),(970,1720444883154198590),(985,981901280825409620),(992,981902380337037398),(1018,12618036868861838114889),(1019,12618036870511105556559),(1020,1107989974220185750),(1021,1720444885033271358),(1022,1540282755446382614),(1023,1878069770868924493),(1024,1720444882952806462),(1025,3416421),(1026,4686022485558174400572),(1027,3383639),(1029,3383607),(1030,3416445),(1031,1715924790651093072),(1032,4686036004055785652309),(1033,13208364209366676987945),(1034,130857387319462),(1035,103670074941846170930438166),(1036,140204713017564),(1037,12544348973408069525524),(1038,9408839395470833500310),(1039,140202229817554),(1040,3383679),(1042,968391031363379333),(1043,1148553159809269922),(1044,38387232159450403762200638),(1046,14563311688),(1049,140204712886460),(1050,990910679573217461),(1051,2109625644956638041457145573326868),(1052,16710893622),(1054,4686035991409254187037),(1055,3579091739247999860758),(1056,3137889),(1057,4685968444013859700798),(1058,1544781406935744532),(1060,16711999704),(1061,37783433305389451108974621),(1062,13245226163519336554518),(1063,9113723013288842141860),(1064,140200014823574),(1065,119989023840511190087385094),(1066,140200014921878),(1067,3416405),(1068,314467298934492069413020835869),(1069,1544788004811014224),(1070,2892097),(1071,176478126587984),(1072,29319919473864323361112112),(1073,2629941),(1074,1391648023146627120),(1075,8523368657784919367830),(1076,136902620463176),(1077,140204713017532),(1078,14093884496543291547703),(1080,2629943),(1081,81919253839900),(1082,135802303979668),(1083,119309091799092),(1084,2089209),(1085,16711876791),(1086,136349441753140),(1088,14020088505352482988085),(1089,117110606307475),(1090,7933005284632488460420),(1091,139104998891581),(1092,125908377215123),(1093,968371786755506323),(1094,8486074287140001980436),(1095,104465886945415),(1097,68916741666347340694356100),(1098,12544902944752088555602),(1099,3416373),(1100,2793781),(1102,25692699239112873404039188),(1104,14564270166),(1105,14563328072),(1106,1416241617112281756156566641793189840205094933),(1107,257522057164249056065618214932),(1108,37726193094674034116331834788630563544042649567236),(1109,16710942816),(1111,3579082728199984545812),(1112,3514709),(1115,3383655),(1116,2941285),(1117,4686035998008270356542),(1118,116010759012502),(1119,13171443699621292458022),(1120,9335052421375286984858),(1121,17114800344),(1122,95119098544264),(1123,115465033918152339079282710),(1124,136901278089268),(1127,2398355985748178935846),(1128,16644235396),(1129,14020097521897922011165),(1130,9076816019291618558130),(1131,11437553318590417354790),(1132,226503757905980),(1133,4685765761687045423142),(1134,1589840494832894014),(1135,1031448573777617060),(1136,9076816018191502762162),(1137,972890232944361608),(1138,972894631259349128),(1139,1387154318989631508),(1141,31435650401713008532832264),(1142,1148557009711120606),(1143,4685896367176019271718),(1145,1396163717401862163),(1146,1139514621721690274),(1147,3449129),(1148,38388006895683748747452445),(1149,4612235510914550038588),(1150,4612235510914415722556),(1151,1387141674270367780),(1152,2150183033198643116711202311913476),(1153,100617461989524),(1154,12618144956902162448454),(1155,257517220870620737397615394824),(1156,1396149973036736550),(1158,4686022487209388245054),(1160,9076622342513583374484),(1161,74356280534697629862477956),(1162,3514711),(1164,89464348029142593159110694),(1165,15237573608719084118071),(1166,4685909894469455069254),(1167,3579091739247999860806),(1168,4686035998007800537158),(1169,11437553318590417379366),(1170,12544222866021097578525),(1171,1711437685778513980),(1172,4612172460519632535612),(1173,3579091739246523301948),(1174,1540282755446382662),(1175,4612235510912603635741),(1176,2398355985748044693540),(1177,2398355985748044693524),(1178,16711868629),(1179,1148553160883396798),(1181,257515709381291302889053274120),(1182,3579082725450198777904),(1183,12544240884268099321929),(1185,125907840344228),(1186,114860497212360430753120276),(1188,8412616117598292582454),(1189,314470321470415540720478142508),(1190,103366375415972),(1191,1950092727203282982),(1192,562996686222671901),(1194,14905446628855839596585),(1195,37783433282889047305846804),(1196,1711436584052219964),(1197,15385147558010427047996),(1198,139103590695076),(1199,140204712960220),(1200,99517749108884),(1201,631425892784804178673053892744),(1202,2040039),(1204,26297162157928486757777430),(1205,319785261900906500),(1206,12618144956902162473030),(1207,819708464737198134),(1208,1540278906014556182),(1209,4686035995257544867895),(1210,1108012517094187174),(1211,16712122581),(1212,16712122569),(1213,127005875388591),(1214,16711868599),(1216,1441187618913329169),(1219,309517654545131344502293340220),(1220,972895731307806868),(1221,13208332683068834390054),(1222,1585336894333083677),(1223,4612235505416387600413),(1224,15973589168),(1225,1148522920219582626),(1227,1121523316177813670),(1229,96218609942663),(1230,107598235323386772274618404),(1232,1107994922022486151),(1233,37480722140567033904218156),(1234,124825428261900238379884582),(1236,589385676195812714953657517110199597547526),(1237,139105000005820),(1238,972894631594852533),(1239,124807187701924),(1241,140204511650014),(1242,124806717800596),(1243,118211795779765),(1244,1148548762367180966),(1246,2109625640725028683870277619466262),(1247,4685909891720541347860),(1248,1107986125795221654),(1250,1040435979809628310),(1252,58488607987598038720321357927275839532),(1253,4685909891720541544477),(1254,12544348966810663952413),(1255,1108016365720871110),(1257,17114259637),(1258,31133566520768538924982345),(1259,2039991),(1260,9408979010357816631458),(1261,38386973864503724162400276),(1262,9408956492909435797708),(1263,108202698242201285109932073),(1264,136354408882380),(1265,9335169512216416821431),(1266,14564368470),(1267,208915598762076),(1268,972895730905170070),(1269,1711436584052031547),(1270,9408965508355497582782),(1271,136353871487108),(1272,1148557008100319415),(1273,37480722203628425615786028),(1274,103366375415956),(1275,9076798001594171465878),(1277,14020966716625669070893),(1279,1711436584052072507),(1280,13208337187768711176199),(1281,108202698242201286787850313),(1282,1396220891536703526),(1283,13134568226422474448964),(1285,210015244607582),(1286,1071983720075550921),(1287,1148544913740849353),(1288,13208337187768912502791),(1290,945892588104301574292467490895),(1291,108312969494662),(1292,1035927981732978822),(1294,1112492474201571476),(1295,1603340298196131908),(1296,9298140916629932490900),(1297,140204712566957),(1298,65894390187793823386845316),(1299,15089819494550180372486),(1300,1139540462862303419),(1301,9150557956290641444996),(1303,136903760986196),(1304,8523368657784785150088),(1305,136354073288905),(1306,68916741670855888258367620),(1307,68916741666347340694462600),(1308,9335178503470605254818),(1309,4686035998008270356540),(1310,2941239),(1311,122408425186410819356295234),(1313,1072180899449401205105204060198),(1314,1121517267924459668),(1315,1400689310483333182),(1316,3579091739246523285552),(1317,77078245480477032680317118),(1318,1585335794821480533),(1319,1585335794821480477),(1320,2040023),(1321,9297978721614351212598),(1323,2398355985748178911254),(1325,3579091739247865643028),(1326,69823657410009289765077124),(1327,4686036005155297280085),(1328,1720444885033402462),(1329,140204712829133),(1330,9408965512753543741602),(1331,106397573658627413702680644),(1333,886461786031288140784655122479),(1334,107599010100150317097787465),(1337,11437445232199360462895),(1338,11437445226701466550279),(1339,1148538315999994054),(1340,1148553160413692102),(1341,14020088513050138124341),(1342,139105000005852),(1343,13135149190774271000644),(1344,9076798002144061571255),(1345,4612122919274464043068),(1346,4612122919273994035229),(1347,7785431311700773118084),(1348,8153897781426362400790),(1349,37782510954696409709248534),(1350,1031432078955454612),(1352,125909249466541),(1354,129757876101284),(1355,2535556245424471096730552237522982),(1356,17114579127),(1357,129757876101316),(1358,9076770979996407218326),(1359,15237474531176885067814),(1361,31133566480230643780583444),(1362,12544240884268099248148),(1364,1387141674270367764),(1366,1535760461839351828),(1367,17114579119),(1370,17114521813),(1372,8523368657784919343254),(1373,126035018141776923609833493),(1374,8449581680390569533588),(1375,17114456254),(1378,140204713099439),(1380,2924853),(1381,9076770979996205965462),(1383,972894631594926228),(1384,1441187619047546897),(1385,14093884498192558989367),(1386,15385134050509878386741),(1387,9076798003793396162695),(1388,13245334237813953413158),(1389,314467903397401868480129982505),(1390,2040009),(1391,115457101809195093984813111),(1392,1139528917520589001),(1394,118209647952019),(1396,1071986467646464175),(1397,117110136520868),(1399,1071983719337238694),(1401,2695489),(1403,140204712960188),(1404,16711753911),(1405,262463237744553761983627837444),(1407,1441220604597878837),(1412,16711999689),(1413,59489605699247644798192750719882567717),(1414,140203236311206),(1418,76775497444674020832575662),(1419,15385147560759206117436),(1420,130855843766437),(1421,14020088513049064284205),(1422,15385147558008279416877),(1424,140204712763580),(1425,139103724937380),(1426,116010624778388),(1427,140204712976574),(1429,136903493329060),(1430,1531274456680013892),(1431,1585320401322975249),(1432,2040021),(1433,17114800341),(1439,262470492037476332790507159556),(1440,122113314174702019414515753),(1444,11363649242107862130708),(1445,562997787881807901),(1447,120960574890117),(1448,11437445230550093045801),(1449,2150158273491163044391432973639684),(1451,462799306899207946952516221462738133770261),(1454,1035945575865442455),(1456,10773132750418941878293),(1458,940944446718610369150523506732),(1459,1035941177416278183),(1460,255046176864326375480163336233),(1461,76170370389032406965911748),(1462,11363649245956354228265),(1463,12544240880419607224340),(1464,1396149973305188390),(1465,12618144960200965808201),(1468,99135754586074471910154310),(1469,1585320400853270605),(1470,175934678769724),(1471,15385147574503235821645),(1472,13208422760010325221414),(1473,119989097627488584571437060),(1476,140203236565158),(1477,93091014645392451370721300),(1481,10921269719486788083750),(1483,15385039471619370270793),(1485,1148518521837527202),(1486,9408979010358152175778),(1487,9408979010355534774420),(1491,114859316620739711664037924),(1492,3568538476257635046128936893837132156448686086),(1493,14905446628856040955950),(1494,756673461237555240),(1495,9408979019701920637090),(1497,12148039828),(1498,13134550211474074664996),(1499,77078356178959722744291490),(1500,102266461036706),(1501,14315123785353289572356),(1502,1031427681043259561),(1503,9408979001009685995682),(1504,9408965480865357775002),(1506,11363649248705133297709),(1508,1143983581094977621),(1511,52782262820885),(1513,257522661479593917990119702536),(1514,1107986125795115156)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752404,get4 s2752404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x268a18bc43513b1 0x1acc052432b8312 0xd165d98910814b 0x24021a3c4070b39) (w 0xa1415342838506 0xd8e27a84fa854f 0x83a1c8c28508b1 0x2ecc24b420f8176)) (q (w 0xf662428b0a872f 0xd3200ec1190039 0x12142f04285850a 0x109e14c8b68869b) (w 0xa121b1c10d06c5 0x58454f42859416 0x2dbc55189070c52 0xba41b987dd0e2a))) (q (q (w 0xbb222cc489058e 0x1164176c51b09e2 0x1f94394844905d2 0x9ac51c44498716) (w 0x11661fd86c884d7 0x11264b288790891 0xa261b9828916dd 0x11241a7cadd069d)) (q (w 0x2a8c0b0828888bf 0x10842458bd306e6 0x1d443a989490eaa 0xe2c176896513ae) (w 0x16520b0c2e906e6 0x223409f82c70512 0xba41c582ed12ca 0x2dbc38f416182c2)))) (q (q (q (w 0x1fd431b885705da 0xba41b9838b0842 0x1c740b089650e42 0x586224845f02c2) (w 0x21a7c34f08a1 0x12140004449943e 0x21e40bcc7ed02f2 0x11460b0834f0b1e)) (q (w 0xe2c43c82ed0fb9 0x1146228834f05d2 0x117e4eb82ed0ea5 0xfda237c9d70ead) (w 0xe2c22f4491890a 0x2248c49105d2 0x11be2c7849108de 0x121446481011155))) (q (q (w 0x163c0af846f0d66 0x2dbc31786650892 0x4062c783730532 0xe2c4b282ed0fa9) (w 0x221c4d4449185d2 0x18fc15285db0172 0x10844b681cb03ce 0x146c3e4873b09de)) (q (w 0x57c1b9838b05da 0xb1c2c7825d0d66 0x40423782e90922 0x4060b0834f08a2) (w 0x5e63ee81790b1d 0x5e424289651119 0x21e41c582e90b72 0x2dbc31786650892))))) (q (q (q (q (w 0x79e2c783730532 0x79c11e82c70b29 0xe2c17485b902f2 0x5841a7810110f2) (w 0x22dc2b8801c8203 0x44403388c4803b 0x7240ee81ef0f1a 0x2e6c42a858b111e)) (q (w 0x8fc3f8863304e2 0x1f3c36b89cb124a 0x163c3a0870706e6 0x58606480170202) (w 0x131c26e89930ad1 0x1d041b980e48393 0x4040b087590b1e 0x1fc44df86d681cb))) (q (q (w 0x58608087cf0202 0x1f3a0f3c063060d 0x290c314423d8202 0x28f423b434f8c66) (w 0x5b45d784168893 0x2e7a0b6ca230e0e 0x129c4d5846303e6 0x1f8427884870fb2)) (q (w 0x288c1ad81a114ca 0x58429987070362 0x68608087a301ca 0x7ce47a8bc11471) (w 0xda420bc37314b5 0xd6c55744518202 0x1c1c4d581b111ea 0x114411e446f8a66)))) (q (q (q (w 0x11bc41b87d8847b 0xdcc3e783a906d2 0x26cc3f087a301ca 0x4040b085330832) (w 0x12dc199856888a3 0x1c1c1b9836909be 0x3940b687591446 0x14cc20c89b30fc2)) (q (w 0x11443e7810102c2 0x10644d987e1027e 0x1d6429981a1047a 0x404072816102da) (w 0x133c1358b268343 0xfa44af423d8a66 0x262c42b87d90726 0x1fd431b863b0ce2))) (q (q (w 0xdcc11e87e1027e 0x5840b687590e0e 0x1f62135c10101ca 0x1f8409f8289176e) (w 0x68413584191366 0x5b43ac85330e0e 0x68608080e502c2 0x1e341ef899b03e5)) (q (w 0x2a4057868f09ea 0x258c0e48b9d14ca 0x288c299835b00d6 0x7263838725177e) (w 0x3940b081a10f46 0x12143ec41f38202 0x1c1c11e84830fc2 0x1f9c01b81f304d7)))))) (q (q (q (q (q (w 0x3940b081a10e4a 0x3241a240e58202 0x109a080c0950a16 0xbb43f287dd1792) (w 0x1ca43d3838b12ca 0x1d4c4b7842682c3 0x22920d0c74b0eaa 0x1b243cf879d090e)) (q (w 0x122c45241f38f42 0x78c3ef86d30faa 0x163c35981a103e6 0x7ce1c582ed12ca) (w 0x2ec14c84850e05 0x1c5c39087110e3e 0x1acc04081f30e46 0xbb44b2842103c2))) (q (q (w 0xafc0d041f38716 0xafc38841a18b1e 0x259417681f30342 0x5860b0858f0716) (w 0x109c107882907e5 0x1f2c3e486cf0912 0xdcc1c5896505da 0x9743e6879b0d66)) (q (w 0x1c743e987510b1e 0x2b7400b89d702c2 0x25ac41f416181ca 0x27c04c83fb123a) (w 0x3941b981ff0dae 0x255413f41a18842 0x195c49585fb046a 0x27c2e283fb0af6)))) (q (q (q (w 0x1e2c04086d70842 0x1ddc07280bb0fce 0x684210875904ba 0x1c943e787f10b1e) (w 0x2e5c3ea416182c2 0x247c21e82c70c9e 0x21e40b041a186e6 0xa264e9801683e7)) (q (w 0x116c53281111439 0x18f414f88a90cbe 0x26cc3f08487088e 0xd0420883d507b6) (w 0xe2c419886b093a 0x1f9c299809506e6 0x26404f87070f16 0x288c36b83fb01ca))) (q (q (w 0x1fdc0c388128683 0x59c2df8807116e 0x1bda0c3c487027e 0x61a0e7c1cf04ae) (w 0x14c335418788ce 0x73c0c38575059a 0x12b426d81b90d76 0x109c1ad87a306da)) (q (w 0x1f842b4813f088e 0x155c1b9823d04e6 0x1c1c3c587e70b1e 0x8c447a84c9033e) (w 0x26404f87070682 0x1d6436b83fb01ca 0x58400b87d90512 0x2e220c3c1f30e4a))))) (q (q (q (q (w 0x15a20e7cb270366 0x6bc519823d87b6 0x122426b84d50f46 0x6bc11e42898992) (w 0x129c0d884d70822 0x26ac47a84c914fa 0x2e4c26d41b18a66 0xcf419c85bf065a)) (q (w 0x15a420c835b134a 0x1e8c562827309e2 0x1f8409f82890362 0x1d6447a84c9039e) (w 0x5b425389ab14fa 0x5b638385330716 0x75418589610dbd 0x5b40c341b18e0e))) (q (q (w 0x58400b81f30e4a 0x5c43c87ce802f 0x12244de401782c2 0x2843994161827e) (w 0x284369416d8d92 0x19c410f41878e7a 0x73e31f863b0bda 0x97425d8a4714e5)) (q (w 0x87e5d589a883e7 0x21a41c582ed02f1 0x8f656e801710f2 0x1d5c000848508bd) (w 0x163c1c589d707ee 0x18fa073c01701ce 0x108448281f3043e 0xa9412e87c90fae)))) (q (q (q (w 0x1b5400041f38396 0x2842c78017090a 0xbb40f9421f81ca 0xb1c152857b043e) (w 0x5c0af83730716 0x394051809b0d66 0x61c2c780e70396 0x2b74072896502da)) (q (w 0x121439d40e7847a 0x17c39982ed1192 0xe2c56e80e70e7e 0x19414540e7802e) (w 0x2a3437181910566 0x15645ae889282db 0x21ec071856b0256 0xf44584806b034a))) (q (q (w 0x11b42af41879766 0x1714326891d1042 0x25943cf84590d92 0x1d2c12e842106e6) (w 0x1e84434810100be 0xe2c1d381870f36 0x39404a801703c2 0x682080c58f01ce)) (q (w 0x121402f418787f6 0x1b5436986d10323 0x1f220c3c421030e 0x61c3e688ab0322) (w 0xba42dc81e112ca 0x21e42dc81790716 0xba400b80e70716 0x5143a040e78202))))))) (q (q (q (q (q (q (w 0x722080c0e701ca 0x40407387a302be 0x5240ba4179802e 0x27d412788f51772) (w 0x15fc14f8284830f 0x215c41080bb071e 0x193c326891d107e 0x27c04c85c507f6)) (q (w 0x61c3ac825d0dae 0x5e43f8842100d6 0x2541b9816d0fb2 0x163c383878b01ca) (w 0x39c3d187cf002e 0x51407241018202 0x216436b40e581ce 0x5c1b984830fb2))) (q (q (w 0x3943a081010f9e 0x9ac3f8414581ce 0xdc0728741028a 0x40407387e7002e) (w 0xbf419b82ba802f 0x13c427f8214806f 0x39e07683e681cb 0x43c38684c11371)) (q (w 0x1a7c40c41018216 0x42c10b41458a66 0x103c347416d821a 0x6bc0c14179881a) (w 0x14d42d6868e830f 0x90c2e8419189f2 0x4c14541a1846a 0xae415a8321001e)))) (q (q (q (w 0x4640898102834b 0x205c2f388c68207 0x6be210825d007e 0x40e35981cb0205) (w 0x1acc2b7859b014d 0x7261ff85ae814f 0x7ce34586e103e1 0x1a3a078c09d01e1)) (q (w 0xd845bc421f87ce 0x82c2738448847b 0x2b240f8426b92d2 0x9ce09f898a83e3) (w 0x1172142c437155d 0x46e245811b053a 0xa3a144c3cd0b59 0x13ac2fe429f8642))) (q (q (w 0x2afc14285a685fb 0xcb60d08b408643 0xcf61b083ff0885 0x96c0ddc1bb04fd) (w 0xf340f3432d865a 0x6ee12f81ba83cf 0x97e15783cd0739 0x2f521a0c0b30745)) (q (w 0x285422043a38166 0xa021f9c821100e 0xa9a1fbc243037e 0xa9e1d583ad007a) (w 0x1f7a1d5c0b91705 0x19fa1d6c48f069a 0xd344c585cb0352 0xca44f94411875a))))) (q (q (q (q (w 0x29d221bca0705e6 0x8bc2e6857b0756 0xdb4005444984ae 0x213423b445186d6) (w 0x117e04080a688b3 0x1e8a233cb310e49 0x8fc498446d9662 0x8ce531823288df)) (q (w 0x63e1bc818f0f29 0x2db205ec2c90179 0xb2611f828110c6 0x98629682610ab9) (w 0x20a44a58297086d 0xb1c13088010abe 0xdbc32f860f090a 0xa5c14e8b528907))) (q (q (w 0x19bc1a684b9086e 0x197c5e284830d5a 0x63c1b785d70c1e 0x72c210825d035e) (w 0x63e2428447058e 0xa6420984eb114d 0x114214bc1190916 0x2d9c108443794ee)) (q (w 0x11d6034847488a3 0x273a241c299143d 0x126414544918986 0x64e0c9869a892f) (w 0x23ea257c8e70725 0x2c6225fc4010496 0x5f4188836d09a2 0x180c1fa80a6899f)))) (q (q (q (w 0x29e35985750c3a 0x17b42c5810303d1 0x10cc17241038396 0x1340ac43f58776) (w 0x273226ac47d08f6 0x227226bc0a1155a 0x86a26dc1170536 0x5c39b421b809a)) (q (w 0xa6450344dd8e6a 0x1f0400b87b289bf 0xe6c0268b8889df 0x1466075825289f7) (w 0x2c522a7c3ed061d 0x120219bc311066e 0x144c16b810b021e 0x12424b45518dea))) (q (q (w 0x144c37983c705fe 0x5fc24a404985ae 0x5fe0c08109021a 0x6065a88a3d04e5) (w 0x63c1b782410ded 0xd2c37c81b90842 0x1ba412e81810dba 0x8940b6418f8e02)) (q (w 0x2400886550a16 0x2b74377416d801a 0x5c382418f831e 0x3408681f902fe) (w 0x43652886f50212 0x4400b8b310c35 0x5b20bfc00d0012 0x1bd4312870d031e)))))) (q (q (q (q (q (w 0x34086801514a2 0x1fd20c7c0110012 0x18dc33684111406 0x109c345840307e2) (w 0xa641b980010be2 0x25dc30586f1090a 0x5fc384824115ba 0x3400a87010dd2)) (q (w 0x111c23580110012 0x18940c785050aae 0x340868a510dea 0x1c1a000c0110012) (w 0xb8c1e886ff1092 0x141c240847d0986 0x43c08580010dfe 0x6006870714a2))) (q (q (w 0x11f42618b0905c5 0x42c0068507132e 0x25dc15d417f821e 0x118c19f800912f2) (w 0x63e087810908ca 0x23cc5a881431751 0x17ec2f6858b1246 0x14940e585450d4a)) (q (w 0x1414386816d04ba 0x9040bf8659031e 0x118c24e84a70e12 0x43c08480010df6) (w 0x294437a86250dd2 0x34383810d002a 0xa8a000c0110012 0xdfc28b80d107ea)))) (q (q (q (w 0xb141794009878a 0x28c001400d8692 0x214a00ac1cb0136 0x42446f410d8136) (w 0x21e43214109821e 0x5b61a982e4821f 0x72c2eb801d0bb9 0x5fe1f88546803b)) (q (w 0xe820c7c3cf16d5 0x33432542258162 0x2cc0fb43498186 0x111c0d38a6a8697) (w 0x17d44068548834f 0x12064068ba687eb 0x7bc27284eb12ad 0x225c24041ef8b12))) (q (q (w 0x125612584d68903 0x125e00b83f90fe5 0x215c40185a3071d 0x1fc459887b889af) (w 0xd841fe84428a0f 0x124616e84908aab 0x26022acc2411261 0x9aa2aec3670d3a)) (q (w 0x8ba135c13f058e 0x2cc43f845618382 0xf6c1aa81a48ad3 0x144c1bf8a5d0776) (w 0xd5c1ac83b68ad7 0xd66223841286af 0xa020e9c32503a5 0x4641ac4413848e))))) (q (q (q (q (w 0x15be21681a486b3 0x22fa112c2b10449 0x121c223830d027e 0x15e414e801c8af3) (w 0x156a2bcc1cb16da 0x20840538ad306a2 0x17cc01080970076 0x15644998a570812)) (q (w 0x72c46d897304f6 0xd46123825d0a4a 0x28ea204c0c50775 0xb4400545858842) (w 0x21cc1cf4589944a 0x16561c583e90802 0x199a2cdc3f50825 0x2cc426e459d8ca6))) (q (q (w 0x170226ec743074e 0x1cda2d1c5ed0cde 0x142428e84dd0792 0x23ea26ec4dd0e6e) (w 0xfe420b45a78832 0x16a643c8740882f 0x156c35885a30d59 0x168e29087408ab7)) (q (w 0x168a2d6ca510e6d 0x16b22ddc741079e 0x16a43a284dd0106 0x13762dd87350e82) (w 0x1d0426e89d70e55 0x137639c85a310ee 0x22c1dc83e10a05 0x23c281408b810e)))) (q (q (q (w 0xe7c1d083dd0ad6 0x112c289837f0116 0x23e28984908117 0x6941d0c4a91535) (w 0x1e003808a834b 0x22e53b8ad705c9 0xf1c172c5171501 0xe6c27d82e287bb)) (q (w 0xf0c1bf83b487c3 0x280453a43b58a12 0x14260348a868923 0x10c42b5c50f11d9) (w 0xd7421c45a3898e 0xb8455c44398846 0x77406a821685c3 0xdec30e40d58a2e))) (q (q (w 0xdee21084b90fea 0xb7c30f80870519 0x3ac44542df876a 0x6a60d485d081d7) (w 0x2261ce808907cd 0x6de29981b70acd 0xf0c34382df1489 0x97456842df86fe)) (q (w 0xf9e29284be876b 0x162c05088e71249 0x12fe32788570cae 0xfca2b3c9e5073d) (w 0x6540c343f38842 0x11ac2084187844e 0xde4508837a832b 0x11743fa83b1053a)))))))) (q (q (q (q (q (q (q (w 0x200c31c866f14da 0x111c21086ab0d5a 0x10462428473058e 0xde41bd829d0035) (w 0xd341d88a6d0076 0x1044242898b0fea 0x1aac4018421058e 0x1ab433786130c72)) (q (w 0x2934416401b888e 0xa7621086af0ca6 0x11ac14e83ad0035 0x6e356866f0d66) (w 0xa7617183551495 0x23821a6c38911a9 0x89c0fb437b8712 0x2444e2422783aa))) (q (q (w 0x2712046c08d044e 0x8ac11689f5010e 0x112c28a808d0a06 0x2a440c1408d83aa) (w 0x234008844b02aa 0x75404382168123 0x7ea043c5150122 0x5c40988463033a)) (q (w 0x440468091010e 0x460ea844b0a2a 0x14540ab89a10d29 0x1e32043c1d50896) (w 0xc2c008808713ae 0x4c412881fa8023 0x25440508346810f 0x2461b98494811b)))) (q (q (q (w 0x1d043f789510dad 0x5c3e141558f6a 0x76c35441578f6a 0x6760e1841282e3) (w 0xc12113c3cd08e9 0x16ba115c28d0516 0x9ec2a481a30652 0x8b64fd89ff0502)) (q (w 0x129c54d802f1645 0x9e40c48544805f 0x6ac5304189848a 0x3441a442798ff6) (w 0x3ae0ef80ea8653 0x2321a3c3870811 0x123c25e408d8496 0xcde19f83368693))) (q (q (w 0x135a024c10b0091 0x121c1ac410b8532 0x9ae244826a867f 0x136a1acc2470b35) (w 0x1acc00a43898146 0x8b64f3822c802b 0x2204240849d0ee9 0x9044068293071a)) (q (w 0xe8615583a0871b 0x136423e81ad09a9 0x126c0d6847c875b 0x2dea0d6c50d09ee) (w 0xacc23243b186c2 0x4b401b83ac8813 0x112c289847b0266 0xbda01bca9b152a))))) (q (q (q (q (w 0x17f2099c2f903a6 0x22720e9c373108a 0xc9414142f988e2 0xeb64b287ee8507) (w 0x1e944b284890fc5 0x104639387ef15ba 0x112200ec2a10039 0xeb43f142a194e6)) (q (w 0xb3405d870a875b 0x2544df86d88893 0x70c2f7445d8fa2 0x117407186bd00a2) (w 0x14143f9877104ba 0x4fc20883d10a3e 0x2dc3f78727075a 0x1f4456d86988823))) (q (q (w 0x1e943b882c70fde 0x104639383ad0822 0x104439385870f49 0xeb63f78add075a) (w 0x1fcc208c8790fdd 0xeb63e883ad0842 0x1fbc1d689d70eb5 0x25b4177843a875b)) (q (w 0x18a442b88070c9e 0x216c4b642ef8842 0xbbc1c782eb05e2 0x482175c42106e6) (w 0x1b62090c3ad0fd6 0x1f443d282eb07f6 0x10443f9812115ba 0x2cc43f741218fde)))) (q (q (q (w 0x2bc054891285d7 0x134c50642ef83aa 0x1f1452887ee85e3 0xbae17587b70242) (w 0xa6402d848b05f5 0xbee3de88a306ce 0x91425083f50501 0x108413c43ad837e)) (q (w 0x201c4b8820884f3 0x17ec1da43f59016 0x194c1f944118d62 0x24f21f9c5f30bf2) (w 0x2cb222ec2470802 0x104456f446587f2 0x11c612e827a8823 0xec63ff864f0761))) (q (q (w 0x11ce1ae82c50ca1 0x110223ac663140d 0x8b4221448f86ba 0x165a116c401048e) (w 0x284554449584b6 0x8fc43281ea897b 0x2a42269c0a10396 0xfec3db44d58896)) (q (w 0x136e279834489af 0xb82218c43113b9 0x14ec26e42e1819e 0x140e0ea8aea89ef) (w 0x1eda00dc01b0ff5 0xcfa282c7c50242 0x760e58b49003a 0x105a19fc3f90725)))))) (q (q (q (q (q (w 0xf457d43938842 0x243412482390356 0x297c41f809b0146 0xe4c48e85250b0a) (w 0xf61fc83730842 0x1e1a0d5c32f0cf5 0x842124c50f0856 0x1372020c0430082)) (q (w 0x1004365432f8746 0xdec00943a387f2 0x10f4240864e86f7 0x161e00b87ba8a77) (w 0x7ca122c2450ba5 0xbe20f9c119112e 0x122c08c829709ce 0xb7423f42978532))) (q (q (w 0x206c09042f98986 0xf0c1ce44c3802e 0x90455443c386fe 0x2ec010857a8b2f) (w 0x7a40f58bc5045e 0x162c484820b0bfe 0x82e0e586b30bda 0x206a00ac03b0029)) (q (w 0x90442b82bf16ae 0x1acc56f84450d56 0xfa15fc3f906e6 0x249c35285ed002a) (w 0xfe120825d0c4e 0x72c1048015040d 0x8262c387aa802b 0x13722c3c0cb13d1)))) (q (q (q (w 0x8c458b41f783ee 0xa7a2cdc3f90f12 0x2eb4393429f8016 0x3c14f45a98e26) (w 0x16b62fd8b7c853f 0xdea2ddc8dd0879 0x34c1dc41df83be 0x97449940d3870e)) (q (w 0x230c394437b8396 0x125612b8494870f 0xe7a173c2b105cd 0x22629a840d0112) (w 0x39e1c2842d01cd 0x137218bc31709b9 0xf1c2c3402b8056 0x2ba42b2438585a2))) (q (q (w 0x10d4413442d8992 0xe361c68b168acb 0xb1c49088790e51 0xe1a2c3c9650e42) (w 0x1c9c1fc85a90b0a 0x294438d8b310e32 0xe1c2c3852e870f 0x1c6c59887190e4e)) (q (w 0x9042c6438794a2 0xc6c215808a8a5f 0x7660ec84dc8117 0x23ea18dca83123d) (w 0x24a21f6c52707da 0x2afa1b2c49f06ca 0x1394499458784aa 0x25122c6c23f125e))))) (q (q (q (q (w 0x3da2d4c6330d4a 0x16f620385a90b62 0x1372092c12509b9 0x7e426e41f583ea) (w 0x17063fc84dc83f3 0x1372059c0b309b9 0x7f426e41fb83f6 0x2a605484dc83fb)) (q (w 0x1372057c0af09b9 0x4ac26e40b5816a 0x7560ea84dc8257 0x13720ebc1d709b9) (w 0x4b426e424f849e 0x4c609884dc825b 0x137209ac1e10269 0x20d426e425184a2))) (q (q (w 0x17164a684dc8b87 0x13721a2c34509b9 0x274c26e45cb9206 0x176e4d684dc8b9f) (w 0x13722f0c9b709b9 0x23d426e45e792c2 0x17be4d784dc8bd7 0x13722f8c9b509b9)) (q (w 0xe0c26e45ff9446 0x180e57284dc8707 0x1372013c02709b9 0x209426e40ad815a) (w 0x18363be84dc8c13 0x1372309c87509b9 0x270426e461f9656 0xc2e18584dc8c47)))) (q (q (q (w 0x13721b1c36309b9 0xe5c26e4625973a 0x18ae5de84dc872f 0x1372316c84f09b9) (w 0x6c426e45b98b72 0x18c60f0878e8363 0x13721a5c34b09b9 0x220c26e43418682)) (q (w 0x4600884dc8c6b 0x13720aac1e102a9 0x21c26e41e19522 0xde01b84dc810f) (w 0x137231ccb2509b9 0x140c26e42ef85de 0x136e26d84dc8a07 0x137226ac4d509b9))) (q (q (w 0x25943d744dd8b36 0x112c204459b8f6a 0x18f62fa84128813 0x91231fc8b713bd) (w 0x203c4694237846e 0x138c37e42458802 0x19260e182188c8f 0x22dc10384e913bd)) (q (w 0x14e421585628ca3 0x5c09045638a1e 0x195627a81f88243 0x12be44b8857095d) (w 0x19760e5823f14ad 0x2e02313c13f0c4d 0x9742ad84e515b2 0xfe401f852e8ab7))))))) (q (q (q (q (q (q (w 0x198e59887a8807f 0xfe3dd87c3007e 0x193c334cb2f0d6d 0x1ef4242829909ba) (w 0x2cc43d485b907f2 0x1efc56e8799007e 0x1eec3b287c312ca 0x16e643c87c2807f)) (q (w 0x1f1a24ac4951775 0x1b3201fc03f0b72 0x226455245b98142 0x16e60e585b903d6) (w 0x1b32335c3fb0d99 0x1eec33585b9047e 0xe2c45082ed0f7a 0x16e63e185211146))) (q (q (w 0xe6408880950ca9 0x19a432788570216 0xa642dc86cd07f6 0x228417687bd090a) (w 0x1efc28d85211146 0xe2c3e187bb12ca 0x198c01f87c50eca 0x275c3e1403f8f86)) (q (w 0x2ed201fc03f0e9e 0x279429045b98cca 0x904467466385da 0x2b7459787988cd3) (w 0x17e432987c30802 0x1adc0e186cd0826 0x1eec3b2803f0e36 0x28bc1fd82fa8827)))) (q (q (q (w 0x142c3a742fb8f86 0x230c3e3851d0432 0x70c36687bb05f6 0x25943df84890eca) (w 0x1c6c35b805b0f86 0x1f0c1748663007e 0x1f0a01fc4130f8a 0xfe01f879915ba)) (q (w 0xfe429782410719 0xe360ec81f685f7 0x1a32209c2670421 0x22240848509079a) (w 0x7261f781c88a3b 0xc1419d8353053d 0x13f41e682af08c2 0x222408485090702))) (q (q (w 0x18c146429f8a3a 0x18c217fc30905fe 0xa34148830500d6 0xabc2ed88890212) (w 0xc261e6829f044a 0x3fc3b782550b19 0x1fbc36b87cf012a 0x1034025804715ba)) (q (w 0x3c18283db07be 0x2af42ed830900c6 0xbfc1b5825f0672 0x22241e6829f044a) (w 0x86a023c109055e 0x4fc396404b8096 0x12cc2f540638272 0x86e1c387248213))))) (q (q (q (q (w 0xda12fc3670881 0xd84179429f8022 0x294439242af852a 0xc165a5812085ff) (w 0x86a184c23f06f5 0x1c6a10dc71d0a7e 0x119c38c812105fe 0x1ec027421b8436)) (q (w 0xafe15f812080f7 0x220458b84570901 0xbfe40683f90482 0x148c2708a7f0aa5) (w 0x1e8424187d68677 0xf6e2878564870f 0xa6424285b90c5d 0x20c09043df954a))) (q (q (w 0x115e315821a8107 0x137a0bfc52702fd 0x294c3a64467890a 0xe8c26b86d88907) (w 0x25941b4859a8967 0xa9408344d788d6 0x5fc30e8453014e 0x2b5447f8a7b124e)) (q (w 0x149444b880d16fe 0x28c0e583730482 0x17d413d40a78136 0x29e1618241014e) (w 0xe5453d81890071 0x17d4352867716de 0x225c2c585991162 0x2aa41f884030bbe)))) (q (q (q (w 0x149416180a70a5e 0x1ada01cc3730482 0x86a00bc6b5002e 0x29443e740a782ee) (w 0x4b6096821a820f 0x5de05481d903f1 0xe320bfc5510455 0x34431141898152)) (q (w 0xa641b388ae8457 0xfc62328120871b 0x1ed2201c4310ad5 0x18410d445393ae) (w 0x119609f893a80c3 0x137e12584010a91 0x3a0b9c1730435 0x5fa28ec40f081a))) (q (q (w 0x5fe1e383a70de6 0xdfc57080890b11 0x6fc2e9408985b2 0xc7413d828104b2) (w 0x8422f42598376 0xbac1b987308043 0x8263d582090f76 0x1a3a145c0010515)) (q (w 0xc4c18f83191662 0x294434742d98002 0x190418f82d909de 0xb6600083190626) (w 0x35a073c53d01cd 0x248409040d78866 0xe4e1c98120863b 0x22a0d2c3110349)))))) (q (q (q (q (q (w 0xf34112408b8a1e 0x117e4c781208623 0x482277ca4d0241 0x12342514417882e) (w 0x11260a18448891b 0x21f2161c2c30241 0x2a5c09044a3912a 0xf601e81208a7b)) (q (w 0x2aea084c54b0211 0x111c1eb84670a82 0x18541ec821b00be 0x113c1c3863b0ce2) (w 0x200c5da81d305d2 0x12141b985fd0c6e 0x86a02fc2990242 0x49c10d41c7838e))) (q (q (w 0x496092821a824f 0x86a0e2c1c50435 0x19c10d406b80d6 0x196032821a80cf) (w 0x86a095c12b0435 0x52c10d41498292 0x5360a6821a8297 0x86a0a9c1530435)) (q (w 0x4a410d415182a2 0x4be097821a8253 0x86a0a7c14f0435 0x5d410d416f82de) (w 0x5660af815882eb 0x4da0adc15f02b5 0x57c09a413782be 0x262c45c899c826b)))) (q (q (q (w 0x143453c415f888e 0x6ce0d9815883a7 0x1e3210dc1d50695 0xabc0ca43878a42) (w 0xb1c18e810e855f 0xf241e8864b0c16 0x196c0c7861b070e 0x196416c853f0516)) (q (w 0x418f8313051e 0x1112087c78d12ca 0x11ea0c7c2bf048e 0xa442608101051a) (w 0x190c28681018c86 0xa3603581748517 0x43a147c5170c01 0x25943ef4291829e))) (q (q (w 0x228c1db42d98fce 0x71c05343138196 0x71c0e28182863f 0x162c3518ba6870f) (w 0xb9a1e4c6331162 0xc1a173c005079a 0x2c087430780d6 0x1142005c013001e)) (q (w 0x145c1bf8a9d1596 0x31c060810e801f 0x3e068800e8027 0x27c21ebc4fd0d21) (w 0x28144f643d9886a 0x11e44ef84b709d2 0x111609f880b116e 0xb6e16d815308fd))))) (q (q (q (q (w 0xf9408080c10125 0x205427e8a210622 0xb6c286855708fa 0x4ac28140938982) (w 0x40615c89888183 0xe1a09ac4cf0269 0xa3e147817503b6 0x1782155c2ab11c5)) (q (w 0x4ac0fe42b98572 0x4b40fc43e5815e 0x1b3a1c1c38303b2 0x5ca104c0950412) (w 0x4bc228c0a71432 0x1f2406480c70c32 0x1f2c05b80dd00be 0xf3c3d5879b12ca))) (q (q (w 0x5c40ba40dd8a42 0x60a0b8c211042e 0x9bc0ed82110292 0x774148426f8dce) (w 0xc7a233c85510a2 0x5f44b2815d00c2 0x5740e3816e82bb 0x11ee06e846702bb)) (q (w 0x3842e5845f0d9d 0x1f4c292815d063e 0xf3c3d5812108f6 0x52c08740e18a42) (w 0x7e40eb81d90306 0x5763b386f90412 0x66a01cc0390241 0x97401c419b8292)))) (q (q (q (w 0xe9c3e6878102ba 0xf3c3d5879b0ece 0x3840cd87510a42 0x5ca0aec5b50df2) (w 0x5740bb810f00c2 0x1d9c35086ce88bf 0x1eac23dc3730242 0x117e22f8521079e)) (q (w 0x57422f84130ea1 0x38606e86f901c2 0xcc02f84931545 0x774094810f0f92) (w 0x84410b826703aa 0x1f2c37c87510a16 0x576088837312ca 0x3449f83270851))) (q (q (w 0x24b4292852705e6 0x22dc34486171162 0x197c3338203100e 0x17c14c899d02be) (w 0x4b43e48447090a 0xb1c3e6878108f6 0xdcc4b287cb0f36 0x14841e787ab0242)) (q (w 0x1f22006c0e10222 0x4a402fcbcf1546 0x1d440ae819b024a 0x1be40708111001a) (w 0xdcc3cd89650f96 0x37429083cf0f56 0x4ac097805e801b 0x25943e5879b0222))))))))) (q (q (q (q (q (q (q (q (w 0x14841e787ab06e6 0x66c0b9405f801a 0x3403386f9063e 0x19c02f845100be) (w 0x2b744b2800d000a 0x19d42e48918801b 0x604139857904ea 0x17e1638489027e)) (q (w 0x33606680c3021d 0x37628586f9065d 0x37410480c90689 0x1f4c3b383a70a16) (w 0x171c20240dd90f2 0xe5420380a50032 0x83c05c84a5071e 0x4841b982c302c2))) (q (q (w 0x9740e78b73069e 0x6609f8489058e 0x38c02886490d71 0x2dc17e826a80a3) (w 0x1eac1e780b300a2 0x4fc12e81cf0032 0x1d9c3e680dd0ea2 0x1e6c163800d0912)) (q (w 0x1f4c4b287cb15ba 0x444131401990f2 0x7ac0f687d10462 0x4ca028c1cb0b2e) (w 0x181c13f88ff02c6 0x10142bd857f1756 0x17cc23c84bb00a2 0x225c2b886150ce2)))) (q (q (q (w 0x17a440580bb0172 0x1f2401c826b0bca 0x17c12e81cb1246 0x12243e68781027e) (w 0x20e44b287cb058e 0x1e6c43c87d30032 0x363b3800d15ba 0x1f3a00cc12d0b95)) (q (w 0x5440ba400d801a 0x14622a85488073 0x6fc4aa822f16e1 0x2960b8817280bf) (w 0x10b2032c14f00ca 0x2c842a685eb0672 0x10ea06ec533095a 0x130416d40e186be))) (q (q (w 0x60c09280a68267 0x25d2021c14b0086 0x129c14f414b829a 0x57e096846882bb) (w 0x118a021c04302dd 0x43a0b0c4b50252 0x7740b1c06100ce 0x94409285c482e3)) (q (w 0x66e00687ba8303 0xe1406582490015 0x49418f41cf878e 0x20344ac833e824b) (w 0x11420eec3f910ae 0x257a026c173009a 0x10dc0bf41ed805e 0x4cc03583c70092))))) (q (q (q (q (w 0x13f416b84c115de 0xe1c01c417f941e 0x84c061826902c6 0x13040a88815043a) (w 0x3742b1800a8073 0x75c0fc40c38b46 0x4b40a585e30306 0x376000844b09aa)) (q (w 0x5d60e2814d02e9 0x13340c181df0515 0x4b41d084090296 0x14342ab844b09aa) (w 0xb0422241338266 0x143c1dc83b709f2 0x102c0da815a8297 0xedc280804b0ada))) (q (q (w 0x12e068850f07ba 0xf1c0e783d7103d 0x6d606885c082b7 0xfe44068b65162d) (w 0x152401181aa83bf 0xfe440681dd162e 0x2e2427d81b28047 0x6ce11c89ea8357)) (q (w 0x2bdc06184c90bd5 0x10ac2c942038a1e 0xdc254800b0a72 0xde260808f0356) (w 0x2a007c3c5001d 0x2c40874209881a 0x3c0a88210841f 0x2cc567400f81a2)))) (q (q (q (w 0x2392109c37f078a 0x3540b1421d80d6 0xc3a06ac151051e 0x58e20e836104b2) (w 0x97413d88710029 0x35600080d4802b 0x10c200ac01506f5 0x428781b714c6)) (q (w 0x9261d389e48473 0xdec3ac80fd001d 0x36c1bd8758801f 0x2541bf823f001e) (w 0x924343839f001f 0x1b5c11c87f106fe 0x27840448a2a81b7 0x36c1e08ae10d0e))) (q (q (w 0x2263da800106fe 0xdfc05582e1021d 0x1b5c1fd808881b7 0x1b5a044ca5107d2) (w 0x92604487ef0802 0x99c0c181db0429 0x24d425941db8002 0x1a3a044c0890492)) (q (w 0xc32047c08f034a 0x15ba0d2c11903e2 0x69436881f18866 0x291414980950da6) (w 0x259412082df0786 0x230c3dc42498002 0x166c22984830c4e 0x100436b8a2f0492)))))) (q (q (q (q (q (w 0xfa41d3853f07f2 0x132c3ac42498112 0x8e43f881f105ca 0xa4c0d287d906fe) (w 0x1f843f786d7047e 0x1a1c1ce809501b6 0x1ed41bf89e50ace 0x92404483e9074e)) (q (w 0x76a044ca5106d2 0x39410881610292 0x9460dc84d28493 0x1dc2044c089020d) (w 0x1d8c12cc76707f2 0xee41f1868e84c7 0x2243b742699596 0x1cc07b408994a2))) (q (q (w 0x16c41b083670b32 0x1a9447e841d0846 0x92c469852507ce 0x168c0bc823880e7) (w 0x1fbc20c83e681ef 0x145c06c89e313ee 0xd742fd816281b3 0x249c47e88fb0d4a)) (q (w 0x2a11cc2410a4a 0x40c1424b8f0a 0x9d6000849a8307 0xc62145c0010bd5) (w 0x418b429f8002 0xb6e00085808587 0x99a16fc0010c49 0x400342678002)))) (q (q (q (w 0xb960008332800f 0x6da179c0010a11 0x40c341b78002 0x6b600081ac830f) (w 0xf6a177c00105dd 0x408442fd8002 0xc3600088848213 0xe218bc0010641)) (q (w 0x414740398002 0xc660008386851f 0x9ba021c0010085 0x4061426f8002) (w 0x4ce00081328187 0x43a000c0010405 0x1a1c06d4007800e 0x2c408040db857a))) (q (q (w 0xe9c20c83128203 0xaf625f84428407 0x9c440f84f90095 0xa1a025c3c7086a) (w 0x139c2488477058a 0xe64492829b052a 0x179433685df1162 0x2840e584af097a)) (q (w 0xa1e55a87f084e3 0x27941bf817901b5 0xa5c3ec40db874e 0x23c0808006852b) (w 0xdfc1d389e505c2 0x23e04687b4800f 0x72c04b809d0005 0x17cc0a1880b0612))))) (q (q (q (q (w 0x1fc412e847111b6 0x8fc3c583a701ee 0xa1a001c6d70396 0x50e3f3810186a2) (w 0x1b5c0a180030fdd 0x11a409482fc8007 0x17d423887f1094e 0xe64149823f095e)) (q (w 0x177c4588aa50fb2 0x28404487a3010a 0x1b5c3b780030f6a 0x50e0e58154810b) (w 0x21409f848904e1 0x22400187b50286 0x1b5c11f87a30fce 0x2163f087cf0ede))) (q (q (w 0x3c0f881a50fb1 0x159c1ce80950526 0x8fc07b851d0fe2 0x27941bf86d70ede) (w 0x1aea002c005074e 0x1b5c3d1824506ce 0x2b2c00287ef0832 0x3441bf83a713ca)) (q (w 0x1d6400482a30a2e 0x1f3c14387e1010a 0xd844e48a06800b 0x22bc23986650c9e) (w 0x121408e862f10ae 0x261ef8aa50532 0x11a403383370575 0x71c007c129014e)))) (q (q (q (w 0x129c124826d04ce 0x10e42fa81628253 0x12fc25782bd087a 0x1f620aac0a1047e) (w 0x1e2c29f81290012 0x1fc43da87e10f46 0x62c00f80728013 0x243f785bd03de)) (q (w 0x1e2c3f387f102aa 0x1e8c3da80a1047e 0x1d6428b80d107b2 0x1dbc3e78089010a) (w 0x1fba004c6d7000a 0x143da8009011a 0x1e1406d40058dae 0x32c1e2800705f2))) (q (q (w 0x5446d87b50272 0x72c28983a70fe2 0x95412889908013 0x130459387b50806) (w 0x1411f800901ee 0x1fba004c76f0dae 0x50c36b87e70202 0x1d62004c76f0012)) (q (w 0x7e002800901aa 0x2a743c2835501b5 0x1ed41e282a3000e 0x1e2c04487f102aa) (w 0x1b5c3b787a30fce 0x7c00285130f9e 0x1e004875901a2 0x1ed40f680a10529))))))) (q (q (q (q (q (q (w 0x1e8c36b800701ee 0x8e2002c01f000a 0x1e8c3f3878b0112 0x1fbc3e7876f003e) (w 0x1fbc0478287000a 0x1ed2002c6d7000a 0x8fc1d38003002a 0x1362003c7f10dae)) (q (w 0x76c26884b1038e 0x32c035828f0292 0x12004c517070a 0x4d200ac6d701b2) (w 0x7e155894300d2 0xa0411089270655 0x69c19880f304f6 0x19942d285f50d4a))) (q (q (w 0x177c44b858b116e 0x121c5c585d70bba 0x28400f87d90232 0xc8c00480150f6a) (w 0x145c3c28a330d1e 0x32c1c280070eb2 0x141e380890fe2 0x1e36b823f0fc2)) (q (w 0x34c1b682ad0f19 0xf1c21a83bd039e 0x1c002806b0a1e 0xaaa004c7cf0ede) (w 0x207c0e780d305e6 0x28400e87d9086a 0xf1c36b80030f6a 0x1d62001c50f000a)))) (q (q (q (w 0x1c00480030096 0x1f3c00287e10ede 0x28cc1798a308007 0xf1c065878510ce) (w 0xc003c6f30a26 0x28cc0244003800a 0x74c5868a7709fa 0x120408981de800b)) (q (w 0xdac16883068013 0xf1c0024015878e 0x275c3a6400585ae 0xa7c0678aca803b) (w 0x12611f8470803f 0x5f40e384ab001d 0xe5288002801f 0x23aa025c2d500f5))) (q (q (w 0x122034c2c70912 0x14ac59f407390be 0x20141f98361013a 0x8fc02480730612) (w 0x2ec05c825d0842 0x1e8c36b8073835e 0x1dbc3e187e70f16 0x157a03dc0030fe2)) (q (w 0x14b4410857b0352 0x47c08e80970076 0xd432e88050be6 0x8fc024846f0612) (w 0x1f6436b825d0396 0x1fbc0ab807b008e 0x10843b787e70f16 0xee00187c30fe2))))) (q (q (q (q (w 0x165c0f480bb0041 0x1ac415f858b035e 0xec1208adf11f2 0x10843b781cb04ba) (w 0x8600187c30fe2 0x54410b81710149 0x2ac107403b8a2a 0x193412f86ba8093)) (q (w 0x1084042c36f00f7 0x1b92044c7a30fe2 0x13d40c18a170156 0x9240b0895d08c2) (w 0x262c1b887d9094e 0x39440388b70fea 0x8440a4814f0272 0x22412a807b0192))) (q (q (w 0x1fbc064803b0fc2 0x10844e583e70f6a 0xc3e187a30fe2 0xee36b80210eb2) (w 0x1a602d836700d1 0x1aec12f885d1301 0x1e8c3f88421047e 0x1dbc01d80030f86)) (q (w 0xa2410f403b8dae 0x22f40c880fd01f2 0x53c02581790422 0x2ac1f3878d0fde) (w 0x20b411380e30dae 0x1f9c3c5803d0f6a 0xc3e187f10842 0x32401d806b05d2)))) (q (q (q (w 0xa9a010c0210eb2 0xfbc40381f3090e 0xfcc27583e907fe 0xb2452485f30bea) (w 0x8fc21081c31302 0x20b402387d90d76 0x1fc43f389cb0f6a 0xec17480030f86)) (q (w 0x8636b876f0042 0x60c34782291181 0xb6c0a284f3157e 0x298c2998833036e) (w 0x16b432b403b955e 0xfa40bc8b2f157e 0x8fc010804b8076 0x1ee3d184190ede))) (q (q (w 0xcd457f809d0929 0x16bc2fd85830902 0x6f432b864f0a52 0x117459788fd0382) (w 0x1e2c03d87ef0802 0x1dbc3ac823f0fce 0xc3e1841f0836 0x1ed435d87a306ce)) (q (w 0x1ee00187c3060a 0xfa40bc85871255 0x226531835b0076 0x6142c5820b0b6d) (w 0x195c05c80bb040a 0x2a2c4958a490a76 0x2243f78401149e 0x843f3878b00f6)))))) (q (q (q (q (q (w 0xc143da81cb047e 0xc3e1876f0eb2 0x1ed402586ba80f7 0x2362ae86ba8097) (w 0x12e02587ef0802 0xc1411f80210832 0x1ec00187c30f46 0x45c081408f8ede)) (q (w 0x14a432b80b904b6 0x293c545892b0a76 0x2243f784010dfa 0xc143da807b011e) (w 0x1f0c01087e70eb2 0x1ee3b7823f0006 0x1ed405882b70061 0x10641ad853d00ea))) (q (q (w 0x19c09387e11532 0x119c137813902a2 0x12a03ac0c910a2 0x8fc03d8075060a) (w 0x1f0c3d1876f0042 0x6fc0bd404b8006 0x24ac52485290346 0x2243f784010dfa)) (q (w 0xc143da804b0832 0x1f9c03d81ff00ea 0x1f0c3d180210aae 0x12e3b7823f0006) (w 0x1d62008647123d 0x90457f85610501 0x24fc08c83c880f7 0x12e02586d68113)))) (q (q (q (w 0x131c1b58197062d 0x24ba01dc03b02f2 0x17542d7822f0a52 0x8bc1d5865c811f) (w 0x17d444b8b1d01e2 0xd9413285d500f6 0x106c200823f0396 0x1f9c3c586bb083e)) (q (w 0x1f6400187590f86 0xec3f7876f008e 0x12c1e6821d06b6 0x25c074407b8042) (w 0x162c2d881eb01ea 0x1c42d584df0d4a 0x72c047822f093e 0x1c612d8401047e))) (q (q (w 0x27658e81c10c79 0x1c620081cb00e2 0x24c2e88a730fc1 0x254294857b1016) (w 0x17cc09c811d023e 0x163449780b90176 0x197413d86690ab2 0xc3e187e70f16)) (q (w 0x11c3ec87590396 0x1fbc3b786d7047e 0xf3410e835b0076 0x1e2049c0210096) (w 0x47c34d82c10756 0x28cc4258547060e 0x1e2c1ea852706f2 0x1d640e580030f86))))) (q (q (q (q (w 0x12c02387d9079a 0x1e6200876f047e 0x1f8407880970541 0x164c2f6858b0b06) (w 0x10fc29c86570c9e 0x1c41a1835f0d1e 0x1f9c3c585cd00f2 0x72c00187c30042)) (q (w 0x87411f80470fb2 0x1fbc200804b079a 0x1d6412b825b04aa 0x1d640e5809d0ede) (w 0x1aec3f784010ede 0xd6c01d807b0126 0x12c1e68021043a 0x70c35d403b8dae))) (q (q (w 0x1dbc36b803b0592 0x11c3ec87590396 0x55c0a1403b8096 0xee00187590076) (w 0x1a4c07180650091 0xc035803905ce 0xf34010803b0a22 0x67435d40398096)) (q (w 0x100424085f50093 0x4643b786d7047e 0x12c02387d90072 0x8401d82330fde) (w 0x2a1420c8a988073 0x1ed4090803b0042 0x1b5c00187c30072 0x122416384648043)))) (q (q (q (w 0x8601087ce8073 0x129402e836105e9 0x1fdc597841b04ca 0x184431b864f0fea) (w 0xee2b9859106e6 0xec17f8b1d03bd 0xa94513810d0cfa 0x26c12083730396)) (q (w 0x106c1f6403b8146 0x8459887628097 0x196598802080bb 0x1ec400e80730d95) (w 0x1acc02e80650f72 0x1760108003007e 0x25943d781e30039 0x1c643c802080cb))) (q (q (w 0x1484010405d80ba 0xc0cd805d105a 0xb1c01d852e80bb 0x25943b987e50fda) (w 0x4841fc86b30042 0x174001803f0106 0x22dc30a82ae8077 0x18a4317841b083e)) (q (w 0xb1c242893f13aa 0xdcc35983eb0ed2 0xea039c12107f2 0x1b1a01dc02110f2) (w 0x1740e581210122 0x2d0203cc003007e 0x15ec12080090bea 0x43433c83890136)))))))) (q (q (q (q (q (q (q (w 0x1e409083f90a5e 0x72c01d82010d66 0xc01f805d06e6 0x1ee01089650fbe) (w 0x29cc3fb82cf08f1 0x18dc33682c70912 0x224004807b0bca 0x14bc08686790d02)) (q (w 0xec10080790482 0xdcc35981cb0106 0xc01f812107f2 0x9e4246400980ba) (w 0x1abc0d98b1b0a86 0x18dc48a880d0c0a 0x21e43b9896d0a4a 0x4841fc83730042))) (q (q (w 0xee02e8003007e 0x113c4ea842100e5 0x841f582c70076 0xc01f812107f2) (w 0xf43f2403b80ba 0xfc02e86b310f2 0x844b287df0006 0x334133821480e7)) (q (w 0x11a4230812f09fe 0x256c4408293093a 0x48412083f9101a 0xba41c58965001e) (w 0xb1c18e875d0a16 0xec001803f00e6 0x3e010800900ba 0x3c3278b2f0d7d)))) (q (q (q (w 0xc7409083f90fba 0x17401f8073058e 0x3e01088790006 0x107c24f866d0329) (w 0x27544c38b170836 0xb1c18e800f0532 0x1acc01d824100e6 0xfc09083f906e6)) (q (w 0x1ff2007c05d0006 0x18dc210831d017a 0x1f5443c82fb0fca 0x224004802112ca) (w 0x28c04d83730482 0xfc09083f90a5e 0x174007803b0006 0x9042ae86be8013))) (q (q (w 0x24163831d001e 0x17409083f90076 0x66c0388003007e 0xf43b940098006) (w 0x1d843b683d11186 0x3401080090d66 0x2602e8003007e 0xf2007caf90eb9)) (q (w 0xfc02e800d0d66 0x51c297403b8006 0x174006812107f2 0xf60048003007e) (w 0x108449381930075 0x2412083f9007a 0xfc02e8121001a 0xe01088790006))))) (q (q (q (q (w 0x2600580e70631 0x263451f848f0ba9 0x103c1044021867a 0x1e6409087968077) (w 0x1761fe854e807b 0x1c613283a90479 0xf1c06583850495 0x112c289869100e7)) (q (w 0x4b42f8895c80f3 0x195400f407b8006 0x11c059812d0706 0xc15c837f078a) (w 0xb741a3810e803f 0xd12044c51305c2 0x15405f409181a2 0x13640dc820d0432))) (q (q (w 0x122409f81a10afa 0x18fc2f9405584ba 0x15446d847109d2 0x1fc0758183033e) (w 0x35c160816d0f1a 0x4fc3f383a71456 0x1dbc3f087a30912 0x2b2c1ab84f5010e)) (q (w 0x1b5c3f889ef0eb2 0x2cc253800114a2 0x22400f8213008e 0xdfc15c860d0076) (w 0x2b2c28b8003078a 0xae401d8a5113de 0xbac1e2837f0c1a 0x2cc03d401f8006)))) (q (q (q (w 0x17ec0dd40558006 0x90c11a86570692 0x24ac2dd843d0686 0x4f203dc3e90076) (w 0x13142f9806309c6 0xa2c2388035100a 0xc12e84210462 0x90c11a807c80c7)) (q (w 0x1a3c0c183ff07de 0x14d429b890d100a 0x1ec03185530a46 0x135454d82b50dae) (w 0x129c21086b30fc2 0x11b40f182d904ba 0x18e0018055008e 0x1f84034c0690d75))) (q (q (w 0x4600184210022 0x11b459880630eb2 0xea02ac055008e 0x2bdc4af828b050a) (w 0xc02a8b310fe2 0x7c2c7819b007e 0x784129401f85d6 0x7f40fc81d70006)) (q (w 0x7c29f80b30be2 0x25ca02ac003025a 0xf142ca86d7048e 0xfc001801f06fe) (w 0x1aea031c7cf0ede 0x343b7801f0822 0x17200fc05500c6 0x12742a28543046e)))))) (q (q (q (q (q (w 0x148c0d6819f09b2 0xd0c1a9829d02b2 0x13ec0d5850d0982 0x1acc1f0839b1712) (w 0x207202ec00309aa 0x84c15c843113de 0xc01f89e506fe 0x16c0e1803880c7)) (q (w 0x202c328403986ce 0x1dbc01c86ba80fb 0x143427b829c80ff 0x1f841cd84fb0356) (w 0x1e8c05981ff00fe 0x11c1d3819b0fe2 0x1543f880630006 0xfd446c401f803e))) (q (q (w 0x145c059809080ab 0x61c02040638006 0x1060a7816f02e6 0x6402380110f45) (w 0x6c403187c30fe2 0xc00f87590166 0x7c3ac80630336 0x441e785210023)) (q (w 0x13a427584588023 0x66163813f04d6 0x1640b4802505ed 0x43a00fc60f0b7e) (w 0xb40e280430152 0x17bc2f8828b049e 0x4b4253895d02be 0x2405340258006)))) (q (q (q (w 0x4b400a806b1286 0x169c1df40098006 0x7e411885e309fa 0x13418c81d703ea) (w 0xe8c03080cf014e 0x24096862d01ba 0xc2928011062a 0x43c0338450802b)) (q (w 0xb400a87f0805b 0xc54004862d01ba 0xc096801102ee 0x5601f802505d6) (w 0x7e4327809503b9 0xc6435d81d7165e 0x3740168061014e 0x1b5c00482470f46))) (q (q (w 0x1ed41fc8177062a 0x9417580150a1e 0xc01f812d0022 0x56010832c8013) (w 0xc32010ca290305 0x27bc13483bb0c06 0x191427884fd0566 0xc1e3895d1286)) (q (w 0x14c02b85a0804b 0x23dc46b816503a2 0x17cc2fb820d1016 0x10e35d83b50386) (w 0x11e2fd86530029 0x16c0e1816b165d 0x17cc2728576809b 0x14e123892f04f6))))) (q (q (q (q (w 0x86262828b0041 0x974292892f0dad 0x1660ad87f100af 0x9743f0813f0085) (w 0x943f880790222 0xc02c82eb0002 0x122402686ba8003 0xdc3f08025827e)) (q (w 0xbac1fc80570fe2 0x1acc3ac80010f46 0xc00880090f6a 0xfec01287a2806f) (w 0x9636b80110f6a 0xbc0ae84d50041 0xdc25380250fc2 0x1acc00887590002))) (q (q (w 0x1dbc3e180030012 0x4841fc818e8003 0x7d407680ee8013 0xc64022836301fe) (w 0x5cc1ad80c705ca 0x250c0168125014e 0x4b40bb813300d6 0x88c25140218006)) (q (w 0x18406380e30d76 0xf4c31680dd005a 0x4b40bb80210f46 0x1fc409083f906e6) (w 0x443da87590012 0x860018001074e 0x292432781bf0045 0x9612383f9149e)))) (q (q (q (w 0x130c1c7809f0505 0xbe09083f906e6 0x22c42fd86a30459 0xfe4221802f0c66) (w 0xbe09082470096 0x193c2fd83f70045 0x9420f802f0cae 0xba436b8121048e)) (q (w 0x443da87e7089e 0x193c406805c8047 0xfe401c8b2f0fc2 0x1d6400487f10242) (w 0xe9c00887b50fce 0x8401186bb0f46 0x63b780010d66 0x2b74175801105d9))) (q (q (w 0x2b7400040218002 0x25411881f68047 0xfe421084170b0a 0x1d436540258006) (w 0x1e5c3dc82c70842 0xfc008859b0ec6 0x1d82017c87914a2 0x7e201bc0830012)) (q (w 0x29c18c81d701be 0x18b4016851f00c2 0x2594008812d02ee 0x1afa021c0030002) (w 0x1f943d380430072 0xbc43c80370ee6 0xfc010802312ca 0xc7201cc00114a2))))))) (q (w 0x1d543a5875d058e 0xfc43c802f0072 0x8c010896514a2 0x48401f40018002) (w 0x8e00181f88043 0x17c00303ed 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15369420897),(1,53),(2,1148554259925229769),(3,136354945753289),(4,4685909891720541642807),(5,14631420108),(6,786519),(7,1144051208039678006),(8,1876181),(9,1237124),(10,479170744320641245462582891568752690012189),(11,139102583947280),(12,31435871731112846156963862),(13,4401597358545123315739618771132478),(14,136903425425462),(15,124523196671875395038265349),(16,14362312789),(17,11946721428),(18,6567612916119263436885),(19,68916741616795097188433972),(20,118760477474949),(21,103366039478324),(22,8486322019208327643176),(23,12617924756),(26,4685896368825353822246),(27,7379269639968649814071),(29,139103053717710),(30,963886881912619080),(31,1753174),(32,851280945893924904),(35,589440341934467877103484578747841910218781),(36,11807033168605540065309),(37,563003285842878524),(40,114852565022341691370676284),(41,37782510824075525693423645),(42,26296719413556568553611286),(43,9150157086438600482871),(47,1000349247404609903721594560550),(48,9195020328),(50,5050844916272896769773550717902889),(51,9195003944),(52,74957201282287039739928617),(53,13490004008),(54,250091696365813772688004620293),(56,539061769700786647720978899806464565067799),(57,135254360293577),(58,37782510954693659789369373),(61,344402479567840996504895849179025445822493),(62,1022569908321378652671854321702),(66,614056646680787560857170681918),(69,9408875425917187055816),(70,74956979898828610739863593),(71,1393940870750453483152542626525872306040176669),(83,96768030212136),(84,10000425012),(86,959351393092788276),(87,10000310324),(89,14295408692),(90,117107988668468),(96,959367334869762088),(97,9408979023553499947060),(102,12282159236),(112,12986944728738600443921),(130,262462330902642123870004674578),(131,1761376),(132,9335047911177784369204),(133,126034354072506568654004260),(135,9798992004),(141,13134536697924534214661),(144,8322211925),(145,8296297841557608422543782725386257),(146,95116883034152),(149,90718635196456),(150,125905154768936),(152,125905692565556),(155,1026915284114505769),(160,16711139392),(164,100617059360808),(165,68626567846555880484360726887426089001),(166,127005338427432),(167,100616522227752),(168,127005875298344),(169,127004801294376),(171,139104865665236),(172,819750800901324841),(185,91270472073256),(186,127005338173480),(187,11007057972),(191,1148544913002537000),(192,1139511322648936488),(193,12483674284),(196,12617670708),(202,59485508650031222213458178638443257922),(205,1753184),(206,11806479192864413949969),(208,14905446628856040898589),(216,9408956496205822722100),(218,1108003718585311284),(226,11879702568),(228,2150175606465101724096830399414301),(230,1860056471401119795),(234,12282388532),(235,12550823988),(236,12013690932),(237,1107986125325435030),(238,15385147560759206051860),(241,314467903397401870129397424169),(242,16710697024),(243,959381083329708167),(253,846774597487591476),(254,103365100077108),(257,118210788319304),(264,104465886920854),(265,118211795853364),(269,117110606323764),(270,972894631259349032),(274,972894631594893445),(275,117111478468741),(277,1108003718115483700),(278,63145470000283397004500115044417675293),(279,14905446628856175190060),(285,1711436584052023325),(300,138544706920512),(303,1585320401457192977),(304,1720444882952609847),(305,138552692940864),(307,12819292332),(313,108202661339699891323461673),(314,140204578291884),(315,15385471835326009483324),(325,139100905914420),(326,110512731111464),(328,824250550828695592),(336,3456759802611396243640586916833859183545827332),(338,3800421137435417001991),(353,140204712845364),(367,1148557008100360244),(369,963883583378350214),(370,17114325164),(373,2064508),(375,1107994922022248500),(376,8523413693781125963953),(384,9408956488511255027847),(389,125906363392052),(390,968384434159108228),(391,15053020595190753755202),(392,117112082866309),(395,17114456236),(397,37782510954696409709330492),(404,100615448461398),(406,122113314174702019078856733),(413,881489780646695517812570234948),(416,990909030104334388),(418,1107986123714625588),(420,4095636594410358423596),(421,117110606282804),(422,9076816019291618295955),(428,4612172457769041264669),(434,37782658542159797596684305),(439,124826276812127629019258942),(446,16980582464),(454,30528956027997586175721489),(456,262474421489161483201370275844),(457,572010484829167636),(459,860285397040791604),(469,14647106643980540108804),(470,4612140932571649646633),(472,4612140935321771155529),(473,309521885785499995704404811836),(474,11806488200064608313361),(475,999917878962077846),(498,103363018915880),(501,16710942784),(504,1531277205459083332),(505,1445725305884565583),(530,99135754568056224505733137),(531,31133566511758590756855849),(548,31435871780660140451487751),(550,15436906723),(553,14228578388),(555,1031427681042202664),(570,14056905430107952029764),(575,130857387475110),(587,9371513496330056687701),(588,972891882211819653),(609,1531277205459083284),(619,127007820882013),(621,950360136756658228),(622,1032479775533247790653549084724),(630,127007486189734),(631,1585320401457307733),(641,117110270623796),(642,138552828133500),(643,17046683732),(652,1135011021490184339),(664,1108012517094449353),(682,1585335794821341257),(685,38387453524891682856165414),(692,17047396478),(698,1787965337157812228),(701,1823994134176776196),(702,3318039),(703,1842008532686258180),(713,1148555359436914878),(717,14227914836),(718,2924897),(719,3186967),(724,15938549880221713530900),(727,262470492037476332793191841836),(734,4612068857383009550348),(737,990910679573217332),(738,103366375276596),(740,3547433),(743,17114259508),(746,14942340130748496445506),(748,1148553160883421371),(752,118211795779636),(755,97868145918004),(758,3547447),(760,124805576818740),(765,3547457),(767,140204712501300),(772,968391031362986036),(774,120960709206068),(777,135802303709236),(778,3481929),(779,3514697),(782,14610298737421724516418),(783,136903493189684),(784,1878068121400131634),(794,117110606028852),(796,116009483796532),(809,3514721),(816,126034501659974905484714052),(841,136351724003460),(857,67),(885,14020088513049064382509),(894,4612235510914549817373),(959,93702007797182400056147986),(1018,12618036868861838114889),(1025,3416421),(1029,3383607),(1030,3416445),(1032,4686036004055785652309),(1046,14563311688),(1054,4686035991409254187037),(1055,3579091739247999860758),(1056,3137889),(1057,4685968444013859700798),(1067,3416405),(1072,29319919473864323361112112),(1078,14093884496543291547703),(1084,2089209),(1085,16711876791),(1086,136349441753140),(1104,14564270166),(1105,14563328072),(1115,3383655),(1117,4686035998008270356542),(1121,17114800344),(1128,16644235396),(1131,11437553318590417354790),(1143,4685896367176019271718),(1149,4612235510914550038588),(1158,4686022487209388245054),(1162,3514711),(1165,15237573608719084118071),(1172,4612172460519632535612),(1173,3579091739246523301948),(1179,1148553160883396798),(1183,12544240884268099321929),(1191,1950092727203282982),(1197,15385147558010427047996),(1202,2040039),(1211,16712122581),(1213,127005875388591),(1214,16711868599),(1258,31133566520768538924982345),(1259,2039991),(1261,38386973864503724162400276),(1266,14564368470),(1271,136353871487108),(1296,9298140916629932490900),(1303,136903760986196),(1304,8523368657784785150088),(1305,136354073288905),(1306,68916741670855888258367620),(1307,68916741666347340694462600),(1320,2040023),(1323,2398355985748178911254),(1327,4686036005155297280085),(1329,140204712829133),(1331,106397573658627413702680644),(1334,107599010100150317097787465),(1348,8153897781426362400790),(1390,2040009),(1401,2695489),(1404,16711753911),(1419,15385147560759206117436),(1431,1585320401322975249),(1432,2040021),(1433,17114800341),(1447,120960574890117),(1449,2150158273491163044391432973639684),(1456,10773132750418941878293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x7f201cc00303f5 0xc05440438006 0x13600180ae808b 0x76202cc0030169) (w 0xc0ea405b8006 0x18e00181d680bb 0x170a03cc0030261 0xc43e407f8006)) (q (w 0x21e00185c48107 0x173a044c0030689 0xc2f040918006 0x25e00185e68127) (w 0x17c204dc0030515 0xc2ff409d8006 0x28600182c2813f 0xaa051c0030209))) (q (q (w 0xc013402b8006 0x29600180ac804f 0x1832054c0030c11 0xc30f40ab8006) (w 0x2be001830a815b 0xe5a058c00305bd 0xc30940b58006 0x2fe00181b0817b)) (q (w 0xd02063c0030695 0xc31a40c98006 0x2ce00180b281a7 0xbba06ac0030c71) (w 0xc28140d78006 0x36e00184da81b3 0x42206ec00309b9 0xc09640e58006)))) (q (q (q (w 0x3a6001818881cf 0x8aa075c0030255 0xc0bb40ed8006 0x3c6001845681df) (w 0xf92079c0030435 0xc0c040f58006 0x3e6001812481ef 0x30207ec00316c1)) (q (w 0xc06140c18006 0x3fe00182128187 0x66a001c0030369 0x1f2000c001020e) (w 0x44401c407d827e 0x2bc077810e8203 0x39c020800101ce 0x76a020c00101e2))) (q (q (w 0x3b404d808700f2 0x145c1d380af0652 0x146c3da40798002 0x21e00880010a2e) (w 0x1b5a03cc0790fdd 0x145c0018255107a 0x2be0008079010e 0x70c13e81dd0be9)) (q (w 0x25436b82470d76 0x21c0008041017e 0x1e43e780af0fe2 0x10412a80028083) (w 0x44be80010a2e 0x254118802e8083 0x275c02087c2805f 0x4422940798002))))) (q (q (q (q (w 0xbc47d40118002 0x174210839307f2 0x66c09085250002 0x2443f8402f8082) (w 0x4008802f0083 0x1dbc00089d700f2 0x2a000c00113ae 0x13d401340118a62)) (q (w 0x32c0148a3500e6 0x2cc04980ff078a 0x1ed4013c00106fe 0x3ac15880308053) (w 0x38c07c801300ee 0x2cc1e6806b043a 0xa6014803e805f 0xae069802b021d))) (q (q (w 0x8e02c80eb0045 0x5240a7809b0055 0x17407b82670422 0x1341868a368057) (w 0xf1c03580e3008a 0x167c2d940318002 0xddc0c680fd0efe 0xe64330810b09d6)) (q (w 0x11614c8857071e 0x29c04e82f11461 0x27bc02680eb005a 0x1ac01880cf018a) (w 0xed435d402d878e 0x80c0e640318eb2 0x202c03e88d70582 0x1f8409f80310be6)))) (q (q (q (w 0xba43ac825d000e 0x1f82018c38b005a 0xb40188487000e 0x1e00087d90716) (w 0x195c32785ed0089 0x11659786ba8063 0x1f6436b83fb0062 0xc63ac825d0002)) (q (w 0x1361da8af30849 0x562fa864f0029 0x1d64018804d0d75 0xc600087d90532) (w 0x684275857d0efd 0x9fc13d838f037a 0x2642fd85ed10ae 0x2cbc1c686570c9e))) (q (q (w 0x1b5c26b86bb0532 0xe2c01884850fc2 0x1f643ac825d0fce 0xa400387a30002) (w 0x210413040078f9e 0x1c3b740318882 0x35c06f83b6800f 0x276a026c5170112)) (q (w 0x1340448419012a 0x145c001825501a2 0x1c3e786d707f6 0x10a001c7c30052) (w 0x34c059810f01d6 0x93403785bc800f 0x29b42ce85548053 0xa6424280dc8087)))))) (q (q (q (q (q (w 0x1b2c36486d30c9e 0xa026c6fd087a 0x4fc2ad400394a2 0xe001803e80b3) (w 0x1e8a037c0010fb1 0x1dbc12e802f010a 0x4843da80030842 0x15c3b7402f8006)) (q (w 0x31a017c02f00af 0x3e404d818300c6 0xd0c171407382ea 0x13140e0847f0692) (w 0x210c430819f029a 0xd9c118809b0062 0x1ac35d80070f46 0x1f8412e807300c2))) (q (q (w 0xbc21083a70ede 0x48417587b50006 0xaa017c0570006 0x1ed43ac80c1019a) (w 0xbc00182eb0242 0x95400d8a348057 0x5240e28211051a 0x2cc06d80c10842)) (q (w 0x294148401b8002 0x60c05a82290422 0x3cc04b80cd0036 0x6e02e80b30182) (w 0x12ec25080a30c41 0x22ec41f80810c9e 0xe4c2778a5f1022 0x6c3da837307f2)))) (q (q (q (w 0x1f9c2928421088e 0x6e00087590fb2 0x1a4c075806702e5 0x1f840a88515042e) (w 0xac3ac805d0036 0x2cc400dc02f0006 0x193412f80168057 0x148412e882d06de)) (q (w 0xac282859b0ec6 0xe9c00d80210842 0x2cc400e40178006 0x6c1d38021002e) (w 0x2436540178006 0x2629284210dfa 0xf4428f84f50049 0x243b18037004b))) (q (q (w 0x5c00d802b0006 0x1e741638074805f 0xc600087d50da2 0x149437e8af90d89) (w 0xdc0268030806f 0xfe429289650842 0xf443b04031803a 0xfac3a3887b13aa)) (q (w 0x741fc80310ed2 0xac00180010842 0x5e00d8017005e 0x56401c817d026d) (w 0xdac00dc1e701ca 0x89401d84ed05a6 0x427984f5073e 0xe0415480108057))))) (q (q (q (q (w 0x4603f83a509fa 0xdac27f84990035 0xec27682d30a62 0x1f84000802b0022) (w 0x13944a786568023 0x90c0e4890d087a 0x23bc01a84bb0972 0x97409f848700b2)) (q (w 0x1f9c1e686d70022 0x4600081ff0fb2 0x32422d85010201 0xcec2a98293093a) (w 0x2d4a00dc52309c2 0x9ec52b83ff07e6 0x6c08d82311256 0x108427284e10a56))) (q (q (w 0x54401848b04ba 0x1ac402386ae802b 0x1b5c03d801510da 0x97400887a303c6) (w 0x20c3ec87e70842 0x4600080030242 0x2d3c1b880b71511 0x1e8a00ac311044e)) (q (w 0x25ec3f0401b80d2 0x26c09b80150036 0x17407980d9012e 0x1dbc04180110eb2) (w 0x5c21086b305d6 0x1ed400080030242 0x1b5a008c0030242 0x149400184210dfa)))) (q (q (q (w 0x2cc4008c0110ede 0x6e05e8976802b 0x13cc0cc8225026d 0xf2c4bb80ad0036) (w 0xf200dc0010166 0xe9c0108add00ca 0xac00480308057 0xc00b8011002a)) (q (w 0x1d8401287628013 0x98c3b5877113aa 0x243b4837d0ec6 0x10840088965002a) (w 0xa004c0010006 0x38a001c009001a 0x1464052400993de 0x1c059810f012e))) (q (q (w 0x35418840078046 0xf3407188d101d6 0x361c5808300d6 0x2c2008c0a10fe1) (w 0xc5c01d800b085e 0x1fba005ca63013e 0x4600187c30022 0xe9c0ab800b0fe1)) (q (w 0x463f780110006 0xb405980a90011 0x263e1806b1142 0x3fc055808b0829) (w 0x193c022401593ca 0xfe414c80dd002f 0x1e8c24280150f6a 0x4429f846b0012))))))) (q (q (q (q (q (q (w 0xc3e187f100de 0x16c1a640098f9e 0x2cc087839f1442 0x107c1658074802b) (w 0x295c014822e804b 0xae12381d10132 0x8bc272880d0dd5 0xebc02a82a50c6e)) (q (w 0xeac01583910aea 0x1b41b285d50c3a 0x91c02583f906e6 0x1f3c36b86bb004a) (w 0x1f9c03780110d66 0x2400687b50eb2 0x2034329822c801b 0x19d433686730bf6))) (q (q (w 0x9420d8043032a 0xb1c242844700ea 0x1e8c36b87cf0006 0x1bc0088009001a) (w 0x246c09140098d66 0x16a4314822f0bf6 0x15fc04c84c30052 0xd94036830f0baa)) (q (w 0x91c02583f906e6 0x20340288b16801b 0xb3422483af0c6e 0xfe41b984470176) (w 0x152419284748023 0x22014c49f1252 0x1a004c0030082 0x184009810f00b6)))) (q (q (q (w 0x9c3e1401380ce 0xa644ad8016804f 0x91c20080270b36 0x1e8c06187ef0dae) (w 0x1f640bf84c10f9e 0x1fc400487e10a1a 0x9e00080030f86 0xb0407d8153009d)) (q (w 0x10644688075000e 0x60c03185d90046 0x1fbc009817501f2 0x1fc4260850d0016) (w 0x1b5c01380090fc2 0x9dc18140078006 0xc6c27782c10c9e 0x24dc12384191466))) (q (q (w 0x9d417286d70b26 0x1434035817501f2 0x166c1d3802107f2 0x1f842608027000e) (w 0x4e00187f10012 0x1e8c49f8857002d 0xe9c01083f90fb2 0x24003859b06e6)) (q (w 0x1f3c0098001004e 0x260018568800f 0x1b6c012800d0d7d 0x3a40878033001b) (w 0x1f9422387ed01ea 0x1ee43ee802112ca 0x1c3e98a510012 0x32009c0010006))))) (q (q (q (q (w 0x8c400884470fda 0x29443ee80210026 0x1f943e980090f72 0x4001800712ca) (w 0x1d743598a51007e 0x1c43c8003000e 0x1fc2003c00713ae 0x1c3b740098006)) (q (w 0x1e00180070282 0x1e9c3dc801b0fe1 0xbaa006c0070006 0x1e5a008c00d0016) (w 0x52009c7b515ba 0x143c18080a9089a 0x1e8c3e1800506fe 0x34009853f105a))) (q (q (w 0x4ec02940158002 0x38200bc00704b6 0x151c29385af083e 0x2034329849f0476) (w 0x70c2fa85f906b2 0x10041d68247033a 0x1b5c00b86bb000e 0x1acc3f3876f0037)) (q (w 0x4400a87cf00de 0x230a008c7590026 0x2440068011105a 0xc283400d801a) (w 0x1004123808c8023 0xbac59987cf0dae 0x4400680070016 0x44599876e8017)))) (q (q (q (w 0xa84103400b8016 0x1fd40b384eb022a 0xeac2bd807100be 0x172430b8915003e) (w 0x19d433988b70bda 0x9cc16380b90176 0x1ed44618a2f0032 0x12143bc87b10f72)) (q (w 0x1c2cd813f0f5a 0x743b180010006 0x3400587b50f56 0x1b5c2f980488017) (w 0x1fbc21a80cb0296 0x1dbc00287e10142 0x1c00487a30eb2 0x1f82006c7c31146))) (q (q (w 0x1f0c0068487000a 0x1c00487a30fb2 0xa404740058002 0xfe41d68017004a) (w 0x2c09082470096 0x1f9c00d400d800e 0x2c09087d90f16 0x1f3c002876f0002)) (q (w 0xdd41d940058eb2 0xcb453385d50a4e 0x256c2fa86110c9e 0x2843f782470762) (w 0x1f9c3b786d707f6 0x122c14c87590f16 0x1c00580090fb2 0x143e787c30002)))))) (q (q (q (w 0x185421286ba8023 0x122c00883f10c5e 0x1f3c3ec80050532 0x244000800b000e) (w 0x2652880058012 0x1e4c3f6800d0db5 0x25943f287dd090e 0xc00487c7000a)) (q (w 0x1e9c0078001000e 0x1f1c3e98497084e 0x244b287dd0fca 0xc003800b000a) (w 0xe00288790002 0x14fc12c842703c9 0x25943b587690042 0xc0048765000a))) (w 0x80070016 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h58 h59 h64 h76 h79 h80 h92 h116 h120 h122 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u76 Z804 76) 79) 80)
  have u72 := (R u80 (R u79 (R u76 Z808 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752404 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1353,Z2345,Z3635⟩,⟨(R u1 Z408 1),(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2644 u116 116),Z3821⟩,⟨(R u21 (R u1 Z836 1) 21),Z1866,(R u121 Z2944 121),Z4007⟩,⟨(R u85 Z1069 85),(R u121 Z2096 121),Z3328,(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1461 21),Z2388,Z3668⟩,⟨Z478,Z1732,Z2771,Z3876⟩,⟨Z904,(R u101 (R Z1904 u69 69) 101),(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128),Z4027⟩,⟨(R u21 Z1130 21),(R Z2167 u122 122),Z3424,Z4108⟩⟩,⟨⟨(R u65 Z116 65),Z1513,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3735⟩,⟨(R u79 (R u76 Z539 76) 79),Z1765,(R u120 Z2837 120),(R Z3943 u78 78)⟩,⟨Z954,(R u101 Z1939 101),Z3166,(R Z4047 u60 60)⟩,⟨Z1196,Z2251,Z3509,Z4128⟩⟩,⟨⟨(R u76 Z175 76),Z1566,(R (R Z2588 u116 116) u122 122),Z3776⟩,⟨(R u76 Z606 76),Z1811,(R u57 Z2923 57),Z3985⟩,⟨Z992,Z2022,(R Z3237 u59 59),(R Z4067 u96 96)⟩,⟨Z1288,(R u101 Z2316 101),Z3570,(R Z4151 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1364 u28 28) u59 59),Z2349,Z3644⟩,⟨(R u65 Z437 65),(R u37 (R u1 Z1678 1) 37),Z2657,Z3833⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1870 u116 116),(R u121 Z3028 121),Z4014⟩,⟨(R u21 Z1080 21),(R u121 Z2109 121),Z3337,Z4090⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1481 85),(R Z2406 u15 15),Z3707⟩,⟨(R u76 Z488 76),Z1749,(R u120 Z2791 120),Z3881⟩,⟨Z922,(R u37 Z1908 37),(R u57 Z3112 57),Z4033⟩,⟨(R u21 Z1142 21),Z2188,Z3446,Z4114⟩⟩,⟨⟨(R u65 Z128 65),Z1518,Z2511,Z3752⟩,⟨(R u79 (R u76 Z544 76) 79),Z1774,(R u120 Z2841 120),(R Z3949 u78 78)⟩,⟨Z967,(R u37 Z1961 37),(R (R Z3184 u58 58) u64 64),Z4052⟩,⟨Z1235,(R u76 Z2259 76),Z3515,(R Z4133 u112 112)⟩⟩,⟨⟨(R u76 Z182 76),Z1592,(R (R Z2593 u116 116) u122 122),Z3783⟩,⟨(R (R Z644 u5 5) u15 15),Z1818,(R u57 Z2927 57),Z3991⟩,⟨(R Z1013 u28 28),(R Z2034 u56 56),(R Z3261 u128 128),(R Z4071 u96 96)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2329,Z3577,(R Z4157 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1388 u92 92),(R (R Z2377 u78 78) u112 112),Z3653⟩,⟨(R u65 Z447 65),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37),Z3861⟩,⟨Z883,(R u101 Z1889 101),(R u121 Z3038 121),Z4018⟩,⟨(R u21 Z1086 21),(R Z2139 u44 44),Z3352,Z4100⟩⟩,⟨⟨Z87,Z1500,Z2425,Z3713⟩,⟨(R u76 Z500 76),Z1753,(R u120 Z2795 120),Z3886⟩,⟨Z927,(R u37 Z1913 37),Z3129,Z4037⟩,⟨(R u85 Z1159 85),(R (R Z2195 u44 44) u59 59),Z3458,Z4118⟩⟩,⟨⟨Z141,Z1544,Z2547,Z3760⟩,⟨(R u76 Z548 76),Z1796,Z2858,(R Z3953 u78 78)⟩,⟨Z971,(R u37 Z1972 37),(R (R Z3207 u122 122) u128 128),(R Z4056 u112 112)⟩,⟨(R u57 Z1251 57),(R u76 Z2269 76),Z3524,(R Z4139 u112 112)⟩⟩,⟨⟨Z262,(R u79 Z1598 79),Z2613,Z3789⟩,⟨Z677,Z1830,(R u121 Z2936 121),Z3996⟩,⟨(R Z1038 u116 116),Z2064,Z3318,(R Z4077 u96 96)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2335,Z3613,(R Z4166 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1392 u92 92),Z2382,Z3661⟩,⟨Z466,Z1726,(R u101 (R u85 Z2745 85) 101),Z3871⟩,⟨Z898,(R u101 Z1894 101),(R (R (R Z3099 u116 116) u122 122) u128 128),Z4023⟩,⟨(R u85 Z1107 85),(R (R Z2143 u44 44) u58 58),Z3410,Z4104⟩⟩,⟨⟨(R u1 Z92 1),Z1507,(R (R Z2456 u44 44) u64 64),Z3719⟩,⟨Z528,Z1758,Z2823,(R (R Z3909 u72 72) u112 112)⟩,⟨Z936,(R u101 Z1933 101),(R u121 Z3143 121),(R Z4041 u112 112)⟩,⟨Z1182,Z2219,Z3496,Z4123⟩⟩,⟨⟨Z157,Z1557,(R Z2562 u58 58),Z3769⟩,⟨(R u79 Z557 79),Z1800,(R u120 (R Z2908 u116 116) 120),(R Z3959 u78 78)⟩,⟨Z983,(R u101 Z1998 101),(R (R Z3232 u59 59) u64 64),(R Z4062 u60 60)⟩,⟨(R u121 Z1271 121),Z2299,Z3564,(R Z4145 u60 60)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1628 u28 28) u64 64),(R Z2619 u59 59),Z3813⟩,⟨(R u80 (R u79 Z753 79) 80),(R Z1843 u44 44),(R u121 Z2940 121),(R Z4000 u112 112)⟩,⟨(R u21 Z1044 21),(R u57 Z2076 57),Z3323,Z4081⟩,⟨(R (R Z1338 u92 92) u122 122),Z2341,Z3618,(R (R Z1338 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1355,Z2346,Z3637⟩,⟨(R u1 Z411 1),(R u37 (R u1 Z1666 1) 37),(R Z2645 u116 116),Z3823⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1867 u116 116),(R (R u121 Z2945 121) u122 122),Z4008⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2100 121),Z3331,(R Z4086 u112 112)⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1462 21),Z2390,Z3670⟩,⟨Z479,Z1734,(R Z2776 u56 56),Z3878⟩,⟨Z906,Z1905,Z3105,Z4028⟩,⟨(R u21 Z1131 21),(R Z2168 u122 122),Z3427,(R Z4111 u60 60)⟩⟩,⟨⟨(R u65 Z117 65),Z1514,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3739⟩,⟨(R u76 Z541 76),Z1770,(R u120 Z2838 120),(R Z3944 u78 78)⟩,⟨Z956,Z1958,(R (R Z3179 u58 58) u64 64),Z4048⟩,⟨Z1199,Z2252,Z3510,(R Z4130 u60 60)⟩⟩,⟨⟨(R u76 Z176 76),Z1571,(R (R Z2589 u116 116) u122 122),Z3778⟩,⟨(R (R u76 Z615 76) u92 92),Z1813,(R u57 Z2924 57),Z3986⟩,⟨Z1001,Z2024,(R Z3258 u128 128),(R Z4068 u96 96)⟩,⟨Z1294,(R u101 Z2317 101),Z3572,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1365 u28 28) u59 59),Z2353,Z3645⟩,⟨(R u65 Z440 65),(R u101 (R u65 Z1692 65) 101),Z2663,Z3835⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1873 37),(R u121 Z3029 121),Z4015⟩,⟨(R u21 Z1082 21),Z2117,Z3339,(R Z4097 u60 60)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1482 85),Z2420,Z3708⟩,⟨(R u76 Z489 76),Z1750,(R u120 Z2792 120),Z3882⟩,⟨Z923,(R u37 Z1909 37),(R u57 Z3117 57),Z4034⟩,⟨(R u21 Z1144 21),(R (R Z2191 u44 44) u59 59),Z3447,(R Z4115 u112 112)⟩⟩,⟨⟨(R u65 Z129 65),Z1519,(R u121 Z2516 121),Z3756⟩,⟨(R u79 (R u76 Z545 76) 79),Z1782,(R u120 Z2842 120),(R Z3950 u78 78)⟩,⟨Z968,(R u37 Z1969 37),Z3204,Z4053⟩,⟨(R u57 Z1239 57),Z2263,Z3517,(R Z4134 u112 112)⟩⟩,⟨⟨(R u76 Z187 76),(R u79 Z1595 79),Z2594,Z3784⟩,⟨(R u79 Z656 79),Z1821,(R u57 Z2928 57),Z3992⟩,⟨(R Z1014 u28 28),(R u120 Z2043 120),(R Z3262 u128 128),(R Z4072 u96 96)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2330,Z3578,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1389 u92 92),(R (R Z2378 u78 78) u112 112),Z3654⟩,⟨Z455,Z1712,(R u37 (R u21 Z2720 21) 37),Z3866⟩,⟨Z894,(R u101 Z1890 101),(R u121 Z3039 121),(R Z4019 u96 96)⟩,⟨(R u85 Z1103 85),(R (R Z2140 u44 44) u58 58),Z3372,Z4101⟩⟩,⟨⟨Z88,Z1501,(R u79 Z2426 79),Z3715⟩,⟨(R u76 Z501 76),Z1754,Z2796,(R Z3904 u72 72)⟩,⟨Z929,(R u37 Z1915 37),(R u121 Z3132 121),Z4038⟩,⟨(R u85 Z1166 85),(R Z2196 u59 59),Z3488,Z4119⟩⟩,⟨⟨Z147,(R (R Z1550 u78 78) u96 96),Z2548,Z3762⟩,⟨(R u79 Z551 79),Z1797,(R u120 Z2895 120),(R Z3954 u78 78)⟩,⟨Z972,(R u101 Z1985 101),(R Z3209 u122 122),Z4057⟩,⟨Z1256,(R Z2270 u112 112),Z3525,(R Z4140 u112 112)⟩⟩,⟨⟨(R Z270 u5 5),(R u79 Z1599 79),(R Z2615 u59 59),Z3791⟩,⟨(R Z694 u16 16),(R Z1839 u44 44),(R u121 Z2937 121),Z3997⟩,⟨(R (R Z1039 u92 92) u116 116),(R u57 Z2067 57),Z3319,(R Z4078 u96 96)⟩,⟨Z1331,Z2336,Z3614,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1393,Z2383,Z3663⟩,⟨Z469,Z1727,(R u101 (R u85 Z2746 85) 101),Z3873⟩,⟨Z899,(R u101 Z1895 101),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128),Z4024⟩,⟨(R u85 Z1109 85),Z2161,Z3412,(R Z4105 u112 112)⟩⟩,⟨⟨(R u1 Z102 1),Z1510,(R (R Z2457 u16 16) u44 44),Z3721⟩,⟨Z532,Z1760,Z2824,(R (R Z3915 u60 60) u72 72)⟩,⟨Z941,(R u101 Z1934 101),(R u121 Z3144 121),Z4042⟩,⟨Z1187,Z2220,Z3500,(R Z4124 u112 112)⟩⟩,⟨⟨Z160,Z1558,(R Z2563 u58 58),Z3773⟩,⟨Z558,Z1801,(R (R u120 Z2909 120) u128 128),(R Z3960 u78 78)⟩,⟨Z985,Z2011,(R (R Z3233 u59 59) u64 64),Z4063⟩,⟨(R u121 Z1274 121),(R u101 Z2304 101),Z3566,Z4146⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2641 u116 116),Z3816⟩,⟨(R u80 (R u79 Z759 79) 80),(R Z1844 u44 44),(R u121 Z2941 121),Z4002⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2080 57),Z3325,Z4082⟩,⟨(R Z1339 u122 122),Z2342,Z3619,(R Z1339 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1358,Z2347,Z3639⟩,⟨Z429,(R u37 (R u1 Z1672 1) 37),Z2650,Z3825⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1868 u116 116),(R u121 Z3026 121),(R Z4011 u60 60)⟩,⟨(R u21 Z1077 21),(R u121 Z2102 121),Z3333,Z4087⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1467 21),Z2394,Z3672⟩,⟨(R Z480 u12 12),Z1735,(R Z2777 u56 56),Z3879⟩,⟨Z920,(R u37 Z1906 37),(R u57 Z3106 57),(R Z4031 u60 60)⟩,⟨(R u21 Z1133 21),(R Z2169 u122 122),Z3428,Z4112⟩⟩,⟨⟨(R u65 Z126 65),Z1515,Z2488,Z3742⟩,⟨(R u76 Z542 76),Z1771,(R u120 Z2839 120),(R Z3945 u78 78)⟩,⟨Z957,(R u37 Z1959 37),(R (R Z3180 u58 58) u64 64),Z4049⟩,⟨(R u120 Z1215 120),(R u76 Z2253 76),Z3512,Z4131⟩⟩,⟨⟨Z177,(R Z1579 u15 15),(R (R Z2591 u116 116) u122 122),Z3780⟩,⟨Z618,Z1814,(R u57 Z2925 57),(R Z3987 u96 96)⟩,⟨(R Z1010 u28 28),Z2026,(R Z3259 u128 128),(R Z4069 u96 96)⟩,⟨Z1296,(R u101 Z2320 101),Z3574,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1366 u28 28) u59 59),Z2361,Z3651⟩,⟨(R u65 Z441 65),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3841⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1879 37),(R u121 Z3036 121),Z4016⟩,⟨(R u21 Z1083 21),Z2135,Z3341,(R Z4098 u60 60)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1488 85),(R u79 Z2421 79),Z3710⟩,⟨Z495,Z1751,(R u120 Z2793 120),Z3883⟩,⟨Z924,(R u37 Z1910 37),(R u57 Z3118 57),(R Z4035 u96 96)⟩,⟨(R u85 Z1156 85),(R (R Z2193 u44 44) u59 59),Z3454,Z4116⟩⟩,⟨⟨(R u65 Z130 65),Z1520,Z2537,Z3758⟩,⟨(R u76 Z546 76),Z1785,Z2849,(R Z3951 u78 78)⟩,⟨Z969,(R u37 Z1970 37),(R (R Z3205 u122 122) u128 128),Z4054⟩,⟨(R u57 Z1245 57),(R u76 Z2264 76),Z3521,(R Z4135 u112 112)⟩⟩,⟨⟨Z258,(R u79 Z1596 79),Z2600,Z3786⟩,⟨(R u79 Z660 79),Z1822,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3993⟩,⟨(R Z1036 u92 92),(R u120 Z2049 120),Z3263,(R Z4073 u96 96)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2332,Z3579,Z4160⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1390 u92 92),(R (R Z2379 u78 78) u112 112),Z3656⟩,⟨Z459,Z1723,(R u101 (R u85 Z2736 85) 101),Z3868⟩,⟨Z896,(R u101 Z1891 101),(R u121 Z3040 121),Z4021⟩,⟨(R u85 Z1104 85),(R (R Z2141 u44 44) u58 58),Z3399,Z4102⟩⟩,⟨⟨(R u1 Z90 1),Z1503,(R u79 Z2427 79),Z3716⟩,⟨Z505,Z1755,Z2797,(R Z3907 u72 72)⟩,⟨Z930,Z1931,(R u121 Z3137 121),Z4039⟩,⟨(R u85 Z1168 85),Z2217,Z3491,(R Z4121 u60 60)⟩⟩,⟨⟨Z151,Z1553,Z2553,Z3763⟩,⟨Z554,Z1798,(R (R u120 (R Z2906 u116 116) 120) u128 128),(R Z3955 u78 78)⟩,⟨Z980,(R u101 Z1995 101),(R (R Z3210 u122 122) u128 128),Z4058⟩,⟨(R u121 Z1265 121),Z2276,Z3557,Z4141⟩⟩,⟨⟨Z292,Z1608,(R Z2616 u59 59),Z3792⟩,⟨(R Z695 u16 16),(R Z1840 u44 44),(R u121 Z2938 121),Z3998⟩,⟨(R (R Z1040 u92 92) u116 116),(R u57 Z2070 57),Z3321,Z4079⟩,⟨(R (R Z1336 u92 92) u122 122),Z2339,Z3615,(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1449 21),Z2385,Z3665⟩,⟨Z476,Z1728,Z2753,Z3874⟩,⟨Z901,(R u101 Z1896 101),(R (R (R Z3101 u92 92) u122 122) u128 128),(R Z4025 u112 112)⟩,⟨(R u85 Z1111 85),(R Z2164 u122 122),Z3415,Z4106⟩⟩,⟨⟨(R u1 Z103 1),Z1511,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3722⟩,⟨(R (R Z533 u12 12) u15 15),Z1761,(R Z2829 u56 56),(R Z3916 u72 72)⟩,⟨Z944,(R u101 Z1936 101),(R u121 Z3150 121),Z4043⟩,⟨Z1190,Z2221,Z3505,Z4125⟩⟩,⟨⟨(R Z162 u12 12),Z1560,(R Z2565 u58 58),Z3774⟩,⟨(R u76 Z600 76),Z1808,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3982⟩,⟨Z988,Z2016,(R (R Z3234 u59 59) u64 64),Z4064⟩,⟨(R u121 Z1277 121),(R u101 Z2310 101),Z3568,Z4147⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z1630 u16 16) u64 64),(R Z2642 u116 116),Z3817⟩,⟨(R u80 (R u79 Z760 79) 80),Z1845,(R u121 Z2942 121),Z4003⟩,⟨(R u85 Z1060 85),(R u57 Z2083 57),Z3326,Z4083⟩,⟨(R (R Z1340 u92 92) u122 122),Z2343,Z3620,(R (R Z1340 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1363 u28 28) u59 59),Z2348,Z3641⟩,⟨(R u65 Z434 65),(R u37 (R u1 Z1677 1) 37),Z2651,Z3830⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1869 u116 116),(R u121 Z3027 121),(R Z4012 u60 60)⟩,⟨(R u21 Z1078 21),(R u121 Z2106 121),Z3335,Z4089⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1475 85),Z2399,Z3689⟩,⟨(R Z481 u12 12),Z1737,(R u120 Z2790 120),Z3880⟩,⟨Z921,(R u37 Z1907 37),(R u57 Z3111 57),Z4032⟩,⟨(R u21 Z1140 21),Z2170,Z3441,Z4113⟩⟩,⟨⟨(R u65 Z127 65),Z1516,(R u57 Z2490 57),Z3746⟩,⟨(R u79 (R u76 Z543 76) 79),Z1773,(R u120 Z2840 120),(R (R Z3946 u78 78) u96 96)⟩,⟨Z959,(R u37 Z1960 37),(R (R Z3181 u58 58) u64 64),(R Z4050 u96 96)⟩,⟨(R u120 Z1221 120),(R u76 Z2258 76),Z3514,Z4132⟩⟩,⟨⟨(R u76 Z181 76),(R u79 Z1591 79),(R Z2592 u122 122),Z3782⟩,⟨(R (R Z642 u5 5) u15 15),Z1817,(R u57 Z2926 57),(R Z3988 u96 96)⟩,⟨(R Z1011 u28 28),Z2029,(R Z3260 u128 128),(R (R Z4070 u96 96) u112 112)⟩,⟨Z1305,Z2325,Z3575,(R Z4156 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1367 u59 59),Z2372,Z3652⟩,⟨(R u65 Z446 65),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z3854⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z3037 121),Z4017⟩,⟨(R u21 Z1085 21),(R (R Z2138 u44 44) u58 58),Z3351,Z4099⟩⟩,⟨⟨(R u65 Z71 65),Z1496,(R u79 Z2424 79),Z3712⟩,⟨(R u76 Z499 76),Z1752,(R u120 Z2794 120),Z3885⟩,⟨Z925,(R u37 Z1911 37),(R u57 Z3124 57),Z4036⟩,⟨(R u85 Z1157 85),(R (R Z2194 u44 44) u59 59),Z3456,Z4117⟩⟩,⟨⟨Z139,Z1533,Z2541,Z3759⟩,⟨(R u76 Z547 76),Z1788,Z2850,(R (R Z3952 u78 78) u112 112)⟩,⟨Z970,(R u37 Z1971 37),(R (R Z3206 u122 122) u128 128),Z4055⟩,⟨(R u57 Z1248 57),(R u76 Z2265 76),Z3522,(R (R Z4138 u60 60) u112 112)⟩⟩,⟨⟨Z261,Z1597,Z2607,Z3787⟩,⟨(R (R Z669 u69 69) u78 78),Z1824,(R u121 Z2935 121),Z3994⟩,⟨(R (R Z1037 u92 92) u116 116),(R (R Z2059 u72 72) u112 112),Z3317,(R (R Z4076 u60 60) u96 96)⟩,⟨(R Z1313 u58 58),Z2333,Z3610,(R Z4165 u60 60)⟩⟩⟩,⟨⟨⟨Z35,(R Z1391 u92 92),(R (R Z2381 u78 78) u112 112),Z3658⟩,⟨Z465,Z1724,(R u101 (R u85 Z2742 85) 101),Z3870⟩,⟨Z897,(R u101 Z1892 101),(R u121 Z3041 121),Z4022⟩,⟨(R u85 Z1106 85),(R Z2142 u58 58),Z3403,Z4103⟩⟩,⟨⟨(R u1 Z91 1),Z1504,(R u79 Z2428 79),Z3718⟩,⟨Z512,Z1756,Z2806,(R Z3908 u72 72)⟩,⟨Z932,(R u101 Z1932 101),(R u121 Z3138 121),Z4040⟩,⟨(R u85 Z1170 85),Z2218,Z3495,Z4122⟩⟩,⟨⟨Z153,Z1554,Z2560,Z3764⟩,⟨(R u79 Z556 79),Z1799,(R (R u120 (R Z2907 u116 116) 120) u128 128),(R (R Z3958 u60 60) u78 78)⟩,⟨Z982,(R u101 Z1996 101),Z3211,Z4059⟩,⟨(R u121 Z1268 121),(R u37 Z2296 37),Z3563,Z4142⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R (R Z1627 u16 16) u28 28),(R Z2618 u59 59),Z3810⟩,⟨(R Z697 u16 16),(R Z1842 u44 44),(R u121 Z2939 121),(R Z3999 u112 112)⟩,⟨(R (R Z1041 u92 92) u116 116),(R u57 Z2074 57),Z3322,Z4080⟩,⟨(R (R Z1337 u92 92) u122 122),Z2340,Z3616,(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u21 Z1458 21),Z2387,Z3666⟩,⟨Z477,Z1729,Z2770,Z3875⟩,⟨Z903,(R u101 Z1898 101),(R (R (R Z3102 u92 92) u116 116) u122 122),Z4026⟩,⟨Z1129,(R Z2166 u122 122),Z3422,Z4107⟩⟩,⟨⟨(R u1 Z104 1),Z1512,(R (R Z2459 u16 16) u64 64),Z3724⟩,⟨(R (R Z534 u12 12) u15 15),Z1763,(R Z2830 u56 56),(R Z3917 u72 72)⟩,⟨Z945,(R u101 Z1937 101),Z3158,Z4044⟩,⟨Z1193,Z2222,Z3508,Z4126⟩⟩,⟨⟨(R Z165 u12 12),Z1562,(R Z2567 u58 58),Z3775⟩,⟨(R u80 (R u76 Z604 76) 80),Z1809,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3984⟩,⟨Z989,Z2020,(R (R Z3236 u59 59) u64 64),(R Z4066 u96 96)⟩,⟨(R u121 Z1280 121),(R u101 Z2311 101),Z3569,Z4148⟩⟩,⟨⟨Z406,(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2643 u116 116),Z3820⟩,⟨(R u79 Z776 79),(R Z1865 u116 116),(R u121 Z2943 121),Z4004⟩,⟨(R u85 Z1061 85),(R u121 Z2093 121),Z3327,Z4084⟩,⟨Z1341,Z2344,Z3632,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
