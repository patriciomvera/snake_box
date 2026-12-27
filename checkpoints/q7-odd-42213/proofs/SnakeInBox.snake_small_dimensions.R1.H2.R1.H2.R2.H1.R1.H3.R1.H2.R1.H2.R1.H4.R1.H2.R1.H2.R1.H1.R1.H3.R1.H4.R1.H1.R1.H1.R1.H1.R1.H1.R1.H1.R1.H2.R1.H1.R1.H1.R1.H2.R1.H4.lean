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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (lf 97318524493969) (lf 14966972559) (lf 2023635)) (node (node (lf 927837190414786694) (lf 126455112319016) (lf 927837190414786694) (lf 927837190414786694)) (lf 94905178124558541550665754) (lf 1843401) (lf 3162371)) (node (node (lf 14966841499) (lf 16913031292) (lf 14966841499) (lf 14966841499)) (lf 17114325175) (lf 15101321423) (lf 3178801)) (node (lf 57727649128485) (lf 1646665) (lf 1621353597059760168) (lf 3490139))) (node (node (node (lf 2483134469) (lf 116558702215196) (lf 2483134469) (lf 2483134469)) (lf 3959873587) (lf 14027432137) (lf 16577781943)) (node (node (lf 82814444134824463330082835) (lf 12080472116) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35738221977629) (lf 1810525) (lf 3383707)) (node (node (lf 1351843) (lf 126458065109076) (lf 1351843) (lf 1351843)) (lf 106115624304816) (lf 12986944728738600452128) (lf 3178813)) (node (lf 1532077) (lf 114362699792580) (lf 13429788191944845590572) (lf 3342691))) (node (node (node (lf 11208351879) (lf 548899) (lf 11208351879) (lf 11208351879)) (lf 11363464594523139899412) (lf 14430134419) (lf 9372081034554964132026)) (node (node (lf 1252047976952643590) (lf 16644489270) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 139101174472877) (lf 68725718491165) (lf 3277079)) (node (node (lf 125906229469349) (lf 15033262176) (lf 125906229469349) (lf 125906229469349)) (lf 55531042021381) (lf 57731139018789) (lf 3211591)) (node (lf 12684992677) (lf 6241787981) (lf 69826438291503) (lf 3342697))) (node (node (node (lf 95118293082253) (lf 2031651) (lf 95118293082253) (lf 95118293082253)) (lf 16711688375) (lf 52232641372183) (lf 139104060407996)) (node (node (lf 33537051025429) (lf 13422362691) (lf 33537051025429) (lf 33537051025429)) (lf 69823350956079) (lf 8265136760400524181660) (lf 3211559)) (node (node (lf 88859811084653856798556166) (lf 2031723) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 56630151028807) (lf 13208364209916567371846) (lf 3391821)) (node (lf 16040468655) (lf 15906480269) (lf 16040960177) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 100065222246416) (lf 1204357) (lf 1204357)) (lf 97318390276241) (lf 53331750412361) (lf 2056371)) (node (node (lf 82209907429036952849072136) (lf 138549740404776) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12819325083) (lf 1794139) (lf 3252619)) (node (node (lf 122058542629006) (lf 117661166649416) (lf 122058542629006) (lf 122058542629006)) (lf 35738356260913) (lf 17114587355) (lf 3424565)) (node (lf 10920940892388331929636) (lf 57729796874311) (lf 893035) (lf 3293535))) (node (node (node (lf 78582687194285503361908741) (lf 126454307012636) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12550856883) (lf 14027399313) (lf 8389615707)) (node (node (lf 46731190509587) (lf 139650057355316) (lf 46731190509587) (lf 46731190509587)) (lf 68723839311901) (lf 68725718605909) (lf 3293453)) (node (node (lf 1351717) (lf 138552693194836) (lf 1351717) (lf 1351717)) (lf 811075) (lf 15101321437) (lf 3375425)) (node (lf 1053944579064430754) (lf 12175328519692063703106) (lf 15906676941) (lf 3457381))) (node (node (node (lf 22541129293831) (lf 14227767331) (lf 22541129293831) (lf 22541129293831)) (lf 1499191) (lf 51132995625029) (lf 1711436586065690716)) (node (node (lf 1270064574820999186) (lf 13087801408) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 139100905971869) (lf 139103053766869) (lf 3244315)) (node (node (lf 6641602578041397330052) (lf 139653010145376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125907840344261) (lf 13134550210374361710628) (lf 3375433)) (node (lf 15906349229) (lf 7315497029) (lf 17114718439) (lf 3309933))) (node (node (node (lf 112710479093893) (lf 17046683683) (lf 112710479093893) (lf 112710479093893)) (lf 16711688373) (lf 1540282755446259734) (lf 1720444884832075838)) (node (node (lf 85837127663781805736280076) (lf 14362001475) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 11732696719070832541742) (lf 53332690034775) (lf 3375401)) (node (node (lf 127005338427527) (lf 17046683755) (lf 127005338427527) (lf 127005338427527)) (lf 56630687948871) (lf 131407143297191) (lf 3391829)) (node (lf 12819226767) (lf 6376005711) (lf 130857723101360) (lf 3277179)))) (node (node (node (node (lf 1335431) (lf 125353990062096) (lf 1335431) (lf 1335431)) (lf 12953460905) (lf 53331750395921) (lf 1126035161941164210)) (node (node (lf 936845489248256140) (lf 12080144436) (lf 936845489248256140) (lf 936845489248256140)) (lf 1548349) (lf 104576584825608357357961242) (lf 3326211)) (node (node (lf 53330676293661) (lf 13422649416) (lf 53330676293661) (lf 53330676293661)) (lf 1441187619047702576) (lf 17114587343) (lf 3359031)) (node (lf 11879653543) (lf 12101532530700077023300) (lf 1941739) (lf 3408225))) (node (node (node (lf 107763146522757) (lf 11274616867) (lf 107763146522757) (lf 107763146522757)) (lf 1482805) (lf 6107603027) (lf 8255135803)) (node (node (lf 46732801187861) (lf 109963377180726) (lf 46732801187861) (lf 46732801187861)) (lf 95509714830349899919622172) (lf 68725987057749) (lf 3358995)) (node (node (lf 55528894308389) (lf 126458199326806) (lf 55528894308389) (lf 55528894308389)) (lf 1859779) (lf 1859683) (lf 3506497)) (node (lf 7315267629) (lf 1925325) (lf 15906480301) (lf 3408231))) (node (node (node (lf 40134926016521) (lf 15033172003) (lf 40134926016521) (lf 40134926016521)) (lf 1396149973036711958) (lf 1531274456545771540) (lf 1711436585126035516)) (node (node (lf 14698127515) (lf 123158187999296) (lf 14698127515) (lf 14698127515)) (lf 9298023808194401697948) (lf 139103322218701) (lf 3391773)) (node (node (lf 30239724216359) (lf 16644866148) (lf 30239724216359) (lf 30239724216359)) (lf 125907840311429) (lf 129757741858980) (lf 3490121)) (node (lf 3288719399) (lf 14027432133) (lf 17114718383) (lf 3285391))) (node (node (node (lf 1171471) (lf 105564391079976) (lf 1171471) (lf 1171471)) (lf 2040001) (lf 1843415) (lf 140204578824415)) (node (node (lf 121508719730843) (lf 15301640259) (lf 121508719730843) (lf 121508719730843)) (lf 12953575599) (lf 69825498701903) (lf 3506473)) (node (node (lf 8486285992611741450374) (lf 139654889193596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127007486189767) (lf 1108012517094375590) (lf 3539285)) (node (lf 35737416622121) (lf 7449862223) (lf 1007699) (lf 3391869)))) (node (node (node (node (lf 873787397950718084) (lf 98966515908636) (lf 873787397950718084) (lf 873787397950718084)) (lf 1466419) (lf 14027448521) (lf 17114783975)) (node (node (lf 1543675923) (lf 117659824472116) (lf 1543675923) (lf 1543675923)) (lf 33539064504349) (lf 14967070931) (lf 3482023)) (node (node (lf 303139) (lf 139651399532616) (lf 303139) (lf 303139)) (lf 1441187618913386528) (lf 53332690051105) (lf 3506487)) (node (lf 483373) (lf 12101532530700077006856) (lf 1941613) (lf 3539297))) (node (node (node (lf 4764803079) (lf 12214255651) (lf 4764803079) (lf 4764803079)) (lf 11363464594523139899412) (lf 6107586579) (lf 16980598971)) (node (node (lf 10182981059645553156114) (lf 125356540198966) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 139100906021045) (lf 68725987057693) (lf 3227925)) (node (node (lf 88255274378863047984037892) (lf 138552827412566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55531042054213) (lf 1876069) (lf 3227973)) (node (lf 11879686309) (lf 1794243) (lf 139104127393965) (lf 3539303))) (node (node (node (lf 9887797121271134814221) (lf 15435874339) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1107989974220161190) (lf 14832804037) (lf 139105000063196)) (node (node (lf 14698111123) (lf 15772155968) (lf 14698111123) (lf 14698111123)) (lf 35738356244535) (lf 121510330736797) (lf 3178789)) (node (node (lf 56627600613383) (lf 15772467302) (lf 56627600613383) (lf 56627600613383)) (lf 8412634141899923931268) (lf 1892455) (lf 3244363)) (node (lf 7449468967) (lf 15906480325) (lf 131407143362735) (lf 3359091))) (node (node (node (lf 113811198713999) (lf 116559507521576) (lf 113811198713999) (lf 113811198713999)) (lf 4228358203) (lf 1843413) (lf 1148555360443547838)) (node (node (lf 120958896808090) (lf 876611) (lf 120958896808090) (lf 120958896808090)) (lf 140200551866551) (lf 12913288357382577635406) (lf 3244331)) (node (lf 22542605918217) (lf 8486466157489772093634) (lf 57731273498665) (lf 3473751)) (node (lf 26941055115281) (lf 14966972615) (lf 679987) (lf 3539325))))) (node (node (node (node (node (lf 155655) (lf 3506559) (lf 155655) (lf 155655)) (lf 11879702697) (lf 16040714383) (lf 2023603)) (node (node (lf 1187857) (lf 11275165736) (lf 1187857) (lf 1187857)) (lf 12819341499) (lf 2040033) (lf 3187075)) (node (node (lf 12751945870) (lf 17046683715) (lf 12751945870) (lf 12751945870)) (lf 17114325167) (lf 17114603743) (lf 3244337)) (node (lf 57727112224777) (lf 44535120453701) (lf 1621353597059530792) (lf 3277149))) (node (node (node (lf 2483200005) (lf 117658213859356) (lf 2483200005) (lf 2483200005)) (lf 3691405331) (lf 114912724066449) (lf 16577650871)) (node (node (lf 14161240211) (lf 15772057652) (lf 14161240211) (lf 14161240211)) (lf 68723839311925) (lf 53332555817045) (lf 3178761)) (node (node (lf 1368227) (lf 14227955796) (lf 1368227) (lf 1368227)) (lf 565315) (lf 1585320401457348640) (lf 3277117)) (node (lf 1925293) (lf 647245) (lf 13429720636300764741676) (lf 3375461))) (node (node (node (lf 13355835527) (lf 1597603) (lf 13355835527) (lf 13355835527)) (lf 1387141674136010772) (lf 14698569875) (lf 2072701)) (node (node (lf 1252047979033059334) (lf 138550679928886) (lf 1252047979033059334) (lf 1252047979033059334)) (lf 139101174472861) (lf 105181121531399715726917660) (lf 3293463)) (node (node (lf 125905424130181) (lf 15772418144) (lf 125905424130181) (lf 125905424130181)) (lf 97926090784102505085681668) (lf 59930162274341) (lf 3227975)) (node (lf 11611185293) (lf 7315529805) (lf 69826438094895) (lf 3178861))) (node (node (node (lf 112710479126669) (lf 2031779) (lf 112710479126669) (lf 112710479126669)) (lf 1499305) (lf 1540282755446358086) (lf 2089087)) (node (node (lf 33537319477269) (lf 13423370312) (lf 33537319477269) (lf 33537319477269)) (lf 69823216705591) (lf 9298167940976811344028) (lf 3227943)) (node (node (lf 88859811120685952352403462) (lf 2031851) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 56630687899719) (lf 13208364209916567371814) (lf 3178833)) (node (lf 12819226791) (lf 8707854109071898083468) (lf 15973843152) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 105562780467216) (lf 1335429) (lf 1335429)) (lf 11879686313) (lf 53331750412305) (lf 1859795)) (node (node (lf 82209907429036952849055752) (lf 139649252048936) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12550824091) (lf 6376104027) (lf 3260675)) (node (node (lf 14899724430) (lf 123158724870216) (lf 14899724430) (lf 14899724430)) (lf 35738356260897) (lf 140202699579599) (lf 3473717)) (node (lf 10920940888539839889416) (lf 44535120453641) (lf 909419) (lf 3318163))) (node (node (node (lf 11074117765) (lf 16644276252) (lf 11074117765) (lf 11074117765)) (lf 12282388627) (lf 15101206673) (lf 8389615675)) (node (node (lf 46732801122323) (lf 105565330604086) (lf 46732801122323) (lf 46732801122323)) (lf 33538661785629) (lf 51133398294557) (lf 3408145)) (node (node (lf 29140078370853) (lf 139652204838996) (lf 29140078370853) (lf 29140078370853)) (lf 1614019) (lf 15101321425) (lf 3408193)) (node (lf 1417261) (lf 1695949) (lf 15906676909) (lf 3506533))) (node (node (node (lf 40134925950983) (lf 14228414548) (lf 40134925950983) (lf 40134925950983)) (lf 34638307680279) (lf 51132995510293) (lf 1711436586065690684)) (node (node (lf 1270064576834273307) (lf 109964048269376) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 139100905906333) (lf 121510733455517) (lf 3277083)) (node (node (lf 8412490009117514285188) (lf 126459138850916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125907571875973) (lf 13134568226422339960868) (lf 3408201)) (node (lf 15906218125) (lf 7315628109) (lf 16040911055) (lf 3342701))) (node (node (node (lf 112711552966797) (lf 17046986878) (lf 112711552966797) (lf 112711552966797)) (lf 1482921) (lf 1108007568553951430) (lf 1720444884831944766)) (node (node (lf 85837127663781805736230924) (lf 14362894422) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12953575611) (lf 69825498701915) (lf 3408169)) (node (node (lf 127005875298439) (lf 17047576702) (lf 127005875298439) (lf 127005875298439)) (lf 56630687883271) (lf 1108016365720846534) (lf 3424597)) (node (lf 16040583343) (lf 7449747535) (lf 15973613744) (lf 3309947)))) (node (node (node (node (lf 1597575) (lf 126453501706256) (lf 1597575) (lf 1597575)) (lf 11879653521) (lf 53331750363153) (lf 17114800375)) (node (node (lf 114361021636750) (lf 13087703092) (lf 114361021636750) (lf 114361021636750)) (lf 35738222026805) (lf 14967087323) (lf 3350935)) (node (node (lf 53330676293649) (lf 15772221512) (lf 53330676293649) (lf 53330676293649)) (lf 1441187619047702560) (lf 9371954918371161194702) (lf 3408183)) (node (lf 11879653541) (lf 12101424440460528091144) (lf 1958123) (lf 3440993))) (node (node (node (lf 1105927) (lf 11275624488) (lf 1105927) (lf 1105927)) (lf 33538661834773) (lf 5704933395) (lf 114248139091603012690067514)) (node (node (lf 46732801122309) (lf 116560447045686) (lf 46732801122309) (lf 46732801122309)) (lf 106115557187741) (lf 53332555767837) (lf 3391763)) (node (node (lf 55528088969221) (lf 14362173526) (lf 55528088969221) (lf 55528088969221)) (lf 1613893) (lf 6913040483) (lf 3522881)) (node (lf 4094009381) (lf 1695939) (lf 139104127590605) (lf 3424615))) (node (node (node (lf 9740205138888510980100) (lf 15033720928) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1396146124410372118) (lf 1531270608053633044) (lf 139105067180253)) (node (node (lf 102814874558611) (lf 125357211287616) (lf 102814874558611) (lf 102814874558611)) (lf 9298023808194401632412) (lf 123709890863261) (lf 3440925)) (node (node (lf 56628003282983) (lf 138553766936676) (lf 56628003282983) (lf 56628003282983)) (lf 125908377182341) (lf 125909249589412) (lf 3539273)) (node (lf 4228259887) (lf 14832771277) (lf 16040714415) (lf 3309935))) (node (node (node (lf 9731956871) (lf 11274838056) (lf 9731956871) (lf 9731956871)) (lf 2039977) (lf 1761481) (lf 140204578824383)) (node (node (lf 121508719730829) (lf 15302418532) (lf 121508719730829) (lf 121508719730829)) (lf 140200686117039) (lf 69825364451415) (lf 3522857)) (node (lf 8486322024707295297670) (lf 127008023109831) (lf 1108016365720617126) (lf 3359063)) (node (lf 26941189333009) (lf 14027448519) (lf 1007667) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 100066027552796) (lf 1089541) (lf 1089541)) (lf 3691421747) (lf 114912858284177) (lf 17114783959)) (node (node (lf 1812111379) (lf 123157382692916) (lf 1812111379) (lf 1812111379)) (lf 68723570860085) (lf 14967070875) (lf 3514795)) (node (node (lf 319523) (lf 117661971955796) (lf 319523) (lf 319523)) (lf 12953575613) (lf 53332689952801) (lf 3522871)) (node (lf 483375) (lf 114912455614661) (lf 68726792429645) (lf 3195235))) (node (node (node (lf 2617434119) (lf 12215148598) (lf 2617434119) (lf 2617434119)) (lf 1387141674136125476) (lf 14698586323) (lf 17114816731)) (node (node (lf 47832446984211) (lf 126456051843126) (lf 47832446984211) (lf 47832446984211)) (lf 139100906021021) (lf 68725718556749) (lf 3293461)) (node (node (lf 88255274414894044026257412) (lf 139652339056726) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 46734143692805) (lf 59930162520101) (lf 3293509)) (node (lf 12685025453) (lf 1053962173398220994) (lf 9298226494919463764140) (lf 3178857))) (node (node (node (lf 86321394720901) (lf 15436374118) (lf 86321394720901) (lf 86321394720901)) (lf 1499317) (lf 120960574963908) (lf 139105000063164)) (node (node (lf 14698373275) (lf 16644571200) (lf 14698373275) (lf 14698373275)) (lf 69823350956091) (lf 139103053717661) (lf 3227941)) (node (node (lf 30239724199943) (lf 16644882534) (lf 30239724199943) (lf 30239724199943)) (lf 8412670172895966150788) (lf 61029942616135) (lf 3260747)) (node (lf 7449600047) (lf 13758931085) (lf 140203773255855) (lf 3391859))) (node (node (node (lf 11745222791) (lf 117659019165736) (lf 11745222791) (lf 11745222791)) (lf 4094124059) (lf 16711852233) (lf 1148555359906676926)) (node (node (lf 120958896808076) (lf 2031683) (lf 120958896808076) (lf 120958896808076)) (lf 17114325179) (lf 140202833862875) (lf 3260715)) (node (lf 26940786663433) (lf 7896134315035445444742) (lf 57731273269289) (lf 3490135)) (node (lf 35737416605713) (lf 16040714439) (lf 1666398938913718322) (lf 3359103))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539327) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12953460911) (lf 8781650092566125265038) (lf 2056419)) (node (node (lf 26940249612297) (lf 15771959336) (lf 26940249612297) (lf 26940249612297)) (lf 12685107355) (lf 2040009) (lf 3195139)) (node (node (lf 14899429518) (lf 17047249022) (lf 14899429518) (lf 14899429518)) (lf 9371810785588751548590) (lf 140202699612375) (lf 3375413)) (node (lf 57727649128457) (lf 57729259987013) (lf 1621353596925313064) (lf 3342685))) (node (node (node (lf 4630683653) (lf 123155772080156) (lf 4630683653) (lf 4630683653)) (lf 12550840499) (lf 15101206733) (lf 2056315)) (node (node (lf 115460667555987) (lf 16644472884) (lf 115460667555987) (lf 115460667555987)) (lf 35738221912093) (lf 68725987057755) (lf 3211529)) (node (node (lf 1466531) (lf 15772319828) (lf 1466531) (lf 1466531)) (lf 581699) (lf 1585320401457250336) (lf 3277119)) (node (lf 1532079) (lf 745549) (lf 13429788191944845393964) (lf 3391845))) (node (node (node (lf 13356032135) (lf 13422362659) (lf 13356032135) (lf 13356032135)) (lf 12685058213) (lf 8043744303020015894674) (lf 68727732019293)) (node (node (lf 1269787) (lf 139650191573046) (lf 1269787) (lf 1269787)) (lf 103915996946589) (lf 139103322218715) (lf 3326231)) (node (node (lf 125906229502117) (lf 16644833376) (lf 125906229502117) (lf 125906229502117)) (lf 97926681079912863791333380) (lf 13134568226422340206660) (lf 3293511)) (node (lf 15906218149) (lf 5436448781) (lf 13503516619794991923246) (lf 3195245))) (node (node (node (lf 112711552868493) (lf 16912449571) (lf 112711552868493) (lf 112711552868493)) (lf 2039991) (lf 1540282755446358038) (lf 69826438225983)) (node (node (lf 33537050976269) (lf 14227767363) (lf 33537050976269) (lf 33537050976269)) (lf 69823216672815) (lf 9298167940976408625308) (lf 3309863)) (node (node (lf 127005338443943) (lf 16912449643) (lf 127005338443943) (lf 127005338443943)) (lf 47833655336967) (lf 13208337187768711561254) (lf 3342673)) (node (lf 11745419407) (lf 1695823) (lf 15973843120) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 116557896908816) (lf 1597573) (lf 1597573)) (lf 12953460909) (lf 53331750395977) (lf 1859763)) (node (node (lf 96766755192972) (lf 100067638165556) (lf 96766755192972) (lf 96766755192972)) (lf 16845856923) (lf 8255152219) (lf 3293443)) (node (node (lf 35736342732817) (lf 125357748158536) (lf 35736342732817) (lf 35736342732817)) (lf 35738356162593) (lf 14967038159) (lf 3506485)) (node (lf 10920940892388331929608) (lf 57729259986953) (lf 876643) (lf 3342687))) (node (node (node (lf 13221601413) (lf 138548935098396) (lf 13221601413) (lf 13221601413)) (lf 12550824083) (lf 1728595) (lf 8523833435)) (node (node (lf 29139004465157) (lf 12214362166) (lf 29139004465157) (lf 29139004465157)) (lf 68723570810925) (lf 68725718605853) (lf 3457297)) (node (node (lf 55528357437477) (lf 123159664394326) (lf 55528357437477) (lf 55528357437477)) (lf 1630403) (lf 15101305041) (lf 3440961)) (node (lf 3288703013) (lf 1679555) (lf 16980484301) (lf 3539301))) (node (node (node (lf 22541129293829) (lf 14362001443) (lf 22541129293829) (lf 22541129293829)) (lf 34638307581975) (lf 1531274456545771588) (lf 1711436586065559612)) (node (node (lf 10537361555) (lf 116561118134336) (lf 10537361555) (lf 10537361555)) (lf 7084401006900703232156) (lf 139103053766813) (lf 3293467)) (node (node (lf 8412526037914533249156) (lf 15301697636) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 125908377247941) (lf 130307497435301) (lf 3424585)) (node (lf 8707709976289488437388) (lf 7315496973) (lf 16040911023) (lf 3211631))) (node (node (node (lf 918828891648401540) (lf 98967321215016) (lf 918828891648401540) (lf 918828891648401540)) (lf 2039989) (lf 1761493) (lf 1720444884026638398)) (node (node (lf 103914386186381) (lf 15033172035) (lf 103914386186381) (lf 103914386186381)) (lf 140200686117051) (lf 53332690001999) (lf 3424553)) (node (node (lf 6715398561535624495238) (lf 16913465468) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 98531217785703672605851654) (lf 1108016365720846502) (lf 3473749)) (node (lf 8781505959783715618958) (lf 6375989319) (lf 15839396016) (lf 3342715)))) (node (node (node (node (lf 1335443) (lf 16644177936) (lf 1335443) (lf 1335443)) (lf 12953460881) (lf 12396576851988690042896) (lf 16712130791)) (node (node (lf 114361021636748) (lf 109963242962996) (lf 114361021636748) (lf 114361021636748)) (lf 35738222026781) (lf 14832853203) (lf 3416479)) (node (node (lf 1297071879269613584) (lf 16644636744) (lf 1297071879269613584) (lf 1297071879269613584)) (lf 11806208975238779502624) (lf 1843297) (lf 3424567)) (node (lf 96768366002340) (lf 12101532526851584983048) (lf 1925347) (lf 3490145))) (node (node (node (lf 1543577607) (lf 12080021539) (lf 1543577607) (lf 1543577607)) (lf 29140480991253) (lf 6107619411) (lf 17114833147)) (node (node (lf 10182836931262867980292) (lf 117659958689846) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 139101174472891) (lf 68725987057741) (lf 3522835)) (node (node (lf 55528894341157) (lf 15772336214) (lf 55528894341157) (lf 55528894341157)) (lf 46734412161093) (lf 106993846205060452603936802) (lf 3547567)) (node (lf 7315234853) (lf 1794255) (lf 139104127590573) (lf 3457383))) (node (node (node (lf 1155085) (lf 15301640227) (lf 1155085) (lf 1155085)) (lf 1396149973036613654) (lf 12544200348022960848916) (lf 139105067049149)) (node (node (lf 120407060603027) (lf 126456722931776) (lf 120407060603027) (lf 120407060603027)) (lf 9298023808193998979228) (lf 139103322218653) (lf 3244321)) (node (node (lf 30239321546759) (lf 139653278580836) (lf 30239321546759) (lf 30239321546759)) (lf 8412670172896167502018) (lf 1062975421309026468) (lf 3162443)) (node (lf 7449485359) (lf 15906513101) (lf 140203773452495) (lf 3342703))) (node (node (node (lf 11745239183) (lf 13087604776) (lf 11745239183) (lf 11745239183)) (lf 1116998272919437480) (lf 2040023) (lf 1148555360443678942)) (node (node (lf 103364630364300) (lf 15435874371) (lf 103364630364300) (lf 103364630364300)) (lf 17114341567) (lf 69825364418639) (lf 3162411)) (node (lf 1384489) (lf 127007486173319) (lf 9076870067985174806694) (lf 3408215)) (node (lf 35737416622097) (lf 14966989007) (lf 811091) (lf 3441021)))) (node (node (node (node (lf 1409359877) (lf 105563585773596) (lf 1409359877) (lf 1409359877)) (lf 3959857203) (lf 15101206735) (lf 17114783927)) (node (node (lf 5570207763) (lf 125356405981236) (lf 5570207763) (lf 5570207763)) (lf 68723570860061) (lf 14698569883) (lf 3522821)) (node (node (lf 417827) (lf 123159530176596) (lf 417827) (lf 417827)) (lf 12953575601) (lf 53332555735073) (lf 3359035)) (node (lf 876591) (lf 14027399367) (lf 68726792429613) (lf 3228003))) (node (node (node (lf 4764917767) (lf 12885426211) (lf 4764917767) (lf 4764917767)) (lf 1387141674136125460) (lf 14295916691) (lf 17114816699)) (node (node (lf 47832446984199) (lf 12214689846) (lf 47832446984199) (lf 47832446984199)) (lf 139101174472885) (lf 51132995575837) (lf 3211543)) (node (node (lf 95119098552453) (lf 125359358771296) (lf 95119098552453) (lf 95119098552453)) (lf 55530236715013) (lf 55531981545509) (lf 3342661)) (node (lf 11879686285) (lf 1679437) (lf 1957999) (lf 3211625))) (node (node (node (lf 95117487743109) (lf 1335403) (lf 95117487743109) (lf 95117487743109)) (lf 16711606453) (lf 1761367) (lf 139104999932092)) (node (node (lf 981886983818403986) (lf 138551351017536) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738356211759) (lf 139103053652125) (lf 3309861)) (node (node (lf 56628540203047) (lf 138553901154406) (lf 56628540203047) (lf 56628540203047)) (lf 1630279) (lf 57731273252903) (lf 3293515)) (node (lf 11879702695) (lf 15906611405) (lf 9372022478413690945710) (lf 3506547))) (node (node (node (lf 13892706439) (lf 123156577386536) (lf 13892706439) (lf 13892706439)) (lf 8254890043) (lf 1745097) (lf 1148553160883421374)) (node (node (lf 12819062927) (lf 2031811) (lf 12819062927) (lf 12819062927)) (lf 12819292335) (lf 15101321435) (lf 3309867)) (node (lf 57727649128487) (lf 8486430125394151096454) (lf 57731139051561) (lf 3539287)) (node (lf 35737416572945) (lf 13893165199) (lf 2056439) (lf 3383707))))) (node (node (node (node (node (lf 1106053) (lf 92368640737296) (lf 1106053) (lf 1106053)) (lf 11879702673) (lf 1712209) (lf 2056403)) (node (node (lf 82208726765350394861289480) (lf 16644374568) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12819325107) (lf 1117015867253227720) (lf 3227907)) (node (node (lf 14899724442) (lf 116561655005256) (lf 14899724442) (lf 14899724442)) (lf 1581121) (lf 14967070935) (lf 3391797)) (node (lf 10920688686960707141640) (lf 40136939708425) (lf 1925227) (lf 3211615))) (node (node (node (lf 4630814725) (lf 125354795368476) (lf 4630814725) (lf 4630814725)) (lf 12148170899) (lf 14027432081) (lf 8523849851)) (node (node (lf 29139004465171) (lf 138550545711156) (lf 29139004465171) (lf 29139004465171)) (lf 68723839311917) (lf 53332555816989) (lf 3326217)) (node (node (lf 1859747) (lf 16644735060) (lf 1859747) (lf 1859747)) (lf 680003) (lf 1585320401323032608) (lf 3350935)) (node (lf 1925295) (lf 745551) (lf 16980484325) (lf 3424613))) (node (node (node (lf 108862792384647) (lf 13423108168) (lf 108862792384647) (lf 108862792384647)) (lf 103366241173668) (lf 1744981) (lf 68727732019261)) (node (node (lf 1270046982634954770) (lf 12885450816) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 139100905971885) (lf 123709890977949) (lf 3162395)) (node (node (lf 125906229436549) (lf 138553498501216) (lf 125906229436549) (lf 125906229436549)) (lf 97926681115943859833552900) (lf 13134568226422340206628) (lf 3342663)) (node (lf 12684992653) (lf 6241755205) (lf 13503584176538449985582) (lf 3244397))) (node (node (node (lf 95118293049477) (lf 16912769148) (lf 95118293049477) (lf 95118293049477)) (lf 1581237) (lf 1540278906820018198) (lf 1720444884832075870)) (node (node (lf 85835946946058649289785356) (lf 14228676692) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 11732696719620923932718) (lf 1826911) (lf 3326247)) (node (node (lf 127005875364007) (lf 16913358972) (lf 127005875364007) (lf 127005875364007)) (lf 56629748359175) (lf 13208364209916567142438) (lf 3375445)) (node (lf 16040452263) (lf 5436465223) (lf 130857723101360) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 117657408552976) (lf 1204359) (lf 1204359)) (lf 11879686289) (lf 44535388905489) (lf 1728691)) (node (node (lf 114358941237388) (lf 105565196386356) (lf 114358941237388) (lf 114358941237388)) (lf 9224227824150620029082) (lf 6241869851) (lf 3318163)) (node (node (lf 53328528777233) (lf 126457259802696) (lf 53328528777233) (lf 53328528777233)) (lf 11806208975238779502624) (lf 17114587351) (lf 3522869)) (node (lf 10920940892388331913224) (lf 57729796874309) (lf 1007723) (lf 3375457))) (node (node (node (lf 13221798021) (lf 139648446742556) (lf 13221798021) (lf 13221798021)) (lf 6863008549520194945170) (lf 5839167571) (lf 8523833403)) (node (node (lf 46731190509573) (lf 13087719478) (lf 46731190509573) (lf 46731190509573)) (lf 68723570810909) (lf 53332555767885) (lf 3522833)) (node (node (lf 29139809902597) (lf 125358687682646) (lf 29139809902597) (lf 29139809902597)) (lf 1728707) (lf 123709958095056) (lf 3473729)) (node (lf 4094042157) (lf 1794253) (lf 16980484269) (lf 3359079))) (node (node (node (lf 40134925950981) (lf 14362632278) (lf 40134925950981) (lf 40134925950981)) (lf 1396149973036711974) (lf 12544200348022960848916) (lf 14020088513050138345532)) (node (node (lf 12550643867) (lf 117660629778496) (lf 12550643867) (lf 12550643867)) (lf 9298023808194401697964) (lf 123709890928797) (lf 3326235)) (node (node (lf 1368103) (lf 15772450916) (lf 1368103) (lf 1368103)) (lf 117111747289221) (lf 129757741859012) (lf 3457353)) (node (lf 1433647) (lf 100344827939109294114897932) (lf 17114718415) (lf 3244399))) (node (node (node (lf 918828892453707908) (lf 100066832859176) (lf 918828892453707908) (lf 918828892453707908)) (lf 1581225) (lf 16711950551) (lf 14093884496544365527102)) (node (node (lf 121506572230797) (lf 15033983072) (lf 121506572230797) (lf 121506572230797)) (lf 140200686117047) (lf 69825498701911) (lf 3457321)) (node (node (lf 8486322024707362447522) (lf 17047683198) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 98531217821735768159698950) (lf 1071983720075411622) (lf 3490133)) (node (lf 1450033) (lf 7449731143) (lf 1007715) (lf 3375485)))) (node (node (node (node (lf 1597587) (lf 92369446043676) (lf 1597587) (lf 1597587)) (lf 7084346957107568115856) (lf 12396644407632502292496) (lf 16712130775)) (node (node (lf 1204243) (lf 116560312827956) (lf 1204243) (lf 1204243)) (lf 68723839311931) (lf 14832853147) (lf 3449251)) (node (node (lf 1297089471455658000) (lf 138551887888456) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 1441187619047604256) (lf 53332690051153) (lf 3473719)) (node (lf 385069) (lf 12101532530700077023240) (lf 2056427) (lf 3514795))) (node (node (node (lf 2617319431) (lf 12080930868) (lf 2617319431) (lf 2617319431)) (lf 33538661720085) (lf 5839151123) (lf 16980599003)) (node (node (lf 10182981046450943836164) (lf 123157516910646) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 103916399665309) (lf 53332555702301) (lf 3178773)) (node (node (lf 55528894275589) (lf 16644751446) (lf 55528894275589) (lf 55528894275589)) (lf 55530505183301) (lf 15504023779) (lf 3178821)) (node (lf 7315365933) (lf 1925327) (lf 130307497500845) (lf 3506535))) (node (node (node (lf 42333143965709) (lf 15302156388) (lf 42333143965709) (lf 42333143965709)) (lf 11437260579116744491030) (lf 1531274456545656852) (lf 139104127525053)) (node (node (lf 12550627475) (lf 12885778496) (lf 12550627475) (lf 12550627475)) (lf 1564735) (lf 139103053717709) (lf 3293473)) (node (node (lf 56628540153895) (lf 15435915366) (lf 56628540153895) (lf 56628540153895)) (lf 7822338331541218279556) (lf 129757741613220) (lf 3195211)) (node (lf 4228243495) (lf 14832738501) (lf 140203773452463) (lf 3482023))) (node (node (node (lf 13892722831) (lf 109962437656616) (lf 13892722831) (lf 13892722831)) (lf 1531963) (lf 16711950549) (lf 1148555360443678910)) (node (node (lf 120956816408716) (lf 15436636262) (lf 120956816408716) (lf 120956816408716)) (lf 12819325111) (lf 12913288357932669026382) (lf 3195179)) (node (lf 26940786663461) (lf 127008023044231) (lf 57731273498697) (lf 3424599)) (node (lf 35737416605737) (lf 16040730831) (lf 811059) (lf 3506557)))) (node (node (node (node (lf 4630585349) (lf 109961632350236) (lf 4630585349) (lf 4630585349)) (lf 3557187603) (lf 14027448465) (lf 16577781975)) (node (node (lf 1812127763) (lf 126455917625396) (lf 1812127763) (lf 1812127763)) (lf 35738221977645) (lf 9224371956933029675162) (lf 3547567)) (node (node (lf 811043) (lf 125358553464916) (lf 811043) (lf 811043)) (lf 12953559217) (lf 1585320401457348688) (lf 3391803)) (node (lf 10994736881380318609442) (lf 14027399365) (lf 68726792233005) (lf 3309923))) (node (node (node (lf 4765048839) (lf 12886237248) (lf 4765048839) (lf 4765048839)) (lf 1387137825643986964) (lf 14698602707) (lf 16846119099)) (node (node (lf 1252030384766599174) (lf 15772074038) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 106115557073053) (lf 68725718556701) (lf 3227927)) (node (node (lf 125905692598437) (lf 126458870415456) (lf 125905692598437) (lf 125905692598437)) (lf 55531042086981) (lf 59930430971973) (lf 3162439)) (node (lf 15906250925) (lf 5436448837) (lf 69826438291535) (lf 3309929))) (node (node (node (lf 112709673787525) (lf 1925283) (lf 112709673787525) (lf 112709673787525)) (lf 1581239) (lf 47834326425623) (lf 1139548160517701820)) (node (node (lf 1286173) (lf 139650862661696) (lf 1286173) (lf 1286173)) (lf 69823350956087) (lf 9298167940976811344076) (lf 3326245)) (node (node (lf 56628540137479) (lf 139653412798566) (lf 56628540137479) (lf 56628540137479)) (lf 47834058006599) (lf 61029808136231) (lf 3342667)) (node (lf 12819243183) (lf 14832738445) (lf 16040960209) (lf 3539315))) (node (node (node (lf 13892968591) (lf 125355600674856) (lf 13892968591) (lf 13892968591)) (lf 8254906427) (lf 2040021) (lf 9408965512754617893054)) (node (node (lf 14966546575) (lf 16912449603) (lf 14966546575) (lf 14966546575)) (lf 140200551833775) (lf 140202833862863) (lf 3326251)) (node (lf 26940786647049) (lf 8486466157489704943750) (lf 1621353597059760200) (lf 3391835)) (node (lf 11215841098488869093392) (lf 16040845519) (lf 2023651) (lf 3408255))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x118a319c58f0c65 0x13b4231497386c6 0x136c415497586d2 0x25e63f1879292ef) (w 0x11924bdc6270cd5 0x70c07a497d885e 0x17c4226497f8382 0xbcc0d449818c92)) (q (w 0x17c433542ed85da 0x260e3f987a485e7 0x1d244c2c7fd0ee5 0x15942fb8252930f) (w 0x1a6434d87b50e32 0x55c23487790ef6 0x1c4234cc3630af6 0x1fcc3f849898ffa))) (q (q (w 0x19244c6c7911317 0xb940a8824e931f 0x1b6437c8139033e 0x1a0434386830d12) (w 0x17cc1284991800a 0x200438c89938cd6 0x1ddc3bd86970d36 0x140427e83ba932b)) (q (w 0x26662fc8464932f 0xc124cdc6350cb1 0x11424cec22d0456 0x1ff43fd499f885e) (w 0x21c24d1c7ef1343 0x6a24d2c8db04e6 0x1582175c2eb05e2 0x121448349a78a66)))) (q (q (q (w 0x11f449349a988fe 0x26a64d489151357 0x26b624284831215 0x25144d7c4811229) (w 0x1fcc36849ad935a 0x26ce31a865c9363 0x1dcc4dac7fd0ecd 0x10bc231844f136f)) (q (w 0x26ee3f9872a9373 0x9c44d246d18da2 0x26fe3f38756937b 0x26944de826f110d) (w 0x26f63fe878e934b 0x270e29289c18ff6 0x17ea4e2c9b708a5 0x221a3ecc6a10fb2))) (q (q (w 0x272613589c784da 0x1c224e5c3030351 0x1f5c3bc49cd8fc6 0x262438249cf8f6a) (w 0x274e2fa854893a3 0x1e444eac7f30ed1 0x10bc290844f13af 0x26f64de8772889f)) (q (w 0x1e5c3ca49d988c6 0x14944edc7310f2b 0x277e4dd870693bb 0x1f8c3b549e1861e) (w 0x3ac22a86d313c7 0x11562f8866681d7 0x272443682731149 0x279631a865a8da7))))) (q (q (q (q (w 0x1ca24f3c2df0cd5 0x1af405f49e98ffa 0x27ae4c487288d7b 0x27b644a84851149) (w 0x8e24f7c711049d 0x185c49d42398436 0x169c33046178c26 0x1a3e34786c293e3)) (q (w 0x1d72361c6090cb5 0x67c1d486fd0f16 0x27d6148865c93e7 0x1bfe0cf86930dfd) (w 0x15224fbc2f308c5 0xb2432e49f98bee 0x1afe3f086be93f7 0x1c1a362c6930d89))) (q (q (w 0x23f400c49fd8fe6 0x9cc46048fd90c6 0x16b433049ff84c6 0x1e5c3864a0189ba) (w 0x281611f8a038ede 0x282610d8a0788a6 0x282e2398485126d 0x282c48a84751211)) (q (w 0x1ea43eb876c941b 0x28462a48453141f 0x1fea17cc2f90351 0x277c18c49e993d2) (w 0x28563cb876e9427 0x1eba50bc5990cc1 0x286e3d18a198ffa 0x159250ec62d0cd5)))) (q (q (q (w 0x18dc24f4a1b9436 0x2886250865c943f 0x67a511c5f908a5 0x35424f46fd8dfa) (w 0xbcc2324a258886 0x28a64f58312944f 0x1fd24e6c9cd0fe9 0x27343264a2b8fc6)) (q (w 0x28be25c864c945b 0x193412789890fdd 0x225a518c62705be 0x9b44464a3384da) (w 0xb7c1274a3584ca 0xb7c514824e946f 0x26ee4dd87f09473 0x1fcc3754a3b8626))) (q (q (w 0x28fe0c48a3d8e0e 0x290637687e30e59 0xfe424dc49b0a25 0x8ea521c10b0206) (w 0x291615784b9145a 0x1f32523c5f90479 0x29262e283a9137e 0x1dec4fb4a4b85c2)) (q (w 0x1c6434b869b1002 0xb7c277824f0e2a 0x29363f1877693ef 0x29462318a4f9002) (w 0x27dc2f985f913ce 0x1f8c3a649f789de 0xe5c529c7930e9b 0x17aa52bc52514ab)))))) (q (q (q (q (q (w 0x18d433a4a598322 0x20043f1871494b7 0x2976335824f0e2b 0x1be452fc7e10d0d) (w 0xb1c0d44a61800a 0x29963f186ec94c7 0x1d62531c2b914c5 0x297e1d4800514be)) (q (w 0x19324c7c98f0a3d 0x1932533c6950fe2 0x29ae2938a69931a 0x1d62536c21b0475) (w 0x17bc2a34a6f8fc2 0x29ce277846294e3 0x29d63b487f30e95 0x29de06884cd093d))) (q (q (w 0x93a53cc5b30a9d 0xb2c0d44a7b8436 0x4c42a44a7d8576 0x2a064e0866a94ff) (w 0x42c08282890609 0x2a164c487489507 0x292348c6930d21 0x17d42a24693844e)) (q (w 0x1a543b487a5089a 0x2a1e3ca851e8f4b 0x1dea544c9850fdd 0x2a3638c8a8b8f2e) (w 0x25ea547c1310311 0x2004291864d0616 0x1a8434b878f0fde 0x10bc23187730eee)))) (q (q (q (w 0x31a3bbc4b10c4e 0xb7c53d40c78136 0x12cc05884509523 0x2a56313864c9527) (w 0x15224c6c98d0a4d 0xc4a54bc1310afa 0x2a6e2918a9993b6 0x11324ecc9d90a45)) (q (w 0xce44654a9d8bf2 0x10bc2314a9f91a6 0x28ee51d864c9543 0x8f4551c9df0625) (w 0xfcc2d883ba954b 0x2a9e19685eb0bca 0x178a554ca690a45 0x148a0dfc5eb037e))) (q (q (w 0x6fc2dd4aab937a 0x6440b64aad8bc6 0x18f40d4419183ba 0x2ac65468252955f) (w 0xdec559c3f30bd5 0x1d463cb8750956b 0x6341cb8ab78de2 0x2aee19c844c9573)) (q (w 0x114255ec9e30fe9 0x1fd43b7864d0be2 0x1c2438686970d36 0x1a2434380048d37) (w 0x1a2635089ee8d0f 0x1a5e34b876b08a1 0x193411e87f50bf2 0x26dc53946a18d36))))) (q (q (q (q (w 0x41a384c42f08a2 0xce444e476b819e 0x1bfc3ea49ef912a 0x2b061e48648957f) (w 0x1bca376c9790dd9 0x1a7c38d46f38d3e 0x1a7e34f870e8e37 0x149a387ca61033d)) (q (w 0x1a6c11e497994a6 0x67a530c5f30d37 0x17dc12746f98df2 0x192455e84509587) (w 0x1d663ac83a8958b 0x2b1e16282b70351 0x1134564c5f10c99 0x2b2e34a87690fe2))) (q (q (w 0x18ec28480d1093d 0x2b3e2d38550959b 0x8fa568c9830e95 0x2b4e38387691446) (w 0x1baa56ac7510721 0x1fcc5694ad79306 0x1d3e3eb874e95a7 0x115a56cca7508a5)) (q (w 0x114a56dc6950ed2 0x17cc3354add8666 0x2b86257844c95bf 0x1a0634186810009) (w 0x148a341c7d70ddd 0x2ac423346ef8966 0x1dde277877695c7 0x19fa557c597155d)))) (q (q (q (w 0xeea572c63b0a12 0x2aac5394ae781a2 0x18d433b4aab89de 0x646091819095d3) (w 0x2afa575c42f14e5 0x19ac0ed85c505b6 0x86c1294abf8cce 0x2bbe1a9855295db)) (q (w 0x2bc631382df1475 0x2bce098857d0315 0x3e2514ca2914f5 0x17cc3264af5819a) (w 0x1c1c3f8823d15ef 0x1f9436346958d2a 0x11a44de85248d8f 0x1fc610780908e0f))) (q (q (w 0x2be643d84ef1115 0x19fa57dc0cd0149 0x276c2934afd85f6 0x1c22580c31715ff) (w 0x152a581c0b10966 0x1ba2582c7970f56 0x1c463888b078ffa 0x1a6a584c0d101f1)) (q (w 0x8ea34dc2af0162 0xa2c3084aa39546 0x103428f428b851a 0xea44df8786851b) (w 0x16c04749bf89f2 0xb3e14282ce9617 0x20231ec63d15f9 0x7f418c408183ca))))))) (q (q (q (q (q (q (w 0x95c546846683cb 0xb440d082d484af 0x48c139816c85a3 0x121455a42d5808a) (w 0x774022832d08ea 0xb562b4826505aa 0x15a618b89eb04a9 0x42c08383fd15cd)) (q (w 0x15424cbc32d132e 0x2adc1ca4ab587b2 0x194455e844c956f 0x1bcc0c44ae78672) (w 0x1a6e25f869a95fb 0x151a586c7fd0f45 0x2c4611f8b0f8bee 0x12fc4cf8abd0c99))) (q (q (w 0x1792589c2af0162 0x19ba1eac5eb07aa 0x158258ac5610bde 0x267a58bc4670bea) (w 0x1d40494b19897e 0x2c7625f84509637 0x15c258fc7e31001 0x3ea590c6150a6e)) (q (w 0x29d41cc4b2380c2 0x1e9e51587a694eb 0x1142515cb070ee5 0x6a2592c97d136e) (w 0x114a159c2b3057e 0x273c2334b27953e 0x1ec2595c5671653 0x70c07d4b2d8fe6)))) (q (q (q (w 0x16fc2e089f2965f 0x2cce2fa85649663 0x119a59ac9870729 0x10bc1b1899f136e) (w 0x1e5c3db8564966f 0x119c12b877b0bee 0x283e50785448ef7 0x1eca59cc5990cb5)) (q (w 0x26d43fd4b1f963e 0x1ed63eb87b48ff7 0x15943b4cb2d0ed1 0x114a4dac4510a66) (w 0x2cb61c0842f13de 0x15d23d7cb070f5d 0x2c143b74b0786ba 0x152c3d3864e8edf))) (q (q (w 0x1ea63eb87a8960b 0x119a0f6c07503d9 0x33c1474b3b9666 0x2cfe06780f8967b) (w 0x1dca5a0c5a70cb5 0xce42338549161a 0x19da3b9c53306c6 0x172433a4b0d8c0a)) (q (w 0x1a4634880049687 0x1dea5a2c0510731 0x1d40854b4786c6 0x2d2e03980929693) (w 0x193217cc2ff05f1 0x16f433b4b4d897e 0x2d462998562969f 0x1cca56ccad90729))))) (q (q (q (q (w 0xc5618a87338e6a 0x3ea5a9c42b0129 0x14cc2b24b558056 0x7f440a4b5786c6) (w 0x2d6e557867696b3 0x153a3d9c7e30f65 0x6a23f1c5a90692 0x2c725aec2c1056a)) (q (w 0x14dc2b54b5f8162 0x2c962178b2496c3 0x19a23b7c76f0899 0x17445574b638c4e) (w 0x19e25b2c67d0cf2 0x17cc312825105ae 0xea4537873896cf 0x272c5b24a6f868a))) (q (q (w 0x272e30c85c90c7a 0x19e25b4c6050aa9 0x2dae55781a905f6 0x19ee33d85fd0cf9) (w 0x19f601581c30295 0x19f2040c0410101 0x48c0b7467d8242 0x496092822e82df)) (q (w 0x1772117c5970c81 0xcb41bf45dd8b26 0xde6196837886ff 0xdea1bec32d06f9) (w 0xcac1aa432d865a 0xdee197844486ab 0xd5a1adc32b06b5 0xcac1ac43578656)))) (q (q (q (w 0x5b6091816c86b3 0x5c20b9c12302e5 0x16442dd41718246 0x52e090814a888b) (w 0x5320a4c1210291 0x16242d2414d8242 0x168e2c485a28b4b 0x58a2d0c5890b41)) (q (w 0x46c0b041638236 0xd1e191834682c3 0xdba1a2c3230689 0xc941b6436f864a) (w 0x16ee2c585c686db 0x17121a1c3230685 0x163429a45c58b16 0x4e608c81388a6b))) (q (q (w 0x2d5a09dc1190275 0x68c55345c78aee 0x2a9e2c58b308c83 0x124c8c1191321) (w 0x1a14002468d8d1a 0x1634580048d0b 0x282014c69d0051 0x1acc050468b8d62)) (q (w 0x28635a80a08d3b 0x67a358c6f5033d 0x1bec0cf46b38dee 0x1ad638e8280833f) (w 0xea2140c71f0501 0x1d5c1d446f58eaa 0x1bee3ad83a88def 0xea238ec75d0751)))))) (q (q (q (q (q (w 0x1d841e743a98ebe 0x1c7e3bf8490879f 0x14d2248c7810921 0x1e8429a47558f3a) (w 0x1d6e3cd85348eaf 0x17ea29ac79f0a69 0x1f7c2fd475d8fb6 0x17ee3ee85fa8ebf)) (q (w 0x18ca3b0c7e90c65 0x1fac319477f8fda 0x1a2e3fe868a8c67 0x1a7235ac7fd0d69) (w 0x1fcc140469d8fe6 0xf3e3f983ce8503 0x1d7238fc7f30e3d 0x1f5c356475d8fe6))) (q (q (w 0x12463cb84908d5b 0xa2357c7350d5d 0x1cd405040298e6a 0x1cd63f2873e8143) (w 0x1bd2358c7e50d61 0x1f9c3e246f58fca 0x1a163f386848e7f 0x1bda359c7e70d65)) (q (w 0x1f9c3ad46f78fce 0x1ae63f086b88eb7 0x1b8a36dc7e10db5 0x1f8439c46e38fc2) (w 0x1d0e3f087428e73 0x123aac7e10ea9 0x1f440cf40058fa2 0x1bee3e886fa833f)))) (q (q (q (w 0x1aea354c78b0d51 0x1e2c36646bb8f16 0x1b5e3c586d68d9b 0x1d1239dc78b0e75) (w 0x1e2c3c447458f16 0x1a363c5868c8f03 0x1b7a38ec78b0e39 0x1c9c36746df8e4e)) (q (w 0x1b9e39386e68d9f 0x62353c7270d4d 0xcbc00c43b38766 0xcae1958018865f) (w 0x62198c3310031 0xee400c43ad875a 0x1c9e43a80188773 0x623c4c8f30031))) (q (q (w 0x239c00c478b91c6 0x1e6e46480188f2f 0x623cec9010031 0x23ac00c479f920a) (w 0x1f1645780188f43 0x623e8c8f70031 0x224c00c47d791de 0x5e00b83ba8033)) (q (w 0xeea3edc8430775 0x4c1dd400d801a 0xeee42f87da8027 0x1d5a198c1270661) (w 0x47c29a4757823e 0x1d6e08f875a8a6b 0x1c9a3aac11f0ea9 0x215c3c447279066))))) (q (q (q (q (w 0x1e2e423878a8f13 0x1e6a3cbc84b0f2d 0x219c3ce479b907e 0x1e7e435879e8f3b) (w 0x1f123d0c84f0f41 0x216c3e847c59076 0x1f5e42987d68fa3 0x1dca00cc8370031)) (q (w 0x4c458847738aee 0x1f76098854a8fb7 0x1f7e09889f90475 0x1f8610f821d0e1d) (w 0x1f96121823d025e 0x1f7e4fe89830fbd 0x34009801711f9 0x18842b847e792c6))) (q (q (w 0x1fae38d82508fd3 0x10942f147ed900a 0x72432e47f38b52 0x6c41e489f28ffb) (w 0x210e2a385490b12 0x212e44a8363113d 0x11a421b83650d0d 0x103c1e7485f88ca)) (q (w 0x166c260833700ae 0x255419c891880af 0x21ae4ca897c8983 0x116a43aca130475) (w 0x101c04a48938666 0x232639b8342915f 0x238e219843114bd 0x8f2473c9790731)))) (q (q (q (w 0x23ae4fe89d51446 0x1c3a350ca610d41 0x19e20a9c15302b2 0x13ac50e48ef8c6a) (w 0x27e04f80c891e7 0x2cf247bc15716a1 0x4640c44901844a 0x10fc53b49058236)) (q (w 0x2924bcc6370a0e 0x27e606682270882 0x148a509c4a30751 0x13ac4798a1d9382) (w 0x88c1284a238946 0x2986251844c94bf 0x23ba53bc4eb0a45 0x128450b4b118c36))) (q (q (w 0x14f629e875c9663 0x19725abc5050fcd 0x129c53b4b6d8c72 0x2dbe0ab856494ef) (w 0x19741ee84c90fcd 0x1f9a5b8c63513ca 0x1e6a5b9c50d0a0e 0x2dd60068013002e)) (q (w 0x94a5bbc5f3049d 0x4c3cf4b7982aa 0x2523cfc96b001a 0xbd41904b7b80b6) (w 0x1c6c4d0899296fb 0x25924c9c7990f1e 0x2dfe2c4858f0c96 0x9e4173819f0e49)))))))) (q (q (q (q (q (q (q (w 0xf6c016835885cf 0x19225c0c0fb08b6 0x18ac3264b838b1e 0x23f25c3c29d170b) (w 0x19a25a5cb7b1696 0x11325c4c1d303aa 0x19b25c5c3270646 0x2c425c6c1d303aa)) (q (w 0x1f0c2d24b8f8602 0x6c41e18b918dea 0x16245c84b938b12 0x2e225cac1b11723) (w 0x2e5e0e981d116ee 0x1d8a5ccc6b10e01 0x2e6e20a87638dea 0x16925cec2e3049d))) (q (q (w 0x8845ce4b9f8362 0x7b617e81ec973b 0x15925d0c30111dd 0x74c1274ba38bee) (w 0x2e0e2c48b82974b 0x2e125d3c1af0ca1 0x17242f34ba9852e 0x2eb601e85649757)) (q (w 0x2d460ea81d116a1 0x114422b833f11c5 0xec5d64baf9716 0x2ec60128548975b) (w 0x93a5d9c6870e05 0x17242f54bb585ae 0x2ee62998544976f 0x10525ddc4090eb1)))) (q (q (q (w 0x152a5dec3a7074a 0x9625dfc3c70796 0x182432e4bc18c46 0xf2c5ca4bc3848e) (w 0x2e7c37f87ca972b 0x162c3334bc58b12 0x18bc3354bc78b1e 0xf2c2a24bc985b6)) (q (w 0x2f362e4867a9797 0x19625e7c5310a8d 0xfac3334bd18b32 0xe5a5e9c4f10a4a) (w 0xbc1954bd58812 0x2f66011818a97af 0x3400b80130f11 0x2e9e0d88ba697b7))) (q (q (w 0x19aa5eec5c90cfd 0x4845eb4bdf85ae 0x236646c8b7497af 0x1e925bac1290a95) (w 0x17125f0c3bf0786 0x13c43354be38f9e 0x2f9e301824697cb 0x27925f4c62f0cd1)) (q (w 0x2fb61638beb8b5e 0x2fbe03b841f0121 0x107c2e583730809 0x26025f8c50d00ee) (w 0xc825f9c3bf0786 0x2fd617a8b65041a 0x2fde38e87c90b45 0x1bf25fcc7d50b89))))) (q (q (q (q (w 0x15b25fdc1f103ee 0x1e825fec5cd02ce 0x24d400b800d0026 0x2ffe52983988f43) (w 0x300639489a10cd5 0x632174c72505d1 0x19fa392c3171482 0x1ccc1894a418c0a)) (q (w 0x295652a85269807 0x27ca600cc010625 0x10c42264bc99792 0x301e4d0866c980b) (w 0x302618b89e90cd9 0x302e26e84cd0fcd 0x632606c6390cbd 0xbb45ad4c0f8f5e))) (q (q (w 0x62a5adc20d040a 0x55c2a48ad795ae 0x1f4c2e24c118a66 0x305631b87e69827) (w 0x159260bc2150641 0x14cc2bc88f707de 0x17241ea4c1982ae 0x1bf260dc5c916b6)) (q (w 0x79c0d44c1d85ca 0x181431c85710ad6 0x307e330865d0b5e 0x1f9a610c2d705e5) (w 0x23a611c4190842 0x196a612c077083e 0x28744bd4c278c72 0x296c0f58b6a943b)))) (q (q (q (w 0x196a588cbed1622 0x30a60d48a630b5e 0x4b4153859d1609 0x30ae3138aa8960b) (w 0xd62616c01317ad 0x18142b64c2f801a 0x15aa618c5c90cea 0xb54619c6750c0a)) (q (w 0x1ee2618cc310b92 0xc0c5b24c358e36 0x12e41548a3a986f 0x13c4275871c9477) (w 0x18bc1108a5c9873 0x29862188a609877 0x1e7a61ec6890dd1 0x1e3a3cfc96b002e))) (q (q (w 0x1f643b34c07980e 0x3106402866c987f 0x1592621c9db0a45 0x15e42998157181e) (w 0x166425087a4981f 0x311631a89e50cba 0x148a623c4b10a45 0x8140d44c498972)) (q (w 0x2ffc28f4c4b841a 0x1ca44c4825097ff 0x313e06880f4989b 0x15c42b581e702d9) (w 0x314e376818c98a3 0x148c62ac9d708a1 0x2ce61488b3898af 0x199a62cc9d515c1)))))) (q (q (q (q (q (w 0x199a62dc5231382 0xbec33b4c5d8c4e 0x83c1038aaf0352 0x2ab62e78aac98bf) (w 0x266a630c06301f5 0x242631c5ad09ae 0x19da048c20700ea 0x232632c5d10606)) (q (w 0x317c2f54c6780e6 0xe441f6852498bf 0x2e2c4724c698812 0x31b61ae839298d7) (w 0x168c1a2873b0f91 0x1eac50a844c98df 0x166c19f898098e3 0x7fa4c0c98b13aa))) (q (q (w 0x5741274b999732 0x57c1294c7385ba 0x31de1ae839098eb 0x15b263cc7cd0b75) (w 0x31ee2b582d585aa 0xa8c3254c7d8c26 0x13941d784e298ff 0x1ac43e185a289c7)) (q (w 0x3206209852489cb 0x1ffa377c1110ddd 0x18745744c838eba 0x321e2738462990b) (w 0x18dc644c5a70cb1 0x18642e48b5a9917 0x32362d485ec96b7 0x26f629189bd08c9)))) (q (q (q (w 0x1ffa647c5990a89 0xabc4bd862714ce 0x16bc3304a678972 0x324e2f88aa89923) (w 0x1d6264ac0750205 0x17c44de4c9786be 0x1cdc1a24c999552 0x263432843458d02)) (q (w 0x263603080948e6f 0x116a64dc5b50cbd 0x2ccc4b94c9d8876 0x16ac0a285509667) (w 0x1dbe19c876e993f 0x32864b989b71575 0x1dda651c5370aa1 0x184c440888b06c6))) (q (q (w 0xe3c2b24ca58c2a 0x1e3c326851f0bde 0x26144c58acb0f6a 0x10bc4b987750ef2) (w 0x153a1c7c3630962 0x169c32f4ca78a6e 0x32ae1b184689953 0x31ea540ca810a45)) (q (w 0x1582656c6150a6e 0x23ba657c469139e 0xce45084cb18c26 0x261450c8b169967) (w 0x32d63a48396962f 0x114a58fcb1f0cd1 0xce422b4cb7941e 0x13a421a89bc9973))))) (q (q (q (q (w 0x2e9c18c4cbb894a 0x4741274ba7854e 0x14dc3084cbd8236 0x330610d823c997f) (w 0x14ba5c5c4b11715 0xb7c4ca4cc3880e 0x4442914cc589de 0x1bbe27786ee998f)) (q (w 0x19ea664ca030479 0x26145394ccb8ba2 0x333e215852e999b 0x15aa5eec61917b9) (w 0x18642ea8cd186e2 0x335603f810a99a7 0x2325a1c6191685 0x13fc33d4cd7840e))) (q (q (w 0x2c411e4cd98b9e 0x239e20988e699b7 0x198266ec1c50291 0xc945b74cdf8586) (w 0x153422d4ce18652 0x338e1a9845a8a9b 0x19ea66ac50119a9 0x144433d4ce58a06)) (q (w 0x136c32f4ce78b9e 0x33ae160865a99d3 0x1df2676c5b50c6a 0x12844d947eb8fd6) (w 0x33c6139887299df 0x1f6257ecafd0f59 0x33ce19483270c4a 0x1eb267ac63518c9)))) (q (q (q (w 0x1c1411e4cf78d3e 0x109c2f64cf98fb2 0x33862bd8ce099f7 0xc5a626cc4d0625) (w 0x189c4f34cfd83fa 0x34063a7839499ff 0x320e3138c8319fd 0x652681c21b0eb9)) (q (w 0x28041ab4d058426 0x34262db81489a0f 0x31f2618c6151861 0x145c2264d0b8b92) (w 0x1d4450a8aa10722 0x15f43d187ab130a 0xc8c1938325152e 0x17246564d0d8652))) (q (q (w 0x21cc68688f11a1f 0x239447088ed04e6 0x344623f84850906 0x196c689c2450aa1) (w 0x345e0ab89f69a2b 0x8ea68cc4ef19fd 0x19640948cf30e0a 0x27c42d382910aa2)) (q (w 0x169c6134cf38436 0x346e0ef85e8984f 0x114a68ec5370aa5 0x338447a4d1f9992) (w 0x348e16f82509a43 0x23ea692c74d0e59 0xa8c11d4d278906 0x310638d8c409a53))))))) (q (q (q (q (q (q (w 0x320a4e1c9c30cd9 0x23b4194832709de 0x320e456821b1a4e 0x3482695c6351681) (w 0x240c3b38d111432 0x12144708c831716 0x11d4474847f11ca 0x231c4568d2711da)) (q (w 0x2e2e136889104e2 0x33844818d1111e9 0xc944c28a1914e6 0x23a424288e1064e) (w 0x22b469388ed08ea 0x19643028cf291eb 0x23d43b38c6b0942 0x23c45c588ff0b4e))) (q (q (w 0x238413688911a1a 0x23a423f88e5090a 0x22b469388ed08ea 0x18c04a489199e2) (w 0x27c2474c427115b 0xb245a048f58592 0x10642f549038c6a 0x17b41fb85e49717)) (q (w 0x23e44208b9898d7 0x224644888fa9083 0x179247cc1290aad 0x4441894b998ba6) (w 0x154c66e854e9907 0x330e2738cc299bb 0x23ea670c6351911 0x2f42678c89104ca)))) (q (q (q (w 0x1d72679c5450942 0x7bc1884d0d846a 0x18745d04d1185ae 0x34861e885e69743) (w 0x292693c1c30291 0xc0412c4d2d81aa 0xa8c1894d2f8c3a 0xeac20e8aac9a63)) (q (w 0x34ce4cc8252955b 0x4c00680170f2d 0xbec4804d35924a 0x6a45578ac71203) (w 0x3da69bc20f040e 0x1c3a69cc4d300c6 0x31cc12982d90132 0x146452e4d3b849e))) (q (q (w 0xb7c3138a391462 0x173410185e49463 0x15aa69ec66114fa 0x5e41ca4d3f8c32) (w 0x15ca6a0c5c706c6 0x27ca6a1c5c90c32 0x5226a2c2e305ca 0x153c0e08d47805e)) (q (w 0x18146a5c5511a93 0x35362d389f10cb2 0x353e258862718b5 0x35460d48a7d1819) (w 0x354e05580b30d21 0x1a4a6aac4b11595 0xa2406e4d57887a 0x321617c8c849ab3))))) (q (q (q (q (w 0x7246adc2830351 0x8f26aec65d0cb2 0x356408247e18fc2 0x189c1578a2e9ab3) (w 0x357e37f8bf8945f 0x4e26b0c2ad0c99 0x1a3436d80bd16f2 0x19426b1c6fd0df2)) (q (w 0x27f4156823b036a 0xf9c1b64d659316 0x21641b189f69acf 0x46c309861510d2) (w 0x46408e8d2893ef 0x35a638e86329a53 0x139c4b985c910b1 0x2a4443486790cee))) (q (q (w 0x10bc138883d13ee 0x189465e82d70236 0x1dce217877293ef 0x2aa2690cd2106b1) (w 0x15926b5c4b90552 0xd8c2b24b299652 0x15226b6c11f0236 0x16642a34d6f8672)) (q (w 0x35ce21580929ae3 0x28da22ac45508c9 0x16b44f247118e22 0x35de13688609aeb) (w 0x11926bcc5a71945 0x18645744ab19562 0x19a26bec5c91af7 0x28642b14d7f8e2a)))) (q (q (q (w 0x360e27786669b03 0x12c44cf4d858c4e 0x362620985269b0f 0x21826c5c3fb0659) (w 0x173c5c54d8d84e2 0x212423f88609717 0x364613288609b1f 0x27dc422c4851089)) (q (w 0x34a438289850fb2 0x47c08e8271107a 0x363c2178d77106a 0x363e138883c93ef) (w 0x21844fb848310a1 0x20d46948d8e90a3 0x218438989fd1aee 0x364441c485190a2))) (q (q (w 0x1a7c11d485190a2 0xf6c654835a93ef 0x113425080fb005a 0x2152654c4470666) (w 0xc2411d48559682 0x1bcc34f8cbd120a 0x15ec6b687b90e36 0x35dc41a8119023a)) (q (w 0xb5c6be8868920b 0x20d408d8cbd1522 0x2aec42a4cbd9aee 0x8ec148865d0942) (w 0x32f438989fd13aa 0x35dc41a8119023a 0x21a43898a908233 0x46c31286350eba)))))) (q (q (q (q (q (w 0x35dc41a811f023a 0x241408c88588237 0x10bc6c6883d0236 0x2184422885110ca) (w 0x46643082731062 0x218408c82651071 0x46e26a865c8233 0x46608c847f1091)) (q (w 0x1ee208ec60708b5 0x18b43ae411f8d3e 0x46608c88609063 0x2f4c1f385f114e5) (w 0x20e65018450906b 0x46608c84751099 0x2d0241ec02f06ad 0xb0c50048458586))) (q (q (w 0x46608c88609093 0x1d5229ac3290a69 0xca43ab47558652 0x1d6e194875a8eaf) (w 0x31ea426c21516f9 0x185465f48518c2a 0x216625d898090ab 0x28ea1dbc3b71559)) (q (w 0x186460d48618222 0x21a62bc8c1090cb 0x15be2b785ff0ae5 0x21922b9c57911ed) (w 0xf045f043b18762 0x23de25d8bf290cb 0x1132482c61b1621 0x12c4718d531426)))) (q (q (q (w 0xe441ca840d0812 0xea24c0c1190166 0x29fa509c4a3095e 0x135447a4a3b8a66) (w 0x2f0c303854c91eb 0xb2426d865d0cc2 0x29fe00b8c2c8a9b 0x64c1cf85eb0ba6)) (q (w 0xbc1ec814b06b2 0x4840e2845b0352 0x165c30386390c6e 0xb244fd8bc30cc2) (w 0x2eb4387419389b6 0x8ec0e982790132 0x29ec1298189047e 0x86c38d86f30d3e))) (q (q (w 0x8ea387c11902ae 0x1a7c3878189035e 0x1c3e0ab821b0de6 0x2d440ed8c3d0311) (w 0x2ab62b981570af2 0x945d680990d19 0x262411f854904a6 0x1bac37489fd1306)) (q (w 0x14cc12488910436 0x4640ab85790262 0x1c3c00e823e9623 0x924448821b0d3e) (w 0x18a4219875e8e1f 0xf245cf868d0686 0x151c421801f070e 0xe438787ad0a92))))) (q (q (q (q (w 0x1f0c588818b0312 0x224437e86b10e76 0x15e42b28c190492 0x86c556853302ae) (w 0x4642b9858b0262 0x18c421c875e8e77 0xd0c471875e8873 0x1d645c887390c56)) (q (w 0x23221a1c1190792 0x10e43af86810862 0x6c439d83430c62 0x15242a383870792) (w 0x924448870f0f5a 0x6242b9858b1832 0x15e42b2818b0072 0xd0e08c853302ae))) (q (q (w 0x1d5221cc7cf0b75 0x76c13c86f9154e 0x19244bd8667036e 0x1d7438f88031706) (w 0x25f43ba8a8b1316 0x224411180bb0136 0x1c3e08c842f0492 0x6dc0ed82790df1)) (q (w 0x2e0c324897b0cce 0x1dd4545898b1006 0x1a041b280bd08ce 0x92444886b70d72) (w 0x9e460e48438232 0x2e0c324897b036e 0x1dd4545898b1006 0x6dc37c48c98232)))) (q (q (q (w 0x1ffc3f78bc70c92 0x9e4172875d0fb2 0x12425a8c1190496 0x8cc1d480b501c2) (w 0x200c4c5875d1706 0x1d5c5a8866b0ffe 0x2324231835f06c6 0x2f4343868d0d22)) (q (w 0x46442182491122 0x9e417284e481c3 0x2e0c324897b036e 0x1dd4545898b1006) (w 0x10bc38780e112fa 0x46419a833b0672 0x1a443ab87d881c3 0xd941b180bb0496))) (q (q (w 0x2684231846512f6 0x4641248891130a 0x193407084508497 0xcec12587ef0ece) (w 0x357a070c42f0672 0xd8c13c82e5036e 0x2f1c324864d06be 0x1fdc231897b0cce)) (q (w 0x1d9c50a89851342 0x46421780e1089a 0x92e09b823e81c3 0xd12248ca750899) (w 0x83c2f643458232 0x280c12144e58b5e 0x196c250829108a2 0x172c428470f8cb2))))))))) (q (q (q (q (q (q (q (q (w 0x1542464c8d91087 0x29d62d38b410c0a 0x15223b4c7690b8d 0x1d3c3d48b519a82) (w 0x2aec3b3876d1432 0x19825cfc533085e 0x26146994be187b2 0xf5c41e4bf39312)) (q (w 0x284a60cc5511823 0x46455d84531aa6 0x8fc67b85489837 0x193455e8b1c983b) (w 0x2eca58ec5f30bf2 0x210608c81ff1082 0x1582561cac30ac5 0x2f6a5d9c53306c6))) (q (q (w 0xb1c3304bdb929e 0x1e1c27b42c78b5e 0xd8c23347878dee 0x171c61a8252985b) (w 0x186c21f846a987b 0x2ec111825298f7 0x12ec560844c997b 0x2d2560c98b13aa)) (q (w 0x2d608c86810d6e 0x19fa65fc1ad0275 0x6d42d24cf78bae 0x6d62fa85490a8a) (w 0x28c610d82a31461 0x34a605d80bd0169 0x34ce21284d30a5d 0x356a6afc2a70c99)))) (q (q (q (w 0x3dc07c81e9038e 0x3020e3c107020a 0x7a6128824f0076 0x27ca6adc74706d9) (w 0x35b608c84f309ea 0x116a6bbc7330621 0xf042914d8d8c16 0x46455f43c18a4a)) (q (w 0x2a9e08c8aa6957f 0x54a3f2c1190fc9 0x46434041538232 0x1608c80048d03) (w 0x238a342c1190d09 0x46434848e38232 0x1a1e08c86868d23 0x1bf2346c1190d19))) (q (q (w 0x46437f46fd8232 0x1be608c86f88dff 0x1aca358c1190d61 0x4640cf46b38232) (w 0x217e08c885e833f 0x2f225d7c119175d 0x4644f94bc98232 0x2fee08c8bfa93e7)) (q (w 0xb9a5e2c1191789 0x46469d42e78232 0x351608c8d449a77 0x354a3f0c1190fc1) (w 0x4646b14d538232 0x11fc23689368233 0x363e23a891a9ac7 0x364634686e502c1))))) (q (q (q (q (w 0x1f3a6c9c68d0df9 0xfbc1b285c50d0e 0x27ca6cac97314e6 0x363a6cbcb9b03f6) (w 0x1a043514d8f9ac6 0x4e434686dc8d47 0x366e3098a5a9b33 0x1d745d7848d1ad1)) (q (w 0x13bc3364baf93aa 0x32ce2998cb29ad3 0x3676309861512bd 0x5c00680130fad) (w 0x10842f147d79286 0x1a441d44d9f8b5a 0x26401e83e71b43 0x25f428f8025067e))) (q (q (w 0x1e54228844d08c6 0x200440189d5149a 0x368e277842f0ffe 0xc646d2c2d917f5) (w 0xd7c1c84da78626 0x4446244da98812 0x94c2fb85629893 0x29ea6d5c71b1432)) (q (w 0x5742e082e51afe 0x2f861eb8be09aff 0x196c330863709c1 0x36be098823e9b5b) (w 0x36c658985f30d35 0x36ce0e581c901f5 0x36d6051849d01b9 0x8ec11e80231b31)))) (q (q (q (w 0x36de11b854a9b33 0xba235ec6850d79 0x26405a42e9833e 0x13b427487589b73) (w 0x36f60ea85c49b77 0x368266dc2a119b5 0x18341474dbf866a 0x2c1a6e1c6051b83)) (q (w 0x17dc54b4dc5829e 0x37260b685749b8f 0x372e2c885970cb5 0x37362a7883d0aa1) (w 0x15aa6e7c131031d 0xdb26e8c56d008a 0x3823a1c7590e86 0x29ea070c62709de))) (q (q (w 0x2f46d04dd382ae 0x9a46a34dd58176 0x16440d1854f0aa2 0x375e4a789630b2a) (w 0x2ab40db829b0df9 0x286411d85471622 0x1bac37489fd1306 0x86c4b381310312)) (q (w 0x22fc6e588a302ae 0x7bc130831f04d2 0x375c2bc85330b0e 0x6dc39d4269910a) (w 0x86c6e9823b05c6 0x1ba450c898913fa 0x4c437589830a8e 0x151a2c3c5790a66)))))) (q (q (q (q (q (w 0x273c4b94aad95fa 0x2c462c3818895fb 0x846108826912c5 0x86c0c78a3d0475) (w 0x164c42842698262 0x8444ac8a3d8b2a 0x372e30c86768423 0x2fe26adc6911ab5)) (q (w 0x188412c4bf98dfe 0x376609485509baf 0x1962108c21112c5 0x153a6edc5910b2e) (w 0x68c6eec5511a8e 0x11922cac5950b22 0x10c0854ddf8176 0x378e020810a9bc3))) (q (q (w 0x34a26f2c42b0bc5 0x258a6f3c44d004a 0x12f43ac4a3d947a 0x37a634380b50956) (w 0x37ae4d08adf049d 0x1bfa6f6c2dd13e5 0x25ca6f7c293053e 0x37c64c289a105e6)) (q (w 0x277c1884df38e52 0x259e6ed896693bf 0x2c426edc27312c5 0x2c462bc81570262) (w 0x253c588826d1145 0x221451e895903de 0x228c13685949147 0x165413288be8b2b)))) (q (q (q (w 0xa9c4f945959bb6 0xce451d48a3852e 0x16562ca8962929f 0x37962c885931bc9) (w 0x24d2599c3631665 0x14a49acb330a1e 0x2f459d46a38d46 0x12c44b34b3b86d6)) (q (w 0x55c49a49678942 0x25642bd84e7117e 0xc0450c8985147a 0x139c33b851f0f1e) (w 0x164c2cb86130cea 0x101c23f892512ce 0x244c2c985910bc6 0x250c4b185e30852))) (q (q (w 0x85c2ca896b1bca 0x164c0d18ddb110a 0x68e1088591034e 0x28640d3cba3049d) (w 0x2ac35e42118e36 0x261450c8b328b2b 0x221611b83188b2f 0x179245fc57b173d)) (q (w 0x68e0d185910b26 0x11322c8c4ef0a3d 0x2b441c84593885e 0x310c18c49138a8a) (w 0x26544cc87ec924b 0x24d655e8aba8fdb 0x274411d49438c92 0x258e098823a92b3))))) (q (q (q (q (w 0x114a4b3c04306f9 0x87411d496b8672 0x2666110824e932b 0x274627885bf0ccd) (w 0x28f619c84a91809 0xd8c21a84f308c5 0x2b4635887c2957b 0x2fea5d1c1530ac9)) (q (w 0x7dc0c74c438d1a 0x1d8c20b4ddb825a 0x10f41158afa882f 0x4cc1a085488ec7) (w 0x2fa616d8be89bcb 0x37d637c81550d0d 0x37de314848b0c91 0x149a6fcc3370721))) (q (q (w 0x1acc3704dfb895e 0x37f616b83128d67 0x1bf2359c6b302c1 0x2b026ffc2e105b6) (w 0x18842ba4e01885e 0x158e2f785629c07 0x3e2702c1570b2d 0x2f43434e078942)) (q (w 0x382e16c86f89c13 0x5de188817714f5 0x1b0259dc15f1675 0x274a360c1e9000a) (w 0x383655d89d38672 0x2a4a67ec11319f9 0x2754707ccdb0bf2 0x2cc3434e118d3e)))) (q (q (q (w 0x385609686fc9c27 0xc4270bc5031741 0x2f2c22640e381c6 0x1e0c2614bcb867e) (w 0x1cc1bf47838df6 0xdfe1d0809307fa 0x118a70cc3a70985 0x140c6674e1b9ace)) (q (w 0x387e4d086669c3b 0x62c0c781d102c5 0x388e01f818a9c43 0x632712c2df0cd1) (w 0x40a65fc18b197e 0x75c1884e27819e 0xac40cf87229c53 0x90c0db85a4833f))) (q (q (w 0x2fd415f8b648e47 0x189c70083a897eb 0x90a715c4f309ea 0x304a716c29f026a) (w 0xc0c57447458e8a 0x1bf2609c6190bae 0xd7c6d04e2f8442 0x9f43ec4e318676)) (q (w 0x1d0e1f787429c67 0x19845e1859916e9 0x12ac25e8da096eb 0x745ec44bd815e) (w 0x74011818e97b3 0x163c2c687d89c6b 0x38de2e2866e8b1f 0x1be271cc3350751))))))) (q (q (q (q (q (q (w 0xa7c1214e3b83e6 0x2cc2ca4e3d8256 0x18b41d4459599e2 0x38fe336866b07de) (w 0xac2720ccf10d79 0x260c2a587df036e 0x4c439187da9c87 0x86c09589908e47)) (q (w 0x1cc02349918262 0x18bc13c866a9c8b 0xac40d7818884f3 0x34fa0d7c2df049a) (w 0x14d269fc5c90a6e 0x391e1af83630e3a 0x1d62724c61d04b1 0x38ea725c4bb0952))) (q (q (w 0x1a8c0c54e3b83f2 0x1a1c37c8e3b03a2 0xa6c4ca4e4d99e2 0x18ac14e864e932b) (w 0x38661d18e18853b 0x33c40a98e4d0311 0x393e04c8e409c9b 0x18c637c86310fb1)) (q (w 0x114422983c70689 0x123413e877e9ca3 0x123632b855484fb 0x19423bfce390899) (w 0x9fc3ec4e398792 0x4b437c427f849e 0x39562f986489ca7 0x395e1a283bf0a3d)))) (q (q (q (w 0x147a72cc2f51af9 0x1040b84e5b9ace 0x18242e885c91c92 0x392630e86790cf6) (w 0x38c619a83651c61 0x39261808e490215 0x62a711c0391c45 0x388c233803b006a)) (q (w 0x349e0158d269c47 0xbbe30e82ef11dd 0x397609582ab0485 0x55c6e986650acd) (w 0x372e2e48dca9cbf 0x197441484d5127d 0x398631a86790c32 0x130e5df848b0985))) (q (q (w 0x19445dfc3c90b45 0x14dc2e4856c9cc7 0x12c1ca4e658c32 0x55c2b34e6786ca) (w 0x12f605484bc9cd3 0x39ae30c85d714b5 0x19ea52fc0bb14bd 0x15942de85f7176a)) (q (w 0xbb25dac1571cd2 0x68c0d442ed8346 0xbae0d182ea8353 0x2b1a53ec1a314f9) (w 0x68c1594ac78346 0x265e0d189968567 0xbe24e5c1a31395 0x68c5ae42f98346))))) (q (q (q (q (w 0x298e0d18a6296bb 0x325b5c1a316d5 0x68c009400d8346 0x5e0d180168027) (w 0x307a482c1a31209 0x68c6144c1f8346 0x30be0d18c2e9853 0x317a625c1a31895)) (q (w 0x68c5ad4c5f8346 0x35760d18d5c96b7 0x34f2642c1a31909 0x68c69b4d3d8346) (w 0x35460d18d509a6f 0x29fa0e3c1a3038d 0x8843ec41a38346 0x5ec5ce8e3a94ff))) (q (q (w 0x1a8e67886870d46 0x93a13fc22104fd 0x15942dd85f703b6 0x38ca5cec1571cd2) (w 0x18ac53f4e338442 0x4a40f7818894ff 0x39be16e86fc9cdb 0x59c10385cd03d9)) (q (w 0x39ce3468e149ce3 0x3400b80130fa1 0x39de4ea8aba9ceb 0x39e61f683e90721) (w 0x36624dbc9b71859 0xd41cb4e7b9aca 0x3400b87269cfb 0x3a066328b6a9cff)))) (q (q (q (w 0x298c665c3031995 0x3a1629985469d07 0x42a743c3030351 0xc26acc07d1ab2) (w 0xa8c3284e8980b6 0x3a362f9823a9d17 0x8ec6cc81ad0621 0xa4c14f86fc9d1f)) (q (w 0x3a4e15488169d23 0x298a746ce8d0c99 0xd942334e958ba2 0x21e07280869d2f) (w 0x19ea74cc5330a91 0x3a0c5a04e9b8606 0x18641818cf69d3b 0x3a5e05e8e9699ef))) (q (q (w 0x26ca74fca7d0cc1 0x1d40464ea19d06 0x3a9653e89b29d47 0x187431a867905fe) (w 0x80c10581a885ff 0x6a2754c1951d4f 0x3ec07c8061019e 0x354c2294eab94fa)) (q (w 0x1e1c27b83c70f1a 0x1b6409c44f78916 0xbf417b81a88f0f 0x3abe26688d89d5b) (w 0x196c2f681e114c5 0x7862d684211b3e 0x3ac6284851111b1 0x25407d820114f9)))))) (q (q (q (q (q (w 0xdfa211c42300c6 0x71a1bfcb7b06b6 0x18a438f4b7b819a 0x3ad654584629d67) (w 0x8ea75bc5031d41 0x1bf275cc29f026a 0x332c7524ebb8526 0x3a9275fc4d51d7b)) (q (w 0x140c75f4e6b9cd6 0x39ae26a8e6a9d7f 0x58273fc0131cfd 0x75e65e8a5f03ae) (w 0x2a425e86910efd 0x7640b0477f815e 0x36fe19d8dbe9d83 0x17125bdc01516f5))) (q (q (w 0x1d5c4184ec383b6 0x27542998bca9d8b 0x36f41884ec79306 0x10742974dbd8cd2) (w 0x3ab43b581a89d93 0x2e265c483109d97 0x2ac05986871c95 0x19b2766c453089a)) (q (w 0x3b12767ca7b1d82 0xcec19c8dbf0d22 0x1be41728e3e9d8b 0x9c0d986910d0e) (w 0x8fc11e83c704f2 0x924448821b08a6 0x29ec760866e9da3 0x3b4e62583209d83)))) (q (q (q (w 0x171a17fc4d505fd 0x30b276acc2d139e 0xccc1d04ed7939e 0x1bbc2598c549db3) (w 0x1da45964c55885e 0x17342b64edb913a 0x3b7e26387e69dbb 0x24060d48aaf1201)) (q (w 0x3b626c4c1131b11 0x14043f34ee186ba 0x1e0e19f87829dc7 0x1f9a772c5011d91) (w 0x2f2c71f4ee78a12 0x17bc34889d51306 0x2aac33580af0f22 0x1bbc51184ef1b46))) (q (q (w 0x12cc21782df18aa 0x33144be4ee98222 0x27ec4154eeb89de 0x2aea4fdc4a10966) (w 0x42a776c42f136e 0x24d43264eef83be 0x3bc64d18cfe926b 0x1a42070c4b101c1)) (q (w 0x3bce4ba83a91676 0x36ea77ac0231a51 0x746f44ef78d0e 0x2a841ca8abb1cf2) (w 0x1eac4c28751142a 0x152405d80bd0f46 0x14cc1b18cb30ee6 0x1522659c339085e))))) (q (q (q (q (w 0x16f42b64c7198e2 0x39e64eb8aba9bd3 0x94277cc03f1ab5 0x57c3bd4efb8e26) (w 0x73c0d44efd86d6 0x3ba405e89bc9dff 0x10bc25980a90222 0x28647794f0189de)) (q (w 0xda43834f03930a 0x283e507844c9e0b 0x19a2679ccf30899 0x3443f34f0783b2) (w 0x17bc3fb86489e13 0xcfc2268a0f142a 0x2b343f34f0b8b36 0x341668288149e1b))) (q (q (w 0x114a787c56f12b5 0xf245374f11803e 0x1dc43fc844d0c92 0x3a5c1b28b349e27) (w 0x296c0f58d5c966b 0x30de61b8b6a9e2b 0x29f278bca7d17d5 0x5d43694f1999ea)) (q (w 0x1ed44018b149e37 0x16fc23187791516 0x31da58ac36909ea 0x285455d4c77880e) (w 0x3c7e5a1895a9e3b 0x134c76f4f2189ce 0x16a41a485569dbf 0x3c962738b429e47)))) (q (q (q (w 0x26147768f2112f9 0x3c862178abb0ece 0x3a9a773c5111dcd 0xce45074f2785f6) (w 0x3cae0f18edc9e53 0x3cb641b84e71d01 0x1d7422982350a91 0x3b3211ac9d51306)) (q (w 0x13d44ea8a8b1d2e 0x94443587130e32 0x2822797c21b05be 0x1a1c6a98f31826e) (w 0x12a425d8e4b0752 0x33fc5278aa09e67 0x3ccc527c4f506be 0x3cba799c0bb017a))) (q (q (w 0x10bc7994f2f885e 0xb845c44f338672 0x28543fb8e8a9713 0x3cde1ae84629e6b) (w 0x32ba79cc5bd0add 0xe82657c4f506d2 0x10c03e80130692 0x30b43aa4f3b91fa)) (q (w 0x13cc3ae8a8b0eb2 0x1c4c38c833509ea 0x10bc1288f2f10d6 0x3cbe16f86270436) (w 0x39ea79ec3651b41 0xb7408c4f3f93fa 0x3594128823b1752 0x1dd438d869f1316)))))))) (q (q (q (q (q (q (q (w 0x3d0610d82a30efa 0x3a3e399869f1d1d 0x3b3454a84a91b7d 0x293c74787710ff2) (w 0xb7c79780bd0176 0x3b3610d82a3085e 0x1df43ba869f1cf5 0x14d459d8d529cf7)) (q (w 0x1ed4545871d047a 0x27f4715875d1c02 0x1c5c38c84f509e6 0xb7c128886b0e26) (w 0x86c151842f0c4e 0x8ec2a18e8a8a6b 0xa8c4fe898b1aaa 0x1052715c21b0962))) (q (q (w 0x148c28f87650226 0x2cec4ba84e91aa6 0x2cc055842f1de6 0x94c1f68ef8882b) (w 0xfb6217846712fa 0x396e6dd8e5b1541 0x111c779c381090d 0x50c79d4ef988ba)) (q (w 0x3440668ea91846 0x53c083810b019e 0x1c4c128825305ae 0x119c273836b1e7e) (w 0x5d42178f4112fa 0x2ac29c886311f6 0x20ac15186a10166 0x1132797c21b0d36)))) (q (q (q (w 0x3cd61df83c31e6a 0x17bc1268e8f1e25 0x147c23085610ace 0x10542dd83a51e6a) (w 0x1c4c3c887b118e6 0x39ec79f87d512ea 0x5d479780bd1aa6 0x2cc055853911f6)) (q (w 0x12c448a82a30d42 0x158678d821b085e 0x13bc54a8a8912f9 0xfb273dc4b11513) (w 0x165434b43ed8436 0x1ddc54a803d0fea 0x1a5e25882a3085e 0x1d7411d853b0c95))) (q (q (w 0x24d2789c9fd1316 0x3bc434b4f2f9e66 0x1a5e2778e7b152a 0x39ee29389db0631) (w 0x3282778c0b118a9 0xdc5714ca1885e 0x25f2799c365166a 0x284c6dd8da9130e)) (q (w 0x2ac0598d530d0e 0xb646f64f35895e 0x1c6c3a782511b52 0x28243b8876d026a) (w 0x12bc2518f3508a6 0x10bc10d83391e66 0x3cd65018cda9bdb 0x25ca79dc21b1526))))) (q (q (q (q (w 0x3cfe2178339138a 0x2a9a7a0ce8f1009 0x2b442d14f43853e 0x944789871295a3) (w 0x189c151842f0a6a 0x3b3229ac2df0436 0x189c151842f1e5e 0x98c4608535135e)) (q (w 0x3c6c4b688fb02ea 0x3cd45af4535928a 0xbec3b54ecd8436 0x34420e87e69e27) (w 0x34cc43181c70a5e 0xede29c83b69e5f 0x17a41db85ab12a1 0x3cbc76f852d0b9e))) (q (q (w 0x332c78981a91d4e 0x25bc43189450a06 0x2304766882b0a6a 0x3c6c4b688db04c6) (w 0x145477c43b7885e 0x2a544d18d188a6b 0xa8c34b896e9347 0x1d0472d46978962)) (q (w 0xfb405e86850d0e 0x1dd43c887b1082a 0x10bc7158f0b0e26 0x12c435080b30156) (w 0xe7452c44158546 0x256c69f85c91cca 0x230420a89510ac2 0x25b478d88fb04c6)))) (q (q (q (w 0x147a1cec663122a 0xe7434b44159c36 0x25b446d83b70a6a 0x5d44d2439d9e36) (w 0x147a2b0c307076f 0xe7234bc45113ae 0x10842f6439d8ac2 0xe76139839c8ac3)) (q (w 0xe824ebc5311a15 0x34407b4a5986ba 0xdac1b48da09c37 0x396e1ae8f389c57) (w 0x3b6201bc037072d 0x1284266844d1846 0x394401384529db3 0x39464fe89d5047e))) (q (q (w 0xa4c77e8d530479 0xea437d876105b2 0x10bc4fe8ec70eba 0x3c6c10d839d0c86) (w 0x3c6c10d8efb0a66 0xb740ae82569e17 0x1a4437f83690176 0x1144149827d175e)) (q (w 0x3b1c75c823d0496 0x10bc4fe89d50eba 0x3c6c10d839d0c86 0x1b1c36c42578a66) (w 0xa4c09c84a30196 0x405d869d053e 0x394411e823f08a2 0x3cec10d89fd13aa)))))) (q (q (q (q (q (w 0x1dc049469d885e 0x1b6679c895a8d8f 0x1de4571874f006d 0x4e201bce9706ca) (w 0x2ebe11e823f053e 0x114279ac4a31c61 0x275466d84530f06 0xd04798478393fa)) (q (w 0x3ce66a986911e63 0x3b3c3b3855f1999 0x10bc6d1844d0cda 0x16946db83109e8b) (w 0x65c0e887331306 0x3b3c6c888050ffe 0x3d142578a13162a 0x190c0ba842f1522))) (q (q (w 0x354c3e582df073a 0x3bac05e86850dc2 0x36de78d80ab0166 0x113457584af1c7d) (w 0x1c6c4ea8a8b100a 0x3d1621787130e32 0x36dc47987fb14c1 0x2f46a982df1e8a)) (q (w 0x29ca6dbcf1b1dd6 0x2c5471f8ecf151a 0x5d421783a91b46 0x1fac4be4a8d9e36) (w 0x14cc0ae86308fd7 0x1e441278eb9082a 0x275438d869f130a 0x105610d87710ece)))) (q (q (q (w 0x2bac336855f1d9d 0x1b84318c9851342 0x4dc38d86851522 0x114c50487710ece) (w 0x2ec05e82df085e 0x44c6824ecf9dd6 0x74411f8c090252 0x18c46c887050b86)) (q (w 0x86c0ba8a91029e 0x23ec34286e105be 0x20147688aea8c63 0x1c6c4fe89d51516) (w 0x2c5431887130e32 0xb7c21783a9151a 0x1a143708691067e 0x5d478d8ecf0682))) (q (q (w 0x3bac05d88fb017a 0x105620a84508c63 0x1a1c3a386310946 0x10bc76783410d22) (w 0xe0447d8f1b02ea 0x3bac05d80bd05be 0xa7c09b8d928c63 0x341610d8d1f1412)) (q (w 0x13da768cf09020d 0x3c6c2178abb1c32 0x256c4db839d0c86 0xe74217896f1cd6) (w 0x2514273886311f6 0x8dc6de44f79056 0x2aec5e584c30bde 0x260c7638729100a))))) (q (q (q (q (w 0x1c4c4c4871b13aa 0x13cc16f83a904a2 0x1e143ea84f709ea 0x230410d80371aa6) (w 0x14bc4d6840704c6 0x10bc058882b09aa 0x23ec1ce86431e36 0x90201bc94509ce)) (q (w 0x3bea120ca110bee 0x13d427982df0f06 0x398227bc21b085e 0x26141288c2d05ae) (w 0x1dc43b382910e36 0x26b419c84531a3e 0x1e0e10d842f01be 0x347c4dbc3391359))) (q (q (w 0x1e0c5e5c82b0542 0x230410d84f712de 0x3c6c217803704c6 0x139c47d839d0c86) (w 0x131426887e6806f 0x20ac26a8f2e898b 0x902268c4e70162 0xe42120c4531406)) (q (w 0x135429789ad080e 0x1db4150874f1056 0x26dc4a284531a3e 0x134413188c10436) (w 0x25141db803708c2 0x139c1ce8f1b085e 0x23ec6f68f20806f 0x25bc5d088c10c6a)))) (q (q (q (w 0x3c6c273839d09de 0x57c1b58ae289a3 0x354c3c1cf1f09ef 0x18d447d842f1426) (w 0x280e5d088c10436 0x2cec16c82dd1b25 0x28641288eb907da 0x1d9c38d869f130a)) (q (w 0x23ec501844d0ee2 0xe745d088c10436 0x3c6c05980ab085e 0x36ec3c1868687db) (w 0x2cc26883ed067e 0x18d427688fb0156 0x25bc5d088c10436 0x3c6c273839d09de))) (q (q (w 0x31414743ed885e 0x341430180a11d52 0xb740a7803f11de 0x944129846705ae) (w 0xa44149871b130a 0x347c3b887670252 0x23ec21784531412 0x2e84460821b10c6)) (q (w 0x25bc1ce863509ce 0x1d7a147cf1b09de 0x1a1c31980cb0142 0x14cc78584f705b2) (w 0x86c1ce8643085e 0x1bec3658f1f1e36 0xcfc1a08dbb0e3a 0x10bc79d83ed051e))))))) (q (q (q (q (q (q (w 0x18d427484ed11f6 0x13bc4b78ba11182 0x28678d84e7073a 0xa3e4d38c730b75) (w 0x28644b78b4312b6 0x11343b887670e36 0x1f5450983a9067e 0x2ec79c821b11f6)) (q (w 0xedc0508461017a 0x25bc31a8ba11182 0xdc27784ed09d2 0xe7478d842f09ce) (w 0x86c691403791f6 0x28413188c08143 0x25bc4be877d0e36 0x134678d803707db))) (q (q (w 0x1fac34381351c15 0x256c10d8f330ee6 0x3a9473588c1039e 0x26b419c84d105fe) (w 0xdc43188fb085e 0xe7426a80b30156 0x251478d80b11056 0xfb61f68f1a85ff)) (q (w 0x251401b82ff0a06 0x134619c89ae85ff 0x25f43ba89d508a6 0xdc4a282ff085e) (w 0x1dd217fc175134a 0x2c5455083a91062 0x34f44ad853306c6 0x13f43f383bd0b5a)))) (q (q (q (w 0x2f46a98ee51e5e 0x98c460821b05be 0x218c47d842f12de 0x20ac1ce84d5006e) (w 0xbfc24089150162 0x3afa319cf1b128a 0x18cc4d246cb90c6 0x5d4058882b0d96)) (q (w 0x18ce4a2839d1e36 0x31cc65b85ef1d81 0x198437e86e10b32 0x1c6c4d086850d1a) (w 0x4d409b82910526 0x282468f87710ece 0x26dc16f821b08a6 0x4de4a288fb09aa))) (q (q (w 0x20ac15084d11a3d 0x86c05e80bb026e 0x10bc4b782631182 0xdc1ce8f1b02ea) (w 0x4de31982ff128a 0x4dc17fce171289 0x16bc0d444d1873a 0x2f2a3b9c6610df7)) (q (w 0x1344460821b0d96 0xe7478d842f026e 0x5d44d28633128a 0x13466a98a12826f) (w 0x1a3427b8d7d12b5 0x23ec21780ab0166 0x9f429e46338436 0x2c9411e823f08a6))))) (q (q (q (q (w 0x3ae437e86ff0c66 0xb6416e869f13aa 0x1fac3be877505ae 0x98c460821b12fa) (w 0x3c6c21783ed0cc6 0x5d44d2839d0c86 0x2ef4543427d806e 0x288c47981131006)) (q (w 0xce419f844b151a 0x354c3b282df1b6e 0x2ac059868d0dca 0x137421143ed9e36) (w 0x27fc05e83ec8847 0x24521f6c96f11f6 0x27fc76783390c62 0x25bc47d8f1b02ea))) (q (q (w 0x16942a243ed87da 0x3c0c38287a31d72 0x3b9a29ec21b0a66 0x2d0c2e485459b3e) (w 0x112c29e46318c6a 0x190c21784af0946 0x3c6c05980ab073a 0x18ce16c8e6e8a7b)) (q (w 0x1b2e22e8447090d 0x1bf40a782771d51 0x4d438d8c731a76 0x113463887710252) (w 0x2cc055868d0436 0x4a475446e58a66 0x1d842a3814f04ee 0x1c6c3ae85a51a76)))) (q (q (q (w 0x1e8c3be87751d72 0xea478189750e0a 0x14cc3e580050436 0x1c6c3da828e800b) (w 0xd74550877d0ef2 0xe9c2448c230742 0x1b94199833f000a 0x1b2c318895b0a7a)) (q (w 0x2f46a987cb0faa 0x190c21789ff0436 0x198c28a886311f6 0x2cc055839d07da) (w 0x280477340059e36 0x347c4ad82911686 0x18d421783391e7e 0x8f47168eba84ef))) (q (q (w 0x284c22887710d3e 0x1c4c3ba8c7312ea 0x2454318895b04ae 0x20ac346869104ee) (w 0x3cec05e80bb1e62 0x3c6c21789ff0436 0xfb433188fb073a 0x4dc13e89a5000a)) (q (w 0x3052002c175006e 0xde7728c89084a 0x32242f686391d4d 0xde43185a7006e) (w 0x20ac058883919b5 0xdc09bc4a109aa 0x3c6c21789ff0436 0x25141ce800512a2)))))) (q (q (q (q (q (w 0x3c3212bc175134a 0x19e433d86010bb6 0x19742d98a7d0606 0x9f631a88630cb2) (w 0x29f40d485b513c9 0x3cec4158ccb1e26 0x13bc4b78ba11182 0xe7478d842f09ce)) (q (w 0x95c002895110c6 0xa447a089e6851f 0x86c64489f10c4a 0x23ec1ce817505be) (w 0x2f4147800512a2 0x95c78d8eeb0176 0x3a9c5cc428f93fe 0x31aa15dc2bb14fa))) (q (q (w 0x169c15d8c271d4e 0xaee26e84cd0fce 0x2544431839d051e 0x27fc79d882b000a) (w 0xa3e2178f1b04ae 0x9f432c85b31dcd 0x25bc13ec2bb0c6a 0x27fc79d882b051e)) (q (w 0x218c1ce8f1b085e 0x269412b800512a2 0x3b740d4400582ea 0x3ab412c860d0452) (w 0x2e844b742578c42 0x67a147c4e709de 0x31cc37e419f8366 0x1d5a15dc29f0526)))) (q (q (q (w 0xcec19c839d8d22 0x3b3a1f6cd1f19f2 0xea229ec4ef0672 0xcfc3a08a13082a) (w 0x3b3c34286910d0e 0xb7c277842f1e62 0x105677580bb017a 0x33ca2edcda31c7d)) (q (w 0x27544c182350c4a 0x139c2de8a5a846b 0x1dd43d88aa11766 0x10bc2998339046a) (w 0x8d2365c3630c26 0x3aba11ac5330672 0x48456746e589ba 0x1d8600383568e83))) (q (q (w 0xd043b2ca190685 0x161c11f8c1d0e0a 0x1e0e10d81310a66 0x1a8a418c12f1321) (w 0x161c0c58343186a 0x55c10d81311622 0x13de05e84f69323 0x261450c8e5f08c5)) (q (w 0xce450349a79312 0xb0c08d49b78262 0x26147188a728237 0x347c1f687050c5a) (w 0x114a1f6c42f047a 0x285453984511e6a 0x10bc382870d130a 0x1c6c71988309407))))) (q (q (q (q (w 0x17ea543c7710ece 0x128c3178e311d6a 0x2a4c22884530562 0x1a043ab8721150e) (w 0x8fc0d9812f0d22 0x2ec05e83ed1406 0x10bc10d89b709de 0x8f40cf823e8367)) (q (w 0xb8c172877d0d3e 0x2c943f5897d0966 0x67e277821b0366 0x93c33781510b89) (w 0x36fc38987ff0c5a 0x1f54509844d1d8a 0x17ee50284508367 0x1c34546ca151525))) (q (q (w 0x4bc1ce8a869677 0x1dc434f823d047e 0x1bb40c7439d8436 0x2e662cc87dc950f) (w 0x2ef6250844b0cc2 0x2f2e0aa836515c5 0x30561fc83f30a5d 0xb8c41881af0475)) (q (w 0x1c6c379869f1ba6 0x285478841af8436 0x6240c5870d0d46 0x374c1718831047e) (w 0x33c472887130dd6 0x1a8e3c181570436 0xb8c3ba87211c85 0x2f2c3f5897d0d02)))) (q (q (q (w 0x2cc058821b085e 0x1fae19c81310156 0xac40cd82e31c6d 0x1ea411d87dd036e) (w 0x17bc1f2869f1342 0x23643b887670eda 0x13742668abb18e2 0x207410d86430942)) (q (w 0x23220cdc3390262 0x197430286371402 0x36a450a8c1a836f 0x1f7c11d874b0e1a) (w 0x1c840cd81b70522 0x2f46a986810faa 0x10bc09883390fd6 0xedc438821b0c86))) (q (q (w 0x2cc46a84851196 0x13bc058881d0156 0x10e021832c8337 0x17641ff84031505) (w 0x6dc3728d4c836f 0x8c40cd88d3195a 0x23541db82490cc6 0x23420cdc0b1103a)) (q (w 0x66e0cd82b18906 0x1214465819f0561 0xedc43886430336 0x1fae24288ca8337) (w 0x2ac40d7877d12e6 0x1c84058815709de 0x13dc67880b30d02 0x2ac217821b10e2)))))))))) (q (q (q (q (q (w 0x33c40cd86430562 0x27c20d7c3b704e2 0x8f438482910942 0x2ec3518a0306c6) (w 0x13dc67884ef1562 0x234c0ab842f0436 0x66c0d782b10f06 0x33c41db827110e2)) (q (w 0x6be73c851e8337 0x22aa351c4131689 0x66c390c27104ca 0x1e8c37987648337) (w 0x14cc09885470f5a 0x1df423147658436 0x4c412048c986c6 0x262413f42418672))) (q (q (w 0x173c2888a5a84ff 0x20743728c6b8c26 0xffc4774d058162 0x19721ffc6350cee) (w 0x207478c86351a0a 0x3416309883f0162 0x125433c82870c21 0x16d446c81a90926)) (q (w 0x20fc4f28d750cba 0x207246cc6130c6a 0xa4453e823d1676 0x120c2ea88d111b2) (w 0x26dc469853718fa 0x994455821b1826 0x279246cc83f085e 0x1db414887a91732)))) (q (q (q (w 0x234c54f8b270482 0x39a445542419196 0x19d433c85bd05f2 0x261450c846309ce) (w 0x16d425084510ece 0x20fc21789e50cba 0x321c5da483f8c6a 0x1c144c489851432)) (q (w 0x994455821b047a 0x23541b1883f0522 0x1214465824111b2 0x21c446f86131a0a) (w 0xedc217819b04e2 0x1d3c3da8b508337 0x14cc3ba87791306 0x226c44e89ef14e6))) (q (q (w 0xd8c1c0842f10da 0x22744f78b9e8483 0x2bf473443b78702 0x19dc47785bd09ce) (w 0x223a41fc3630c6a 0x2a7e13888d984da 0x2814549419b8336 0x362c6284a058162)) (q (w 0x27f44c1872295fb 0x2c9e2fb8a108e47 0x26de0988339136e 0x1f925a8c3231b7d) (w 0x16643ed47e59cba 0x1dd4330869f1306 0x2c9423284a10efa 0x1a7c1214b99885e))))) (q (q (q (q (w 0x2e644be82910efa 0x9c446b4b998262 0x32da0cdc19b173f 0x172c2b74bb58672) (w 0x32de1ad83a0990f 0x207259dcb3b0485 0x353405885cb0dca 0x234c46a819f195a)) (q (w 0x22ac465857d0af6 0x9cc4d28265090a 0x9c4463819b0c86 0x343c46946e58462) (w 0x232c2bd857d11aa 0x1b9446f89a5090a 0x9c40cd826d111e 0x1b9631b865c8337))) (q (q (w 0x114a12bc16704ad 0x9c415848c78a82 0x121443b419b8336 0x66e5cf819a9a0b) (w 0x312c6c5c5cb0bd5 0x18dc31c87e71846 0x33c6e04d9f90c6 0xdc42e58c4b0ad6)) (q (w 0x133417587e70642 0x367c32d865d0b5e 0x281441582c31092 0x230410d8863085e) (w 0x99c452813104be 0x24544d68005110e 0xe544c38aa09b47 0x18dc60a87e6930f)))) (q (q (q (w 0x251426a865d183e 0x20ac16188490a6a 0x10bc6d189b70162 0x2294002888710c6) (w 0x172c2f14c1584ce 0x312a6d1c7e71846 0x3b947844db7967a 0x66c60a4dbd81f2)) (q (w 0xfdc0038cb6982b 0x1f9c1b8856b18a2 0x92a1fbc4cd09ba 0x256a41cc0b31072) (w 0x6a260ac19b182a 0x367c675407b80f6 0x153c2a883491a8e 0x245465bc5370b4e))) (w 0x256c1338c1512a2 0x675c19b000a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,9150346227178059522133),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,810728206269186100),(20,130868728892618215167950853),(27,9335169519913803677865),(33,963883583378350223),(43,126035128835749417312296977),(61,837764099563708551),(64,113260906021007),(67,5516966455386337729319392757530632),(72,114360954527884),(79,1270064574820999191),(80,11437553318590417379350),(90,19949194611137382822494212),(99,1270046982634954773),(112,38388006895679902000422967),(113,96716463925149483609071637),(117,1866192158128120523177374324523020),(140,28317776298909169624835092882556359134184931999748),(141,1139548159779283101),(142,138003474981060),(143,2941237),(146,837769598330101906),(155,5132063715993589362929527905755186),(156,10773348923201055662084),(157,10773348927599370608644),(164,810742502202318980),(165,1026915284316102788),(166,1026919682362613892),(169,2150190453584585897409895756611588),(176,10847144907794660253702),(177,10847144912193109417990),(182,819750800968704134),(183,1035927981531660455),(184,1035923583082487942),(185,1035927981531652230),(187,6491138615640223706682639711019045),(200,100067437764742),(201,1139536064345972893),(205,1139547600761561152),(207,95044010285572292697373479513977927820341090388877332),(209,981897982156251301),(211,886458763716739087169086742566),(212,102266259734690),(215,250093207855174734044971270217),(217,1375097154290240149638118644647751093339337484449635483348191016009734),(218,901327947572963502295234478148),(219,9372022476762879885494),(223,15973613741),(227,999920074428227738),(235,767611684168205080125381959686),(240,9335178513917307953314),(242,11806208974137992675345),(244,93702007797182400056147986),(246,8781474434586324025489),(264,1072180899449401205105204060198),(279,1144052860663316666),(282,8458391233818496763374942565244981),(284,11363464595622852853780),(288,310374740667027571220771672108735759196212),(293,11363649242107861958661),(299,1040432130981986466),(308,257522055762161382530610438152),(315,2843689419777230898003295289664039873333837844),(316,1720444882952626235),(318,77078356169952519932625053),(319,15237452002731508555814),(320,126035017979635242799349786),(325,1108009767241474203),(326,12986944728738600427593),(327,9335169494616445280343),(334,14020088505352482938909),(344,136902083346496),(345,869298643609600157),(349,8194861034739966328879498849067058),(355,139102986346669),(359,9298023808193998979227),(360,1135012671898681500),(362,9187586565073077551303),(371,38085074315869460290191404),(372,38085074311363111413989420),(373,106115691282594),(374,1148524020670759074),(375,1148557008100139191),(377,1720444882952806462),(380,1148522920622260386),(383,1148557009844887648),(394,15975173135897138167840),(405,887298196832829572),(406,963883583378350214),(407,950348591616016516),(408,124804368744580),(417,59488956659663841706005026728650768388),(418,247610980104290664207699984388),(419,11953940565911115702276),(426,1026937276964864197),(427,954875284611965060),(428,1026932878649892996),(429,1026937276964839556),(438,12027736546106405347334),(439,12027736550504854511622),(444,1035945575865450695),(445,981902380739747986),(446,1035941177416278150),(447,38219929798108381484187825459325804689),(455,2535556245424471096730552237522982),(462,31149669887231648398653689182141701081080587763718),(468,15053020595190753755202),(470,923326993851793540),(472,1148544912331382946),(473,932334193106534532),(475,37886648971121421084241755067770109993),(476,986377388634980484),(477,119860593524899),(480,1585320401457225760),(487,126034501605920164077404172),(490,15973589168),(502,95042366051621997725615246053171489049968469191311366),(507,2821381868600556069933601034117975079369638045),(511,1148557009710866622),(522,95042366040471625126349946863617632911843812228530196),(523,262472305868950137102397882384),(529,76472122161011960923267217),(540,1783494729120989230),(546,1135037413527748780),(551,1967626492090101650069814245589012),(554,115465033918161135642271766),(582,76473007717346079250292900),(584,257519336601526065335468851208),(589,9371954918370892693659),(606,262471398990104467994314973190),(608,9371972920119111884869),(609,59157704398011392666285937046048768028),(610,1139547060267884750),(616,2150175606465360032561456377667590),(625,1135030266232471708),(626,139102180974737),(635,3800421137435417001991),(666,1116946039740997705),(670,1416234810301584857626251977925713067604508692),(674,9408979024653011640521),(678,1139536614101786781),(688,129756131041456),(689,13208422760010325221414),(692,19647332212727234408218646),(695,130857387475110),(697,13208364209366676987945),(707,89767428043307229095829545),(711,227056332455986),(712,12987079838376689066064),(713,1531274456680013892),(714,3136189716049103593478),(715,124825428261900238379884582),(720,1639378441399468076),(721,1639370194458083372),(722,1639378441399271468),(733,1648386740299874350),(738,1648378493358686254),(739,13208332683068834390054),(749,305313447883199595760145497407112100508407763021873214),(750,1144045712428351662),(765,27808430166953311500271636),(779,136905774579798),(792,1148557009845280969),(793,14905446628856175190060),(798,1148553160883421371),(800,1071976571437711533),(829,140203706269886),(830,125355601207437),(832,1751936540138848260),(833,3481897),(834,1769950938648330244),(835,1787965337157812228),(836,1860020734655873062),(837,124824616366432827151122451),(838,1823994134176776196),(839,3318039),(840,1842008532686258180),(841,115460868882579),(842,15385147558008749203476),(843,29319919527918515348176916),(844,31133308234815862091358230),(845,562996686222671901),(846,38091501592240599280801997148212364096349361307654),(847,3547445),(848,4612100396326377136148),(849,99135754568056224505733137),(851,3350793),(852,3318029),(854,3481873),(855,3547409),(856,1751958533056086060),(857,262474118076930293647676858374),(858,124826092160020613624643610),(860,3252501),(861,3318037),(862,2435213424755130548228),(863,3252503),(864,6287759922768338584462920419164164),(865,139104060145843),(866,3350807),(867,114363102265489),(869,42374274431799492757339656540310282293),(870,3318043),(871,3350811),(872,2629917),(873,426024),(875,3318049),(876,1117001570380013670),(877,3252517),(879,3350821),(881,3252519),(882,139102986657980),(883,3350823),(886,2892073),(887,106390158035979087915786269),(889,3547433),(890,14352044320389790793794),(891,14499618272979467206722),(892,1783483730447679532),(893,1139541010336301218),(894,1819512527466643500),(895,1842030525603495980),(899,29319919505397767626555414),(900,38386973855493776128655380),(903,626473226449374387265144651796),(904,10957937972673969012774),(906,3137847),(909,3547447),(910,14942340130748496445506),(911,126035018123768025208995866),(912,16710631478),(913,8458666062551884109352313714712596),(914,257511175503540295367743766536),(915,756685010740740136),(921,3547457),(922,3187015),(923,37782916796576829731733536),(924,3252549),(925,886396201694690895436865437737),(927,3219821),(928,139103590695075),(929,2251609940124593074095894045409286),(930,1472738107891236910),(934,3449161),(935,3481929),(936,3514697),(938,218259904036963),(939,224307217989731),(940,14610298737421724516418),(941,216060880781411),(942,1878068121400131634),(943,1945622115810689074),(944,954875284611965063),(945,117110270566547),(946,267426484357436292723412115460),(948,12581143384562709635110),(949,122058542899357),(951,267426484283608800526548410404),(953,9335043396581631312034),(955,38388006895679902000398401),(957,2109625640725028670359478737354774),(959,462801633109047799366691617327194348625926),(960,3318111),(961,2576123542325499983154278962634772),(963,14315123785353289572356),(964,1026900988382969956),(965,900800198816596040),(970,3514721),(971,954843394345042004),(973,864771401797632064),(974,1134987379439861884),(975,1144034165945630846),(976,981902380337037398),(978,126034501659974905484714052),(979,3121509),(980,3481957),(983,2941225),(985,3449191),(986,3481959),(994,819735405523927094),(1000,1035908187637710950),(1003,1008926177124515936),(1004,1860053722890649650),(1005,881506399244266231986032812052),(1006,107598382910851808959569961),(1007,126034354072493372836585513),(1008,51177427936563469212387987540404125700),(1009,125909249663177),(1010,51177427936563469212387985891740778502),(1011,136354073264332),(1012,1040455772025577638),(1013,136902083149888),(1014,115759333124481663594061846),(1016,936843839980814476),(1017,130857253478605),(1021,3137877),(1022,1139548160584810669),(1048,421971238626495623837783361260723659489286),(1050,7748752081750438496603893685411872),(1052,30528771529030001079238661),(1054,954875284611965093),(1055,347130056084667141846233782391965592510505),(1056,1176501089039917271056484411686916),(1057,136904701657295),(1058,1139548160047718557),(1060,139101979811997),(1061,8486403092793753395252),(1062,140200686092433),(1064,136905171460322),(1066,9224493560170953719986),(1068,1878069770868924493),(1071,983027757818548728225922727940),(1072,4612235510912603635741),(1074,15385052987366054699085),(1076,31133566403654604560826376),(1077,38386863152510234679238678),(1082,19647258416744840498020384),(1090,96716463884617087231197205),(1096,1491011),(1097,120960574963781),(1105,2535563670948496279326200072478766),(1110,936861434247356561),(1111,96766755176529),(1119,255046176864326375480163336233),(1123,102762568938409255967694868),(1124,15938450802129557405769),(1132,136902083084340),(1137,262468981064678267941168398340),(1139,257520848017014461657402974216),(1140,112711754293393),(1141,15384967400829514850324),(1143,1148557009710989502),(1145,1720444883154198590),(1146,1139536614907093149),(1147,14021056788617746849869),(1148,129757741613093),(1150,136349240836228),(1152,77075957791451526288654493),(1153,1148557008569802909),(1154,9408979010357816631458),(1161,267426484283635819374929559620),(1170,29319919527907518755242016),(1178,309521885785499995704404811836),(1185,309521886043794948981476966473),(1191,881444743842984925567394422825),(1196,1400652473018236964),(1201,11363649245956354228265),(1203,1035941177416278159),(1205,12544240880419607224340),(1209,12618036868861838114889),(1210,12618036870511105556559),(1211,1139547059999383580),(1212,139102919516317),(1213,1720444885033271358),(1214,1540282755446382614),(1215,95118830051482),(1216,31060567259791251540050830394205915729809016954901),(1217,3416421),(1218,3383639),(1219,257519941138236355895284498440),(1220,3383607),(1221,3416445),(1222,936845491127427217),(1223,37783433354953239219109968),(1224,1416241617112322330874759680730320660143849476),(1225,13023973324872827199510),(1226,1387177408666705956),(1227,1013422079700615325),(1228,1396149973305188390),(1229,140204713017564),(1230,9371810785588281720979),(1231,1531274456680013844),(1232,3383679),(1233,314474552489432276284576596023),(1234,524328),(1235,68623971405938606922119857149657391145),(1236,688200),(1237,16644644948),(1238,786504),(1239,16644841544),(1240,3416349),(1241,140204712886460),(1242,2109625644956638041457145573326868),(1243,257522056684620194401478844436),(1244,28413151353713249686683668),(1245,3121473),(1246,29319919527919614859411478),(1247,311992929939422362203222278210),(1248,3137889),(1249,38387453493361538668937248),(1250,1544781406935744532),(1251,12148080680),(1252,1482792),(1253,1148544913472061602),(1254,3121461),(1255,2941271),(1256,14093884496543895789647),(1257,107598235323379625314820132),(1258,3416405),(1259,140204444541027),(1260,29319919527919614859722784),(1261,2892097),(1262,1445708813008764960),(1263,1391648023146627120),(1264,11400380605617169367072),(1265,3449173),(1266,140204713017532),(1267,14093884496543291547703),(1268,3137857),(1269,2629943),(1270,12080185396),(1271,8412616116498780954676),(1272,139103590645948),(1273,262470492037476332793191841836),(1274,139104999931965),(1275,1950091627557437476),(1276,118209647976595),(1277,76473782579654369976492117),(1278,3416373),(1279,1384502),(1280,139101979771037),(1281,51344007465684647342795976970734829586),(1282,29319587441471597968654365),(1283,25692699239112873404039188),(1284,25692699239113973116993556),(1285,1646678),(1286,704584),(1287,267426484283635825972804730948),(1288,257522057164249056065618214932),(1289,123314344747336099095494722),(1290,3514709),(1291,139102986403949),(1292,3383655),(1293,13171443699621292458022),(1294,38388006895683750760792096),(1295,9335052421375286984858),(1296,139104999669853),(1297,4685909893919564873760),(1298,9224371956933029240979),(1299,115465033918152339079282710),(1300,19647332235249081842450464),(1301,2810153),(1302,1391681012522254396),(1303,14020097521897922011165),(1304,38388006895667805359087654),(1305,136903425425460),(1306,16710549556),(1307,11437553318590417354790),(1308,38385793119740276106379296),(1309,107598235332395619655786537),(1310,12544348975607361216585),(1311,11400556238304780271652),(1312,9408947493957323702462),(1313,9371954913422083604622),(1314,37783433305389451108974621),(1315,1387154318989631508),(1316,274854729019115366590001463342),(1317,21103746043025664075431042373938323519),(1318,3449175),(1319,314474552120465865215484370999),(1320,1724930340168548422),(1321,2892105),(1322,257520848017045989606123896840),(1323,257520848090832965900962103304),(1324,114362699776071),(1325,1148557009711120606),(1326,38387896201690914952200230),(1327,1396163717401862163),(1328,1531277205727518788),(1329,1139514621721690274),(1330,3449129),(1331,38388006895683748747452445),(1332,1589839396126556220),(1333,37783433305410893599178784),(1334,1387141674270367780),(1335,2150183033198643116711202311913476),(1336,13134635782615975370788),(1337,12618144956902162448454),(1338,139103590383780),(1339,12987079838376621506589),(1340,1139536614974398660),(1341,1396149973036736550),(1342,1139514621251829917),(1343,15237573608719084118071),(1344,38387896215219308503482400),(1345,9371945894127059976334),(1346,2695479),(1347,13023869716791220797448),(1348,314474552489432276285918773270),(1349,3514711),(1350,15827743311141397766173),(1351,89464348029142593159110694),(1352,11437553318590417379366),(1353,12544222866021097578525),(1354,1711437685778513980),(1355,107598124629397786098835497),(1356,1589806406750928928),(1357,29319919527907518889558048),(1358,1531274456545656883),(1359,16710631476),(1360,1540282755446382662),(1361,19647332235247982129479712),(1362,19647332235247982129446932),(1363,314470321470415540720478142508),(1364,37783433305411993916112928),(1365,38386973855493775927328800),(1366,267426484283635801780595769380),(1367,1148555905367113890),(1368,28412966863738020437475350),(1369,130855776870576),(1370,1031448573240713380),(1371,10957834394281592782856),(1372,257515709381291302889053274120),(1373,12544240884268099321929),(1374,12618144960200965808201),(1375,7748194942241065255946334895611948),(1376,15385147574503101579341),(1377,886458763938104537795170590758),(1378,37783433354950489835978772),(1379,851279847053607069),(1380,1711436584052219964),(1381,15385147558010427047996),(1382,1148538865957093533),(1383,139103590695076),(1384,32947139744644019507281964),(1385,15384967400829044949012),(1386,15827774833589406449732),(1387,13171443665532405186568),(1388,257517220870620737397615394824),(1389,1878051627853185044),(1390,1531332180906229780),(1391,1720444882952634419),(1392,12544222866021097775172),(1393,26297162157928486757777430),(1394,1148553160883396798),(1395,309517654545131344502293340220),(1396,1148557009711120574),(1397,12618144956902162473030),(1398,1396146124611698710),(1399,1031448573777313925),(1400,38388006873149807557795872),(1401,89464237222577360865640456),(1402,120958896808083),(1403,1711436584052031539),(1404,9371909852130196578344),(1405,115460667580563),(1406,4990064567660894311008860789604486),(1407,1445708812874547232),(1408,29319845686888028522807328),(1409,38386973832974677473402909),(1410,2535603289261842402432283144724521),(1411,9076870067985174544455),(1412,120960977436829),(1413,936835043887792261),(1414,1148553160883462334),(1415,13134568226422339821604),(1416,38387195256937462955900969),(1417,4612235505416387600413),(1418,38387232159450403762200638),(1419,124825649627337670324174870),(1420,12544348967910376710164),(1421,114361021882513),(1422,37782326446705681365180436),(1423,1616862093402554430),(1424,1121523316177813670),(1425,990895283725639825),(1426,3468402264857574031380),(1427,257522056684620191652565516308),(1428,257522661627167870579594543126),(1429,272378244514514778272773226518),(1430,841868142126996347231526092820),(1431,990895283725705373),(1432,139100838273117),(1433,886468435123296017398301794342),(1434,257517825333530543611818606599),(1435,31133234447846165530722324),(1436,139104999022653),(1437,240186060320566857405875593236),(1438,9224227824150620029085),(1439,120958897053853),(1440,139105000005820),(1441,140204511650014),(1442,99135754491495030840434705),(1443,2109625640725028683870277619466262),(1444,122058542801041),(1445,9150521906049991196817),(1446,14020088513048594579485),(1447,1148555360443285615),(1448,262470492295739760873408970758),(1449,123706870472844),(1450,990895283188768901),(1451,9408956492909435797708),(1452,1116971876787560489),(1453,1148544911525945506),(1454,1139516821281816738),(1455,12544348966810663952413),(1456,1108016365720871110),(1457,1720444885033402430),(1458,9408947485158747242658),(1459,93701159967618915289718806),(1460,1130533264211607716),(1461,9408947485157673500834),(1462,139102986404027),(1463,108202698242201285109932073),(1464,9408979024651333779644),(1465,136354408882380),(1466,881489780646695549698407440452),(1467,1396183508611162150),(1468,11437229051169969717255),(1469,122060555919507),(1470,140200686092464),(1471,208924121587772),(1472,68916889244808477935108253),(1473,208915598762076),(1474,1711436584052031547),(1475,1711436584052023325),(1476,115464222261428487545389103),(1477,140201625723056),(1478,1720444882952527919),(1479,1148557008100319415),(1480,37480722203628425615786028),(1481,37480722203630075017445425),(1482,37480722217145821701881905),(1483,14094708658021262041135),(1484,42038944987389045156831052044326584340),(1485,262470492148165809933201719312),(1486,60819442677358917841001258359103873065),(1487,16710983744),(1488,140204712902839),(1489,3991977687542609296293890848450006720660520964),(1490,11437229051170506792998),(1491,114859759342597481028755488),(1492,1711436584052072507),(1493,1148547662855405744),(1494,13208337187768711176199),(1495,6247705145133200958469876819853316),(1496,107598235323386768985858053),(1497,108202919607636520111628361),(1498,267426484283635822124312633364),(1499,140203236393136),(1500,13134568226422474448964),(1501,980480551227314684194674253890),(1502,59155777727555370786110820945139933205),(1503,1639370194458026028),(1504,968378385771675814),(1505,1139531664621740196),(1506,37480722140567033904218156),(1507,210015244607582),(1508,519972560299795235629690440237428496515116),(1509,215426352508430627962171342855),(1510,140203236507838),(1511,13135104156977221902372),(1512,139104999932013),(1513,115465402853049207104331808),(1514,99135754568059523376398344),(1515,108312969494662),(1516,10920940888539839766533),(1517,1026940575633997924),(1518,1148555359436914878),(1519,1720480069539807326),(1520,139101979844796),(1521,1783486482179801134),(1522,14093884496543492988990),(1523,135802303979684),(1524,1720444884026400827),(1525,140204712624301),(1526,140204712566957),(1527,113811265822860),(1528,127008023109777),(1529,15237433991081509568534),(1530,77078097798422107887255709),(1531,269902968788186869195566759980),(1532,33551602663459632861003820),(1533,14905446628855839596585),(1534,1108012517094252719),(1535,257520848090887012944982867976),(1536,38387896201692564689485856),(1537,1950094376940568608),(1538,1531274456948449348),(1539,1589840494832894014),(1540,38387453479834795660148768),(1541,1139547059999326365),(1542,1139540462862303419),(1543,31133566412661804285370376),(1544,995412079304810661),(1545,140204712976559),(1546,42041825317337358327265953114128818240),(1547,106115624304785),(1548,71335072983983906331623621),(1549,3791270980257251462960290220463081835398078470),(1550,257522057164172478927826354196),(1551,76473634929162033890295970),(1552,1720480069539577939),(1553,136354073288905),(1554,13892722828),(1555,139103590383803),(1556,9335178503470605254818),(1557,38388006895683750760775712),(1558,12618036865013211799574),(1559,8412697195593711812805),(1560,140204444541150),(1561,9408947493957592137926),(1562,2941239),(1563,1148553159809269922),(1564,122408425186410819356295234),(1565,4685896367176019271718),(1566,255046176679795867854066466838),(1567,1535794549719973938),(1568,1400689310483333182),(1569,2150098845719447346883892655210500),(1570,1032519071119906817084119228484),(1571,12987070831177568526368),(1572,12987070831177568362525),(1573,106115355779234),(1574,19647332235249081641074710),(1575,120409140994188),(1576,74357461319984127709347974),(1577,13023869716791220813832),(1578,38386973832974677137661972),(1579,29319919527918515347783700),(1580,15385021453372368724036),(1581,38387896273767753061204000),(1582,1720444885033402462),(1583,9408947493956048142481),(1584,990904630581108881),(1585,140204712829133),(1586,140204511772847),(1587,96766755176583),(1588,871608923411475773052359835680),(1589,140204713124047),(1590,12101960372664677203976),(1591,32946918275626545650696196),(1592,257522057164280582913217036324),(1593,11437445232199360462895),(1594,11437445226701466550279),(1595,12102005474083973177412),(1596,1765480330611507246),(1597,1148539965468762310),(1598,1148554810150936802),(1599,14020088513050138124341),(1600,12986944728737324990481),(1601,11806353092076257116189),(1602,9408979019151762096290),(1603,127007486165158),(1604,139105000005852),(1605,139103590645979),(1606,125908041703600),(1607,13135149190774271000644),(1608,139102986404013),(1609,37782510954696409440813088),(1610,104465349951633),(1611,980480550969046753614878007362),(1612,309514329740872988338164072470),(1613,9335178527112722612397),(1614,120960977641668),(1615,125909249466541),(1616,31133566520768538924982345),(1617,129757876101284),(1618,41377231539963244217536649451486584872),(1619,129757876101316),(1620,841875700496408561572702232658),(1621,12618036868861838041110),(1622,136905171460325),(1623,314470019275912684101796749334),(1624,1148557009912316094),(1625,144297005627761391776149135434725418500132),(1626,15200585535083281694728),(1627,626472621802645722990141407400),(1628,12544240884268099248148),(1629,4612122917624860639254),(1630,1396163716931960851),(1631,6004316231099598000573751083728900),(1632,1387141674270367764),(1633,123709822853201),(1634,103670074941846170930438166),(1635,12986944728738600329245),(1636,1535760461839351828),(1637,17114579119),(1638,15237582615368918777926),(1639,123709958094993),(1640,9076870067985174880457),(1641,1148544913740783817),(1642,123708951216303),(1643,96216999379084),(1644,140202833731774),(1645,11363577191111095369757),(1646,8449626707038980866180),(1647,1139540462862344349),(1648,140204712960220),(1649,1031445275242807429),(1650,140203706294462),(1651,17114456254),(1652,9335178530960543547549),(1653,42041825317337358327265945417413099584),(1654,1148557008569901229),(1655,140204712624221),(1656,67),(1657,59157542458167219491669574446014414916),(1658,140204713099439),(1659,1148555359436914863),(1660,36875853429412795251048468),(1661,129756130836625),(1662,11806353092076256960529),(1663,14093884498192558989367),(1664,15680200877151237996552),(1665,15385134050509878386741),(1666,136900472537128),(1667,76472380410940788137238660),(1668,71637304344289428509073540),(1669,140204444541154),(1670,126035018141776923609833493),(1671,140204444541157),(1672,1441256895997812796),(1673,1062975421308969141),(1674,9335178530961617600693),(1675,314467903397401868480129982505),(1676,115457101809195093984813111),(1677,1071986467646464175),(1678,127008962543780),(1679,25692699239116721896177684),(1680,71939794157203906228519044),(1681,11437553318590417354774),(1682,2695489),(1683,98967322140813),(1684,215421516141055859897210675204),(1685,140204712960188),(1686,986403779061719187),(1687,140200014921894),(1688,11806479192865823432736),(1689,123709957972125),(1690,981901280825409620),(1691,9408654726442077364369),(1692,1013422626637562001),(1693,3456759802610970310560007358970267057571020804),(1694,76473265994280557752893597),(1695,140203236565190),(1696,59489605699247644798192750719882567717),(1697,140203236311206),(1698,2576128490155799620174094440783916),(1699,887308094182588581),(1700,71335072983966311997833381),(1701,8707894651363075195048),(1702,1139536614571540648),(1703,38388006954232195318456352),(1704,76473265944715673285705885),(1705,15089819494550180372486),(1706,15385147560759206117436),(1707,117110136324243),(1708,8191336267255731339399),(1709,252563344724350999821138575364),(1710,9335178522162974015650),(1711,14020088513049064382509),(1712,14020088513049064284205),(1713,1744982),(1714,15385147558008279416877),(1715,12027736547755672788998),(1716,14093884489946423287870),(1717,37783433305411992103944221),(1718,2576128491667288936085707345477676),(1719,107598235323386772274618404),(1720,13135149190774271000612),(1721,123706870472846),(1722,140204712763580),(1723,1950094376940568624),(1724,139103724937380),(1725,1148557009174192318),(1726,140204712976574),(1727,4686022490505305563183),(1728,15237506058024618049574),(1729,14093884496544365551703),(1730,14093884498193632993367),(1731,12544348973408069525524),(1732,12986944727637813633041),(1733,127007553347760),(1734,124809335447748),(1735,16710811732),(1736,252559716987521837668862312452),(1737,262463237744553761983627837444),(1738,3813600310836138461948333715317828014259191812),(1739,144294679032498808326202026140991415001134),(1740,51177306242105847302383458256748167174),(1741,1148557009912447198),(1742,136905774579814),(1743,76473819473170012367823041),(1744,262470492037476332790507159556),(1745,9150648037080221450441),(1746,122105418783589787157012521),(1747,1000352269719158943043713048608),(1748,99135754568063921825587268),(1749,1072180899670766655730818007062),(1750,76473265962750964663812252),(1751,11363649242107862130708),(1752,562997787881807901),(1753,130306893258909),(1754,116010960257179),(1755,619028357324096065915231420573),(1756,19949194611138482535448580),(1757,119687567288493311217205314),(1758,9150598491436066767005),(1761,1022421581635739802),(1762,9076870067985173766183),(1763,107598124516805045628854313),(1764,4990062091780815668180820811907206),(1765,140204511649982),(1766,8707894651364618895560),(1767,89464348029142593159110664),(1768,1108016365720846471),(1769,11437445230550093045801),(1770,2150158273491163044391432973639684),(1771,1040435979809603750),(1772,129757741858853),(1773,89464348029149190027550728),(1774,8707894651362471149736),(1775,12617996332616565317651),(1776,122059146903687),(1777,122058542735495),(1778,107598235323386772274356229),(1779,462799306899207946952516221462738133770261),(1780,1108012517094113391),(1781,124833028428544996094173222),(1783,15089914069593136472110),(1784,124826276812127629019258942),(1785,97020982960991158001016894),(1786,17613609726801645310645872814238875652),(1787,1711436585126060123),(1788,99135754586074471910154310),(1789,12986944723789992796192),(1790,1441256888481579040),(1791,14905541226988472623148),(1792,15385147574503235821645),(1793,8781690634857772146854),(1794,1022569908321486752808014635049),(1795,103364630364253),(1796,119989097627488584571437060),(1797,119687567144360528807575596),(1798,881516070503235680685217357860),(1799,102770058298488782395449373),(1800,130881604994736979389620253),(1801,119989023840511190087385094),(1802,122105418945716624359235621),(1804,12839492374438441771036),(1805,120960977182860),(1806,140202833838225),(1807,1860056473280561246),(1808,6004321182859828938078344638955526),(1809,846840451219166216171825692679),(1810,14093884496544365289527),(1811,104466155282574),(1812,11806208974138462560295),(1813,2150190460839210870385628521054212),(1814,11363649248705133256724),(1815,14905446623357811671084),(1816,2150158273491421285300415744196626),(1818,10920940892388331790341),(1820,14020088496555383365692),(1821,14610298719827592028177),(1822,11363487112520941248532),(1823,8276168942867201469388755357417534),(1824,243207025469734916),(1826,108862792409223),(1827,2150183035919168982243682177048642),(1828,140202632208552),(1829,119688268305299409180672066),(1830,3300654586388159914529773949965984495220867076),(1831,243207025671061508),(1832,567607605098280528745254893184366885879814),(1833,119687567306487366009823269),(1834,1711436585126035507),(1835,479134189942255160094390920534492130099204),(1836,140204712976577),(1837,127004733988935),(1841,940944446718610369150523506732),(1842,140203236565158),(1843,99135754523020228232028167),(1844,108202919607636518030991401),(1846,10921269719486788083750),(1848,127005875363985),(1849,17614319630945720442027993338986151940),(1850,1035947774888738918),(1851,15385039471619370270793),(1853,29319845686888028388589600),(1854,99135754491495030974504967),(1855,981897982156013608),(1856,9408965512753543741602),(1857,9408979010356071800994),(1858,13134568226422474448932),(1859,1148522920823586978),(1860,882795697455374469),(1861,14020088505352482988085),(1862,114859316620739711664037924),(1863,589385676195812714953657517110199597547526),(1864,14905446628856040955950),(1865,6198808639032118452264),(1866,9408979019701920637090),(1867,12617964804669790674951),(1868,13134550211474074664996),(1869,140203706269871),(1870,77078356178959722744291490),(1871,9335115471767049879709),(1872,9408979010358152175778),(1873,96768768483468),(1877,9335043388883439165585),(1878,105015642783906),(1880,1148540514217754688),(1881,126035128804232467466305562),(1883,9408979012007419617442),(1884,11363649248705133297709),(1886,9408979010358152020125),(1889,1648378493358686271),(1891,126034354081518715711144013),(1892,123709958095055),(1893,8191178623127905386653),(1894,37782068178780599597047837),(1895,11601795565991746268765098377302270588044626427924),(1896,9150584972940603277469),(1897,869299194305134754),(1898,31133566489237843035340822),(1899,13245226163519336554518),(1900,6896645737863001528881140137107538),(1901,4624835079179773564950567679475732),(1902,1108012517094187174),(1903,1117016417478754461),(1904,114362698752069),(1905,1117016417613070540),(1907,140204377366732),(1908,11601851327383812146434593929569811170960137666566),(1909,38386973832974677137874966),(1910,31133566511758590756855830),(1911,122057670385806),(1912,38386973832974677137858589),(1913,1117015867253227593),(1914,215421516141055864845348560917),(1915,2150175607069896720337864199553028),(1916,1117015858729361481),(1918,257522661221316971963724513287),(1919,102266125434927),(1920,1416241617112281756156566641793189840205094933),(1921,37726193094674034116331834788630563544042649567236),(1922,255044968012293734397450125334),(1923,14093884496541143916583),(1927,1117023562760503398),(1929,140202632241309),(1930,631425893818114609917518667938),(1931,9408978983966718836893),(1932,9408979023550211178653),(1933,1384500),(1934,15827761329388399509577),(1937,125907840344228),(1938,140204511649887),(1939,1148522920219582626),(1940,267426484283635825972804730953),(1941,1108012517094318255),(1942,77078245480453940586471476),(1943,1117016417545978013),(1944,30528513261087326856183813),(1947,1540340480276619346),(1949,29319587441478195374104605),(1950,17614096576439607659686152916426702852),(1953,21103746035594396545697033529974014005),(1954,555392499129436203248796644688209918836798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c9401e80bb0739 0x2c454984b31606 0x36fe24987e69607 0x2d744f289b307ba) (w 0x23bc6bd83ff0bae 0x33b64318ced05da 0x14dc2d388491b99 0xe040cf80b11056)) (q (w 0x111c676896f19d6 0x221c4ad8cf10c86 0x230413388a5000a 0x66c60a895104be) (w 0x2c0e2178b02833f 0x351c1ab82c117c1 0x169c2a78551005e 0x26b41c08ceb8a6e))) (q (q (w 0x30544a8819f19db 0x99c002895b088e 0x36dc2f5419f8336 0x16bc61185cb05d6) (w 0xb0c4ad8863122a 0x20ac26e84cd0fce 0x10bc098821b140a 0x197429a8c158336)) (q (w 0x281441582c30cb6 0x67c30185fd085e 0x4c412f88c10436 0x144438267114a) (w 0x46c41545358336 0x25144d689b70162 0x14443842f0a6a 0x99c452819f0bfa)))) (q (q (q (w 0x2114415411b8336 0x221c67884ef1606 0x18644b785fd000a 0x99c452895b033e) (w 0x46c4a8825f1182 0x46c4a88ced0336 0x99c4ad8005088e 0x554558411b8336)) (q (w 0x2c9c41c419f817a 0x176a29ac0b30682 0x354c6ad83a3074e 0x18341fb43a78166) (w 0x196c32e8c150c06 0x21246cf82c3088e 0x25440988a051056 0x2694118826f196e))) (q (q (w 0x10bc12f88c10436 0x26b40cd895b122a 0x15f4675895087ef 0x176e1c0826f134a) (w 0x176a422c57d12a1 0xfdc0cd84470462 0x46e0cd895b0236 0xd2e1a581470aa5)) (q (w 0x46c1fbc2671149 0x10642f6411b8336 0x18dc62583490346 0x309c30285510a9e) (w 0x35ea0d1c5a71682 0x258408d45d78bae 0x2ac4c8411b8336 0x55c3c184f717b2))))) (q (q (q (q (w 0x229446085870436 0x221c217826704be 0x68c4a88961000a 0x312a2edc91510c6) (w 0x218c5be8ee71e26 0x1ed46f283429323 0x1c4c38b89830d06 0x2c0e10d81310a66)) (q (w 0x281441588491321 0x2304098821b135a 0x10bc133825f114a 0x25444b08005110e) (w 0x25bc48a88630346 0x68c4a845db8bb6 0x176c4d288630af2 0x176e0cd89150236))) (q (q (w 0x1c3450a8a931359 0x97c460821b047a 0x20ac14880b1085e 0x176c15e88a50586) (w 0x31438f45db8336 0xea4389897f09e6 0x2c5453d882b0aaa 0x2c46a98333066a)) (q (w 0x267c22682d705d6 0x128430286250642 0x309c4f88b411896 0x1e8c4a789510b4e) (w 0x86c4d384f70ece 0x10bc12f88c102ae 0x15ec431896106c6 0x20540288c0e8e3f)))) (q (q (q (w 0x18d45a0884d12a2 0x230417a832103de 0x1c7c4b7836304be 0x176c08d8cf1134a) (w 0xfde0cd83f70336 0x118c4b784e71995 0x8f43828985134e 0x15ec12f88c10436)) (q (w 0x22940588363085e 0xaf45ae882b134a 0x46c1fb82910586 0x46e0cd88630bb6) (w 0x260c2288b310fb5 0x175a15ec9fd13aa 0xbb65ae82c105da 0x18c3f3841b1695))) (q (q (w 0x3e407d80d1019a 0x1dc46d5876687ef 0xbac769441b88a2 0x176e2be89b68baf) (w 0x1c7e2f285cd16b9 0x260c55d84a116e9 0x312a4c8c33913aa 0xdc46434a05984e)) (q (w 0x23ac2a08242982b 0x321e3be87750d3e 0x46e08d819b11b5 0x29ca0cdc34914f1) (w 0xdc460f4a799c7e 0x218c31b86530fce 0x19842668da28ca7 0x18e4266865c996f)))))) (q (q (q (q (q (w 0x17342e581a90fce 0x194a675ca0110c6 0x1dc58546538bfa 0x77410b83a106b6) (w 0x1f9c2f58c1506e2 0x194c32e84cd1846 0xc1c22385af19d6 0x20ac5008cb71402)) (q (w 0x22944d6811b1de2 0x18c44b74217890a 0x85e10b848506b7 0x17342e583bb0351) (w 0x181431b863910a2 0x1e7a1b8c5ad0b5e 0x1dca329c5c90b96 0x1974302863917fa))) (q (q (w 0x1e7e17d81a88ee7 0x27946be8c130b5e 0x54413c86fc996f 0x200c548823b1d72) (w 0x1df4545871b0d3e 0x1a342fd83a714e6 0x67c16f81311072 0x2ec217821b09de)) (q (w 0xdc432e42799dd6 0x9e41d3c4a10cc2 0x9944588cb71232 0x211c4708895135a) (w 0x46c10b89151222 0x12144a842178ab2 0x1792675c2171073 0x95a676c5af0376)))) (q (q (q (w 0x20ac12bca7d0596 0x351e431811b1de2 0x10a458dc2071635 0xb7c5518113102a) (w 0x20ac4608a7d0436 0x25bc4d68ef11a8e 0x218c45281310c62 0x20e4148811b090a)) (q (w 0xa0c743483999d6 0x211c2e48d7d19da 0x29cc3a1866c99d7 0x12bc25189851342) (w 0x13bc13c8705033e 0x86c16f89ad0476 0x33ac48c82651162 0x243409882170522))) (q (q (w 0x245448888e1112a 0x156408d842f1072 0x9e61ae8ccc842f 0x3ec068806b0fcd) (w 0x268453c474381f2 0x8fc3488705130a 0x2ec10d842f1e62 0x20e627782df10d6)) (q (w 0x1792470c5cb19a1 0x14d43b24a7983ba 0x333624289188a6b 0x22c409885790a69) (w 0x1284242890d121e 0x18d44f2865d0b32 0x85c2178265199a 0x393c228453593da))))) (q (q (q (q (w 0x261450a8e2312fa 0x1eb43d187ab0de6 0x374a666c42f09de 0xb7c2bc8cd19606) (w 0x1214486890f1162 0x85c08d826519d7 0x92451a45358a6a 0x14d629a89ec9a8f)) (q (w 0x29f416585d11909 0x367e2bc8e849af7 0x12bc2518e2b14e5 0x10bc3d18ccd130a) (w 0x178a666c0ab0166 0x388c35e4da38ba6 0xd0410f89850d06 0x284467c87050e16))) (q (q (w 0x13bc21782431732 0x29e26d5ccf10262 0x121448741e783ce 0x3cec78c881e94f3) (w 0x211c48c88b10c26 0x26b408d842f090a 0x36dc675811a9b6f 0x14d629a821704ca)) (q (w 0x28e418989e915bd 0x14d44f64ceb85be 0x173c6df86788a6b 0x16bc2d68c8505f2) (w 0x18d443189e50cba 0x3b9c5d04db78c3a 0x36fe4158a011743 0x2cc42284dc18542)))) (q (q (q (w 0x1c343d48a151b3e 0x10bc6e082430e16 0x36fa598c1310236 0x256c4528b310162) (w 0x2cc629a8951042e 0x35ec41580b11675 0x218c2178b310522 0x14d445289510262)) (q (w 0xbfe29a896f05fe 0x128c3d48b911b3d 0x87c11f85fb0e16 0xd0414f82931c9a) (w 0x14cc0988a11067e 0x285c6cf4b318af2 0x1c2c2fd87a90942 0x2cc46d582430be6))) (q (q (w 0x1dd43d88bad12ea 0x10bc15e8b990dd6 0x14cc2bc81310c86 0x29ca15ec4ef0236) (w 0x393c01e8bad139e 0x3bc7568102939f 0x205403b808f00c2 0x1f9c4e789bd0226)) (q (w 0x166433084cd1846 0x2cc6668bbd1b3e 0x3bc44158a01057a 0x258408d842f09de) (w 0x4c448a886311f6 0x26b412485330af2 0x11442518b90857b 0x27f44ea89830fb6))))))) (q (q (q (q (q (q (w 0x25d401e8b310dd6 0x284419f864314e6 0x15e4299842f0262 0x1a0250bc11b053e) (w 0x8fc3e18bad043e 0x1de434f87230f6a 0x15e4098877d0eea 0x44c02947238a66)) (q (w 0x2e543538ddb0632 0x367c3168a131722 0x1ea43958cf90bf6 0x1c2c4fe821f0d06) (w 0x285c01e82430d7a 0x190c3918a7312ea 0x4c4508833f0682 0x46c2bc8533085e))) (q (q (w 0x2a9c6578b908d4f 0x90c71e87db0526 0x1dd4251869f1306 0x1a9c4be8b250efa) (w 0x190c2178a11067e 0x14cc2bc81310236 0x101c58d46a789de 0x1e3c089851f102a)) (q (w 0x25f42258985137a 0x33344e78a7d1476 0x3bc4353882b0166 0x258408d842f09de) (w 0x15e4098886311f6 0xbfc15e89ad0a66 0x254410b895b0492 0x3c0a15ec535114a)))) (q (q (q (w 0x17ec19f87050946 0x10bc7988a09047e 0x28fc75c42ff8436 0xbfc0598d3b03ee) (w 0x2c0c27b8cbd135a 0xaf4460821b02ae 0x25444ad81310af2 0x14d44b088fb114a)) (q (w 0x85e08d842f042e 0xe7c15ec1b90bd9 0x14dc6538ddd0aa2 0xbfe29b8ca71832) (w 0x17f42ff8d4b1681 0xb6408c439f8b4e 0x1c6c6e98c73197a 0x17ec3b8812b025e))) (q (q (w 0x55c10d842f08a2 0x27946328a7c8a6b 0x395a353c5a70c6a 0x13bc38c8f450f2a) (w 0x1a9c48c82df1522 0x14d405980ab1aa6 0x55c79d84f7103e 0x211c48788b10436)) (q (w 0x22444d684851222 0x14e408d842f04ca 0x169c6a682ff0942 0x27b410b839f088e) (w 0x87c1e28e2a8e47 0x3ac4dc844f0912 0x3c8c19984e11a3e 0x4bc4ad81110aae))))) (q (q (q (q (w 0xa44318882b0252 0x27946bd870f0942 0x10bc223863519c2 0x218c47d89610b4e) (w 0x3ae14785150236 0x308c6ee82bd0aa1 0x198432d84cd0c0a 0x3ab412c42bd8b4e)) (q (w 0x37740f385ff0c1a 0x20ac15e82cb14fa 0x3ac4b78ef103cf 0x229443185a70236) (w 0x37740dc855081d7 0x3ac05881e68373 0x229443185a7135a 0x3ae10b8723122a))) (q (q (w 0x13346118da30fcd 0x37743028c8909ba 0x169c15e82cb14fa 0x3cec4d641e790c6) (w 0x3ac46081e71056 0x245410b811b085e 0x197a075c723114a 0x1d9a0f3c637099a)) (q (w 0x396a10bc5bd1c3e 0x341444342bd829e 0x28544c040eb81d6 0x8d41b187ab0e96) (w 0x257c4b484c1129e 0x33c41c0842f12aa 0x199c16d8aa6878b 0x4c43b7444f8cd6)))) (q (q (q (w 0x128429a894a8e47 0x319453e865d196e 0x18d43098f3b104e 0x253442b89551172) (w 0x46c448842f0bb6 0x1c8e2be87228edf 0x1f6e42b8cb712a9 0x16641b88a210e45)) (q (w 0x28043298850903f 0x196c41786050c6e 0x10bc3ed881f13ca 0xf123edc76f0162) (w 0x10bc2be872319de 0x243e17d8e86908f 0x252c309857b107e 0x211c42b89551172))) (q (q (w 0x1dbc21785990b5e 0x25542be83c4908f 0x1dbc3ed884713ca 0x306c10d88bc878b) (w 0x28546d48e670476 0x1eb43d5874b0d3e 0x4c419c854b0fbe 0x1f6e448842f0afa)) (q (w 0x215c4aa8f19104d 0x31c42fb823a908f 0x1a443b88a130d3e 0x1d2c6d48e671836) (w 0xce43ed87df0b12 0x2244217857d0262 0x211a3edc0ab0166 0xa443ed89550c26)))))) (q (q (q (q (q (w 0xf161e2876f0162 0x189455d821710a1 0x198432d84a10c0a 0x36a455f4217903e) (w 0x163c3a8862512e6 0x1eac32e89851342 0x1c8c2a584a10f46 0x15f408d84ef085e)) (q (w 0x279a3b7c3390262 0x22ec3b3881f9342 0x12843128ca11576 0x1dbc2cc86610cb6) (w 0x1f6c119829f042e 0x13bc217857d136e 0xe744cf42178236 0x5446ca4233885e))) (q (q (w 0x26144d08a370cda 0x6cc3b887670e36 0xf9411980b31aa6 0x197425084cd17b6) (w 0xb7c4a6855906e2 0x10bc277821b033e 0x2ec77888271402 0x345a0d9c11b1dd6)) (q (w 0x210c5ed423386c6 0x6cc32d81e70c0a 0x209c50082331296 0x3bc444882171172) (w 0x26da0d9c11b078a 0x85e217857d0fb6 0x78c3c78279008d 0x294081851f0f12)))) (q (q (q (w 0x17ac076805b080e 0x204403a8207011a 0xa442778a9b0226 0x26021b8c85714fa) (w 0x27543a7831102fa 0x1df43ba87790e66 0x3d141af8a3714e6 0x354c16f844b1426)) (q (w 0x3bac05d823307da 0x10bc277821b033e 0x1834305837082fb 0x252c2e6817d10a2) (w 0x209c16f823314fa 0x85c4a688571172 0xf1477881b30522 0x5f6448811b085e))) (q (q (w 0x25cc50789d7113d 0x16bc3ba84a11e5a 0x2794622865d0b32 0x6ce21786350c26) (w 0x28dc2de814f0add 0x29cc56f866d06ba 0x1d9c38d89851342 0x85e16f84ef0ee2)) (q (w 0x227c10b83a71575 0x10bc0d988a90482 0x27bc44e85150236 0xd7448941b38702) (w 0x17946a184070b32 0x6a40ef81e30bd6 0x35f42988ced0506 0x3b52120cd0b0b92))))) (q (q (q (q (w 0x32cc2598edb1dea 0x10bc44f83b702ae 0x15f444688a11122 0x2b5c6794371913a) (w 0x15bc3028531029e 0x261c2e6835d10a2 0x206400e813314fa 0x2ec5968ee91a52)) (q (w 0x13bc7758217017a 0x6cc1b882411152 0x22744f7888d0afa 0x22440be88371142) (w 0xe0408d842f04ca 0x1284391417d81d6 0x18d44f2865d0b32 0xdc624189488367))) (q (q (w 0x172c2b583f30bc5 0x31c43eb85990a62 0x15f425084cd0e46 0x290a1d3c3390262) (w 0x6a41fe8edd03c6 0x18dc31c85af0fae 0x19743308c1f0c0a 0x6cc22e8615074e)) (q (w 0x2c44128a0110a6 0x24fc217857d136e 0xdc445b82df19a2 0x10bc08d857d0366) (w 0x24fa0d9c2650906 0x214c4a486cb0482 0x5f40d984830672 0x3b72120c0eb0afa)))) (q (q (q (w 0x1ea430a8a970a62 0xd0c0a7870b127e 0x86c5488a7d0476 0x4c442988b7104a) (w 0x1f7c3d886eb0e26 0x904241857d0522 0xce405880b30366 0x46c217857d136e)) (q (w 0x6ce075817d04ca 0x5f40d984831279 0x6cc241889a8367 0x2f8441e417d82fa) (w 0x2d04302854f0aa2 0x1d466b41b38b4e 0x2a6c08988130483 0x1a9c4af84ef05be))) (q (q (w 0x3cec4148a7d01e6 0x46c217885b1176 0x1af21d3c2910942 0xccc10f821b1cce) (w 0x1a7c3a78557047a 0x1dc43b68129025e 0x10bc228870f166e 0x1a9c40d43b78af6)) (q (w 0x8ea1e2c83b118a 0x14c40948565023e 0x2e721f6c54f0aae 0x1c6c4c28a1912ea) (w 0xccc22687710ece 0x13dc6a987d507da 0x10bc1e2821b02ae 0x224414884a10b4e)))))))) (q (q (q (q (q (q (q (w 0x90440443c58162 0x206c0898a7d01e6 0xf141198aab1076 0x15ec1b183b70162) (w 0x10bc1328891074e 0xa4425085a70236 0x111c1c081b30caa 0x25244d387668483)) (q (w 0xccc41286a7089a 0x55c29a83ed0162 0x22dc2bd83630436 0x120c4298941127e) (w 0x10bc12082651122 0xbfc25085390236 0xa441cf85a71a9a 0x90622383810366))) (q (q (w 0x1eda1d3cead0215 0x39a4203833315aa 0x7042de85ed0aae 0x1a9c1668ced0376) (w 0x8cc454883f0506 0x351c44684831136 0x20dc44f884b0af6 0xe7c17f81b30482)) (q (w 0x111c0be85a71a9a 0xe0408d8307085e 0x18dc73f417d81d6 0x306c25083e50cba) (w 0x3bac10b80bd1576 0x220c5008cb71116 0x205c19c88731066 0x21bc08d842f1e76)))) (q (q (q (w 0x3d1451b424184ca 0x3bac05e8d531b22 0x2ac4458af905be 0x347c0e78cf50166) (w 0x1854120829114fa 0x20cc441845d0ab2 0x205c10d833910e6 0x21bc08d842f1e76)) (q (w 0x29cc445424184ca 0xd8c11a86cb0eea 0x220211ac42f0aee 0x21f211ac2350482) (w 0x21b411a82418906 0x178c1fa8104846b 0x29f473f85d300fe 0x205c07884dd099a))) (q (q (w 0x21bc241887d1e76 0x169c6a681b304ca 0x21b4419823510fe 0x46c217844702fa) (w 0x306a0bec0eb0702 0x1d4450a8da91cce 0x8d619c857d085e 0xe44460835d1c05)) (q (w 0x2a3c206814f02a2 0x1f2c37c8bfb0b4a 0x388c6a986870d1a 0x1f9c4c2874f0b96) (w 0x2aec26687670eda 0x190c5008bbd0cc2 0x2c441580ab0166 0x14c4378842f0bb6))))) (q (q (q (q (w 0x152c2cc894f12b6 0xa4c1488eb90afa 0x1eac54b85f70476 0x23ec11a870d0672) (w 0x8d608d813112c2 0x218c3b9886304ad 0x171212bc62109aa 0x95c4a242ff86be)) (q (w 0x176c058882b046a 0xb7c3374257885e 0x25bc2618e190b8a 0x304c3c287d50bde) (w 0x28546a98a971576 0x1c2c3868e670f52 0x8ec0e7874b0ffe 0x190c1488a7d0fbe))) (q (q (w 0x4c42be886311f6 0x176c058882b0672 0x86c2ac842f0236 0xede5008dbc873f) (w 0x135412b88c1073e 0x2c44158235128a 0xe4212bc42f0bb6 0x26143a884631986)) (q (w 0xd8c4a787a30f56 0x251426a825712b6 0x176c058882b046a 0x8d6217857d0672) (w 0x95e075817d1df1 0x1dc434f8dd90485 0x20ac05882a108a2 0x27c430284a109aa)))) (q (q (q (w 0x169c08d842f1682 0x37721cfc23512a2 0x13541658c890c0a 0xe7c11a89510b4e) (w 0x5f4452888704ae 0xd8c5d143c581d6 0x2864651895b0af6 0x1d9c094812b025e)) (q (w 0x17dc10f821d0e1e 0x128409b865508a2 0x46c47d8961085e 0xe7c11a89510b4e) (w 0xb340e0855087db 0xfb464486050c72 0x25442d3811b060e 0x20ac058839f046a))) (q (q (w 0x221c12b83c5114a 0x1e0a075c0eb02fa 0x1dd4711417d8af2 0x1cac18842358dd6) (w 0xf940e789f284af 0x16cc26e8658859b 0xf162848e7e873f 0x61a1f6ce510e25)) (q (w 0x18944fa44c39456 0x6a42dc86608a6b 0x86c66d45b994fa 0x182e31286588bb7) (w 0x8ea353c6f31c69 0x12741bd46bd8256 0x2f45e540a38146 0x1b2e2828c7a893b)))))) (q (q (q (q (q (w 0x1d02378c5791475 0x18845fe470f824e 0x1d0619388e28e47 0x2f123b7c50f1209) (w 0x33c405a47738362 0xd161918344816b 0x36e23c1c57d129d 0xc946ad478599e2)) (q (w 0x1f5e56389008f57 0x29ba3edc4bf1639 0xc9471843238646 0xca61948e469027) (w 0x6da40cc00f1ab1 0x2f477e41b78baa 0x20a617a8bf4904b 0x1d92001c00303ad))) (q (q (w 0x15dc6a041d78af2 0xd0e09883428ecb 0x2afa192c3251c7d 0x15340c9483b978e) (w 0x15362bb8bb28327 0xca241fc339117d 0xed440c43298b1a 0x20662bc8b028b1b)) (q (w 0x3aa192cbc70649 0xbec614484384da 0x214e250883e908f 0x1da6217876912d5) (w 0x39ca436c5a71a29 0x28dc6f28a1102a2 0x22362f985ef0c5e 0x152c2fb8179146d)))) (q (q (q (w 0x1a441d483c3176a 0xce456c8391009e 0x1d3c3b8871b0afa 0x22fe4b5876d0f52) (w 0x2a82471c1570ed1 0x26144d08691064a 0x21ac39480bd0176 0x210a480c2df0622)) (q (w 0x18e437d490584e6 0x29f437dc65d0cc2 0x15041d188389223 0x92444884151d9e) (w 0x105677580bd09de 0x275472888c7047d 0x20e63be87750d3e 0x10bc10b8add1a39))) (q (q (w 0x28643418342918f 0x252e394830e9227 0x253e2fe860904b1 0x3aa4c0c4fd1dc5) (w 0x10541ad499f84c6 0x230445281750702 0x25840758005133e 0xd6e08d8905128a)) (q (w 0x25bc31a8f2504ed 0x23ec1ad89150a7a 0x20ac10d80eb02ea 0x267c46089451e76) (w 0x241421788a50236 0x1c6c15d8d1e84ef 0x11442fd87710a82 0x1a3441c89751426))))) (q (q (q (q (w 0x13dc2bb8f310d22 0x321a15dc42f0436 0x2c9423284a113ea 0x3c5c0d4435b885e) (w 0x19ea29ecf131996 0x15062e78b8b1e4e 0x139c2a08c0b1d79 0x2584002886306b6)) (q (w 0xaec05d8635120a 0x15dc48a841512de 0x5d447d827712b6 0x20ac4b080eb000a) (w 0x267c46089451e76 0x241421788a50236 0x53c2ae86d884ef 0x29cc548866d06ba))) (q (q (w 0x1a7441c87130ffe 0xb7c10d88fb085e 0x3bac05d80bd09de 0x1284302865e8577) (w 0xd8c38485a7159e 0xa4409488c712b6 0xaec501823d047e 0x5d447d8eeb0176)) (q (w 0x46c10d8961000a 0x9f215dc90512a2 0x254415d896f10c6 0x251479d882b04ee) (w 0x46c07588a5085e 0x9de482899f1182 0xedc415427d8902 0xce468f82910542)))) (q (q (q (w 0x9dc09b827d122a 0x267c460821b0236 0x9f62178905114a 0x4dc13e803712a1) (w 0x267c460821b04ee 0x46c07588a5085e 0x31544154137920a 0x230412d813684ef)) (q (w 0x3b84231427d920a 0x10bc3b8877d08a6 0x3ab45a48eca8577 0x3ec33e8bc286b7) (w 0xb2420ac4a1076f 0x157c3a28d668abb 0x147c12783ef03b2 0x26843c88adf0cda))) (q (q (w 0x1dc43b389d50e36 0x20ac2ae870908a2 0x13bc7758c55017a 0x25bc16f8137085e) (w 0x9f448285390702 0x9ac1c089ad0236 0x22344f3455f826e 0x17ee38d89a10f52)) (q (w 0x14dc10b8add0a9d 0x1fec56f467d885e 0x1c6c199824f08a6 0x345c1ae82bb0742) (w 0x10bc33e895b02ae 0x9f4135888705be 0x308c08d896f09de 0x157c4a885a703ce))))))) (q (q (q (q (q (q (w 0x9dc48281370592 0x26b4482896f0236 0x17ec3b642778702 0x25ac2be87710ece) (w 0x169c33e42bb8672 0x8cc4ad82bb12a2 0x2584217826b110e 0x9dc48a813711f6)) (q (w 0x3bac05e80bb09de 0x24144a2811b12de 0x173453142bb84fa 0xd5c2128be10bc6) (w 0x14dc651854f028e 0x8443b3455f8b4e 0x2d1440a42118ee2 0x91a2fdc4070856))) (q (q (w 0x1a1c37c81cf14c6 0x15246f28129025a 0x258410c85f70442 0x15f43d4886311f6) (w 0x19f619c896b0eda 0x376c2a583cd0b49 0x1a1402781330052 0xf362be86f30e7e)) (q (w 0x17140ec867d049d 0x4dc550866f06be 0x25842be888d1342 0x261474b83cd0f9a) (w 0xb7c38d8a5f0ece 0x1db43d4827d12de 0xce4217896b0ee2 0x23ec08d8277122a)))) (q (q (q (w 0x9421e6c643120a 0x13cc45f84610cfa 0x23ec4b083cd09ea 0x1dc438d8a5f026e) (w 0x3a5c4b7811b05be 0x25ac13e8767130a 0x241413b8915085e 0x9dc48a827d11c6)) (q (w 0xf3609b89c9120a 0x114c22884ab16a1 0x2c543bd82110176 0xd8c2bd8157104a) (w 0x157c443882b12b6 0xf344a8826b11ea 0x218c4b0842f088e 0x46c13e82df026e))) (q (q (w 0xaec13b891512de 0x30d42b2426b920a 0x32e13d80ca84ef 0x218c6db8e951909) (w 0x21b44a8427b97da 0x3a044ad85ff0af2 0x7845f68ee70c62 0x4dc135863510c6)) (q (w 0x14f213ec905122a 0x20ac1648a011dce 0x315a15dc8630222 0x18d44fd83cd885e) (w 0x46c09b826b0576 0x3b9c66542bb920a 0x218c5a081e114c6 0xaec4d644ab8c6a))))) (q (q (q (q (w 0x12ac4da89508577 0x10bc4d6846113f6 0x2d0c4ad8915026e 0x2414135863509ce) (w 0x16f4487867a8957 0x218c21789fb0836 0x4dc13d88c117da 0x18d42738b4312b6)) (q (w 0x12ac4d6890504d6 0x139c5a1895b02ae 0x230431a827d0576 0x241409b826b04f6) (w 0x304c4238d7c84fb 0x128467042bb8c6a 0x171c4ea895108a2 0x25cc3ba87790f6a))) (q (q (w 0x10bc15d895b02ae 0x9ac13d88c110c6 0x254220dc905026e 0x256c0ab87691d3a) (w 0x9f420d84e71686 0x9ec460863510c6 0x2724482813704d6 0x3440834137826e)) (q (w 0x1eac1d1832484d7 0x15e43c78aab1342 0x1bbc08884b30d22 0x1baa13ec0af1e02) (w 0x2c5425e43258fbe 0x38e07183168837 0x1134434821712b5 0x15741a08133003a)))) (q (q (q (w 0x221c21780df0f0a 0x2f409b80eb0462 0x46c27782df10d6 0x9f441544ab92a2) (w 0x258421783810956 0x2f409b809911f6 0x46c27782df10d6 0x221c075825b1182)) (q (w 0x17bc40f427d92a2 0xce455d8c710ece 0x1e141648133082a 0x24542be8f011056) (w 0x258409b842f04fa 0x21ac05e823111f6 0x96c46084ef05be 0x46c443896f01d6))) (q (q (w 0x9f64218951128a 0x53c53981ef0985 0x6dc60a836d0bce 0x1eec3f3873507ca) (w 0x156429b857f0336 0x308c1c085a70a72 0x7bc76c83f686db 0x275467e8187102a)) (q (w 0x20143ff87330de6 0x345c2ad835d0cda 0x10bc1b6895b02ae 0x13bc16f886b017a) (w 0x79c08d83071182 0x17f4654436d8b4e 0x66c2a787e711c2 0x46c2178537042e)))))) (q (q (q (q (q (w 0x37aa0cdc5a703ce 0x55c0c586e91312 0x741b6819b12b6 0x37c16487850046) (w 0x21ac05e8231026e 0x96c46084ef05be 0x2fec071419b8236 0x1e6454d8733052a)) (q (w 0x1bbc08884b30d1a 0x153a10bc4ef015e 0x8cc4ad85371a0e 0x111c2d3819b122a) (w 0x1e1400d882b0592 0x258447d8099042e 0x21ac09b80bd0462 0x96c27788c105be))) (q (q (w 0x25bc075827d0236 0x66e4218887128a 0x3a6a10bc25b01d5 0x173c43187d71dce) (w 0x2fb450089b31816 0x210c0cd80eb0592 0x3a040948be684fb 0xcfc78187a30a8e)) (q (w 0x256c2bc8533141e 0x138424484931686 0x26cc4f2859907ba 0x258431a842f088e) (w 0x2a4057886311f6 0x2fb441584b3026e 0x25d421c857286db 0x62437489851432)))) (q (q (q (w 0x252a1eec57902ae 0xf721fbc27f05b2 0x12460743dd9ca6 0xfdc1ee868706d6) (w 0x17a40f78207102a 0x3b9c48a84210b5a 0x19ec0ab8533107e 0x10bc15d830312b6)) (q (w 0x23ec4b0811b0cc6 0x298c2e881cf10c6 0x2bc431836d0522 0x46c08881370152) (w 0x230413e882b0966 0x66c0758951042e 0x3992024c843110e 0x19ea10bcd7d03c6))) (q (q (w 0x77c611827d8926 0x15ec2f285e3122a 0x77c13e436d8ba2 0x169c0f085e509c2) (w 0x298c2e889031912 0x17a20f0c6351682 0xf4c374848d1cda 0x139c773859707ae)) (q (w 0x33d418185ff0cf6 0x55c1b681e1122a 0x298c2e8821712b6 0x169c5a08c891182) (w 0x218c31a844704f6 0x3ac42188870092 0x175463e40498336 0x210c4a2419b8a6e))))) (q (q (q (q (w 0xb241db40498092 0x385463841e189aa 0x2cd210bc5f70442 0x15ec5a3427b8096) (w 0x2c440d427d82ae 0x3ac0f0804886db 0x3adc429895a83c3 0x221c43180490576)) (q (w 0x26b4075884312a2 0xc3a15dc0490a2a 0x14408681fd010e 0x10140388077102a) (w 0x2dd426285290b96 0x12f455d876d0f52 0x23ec4b0835d06be 0x25bc08d82df1056))) (q (q (w 0x96c460827b0576 0x1d2c2fd86ab0e56 0x15f421780eb1322 0x26b44a88339110e) (w 0x4dc0f080490a2a 0x3bbc54140879086 0x131403b8d73061f 0x139c028852f102a)) (q (w 0x17ec0438aa1072a 0x10bc4c8874b0eea 0x15f415d811b060e 0x14544d68339110e) (w 0x3ac024825b12a2 0x3bbc2f440879086 0x14a4296865700fe 0x298c2e68049098a)))) (q (q (q (w 0x210c43180eb010e 0x1d4c0868314876f 0x14bc66785fb102a 0xd740288986862b) (w 0x81c0ee8575102a 0x19642f485fd0c0a 0x1244c0852b0b5a 0xf762e68843110e)) (q (w 0xf746678b590629 0x221c2be882b076e 0x254428a89ad0672 0x12412d88c105be) (w 0xaec4b7811b03c2 0x3ac0438a630522 0x152a18ac84310c6 0xe541c881790786))) (q (q (w 0x1ea451b825108c2 0x1dc43b6871b0e9e 0x12f43bf8759042e 0x73c18a84f509e6) (w 0x218c4b0808714c6 0xaec4b7811b05be 0x230413d868d0d0e 0x15f419c80eb04b6)) (q (w 0x221c0248515135a 0x2a4057842f12a2 0x23ec09b81e11056 0x106c41f40879086) (w 0xb7c13d808712b6 0x2584217825b1182 0x46c41580eb11f6 0x221c2be82bb12de))))))))) (q (q (q (q (q (q (q (q (w 0x12428a89ad0672 0x210c4a8813703c2 0x7864c0852e810f 0x85e2818e8313c9) (w 0x1de438d87b5034d 0x13cc3bf41a78efa 0x209410881a712e6 0x230416f8157162a)) (q (w 0xd8c10b896f04b6 0x23d44ad882b0af6 0x111c07585a70abe 0x23ec4b08137085e) (w 0xe04043888710c6 0x12428a89ad0236 0xcfc62c40499086 0x10bc18889010e56))) (q (q (w 0x31ca043c2df09de 0x3ae16f85c11882 0x324395862f0501 0x7ec51183130df2) (w 0xdfa064c6c90226 0x3baa10bc4290846 0x1ef44b78685017a 0x5d44ad85830c62)) (q (w 0x24544b0800511f6 0x27fc08d80b30156 0x9ee48281370092 0x28046058ee70a81) (w 0xaee4318a7d1222 0x174418185450cf5 0x85c40a42bb8576 0x254404381ef0192)))) (q (q (q (w 0x2ac43188fb088e 0x25bc16f845d0166 0x2c4415821b0576 0x1244ff811b12c2) (w 0x1612043c905026e 0x3ac74880870a72 0x1f0415d896f09de 0x13dc6a986870d1a)) (q (w 0x5d4217827b0ab2 0x24544b0800511f6 0x46c10d80b30156 0x2c4415804913fe) (w 0x22944a28905026e 0x5d44e44087920a 0x3bcc04380c98092 0x21e482844708ba))) (q (q (w 0x34f208dc905135e 0x15dc4c0895b0b5a 0x218c01b89511e5e 0x20ac4b0800509aa) (w 0x4dc02480870162 0x2414452811b120a 0xf441ab40058192 0x352465140378736)) (q (w 0x2db40d440498a6e 0xa4c6cc408794c6 0x2f4c52540c98332 0xf045e382f30cce) (w 0xc9c2f88799100a 0x4de10381ec8237 0x136c0f6ce711221 0x9ee21e8afa842f))))) (q (q (q (q (w 0x266a15dc4db19bd 0xc8218ac6350ffa 0xc9e1618911040a 0x42a19fc29317f5) (w 0xe6e280837f80ee 0x42c1dbc3f50125 0x135c3f343dd80ee 0x77c0d443f78992)) (q (w 0x33c0338efe882b 0x1a3407c80fb1d22 0x50c577441b8036 0xa9437e41438a6e) (w 0xaac37e4423852a 0xaf422a42998532 0xaf617a83fe8557 0x26845ef86091bad))) (q (q (w 0x7f40c743ff8c4a 0x4c00b832a8873 0x12361a9834d0776 0x30bc00b832f08b5) (w 0xeee1dd8013001a 0x59e09181671221 0xe641cb83371e79 0x217c1f78be28927)) (q (w 0xc42255c46908aa 0x1abc3cc44bd846e 0x76c179408b8116 0x12ae255845508ca) (w 0x466098812b0231 0x61a261c885031d 0x1c5451344c58256 0x13bc16f80a1198a)))) (q (q (q (w 0x26144d084aa89ab 0x224410d81188957 0x1bcc26141198492 0x10d423244c38e66) (w 0x2da29ec4f30a57 0x150667886810d6e 0x10dc6ef4545803a 0x149453b8bba8ab7)) (q (w 0x17e411d455d8782 0x393c21b84648abf 0x54453d45858a82 0x1cc04745fb85ca) (w 0x19be05e8b788c63 0x19f60988b0f12c5 0x175a34ec8930fbd 0x197433086390b5e))) (q (q (w 0x1986056868c8baf 0x11e44a246ab814e 0xa6236cc47f0d6f 0x1b6449342998d56) (w 0x277c4b146ab800a 0x247424186aa8ddf 0x258a355c0050db2 0x25dc32e46d98436)) (q (w 0x2dc232ec2910542 0x218c30c82ed057a 0x18d47738b42857b 0xfd408542ed98c6) (w 0x195c2e9807f0bd2 0x2c444a8407f87ee 0x174e43181ef140a 0x124a32bc5a70091)))))) (q (q (q (q (q (w 0x148419e835f094e 0x14420986a3072e 0x124e40a810f0afa 0x3722384c4db0bad) (w 0x18141fa83f30b1a 0x16bc32d85e90bfa 0x97c19082eb05e2 0x1bb4290458d8b96)) (q (w 0x10346fc46ed831e 0x1a8c1ee88148e6b 0x18dc22d8333091a 0x258c4a88c890c0e) (w 0x55c2cb87050e92 0x42a39fc21b0af6 0x1d41ee81030936 0x1e542ad84930937))) (q (q (w 0x1c2c38689850e9e 0x195c4a889630e0a 0x312c03f873f12b6 0xad45ae882b05d6) (w 0x117414882c30582 0x13bc4b088fb0a2a 0x221c00289a912de 0x230410d823104de)) (q (w 0x2cca03fc86304be 0x374c0d387170f6a 0x174c0ab832105ae 0xad627783630af6) (w 0x144098857d0dd9 0x20544a8810f0826 0x16340f78215140a 0x12841fb82b512b6)))) (q (q (q (w 0x1fc38485d71056 0x26a412f88871182 0x13bc431800504de 0xbec673407f92de) (w 0x3a8466583f70352 0x218c6318bed1dce 0xad621d861084df 0x36ba17dc1bb0bd1)) (q (w 0x1eb4379869f17b2 0x15e409881d71b3e 0x29ca0ebc1570436 0x26144b184938bf2) (w 0x16363d687a30d3e 0x86c0eb8b3912c5 0x171c3d78af28ba7 0x1164645848c8baf))) (q (q (w 0x169c6568ca70b96 0x94c2fa82768c23 0x13ec5a1427795c6 0x195e0ab85c689f7) (w 0x1522376c5111995 0x1cfe2be8133067a 0x1c2237dcb5d0df5 0xbd467347098586)) (q (w 0x5a41ba85748e8b 0x180422d45d98bb2 0x35343028d128ed3 0x1dee2d38c8913e2) (w 0x374a3bfc2c7010d 0x16f416b8e69186a 0x1ebe4c18bce8f57 0x1e7e67386ed0f3d))))) (q (q (q (q (w 0x1eee20684090751 0x108a3dec40d0ded 0xb1c0438da7039e 0x102425084a70e3a) (w 0x44429285230782 0xb1e2118da6810f 0x1fee20684b70a4d 0xb743fec1f1062d)) (q (w 0x10e2163c2c71037 0x2e4c0c7443980a2 0x4cc027854b0732 0x1c7419b8e670d1a) (w 0x152e08e8658831f 0x6a23fec2e10ff9 0x156c2a0481f840e 0x19f43038bd0904b))) (q (q (w 0x21a233ec9830d3a 0x149234ec133009a 0x20d64d08985106a 0x20e615281f70631) (w 0xbcc421cec30ccd 0x81c24d48478be2 0x214e0118540840f 0x4d42fb8bb11c9d)) (q (w 0x20ec01e8eb91c5a 0x10d4316846508c6 0x217e05d8e08826b 0x21a62c5854d12ad) (w 0x171c37b81d918f1 0xd1a2a6c8690a9a 0x171e1cb8391003e 0x171e2e387391b75)))) (q (q (q (w 0x2b3239cc2db02a5 0x217c63a48698876 0xb6431986f90d1a 0x2c5c126856690d7) (w 0x3b5c2b245679432 0x32610e80c890db 0x15ac2b680450659 0xa60998028910b)) (q (w 0x229204cc0990a81 0x22364a8895b03ae 0x224e443827110e1 0x245445fc2711195) (w 0x234c0eb888e918f 0x224c446827111aa 0x258c0e98298911b 0x12c6e98a8f1b5e))) (q (q (w 0x20ac38d86f30d3e 0x86c15d87b90bae 0x236c2bc865702ae 0x2544443895b114a) (w 0x166467888c708fe 0x258a15dc88d0b12 0x230214ccdaf0532 0x1c8446d888d84be)) (q (w 0x44455142bb8576 0x18d42e948938542 0x8cc3dc896f0d3e 0x221c4ad88a50cae) (w 0x11fc4a2891512a2 0x318c5d048c78576 0x53c16b894e91c3 0x16342cb8df10cba))))))) (q (q (q (q (q (q (w 0xa3c1b185790f46 0xb6c17087728b1b 0xa840888a9b124a 0x152c25084db1056) (w 0x367c19983370b32 0x23844b7858d0a92 0x14cc4608643051e 0x221c4ad85790262)) (q (w 0x251448a8951114a 0xa3e15d88c708fe 0x26843d48a7113cd 0x1c0215dc7050e16) (w 0xa3a2a4c1ff0d62 0x96c460428f88f2 0x9bc4b78d170a97 0xd8c4a2826711b6))) (q (q (w 0xa3c136828f138e 0xa3c136895a8b1b 0xb6c4f9458d8b1a 0xa3c13689148e03) (w 0x1492147c4790b1a 0x1fa2c6c051150e 0x23f203fc8a5057a 0x2bd420d83bb0bb2)) (q (w 0x20ac26d89111402 0xa842fe86050c6e 0x258447d82910cba 0x136c30542bd90c6) (w 0x26842cc882b13ce 0x2a8c38282bb0222 0x2f405d82bd0476 0x254410d82df09aa)))) (q (q (q (w 0x1a7c33e42bb89de 0xeee3cc8791057b 0xd941c183251c41 0x1dd220dc1310afa) (w 0x46a15ec77d057a 0x106a2ecc5f913ee 0xaf42ec8a730716 0x29dc292855d0dc6)) (q (w 0x13bc098857d0776 0x4d45e442bd8542 0x1f7c4c289a1066e 0x1e443c7869f1306) (w 0xf940f881f70f32 0x12841fb89250a46 0x258447d82a1057a 0x197209ac4ef0afa))) (q (q (w 0xaf63c783bb07fe 0x149420981371029 0x59c48885cd057a 0x156409a882b09b6) (w 0xaec46084ef10c6 0x25442be88a50262 0x85c40a4135922a 0x4d408881131056)) (q (w 0xbb44b782bb1182 0x15f4431807f11b6 0x2294098828f122a 0x279a03fc88712a2) (w 0x1ccc4d083130a6a 0x4d616f87990f1e 0x29cc5e4838b1bb5 0x10244c289a114ca))))) (q (q (q (q (w 0x1ca439687330236 0x21c53b85250782 0x15f43bf81cf026a 0x63a043c4ef0222) (w 0x1d3405d82c711e6 0x1ccc37989831342 0x1e443c787931326 0xfdc29183e50f32)) (q (w 0x190c16f80870942 0x15f4431896111f6 0x13bc0c9882b0222 0x236c137896f0a96) (w 0x221c4a8855904ce 0x251448a828f00fe 0x7f4209858c80ff 0x11fc03f40878226))) (q (q (w 0x1fa08dc47700ff 0xb8c335407f88f2 0x125c26f41358c5e 0x3d41e9852d026f) (w 0x28420b3c09501f6 0x15f419c8c1d0bf2 0x172c5b0418f8262 0x85e52384508327)) (q (w 0x9be25c82af1551 0x1502147c1511be9 0x1a1c3ac8e4b095a 0x46411d42bb99e2) (w 0xaf610d871b0d3e 0x35cc144820f0351 0x2c6c1cd8077020a 0x44c2924289883a)))) (q (q (q (w 0x15ac022816c85db 0x180c59e43378ada 0x33245af439b8bfa 0xcec50343bb8162) (w 0x7ac18243c1825e 0xb061608c90860b 0xffe44b80051131 0x17a220dc3391771)) (q (w 0x1469a43fb87f6 0x132c43444778f42 0x14d630a8b60895b 0x152e69f80451cc9) (w 0x16122c6c2ad0d79 0xa141694585904a 0x7d45cd40f181e2 0x22d400288b285a7))) (q (q (w 0x182e61889708bb3 0x19760c785f512d5 0x19f66e98c350cad 0x1674536811f0e75) (w 0x334443382d90546 0x75c2bc8131000a 0x5400580110032 0x13c15182bc823f)) (q (w 0xb7416c87b90176 0x195c61e85d710ce 0x11ec3c5811b0cfa 0x86c0ab811f0f2e) (w 0x9cc13287270f8a 0x11d4427879b10ba 0x4413680190a72 0xcb200ac0150016)))))) (q (q (q (q (q (w 0x15c42b685cb090a 0x48c00a885b0c2a 0x444318475024e 0x5623f83568023) (w 0x15441ec800b090a 0x215c09381210aa6 0x1b02008c8630022 0x6610d80ab0166)) (q (w 0x320208dc0ab1c25 0x9c4431411f821e 0xfcc1be41218022 0x1c14489870a8247) (w 0x143c23541278436 0xdf6254864c857b 0x36cc2aa81c1165d 0xad631d82b488f7))) (q (q (w 0x175e2f885ef1e51 0x1af65fd8633062d 0x1b06395898b0ca1 0x258a3b9c98b1d19) (w 0x1dfe4fe898b15ee 0x1dca0f2c11303c9 0xabc1dd477393fa 0x1421789710777)) (q (w 0x1425889708f17 0x260c4e9844c8f2f 0x12d4293482593aa 0xdcc0c9485b881a) (w 0x21760ab8aec86e7 0x2a8a433c6251489 0x2bfc0f248698546 0xd8c13b48c78826)))) (q (q (q (w 0x7ec319427782ae 0x13b4204870691c3 0x238e2d38d508e0f 0x1fa247ac5331839) (w 0xfc42dd47e98a6e 0x240e14d828e9203 0xb3e07b82cf01f5 0xc621a3c3bf068d)) (q (w 0x23d2086c2a9021a 0x55c50d48f58262 0x24162bc85330de2 0x258c482833d024d) (w 0xd4c74449058436 0x126c0ee8e449227 0x1e424a5c0731486 0x14d24a7c7991c22))) (q (q (w 0xb5629b8d9d05aa 0x30aa29ac5b10ac1 0x16f4672456189de 0x261e58f857292ef) (w 0x261a4c8c6c10219 0x1ee438d815716ee 0x11fc1ff49878ae6 0x2421ffc8a708ba)) (q (w 0x1ecc5614091884e 0x11d444c47b38e36 0x6d44b543ff87fe 0x36ea0dac9d51306) (w 0x13bc592499b90be 0xf3625883cc933f 0x21424d3ca690a3d 0xc824d7c613161a))))) (q (q (q (q (w 0x28c14549b58566 0xa2e28788288147 0x20024dbc2711149 0x1ece33488050f66) (w 0x6423f6c7ed12f5 0x1162b5856d008a 0x28120c8c4211919 0x3d24dcc20516ba)) (q (w 0x8b405249c7819e 0xdce30f83729393 0xcb24e7c5a9194d 0x31d24e9cd3f0a96) (w 0x9419149d7975a 0x27b603483e293bf 0x142c4f7c61b14b5 0xcd457049f58b9e))) (q (q (w 0x210e421866a93ef 0xe441cc803906dd 0x13c4204851e93f7 0x280e3a0844c93ff) (w 0x386a502cb510899 0x186c1454a098996 0x18d478a86788517 0x284616f8cfc941f)) (q (w 0x2a4a137c62704dd 0x1e6434f80b1148e 0xd5a50bc79113aa 0x2222016c02d07b6) (w 0x13bc41a4a1b84e6 0xa0c0dd8414906b 0x28860a78de8882b 0x33c12c80810205)))) (q (q (q (w 0x15642a642298452 0x289e0888d6a8a9b 0x168635887c30b41 0x114c22883c70689) (w 0x175415a8012868b 0x21e4002887a856b 0x1a6c05887da878f 0x28ae246854e8fb7)) (q (w 0x226449c869b1045 0x10bc1dd4a3b9236 0x25b434d882a8777 0x24da34dc927114a) (w 0x347251fc927000a 0x14dc2468a2b1a12 0xf841ed8ca6948b 0x10c42548eb2948f))) (q (q (w 0x4360fe810c9497 0x19440e983c313e5 0x2e9c5d483190626 0x329c6088d7894b7) (w 0x17e474b4a6f8b4e 0xc440d8864a94e3 0xcf41c841b1854e 0x162c38e83eb0b46)) (q (w 0xfac73e8686950f 0x10d421b89f3150e 0x1f2c62e846908c6 0x1bf437f86f91ada) (w 0x3172343c9a1130a 0x2a523e5c97b03b6 0xb7c15483111376 0xb562ac82d49377)))))))) (q (q (q (q (q (q (w 0x16822dcc4dd0b71 0xabc3ed45a18b12 0x2a1e2c58bf88fb7 0x1c1a1a1c21b0685) (w 0xce4412470786be 0x23d62bc88f4904b 0xb4a144c5010511 0x15ec13b419d833a)) (q (w 0xb4e154899084ef 0x231a1e0c0b30781 0x6746cb48c78226 0x666788018833b) (w 0x23e24c8cb8314b5 0x112c74587730b32 0x23e6151898b0666 0x349c16781c101f5))) (q (q (w 0x11445c189de94b7 0xd244e749df889a 0x15b40ee8336957f 0x18ec27d43378bce) (w 0x187417c8b6489f7 0x277e70089de85f3 0x181455781dd0ad9 0x107420241dd8c32)) (q (w 0x18a4245864c880b 0x24bc002891e955f 0x2b362068dfa9587 0x86c6b286331535) (w 0x94694868d0546 0x2f405d89d5089a 0x311c62b89bd0f22 0x622567c4b1085e)))) (q (q (q (w 0x7460e4ad5974a 0x29b40c58127003e 0x14cc10d81570b0e 0xdc19b4ad78262) (w 0x187c2b581470282 0xde6538ca30a6e 0x5061cb83470729 0x30b219bc50904d5)) (q (w 0x25aa1a3c42f138a 0x15f4134456b885e 0x2b662be8dce938b 0x15ec1b181a712e5) (w 0x274a56ec42f02ae 0x13d45a8419b8336 0x2c9c5034adf89e6 0x344263849e95c3))) (q (q (w 0x1c6c3998176893f 0x180c304867482ef 0x2b8e241896c898f 0x25b2191c3bf0645) (w 0x121448b4aed9a1e 0x254c577c57d122f 0x2bb6444896d15da 0x2bb44ae857b122d)) (q (w 0x25b2576c88912da 0x25b257bc8c304ca 0x2bbc4b64aff84e2 0xbfc2bf4aef9112) (w 0x374c2fd8aeb1ad2 0x1f044c489851342 0x2baa17fc2df0faa 0x1c642bf838d1516))))) (q (q (q (q (w 0xa3c2fd80eb030e 0xa4c14f8e9117f6 0x2cc34687c10476 0xbfc38286e90156) (w 0x10bc10d819f1aa6 0x60425e438d89de 0xb7c17f8729071a 0x10bc10d819f1aa6)) (q (w 0x9c446e418189de 0x23fc4b2818105ff 0x229c4b68ae3128e 0x15ec1f68dd28303) (w 0x296c68e438d8436 0x114422984a10666 0x20b41c6895d073a 0xb7c26a8c550176))) (q (q (w 0x67c0c08aff11ba 0x23fc4b288a70436 0x25c42778889085e 0x2bdc571894715da) (w 0x25b20c0caef12a6 0x6060c0838d84da 0x1c1cec32d18a1 0x134432e43ed86ae)) (q (w 0xd0409344bd9576 0x62c00f834489a3 0x26243418a15197a 0x8fc382870b0e1a) (w 0x86c27b8157140e 0x9dc48b4345885e 0x31cc435457f92da 0x1c4c46e8dd30cbb)))) (q (q (q (w 0x10bc27b8e5104e2 0x15fc05d812b025e 0x25b4098896511fe 0x18cc17f482d8436) (w 0x1a3409589651ba6 0x25ca435c8ff025e 0x2a2c4fb8a5b9b76 0x21ac389871913aa)) (q (w 0x15fc05d885f105a 0x86c27b88ff12ca 0x4bc2178ae3128e 0xd8c48b457f92da) (w 0xccc2a985310aca 0x2a2c4ba8a13089a 0x1c5c38c89d50f6a 0x2ac6a9886b0e26))) (q (q (w 0x4a409889530afe 0x6044b688ff12ca 0x86c27b888902ae 0x10bc5718947114e) (w 0x9c419f88dc8aff 0x624059868d067f 0x27f4341823b047e 0x23fc4b287130e2e)) (q (w 0x22240ab818112da 0x10bc453821b09ee 0xa7c319482d8afe 0x21ae4b2827111ba) (w 0x6241388da511b9 0x21ac536870b0d06 0x23fc4b280b30d1a 0xcd477b859690d7)))))) (q (w 0x7c1a14aeb8676 0x1a0c575818b068a 0x8fc382870b1432 0x20b46e9886b140e) (w 0x6044b688ff12ca 0x86c27b888902ae 0x10bc5718947114e 0x1f8afe)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,16979255381),(6,119860593524869),(8,1573027),(9,119860593524871),(10,1121508470824673412),(11,119860593524883),(12,767548819398283230912360652806),(15,5111612929313823363996972394930194),(20,1072086601907026440054445768709),(22,116561655931021),(27,589330793846625478553500041397),(33,963883583378350223),(34,9076870067985174675633),(36,8707903660211597377704),(43,126035128835749417312296977),(61,837764099563708551),(63,9335079439123485098071),(64,113260906021007),(67,257520848090801436303577874449),(69,106690655276233193636855816),(72,112711687086220),(76,3099179117818564100100),(79,1270064574820999191),(80,11437553318590417379350),(81,9076816015442857910427),(90,1918587496001439842308),(99,1270046982634954773),(100,6247229765882245932743214602797062),(101,1270064577035599899),(112,38388006895679902000422967),(113,11806208975237974040597),(117,38387195225417763256680495),(120,9298154414233064145051),(134,11806479192864413949969),(140,421967749017621098016838501415330152333316),(141,14647097636781151133702),(142,138003474981060),(143,12986944728737324965905),(144,163),(145,1035942826683719814),(146,837769598330101906),(147,93393320049403090404974596),(154,1720444882952609847),(155,9298167940976408625307),(156,10773348923201055662084),(157,10773348927599370608644),(160,6653432566578965862610439078215684),(161,1040457422299537541),(164,810742502202318980),(165,1026915284316102788),(166,1026919682362613892),(169,2150190453584585897409895756611588),(176,10847144907794660253702),(177,10847144912193109417990),(179,76170148901982388362551436),(182,819750800968704134),(183,1035927981531660455),(184,1035923583082487942),(185,1035927981531652230),(187,1072075721353374567144484053029),(190,314467903544966805623409025044),(192,9297915686063780323413),(199,30528992889953937791459348),(200,125907840344240),(201,1108012517295775942),(205,9408961000908049268936),(206,17614096561584327188257083269163991089),(207,28412966863738020437499911),(209,9335083936125573103778),(211,103669226418631032005124134),(212,102266259734690),(215,250093207855174734044971270217),(216,114859759342613973703311405),(217,1139536614034833596),(218,69293392384425034623854698994103517204),(219,1076487318427664566),(220,8707894651362471190696),(223,15973613741),(227,999920074428227738),(235,3984960646211910934569),(238,77078282337941328869294242),(240,1117016417411662028),(242,11806353092076122742801),(243,1139540462795194525),(244,93702007797182400056147986),(246,76473081477279883321385105),(259,9371954913421479501969),(264,103064763508823717417771046),(267,102770058275970783923052564),(276,74356538820644808399495312),(279,1144052860663316666),(281,314467903397401870129397424169),(282,125732122554547016065908743),(284,11363464595622852853780),(288,136900472733736),(293,11363649242107861958661),(299,1873533183275270192),(308,257522055762161382530610438152),(309,122060489080989),(311,38388006895683748143300637),(315,31133049917338539434254358),(316,15237906891035434999890),(317,117109935022227),(318,255041945254959779763485745174),(319,15237452002731508555814),(320,126035017979635242799349786),(324,123708950986897),(325,1148536115432800413),(326,12986944728738600427593),(327,2150098843603716459575852614696964),(332,51177428023221085351112044226535464966),(334,14020088505352482938909),(341,7748727289401961281181636551303190),(344,136902083346496),(345,869298643609600157),(346,5172623587672345500868573914349703),(349,2535563671855190644012429787316228),(350,1148553159339819206),(352,139102986444973),(355,1000352269719158940293994381341),(358,512560070679870683213390626860),(359,76170444067904166254846092),(360,1135012671898681500),(361,37782916774043986040168465),(362,1121527164602982526),(371,38085074315869460290191404),(372,38085074311363111413989420),(373,106115691282594),(374,12986944728737795022865),(375,1148557008100139191),(377,1720444882952806462),(380,1148539963052490914),(381,1071986467646447789),(383,138555176222784),(386,9372022455321329352886),(391,9371945894127060000910),(394,140204712886445),(401,262473514794769751731304177668),(402,89766579484054497595400233),(403,9335043399330678718621),(404,30226798351064124178899015),(405,887298196832829572),(406,963883583378350214),(407,950348591616016516),(408,124804368744580),(411,140202430939293),(415,8194717476915282223889283935510569),(417,886454532439467932373360123908),(418,141574580478012519216960417454677714829332),(419,31133049971391631775154196),(421,1031448572972146821),(426,1026937276964864197),(427,954875284611965060),(428,1026932878649892996),(429,8191178622027722629265),(438,6715317451105015078933),(439,12027736550504854511622),(440,139654687866976),(441,127008962699471),(444,1035945575865450695),(445,981902380739747986),(446,14020088513048997437500),(447,122059683774609),(454,16912916604),(455,2535556245424471096730552237522982),(461,1112493574183149725),(462,4990044759108665712519609887031430),(463,1139548160047816861),(467,999899734134243470),(468,15053020595190753755202),(470,923326993851793540),(472,1148544912331382946),(473,932334193106534532),(475,1004416528169443470),(476,986377388634980484),(477,4612077878327770497053),(480,25692699261630871540932613),(482,9408843893572164190248),(483,1139528367697362984),(486,37782510954693660795731988),(487,126034501605920164077404172),(490,15973589168),(494,113812205600913),(502,334876235092936210336551786689464093819048),(507,1139547059999383758),(509,1062963875161890992),(511,136901278269492),(514,8781663611061588770958),(522,105016045478050),(523,262472305868950137102397882384),(525,107598382910852910686052425),(529,14905446628856040898589),(540,89464347903048400192700433),(546,1135037413527748780),(551,63473212966837899587181743815665393708),(554,115465033918161135642271766),(571,9335034403677772824780),(573,8449626720234194182301),(582,1031444175731146949),(584,257519336601526065335468851208),(585,12618144956902162350131),(589,76775054650748760147484817),(590,26297162171439285639913479),(591,9224385468831423414429),(597,8376949633909195151592244694401028),(598,140202431127709),(606,3791270980257251462960290220463080735013937158),(608,9371972920119111884869),(609,8782540869556344792471200375939080),(610,89462466222551896017911816),(611,140203706269875),(616,765078077844845233383405953065),(618,38386973832963681350492182),(625,1135030266232471708),(626,139102180974737),(635,3800421137435417001991),(637,140203236532443),(661,1540282755714834454),(666,112713432170669),(670,1540300897656692758),(672,3099179116718851145732),(674,3099179116718851170310),(676,32038674262801896899411984),(677,140203236565127),(678,59485508650031222213458178638443257922),(685,1540282755446136851),(686,65803925514002631188525785215066701853),(687,1387154318989631524),(688,38388006895682650913603616),(689,13208422760010325221414),(691,1022571721747150195295640870967),(692,19647332212727234408218646),(693,12544240881519320178708),(695,130857387475110),(697,13208364209366676987945),(703,5111612929313823363996972394930213),(706,846779399838072838405339791364),(707,89767428043307229095829545),(710,11363757328498919055401),(711,227056332455986),(712,12987079838376689066064),(713,1531274456680013892),(714,3136189716049103593478),(715,124825428261900238379884582),(720,4575283477618826264620),(721,1639370194458083372),(722,1639378441399271468),(732,9334975841486903722141),(733,1648386740299874350),(738,1648378493358686254),(739,29961965646353113902888719171839629873414008258626),(745,762647537981720837778584281129),(747,37178453918299661143810121),(748,1139528367697477686),(749,11363577191111229612061),(750,1144045712428351662),(765,11437553313092724973609),(773,9298280536465321476220),(776,1139547610426417365),(779,136905774579798),(792,114358941220999),(793,14905446628856175190060),(798,1148553160883421371),(800,1071976571437711533),(809,1076487319165960318),(811,108202661339699891323461673),(814,3456759802611396243640586916833859183545827332),(816,122406174444905658178486278),(823,11437373169107428777991),(829,140203706269886),(830,255046176679795871702692831273),(832,1751936540138848260),(833,3481897),(834,1769950938648330244),(835,2531928083851478387790137178115815679361680102771778764844),(836,1860020734655873062),(837,124824616366432827151122451),(838,1823994134176776196),(839,3318039),(840,1842008532686258180),(841,115460868882579),(842,15385147558008749203476),(843,29319919527918515348176916),(844,31133308234815862091358230),(845,9298276022417515315250),(846,31133566403654604560670725),(847,3547445),(848,4612100396326377136148),(849,99135754568056224505733137),(851,15975348768584748933125),(852,3318029),(853,16979329111),(854,3481873),(855,3547409),(856,1751958533056086060),(857,262474118076930293647676858374),(858,124826092160020613624643610),(859,16644743264),(860,3252501),(861,3318037),(862,8194885793539350052406898240856096),(863,3252503),(864,1445724207111176252),(865,139104060145843),(866,3350807),(867,114363102265489),(869,140202431144134),(870,3318043),(871,3350811),(872,2629917),(873,426024),(875,3318049),(876,11363649245956488470569),(877,3252517),(879,3350821),(881,3252519),(882,139102986657980),(883,3350823),(886,17114456239),(887,250083535267882063511752671273),(888,13134545706772720951337),(889,3547433),(890,14352044320389790793794),(891,14499618272979467206722),(892,1783483730447679532),(893,1139531664957227170),(894,1819512527466643500),(895,1842030525603495980),(896,21103644591356310488466182758950354988),(899,3579060206902842753046),(900,1139527816666431645),(903,16980418723),(904,10957937972673969012774),(906,3137847),(909,3547447),(910,14942340130748496445506),(911,76473265994265715688210594),(912,16710631478),(913,127008761110703),(914,257511175503540295367743766536),(915,756685010740740136),(921,3547457),(922,99135754586083817758990406),(923,37782916796576829731733536),(924,172881056756032506483387056553678235385860),(925,886396201694690895436865437737),(927,13134536697924534214661),(928,32039670540121858879045636),(929,9150575965740274655389),(930,17114456257),(934,3449161),(935,3481929),(936,3514697),(938,218259904036963),(939,224307217989731),(940,14610298737421724516418),(941,216060880781411),(942,1878068121400131634),(943,1945622115810689074),(944,954875284611965063),(945,117110270566547),(946,7261914757906635710466344683380773),(948,135804451725508),(949,122058542899357),(951,1148557007630278818),(953,15385147558008749203492),(955,38388006895679902000398401),(957,139103590645928),(959,126035128835757662777286697),(960,3318111),(961,107598198429891477224464425),(962,1918587497101152796676),(963,14315123785353289572356),(964,1026900988382969956),(965,76771438516895427783442461),(970,3514721),(971,9371513496330056687701),(973,864771401797632064),(974,1134987379439861884),(975,140201625485474),(976,981902380337037398),(978,126034501659974905484714052),(979,3121509),(980,3481957),(981,591793068823685046524677890089),(983,15385606933969787199524),(985,314473646274736963220564008998),(986,3481959),(989,123314344747334449559576642),(990,973052910991602402545413726274),(994,819735405523927094),(997,1720444885033271343),(1000,1035908187637710950),(1003,9408654724793481052317),(1004,1860053722890649650),(1005,68725181423645),(1006,107598382910851808959569961),(1007,126034354072493372836585513),(1008,51177427936563469212387987540404125700),(1009,125909249663177),(1010,51177427936563469212387985891740778502),(1011,136354073264332),(1012,1040457421293019302),(1013,136902083149888),(1014,38388006882169101574660118),(1016,936843839980814476),(1017,130857253478605),(1021,12986944719391476154397),(1022,11806488200064071442464),(1033,262470492369558262365773406226),(1036,93997782959226897801060393),(1037,11806208971389616332832),(1039,837766849014022289),(1042,126034354072506568654004260),(1044,9408947485158948487325),(1048,421971238626495623837783361260723659489286),(1050,124834577955048838641868832),(1052,11806208965891655467037),(1053,945824577910268267328631742508),(1054,954875284611965093),(1055,31133566511758590756855849),(1056,1176501089039917271056484411686916),(1057,115465919361883271307444302),(1058,1117018058960478249),(1059,115465919361872275654205518),(1060,139101979811997),(1061,8486403092793753395252),(1062,140200686092433),(1064,136905171460322),(1065,3099219652963989602310),(1066,9224493560170953719986),(1068,1878069770868924493),(1069,12987070831176427577376),(1070,11437445226701668032534),(1071,14647106643980540108804),(1072,4612235510912603635741),(1074,15385052987366054699085),(1075,75864707303714712369528861),(1076,37781330218939061262123040),(1077,188591533257001154192839905086795450369023855242133510),(1078,2109625644049759195789689912344598),(1082,19647258416744840498020384),(1090,74357719596934553090506952),(1094,16644579382),(1096,1491011),(1097,29318849481636657039179805),(1105,2535563670948496279326200072478766),(1110,936861434247356561),(1111,96766755176529),(1119,136902620020800),(1123,29319845655362830996938769),(1124,15938450802129557405769),(1132,136902083084340),(1136,122105418783589787157012497),(1137,76473007690298641351983261),(1139,257520848017014461657402974216),(1140,112711754293393),(1141,15384967400829514850324),(1143,1148557009710989502),(1145,1720444883154198590),(1146,31133566403653505653219348),(1147,14021056788617746849869),(1148,1032511208379248949119349596181),(1150,136349240836228),(1152,1648386740300013614),(1153,170158797070203461017491916287379673071620),(1154,255046176163273525740431646761),(1159,140200551743650),(1160,1139531663682060445),(1161,8449568142650095313029),(1163,138555176222792),(1170,29319919527907518755242016),(1178,309521885785499995704404811836),(1185,309521886043794948981476966473),(1189,76775054650748760080130183),(1191,13023838211936405069853),(1196,1400652473018236964),(1201,11363649245956354228265),(1203,1035941177416278159),(1205,12544240880419607224340),(1209,12618036868861838114889),(1210,12618036870511105556559),(1211,140202833592431),(1212,139102919516317),(1213,1720444885033271358),(1214,1540282755446382614),(1215,95118830051482),(1216,136354543165644),(1217,3416421),(1218,3383639),(1219,38387453520386983515840553),(1220,3383607),(1221,3416445),(1222,936845491127427217),(1223,37783433354953239219109968),(1224,517282369375186869726752533728843304239136),(1225,13023973324872827199510),(1226,1387177408666705956),(1227,1013422079700615325),(1228,1396149973305188390),(1229,2150175607069896720337866682720260),(1230,9371810785588281720979),(1231,38386973855493776128262164),(1232,3383679),(1233,314474552489432276284576596023),(1234,524328),(1235,37783433305411993916276796),(1236,688200),(1237,16644644948),(1238,786504),(1239,1148554810150936766),(1240,3416349),(1241,140204712886460),(1242,7121298993149788831901),(1243,12953485364),(1244,1139536612759576738),(1245,38388006873149807222194205),(1246,29319919527919614859411478),(1247,311992929939422362203222278210),(1248,3137889),(1249,38387453493361538668937248),(1250,250085953045711798476992749576),(1251,103366643654796),(1252,115461271535763),(1253,1148544913472061602),(1254,3121461),(1255,127008962617540),(1256,14093884496543895789647),(1257,9408879935014238273736),(1258,3416405),(1259,886458763716739102561779728391),(1260,29319919527919614859722784),(1261,2892097),(1262,1445708813008764960),(1263,38094624027329168798692464821819042187176074395720),(1264,11400380605617169367072),(1265,3449173),(1266,140204713017532),(1267,14093884496543291547703),(1268,3137857),(1269,2629943),(1270,71334740861516989099909253),(1271,1148557009174118615),(1272,139103590645948),(1273,262470492037476332793191841836),(1274,140204712845519),(1275,12544222866021097775177),(1276,118209647976595),(1277,6653437518339196800118881595760708),(1278,3416373),(1279,12987079838376689000521),(1280,139101979771037),(1281,6896281736338326593711902633803780),(1282,56494339984085082871243868794341441542),(1283,25692699239112873404039188),(1284,120410818715788),(1285,1646678),(1286,704584),(1287,9408979023552426246306),(1288,96718751479049957876768785),(1289,123314344747336099095494722),(1290,3514709),(1291,13023838211936069525533),(1292,3383655),(1293,138555176222760),(1294,38388006895683750760792096),(1295,9335052421375286984858),(1296,1108012517093662759),(1297,4685909893919564873760),(1298,9224371956933029240979),(1299,4612235510914549817373),(1300,19647332235249081842450464),(1301,8707894651365021622478),(1302,1391681012522254396),(1303,14020097521897922011165),(1304,38388006895667805359087654),(1305,136903425425460),(1306,16710549556),(1307,11437553318590417354790),(1308,38385793119740276106379296),(1309,76170222797047273213313074),(1310,12544348975607361216585),(1311,139104865665236),(1312,9408947493957323702462),(1313,9371954913422083604622),(1314,4685803660875844981924644397580420),(1315,127008962617485),(1316,274854729019115366590001463342),(1317,15385147559110341468186),(1318,3449175),(1319,314474552120465865215484370999),(1320,1724930340168548422),(1321,2892105),(1322,257520848017045989606123896840),(1323,257520848090832965900962103304),(1324,114362699776071),(1325,65803722637912206327439342975991750722),(1326,38387896201690914952200230),(1327,1396163717401862163),(1328,1531277205727518788),(1329,1139514621721690274),(1330,3449129),(1331,38388006895683748747452445),(1332,1589839396126556220),(1333,37783433305410893599178784),(1334,1387141674270367780),(1335,9335092958719869878472),(1336,12617964799720780357639),(1337,12618144956902162448454),(1338,139103590383780),(1339,12987079838376621506589),(1340,136904633532488),(1341,1396149973036736550),(1342,1139514621251829917),(1343,15237573608719084118071),(1344,38387896215219308503482400),(1345,9371945894127059976334),(1346,2695479),(1347,4095636594410358423596),(1348,314474552489432276285918773270),(1349,3514711),(1350,15827743311141397766173),(1351,89464348029142593159110694),(1352,11437553318590417379366),(1353,12544222866021097578525),(1354,1711437685778513980),(1355,107598124629397786098835497),(1356,1589806406750928928),(1357,29319919527907518889558048),(1358,1531274456545656883),(1359,16710631476),(1360,1540282755446382662),(1361,19647332235247982129479712),(1362,19647332235247982129446932),(1363,314470321470415540720478142508),(1364,37783433305411993916112928),(1365,38386973855493775927328800),(1366,267426484283635801780595769380),(1367,1711436584253612092),(1368,28412966863738020437475350),(1369,130855776870576),(1370,1031448573240713380),(1371,10957834394281592782856),(1372,257515709381291302889053274120),(1373,12544240884268099321929),(1374,12618144960200965808201),(1375,127008962617545),(1376,15385147574503101579341),(1377,1139536064413335652),(1378,37783433354950489835978772),(1379,851279847053607069),(1380,1711436584052219964),(1381,15385147558010427047996),(1382,12986944723789791436832),(1383,170158797699039872445873782158025629630492),(1384,32947139744644019507281964),(1385,15384967400829044949012),(1386,6288279869069375453580677416796196),(1387,314468205850280745918492221481),(1388,89464237222577361335427080),(1389,1878051627853185044),(1390,255044061059665595344949272617),(1391,2576128491667288976621953020477446),(1392,257522056684620191652699734036),(1393,16913277052),(1394,1148553160883396798),(1395,309517654545131344502293340220),(1396,1148557009711120574),(1400,38388006873149807557795872),(1401,89464237222577360865640456),(1402,120958896808083),(1404,9371909852130196578344),(1405,115460667580563),(1406,4990064567660894311008860789604486),(1408,29319845686888028522807328),(1410,2535603289261842402432283144724521),(1411,9076870067985174544455),(1412,120960977436829),(1413,936835043887792261),(1417,4612235505416387600413),(1420,12544348967910376710164),(1421,13960077457),(1424,1121523316177813670),(1425,990895283725639825),(1428,257522661627167870579594543126),(1429,272378244514514778272773226518),(1435,31133234447846165530722324),(1438,9224227824150620029085),(1439,120958897053853),(1440,139105000005820),(1441,140204511650014),(1445,9150521906049991196817),(1446,14020088513048594579485),(1447,1148555360443285615),(1448,262470492295739760873408970758),(1449,123706870472844),(1450,990895283188768901),(1451,9408956492909435797708),(1453,1148544911525945506),(1454,1139516821281816738),(1457,1720444885033402430),(1458,9408947485158747242658),(1459,93701159967618915289718806),(1460,1130533264211607716),(1461,9408947485157673500834),(1463,108202698242201285109932073),(1464,9408979024651333779644),(1465,136354408882380),(1469,122060555919507),(1470,140200686092464),(1471,208924121587772),(1472,68916889244808477935108253),(1473,208915598762076),(1474,1711436584052031547),(1475,1711436584052023325),(1476,115464222261428487545389103),(1478,1720444882952527919),(1479,1148557008100319415),(1480,37480722203628425615786028),(1483,14094708658021262041135),(1487,16710983744),(1491,114859759342597481028755488),(1492,1711436584052072507),(1493,1148547662855405744),(1494,13208337187768711176199),(1495,6247705145133200958469876819853316),(1499,140203236393136),(1500,13134568226422474448964),(1503,1639370194458026028),(1504,968378385771675814),(1510,140203236507838),(1514,99135754568059523376398344),(1515,108312969494662),(1516,10920940888539839766533),(1517,1026940575633997924),(1518,1148555359436914878),(1522,14093884496543492988990),(1524,1720444884026400827),(1525,140204712624301),(1526,140204712566957),(1527,113811265822860),(1528,127008023109777),(1529,15237433991081509568534),(1531,269902968788186869195566759980),(1533,14905446628855839596585),(1535,257520848090887012944982867976),(1536,38387896201692564689485856),(1537,1950094376940568608),(1538,1531274456948449348),(1539,1589840494832894014),(1540,38387453479834795660148768),(1541,1139547059999326365),(1542,1139540462862303419),(1547,106115624304785),(1552,1720480069539577939),(1553,136354073288905),(1554,13892722828),(1555,139103590383803),(1558,12618036865013211799574),(1560,140204444541150),(1561,9408947493957592137926),(1562,2941239),(1563,1148553159809269922),(1564,122408425186410819356295234),(1565,4685896367176019271718),(1567,1535794549719973938),(1569,2150098845719447346883892655210500),(1571,12987070831177568526368),(1572,12987070831177568362525),(1573,106115355779234),(1574,19647332235249081641074710),(1575,120409140994188),(1577,13023869716791220813832),(1579,29319919527918515347783700),(1581,38387896273767753061204000),(1582,1720444885033402462),(1583,9408947493956048142481),(1584,990904630581108881),(1585,140204712829133),(1587,96766755176583),(1588,871608923411475773052359835680),(1589,140204713124047),(1590,12101960372664677203976),(1591,32946918275626545650696196),(1593,11437445232199360462895),(1595,12102005474083973177412),(1599,14020088513050138124341),(1601,11806353092076257116189),(1606,125908041703600),(1607,13135149190774271000644),(1609,37782510954696409440813088),(1610,104465349951633),(1611,980480550969046753614878007362),(1612,309514329740872988338164072470),(1613,9335178527112722612397),(1614,120960977641668),(1615,125909249466541),(1616,31133566520768538924982345),(1617,129757876101284),(1618,41377231539963244217536649451486584872),(1619,129757876101316),(1621,12618036868861838041110),(1622,136905171460325),(1624,1148557009912316094),(1626,15200585535083281694728),(1628,12544240884268099248148),(1629,4612122917624860639254),(1630,1396163716931960851),(1631,6004316231099598000573751083728900),(1632,1387141674270367764),(1635,12986944728738600329245),(1637,17114579119),(1639,123709958094993),(1640,257522661737839316826474324009),(1641,1148544913740783817),(1642,123708951216303),(1644,140202833731774),(1646,8449626707038980866180),(1648,140204712960220),(1649,1031445275242807429),(1651,17114456254),(1652,9335178530960543547549),(1653,38386863053417298511839264),(1656,67),(1658,140204713099439),(1659,1148555359436914863),(1661,129756130836625),(1662,11806353092076256960529),(1663,14093884498192558989367),(1664,15680200877151237996552),(1665,15385134050509878386741),(1666,136900472537128),(1669,140204444541154),(1670,126035018141776923609833493),(1671,140204444541157),(1672,1441256895997812796),(1676,115457101809195093984813111),(1677,1071986467646464175),(1678,127008962543780),(1680,71939794157203906228519044),(1681,11437553318590417354774),(1682,2695489),(1684,215421516141055859897210675204),(1685,140204712960188),(1686,986403779061719187),(1687,140200014921894),(1688,11806479192865823432736),(1689,123709957972125),(1690,981901280825409620),(1691,9408654726442077364369),(1692,1013422626637562001),(1693,3456759802610970310560007358970267057571020804),(1695,140203236565190),(1697,140203236311206),(1698,2576128490155799620174094440783916),(1702,1139536614571540648),(1703,38388006954232195318456352),(1704,76473265944715673285705885),(1705,15089819494550180372486),(1706,15385147560759206117436),(1707,117110136324243),(1710,9335178522162974015650),(1711,14020088513049064382509),(1712,14020088513049064284205),(1713,1744982),(1714,15385147558008279416877),(1716,14093884489946423287870),(1718,2576128491667288936085707345477676),(1719,107598235323386772274618404),(1720,13135149190774271000612),(1722,140204712763580),(1723,1950094376940568624),(1724,139103724937380),(1725,9408978992213727133853),(1726,140204712976574),(1727,4686022490505305563183),(1728,15237506058024618049574),(1729,14093884496544365551703),(1730,14093884498193632993367),(1731,12544348973408069525524),(1732,12986944727637813633041),(1733,127007553347760),(1734,124809335447748),(1735,16710811732),(1737,262463237744553761983627837444),(1740,51177306242105847302383458256748167174),(1741,1148557009912447198),(1744,262470492037476332790507159556),(1747,1000352269719158943043713048608),(1748,99135754568063921825587268),(1750,76473265962750964663812252),(1751,11363649242107862130708),(1752,562997787881807901),(1753,130306893258909),(1754,116010960257179),(1757,119687567288493311217205314),(1761,1022421581635739802),(1762,9076870067985173766183),(1763,107598124516805045628854313),(1765,140204511649982),(1768,1108016365720846471),(1769,11437445230550093045801),(1770,2150158273491163044391432973639684),(1776,122059146903687),(1777,122058542735495),(1778,107598235323386772274356229),(1779,462799306899207946952516221462738133770261),(1783,15089914069593136472110),(1784,124826276812127629019258942),(1785,97020982960991158001016894),(1787,1711436585126060123),(1790,1441256888481579040),(1791,14905541226988472623148),(1792,15385147574503235821645),(1794,1022569908321486752808014635049),(1795,103364630364253),(1797,119687567144360528807575596),(1798,881516070503235680685217357860),(1799,102770058298488782395449373),(1806,140202833838225),(1809,846840451219166216171825692679),(1810,14093884496544365289527),(1811,104466155282574),(1812,11806208974138462560295),(1815,14905446623357811671084),(1818,10920940892388331790341),(1820,14020088496555383365692),(1821,14610298719827592028177),(1822,11363487112520941248532),(1824,243207025469734916),(1826,108862792409223),(1828,140202632208552),(1829,119688268305299409180672066),(1831,243207025671061508),(1834,1711436585126035507),(1836,140204712976577),(1841,940944446718610369150523506732),(1842,140203236565158),(1844,108202919607636518030991401),(1850,1035947774888738918),(1851,15385039471619370270793),(1853,29319845686888028388589600),(1855,981897982156013608),(1856,9408965512753543741602),(1860,882795697455374469),(1861,14020088505352482988085),(1862,114859316620739711664037924),(1863,589385676195812714953657517110199597547526),(1864,14905446628856040955950),(1865,6198808639032118452264),(1867,12617964804669790674951),(1868,13134550211474074664996),(1871,9335115471767049879709),(1872,9408979010358152175778),(1873,96768768483468),(1877,9335043388883439165585),(1878,105015642783906),(1880,1148540514217754688),(1884,11363649248705133297709),(1886,9408979010358152020125),(1891,126034354081518715711144013),(1892,123709958095055),(1893,8191178623127905386653),(1894,37782068178780599597047837),(1896,9150584972940603277469),(1902,1108012517094187174),(1903,1117016417478754461),(1907,140204377366732),(1909,38386973832974677137874966),(1910,31133566511758590756855830),(1922,255044968012293734397450125334),(1923,14093884496541143916583),(1927,1117023562760503398),(1929,140202632241309),(1933,1384500),(1934,15827761329388399509577),(1937,125907840344228),(1941,1108012517094318255),(1947,1540340480276619346),(1953,21103746035594396545697033529974014005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ac13b88190689 0x15fc00f80bb197a 0x86c0c0888902ae 0x350c4b8401f914e) (w 0x119c0a784ef06ba 0x26244c28cbd0ab6 0x2ec055823f0e0a 0x86c5718947085e)) (q (w 0x139c277860a868b 0x119e4b68ae3128e 0x128c5508813122d 0x1c344c28a1508a2) (w 0x2594503823f0e0a 0x86c5718947085e 0x25741a2846712da 0x25c42de8d688aff))) (q (q (w 0x2a841ae8d430ade 0x2b8c4a389851342 0x3a4417f460b88ce 0x182c38282ff8476) (w 0x86c4b68965049a 0x1a7c17f460b829e 0x1a34305897d0efa 0x5540a8857f0166)) (q (w 0x86c4b688ff12ca 0x229c4ae834508ce 0x8ec19f818882ab 0x1c4c38b89fd0d06) (w 0x2cc435868d049e 0x15fc10d88ff12ca 0x25b40c0834502aa 0x119c10d842f033e)))) (q (q (q (w 0x2224453801f12ba 0xf6424283ec82ab 0x14dc6518d1d0b96 0x4a40988953195a) (w 0x7c4ae861502aa 0x25b4223845d114e 0x317a00fc2491112 0x2f459441558b92)) (q (w 0x7f4392418186d6 0x7e1c6801e85ff 0x25b400f82611185 0x17244d7426191ba) (w 0x18ec2848678867f 0x7c13288c2868b 0x5d450d401f92da 0x252a00fc96d003e))) (q (q (w 0x10cc5a8436b8a22 0xfb622b84510862 0x105e25484bb082d 0xc62014c0590051) (w 0x7dc153859d0d82 0x72c1f0844480b3 0xf8627787ca8397 0x1792222c2f51799)) (q (w 0x12ec4a144678372 0x17d439f457f8b36 0x19e61af8bd48c17 0x26ea360c20f103d) (w 0x31c62b4819897e 0x2a9c36684311496 0x1e4414b82a71bfe 0x2aa45138a811a9e))))) (q (q (q (q (w 0x2842063c6270a46 0x137a366c8050e66 0x20d226fc3ab076a 0x207e39487310f2a) (w 0x44415484b91cf5 0x164e2588592905b 0x320a366c6cd1a31 0x1814233483585be)) (q (w 0x332c5b586750b56 0xe3c18589d888cf 0x55c21784b115ba 0xe3e4ea8a048617) (w 0x2cac3d880bd0176 0x13a423385bd1cd2 0x55c18584e709da 0x66c44f884b0af6))) (q (q (w 0x5d444a88a1106e 0x11fc44b84b1085e 0x120c44d84751132 0xc2e4db888f07fe) (w 0x243c28f8407037d 0x172419f879109ce 0x2aec44f89d51862 0x20dc185889d107e)) (q (w 0x225c258842f112a 0x226c23a889908fe 0xc2e51a83ff0906 0xffc44a80e11469) (w 0x11fc44b84831136 0x1b4a1ffc4751132 0xc2e1ff88a90616 0x2b04233c7911599)))) (q (q (q (w 0x119e42c8466906f 0x10d6274843513b1 0x22a23d3c7a71771 0x1214185861307fe) (w 0xffe03087f08617 0x149a3f8c4090a49 0x212e25c82a91322 0x12d428f83c30c91)) (q (w 0xc2e18588a48787 0x274a435c2dd0d61 0x13a4425488f8e8a 0x212a44ac1111892) (w 0xff44b3484b8222 0x1c6c3798ad4912f 0x2c4660489982a2 0x99e133830a9137))) (q (q (w 0x8f244ec4ff1d91 0x2c410d82a113c2 0x228629b8c9e913f 0x18bc11082e30501) (w 0x229e538866e914b 0x2dc52f82dd1c15 0x4e436e86db0d76 0xdac3c441398046)) (q (w 0x34406681a917b6 0x215c081810b019e 0x25521b5c06300c2 0x243c46988b91a32) (w 0x1aee42b82eb1d5a 0x1b6e27e850117b5 0x141e286850717b5 0x77c02383f30125)))))) (q (q (q (q (q (w 0x132c584404783c6 0x22a623f895083bf 0x23fe0768c950565 0xdaa48bc26512a1) (w 0x16c03185070db6 0x1e2424c89c886d7 0x1cc07f8bdb0352 0x18442b807700ea)) (q (w 0x34a224cc05b00c6 0x22e4326897d0546 0x139c06f88f1122e 0x215c48789550c4e) (w 0x944008a4d1316 0x1ffc4ea8451089a 0x18424c836b0d76 0x10bc00289530962))) (q (q (w 0x22a448f86db127a 0x141e0318507125e 0xdac28382eb11a5 0xdae03088570932) (w 0x215c03082eb0216 0x18fc1168b3c8933 0x2f6c0d482b30f12 0x126403b807500e6)) (q (w 0x18c030885705d6 0x3cc59e449980b6 0x1e2431f8a25045a 0x1d40398bdb0352) (w 0x18c030885700ee 0xdac085836b00b6 0x215c02381a8845b 0x11c0d28a82808f)))) (q (q (q (w 0x11e42b890f1d5a 0x11c5ed80d10209 0x8b424c836b00c6 0x764543404780c2) (w 0x1e24066810483b3 0x11e1b5805b008e 0x1e2422182870149 0x1cc07e8bdb0352)) (q (w 0x8b4023807700ea 0x215c030806300b6 0x1a7c0bb8a6c808f 0x5de17882b281fb) (w 0x24a2116c50b16ad 0x23d2143c939003e 0xbc610d8daf09a2 0x6e21b5c4b108a1))) (q (q (w 0x172416a41b98bc2 0x16344e68d608887 0x191c44c875e8933 0x2cc093896305ce) (w 0x75c1788cd10b3a 0x10bc09885330af2 0x13bc1e642e78436 0x76c01e8d9289a3)) (q (w 0x2cc54082ad0536 0x15846a789bd0156 0x13bc2688aab0c4e 0x127a0edc4b1085e) (w 0xf24637449f89fa 0x13f6106853489a3 0x2cfa283c22b1a59 0x142e1028c4b0566))))) (q (q (q (q (w 0x14d630884750bb1 0x22da2f0c0450bd5 0x124c11d46118906 0x2014400869f149a) (w 0x12c445944939b0a 0x22ac151847f0c9a 0x36143ff898b04e2 0xc2c29b88510b7a)) (q (w 0x343c46286270c22 0x22d229ac5351186 0x9b429a861188ea 0x148c3b987908a6b) (w 0x14d613285348c7f 0x251a1a8c3510019 0x130c3a946478906 0x1aee02881130d46))) (q (q (w 0x208a153c2a70dfd 0x1c3236dc821000a 0x12c4706475f9e3a 0x1c3450a870b0f52) (w 0xa4c16d86ee90a3 0x17d45704857843a 0x43c137418f831e 0x22a613288b6821f)) (q (w 0x16f46c148ab8906 0x1d9c2cc89a10bc6 0x12c4217844d1286 0x22de31388b30672) (w 0x13bc45b8407035d 0x14d445c8611085e 0x22de45588b30962 0x1db451a87a9152d)))) (q (q (q (w 0x1844298842f089a 0xce445b88c51a16 0x22e445588b30962 0xc2a29ac47f0a6a) (w 0x9cc43748ab84da 0x121445845358a6a 0x176229ac5351163 0x14d4461845d08fe)) (q (w 0x4c40c745358c22 0x34d20c7c3390afa 0x14d22ecc4cd09ba 0x388c2c2453584ca) (w 0x258c121833d0bf2 0x1bcc34f87df149a 0x15f440287ff1002 0xf42ca45858262))) (q (q (w 0x273c32982d48c23 0x130622683330982 0x2e9c329c71d0d79 0x2ea41248891159a) (w 0x146c3801e8d7b 0x4de09b80f4916f 0x154401683d901f6 0x8f409482911a3a)) (q (w 0xdac3b8869f047e 0x255429b84831292 0x24643c5818f105e 0x7c2178447090a) (w 0x9cc445893b000a 0x14d4136830b0436 0x20be1ab8cdc8f17 0x1dc42c688990df1))))))) (q (q (q (q (q (q (w 0x4c455d8851132a 0x325a461c21b0afa 0x26143ec8aa10c52 0x7c21782491122) (w 0x1d9c26048f1800a 0xef41d78dbb11e2 0x230c6a985590eae 0x1e2c10d849d0236)) (q (w 0x9243cb89191122 0x9cc445826d0616 0x24ec002801f085e 0x20ba260c53512d2) (w 0xb542608afd000e 0x46c46189550a6e 0x224430a8919093a 0x1400f844712d2))) (q (q (w 0x924139888b085e 0x14d4136830b0436 0x121449d87970f16 0x29fc2c686fc85ab) (w 0x1eb43d1869f1132 0x4c42be821b1ade 0x11d416a83708983 0xdc623f892a85ab)) (q (w 0xef438e42d585aa 0x14ae274852a8f17 0x33023cbc5ef0c99 0xd9423448f18546) (w 0x8c42f48f5817a 0x22444348c4d154a 0x245e151821b0492 0x24662528629134d)))) (q (q (q (w 0x18cc05e80230d19 0x32f411d823d1d72 0x1c6c34f8a7b04a6 0x24a610d82491122) (w 0x62495c11b1b75 0x2a4411f80198076 0xb7c38d869f0142 0x25ac5d749438436)) (q (w 0x3bac6f38d8692ab 0x268c3ff82a313aa 0x10bc12488911a32 0x64050495d8962) (w 0x28c454a87f90e36 0x93a4b2c2a305be 0x6610d82510032 0xb7c15849678e36))) (q (q (w 0xcfa158c53505aa 0xac613882b105ae 0x25c66f08de31641 0x21f44b1819b1279) (w 0x24f20cdc5350436 0x342c22185310982 0x1c144c48a5f0d1a 0x86c1e0849d0336)) (q (w 0x21f44a082491122 0x191c21785350cc6 0x22ac48e892d000a 0x110e15188aa8337) (w 0x247400286470336 0x12144d6847f125a 0x9c446882b108ea 0x1bbc2d1419b84e6))))) (q (q (q (q (w 0x29243e4819703e2 0x122c1e583f10e3a 0xf2e3258cff0cd2 0x3f43fc8805152a) (w 0x1564136830b0436 0x250415882491122 0x189c29a827310fa 0x66c16a827111a2)) (q (w 0x66e13888d10886 0x191c23a86ab1259 0x2dfc1e5419b8336 0x3f43fc8805152a) (w 0x86c12488910c4e 0x120c0cd42b18546 0x226433782988337 0x924448871b0d3e))) (q (q (w 0x240a14cc1310436 0xf2e1248891055a 0x63c24e811b1185 0x10bc10d82491122) (w 0x1413087eb0962 0x21c40cd8475119e 0x98629a827311ae 0x984245c47f1199)) (q (w 0x1a8c412874a84c3 0x38423a88ce8983 0x12416a81b311ba 0x2afc2d48d0b1196) (w 0x8c413088d30a6e 0x9cc23f88cd0a6a 0x30c2024ca9f0336 0x237407082d51d62)))) (q (q (q (w 0x232c2458535000a 0x12140cd8049119e 0xf2a024c27108ea 0xb52130c0ab0166) (w 0x6fc487415582aa 0x191e2428afc8917 0x92430a8537195a 0x552334c2730a6a)) (q (w 0x247c242890d01c2 0x66c29a86150cd2 0x18c402483070022 0x19a616f82b082ab) (w 0x19be13682d50616 0x6e20aac47f02a9 0x2bf4039809304da 0x185429b8cad090a))) (q (q (w 0x6e613985350492 0x247c2178ecd1155 0x6e4023882708fe 0x11e024853502aa) (w 0x346200ac0151a39 0x8ec16a87051342 0x20bc15a821b0546 0x6840a281250616)) (q (w 0x9cc29a82490c2a 0x66c65685370092 0x5220aac129001e 0x540aa81b984da) (w 0x9cc0dc401584e6 0x19cc338897082ab 0x28ac1bd8855045e 0x6842db8145024a)))))) (q (q (q (q (q (w 0x14dc29a824902aa 0xebc1d5800f195a 0x3c55a8d1c801f 0x92430a8afd002a) (w 0x14dc32182730a6a 0x56242800f995a 0x32b400a80070c8d 0x14d412486150a6e)) (q (w 0x110c463401584e6 0x12c423f891e824b 0x121448681250336 0x11c00a887f1022) (w 0x56024819b04e6 0x139c4168acf123d 0x9244488c3108fe 0xb5408981fd129a))) (q (q (w 0x124139887f0d9a 0x11e203819b0a6a 0x19bc092c5091861 0x204420f842717b6) (w 0x14d42ac887f008e 0x54321804904e6 0x1544017800e808f 0x14dc2ef8485194e)) (q (w 0x3e00a8047195a 0x1564685866905a9 0x9b418586430a6a 0x3c43d892f0a6e) (w 0x1e82007c04904e6 0x17241ea85eb07ea 0xb540f78c31024a 0x190c2ac82b10dde)))) (q (q (q (w 0x86c139887b001e 0x5602482a30a6a 0xb5c16f833f05a9 0x22aa023c0490a6a) (w 0x21e200ac047002a 0xd7423f84e71542 0x53c16a8d431862 0x26144d08a7b1a32)) (q (w 0xc4c09887291312 0xc2c10d82a310d2 0x66c139804704da 0x14d400a800f0092) (w 0x317c2138d3482ab 0x185440681250a22 0x12408983070022 0x4962e4819b1862))) (q (q (w 0x147c43b80fd0f31 0x101c24541af835e 0x494258842f035e 0x30c419f85c909ce) (w 0x66c183801104e6 0x55429a8015001e 0x121402482a3008e 0x12c443c400f88fe)) (q (w 0x3c16a82b11346 0x9cc29a855908fe 0x11c00a86430336 0x11d445580490546) (w 0x121403f891e801f 0x343c4a9892f000a 0x56007827308ea 0x254c23a847f1585))))) (q (q (q (q (w 0x3c2e58cad00ff 0x1fe007807e82ab 0x1ccc3188a111019 0x35a4653880507a2) (w 0xa1c48d83c70b66 0x5416a82df001e 0x66c65685bd0092 0x5541398537073a)) (q (w 0x291c30a85350492 0x541368a44802b 0x11d41ce80070026 0x9cc29a82490c2a) (w 0x5603f853702aa 0x329c1eb826d1a99 0x9cc14384770b66 0x111c03f8155001e))) (q (q (w 0x562428475002a 0xa1c1ab85a7194d 0x12141ce800708fe 0x3c13982490c2a) (w 0x541d783b50a6a 0x5623a807f0a6e 0x1fe484818f1235 0x17bc2fa8be50979)) (q (w 0x20141cc8d6f0096 0x250c3a987710f5a 0x15f416f82491122 0x1f720aac1310672) (w 0x17b44a185990f5a 0x2a3a0d7c13103de 0x1bbc14f828f0e22 0x55420381af10ae)))) (q (q (q (w 0x86c03f80ab0166 0x15f419c826d0616 0x22444848d8f1266 0xa1c1e380150492) (w 0x9cc007847508fe 0x66c024853505be 0x15bc0a78aac82ab 0x16641fc853103de)) (q (w 0x196c08285e10bd6 0x18e406785cb00ee 0x29f448881a90bb2 0x185420384e51636) (w 0x12418380110492 0xa1c1e3857d0a6a 0x9cc007847508fe 0x16643d741af802a))) (q (q (w 0x172c32d87910bc2 0x12842ec86390b22 0x139458d89110352 0x1b9469a41b9800a) (w 0x28040dc841f0bb2 0x4429a82490c2a 0x66c0248015060e 0x11d423f8287000a)) (q (w 0x1bbc14881b9801e 0x13bc043880d035e 0xb7c44986db0afa 0x14d4024819b0436) (w 0x5413983c70262 0x11d423f8287000a 0x17bc6b8422f801e 0x17343d689e70bca)))))))) (q (q (q (q (q (q (q (w 0xa4453e80fd0b0a 0x6bc11781ef0372 0x224c04386db101a 0xc1c008821b0262) (w 0x12429a800505be 0xf1c2be819b09de 0x3c23a847f050e 0x241c519801504e6)) (q (w 0x11fc1438155000a 0x28ca043c00f08ea 0x11d423f8287000a 0x2fac48740fd801e) (w 0xcfc0928aa30522 0x3f410d8131008e 0x1241838011000a 0x9cc1e380150a6a))) (q (q (w 0x3c23a847f050e 0x93a07ec08705aa 0x1b6475c8293051e 0x35bc3d6871b0d3e) (w 0x22440238d0b0a62 0x86c2be80490492 0x2cc00a81310a6a 0x21c16a807f0156)) (q (w 0x11fc14383c71266 0x546c78273001e 0x22ac23a80fd1212 0xc0c084400f890a) (w 0x1843eb401580ea 0x2222023c01501ea 0x1ba024c8711d26 0x1be049808f037a)))) (q (q (q (w 0x28da03fc3351ad9 0x189c43040878bf2 0x4963998dfc81fb 0x55627382d71961) (w 0xe720cdcc070a45 0x50e29b80070286 0x2a920d7c9d507d9 0x1acc54841b98526)) (q (w 0x86c16f8aa4845f 0xac616c886a84db 0xad60028b19003d 0x24a16ac26510dd) (w 0x1dbc185433f8d82 0xdee18389a486af 0x22b21cec71b14f5 0x14441e243d1842a))) (q (q (w 0xfd66258b7c878b 0x1b2221c51106fd 0xebc0ef8a09057e 0xafe213809480db) (w 0x19da1d7caaf1321 0x1be225ec5d11a36 0x143c61b44e598e6 0x10d625284348a6b)) (q (w 0x35522c2c4ed0fe1 0x23e443f45b391f2 0x10bc4ea8d551576 0x21c425882a30d42) (w 0x266c61645df84e2 0x9943ba886f12e6 0x220444188730bbe 0x1a84059842f001e))))) (q (q (q (q (w 0x12c413888710546 0x11d443d83bd1a0a 0x1b4c444847f10f2 0x185627b811a8bd7) (w 0x86c56784f71255 0x1f6c35082d5085e 0x220444188730546 0x12c41388871001e)) (q (w 0x196e15186a08c8f 0x19a667383451cfd 0xc2a2b0c5611115 0x324c4ec4227844e) (w 0x19c606686928cdf 0x19ce31484a51551 0xf14445895d05a9 0xb563ed827110e2))) (q (q (w 0x289c4ae825d10dd 0x21c41e2888b0c4e 0xb5418584e704e2 0x17ac444847f10f2) (w 0x21e212ec47510f6 0xb5644484b108fe 0x18472283f30c61 0x222c181890f02de)) (q (w 0x994682886f01c2 0x3c41987270216 0x201c03b8111102e 0xc0e13888710226) (w 0x2dec181841f1615 0x1dc23f887909be 0x11d443d825d0a2a 0x201c08888171112)))) (q (q (q (w 0xc0e13888710226 0x42608484150119 0x257444586130689 0x9940d4886f0506) (w 0xa0e13888711066 0x21bc27b8c731081 0xd1416b83010622 0x193457c85f30c26)) (q (w 0x1e443fb851f1752 0x2b2c50a872b0e26 0x25419984070b26 0x6ac0e081bb0062) (w 0xc2c32d80ab0506 0xa440848075158e 0x20cc00d805b01ea 0x9c4438800f1102))) (q (q (w 0x10bc40b80d1100e 0x31cc0ff410990f6 0x177c39587130622 0xa8c00788811a0a) (w 0x6ac381827110e2 0x13dc32d890f0236 0x21bc1858219133a 0x1c9c2838671014a)) (q (w 0xb5c0398075092a 0x4241358105038e 0x20cc4398879085e 0x44c403800f1102) (w 0x44440b8e7f01a2 0x11fc43d827110e2 0x11d42f588890606 0x266a084c2d504ba)))))) (q (q (q (q (q (w 0x361c4fb8c2d004a 0x1e3c4ea89850b26 0x11a0ddc42f0f22 0x191c1858e81058a) (w 0x20cc6c48acd100e 0xd8c3bb888b194a 0x9c4438800f1102 0x21bc180826a83ff)) (q (w 0x222c31d81ff0376 0x21cc1b1877713b2 0x220413888711106 0x21e421780d1001e) (w 0x39fc43d8d0508fe 0x10642458ce683ff 0x34dc2f442838b9e 0x191c20388070616))) (q (q (w 0x20dc0dd85271b12 0x21bc3128db3159e 0x392433a8877121e 0x21cc2e7828319ce) (w 0x9c443888331106 0x37c217800f1102 0x38043c841bb8c26 0x2be431380c70a46)) (q (w 0x111c26f81bb1116 0x3c440888310e6 0x21ec28a827110e2 0x97416a810903fe) (w 0x31e44485eb08ea 0x1b4c1b182a30cdd 0x2204138887110ee 0x33fc4458283001e)))) (q (q (q (w 0x20cc291878f1342 0x994437827110e2 0xa0e41982828377 0x3a2c5d3859b0271) (w 0x1c6c4c586950ee6 0x149c3cc87910e66 0x220c1418877081a 0x21c4151826510de)) (q (w 0x339a141c6d304e2 0x36ec48b830385ae 0x21cc0dd8af90506 0x21ec13888711106) (w 0x37c369826510de 0x9742f581ff018e 0x42416a888908ea 0x245c4c484e4818f))) (q (q (w 0x6ac39485f30c56 0x243c641886110de 0x184c33482d70602 0x3c44088331106) (w 0x1b4c2b0827110e2 0x31c024881710f6 0x17ac23a82d50212 0xd12024c2711112)) (q (w 0xb1418540c78602 0x6ee123830a8213 0xc2a0ffc25b0615 0xadc1854225844a) (w 0x96e15c830a848f 0xc2a0a2c1450615 0x8c413a4147828e 0x526118814884bb))))) (q (q (q (q (w 0xb420a6c2310299 0x91418542758462 0xa0e164830a848b 0xc2a15bcac70615) (w 0x27e418542b994c6 0xb265f6830a858b 0xc2a168c6930615 0x34dc18542d59aae)) (q (w 0x1066750830a878b 0xc2a245c7d70615 0x8c4167434b8696 0x1256118869a859f) (w 0x28ea26fcc9f0615 0xdc18542318462 0xe361c6830a806f 0xc2a272c8a10615))) (q (q (w 0x3c4904047808e 0x37141cb430b924e 0x91c0dd4507831a 0xa5c1534225844a) (w 0x11c00a82b6848f 0x11e2f88a26802b 0x26145f982ab08d1 0x120c49342a79342)) (q (w 0x93c2fb8b6e8557 0x141433a45619432 0x1cfa2efc61b0c76 0x49e38581270f52) (w 0x2d3200fc005003d 0x15f441245eb855e 0x27f44ea82168c8f 0x3a3c14f86b2842f)))) (q (q (q (w 0x28c2064c69f0192 0x99445a466982ae 0x24dc43d86690cdf 0x24c400789368cd3) (w 0x9c449b46698cd2 0x19d63da85628ce3 0x1eca349c7170f66 0x24da34dc15705be)) (q (w 0x259432d46a18906 0x9cc49b46ab8962 0xac615887868db7 0x24da372c2a31451) (w 0x10542f246ef84ca 0x554552470395d2 0x4444a780b10a46 0x1c0c2e88a7d1046))) (q (q (w 0x169c14884a11b1e 0x18d44278b410ef6 0x14cc09385d282ab 0x18d45068155125e) (w 0x3c498893b0c2e 0x21ec350892d126e 0x1bbc45a821b0db6 0x1bc40128342824f)) (q (w 0x1e820aac21b1b5e 0x133407981ef17de 0x19544118311073e 0x282c0d98e0f0522) (w 0x24bc3bd847f1b1e 0x1ca4508880f02aa 0x27544c186830f6a 0x1c4c38b898913fa))))))) (q (q (q (q (q (q (w 0x55c09382df1522 0x3c49886ef116a 0x21ec350892d126e 0xb6439d40f38db6) (w 0x1c144c48a1914f6 0x55c0eb86d90b3a 0x24bc37788b5024f 0x21ec49b800f1262)) (q (w 0x1b6c07989390546 0x18945a7856282ab 0x1fe453d864d05ae 0x1c1434f89891432) (w 0xf5c16741b38546 0x16a4031820f0aae 0xa8c2d9439f91d2 0x1e82266c4b10cb6))) (q (q (w 0x29ec16b8443068a 0x4a41cf84cd0e26 0x231c40781b314da 0x11fc6c782310962) (w 0x24ec1518307141a 0x3cc49c86690c2e 0x55c0aa86a1125a 0x3c49886db10f6)) (q (w 0x24dc337821b126e 0x3cc2bd8a0c81e7 0x21ec49b800f1262 0x20e438040f38db6) (w 0x5560888c830ffa 0x3ce49b80f31155 0x3ce0798671119d 0x374a0d9c6750e2d)))) (q (q (q (w 0x9ea118c1570d26 0x88c060427b844e 0x158e0e58094873f 0x16ce12f8cc11181) (w 0x14442e9c5ff1481 0x53c0ab8f0e8bff 0x39c01082428c2f 0x1152010c9b113fa)) (q (w 0x39e4d0898509de 0x6ea121c0390d21 0x104c1764455828a 0x195626c8c6085db) (w 0xda334c47f110d 0x10341c8466f83fe 0x2fa233ac3350ce3 0x1a4e5fb8ad107e2))) (q (q (w 0x902350c475110d 0x1a841e388870092 0x36c400f40498cd2 0xf1e150826c8483) (w 0x19a6311844108d5 0x1a86172815b14f5 0x138c01683d7026d 0x138e08d83ec826f)) (q (w 0xeba36dc95d003d 0x277a1d7c3e90546 0x7c21789d51316 0x35542a1877287d3) (w 0x262c25882a31d16 0x280425e8a7c8a87 0x197a210c4210b5a 0x1bbe31285ef191e))))) (q (q (q (q (w 0x1c0648a8cab126d 0x1c463f3800f1ce9 0x1e7a393c479147d 0x14d23b7c5af10c6) (w 0xfdc51f85358c36 0x1dbe2d788630ede 0x26244d08f0714f5 0x38400f477b85ca)) (q (w 0xdf6314837c8f0f 0x106a17fc05105fd 0x74121441b8aee 0x2d2121c3990722) (w 0xe641c8801d0072 0x1e866a987c08073 0x3c4b684b10615 0x4dc07d47af8ab2))) (q (q (w 0x1ece13388da826f 0x1d523ebc2af0552 0x1d6429d82bb09ee 0x29b463f8a9506fa) (w 0x27f44c58e011a06 0x86c21782a30c4e 0xe4a29dc0ab0166 0x2d4408b840f010a)) (q (w 0x13cc23086d50eb2 0x28474b89e710be 0x1dd43ff83130622 0x14ec39587130e96) (w 0x10bc15180b30156 0x293c07086271626 0x31fc0d88bbe810b 0x1fe43e1896b08a6)))) (q (q (q (w 0x1a7c37a8a150e56 0x12a425d870d13fa 0x293c042865b1982 0x21621782a30c4e) (w 0x3861d583b509c1 0x12c08bc03f0729 0x103e61a8b6e876b 0x12a62be83390981)) (q (w 0xe344d9876f13c9 0x1e5439486bc8983 0x1c4c38c89891316 0x1f5c60144e18962) (w 0x184293882b0f32 0x24c046890f080e 0x7f440a80730216 0x26fc291408d83de))) (q (q (w 0x18cc0f4453b959a 0x1e042fc809d0d8a 0x26fc27c89f70f1a 0x15ec4ad41e999e2) (w 0x274023854b0072 0x23dc4fb833512a2 0x194c4c589d510b2 0x2e9c1f68ba903d2)) (q (w 0x1ccc4ea898b0e9a 0x14ec3cc87910f26 0xcc4b08cf109c2 0x2d204ec4b10cc6) (w 0x292c530809b0676 0x289c62b879113aa 0x10c431484b10a46 0xb740a885688137)))))) (q (q (q (q (q (w 0x2b44154878503e2 0x37dc5d48d5f0676 0xfb45308a3d155e 0xe9425889d51316) (w 0x243a04dc09b0c52 0x1cc0858093041e 0x149c6c48407102a 0x258404d809c83d3)) (q (w 0x23418b409b8066 0x7f40288088811b 0x42c0388073102a 0x26c204808d05ae) (w 0x1e643c887330d5e 0x236c258801103d2 0x1f9a046c6d304ce 0x24c068809b883e))) (q (q (w 0xf14474801500e6 0x444089882b102a 0x283446d8011011a 0x11b44938471128a) (w 0x99c07981ff1182 0x236079850f0982 0x122a04ec593003d 0x7a658d83c5131a)) (q (w 0x1221d2c22d13dd 0x994462427384e6 0x13860ab8ab88983 0xd0a27cc1310951) (w 0x161c3d180b31432 0x25120bec78302fa 0x7dc37f4343801e 0x37bc189831905b6)))) (q (q (q (w 0x8c04c453b8ffa 0x161e5b4865e8133 0xcaa2c9c4db0bb1 0x9c447e432b8242) (w 0x11fc3f340118022 0x441d683b90766 0xaf630d82bc8bb3 0x176423b84750fcd)) (q (w 0xecc1d6879d0772 0x187406340118022 0xeb63bb801e818f 0xf420d1c70f0345) (w 0x311c00f43b3884e 0xf46700801e8773 0xcfa1e6c3cd003d 0x1624568400b8016))) (q (q (w 0x11de2bd8e04867f 0x29220c0c15f0301 0x16245fb458b8b16 0x17660bb88fe8b13) (w 0x82329ca4f003d 0xbdc1144021815a 0xbde25884168453 0x7a20bc57915ad)) (q (w 0x189c5c441db83b6 0x16ce13885b28d5f 0x1aea08cc12f0231 0x10bc54646bb83fa) (w 0x7c31385eb0fee 0x106c3228d0c8bd7 0x12478d85331dda 0x1de43da874f0eca))))) (q (q (q (q (w 0x1dd44c18e99068e 0x7c2bb842f185a 0x82402443478672 0x82e10580488413) (w 0x12209ec13d0091 0x80c02442138426 0x80610080488407 0x122131c2630091)) (q (w 0x4fc024416582ca 0x1260ca8048827f 0x5b20b7c17502dd 0x5d40b8416d82ea) (w 0x52e0ba814a82e3 0x5320a4c1750291 0x5d412e414d82ea 0x154c0e2814882eb))) (q (q (w 0x78c0b641958a9e 0x9760258c42838b 0x23f220dc6750a99 0x49c3c4454d84e6) (w 0x22ac3e281950546 0xcc4195801104ca 0x9c43cd800f0fa2 0x268a008c54d11fa)) (q (w 0x1652093c6db0552 0xd1c3ef8ae1046a 0x105c0988339085e 0x72c2f442358546) (w 0x82c09f80488397 0x82610480948657 0x84c15f433180ba 0x25840078956857f)))) (q (q (q (w 0x14942788a12868f 0x9c446a44178a4e 0x80c0d4454d801e 0x218c0f642038416) (w 0x2bcc12e8a8e8417 0x1284105425d8afa 0x10e440a80b11056 0xa8c4b6857d0262)) (q (w 0x54c4ad828f1182 0xa4c14f86eb04ba 0x63c05989610156 0xf94605820a8a9f) (w 0x2054058882b0eb2 0x25b42be81310872 0x256c14788c10546 0xa7c375825d02a6))) (q (q (w 0x2cc4b080ab0526 0x16943ee420b831e 0x82c602876d0f52 0xa8c2be83390a9e) (w 0x63c08d87c7053e 0xe8c20689fa8417 0xce46a987470416 0x9740a9874b0afa)) (q (w 0x2ac149829f0dd6 0xed40c780b312c2 0xce44b0829304ba 0x63c05980ab0afa) (w 0x62a105c74b0dd6 0x1d2c375804b022e 0x284c3af823a822f 0x10341f3821d0e82))))))))) (q (q (q (q (q (q (q (q (w 0x2b641cc839517f6 0x354c2be81310672 0x63c05580b30d1a 0xdbc1d185a48733) (w 0x21443d487830fba 0x66410e823b0e16 0x6662be81310672 0x16642ba85cd1d3d)) (q (w 0x2a5c3ee8c0b0a62 0x1c2c42887a912da 0x15f4098833910c6 0x1b64714816286df) (w 0xd844ad861f06de 0x2c441580f307ca 0xd7434286e10e56 0x9740a7868d17f6))) (q (q (w 0x1f1c6a987470332 0x4c42be81170236 0x2cc375820b0672 0x33c44b0818f0156) (w 0x1c2c2af8aba82c7 0x27ec37887a90eda 0x1d1c1c581631426 0x45c1cc818f1aa6)) (q (w 0x82c19c81310afa 0x33c44b086eb0e96 0x1ea46e3823a82c7 0x11343b8876d0d3e) (w 0x19d420487411426 0x45c6a981630722 0x2584678874b0416 0x2cc2be81310672)))) (q (q (q (w 0x12c47454117831e 0x1a7c3fb8e8c82c7 0x420ccc771142a 0x3600b8013001a) (w 0x522009c07302e1 0xa4407c40178056 0x34e06989c88417 0x2dba1b7c50f171d)) (q (w 0x1a7c50c87f90f2e 0x103c6e9438b8e0a 0x53c09480488733 0x216042801e8747) (w 0x1ec00843b585be 0x41c08580cd019e 0x1ee43798a8e80f7 0x19f432b89050612))) (q (q (w 0xc261b1857b02ae 0x242c13888d11152 0x3c49f8273090a 0x392c32743e79156) (w 0x39a42a883f10b32 0x1ed42f785311542 0x1c5c1cc81a71316 0x34ec31981290e26)) (q (w 0x55c478858d14da 0xfc600f82a30436 0x31cc55089011cd1 0x1c144c489851432) (w 0x1f3c34683f10436 0x9dc24e885f0176 0x2504476821b0782 0x3c49f83630af6))))) (q (q (q (q (w 0x11fc48e88ab085e 0x1214485827111a2 0xf9c49e866304e6 0x2adc5ec43e79152) (w 0x4a453a401d803a 0x8f411f89470522 0x5021f8c21b11e2 0x1cf40718a6d02fe)) (q (w 0x1a3434885411d22 0x39a42e083f117b2 0x1a0c3a787b50e52 0x262405e80bb13fa) (w 0x21413b87130e2e 0xb7c10d8a91127a 0x250447681570612 0x3c49f83630af6))) (q (q (w 0xf9c4a488ab1152 0x234413984851216 0x107c2f0408584e2 0x2144a240e38a6e) (w 0xb5c2e98b06810b 0x2fec31989988283 0x17045b1417f83ee 0xfcc1fd43e785c2)) (q (w 0xae41e984bc87e3 0x18d42d68d750cb2 0xfee205852087e7 0x1c7c4f881a314dd) (w 0x3b720d1c9b90b4e 0x57c1f6416582ca 0xfb62d3866e82bf 0x17245db81bf03b9)))) (q (q (q (w 0x103e20e800c83bb 0x1542009c0750025 0x24b225ec5b5027e 0x112c1214521810a) (w 0x23a400645318156 0x280416585348a83 0x355414881368a9f 0x3209bc333005a)) (q (w 0x321a2ccd9068a 0x25dc2b3455180ee 0x1084006455f85ae 0x186c31a89f512f2) (w 0xcdc221800c8843 0x262c564836a8aeb 0x33821b5c4b113aa 0x177c00645a594de))) (q (q (w 0x8221f9c9f507e6 0x1864619420980c2 0x5943028cf68b6b 0x139c31e41658c32) (w 0x16d410186408bbf 0x1864281863d1396 0x1f822dac4fb0b92 0x4a411245e18236)) (q (w 0x53c0f181a90312 0x19165aa81ba8c83 0x5222ac10908a9 0x5c200ac50901a2) (w 0x19fc69785d10082 0x5c630d86070c1e 0x5c415e8473112d 0x8640a78bc082e3)))))) (q (q (q (q (q (w 0x193e095858d0312 0x19666b284d102c5 0xcfa0b8c50f02e1 0x398c6aa43c98792) (w 0x1342337c4b11316 0xdac6aa8651004a 0xcfa1b5c4b11316 0x1346326864b0976)) (q (w 0x71233ec04b16a1 0x16320e2ce650a96 0xa8c12b454b8436 0x2ea41e44257899a) (w 0x262c25881631aaa 0x5c408541638546 0xa6c5c241718a1e 0xfcc2e882b88793))) (q (q (w 0x2f721f9c61b1a56 0x16a4006863b0a0a 0x17241b981c5006e 0x109c36080948a0b) (w 0x15d4789835b00d6 0x13ec3f9800c8cff 0x132400646bd8b92 0x1b5644b810a8993)) (q (w 0x24a370c063057d 0x84c2a8c8e90aa2 0x1bd620f800c8de3 0x1c3e10988e90aa2) (w 0x12f46a8471f92f2 0x1cf62988e3c897b 0x143407680910019 0xbf403a835b0206)))) (q (q (q (w 0x4844bc8a7d0596 0xffc28683a68123 0x3b6090841f00ee 0x14641d3c53b1425) (w 0x1cf4509475589e2 0x12bc25185bf154e 0x146c29d83a88e7b 0x161a3afc4eb081a)) (q (w 0x1814016847b002e 0xe5a00bc65f01f6 0x3ea23dc3910cfa 0x329c391802d14fa) (w 0xb609085ad0a6e 0x329a2c3c1311049 0x35e42d3802d107a 0x62c0948e88805b))) (q (q (w 0xe1c019803f065e 0x10b4226833316a2 0x11ec1ae846b0cd2 0x188c27384eb0ebe) (w 0x29bc016403f8242 0x3426e8c60805b 0x246076809112f2 0x3b602581590315)) (q (w 0x87c34580cb0479 0x11241b386910186 0x14435183970676 0x14c436286cf0946) (w 0x258c19f40c38826 0x8740dc40cb8b1a 0x184487807a8373 0x152210ec12100b6))))) (q (q (q (q (w 0x270c0758c090816 0x62075c2df09e2 0x87e16f831313d6 0x302440281d10739) (w 0xb7c27885c30cda 0x1c6c01a822e83a3 0xfbc3cc899314ae 0x10244e18417154e)) (q (w 0x37bc74889f31872 0x9b414f82df0372 0x5740d98d7e845f 0x57610d8aa718e6) (w 0x1cac4fe89d512a9 0x1c3c40a81f5062e 0x86c06080010866 0x169c29b84bc8003))) (q (q (w 0x340438b40c18242 0xf63508035007a 0x117401e89790001 0x1c4a000c33905be) (w 0xce40008251036a 0x616f821b0c86 0x256c00080c112a1 0x1b7c36287c902ba)) (q (w 0x73c0e88a130e3a 0x9b40dc829f045e 0x12bc23a88fb12c2 0x616f84a10946) (w 0x250c2048799082d 0xa4c14f8def13e6 0x14c428b8b8c8183 0x1c6c2b4874f100a)))) (q (q (q (w 0x1a840ad803d0e2e 0x3040e88a131aa6 0x4225821f046e 0x11d447d896108ba) (w 0x616f84a3095e 0xf6089871f1029 0x2832075caa701d5 0x11d422e803d0002)) (q (w 0x25e42a787e68003 0x2304000896f13ea 0x270a000c12108ea 0x56e27884090b7e) (w 0x2052000c2630001 0x308c0f781f50aa2 0x17344ad415d92f2 0x28042bb8a7d0e06))) (q (q (w 0x25e44a887e70b5a 0x48430d8ce113ea 0x2684179896a8367 0x16043c8878f13aa) (w 0x30e420480eb0a4a 0x37bc74889f30f82 0x258413681b9053e 0x6d616f821b11f6)) (q (w 0x6d410f82370181 0x238a060c8fb12c2 0x15dc31289511936 0x4840e78a7d1afe) (w 0x8be3788814836b 0x25aa179c4070826 0x1dec4ea85f10032 0xc5c394872b1312))))))) (q (q (q (q (q (q (w 0x1604387881503ea 0x1c743df8979036a 0x128c22e80c103a2 0xf447d8961095e) (w 0x40d9896f05be 0x30613188c10942 0x160a0d9c21f04d9 0x37bc4f987c101d6)) (q (w 0x23ec4b084af0946 0x6cc149829f0436 0x57418b40eb88ba 0x160c63989890e52) (w 0x3ac0e8871d0f7e 0x108410d896f05be 0x258425784a31182 0x2454000803d11f6))) (q (q (w 0x8ba000c1210182 0x98c00040c19846 0x318c116400188ea 0x3ae090861b141e) (w 0x249a0aec1d5150d 0x74600081b588da 0x744000845d1b1d 0x74613188c08003)) (q (w 0x441584b30369 0x1d8c008400184e6 0x25b425881b483ab 0x6d2000c2730002) (w 0x87e22e84b11b1e 0x5d2116cd63124d 0x8be35d88150122 0x522197c3070afa)))) (q (q (q (w 0x329c00b802f0596 0xcbc4a88d790b4e 0x5e223896d122a 0x4250844b08e6) (w 0x6d4259882b043e 0xe1e04888c0865f 0xbb4312881513ce 0x1ffc1658c9b0eaa)) (q (w 0x2b4c0a4872b0f22 0x4a44b78333005e 0x35e467085a7194e 0x128448a818f12a2) (w 0x25b447d89610002 0x6d4259882b043e 0xbe4ad8473065e 0x4183857b045d))) (q (q (w 0x12cc415821f12da 0x28340da844b005e 0x1ccc1d3422f88ba 0xbb452b879906c2) (w 0xb2e20980510af6 0x284c4fe874d0185 0x13c4394872b0e5a 0x24440a82cb0eaa)) (q (w 0x23ec4b0845d0492 0xbc2bd84b31056 0x63c4a88ce112de 0x1284000822f036a) (w 0x3d0a061c21f12da 0xb7c118826d0372 0x128c47d80c31182 0x25bc017857b095e))))) (q (q (q (q (w 0x6d40c7895119c2 0x25b42508001045e 0x1d3c39e40c3843e 0x1c4c38b862f13fa) (w 0xb7c53d823114ba 0x244460821b02ae 0x44c28e8519102a 0x2544670896f0186)) (q (w 0x4250857b031e 0x87c4b688fb12c2 0xbc0da84b31056 0x11d422e8a0d045e) (w 0x2274699800c8003 0x2460f7889e805f 0x11d4061c4711289 0xc9a000c0010373))) (q (q (w 0x87e09082c105d6 0x23e44b8123011d 0x11aa091c2011d45 0x176407b420187e2) (w 0x33609080cd15ea 0xa2a07bc401076d 0x1d3c283422f8242 0x87c41542318d06)) (q (w 0x12844b681b50966 0x64a2800111b6 0x251400084b10459 0x623a847108ba) (w 0x87e26c84cb0019 0x9b614d82ad0df1 0x3aa145cbef0fcd 0x1d7a075c9f507ee)))) (q (q (q (w 0x2aa43fc84090e66 0xa8c3138a9514d6 0x10c419a85888597 0x262c22884570c92) (w 0x17d46c0432793aa 0x6a609081a8865f 0xada175c12105d5 0x48415942b78242)) (q (w 0xe760908b5c8567 0x2daa15cc1210571 0x4845b243a78242 0xd5e0908356876f) (w 0x312a1d8c1210761 0x4845ad43f18242 0x105e0908d5c8803 0x35421e2c1210789))) (q (q (w 0x4840e344218242 0x11260908828838f 0x3ab220cc1210831 0x484245444b8242) (w 0x122e0908eca88a3 0x2442251c1210b71 0x4841ad44af8242 0x12f60908d7a86b7)) (q (w 0x3aaa265c1210df5 0x48438444d98242 0x7b609081ec89d7 0x243a144c1210511) (w 0x48450745078242 0x147609089b88a33 0xbe220ac1210829 0x48436042f98242)))))) (q (q (q (q (q (w 0x142e090850a8a63 0x14d20bbc12102ed 0x4841fa45358242 0x15260908ebc87eb) (w 0x1e7a0f4c12103d1 0x48403d454f8242 0x15a609089b480f7 0x772101c1210405)) (q (w 0x4840d141dd8242 0x160e09085b48347 0x522d6c1210c81 0x4841f940158242) (w 0x486090867e87e7 0x149a2dac22f12dd 0xdec46d45b9942e 0x15941b087408b87))) (q (q (w 0xcec19a85f513ae 0x1c3450a84571526 0x85c44d87130f62 0xc8219dc0b10436) (w 0xf4c2f485dd03d6 0x169c4f88dad01c2 0xabc4b640e18a3a 0x254419d829101c2)) (q (w 0x26940be81570af6 0x433181b5088e 0x236c48a882b12c2 0x3864ad88c1128a) (w 0xa441578d2b12d9 0x55c2bd89510676 0x249c05889a505e2 0x256c070896f08da)))) (q (q (q (w 0x245441589610002 0x2542070c8c1128a 0x2c40d1818f831e 0x245441581b5088e) (w 0x1f6c49341a391b6 0x68c0f5c96d08da 0x38641580e1134a 0x3820d1c3f70581)) (q (w 0x38623888db04be 0x169c2ab813f0a69 0x85c395883512de 0x254422b83330542) (w 0x176c3868a151972 0x249c0588001122a 0xb0641580e108da 0xcea178c21b0929))) (q (q (w 0xbc416081570af6 0x2584000846d124e 0x38441582a1122a 0x1d7a061c95b0186) (w 0x16e429189ff0e56 0x4441508a17042e 0x25bc13182178162 0x245449388fb12c2)) (q (w 0x406188c106de 0x20ac23680e1128a 0x30c3ed896c8187 0x30e415846d124e) (w 0x11744b781b30369 0xb5c04883d48367 0x17246be8927074a 0x30c15081b301d6))))) (q (q (q (q (w 0x38441589450222 0x24423682f08123 0x85c0da409183a2 0x258447d800112de) (w 0x251441580e1122a 0x2c40c740e18122 0x38407589270b4a 0x24406189151056)) (q (w 0x11cc238882b03d6 0x27444e089fe8123 0x17f430382008163 0x169c5a08b730fce) (w 0xb0c42489790a3a 0x9b407684e28187 0xc9c341864d046e 0x1c4c38b89d51316))) (q (q (w 0xcbc3a440e18af6 0x30e419a86a30922 0x104c028857b0cca 0x2ffc5df898e81d7) (w 0x15ec028841301d6 0x2dcc76840eb8c4e 0x85447483dd01db 0x1ac43e180eb102a)) (q (w 0x374c16b82e30dfa 0x12640588d7f01c2 0x2544061896d0c4e 0x23040ab821b02fa) (w 0x258447d800104be 0x256c23689270122 0x16d44d288db122a 0x57a070c09111b6)))) (q (q (q (w 0xb7c548815b0032 0x1e4438d89d503a2 0x25e417985270f32 0x2584000845d007a) (w 0x3844b7891512b6 0x3ae048846d124e 0x3ac4b686ab03a1 0x249c4b780e108ba)) (q (w 0x9240ba40eb88da 0x6ba0bec30702bf 0x1e441b383610986 0x44c6c48a550f32) (w 0x15ec028841303fa 0x2440be8386831f 0x44b0818f102a 0x63402584e282fb))) (q (q (w 0xc3432781530df2 0xfc33582d705b6 0x26844f1874d07ce 0x1fd439986f30d3e) (w 0x2ac05987f90fde 0xb2c54a80b11182 0xa8c31386ab0cb6 0x63c40a817d12da)) (q (w 0x11b449380eb0af6 0x258447d800108ba 0x25bc07089150122 0x128c3f3403f92b6) (w 0x186c4fa897919ea 0x1dcc2a182b081d7 0x1e643c889671aca 0x196c059821b0546)))))))) (q (q (q (q (q (q (w 0x1b2c633808e82a7 0x3c4c101870f043a 0x54c0e8408f8a1e 0x25b404788151b12) (w 0x11742878f1301d6 0x245404889610002 0x11b4493803f01c2 0x5d41808170811f)) (q (w 0x384047803f060e 0x1dcc095866e807f 0x11cc01f8944811f 0x25442d381e6807f) (w 0xfe238803e81c3 0x28dc5cb803b0d65 0x1c6c4d083170142 0x149c3cc878f0e66))) (q (q (w 0x25e414f829305e6 0x1aac4b6803d0366 0x422e896f05be 0x86c2ac809112c2) (w 0x98c4608915134a 0xf62368927007e 0x1e82050c1531b11 0xe441c98581006a)) (q (w 0x14e4389874b04aa 0xd61998355026e 0x196c2a187130031 0xd740a7803481d7) (w 0x7042038e650aae 0x8244a886cb0392 0xb5c075870f02ce 0x2054370821d0aea)))) (q (q (q (w 0x6a44b6865b0142 0x3c4c0b289ef0406 0x117401e85c90a1e 0x2444b088fb0002) (w 0x24544a289a50ab2 0x249c01f82631182 0x13344a8403588da 0x12a440a403d8a86)) (q (w 0x1f9c4a88bf10262 0x442489790186 0x2d8a050c03f0122 0x1a0c402818702ba) (w 0x297438b871b09e2 0x4a411f82610032 0xf2432485990aae 0x27f44c581370c9a))) (q (q (w 0x66313821b0932 0x1ffc53d8a2116c5 0x156429b80190e26 0xcfc61c898e8033) (w 0xb8c37e80ed077a 0xdcc00c82d705ca 0x14420984f912a2 0x187c4b088fb08ba)) (q (w 0x2444a28915007e 0xd410d8499124e 0x66000896d0c4e 0x5dc1758061189d) (w 0x85447487e701da 0x6446040c397e2 0x284061881504be 0x245401f846d124e))))) (q (q (q (q (w 0x8bc4b78035128a 0x5c22b40198122 0x329c4a183330ee2 0x169c460812912de) (w 0x29bc0168d790b4a 0xfc000845d12a2 0x190c00c88db006a 0x2514048846d124e)) (q (w 0x15f42c38116802f 0x245401a800108ba 0x249c00b802d928a 0x5e00c88db08da) (w 0x101c23d81850725 0x155c2f6835d0666 0x3442d5897f08d6 0x1f9c1ad8489087e))) (q (q (w 0x2860f7896116e6 0x7bc05085a919f5 0xd6c27386668143 0x17b42f1820f0b7a) (w 0xb5c07685a9084e 0x189c4ff80a104ae 0x1d2c1b980ab0c3e 0x230426687ff0f22)) (q (w 0xa8c463881502be 0x44a288db0cb6 0x25b4048846d124e 0xc04090403f807e) (w 0xfc4b7850f0143 0x254440a815f1182 0x11b4493802d118e 0x236c00b896d0546)))) (q (q (q (w 0x245404880010032 0x11cc2388035128a 0x5e13288b28003 0x297200cc2a11069) (w 0x2016c3990bde 0x4c085400188ea 0x1ac2db83e28027 0xfe20f86c6806b)) (q (w 0x1ae1d5841d03c1 0x1522048cd331da1 0x26ca061cc631dce 0xbf466a40eb897a) (w 0xc046998344822f 0x84c5a541538c3a 0x136c061415f8852 0x9dc30c895a8187))) (q (q (w 0x230417a821b11de 0x24dc48a84e705de 0xff402141658002 0x1dc03741719486) (w 0x173422c84ca80df 0x14742d38ca70bca 0x12ac305846482ef 0xa64382877d0f5a)) (q (w 0x5dc4a8857d0db2 0x1a644ad84eb1056 0x24dc51f896111f6 0x13bc44689150002) (w 0x28fa0bec001126e 0x5f60be800108fa 0x2a2c23e81650e01 0x97c460885d0e32)))))) (q (q (q (q (w 0x5f44b78e5912b6 0x44b68a3f0b86 0xa342c5416591b6 0x11a429e87cb07de) (w 0x268407387950e02 0x28bc3f787f7130a 0x13bc48a88fb0972 0x5f6000893712de)) (q (w 0x25ba0c7c31b1645 0x25ba0d7c4b11512 0x6ce27384ef088a 0x254433b813110cd) (w 0x223c2e482f50c32 0x86c13b895b02fa 0x24dc48a825f1182 0xf0c065417d8002))) (q (q (w 0x1fbc382878f0c96 0x2a1c25a84988197 0x14ac23483ef0b16 0xb8c065898501ce) (w 0x86c31387ed05ca 0xd3c1ec8d2081cf 0x12b410f87e7023a 0x4744288926823b)) (q (w 0x2544098857d12c6 0xbd420086190cee 0x25bc3a2888f0b92 0x23ec0be882b01ce) (w 0x86c13b895b0366 0x24dc48a825f1182 0xdac4d5411d8002 0x1c4c4fe86d90a96)))) (q (q (q (w 0xe0412f88c110ba 0x6cc08ec95b023a 0x2f320bec001126e 0x6d617a83b11dce) (w 0x23042ac80e712de 0x24dc47d825f023a 0x5944d2817d0002 0x126c26c40e791b6)) (q (w 0x256c0bb8950823b 0x1e3c34f84770db2 0x24dc4b68a3f0f32 0xe720b2c9150002) (w 0x5f610a8c170936 0xd8c2bd81570059 0xfc0d1402d8436 0x85451f817d05d6))) (q (w 0x59408f881502fb 0x97c460896f09de 0x20ac28a8937122a 0x44b68a3f09d6) (w 0x2cb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(1,93702598165064096694992915),(2,16979255381),(5,936850986806395013),(6,14631420108),(7,2040039),(8,9798992004),(9,8486502177488483000361),(10,1148538312039997492),(11,136903425425462),(12,96718751479049957876867101),(14,257513593650417501797993324549),(15,8322211925),(16,126032730542822310992363525),(20,4828476134962264234462901205556925385846882309),(22,2576121063724821755387402550419497),(23,9408852909568586104989),(26,69219120677191388044304541),(27,589330793846625478553500041268),(28,6652887865707129181352586371047442),(30,126039666842888936840765493),(31,13892976785),(33,963883583378350223),(34,9076870067985174675633),(35,4612122919273859915805),(36,96768164659240),(43,126035128835749417312296977),(44,37782658519626953905217568),(53,136354543141071),(54,8080633277118822875268),(55,7674777891946695368836),(61,999903582424899716),(63,172881056593825229180821824692001907785772),(64,113260906021007),(66,15033172055),(67,11437553328486693134374),(69,106690655276233193636855816),(70,9408956473662612619316),(71,69293392386899705629063422469372026921),(72,9150598492535712628893),(76,3099219652964123844614),(77,1117012568382734481),(78,1531277205459083332),(79,1270064574820999191),(80,1148539963052368017),(81,9076816015442857910427),(88,38387896242242555535286345),(90,1918587496001439842308),(96,9150566955790159380496),(97,1148557009845133469),(99,17114554551),(100,324018750575533299625196843059971100861293675057135622),(101,560806112347834887523251261998315533090857),(102,990898031430885521),(105,115461271560339),(112,9335169514413761994852),(113,74357719596936201887989905),(115,9150021944912191594518),(117,1148557007965839517),(118,9150553447743211683997),(120,9298154414233064145051),(121,1753174),(123,122609439473809),(126,4686035998006323953693),(132,103915459944500),(134,11806479192864413949969),(135,38388006895683748143276049),(139,123708951158959),(140,51509734987502575441508606129801043986),(141,14647097636781151133702),(142,5152358504695366119788152444133521),(143,12986944728737324965905),(144,9408839381175034421393),(145,96216999362600),(146,1950163646374445088),(147,314474552489432276285918814263),(154,1720444882952609847),(155,69291121002170078143932641155968933973),(156,3456759802112935789787084583571171159027449877),(157,10773348927599370608644),(158,95118829854760),(159,125905692565544),(160,631423777755140872549398274111),(161,4990044760015360108759078902612101),(162,125905692565556),(163,125905155432500),(164,774709854475821097),(165,1026915284114505769),(166,1026911433608568873),(169,1148541614937268381),(170,3568292112821534100119627774984186879459794973),(173,38387195238936259928244256),(174,4095636594410358448172),(175,9150490370406500933672),(176,10847144907794660253702),(177,8458074319959292453412463599534124),(178,5152346118040421818742546549350441),(179,76170148901982388362551436),(182,819750800901324841),(183,1035927981531652137),(184,9371954913422150787262),(185,1035927981531652230),(186,1116998272918396969),(187,1139537714687418561),(190,76776124715046116880031889),(191,1000349247404609903721594560550),(192,31435871780660140451487751),(199,8117436692175256789137),(200,125907840344240),(201,1108012517295775942),(202,8449626707035758698537),(204,12581242458804897357860),(205,38387453493361539474243616),(206,17614096561584327188257083269163991089),(207,28412966863738020437499911),(211,103669226418631032005124134),(212,12483674284),(215,628948497969912202083290284054),(216,114859759342613973703311405),(217,9150625498183242604631),(218,140204377432257),(219,1076487318427664566),(220,1761376),(221,103366039732276),(223,15973613741),(226,9408879935012694573097),(227,122060555919514),(229,9298230995219213844621),(232,16643440680),(234,959367336481046660),(235,3984960646211910934569),(236,4095636594410358407207),(237,314468810091766587698415312928),(238,140204578758864),(239,120410818969757),(242,11806353092076122742801),(244,1148532264726044724),(246,9335092953769516966033),(255,1499188),(259,9371954913421479501969),(260,936843840786145320),(261,120956816408637),(264,103064763508823717417771046),(265,11879456808),(270,1148539961307439245),(271,121510330744989),(274,102815344336948),(275,12013690932),(276,9076725928604957122704),(278,16643702868),(280,578520902354251256326222122609544324784136),(281,314467903397401870129397424169),(282,172884213692896523706361996572115471867945),(284,11363464595622852853780),(288,47834460495901),(289,8296317647994327530687072294838290),(290,12684927028),(291,15089999660526313381934),(293,11363649242107861958661),(301,139100906020916),(302,3300654585889090928969156612836980741860638724),(305,1499176),(307,1581108),(308,257522055762161382530610438152),(309,122060489080989),(310,14610384314609596538926),(311,38388006895683748143300637),(313,2039848),(314,1135012671898484789),(315,31133049917338539434254358),(316,15237906891035434999890),(317,117108525654068),(318,255041945254959779763485745174),(319,15237452002731508555814),(320,126035017979635242799349786),(321,139100905775156),(323,138552828133500),(324,15101190289),(325,9150566957440702750860),(327,2150098843603716459575852614696964),(332,8782545833105299738314094001070109),(334,14020088505352482938909),(339,124830113842981351662739478),(341,15101231188),(344,2150183025642303247206571399487492),(345,106115557081245),(346,1531271707766267924),(347,103915527053364),(348,139100905914420),(349,2535563671855190644012429787316228),(350,140202162667718),(351,112709673779240),(354,118208037281844),(355,1000352269719158940293994381341),(356,140204712501300),(358,512560070679870683213390626860),(359,76170444067899767201562677),(360,115459056885812),(361,37782916774043986040168465),(362,117108324327476),(371,171523084265777589059811838985334428180521),(372,38085074311363111413989420),(373,12953575596),(374,12986944728737325260817),(376,9298276022415903875125),(377,74961444303641619443818536),(379,309517049787042104611669819408),(380,140202632208556),(381,1071986467646447789),(383,257513593465923039463133675537),(385,17114456127),(386,9372022455321329352886),(388,255046176679795873351960272937),(389,14227914836),(391,9371945894127060000910),(394,140204712886445),(401,262473514794769751731304177668),(402,89766579484054497595400233),(403,567611759686261083829213983907959919706132),(404,30226798351064124178899015),(405,125905692573736),(406,963883583378350214),(408,936843839980740648),(411,140202430939293),(415,4021840609816753848364),(417,15503982688),(419,876646),(421,1031448572971753524),(424,1031444175261311109),(427,140204712845364),(428,1026932878649892996),(429,999899734134202513),(437,1032479775385655817067420942380),(438,6715317451105015078933),(440,139654687866964),(441,127008962699471),(444,1035945575865450695),(445,1581096),(446,1711436583985127484),(447,122059683774609),(453,6267574083974059259697620790468649),(454,16912449588),(455,69288159443514898147943011749539758086),(461,1112493574183149725),(463,10256777044790457065478),(465,96759707918373),(467,1148553159809286316),(468,15053020595190753755202),(470,4685909891720541683777),(471,63144820480370397701593152072028954656),(473,112712895144081),(474,2576128489249363496369355745583157),(475,1148553159809417388),(476,12986944728738264948768),(477,4612077878327770497053),(480,25692699261630871540932613),(481,114860939934234693262360653),(482,1148515222295814196),(483,38385793097221177249865748),(485,2535563662182935433296210846433284),(486,3579091736499086163988),(487,126034501605920164077404172),(488,1878068120661958733),(490,15973589168),(494,113812205600913),(496,14093884498192760496175),(499,14093884498193162969135),(500,8458066892318872296220172021776456),(502,76473339781261803480842292),(504,12953534641),(505,1148557008570081332),(506,140200686092474),(507,1139547059999383758),(509,106389051217826614836723729),(511,936843840786145422),(512,140203236270257),(514,8781663611061588770958),(519,123709689569484),(522,12819341489),(523,1139548159443722414),(524,1148557008100360244),(525,267917366304858986892813368242517855957049888458981442),(528,9335115471767049961629),(529,14905446628856040898589),(538,4612122917624860950560),(540,89464347903048400192700433),(545,140201625632913),(548,1148553159809441949),(549,12819292332),(551,63473212966837899587181743815665393708),(552,1148513574035103796),(554,1031422182813835316),(563,37782658542155949306093600),(571,124825391327875845084078121),(573,446468079780808867878734050117595882135570),(581,999899734268543133),(582,1031444175731146949),(584,257519336601526065335468851208),(585,2576175537922622588514282166984740),(586,9298276022415903858738),(589,76775054650748760147484817),(590,26297162171439285639913479),(591,1126023616599310493),(597,8376949633909195151592244694401028),(598,140202431127709),(599,139102986289309),(608,139654687866934),(610,89462466222551896017911816),(611,140203706269875),(612,1139532216055480524),(613,139102986444974),(614,126038965866614135877804085),(616,7707625171273383336068569576620076),(618,38386973832963681350492182),(620,1139531663682019473),(623,125909249400884),(624,2109625638609076444636702149255176),(626,127008962355252),(629,139102516682909),(635,3800421137435417001991),(637,140203236532443),(638,112713432309933),(642,631419243951203861272698716201),(643,17114325164),(645,120959232516253),(652,1148557009710989532),(656,15034138720),(664,12483698833),(669,1012731670886960647221872500768),(672,981897980276875409),(673,126035128835760413234176053),(674,3099179116718851170310),(677,11363757329598632009769),(678,16710942784),(679,17114456236),(680,981899079788503185),(685,1540282755446136851),(686,65803925514002631188525785215066701853),(687,8377266583734090169039231071543351),(688,8377402720568368475406257415856166),(689,9298226491619586474129),(691,1022571721747150195295640870967),(692,869299193499730077),(693,12544240881519320178708),(695,130857387475110),(697,13208364209366676987945),(698,1148530067917480081),(703,37783433323421443952320585),(705,140203236532264),(706,12986944724889437282336),(708,32946918338680239438708780),(709,33551455035463848864268334),(710,11363757328498919055401),(711,227056332455986),(712,12987079838376689066064),(713,1139532215585316948),(714,3136189716049103593478),(715,124825428261900238379884582),(720,4575283477618826264620),(721,1639370194458083372),(726,6004066187765873623825390940586025),(729,1387214792129159188),(733,1648386740299874350),(738,1648378493358686254),(739,29961965646353113902888719171839629873414008258626),(745,1148548762098712766),(747,37178453918299661143810121),(751,1148553160883134559),(752,540419576098433886984191124404908700254212),(757,4685909891720541544477),(765,11437553313092724973609),(767,1148548762098589886),(776,3136266277794537988117),(778,65965028594442885849791366539604541461),(779,9150657026126594252839),(792,114358941220999),(793,14905446628856175190060),(798,1148553160883421371),(799,309514329740872973494287368224),(802,8117414167029220417588),(803,126034243351505880654094372),(809,38386604889082705694171191),(810,959379433189515409),(811,108202661339699891323461673),(812,38094623734682178902118509133009380527667413401604),(813,4612100396326712680468),(814,3456759802611396243640586916833859183545827332),(816,122406174444905658178486278),(824,99135754568058423864770628),(825,4612122919274396745760),(826,99135754568062822179741766),(828,99135754568063921825587208),(829,140203706269886),(832,1751936540138848260),(834,1769950938648330244),(835,2531928083851478387790137178115815679361680102771778764844),(836,1860020734655873062),(838,1823994134176776196),(839,3318039),(840,1842008532686258180),(841,4259615214474626482376950595803867541219426348),(842,15385147558008749203476),(843,29319919527918515348176916),(844,31133308234815862091358230),(845,314473646274736963220765335593),(846,31133566403654604560670725),(847,3547445),(849,99135754568056224505733137),(851,15975348768584748933125),(852,3318029),(854,3481873),(855,115464222261430136812830767),(857,262474118076930293647676858374),(858,124826092160020613624643610),(859,16644743264),(860,3252501),(862,1148544913942257870),(863,3252503),(865,139104060145843),(870,314474552489409746191140593681),(871,3350811),(872,2629917),(873,426024),(874,1035949973509300414),(875,3318049),(876,11363649245956488470569),(877,38386973832974677137874972),(880,112710479126568),(881,3252519),(882,37781330218940160975093792),(883,3350823),(886,17114456239),(887,881489780646695517812570234948),(889,3547433),(890,119860794851473),(891,14499618272979467206722),(892,1783483730447679532),(894,1819512527466643500),(895,1842030525603495980),(896,103372308125991632708026390),(899,3579060206902842753046),(903,119857304707112),(904,119860593524838),(906,3137847),(909,3547447),(910,14942340130748496445506),(912,16710631478),(913,127008761110703),(914,257511175503540295367743766536),(915,139104865755350),(921,3547457),(922,99135754586083817758990406),(923,37782916796576829731733536),(924,172881056756032506483387056553678235385860),(925,886396201694690895436865437737),(927,13134536697924534214661),(929,9150575965740274655389),(930,17114456257),(934,3449161),(935,3481929),(936,3514697),(939,224307217989731),(940,14610298737421724516418),(941,216060880781411),(942,1878068121400131634),(944,954875284611965063),(945,117110270566547),(948,135804451725508),(949,122058542899357),(953,15385147558008749203492),(957,15237582629110666403887),(959,126035128835757662777286697),(963,4685909891720541708343),(965,14942785995908504469570),(970,3514721),(978,126034501659974905484714052),(979,14056905430107952029764),(981,591793068823685046524677890089),(983,1135034113918247005),(985,16643522612),(989,123314344747334449559576642),(990,973052910991602402545413726274),(1004,1860053722890649650),(1005,68725181423645),(1009,125909249663177),(1010,51177427936563469212387985891740778502),(1011,136354073264332),(1012,1040457421293019302),(1014,38388006882169101574660118),(1016,12986944728737727979552),(1021,12986944719391476154397),(1022,11806488200064071442464),(1033,262470492369558262365773406226),(1036,38388006841624609830600733),(1037,11806208971389616332832),(1039,11843381705806361255968),(1046,4612122911576070422557),(1048,421971238626495623837783361260723659489286),(1050,96718751479049958212427805),(1052,11806208965891655467037),(1053,945824577910268267328631742508),(1055,31133566511758590756855849),(1057,115465919361883271307444302),(1058,1117018058960478249),(1059,115465919361872275654205518),(1061,63145470000283397004500115044417675293),(1062,140200686092433),(1065,3099219652963989602310),(1068,1878069770868924493),(1069,12987070831176427577376),(1071,14647106643980540108804),(1072,4612235510912603635741),(1074,15385052987366054699085),(1076,37781330218939061262123040),(1078,2109625644049759195789689912344598),(1082,19647258416744840498020384),(1090,74357719596934553090506952),(1094,16644579382),(1095,9408879935014238224577),(1096,1491011),(1098,63145470000283397004486604245535563805),(1100,130870057143776410199203876),(1105,2535563670948496279326200072478766),(1106,15385156547615750807578),(1107,103374594950229797806350343),(1109,2039860),(1111,96766755176529),(1112,136901412061238),(1115,1531277205459083284),(1119,136902620020800),(1123,29319845655362830996938769),(1124,15938450802129557405769),(1132,136902083084340),(1136,122105418783589787157012497),(1139,257520848017014461657402974216),(1140,112711754293393),(1141,15384967400829514850324),(1143,1148557009710989502),(1144,11363757335096324431892),(1145,1720444883154198590),(1146,12617996332615961337863),(1150,136349240836228),(1154,255046176163273525740431646761),(1161,8449568142650095313029),(1164,4612122919274396909628),(1170,29319919527907518755242016),(1172,8782545832198088765692615363829798),(1178,309521885785499995704404811836),(1189,76775054650748760080130183),(1196,1400652473018236964),(1201,11363649245956354228265),(1209,12618036868861838114889),(1210,12618036870511105556559),(1212,139102919516317),(1213,1720444885033271358),(1216,136354543165644),(1217,3416421),(1218,3383639),(1219,38387453520386983515840553),(1220,3383607),(1221,3416445),(1227,1013422079700615325),(1231,38386973855493776128262164),(1232,3383679),(1234,524328),(1236,688200),(1237,16644644948),(1238,786504),(1241,140204712886460),(1246,29319919527919614859411478),(1248,3137889),(1250,250085953045711798476992749576),(1251,103366643654796),(1255,127008962617540),(1257,9408879935014238273736),(1258,3416405),(1260,29319919527919614859722784),(1261,2892097),(1262,1445708813008764960),(1265,3449173),(1267,14093884496543291547703),(1268,3137857),(1270,71334740861516989099909253),(1273,262470492037476332793191841836),(1275,12544222866021097775177),(1277,6653437518339196800118881595760708),(1278,3416373),(1281,6896281736338326593711902633803780),(1282,56494339984085082871243868794341441542),(1284,120410818715788),(1286,704584),(1288,96718751479049957876768785),(1290,3514709),(1292,3383655),(1294,38388006895683750760792096),(1295,9335052421375286984858),(1297,4685909893919564873760),(1299,4612235510914549817373),(1302,1391681012522254396),(1305,136903425425460),(1307,11437553318590417354790),(1308,38385793119740276106379296),(1310,12544348975607361216585),(1311,139104865665236),(1318,3449175),(1320,1724930340168548422),(1321,2892105),(1322,257520848017045989606123896840),(1323,257520848090832965900962103304),(1324,114362699776071),(1325,65803722637912206327439342975991750722),(1326,38387896201690914952200230),(1327,1396163717401862163),(1330,3449129),(1331,38388006895683748747452445),(1332,1589839396126556220),(1333,37783433305410893599178784),(1334,1387141674270367780),(1335,9335092958719869878472),(1337,12618144956902162448454),(1338,139103590383780),(1339,12987079838376621506589),(1340,136904633532488),(1343,15237573608719084118071),(1344,38387896215219308503482400),(1345,9371945894127059976334),(1346,2695479),(1347,4095636594410358423596),(1349,3514711),(1352,11437553318590417379366),(1354,1711437685778513980),(1356,1589806406750928928),(1357,29319919527907518889558048),(1358,1531274456545656883),(1360,1540282755446382662),(1368,28412966863738020437475350),(1369,130855776870576),(1373,12544240884268099321929),(1374,12618144960200965808201),(1376,15385147574503101579341),(1378,37783433354950489835978772),(1381,15385147558010427047996),(1388,89464237222577361335427080),(1389,1878051627853185044),(1391,2576128491667288976621953020477446),(1394,1148553160883396798),(1395,309517654545131344502293340220),(1400,38388006873149807557795872),(1401,89464237222577360865640456),(1402,120958896808083),(1405,115460667580563),(1408,29319845686888028522807328),(1410,2535603289261842402432283144724521),(1421,13960077457),(1435,31133234447846165530722324),(1441,140204511650014),(1448,262470492295739760873408970758),(1449,123706870472844),(1457,1720444885033402430),(1459,93701159967618915289718806),(1463,108202698242201285109932073),(1464,9408979024651333779644),(1465,136354408882380),(1469,122060555919507),(1470,140200686092464),(1472,68916889244808477935108253),(1473,208915598762076),(1475,1711436584052023325),(1480,37480722203628425615786028),(1487,16710983744),(1492,1711436584052072507),(1493,1148547662855405744),(1494,13208337187768711176199),(1503,1639370194458026028),(1515,108312969494662),(1516,10920940888539839766533),(1527,113811265822860),(1533,14905446628855839596585),(1536,38387896201692564689485856),(1541,1139547059999326365),(1542,1139540462862303419),(1552,1720480069539577939),(1553,136354073288905),(1554,13892722828),(1555,139103590383803),(1558,12618036865013211799574),(1564,122408425186410819356295234),(1565,4685896367176019271718),(1567,1535794549719973938),(1572,12987070831177568362525),(1574,19647332235249081641074710),(1577,13023869716791220813832),(1581,38387896273767753061204000),(1582,1720444885033402462),(1584,990904630581108881),(1585,140204712829133),(1587,96766755176583),(1588,871608923411475773052359835680),(1589,140204713124047),(1590,12101960372664677203976),(1593,11437445232199360462895),(1595,12102005474083973177412),(1599,14020088513050138124341),(1601,11806353092076257116189),(1606,125908041703600),(1612,309514329740872988338164072470),(1614,120960977641668),(1616,31133566520768538924982345),(1617,129757876101284),(1619,129757876101316),(1626,15200585535083281694728),(1629,4612122917624860639254),(1630,1396163716931960851),(1631,6004316231099598000573751083728900),(1635,12986944728738600329245),(1637,17114579119),(1639,123709958094993),(1641,1148544913740783817),(1642,123708951216303),(1648,140204712960220),(1649,1031445275242807429),(1651,17114456254),(1652,9335178530960543547549),(1653,38386863053417298511839264),(1656,67),(1658,140204713099439),(1662,11806353092076256960529),(1663,14093884498192558989367),(1672,1441256895997812796),(1676,115457101809195093984813111),(1681,11437553318590417354774),(1682,2695489),(1684,215421516141055859897210675204),(1685,140204712960188),(1687,140200014921894),(1688,11806479192865823432736),(1689,123709957972125),(1692,1013422626637562001),(1693,3456759802610970310560007358970267057571020804),(1695,140203236565190),(1698,2576128490155799620174094440783916),(1705,15089819494550180372486),(1711,14020088513049064382509),(1713,1744982),(1723,1950094376940568624),(1724,139103724937380),(1727,4686022490505305563183),(1732,12986944727637813633041),(1733,127007553347760),(1734,124809335447748),(1735,16710811732),(1740,51177306242105847302383458256748167174),(1741,1148557009912447198),(1744,262470492037476332790507159556),(1747,1000352269719158943043713048608),(1748,99135754568063921825587268),(1754,116010960257179),(1757,119687567288493311217205314),(1761,1022421581635739802),(1765,140204511649982),(1768,1108016365720846471),(1770,2150158273491163044391432973639684),(1778,107598235323386772274356229),(1784,124826276812127629019258942),(1785,97020982960991158001016894),(1795,103364630364253),(1806,140202833838225),(1810,14093884496544365289527),(1811,104466155282574),(1815,14905446623357811671084),(1818,10920940892388331790341),(1820,14020088496555383365692),(1821,14610298719827592028177),(1824,243207025469734916),(1826,108862792409223),(1829,119688268305299409180672066),(1831,243207025671061508),(1834,1711436585126035507),(1844,108202919607636518030991401),(1851,15385039471619370270793),(1867,12617964804669790674951),(1891,126034354081518715711144013),(1903,1117016417478754461),(1907,140204377366732),(1922,255044968012293734397450125334),(1929,140202632241309),(1937,125907840344228),(1941,1108012517094318255),(1947,1540340480276619346)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b9c1fb8ccb0995 0x26940b28c630e8a 0x44b68a3f11b6 0x44b68a3f08fa) (w 0x27c45287fe82cb 0x35144f986cf12f6 0x11dc65a41a38752 0x104c02883630af6)) (q (w 0x1f4c3ff88428383 0x117c194871d0eba 0x4d419f41c986be 0x26843bd854b0c96) (w 0x1d2c3a4869f1316 0x86c0e483970ea6 0x19e40d141e18c4e 0x1c2c0fc81f30e9e))) (q (q (w 0x1440f086d904d2 0x7042098919021e 0x162c24941a389de 0x217c52e812f05ca) (w 0xf942e587590c2e 0x13bc10d896111f6 0x256c3138001126e 0xd4c3b4814283c3)) (q (w 0x654036848c8287 0x782036c5370286 0x72403685cb1566 0x142c0d1857d12a2) (w 0x258447d84a1096a 0x246404186270436 0x249c087882b0826 0x13bc0e0895b0f0e)))) (q (q (q (w 0x97c460891512de 0x1642036c001126e 0x2454209806d14d2 0x25bc3138001126e) (w 0x1c144d0884280db 0x72438e86d90fa6 0x40a041c21b06be 0x44246807301a2)) (q (w 0x5c40f08143032a 0x13bc31380830a2a 0x1e1c49388fb12c2 0x449b891512de) (w 0x43e4ad85371182 0x1a1a0a1c18f05d5 0x1fe409a864b0b3a 0x1a7c4d0877b0e9e))) (q (q (w 0x254436c87050e16 0x258447d8083021e 0x24dc27789151182 0x20e4b786270002) (w 0xb46bf82e30195 0x189c277821b08ee 0x43c4228082805b 0x12e441580cd0286)) (q (w 0x205425084a5096a 0x24544b7802d00da 0x449b825f1182 0x29b409a8830805b) (w 0x1fbc38d869f1342 0x189c016864d0ff2 0x258447d896f09de 0x97c46080bd0176))))) (q (q (q (q (w 0xf52016c001126e 0x1f9c5be82b30ba2 0x249c41584ad0a16 0x1d1425084b10972) (w 0xea45df867080db 0x1a0434886510f86 0x1edc097898b0ea2 0x39a42a58a6d0f62)) (q (w 0x24142de857b0716 0x6cc230867b12b6 0x23ec27384e909da 0xbd405e80bb12c2) (w 0x1b62041c001126e 0x372c4a88625145a 0x1eea065c001111e 0x2f6428f86290d22))) (q (q (w 0x1ba43c785b30c9a 0x55c23b838b0fde 0x32c4ad83630af6 0xb417a806d0106) (w 0x2f405d896111f6 0x24dc48a825f1182 0x236c07389a50002 0x12c44d5402d82ca)) (q (w 0x29b409a811880db 0x1c6c34f89a10ef6 0x1b432687f90fde 0x24dc4b084ef0c4e) (w 0x1b612f88c10002 0x20e1c084b11351 0x32e36c85790715 0x167422f827f0e75)))) (q (q (q (w 0x14cc06587050f62 0x55c36c877f03ae 0x52401589c68197 0x3c8c27e83f1063e) (w 0x125419b87e70322 0x190c12f88c10436 0x254423e82f50e8a 0x20c0da895b0196)) (q (w 0x230405d806d12de 0xb4000893704be 0x269407388db02ca 0x1b65288666805b) (w 0x20e1b1857b14ad 0xa62065c00102f9 0x1e640bb89510afa 0x20540e0811f12b6))) (q (q (w 0x2584275882b0196 0x24543c3892709de 0x14544d2825f1182 0x236c000893712de) (w 0x1f9c034807a8197 0x35141f285130e86 0x25bc4b088fb05ae 0x941c9406981f6)) (q (w 0x4bc11f835f0812 0x1a7c3a689f3009e 0x201440081510796 0x1fb44bd8a5d0176) (w 0x128425284b500d2 0x86c277896111f6 0x77c156829b0c4e 0x249c14882af1056)))))) (q (q (q (q (q (w 0x25bc28a89150f0e 0x1e3a012c001126e 0x13bc2098591054e 0x1c1c5438c5a80d3) (w 0x1bf436b8069022a 0x1a643f6895b05ca 0x189c277891512c2 0x2704421406992de)) (q (w 0x13bc20981c10b22 0x1844a581a8819b 0x4406688150286 0x1bf43ea868d0036) (w 0x14544b088fb0dfe 0x24dc48a825f1182 0x1c542fd40e792de 0xbac03d410f87c2))) (q (q (w 0x39c1f285130e86 0x2bd407d80f9019e 0x1e1c49381df0a2a 0x24dc48a825f1182) (w 0x1bf4346801b12de 0x40a073c8fb12c2 0x18403b80ef05d6 0x33440a821517de)) (q (w 0x1f54073821f07ca 0x2ec05e810f0dfe 0xab4415802500d2 0x25b431382af0536) (w 0x23043c389270196 0x236c4b089a504be 0x25bc48a802d0522 0x2dc2012c001126e)))) (q (q (q (w 0x44b68a3f0e8a 0x94016829111b6 0xfd41cd844880d3 0x256a065c4e705ea) (w 0x213420088150382 0x97c46080cb16fa 0x1a4157882b06f6 0x449b8915004a)) (q (w 0x96016829111b6 0x449b801f1351 0x92a034c0250702 0x1dc4208833f0d3e) (w 0x22dc34b8ac510be 0x67c08a811b133e 0x249c21784b103b6 0xabc01288fb08fa))) (q (q (w 0x1be410d862709de 0x269408786fd0dae 0xab4000893712de 0xb4034829b12c2) (w 0x142a065c8db111a 0x3365be8745043e 0xb9c77387e312a1 0x33c6e1895b074e)) (q (w 0x6d410682050736 0x25845be83f505ea 0xdec3318001126e 0x249c46d825f1182) (w 0xabc41580cb019a 0xb4148802500d2 0x277400c402591b6 0x18b46d0402d8222))))) (q (q (q (q (w 0x300440f840d015a 0xa8400c802d078e 0x2ec16f84ef0222 0xbb200cc4d5017a) (w 0xe4a016c1131532 0x1c143a482390a8a 0x1a616f83631be2 0x32e10d89591521)) (q (w 0x16041c880c90ea5 0x32c0b086e70f82 0x1a44ad856f06ba 0xd6429c80490252) (w 0x101c21d845b0666 0x1c3c18281e300b6 0x6940e781231636 0x84c26c86e1023a))) (q (q (w 0x924277802d102a 0x2ec00f82df0436 0x28fc26d84d5017a 0x245400c882b12da) (w 0x24dc28a88fb12c2 0x25bc01283070002 0x2a440fa86b2805b 0x1ccc38d8df1062e)) (q (w 0x44c17687990f1e 0xa4c0ef870f102a 0x13bc0168291053e 0x28fc26a80bd05be) (w 0x245400c882b12da 0x449b88fb12c2 0xc1c0ba896f004a 0x28fc23e80250492)))) (q (q (q (w 0x26200cc00112da 0x1354478823b017a 0x299c40286db0d3e 0xb7c00c82a31a32) (w 0x25bc27780250436 0x320a00cc001126e 0x742016c4ef1be6 0x104c04140498032)) (q (w 0x2fec43a406980a2 0x2fc720868f025e 0x25cc0ac85f9086e 0x25844c285970e02) (w 0x15ec088801909de 0x124150802d05b6 0x940008937122a 0x16141d4402d92de))) (q (q (w 0x1e3c29d87fb14ee 0x792041c1110e52 0x2fa04cc2ed13b6 0x17cc1b2823d014e) (w 0x210c4fe8a7308ca 0x5543e6872b108e 0x29dc2c286f70d7e 0x44427787fb0aba)) (q (w 0x20c4d089850542 0x2fe72787e4814f 0x2bcc2168ce312a1 0xd94025803b08c6) (w 0x1bcc00d84ab017e 0xfdc4c287fd0d3e 0x7bc64182d707ba 0x29c3cc87330632))))))) (q (q (q (q (q (q (w 0x258400c8083005a 0xa8404c881511f6 0x17ac49389150092 0x94088826f12da) (w 0x449b896f09de 0x2fe0b58e448077 0x84246825d12a1 0x96406280d9029e)) (q (w 0x10f411580a508b6 0xec05f8011012e 0x25b449383dd07ee 0x256c31085eb04de) (w 0x7bc16d86f30f22 0xb5c0b881110632 0x29c3cc87331906 0x23ec4b08083005a))) (q (q (w 0x26440a80191182 0x13bc48a80490542 0x14544b78025126e 0x308423140218002) (w 0x26844c2835d02e2 0xee26d81ec805b 0x20e474803f0fcd 0xb3c04bcc25043d)) (q (w 0x282401d8083041e 0x1d8c05f801100b6 0x230401688151056 0x245402480990032) (w 0x9418384ef0042 0x449b851512de 0xd942ca865a805b 0x7c0d783ad0f5e)))) (q (q (q (w 0x245400c8927147e 0x944b78001126e 0x83c474828a8107 0x2fa052ca09059e) (w 0x18447e844b02e2 0x2a5425080a500b6 0xb401d87ef12da 0x205441580830ec6)) (q (w 0x245428a80490132 0xc1c000893709de 0x2304012896f0042 0xbf4103402d8032) (w 0x20e26d84d88077 0x9418380970149 0x6a40398e26812f 0x16c03088fd0896))) (q (q (w 0x1d8c01d8083012e 0x256c1b183ad124e 0x13bc04c8815005a 0x245400c88c112de) (w 0x12428a8001126e 0xb6010882b004a 0x44c17681fd0115 0x205402a80510826)) (q (w 0x25bc27781ed01f6 0x12448a80191182 0x28fc26d89370522 0x9401682a312da) (w 0xee010882b0002 0x126a034c11300d1 0x33c041853105fa 0x205451f84db01f2))))) (q (q (q (q (w 0x25b401d895b00d2 0x20ac01682910546 0x145448a80490042 0x24dc4b784ef004a) (w 0x8600c88c10002 0x196a016c3811351 0xa8c25881af0c22 0x24dc016801f075a)) (q (w 0x8400c896f0002 0xa1450f4019804a 0x180467381a90fce 0x26cc28c8417062a) (w 0x866658c630c6a 0x362467381250f31 0xb601084a107ee 0x9415081110032))) (q (q (w 0xac201dc91509ce 0x1dcc02b8d31015a 0x18ac4f987330d2a 0x7ec0fa87990f22) (w 0x12e44168d8914d6 0x258447d803b12da 0x9446082a10222 0x449b84ed09d2)) (q (w 0x25201dc9150826 0xfc1fb404980ca 0x139c00c82130042 0x904493803b102a) (w 0xafa01fc001126e 0x166439b405780be 0x17409e8407039a 0x36c0d440698662)))) (q (q (q (w 0x42c08387e700ea 0x180c1db408386fe 0x20e28380828117 0x25b425c805700d2) (w 0x1b4418940578426 0x15416b80c501d2 0x1cc633810b020a 0x1f9c03282be80ab)) (q (w 0x1d406b80d90352 0x1a61bf810b020e 0xb5c43483a30dc9 0x15c02a801100d2) (w 0x25b413a84b90426 0x139c01d8815007e 0x44406f8019060e 0x904493821b0542))) (q (q (w 0x449b80251182 0xfdc1818a9a8077 0x318c77380210942 0x1a7c4948d98807f) (w 0x2ec05e824d035a 0x2a6c492863f0f32 0x25b425c8c491932 0x258447d803b007e)) (q (w 0x86c15081110032 0x944608241124e 0x24a01dc001126e 0x153c20f8077041e) (w 0xb4010881507ee 0x5d401d4021924e 0x372016c025060e 0x2417c81a1018e)))))) (q (q (q (q (q (w 0x732004c301020e 0x1942d889d3029a 0x6a429887e70026 0x8ac06b80d91a5e) (w 0x1d403980090022 0x2054221810b020e 0x25b413a84b9118e 0x44406f83070042)) (q (w 0xb413182410602 0x245401280190542 0xba2004c001126e 0x249431581d303ee) (w 0x25b425c8a271536 0x249c00484e7007e 0xb412482630482 0x24dc00c866312c2))) (q (q (w 0x9415081110002 0x12e402389d88013 0x30c51f40138222 0x34c447083188043) (w 0x30b4001402d8546 0x8c42f80b7086e 0x26144fe88f114da 0xb4394872b1312)) (q (w 0x36ec38e86b90dc6 0xe27684e90546 0x1c6c34a81390ee5 0x1e643c8859b0b3e) (w 0xa8c25a885b0e6e 0x156c47a88528047 0x1a7c4c288f114da 0xc29287990f1e)))) (q (q (q (w 0xbcc011870f102a 0x258447d8447095a 0x2441589150032 0x9400089370546) (w 0x8e01e80248007 0x216c08d8dbb0771 0x8c3ba87911d2e 0x249c21784b10cb6)) (q (w 0x24544b088fb0006 0x5d40128001126e 0x64183802112da 0x230400080091056) (w 0x12b42434003804a 0x20ac28a80190e1e 0x44c40a80010012 0x25a001c0250006))) (q (q (w 0x30c089881500b6 0x64004882b004a 0xc1c0ba80028043 0x136c0754003804a) (w 0xb613180028047 0x42c35680710111 0x2640f284e70e5e 0xee028841303fa)) (q (w 0x20542ba8063012d 0xa8c48a83010076 0x20ac001802312da 0x9401680190012) (w 0x7dc09881628047 0x249431f879103a6 0xa8c25883b91536 0x139c050403f803e))))) (q (q (q (q (w 0xb44638815007e 0x249c00f84b10546 0x245401280190046 0x244158001126e) (w 0x840ea40238006 0x15d421380630c62 0x20ac00180190602 0x8c08988150012)) (q (w 0x4c40cc4003804a 0xc24340099576 0x153a001c0010a2a 0x18ac4304021837e) (w 0x8e38e89f30c66 0x272016c47d0005 0x6743fa83bf13c6 0xc6429382d9075e))) (q (q (w 0x12c439587911a62 0x13b4274801f0546 0x2b2c2a18658808f 0x196c05982a31316) (w 0x11c1dc40558962 0x258447d80550f22 0x230410d80030702 0xb4493801f004a)) (q (w 0x1a2023c001126e 0x10a40af82090a0e 0x20540ba80c10a12 0x28fc17880470226) (w 0x6418388c1005a 0x11e0018001004a 0x17cc02a405784c6 0x794395877f07d2)))) (q (q (q (w 0x13a42768121102a 0x12c4001838109ce 0x15c3ed882b0546 0x940168927003e) (w 0x641808001126e 0x1dd479b4065808e 0xb3c1eb803d0742 0x15d42a88063041e)) (q (w 0x19401f8113102a 0xc1c18083371846 0x28fc00c80470006 0x15c3ed882b085e) (w 0x940168927003e 0x1ea001c001126e 0x1ada00cc9ed006a 0x1d842ab40258006))) (q (q (w 0xcac09f85ab02e6 0xd606881c6805b 0x1f6201ec503005e 0x178c3b385990bae) (w 0x3b7c2968abb0b9e 0x14cc2bb803d0942 0x3c4c0d4802d12a2 0x332c2c1895b085e)) (q (w 0xed44b785031a66 0xc4a2896111f6 0x269448a83bb1056 0x249c00f88c10436) (w 0x12040008937004a 0xb61318003128a 0x138201fc85f1c95 0xd43f3404786c6)))))))) (q (q (q (q (q (q (q (w 0xa442f040359302 0xb5c17183210df2 0x1c6c34f82510a96 0x2ac423281510efa) (w 0x15e00f842f0436 0xc4a284251919 0x285451e809e80cb 0x258c382870d0d6a)) (q (w 0x189c171806512a2 0x139c02b885f0d92 0x20ac1da88db1a66 0x258424e801f0776) (w 0x24dc21783c111f6 0xc4a2802d0002 0x27144a840698436 0x1440348e3b00ca))) (q (q (w 0x34cc273805710be 0xeec41583b511b6 0x23ec4b0849d003e 0x449b842f0782) (w 0x86c0018945005a 0x82c080832080af 0xd469980570522 0xeec415806b0a16)) (q (w 0xed446d801f0436 0x23ec4b08001126e 0x1daa02bc003128a 0x2d42032c3f1063a) (w 0x8440d3844d157a 0x15a2034c363085e 0x2ec03482d719aa 0x256c2bd815704ee)))) (q (q (q (w 0x14b41f280651b16 0x25842508edf0a52 0xeec415842f093a 0x86c0018945005a) (w 0x1960008937003e 0x15c01a83b31029 0xeec415806500d6 0x7c10d8003128a)) (q (w 0x449b83b511b6 0x24544b788fb12c2 0xd601289271182 0x140c17a87450121) (w 0x230410d83bb1056 0x24dc0128927003e 0xd400189450002 0x11e2bd804680af))) (q (q (w 0x101c02881fd12b6 0xbc297881509f6 0x82017c5031c3a 0xbc76f852d0b9e) (w 0x20ac01a805711b6 0x94493801f0776 0x449b88c10436 0x24540018945005a)) (q (w 0x11e412089268043 0xc4a28001126e 0xbec07d40359056 0x1f4201801100ce) (w 0x16ac5bd841d0216 0x254408b85010916 0xd412f88db046a 0x7c0108003128a))))) (q (q (q (q (w 0x256c2bd8025124e 0x24dc4b78915005a 0x162463f40578002 0x26144c583d1157a) (w 0xb5c18887290e56 0x45c24581ab00ae 0x8d40fe83e50a02 0x7c151862711f6)) (q (w 0x97c46d8001126e 0x249c0018945006a 0xb44ad857b004a 0x15e010896f122a) (w 0x23ac4c285951859 0x23f43a587490066 0x641998351072a 0x9ac3f384250b52))) (q (q (w 0xb42bd83630492 0x7c1518915085e 0x97c46d8001126e 0x2dec0108003128a) (w 0x1a4c63f4019806a 0x262c1e88abd07ce 0x1cac4c289a11be2 0x112c18881ab0e52)) (q (w 0x7c151862705ae 0xdf4095844e80cb 0x1bcc4c588030872 0xef43be87751516) (w 0x23ec273898112e6 0x7c1518627085e 0xb42bd8025124e 0x236c0008937122a)))) (q (q (q (w 0x84001894504be 0x14402b801880d7 0x7c11a806512a2 0x8412f88db03fa) (w 0x23ec4b08001126e 0x15ec012892700d6 0x25bc4ad8915005a 0xc4439c818c8033)) (q (w 0x122c39986f30356 0x45c3fc80ab0166 0x128476f8a950cb6 0x7c151806b0032) (w 0x1440fe8025124e 0x449b896111f6 0x251401a825f11b6 0x15ec4b780210006))) (q (q (w 0x6648a802d12b6 0xd6c030820f16a5 0x199c1f582f680af 0x200c199844d0722) (w 0x2a2c1f189d50e9e 0x18c2d487750ef2 0x15c273898112e6 0x249c217823512a2)) (q (w 0x189c4b088fb004a 0x236c4b7872712da 0xd8c010803504be 0x256c2bd8001126e) (w 0x20542158915005a 0x18600189450032 0x260403b83ff06b5 0x184032c4d31dbe)))))) (q (q (q (q (q (w 0xd400c88150856 0x660108003128a 0x265c0de841501f5 0xd40c985ab0bce) (w 0x10741d580210c42 0x642e58003128a 0x2b6419c832480c3 0x184245406b8afa)) (q (w 0xd400c85370e46 0x27a45b140618042 0x2043f440718622 0x1c416b810b0086) (w 0x14dc03088850b7a 0x94493806b12a2 0x14400c86210546 0x25b440a81fd122a))) (q (q (w 0x97c46d80010e4e 0x25bc0018945005a 0x262c26840438042 0x317417082db0ffe) (w 0x6a42de81ab00e2 0x254429b8723110a 0x8a4012892700d6 0x189c15184e70a02)) (q (w 0x245402880190c42 0x1c9c4b6881503fa 0xd412f88db0002 0x25bc0018945005a) (w 0xb6c03f40258042 0x1abc188883b089a 0x1ccc4d089e30356 0x1fbc3fa842f0916)))) (q (q (q (w 0x249c1f281170ff2 0x12842678edf152a 0x20540fe80250086 0x2454016896111f6) (w 0x25b431389370546 0x236c4b780010e4e 0xc4a2803504be 0x6600c85590042)) (q (w 0x34e416780ff07fd 0x97c02b898100c6 0x401a87270042 0xc4a280190856) (w 0xd400c842b00ca 0x660108003128a 0x84012c50302a5 0xc4a280350032))) (q (q (w 0xe00189450902 0x234a00cc27111bd 0x9c4466402184e2 0x217c30a8b36805b) (w 0x1c4a01ac42f0436 0x163469d87c7011e 0x13dc0ab838b006a 0x2cc151842f0436)) (q (w 0x131201ac83f0cb6 0x79469d817f00a6 0x1cac38986eb0d4a 0x55c02a868d0d0a) (w 0xa8c217821b09ee 0x12ba021c0b30156 0x184c6358cf50b26 0x16fc1b4806c80a7))))) (q (q (q (q (w 0x13a4339405589ea 0x186139800280af 0x86c11e885314d9 0x19623f800280c7) (w 0x5a016c003005a 0x19400789210466 0x3cc01680610006 0xdc4001406b8002)) (q (w 0x1f94330863280db 0x1b941c582dd0a96 0x55c15181110972 0x1fe28b85c680e3) (w 0x2482035c06b00d9 0x1b6001800f08fe 0x1fe3a784b500fd 0x184c6cd87ab11dd))) (q (q (w 0x1fc1c540898006 0xa8c03880630e16 0x33c42738089050e 0x248c1b1857b00d6) (w 0x9dc05e80bb0612 0x1b410d8061005a 0x3cc0018065002e 0x331c410407f8002)) (q (w 0x14e67080530942 0xa1c151807100c5 0x11dc382878f00a6 0x247c05d80bd00fe) (w 0x5c10d830904ee 0x15ec1b180651246 0x1ac030802d00da 0x40798cf10006)))) (q (q (q (w 0x3c13288ba805b 0xb601689a880a7 0x1484031c4830005 0xb6000802d00cb) (w 0x13b450c874f0835 0x32843b3876d09d2 0x841b185771576 0x12c42178cf10a9a)) (q (w 0x15ec01a4021803e 0x644af896906c6 0x12c46788003001e 0x40798787003e) (w 0x202c28385748033 0x155c0e085ab0b52 0x27dc09483331b76 0x27f44ea8a6d013a))) (q (q (w 0xeec40e8b9f0032 0x1e1c0108271003e 0xc2a6827710be 0x18410d842f0782) (w 0x33c400080f3005a 0x1dd433a8a5a8043 0xd61b1842f0e96 0x8dc6dd88991191)) (q (w 0x8445b89f704da 0x9dc42f803513aa 0xc5cf854d0af6 0x10bc1e0801f19e2) (w 0x18410d800101e6 0x5e40cc4021805a 0x204c4fb849104a6 0x13a46dd851b08c2))))))) (q (q (q (q (q (q (w 0x1cac6d387130236 0x196c055868d0546 0x127467883c10962 0x84217821b00c2) (w 0x4079802d003e 0x2743148c3e806b 0x147c20683830eb2 0x196c08d835f006a)) (q (w 0x33c4010801f0962 0x10bc10d8061093a 0x1e4400080f3005a 0x2a8433a8dba806b) (w 0x12c432d811b006a 0x12746788021003e 0xb4217821b00c2 0x1dd43a5800101e6))) (q (q (w 0x1d9c5b387d8806b 0x147c04e84e708c2 0x12c42178389070a 0x60c0cc406b803e) (w 0x146c5a889f70726 0x2a8427484ed1b76 0x1e446d3803500d6 0x1cac389874b0eea)) (q (w 0x64309808f0eae 0x2ac3468d530546 0x196c08d87c70782 0x33c4010801f0962) (w 0x10bc10d8061093a 0x255c00080f3005a 0x39a200cc003001e 0x15ec63989750b76)))) (q (q (q (w 0x1c4c3ba87b106c6 0x1f3c004808f0032 0xa8c32d811b0f8e 0x1e1c030849d0042) (w 0x12c42178cf10436 0xb400080f3003e 0x6439080028033 0x6402980028043)) (q (w 0x642608002806b 0x8401a8363075a 0x14e00080f3005a 0x87423d8531115d) (w 0x25cc27384e91e26 0x22f41b6880912ea 0x1334132874b0eea 0x15ec05580190006))) (q (q (w 0xd41b1865b00a6 0x12c415188c7085e 0x3cc00f80610042 0x22e201ac02d0002) (w 0xa8c004803504ca 0x12c400c80610042 0xb4217801f0006 0x4032800101e6)) (q (w 0x2424288be8013 0x3c53c40198006 0x8613288b0801f 0x10c2c787ef1705) (w 0x196c00780210436 0x33c4001801900c2 0x2142588009085e 0xb400080f3003e))))) (q (q (q (q (w 0x90c3a3400180c6 0x1094207400393f6 0x30e43f8871c8013 0x3e08887fb14ee) (w 0x103425a8e390721 0x8626b84c88033 0xb666985d50bfd 0x2d0a01ac0730021)) (q (w 0x1af420e84ff03ba 0x36ec23087348087 0x77c32a800c80a7 0x18e00086d280c3) (w 0x196000828319d1 0x1ae00088ab1229 0x17f42e68dd117ad 0x136c141842115ea))) (q (q (w 0x1ff2036c00100ca 0xa543cc8a870e66 0x66c29183e5054a 0x44425080211536) (w 0x185c2f8827880e3 0x33ac60085cd0e52 0x13bc14882b9106a 0x1fe000811105be)) (q (w 0x129c15282950599 0x30043f381a9096e 0x189431b86391502 0x444038807f0cbe) (w 0x329c1a6806d1056 0x256c29b84e51af2 0xb7c2d384ef19e2 0x11f40358233068e)))) (q (q (q (w 0x22aa035c00100c6 0x40ff406d8002 0x2260ff88c080ff 0x1ae000806d00d6) (w 0x338415c86ed0041 0x1ac036896f1a56 0x1482035c0f30002 0x236a035c06b08f2)) (q (w 0xe34236806b11b2 0x309a035c00104ce 0x9ea047c00104b6 0x23a404d40918002) (w 0x2a0c18780d11636 0x16b41cd4097820a 0xdd40f785310ade 0x1840db80e301ee))) (q (q (w 0x15ba04cc00109ca 0x5a458d833318ee 0x91415b85530b9a 0x245403980970132) (w 0x266000853708fa 0x26e00081471225 0x33c51b8e071ca9 0x178c29886170b32)) (q (w 0x107c0db80f706ea 0x31b2030c24900c2 0x614199856f080e 0x154c2e681691636) (w 0xa4412282b70622 0x92404c809700c2 0x245416f806b0cc6 0x44039853708fa)))))) (q (q (q (q (q (w 0x20ac00080910136 0x1e541198c4912b6 0x1c6c379898b0e9a 0x200c48a88150e66) (w 0x1b3440287ff1002 0x1ac23e84ef1a32 0x11e4042406191b6 0x99c0318d6300c2)) (q (w 0x23a437a40618002 0x12b41e281e90123 0x7f402340998002 0x1582023c41300a2) (w 0x320c394809b9312 0x1ef453540a182ae 0x2dbc2dd85ef0f9a 0x9244488a190ace))) (q (q (w 0x2961b184350af6 0x1d2441c801913e5 0xb6405287290fde 0x10d427680a105ba) (w 0xaa408884b90026 0x11c40a80991056 0x924448857b06c6 0x99c46d896f12c2)) (q (w 0xff408540198002 0x34fc0e289d307f2 0x924035801912b6 0x1174290896f122a) (w 0x18c6b1847908fa 0x544717406180c2 0x222035c25504a2 0x186036800100c2)))) (q (q (q (w 0x9dc2fb85f910d9 0xe52044c36302ae 0x1ba4027818b004e 0x4dc38940278e92) (w 0x8643068a370aaa 0x192414885990376 0x12c428a8061152a 0x2812052c0010c4e)) (q (w 0x17dc2fc8223175a 0x278c51b825511e6 0x1fd438d8a191342 0x29e16f87f90fde) (w 0x10cc51b8a850071 0x189c1938ac10bf2 0x95201cc001066a 0xe43898a37073e))) (q (q (w 0x1a3c20680110066 0x29437e833f028e 0x29c5d48d5f0c92 0x15ec058869b0b82) (w 0x2184258853902ae 0x41c6862705be 0x6a479580ec8067 0x14dc65182250b52)) (q (w 0x427283730c3e 0x2dcc09b89ce8073 0x1045b18a830ffe 0x37442b885bd0b9a) (w 0xe40a3801106ee 0xcc4ad85370c3e 0xb7c430882b058a 0x23044b789150c4e))))) (q (q (q (q (w 0xe34239892712c2 0x18c28a889100c2 0xb1a019c001060e 0x2c6a01cc111001e) (w 0x136463080418dea 0x6a2052c0010506 0x13942e68245181a 0x18453783ed1af2)) (q (w 0x6ea053c0010b4e 0x42d382830d86 0x1ccc3ca80388157 0x1e4419a8ada815b) (w 0x12cc16380390e3a 0x2c616f81111446 0x17e41118367071d 0x20d451c80a10e56))) (q (q (w 0x288c0ad8a750522 0x2ac41584b30222 0x18449382df12c2 0x28648a857b02ae) (w 0x1e603c841f0125 0x10663080410841 0x25a055c11305fd 0x10403984dd16e6)) (q (w 0x14e407082c50022 0x51c12281450b4e 0x15ec05588150142 0x2454053895b02ae) (w 0xc1c460896f05be 0x10341e740418002 0x16843c880e5066a 0x1ff405882950e3a)))) (q (q (q (w 0x20d416388390072 0xb7c0888a230966 0x624007817e8157 0x1cc44c48a650f2a) (w 0x56c05587290e5a 0x4a4020882b0222 0x256c0ab857b0142 0xb7c23980a7122a)) (q (w 0x249c4b088c112de 0x18429c80330c86 0x3622019c0631122 0x10602881fd18a6) (w 0x5410e8bef0a81 0x411285310a1e 0x1ca42f986888143 0x44415488610626))) (q (q (w 0x36d414281ba814f 0x41c36a82bd0c1e 0x20ac28780a705ae 0x32050c0010142) (w 0x14c40d488e900f2 0x110416880d301aa 0x1b5415e40798002 0x20ac05382d70a1e)) (q (w 0x234008844100f2 0x2840a28147048a 0x24542bd8041102a 0x12c44ad815708e6) (w 0x249c460838d0a0a 0x18c030803307e6 0xa019c9370002 0x1eca001c4570152))))))))) (q (q (q (q (q (q (q (w 0x49a019c0010066 0x115203cc01f0962 0x23600084df0c1a 0x141c2e9834b00f5) (w 0x7dc1b5407b8002 0x12c462489250f22 0xc8a050c2a90222 0x10bc45b844d015e)) (q (w 0x212a054c01f0962 0x1dc450a87330fee 0x15c25885270152 0x2a6088801f0552) (w 0x1e44399883906d5 0x28427680a90f32 0x28600f81110552 0x20540898a5913b1))) (q (q (w 0x16a41a485e70a62 0x139c2848ee71846 0x11440d285d100f6 0xe04050882b011a) (w 0x12c421789610a72 0x40308927003e 0x14544488063090e 0x249c460807912de)) (q (w 0x1ecc019845d00c2 0x40f440338002 0x40308a3280f7 0x28e44ea8a9c811b) (w 0x1b401940a18e56 0x2a600f80f28067 0x236030808d124d 0x6ea055c0010211)))) (q (q (q (w 0x411340b18002 0x2de00080b88167 0x51a05cc0010275 0x412240bf8002) (w 0x30e00082828183 0xb12062c001056d 0x416440c78002 0x32e00083568193)) (q (w 0xf12066c00105a9 0x405a40d18002 0x34e0008d28816b 0x106206ac001197d) (w 0x422840d98002 0xde000803681b7 0x139206ec0010719 0x413340e18002))) (q (q (w 0x396000845481c7 0x52073c0010c89 0x6e407940018002 0x56019808d003e) (w 0xcc29084751289 0x12ec00e82ba81d3 0x118c56f806908a6 0x2f405d81a70422)) (q (w 0x9f44b0857b06c6 0x55c24189ad00aa 0x3cc16f8627085e 0x3942e784c6803b) (w 0x332c01e80db1dbe 0xf6241896f0a06 0xc41ef805d0105 0xde47228011017e))))) (q (q (q (q (w 0x1762818ccf0512 0xa72041c1570135 0x1f240fb8bfb0b46 0x3c428381068137) (w 0x4a405c80b10356 0x174059809b0312 0x3540288815199e 0x1b7404187ef0dd2)) (q (w 0x2bc19983350d1a 0x14e410882b5089a 0x38c0ab86430ab2 0x12fc1b18961085e) (w 0x22428180bb017a 0xa14058405d8af6 0x6240d4808b0252 0x1a343198bfb0356))) (q (q (w 0x157c08386e9004e 0x5bc02e82d705b2 0x2f405d85031996 0x20ac2bd83630112) (w 0x120c4d6896112de 0xcc00e8481007a 0x224407981570ab2 0x5403180e908e2)) (q (w 0x1b446d4015811a 0xfa00ac0e3002a 0xb7c0418069004e 0x10bc0ab862700aa) (w 0x22405d80bd06c6 0xd0c49f401d8af6 0x6a2019c0150066 0x18407080370b9a)))) (q (q (q (w 0x3cc047846f12b6 0xde06e801f0b4e 0x328a01ec1290161 0x273c1ed80fb0182) (w 0x256c3888edf0b52 0x2bec008403f80da 0x101202ac6030c02 0x14042e5807d06ea)) (q (w 0x180424f803e80bb 0x7f46bb403f8bfa 0xa2432588150ff2 0x328c05885990522) (w 0xfc02e8055017e 0x10c4b786270c06 0x3e201fc06d12b6 0x17340d480c50146))) (q (q (w 0x14dc0308edf110a 0x78c085405581c2 0x1742b683fd02da 0x1542e585010326) (w 0xb7c29b8481007e 0x256c031804312de 0x29fa01fc47100da 0x17140ae87cd0eb6)) (q (w 0x26844bd8b6309ea 0x2a540f881f70fde 0x20ac25f82a91032 0x14e416f8063007e) (w 0xdc23880f3085e 0x256c021896f011a 0x236c019806d002a 0x36a00ac0e300da)))))) (q (q (q (q (q (w 0x1b446040339996 0x27c6914015802a 0x88414b88a50d9e 0x5201bc9f30752) (w 0x38c466401580fe 0x10e07188da807f 0x5406184db1701 0x1dc58d8a8280ab)) (q (w 0x2872030c41f0a1a 0x39da034c0dd0f5e 0x29203ec7910be2 0x2bc2041c9791816) (w 0x37425884671146 0xbfc40a80610106 0x261c0ab815b0b82 0x288c4a889611122))) (q (q (w 0x5433188c105be 0x284469286a28117 0x27540258a02811b 0x4439587250036) (w 0x91c039831702a2 0xea414b809717f6 0x2bc427384f10e3a 0x37403487af08ce)) (q (w 0x22c4ad80610106 0x25844488447018e 0x23440a82df1446 0x198c46089510672) (w 0x3b1c38e401b802a 0x148c21185f10f22 0xb7c5118ceb1502 0x1c6c043404b8966)))) (q (q (q (w 0x30e43cc87911d8e 0x108c050400f801e 0x1704025800f058e 0xb7c4c3815702b6) (w 0x148a007c4b30672 0xa025ca8100fa 0x2e4443287fb14a6 0x275432387a5025a)) (q (w 0xe2001c4b30672 0xa01cc72b0f22 0x12c278803901fa 0x6c41584b3001e) (w 0xb7c4b088911446 0x5403189511182 0x10cc1478a5c8007 0x11345d481330bf2))) (q (q (w 0x1ffc4ea898b0c8e 0x189c19c82df19fe 0x59c0678530801f 0x314008805b01ea) (w 0x139c04b807500e6 0x189c2588b05001e 0x31c030808301ba 0x205400181111056)) (q (w 0x22442238063011a 0xce433189611182 0x18a001c01512a2 0x544a880030afa) (w 0x25141168473122a 0x38c49b807f11b6 0x52a001c0f308ea 0x19405880e70b5e))))) (q (q (q (q (w 0x136c02a86070c1e 0xf2007c0150186 0x166422d85470c1e 0x17bc377865f0666) (w 0x207c6ea401b8c4a 0x2a6c1898c4d096e 0x18b400d873f0522 0xb7c27785f30bde)) (q (w 0xe44c181110afa 0x201405688028037 0x20ac038801b13ce 0x11f448a8233001e) (w 0x25444b084ef05be 0x2302007c0150006 0x236c007801b80fe 0x249c0318cf101ba))) (q (q (w 0xa2007c003003e 0x1aa405b804f067a 0x1be437e86b910be 0xda014c0bb19e2) (w 0xc44247817b0cf2 0x30ec11082811752 0x1b346788029052e 0x6c4400874d0e36)) (q (w 0x1ffc4c588050e66 0xb7c31384ef19fe 0x86401e40298afa 0x5440628a5d0312) (w 0x15f401481cf03e2 0x262c3ca83c31352 0x1ffc40187ed0de6 0x258467f82df100a)))) (q (q (q (w 0x2544513882b088e 0x6c00a862709de 0x3c03188db0006 0x249c03c801a801f) (w 0x1b400788db0006 0x214001400f81c6 0x1b44a84003801e 0x11c4001400f802a)) (q (w 0x8840ec401b81e6 0x2684691825516c6 0x52a014c2df1312 0x3ec07380b10386) (w 0x1c9c0014039802a 0x11e4001404b88ba 0xc28a89ac80ab 0x1d0c02e801080b7))) (q (q (w 0x3ec06781a900ce 0x1760628b7b01f2 0xa40c6804f10bd 0x2aec3b887670de6) (w 0x7c40a8805d0942 0x1d642c581cf032e 0x19ac71284e709e6 0x15f441582df0006)) (q (w 0x10bc313857f0ca6 0x16c00e895b001e 0x15449380e311b6 0x12c06e89611182) (w 0x7647d801b00c6 0xdc05a815117b1 0x297c2b58a3d114e 0x27544c58a4d0362))))))) (q (q (q (q (q (q (w 0x2004399871b0de6 0x15fc00e88050ffe 0x258402d857d0ca6 0x374007862711f6) (w 0x38c46d82df0096 0x230402a8927085e 0x252007c01b00c6 0x16f400a842b0396)) (q (w 0x1fbc40a89a11c4a 0x206454a81ef03fa 0x249c00782a9097e 0x189c00188c100aa) (w 0x6c031804b01ba 0xe03f80e311b6 0x3e5c0860f0071 0x362001c06d0005))) (q (q (w 0x153c010800d0a12 0xc4a00dcc630192 0x4a00ec29705b2 0x3c12009c4ed06d2) (w 0x1e9a010c4ed0816 0x166c39b8651077e 0xde001896e8053 0xe6001806d12dd)) (q (w 0x18c16e8151014d 0x27cc27683fa8097 0x166c5c3864d0c52 0x1cc4169898b0f2a) (w 0xaa408681fd0e56 0x18c25c811100b2 0x344048807a809f 0x16e40d806280ab)))) (q (q (q (w 0xf6c0498d8d0089 0x172430c863100e6 0xf6c04a4045884e 0x33406b845b0a62) (w 0x109c0228011087a 0x14c406b80cc808b 0xf7c31880950022 0x2b940068427008a)) (q (w 0x122008c5c90c32 0x412022c20f084e 0x327424b80cd006a 0x1141ac800d0a12) (w 0x4600a80110a0e 0x441d5841f00dd 0xd3c02f80308023 0x142431d8b428063))) (q (q (w 0x18f40054035801a 0xd420f851100ee 0x172430c80110062 0x2c6c0b6856e8017) (w 0x17241968035084e 0xac6128063000e 0xea003c00b0022 0x44c14880ab0a0e)) (q (w 0x54007400b80c6 0x87c005800f80c6 0x53c0a0400b8702 0x1440208a551602) (w 0x186408981fd0826 0x174c118401180c6 0x2ac0f285070e5e 0x44250800f0522))))) (q (q (q (q (w 0x18642e4800b0a22 0x7f42be804712b6 0x230407980510826 0x11b440a894512a2) (w 0x18c1c0809908fe 0x1c40a400b802a 0xaa400c88c712b6 0x230441580f30972)) (q (w 0xe0423f846d128a 0xc031801b01ba 0x1fc01c89a90016 0x1c23f8042800f) (w 0x4b432e824e800f 0x5fc4b981890bf2 0x9c42f868d00a6 0x1c6c37987511516))) (q (q (w 0x2f43dc87b71432 0x22432b83630176 0x239449189271b1e 0xc2c0ab891f0aee) (w 0x5c01f801500c6 0x26a40038927123a 0x1c23c82aa800f 0x15cc42c87b0800f)) (q (w 0x32ec01085bb13e6 0xc0318007003e 0x217c1a0869c8007 0x91c37c87d50006) (w 0x79402c805b003a 0x18c00f84b10226 0x10a403d4003800e 0x22dc6f280b48017)))) (q (q (q (w 0x26244ea8983197a 0x60400187290e56 0x18c217853302ae 0x2042b64003800e) (w 0x3e30c810b0ba6 0x26f43cc86a701a5 0x12c421783b9079a 0x460038063003e)) (q (w 0x2b94016878b0019 0x3630c82d70c66 0x1ac45b8e3510bd 0x36ec4c489d514ca) (w 0x1ca4395872d0e3a 0x3458083170822 0x172400884e909da 0x44c02c800312b6))) (q (q (w 0x37c005881503fa 0x12c447d895112c2 0x540038063003e 0x4c01480228007) (w 0x15c25880590096 0x1c088801f0552 0x158c5d5401180c6 0x2492009c0150852)) (q (w 0x4c0f785310bbe 0x256c30c85c90027 0x12c02788150022 0xc41581110552) (w 0x144a888fb12c2 0x54003801f0962 0x251450688db122a 0x61a001c0371182)))))) (q (q (q (q (q (w 0x9343798133009a 0xee44de879910be 0x1be4016800f09ce 0x33f402d801d05ae) (w 0x7f42e488fb12c2 0x2c40a811300b2 0x254400f84b1085e 0x3e00a800700c6)) (q (w 0x395442f800d04a1 0xd0427484ed1b76 0x1e5404e83b90a7e 0x26244ea898b10b2) (w 0x3c394872b0e62 0x2c40a811300b2 0x7c25888fb12c2 0x25442bc895b0b92))) (q (q (w 0x2e00a8063000e 0x12c02780131029 0x2c41581110552 0x15e44ad86190b92) (w 0x254447d89610006 0x12c446d8005122a 0x23044a28a0d003e 0x540038063006e)) (q (w 0x18c02888e68007 0x60008054800b 0x440a81130009 0x236c065896d0962) (w 0xdc4a8857d0672 0x160318015000e 0x1c7431484311269 0x1d2c3c882c718d2)))) (q (q (q (w 0xaa42338acb0e56 0x12cc08880cb12da 0x258446d80051056 0x15f419c88c111f6) (w 0x18c003803712a2 0xc4a28937002a 0x1c44a801e800b 0x2c000882a8017)) (q (w 0x1fdc6d486a3102a 0x2854399874f0f22 0x2743b8876d13aa 0xc19c857d000a) (w 0x25144a888fb11b6 0x540038063006e 0x2454240800380fe 0x2e2388002800b))) (q (q (w 0x1bcc304803d0871 0x2aec4ad87711686 0x2ac40a84a1107e 0x140c0198001005e) (w 0x10bc4a8857d11b6 0x2304002800b126e 0x1c0318003006e 0xdc0018025002a)) (q (w 0x17a468886768003 0x186427d85c90012 0x18942cc895b0e56 0x24d4573883f1596) (w 0x441582a9097e 0x2c49b80a9085e 0x254446d80050672 0x18c0038003006e))))) (w 0x71806d002a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  intro h12 h15 h28 h44 h58 h59 h64 h76 h79 h92 h108 h116 h120 h122 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u108 (R u92 (R u76 Z601 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z607 76) 92) 108)
  have u80 := (R u108 (R u92 (R u76 Z610 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z611 76) 92) 108)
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
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1214,(R u101 Z1999 101),(R u121 Z2937 121)⟩,⟨⟨(R Z349 u69 69),Z4027,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1470,(R u108 (R u76 Z2267 76) 108),Z3317⟩,⟨⟨(R u79 Z766 79),Z4100,(R u79 Z766 79),(R u79 Z766 79)⟩,(R u79 Z1598 79),(R u79 Z2417 79),Z3545⟩,⟨Z1002,Z1818,(R (R Z2669 u56 56) u60 60),Z3739⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3950,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u57 Z1248 57),(R u120 Z2049 120),(R u121 Z3040 121)⟩,⟨⟨Z429,Z4044,Z429,Z429⟩,Z1512,Z2329,Z3341⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4117,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R (R Z1656 u80 80) u128 128),(R Z2457 u44 44),Z3598⟩,⟨(R u85 Z1062 85),(R (R Z1867 u68 68) u116 116),(R Z2775 u56 56),Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3989,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1313 u58 58),(R u121 Z2106 121),Z3155⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z4062 u60 60),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,Z1541,Z2349,Z3427⟩,⟨⟨Z924,Z4135,Z924,Z924⟩,Z1732,Z2557,Z3644⟩,⟨(R u85 Z1107 85),(R u37 Z1907 37),Z2824,Z3800⟩⟩,⟨⟨⟨Z287,(R Z4011 u60 60),Z287,Z287⟩,(R u92 Z1427 92),Z2188,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z677,Z4079,Z677,Z677⟩,Z1562,Z2377,Z3500⟩,⟨⟨Z959,(R Z4156 u60 60),Z959,Z959⟩,Z1771,(R Z2615 u59 59),Z3672⟩,⟨(R u85 Z1159 85),(R u101 Z1941 101),(R u120 Z2889 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3902,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1220,Z2016,(R u121 Z2941 121)⟩,⟨⟨Z378,Z4032,Z378,Z378⟩,(R u85 Z1487 85),Z2276,Z3322⟩,⟨⟨(R (R u79 Z774 79) u80 80),Z4104,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,Z1608,(R u79 Z2424 79),Z3566⟩,⟨(R Z1011 u28 28),Z1824,(R u37 (R u21 Z2710 21) 37),Z3755⟩⟩,⟨⟨⟨Z61,Z3954,Z61,Z61⟩,(R u121 Z1274 121),(R u120 Z2056 120),(R u57 Z3111 57)⟩,⟨⟨Z466,Z4049,Z466,Z466⟩,Z1516,Z2335,Z3378⟩,⟨⟨Z883,Z4122,Z883,Z883⟩,(R u37 (R u1 Z1678 1) 37),(R u108 Z2462 108),Z3614⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2791 120),Z3780⟩⟩,⟨⟨⟨Z147,Z3995,Z147,Z147⟩,Z1341,Z2122,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4066,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1545,Z2361,Z3445⟩,⟨⟨Z930,Z4140,Z930,Z930⟩,Z1750,(R Z2565 u58 58),Z3652⟩,⟨(R u85 Z1111 85),(R u37 Z1911 37),(R u120 Z2837 120),Z3816⟩⟩,⟨⟨⟨Z291,Z4015,Z291,Z291⟩,(R u92 Z1433 92),(R (R Z2195 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z695,Z4083,Z695,Z695⟩,(R Z1579 u15 15),Z2383,Z3508⟩,⟨⟨Z981,Z4160,Z981,Z981⟩,Z1782,Z2639,Z3708⟩,⟨(R u85 Z1169 85),(R u37 Z1960 37),(R (R u120 Z2909 120) u128 128),Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3910,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u120 Z1226 120),Z2026,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z403 u80 80),Z4036,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1500,Z2299,Z3327⟩,⟨⟨Z793,Z4108,Z793,Z793⟩,(R (R Z1628 u28 28) u64 64),(R u79 Z2428 79),Z3572⟩,⟨(R u92 Z1020 92),(R Z1839 u44 44),(R u101 (R u85 Z2736 85) 101),Z3759⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3981,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,Z1288,(R u57 Z2070 57),(R u57 Z3124 57)⟩,⟨⟨Z478,Z4053,Z478,Z478⟩,Z1524,Z2341,Z3401⟩,⟨⟨Z898,Z4126,Z898,Z898⟩,(R u101 (R u65 Z1704 65) 101),Z2488,Z3618⟩,⟨(R u21 Z1080 21),(R u101 Z1892 101),(R u120 Z2795 120),Z3786⟩⟩,⟨⟨⟨Z160,Z3999,Z160,Z160⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2140 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u79 Z648 79),Z4070,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1549,Z2369,Z3452⟩,⟨⟨Z941,(R Z4145 u60 60),Z941,Z941⟩,Z1757,(R (R Z2589 u116 116) u122 122),Z3658⟩,⟨(R u21 Z1130 21),(R u101 Z1932 101),(R u120 Z2841 120),Z3823⟩⟩,⟨⟨⟨Z300,Z4019,Z300,Z300⟩,(R u92 (R u76 Z1439 76) 92),(R u108 (R u76 Z2256 76) 108),Z3251⟩,⟨⟨Z707,Z4087,Z707,Z707⟩,(R u79 Z1587 79),Z2390,Z3514⟩,⟨⟨Z985,Z4167,Z985,Z985⟩,Z1797,(R Z2644 u116 116),Z3715⟩,⟨Z1187,(R u37 Z1972 37),(R u57 Z2924 57),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3944,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1235,(R u120 Z2043 120),(R u121 Z3036 121)⟩,⟨⟨(R u1 Z408 1),Z4040,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1506,(R u101 Z2313 101),Z3335⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4113,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R Z1632 u28 28) u64 64),Z2439,Z3578⟩,⟨(R u21 Z1046 21),(R Z1844 u44 44),Z2753,Z3764⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3985,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1309 u28 28),(R u57 Z2083 57),(R u121 Z3138 121)⟩,⟨⟨(R Z482 u12 12),Z4057,(R Z482 u12 12),(R Z482 u12 12)⟩,Z1533,Z2345,Z3415⟩,⟨⟨Z906,Z4131,Z906,Z906⟩,Z1726,Z2541,Z3635⟩,⟨(R u85 Z1103 85),(R u101 Z1898 101),Z2799,Z3792⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4003,(R Z271 u5 5),(R Z271 u5 5)⟩,(R Z1393 u75 75),(R u108 Z2154 108),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u79 Z657 79),Z4074,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1554,Z2373,Z3488⟩,⟨⟨Z946,Z4149,Z946,Z946⟩,Z1761,Z2594,Z3665⟩,⟨(R u21 Z1142 21),(R u101 Z1937 101),Z2851,Z3833⟩⟩,⟨⟨⟨Z336,Z4023,Z336,Z336⟩,(R u21 Z1449 21),(R u108 (R u76 Z2262 76) 108),(R Z3260 u128 128)⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4091,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,Z1592,(R Z2408 u15 15),Z3521⟩,⟨Z992,Z1812,Z2651,Z3721⟩,⟨Z1194,(R u101 Z1995 101),(R u57 Z2928 57),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3885,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u120 Z1215 120),(R u101 Z2000 101),(R u121 Z2938 121)⟩,⟨⟨Z353,Z4028,Z353,Z353⟩,(R u85 Z1475 85),(R u108 (R u76 Z2268 76) 108),Z3318⟩,⟨⟨(R (R u79 (R Z771 u75 75) 79) u80 80),Z4101,(R (R u79 (R Z771 u75 75) 79) u80 80),(R (R u79 (R Z771 u75 75) 79) u80 80)⟩,(R u79 Z1599 79),(R u79 Z2418 79),Z3547⟩,⟨Z1005,Z1819,(R (R Z2672 u56 56) u60 60),Z3746⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3951,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u57 Z1251 57),Z2050,(R u121 Z3041 121)⟩,⟨⟨(R u65 Z450 65),Z4045,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1513,Z2330,Z3351⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4118,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2458 u44 44) u64 64),Z3602⟩,⟨(R u85 Z1064 85),(R u37 Z1873 37),(R Z2776 u56 56),Z3775⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3992,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1314 u28 28) u58 58),(R u121 Z2109 121),Z3158⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4063,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,Z1542,Z2353,Z3428⟩,⟨⟨Z925,Z4136,Z925,Z925⟩,Z1734,Z2560,Z3645⟩,⟨(R u85 Z1108 85),(R u37 Z1908 37),Z2826,Z3810⟩⟩,⟨⟨⟨Z288,(R Z4012 u60 60),Z288,Z288⟩,(R u92 (R u76 Z1428 76) 92),(R (R Z2191 u44 44) u59 59),Z3211⟩,⟨⟨Z683,Z4080,Z683,Z683⟩,Z1566,Z2378,Z3501⟩,⟨⟨Z962,(R Z4157 u60 60),Z962,Z962⟩,Z1773,(R Z2616 u59 59),Z3689⟩,⟨(R u85 Z1166 85),Z1957,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3903,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u120 Z1221 120),Z2020,(R u121 Z2942 121)⟩,⟨⟨Z379,Z4033,Z379,Z379⟩,(R u85 Z1490 85),(R u37 Z2278 37),Z3323⟩,⟨⟨(R (R u79 (R Z775 u75 75) 79) u80 80),Z4105,(R (R u79 (R Z775 u75 75) 79) u80 80),(R (R u79 (R Z775 u75 75) 79) u80 80)⟩,Z1609,Z2425,Z3568⟩,⟨(R Z1013 u28 28),Z1825,(R u37 (R u21 Z2716 21) 37),Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3958 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1277 121),(R u120 Z2057 120),(R u57 Z3112 57)⟩,⟨⟨Z469,Z4050,Z469,Z469⟩,Z1517,Z2336,Z3393⟩,⟨⟨Z894,Z4123,Z894,Z894⟩,(R u101 (R u65 Z1692 65) 101),(R u108 Z2466 108),Z3615⟩,⟨Z1076,(R u101 Z1889 101),(R u120 Z2792 120),Z3782⟩⟩,⟨⟨⟨Z151,Z3996,Z151,Z151⟩,Z1353,Z2135,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4067,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1546,Z2362,Z3446⟩,⟨⟨Z932,Z4141,Z932,Z932⟩,Z1754,(R Z2567 u58 58),Z3653⟩,⟨(R u85 Z1112 85),(R u37 Z1913 37),(R u120 Z2838 120),Z3817⟩⟩,⟨⟨⟨Z293,Z4016,Z293,Z293⟩,(R u92 (R u76 Z1434 76) 92),(R Z2222 u75 75),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z697,Z4084,Z697,Z697⟩,(R u79 Z1582 79),Z2385,Z3509⟩,⟨⟨Z982,Z4161,Z982,Z982⟩,Z1785,(R Z2641 u116 116),Z3710⟩,⟨(R u85 Z1170 85),(R u37 Z1961 37),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3911,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u120 Z1227 120),Z2029,(R u121 Z3026 121)⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z4037,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,Z1501,(R u101 Z2304 101),Z3328⟩,⟨⟨Z797,Z4109,Z797,Z797⟩,(R (R Z1629 u28 28) u64 64),Z2429,Z3574⟩,⟨(R u92 Z1026 92),(R Z1840 u44 44),(R u101 (R u85 Z2742 85) 101),Z3760⟩⟩,⟨⟨⟨Z88,Z3982,Z88,Z88⟩,Z1294,(R u57 Z2074 57),Z3129⟩,⟨⟨Z479,Z4054,Z479,Z479⟩,Z1529,Z2342,Z3403⟩,⟨⟨Z899,Z4127,Z899,Z899⟩,Z1712,(R u57 Z2490 57),Z3619⟩,⟨(R u21 Z1081 21),(R u101 Z1894 101),Z2796,Z3787⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4000,(R Z163 u12 12),(R Z163 u12 12)⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2141 u44 44) u58 58),Z3192⟩,⟨⟨Z650,Z4071,Z650,Z650⟩,Z1550,Z2370,Z3454⟩,⟨⟨Z943,Z4146,Z943,Z943⟩,Z1758,(R (R Z2591 u116 116) u122 122),Z3660⟩,⟨(R u21 Z1131 21),(R u101 Z1933 101),(R u120 Z2842 120),Z3824⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4020,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u92 (R u76 Z1440 76) 92),(R u108 (R u76 Z2258 76) 108),Z3252⟩,⟨⟨Z717,Z4088,Z717,Z717⟩,Z1588,Z2394,Z3515⟩,⟨Z988,Z1808,(R Z2645 u116 116),Z3716⟩,⟨Z1188,(R u101 Z1985 101),(R u57 Z2925 57),Z3875⟩⟩⟩,⟨⟨⟨⟨Z35,Z3945,Z35,Z35⟩,(R u57 Z1239 57),Z2044,(R u121 Z3037 121)⟩,⟨⟨(R u1 Z411 1),Z4041,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1507,(R u101 Z2317 101),Z3337⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4114,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u92 Z1633 92),Z2444,Z3579⟩,⟨(R u21 Z1050 21),Z1845,Z2770,Z3767⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3986,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2096 121),(R u121 Z3143 121)⟩,⟨⟨Z528,Z4058,Z528,Z528⟩,Z1536,Z2346,Z3418⟩,⟨⟨Z908,Z4132,Z908,Z908⟩,Z1727,Z2548,Z3639⟩,⟨(R u85 Z1104 85),(R u101 (R Z1904 u69 69) 101),Z2804,Z3793⟩⟩,⟨⟨⟨Z284,Z4004,Z284,Z284⟩,(R u92 (R u76 Z1423 76) 92),(R (R Z2168 u74 74) u122 122),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u79 Z660 79),(R Z4076 u60 60),(R u79 Z660 79),(R u79 Z660 79)⟩,Z1557,Z2374,Z3491⟩,⟨⟨Z953,(R Z4151 u60 60),Z953,Z953⟩,Z1763,Z2600,Z3666⟩,⟨(R u21 Z1144 21),(R u101 Z1938 101),Z2852,Z3835⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4024,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1455 21),(R u108 Z2263 108),(R Z3261 u128 128)⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z4097 u60 60),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,(R u79 Z1595 79),Z2411,Z3522⟩,⟨Z995,Z1813,Z2657,Z3722⟩,⟨Z1196,(R u101 Z1996 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3886,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u120 Z1217 120),Z2009,(R u121 Z2939 121)⟩,⟨⟨Z370,Z4029,Z370,Z370⟩,(R u85 Z1481 85),(R u108 (R u76 Z2269 76) 108),Z3319⟩,⟨⟨(R (R u79 (R Z772 u75 75) 79) u80 80),Z4102,(R (R u79 (R Z772 u75 75) 79) u80 80),(R (R u79 (R Z772 u75 75) 79) u80 80)⟩,Z1601,Z2420,Z3563⟩,⟨Z1008,Z1821,(R (R Z2673 u56 56) u60 60),Z3749⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3952,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 Z1268 121),(R u120 Z2051 120),Z3105⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z4047 u60 60),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,Z1514,Z2332,Z3352⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4119,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2460 u44 44) u64 64),Z3610⟩,⟨(R u85 Z1066 85),(R u37 Z1875 37),(R Z2777 u56 56),Z3776⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3993,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1325 92),Z2112,Z3166⟩,⟨⟨Z618,Z4064,Z618,Z618⟩,Z1543,Z2358,Z3430⟩,⟨⟨Z927,(R Z4138 u60 60),Z927,Z927⟩,Z1735,(R Z2562 u58 58),Z3649⟩,⟨(R u85 Z1109 85),(R u37 Z1909 37),(R Z2829 u56 56),Z3811⟩⟩,⟨⟨⟨Z289,Z4013,Z289,Z289⟩,(R u92 (R u76 Z1430 76) 92),(R (R Z2193 u44 44) u59 59),Z3231⟩,⟨⟨Z688,Z4081,Z688,Z688⟩,Z1571,Z2381,Z3505⟩,⟨⟨Z969,Z4158,Z969,Z969⟩,Z1774,(R Z2618 u59 59),Z3696⟩,⟨(R u85 Z1167 85),Z1958,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3907,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u120 Z1223 120),Z2022,(R u121 Z2943 121)⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z4034,(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,(R u85 Z1493 85),(R u37 Z2284 37),Z3325⟩,⟨⟨Z791,Z4106,Z791,Z791⟩,Z1614,(R u79 Z2426 79),Z3569⟩,⟨(R Z1014 u28 28),Z1828,(R u37 (R u21 Z2719 21) 37),Z3757⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3959,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 Z1280 121),Z2064,(R u57 Z3117 57)⟩,⟨⟨Z476,Z4051,Z476,Z476⟩,Z1518,Z2339,Z3395⟩,⟨⟨Z896,Z4124,Z896,Z896⟩,(R u101 (R u65 Z1698 65) 101),(R u108 Z2472 108),Z3616⟩,⟨(R u21 Z1077 21),(R u101 Z1890 101),(R u120 Z2793 120),Z3783⟩⟩,⟨⟨⟨Z153,Z3997,Z153,Z153⟩,Z1358,(R (R Z2138 u44 44) u58 58),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 Z645 79),Z4068,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1547,Z2365,Z3447⟩,⟨⟨Z933,Z4142,Z933,Z933⟩,Z1755,Z2586,Z3654⟩,⟨Z1128,(R u37 Z1915 37),(R u120 Z2839 120),Z3820⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4017,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u92 (R u76 Z1436 76) 92),(R u108 (R u76 Z2253 76) 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z705,Z4085,Z705,Z705⟩,Z1583,Z2387,Z3510⟩,⟨⟨Z983,(R Z4165 u60 60),Z983,Z983⟩,Z1788,(R Z2642 u116 116),Z3712⟩,⟨Z1180,(R u37 Z1969 37),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3915 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u120 Z1228 120),(R Z2034 u56 56),(R u121 Z3027 121)⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z4038,(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,Z1503,(R u101 Z2307 101),Z3331⟩,⟨⟨(R (R Z798 u12 12) u15 15),(R Z4111 u60 60),(R (R Z798 u12 12) u15 15),(R (R Z798 u12 12) u15 15)⟩,(R Z1630 u64 64),Z2435,Z3575⟩,⟨(R (R Z1038 u68 68) u116 116),(R Z1842 u44 44),(R u101 (R u85 Z2745 85) 101),Z3762⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3983,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1296,(R u57 Z2076 57),(R u121 Z3132 121)⟩,⟨⟨(R Z480 u12 12),Z4055,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1530,Z2343,Z3410⟩,⟨⟨Z901,Z4128,Z901,Z901⟩,Z1723,Z2511,Z3620⟩,⟨(R u21 Z1083 21),(R u101 Z1895 101),Z2797,Z3789⟩⟩,⟨⟨⟨Z247,Z4001,Z247,Z247⟩,(R (R Z1366 u28 28) u59 59),(R Z2142 u58 58),Z3194⟩,⟨⟨Z651,Z4072,Z651,Z651⟩,Z1552,Z2371,Z3471⟩,⟨⟨Z944,Z4147,Z944,Z944⟩,Z1759,(R Z2592 u122 122),Z3661⟩,⟨(R u21 Z1133 21),(R u101 Z1934 101),Z2849,Z3825⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4021,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u92 Z1442 92),(R u108 (R u76 Z2259 76) 108),(R Z3258 u128 128)⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4089,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,(R u79 Z1589 79),Z2399,Z3517⟩,⟨Z989,Z1810,Z2646,Z3718⟩,⟨Z1190,(R u101 Z1986 101),(R u57 Z2926 57),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3946,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u57 Z1242 57),(R u120 Z2045 120),(R u121 Z3038 121)⟩,⟨⟨(R u1 Z415 1),Z4042,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1510,(R u101 Z2320 101),Z3338⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4115,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u92 Z1637 92),Z2450,Z3589⟩,⟨(R u21 Z1052 21),(R u108 Z1849 108),Z2771,Z3769⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3987,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1311 u28 28) u58 58),(R u121 Z2100 121),(R u121 Z3144 121)⟩,⟨⟨Z532,Z4059,Z532,Z532⟩,Z1539,Z2347,Z3424⟩,⟨⟨Z921,Z4133,Z921,Z921⟩,Z1728,Z2551,Z3641⟩,⟨(R u85 Z1105 85),Z1905,Z2806,Z3794⟩⟩,⟨⟨⟨Z285,Z4007,Z285,Z285⟩,(R u92 Z1424 92),Z2170,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R Z669 u69 69),Z4077,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1558,Z2375,Z3495⟩,⟨⟨Z954,Z4152,Z954,Z954⟩,Z1765,Z2604,Z3668⟩,⟨(R u85 Z1156 85),(R u101 Z1939 101),Z2858,Z3840⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4025,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u21 Z1456 21),(R u108 (R u76 Z2264 76) 108),(R Z3262 u128 128)⟩,⟨⟨(R u79 Z764 79),(R Z4098 u60 60),(R u79 Z764 79),(R u79 Z764 79)⟩,(R u79 Z1596 79),(R u79 Z2412 79),Z3524⟩,⟨Z996,Z1814,Z2663,Z3724⟩,⟨Z1199,(R u101 Z1997 101),(R u121 Z2935 121),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3900,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u120 Z1218 120),Z2011,(R u121 Z2940 121)⟩,⟨⟨Z374,(R Z4031 u60 60),Z374,Z374⟩,(R u85 Z1484 85),(R u108 Z2270 108),Z3321⟩,⟨⟨(R (R u79 (R Z773 u75 75) 79) u80 80),Z4103,(R (R u79 (R Z773 u75 75) 79) u80 80),(R (R u79 (R Z773 u75 75) 79) u80 80)⟩,Z1606,(R u79 Z2421 79),Z3564⟩,⟨(R Z1010 u28 28),Z1822,Z2700,Z3752⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3953,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 Z1271 121),(R u120 Z2053 120),(R u57 Z3106 57)⟩,⟨⟨Z465,Z4048,Z465,Z465⟩,Z1515,Z2333,Z3359⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4121 u60 60),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2461 u44 44) u64 64),Z3613⟩,⟨(R u85 Z1068 85),(R u37 Z1879 37),(R u120 Z2790 120),Z3778⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3994,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,(R (R Z1339 u74 74) u122 122),Z2117,Z3167⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4065,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1544,Z2359,Z3441⟩,⟨⟨Z929,Z4139,Z929,Z929⟩,Z1737,(R Z2563 u58 58),Z3651⟩,⟨(R u85 Z1110 85),(R u37 Z1910 37),(R Z2830 u56 56),Z3813⟩⟩,⟨⟨⟨Z290,Z4014,Z290,Z290⟩,(R u92 (R u76 Z1432 76) 92),(R (R Z2194 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z692,Z4082,Z692,Z692⟩,(R Z1577 u15 15),Z2382,Z3506⟩,⟨⟨Z980,Z4159,Z980,Z980⟩,Z1775,(R Z2619 u59 59),Z3707⟩,⟨(R u85 Z1168 85),(R u37 Z1959 37),(R u120 (R Z2908 u116 116) 120),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u120 Z1224 120),Z2024,(R u121 Z2944 121)⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z4035,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,Z1496,(R u37 Z2285 37),Z3326⟩,⟨⟨Z792,Z4107,Z792,Z792⟩,(R Z1627 u28 28),(R u79 Z2427 79),Z3570⟩,⟨(R Z1015 u28 28),Z1830,(R u37 (R u21 Z2720 21) 37),Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3960,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1282,(R u57 Z2067 57),(R u57 Z3118 57)⟩,⟨⟨Z477,Z4052,Z477,Z477⟩,Z1519,Z2340,Z3399⟩,⟨⟨Z897,Z4125,Z897,Z897⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2485 u80 80) u128 128),Z3617⟩,⟨(R u21 Z1078 21),(R u101 Z1891 101),(R u120 Z2794 120),Z3784⟩⟩,⟨⟨⟨Z157,Z3998,Z157,Z157⟩,(R (R Z1363 u28 28) u59 59),(R Z2139 u44 44),(R Z3183 u58 58)⟩,⟨⟨(R u79 Z647 79),Z4069,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1548,Z2368,Z3449⟩,⟨⟨Z936,Z4143,Z936,Z936⟩,Z1756,(R (R Z2588 u116 116) u122 122),Z3656⟩,⟨Z1129,Z1931,(R u120 Z2840 120),Z3821⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4018,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 (R u76 Z1437 76) 92),(R u108 Z2255 108),(R Z3237 u59 59)⟩,⟨⟨Z706,Z4086,Z706,Z706⟩,Z1586,Z2388,Z3512⟩,⟨⟨Z984,(R Z4166 u60 60),Z984,Z984⟩,Z1791,(R Z2643 u116 116),Z3713⟩,⟨Z1182,(R u37 Z1970 37),(R u57 Z2923 57),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3943,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1229,(R Z2035 u56 56),(R u121 Z3028 121)⟩,⟨⟨Z406,Z4039,Z406,Z406⟩,Z1504,(R u101 Z2311 101),Z3333⟩,⟨⟨(R (R Z799 u12 12) u15 15),Z4112,(R (R Z799 u12 12) u15 15),(R (R Z799 u12 12) u15 15)⟩,(R (R Z1631 u28 28) u64 64),Z2437,Z3577⟩,⟨(R u21 Z1044 21),(R Z1843 u44 44),(R u101 (R u85 Z2746 85) 101),Z3763⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3984,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1305,(R u57 Z2080 57),(R u121 Z3137 121)⟩,⟨⟨(R Z481 u12 12),Z4056,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1532,Z2344,Z3412⟩,⟨⟨Z903,(R Z4130 u60 60),Z903,Z903⟩,Z1724,(R u121 Z2516 121),Z3632⟩,⟨(R u21 Z1085 21),(R u101 Z1896 101),Z2798,Z3791⟩⟩,⟨⟨⟨Z262,Z4002,Z262,Z262⟩,(R Z1367 u59 59),(R (R Z2143 u44 44) u58 58),Z3204⟩,⟨⟨(R u79 Z656 79),Z4073,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1553,Z2372,Z3473⟩,⟨⟨Z945,Z4148,Z945,Z945⟩,Z1760,(R (R Z2593 u116 116) u122 122),Z3663⟩,⟨(R u21 Z1140 21),(R u101 Z1936 101),Z2850,Z3830⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4022,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1447,(R u108 Z2261 108),(R Z3259 u128 128)⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4090,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,(R u79 Z1591 79),(R Z2406 u15 15),Z3519⟩,⟨Z990,Z1811,Z2650,Z3719⟩,⟨Z1193,(R u101 Z1987 101),(R u57 Z2927 57),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3949,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1245 57),(R u120 Z2047 120),(R u121 Z3039 121)⟩,⟨⟨(R u1 Z417 1),Z4043,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1511,Z2325,Z3339⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4116,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u92 Z1643 92),(R (R Z2456 u44 44) u64 64),Z3591⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u108 Z1855 108),Z2773,Z3773⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3988,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1312 u28 28) u58 58),(R u121 Z2102 121),(R u121 Z3150 121)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4060,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,Z1540,Z2348,Z3425⟩,⟨⟨Z922,Z4134,Z922,Z922⟩,Z1729,Z2553,Z3642⟩,⟨(R u85 Z1106 85),(R u37 Z1906 37),Z2823,Z3799⟩⟩,⟨⟨⟨Z286,Z4008,Z286,Z286⟩,(R u92 (R u76 Z1426 76) 92),Z2185,(R Z3209 u122 122)⟩,⟨⟨Z671,Z4078,Z671,Z671⟩,Z1560,Z2376,Z3496⟩,⟨⟨Z956,Z4153,Z956,Z956⟩,Z1770,Z2613,Z3670⟩,⟨(R u85 Z1157 85),(R u101 Z1940 101),(R u120 Z2888 120),Z3841⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4026,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1462 21),(R u108 (R u76 Z2265 76) 108),Z3263⟩,⟨⟨(R u79 Z765 79),Z4099,(R u79 Z765 79),(R u79 Z765 79)⟩,Z1597,Z2416,Z3525⟩,⟨Z1001,Z1817,(R (R Z2668 u56 56) u60 60),Z3735⟩,⟨(R Z1205 u56 56),(R u101 Z1998 101),(R u121 Z2936 121),Z3882⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
