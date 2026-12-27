import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2691909 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 12819341499) (lf 1612349146651181094) (lf 3539327)) (node (lf 117110136283283) (lf 11953940561512800755716) (lf 9445818464106941382832) (lf 131956428636256)) (node (lf 1368103) (lf 100949364644900102929432590) (lf 3260675) (lf 1368103)) (node (lf 16040452239) (lf 16846151899) (lf 3424585) (lf 16040452239))) (node (node (lf 13221666949) (lf 12953559221) (lf 15638257833) (lf 1884262)) (node (lf 118209782210711) (lf 56630687948871) (lf 1859763) (lf 118209782210711)) (node (lf 1035923583082487942) (lf 62128917192721) (lf 3522835) (lf 1035923583082487942)) (node (lf 106114751783057) (lf 1826911) (lf 3473751) (lf 106114751783057))) (node (node (lf 40134925950983) (lf 106115691405495) (lf 16175177957) (lf 123157382692916)) (node (lf 7010483411371519295630) (lf 1477220814650114056) (lf 1007675) (lf 7010483411371519295630)) (node (lf 1433773) (lf 14430150867) (lf 3506473) (lf 1433773)) (node (lf 12148170899) (lf 122609976598687) (lf 3539301) (lf 12148170899))) (node (node (lf 1543675923) (lf 1441187619047604256) (lf 132507192058031) (lf 125357211287616)) (node (lf 1351717) (lf 7315497029) (lf 210014909087806) (lf 1351717)) (node (lf 1433647) (lf 120960574849172) (lf 3424567) (lf 1433647)) (node (lf 1499191) (lf 15504023779) (lf 3506545) (lf 1499191)))) (node (node (node (lf 9798992004) (lf 12819325083) (lf 131407143297191) (lf 117657408552976)) (node (lf 1237015) (lf 125907571875973) (lf 1007667) (lf 1237015)) (node (lf 56628540153895) (lf 16040845519) (lf 3416479) (lf 56628540153895)) (node (lf 62125695688745) (lf 53332555817045) (lf 3244363) (lf 62125695688745))) (node (node (lf 4764803079) (lf 1564735) (lf 15638241449) (lf 123155906297886)) (node (lf 2080595987) (lf 127008023060679) (lf 2023639) (lf 2080595987)) (node (lf 10920688686960707141640) (lf 123709085556881) (lf 3440927) (lf 10920688686960707141640)) (node (lf 106114751766673) (lf 53332690001951) (lf 3318163) (lf 106114751766673))) (node (node (lf 9740061023700435124228) (lf 106115691307167) (lf 16175177901) (lf 105565330604086)) (node (lf 4362346527) (lf 1044945627757707400) (lf 16846266557) (lf 4362346527)) (node (lf 1417261) (lf 981902380739747986) (lf 3244331) (lf 1417261)) (node (lf 33538661834789) (lf 53332555735073) (lf 3457383) (lf 33538661834789))) (node (node (lf 12013707411) (lf 9445602264933595480224) (lf 1974385) (lf 123158724870216)) (node (lf 55528894308389) (lf 15906513101) (lf 2105585) (lf 55528894308389)) (node (lf 4228243495) (lf 1540282755446358038) (lf 3350935) (lf 4228243495)) (node (lf 1396146124410372118) (lf 1603340847750594596) (lf 3539315) (lf 1396146124410372118)))) (node (node (node (lf 4630585349) (lf 4362575931) (lf 9076843046387410583718) (lf 1474612)) (node (lf 47832446984199) (lf 954875284611965060) (lf 1666398938913718322) (lf 47832446984199)) (node (lf 10846928735012546469894) (lf 62127843434569) (lf 3383707) (lf 10846928735012546469894)) (node (lf 62125695672361) (lf 6510321749) (lf 3375445) (lf 62125695672361))) (node (node (lf 4764917767) (lf 35738356211743) (lf 15638012073) (lf 109962437656616)) (node (lf 6241624091) (lf 118211393151111) (lf 16577650871) (lf 6241624091)) (node (lf 1333091880732508168) (lf 8855378520966094717072) (lf 3309861) (lf 1333091880732508168)) (node (lf 132504104607889) (lf 6376054863) (lf 3473761) (lf 132504104607889))) (node (node (lf 900812293645844612) (lf 864796144299262110) (lf 7584211047) (lf 123157516910646)) (node (lf 6509830161) (lf 1695949) (lf 140754267504860) (lf 6509830161)) (node (lf 7315234853) (lf 1531274456545771540) (lf 3178801) (lf 7315234853)) (node (lf 1387137825643986964) (lf 1585320401457250336) (lf 3309933) (lf 1387137825643986964))) (node (node (lf 1220629) (lf 46734412161093) (lf 1657386792662171696) (lf 117661971955796)) (node (lf 10773348923201055662084) (lf 1695823) (lf 17248952545) (lf 10773348923201055662084)) (node (lf 91277957943850287122137102) (lf 1108007568553951430) (lf 3473729) (lf 91277957943850287122137102)) (node (lf 855784546461073558) (lf 130307766132901) (lf 3219847) (lf 855784546461073558)))) (node (node (node (lf 9463472261) (lf 4362575917) (lf 128108608659657) (lf 1736788)) (node (lf 118208171532435) (lf 56630151028807) (lf 2023603) (lf 118208171532435)) (node (lf 100616656707719) (lf 44535388905489) (lf 3244303) (lf 100616656707719)) (node (lf 62125695639569) (lf 14832853205) (lf 3539285) (lf 62125695639569))) (node (node (lf 13355786375) (lf 4228341815) (lf 62129722662957) (lf 131952670539816)) (node (lf 1302559) (lf 1646665) (lf 2015464) (lf 1302559)) (node (lf 1044928033423917192) (lf 5704933395) (lf 3375401) (lf 1044928033423917192)) (node (lf 3959873587) (lf 123710025162959) (lf 3375461) (lf 3959873587))) (node (node (lf 18143082831881) (lf 11806208975238779502624) (lf 7584210991) (lf 109964048269376)) (node (lf 123705863954577) (lf 1679437) (lf 8255299647) (lf 123705863954577)) (node (lf 15906250925) (lf 120960574963908) (lf 3506485) (lf 15906250925)) (node (lf 103366241173652) (lf 1153045214564843680) (lf 3408241) (lf 103366241173652))) (node (node (lf 3556941829) (lf 55530236715013) (lf 132507057856721) (lf 126458199326806)) (node (lf 125906229502117) (lf 6375989319) (lf 3187075) (lf 125906229502117)) (node (lf 12819226791) (lf 1108007568553853078) (lf 3178821) (lf 12819226791)) (node (lf 1107989974220062870) (lf 1062975421309026468) (lf 3408255) (lf 1107989974220062870))))) (node (node (node (node (lf 1106053) (lf 12685107379) (lf 1612345298024710182) (lf 1179664)) (node (lf 117110136283269) (lf 117111747322053) (lf 9445818463007429755056) (lf 126459138850916)) (node (lf 30239724216359) (lf 14966989007) (lf 3293443) (lf 30239724216359)) (node (lf 1450033) (lf 14967070875) (lf 3457353) (lf 1450033))) (node (node (lf 13221798021) (lf 12953559213) (lf 16175145189) (lf 1966192)) (node (lf 118209782145159) (lf 56630687883271) (lf 1728691) (lf 118209782145159)) (node (lf 1384489) (lf 123709085573321) (lf 3277079) (lf 1384489)) (node (lf 132504104607919) (lf 6510338139) (lf 3490135) (lf 132504104607919))) (node (node (lf 22541129293829) (lf 106115691405471) (lf 132507057823949) (lf 125356405981236)) (node (lf 8191075032088930599054) (lf 1477224663142154248) (lf 8255135803) (lf 8191075032088930599054)) (node (lf 1532077) (lf 14698586323) (lf 3522857) (lf 1532077)) (node (lf 12550856883) (lf 1008928926708973774) (lf 3359079) (lf 12550856883))) (node (node (lf 82814444134824463330082835) (lf 1441187618913386528) (lf 132507191861423) (lf 126456722931776)) (node (lf 29140078370853) (lf 7315628109) (lf 210014908956734) (lf 29140078370853)) (node (lf 3288719399) (lf 1761367) (lf 3473719) (lf 3288719399)) (node (lf 34638307581975) (lf 15436906723) (lf 3539313) (lf 34638307581975)))) (node (node (node (lf 1089541) (lf 16845889723) (lf 9076870068535266394310) (lf 126453501706256)) (node (lf 47832446984211) (lf 125908377247941) (lf 811091) (lf 47832446984211)) (node (lf 56627600613383) (lf 16040714383) (lf 3449251) (lf 56627600613383)) (node (lf 62126769446959) (lf 6510321755) (lf 3293515) (lf 62126769446959))) (node (node (lf 1543626759) (lf 35738356244535) (lf 128108474212521) (lf 126454441230366)) (node (lf 6107127827) (lf 118210990497927) (lf 2023607) (lf 6107127827)) (node (lf 1333091880732508196) (lf 132506252353737) (lf 3490079) (lf 1333091880732508196)) (node (lf 132504104607917) (lf 6510338127) (lf 3375457) (lf 132504104607917))) (node (node (lf 9740205138888510980100) (lf 105015911309471) (lf 15906676909) (lf 109963377180726)) (node (lf 6509830175) (lf 1044949476249747592) (lf 17248919773) (lf 6509830175)) (node (lf 3288703013) (lf 1744981) (lf 3309867) (lf 3288703013)) (node (lf 29140480991253) (lf 1585320401457348688) (lf 3506535) (lf 29140480991253))) (node (node (lf 14161191059) (lf 1153027620231053472) (lf 62129856946257) (lf 125357748158536)) (node (lf 55528088969221) (lf 14832738501) (lf 2105569) (lf 55528088969221)) (node (lf 3154436111) (lf 1540278906820018198) (lf 3375425) (lf 3154436111)) (node (lf 1396149973036613654) (lf 1603336999258325028) (lf 3252619) (lf 1396149973036613654)))) (node (node (node (lf 2483200005) (lf 4094124085) (lf 9076870068535266164902) (lf 1490998)) (node (lf 10256632915856606773254) (lf 1026932878649892996) (lf 2056439) (lf 10256632915856606773254)) (node (lf 10847144907794660253702) (lf 62128917192783) (lf 3178761) (lf 10847144907794660253702)) (node (lf 62126769446957) (lf 6510321741) (lf 3391829) (lf 62126769446957))) (node (node (lf 4765048839) (lf 4362592311) (lf 8855486620552901755048) (lf 123156577386536)) (node (lf 4093911061) (lf 127008023044231) (lf 17181884648) (lf 4093911061)) (node (lf 1333091880732491784) (lf 1728595) (lf 3211559) (lf 1333091880732491784)) (node (lf 3691421747) (lf 6376054815) (lf 3490145) (lf 3691421747))) (node (node (lf 112161729912964) (lf 1581121) (lf 62129856897103) (lf 125356540198966)) (node (lf 6510092321) (lf 1794253) (lf 140754267504828) (lf 6510092321)) (node (lf 7315365933) (lf 1531270608053633044) (lf 3375413) (lf 7315365933)) (node (lf 11363464594523139899412) (lf 1585320401323032608) (lf 3342701) (lf 11363464594523139899412))) (node (node (lf 3556941843) (lf 55530505183301) (lf 13577312605488510795824) (lf 125358553464916)) (node (lf 99517413531813) (lf 5436465223) (lf 17248952513) (lf 99517413531813)) (node (lf 11879702695) (lf 999917328870719638) (lf 3506497) (lf 11879702695)) (node (lf 1107989974220161190) (lf 1062977070778040516) (lf 3416479) (lf 1107989974220161190)))) (node (node (node (lf 10000343173) (lf 4094074925) (lf 128108608659625) (lf 1753174)) (node (lf 118209782145171) (lf 56630687899719) (lf 2056419) (lf 118209782145171)) (node (lf 127005875314855) (lf 62128917192781) (lf 3293455) (lf 127005875314855)) (node (lf 62126769446929) (lf 15101305045) (lf 3359063) (lf 62126769446929))) (node (node (lf 11208417415) (lf 4228341791) (lf 62129722466349) (lf 100067638165556)) (node (lf 86441664369572614550798358) (lf 40136939708425) (lf 2097384) (lf 86441664369572614550798358)) (node (lf 1044931881915941000) (lf 6107619411) (lf 3408169) (lf 1044931881915941000)) (node (lf 3691405331) (lf 123710025162911) (lf 3391845) (lf 3691405331))) (node (node (lf 82209907429036952849072136) (lf 1441187619047702576) (lf 7449927759) (lf 116561118134336)) (node (lf 123708011454623) (lf 6241787981) (lf 8255168575) (lf 123708011454623)) (node (lf 12684992677) (lf 120960574963860) (lf 3522869) (lf 12684992677)) (node (lf 99517749035156) (lf 1153045214430625952) (lf 3441009) (lf 99517749035156))) (node (node (lf 5704425477) (lf 55531042086981) (lf 9445818464107210014928) (lf 131955757547606)) (node (lf 125906229436549) (lf 7449731143) (lf 3195139) (lf 125906229436549)) (node (lf 16040452263) (lf 9076798001593970114710) (lf 3211591) (lf 16040452263)) (node (lf 9076653868811560468630) (lf 1892455) (lf 3441023) (lf 9076653868811560468630))))) (node (node (node (node (lf 1204357) (lf 12685107355) (lf 1612349146650951718) (lf 109960827043856)) (node (lf 98966046916740) (lf 125908377215173) (lf 1007715) (lf 131956697071716)) (node (lf 56628003282983) (lf 14966972615) (lf 3326211) (lf 56628003282983)) (node (lf 35737416622121) (lf 9224371956933029675162) (lf 3490121) (lf 35737416622121))) (node (node (lf 1543577607) (lf 12685058221) (lf 132506789388457) (lf 109961766567966)) (node (lf 963857191810515078) (lf 12027664488512367419398) (lf 1126035161941164210) (lf 963857191810515078)) (node (lf 22542605918217) (lf 123709085573265) (lf 3326231) (lf 22542605918217)) (node (lf 132503030849681) (lf 53332690001999) (lf 3539287) (lf 132503030849681))) (node (node (lf 40134925950981) (lf 106115691372719) (lf 132507057823917) (lf 126455917625396)) (node (lf 8191210140627843072142) (lf 1477224663142137864) (lf 2056411) (lf 8191210140627843072142)) (node (lf 1532079) (lf 14698602707) (lf 3162411) (lf 1532079)) (node (lf 12282388627) (lf 1008928926708908190) (lf 3408231) (lf 12282388627))) (node (node (lf 10134659219) (lf 1153027620231151792) (lf 131407143362735) (lf 131954281152576)) (node (lf 55528357437477) (lf 14027432133) (lf 210014103650366) (lf 55528357437477)) (node (lf 4228259887) (lf 52232641372183) (lf 3506487) (lf 4228259887)) (node (lf 1396149973036711974) (lf 1876069) (lf 3359091) (lf 1396149973036711974)))) (node (node (node (lf 1409359877) (lf 1548349) (lf 9076870068535266394278) (lf 1294366)) (node (lf 47830836371463) (lf 125907840311429) (lf 811059) (lf 47830836371463)) (node (lf 56628540203047) (lf 1712209) (lf 3514795) (lf 56628540203047)) (node (lf 35737416605737) (lf 6241869909) (lf 3342667) (lf 35737416605737))) (node (node (lf 2617368583) (lf 4362592315) (lf 16175145161) (lf 98967321215016)) (node (lf 102265185853586) (lf 127007083520135) (lf 16577781975) (lf 102265185853586)) (node (lf 10920688686960707141640) (lf 123709085524113) (lf 3178789) (lf 10920688686960707141640)) (node (lf 132503030833297) (lf 6510338079) (lf 3408225) (lf 132503030833297))) (node (node (lf 110512261111943) (lf 105015642808479) (lf 1080994217999302828) (lf 116560447045686)) (node (lf 53330676293663) (lf 745551) (lf 17248788669) (lf 53330676293663)) (node (lf 4094042157) (lf 51132995510293) (lf 3326251) (lf 4094042157)) (node (lf 1387141674136125476) (lf 1585320401457348640) (lf 3539303) (lf 1387141674136125476))) (node (node (lf 10403111059) (lf 1153027620096835744) (lf 62129856946225) (lf 126457259802696)) (node (lf 55528894341157) (lf 15906480325) (lf 2105537) (lf 55528894341157)) (node (lf 7449468967) (lf 1540282755446259734) (lf 3408193) (lf 7449468967)) (node (lf 11437260579116744491030) (lf 1603340847750348836) (lf 3449251) (lf 11437260579116744491030)))) (node (node (node (lf 4630683653) (lf 35738221977645) (lf 9076870067985174806694) (lf 1572928)) (node (lf 10256777031044682629126) (lf 1630279) (lf 2023651) (lf 10256777031044682629126)) (node (lf 10847144912193109417990) (lf 53331750395977) (lf 3293449) (lf 10847144912193109417990)) (node (lf 35737416572945) (lf 6241820749) (lf 3473749) (lf 35737416572945))) (node (node (lf 10134560903) (lf 4362592303) (lf 1941613) (lf 125355600674856)) (node (lf 6241394709) (lf 963883583378350214) (lf 17181884648) (lf 6241394709)) (node (lf 792726454291169416) (lf 5839167571) (lf 3227943) (lf 792726454291169416)) (node (lf 3959857203) (lf 123710025195735) (lf 3514795) (lf 3959857203))) (node (node (lf 9961593097067841052678) (lf 35738356260913) (lf 62129856897071) (lf 126456051843126)) (node (lf 53330676293649) (lf 1794255) (lf 140754267373756) (lf 53330676293649)) (node (lf 11879686309) (lf 12544200348022960848916) (lf 3391797) (lf 11879686309)) (node (lf 1387141674136010772) (lf 1153045214564942032) (lf 3285391) (lf 1387141674136010772))) (node (node (lf 5704425491) (lf 55531042054213) (lf 1657386792661942320) (lf 126458065109076)) (node (lf 99517145063557) (lf 6376005711) (lf 17248821441) (lf 99517145063557)) (node (lf 12819243183) (lf 1108007568553951382) (lf 3522881) (lf 12819243183)) (node (lf 1107989974220161174) (lf 1062977070778040484) (lf 3359103) (lf 1107989974220161174)))) (node (node (node (lf 11074084997) (lf 12953559227) (lf 16175145191) (lf 1835104)) (node (lf 100615985488007) (lf 47833655336967) (lf 2056403) (lf 100615985488007)) (node (lf 127005875364007) (lf 62128917192777) (lf 3522833) (lf 127005875364007)) (node (lf 91882494649641645491191824) (lf 15101305037) (lf 3408215) (lf 91882494649641645491191824))) (node (node (lf 13355901063) (lf 4228309039) (lf 1639371844329504812) (lf 105565196386356)) (node (lf 86441664369572614550798350) (lf 1477224663142154308) (lf 2056315) (lf 86441664369572614550798350)) (node (lf 385069) (lf 5839151123) (lf 3424553) (lf 385069)) (node (lf 12282405043) (lf 123710025097375) (lf 3457381) (lf 12282405043))) (node (node (lf 7674638256168252850316) (lf 1441187619047702560) (lf 7449927727) (lf 117660629778496)) (node (lf 105563922088080) (lf 7315529805) (lf 7449862207) (lf 105563922088080)) (node (lf 15906218149) (lf 117112082825364) (lf 3359031) (lf 15906218149)) (node (lf 846776247694688404) (lf 1859683) (lf 3457393) (lf 846776247694688404))) (node (node (lf 5704687637) (lf 55531042021381) (lf 9445818464107210014896) (lf 125359358771296)) (node (lf 810742502202318980) (lf 5302181903) (lf 3227907) (lf 810742502202318980)) (node (lf 12819226767) (lf 6376104027) (lf 3375433) (lf 12819226767)) (node (lf 4228358203) (lf 61029808365607) (lf 3473791) (lf 4228358203))))) (node (node (node (node (lf 1204359) (lf 16845873339) (lf 128108608413863) (lf 116557896908816)) (node (lf 116558232961156) (lf 117111478853765) (lf 1007699) (lf 131956831289446)) (node (lf 30239321546759) (lf 16040714439) (lf 3350935) (lf 30239321546759)) (node (lf 26941189333009) (lf 1810525) (lf 3162443) (lf 26941189333009))) (node (node (lf 2617319431) (lf 864795044787683500) (lf 15638241481) (lf 116558836432926)) (node (lf 1269787) (lf 118211393167559) (lf 2023655) (lf 1269787)) (node (lf 26940786663433) (lf 132505178579145) (lf 3359007) (lf 26940786663433)) (node (lf 106114751766697) (lf 6510338135) (lf 3359067) (lf 106114751766697))) (node (node (lf 40134926016521) (lf 106115691372703) (lf 16175177933) (lf 131953475846196)) (node (lf 1318945) (lf 1044949476249747652) (lf 2056379) (lf 1318945)) (node (lf 12483674284) (lf 14430134419) (lf 3195179) (lf 12483674284)) (node (lf 1482805) (lf 1843297) (lf 3424615) (lf 1482805))) (node (node (lf 10403094675) (lf 1153027620231151776) (lf 131957436039342) (lf 116561655005256)) (node (lf 29139809902597) (lf 14832771277) (lf 1720442135247568958) (lf 29139809902597)) (node (lf 7449485359) (lf 1540282755446358086) (lf 3522871) (lf 7449485359)) (node (lf 1396149973036711958) (lf 1603340847750594628) (lf 3391859) (lf 1396149973036711958)))) (node (node (node (lf 2483101701) (lf 35738222026805) (lf 8781695141208057757862) (lf 1376296)) (node (lf 47832447049751) (lf 125908377182341) (lf 679987) (lf 47832447049751)) (node (lf 56628540137479) (lf 53331750412361) (lf 3547567) (lf 56628540137479)) (node (lf 26941055115281) (lf 53332555767885) (lf 3359055) (lf 26941055115281))) (node (node (lf 2617434119) (lf 35738356211759) (lf 16175145129) (lf 100066832859176)) (node (lf 6241345557) (lf 127008023109831) (lf 16577781943) (lf 6241345557)) (node (lf 1333088032240467976) (lf 8265082710607389065360) (lf 3227941) (lf 1333088032240467976)) (node (lf 132504104607913) (lf 6376087639) (lf 3440993) (lf 132504104607913))) (node (node (lf 110512261177481) (lf 864796144299327662) (lf 1957999) (lf 117659958689846)) (node (lf 4362346513) (lf 181425459019852) (lf 15906611389) (lf 4362346513)) (node (lf 7315267629) (lf 1531274456545771588) (lf 3457327) (lf 7315267629)) (node (lf 1387141674136125460) (lf 12986944728738600452128) (lf 3178861) (lf 1387141674136125460))) (node (node (lf 14161207443) (lf 1613893) (lf 1657386792662171728) (lf 131954818023496)) (node (lf 55528894275589) (lf 15906611405) (lf 17248952513) (lf 55528894275589)) (node (lf 7449600047) (lf 12617996332616565440534) (lf 3440961) (lf 7449600047)) (node (lf 105015642742935) (lf 130307766132933) (lf 3187075) (lf 105015642742935)))) (node (node (node (lf 4630814725) (lf 4362575925) (lf 15638257893) (lf 1638472)) (node (lf 100615985488019) (lf 47834058006599) (lf 2023635) (lf 100615985488019)) (node (lf 100617059377319) (lf 62127843418185) (lf 3326217) (lf 100617059377319)) (node (lf 62126769446953) (lf 15101305051) (lf 3490133) (lf 62126769446953))) (node (node (lf 11208302727) (lf 4362592287) (lf 62129722662989) (lf 126455112319016)) (node (lf 6241624097) (lf 1035941177416278150) (lf 2097398) (lf 6241624097)) (node (lf 8560081976655523119240) (lf 6107603027) (lf 3309863) (lf 8560081976655523119240)) (node (lf 3557187603) (lf 123710025195679) (lf 3539297) (lf 3557187603))) (node (node (lf 9961593105864873598982) (lf 35738356260897) (lf 7584211023) (lf 131953610063926)) (node (lf 106113677910161) (lf 14631420108) (lf 140753327849660) (lf 106113677910161)) (node (lf 12685025453) (lf 1531274456545656852) (lf 3473717) (lf 12685025453)) (node (lf 103366241173668) (lf 1153045214564941984) (lf 3375473) (lf 103366241173668))) (node (node (lf 46732801122323) (lf 46734143692805) (lf 1657386792527724592) (lf 131955623329876)) (node (lf 125906229469349) (lf 7449747535) (lf 3162371) (lf 125906229469349)) (node (lf 16040468655) (lf 1108003719927611542) (lf 3547567) (lf 16040468655)) (node (lf 1107986125593821334) (lf 1044961022799544484) (lf 3383707) (lf 1107986125593821334)))) (node (node (node (lf 11074183301) (lf 12685107381) (lf 15638257865) (lf 1867876)) (node (lf 118208171532423) (lf 56629748359175) (lf 2056371) (lf 118208171532423)) (node (lf 127005875298439) (lf 53331750363153) (lf 3490067) (lf 127005875298439)) (node (lf 106114751783081) (lf 14832804045) (lf 3424599) (lf 106114751783081))) (node (node (lf 13356032135) (lf 4228309023) (lf 1639370194458083372) (lf 109963242962996)) (node (lf 88521357615255) (lf 12101424440460528091144) (lf 1007707) (lf 88521357615255)) (node (lf 163831125229612) (lf 6107586579) (lf 3457321) (lf 163831125229612)) (node (lf 12550840499) (lf 122610245099679) (lf 3506533) (lf 12550840499))) (node (node (lf 7674638256168252850312) (lf 11806208975238779502624) (lf 132507192058063) (lf 123158187999296)) (node (lf 123158188531870) (lf 6241755205) (lf 210014909087838) (lf 123158188531870)) (node (lf 15906349229) (lf 990909030104334484) (lf 3408183) (lf 15906349229)) (node (lf 103366241058964) (lf 6913040483) (lf 3482023) (lf 103366241058964))) (node (node (lf 46732801122309) (lf 11953868503918762827780) (lf 9445818464107209818288) (lf 126458870415456)) (node (lf 1026915284316102788) (lf 7449731087) (lf 3252619) (lf 1026915284316102788)) (node (lf 16040583343) (lf 104576584825608357357961242) (lf 3408201) (lf 16040583343)) (node (lf 8254906427) (lf 1612349146651181126) (lf 3506559) (lf 8254906427))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9a344c29b06cd 0x7e2345c2a1074a 0x7d20f8c1f10932 0xcd41b441f9837a) (w 0x1a3e24384e28d1b 0x1764348c5f30b75 0x1a562fb859a8d27 0x17dc2ae46978afa)) (q (w 0x8f408181e48d33 0x14b42a480f1027e 0x13dc27e84f909fe 0x1284206452d8002) (w 0x1144270469b8932 0x110401082928d3b 0x1314268835906b6 0x19c056469f8686))) (q (q (w 0x1a8624481e680cf 0x17ec2b286a389c6 0x167c2d1850b0a1a 0x1a9e1db82d68d4b) (w 0xd6a354c48f06d1 0xd42355c4d1093a 0x17dc2fa46ad866a 0xcd4047836a8d5f)) (q (w 0xdcc24b83788d63 0x20c143835c86e7 0x1ace24284e686f3 0x1ad628885f509c9) (w 0x197e27684eb0cbd 0x51a35bc49309a1 0xffa121c2430492 0x10c425d424987be)))) (q (q (q (w 0x15aa35dc4eb0d73 0x96612c86b58d6a 0x1af62cd85f70b21 0x15b2359c6b307fd) (w 0x17dc2d546bf8be6 0xf44361c5f50d83 0x14442f284908d8b 0x17242ef85a08bcb)) (q (w 0x1b2635c864a8d8f 0x16b4365c5f30b25 0x185c213861e8d9b 0x1b4622083f28d9f) (w 0x1b061b386c10b35 0x15cc2d9c5b50b65 0x155236ac3d10da7 0x340e846bf8d7e))) (q (q (w 0x14342ac81d08daf 0x121c26f46d98b2e 0x16b41e946db86ce 0xd6236ec5930a12) (w 0x15b413142838506 0x1b8636a82628dbf 0x15aa371c23309c5 0x15ac13046e58bee)) (q (w 0x1ba62fa85110dcf 0x1a642b546eb89c2 0x1bbe21684ba8ddb 0x762378c0f3028d) (w 0x69c0a346f38932 0x1bd60d7826c834f 0x137a37bc55d03c9 0x17dc2eb46f98912))))) (q (q (q (q (w 0x12e237ec5c30df7 0x110426b46ff8956 0x1c0e2f985d88e03 0xb3c2a585a90b15) (w 0x12a425b4705827e 0x1c2625584b68e0f 0x1c2e04081c103b1 0xbfe17e82ff0db5)) (q (w 0x99236dc4310971 0x88426a470d835e 0x4fc283854c8e1f 0x1c461a0835a8a9b) (w 0xfaa389c68f06cd 0x131c0a34715891a 0x1c661d383d08e2f 0x149238dc45109c9))) (q (q (w 0x17cc2aa45258a0e 0x165c2da85588e3b 0x1b6636c83528e3f 0x177c2ca47218366) (w 0xfac1a987238b7a 0x1c9e08b81f08e4b 0x1392372c6e50be9 0x1afc13146e98dd2)) (q (w 0x1cae36e83568e53 0xdda2cbc5b50b2d 0x10d426b472d8946 0x1cc62fb85c28e5f) (w 0x12fc27147338b72 0x125c25181f68e6b 0x1ce624484e28e6f 0xe12399c7330805)))) (q (q (q (w 0x123c1a9473b898a 0x152e2a5813e8e7b 0x139423a86fb0be9 0x138c24481d08df7) (w 0x144428485f50aaa 0x9842b5856d0beb 0x1d0634783688e7f 0x9723a1c4b103ed)) (q (w 0x1ca40ea46ed8dda 0x972394c0e9032e 0x14242b687458466 0x15560d981cf0aaa) (w 0x7923a3c23303c9 0x15ba376c2330dda 0xf0a29ec53d0bda 0x31406083050706))) (q (q (w 0xe0e14283f68183 0x166c1e1c3a706cd 0x123c0e747498a22 0x101c25384b88e97) (w 0x17ec2d187128e9b 0x15842b2850b0a1a 0x142e11983a703ca 0x17ec286c5ed0b3d)) (q (w 0x123c371859f86ce 0x142e1d3850b0912 0x1c4e066823704c1 0x16bc2c0c5ed0b01) (w 0x1d461e882c30e9f 0x15862fd85ed0ac1 0x180a3a9c4e303ca 0x17ac27e4755808e)))))) (q (q (q (q (q (w 0x1d6600085490eaf 0x1d6e10f8225028d 0xb3c00087570b11 0x1bc637881da8eaf) (w 0x76a3aec1b30399 0x1d242c8475f837a 0x164c2f9857e8ec3 0x144628886f68ec7)) (q (w 0x16aa37bc39107a5 0x12340f247658a22 0x1da60d981e48ecf 0x138a3b5c0e907d5) (w 0x824127476d8d86 0x1412061c0c50186 0x122c1f340c58a0e 0x14242c985bb069e))) (q (q (w 0x92c0ad81468413 0x6f40fc81db03b2 0x14162da85a2849f 0x34c1e645078aca) (w 0x1dbe074812a8b77 0x1da23b8c1c3028d 0x1f41a847738466 0x129c25947758722)) (q (w 0x32e065860c8eef 0x1de61e686d304b9 0xd9a360c6c10799 0x1afc12e477b866a) (w 0x141c0f4477d839e 0x16162da85848eff 0x4c416185418a82 0xf42098c197063a)))) (q (q (q (w 0x9d415f47818642 0x1e0e13a834e857f 0x13f627f84fd0001 0x13fe19a876106a1) (w 0x11ea3b0c48f06a1 0x9d43214785861a 0x6f40eb47878c7e 0x150e28785428f13)) (q (w 0x7942b3c50f0acd 0x1e3618e82c28f17 0x4fa287c50f0ab5 0x3e43c4455b8eb2) (w 0x1e3e3a783d28eb3 0xb3a2a4c549027d 0x81c37845898b12 0x177c2ee46f1893e))) (q (q (w 0xaf23c8c5b10bbb 0x9d43a7c3d30e9e 0x9d415e4793863a 0x1e5e1c8872a8f2b) (w 0x7623ccc1970edd 0x56c0ec479b803e 0x160e2ef85828f3b 0xd4a37bc31d0ded)) (q (w 0x122437147638ec6 0x1e8622583f48f3f 0x23d1c3910799 0xd4227bc4f909ee) (w 0x13fa27cc5090b26 0x1a542a944ff8722 0x14fe2ef853e8a13 0xdaa3a4c7490b55))))) (q (q (q (q (w 0x2241b647a58efe 0x1b061d386c08f4f 0xfda3d4c1b303d1 0x3a4097428f851e) (w 0xe4406986c08f57 0x13fe03e84fe8f5b 0x14e23d7c57d0f29 0x15762ae87b18bee)) (q (w 0xcd41c886dd0ee9 0x7b4283836a8f67 0x1ed62a1812a83db 0x16e23dbc34106b9) (w 0x8dc27147b98bee 0x12341f447bb8766 0xfc40eb47bd83a2 0x12dc249849909a6))) (q (q (w 0x5540eb43f18976 0x5560ac84d3093e 0x17ea3dfc45109bd 0x13c425a47c18bda) (w 0x1f16253841d0f87 0x1f1e0a0814304a1 0x129c20b83e10821 0x1400180a48f93)) (q (w 0x1f3627a87068f97 0x1e223e7c3b906e1 0x223cdc1bd0f36 0x1af41a847d18136) (w 0x114420247d38d1a 0x1014363836a8fab 0x6fc07f81d68faf 0x17cc2e241438286)))) (q (q (q (w 0xf401f81f68fb3 0x1f6e1838466807f 0xb023eec48b0805 0xf8420646978d2e) (w 0x1f8620f84b88fbf 0x171c23885ed0bb5 0x1f8e2eb84748bb7 0xdaa2edc5db0801)) (q (w 0xcd414d86ad0d7a 0x1f9634984708d7b 0x12342da85cb0805 0x11441ff45a38b46) (w 0x1fa624283fe8fcf 0x7b61b585a303d9 0x134a2d1c72307cd 0x1f042e347eb886a))) (q (q (w 0x17262ef85c88f83 0xd4a3ecc7d90b25 0x1fb615c83350f0e 0x10522e1c7b10b85) (w 0x1056080844f052a 0x101e1bb840703ed 0x1ec6080808903ed 0x12e22dec5df0b79)) (q (w 0x12ea3f7c4a7082e 0x6a412147f1883a 0x7623f9c26704da 0xe1c03884d5093e) (w 0xfb23fac34f06a6 0x764070849f0fd6 0x1f741b547eb83be 0x1fe612081468fef))))))) (q (q (q (q (q (q (w 0x7600d801d03bd 0x166a3fdc44109a5 0x9d41b583eb0f72 0x10422cdc3df0536) (w 0x12840eb40398072 0x31606280008f73 0x9423fec11f03ed 0x3ec0ed42518402)) (q (w 0x20060bd81f28fff 0x6f40fc817903ed 0x96622882589007 0x124c2638803028d) (w 0x201e1ef8400900b 0x942404c4af03f1 0x164a128c1f91006 0x1e740ed45938e06))) (q (q (w 0x1e760cb82588e07 0x202e080822903e1 0x100a2bac5770ae9 0x942406c29b07be) (w 0x6f40ec8803049e 0x180c0cc8622849f 0x114414d87d68333 0x36c121826a84a3)) (q (w 0x1c00180868faf 0xee01d81f2901f 0x171a408c7c109c9 0xe6c1ad45c78bda) (w 0x88c10e81468bdb 0x1f4e19a87d29027 0x7e240ac3ef09a1 0x12a425948178956)))) (q (q (q (w 0x206e25584b49033 0x1f8240ec4f10ddd 0x8940aa47e1894e 0x1fce06b87f282ab) (w 0x217fc3b105fd 0x13ec00045038a06 0x6280800089f7 0x18a280c51f00c5)) (q (w 0x151409f40638a42 0x4fe2a3813e8a3f 0xb3a0b8c54f02e1 0x162c16745218b0e) (w 0xb3e2c682ce8a8b 0xdfa180c58f0601 0x179c248437f8b4e 0x12462f484908a8f))) (q (q (w 0xc02293c5f70a4d 0x17dc1bf43018bee 0x151e2f9854686ff 0x14aa0b8c5df02e1) (w 0x16d4280452b8b6a 0x14762bb851c8a03 0x147a031c57700c5 0x17bc290451f8bde)) (q (w 0x13ee2f884fa8a43 0x14ba09fc5f1027d 0x17ac29a452f8bd6 0x62ea80008a6b) (w 0x146a28ac5a90a29 0x16a4281451b8b52 0x15162d485448a07 0x1a7a28bc5690a2d))))) (q (q (q (q (w 0x3a43de454f85a6 0x3a438a81cc8ad3 0x6dc0da855a8aef 0x1c7434885768b0f) (w 0x8c404781e68aef 0x162e25784108463 0x159c0f3458d8236 0x11340af84d48b1f)) (q (w 0xd84176849d0b4f 0x16a61cd86ab06b6 0x16d631f829b0c89 0xdb419e829d09f9) (w 0x114432245d586d2 0x3d40ed45df8c8e 0x169c26845e7837a 0x6840d487f88b4f))) (q (q (w 0x9aa2f4c26d04ce 0x7c0eb45eb848a 0x50e0a181bf0bdf 0x1d5a13fc57904fd) (w 0xb122f8c339066e 0x1e3c16245f3863a 0xbbc0ae844c8bef 0x126426984d503ae)) (q (w 0x1cf40e742ef8926 0x1c5a34fc71d0d96 0x56626b84d502b2 0x1aae082810b0ab5) (w 0x50e0df814303b1 0x6860d481a1028d 0xf7c22881090801 0x1c561d187348353)))) (q (q (q (w 0x1c5e189831b059d 0xf4239ac109100d 0x98a39ec47509ba 0x178c39e478f832e) (w 0x174421f473d8b6e 0x1b0c1e647bd8a8a 0x1fe61c483a30e2a 0x7d240fc1bb03cd)) (q (w 0x6f4410c0a1048e 0xe8c1e648238962 0x209e1c3872e904b 0x1b2c357868f06a1) (w 0x20a61e685ad0b56 0x2092415c4c709a9 0x20b638b88258716 0x20be11f83ad09c9))) (q (q (w 0xd6a141c39f0505 0xf7c3f348318106 0x20ce24481e48fcf 0x138a41ac10703d1) (w 0xe44414423b8476 0x159c35786a2906f 0x22351c5b70b56 0x1f4204cc099013e)) (q (w 0x59c27047d18146 0x173c21e483982ca 0x53c290c5211077 0x67428f8550907b) (w 0x154611c81e4833b 0x154241fc14f0879 0x6f40ec45518372 0x210e01884029083)))))) (q (q (q (q (q (w 0x59e0b38163100d 0x210a422c2211081 0x8843c44843805e 0x212626084e2908f) (w 0x210a425c2e307cd 0x10d4268484d87be 0x21460118008909f 0x4ba429c44901fd)) (q (w 0x12c40fc48558026 0x215e11484e283f3 0xdca42cc0a103f5 0x138242dc2950742) (w 0xc34165485d8982 0x6140c6854a8597 0x118408e840c90bf 0x14f629e826090c3))) (q (q (w 0xd3a431c57504b9 0x1e7c0f34865866e 0x9842b586990d5e 0x1cd417d84028f3f) (w 0xd3a433c10907be 0x113c26f48698666 0x21b614a837290d7 0x1044205817b028d)) (q (w 0x1354224849b098e 0x131c269486f89ae 0x21ce2b385cc90e3 0x21d61d583a30a89) (w 0x21de1d583a30b11 0x1d4e26081b90ea5 0x14e243cc6cb06a5 0x1b4c1e645118a22)))) (q (q (q (w 0x6ac0d1814690f7 0x21f615382d68357 0xde243fc0810011 0xf041b843798682) (w 0x1b341ab4881854e 0x1e7e119879e9107 0x221611b83ad0dd1 0xf34443c6cd06a1)) (q (w 0x17be2f781d89113 0x137a445c3470011 0x15ba446c3cd0d86 0x214c0eb488f8b8e) (w 0x124c24c84d30bde 0xaf417c83d08bdf 0xcc1524853861e 0xbdc17983fe9123))) (q (q (w 0xd2603783489127 0x24a44ac28501fd 0x12ea049c0010a46 0xf4244bc42d09e6) (w 0x640294899863e 0x1e8a00cc05d00be 0xc8c1ec405381a6 0x13ac25b405d877a)) (q (w 0x13423d1c4ab07b3 0x17fc272489b8882 0x1ff625787fc913b 0x1d4201bc0370071) (w 0x1a541b440398536 0x12da3a8c3cd0b56 0x13a425b489f89da 0x228e21384b89143))))) (q (q (q (q (w 0x22961ba8305056d 0x114e229829907fd 0x1abc11b83ad0e35 0x1e441e948a78b56) (w 0x9d439548a988ea 0x229e45383d29157 0x22522f7c5ef05dd 0x15e41404287850e)) (q (w 0x1304382428189ee 0x139427182fb08b2 0x15e634a86af06ce 0x1a2237ec6fd0809) (w 0x3e41fa47dd8fba 0x1d342064445888a 0x141444e440b8816 0xf4244ac68908a2))) (q (q (w 0x12d21d4c0cd0752 0x5fc400489d8846 0x25c04e80089003 0x22be1a08376915b) (w 0x205a143c28706c1 0xee0de84ab0076 0xf3244ec4e91139 0xf84205476d8eda)) (q (w 0x12d2458c4a7082e 0x1c1a459c4a7082e 0xbfc18048b589da 0x1abc34a8457052e) (w 0xc0636383fe85ff 0x1adc44e48b786da 0xaa416346b78882 0x22ee1a083589173)))) (q (q (q (w 0x22f61ef82750e49 0xb0a45fc28506b1 0x1f0427042c38afa 0x168e2d183529183) (w 0xd5a461c0a3115d 0xf7c1f448c584ea 0x23260d981ce918f 0xd6a465c23303cd)) (q (w 0x1a921adc3590042 0x22c2352c3a70466 0xe9c02948cd889e 0x1c3e276870e80a7) (w 0x1d12467c71f039d 0x234610b874581a6 0xdda469c07d039d 0xa141ae48d5895a))) (q (q (w 0x163e2c785a491af 0x98a3dac7b50b81 0x143c2e048d98aea 0xdd4182837691b7) (w 0x23762548374860b 0x237e2f28553039d 0x1dda470c493113d 0x13d425d48e3883e)) (q (w 0x23962ba85c089eb 0x239e1b8803d06e9 0xac604f82b106e5 0x239a474c4a90971) (w 0x1f0a473c4a90682 0x1a4c23747c38952 0x108c25d469387ce 0x17342b3874691d7)))))))) (q (q (q (q (q (q (q (w 0x142e084850a91db 0xa0a477c217039d 0x12541c148f18682 0x21c6220887091e7) (w 0xd4a39dc3b50e75 0x127426848cf919e 0xb9617282e906b2 0x169a465c1b31195)) (q (w 0x108425c48f5872e 0x23e60cb847491ef 0x1bba47dc6c509c9 0x34c12e48fd89d2) (w 0x240614288ba91ff 0x213a481c34506e9 0x151a427c3e7070e 0x13a425a49058396))) (q (q (w 0x242608d81f6920f 0x228a1e2c2d30789 0x14d408a490b8956 0x243e07b875e921b) (w 0x222a488c6a903d1 0x12b41b983750566 0x244e0bb84669117 0x6fe07b81bf03ad)) (q (w 0xb020cfc19f034d 0x496406829b024a 0x69e171837d059d 0xdf611c823d0e09) (w 0x163248ac02301f9 0x1fc062458d87c2 0xd1439d491780ee 0x8040a3473b872e)))) (q (q (q (w 0x246626a84d102be 0x6e00f801b0269 0x163209ac587039d 0x20d4078441b8836) (w 0x1524281852f0122 0xe9c3a0452f8a96 0xcd42cd45878466 0x2034363836c8b1b)) (q (w 0x16ac029459b8536 0x246e1d3868d0d2a 0x166a48ec4ab113d 0x55c00d491f875a) (w 0x55e13a83ea8037 0x76a3efc11d0fbd 0x1dfc1b449218946 0x235e1a088d68eff))) (q (q (w 0xa42408c8110801 0xe843df492385da 0x103418382b4924b 0x1cbe106872e924f) (w 0x13fa494c3a70795 0x12741af492b8536 0x24b628785cc86bf 0x1f7a497c30307b5)) (q (w 0x85c0ea47df895e 0xa4601182909263 0x1efa499c3410bd9 0xd0446e49358f82) (w 0x102e253840a91bb 0x230a172c2e705c9 0x13a435b48c38962 0x153e1cc854e8d6f))))) (q (q (q (q (w 0x101a442c0cd1109 0xec417f4407895e 0x103c24a841285ff 0xbfe18882fe881f) (w 0x104e1c4838f059d 0x185a3b5c3df0ed5 0x24141a947558eaa 0x184421855a920b)) (q (w 0x7440e6816503fa 0x143c3b481e90256 0x4240d985670a86 0x4ac0a681cc83fb) (w 0x6cc2a1850f03fa 0x1444095414d8212 0x1cd4084816702de 0x210c030850282cf))) (q (q (w 0x7441f581e9002a 0x14e438e86910d32 0x3a41ef81b30a76 0x1b5c0a6416f8212) (w 0x20fa0a6c1b30a1e 0xfac1f482e108da 0x4bc095814d0b82 0x152c28f85cf02de)) (q (w 0x6cc0b383df0212 0x12420b3c73501d2 0x14820b7c4c3067e 0xcdc13f41fd85c2) (w 0x130c0b7849109ee 0x11b40a7816703fa 0xfac1f482bb05c2 0x1cd4433814d0b82)))) (q (q (q (w 0x100c09780290256 0x7420a6c3df0212 0x1c7c0ea416f81de 0x134c1c3820d06a2) (w 0x10bc48341fd89a2 0xaee3ec880c84ff 0x16f4092c12507d5 0x16442ca87310b06)) (q (w 0xcfe1ef83350f06 0x11b634c86951221 0xfcc1fa82eb0521 0x104a148c4410d6e) (w 0xbae3c18353122e 0xfaa248c42f1035 0x1002261c1d111b6 0xa6c1ff45118ece))) (q (q (w 0x135a290c3df0a3f 0xdaa112c449044a 0x10dc1f3455b8536 0x21fa2e7c48b04e6) (w 0x6ec0f446b78106 0x24bc1eb46d78116 0x58c0b684748e3f 0x20fe34885688ecf)) (q (w 0x11bc23a814f0f79 0x1b1636287be9087 0x79c0f2802f0129 0xb8421c8704812b) (w 0x7aa170c3eb07d2 0x137a433c23f011e 0xf3243fc4bf075e 0x241a16dc3d105b6)))))) (q (q (q (q (q (w 0x12a445048db8952 0x108421486829223 0x24de2748676925f 0x1df249cc4e90921) (w 0x8dc1d68739019a 0x140c29b81128efb 0x2f401580c48227 0x1e405780730176)) (q (w 0xf4416d82f7059e 0x16cc2b58527079a 0x1394066825d0ae6 0x1df411b83ad0e2a) (w 0x2be25589068057 0x180205ec4210dfd 0x33411b802b10c6 0xf7c22888108057))) (q (q (w 0x149e27b851285ef 0x3c607885030a61 0x4462a485350221 0x1bea298c3b109c9) (w 0xc7423a4535863a 0x111c193847a8efb 0xc4179875690c7 0xf2c00a827b00c2)) (q (w 0xd441a783670d1a 0x17fc365850d0b66 0xe9c19a85f90bf6 0x98c115885e8063) (w 0xa5c15e422b84ba 0x70400442f3861e 0x183a00ec1d7003a 0x3a40e841c18e1a)))) (q (q (q (w 0x73c00980f083af 0x51411340f1839a 0x45c3b841418282 0x89e25581f103ea) (w 0x1d5a386c21711a5 0x12bc484477184e2 0x228625588a090bf 0x23aa469c1090ed1)) (q (w 0x12a4451490989e6 0x21b643684049277 0x147a49ec4270975 0x54c0b3493f891a) (w 0x6cc46981cd0472 0x14e439886990e3a 0x3a429d869107d2 0x1ed41f4416787be))) (q (q (w 0x250613a833e8f6b 0x1e9a4a1c1670255 0xfca3d3c1fb052a 0xda248ac3f5122a) (w 0x3343cf49458116 0x16223cfc3a7011e 0x251e27e838d072a 0xd6a4a4c21704b5)) (q (w 0xdd24a5c39b0682 0x8542a6494d8e6e 0x1a3c344494f841e 0x15ac4a8c6950d5e) (w 0x1afe35f825a92a7 0x250e08480e91285 0x12a3eec29b0fb9 0x2443fb404b8a4e))))) (q (q (q (q (w 0x12c44a645278546 0x1a5439887dc8fef 0x1dbc2e188068fbb 0x1214398851e8b87) (w 0xc741e886c50b56 0x147a4a6c3a708a2 0x24a24aac6890916 0x21ec1314929863a)) (q (w 0x10e421b870490f7 0x167e2cf87be92af 0x17ec24585c70a3d 0xa6c22887bf0b3e) (w 0x256607481cc8b3f 0xd4a4adc8730809 0x1aac201495d84ea 0x3ac13e83ea8807))) (q (q (w 0x257e2d987188d57 0x11d242ec22d10b9 0x13f24b0c2f508ae 0x96a4b1c549020e) (w 0x11642a44965832e 0xb8e171846e92cf 0x14ca4b4c38f07a5 0xbe415e496b827e)) (q (w 0x8b42a542f585ea 0x1fa434e42f9846a 0x10124b7c45112db 0x121420049718202) (w 0x25d622887bf12e7 0x1f72416c82d07a1 0x43c29349778212 0x25400085228a4f)))) (q (q (q (w 0x148e1c385ba8003 0x152a2ddc07f09f9 0x25ee2a2897981ca 0x3124bec0b304b5) (w 0x212c1a7497f8122 0x1144421484b84f6 0x260e11984e09303 0x261610a80ed03a9)) (q (w 0x1c6a486c90d0a91 0x1042405c9751016 0x215c0fa4987823e 0x51a42bc493097a) (w 0x7d4122c241048a 0x262e03d89469313 0x4ca42ac00d10a9 0x184a009c00d0026))) (q (q (w 0x61c2a44845908a 0x38c10a81d4830f 0x8ee260823a931b 0x138c17d84bf059d) (w 0x116427242fb89ca 0x212611c8848931f 0x3a40d980e30a59 0x6440c485489323)) (q (w 0x61e0c781868323 0xd441a982df0501 0x7940ff85e4831f 0x7260e485e483ff) (w 0xa06071821b03a9 0x101216fc08b0a01 0x101608488d309ba 0x137614e80410581))))))) (q (q (q (q (q (q (w 0x1852280c0751315 0x207a422c611108a 0x44097481f8116 0x264e36b80c5002e) (w 0x61a07ec44b01f9 0x13f402581270aa2 0x49e0dc81fe8097 0x11da030c0610125)) (q (w 0x140c4bc4187832e 0x18e054806283ff 0x67a054c6cb0f05 0x90613682670482) (w 0x874409819f0bd5 0x52c12d42418482 0x152a078c1cd01e2 0xdaa2a8c20f042a))) (q (q (w 0x1f4308436b853a 0xdae048836a8bd7 0x16d24bcc7d90a41 0x1e2220dc2950836) (w 0x92c0a3499581ee 0x1fc030424b849a 0x120c0bb875a932f 0x111c193886309a6)) (q (w 0xc9e0ad84d682ef 0x1d5a031c1b700c5 0x6f442f448384fa 0x1c6c0f1897490bf) (w 0x1d6c125872690c7 0x8740cf87d68e4f 0x9dc3b8419f8446 0x1c0c45687268ee3)))) (q (q (q (w 0x179e0de85e71082 0xf7c42547278c1a 0x1e1a3ebc6910d96 0x20e412d441b8836) (w 0x22b622c84709073 0x7524ccc1c70bd5 0x1b1c406499b84ae 0x249c208499d8ab6)) (q (w 0x179c31449278842 0xe9c1d987a30c82 0x1e4423a45e780e2 0xd2416988f48c53) (w 0x206c21083e3094a 0xd2c25e893909d6 0x1c9a1a4c4ab037a 0x243c1b183490f76))) (q (q (w 0x22434685050bfe 0x94c03884ab049e 0xd24029861c8693 0x22434686950b56) (w 0x94c03884ab049e 0x106c1a743498bce 0x16b436086cb0db6 0x1904029839101a6)) (q (w 0xcd41a484ab0f46 0x129403780088693 0x2624127441b87c6 0x21122f3c1bd0e06) (w 0xd261a4807103c2 0xcd40298391110d 0x116422b82e08e4f 0x8ec2728485097e))))) (q (q (q (q (w 0x141434885ff0f76 0xecc311868d0b3a 0x92c30f860d1272 0x1c0c48780890452) (w 0x21163af80e1037a 0x45c08d86f10835 0x3d4422803b03e6 0x6f4487875f03b2)) (q (w 0x6c125441b8956 0x45c3ad401b83de 0x1e6c3e5801b03e6 0xd2c20d8065010e) (w 0x6e25581bd06c6 0xd4a08bc4f10921 0x201425241ef8ee2 0x21c07983e300d6))) (q (q (w 0x1d6c3cd8789132a 0x6c42f88030bce 0x6e25581bd0696 0x12ac043c89f0c29) (w 0x25d200dc01b01e7 0x168428285c90bfe 0x7be36581ee8837 0x1fb4248c7d90fcd)) (q (w 0x10a432285b50c86 0x206c323863f0842 0x190427581170db6 0x6c1a484ab0e4e) (w 0x18fc4bc8352822f 0x10a421886430f0e 0x13b449c881b0bbe 0x18f405e83350c8a)))) (q (q (q (w 0x6e1a4801b022e 0x1b7208bc4210eed 0xbea1a4c783063a 0x31436586911096) (w 0x138c03d85ad090a 0x1fe41d380310d82 0xcd4119872700a6 0x244018c0d30722)) (q (w 0x1a32029c91b0116 0x1fa22dac3a70d4a 0x10941fa45df88a2 0x1e840a344258882) (w 0x5cc3ad81bf0f72 0x12ea09cc1390276 0x102a09dc42f09e2 0x149c06241bf88c2))) (q (q (w 0xfd2278c68b059e 0xd2231ec3f71246 0xd4a1a4c39101a6 0x13a425d44918922) (w 0x178a352c42f0d17 0x1c8c3fa46db8aea 0x344a346dd8fd6 0x1dec160878305ea)) (q (w 0x16fc34a85850b2e 0xfac04580910b72 0xf7c14d88bd0b1a 0x103217ac275066a) (w 0x24a22c2c4e1089e 0x1b363c185bf8d9a 0x19f2378c7491251 0x3dc09c47238f5a)))))) (q (q (q (q (q (w 0x1cc43f386228273 0x9d414d83530b22 0x1b1c2904749866a 0xaf422787848d8f) (w 0x18823c2c29b0a42 0x262a3cdc4eb022e 0x17f43c1836b0a62 0x172c2e486cb0a0a)) (q (w 0x8cc22887e70b8a 0x188c03a829b066a 0x88424c861504fe 0xcd403886dd03b6) (w 0x9fe3cd84eb04ea 0x11ac28185d10879 0xaf4045800f05ba 0xdac2ad85210582))) (q (q (w 0x54434a87310b06 0xd4c2d185910b2a 0xcd417a80e104fe 0x1e6c14d83df04ea) (w 0x10f625388f684ff 0x1d244a680b50de1 0xa6c19a861d0c46 0x9fc352843d0c42)) (q (w 0x187c30b801b0c26 0xfd4010892284ff 0x12640ed852187ee 0x3dc25c8531892a) (w 0x9fe1a5827f0852 0x7b6151810f03d9 0x1d422e8c6bb04fd 0x1d406980310122)))) (q (q (q (w 0xc61d383350722 0x20a203ac0530c3d 0x1bd41c38229018e 0xbbc26a80710382) (w 0x13b425a84930de6 0xe9c03a86150442 0x184c30e84310246 0x1d62e8827f0036)) (q (w 0x12d20e0c2f90af1 0x15e6276870f0926 0x43622a810d0801 0x18741d383910ef1) (w 0x88430a8233019e 0x184c00e8603041a 0x13402786bb01ee 0x9fc21880750272))) (q (q (w 0x1b6c130401b8036 0x6e00d8610803b 0x13617f857d05e5 0xd4a03ac84f069d) (w 0xa7434b41398022 0x17fc359427f86d6 0xd9c2d085050b92 0xbce15083b108b6)) (q (w 0x1c24328813b0cad 0x172449f81e68277 0x156c2d285a10ace 0x99c2258242869f) (w 0x67e06d819f09a6 0x16342ce86cb1209 0xf7c13a83350ab6 0xd4c0e583ea86d7))))) (q (q (q (q (w 0x72e36586910a8e 0x20e222ac0ef0e41 0x26140778135046a 0x17e42cc850f03aa) (w 0x4d61a9869f0ada 0x103a2c6c18b1159 0x7242c845d1889e 0x22da0e4c3530e4a)) (q (w 0x3c234bc3b10542 0x89a078c5750a1e 0x1c7438642278496 0x8cc0f3855f0d67) (w 0x10c433646bb8366 0x1b1c34446dd8842 0x1bc601f80088d8f 0x6c379c07d0e4d))) (q (q (w 0x3c607886008deb 0x17cc15e802905d5 0x12141804029809a 0xc062cf829b0d12) (w 0x206a387c451074e 0x85c46747518852 0x1e1621787848ef3 0x1a1a3cdc4290965)) (q (w 0x249a3d6c42f0842 0x3840e947b9894e 0x1f6635c866a83a7 0x1fa63ec84290975) (w 0x1d5e15182a10ead 0x1c6a3f5c07d0035 0xa542e847c18f82 0x9d419a87788ba3)))) (q (q (q (w 0x1d8c2f947798366 0x14b400782c08ec7 0x85410785670b06 0xd4c46785990b2a) (w 0x167a007c1b30e42 0x3c3b883af097e 0xbcc1a780910116 0x8cc19a829b08a2)) (q (w 0x152c07682e0869f 0x17242a284c1021a 0xe3c1c486910a8e 0x1f4c34b859d0b42) (w 0x6cc1d383350d1a 0x13c2170c45107be 0x14342e3816f097e 0x17ec28787d70a8e))) (q (q (w 0xcd438d86010bf2 0x22c1ef81b3074e 0xc8423a42e185c2 0x63c00b835289e3) (w 0x5e38e86cb03a2 0x168c13d827d0ead 0x63e1ef833512ae 0x1152241c27b0905)) (q (w 0x163c346445584fa 0x12240e481348a5b 0x4d60db8483091a 0xb3c2a484370b19) (w 0x143c0b780c509fa 0x233c2cc8215041e 0x1acc2ec848306a6 0xa8c3d241c9826a))))))))) (q (q (q (q (q (q (q (q (w 0x8cc17042a3821e 0x83407886e285c3 0x6cc44d8701097a 0x13ac30e40f18466) (w 0x163606a87808907 0x16322c7c29d0579 0xc86190819b0c52 0x13b430a86f50905)) (q (w 0x1a5e352866e8907 0x1bd632a87a30cfd 0x1bd2180c4510601 0x206c32a4701822e) (w 0x163c17547218f5a 0x16742d086cb0b06 0x122175c275066a 0xb3c16082bd0632))) (q (q (w 0x13dc062857f0a26 0x1dc400784550d66 0x22c1b2800f8366 0xec41d786bb0122) (w 0x1fac00d8123066a 0xc663d684ba8583 0x151c27383fd0ee5 0x141425f85670bfe)) (q (w 0x1dec00785a50b3a 0x22c18c829b05e6 0x1a5c160852d0122 0x1ae409d81b30466) (w 0x120c00d8123066a 0x3e00d86f30fd6 0x124218cc6b90cd9 0x184c3a8861f04ea)))) (q (q (q (w 0x120c19a87010536 0x7021b2c00f0fd6 0xe2411385450292 0x24a4044862b071e) (w 0xbac2d6868d0752 0xd4c02685910d96 0x19543a8868304ea 0x1fac241801b022e)) (q (w 0xd94387831d074e 0x1b22026c335001e 0x13424181c18e12 0x1de449784ba809b) (w 0x120c19a82c10602 0x134007801b0fd6 0x22c0e487e8844f 0xec41d786bb0122))) (q (q (w 0x3c3f58483066a 0xb06113804d0036 0xd9636e87770631 0xd9438d86b30bf1) (w 0x6cc00784830582 0x89c02682330036 0x1b2c3488074801f 0x156c1b5859d097a)) (q (w 0x1361ef8275066a 0x1a440e584bd00e9 0x11ac12440758d96 0x1d42bf85c50f2a) (w 0x72e13a83df0b46 0x15fc2e284350f09 0x11bc3c883d0844f 0x194421484f48493))))) (q (q (q (q (w 0x19f2160c6530c92 0xb021b2c79b07b2 0x1f40e583650956 0x1c0414d813b066a) (w 0x9d403a413b8382 0x31c3d9407587be 0x198c3908241063a 0x4ec08b892b0caa)) (q (w 0x120c0e0801b0906 0x1a9438786228277 0x120c08b83350c42 0x109410681d28383) (w 0x74e24a84930ff6 0x1abc0e988630c45 0x16642c8850f0e62 0x17ac1c887750fa6))) (q (q (w 0xe9c0d981c7066a 0x12040bf881283a7 0x31c186826d04d6 0x9060d788890796) (w 0x904311810d031d 0x17942d684bf0982 0x1b2c150808b0e62 0x1dd427f87d30b22)) (q (w 0x120c19a85eb0722 0xe9c00d81b3038e 0x12d40e987d907be 0xc6430a86170862) (w 0x120c08b801b0382 0x1ae430b418f8276 0x1d2411385a28383 0xcd41ef827500ea)))) (q (q (q (w 0xe3403181ee83a7 0x7b417985a50b3a 0x23c11f86b10d7a 0x1e6c249819f0c1a) (w 0xcd42f581d30c3e 0x188414d801b038e 0x185430e8483022e 0x120c09d818f0382)) (q (w 0x18e435840a8037 0x9f409dc7310299 0x59c0e884c30aa6 0x63e0d980e907be) (w 0x1b3a0cfc0e71321 0x24415141c1831e 0x183c03e81c083a7 0xd9a0e0c01b0976))) (q (q (w 0x1a6434a8731080a 0xe1c47084d483df 0x89e0e78351041a 0x89a0acc17502b1) (w 0x7bc2a9859100fa 0xcd40e0829b0c1e 0x1b620e0c1b30036 0x1882113c0e904ea)) (q (w 0x1882120c4b7094e 0x902151c61711c6 0x107c25941c18382 0x12c2cb81388483) (w 0x744095812f0ab2 0x14ec4698239033e 0x4240d980170abe 0xc2c061404b831e)))))) (q (q (q (q (q (w 0x1f22061c4650612 0x5ec0bf81810182 0x70430a40c188ce 0x60648e86128273) (w 0x63e19a85bf06a1 0x70620e84230d05 0x1922160c1390301 0x4e609c82c10e12)) (q (w 0x17042dc85430275 0x6cc1ef80e907d2 0xb06023878c8277 0x1d5a093c699024d) (w 0xfc42f7430990fe 0x1844185c221113e 0x6e09c801b0633 0x49209cc3350d99))) (q (q (w 0x168434885830b92 0x1e1c1e183df0b3a 0xcd431686410c86 0xcfa092c29b0572) (w 0xcfe15c86430f0e 0x30200dc01b0c29 0x13b430a40c18186 0x7da00dc01b06cb)) (q (w 0x1234392436b80ca 0x3a413a8227071b 0x9ac10e81a0844f 0xff612380d70bd2) (w 0x10160ea872f0ad1 0x18fa212c4270965 0x11563208647103a 0x1dfa232c07d044d)))) (q (q (q (w 0xfda241c091020e 0xfda07ec3f301fa 0xb7a144c28901f6 0xd4400b81cf0162) (w 0x1b2c0d9833500fa 0x1724355814c8163 0x157c2b186910a7e 0xb7e0d980e907be)) (q (w 0x25d2248c60112e9 0x1b5a273c7310d5e 0x73c02585530d32 0xcd408481b303a6) (w 0xd4441385688097 0x13d638e86cb0d22 0x51a27fc8710355 0x126c263840b08c2))) (q (q (w 0x143c49844498892 0xe1c289c3510b32 0x151e27487f08a5b 0x11f22b4c6f30035) (w 0x1e8c334417382e6 0x160e057842d0ad2 0xb7e11982df11a5 0x2ba2c7c6130c42)) (q (w 0x14c00d45a3885a 0x18fc32185a30c76 0x16f4463445588aa 0x7540fe8557086a) (w 0x5ec0b941fd81d2 0x5ee2c7801a82e7 0x157c2b2871d0161 0x6cc11981d311a6))))) (q (q (q (q (w 0x160c0bd86830ca6 0x2c62a3801b066a 0x1bb412e86e50e71 0x2c422a417b8466) (w 0x56c1fa40b188d2 0x124c24a87fb122a 0x12cc21184e90882 0x2c427484558846)) (q (w 0x18cc2b4862c8163 0x2c60588631103a 0x12340db81b50805 0x15a409286448807) (w 0x13a4058881b083a 0xa6c2854125878e 0x190c029863a8b07 0x14e00d81250ad2))) (q (q (w 0x13741b383b3132d 0x13403a857f0b3a 0x2bc20e86f50536 0x13a419a822704ea) (w 0x1e8c33e404d83c2 0xcd4232404d809a 0x154c38640758162 0x704057c29b03de)) (q (w 0x49600d81b3066a 0x4943bb80af0d05 0x13403a86530366 0x13a4058801b066a) (w 0x1e8c320404d80a6 0x13dc41d83e680eb 0x24404583950d22 0x3ac406899d0b8a)))) (q (q (q (w 0xbd41ef810901ca 0x18ec3f88645067e 0x134321878700ea 0xae4234833500a6) (w 0x13a422a84e90162 0x238c335404d8c1e 0x1d6384865680a7 0x18e24d84bd00c5)) (q (w 0x1d2057c5d908e1 0x144a03ac68705be 0x238c33440b1866a 0x6c07480b10722) (w 0x1c24328405380a6 0x2c41c8867f05be 0x19f2058c01b01d2 0x6c02980b10de6))) (q (q (w 0x1d400d405380fa 0x13d421a80ae80eb 0xc243f340af89ae 0x237c39886af036e) (w 0x7f40ea84bd0aa6 0x9f413d80af041a 0xcd41ef84510e4a 0x2be00d819701d2)) (q (w 0xf5c1ed83290d4d 0x33c31286050e3e 0x1ca429680c70192 0x19bc33580e9042e) (w 0x144a058c4a70482 0xcb430540e581d2 0x1ca406380cf07b6 0xe1c057866d042e))))))) (q (q (q (q (q (q (w 0x6c19a807501ca 0x12c3d1865280eb 0x2c403a8683042e 0x14c00d804d066a) (w 0x14e3f288c68097 0x18ba025c07d0095 0x238c31b870905c2 0x18e400d86350c62)) (q (w 0xc8c1de83d480eb 0x1a6440f81c8815f 0x237c1798553097e 0x6cc11981d30e1a) (w 0xf7c10b87a30c5e 0x1d431988e30c6e 0x18e4318801b066a 0x134025807d0c6a))) (q (q (w 0x1d62b4861c8097 0x1da2025c04b09d6 0x8bc08187990aba 0x33e37986328163) (w 0x113c22888b10c41 0x134424d891481cb 0x6de2ee8186824b 0x24400b856d1291)) (q (w 0x6cc11986bb0116 0x65c3d1864b002f 0xcd449e866f0cd2 0x12c2b483e50036) (w 0x24f431841c1809a 0x1c6a0e0c04b0382 0x7020e4c8d30ac2 0x30445841c180fa)))) (q (q (q (w 0x17e41e484f88183 0x114438d86fb0dd2 0xb743de41d3832e 0x7f647c847103df) (w 0x1942120c90b0cd1 0x18cc0cb8241002e 0x6c19a85690d02 0x98200bc4eb07ca)) (q (w 0x15ac094805500b2 0x158c34c853f02e2 0x146422c81030ee6 0x65c28184fd0aa2) (w 0x1f400b40558466 0x5e026804b0382 0x43435581ff0255 0x141c1b4404b8a4e))) (q (q (w 0x5e00b861080b3 0xa2086c7270035 0x1b2c18e833504ea 0xa62d785810b5a) (w 0x100a094c2e90b4d 0x17244c6870d04ee 0x16742d0850f0d3e 0x1c32095c2170b4a)) (q (w 0x143c398851f091a 0x5c635685990b22 0x1c12094c12909a1 0x70628782ff131a) (w 0x143c2ee898d03f9 0x7f60cb85990b2a 0x6cc11986bf0e19 0x85c0cb87a30ca6))))) (q (q (q (q (w 0xc9c3d041ff8d0a 0x22cc0ff42418896 0x1d419a801b044e 0x1cc44b881fa84ef) (w 0x11c40a385d70406 0x135448c84350896 0x56c1fc420389a2 0x131c0a3844b09ae)) (q (w 0x1bf20adc2030936 0x10d40fd84710202 0x93426a84d7093e 0x9bc044815b0282) (w 0x184c1a9855b0956 0x18341a781fd0256 0xecc1d883af070e 0xa6c228830102e2))) (q (q (w 0x94c31181970c42 0x7fc19a82270036 0xcd4113807504ee 0xbfc3d740758036) (w 0x1d2095c2970622 0x5bc024407580fa 0x166428b81350a1e 0x1634209868d004a)) (q (w 0x4ac175876306a6 0xe9c19a82750052 0x960c78389063a 0x18cc01288b30c69) (w 0x1de431a40258c72 0x943d188b30c5e 0x18ba012c01b00ea 0x72c319834f0f46)))) (q (q (q (w 0x9431b829b0e1e 0x6c03a8639066a 0x1043c6402580fa 0x6c37986808053) (w 0x70203ac02509d6 0x178c2eb822d046a 0x187c072877d0df6 0xe241d3831d032e)) (q (w 0x89c00d818f071e 0x4d6275861d066a 0xc4417f84570fc5 0x1d403e81348283) (w 0x62c2a84075804a 0x13ac03a80ce826b 0xea2012c01b004a 0x17ca03ac7130da6))) (q (q (w 0x3400980cf8a82 0x5c01286108027 0x1afc0ea4025809a 0x8cc35f81ce809b) (w 0x12a41ec415b8366 0x63e257886082e3 0x7b20e0c41d0891 0x108c14841cb8122)) (q (w 0x7f624f885683db 0x11320a6c0e90299 0xa4c26a815f0dde 0xbb425d83ef06b6) (w 0xe6c268849706b2 0x7fe27584b70926 0x241a101c4eb11c5 0x12540f64227885a)))))) (q (q (q (q (q (w 0x1b5c02541ed913a 0x1a5439881270b7a 0x16442ca85670a86 0xf7c08483350b32) (w 0xcd415d895c8097 0x4341ec861c824f 0x1c9c33f410d8956 0xedc1cb83d4849b)) (q (w 0x150c4c981a684ef 0x176c1a883530ace 0xbcc0e5804b0b9a 0x65c0d4845105ee) (w 0x187c311810907be 0x6c11983350c42 0xcd41d381d28097 0x1804246878a834f))) (q (q (w 0x74e228871b1022 0x1f8447e893d0095 0x1872025c10d0c26 0x13ac3108623034e) (w 0x8cc3f088fd0096 0x185c086801b0c26 0xcd4391404b8c1e 0x4360868612834f)) (q (w 0x18742c187f10c41 0xa6c09381a684f7 0x7b42a3824d0212 0x69e15c801b0696) (w 0x1d8c20980450189 0x39430f82750272 0x504048808b0df6 0xe9c2da831d032e)))) (q (q (q (w 0x8cc19a861d0c46 0xe9c46685348273 0x11c40f78474849b 0x2dc1ab85950bba) (w 0x2de12d82610432 0x2de05b88790ad9 0x6c08681a70271 0x22c3b880b68273)) (q (w 0x22542288251075e 0x49a05bc1090396 0x151c310861f0212 0xae41a581ed021a) (w 0x129c21984ba824f 0x4e427582b907b2 0x13ac45941a7824e 0x4e60d3813903df))) (q (q (w 0x18840cb8141016d 0x4e411983350c46 0x43409381a707ca 0x12e025860f0036) (w 0x12c007c00f0035 0x2de27584ba8097 0x436398853f0299 0x2bc23184cf08f5)) (q (w 0x2be195827705ae 0x3a429d85f50a71 0x22448d861c824f 0x4e603884ab0bce) (w 0xae400b801b0096 0x6c018861e802f 0x39406986e88063 0x8cc1d38623032e))))) (q (q (q (q (w 0x184c47e80310c26 0x5c30e801b0c1e 0x4e400d40178096 0x4e6274827a8063) (w 0x65c12683490c3d 0x8cc31081390c46 0x185c30786130b06 0x1874018801b066a)) (q (w 0x5e0258017004a 0x982018c10903a5 0x4243ea413992fa 0x33c09941a78536) (w 0x184c3d18016819f 0x936020827e83a7 0x4e428080a90ad9 0x9d40cb824d0256))) (q (q (w 0xcd43e2861f0c46 0x238c30b801b0466 0x1ed2054c60f09d6 0x77426980e1086a) (w 0x1d6a095c4990926 0x180c0ca812b015e 0x9dc16b805d01b2 0x12cc24981770656)) (q (w 0x219a02ec4eb085a 0x1661d9808f00b2 0x65c0d4888f0271 0x164306805d0c46) (w 0xbcc28089410c2e 0x18841ef81090396 0x8cc30780a90c3e 0x12c038833503a6)))) (q (q (q (w 0x96012801b002e 0x185a02cc7a30c25 0x188202ec4eb127a 0x15ac39881ef034e) (w 0x7b431181970272 0x183c119805d0572 0x5c025834b00b2 0xf9a00bc0250036)) (q (w 0x17742b1401b92ae 0x12e4b9869c804b 0x1392007c00f002d 0x128422781fb0452) (w 0xa540448411081e 0x1a5435783c306d2 0x51a00bc3a7095e 0x135202ec75b1056))) (q (q (w 0x22446540a98936 0x1c743488404815f 0x17e4031412b81d2 0x20fa0bbc12b09aa) (w 0x1c744cd41958e3a 0x69e099853b024e 0x4520e5c4eb0965 0x11ac37c4027804e)) (q (w 0x654357873d03a2 0x14ec29c85430e3a 0x9c09941d381d2 0x4fc29981d30f32) (w 0x83c10a873f046a 0x74e0cb80e90e52 0x7be09f8533004d 0xfec1d380d303a5)))))))) (q (q (q (q (q (q (q (w 0x74e1d381d2849b 0x12bc12681cb0c39 0x11644868798849b 0x85412b8535024e) (w 0x25aa128c197041e 0x1e640c380270872 0x8b411a853f0bba 0x9440ea804d0aae)) (q (w 0xc740cb80e90082 0x65c07483a7034e 0x7ba013c3fb03a6 0x136107821502d2) (w 0x5a60cb872904c2 0xb9416b84c50b4d 0x5a406383db0e3e 0x15b429d87990266))) (q (q (w 0x1874275839b0256 0x93420f8617004e 0x188c30c80e9032e 0xfec308860f0c3e) (w 0x9e3098547001e 0x574265801f050d 0xe0c25983f301fa 0xe7c16b40fd850a)) (q (w 0x1c620b4c39902bb 0x11d42f085b301a6 0x22c40cb831d089e 0x185c2a3861d0c46) (w 0x129c20b80fd0396 0x9c1f0860f0c32 0x13b43bb4027801e 0x69e31483d081fb)))) (q (q (q (w 0x1aa4269808903f9 0x7540e88435041a 0x143c0ca86950d5e 0xf442db85ad0b56) (w 0x344301419581d2 0x14da065c0cb07fa 0xbf408a80570a36 0xb04096802d02d6)) (q (w 0x180c3aa819900b6 0x188c18e860d07fa 0x652016c6130196 0x105c30f83a70196) (w 0x12d4311861d063a 0x13b42a381ff0546 0x183c30986190c2a 0x3c1fd84a70c22))) (q (q (w 0x7c1b04027804e 0x97409a826080af 0x564136405b85f2 0x244c09b412d84ce) (w 0x4de18b846e826b 0xbe208bc4ed022d 0x1a6c3d341598326 0x137c114844f081e)) (q (w 0xe9c00b84870d1e 0x5e3578695095e 0x5ae10882190a95 0x56612e815904c5) (w 0x21fc1678437026d 0x84c10d854a826f 0xcec2e78588832b 0xe9c17f83690baa))))) (q (q (q (q (w 0x4f42a841d38d2a 0x184a02dc05b02b2 0x98a013c027017a 0x2f610a81d50296) (w 0x4f610a819302b5 0x3c0a5c1ff0c31 0x5bc28483c282b3 0x5b42078113052a)) (q (w 0x1dcc40f80910202 0x8cc0d983fb1196 0x1c74477416d889e 0x22c430f816d0abe) (w 0x6cc34784e5089e 0x10840918233074e 0x31c061846683ab 0x2a413081c10816))) (q (q (w 0x5840b184d509ae 0x5bc0e78113041a 0x38409a40a987f6 0xc1c01b81d101e2) (w 0xf8445887c90f72 0x7841b180a90c3e 0x48c47183a7094e 0x207c28785750842)) (q (w 0x6cc118860d0466 0x40446580910112 0x75430085670ee6 0x17fc2d985230c2a) (w 0xde30a83a703aa 0x11434c881f00a9 0x1e640998553020e 0x49c07481d702b6)))) (q (q (q (w 0x65c30f80750282 0x12d43118417063a 0x185c01b860f0a8e 0xe9c25381b311c6) (w 0x8cc30881590c3a 0x140a01bc0270c2a 0x5bc2c380910116 0x157c2b2871d0a0a)) (q (w 0x4f42a5861f02da 0x1394260845901ca 0xe9c0d986e30d1e 0x15621081230466) (w 0x154300850f11dd 0x188c30a861d0366 0x255c0db855680ab 0x153430f871703ae))) (q (q (w 0x11640728457027a 0x1b8c38a84e50982 0x187a054c2330366 0x75c06380890182) (w 0x159c28782611196 0x183405486010aea 0x15430781970f3e 0x8cc01b84e90c46)) (q (w 0x6cc0f083630c2a 0x56430e83a70c22 0x31417d4037804e 0x1a54139827906ce) (w 0x74430f85530986 0x120c227819f1162 0x139440f84850982 0xe9c0d984e30d1e)))))) (q (q (q (q (q (w 0x75c459861e80ab 0x122c13c84c28153 0x1a541d3836903a6 0x3062ab85bd0aa6) (w 0x1eac0c8804509f9 0x24404581e30ede 0x155c29f81b30182 0x102a045c0e90472)) (q (w 0x10d423083e907ba 0x13b40bb84d11026 0x1202060c41d01d2 0xc3422f86030362) (w 0xf341e582d701a2 0x3041c38399073e 0x22c311841d00c6 0x155c2de88e30c2e))) (q (q (w 0x183c05485590b66 0x6cc1d384ed022e 0x210a031c00f0c32 0xc7417f892905c6) (w 0x151c227862310fe 0x238c30b861f1162 0x16cc2ab85dd0aa6 0x45c30780a90ab2)) (q (w 0x56430e803709da 0x22e01386110366 0x22c34c806300a9 0x18740d980a90aa6) (w 0x9c08b860f02b2 0x13b447186170c22 0x9040924055806e 0x24a42378387086a)))) (q (q (q (w 0x151c2278623063a 0x187c1f084171162 0x143c2ee85b303ae 0x15430085fd0bfe) (w 0x13b430788e30c2e 0x18440d98037022e 0x9e01381590c3a 0x124c24d84bd0b09)) (q (w 0x15614582d6806f 0x14ba00bc11b002d 0x16a2031c0e901c6 0x22e2a384eb1166) (w 0x259a031c1b300c5 0xc5c23b84750876 0x1752054c5890322 0x1512060c4fd011a))) (q (q (w 0xb6c1e888250626 0x251202dc0d300b6 0x16ac02d40c3867a 0x5c30a805b8ad6) (w 0x18741d38421022e 0x5e00786190116 0x1041b6802f0261 0x5400940e1853a)) (q (w 0x34c46c873c8027 0x3840308741042e 0x1d41d386950d5e 0x16c0cb8013063a) (w 0x452009c623074e 0x69c3b7853308b2 0x304046819109f6 0x8ec03c807303a6))))) (q (q (q (q (w 0x1a543578581005a 0x3a42a1851d0d22 0x16dc2d685ab0b5e 0x32c20b83d10c3e) (w 0x4c30a84ed096a 0x129c1fd80170c1e 0x187418e82b9074e 0x1c400786190116)) (q (w 0x9c30881e10c46 0x4042e883c28027 0x1abc3a3868f09ca 0x8cc1d386990d2a) (w 0x45c30a801580b6 0x22c30e83a70842 0x188c038800f0c32 0x2a200bc6130366))) (q (q (w 0x39443f84e50472 0x17744ac802d8c3e 0x24a42db85b10a1e 0x6cc1d380b3016a) (w 0x256422c819480b7 0x143c2ee802d026e 0x16c1e885b70b62 0xe9c062850309fa)) (q (w 0xb603c81b3063a 0xb4048810708d9 0x1a5435782ff0186 0x22c30e8623074e) (w 0xb600780710c32 0x16ac49480b507a1 0xe9c00b860f005a 0x1864045861d063a)))) (q (q (q (w 0x184c3118071001e 0x4e30880270026 0x5200bc41f0dfd 0x185400b86130366) (w 0x185c20f88e309da 0xe9c30886230026 0x3c30c808b0c3a 0x1da2009c02700e2)) (q (w 0x4a00ac23d0206 0xe4c38240138a8e 0xc740cb86e0802f 0xb60208502804f) (w 0x140a02dc0911069 0x1860ca807300f2 0xd6203ac6bf12b1 0x532045c3990686))) (q (q (w 0x14fc2e481d700f2 0x6cc2af85630e3a 0x143c42a81d6811b 0x4ec46385c10a86) (w 0x24608481b301d2 0x1a544ac848f0785 0x2a62e085b90a1e 0x7d408080890b35)) (q (w 0x10b425940b383e6 0x67402184fc816b 0x540a782390a92 0x1da409786d700b6) (w 0x59c4a1808d0122 0x10e07481b30212 0x187c02185470c41 0x10e307825308d2))))))) (q (q (q (q (q (q (w 0x115402188a10c25 0x30618586148087 0xfaa062c1091019 0x2032071c0eb04f2) (w 0x1a54398836d0f62 0x19404240e58536 0x131440a808a81e3 0x176112805c820f)) (q (w 0x44e0e380130c41 0x8aa00cc4470031 0xe4c1e9411582d6 0x6141304117862a) (w 0x45608a822f0237 0x4ac268807106bd 0x46e11a811a824b 0xc02093c1a5028d))) (q (q (w 0x139a095c59f090e 0x35c13541318212 0x11413c85f281af 0x30e061897e826b) (w 0x4de10c818d04c5 0x187a09dc45110fd 0x183c3098621018a 0x121c344413d8c2e)) (q (w 0x1abc34a87bb0766 0x53e19e8092829b 0x19920a2c14500b9 0xe9c33186590256) (w 0x566274865f09da 0x1a241b6884d029d 0x16742e285f90f76 0xa6c2688125097a)))) (q (q (q (w 0x2134022814e824b 0x954099868906da 0x1a54398814d12a2 0x17042dc80a90a86) (w 0x2a61d3829b01d2 0x169422d883d11b1 0x1b041e186c70716 0x34c1d3812b0536)) (q (w 0x21ec19d883c829b 0x536069814d05e2 0xe9c09580430c45 0x185c310861d0c2a) (w 0x4aa021c61102b2 0x160c310412b874e 0x10c30b861d0c1e 0xb5c10b814c829f))) (q (q (w 0x4941c38399073e 0x38c21a826f04e6 0xe9c05488c707d6 0x11a430f83df01d2) (w 0x188a054c60f0c42 0x2a431080e38256 0x10e0a780430c3a 0x10c054c4e901c5)) (q (w 0x184430b861d0c42 0xd4028404383fe 0x5d406f87cb00be 0x180c125880302fa) (w 0xc3418f822500ba 0x16ac1e683d1070e 0x6f425580b301ca 0x34c1d3850b0c26))))) (q (q (q (q (w 0x304185861d0c3e 0x10c14d83630c1e 0x34c4af85ca80a3 0x187430a813d063a) (w 0x10c40d830b0c46 0x1872021c0510866 0x185c31080430152 0xe2c1bf404383fe)) (q (w 0x13644ab833d0156 0x38409a818709fa 0x16042ee854904c2 0x86410885750d2a) (w 0x16ac2d785b108b2 0xf440d380270b6e 0x5041d3831d01a6 0x1fc40214027832e))) (q (q (w 0x9c30f405189d2 0x9e30786170c46 0x1dbc15e84150ef9 0xc7429d857f0bb2) (w 0x2a62bb86de80bf 0x9c30e40ab842e 0x1461b2802780a2 0x14401380c10025)) (q (w 0x1c92009c1ff0086 0x3a413a84c3091e 0x10e1a08370804f 0x1fdc11483a109c9) (w 0x1d2c1a8405183e2 0x3862ee88428183 0xf3a015c2170055 0x40c4b140e38e2e)))) (q (q (q (w 0x1b410280ac81cb 0x2fe26a806d817e 0xcc2081c2890011 0x49616982d50a9e) (w 0x49419588bf0251 0xd0c09ac397098a 0x11e446d861a827b 0x134416982d50662)) (q (w 0x11ca0a0c4c5072e 0x8cc130814d8db6 0x19e432784510336 0x12ac32e867b0c12) (w 0xcac09484250952 0x134421a830d11c6 0x50626283970282 0x97a092c1250c31))) (q (q (w 0x8cc0cd8451029a 0x196c30386750cee 0x125c25581350c9a 0x238c1958129084a) (w 0x10d40a0800f024a 0x131426a84d1041a 0x36c1ea830d018e 0x36e1cb83d701b2)) (q (w 0x186a092c0fb0011 0x1c15b4135801e 0x81403680ad06e6 0x2fc481406d89aa) (w 0x131416a806d095a 0x1cec06d839707ae 0x2b6007861b00db 0x2b4195893d0251)))))) (q (q (q (q (q (w 0x2b61cb83d5098a 0x17b41c2820500cd 0x19e1cb84c50686 0x14342ff868f06dd) (w 0xa6c05d85290a56 0x29c11f83b3011e 0x129c1c2864d0cea 0x199c1ec84970956)) (q (w 0x135403386270ce2 0xf5c06384c500da 0x19e05680db072e 0x2b4196813d0c31) (w 0xed41cb83d500ce 0x1b6153837080cf 0x3c053c1710c35 0x4d40a540ad8296))) (q (q (w 0x1b61dc806c8177 0x10fa05fc07d1191 0x29206dc54d0ba6 0x122c4ae40a580ca) (w 0x21cc062413d804e 0xa6415e40c591a6 0x1dc03f80008283 0x1dc2dd40018366)) (q (w 0x3460688898829b 0xf2a00ec01d0ef9 0x1144442414f9106 0xffa0adc19702b3) (w 0x155a0b0c4011122 0x4360d98553021a 0xdc20b1c23f0391 0x1724248416b8952)))) (q (q (q (w 0x17c20b6c5630ace 0x4243d4416f853e 0x15e011805682eb 0x240a0bbc44307e5) (w 0x65c00e4185877e 0x8c00f835c803b 0xabc3e7401f8682 0x4243994023895a)) (q (w 0x4320c3c3df0ed6 0x6cc4ac818704f2 0x2ae13780aa830f 0x7ea0c8c8c10e69) (w 0xffc08082950e5a 0x20cc0c841958802 0x1cd42e685670212 0xc611980308323))) (q (q (w 0x21204cc0991115 0x171c28840038006 0x6e4072419f8ace 0x18040cf85fa81cb) (w 0x13cc3f8419f89c2 0x6de25588208363 0x68e0d1881309fd 0x1a41ba83810949)) (q (w 0x12a4021406980ca 0x1cc4357896c8087 0x13bc0d141b988a2 0xa1443e82c68347) (w 0x1a844c141c191e2 0x74e16883c4839f 0x7561d5830f0795 0x23520f0c23f11f5))))) (q (q (q (q (w 0x26c0fb41e38566 0x220f7c4b1038a 0x7ce47388dd00ca 0xa0fec1d30525) (w 0x7cc3884003800e 0x1dd2102c34106b6 0x16dc287807d0e96 0x2162109c5ad0d96)) (q (w 0xdcc251829512e2 0x261a115c0a106ea 0x1e22117c4af055a 0xf8407c83f502be) (w 0xf8407c863d0832 0x1f7c0bf81fa8463 0x21020bfc4af023a 0x1bc40442018402))) (q (q (w 0x2022037c06b0402 0x81c105884100ca 0xf84257806f094a 0x2041184065837a) (w 0x3e41fa815f03ba 0x6f41f0811d028e 0xdaa002c065000a 0x1be2578005037a)) (q (w 0x3e41fa815f03b9 0x57c400814682bf 0x194002840d00de 0x160de83e1095e) (w 0x3ec14485210ffd 0x1484117800880cb 0x3e40af83f70042 0x1be00281bd07c2)))) (q (q (w 0x12bc08f803f0b15 0x1400481bd07c2 0xfe0de83e100ca 0xd0c02a817705ad) (w 0xf40fd820b094a 0x51c0de8409056a 0xfc1f0818f088a 0x22032c45f095e)) (q (w 0x214436840f9851e 0x194208811f01f2 0x12bc01f800507c2 0x2407d80f880cb) (w 0xf84206811f01f3 0x57e257803f000a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6287759928510736227634059071889414),(1,12080816263),(2,8560329707621518319763),(7,712789),(9,1026937826451980375),(10,1396146124611772457),(11,29319882625419318772744236),(12,596758735465003722046308491406),(13,7220817623877866079342034374049838),(14,279807697917532493240246542368),(15,118211795525765),(17,1040455223410835663),(18,3023159),(19,30528992889953937791459348),(20,99136086609449551411879943),(21,53330676457503),(22,14942191485018731257860),(24,4169428083101386858537),(27,14094443003379419758654),(28,255044968012293734397047472136),(29,104465887043719),(31,8560329707623464493237),(33,122060220833990),(37,115465624150921100168511526),(38,252559415383350816358554460169),(40,14094280846850437333102),(41,34156213174254881670037540),(42,1031444175731146949),(43,120960574595205),(44,1843254),(45,11437373169107428777991),(46,1153054010523426990),(47,4638889877529462299552326303376174970816561193),(48,274748717414916102),(49,51509349549918677013035279974718914564),(50,4888652519945051948795211122401461),(51,140752589643991),(52,74357276821027540949966995),(54,9076811512392852299977),(55,70126220964851421128597677),(58,250083535267882063511752671273),(67,2015296),(69,14698586308),(70,11474338740137988890665),(72,3984960646211910934569),(73,1992383480595044417540),(74,767606847874518221259964399634),(76,1040453574142976132),(82,963857191810539654),(83,1843286),(84,250084442072927238925756735520),(85,59543323151086492242485280),(86,225),(87,1396198901975277621),(88,34155880939180379420876841),(89,4989943235028163120981304092057673),(90,140753999110345),(91,1900769),(93,1843414),(94,96725429056282854917668884),(95,1387155418501275701),(96,102770058275970783923052564),(97,123625283051928447866822660),(98,255046176679795871702692831273),(101,1153027619760644129),(103,279803768023152502811975254024),(104,1585320401457192977),(107,9445602264932790034577),(109,4021840609816753848364),(112,1052283189605711452600672043084),(113,1010265461698397453190494371872),(114,16624611785777595736539140),(120,98966181159044),(121,1499200),(124,70126147164364877029589126),(126,15571148993),(129,70126147164358279959822470),(131,9445782430361314877653),(134,93393320049403090404974596),(136,17531416839961858464342022),(137,6845816885),(138,14906410399175895490592),(139,1585320400316342304),(141,1441187618040913952),(146,1031423831544316038),(147,1085469776657350801),(148,9445858997602831007953),(149,508963389251969097),(150,1153042463839453344),(152,15237519568273140015145),(154,1753173),(155,1441187617906696224),(156,1441187619047604245),(157,1720437186975457367),(158,102762421292392473237463060),(159,216057927548972),(160,12101528027100852330564),(161,1026924081684324520),(162,1153054010523476149),(165,1843284),(166,1787975784867209222),(167,29319919527918515213860884),(170,140749636509869),(171,13134536697925339783204),(172,4169428084750654242847),(173,4169428084750654185503),(174,121510666346702),(175,8781695141208258961589),(176,886463599641378489965073776712),(177,34155954856761063452778527),(179,10957829906074121445417),(180,14832804046),(181,122060220809414),(182,1400681613432176678),(183,255041340828965986292243947524),(184,1843415),(185,9445818463007429484711),(186,11437445226701668032534),(189,3468280652822214918176),(191,70126220964835477874401430),(192,1581110),(194,1108005919286091926),(195,255046176163273525740431646761),(200,4058747622507218919465),(202,7261711769593399810143896663285858),(204,131951059410985),(206,33852284393686771224117264),(207,4501501006573151379494),(208,106115355779217),(209,132506520658097),(211,34156213124710336557350944),(212,13208377720165559099433),(213,132504104681649),(216,16175128769),(219,968380035039117471),(220,1860048775423770686),(223,1085495069049110703),(224,70126147128337181670244553),(228,34155954856764911877791785),(229,16510681313),(231,115463853249954483406299158),(233,123160269267102),(234,1585320401323024457),(235,11363649242107862130708),(240,33249039131134951086620703),(241,1040449725516660871),(246,132506520813768),(247,118209782268051),(248,104465886920854),(249,999917329071644804),(252,968378385771700374),(254,68917036863791566125514884),(255,1843413),(257,15503990985),(258,122060556394709),(260,15385071001765033975876),(265,1589824000480477237),(274,1153054010523426989),(275,16510755017),(277,7261711771709942363216525818445927),(279,8560329705973458854023),(289,106115691282591),(290,106115691372716),(292,34156213174251582665654304),(293,105015642783903),(295,9076662876011016405140),(300,279805582186631672750512930848),(320,1387137825308483604),(321,117112082899145),(344,999917328669073543),(351,99135643833552435346456584),(353,1855527031841275912),(357,1044945627757215825),(359,224306412503116),(375,9445845486803948634293),(379,4169428086951623770150),(380,222105711403052),(381,15054263590886797008958),(386,1108003719927685270),(396,140750441742388),(400,4169459609949992132625),(420,34155881083312062117519425),(429,120960574963845),(434,2105408),(441,122060220711062),(444,968391031363379333),(446,3320765255824324354092),(454,30528513261094473547677716),(481,1540284404713799750),(504,140752857825461),(515,70428452356703584127434902),(517,130857454854370),(519,1071984270166769830),(525,1544796801508032550),(542,1892521),(553,13208377720165357969481),(609,30528992813381748808515604),(627,1860048775423967270),(632,13577312605487772336145),(638,218254266122244),(641,222652312633348),(647,3547445),(650,3318025),(656,70126147164364328548991125),(658,3350807),(664,74659729681894429093699748),(670,1337604827618082848),(675,1974503),(676,217707194990636),(677,222105241501740),(678,224854020571180),(680,1819489987679658030),(682,2398346975800010735636),(688,3137847),(691,3547447),(698,3547457),(700,127558114353333),(704,3449161),(705,31133418915280305019871273),(709,8560329705973257527462),(713,3023189),(715,3514709),(729,3514721),(734,3481957),(737,33249260523574189116170278),(739,3449191),(740,3481959),(750,3481969),(751,1612356294147891270),(755,1107986125795016852),(763,29319845686892426971840520),(815,17247764544),(837,1974504),(840,3416421),(841,34156213174253781957345348),(842,3383639),(844,3383607),(849,1589822349669490710),(855,3383679),(858,176478999003198),(859,117110136283270),(860,17181515945),(865,3137889),(866,36876406926330942429200416),(869,3416405),(871,15637184584),(874,1445708813008764960),(875,1396163716931960851),(876,25692699239112873404039188),(881,1720442134173589559),(883,1855518784765689888),(884,4058707070319363227680),(885,4501500985682430394400),(888,9076694401208206639236),(891,12987016787981436002336),(892,210014103650355),(895,1900727),(897,99517749108884),(898,3320765255823988736044),(899,2097367),(900,2097335),(901,117110606307475),(904,120960709206164),(905,1441205211434975263),(906,210013231210558),(907,1837530776884428881),(909,1720437186975481918),(910,3416373),(917,29319845709414273399390228),(920,3383655),(922,13208364209366676987945),(923,116010759012502),(929,968374537145335958),(930,1441205211435073591),(934,15503777959),(935,29319845686892427106353184),(937,423372453793161254),(938,109960826789897),(940,1031427681043259565),(941,12685058222),(942,1387141674270367780),(943,100617461989524),(944,1531274456545517588),(946,1589804757013643302),(947,1657386790648406055),(948,1396149973036736550),(950,4501442454832206561312),(952,27203967239142594794635270),(953,1396151622304178214),(958,13577312605487772540976),(961,12544240884268099321929),(964,103366375415972),(967,11806425149670160670752),(969,279804977834523939713378205728),(970,12101519022650443767878),(971,3579051200253008281620),(972,89464680070542517336350758),(974,279805582186631672750512873504),(987,118211795779732),(990,4021840617514677665836),(991,1720442135448969310),(992,1616854395545960510),(993,132506722246871),(994,16175128801),(995,105565935476894),(998,15101255873),(1000,118209782145156),(1005,131957435981998),(1006,15237474527328594370598),(1008,1892553),(1011,1612350795918647366),(1015,1892581),(1016,17181843687),(1017,1153027620096696465),(1022,1040432131183132807),(1023,1031423832416747653),(1024,1108016912255041711),(1025,1107986125795221654),(1027,1612349146651205670),(1029,115465624466195064988426334),(1031,14228299911),(1035,104465887043734),(1036,17181769943),(1041,968380035039142047),(1042,193520556793888),(1046,15054128493344745832480),(1047,1720435537305067551),(1048,990909030104211589),(1051,3579091735398031032340),(1059,106115154485412),(1060,210013029621815),(1062,1612345298225651719),(1064,108312969494662),(1065,106397573627092320303743008),(1069,118207567093831),(1070,210014103412795),(1074,1531274456948449348),(1076,1531339877957410884),(1078,108207052178234428816678950),(1079,633899657944396606092508446908),(1082,222657614962764),(1083,217709812637772),(1086,981902929958609095),(1088,9076766473647598149791),(1092,29319919527918515347783700),(1094,4501501003276764282912),(1097,1612345298024800335),(1099,16174883009),(1103,2015425),(1105,16510656713),(1106,609136020496080754009288392838),(1107,279805582297433744278649307167),(1108,34156213124709237045723168),(1109,250093207781356229803358027796),(1111,1108003720128938134),(1113,17181761765),(1114,1761473),(1116,8560329699926614810820),(1117,120960709206212),(1121,968391031162069127),(1122,12544240884268099248148),(1125,1396151622304178198),(1128,1441205211435032629),(1129,11437445230550093045801),(1131,1031442526463664276),(1133,16175136983),(1134,122060220833942),(1138,2924865),(1139,122060220833927),(1140,1900759),(1141,17181843685),(1142,1616828004045307942),(1144,118211795853513),(1145,9113736533434445668516),(1148,13577312605486631624745),(1149,4058720597062372016160),(1150,1974473),(1151,1441205211435089980),(1152,1031445275377049801),(1155,16510755048),(1156,16175112385),(1160,1974487),(1163,1842018980395655174),(1166,1581239),(1167,255046177048793809617839972374),(1168,116010624778388),(1170,1720497661390233703),(1174,2941237),(1177,123709488275604),(1178,1616859344019447902),(1179,141301472165972),(1181,15369691337),(1182,17181745353),(1185,3800484172986658979881),(1189,123709488275589),(1191,1842007985816510510),(1192,15237474527328594370622),(1193,11843273617766036873278),(1194,108211478923908318638039113),(1195,34156176249234388490338350),(1197,1400679964164538406),(1200,1657386791655301168),(1202,11806425149670295044137),(1204,12986944723789992796192),(1207,14094924823110015828030),(1209,1612356293946564646),(1211,124825391327875845084078121),(1213,250091091644622525645348741157),(1216,911158024868923684230238158924),(1219,74357498236005667501957255),(1223,1720437186371239983),(1228,5704687637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691909,get4 s2691909 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691909 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x162c01e817f0fb5 0x6f41f080f9023e 0xf60af803f000a 0xf4032822f0205) (w 0xf600283e102be 0xfe1f0800501f1 0x19625782b3130d 0x84428821f03b9)) (q (w 0x4941fb40218012 0x47403781470042 0x140de84af0822 0xf8401e8065007e) (w 0xd1426484a48043 0x148414681dd05ae 0x2407d83f707ea 0xfc00281bd095e))) (q (q (w 0xabc15483e100ca 0x1d62002c03d0042 0x1862010c2450442 0x105c002403d826a) (w 0xfe1cc8106800b 0x782032c4b10329 0xc544b4406f875a 0x4400684c281f3)) (q (w 0x59c3ae812f021a 0x3a41ef81b30212 0x40e21187c28023 0x17242b385fd039d) (w 0x642083c2330b9a 0xe3436c410d88a2 0x2c60588550823b 0x16f402f83dd02ad)))) (q (q (q (w 0x9d407485950d96 0xcdc19c877080bf 0x1d0a092c35706a2 0x140c08a412f837a) (w 0x17dc2db80410aea 0x149404a411587a6 0xcdc19c82cf06fa 0x107c45c4095891e)) (q (w 0x49e0d6812682af 0x8dc06683ad0ed9 0xc3c14c874e82bf 0x5de18783d082cf) (w 0x99a04ac0950f05 0x6aa0bfc22109da 0x6bc11081a30286 0x63e11086108287))) (q (q (w 0x1efa0c8c1e30011 0x6ec07241958bbe 0x8a4046876881cb 0x60c008820d04ca) (w 0x18c4008c1091286 0x10bc0d8866d0632 0x13cc25d84230cd6 0x236337891d0c96)) (q (w 0x1a1431c80110d0d 0x12ec49e86b9083e 0x225c32b84ed112e 0xfc41774011811a) (w 0x184444f822109da 0x247404688970022 0x8840a1826c8023 0x19e2758066811b))))) (q (q (q (q (w 0x6420d1c7e10025 0x71420341918fa2 0x4ca0d5c7d10322 0x1e3c1308799009a) (w 0x65c074856d0a76 0x186405587b6809b 0xc340ab40ab80e2 0xd342d9861707a6)) (q (w 0x2a42b9826f04ea 0x22a2054c1970f1e 0x185c0ab830d08b2 0x1ba20abc275069a) (w 0x10dc17c845910ee 0xfb41378156835b 0x2a410a8551035a 0x3a428184fd0156))) (q (q (w 0x1ce03c8073032e 0x17e30b805f0279 0x7c4251874d06ed 0x2ae21e860e8153) (w 0x644004811f0e6d 0xeb436a8712823f 0x247430a8197019a 0x188c3098617063a)) (q (w 0x1ca09ec7e10156 0x9d43cb40418082 0x34c03886b70c32 0xc7412787fd0c2a) (w 0x183430b80a11046 0x1f840de84a70c3e 0x17c02080ce80e7 0x185c07484a704ea)))) (q (q (q (w 0xc140ae4041832e 0x10430c834106b6 0xfec30a804d0d22 0x187c03986110156) (w 0x61431187e10fde 0x183425386130142 0x91c0544041827a 0x13605084a7036e)) (q (w 0x17e08f83470355 0x12e402f80d30081 0x284253804d0c2a 0x106309813d0c1a) (w 0x6d4107822d00e9 0x9c245811c809b 0x17e253889e804f 0x10401e81a30c35))) (q (q (w 0x16430e843d0fde 0x187c15f86168083 0x1ce3f8804080b3 0x9e13a80e9004d) (w 0x2a622f82af081d 0x10602084e900e5 0x17dc19c80450229 0xc7406983910692)) (q (w 0x6017800080e7 0x22427285611195 0x8cc1b883770742 0x79c00081e4805f) (w 0x3940f540018366 0x4e41aa40ab83ce 0x157c34c86cb0ad6 0xf9c472896481cb)))))) (q (q (q (q (q (w 0x2ac24682190872 0xccc04480e503ce 0xb5c157802306e6 0x8e0cb8387073a) (w 0x5ac2c0829500b1 0x9843aa849d0ade 0x31c06c830d0252 0x2c01183d707aa)) (q (w 0x19c02083bb0132 0x183c3e28623032e 0x22cc30f8275087a 0x2e101861709d6) (w 0x12fc22c84570035 0x1b8c2728849090a 0x15b4348856b0d5e 0xca419282d68037))) (q (q (w 0xe841eb83d501ba 0x185406482610036 0x185431181970c1a 0xb5c1dc80228037) (w 0x19c307801b073a 0x1f14311843d0082 0x13ac459861f04ea 0xf400582030c2e)) (q (w 0x6e30a81ff0c32 0x3ac09980c90a79 0x2c306801b008a 0x187c3078623032e) (w 0x80c30b86191166 0x10f427587c50c2a 0x187411981ff007a 0x2e02f80410c2a)))) (q (q (q (w 0x4c30a841701f9 0x3c15c843d0c32 0x8e45a861a8037 0x1852022c3c10085) (w 0xc1200dc01b0046 0xf3c16b86a30112 0xd041c38399073e 0x8141ad81fc8047)) (q (w 0xeb411f80231176 0x2c1e38041094e 0x187a011c60d0682 0x3f430a40598fde) (w 0x6e00d8617083e 0x17e00d82330081 0x1dc03f802d0161 0x3a40138075019e))) (q (q (w 0x9e13a82330366 0x11dc1f4831b12f5 0x1b8c4248957090a 0x1abc34885dd0e2a) (w 0x15b42b8845908ae 0x65c13086e90ad6 0x1e5a016c0d30466 0x6a033c31d01a6)) (q (w 0x10f4307804100e6 0x185c02c82750016 0x84438240738c32 0x23fc09b80f90236) (w 0x183c30b81d501a6 0x16b42b68619087a 0x17c00d85f90e2a 0x1d3401b40758016))))) (q (q (q (q (w 0x1d41c3886f09aa 0x17c20e84a70bf2 0x6fc02e403789d2 0x8241f3838707ba) (w 0x16430c82750d22 0x13a420e86110c2e 0x23fa03ac0730c46 0x1d42b68037041a)) (q (w 0x188c02f800b0036 0xb9c197403780e6 0x2a424d81a509a2 0x5cc205847b08fa) (w 0x13a420e83c708c2 0x16cc429809480eb 0xb642b386cb0b02 0x17e42fd85ff01a6))) (q (q (w 0x52427082d70c02 0x102c0a3844f08be 0x12f426284c702be 0x17426983870936) (w 0xdc21a80750eb6 0x188c20e805f09d2 0x10400d861100e6 0x16413a800b007a)) (q (w 0xde30c800f0c2e 0x151c3118197004d 0x6c0058619006e 0x10f430786170082) (w 0xe84016402780b2 0x10400d800b040a 0x151c311861b0c1e 0x1641f280270026)))) (q (q (q (w 0x114011402d887a 0xe7c16b80d3055e 0x186c00d802d0732 0x4c2a38623063a) (w 0x10f402c83e5004e 0x2e3f086170016 0x20c404180571241 0x10e407680528027)) (q (w 0x17344b7401b8326 0x1541ac40238c02 0x12a41a0806c804f 0xde07784c2805b) (w 0x22ea020c45100dd 0x1560b4804580aa 0x5da02bc4871119 0x205c3084059874a))) (q (q (w 0x1b61b1803c80bf 0x1842037c1db0c21 0x77c308407383b2 0x1fe0e3808480eb) (w 0x1842040c0810c21 0x3d430840838106 0x2560de8610810b 0x184204cc0f70c21)) (q (w 0x1e2430840a981f6 0x2c63af86108157 0x1842064c3f10c21 0x1c0c30840cf82aa) (w 0x376127861081b3 0x1842072c8030c21 0xbbc30840eb8ffe 0x3be0fc861081db))))))) (q (q (q (q (q (q (w 0x184207ac8470c21 0xde4308403b8076 0x3e6112861081ef 0x184207dc5e70c21) (w 0x14c430840fd8af2 0x4760a28610822b 0x3c202ec05d0c21 0x1c2c30840f1838e)) (q (w 0x860108610823f 0xa094c6b70c21 0x143084003838e 0x4be0978610800b) (w 0x1842046c08d0c21 0x50c308413382fe 0x4e0098610826f 0x58209cc00b0ce9))) (q (q (w 0x19e209ec3df08a2 0x16aa0a1c139001e 0xed410241458262 0xe6c478802d05ae) (w 0x23e047891e805b 0x51e1d6823f05ed 0x30638e86cb0181 0x25ca086c2330219)) (q (w 0x8cc0cf848911da 0x67c2e489728293 0x1dcc22881558ac6 0x8cc0cf41578466) (w 0x114c4c0415d8212 0x33606688a682bf 0x5861e586c3105d 0x234a0b5c4e911d5)))) (q (q (q (w 0x5a0aac10902aa 0x1f4407740178716 0x3dc040800881df 0x153441640f791ae) (w 0x2d625580b482e7 0x64c0e6815108e1 0xcc0884151842a 0x11c40a9825a8067)) (q (w 0x8d44c741118326 0x5fe258822a82ef 0x64613883150579 0x72a0cfc2170aa9) (w 0x18820d1c4270952 0x266430c41a58016 0xd2c3e6803c8357 0x24d43f3414b8296))) (q (q (w 0x1cc4357804a835b 0x228c30b404b88a2 0x180c0cc84f0835f 0x68406b41b18c46) (w 0x15e02b888881af 0x2920d0c2a50359 0xec02f8009012e 0x8601080ee8077)) (q (w 0x23204bc0990c1d 0x424047408d89de 0x8b40c6854c811f 0x46c4a7825d04c6) (w 0x296069861c8133 0xf0415840ad815a 0x1a6035806881df 0x183a031c0e700c5))))) (q (q (q (q (w 0x10a4307406b885e 0x46e218860e81cf 0x183a0c6c42b0c1d 0x214307404f809e) (w 0x46608c860e810b 0x3fa090c1230241 0x48c21940ff8246 0x17fc2e581948247)) (q (w 0x6d607388e8835b 0x22ba0dbc8a5115d 0x12e201ac2ab006a 0xa544ad41bb8236) (w 0xe84080886c837b 0x1cc4357880b00a2 0x216c0dc405188a2 0x12ea0dcc6af0e36))) (q (q (w 0x220dfc4e900d6 0x2c20e3c6f11186 0x1f9a00fc083003e 0x237414a83a10f82) (w 0x1b9a0e7c4a9115e 0x28402f80510452 0x6e42b5405f815a 0x6de1a081b683b3)) (q (w 0x7bc0fa81790241 0x1ef20bcc1c50136 0x1ac48341c5862e 0x77625581ba83b7) (w 0x196a0efc10902ad 0x28c097414b8296 0xa7c01440a38232 0x4661c886188053)))) (q (q (q (w 0x21a2050c0a10c19 0xa5414f837b0ee2 0x11640c4877c83c3 0x78e25881ba8313) (w 0x1a20f2c1bb0c95 0x23c448082d707c6 0xc03f81b7060a 0x1c441ad834101e2)) (q (w 0x12a408c80038682 0xa034c3870016 0x75a001c4a90016 0x175c28786af0df2) (w 0x21d438b88f90bc6 0x170c082854b0a9a 0x65c228804d0036 0x3c621188da80ff))) (q (q (w 0x8cc34c80af0371 0x2c0038178815f 0x5c430e40078952 0x6b2034c0690233) (w 0x10e40b284e70066 0x23ec2d585b30982 0xf443628249034e 0xee4022403388a2)) (q (w 0xeb40b14045876a 0x59618e88aa82c7 0x1c74365876103ad 0x6140b4802682f3) (w 0x492013c341060a 0x7542bf85970052 0x2fc10980c10ab2 0x5141e5402980fa)))))) (q (q (q (q (q (w 0x54012818880fb 0x9649681d6802b 0x85c057856b0e89 0x2fe069819e815f) (w 0x582060c30f0281 0xe8c0704125875a 0x9d413885b10756 0x57c310405780ae)) (q (w 0x17741a8848b066e 0x16ac2d886cb0e62 0x1cac1e982710b5a 0x185c3118165063a) (w 0x29430e81ab0c32 0x21743b3854c81c3 0x1abc2ee82cf100e 0x16541d583a30e62))) (q (q (w 0xc74462814f0b22 0xbea0a0c27508a2 0x245c300802310ee 0x40878567029a) (w 0xd5a000c23302ae 0x60c138877d0b26 0x83410d82690e0a 0x8e411483ab0746)) (q (w 0x55400a807d0052 0x184a00ac451063a 0x188406380150196 0x5630a84ed0016) (w 0xc741e980570e55 0x8c07080148047 0x2c30c862108a2 0x39c25940159332)))) (q (q (q (w 0x184c05083048047 0xd0400180af02d2 0x2c31186210952 0x21941d081e08053) (w 0x16ac1e587950182 0x284028857d0b22 0x50403b80010c26 0x186413a8693086e)) (q (w 0x187c1ef801b0052 0x11442548363036a 0xc7445a8615019a 0x1a400586210c46) (w 0x10c0de81748003 0x15401383c10112 0x4240b1803f0c1a 0x247427686131032))) (q (q (w 0x188431184510952 0x28401340298016 0x77c06686130c1a 0x188425480290c2a) (w 0x12e2013c6230016 0x2c25480270246 0x52013c623063a 0x9c30c8623078e)) (q (w 0x630b80690002 0xa5404481070fcd 0x12a4119802f039e 0x46200ac4510682) (w 0x1140f940018002 0x982013c94b0736 0x12a4043402983b2 0x21f41818042805f))))) (q (q (q (q (w 0x240404581690382 0xfe1a08283050a 0x2fa00ac0150c3e 0x408d80150356) (w 0x22040b48002802b 0x692001c3410952 0x5630e802f002a 0xae425481e303c9)) (q (w 0x12a40e580150002 0x5631180010236 0x6ac0d980250e69 0x12e430686cf0006) (w 0x2c310816308a2 0x415c86230952 0x197c25b4025802a 0x1852012c4a9004a))) (q (q (w 0x1882012c0250302 0xbe005862303be 0x1cc4357892502fd 0xc6c06d404388a2) (w 0x175c05e88f908e2 0x8d4021856b0aa6 0x65c3758229045a 0x264071404388a2)) (q (w 0x17342e585750b66 0x121425f84db00ca 0x65c014822908a2 0xa44cc80428053) (w 0x186430680a1014a 0x109c01f81a502b2 0xbc30983c707ca 0x12fc0d04029832e)))) (q (q (q (w 0x53443a807f059a 0x15242a586190af6 0x4140858003027e 0x14c00d85c3086e) (w 0x187c30680e9009a 0xa40d2845102b2 0x188c1b182b9032e 0x94000801500d2)) (q (w 0x4f444988f88007 0xf7c22885c50bb2 0x15242bd814d02f2 0x170c082810b027e) (w 0x68c30f804d0036 0x1874228802d0c32 0x2c03481970c42 0x400a80250572))) (q (q (w 0x6311800306c6 0x2001c279006d 0x25dc16140019222 0x5618f80470536) (w 0x6e1d3895311fd 0x96023831f0071 0x45c4128059059d 0x34c2b585ab0132)) (q (w 0x9606a80248053 0xb60e6806103a1 0x1884311812b0c2d 0x1874000861b0016) (w 0xde000861a805f 0xe608d83650975 0x114411986b511a1 0x5ca01fc1130072)))))))) (q (q (q (q (q (q (q (w 0x16ac11e82390502 0x10e09881c90aa6 0x7a403c80c31059 0x5b420d80430b56) (w 0xfc08481b30262 0xdc30983a70226 0xb201fc623005e 0x8e402d86d700c6)) (q (w 0x7240b68553047a 0x184c0d981090262 0x69431183a70072 0xdc017803f01a6) (w 0xc6c0a88704805b 0x11d411684890542 0x114409d87bf032a 0xe9c0bb862104b2))) (q (q (w 0x1cc4357871d0bba 0x1e3c2b5856d0ae2 0x77410b800b032e 0x3ca01cc0f30c46) (w 0xbc016803901a6 0x2ea016c61d006e 0x13a4016c02d0002 0xbe016806b0976)) (q (w 0x54c11c823d0339 0x5404880c51286 0xa6c0168469030e 0x430d83a7034a) (w 0x187a00ac6150302 0xb430a80151212 0x70c0934015805e 0x22422781fb08fa)))) (q (q (q (w 0x1f741b689550202 0xa411486950e62 0x108c22082170036 0xe9c01286030536) (w 0x18842c186130956 0x13a4000861b0016 0x1e4001401b805a 0x2134247833d0126)) (q (w 0x1a5439883c306da 0x160c14d83a70052 0x18841ef80010c36 0x2e400d861f0016) (w 0x1832001c015005e 0xe00a80030056 0x5630b81dd0c25 0xc01688fd0c2d))) (q (q (w 0x405d861c8007 0x2d430940018006 0x90c06b40038c2e 0x6e3f9821d0446) (w 0xaac21380350591 0x4254828501ee 0x8cc228801c8053 0x183402f8612803b)) (q (w 0x18840698159003a 0x7600081970016 0x7430e80271265 0xa430b80f10c46) (w 0x8200ec1b50c2a 0x8600080f50152 0x1a2a00ec8b50039 0x23cc30b402781ce))))) (q (q (q (q (w 0x9c311812b035e 0x25c07381ff0c3a 0x9e000800b0c42 0xc436786ff0c25) (w 0x2c31083a70256 0x63c27680c88053 0x5ac31180290c2a 0x187430d802707ca)) (q (w 0x76000801d03fe 0x12ea013c45102b9 0x23a430d4029926e 0x742138029001e) (w 0x188c00e81ec8053 0x7430c40298052 0x3c0da861a8057 0x8cc084804a805b))) (q (q (w 0xbc37b866c805f 0x9842b585730b66 0x8cc49d802d032e 0x3c30d80290016) (w 0x4d201ac0d30056 0xe4445440379276 0x8c306801b0332 0x11a427684510082)) (q (w 0x185401b8617063a 0x1832011c4a9034a 0xe1c06781250486 0x4cc228812d04da) (w 0x18540d284ed031e 0xc7401180c70002 0xd409a80370c2e 0x8e30980290056)))) (q (q (q (w 0x1ca014c00100dd 0x403a40358002 0xe60008080806f 0x25201fc0010105) (w 0x40c740418002 0x11600080aa8087 0x362023c0010161 0x4072404b8002)) (q (w 0x14600080ea809b 0x3e2029c00101d9 0x407d40558002 0x16600080fc80af) (w 0x47202dc0010229 0x402e405f8002 0x186000811e80bb 0x4a2031c00101b9))) (q (q (w 0x400240658002 0x1a6000812e800b 0x4da037c0010119 0x400940738002) (w 0x1d600080968027 0x21201dc0010075 0x405140778002 0x6000801e80f3)) (q (w 0x7430e81030079 0x5c433d401f8046 0x3c011801f0d02 0x8c30e401f8056) (w 0x4444b081c48047 0x175c47c8471097e 0x114401880270ad6 0x9e0cb8233005e)))))) (q (q (q (q (q (w 0x2da017c1710045 0xc600e8667031a 0x8c018802f0269 0x11440a4814a8063) (w 0x4d400e81390212 0xbc00f80230062 0x39c02d84b88063 0xc415c801d00ea)) (q (w 0x52c0138142807b 0x186c00583e5001e 0x8c0178031007a 0x7e309801d003e) (w 0x18a011c02d0055 0x12c402080510fa2 0x744074027803e 0x1344078120803b))) (q (q (w 0x2b41d68836805b 0x94c01380710056 0x482017c61d046e 0x284034804d003a) (w 0x8c12980270962 0x5c4017801f000a 0x3c01540058c36 0x1852002c005001f)) (q (w 0x186c00f80050042 0x1dc0144005801e 0x26c031400f807e 0x1e400780090072) (w 0xda007c4b10082 0x184032800900ee 0x7618e80328013 0x185a00fc0050c3d)))) (q (q (q (w 0x8630d84a90376 0x194149809f03a5 0x1c441ad88bb040a 0x1832011c0050682) (w 0x5a4066800901de 0xc740118387099a 0x2c3108623039e 0x12a40dd870703b6)) (q (w 0x133400440238466 0x2638388e7040a 0x8c32b801d0ca9 0x76c00580d30042) (w 0x186c00483a10952 0x186c007801f0c2a 0x3e25481ba8013 0xd5c14f800d0091))) (q (q (w 0x9c40c88515058a 0x217423780db0a96 0x1b2c35785810bba 0x16b42d585af0b62) (w 0xf4c0cd818b0326 0xc7406983911152 0x1a0c342866b08a2 0x3c00586610ce6)) (q (w 0x3600284a903b6 0x59c03d843702dd 0xe4403386930f26 0x34c30c82750692) (w 0x188c2288021063a 0x3425481db07be 0x2c310861b0012 0x186c45a861d0c2a))))) (q (q (q (q (w 0x12a411386228013 0x40e3400d8c2e 0x3fa000c4a90082 0x13a4091400f8f8e) (w 0xae400588e90e0e 0xb402b401d800a 0x32010c0a100d2 0x1882006c009003a)) (q (w 0x1430a861f021a 0x8e0848148803b 0x82013c00b0039 0x184c003800102b6) (w 0x9c254800b0c2a 0x2c3108009001a 0x6c4276801a8003 0x1cc40a385d70c1a))) (q (q (w 0x6940d484510212 0x60400284690c3e 0x187400680090002 0x6fc31140018c36) (w 0xf342448764800f 0x116c10c80170eda 0x8c3a9817b08ba 0xc06982330212)) (q (w 0xae4311862109d2 0x11fa001c00b074e 0x20040be80df0032 0x17c02e824b024e) (w 0xf441c3830d00aa 0x8a44a885ab079a 0x180c02084ab0166 0x160c0128613015a)))) (q (q (q (w 0x188c30f862109d2 0x41d380030c2e 0xe002800b000e 0xd407f84cd0025) (w 0x1c2402080470096 0xc30a4007800a 0x1834047806a8007 0x180c1c3801b00b2)) (q (w 0x25442d580d1079a 0x1cc06382650452 0x6941d3804300de 0x60400284f30c3e) (w 0xc00080110c46 0x23ec02782ca8007 0x185c05286030236 0x17ec2e387e7052a))) (q (q (w 0x4ac228871b0642 0x8cc0018001074e 0x7c30a800b0c42 0x2c00e80028013) (w 0x4ac31040098012 0x3a006c00b002a 0x8340fb8045013a 0x8a417b879d0202)) (q (w 0x1c01f80650076 0x188405680410956 0xe9c1b186150c26 0x14006801f0016) (w 0x1e00180010012 0x6003806d0001 0x10c2768053113d 0xc000800508d2))))))) (q (w 0xe05380018c3a 0xa000c1ff0001 0x100da 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  intro h12 h14 h28 h44 h52 h58 h59 h62 h63 h64 h76 h92 h108 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u124 := (R (R (R Z3937 u12 12) u60 60) u76 76)
  have u126 := (R (R (R Z3938 u12 12) u62 62) u76 76)
  have good : Claims4 f s2691909 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1475 85),(R (R Z2616 u52 52) u59 59),Z3886⟩,⟨Z495,(R Z1735 u33 33),Z2910,Z4137⟩,⟨Z936,Z1983,Z3323,Z936⟩,⟨(R u85 Z1171 85),(R u101 Z2316 101),Z3654,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u126 Z1539 126),(R u124 Z2682 124),(R (R Z3933 u12 12) u76 76)⟩,⟨Z557,Z1782,(R u121 Z2943 121),Z557⟩,⟨(R Z985 u81 81),Z2031,Z3410,(R Z985 u81 81)⟩,⟨Z1216,Z2382,Z3721,Z1216⟩⟩,⟨⟨Z151,Z1580,(R u126 Z2790 126),Z4041⟩,⟨Z771,(R (R Z1842 u44 44) u52 52),(R u63 (R u57 Z3118 57) 63),Z771⟩,⟨(R u85 Z1060 85),(R u121 Z2093 121),Z3514,(R u85 Z1060 85)⟩,⟨(R u121 Z1271 121),Z2426,Z3783,(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1631 u28 28) u64 64),Z2839,Z4071⟩,⟨Z883,(R u37 Z1911 37),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z883⟩,⟨Z1129,(R (R Z2169 u108 108) u122 122),Z3575,Z1129⟩,⟨Z1341,(R u121 Z2516 121),Z3831,Z1341⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1487 85),Z2639,Z3908⟩,⟨Z512,Z1754,(R u57 Z2925 57),Z512⟩,⟨Z945,(R u101 Z1998 101),Z3331,Z945⟩,⟨Z1189,Z2330,Z3665,Z1189⟩⟩,⟨⟨(R u1 Z92 1),Z1553,(R u124 Z2688 124),Z3972⟩,⟨(R u14 Z619 14),Z1799,(R u124 (R u121 Z3028 121) 124),(R u14 Z619 14)⟩,⟨(R Z1010 u28 28),Z2052,Z3463,(R Z1010 u28 28)⟩,⟨Z1222,Z2389,Z3756,Z1222⟩⟩,⟨⟨(R Z162 u12 12),Z1587,(R u126 Z2794 126),Z4050⟩,⟨(R u14 Z780 14),(R Z1868 u108 108),(R u126 Z3193 126),(R u14 Z780 14)⟩,⟨Z1076,(R Z2112 u97 97),Z3521,Z1076⟩,⟨Z1293,Z2450,Z3789,Z1293⟩⟩,⟨⟨(R u65 Z440 65),Z1656,Z2859,Z4105⟩,⟨Z898,(R u101 Z1934 101),(R u126 (R u124 Z3301 124) 126),Z898⟩,⟨(R u21 Z1140 21),(R (R Z2193 u44 44) u59 59),Z3613,(R u21 Z1140 21)⟩,⟨(R (R Z1365 u28 28) u59 59),(R (R Z2563 u52 52) u58 58),Z3841,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u14 Z1503 14),Z2644,(R (R Z3923 u12 12) u76 76)⟩,⟨Z532,(R Z1760 u97 97),(R (R (R u57 Z2929 57) u58 58) u59 59),Z532⟩,⟨(R Z957 u17 17),Z2017,Z3341,(R Z957 u17 17)⟩,⟨Z1195,(R u14 Z2342 14),Z3707,Z1195⟩⟩,⟨⟨(R u1 Z103 1),Z1559,(R u124 Z2693 124),Z4022⟩,⟨(R u14 Z681 14),Z1809,(R u121 Z3041 121),(R u14 Z681 14)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2060,Z3495,(R (R Z1014 u28 28) u52 52)⟩,⟨Z1228,(R u63 Z2399 63),Z3761,Z1228⟩⟩,⟨⟨(R Z191 u76 76),(R Z1603 u127 127),(R u63 Z2811 63),Z4056⟩,⟨(R u14 Z792 14),(R u101 Z1889 101),(R u126 (R Z3205 u122 122) 126),(R u14 Z792 14)⟩,⟨(R u21 Z1083 21),(R (R Z2140 u44 44) u58 58),Z3545,(R u21 Z1083 21)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2460 u44 44) u64 64),Z3816,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z459,Z1723,(R (R Z2881 u52 52) u64 64),Z4114⟩,⟨(R Z906 u17 17),Z1958,(R u124 Z3307 124),(R Z906 u17 17)⟩,⟨Z1154,(R Z2217 u108 108),Z3617,Z1154⟩,⟨(R Z1388 u92 92),Z2580,Z3868,(R Z1388 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u14 Z1514 14),Z2676,(R (R Z3929 u12 12) u76 76)⟩,⟨Z551,Z1771,(R u121 Z2938 121),Z551⟩,⟨Z970,Z2024,Z3385,Z970⟩,⟨Z1201,(R u126 Z2361 126),Z3715,Z1201⟩⟩,⟨⟨(R u65 Z118 65),(R u63 Z1566 63),Z2766,Z4030⟩,⟨Z724,Z1818,(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124),Z724⟩,⟨(R Z1039 u92 92),(R u57 Z2074 57),Z3508,(R Z1039 u92 92)⟩,⟨(R u57 Z1248 57),Z2413,Z3775,(R u57 Z1248 57)⟩⟩,⟨⟨Z358,(R Z1627 u28 28),(R u63 Z2815 63),Z4067⟩,⟨Z812,Z1905,(R u63 Z3226 63),Z812⟩,⟨(R u85 Z1106 85),(R (R Z2164 u108 108) u122 122),Z3569,(R u85 Z1106 85)⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z2486 u108 108),Z3827,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R u14 Z476 14),Z1728,Z2897,Z4126⟩,⟨Z927,(R u37 Z1969 37),Z3318,Z927⟩,⟨(R u85 Z1166 85),(R Z2221 u108 108),Z3632,(R u85 Z1166 85)⟩,⟨(R Z1392 u92 92),(R Z2592 u122 122),Z3882,(R Z1392 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1478 85),(R (R Z2618 u52 52) u59 59),(R (R Z3895 u12 12) u76 76)⟩,⟨Z505,Z1749,Z2911,Z4141⟩,⟨Z941,(R u101 Z1986 101),Z3325,Z941⟩,⟨Z1182,(R u101 Z2317 101),Z3656,Z1182⟩⟩,⟨⟨(R u65 Z71 65),(R u126 Z1541 126),(R u124 Z2684 124),(R (R Z3936 u12 12) u76 76)⟩,⟨Z558,Z1785,(R u121 Z2944 121),Z558⟩,⟨Z989,Z2042,Z3427,Z989⟩,⟨Z1217,(R u63 Z2385 63),Z3722,Z1217⟩⟩,⟨⟨Z153,Z1582,Z2791,Z4042⟩,⟨Z772,(R (R Z1843 u44 44) u52 52),(R u57 Z3124 57),Z772⟩,⟨(R u85 Z1062 85),(R u121 Z2096 121),Z3515,(R u85 Z1062 85)⟩,⟨(R u121 Z1274 121),(R Z2429 u127 127),Z3784,(R u121 Z1274 121)⟩⟩,⟨⟨Z429,(R (R Z1632 u28 28) u64 64),Z2842,Z4072⟩,⟨Z894,(R u37 Z1913 37),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z894⟩,⟨(R u21 Z1130 21),Z2170,Z3577,(R u21 Z1130 21)⟩,⟨Z1358,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3832,Z1358⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1488 85),Z2641,Z3911⟩,⟨Z528,Z1755,(R u57 Z2926 57),Z528⟩,⟨Z946,(R u101 Z2000 101),Z3333,Z946⟩,⟨Z1191,(R u14 Z2333 14),Z3668,Z1191⟩⟩,⟨⟨(R u1 Z99 1),Z1554,Z2689,Z3974⟩,⟨(R u14 Z625 14),Z1800,(R u124 (R u121 Z3029 121) 124),(R u14 Z625 14)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2054,Z3465,(R (R Z1011 u28 28) u52 52)⟩,⟨Z1223,(R u63 Z2390 63),Z3758,Z1223⟩⟩,⟨⟨(R Z163 u12 12),Z1591,(R u126 Z2797 126),Z4053⟩,⟨(R u14 Z781 14),(R Z1869 u108 108),(R u126 Z3198 126),(R u14 Z781 14)⟩,⟨(R u21 Z1077 21),Z2117,Z3524,(R u21 Z1077 21)⟩,⟨Z1296,(R (R Z2456 u44 44) u64 64),Z3791,Z1296⟩⟩,⟨⟨(R u65 Z441 65),(R Z1657 u92 92),Z2862,Z4106⟩,⟨Z899,(R u101 Z1936 101),(R u126 (R u124 Z3302 124) 126),Z899⟩,⟨(R u21 Z1141 21),(R (R Z2194 u44 44) u59 59),Z3614,(R u21 Z1141 21)⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R Z2565 u52 52) u58 58),Z3854,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u14 Z1506 14),Z2645,(R (R Z3924 u12 12) u76 76)⟩,⟨(R Z533 u12 12),(R Z1761 u97 97),(R u121 Z2935 121),(R Z533 u12 12)⟩,⟨(R Z959 u17 17),Z2019,Z3351,(R Z959 u17 17)⟩,⟨Z1197,(R u14 Z2344 14),Z3708,Z1197⟩⟩,⟨⟨(R u1 Z104 1),(R u63 Z1560 63),Z2696,Z4025⟩,⟨(R u14 Z683 14),Z1811,(R u124 (R (R Z3099 u108 108) u122 122) 124),(R u14 Z683 14)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2064,Z3500,(R (R Z1015 u28 28) u52 52)⟩,⟨(R u57 Z1239 57),(R u63 Z2401 63),Z3762,(R u57 Z1239 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1606,Z2812,Z4057⟩,⟨(R u14 Z793 14),(R u101 Z1891 101),(R u126 (R Z3206 u122 122) 126),(R u14 Z793 14)⟩,⟨(R u21 Z1085 21),(R (R Z2141 u44 44) u58 58),Z3563,(R u21 Z1085 21)⟩,⟨(R Z1313 u58 58),(R (R Z2461 u44 44) u64 64),Z3817,(R Z1313 u58 58)⟩⟩,⟨⟨(R u14 Z465 14),Z1724,(R Z2883 u64 64),Z4116⟩,⟨Z920,(R u37 Z1959 37),(R u124 Z3308 124),Z920⟩,⟨(R u85 Z1156 85),(R Z2218 u108 108),Z3618,(R u85 Z1156 85)⟩,⟨(R Z1389 u92 92),(R Z2588 u122 122),Z3875,(R Z1389 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u14 Z1517 14),Z2677,(R (R Z3930 u12 12) u76 76)⟩,⟨Z554,Z1773,(R u121 Z2939 121),Z554⟩,⟨Z971,Z2025,Z3388,Z971⟩,⟨Z1202,(R u126 Z2367 126),Z3716,Z1202⟩⟩,⟨⟨(R u65 Z128 65),(R u63 Z1569 63),Z2769,Z4034⟩,⟨Z747,Z1822,(R u124 (R (R (R Z3104 u92 92) u108 108) u122 122) 124),Z747⟩,⟨(R Z1041 u92 92),(R u57 Z2076 57),Z3509,(R Z1041 u92 92)⟩,⟨(R u57 Z1251 57),Z2415,Z3776,(R u57 Z1251 57)⟩⟩,⟨⟨Z378,(R (R Z1628 u28 28) u64 64),(R u63 Z2823 63),Z4068⟩,⟨Z813,(R u37 Z1907 37),(R u63 Z3227 63),Z813⟩,⟨(R u85 Z1107 85),(R (R Z2166 u108 108) u122 122),Z3570,(R u85 Z1107 85)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z2487 u108 108),Z3828,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R u14 Z477 14),Z1729,Z2906,Z4129⟩,⟨Z929,(R u37 Z1970 37),Z3319,Z929⟩,⟨(R u85 Z1168 85),Z2222,Z3644,(R u85 Z1168 85)⟩,⟨Z1393,Z2594,Z3883,Z1393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1481 85),(R (R Z2619 u52 52) u59 59),Z3906⟩,⟨(R (R Z506 u76 76) u78 78),Z1752,(R u57 Z2923 57),Z4144⟩,⟨Z943,(R u101 Z1995 101),Z3327,Z943⟩,⟨Z1187,Z2325,Z3658,Z1187⟩⟩,⟨⟨(R u1 Z90 1),(R u126 Z1544 126),Z2686,Z3969⟩,⟨(R Z560 u76 76),(R Z1787 u33 33),(R (R u121 Z2945 121) u122 122),(R Z560 u76 76)⟩,⟨Z992,Z2046,Z3430,Z992⟩,⟨Z1218,Z2387,Z3724,Z1218⟩⟩,⟨⟨Z157,Z1584,Z2792,Z4043⟩,⟨Z775,(R (R Z1844 u44 44) u52 52),(R u126 (R u121 Z3137 121) 126),Z775⟩,⟨(R u85 Z1066 85),(R u121 Z2102 121),Z3517,(R u85 Z1066 85)⟩,⟨(R u121 Z1277 121),(R Z2432 u127 127),Z3786,(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z434 65),(R Z1654 u92 92),Z2851,Z4075⟩,⟨Z896,(R u101 Z1932 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z896⟩,⟨(R u21 Z1131 21),Z2188,Z3578,(R u21 Z1131 21)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2541,Z3833,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1500,Z2642,(R (R Z3919 u12 12) u76 76)⟩,⟨Z530,Z1757,(R u57 Z2927 57),Z530⟩,⟨Z954,Z2011,Z3337,Z954⟩,⟨Z1193,(R u14 Z2336 14),Z3670,Z1193⟩⟩,⟨⟨(R u1 Z100 1),(R u63 Z1557 63),(R u124 Z2690 124),Z4017⟩,⟨(R (R Z665 u69 69) u78 78),Z1801,(R u121 Z3039 121),(R (R Z665 u69 69) u78 78)⟩,⟨(R Z1012 u52 52),Z2055,Z3488,(R Z1012 u52 52)⟩,⟨Z1224,(R u63 Z2392 63),Z3759,Z1224⟩⟩,⟨⟨Z177,Z1596,(R Z2802 u117 117),Z4054⟩,⟨Z787,(R u37 Z1879 37),(R u126 Z3200 126),Z787⟩,⟨(R u21 Z1078 21),Z2135,Z3525,(R u21 Z1078 21)⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R Z2458 u44 44) u64 64),Z3792,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1658 u92 92),Z2863,Z4107⟩,⟨Z901,(R u101 Z1937 101),(R u126 (R u124 Z3303 124) 126),Z901⟩,⟨(R u21 Z1142 21),(R (R Z2195 u44 44) u59 59),Z3615,(R u21 Z1142 21)⟩,⟨(R Z1367 u59 59),(R (R Z2567 u52 52) u58 58),Z3861,(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1511,Z2646,(R (R Z3925 u12 12) u76 76)⟩,⟨(R Z534 u12 12),Z1765,(R u121 Z2936 121),(R Z534 u12 12)⟩,⟨(R Z962 u17 17),Z2022,Z3357,(R Z962 u17 17)⟩,⟨Z1199,(R u14 Z2347 14),Z3712,Z1199⟩⟩,⟨⟨(R u65 Z116 65),(R u63 Z1562 63),Z2753,Z4026⟩,⟨(R u14 Z684 14),(R Z1813 u97 97),(R u124 (R (R Z3100 u92 92) u122 122) 124),(R u14 Z684 14)⟩,⟨(R Z1036 u92 92),(R u57 Z2067 57),Z3501,(R Z1036 u92 92)⟩,⟨(R u57 Z1242 57),Z2409,Z3763,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z322 u5 5),Z1608,Z2813,Z4058⟩,⟨Z797,(R u101 Z1895 101),(R u126 (R Z3207 u122 122) 126),Z797⟩,⟨(R u85 Z1103 85),(R Z2142 u58 58),Z3564,(R u85 Z1103 85)⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z2482 u108 108),Z3823,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u14 Z466 14),Z1726,(R (R Z2884 u52 52) u64 64),Z4117⟩,⟨Z923,(R u37 Z1960 37),(R u124 Z3309 124),Z923⟩,⟨(R u85 Z1157 85),(R Z2219 u108 108),Z3619,(R u85 Z1157 85)⟩,⟨(R Z1390 u92 92),(R Z2589 u122 122),Z3880,(R Z1390 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u126 Z1530 126),(R u124 Z2678 124),(R (R Z3931 u12 12) u76 76)⟩,⟨Z555,Z1774,(R u121 Z2940 121),Z555⟩,⟨Z980,Z2028,Z3399,Z980⟩,⟨Z1206,(R u126 Z2369 126),Z3718,Z1206⟩⟩,⟨⟨(R u65 Z129 65),(R u63 Z1571 63),(R (R Z2777 u53 53) u62 62),Z4035⟩,⟨Z748,(R (R Z1839 u44 44) u52 52),Z3105,Z748⟩,⟨(R u21 Z1044 21),(R u57 Z2080 57),Z3510,(R u21 Z1044 21)⟩,⟨(R u121 Z1265 121),Z2417,Z3780,(R u121 Z1265 121)⟩⟩,⟨⟨Z403,(R (R Z1629 u28 28) u64 64),(R u63 Z2824 63),Z4069⟩,⟨(R (R Z824 u76 76) u78 78),(R u37 Z1908 37),(R u63 Z3231 63),(R (R Z824 u76 76) u78 78)⟩,⟨(R u85 Z1109 85),(R (R Z2167 u108 108) u122 122),Z3572,(R u85 Z1109 85)⟩,⟨(R Z1339 u122 122),Z2488,Z3829,(R Z1339 u122 122)⟩⟩,⟨⟨(R u14 Z478 14),Z1732,Z2907,Z4133⟩,⟨(R Z930 u81 81),(R u37 Z1971 37),Z3321,(R Z930 u81 81)⟩,⟨(R u85 Z1169 85),(R u37 Z2278 37),Z3652,(R u85 Z1169 85)⟩,⟨(R u21 Z1449 21),Z2607,Z3884,(R u21 Z1449 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u85 Z1482 85),Z2630,Z3907⟩,⟨(R (R Z507 u76 76) u78 78),Z1753,(R u57 Z2924 57),Z4150⟩,⟨Z944,(R u101 Z1996 101),Z3328,Z944⟩,⟨Z1188,Z2329,Z3661,Z1188⟩⟩,⟨⟨(R u1 Z91 1),(R Z1547 u78 78),(R u124 Z2687 124),Z3970⟩,⟨Z618,Z1796,(R u124 (R u121 Z3027 121) 124),Z618⟩,⟨Z995,Z2049,Z3460,Z995⟩,⟨Z1219,(R u63 Z2388 63),Z3733,Z1219⟩⟩,⟨⟨Z160,Z1585,(R u126 Z2793 126),Z4046⟩,⟨Z777,(R Z1865 u108 108),(R u126 (R u121 Z3138 121) 126),Z777⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2106 121),Z3519,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1288,Z2435,Z3787,Z1288⟩⟩,⟨⟨(R u65 Z437 65),(R Z1655 u92 92),(R (R Z2856 u117 117) u127 127),Z4103⟩,⟨Z897,(R u101 Z1933 101),(R u63 (R Z3237 u59 59) 63),Z897⟩,⟨(R u21 Z1133 21),(R (R Z2191 u44 44) u59 59),Z3579,(R u21 Z1133 21)⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R Z2562 u52 52) u58 58),Z3835,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1501,Z2643,(R (R Z3922 u12 12) u76 76)⟩,⟨Z531,Z1758,(R u57 Z2928 57),Z531⟩,⟨Z956,Z2016,Z3339,Z956⟩,⟨Z1194,Z2340,Z3680,Z1194⟩⟩,⟨⟨(R u1 Z102 1),Z1558,(R u124 Z2691 124),Z4018⟩,⟨(R u14 Z678 14),Z1808,(R u121 Z3040 121),(R u14 Z678 14)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2059,Z3491,(R (R Z1013 u28 28) u52 52)⟩,⟨Z1226,(R u63 Z2394 63),Z3760,Z1226⟩⟩,⟨⟨Z186,(R Z1601 u127 127),Z2806,Z4055⟩,⟨(R u14 Z791 14),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u126 Z3204 126),(R u14 Z791 14)⟩,⟨(R u21 Z1080 21),(R (R Z2138 u44 44) u58 58),Z3540,(R u21 Z1080 21)⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2459 u64 64),Z3810,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z447 65),Z1712,(R (R Z2880 u52 52) u64 64),Z4110⟩,⟨Z903,(R u101 Z1939 101),(R u126 Z3305 126),Z903⟩,⟨(R u21 Z1144 21),(R Z2196 u59 59),Z3616,(R u21 Z1144 21)⟩,⟨Z1384,Z2579,Z3866,Z1384⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u14 Z1512 14),(R u124 Z2675 124),(R (R Z3928 u12 12) u76 76)⟩,⟨Z550,Z1770,(R u121 Z2937 121),Z550⟩,⟨Z967,Z2023,Z3359,Z967⟩,⟨Z1200,(R u126 Z2358 126),Z3713,Z1200⟩⟩,⟨⟨(R u65 Z117 65),(R u63 Z1563 63),Z2765,Z4027⟩,⟨(R u14 Z687 14),(R Z1814 u97 97),(R u124 (R (R (R Z3101 u92 92) u108 108) u122 122) 124),(R u14 Z687 14)⟩,⟨Z1038,(R u57 Z2070 57),Z3505,Z1038⟩,⟨(R u57 Z1245 57),Z2412,Z3764,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z326 u5 5),Z1609,(R u63 Z2814 63),Z4061⟩,⟨Z811,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u126 (R Z3210 u122 122) 126),Z811⟩,⟨(R u85 Z1104 85),(R (R Z2143 u44 44) u58 58),Z3568,(R u85 Z1104 85)⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z2484 u108 108),Z3826,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z469,Z1727,(R (R Z2885 u52 52) u64 64),Z4120⟩,⟨Z924,(R u37 Z1961 37),Z3317,Z924⟩,⟨(R u85 Z1159 85),(R Z2220 u108 108),Z3620,(R u85 Z1159 85)⟩,⟨(R Z1391 u92 92),(R Z2591 u122 122),Z3881,(R Z1391 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 Z1533 126),(R u124 Z2681 124),(R (R Z3932 u12 12) u76 76)⟩,⟨Z556,Z1775,(R u121 Z2941 121),Z556⟩,⟨Z982,Z2029,Z3408,Z982⟩,⟨Z1213,(R u126 Z2372 126),Z3719,Z1213⟩⟩,⟨⟨(R u65 Z130 65),(R u63 Z1572 63),(R (R Z2778 u53 53) u62 62),Z4038⟩,⟨Z751,(R Z1840 u44 44),(R u63 (R u57 Z3117 57) 63),Z751⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2083 57),Z3512,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u121 Z1268 121),Z2421,Z3782,(R u121 Z1268 121)⟩⟩,⟨⟨Z404,(R Z1630 u64 64),Z2838,Z4070⟩,⟨(R (R Z826 u76 76) u78 78),(R u37 Z1910 37),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R (R Z826 u76 76) u78 78)⟩,⟨(R u85 Z1111 85),(R Z2168 u122 122),Z3574,(R u85 Z1111 85)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u57 Z2490 57),Z3830,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z479,(R Z1734 u33 33),Z2909,Z4134⟩,⟨(R Z932 u81 81),(R u37 Z1974 37),Z3322,(R Z932 u81 81)⟩,⟨(R u85 Z1170 85),Z2299,Z3653,(R u85 Z1170 85)⟩,⟨(R u21 Z1462 21),(R (R Z2615 u52 52) u59 59),Z3885,(R u21 Z1462 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
