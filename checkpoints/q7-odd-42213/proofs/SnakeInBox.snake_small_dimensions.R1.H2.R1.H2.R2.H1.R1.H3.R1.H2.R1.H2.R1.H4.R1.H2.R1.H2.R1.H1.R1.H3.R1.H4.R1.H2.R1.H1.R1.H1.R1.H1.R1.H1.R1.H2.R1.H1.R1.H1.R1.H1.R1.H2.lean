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
private def s2691909 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131952670539816) (lf 57349) (lf 57349)) (lf 483373) (lf 128107132035271) (lf 136905372803241)) (node (lf 94567664820356) (lf 106114751783081) (lf 62128917192777) (lf 1007699)) (node (lf 118209782210711) (lf 8254873627) (lf 1108007568553853078) (lf 141303956250817)) (node (lf 1351717) (lf 869299194305052832) (lf 53332622934048) (lf 3244363))) (node (node (node (lf 2508919334607006007301) (lf 136351656640566) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 11879686309) (lf 5436448837) (lf 132507057823949)) (node (lf 2951695242168969052172) (lf 1466419) (lf 132506252353741) (lf 1126035161941164210)) (node (lf 6241345557) (lf 4362575917) (lf 53332555817045) (lf 3326217)) (node (lf 125906229469349) (lf 11953940561512800755716) (lf 15436906723) (lf 3178861))) (node (node (node (lf 4764917767) (lf 117661971955796) (lf 4764917767) (lf 4764917767)) (lf 7449468967) (lf 8707854109071898083468) (lf 7449927727)) (node (lf 14161207443) (lf 32988906012692) (lf 14698586323) (lf 1007675)) (node (lf 34636696870935) (lf 4362592303) (lf 1826911) (lf 3162407)) (node (lf 56628540203047) (lf 56630687899719) (lf 61029808365639) (lf 117657408552976))) (node (node (node (lf 22541129293829) (lf 136355548954736) (lf 22541129293829) (lf 22541129293829)) (lf 26941189333009) (lf 16040714439) (lf 62129789829168)) (node (lf 116560313360516) (lf 34088551858214) (lf 120960574849172) (lf 140753327849660)) (node (lf 4362346527) (lf 105015642808479) (lf 123710025195735) (lf 3211583)) (node (lf 1035927981531652230) (lf 118211393151111) (lf 136904835916005) (lf 98966650126366)))) (node (node (node (node (lf 1106053) (lf 123157382692916) (lf 1106053) (lf 1106053)) (lf 1532079) (lf 8560226109437932765320) (lf 9150666052579048063144)) (node (lf 87420906365063) (lf 132504104607919) (lf 101553310987325458780586000) (lf 679987)) (node (lf 1269787) (lf 16845873339) (lf 6241869907) (lf 3162371)) (node (lf 55528894308389) (lf 1153027620231053472) (lf 141302345490593) (lf 3178833))) (node (node (node (lf 13221568645) (lf 123158187999296) (lf 13221568645) (lf 13221568645)) (lf 12684992677) (lf 7315497029) (lf 132507057627309)) (node (lf 7674638256168252850316) (lf 3959873587) (lf 132505178546321) (lf 16577781975)) (node (lf 4093911053) (lf 12685107381) (lf 6510321749) (lf 3211543)) (node (lf 125906229436549) (lf 125908377215173) (lf 59380406698020) (lf 3244399))) (node (node (node (lf 13355786375) (lf 123159664394326) (lf 13355786375) (lf 13355786375)) (lf 11879702695) (lf 7449747535) (lf 132507191861423)) (node (lf 3556941843) (lf 103915996995749) (lf 1744981) (lf 17249034477)) (node (lf 88521357615247) (lf 4228341791) (lf 6510338135) (lf 3309863)) (node (lf 10847144912193109417990) (lf 47834057990151) (lf 60480052543526) (lf 1474612))) (node (node (lf 92918464454791) (lf 35737416605737) (lf 16040714383) (lf 132507192107217)) (node (lf 47832446984211) (lf 100617327796375) (lf 52232641372183) (lf 7449862207)) (node (lf 53330676293663) (lf 35738356260897) (lf 123710025097375) (lf 3350935)) (node (lf 26940786663433) (lf 1035941177416278150) (lf 132506789404873) (lf 117658348077086)))) (node (node (node (node (lf 1089541) (lf 105565330604086) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 647245) (lf 9150666052578913616040)) (node (lf 113811198713999) (lf 106114751766673) (lf 132505178595529) (lf 2023635)) (node (lf 120407194820755) (lf 16845856923) (lf 4501428942933745877018) (lf 3252619)) (node (lf 55528894275589) (lf 55530505183301) (lf 1153045214564941984) (lf 3277149))) (node (node (node (lf 11074183301) (lf 136352327729216) (lf 11074183301) (lf 11074183301)) (lf 15906349229) (lf 14027432133) (lf 1080994217999302828)) (node (lf 1543675923) (lf 12550840499) (lf 1728595) (lf 2039929)) (node (lf 414364153214615572) (lf 12685058221) (lf 123709890978005) (lf 3326231)) (node (lf 1026919682631049348) (lf 125907840311429) (lf 130307766132901) (lf 3252619))) (node (node (node (lf 11208417415) (lf 126458870415456) (lf 11208417415) (lf 11208417415)) (lf 12819226791) (lf 7449862223) (lf 131957436039342)) (node (lf 5704425477) (lf 103366241173652) (lf 46734747664404) (lf 17248919773)) (node (lf 122606218043535) (lf 4228243487) (lf 6510338079) (lf 3244331)) (node (lf 100616656707719) (lf 12027736550504854511622) (lf 131407143297191) (lf 1736788))) (node (node (lf 110510650499205) (lf 62126769446957) (lf 62127843434569) (lf 141303419314353)) (node (lf 47832446984199) (lf 1107989974220161174) (lf 51682885550102) (lf 7382745150)) (node (lf 53330676293649) (lf 35738289143856) (lf 1008928926708908190) (lf 3342661)) (node (lf 26391030824968) (lf 40136939708425) (lf 128108608430249) (lf 98967321215016)))) (node (node (node (node (lf 2483134469) (lf 123157516910646) (lf 2483134469) (lf 2483134469)) (lf 7315234853) (lf 1794253) (lf 62129722466349)) (node (lf 1187857) (lf 132504104607913) (lf 132505178595473) (lf 2056371)) (node (lf 119859250970779) (lf 4362575931) (lf 14698569883) (lf 3326211)) (node (lf 99517413531813) (lf 55531042086981) (lf 1859683) (lf 3318163))) (node (node (node (lf 1543577607) (lf 125357748158536) (lf 1543577607) (lf 1543577607)) (lf 4228259887) (lf 15906480325) (lf 62129856897071)) (node (lf 10403094675) (lf 837769598330101906) (lf 6107619411) (lf 16712122600)) (node (lf 1302559) (lf 4362592315) (lf 15101305045) (lf 3195173)) (node (lf 56628003282983) (lf 1026937276964839556) (lf 1044961022799544484) (lf 86871082516496))) (node (node (node (lf 1122313) (lf 131956697071716) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 14966989007) (lf 62129856946225)) (node (lf 117110136283269) (lf 1499191) (lf 120960574963908) (lf 140754267504860)) (node (lf 8191210140627843104910) (lf 106115691372719) (lf 52232641437727) (lf 3178801)) (node (lf 127005338427527) (lf 127008023060679) (lf 9076843046387410583718) (lf 1884262))) (node (node (lf 3020038157) (lf 62126769446929) (lf 62127843418185) (lf 9445818464107209818288)) (node (lf 118208171532435) (lf 4228358203) (lf 1108007568553951430) (lf 17248952545)) (node (lf 123708011454623) (lf 35738154827808) (lf 53332690051153) (lf 3293511)) (node (lf 1044928033423917192) (lf 40136872591368) (lf 136904835899593) (lf 117659019165736))))) (node (node (node (node (node (lf 155653) (lf 105565196386356) (lf 155653) (lf 155653)) (lf 163831125229612) (lf 114912455614601) (lf 132506789159081)) (node (lf 112159850864772) (lf 97318524493969) (lf 53331750363153) (lf 1007667)) (node (lf 118209782145159) (lf 4501284810151336230938) (lf 9076798001593970114710) (lf 141303956119745)) (node (lf 29140078370853) (lf 1153027620231151792) (lf 53332622835744) (lf 3260747))) (node (node (node (lf 9463472261) (lf 109964048269376) (lf 9463472261) (lf 9463472261)) (lf 12685025453) (lf 6241787981) (lf 132507057823917)) (node (lf 6493974569610265067656) (lf 3691421747) (lf 123709085556881) (lf 16712130791)) (node (lf 2214764557) (lf 4094074925) (lf 6510321755) (lf 3178765)) (node (lf 125905424130181) (lf 11953940565911115702276) (lf 1876069) (lf 3309933))) (node (node (node (lf 4765048839) (lf 123159530176596) (lf 4765048839) (lf 4765048839)) (lf 4228243471) (lf 1695823) (lf 13503521126143398363182)) (node (lf 14161240211) (lf 29140413874196) (lf 14295916691) (lf 2056411)) (node (lf 3468267126628559306774) (lf 4362592287) (lf 53332690034775) (lf 3211559)) (node (lf 56628540137479) (lf 47833655336967) (lf 56631493189671) (lf 125353990062096))) (node (node (lf 40134925950981) (lf 62125695688745) (lf 13893165199) (lf 62129789599792)) (node (lf 1237015) (lf 34088551858198) (lf 1761367) (lf 8255299679)) (node (lf 6509830175) (lf 864796144299262110) (lf 123710025195679) (lf 3277119)) (node (lf 1384489) (lf 127007486173319) (lf 128108608659657) (lf 100066161770526)))) (node (node (node (node (lf 1204357) (lf 125356405981236) (lf 1204357) (lf 1204357)) (lf 12483674284) (lf 1044945627757707400) (lf 8855486620552901755048)) (node (lf 113809185431687) (lf 132503030849681) (lf 101553901283135817486237712) (lf 67076786634802)) (node (lf 3959676955) (lf 12819325083) (lf 8255152219) (lf 3187075)) (node (lf 55528088969221) (lf 1153027620096835744) (lf 123709890896033) (lf 3211601))) (node (node (node (lf 10000375941) (lf 125357211287616) (lf 10000375941) (lf 10000375941)) (lf 11611185293) (lf 5167947789) (lf 15906676941)) (node (lf 7674638256168252850312) (lf 3691405331) (lf 132506252353681) (lf 16577781943)) (node (lf 6241624097) (lf 106115557138605) (lf 6510321741) (lf 3227927)) (node (lf 810742502202318980) (lf 117111478853765) (lf 55531914428452) (lf 3285391))) (node (node (node (lf 10134610055) (lf 131955757547606) (lf 10134610055) (lf 10134610055)) (lf 12819243183) (lf 6375989319) (lf 131407143362735)) (node (lf 5704425491) (lf 103915996995733) (lf 51132995510293) (lf 17249034429)) (node (lf 105014166282395) (lf 34638307647519) (lf 53332690001951) (lf 3326247)) (node (lf 100617059377319) (lf 56630687883271) (lf 56631426072614) (lf 1490998))) (node (node (lf 110510650499207) (lf 26941055115281) (lf 8781650092566125265038) (lf 132507057856721)) (node (lf 30238650327047) (lf 105015642742935) (lf 51682885648454) (lf 8188182622)) (node (lf 4362346513) (lf 35738356162593) (lf 122610245099679) (lf 3178821)) (node (lf 26391030841380) (lf 1035945575865442438) (lf 132506789404841) (lf 123155906297886)))) (node (node (node (node (lf 1409359877) (lf 109963377180726) (lf 1409359877) (lf 1409359877)) (lf 7315267629) (lf 745551) (lf 1941613)) (node (lf 96217938911367) (lf 132504104607917) (lf 114912858284177) (lf 2023603)) (node (lf 120409073901723) (lf 9224227824150620029082) (lf 16846135515) (lf 3260675)) (node (lf 10773132750418941878276) (lf 55531042054213) (lf 9445746397716005126304) (lf 3211615))) (node (node (node (lf 13221666949) (lf 116561655005256) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488437388) (lf 14832771277) (lf 1957999)) (node (lf 1812127763) (lf 12148170899) (lf 5839167571) (lf 140754200477928)) (node (lf 414364153214615564) (lf 864795044787683500) (lf 15101305051) (lf 3277083)) (node (lf 1368103) (lf 125908377182341) (lf 130307497435301) (lf 3187075))) (node (node (node (lf 13355901063) (lf 131956428636256) (lf 13355901063) (lf 13355901063)) (lf 11745419407) (lf 7449731087) (lf 131407076245678)) (node (lf 5704687637) (lf 99517749035156) (lf 50583239688212) (lf 17248919741)) (node (lf 7010483411371519295630) (lf 96111964126363120197550110) (lf 6376087639) (lf 3260715)) (node (lf 127005875314855) (lf 118211393167559) (lf 9076870068535266394310) (lf 1753174))) (node (node (lf 110512261111941) (lf 35737416572945) (lf 62128917192783) (lf 9445818464107210014928)) (node (lf 10256632915856606773254) (lf 1107986125593821334) (lf 423386199232135190) (lf 17249018097)) (node (lf 10625756967207516225552) (lf 35738289143840) (lf 1008928926440472734) (lf 3162439)) (node (lf 792726454291169416) (lf 44535120453641) (lf 136905372803301) (lf 100066832859176)))) (node (node (node (node (lf 2483200005) (lf 125356540198966) (lf 2483200005) (lf 2483200005)) (lf 7315365933) (lf 1794255) (lf 1639371844329504812)) (node (lf 26940249612297) (lf 132503030800529) (lf 123709085556937) (lf 1859795)) (node (lf 119859250946194) (lf 4094124085) (lf 16846119067) (lf 3350935)) (node (lf 95119098552453) (lf 46734412128261) (lf 6913040483) (lf 3195235))) (node (node (node (lf 2617319431) (lf 126457259802696) (lf 2617319431) (lf 2617319431)) (lf 7449485359) (lf 13758931085) (lf 7584211023)) (node (lf 12013707411) (lf 1482805) (lf 5839151123) (lf 17181909224)) (node (lf 34636831121431) (lf 35738356211759) (lf 15101305037) (lf 3227941)) (node (lf 30239321546759) (lf 1630279) (lf 1062975421309026468) (lf 92368640737296))) (node (node (node (lf 22541129293831) (lf 136354743648356) (lf 22541129293831) (lf 22541129293831)) (lf 8781505959783715618958) (lf 16040730831) (lf 62129856716849)) (node (lf 98966046916740) (lf 34638307680295) (lf 120960574963860) (lf 140754267504828)) (node (lf 8191210140627843072142) (lf 106115691372703) (lf 6376054815) (lf 3211569)) (node (lf 127005875298439) (lf 118210990497927) (lf 9076870068535266164902) (lf 1966192))) (node (node (lf 5167521805) (lf 91880723694654925561987088) (lf 44535388905489) (lf 9445818464106941382832)) (node (lf 118209782145171) (lf 4094124083) (lf 999917328870719638) (lf 17248952513)) (node (lf 123708011454609) (lf 106115691421857) (lf 53332690051105) (lf 3342663)) (node (lf 1044931881915957384) (lf 43985364631560) (lf 136904835899561) (lf 123156577386536))))) (node (node (node (node (node (lf 155655) (lf 109963242962996) (lf 155655) (lf 155655)) (lf 1433773) (lf 1044949476249747652) (lf 136904835670185)) (node (lf 112161729912964) (lf 132503030849705) (lf 62127843385361) (lf 811091)) (node (lf 819742003734659206) (lf 12819341499) (lf 1794139) (lf 141303419248833)) (node (lf 55528357437477) (lf 1153027620231151776) (lf 53332488618016) (lf 3293515))) (node (node (node (lf 10000343173) (lf 116561118134336) (lf 10000343173) (lf 10000343173)) (lf 11879686285) (lf 7315529805) (lf 16175177933)) (node (lf 7674566190327676371080) (lf 3959857203) (lf 132506252353737) (lf 16712130775)) (node (lf 4093911061) (lf 106115557187765) (lf 6241869909) (lf 3211535)) (node (lf 99517413499013) (lf 117111747322053) (lf 59930162274341) (lf 3342701))) (node (node (node (lf 10134560903) (lf 131955623329876) (lf 10134560903) (lf 10134560903)) (lf 7449600047) (lf 5436465223) (lf 132507192058063)) (node (lf 7748434236364146507923) (lf 270245118056103956) (lf 14698602707) (lf 2056379)) (node (lf 3468267126628559306766) (lf 34638576148511) (lf 6510338139) (lf 3227943)) (node (lf 10846928735012546469894) (lf 56629748359175) (lf 61029808136231) (lf 1294366))) (node (node (lf 40134926016521) (lf 35737416622097) (lf 16040845519) (lf 62129655382064)) (node (lf 30238650327059) (lf 30239925518358) (lf 52232641470487) (lf 8255299647)) (node (lf 35736342749201) (lf 1581121) (lf 123710025162959) (lf 3309887)) (node (lf 26940786663461) (lf 127008023044231) (lf 128108608659625) (lf 105563719991326)))) (node (node (node (node (lf 1204359) (lf 126455917625396) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 1044949476249747592) (lf 9150634525732254580904)) (node (lf 96217938927759) (lf 106114751766697) (lf 101553901350691461298487312) (lf 2056439)) (node (lf 6107160603) (lf 16845889723) (lf 6376087635) (lf 3195139)) (node (lf 29140078338053) (lf 1613893) (lf 1153045214564942032) (lf 3342673))) (node (node (node (lf 11074117765) (lf 126456722931776) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 7315628109) (lf 15906676909)) (node (lf 7674638256168252833928) (lf 11289668611578937106450) (lf 8855378520966094717072) (lf 16577650871)) (node (lf 6241624085) (lf 12953559221) (lf 6241820749) (lf 3277079)) (node (lf 1026915284316102788) (lf 125907571875973) (lf 59380406452260) (lf 3309935))) (node (node (node (lf 11208351879) (lf 136353804124246) (lf 11208351879) (lf 11208351879)) (lf 11879702671) (lf 7449731143) (lf 131957436235982)) (node (lf 46732801122323) (lf 103915996881045) (lf 50583239802948) (lf 16846266589)) (node (lf 88521357582479) (lf 4228309039) (lf 6510338127) (lf 3162411)) (node (lf 96218610196615) (lf 12027664488512367419398) (lf 60480052314150) (lf 1572928))) (node (node (lf 110512261111943) (lf 62125695672361) (lf 1712209) (lf 132507057856689)) (node (lf 47830836371463) (lf 855784546461073558) (lf 51682885648406) (lf 8188182590)) (node (lf 6509830161) (lf 35738221944865) (lf 122609976598687) (lf 3227973)) (node (lf 22542538801160) (lf 1646665) (lf 136904835915977) (lf 126454441230366)))) (node (node (node (node (lf 2483101701) (lf 116560447045686) (lf 2483101701) (lf 2483101701)) (lf 4094009381) (lf 181425459019852) (lf 62129722662989)) (node (lf 113811198828687) (lf 132503030833297) (lf 132506252353743) (lf 2056419)) (node (lf 102265185853586) (lf 1548349) (lf 14832853147) (lf 3293443)) (node (lf 10773348923201055662084) (lf 46734143692805) (lf 1153045214564843680) (lf 3277151))) (node (node (node (lf 13221798021) (lf 117661166649416) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 15906513101) (lf 7584211047)) (node (lf 3422740499) (lf 12550856883) (lf 6107603027) (lf 140754200477928)) (node (lf 414364152811913228) (lf 1564735) (lf 14832853205) (lf 3211553)) (node (lf 30239724216359) (lf 954875284611965060) (lf 1062977070778040516) (lf 3219847))) (node (node (node (lf 13356032135) (lf 136354475212896) (lf 13356032135) (lf 13356032135)) (lf 16040452263) (lf 4058707078566841466894) (lf 1974385)) (node (lf 46732801122309) (lf 846776247694688404) (lf 117112149942421) (lf 17248788669)) (node (lf 8191075032088930599054) (lf 106115691405495) (lf 6376087583) (lf 3309867)) (node (lf 127004935774343) (lf 127007486189767) (lf 9076870068535266394278) (lf 1835104))) (node (node (lf 110512261177481) (lf 62126769446953) (lf 53331750412305) (lf 9445818464107210014896)) (node (lf 10256777031044682629126) (lf 1107989974220062870) (lf 122609976533143) (lf 17249018081)) (node (lf 106113677910161) (lf 292768064666468384) (lf 1004422578034032798) (lf 3211591)) (node (lf 1044931881915957412) (lf 44535120437257) (lf 132506789388489) (lf 105564391079976)))) (node (node (node (node (lf 4630683653) (lf 126456051843126) (lf 4630683653) (lf 4630683653)) (lf 7315234829) (lf 14631420108) (lf 1639370194458083372)) (node (lf 44532435656713) (lf 132504104607889) (lf 132505178579145) (lf 1859763)) (node (lf 2214813717) (lf 35738221977645) (lf 9224371956933029675162) (lf 3178761)) (node (lf 125905692598437) (lf 55531042021381) (lf 194620404039779) (lf 3309923))) (node (node (node (lf 4764803079) (lf 131954818023496) (lf 4764803079) (lf 4764803079)) (lf 4228243495) (lf 15906611405) (lf 7584210991)) (node (lf 14161191059) (lf 33538661720085) (lf 12470404365078758055954) (lf 2056315)) (node (lf 52229017165847) (lf 35738356211743) (lf 14832804045) (lf 3309861)) (node (lf 56628540153895) (lf 47834058006599) (lf 1062977070777794724) (lf 98965710602256))) (node (node (node (lf 40133315338247) (lf 131956831289446) (lf 40133315338247) (lf 40133315338247)) (lf 1450033) (lf 14027448463) (lf 62129722499121)) (node (lf 116558232961156) (lf 30239992635415) (lf 117112082825364) (lf 140754267373756)) (node (lf 1318945) (lf 106115691307167) (lf 6375989279) (lf 3309873)) (node (lf 819750800968704134) (lf 127007083520135) (lf 9076870067985174806694) (lf 2031736))) (node (node (lf 3020005381) (lf 91882494582086001678942224) (lf 62128917192781) (lf 9445818463007429755056)) (node (lf 100615985488007) (lf 4228341811) (lf 1108007568553951382) (lf 17248821441)) (node (lf 105563922088080) (lf 106115691323553) (lf 53332555735073) (lf 3162443)) (node (lf 1044931881915941000) (lf 43985364615176) (lf 128108474212521) (lf 125355600674856))))) (node (node (node (node (node (lf 141838207991812) (lf 117659824472116) (lf 141838207991812) (lf 141838207991812)) (lf 1532077) (lf 936859236700815496) (lf 9150666052579048063176)) (node (lf 9961593105864873598982) (lf 106114751783057) (lf 62128917192721) (lf 811059)) (node (lf 963857191810515078) (lf 12685107355) (lf 6376104027) (lf 1157561459784024256)) (node (lf 29139809902597) (lf 9445602264933595480224) (lf 123710025212065) (lf 3342667))) (node (node (node (lf 11074084997) (lf 117660629778496) (lf 11074084997) (lf 11074084997)) (lf 15906250925) (lf 6241755205) (lf 16175177901)) (node (lf 7674638247921714299016) (lf 3557187603) (lf 123709085524113) (lf 16712130743)) (node (lf 6241394709) (lf 12953559227) (lf 53332555767885) (lf 3162391)) (node (lf 125906229502117) (lf 125907840344261) (lf 59380406698052) (lf 3211631))) (node (node (node (lf 11208302727) (lf 136353669906516) (lf 11208302727) (lf 11208302727)) (lf 4058562945784431820814) (lf 6376005711) (lf 132507192058031)) (node (lf 1220629) (lf 32988905898004) (lf 14430134419) (lf 16846119099)) (node (lf 88521357615255) (lf 4228341815) (lf 53332690001999) (lf 3260711)) (node (lf 10847144907794660253702) (lf 56630687948871) (lf 60480052543558) (lf 1376296))) (node (node (lf 9740205138888510980100) (lf 62126769446959) (lf 14966972559) (lf 132507192107241)) (node (lf 47830836371475) (lf 34088551759894) (lf 47834326425623) (lf 8255168575)) (node (lf 53328528793617) (lf 35738356260913) (lf 123710025162911) (lf 3326271)) (node (lf 22542605918217) (lf 963883583378350214) (lf 136905372803303) (lf 116558836432926)))) (node (node (node (node (lf 9798992004) (lf 131953475846196) (lf 9798992004) (lf 9798992004)) (lf 3288703013) (lf 1044949476249731208) (lf 9150666052579047833768)) (node (lf 113810124972175) (lf 132503030833321) (lf 123709085573321) (lf 2023651)) (node (lf 10404369013426501148690) (lf 12550824091) (lf 8255135771) (lf 3227907)) (node (lf 55528894341157) (lf 46734412161093) (lf 1013431976714698912) (lf 3293523))) (node (node (node (lf 13221601413) (lf 131954281152576) (lf 13221601413) (lf 13221601413)) (lf 12684992653) (lf 3984911095072614285324) (lf 15906480301)) (node (lf 1204243) (lf 12282405043) (lf 8855446076609906966672) (lf 1117028512710705334)) (node (lf 270233571573268492) (lf 12953559213) (lf 12839366271999406669900) (lf 3293463)) (node (lf 1026919682362613892) (lf 125908377247941) (lf 130307766132933) (lf 3342703))) (node (node (node (lf 13355835527) (lf 125359358771296) (lf 13355835527) (lf 13355835527)) (lf 16040468655) (lf 5302181903) (lf 131957436235950)) (node (lf 3556941829) (lf 103366241173668) (lf 50583239802900) (lf 16846266557)) (node (lf 122606352326807) (lf 4228309023) (lf 53332689936415) (lf 3195179)) (node (lf 127005338443943) (lf 12027736546106405347334) (lf 128108608413863) (lf 1638472))) (node (node (lf 92918464454789) (lf 35737416605713) (lf 53331750412361) (lf 132507057660081)) (node (lf 47832447049751) (lf 1107989974220161190) (lf 47834259308566) (lf 8188051518)) (node (lf 6510092321) (lf 292768064666468384) (lf 1008928926708973726) (lf 3293509)) (node (lf 26391030841352) (lf 44535120453701) (lf 136904835915945) (lf 131951999451166)))) (node (node (node (node (lf 4630585349) (lf 117659958689846) (lf 4630585349) (lf 4630585349)) (lf 3020201997) (lf 1695949) (lf 62129722662957)) (node (lf 927828394321764486) (lf 106114751733905) (lf 123709085573265) (lf 2056403)) (node (lf 119857371898002) (lf 35738222026805) (lf 16846151899) (lf 3318163)) (node (lf 10773348927599370608644) (lf 55530236715013) (lf 1153045214430625952) (lf 3293535))) (node (node (node (lf 1105927) (lf 123158724870216) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 14832738501) (lf 62129856897103)) (node (lf 10134659219) (lf 12282388627) (lf 5704933395) (lf 17181909238)) (node (lf 414364153214566412) (lf 35738356244535) (lf 123709890928845) (lf 3178789)) (node (lf 25841275035655) (lf 1026932878649892996) (lf 1062977070778040484) (lf 1179664))) (node (node (node (lf 7305658333200028598407) (lf 126459138850916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040583343) (lf 14027448519) (lf 62129856946257)) (node (lf 117110136283283) (lf 103366241058964) (lf 121510330671253) (lf 15906611389)) (node (lf 8191210140627843104918) (lf 106115691405471) (lf 6376054863) (lf 3326251)) (node (lf 127005875364007) (lf 113812943986823) (lf 8781695141208057757862) (lf 1867876))) (node (node (lf 900799099506311300) (lf 62125695639569) (lf 53331750395977) (lf 8892402629997261095088)) (node (lf 100615985488019) (lf 9076653868811560468630) (lf 135804653068439) (lf 17249018049)) (node (lf 123705863954577) (lf 35738289045536) (lf 1843297) (lf 3227975)) (node (lf 8560081976655523119240) (lf 43985364631620) (lf 132506789388457) (lf 109962437656616)))) (node (node (node (node (lf 4630814725) (lf 131953610063926) (lf 4630814725) (lf 4630814725)) (lf 3984766962290204639244) (lf 1679437) (lf 16175177957)) (node (lf 2951695233922430500872) (lf 8855234388183685070992) (lf 114912724066449) (lf 1728691)) (node (lf 4093911067) (lf 4362575925) (lf 1810525) (lf 3211529)) (node (lf 99517145063557) (lf 11953868503918762827780) (lf 15504023779) (lf 3342691))) (node (node (node (lf 2617434119) (lf 136352864600136) (lf 2617434119) (lf 2617434119)) (lf 3154436111) (lf 15906480269) (lf 7449927759)) (node (lf 10403111059) (lf 32988906012708) (lf 14430150867) (lf 1007707)) (node (lf 52231030448159) (lf 4362592311) (lf 1008927827197329612) (lf 3326245)) (node (lf 56627600613383) (lf 56630151028807) (lf 1892455) (lf 116557896908816))) (node (node (node (lf 40134925950983) (lf 136354877866086) (lf 40134925950983) (lf 40134925950983)) (lf 35737416622121) (lf 14966972615) (lf 62129789829200)) (node (lf 116560313360530) (lf 34638307581975) (lf 990909030104334484) (lf 137454792966332)) (node (lf 2214846481) (lf 105015911309471) (lf 105784551419033653416149022) (lf 3309875)) (node (lf 1035923583082487942) (lf 127008023109831) (lf 132506789404901) (lf 92369580261406))) (node (node (lf 9887797121270329483268) (lf 91882494649641645491191824) (lf 53331750395921) (lf 1007715)) (node (lf 118208171532423) (lf 8254906427) (lf 1108003719927611542) (lf 141303956250849)) (node (lf 123156108132496) (lf 106115557105825) (lf 53332622934096) (lf 3195211)) (node (lf 385069) (lf 114912455614661) (lf 136905372803273) (lf 126455112319016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x218e0b0833d06e5 0x13aa432c3c109d5 0xbd2433c3c70a8e 0xbc2176c2ed0d26) (w 0x12cc27642f5855e 0x21ae34084cc90d3 0xb92436c6810ddd 0xb82437c5cb0d0e)) (q (w 0x654101834d036a 0x1c2c38887370ea2 0x21c600387090e1e 0x21ce349869d0ba9) (w 0x29a43ac6350dd9 0x22e20e80850116 0x136c30f8033076d 0x130436186d909b2))) (q (q (w 0x21e605c811490ef 0x1bbc43dc68305c5 0x21fe34484ec90fb 0x220636c869709b5) (w 0x3bc441c2a305c5 0x221e25984ce910b 0x13ee27d86910a01 0x1372280c56507a6)) (q (w 0x46a444c0d90756 0x1d1a445c2b7056a 0x187c40547478f56 0x1bd4414488d901e) (w 0x1a3436c488f8dee 0xd5c1ae820a9123 0x224e2cd85c686af 0x1dfa44ac6050d75)))) (q (q (q (w 0x1a142d548978f6a 0x1f5c2fc87dc9133 0x187c2da489b8f9e 0x227e1ec85d8913b) (w 0xc062878301021d 0x13fa287c6ad05e1 0x4c16148a187b2 0x229634086ea9147)) (q (w 0xe9426c48a789d6 0x22ae25984d09153 0x1bba456c3db09f5 0x17fc35d48af867e) (w 0x22ce0cc820a9163 0x82a45ac69305a1 0xa8c16148b7851a 0x22ee00a80131173))) (q (q (w 0x8fe121823f05c1 0x165a121c2990715 0x1a9c35c48bd894a 0x230630f86e0917f) (w 0x1b6a38bc7170e5d 0x18d4331472f8d32 0x1d543cc87849187 0x1ada462c203082a)) (q (w 0x74417948c78d4a 0x232e35386b69193 0x233606b82b305a1 0x114e2278453114d) (w 0x3a467c2990705 0xcb436e48d187b6 0x235618a86dc91a7 0x1d5e101871b0ead))))) (q (q (q (q (w 0xbc246bc4bf09b5 0x1a1c2d548d9856e 0x2376362820a91b7 0x1bc2395c7b10e55) (w 0x1c6c39848df8c6a 0x2386110820a8e63 0xbb2471c6250dc1 0x1a7c27f48e58396)) (q (w 0x16262c486dc91cf 0x1bba474c6130dc1 0x187c33948eb8d7e 0x1a4434f82f291db) (w 0x23c634186ee91df 0x1632479c6c30a39 0xa8417948f58a76 0x23e634484d091ef))) (q (q (w 0x7ea3aac7550405 0x1bc247dc5f103aa 0xa6433d48fd8c66 0x189c147867c91ff) (w 0x240e43684ec9203 0x7ea482c6ad05e5 0xb1a483c6030532 0xcfc1b949098312)) (q (w 0x243615182c09217 0x16e2487c33f05c1 0x6243eb89118752 0x1b1c35049138302) (w 0x24562a484ea8d8f 0x1ae248bc6890581 0x1f1248cc5cf0d46 0x225c3d3491b82d2)))) (q (q (q (w 0x22ba48ec643082a 0x1524487891f8d06 0x248e1a183769243 0x1943db492582d2) (w 0x24a63d8870e924f 0x82a495c0070ea2 0x1e02496c3290662 0x24a620a80071252)) (q (w 0x1e02497c2a3057d 0xabc16949318f62 0x24d60ae80aa9267 0x16da49bc62b0b69) (w 0x1a1c17049398c56 0x24f615182e09277 0x1c6249fc1890b55 0xacc06247198e36))) (q (q (w 0x133434285a68e37 0x250e114820a9283 0xbd416982d106be 0x5bc2c04945855e) (w 0x1af437749478a92 0x252e0c481ea9293 0x24f24a6c2b50415 0x1b0c350494f867e)) (q (w 0x254e06984ce92a3 0x1a8c35949558a52 0x25660b187c492af 0x208a4adc1890b59) (w 0x13aa4aec82b0726 0x121c2c1495f8966 0x258e1c984cc92c3 0x1c3e388870f000d)))))) (q (q (q (q (q (w 0x1c4612882490705 0x25961618689099d 0x259e1288249070d 0x1fa62a485510fd1) (w 0x1b1a4b4c0e305cd 0x253417846c7898a 0x31c269494d83ae 0x25b615782ce92d7)) (q (w 0x253415a830d0d41 0x82a4b7c1d70416 0xcd43764971839e 0x25d624083fa92e7) (w 0x25b2495c92b0405 0x12041fb4977834e 0x1d463a8820292f3 0x16123c0c7810829))) (q (q (w 0x14a4269497b8902 0x25fe13a894a92fb 0xb424c0c03105a1 0x18b42db49838452) (w 0x261e2948580930b 0x1a4c4c5270999 0x133a384c70b0e12 0xc541c0470b8a52)) (q (w 0x263607184f09317 0xcca4c7c2b50625 0xa8c17249918462 0x26561d985b89327) (w 0xbc24cbc18903d9 0x15243fc49998542 0x130c15b86a08ff3 0x26760b185809337)))) (q (q (q (w 0x1a824cfc4bf09f9 0x1e4a187c311061e 0x13ba188c415112e 0x9cc1bc479381c6) (w 0x2686187811a912f 0x163a4d1c6851229 0xe3427049a58ace 0x26a625f84dc934f)) (q (w 0x1bba4d5c4c70d41 0x16a24d6c55b0686 0x26c616189af8d0e 0x26ce27786850b8d) (w 0x1a4c36d85b1059d 0x26d635d86b70d1a 0x1b6c34c8221059d 0x23405549b7844e))) (q (q (w 0x26ee31a86ea9373 0x42e085810d1189 0x1a8c2f386ff0d69 0x81410383628dff) (w 0x2c0048106937b 0x1c0e38188c6937f 0x25b24e0c56509f1 0x13e24c0c2af1302)) (q (w 0x13fa4e1c4c50ac2 0x1ab407d89c5898e 0xe4c44c84d0938f 0x272e07d800e9393) (w 0xb3a4aec95d09a1 0x273610382b1035a 0x273e029805505e5 0x23124e8c4610ca1))))) (q (q (q (q (w 0x172a4e9c63f0c82 0x167c2ea49d58d0a 0x27662f686b893af 0x19824edc6350b8d) (w 0x19fc2e349dd8c6a 0x278631a87da93bf 0x278e29d849b0b2d 0xd5a4f2c6130db5)) (q (w 0x279e1c2838b0526 0x16524f4c5670b29 0x17724f5c4950aca 0x27be31989ed8776) (w 0x27c627f85cf05e5 0x27ce0d980e305e5 0x27d635185e10d71 0xe224fbc5e70d75))) (q (q (w 0xa441ab49f98492 0x96a4fdc3850716 0x1a6416849fd811a 0x134428f80c70dba) (w 0xa4c10549ff899a 0xe141c5835506b2 0x280e4ea84ee9403 0x172a502c3c109e1)) (q (w 0x14e406e4a078776 0x82a504c6fd0dba 0xe342d54a0b86aa 0x9401382d6941b) (w 0x284631985d2941f 0x13ba509c61f0db5 0x92c4704a158782 0x285e02485d891c3)))) (q (q (q (w 0xb4416b82b111c1 0x156c43448e18716 0x286e34e82ce9433 0xb4a50ec48507f9) (w 0x10d42cb4a1f8d3a 0x1c6638c80069443 0x4c409b80790215 0x158427d407982be)) (q (w 0xe2412b86788217 0x1941fe415f8512 0xd644fc82ee9447 0x28960ed82f293f3) (w 0xb4a513c30506c5 0x9541774a298352 0xbd412882f29457 0x1b141058a2d855e))) (q (q (w 0x166c2e44a2f8d1a 0x28ce35582f49463 0x289e17a8a2d144d 0xb4a51ac3dd0819) (w 0x9d41b749839306 0x28e619a82ec946f 0xcd41774a3b8366 0x28fe12482ec947b)) (q (w 0xf04520c59b0b95 0x184c35e86de9487 0x28b44a28a26948b 0x1f6a4a2c2af05a2) (w 0x1032513c7b704ee 0xe22523c4a50bd2 0x372524c17906ae 0xbba525c00d0012))))))) (q (q (q (q (q (q (w 0x12143db4a4d80a2 0x294629c84da949f 0x294e19783270415 0x174a508c3bb1421) (w 0x28fc1c44a558b3e 0xd6c1764a3f86b2 0x291e1ee8a4694af 0xe8420a89310ed9)) (q (w 0xcac149838a9263 0x296634a85ba8657 0x23841c24a5b8db2 0x1a9c17a48e1865a) (w 0x23ee03688fa94bb 0x26da4ecc6a313b1 0x1aac4a649b78662 0x27ee0ba89fa929b))) (q (q (w 0x25ba229c55708a5 0x1c54003496f8d56 0x1c3638680068e2b 0x80a003c713000d) (w 0x1d3c10147138e9a 0x80e3a982028e9b 0x1052156c75f0559 0x1dfc20a474f8efa)) (q (w 0x1d7e3c184148ea7 0x10523bec7850829 0x1e3c25e44158f0e 0x1dfe3cf859c897b) (w 0x16723c1c79b0b39 0x1ecc393459d8f3a 0x1d063d987408e4f 0x1c4a3b9c7b30ee5)))) (q (q (q (w 0x1ecc3a747138f66 0x1ce63da87388e9f 0x1d32386c7b50e19 0x1ed43a9474d8f6a) (w 0x1e0e3da87828ea7 0x1d1239dc7b10e75 0x1ec43b647458f62 0x1dde3d887768edb)) (q (w 0x80a003c7ab000d 0x1eac3af42038f56 0x1dbe3cc876e8ebf 0x1e5a3bcc7990ef1) (w 0x1e6438a47858f32 0x1df63cc877c8e2b 0x1d9a25ec7990979 0x1da439f47678ed2))) (q (q (w 0x1d2e3b4874a8e7f 0xbb2390c7690e41 0x106443b4769929a 0x22e004808a8f0f) (w 0xafa3c7c1891361 0x3a3cbc18911b6 0x136c27084c30756 0xa9449547998a72)) (q (w 0xb040c3879b854e 0x26bc15f479d858e 0x1eae35585d88f3f 0x8c436e47b183a6) (w 0x10e434b87b38c62 0x14e444084db09c2 0x21de1a788848f6b 0x2216258838d09b9))))) (q (q (q (q (w 0xde24a6c34306e5 0x180c20649af863e 0xc7c4a649b1894a 0x84c21488c494bf) (w 0x2032530c5a90b56 0x1c3a531c8050782 0x13b427884bb0786 0x203c31a880c94cb)) (q (w 0x29a613c837694cf 0xabc535c19f05a5 0x1ece3d986d894db 0x169a537c4950b19) (w 0x12143324a71871a 0xa1c1488a0a94e7 0xe22505c38b070a 0x294c1438a7586b2))) (q (q (w 0xe3426f4a779416 0x29ee31986ec94f3 0x29f634a86bd0bba 0xac453fc031059d) (w 0x92c10589cd939a 0x23841c58385136e 0x12dc25a892891c3 0x2a0e24083fc9503)) (q (w 0x1a1416b81810b55 0x2a1626984cd018e 0x10f4543c22d0c61 0x1a4c36d86dd059e) (w 0x23e41604a898d1a 0x1b7411388dc9517 0x6fc49542278dc2 0x18cc33048dd8372)))) (q (q (q (w 0x238619688e0951b 0xb44018822d0359 0x1b8436e8699059e 0x2a460d981ea951f) (w 0x273615889cd05a1 0x2a4e14882870415 0x166c31a81bd0b91 0x2a5e2a288ea952b)) (q (w 0x2a66239847d0829 0x13fa54dc6990dbd 0x6f45184a9d8d2e 0x2a8613a8378953f) (w 0x1e8e3be87a30c39 0xbc2551c2ab05c5 0xabc552c10106b6 0x14842664aa78d5a))) (q (q (w 0x2aae2a285809553 0x147c47445218a42 0x1b6c21e8630955b 0x2ac634482e2955f) (w 0x2aaa559c6c50db9 0x2ad654c8aab8a46 0x212110c2210359 0xd41db443b8876)) (q (w 0x1af42a086ee956f 0x172a55dc4fd1573 0x15443784abd837a 0x101a560c34f157f) (w 0x14f44544ac387ae 0x2b1e06c84da958b 0x276a564c56b0839 0x29143754acb8b36)))))) (q (q (q (q (q (w 0xb82566c65f148b 0x6ec1724acf8d06 0x2b4e309865e95a3 0xe0256ac6c106a5) (w 0x11f42c24ad786b6 0xd243774ad98a52 0x2b6e31a865e8693 0x3a456c0ff1159)) (q (w 0x272a56ec0f901fe 0x8ec37649cb8206 0x8ec3784adf8472 0x18cc33c4ae18472) (w 0x1d3c3d0861a95c7 0x7b2573c21315cb 0x2b3c56f4ae98302 0x1d62567c239046e))) (q (q (w 0x9fe13f87598e26 0x1e22575c01d0b59 0xb82576c48b0e9e 0xf6427c4aef868e) (w 0x84c30d4af18d52 0x2bbe1548aee95e7 0x741cf87190ee1 0x2bde15782d095eb)) (q (w 0x172a4fec36113f9 0x8dc1734af98d0e 0x8e41704afb8472 0x2bfe02085ca95fb) (w 0x16a2580c32d05a9 0xcb457b4b038b36 0x2bfe01f8afe960b 0x169a583c421073d)))) (q (q (q (w 0x62c5754b098b36 0x2c2e237878095d7 0xd5a586c32d12d9 0x1a6436e4b0f8c4e) (w 0x1e92589c2d51623 0x1bba579caf30eae 0x2c5e19c8b158d82 0x169a58cc6870b4d)) (q (w 0xf642e94b1b885a 0x2c7e2cd8afe963b 0x1b62590c4bf09bd 0x11243754b238c26) (w 0x2c9e2a68583164b 0x6b2594c035001d 0x6c0f64b2b8c4e 0x2cbe1c68b20965b))) (q (q (w 0xbd2450c4bf1141 0xcd43774b318d5a 0x2cd607184fa9667 0x13ea59bc10105ed) (w 0x2cee0718b398a82 0x250259ec1810b59 0x2ce259fc421084a 0x2d060718b398776)) (q (w 0x1bb23d4c7a90c85 0x18cc4b94b438d82 0x19141ef846a92e7 0x2d162b6808f0932) (w 0x2d1e07181b305ed 0x19f25a4c7af0c85 0x1d525a5c387161e 0x17525a6c25f04d2))))) (q (q (q (q (w 0xe0a5a7c64703ae 0x40c27f4b5186b6 0x23125a9c6ad07b6 0x12d42664b55962e) (w 0x247e48f82e296af 0x2d6614e8175070d 0x2d2a5adc34705c5 0x1bec14e84a902ea)) (q (w 0x2a7c22685ca9697 0x2bc25aec1bd0b36 0x18cc3754af1897e 0x2d861dd84fa96bf) (w 0x9541054b6381c6 0x1a5436285d90ba6 0x2d9637086dd0c4e 0x136c26e8437076d))) (q (q (w 0x2da600580d716cf 0x2bb25b5c6c50db5 0x189c36d4b6d8892 0x10725b7c20b125a) (w 0x2dc626d84dd086e 0x1df2503ca070a05 0x1e025b9c54d0a8a 0x2aa25bac54d0a8a)) (q (w 0xa241054aa9896a 0x1a6c2ec4b778526 0xf4c20e4b798a06 0x2df621085a696f7) (w 0x22225bfc0d7001d 0xcfc48f4b81897e 0x1ac254840c923f 0x103401484049707)))) (q (q (q (w 0x2e1e1dc8404970b 0x2afa5c4c33f06ed 0x35c26e4abf8686 0x29fe53f82d09717) (w 0x19824b4c96909f5 0x2e362d48a3103ca 0x2e3e1ed810309f5 0x2a25c8c4c7001d)) (q (w 0x135c16a4b93811a 0x29fc59582ce972b 0x2cae34686930db6 0x2e362cd86351719) (w 0xf325cbc439076d 0x7041704b998086 0xb925cec33b1737 0x11142e34b9f8386))) (q (q (w 0x153c2c14ba18892 0x2e8e0e582ee8a9f 0x3ca5d2c3a90359 0x1aea5d3c0070e5a) (w 0x160a5d4c5ff0e02 0x3c40e34bab8906 0x2ac0118084975b 0x5bc4c34baf8152)) (q (w 0x2ece24785949763 0x1bd435b4bb58ad2 0x16262c38588976f 0x2eda5dcc6f90db1) (w 0x14e42704bbb8d4e 0x2efe30f86d8977b 0xc9c5298b7714e9 0x1aac5124a019402)))))))) (q (q (q (q (q (q (q (w 0x2f0628f8590944b 0x285a5e1ca3b0dd9 0x1a042764a17808e 0x2f1e30985a6978b) (w 0x160a500c6fb1401 0x1bdc35b4bc98902 0x2f3637986b69797 0xfa25e7c5f90d71)) (q (w 0x134a5e8c4fd08be 0x3bc4344bd38726 0x2cae5958a8897ab 0xe825d2c3ab1749) (w 0x1b7a5ebc7090ed6 0x1b044624bd98c5a 0x1bc4377844d0c7a 0x130426f4bdb89d6))) (q (q (w 0x2f7e4ea886497bb 0x188e31181a70b6d 0x2f862e989190ba9 0x152e0b4854b0b05) (w 0x1ad25f1c59f0b6d 0x2ca426f4be58be6 0x28ae12b8a2a97cf 0x2fa607b80fd001d)) (q (w 0x13825f5c4bf09fd 0x293452e4ba5974a 0x2f92526c2af0d4e 0x1440ef4bed8de6) (w 0x2fc60d982ec97df 0x1a8c2f0859f17c1 0x1a8c2f086b497c3 0x2fd637b88c697e7)))) (q (q (q (w 0x11525fbc63b0dd5 0x114e31d83bd08a6 0x115630f889117d9 0x1362448c3d90809) (w 0xe4c2d54bf9897e 0x5d4549838097f7 0x2ffe1d484d897fb 0x1b82600cba505a5)) (q (w 0x129433e4c038a72 0x29de0bd8a76980b 0x133a603c10317d5 0x1a82286c5070a1a) (w 0xcfc1714c098b3e 0x136401984da9817 0xb441598b28981b 0x56a607c4df05ae))) (q (q (w 0x59c4b04c1184b2 0x22ae06988aa82cf 0x242a609c4a50b19 0x305e18f8c1582de) (w 0x306637c84ab0b25 0xb5a60dc3d50ba5 0x123c2c74c1d8342 0x11b41fb4c1f8aca)) (q (w 0x308e06982c09843 0x1342612c6a909fd 0x16cc26f4c2781a6 0x30ae1d484dc9853) (w 0x18945c3cb85170d 0x16f2616cc05094a 0x125c2ca4c2f8752 0x13f422f84fe8b2b))))) (q (q (q (q (w 0x30ce35284fc9863 0x137261ac5ed12ad 0xdda61bc4db086e 0x14c27e4c3984e6) (w 0x10e43184c3b89f2 0x3fc1f084fa987b 0x310635286b8987f 0x310e35284bf1875)) (q (w 0x174c0ec84650ca1 0x3fc2814c458bb2 0x312630f85b6988f 0x1632625c5f30d75) (w 0xeda626c46d0a82 0x2482627c61f0c4a 0xc7c1604921837a 0x314e25f8ac498a3))) (q (q (w 0x46a62ac3e10a05 0x160262bc6c50a36 0xdda62cc51f02ba 0x1a5c61d4c5b82d6) (w 0x28843704c5d8d1a 0x317e18f890c9443 0x19f2630c5671159 0xea42704c638532)) (q (w 0x2dae30f8b6a98cb 0x163a633c59f0b71 0x15844794c698ad2 0x31ae0b0837691e7) (w 0x1bf4469433d867a 0x31be19f837098db 0x1b62638cc3b001d 0x10d426c8c738d2e)))) (q (q (q (w 0xa8c6054c758862 0x17be2f786b898ef 0x55a63cc2750cc5 0x1bcc4584c7b866a) (w 0x17d41d4840498fb 0x19d263fc3d30922 0x5bc4d74c818c92 0x32160f1860c9907)) (q (w 0x101a643c16f06e5 0xea45fc4c8988b2 0x323626284fc9917 0x194a647c69b0b69) (w 0x184c3324c91849e 0x1be44604c938dbe 0x325e35682f6992b 0xbc235ac6f30d69))) (q (q (w 0x14e426c4c998d3e 0x32760e982f29937 0x297a64fc4190ae1 0x179c35a4a5f82c2) (w 0x328e3a281c89943 0x101a652c1a11265 0x10e41dc4ca780e2 0x2e42654c405170a)) (q (w 0x1aa427d84fd07ca 0x32ae12786509723 0x32b60d082b1059d 0x7ea45bc281116d) (w 0xbba657c1cf050a 0x1241f54cb18d56 0x32ce202840f08c2 0x32d601984d70771)))))) (q (q (q (q (q (w 0x32de21685070829 0x2312450c6a91141 0x6aa65cc347069a 0x9040e24cbb806a) (w 0x1ec265ec5c70b96 0x35c38d4cbf8b3e 0x1314479471b8986 0x2f6410548f38a66)) (q (w 0x33061b0835f125a 0x1072185c30b0235 0x7ca661c48f0936 0xb02011c02d0046) (w 0x7c5d3479b8f36 0xb0416382a3054e 0x179465f4cc58996 0x1a6c29b88a8997f))) (q (q (w 0x3c456881949153 0x1d543a887150e76 0xb9402184ee998f 0x11141e74cc981e2) (w 0x333618f83729997 0x29aa667c6a71795 0x40c4644a6b81b2 0x67c01281f89193)) (q (w 0x283650684de99a3 0x16a24ebc1d713ad 0x14a44ce4cd38c26 0x229645284ec99ab) (w 0x1b6a66bc69f05a5 0x261266cc53b0c62 0x12fc6154cdb834e 0x337e3988a9899bb)))) (q (q (q (w 0x338630983150dbd 0xed258ec59f1639 0x15044dd4ce38872 0xc961928cac99cb) (w 0x339e2ea846107cd 0x1ec2674c3a909bd 0xf742ec4ce799ce 0x1d9c20a4ceb83aa)) (q (w 0x33be18a88e899db 0x137a678c5490afd 0x4ac2bf4cf38d2e 0xa0e14189b899eb) (w 0x24524dcc4590b2d 0x2c9e59384450d02 0x160a4ebc6ab13ad 0x27bc4524cf788da))) (q (q (w 0xbbc071869d09e2 0x27be2a486ab05da 0x2ab267cc31f058d 0xd41da4aad862a) (w 0x1894250867c99f7 0x288629d8a2099fb 0x160267fc4bf14a1 0x32d2680c12d024a)) (q (w 0x12fc6194cb5886e 0x31d62198c749867 0x1152603c6ad180d 0x1ab446444558de6) (w 0x32be2f58cae9193 0x29da3c3c5350f0d 0x1a3453e4a778dfa 0x27c635589f094fb))))) (q (q (q (q (w 0x3002229c55708a5 0x1be46164c019306 0x37c00580e0985b 0x15bc20d857281bf) (w 0x175c34785da81c3 0x15ce2618b688adf 0x114a2ebc423167d 0x2dc4e2445388e2)) (q (w 0x27160c488b88bb7 0x24fa59fc1991619 0x1a5c614493f8b36 0x2da636e86e11626) (w 0x256a493c9270f9d 0x2ab63cb8963155a 0xbe40588aff1255 0x7ac16182bf0472))) (q (q (w 0x6f4151893d05ca 0x7ac10882be9853 0x228c0de82a31852 0x64416148a38546) (w 0x189c14a867c9853 0x34162d086a09a07 0x165a683c4390dc1 0x10dc67d4d09894e)) (q (w 0x11542da85b71a17 0x24ec2e444558c3e 0x343611d82391277 0x166c687c3c10b8d) (w 0x344e2588a789a23 0x1b8268ac4eb07ee 0x133a68bc6270662 0x18542d34d198d0a)))) (q (q (q (w 0x2dfa68dc6850722 0xaac1724d1d81b2 0x111c1fd4d1f81d2 0x65a690c3bd12be) (w 0x58c5e44d23841e 0x156c1a789029a4b 0x5b43dc4d2781de 0x26e42c847b982c6)) (q (w 0x8dc12086629373 0x34ae3408bf69a53 0x197c33182130f45 0xb8401f80f49a5b) (w 0x12427d4d2f85c6 0x185c4624d31808a 0x34ce2d585a90852 0x270e35483d91385))) (q (q (w 0x1baa653c3ab194d 0x1bb269ac6bf0aa6 0x1dec1e74d3790f6 0x154c2ab88c49a73) (w 0x1ecc31686d89a77 0x34fe34d84de9a7b 0x35062c184230b01 0x2f326a1c6a50d69)) (q (w 0x1bcc4224d458d4a 0x1c543a481c69a8f 0x2c762f18b1c9a93 0x352e1a1816906e5) (w 0x3536576826f1189 0x17526a7c0ed09d9 0x35462cf81d30bca 0x82a6a9c0750f6d))))))) (q (q (q (q (q (q (w 0x1a6436282f30396 0x18d42e44d558d1a 0x1c2438e4d578b36 0x1d443a281c49ab3) (w 0x35762ab86f09ab7 0x2d326afc4810cc5 0x35861b98379066e 0xb3c50782b3001d)) (q (w 0xb9434385c89ac7 0x1ab407d84fc9acb 0x187c33e4d67898e 0x341e21b8d069ad3) (w 0x1b6c37086c30a7d 0x35b60c482c29ad7 0x35be0fd802703e9 0x1f3a6b8c6990db1))) (q (q (w 0x15ba527c7db149e 0x146408d4d7392e2 0xaf42d640c38186 0x13aa28cc39309a2) (w 0xcca6bac557077a 0xafa6bbc2050412 0xf942ec4d79831e 0x35f611d86429af7)) (q (w 0x24a2611c31f1845 0x1aac64e4d7f871e 0x2f363538bcc993b 0x13846c0c025080d) (w 0x6244b24d838756 0x361e0d985d49b0b 0xf9a6c4c6ab1aa1 0x273c2ee4d8b8092)))) (q (q (q (w 0x1e043bb83ce9b1b 0x311e1f28c469b1f 0x24f26c8c4b312a5 0x18d46af4d93837a) (w 0x365e07889289b2b 0x312a6ccc4870b09 0x14a42c24d9b8e02 0x2f3e3528bce9b3b)) (q (w 0x1aea5b0cb610b99 0x2fbc1784d9f8bf2 0x5ec2cb4bef85de 0x368e028815a9b43) (w 0x36960ac80bf0235 0x263269cc7191a71 0x17744c6c2f70776 0xcc1da4da78d56))) (q (q (w 0x16dc65d85b49b53 0x36b6373868a9b57 0x13b26d7c0c71219 0x147c2c24db181d2) (w 0x36d60b089229b67 0x36de01980b9001d 0x1e026dcc51f0b01 0x36ee38785250a5a)) (q (w 0xdc26dec8f105c1 0x12fc64d4dbf863e 0x14e425f8c0c9b83 0x371647784fc9b87) (w 0x64a6e3c4e905cd 0x86c2d441938036 0x9144624dc9842a 0x373643688649b97))))) (q (q (q (q (w 0x243a6e7c1bd1295 0x1dea57cc1bd15f2 0xe4c49f4dd18e32 0x37560c381f09ba7) (w 0x19a5efc3c117bd 0x3c45014d599ab2 0x1cec3a84a038796 0x38c51c886c9baf)) (q (w 0x376634982ce9473 0x36fa6e2c6ad1b89 0x371c6de4dbf866a 0x371e0de833f15f2) (w 0x2f226edc05507d1 0x6041634ddd8a92 0x37861e08aca9bbf 0x378e43286851a1d))) (q (q (w 0x2312678c48119e1 0xafa6f2c6170c2a 0x12c42674de78312 0x13e02783e89bd3) (w 0x6aa6f5c39309a1 0x18fc3754ded8062 0x1c545a64def8a9a 0x61413481f09be3)) (q (w 0x62c1ce85aa9be7 0x6fc1e58a409beb 0x37e619c8b429bef 0x37ee2228d2b09d5) (w 0x37f6223863b0cc5 0x37fe3a881bb0e1d 0x1d42700c27506e1 0x14c1f34e038c7a)))) (q (q (q (w 0x381e13883709c0b 0x382633182130cbd 0x382e36082a50605 0x1612706c39107ed) (w 0x1d343a14e0f8a4e 0xce43aa4e11838e 0xd6c1c44e138682 0x385e4ef88749c2b)) (q (w 0x38662ad80ef123d 0xbda70dc31f18dd 0x60c3ce4e1d8d56 0x49c1b94e1f858e) (w 0x388e22684149c43 0x1722712c1b30b99 0x18d44dd8e278cfe 0x38ae22488c49c53))) (q (q (w 0x331a445c88b05e1 0x2ad42c14cc7830e 0x38b60de8bde956b 0x160a717c1271219) (w 0x9142e44e3182c6 0x79415f4e33847a 0x1cb271ac371127a 0x364a71bcd2f000e)) (q (w 0xe542694e39867e 0x38f610d86649c77 0x6242cd88a303d9 0x38fe240857e9147) (w 0x2262720c3931509 0x5c461c48998726 0x308c34489549c87 0x391e06a870e9c8b)))))) (q (q (q (q (q (w 0x39261bb812b06e1 0xf3c01e804303dd 0x1dd429287529c97 0x393625984eb1c96) (w 0x1e2424486e918b5 0x1124726850d0e9e 0x109c13a86610cca 0x316e25984cf09a2)) (q (w 0x39361bc83211c25 0x19842eb86171a75 0xce41a086e90cc6 0xddc09283709c9f) (w 0x1c62729c2751ca3 0xbec1b84e5581e2 0x133272bc2ad05fa 0xdda58dc3991636))) (q (q (w 0x332c2754e4d9c9a 0x155c6be8b429cb3 0x39763a88e5b9c26 0x396e5a682751cb5) (w 0x397e0de8d1f1251 0x72217ec2fd0559 0x39860f681f1046e 0x2c14586803101b9)) (q (w 0x399602181ec9cc7 0x399e19686fd151d 0x39a60cb82010559 0x39ae36f86bd0dd5) (w 0x35a62fa86f91ad1 0x65c0f781ff0391 0x1faa736ce611a46 0xcb456b838b0dfa)))) (q (q (q (w 0x39c63a58e609cdf 0x7b436085c50dd9 0x348c5a6836b1ce7 0x1b9c1b84e758e7a) (w 0x170c0cb868b042a 0x39d40f781f11cae 0x112c38a8d390e7a 0x170417d868a832f)) (q (w 0x384c3608b4306e6 0x1bb217dc269169a 0x1cf47364e57867e 0x39d638687150e86) (w 0x39de20a838f1a71 0xcfc6e382e70376 0x12cc277844b0aa6 0x7b469181ee9cf3))) (q (q (w 0x5c1f88bd69cf7 0x39fe5a68e4c9cfb 0x62467c4e81962e 0x3a0e2e286f099f3) (w 0x396a742c5c51cc1 0x1d2c7424e5b84d2 0x3a160f684151a5a 0x3a1e18e818f058d)) (q (w 0x1bbc378850b1c45 0xbda711c7151c26 0xe1c346822712ce 0x384a744c6fd0dba) (w 0x4ac03383711be6 0x1c845a68e8102d6 0x3a2e58b84150efa 0x184c37c8c5b0fb5))))) (q (q (q (q (w 0x133c28f8e6b0dba 0x1f5425984d10726 0x387262dc6eb0d7a 0x24b43e581d7055e) (w 0x1f6419a8c5b067e 0x3a2c22683c71aba 0x104267842701c6 0xe4c1ce886909d6)) (q (w 0x1f243e684b309a2 0x316e25984cf0a4a 0x28c26aecbd50f89 0x12942024e1d83ca) (w 0xaa43aa4e8b8bd2 0x2a7c34581850c82 0x1f52746c59b1606 0x168c747c7c91cce))) (q (q (w 0x12cc267851f18b6 0xf3c2e0868a98b7 0x104e209850b1a6a 0x3a04736816b00cd) (w 0x1c842098931078e 0x1dbc3a087730e7e 0xe8405a876b0ee2 0x13ac020842717ae)) (q (w 0x39ec39f877e8827 0x177405a81b30d16 0x34d44d68633174e 0x1d1473645c18a16) (w 0x17043a787810e6e 0xf043ec859f0d56 0x1f2c20983bd07e2 0x13ac02083bb084e)))) (q (q (q (w 0x34843c044138fae 0x1c3c73e8bd70a16 0x109c20980e9115e 0x21a425984eb0082) (w 0x187c2fa867c8827 0x1f6c2538d688a17 0x97413982750f6e 0x5c00f87cf03e2)) (q (w 0x1f5c3ea8413072a 0x104e25984cf09a2 0x259c3e581791ab9 0x18cc19a85dd05ea) (w 0x26ec37586ef0fb2 0x230431687db0416 0x1a5435e86c50dc2 0xcb463686fd0d1a))) (q (q (w 0x170625984eb0776 0x1f24434851f01c6 0x1f5420987cd0fae 0x15ba209c4b3099e) (w 0xb74345474191fa 0x170c738877e8ee3 0xef449448fd83da 0x9dc2444967872a)) (q (w 0x2f6a690c1f11d0a 0x1bf41c54d5d84da 0x316c2094d69865a 0x316e38c8e228827) (w 0x388e1e381b91189 0x104a651cca30ea1 0x104e25984cf0a52 0x28ee7148a3b11bd))))))))) (q (q (q (q (q (q (q (q (w 0xbc2738c1db0bb1 0x3a1634686bd1666 0x3a461aa83590415 0x184c59e4e9385e2) (w 0x36ea589c6e11626 0x4c5964b3d81a2 0x4c00d81f0965b 0x1bc42268b3c9b77)) (q (w 0x13ac02080b1067e 0x3a0a74ac8690966 0x1d140798e610686 0x9a45a687510e2e) (w 0x6c6dd81ed04be 0x1c5e02080b10026 0x2e9c093812d1299 0x1f3458b8e950e2e))) (q (q (w 0x13ac02084130162 0x398238bc8690966 0x113432f4e838e86 0x214c59e8613088a) (w 0x1a6437e86fb0dbe 0x31c19682d113fe 0x12cc27584cb0a3e 0x1c5c05884eb0082)) (q (w 0xaec20984b310d2 0x58463780f28e2f 0x2c5c7408b4d024a 0x3a324ffc0b10f9a) (w 0x169469c84150d7e 0x39ec0f689630732 0x1c5439e8719099a 0x6f44758e769d03)))) (q (q (q (w 0x27fa746c2df1cef 0x2c438a870d0e52 0x10438b84cd003a 0x104c43484b309d6) (w 0x2c143e549ff8576 0x38c2e08e8e9d2b 0x1f544ff82bb10d2 0x98613087508b83)) (q (w 0xb841f880670552 0x1c7c38784cd1d02 0xd5c1068e770e1a 0x133412e8387066a) (w 0x46c63d471f8e32 0xa8415882b305c2 0x3a340f5818105aa 0x107422185690e3e))) (q (q (w 0x5e42e0853b0a66 0x38c3ea87c50dfa 0x1c5c266801d0e32 0x2c425984eb0082) (w 0x3a545ea832d10d2 0xaec20980c713fe 0x259c16f88ea8b83 0x1cf41c9838f1cf6)) (q (w 0x12cc27580410e2a 0xc74163471790d2 0xd9c478471f8306 0x7c16182c703e2) (w 0xa9c6114367802e 0x109c38f836718b6 0x12cc275804109a2 0x1d424ffc7c910d2))))) (q (q (q (q (w 0xaf418e81eb0482 0x2d341a183710de2 0x3343878715174e 0x27fc26742bd81aa) (w 0x12cc2758041057a 0xaf658b87c910d2 0x1d445a6831d18dd 0x13424ffc70f0e2a)) (q (w 0x6d44ff80d506ce 0x2c5c15e80e9129e 0x1042e087c90f9a 0xaf643484b309d6) (w 0xd9e0c18211058d 0x1d421a4c6c10691 0x10521b3c36715c2 0x1bc4377844d0d7e))) (q (q (w 0x1a1c6e48e7c93ff 0x60c16182c703e2 0xd9c4ff83510ea2 0x34d449843678692) (w 0x316e1e083c70c6a 0x21c44b3834711d5 0x22e40c4818317ae 0x13ac02082a301d2)) (q (w 0x133c268842710d2 0x26ec7304c7b8966 0x741c98e749cef 0x12942fa84049ceb) (w 0x13ac1f887169cfb 0x17043e447178966 0x1c3c1b38ba68b83 0x21a427580410e32)))) (q (q (q (w 0x12cc26784d1084e 0x5e45888e8886cf 0xb043e2831506b6 0x1bf407182a701ce) (w 0x1f6c3a18e769623 0x84411b8c950e9a 0x1f5c34182a5062a 0xb0c16381f103da)) (q (w 0xd9c0c3839d002e 0x13ac02087cb1622 0x133c28f84d110d2 0x61c63d43678966) (w 0xd9e06983671172 0x2c461f883c11cc1 0x2860f880a11ab1 0x2c52556c3931559))) (q (q (w 0x60c4384c7b868e 0xa741c34e778546 0x17041b382bc9d03 0xd9e31685ba857b) (w 0x1f522e0c1891ced 0x58c5d342bd857a 0x346058898701a2 0x34273bce950f91)) (q (w 0x21a425984eb0082 0x332c54a848a81a3 0x1c5c222842117ae 0x1e34266857f02da) (w 0x1c6429489870ef6 0x2c425984eb0082 0x35f2222c0d110d2 0x1d5c3be826d0f5a)))))) (q (q (q (q (q (w 0x1bbc4ff844d0d82 0xb7c0de85270de2 0x7b42668aa915c2 0x4c00e801b1b76) (w 0x21a420980d1088a 0x34615e84b309d6 0x104e36082f90ddd 0xaf4259895501a1)) (q (w 0xaf62ce868a81a3 0x111613682630ea1 0x16f2130c26b04c1 0x7b2135c61f0bea) (w 0x1d4413082371ab2 0x113c0a2448b8e1e 0x4860938121167a 0x20bc4158e7d1045))) (q (q (w 0xfc473a41459052 0xbfc345444f8782 0x5cc09942ff85c2 0x208c135882e8a4f) (w 0x1e361528b4c8e2f 0x230418a8ddf14b5 0xf0c4b34d7d8c3e 0xf47324967871e)) (q (w 0xfc01c81ec9bbf 0xdc26efcddf09de 0x384c18f8c230f1a 0x134438f84270efa) (w 0x154c25980d3099e 0x20a23c6c0d10aae 0x1992732c6f90df6 0x39d654c84150852)))) (q (q (q (w 0x164273ec05f07f5 0x15043ea87c502f2 0x3a263e6855b0a92 0x3a360c18323058d) (w 0x3a243e686fd0fa9 0x1e3425984cf0a3e 0x1e3606980d10a92 0x34e2744c2a70e31)) (q (w 0x1732747c2e5037a 0x3a5e0de8d930dd2 0x20aa747c4e91d1d 0x3cc27747178e2e) (w 0xf0c02f83f89d33 0x3a760de85cc9d37 0x13bc50a83f11cd9 0xe8438c80b51d3f))) (q (q (w 0x1d247398e609d43 0x1ca42ad8e990efa 0x5c15682fd0ea6 0x1dac7508003003e) (w 0x1d3c20a873d0e92 0x1344213850d0efa 0x3982156c4b3099e 0x1cb400f80170e8e)) (q (w 0x171c05a80f3174e 0x112c228855909de 0x12cc2688687055a 0xbf639e8e68855b) (w 0xe8422584471cf9 0x377c17e876f0efa 0x109c15680050002 0x12cc26784d10a1a))))) (q (q (q (q (w 0x20a45868808855b 0x152406842fd9032 0x1e3415680d08ab3 0x35dc3628942855b) (w 0x223437086d914b6 0x2c443c947479016 0x2efc52d8181145e 0x1e4e1c6861f1a2e)) (q (w 0x1f5c3e5851f0fb6 0xd941c6851f0e8e 0x250e0b58e4c8e8f 0x250a588c6f90fb5) (w 0x1d1c498494384e6 0x1d1e213877d0e92 0x2d342e28e131685 0x7c40f684ef04d2))) (q (q (w 0x7c00b80f31cc2 0x1f526bbc7490006 0x35dc3c687471622 0x156c3be87530e52) (w 0x109c06885570966 0x1b8c31a82bc8e8f 0x1e8c10c81f0857b 0xaf463c866107ea)) (q (w 0x24c43a3877d04ea 0x1df43a987291aee 0x1434156855b0aae 0x133c268842701a2) (w 0x1dbc39e47478966 0xfc1fd8e7b0742 0x112c22384ef0072 0xfc277476f8002)))) (q (q (q (w 0x1cf41e1805f1cf6 0x43b7877d1262 0x20ac3c9882e8edf 0xcb464a47939cc6) (w 0x206c40c881f1022 0x214c37e882e9623 0x2c443c988539cca 0x1fc09747938f92)) (q (w 0x1bb41a9820105f2 0x5cc0dc80b30cfe 0x39b473d84ef0b8e 0x34b41fa83ef090a) (w 0x24c40578793057a 0x1d2439e84c90e32 0x1c8c39a877d0eca 0x10543a9855b0e9e))) (q (q (w 0x133c28f84270ede 0x1fe25984d10a1a 0x1a2c35e8c6d0fa9 0x348447e81450f92) (w 0x5c07984ef0776 0x1fc001801f072a 0x156c3c58729071a 0x147c213876f0ea6)) (q (w 0x12cc268850d099e 0x133c213876f0e8e 0x1e3415684d10a1a 0x3442ab84b301a2) (w 0x3a7a03fc0d10a92 0x516058873d0e92 0x12cc5d3844f09dd 0x1dbc3be8145003a))))))) (q (q (q (q (q (q (w 0x516259801d071e 0x7c2156c6950b69 0x19c1e7819705f6 0x1c743ba894309de) (w 0x1c243868715174e 0xb4c06581811bbe 0xabc2ab855b018e 0x155c00e81450966)) (q (w 0x5163e5855b0aa6 0x377c0cbc0cb1679 0x31c25982d30302 0x1f2c25984cd055e) (w 0xfd674d819685f7 0x1f242ab814505f5 0x1f2474a87cc828b 0x3440a280c705f7))) (q (q (w 0x16d203fc07f0f1a 0x3a455141458bbe 0x5c72d81f0889f 0x10543d68719003e) (w 0x113c2ab876f0efa 0x113a38ec33f1b8e 0x20ba391c2ab1b5a 0x234c36c882b0c3e)) (q (w 0xf3c16e84ee8e8f 0x7c1ca801703da 0x1674391868b0e32 0x7b23c9c5570966) (w 0x347c38c801f002e 0x1d1e429874691fb 0x7c00b81f104da 0x1af436087191a76)))) (q (q (q (w 0x6f42ce87930e46 0x10543ba88fd036a 0x12cc3b7877d0ea6 0x14343e4871d0aae) (w 0x133c26884270a3e 0x259c69c40178966 0x4c1fe450d803a 0x1dbe01e8e7a8e3b)) (q (w 0x1dbc27747938376 0x1ce438680f10376 0x1dbe31681aa8e73 0x1c62429c38f079d) (w 0x113c73c82e70376 0x9a472e4aa3867e 0x1c3c38a8e5104be 0x1e9c55180f11ca6))) (q (q (w 0x113c259801d0e72 0x3882588cdc7067e 0x2c442668d21825a 0x1fc00b84b3067e) (w 0x512588c0d10f1a 0x223440781458b3e 0x9fa406c80b101a 0x1cec57d8261041e)) (q (w 0x377c3c98e4b0552 0x1dd428689671992 0x223600e84b30e72 0x16743bc88530ef9) (w 0x12cc44680050e46 0x1c8e27485570aa6 0xaa4429c73b0889 0x1dd466487931c96))))) (q (q (q (q (w 0x1ce42868967111b 0x154c065801d0966 0x143600b87230aae 0x13bc07880b11679) (w 0x3442ab878d002e 0x12cc0f1807f099a 0x1b04154868a8e47 0x1dd43bc87550f06)) (q (w 0x36ec1e78afb04da 0x223469c4b3d8002 0x34da446cb3d0e72 0x1af4321868b05b6) (w 0x1de43a387830f5a 0xf3c0f68afb0eea 0x4009801b1b76 0x2bec107875085b7))) (q (q (w 0x1e4c72582a90e76 0x34e43ba8cc91bbe 0xfd444682db0e72 0x12cc266851f0aae) (w 0x5c588872309d2 0x78c068878d00fe 0x1fc3c680170196 0x1e343e481e301a2)) (q (w 0xaa422242db83c6 0xaf632f8665057a 0x35640f48aef04c1 0x84429341e98e1e) (w 0x1b04180848b04c2 0x7a473d82dd0d16 0x1c399870f1a46 0x87a130c7090e6e)))) (q (q (q (w 0x21c3aa80a1024a 0x1b9c17081b503ce 0x28638a868b0d82 0x7ac0c08b010e2d) (w 0x5ca0f3c2a105ba 0x8540438133013e 0x7c40f78871036a 0x1a2c05086c10602)) (q (w 0x10ac15e826103ce 0x1054210838f0852 0x1c64265838d018e 0x1c39987150e1e) (w 0xaf2043c01d0162 0x203420a84210852 0x1c9439a877f010e 0x1ce438c870f0e2a))) (q (q (w 0x143427780b101e2 0x12cc16d838d003a 0x1e3403f855b002e 0x3442ab85531622) (w 0x1ba474e408783c6 0xb541508e8f05c2 0x7ac0c08717065a 0xe3c21481e9057a)) (q (w 0x2c4425984150842 0xe342ab8553018e 0x39ec38a870f11fa 0x347c50187090e6e) (w 0x5c00e8087037a 0x78c03f80d10f1a 0x27e0f1878d0f92 0x27c050c1970999)))))) (q (q (q (q (q (w 0x155c04381bd1406 0x1e3406884b3002e 0xbfa00bc1e300fe 0x152400b407f8552) (w 0x156200bc1e301a2 0x2c45d3408783c6 0x4ce1e784ee813f 0x79e3ea81790f89)) (q (w 0xbb20f4c25d0701 0x9d4332421f81fa 0xaf619d875484c3 0xbea16dc5531b1d) (w 0x133c06381e30f1a 0x397c09942ff8966 0xb6a099c00501d2 0x347c27781bd0896))) (q (q (w 0xb6e259800501d2 0xb9c0c2834d1a75 0x33240dd8ddf0552 0x155c3c0870f01e2) (w 0xe741cc82db0aa6 0x12cc17f8963099a 0xb6e00b81e301a2 0xbf473780310441)) (q (w 0x79c74a8e671032 0x15242ad87cd0f92 0x168c0f180d10f1a 0x88616d851f002e) (w 0xb3a17ec19709a1 0x33246ef82a10302 0xe4c099870e85ff 0xbfc0cb84d1073a)))) (q (q (q (w 0x12cc29687810eee 0x5c11082db0a0e 0xcb40f180d10aae 0x1f340f1878d0f92) (w 0xa2c32389fc8267 0x98449687db03ae 0x6042d287d905ae 0x12243db8ddf1bee)) (q (w 0x1f1406589430e1e 0x156c1ce87c90f96 0x1d3c3c4877d0f02 0x154c26683990aae) (w 0x4cc4b184cf018e 0x1e3404380170966 0x39220cbc1e301a2 0x30643ed82751c9e))) (q (q (w 0x1df44a187b702ee 0x15043ea87c50a5a 0x141c28f8087002e 0x3442ab855b032e) (w 0x1e52043c13303c6 0x365c55141978406 0x154c00b839d0732 0xcfc22780d10aae)) (q (w 0x5e04381e30266 0x3462668d2109a1 0x4cc043833f002e 0x21e3e380178966) (w 0x3322099c5f10809 0xcac52442218546 0x22da16dc7050532 0x1b1466c42ff864e))))) (q (q (q (q (w 0x26dc45b8227064a 0xcb46b482430502 0xe141aa88b68487 0x22dc53a42818716) (w 0xc06140832714a6 0x319a195caff1979 0x170c0e343f58bca 0xc5c18e87548857)) (q (w 0x122e1e184ee8897 0x3012286c0d30f91 0x180c0fd45278c06 0x6841fa429b8536) (w 0xa14147820a8ab3 0x1c8e30181f70e2f 0x1a2a392ccbf1059 0x6844b6442b8856))) (q (q (w 0xd841af820a8e73 0x1d1e2cd8cbc86bf 0x15a17fc2ff1c29 0x1b823c1c1cd0126) (w 0x24b436e47898452 0x1e4e23683fc8f1b 0x1e5625286030cf5 0x12cc1de896705f9)) (q (w 0xc746bc42fd8a4a 0x20361ce89288f5b 0x22361408a3f14a5 0xdda4a1c2af1939) (w 0x1ec24dbc33b04ce 0x17c44fecc9d0d3a 0x28fe13c89ae9407 0x347c227823d038d)))) (q (q (q (w 0x5744b087da94eb 0x1a41c086fb0f6e 0xe0c04981cd00ae 0x22dc105800f06ae) (w 0xac41598199033e 0x1f1419682d105ae 0x1f243e682fb17aa 0x21a40718087018e)) (q (w 0x12cc48a83bb0a92 0x90a551c4b30e16 0x2bbe3ea82438dfa 0xa0210fc1d1043d) (w 0xd34215428185fe 0xbfe17182e50dce 0x2bbc0f380ef1431 0x1b6c2cd8cd28857))) (q (q (w 0x1f5c4a18d550fb2 0x398c39c8181016e 0xcb437e8b0d167e 0xbec26487d50f96) (w 0x1f5a50ccaa3010e 0x10ac50c480d901a 0x2392215caa3010e 0xcc450cc92d06be)) (q (w 0x10ae21587cc9547 0xa0637e81790501 0x1752215c42b0f91 0xa341ab4aef92e2) (w 0xc9c45b8a4895f7 0x17dc0d84a49865e 0x25b2580c1f303f6 0xbf42664b11925a)))))))) (q (q (q (q (q (q (q (w 0x1c343bc839b079e 0x71c3a187490ea6 0xb9c2e282410086 0x2cf625984ef1a6e) (w 0xe54268801307f1 0x319e1ca8d7e97ab 0x190c26884790e39 0x1de43d7839b079e)) (q (w 0x1d243a587530e1a 0x171412081c70e86 0x1bc46de86bf089a 0x5c19f88af01d2) (w 0x21a425984eb0082 0x260c5f48a188737 0x1c761578a6d15ee 0x1f123d7c0f7001d))) (q (q (w 0x2c7c3a3471d8e3a 0x1f2a3a3c7d70fb2 0x156c50cc0870e3a 0x154c00b8b3c94db) (w 0x2cf619f844f0aae 0x2b6e3ed8adb0fb1 0x17f42dc826b0b3e 0x108421487d70342)) (q (w 0x1c643e784150732 0x32f61c6801d18ce 0x154c04384b30142 0x3c419f844f0aae) (w 0x286536842b167a 0x167c3ed89db0fb1 0x17f42dc826b0b32 0x1c641ce87d70342)))) (q (q (q (w 0x109c63384150f9e 0x28444384d1071a 0x113c59e84e901e2 0x10ac2598a6d067e) (w 0x2862ab8553010e 0x71439189e11461 0xca449682350396 0x3740cf802514fe)) (q (w 0xabc1e78719015e 0x3724edc7cf0f96 0x74c2f880b719a2 0x276c4984a039406) (w 0x1dd43be8749082a 0x2a8c39c49318ea6 0x3743eb80b713b7 0x29b62648011073a))) (q (q (w 0x24c450183cb0fb1 0x1f2c2ab85530f9e 0x32fc3eb4a038776 0x280c50a83930fb2) (w 0x12cc26484ef0776 0x156c3e287cb14da 0x32744ed87469407 0xabc50180e309d2)) (q (w 0x156c00b87c50f96 0x155c2a9877d0e92 0x31c2688887084e 0x1b8c3b847478966) (w 0x167c3ec85c70b96 0x17f40d085b90b32 0x319c1ce87cf0fae 0x113c27480f10e32))))) (q (q (q (q (w 0x10543a3833f167a 0x221c268838d084e 0x10ac25980a1018e 0x2862ab8553010e) (w 0xfe23a3c63d0dd9 0x1dc61e184ef0072 0x276e687867f10e9 0x280e3e589430fb1)) (q (w 0x13ac07180870782 0x2a8e05088690966 0x12cc26880c70e39 0x2cf41a18120967b) (w 0x13ac02080870f96 0x12cc26880b1099a 0x48621580a110d2 0x280c35f83c71979))) (q (q (w 0x7404f4b3d935a 0x13ac0718041167a 0x21c43480b10966 0x2cf605081210856) (w 0x2e9a536ca6d0f89 0x12cc2758cbd8082 0x286453687ca9993 0x2844348cc9010e)) (q (w 0x2efc3eb4a198242 0x1c643ed839d0df2 0x280c35e89ff11be 0x28644d683430faa) (w 0x13ac02080e3010e 0x147c05088690966 0x10ac59e8887084e 0x1afc4984a198242)))) (q (q (q (w 0x9aa498c59b0d16 0x316c3eb87db0342 0x1f3c38e83c71262 0x39c05a87cb1406) (w 0x5c2648a190006 0x13ac02080e3010e 0x2a8c1c688690966 0x2cf444384270142)) (q (w 0x2cf444385290242 0xe21580a10736 0x1aac65f89d11aa1 0xe00187c88143) (w 0xa043e641219156 0x1be424a859284d7 0xfec330848c8737 0xdc401c816b0dd2))) (q (q (w 0x83c10b84ef025e 0x319c4b3810f0432 0xb1c15382a5032a 0x5c259831f1846) (w 0x132c2ad85490006 0x1d7c39987530f16 0x154c21384150e7e 0x43e1c983950aae)) (q (w 0x384c69d8adf06e1 0x18f433042179d0e 0x7c10b83a08857 0x308c1638683054a) (w 0x132c001810f063e 0x109c3a7876b0efa 0x1f52087c5530aae 0x9ac3e2421784d6)))))) (q (q (q (q (q (w 0x156c2a4810f0faa 0xd84608410f8242 0xe863d885d513a2 0xaec087850d110d) (w 0x43e04387cb0006 0x1432399c5eb13f9 0xc7c662473f8576 0xab2443c04114be)) (q (w 0xab65df85f70c3e 0x21a4259888709d5 0x2572443c003021e 0x39c0f347258e4a) (w 0x1c9437e82fd111a 0x15dc26583ed0782 0x13ac02083bb01c6 0xf1c40642fd8966))) (q (q (w 0x30143ec80e70c3e 0xa6439986030f8a 0x1f6c3e782170dfa 0x1041dd80e30aee) (w 0x85e25984eb0f9a 0xcd417681d30fb1 0x28ec6c7844d0de2 0x221c17e8525042e)) (q (w 0x21a407184eb0082 0x484213810f0966 0x35bc0d881f4821f 0x43c29487d48243) (w 0x7143a28780821f 0x364408787ca842f 0x35e2043c0870006 0x32dc345877f0a32)))) (q (q (q (w 0x8f437383470e9a 0xb9417187430e96 0x12cc27483c105fe 0xfda087c5570546) (w 0x319c20a82fd8846 0x13bc5ea80e90e32 0x12cc1108017021e 0x155c2a98003010e)) (q (w 0x1a2c2e183ce821f 0xb8c3a486e70ef2 0x155c27482ff05ca 0x109c00f892885ff) (w 0x3a406984d10586 0x155c08782ff09de 0x88415180170aa6 0x5e04380030966))) (q (q (w 0x1c3c3a8834d13fd 0x104c00f82150e32 0x132c2138cc50586 0x257c43480e9184e) (w 0x12cc11082a3002e 0x254c043800310ee 0x1d42001c0030966 0x2ddc1c34017868e)) (q (w 0x43e4e885d4810f 0xabc4c18e931289 0xf3e5e587cc85ff 0x362c0fd44b38d4e) (w 0x146600887148997 0xa6a2e1c19d1309 0x191c2ea429b80ea 0x1c962b4839a8dcf))))) (q (q (q (q (w 0x2efa3a5c6490cf1 0x17dc2db480d8df2 0x261410548698c3e 0xb3c3098a9a910f) (w 0x13ce1dd84f2911b 0x24b46568a1b110d 0x221e0fc81fd0492 0x22ae2dc8ce30b6d)) (q (w 0x1752498c6170b59 0x221a4a9c6ed0c66 0x1a8c2f748878342 0x37740938cf08bdf) (w 0x16dc0198ce292bb 0xac4459495f8b72 0x1722459c2d105ae 0x34ca31cc6390382))) (q (q (w 0x90437649678cfe 0x27fe6948d4893fb 0x280e60e8a1b12bd 0x107250cc1a11bb1) (w 0x132a536c5330a76 0xad443984610e2e 0x132e0e98c9d0e66 0x13aa399c2670855)) (q (w 0x1e6c69d88c50792 0xf2616082a50e66 0x1752551cacb0fb1 0x115c1f54a8d951a) (w 0x15ba59ec40b081e 0x9743324bd58c66 0xf0c4944c1188da 0x316e34785b8984f)))) (q (q (q (w 0x2192656c9cf001d 0x39642bf4cb78a92 0xd861b082f6998b 0x19f2664c4a10b2d) (w 0x63c4624cd1893a 0xf2c1e3892899b3 0x2f561dd8bd49253 0x237a671c18f1a65)) (q (w 0x121c3314d238a92 0x355604780aa9aa3 0x21526accdd70329 0x215641886fd0a92) (w 0x17725e0cbc1099d 0x27e45294d6987ce 0xaf619b82bc93f3 0xcde406869510d1))) (q (q (w 0x2f6a434c34311bd 0x1b9c1054d7788fa 0xd7c17b869d056a 0x3a441c14d7f8d56) (w 0x25826c8c2990c4e 0xfd43eb4d9782e2 0x2bec1c243f58726 0x375e18a89fa95f7)) (q (w 0x5e45248afb0715 0x17060c385c09493 0x89a57dce9709d5 0x9740f84ddd8496) (w 0x1f3c61a87d89c2b 0x1b84309895a9c43 0x13b40718a3a9c93 0x393e66787ca9c9b))))))) (q (q (q (q (q (q (w 0x16a2729c0651439 0x24a272cc59b0312 0x2caa494c9151a6a 0x396e1968bcb136a) (w 0x147c1134e5d8f92 0x39a637b87cc9cbf 0xa443628aaf044d 0x2abe1c38a93050e)) (q (w 0x1072736c0b705e5 0xc9c5494e6f8a66 0xd6c0ba8a0b0712 0xbbc3888bee9417) (w 0xb1c677878e9ce7 0x39f62fc86b29cf3 0x28f61508a3d11e1 0xe0a141c0750505))) (q (q (w 0x19ea587c6db161e 0xcbc6834e8f8c8a 0x16dc01a8cbb076a 0x167c30f85df0b6a) (w 0x18f431d89669977 0x259e1a486f10dde 0x15fa74ac0e31465 0x1dbc2dc4e9788e6)) (q (w 0x6a42dc476f8b6a 0x124433e4e99875a 0x2ddc1d38e9f883a 0x7ea750c5b50d86) (w 0x1a547504ea3916e 0x3a8630f8a1316d6 0x191c33a861f0fad 0x1e2752c29914a6)))) (q (q (q (w 0x263a03cc13700f6 0x43c2ec407b8d8a 0x2cfc7488cb0821f 0x3a8209bc2af03a6) (w 0x2cfc7484ea18bea 0x142e252850a9d4f 0x1da754c357010d 0x72c0904eab808a)) (q (w 0x3ab628f8d7c8243 0x19d4757c64714a5 0x3ace5b58b769d63 0x24da501c1a11405) (w 0x12447474937874e 0x3ad6323820a9d1f 0x1b8475bc6270415 0x1b7434a86c5169e))) (q (q (w 0x189c11186749d73 0x306e3228c1a9d77 0x1f6275ec2490ce9 0x19243394ebf9c72) (w 0x3af612a8ebc9d83 0x2fc60f5835f17e1 0x284c6d582290b6d 0x1bcc30f868d0d1e)) (q (w 0x3b0e2f986b30be6 0x39ba5eac1b317a9 0x249c1fc4e6f93c6 0x1b145a7820a9d8b) (w 0x6f45214ec78d2a 0x2f8e2ef8be29d93 0x123c765c5690b19 0x3b3e1518c229d9b))))) (q (q (q (q (w 0x112a768c35f0ed1 0x1a546d54ed38e2a 0xd043ce4ed58db2 0x3b662e082be9daf) (w 0x1eca76dc041013d 0xc141994edd886a 0x3b7676e86d89dbf 0xd8246ac6bd11a9)) (q (w 0x1e244c2436183ae 0x17c4ba47898c5a 0x3b8623c83f6930b 0x27a771c2670895) (w 0x37e47114ee58786 0x1aac1b04ee79a6a 0x3ba602f81ee86c3 0x25404982591ad1))) (q (q (w 0x256017843a8127 0x2eda12cc2af14d5 0x1aa458e443b8d4a 0x2c7637c8cfc94d7) (w 0x2d3a285c6f90a15 0x17a460d4b4f8d56 0x2bce1098af29837 0x59a5bcc6a916f1)) (q (w 0x1bec6c841678aa2 0x11562f9845499fb 0x30b2049c2530125 0x7046864c2d8a16) (w 0x35a634c8e849a1b 0x132a002c00514e9 0x111c6fd44cb8bd6 0x8c4458863094eb)))) (q (q (q (w 0x16bc60683b70dba 0x1a4426c84390d76 0x1adc34685390db2 0x5e416d46b78dea) (w 0x22c637e8a4885b7 0x30d2524c6a31941 0x17fc35a4c358dea 0x2fb434784549b23)) (q (w 0x158c299858c88ab 0x1b843628eb697db 0x192433d4dfb8dba 0x156c4344e858922) (w 0x74c35583a09d6f 0x1a3434c82f68743 0x15bc22e86509dd7 0x75402b8783081a))) (q (q (w 0x1184702405787ba 0x132e6c48cbf0996 0x1e0e31d86351a71 0x24b2702c21b0cc1) (w 0x128468386730c8e 0x2f8c2da81a9076a 0x187c37c85df0b3e 0x284650886f09ddb)) (q (w 0x164a5ddcbbb0f95 0x34c4024eef892e 0x3bce31e86f09de3 0xa0a1b7c32106dd) (w 0x24b445942838952 0x36f45ea86f09167 0xed25eac549122a 0x16421dac3ff0862)))))) (q (q (q (q (q (w 0x31a277ac5330ac6 0xcfc5ea4c69891e 0x3be634686e69def 0x167c5f182291b55) (w 0x156c50884ea9df7 0xf740074a118686 0xbdc19a86f09dfb 0x17642b7869d0c66)) (q (w 0x245427683bb01c6 0x327277fc5490d56 0x32f42764f0181c6 0x32f62a48ef7122a) (w 0x2ace4968ab30415 0x191c6578d8b1ae5 0x1a5436e4caf8412 0x362e0718c769ae7))) (q (q (w 0x39e2781c6b50fb9 0x32843ee4e798312 0x29244104ca18d56 0x3bcc3aa48219942) (w 0x6443cd4ca19c26 0x13aa779ce87058e 0x1de43be8ccb0a12 0x332e37a86b28a13)) (q (w 0x7c40e4c03b0391 0xd043a6874312fe 0x242418b831d06ee 0x5bc484c2750312) (w 0x332c3ea4f058b7e 0x25fa782c6ab1e0a 0xda4378863d1946 0x17c1638317063a)))) (q (q (q (w 0x6242a481f10312 0x24262df890904ea 0x1f5437a85391cf1 0x3c142f687cf1212) (w 0x1f1c3eb87db0fa2 0x208400187dd0f92 0xc45d248218f96 0x16d43b7822d0da2)) (q (w 0x24261d489110d66 0x24443b780311779 0x328e2cf85e30752 0x177c30f8efb1929) (w 0x3c1e29e841c9e0b 0x18cc3314f098a6a 0x1f6c5f082750902 0x332c3e78a490faa))) (q (q (w 0x1f4435185e11212 0x20842cf87dd0f8e 0x1bdc4ab48218006 0x255e0b687b69213) (w 0x160c4acc9591416 0x1f6c3ea84810a92 0x1bdc52486b71c42 0x16fc3e587d10f9a)) (q (w 0x19ea410c8210006 0xc42704a0b8c8e 0x38861d9899517c3 0x3ae4529837f1415) (w 0x1aac25288bd0bd2 0x89a785c6fd0a72 0x1f72113c387050e 0x17a475c42879042))))) (q (q (q (q (w 0x15246b448218d56 0x12e438c8a989e1b 0x160c2398d39122a 0x178c2024d398a92) (w 0x2162557caaf0752 0x2662787c80f0f1e 0x3c461608999866a 0x160a789c31f06e6)) (q (w 0x12e454c4f15964e 0xbda662c57f198a 0x1e0c4524f178542 0x1f1278cc54909e2) (w 0xc54118894d1da2 0x1f5a78dc6dd0db2 0xb1c5f18f1d8312 0x189c36f83150452))) (q (q (w 0x97c2248b549e3f 0xcd41bb8a970de2 0x3c6c3838f1f0ed2 0x16042c18d410a3e) (w 0x15dc35885491e1a 0x5bc3e387cd0e3e 0x11346e54b558f9a 0x13c445284b910da)) (q (w 0x152458b8d4109da 0x2d54071816f1b97 0x1f1c3e487cd0e3e 0x3a440eb8f1696ab) (w 0xc541978a530582 0x75c1054f0d8d56 0x1f5c17b862d1e2f 0x184c377878f066a)))) (q (q (q (w 0x1b8434c86bd0d8a 0x3c6e35587c70dba 0x3c7e30986571cd5 0x1a241538ddf1a71) (w 0x244c3b782c30022 0x1f5c2cf83a90bc6 0x2f243e78f1f0f1e 0x147c78d86fb0fb6)) (q (w 0x15243e885810b06 0x16fc3e38b551e1a 0x3a02790c7c90006 0x5b43e287b706b6) (w 0x2aba740c15d02c6 0xf543db87c506b6 0x1f3c236848702c6 0x14f4678857f083a))) (q (q (w 0x152478d851f0a6a 0x3c3474087db02ba 0x54a557c0030fa2 0x1f14047835b1116) (w 0x107424381630f6e 0x147c29a853d0afe 0x152400187d10d56 0x222e37d87db02ba)) (q (w 0x1e3c1638f1f19e9 0x377c5d34cf58312 0x4434482a71d03 0x178c489876f0586) (w 0x1f443e387c90752 0x1d5a3b7c59f0006 0x105415288f1048a 0x148c29582c11a5a)))))))))) (q (q (q (q (q (w 0x120467884530256 0x33d43eb876f0f9e 0x1f6c44581631d1a 0x3c347908aaf0df6) (w 0x15243e387c901c6 0xa1e3e5828716aa 0x1d442f18a650f9d 0x104c31982450ba6)) (q (w 0x1f5c2cf88a510da 0xb040c181870312 0x13c443f83bb0586 0x1aac2a4828709da) (w 0xa1e3e487c70f96 0x384c1b98ee306ed 0x11b41308f0e8edf 0x25bc2c986270c5a))) (q (q (w 0x1a646b482f30a82 0x35cc36e86130d2e 0x98629c86ab1806 0x25fc16181b311ed) (w 0x61c38a488b8312 0x23c0ad48f78896 0x178c48849138ad2 0xebc2dd496f8b3e)) (q (w 0xcd4113497f8c56 0xe146ee838a844f 0x1f3413087c6955f 0x2e9c1c6877084c3) (w 0x1f3c316813914b6 0x75c651833306c6 0xbc417987d7060a 0xa9c0c081870312)))) (q (q (q (w 0xb0416382a10d12 0x1f243e38261062a 0x1f5429c87cb0d56 0x38c00187d1050e) (w 0x1a646df82f084c3 0x1aac768862d0dbe 0x18f447b436384ea 0xdc434186f10586)) (q (w 0x39c09d89ad0ab6 0x23de13a892301da 0xc54160899906e1 0x1f5c47b87c506c6) (w 0x1be43ed82751116 0x1aac3e487c704c2 0xa1c3ea85390f96 0x38c3e680030fa2))) (q (q (w 0x9840ae8f1284c3 0x1f2c35587c901c6 0xf0c76b42618f9a 0x1f6c13a84ef06e2) (w 0x1f5c6518f050f9e 0xb0416386890312 0x1c7c00187d10a72 0x1f1c3e482870faa)) (q (w 0x2f12130c2610f9a 0x98238fc9ad0ab6 0x9863e487cd063e 0x115c2ad81e70b25) (w 0x192c2ee8da708be 0x3a44105841d03ae 0x1e3c3eb862d0c56 0x184c34c86c50d86))))) (q (q (q (w 0x1f246018d730dba 0x14e437e86ab0f8e 0x117e00187d10faa 0x1f5c651848b0f9d) (w 0x8d434481891c3e 0x294c16082c701c6 0x98422f83151e1a 0x1f1c3e587d10faa)) (q (w 0x98600182870f92 0x7d46b7822d0361 0xa1e65581f6845b 0x304a125c24b0415) (w 0x339a0a7c8bd029e 0x197a22fc1d30d56 0x303477e448b88f2 0x1a7434f82b70f62))) (q (q (w 0xa6467e867c9117 0xcbc0908a5291ef 0x3c2c75c82990996 0x132e37e85390d56) (w 0x26524ccc2711c25 0x26320d1c59f0346 0xcd4319856f10e6 0x3bfc340886d0dd6)) (w 0x4c6c6ab0a92 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,712789),(2,10847144930335655264275),(3,220453289377796),(11,1783460090746355756),(17,792726454290980997),(39,1035941177416278159),(43,4868352778877511753253117848780935),(60,227804543495808927872617447441),(61,855787295844262042),(63,441397847418920998),(67,77380144655278989490208928),(69,539804728798110070748749037703),(73,609136323133382041685091147919),(74,13221855373),(79,1992383480595245744132),(80,8855477612800871088297),(97,14161494171),(104,382851052867166270),(111,14228553877),(112,123160269340830),(133,1013430327111630998),(135,74357793388417197140197542),(144,574473093752453557095543177385),(153,8523332621290513662121),(155,1040437629077069993),(162,1085497268072390852),(167,77380144799410671112675479),(175,77380144848943669407244448),(179,62128916783121),(201,10773132750418941878293),(203,192968183365676),(209,8560329707623531487365),(228,10847144912193109417993),(243,106113677393950),(244,869299194304921649),(257,220455974060076),(267,222852783928999253625931096070),(271,855784545857036423),(272,391858251249393671),(275,77379369892026792298029119),(278,71637415128336662732808358),(287,30239925592079),(289,1013416031178530976),(293,105015844151468),(300,959367338091946117),(304,8523206502351555182612),(309,1013410532815003712),(319,33852284393686771224117264),(320,1013416031312748703),(321,72845197011121893276901521),(323,594283460734921590689112555656),(333,1085478022457639057),(342,9445818459158333653161),(350,1819489987813892140),(365,8892344059559182409887),(374,104465886920854),(378,1107989974220185750),(381,81368155865140),(382,418877101442646084),(383,1107986125795016852),(384,1153027619761234080),(389,119859586490514),(391,1108009767241474203),(392,192970331111500),(402,1031430430090764457),(405,88859848212345678522023959),(411,8892362091552495181988),(414,35737819283487),(420,6308716575),(427,106115691282591),(431,105015642783903),(432,8523220018653901873302),(433,314458960648922117029381792582606961156137),(435,1031448572636536996),(439,292768063861137440),(461,8892344075504718569632),(464,39881545964572134024485101500795969686),(474,954878033323925636),(484,1260139120655069778173943957451773525641822212),(487,16712122432),(506,69822697967620231667458117),(521,6308732987),(522,224306412503116),(533,62129655119919),(541,16711950551),(546,1783487578738401321),(549,1819489987679658030),(551,47832917008403),(553,62128246087753),(554,1121528813736067272),(559,574474002033391393988452622470),(581,508967238280781897),(601,16711606336),(606,14942268070955837972498),(613,40047699464044945982130389731188834473),(633,896268008732377110),(637,122060220711062),(640,1013428127551529110),(644,67294236325151776657194310137004228614),(645,1085493419378811056),(646,12080291861),(647,968378385771675798),(652,222660030251014),(656,53332421550112),(659,77380144848953015792959657),(677,436896997979987999),(679,436893149621911583),(684,1040457421158785193),(695,1071984270166769830),(697,1026937826452086931),(708,1126023616867565729),(714,9445746397715132317841),(718,222108194734179),(736,17531453764973553806098438),(737,1044961022799356073),(747,55531042119757),(749,1108003719121903763),(759,16711999657),(785,8892375604550803300525),(796,508963389318815791),(858,136905708413160),(859,16711950549),(867,9076816018191838306482),(883,74357830281905344559308966),(895,136905372786913),(897,136904298913985),(900,213856219611140),(901,53332018872340),(902,216055242866692),(903,218254266122244),(904,1153027620096827559),(905,213858904293420),(906,222652312633348),(907,132503634845865),(908,224851335888900),(909,959366236768223379),(910,824258248953724958),(911,47833118138390),(912,3350793),(913,72845197060661489580671112),(914,8892344074404334141599),(915,3186967),(917,3252503),(919,140753327587507),(920,3350807),(921,62129655259183),(924,1031427681043259561),(925,3252517),(927,5704687637),(928,8560329690577946525758),(930,3252519),(931,67077793103919),(933,77380144848943670346776751),(934,216057927548972),(935,213861052039244),(936,217707194990636),(937,216060075294796),(938,222105241501740),(939,224854020571180),(940,167679415926828),(943,220458121805900),(947,3350847),(948,1040435979809554582),(950,3252549),(951,14905478154052895604768),(952,391858252457476103),(953,3187015),(955,3252551),(956,3318087),(958,222657145061452),(959,224307217989731),(960,217709342736460),(961,34156249905595844747378692),(962,3318111),(963,1153054010456580296),(964,9445777926762090168493),(966,1153058958325751982),(967,486444288650321940),(969,114903864606728),(970,77380144857960215047700649),(971,454900949786730537),(972,1013427027636813958),(973,18135842856281024290144260),(974,18135842856281025699545094),(975,486444289120182308),(977,4021840617514677665836),(980,14610325770565971460142),(981,8560329705973257527462),(982,454899300049502253),(983,824246153117745284),(984,8560329705973257527465),(985,9445858997602831007948),(986,9445813955009286152340),(988,86871083065377),(1012,117658348167263),(1020,963862685744357416),(1030,1126032413363544284),(1040,77380144826432268877136055),(1065,1319616817119240233),(1066,9482743412571371135040),(1073,35738154885151),(1074,463922444504809545),(1075,463924093772251215),(1076,508963389050462239),(1077,67626139820100),(1078,6308913214),(1079,463909248217432086),(1080,2028384578034299038793861311807492),(1081,1071984270166614182),(1082,67077793439806),(1083,47832447229983),(1084,102265185853589),(1085,67624126308374),(1086,51681207705622),(1087,51682885394454),(1088,1153051261744619668),(1089,34088551882774),(1090,117107921150021),(1091,1044961019779424392),(1092,959382182841196677),(1093,574474001812025962054066528425),(1094,990895284262568045),(1095,141303955062848),(1096,8560329699926614810820),(1097,60480052568134),(1098,140754200109225),(1099,292766963879641105),(1100,454910297179234340),(1101,128101158518856),(1102,1085495068914892996),(1103,74357498236005668642955430),(1104,1040449725718405270),(1105,3800484172986658922534),(1106,60479448473622),(1107,60479448473670),(1108,1022440824767094985),(1109,70126147164364328548991108),(1110,999917328266420359),(1111,67076518060087),(1112,123708011520159),(1113,99517480640660),(1114,135802303979668),(1115,106115355779241),(1116,30240126828564),(1117,30240126607365),(1118,9445818456959310438560),(1119,16712007863),(1120,1153054011127726268),(1121,62129319837744),(1122,3320765255823988736044),(1123,17181909207),(1124,968374537145360519),(1125,17181909175),(1126,117110606307475),(1127,9445818439365111021737),(1128,968384434159108228),(1129,1153058958325850293),(1130,140752253313085),(1131,120960709206164),(1132,1107989974219931795),(1133,55529901023268),(1134,31131979875570177766735876),(1135,62129319952446),(1136,9445759892569351061664),(1137,1153054010523623612),(1138,855784546259771542),(1139,1108003719122149526),(1140,140752253845613),(1141,6308978750),(1142,9445818464106941554896),(1143,116010759012502),(1144,6308741171),(1145,123709756727450),(1146,1153045214564843725),(1147,633898146454972587195342708905),(1148,46733808001044),(1149,1040442026653720711),(1150,123615875099843272185790470),(1151,77380144857964063808299177),(1152,9445818460806795600041),(1153,51682885484566),(1154,968374537145335958),(1155,8892235973167320187016),(1156,136904768807105),(1157,35738154885152),(1158,32989040254996),(1159,35737819299878),(1160,8560320698775009566884),(1161,68009715161141307633746065),(1162,53332153090118),(1163,45633759518740),(1164,136904701436071),(1165,86867928686625),(1166,33854018585810625662386222),(1167,51681409032214),(1168,3800466176181140906025),(1169,35737349390367),(1170,53330676416543),(1171,109960826789897),(1172,272377942061698945731367419908),(1173,2140029502323630850052),(1174,12685058222),(1175,32989040255012),(1176,508962287793840164),(1177,100617461989524),(1178,7674638247921714266145),(1179,1044961022799618249),(1180,1044961022799618212),(1181,495452588020785190),(1182,34088551882790),(1183,463926291520200745),(1184,486444291267928132),(1185,1040432131384615062),(1186,9076662876011016405140),(1187,53332488675393),(1188,16845094974),(1189,454892702644117542),(1190,35738154696735),(1191,35737819324454),(1192,1108009767845642418),(1193,74357498236005665353973822),(1194,53332018872373),(1195,9664471073),(1196,1153027619760644129),(1197,486444289657053225),(1198,508960090045882389),(1199,70126147164364328548991125),(1200,508960090515308561),(1201,454914145604223049),(1202,414377898519330836),(1203,34155881069804010671996959),(1204,8191322751502737924134),(1205,81919790981188),(1206,103366375415972),(1207,1040457422299799716),(1208,1040433780048076967),(1209,16040583290),(1210,508960089106333704),(1211,1031427681043259565),(1212,508960089106333764),(1213,508960090381426720),(1214,53332018757652),(1215,1031448573777649828),(1216,103366375415941),(1217,99517749108884),(1218,4169401049959085973511),(1219,53332622876704),(1220,436895898602676292),(1221,869299193499615293),(1222,8560329682331609342039),(1223,9224227824150620070042),(1224,1067458677488173236),(1225,30240126844950),(1226,8560320698775009263749),(1227,454892702174330888),(1228,1819516376227242033),(1229,9224480046622218576019),(1230,53332622934047),(1231,1108007568553975958),(1232,9076816017641746686098),(1233,54432335847494),(1234,8302025743298779676831),(1235,120960574455877),(1236,118211795779732),(1237,9224480046622352752787),(1238,67076048298015),(1239,35737685065760),(1240,8892344063958369771656),(1241,495452589698629654),(1242,1153058409173975221),(1243,508942495712141344),(1244,1153045214430617760),(1245,67077793439838),(1246,105565935476894),(1247,117658348609669),(1248,9076811512392852299974),(1249,1040455223679312073),(1250,454893802491289620),(1251,118210789040275),(1252,454910296507842580),(1253,118209782145156),(1254,1026924081684324520),(1255,1107994922022486151),(1256,131957435981998),(1257,4095641104608263618604),(1258,56630419439654),(1259,8781695141208258961583),(1260,16711999689),(1261,4169459613248057319486),(1262,62129655570480),(1263,67627347927110),(1264,16107036775),(1265,1153045213423935648),(1266,140754267111533),(1267,9445818439364976574623),(1268,9445746393866908729503),(1269,9445818456958974943392),(1270,9076870067985174544455),(1271,8523251546599468048471),(1272,70428452356703584127434902),(1273,1107986125592780823),(1274,16711999717),(1275,140754200436967),(1276,77380329122719176494301344),(1277,1153027620096696465),(1278,67074370428967),(1279,279805279438555332391464910852),(1280,132504104657056),(1281,70126147101307335890870441),(1282,463922444504735766),(1283,609133602644441497256705409062),(1284,75566165630045584893296772),(1285,77380144830941916288123055),(1286,66498779337617297264885796),(1287,103366240837765),(1288,609136625549358367146359922719),(1289,1153058959735431356),(1290,463918595878494230),(1291,9076843046387410083975),(1292,1112515014659842217),(1293,124807187701924),(1294,508946894630821896),(1295,124806717800596),(1296,1153045213423829152),(1297,360328106927792145),(1298,1040432131183132807),(1299,131951059410985),(1300,1031423832416747653),(1301,1108016912255041711),(1302,1107986125795221654),(1303,1130504123932049558),(1304,60480052568102),(1305,1040435979809628310),(1306,8560329696077853819015),(1307,4169256928723025076256),(1308,824249997582819351),(1309,824241202765029470),(1310,1107986124787925043),(1311,508942495577800721),(1312,56631627399206),(1313,463926292795432998),(1314,990895279497388126),(1315,8892371098750474584199),(1316,16712081639),(1317,14228299911),(1318,1121500773102297223),(1319,131954818285649),(1320,123709354033300),(1321,12953559214),(1322,9076870068535266418886),(1323,869295344537821334),(1324,1130533264211607716),(1325,9445795941160196800676),(1326,1121500773102297238),(1327,4362510367),(1328,250093509938992619872183500836),(1329,8486403092793753395252),(1330,14647138180724011745284),(1331,1080990366486618164),(1332,508942496181780497),(1333,1071983720276877513),(1334,15101305038),(1335,9445818456959444811983),(1336,108309143920738),(1337,508966136420106257),(1338,62128246104143),(1339,123708011634833),(1340,990909030103941189),(1341,16040017982),(1342,1130530513351917630),(1343,103366241173637),(1344,3136320334185749331972),(1345,508960089106317320),(1346,6936790978778857381956),(1347,1080994217999302821),(1348,9445845486803948634293),(1349,382843355748802580),(1350,609136625549358410579149946928),(1351,9445759907413227905192),(1352,91812442480676),(1353,106115355779217),(1354,508963389520142377),(1355,6510305342),(1356,1837530776884428881),(1357,129757137567923),(1358,1130538760830238870),(1359,495452590638030889),(1360,508942496047636512),(1361,126451421323334),(1362,9076766464300138512543),(1363,968380035039142047),(1364,53332421550148),(1365,6510305312),(1366,77374979080490209713233961),(1367,1153042463839453344),(1368,45633893752854),(1369,1153042463034032300),(1370,1837530776884461600),(1371,1026932878649893029),(1372,16846151742),(1373,9261373528722122129470),(1374,463924642386993193),(1375,60479649619999),(1376,60479649538079),(1377,7674777890300112208007),(1378,117112082899145),(1379,990909030104211589),(1380,1004420928229703839),(1381,62129320009798),(1382,8117414131291938078800),(1383,3691388975),(1384,247725470047715335),(1385,130299712094288),(1386,96114140846670166331080734),(1387,7121289989798958989471),(1388,508960089911697440),(1389,131956831256656),(1390,118208171532420),(1391,8187682863),(1392,6308634671),(1393,9445818463005818880111),(1394,4132561614353581309996),(1395,4132561614353581310001),(1396,90712461066248),(1397,486444287844851717),(1398,33853243727977340482420752),(1399,609138438975003871658716266665),(1400,1040453574143418569),(1401,4132561606655657517102),(1402,25390246441303524251942918),(1403,103366375415956),(1404,463909248888660009),(1405,31133049957879182753439785),(1406,247725470584791078),(1407,56631425687559),(1408,596741507091464576815783280772),(1409,59380540940324),(1410,106115154485396),(1411,11953868506667541897220),(1412,59380540940356),(1413,14610258205025279508553),(1414,106115154485412),(1415,77380476912846747643281567),(1416,100617462071460),(1417,77379369869504945064812612),(1418,6308741179),(1419,6308765755),(1420,59380406452275),(1421,454917444139106381),(1422,1085495068646285488),(1423,56631627014151),(1424,990910129817288852),(1425,140754267373677),(1426,67076518191183),(1427,436896998047211552),(1428,108312969494662),(1429,9445845480204194455720),(1430,22542538678277),(1431,990910129816895557),(1432,968378385771700374),(1433,12818792542),(1434,122060220710935),(1435,74356870862035935812698271),(1436,118207567093831),(1437,118210788319255),(1438,70126184003803232857030790),(1439,869295345544569001),(1440,118203875909655),(1441,7382483003),(1442,8892371093253319286929),(1443,9076653868811559428119),(1444,15053047628335000698926),(1445,72846340826361249599316113),(1446,1819489987478298665),(1447,8892375605650314944687),(1448,9445602263833748308127),(1449,968389382095954055),(1451,50583642480708),(1452,77380144655278989489987729),(1453,32439284416534),(1454,463926292258414633),(1455,16040018014),(1456,8191322725117680476198),(1457,122060219670551),(1458,633899657944396606092508446908),(1459,8412674679794329354372),(1460,77379702055031054783651988),(1461,1153054011127464123),(1462,33854018531762482197364752),(1463,9445858998149767930030),(1464,981901830849675412),(1465,222657614962764),(1466,217709812637772),(1467,132504104681649),(1468,70126220933327874010955926),(1469,981902929958609095),(1470,486444291670548557),(1471,959366236432547972),(1472,968391031363379333),(1473,8892375589155761168519),(1474,1044949476249747589),(1475,70126110207823587592184006),(1476,35737819283488),(1477,959382182505652371),(1478,508966138433806377),(1479,999917328266616967),(1480,1040453574142902404),(1481,62870636662092569238446220),(1482,66801010733996155004666020),(1483,1067478469435760772),(1484,12027664488512367419431),(1485,463904850171019311),(1486,463906499438460975),(1487,463901001544548359),(1488,56631426162767),(1489,9076653868811560542377),(1490,66498779297098099254927508),(1491,1992383480595044417540),(1492,136905372541121),(1493,436900845800652817),(1494,727939573918184966781059522583),(1495,62871669684270893737582734),(1496,53332622876737),(1497,9445746397715132653728),(1498,9445746389468392456351),(1499,16712122593),(1500,1126032413833306332),(1501,16711950390),(1502,123709353918612),(1503,1153058959735431388),(1504,77379554490056520390819860),(1505,824241203369066535),(1507,130298906689604),(1508,508960090515644448),(1509,16712122561),(1510,16712081591),(1511,136904567349449),(1512,609136020496080754009288392838),(1513,454914145604149268),(1514,70126220370307544059985975),(1515,30225949719762040749342724),(1516,1126025815689494701),(1517,279802861956062677433185714220),(1518,990912328840544404),(1519,463922444504735782),(1520,990909029164556421),(1521,1085497268072390820),(1522,1153058410315260133),(1523,66498779337626646268231814),(1524,100615985488004),(1525,1108003720128938134),(1526,1153045214363517087),(1527,74357424264358147099312296),(1528,55314702643485448174116900),(1529,140754200355045),(1530,16711868609),(1531,67077793366095),(1532,120960709206212),(1533,454917444139032612),(1534,7121298999747663880337),(1535,1031445275242807497),(1536,66498779297103047728365716),(1537,1153051262080164028),(1538,77380144848956865694474416),(1539,968391031162069127),(1540,9224480049372071608498),(1541,35737819299862),(1542,120960574963845),(1543,66498779337639292866560134),(1544,114910844297324),(1545,9445818456959444811977),(1546,53330676514871),(1547,53330676473909),(1548,8892344075504718184593),(1549,9076883578784056991945),(1550,1031427680908943508),(1551,8302025743298712903840),(1552,114903864623172),(1553,46733606690866),(1554,1040449725517054102),(1555,222855504085979456873701720068),(1556,454892702778163205),(1557,1031441426750709908),(1558,72846340934458086889406640),(1559,8707908163812835532964),(1560,1108003719927685270),(1561,1121518367436087446),(1562,136904701649097),(1563,117112082899092),(1564,292768063391268881),(1565,1108007568553951367),(1566,1080994217999245484),(1567,999917328669073543),(1568,16712007895),(1569,1121518367436087431),(1570,609139043437913678975786860679),(1571,74357461301979076927676551),(1572,1085495068914892964),(1573,140754200436965),(1574,1153045214429700177),(1575,1085497815747567748),(1576,35737685082132),(1577,118211795853513),(1578,74357129229057803783684231),(1579,16845594770),(1580,121506840191070),(1581,1112516666678870180),(1582,138003609215111),(1583,35737819324436),(1584,1013428127148531847),(1585,77380144848956864553558185),(1586,1031445275242733716),(1587,27203967239142594794635270),(1588,8302025738900263403679),(1589,35738289045535),(1590,1126023616666280117),(1591,35738154885168),(1592,9076798001593969688708),(1593,140753327849683),(1594,140751784255693),(1595,35737819324438),(1596,508967236401635369),(1597,6308716599),(1598,16712081609),(1599,8892362086054467592393),(1600,77380144848956864486310063),(1601,53330676457520),(1602,9150634525732254580777),(1603,53330676531260),(1604,8228180212511533465736),(1605,1031445275377049801),(1606,1108007568822427798),(1607,1062977070777917636),(1608,131407076245681),(1609,9224362932134474285104),(1610,1085493419378966716),(1611,7932955736241568268438),(1612,1108001519562055830),(1613,123709354033348),(1614,1040432131183288470),(1615,1008928925903593630),(1616,14905478169996619628588),(1618,1031424932129874068),(1619,7859249834636969386117),(1620,71637415128354257066598598),(1621,131957436039345),(1622,9076694401208206639236),(1623,4888635188481643205678709427503273),(1624,1040435979809603750),(1625,72241878047169870420320452),(1626,125359158239381),(1627,463924093772251209),(1628,3320765255824324354092),(1629,5192893615457678828226676639826088),(1630,4706090985664998612497254228049924),(1631,1040457421293019305),(1632,75566313325597016058142879),(1633,123709689569481),(1634,67797240130366780028640221297373675526),(1635,136127403299345492781697939784649698222098),(1636,9445818456959310471328),(1637,136905708339425),(1638,35738289086496),(1639,16711688375),(1640,77380144848956864352297136),(1641,130298906689572),(1642,53332622876703),(1643,116010624778388),(1644,250091091644622525645818544165),(1645,1044961022799421613),(1646,1031442526463664276),(1647,1256566424953634897),(1648,137453718315069),(1649,2292162378722577750525911847256109),(1650,122603734704231),(1652,8449599694789079015572),(1653,74357498236005667703169159),(1654,175378145067084),(1655,140752253198397),(1656,508960090381541449),(1657,1130524467044843668),(1659,114905475432480),(1660,454899300049428500),(1661,954875284611965093),(1662,8892398102755180732585),(1663,123709488275604),(1664,53332622680085),(1665,9445818460806795600017),(1666,9224480048822248685746),(1667,140751247286460),(1668,9445746396615218036881),(1669,995412079304810661),(1670,56628540219439),(1671,495452590436966473),(1672,495452590638293065),(1673,990909025942659141),(1674,544757998046121431976292982854),(1675,1153054010523426989),(1676,54432000286740),(1677,508962288800735305),(1678,117110136283270),(1679,47832447107091),(1680,51131653275669),(1681,508963389251969086),(1682,508960090515644447),(1683,5838921759),(1684,62127776063527),(1685,62128715882575),(1686,34156213138218936416452684),(1687,84023517582450822507380754),(1688,122060220211335),(1689,279804977871408416812245041188),(1690,7382720599),(1691,60477300727830),(1692,2292164854300314158882468329996292),(1693,3505273228957730586668),(1694,9445858997602294005933),(1695,1022438075987951764),(1696,53332622811168),(1697,136905372795095),(1698,16712081623),(1699,1157562007659872340),(1700,30829305680793252013326340),(1701,53330676514847),(1702,18611017558423014092934938014148599854),(1703,423386199231815687),(1704,508967237542346769),(1705,110512261111824),(1706,62871780364728738858016904),(1707,62129320009766),(1708,30225285519868054475153412),(1709,17531416839961858464342022),(1710,2292145045144065453532657370931241),(1711,508967237542551600),(1712,14905261978522136944672),(1713,846776246754943110),(1714,495452587550883862),(1715,122060220588179),(1717,9445795938410880925884),(1718,454892702778335252),(1719,1044931881915957381),(1720,140753327849651),(1721,140752723869884),(1722,47834259382345),(1723,2292152473993337688414676144603180),(1724,454896551270432813),(1725,74357498236005668642668679),(1726,77380144817425069285744660),(1727,596757225156310956348273844374),(1728,7674750867053080649861),(1729,8117526773515532419205),(1730,3726656680787848798228),(1731,9076870068535266394151),(1732,1071983720276615337),(1733,83017490423861),(1734,609138438938087841873123393671),(1735,30830929165428868883472390),(1736,136905708413129),(1737,463904850171043881),(1738,508963389251854384),(1739,508960090515578897),(1740,508960090381090833),(1741,136905372770497),(1742,53332018855968),(1743,140754200338633),(1744,9445746396615688069265),(1745,67102393503549038198374535),(1746,549711270910478344857154936974),(1747,4827785482278566801817606686490711),(1748,954875284611965077),(1749,71335183677961894102401192),(1750,441404995788070962),(1751,81917643251765),(1752,423386199232012307),(1753,121502545084448),(1754,4362469407),(1755,108312298430598),(1756,121502545199136),(1757,26391030702085),(1758,51681207705638),(1760,123709488275652),(1761,123709488275589),(1762,999917327058518166),(1763,463918594737496105),(1764,55531914371117),(1765,3579060199204315201558),(1766,463922444504735806),(1767,3800484172986658979881),(1768,179771359150084),(1769,3800484189480675614761),(1770,238717171281231877),(1771,1153027618150424637),(1772,135802303979684),(1773,1035941177416278183),(1775,391858250309730311),(1776,508963389520404553),(1777,495452590168531017),(1778,34156176249234388490338350),(1779,454896551270432809),(1780,116004651442196),(1781,454910297112125460),(1782,810742502202318997),(1783,67077122302031),(1784,19647184611749197334495236),(1785,454899299512557576),(1786,454917444138770437),(1787,463926292795170823),(1788,7382507579),(1789,1153054010523484334),(1790,62128782958640),(1791,143617668984422448746939432964),(1792,508942496182009897),(1793,1783487582295244844),(1794,508967235126427693),(1795,508942496182009901),(1796,62129789599789),(1797,279256166205661210),(1798,454907547997511750),(1799,436895898468458528),(1800,30829748429675369062522886),(1801,222105711403052),(1802,97309530816520),(1803,508967237945180222),(1804,47833118335007),(1805,35737819324464),(1806,4058747622506346389541),(1808,8560320698775479427205),(1809,2089311044680134223620899460161575),(1810,91816603738182),(1811,67627347927078),(1812,62129319952422),(1813,33551012273072582468943916),(1814,3800452665382795665449),(1815,418867754385711137),(1816,53332622835743),(1817,56631426015279),(1818,19647332235249081842548777),(1819,212944427136656478618158940164),(1820,463906499438485545),(1821,414377899861377029),(1822,508950742452011053),(1823,508960090515800137),(1824,6936790978778857381961),(1825,436884902143926289),(1826,53332018733109),(1827,14647097629632178044934),(1828,77379369869460959230599209),(1829,98531217785703672605704233),(1830,6752017294366746533970),(1831,16711688246),(1832,35738289045525),(1833,508946894631018513),(1834,15089828495700107870212),(1835,67077591801911),(1836,486445391383273513),(1837,1153058406757998760),(1838,1153058406757892148),(1839,1153024870579552349),(1840,88859811120683203371794438),(1841,954869236157030546),(1842,141303418191936),(1843,8412728728486946447528),(1844,17249017920),(1845,1062970470955860062),(1846,9076622340864584360083),(1847,9445746397165309730976),(1848,74357498236005667501957255),(1849,5192905994554511962466671706652840),(1850,123314603001751481291939888),(1851,106112804634676),(1852,9445723813186206244884),(1853,88255274414892394825711620),(1854,1153058410315161801),(1855,1819489987478233120),(1856,1764772674006149489206113163427844),(1857,118478493701241618152095750),(1858,77380144830928721678827695),(1859,454899300049461268),(1860,1842001388075270148),(1861,8892371098750475092164),(1862,29140078370836),(1863,77380144830941916221218992),(1864,106115691372716),(1865,9076667379610442629270),(1866,1040435979809628183),(1867,508960090515800143),(1868,8560320698774204096645),(1869,391853304319385607),(1870,495452588557656105),(1871,633898146602654639921045250224),(1872,9445818459157058560188),(1873,8560158547195238596744),(1874,633898146455076169986839224420),(1875,869299743725363369),(1876,633898145016036473604085645471),(1877,900802948266795140),(1878,77380144817411868233998356),(1879,1085498917339537597),(1880,633898146602654647067132534960),(1881,9445818459156521648305),(1882,1085498917339480236),(1883,508963388580700191),(1884,633899657944396606092508364983),(1885,9445818464106941227181),(1886,9445818463007429484711),(1887,1035863652114538537),(1888,77380144848956864553672879),(1889,9445854494553026232488),(1890,7379346187967034589225),(1891,75869172064397314860966060),(1892,3800484190580187258921),(1893,9445746396615688183967),(1894,9445746396615621025951),(1895,46733606707253),(1896,1040432130780553366),(1897,19647295310230786880356356),(1898,633896635297792659343919120552),(1900,148570336168010611489771765766),(1901,2619680869340852428804),(1902,9445858997602831007953),(1903,864796144500637868),(1904,508949093990056004),(1906,215423632351545004155738431492),(1907,2231320098346717336479525887090727),(1908,328789163828887559),(1909,1130507972356915350),(1910,72846304058991485543579829),(1911,77379554490089513927573649),(1912,900818887225442325),(1913,30527775292244086690578438),(1914,1153045214363123871),(1915,70126220370307544060010551),(1916,75868987556423631027691686),(1917,596758434119240263244606505128),(1920,1040432131183288343),(1921,135256105353336),(1922,72846304058991486080286888),(1923,121510666346702),(1924,14832804046),(1928,74355690090205254689136660),(1930,436900846740561952),(1931,1040433780786299047),(1932,279803768539679336979157270532),(1934,125347882672165),(1935,8117414131291870969937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691909,get4 s2691909 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691909 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec40c08461050d 0xa8434e88730586 0x1cc007428783a6 0xadc1438a1708be) (w 0x3aea143c6ab0d3a 0x1aac6bf82f712e6 0x2d5615382c092e7 0x2f1618c83210ea9)) (q (w 0x26661b9899906f1 0x18541c88479085d 0x12e435f85109947 0x18542454ce78aa6) (w 0x1d52245cd35082a 0x236a67ac31b0646 0x6460c88c29072e 0x1c643cd863d0915))) (q (q (w 0xb0416382a7031e 0x12e468d87808f37 0x152422984ed14ca 0x35a621883b691b7) (w 0x189456286971771 0x26640ff844a9b7f 0x3f41b0476f8ede 0x28422f82871bbb)) (q (w 0x3142050c59f0bca 0xf0c27782878d12 0x114c18f879a9c3f 0x1f5c70f8ebb8322) (w 0x138c38f87c50142 0x387e3ed83ed0f96 0x17c407e806d00ad 0x10342a084f280af)))) (q (q (q (w 0x1edc25380750b1e 0x57429c828702d6 0x1f3c00187d10be2 0x5ac3db42879c3e) (w 0x21fc2a084f39832 0x17ac75c83150582 0x1aac0ae82870df2 0xc3e885390f96)) (q (w 0x154c68d877c850f 0x3aec1e184f109de 0x1c7c3e280a10fae 0x138c1f684530ede) (w 0x354c0fb4e1f8fb6 0xb1c12e82790302 0x1f6c0e9831f06f2 0x1f2c70f87cf0be2))) (q (q (w 0x354e13087c9050e 0xcdc1e18ef30fad 0xd04344818109de 0x14e41b982c1058e) (w 0x1f1219bc0030fa2 0xcd41a182f7029e 0xcdc3e7888b06e6 0x1be42f58eb9062a)) (q (w 0x1f2c0e986ab1aa6 0xa1c00187d10a72 0x53e3e682610f92 0xe442d285530791) (w 0x1a24020877109d6 0x114c16082c70f36 0xc7c143ce870322 0xfb427180a10fae))))) (q (q (q (q (w 0x64438a40a18fb6 0xb046c4844b0fae 0x1bc447886330c7a 0x3b4073813b027a) (w 0xcde3ed80a10f8a 0x10746db85630a39 0x1a5434d88a91936 0x15c32887990baa)) (q (w 0x222c3e2836118d2 0xcdc3e785f102c2 0x14e40e986ab02ba 0x15e07180030fa2) (w 0x1f5a050c0a10f95 0x1bc40c886331b12 0x39c1a1855b0e2a 0x1dbc05087c501da))) (q (q (w 0x2863e580570fb6 0x222c17b83351999 0x15c05087cf0be2 0x9843e581d30d56) (w 0xc3e885390f92 0x25cc3e2405781c6 0xb041508683135a 0x1be42f58eb9062a)) (q (w 0x1f2c0e986ab00ae 0x1f4429c87c904c2 0x1f340a780e30006 0x1f5c61488da80af) (w 0x179443f87db0f9e 0x26342a485eb0be2 0xdb464940a183a6 0xa94160414f862a)))) (q (q (q (w 0x1f5405087ca866f 0xda44a4814e8143 0x12045e482870a3e 0x1f6c3e787d719e2) (w 0x15242f585f10bca 0x1f5405081d3131a 0x1f2c13087cd00ae 0x1a7465840578f92)) (q (w 0xeec31983350bba 0x13b427888a510da 0x53e2ad80a18d56 0x74c14082878f8a) (w 0x1f542a480a086d3 0x13aa1b4c1d306d2 0x1bc4436863313da 0x1f1419a869d0ab6))) (q (q (w 0x38c52b82ed05e6 0x74c355805706d2 0xde202bc2610f96 0x98618e82c7041e) (w 0x1f2402b8c5f0f99 0x79c18a8aae86d3 0xdb63e48877121a 0x3bd41e4c9e30839)) (q (w 0x1e6e3e281e7176a 0xdb2445c6fd0aee 0x1f442bb86fd0a72 0xdb61b480570006) (w 0x16bc31985c315dd 0x303426c86eb172e 0x1a3434b86bd0d8a 0x22a636e86e11ae6)))))) (q (q (q (q (q (w 0x11b432285eb11fd 0x33c42bf841d0fb6 0x22a428f85350a7a 0x152400187d107da) (w 0x18bc20e48a98faa 0x174c2ea83d512e2 0x1b1436186eb0c66 0x1b846b9868d0d7a)) (q (w 0x355247fc5f10dba 0x11b43db829700ea 0x15fc20e815d02da 0x147c29a853d0b02) (w 0x1f4445487cf11fe 0x23fe3ea85490006 0x15fc0ae851f155d 0x25bc3e784830b06))) (q (q (w 0x27144fd87d70f6e 0x21dc3e288ff0f8e 0xda400187d10a92 0x243418a88b90302) (w 0x15c3e4836d0faa 0x33c40958bc892e7 0x21b45ea49ed8a92 0x10c2784a578a92)) (q (w 0x12577c0f105ca 0x1d543a887150e8a 0x1f1c2f88a57069a 0x1f5c6148aef138a) (w 0x104c4f687cf12de 0x25cc37d87db0a92 0x22e40c0890d042a 0x16fc1b4836d0faa)))) (q (q (q (w 0x1f2415180030fa2 0x31d420e400580ae 0x79c77a89b90b2e 0x15e29c85770f8a) (w 0x253a1b4c6b70fa1 0x3b521b6cc77175a 0x1af44a949738f12 0xe824a9c68d0d2a)) (q (w 0x167c65f845f00a6 0x118420e43a18bca 0x25c41d785d90baa 0x1a5c36286c309be) (w 0x117e2f2859f0d1a 0x1a6435e8b5f1b4d 0x9e41bc49ed8d2a 0x1af459989ec96bf))) (q (q (w 0xeec31988a693db 0x3062453ccbf1b12 0x6243cf4b3382ee 0x2ed61d7841c8f3f) (w 0x17ac5eac1d31319 0x11b44d383fc98eb 0xeec69f87b0934f 0x1ec61fe83fb071a)) (q (w 0xff41fd8391184d 0x324e68983f8984f 0x2294532844d0f51 0x1c34741444d89e2) (w 0x32fe0eb89ec8f53 0x2294276824510d9 0xc64650444d889a 0xcca650c9990642))))) (q (q (q (q (w 0x147436e8d3d060e 0x125c20e86c30982 0x344e29c85930946 0xe41e18c9309d5) (w 0x10543c0871914ca 0x15a42b1841d083e 0xa405245638a82 0x2fa41b1402f805e)) (q (w 0xbc1db83a10f8e 0x1f2434b86cb09be 0x105c3ed83ed0a72 0xd8e04787d5092e) (w 0x13ba017c02f076d 0x137c34f84b11e02 0x105438c83c3005e 0x138c1d087d71946))) (q (q (w 0x1b7a017c3ed0fb6 0x3dc08d8613060e 0x1ba448981590cc2 0x1f1c13a8371066a) (w 0x125c0478363005e 0x49427184170836 0x339c2b18d130246 0x33c0648127023a)) (q (w 0x14e43ed87c908a6 0x5ac3db8005018e 0x1f443ea815d06ca 0x1304528411b8006) (w 0xc3e88363883a 0x1ba46f2866089df 0x15a61a0833906d6 0x9c41338e0b0ea9)))) (q (q (q (w 0x324e08e81251ca2 0xe8c15f86890ee1 0x384c2b486610432 0x1db4649836b0dd2) (w 0x10543be87810e32 0x49408d84ef083e 0x324093811d19ce 0x1f6c3e48453019e)) (q (w 0xc3ea8005018e 0xafc0c187508237 0x244c071887f14ca 0x9d41b883350682) (w 0x125c047802f0f8e 0x14e42b183630fb6 0xe8a017c0030fa2 0x13ac1fc86890f5a))) (q (q (w 0x1db453283c30072 0x1e0438c8c931c26 0xbc20f84150efa 0x5ac3db811b162e) (w 0x339c091812502ba 0x33c0648127023a 0x1f543ed87c908a6 0xbe00280c70006)) (q (w 0x7c421482190f45 0x249c7298a73184e 0x1f6c1f687b7144e 0xd8e2368a770237) (w 0x1bf414085930f8e 0x158c0ae802f0f9a 0x324093811d19ce 0x1f6c3e48453019e))))))) (q (q (q (q (q (q (w 0xc3e887d50a72 0x3522017c005018e 0x253c078827504ce 0x1f1a1b5cc7718de) (w 0x11b424b811b1162 0x1cd421787528237 0x137c0b98613071a 0x1b0c26080990db2)) (q (w 0x4e408d841d095a 0x1bf42c9846d07da 0x14e42b1815d0f9a 0x5ce00187d10faa) (w 0x10c421a8c7309bd 0x1bf42c981730863 0xbc3e5836b0f9a 0x48c092815d0b7e))) (q (q (w 0x49c08e8ce70ac6 0x1f2422980cf0192 0x1f443ea85390fb6 0xbe00280c70006) (w 0x48e374865b1a29 0x122c2b183a10fad 0x1d5c0bb81231a6a 0xf0c19c87c70f6e)) (q (w 0x9d413c827104ce 0xc7c4d7871506e6 0x31c27180cf0192 0x1f6c3b7845307da) (w 0xc3e88539005e 0x48e3ea80050f92 0x99c3a8874506d9 0xddc18b831d04ea)))) (q (q (q (w 0x48c3e5833f06e6 0xbc3ed87c90b7e 0x158c1b18592805f 0x114c00187d10a72) (w 0x1f1c37e81790fb6 0x3b9427641238502 0x48c2a984b909d6 0x31c16c80cf0192)) (q (w 0x46c20e41238272 0x300c36e84350d86 0x1bf400187d10a72 0x12b4549838882e7) (w 0xc9c21883570236 0x158c2c98173065e 0xfb400187d10a72 0x1d4208dc6fd02f2))) (q (q (w 0x167467a81739af2 0x18f438a870f068e 0x34d411086ef0d16 0x46c2a984b90d7e) (w 0xa8c3ed84530b7e 0x48c06480cf0f96 0x14063802f0f9a 0x1eda017c7d50f92)) (q (w 0x5740bb811b947e 0x13041d2841d18d2 0x222c26d8bbd0f9a 0x31c3ed802f0f9e) (w 0x1f5429c87c9000a 0xbe09c80030fa2 0x1ec2091c15d09e5 0x17ac38a805d80ba))))) (q (q (q (q (w 0x9cc13787c70eaa 0x30642c987b708da 0x172110c6f90a72 0x23142f5871508f6) (w 0x9cc13787c70eaa 0xce411081770f6e 0x48c1b983790682 0xc3e885390ac6)) (q (w 0x113476d84ea80bb 0x2c92110c5530972 0xef46ba8d150d02 0x1f4429c805d0aae) (w 0x32418f82210006 0x31c2df82d9019e 0x19543e48139000a 0x2b3c0f281c680bb))) (q (q (w 0x1d0c18f8e51057e 0x253c19f82a30e1a 0x3c407480cf0443 0x16fc02e87cb18ee) (w 0x1f3202ec7c9000a 0xc3e8805d00ae 0x285a02ec6f90272 0x136c52386910d36)) (q (w 0x3a63e787990bd2 0x14063802f00ba 0xc3e887d50a72 0x17652f87c8805f) (w 0x199433186191c05 0x9be3c0844508f2 0xd8e38780ed14c9 0x74c45389ed0f65)))) (q (q (q (w 0x1e04137841f0f8e 0x1da21b5c7db08a6 0x38c19a8751041a 0x34d427686ef0c7a) (w 0xd8c1b584b90d7e 0x1f3437e80cf0192 0x21dc1a487cb00ba 0x1f4429c87c9000a)) (q (w 0xdae3ed855b0006 0x1ed437e805d0f99 0x31c1b587cf18ca 0xc3e88539000a) (w 0xdb62f584ca86d7 0x2ee426f86270129 0x119c2ba86c30982 0xa742c980ad0156))) (q (q (w 0x16449384ab02f6 0x1ea2056c6f90a72 0x624056844d01da 0xdb43e38f050fae) (w 0x31c2df84e305b2 0x156c00187d10a72 0xdac02e87cd0caa 0x1406480cf0f8a)) (q (w 0x113202ec3ed0f92 0x16fc02e87cb01de 0x1f141b586550ab6 0x3a43e48005019e) (w 0x14e401787c506d6 0x1f4400280c70faa 0x17c45ea402f8006 0x2b604f8f1880bb)))))) (q (q (q (q (q (w 0xf46748f1d03d9 0x13b427884b10086 0x6244b787d681d3 0x340415f436b8302) (w 0x2b41b58ddf0d12 0x1f6c2a4805d0f8e 0x32406782d90f9e 0x1f4401787db12ba)) (q (w 0x4e400180050f92 0xdb625d8db0815b 0x34e43ba81271989 0xdb4067870d0e32) (w 0x2b43e582a315de 0x1f6c4ae85490b7e 0x2b600287c9005e 0x34e428f80ed01d1))) (q (q (w 0x33c06481630b02 0x31c2df805d0f8e 0x1f2400187d1000a 0x25743e787db0a92) (w 0x1f14002802f0fb6 0x21dc3e5405d815a 0x1f2405687c500ba 0x3a6c442891480bb)) (q (w 0x3242268ba70082 0x31c2df8139019e 0xb642a480030fa2 0x160c5558b0a815b) (w 0x58c1b180e99a82 0x2b43e280cf0192 0x1a2415f40ad8a92 0x1072076c31f197a)))) (q (q (q (w 0x97429a853d1d1e 0x1bec52981eb1042 0x1f243e3836b0bd2 0x33c06480ec86c7) (w 0x1f3c1b585e90272 0xc3e88c750f8e 0x1bc454b8b6c81db 0xd0c2a58d411c86)) (q (w 0x1f3407687c51236 0x26340d981d706c6 0x1f1c05687cf0bd2 0xc3e8800518ea) (w 0x2b632a85490f92 0x3a941a6834702e5 0x17ac4548a57062a 0x3b637d82a30aee))) (q (q (w 0x184c30f895b0fad 0x5ce2708881071a 0x11dc2378ce70f01 0x147c2c0857f023a) (w 0x1bec07687c702e6 0x33c110870f0f9a 0xc3e880c70b7e 0xa8c2a48aef06da)) (q (w 0x15bc201872281db 0x25c432381810cf6 0xcbc1938a53057e 0x17a414c88ff062a) (w 0x397c2c041738df6 0xe141c1815d0512 0x1f1c1b582bf062a 0xcfc3e686fb02e6))))) (q (q (q (q (w 0x1f3c2f48a57066a 0xa8c43b87c501da 0x152402e80ad0f96 0x1f44002802f0aee) (w 0x320a002c7c90006 0x6d449e402f84ea 0x14ac462405d869a 0x1b6415a8990815b)) (q (w 0x3b677582f70dba 0x29f430883e31769 0x9ba0b9c6c312a6 0x88627684b914ca) (w 0x2b421b1c0890149 0x31c73c436b81e2 0xef618a87968743 0x82a218c4a10839))) (q (q (w 0x184c3cf444586c2 0x11365df86d9109e 0x1e5c233c0c714f1 0x1d5c5a4447b9cf2) (w 0x13be74887688997 0x1b8436286271d51 0x33c38a44f38dba 0xedc64d454b8192)) (q (w 0x152e2a58cf48ac7 0x1b14222472386d6 0x1b8436e862d0d32 0x1cd61518de6888b) (w 0xea42fa8c8f1855 0x33c61447718c3e 0xb1c1538af48f53 0x14d426084d88f63)))) (q (q (q (w 0x6600c81948f6b 0x2086309838d1611 0x221630f85df1df5 0x3832233c46712b5) (w 0x1a1450648a788ee 0x66416748a98962 0x244e5ca85ba91ff 0x2c3c1ab869911fd)) (q (w 0x246e1968299119e 0x10723e1c4870f85 0x2e5c26c495d8c56 0xbbc0d98a42931b) (w 0x17fe2ff86b29323 0x1c3a4f6c6951425 0xd1c3a8827f00c2 0x347c1b5805d0426))) (q (q (w 0x373c72c893d03da 0x1860c482a3037a 0x1f642f386a31e05 0x195435887d700c2) (w 0x1f2a030c7c706ca 0x1867618061179a 0x2ed22f3c18f1255 0xab65df82ad0d86)) (q (w 0xd7a495c009172d 0x396c3e64a0d9a2e 0x213c72c8850947f 0x1132523c8090ff6) (w 0x256a226c47b0d2e 0x1a5c30984df071a 0xc5436e86e114af 0x113673c80c7089a)))))))) (q (q (q (q (q (q (q (w 0xa8c02e87231171 0x1a1c6698bb88e47 0x14e423d8de70d2e 0x295c36e4a658312) (w 0x31c53283151806 0x136252bc5391cf2 0x31c6be4a658d2e 0x119433c4a7389be)) (q (w 0x2c2e24a839b15a3 0x2c3e2dd8ded09bd 0x125433c864914a5 0x1d2a592c32716ee) (w 0x1d2e1938a5316ee 0xabc5868a7f0359 0x79c3924b49865a 0x399a5b6cd270f8a))) (q (q (w 0x29e45894b958a72 0x29e64698697065a 0xb4a589c1e514c1 0x1a7c3128c01156e) (w 0x14e45288881177a 0x62c1cb85aa85a7 0x2ade5298dfa9103 0xf0427889f31485)) (q (w 0x1c5c640820a93e7 0x187c34a86c50b86 0x73c2b747178bee 0xf9c35086af0bd6) (w 0x2c00485990572 0x137c1c683b70b4e 0x184c18a82c1018e 0x1b0c2608bb90dba)))) (q (q (q (w 0xae610485390832 0x107431284a10cf1 0xae614c87950572 0x1b0c5dc86670459) (w 0x34443e7422d8a72 0x2c7430187958fb2 0x191c12a822d083a 0x138c15182b90c66)) (q (w 0xb6429c8ab70532 0x2c02116c7c90fae 0x239430189bf1d56 0x29dc74881210396) (w 0xa0610282990502 0x2adc140822d0f95 0x158a116c4e30a72 0xcca15cc539181a))) (q (q (w 0x2ee436e83070c4e 0x14e436184c10a3a 0x1c5e38b82ac8ac7 0x56a4dfc32d1431) (w 0xf8c2ee4a199b4a 0xb3a1f1c64b03b2 0xcb446981a10d32 0x2f56247858c979b)) (q (w 0x300a600c0b701b5 0x1a6419688ff0c62 0x19e247fc5390f66 0x12547654c198ca6) (w 0x25746398c9a984f 0x2b924aec539176a 0x379c58183911b92 0x30ae2cd8189127e))))) (q (q (q (q (w 0x2bea634cd171565 0x27560de83c113aa 0x228a57dceed1975 0xa2452948a3837a) (w 0x1c541a3875498e7 0x219416f886c9903 0x1052641cbdf140a 0x339c2bf847708de)) (q (w 0x1c3c074811d024e 0x243415f801b0e32 0x323e1518aef06da 0x1a2425c863f1855) (w 0x1f3c649c8651a22 0x326e3e386550a92 0xaec65dc0050fb1 0x1ffa64dcc9b197b))) (q (q (w 0x3a246154cc5800a 0x10a41cb8553082a 0x291c49f8df71926 0x3c24002844310a2) (w 0x326c3fd8837089a 0x331a226c2bb0caa 0x323c39184130646 0x1524151805d06da)) (q (w 0x21940d98a388827 0x206c2a48bdf140a 0x1442b44138826 0x20e43fe84130e47) (w 0x104e15d844d109e 0x113634487ad1ab5 0x2eba3d6cc5911c1 0x26323fec2050516)))) (q (q (q (w 0x29e4370869701b2 0x238241bc32d11a6 0x20da4c6c58102ba 0x15243e487cd0f5a) (w 0x35823d6c7d50826 0x14ac2c24837978a 0xdda523c4771473 0x20dc19d8a7984be)) (q (w 0x2aac3be8e7e8677 0x160c6a0846f106f 0x30ae0b78549162e 0xfbc4d147f18fe2) (w 0x2bcc10785ad0b52 0x8d44628bc506f2 0x147c3be8d171566 0x291c2c1858108de))) (q (q (w 0x1fe458b816f1556 0x1fc4615865509c6 0x20da1f7c4130f5a 0x3504209c583164e) (w 0x152458b816f0fe3 0x1eb41f787f71347 0x1d340318df287df 0x90432187a70e1a)) (q (w 0x21b43788dbd1aea 0x247c19f836d01e2 0x1f52321cb171d92 0x39221f7c7d707de) (w 0x35042c08af50a3e 0x2bd41de47a78006 0x13b46ef80b10f4e 0x147c73c80c71152)))))) (q (q (q (q (q (w 0x6240018d410b02 0x1e9e4ce87c4877b 0x39e436c80c719e5 0xa745718d348f5b) (w 0x19540b687b715da 0x147c2bf8ba108da 0xe3430984290f5a 0x1f642cd893f1606)) (q (w 0xef40c482bb000a 0xef63e683ed0a92 0x147c3e4832d151d 0x1f22454c5490b02) (w 0xef4454815d11c2 0xef61f787cd0f8e 0xfbe1a780ef1205 0xef63ea83bd0fad))) (q (q (w 0x22a62a48b170fe1 0xef4481c16f0f8e 0x1ba470e8a60877b 0x166c1bc83730672) (w 0xef61de87d4923f 0x29e2530c5e91d1d 0xd1c76c4a798682 0x2b8e151836b06da)) (q (w 0x160c0ae8a190f71 0x11b422e849908b2 0x2d1c502445d8e96 0x2044416882317be) (w 0xea45da8ae308ba 0x35c415d8a73110a 0x1b1434b868d0c3e 0xcd446083150d86)))) (q (q (q (w 0x15245df86bd0dde 0x20145318c2088bb 0x2ddc2fa838d0cf2 0xcbc4428ed5161e) (w 0x1a54460861f065a 0x1f345df86c50d2e 0x1af4375863308ba 0x170222ec549177e)) (q (w 0x2b8c15f836b162a 0x294a1b5c2a306da 0x19e20afc15d02be 0x1af437586331d66) (w 0x152430f815f1426 0x16042bf846d0f9a 0x1f1c2a4845d0a3e 0xb3426f415f877a))) (q (q (w 0x33dc33c445d94b6 0x18cc0b7837904ba 0x2efc35e861f0dd6 0x1ee62a488c1062a) (w 0x57c3dc851f128d 0x82a0afc7d5077a 0x2a4c5c9428b8516 0x58c3dd87df077b)) (q (w 0x1fd41938a5302da 0xef43f047b982ba 0x294c0b681630f7a 0x2a21dec803064e) (w 0x1f5a4a3c08d02ea 0x7aa531c3150f3e 0x9b458181f10392 0xfbc1a48757030a))))) (q (q (q (q (w 0x2b8c4a387e095c7 0x2aac3be84150e92 0x294c3de82351526 0x202c4018961064e) (w 0x2c9c3e38a63101e 0x10d420f86130b06 0x15241188631087e 0x1ee453183bc8fc3)) (q (w 0x10d421f87e102ba 0xef630982310c62 0x17542e981d907cd 0x1ffc0eccac50c22) (w 0x1fd420e89bb14a6 0x216221fc4e31002 0xc54531847b0cae 0x201232bc5490b06))) (q (q (w 0x203c20e8bc9158a 0x1bac319843f0cae 0x1a5c35e86c30a92 0xef436c868d0d2a) (w 0x27e441547b98d62 0xc541b5847b1036 0x299c0ec8a5288f7 0x57423d8803083a)) (q (w 0x1bac319843f0f72 0x1a5c35e86c30a92 0x1b646b8868d0d2a 0x76635884e3077a) (w 0x7641dec32d0f99 0x18442e941d982be 0x2445d784570926 0x26ec662443f9526)))) (q (q (q (w 0x299a3dcc5491002 0x1ee432b87e1800a 0x1af434b85490dd6 0x1ef232bc4170f66) (w 0xcbc529816d087e 0x57423d880314ce 0x1bac31987b90cae 0x1a5434686b10a92)) (q (w 0x1b1435e86990d2e 0x7641de84170f66 0x2445d741d982be 0x11b43dd80919526) (w 0x16042bf815d02da 0xc9c1978a530ff2 0x147c27187f51e12 0x33c740443f8a7a))) (q (q (w 0x1a2415182a710fe 0x6246f38163058e 0x2e9a23dc82b1006 0x21fc00e8ddf0276) (w 0xb1c34488f1054e 0xdac3cb81891bce 0xc9c0488a528277 0x121c3de8091865e)) (q (w 0x1f0a32bc46d101e 0x195c09d88590122 0x574236847b083a 0xc542a485810afe) (w 0x14d429e843f077a 0x2460af81d90a3e 0x1c6209dc4671cf1 0x1a1420a8ddf0192))))))) (q (q (q (q (q (q (w 0x256c2d48aeb0842 0x150c2a381890f1e 0x1e3c09285810b0a 0x26ec39141d98f3e) (w 0x1b7435e854910b2 0x10fc09d87e0887f 0x1bac34b86e10c26 0x4ee36e86bd0a92)) (q (w 0x10fe3ed89610f6d 0x2a3c09d44678a92 0x4ee0af80910f8e 0x203a23dc15d0709) (w 0x169c0c4842117b6 0x21622a1c86d0b52 0x18c410685431aee 0x1af433f86db0c26))) (q (q (w 0x15243778a9710da 0x144f087d88a87 0x150c19a847a8a8f 0x26342a485810afe) (w 0x1f1c09d851f0a7a 0x2460af80910a92 0x16a42d3818b160d 0x1ddc72589150d0a)) (q (w 0x2aac32d87810eda 0x15242c18d411792 0x2443e6413b971a 0x11ee69a877c8123) (w 0x150e1bc89990cb6 0x2c9c2a188371001 0x152458b85831a82 0x57c048831502de)))) (q (q (q (w 0x12e402089148a87 0x372c70988c50a12 0x369c0eb820b041a 0xcd431987ff0fe6) (w 0x1bbc37589bb115e 0x1ccc34c86bd0d8a 0x3c7c59386dd1ae6 0x160c6a08bc90a3e)) (q (w 0x1fe40b78b170b02 0x1df2284c4e31002 0x16a66a08ca11556 0x152458b87f10a11) (w 0x57c048854302de 0x1e7402084ea8123 0x3a3411d868910fe 0x49c32f86650582))) (q (q (w 0x353c38745098afa 0xafc06780c90d12 0x1e0446281831d1a 0xc545298aab046a) (w 0x2c9c1a485491a82 0x26ea2a1c5490b06 0x1f642bec8df15aa 0x2aac20a8767000a)) (q (w 0x160c5938d4106d6 0xc5419682350a92 0x1f242a187db14a6 0x2fda2a1c32d0f8e) (w 0x3a3416087a30d06 0x14ac09385090a46 0x61c04f45098a92 0x19fc57f82c1057e))))) (q (q (q (q (w 0x1f6437588a50d06 0x15240b18547000a 0x15241b5832d062a 0x1af4591409f862a) (w 0x1f1c04f87c886d7 0x27e0af8543065a 0x150e4dd86811c99 0x219204fc09f0f99)) (q (w 0x1c8e4dd86578d02 0xcd41c18a9308cd 0x1b7435e86c50dde 0x15240af85810a3e) (w 0x76c6584467813e 0x1e7e53286dc8f3b 0x1b7435e89bb0fb1 0x2a643b3857c8f67))) (q (q (w 0x237c69a823d037a 0x26743ec85471c52 0x143d9851f0afe 0xf8c20e45478a92) (w 0x3643b3c00f07c7 0x1b0c55984db01ae 0x18b4315868d0d2e 0x1b8436e8d730f66)) (q (w 0x1f6c3e385470a92 0x246048809f02be 0x38522a3c1bd1c51 0x69c2048baf00b2) (w 0x25bc2f183d50302 0x1f3c20e83a9011e 0x5742a485470fb2 0x255c4fd87a687ab)))) (q (q (q (w 0x27c2a480910a3e 0x3592048c7cd08ce 0x22a4400409f837a 0x2440b7809102be) (w 0x80e101876288cf 0x15242c184730b51 0x246048846702de 0xdae4dd836b13b9)) (q (w 0x1f52233c1750711 0xcd453e40918122 0x1e9e31a809e8b53 0x2b2c72684e71149) (w 0xa4456b44e78c6a 0x9c415e42919692 0x28e215ec37906e6 0x1bec3e647b388fa))) (q (q (w 0xb1a3dcc5770122 0x1e5a3ddc12b024e 0x1ec60c48de70f62 0x21fc079851119bd) (w 0x27143418689054e 0x1ec4092811f1ada 0x19744a581f10076 0x15fc0ec847d0902)) (q (w 0xee0b181890f76 0x76603183971505 0x185c3d882f91c45 0x2b2c6fb8e2911be) (w 0x35045e48aab171a 0x143ed803b0fb2 0x231201dc0030576 0x1984360826304da)))))) (q (q (q (q (q (w 0x2c9c78f813b0dd6 0x16042c18aab0a3e 0x395209dc0031a82 0x21fc57742f986da) (w 0x19761b6871905f2 0x1a1443683471a65 0x40c58d8f122a 0x1ef620a8a950cba)) (q (w 0x236a148c32d0521 0x14ac291841505f2 0x766678845303b2 0xbe631e863b0f79) (w 0x11cc2bf851f1599 0xbe4378834d0f7a 0x11f4295857e85f3 0x196c0c581ea8f7b))) (q (q (w 0xb7c2bf80410f06 0x34d4291891509da 0x76417c84b9152e 0x1f1414887cb06da) (w 0x4ec0ae816312ae 0xec3de87c9065a 0x15243eb87cd0fb6 0x18dc1e388928077)) (q (w 0x1f1c3dc803a8277 0x76658b84128077 0xea148c08d0ff9 0x15240ec403b9206) (w 0x9a41bc41d982de 0x8f42be42f98642 0x22921b6ce2911be 0x86c09743c785be)))) (q (q (q (w 0x9b403e89dd1b76 0x39c0a089290eaa 0x22940dc86810d82 0x38a446f89bb06da) (w 0x1d8c3be86350a8e 0x148c2c184730ebe 0x1046c7407d8b02 0xe8a097c4eb09da)) (q (w 0x12044ba83f700c6 0x7ac16f87ca8827 0x25bc00281811466 0x13c407187cf0fb2) (w 0x1bac19a865b1c96 0x4bc3ba868110da 0x1204239807d0ea6 0x16042c187db0a46))) (q (q (w 0xec3e387b90a92 0x1f42a48d4080fb 0x39841368cb880fb 0x18c541801f03e2) (w 0x1c8c25d886d0e32 0x4be3be8749082a 0x23f40f882df1ab9 0x19740318a83003e)) (q (w 0x114c09784ed082a 0x11ce095850885bf 0x16ec2de859f0c1d 0x7c41c686130302) (w 0x9dc0328a230cca 0x1bec3ed406587da 0x3a5213bc5770122 0x4bc3e584ed06b6))))) (q (q (q (q (w 0x1dac20983c305be 0x148c3ec87c90e9e 0x114c39187bd08e6 0x58c3e2854919e2) (w 0x168c00182770f8e 0x4be3e6807d0076 0x219c69a8ced06d9 0x26ec34086350a8e)) (q (w 0x30441b142778a92 0x35c007838100d6 0xd8e249841c85bf 0xf0e3e7895707aa) (w 0xbec1e186d117b9 0x2141ab861305be 0x16d449b82bb065a 0x178c00281a9034e))) (q (q (w 0x9dc3ec859f12de 0x1f141d485490f7a 0x255c3ed87c70f9e 0x4bc37d815d02c6) (w 0xec03e85770122 0xcac278403b8f9a 0x1f643283c10d0a 0xec6a081d90f8d)) (q (w 0xee01d816f0a92 0x4be54b886d17b5 0x10aa0ecc12b1c5d 0x63467a87a3159e) (w 0x33c3d488b9121a 0x2aac55a877d0cba 0x6366a08f150546 0x19fc30b8cb90ddd)))) (q (q (q (w 0x2a0c00a85ab0b5a 0x148c20a865d072e 0x9de3de845319e2 0x1e0216fc3510de1) (w 0x1a0425c87451bde 0x353203ec86500fa 0xc7c4d783730472 0x26dc5e242399556)) (q (w 0x318a15ec77d057a 0x9741bc432b8df6 0x4be106812e8787 0xd5c436820d17b5) (w 0x36cc15643d5866a 0xcac33a846d08b6 0x187c2fb86fb0532 0xcae064890c855b))) (q (q (w 0x197415687a90fad 0x2aac0c684150fb6 0x15246a08f150076 0x1bec48d418d8546) (w 0xa5c1ea83808827 0x104c3ed843f02ea 0x6343e4832d1556 0xec1f787c51a82)) (q (w 0x1f120c6c5490f9a 0x2d2a1eac4131a4e 0x180c4ab828314a6 0xf1c46f428382ba) (w 0xa0c3ed8e290c6a 0x143ec8c830f9e 0xfbc3e2803b0576 0x4bc1ab42838a92))))))))) (q (q (q (q (q (q (q (q (w 0x1ef414b8381066a 0xcb41ea87db12ae 0xfbc3e282830f92 0x1f340c6815d0076) (w 0x9dc3ed412f8a92 0x17942f587cf0fae 0x17143ec8ef70be2 0x36f443686f109d6)) (q (w 0x4bc01d8549067e 0x2adc4808120825f 0xab437d82990c06 0x6362a187da8243) (w 0x147c03e87cf0242 0x160c2c08d4108da 0x152415d80050fb2 0x1f2c01d81e30f9a))) (q (q (w 0x241c3ed4121825e 0x11450284e70f9e 0x1f5c0e882ed01c6 0x35c3ec8739001e) (w 0x4dc1968ea704b2 0x1f342a487c91cee 0x9de09787cb0076 0x5743ec8a010319)) (q (w 0x9dc15d8121000a 0x4bc3e587cd0a92 0x350411c85828243 0x11ea0c6cb171e2a) (w 0x1f40c6876f0c6a 0x143ec8d411e2a 0x4bc01d81e30576 0x17f4443418d8242)))) (q (q (q (w 0x1f66a0807c8473 0x23940e88b7f1165 0x1eba13bc25905da 0x38c38f87c5043e) (w 0x274a13bc25904ee 0x160c6a08d4d06de 0x21b437888670c82 0x1f413b8335152e)) (q (w 0xec09081e3162e 0x6343e4812f0f96 0x1f463a87d880fb 0x4bc3e5803b0fb6) (w 0x8e427387d680fb 0x1f3c6cb87b700ea 0x38c05042398e46 0x8e43ec894303a6))) (q (q (w 0xec0c687c900fa 0x1524090812f0f96 0x173201dc12102de 0x1bec467407d8776) (w 0x2442050c32d1d4e 0xd7c10f41218bfa 0x63669387ca825f 0x87e63482851415)) (q (w 0x1211cc0b901b5 0x1f22141c96f0342 0x39943e387d714ae 0xdbe5ca87cc855b) (w 0xec732815f055a 0x213c4518808878f 0xf5642887fb1032 0x1be43e38a570fad))))) (q (q (q (q (w 0x1f6476487d687df 0x104e3e787c70f96 0xec73282ad02bd 0x1b0c7428574887f) (w 0x1f34469828902f2 0x22f4609843f18d2 0x138c732815f0a72 0x1f220afc4130076)) (q (w 0xec1ea83ef87de 0x1fec6e3881887ab 0x1a82239c03b10a2 0x1b3c65986af09aa) (w 0x129437c8c050cf6 0xb4c18a82cb0786 0x1be445e815d151e 0x57c1ea84730a72))) (q (q (w 0x168435884e30826 0x2442398e6482bf 0xdbc21f40918076 0x242c3e542d38122) (w 0x57454783150787 0xb4c1ea8539117a 0x1be4358815f0c1a 0x27543e3415f8122)) (q (w 0x2ffc3e487cf0fb2 0x57c30f8bb90d2e 0x2c3a169c0910a72 0xcbc1eacb25176a) (w 0x1be460182d31022 0x2ee434b86c30d2a 0x24429c815f0c3e 0x187c37c8c03077a)))) (q (q (q (w 0xdca169c09102be 0x10c42c9441382ba 0x9742a08b0b0863 0xdcc0ae8c6f115e) (w 0x1be46018315067e 0x187c5dc86c30d7a 0x2440af87cb0a72 0x156c32b409185a6)) (q (w 0x12ec5d3415f935a 0x2e9a169c865140a 0x12ec57f82bf030e 0x219450286890d0a) (w 0xe8c1398dd4887f 0x1e043c5876d091a 0xfe41fd84210ea6 0x1f521d1c5570aa6))) (q (q (w 0x1c545e244738076 0x1a5c36183d488f7 0x3254406832f0d2a 0xec15687cd0c3e) (w 0xab623986f90a72 0xab41e383bd1929 0x11ca156c4730a72 0x5dc49343c787de)) (q (w 0xe8c5da839b07ab 0x10fc53983c10a82 0x1f243e787d90f8a 0x1be432a803b0006) (w 0x1a5c64a83150b46 0x203435e89ad0d86 0xb641e387c70a72 0xe8e15684730122)))))) (q (q (q (q (q (w 0x15042a98123123d 0xddc18c8b12878f 0x154c37483c70246 0x18fc44082d30a82) (w 0x37dc3ca8a43046a 0x1f5c634815f0b36 0x14e416c87cf0fb2 0x2441d186f9055a)) (q (w 0x19e2169c7c708e6 0xd7c77586490492 0x345c3ef8be918d2 0x1c941ea83f8878f) (w 0x1f3c3ec87c50782 0xecc5da8495078e 0x1b0c22e89ad071a 0x325440686970d7a))) (q (q (w 0xab41d182d30c3e 0x11cc37c85390122 0xb4e29c8dbe8123 0xe8e4a688d51359) (w 0x309c1e3cbed0839 0x1be429c83a30f8a 0x57415682d30747 0x1be404884a5117a)) (q (w 0x25ca048c4730a72 0x164c2cc846d15a6 0x1f6c6f087d6855b 0x24465d87cf07ab) (w 0x343c0f382ac87df 0x1c8c31a85410ab6 0x1f3c29c803b0fb6 0x1b041368202855b)))) (q (q (q (w 0x26ec1b5836d0372 0xab43e642039c52 0x24430783ef1976 0x1f32156c4730d62) (w 0x11cc156836d8dfa 0xcd40bd8386855b 0x2774376825d144e 0x1af43ed87c70c6a)) (q (w 0x31b41968c030c26 0x24423982ad0a72 0x2f0a156c7cd0fb2 0x343c2e680e30cfe) (w 0xf0474e88111366 0x20b441788230c6a 0x24415686fd0fea 0x184c4ee42ad88e6))) (q (q (w 0xf5604883d487df 0x18545658ee70b91 0x166c31a8b8d0c2e 0x1fdc41e883907f3) (w 0xf56156809107aa 0x277433184250ea5 0x356c0e282710e86 0x21d419c8341067e)) (q (w 0x173469a867f007e 0x114c31a8d0f1366 0x4d221fc3c11002 0x3cc29780b10166) (w 0x1cc43c8821b043a 0x6fc20a875f0f46 0x173469a8c79084a 0x114c31a89dd1366))))) (q (q (q (q (w 0x57c6e387db04ea 0xec00183c1087e 0x2740f840f38b46 0x86c10c848906f2) (w 0x29d43a987a30f16 0x34d44ee8c79084a 0x20f404ec63504ea 0xf542d180f30fee)) (q (w 0x1f6415680910076 0x4d601681aa81e7 0xdaa10dc38d14b5 0x87629c80570ab6) (w 0x874513817b1a11 0xdb43ed85390f9a 0x1f5c1fc87c6843b 0x11cc3e3821d0fb6))) (q (q (w 0x198a10ec09101e6 0xab631a836b189a 0xdae20780490809 0x388c0a084230261) (w 0x13ac27682030d82 0x151c71489bb11be 0x16342cb854102ba 0x18d469a865f08da)) (q (w 0xc5430982ad04da 0x1a5c1d4879f0db2 0x31940638bff0962 0x4c61b687db0a72) (w 0xfb401d809d0fb5 0xbda04ec1310b46 0x27410e413181fa 0x3cc04887c708e6)))) (q (q (q (w 0x338c6ad40918fb2 0x237c1a483cb047a 0x21dc5658a311a6a 0x2762cd86350ab6) (w 0x1a44529837b1745 0x2db411640f38d3e 0x1ac427182810f96 0x50629c8ab70076)) (q (w 0xb6c050818d0f89 0x1f3401d8e650282 0x2720a0c4730122 0x1f6c3eb81e30276) (w 0xe943cf409d9116 0x2743e488ff065a 0x1f3437e86350f2a 0x14e40a087d70fb6))) (q (q (w 0x281204ec09108e6 0x85a0a0cd110dd2 0x80e32f8d290c2a 0x373437184e50d15) (w 0x333210bc59b1a22 0x2ac450a421d82ba 0x8b416e8216845b 0x13a469b42179486)) (q (w 0x18d4565833f0de2 0x19fc27485c6845b 0x129476683c6847b 0x1f143e7828185a6) (w 0x1be419f8e19042e 0x1f6a10bc7d70a72 0x11cc3eb8217045a 0x20842024217813a))))))) (q (q (q (q (q (q (w 0x180c2528bb90776 0x21b43e786bd09d6 0xd0c2ad815f135a 0x11343e4415f8a72) (w 0x1ba413b8b1f10ca 0x78c19a83390282 0x5063208a430f96 0x10c2116c6f90ac5)) (q (w 0x8b410e86f90e4a 0x87629c83650576 0x3442116ca0d04ed 0x14e414041418282) (w 0x150410e42818df2 0xa043e781411b9a 0x57c3e2822d0f92 0x1f5c3e586f90a72))) (q (q (w 0x85c239809d0122 0x34cc0c787c88283 0xce41a082771ab6 0x57e3e581e3066a) (w 0x9e41ba8ce113b9 0x163c0ae81770f6e 0x21d446f86bd0a82 0x1f14101846d02be)) (q (w 0x28c475b8d350796 0x14e40f18acb0276 0x1f5c3ed86350b36 0x27404882170282) (w 0x1c5c406409d88e6 0x506732813b8a72 0xd3c3e686fd00ad 0x156c2a1415f88e6)))) (q (q (q (w 0x1f6c3e588b10f8a 0x11cc0a0815f0f9a 0x57e01d8091013a 0x1bf446f855b00ad) (w 0x5040af87cd0fb6 0x274048803b08e6 0x4ee37c813a80af 0x31dc43a823d11bd)) (q (w 0x27720a0c635067e 0x1d0c13887530c32 0x173401f81c51ab6 0x34d41e084531366) (w 0x57e1a083390c6a 0x1a6c2618e2101b5 0x14e42fe8bff18ca 0x19fc0af8874838b))) (q (q (w 0x5040e287cf1a1e 0x11cc09d87db0c6a 0x27404881e300ae 0xcfc4ed40578576) (w 0x1bf45e641418c6a 0x2ffc34d812082bf 0x5060a087da8243 0x1c8c2ad812f0f89)) (q (w 0x1ce406b8331001e 0x5043e58ca504b2 0x57c3e681210f9e 0x4ec3ed87c90342) (w 0x24402b84730a72 0x263a02bc7d9013a 0x1402b409186aa 0xce418c8372813b))))) (q (q (q (q (w 0x243c5d682e28243 0x1a442f88cea825f 0x2a1c16a41418d36 0xf8c496415f8dbe) (w 0xdbc23941c58f32 0x15040914203813a 0x1f1c3eb87cf0c86 0xc5419f83730caa)) (q (w 0x11cc37c8539151e 0x29c2091c203013a 0x2ee42cc8d3f0c26 0x1aac29c8ec7169e) (w 0x5440a68592842f 0xd0c17b825b0f8a 0xa443db4151866a 0x5740b0816b0f8a))) (q (q (w 0x19ac336815106e6 0x3b120a8c6f90c4a 0xeec1c687c51666 0x177426f89ad0a82) (w 0x1a5434b86bd197e 0x75c32386ab0a72 0xc540a8421d8f9e 0x85c10e8bb90dba)) (q (w 0x1aac68b87c70fae 0x15c0eb8647055e 0x11cc29c86f918d2 0x80c09187cb013a) (w 0x1aac4e7856e842f 0x31a432381db055e 0x273c2d48bb8843b 0x1aac18a81510f3a)))) (q (q (q (w 0x31a432381db055e 0xf8a0a8c6f9043a 0x1b846b986c30c4a 0x3c63481510dba) (w 0x48c3e586ab0df2 0x85c06b80d90406 0x11cc04e853900ae 0x8842a985688247)) (q (w 0x3f407b800f0022 0xde41b0833901c6 0xabc18a892d06e2 0x62c010415184ea) (w 0x1c3c0da88fd00c6 0x328c13788c5082a 0x4ac08f812919ce 0x113c1bb83210632))) (q (q (w 0x8613a833f18de 0x328c30987331189 0x47c09486df19ce 0x254c10683190256) (w 0xcd41af837106ee 0x76c07e815105ee 0x843e586ab055e 0x114c01b8db50f8a)) (q (w 0x1f3c3ed800f04ea 0x1ac430887c70fae 0x3944010421781b2 0x862298275067e) (w 0x5440af84390dbd 0x3a6c3e280210f96 0x12c434d838d1422 0x2ef434886970d3e)))))) (q (q (q (q (q (w 0x184429c805714a2 0x114c3eb87c70d62 0x48c10187cf0fb6 0x85a010c473013a) (w 0x14e402b8021018e 0x80c04e857308e6 0x89404a40218246 0x29605580a5080e)) (q (w 0x13041d281c502bd 0x1a4434b869f0d36 0x2ae29c8a51177a 0xb4c25283a30405) (w 0x1be429c88bd02ba 0x292091c02108e6 0x1edc253808900d6 0x4c2052c15d02d6))) (q (q (w 0x1f2c35582af03b6 0x2941bb8335067e 0x3c1ee8db50f8a 0x9d405580d701b2) (w 0x15c09187c70fb6 0x80c2398021013a 0x90c0c681e68043 0x15c01d87cd026e)) (q (w 0xee010809d08e6 0x17c437c84a5043d 0x123c65588fa814b 0x754036856f081a) (w 0x125465740ab87ba 0x345c2f58c69043e 0x15c27186f90a72 0x48e010809d08e6)))) (q (q (q (w 0x9e40f980690f6d 0xc541668c6f04ba 0x4de18a84128263 0x2a4261809509bd) (w 0x16403789a7001e 0x2545de40a980d2 0x1edc04680a90146 0xdcc12e827902ba)) (q (w 0xc54198892d18de 0x4ba051c33f0a72 0x339c46240a9867e 0x47c190831908f2) (w 0x1ccc63786650256 0x3c428c8748825f 0xacc17180a9001e 0xcfc22785bf0542))) (q (q (w 0x2a6c30987331256 0x14e402b869f09be 0x840f1809d08e6 0x1f1405182d10076) (w 0x1f3c09187db1c32 0x11cc04e80210076 0x2a432c8b188147 0x1c543a1848b072e)) (q (w 0x8445e2874d0eae 0xdcc4db83770242 0x3c6229833f089e 0x1b7c6f286bd0e8d) (w 0x47c18c861319ce 0xcfc637812f0256 0x107426082b8823f 0x97449a84a3092e))))) (q (q (q (q (w 0x1edc0348089023e 0x75409880f102d6 0x1f140078453006e 0x3643eb87cf0fb6) (w 0x16fc70c80a301ae 0x274239853900ae 0xec091802103c6 0x1c74071814e8077)) (q (w 0x15c3e581d31286 0x28e01d8021013a 0x250c07e80e3050d 0x3643e5800f03a6) (w 0x15c01d80a301ae 0x1e6201dc021013a 0x2aa051ca510282 0x35c06c800f014a))) (q (q (w 0xec2f885390146 0x11cc02b809d0042 0x1b7c2d982d48043 0x138434b869f0077) (w 0x18c23d40a389b6 0x31bc0f581f1036a 0x14e41de8b68814b 0xdb40108473013a)) (q (w 0x1d9c10540ab88e6 0x1b14361862b0c5a 0xcb463686e10d1a 0x35c06c87cd0dfa) (w 0x27429c859f0156 0x2ae02b802108e6 0x16ea078c3b30b75 0xcd466081730d92)))) (q (q (q (w 0x187c75e8ef8823f 0x4862cf880d0bbe 0x1f1c3ed827518dd 0x1be409041238156) (w 0x15c18a892d0246 0x11cc04e85390042 0x27429c80a30247 0x562051c02108e6)) (q (w 0x88426f85410186 0x3f400780110766 0x24c1b080e301ee 0x1f140ae83350672) (w 0xabc6da837906e2 0x1f2c13a84530d56 0x1f1c2cf84e30fb6 0x11cc29c8121013a))) (q (q (w 0x28c05580570042 0x2744968329062a 0x30e0d480f08127 0x3c078cddd0f89) (w 0x1aac157899b1b6a 0x167c3ed87cb04ea 0x15c04e87c70042 0x1be436986cb0186)) (q (w 0x2742cf892d0126 0x15c01084730156 0x39c38f40938146 0x1c34057800f01e2) (w 0x16fc11a81c90e86 0x16c454640e78f96 0x82c36286df0c26 0x18c02f81b301ce)))))))) (q (q (q (q (q (w 0x1aac15781f103d6 0x167c3ed87cb04ea 0x60429c8c9500ae 0x840d381a90f8e) (w 0x24c16b80e7813a 0x11cc055809d0146 0x604446812e8127 0x9d422980a506ee)) (q (w 0x1f1c00787db006e 0x48c64a833f089e 0x36406b80210a72 0x11cc055809d0126) (w 0x75c5158d8c8147 0x24b43e5800f0d56 0x15c010859f0596 0x29604e80d901ae))) (q (q (w 0x3f4222811f05ed 0x76c13a8db50f8a 0x3c3ed86ab055e 0x1ac43e387cb01ce) (w 0x325406c80d70b3e 0x27404980a3014a 0x8429c80ab00ae 0x1e4a049c7cf08e6)) (q (w 0x93c0fb40a380b2 0x25c41058a1710e6 0x7ec0518bae814b 0xdc43db825d011a) (w 0xdcc3e2815d02d6 0xe3418a833f1c32 0x170c19489710ab2 0x24b43e5859f0bca)))) (q (q (q (w 0xac4052800e8147 0xea052c6930566 0x14e4652845f0146 0x29423980ab12fe) (w 0x170c04e81a10ab2 0x167c04985e50346 0x1a8201dc0570042 0x16dc36780a30d56)) (q (w 0x17942e181a1014a 0x1a40fb40a38b3e 0xdc40b5825d0f6e 0x3b8469d406986e6) (w 0x71c47882e709d2 0xc643a687430152 0xcfc39980690642 0xdc0d081e30fb6))) (q (q (w 0x15641c685e50b7e 0x28c39c87cb03aa 0xec06b84d5001e 0x25fc2ac81a30276) (w 0x167c0d085b70c26 0x11cc049809d0bca 0x1f3c05580570042 0x330c1ee84048077)) (q (w 0x2e943da80d7001e 0x2740d484730a72 0x178c2da82830c5a 0x167c01d896f0752) (w 0x20c2010c0570042 0x20ba01dc6f30df6 0x215439140578e46 0xec41f885f10c2))))) (q (w 0x20b402b882280d3 0x1a444786f70a92 0x12e4573403b8076 0x5bc65b844306f2) (w 0xaf 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,15503622231),(3,220453289377796),(11,1783460090746355756),(12,10773348923201055662093),(16,14295179351),(17,792726454290980997),(23,508960088569323561),(29,9482662391760221298752),(39,1035941177416278159),(43,34396046290712369181601671659731296316),(46,30240126918697),(48,633900564638585648637884948533),(50,5030631862141673035567899817091089),(60,227804543495808927872617447441),(61,855787295844262042),(62,109408789782566),(63,441397847418920998),(67,77380144655278989490208928),(69,539804728798110070748749037703),(72,9224241334949502181530),(74,13221855373),(79,495452587550908438),(80,1085473625350774953),(86,29319882625419318772744236),(97,8707894651364685815941),(104,382851052867166270),(111,14228553877),(112,123160269340830),(116,1783478785061494816),(118,5192905991532160519939202370289814),(121,7785395297749644419233),(133,1013430327111630998),(135,74357793388417197140197542),(141,648580473110831136),(153,8523332621290513662121),(154,810742502202318989),(155,103914653884478),(162,1085497268072390852),(179,62128916783121),(200,454903698095767557),(201,10773132750418941878293),(203,192968183365676),(236,51130982113313),(243,106113677393950),(244,869299194304921649),(269,9445795941160196538437),(275,77379369892026792298029119),(284,98966449594500),(287,30239925592079),(293,105015844151468),(304,292763115857379348),(309,1013410532815003712),(311,119687825511375798970826793),(319,33852284393686771224117264),(325,1085469776657350801),(333,1085478022457639057),(348,8412728724639796789448),(350,34155475169369098644021280),(367,60479448145951),(374,104465886920854),(378,1107989974220185750),(380,35737148137504),(381,81368155865140),(382,418877101442646084),(383,1107986125795016852),(384,1153027619761234080),(389,119859586490514),(391,1108009767241474203),(392,192970331111500),(402,1031430430090764457),(405,32989040254995),(411,32989308690452),(413,1819489987276906528),(414,35737819283487),(420,6308716575),(427,106115691282591),(431,105015642783903),(433,981899631423725713),(435,1031448572636536996),(436,16711950420),(437,1044949476249731207),(461,8892344075504718569632),(464,9445723839577706635305),(474,954878033323925636),(481,100059920695328),(484,9445746395516042289312),(487,16712122432),(503,130299712036912),(506,69822697967620231667458117),(522,224306412503116),(533,62129655119919),(541,16711950551),(549,1819489987679658030),(554,1121528813736067272),(563,9445602264932790034577),(601,16711606336),(606,14942268070955837972498),(613,33854018585804027250196524),(631,1040437629076996246),(633,77380144776877828696440991),(637,122060220711062),(640,1013428127551529110),(645,1085493419378811056),(646,12080291861),(647,968378385771675798),(656,53332421550112),(659,77380144848953015792959657),(675,508963389050380329),(677,274748717414916102),(679,436893149621911583),(695,1071984270166769830),(708,1126023616867565729),(714,9445746397715132317841),(718,222108194734179),(736,17531453764973553806098438),(747,55531042119757),(749,1108003719121903763),(755,250081419315593285390900969476),(759,16711999657),(767,1153058410315260105),(785,8892375604550803300525),(796,508963389318815791),(858,136905708413160),(859,16711950549),(867,9076816018191838306482),(883,74357830281905344559308966),(895,136905372786913),(897,136904298913985),(900,213856219611140),(901,53332018872340),(902,216055242866692),(903,218254266122244),(904,1153027620096827559),(905,213858904293420),(906,222652312633348),(908,224851335888900),(909,959366236768223379),(912,3350793),(913,508963389050642505),(915,3186967),(917,3252503),(919,140753327587507),(920,3350807),(922,454896551404675113),(924,1031427681043259561),(925,3252517),(927,5704687637),(928,8560329690577946525758),(931,67077793103919),(933,77380144848943670346916029),(934,216057927548972),(936,217707194990636),(938,222105241501740),(939,224854020571180),(940,167679415926828),(948,1040435979809554582),(951,1819516376227160096),(952,1085493418573504660),(953,3187015),(955,3252551),(956,3318087),(958,222657145061452),(959,224307217989731),(960,217709342736460),(962,3318111),(963,1153054010456580296),(964,9445777926762090168493),(966,1153058958325751982),(967,486444288650321940),(971,454900949786730537),(973,9445746386169320177694),(974,1040435979809603719),(977,4021840617514677665836),(979,508963386433019926),(980,55528894382085),(981,8560329705973257527462),(982,633896634854998730781409845289),(983,824246153117745284),(984,250089278182088114108220383238),(985,62128917159968),(986,14698586308),(989,51130847756321),(990,62128917299277),(1012,117658348167263),(1030,1126032413363544284),(1065,1319616817119240233),(1073,35738154885151),(1076,508963389050462239),(1077,67626139820100),(1078,6308913214),(1079,463909248217432086),(1080,2028384578034299038793861311807492),(1082,67077793439806),(1084,102265185853589),(1085,67624126308374),(1086,51681207705622),(1089,34088551882774),(1090,8892371100948692893864),(1092,959382182841196677),(1093,123708548587550),(1096,8560329699926614810820),(1098,140754200109225),(1099,292766963879641105),(1100,454910297179234340),(1101,128101158518856),(1102,1085495068914892996),(1103,74357498236005668642955430),(1104,1040449725718405270),(1105,463926290647785513),(1107,454916893846347846),(1109,70126147164364328548991108),(1110,999917328266420359),(1111,67076518060087),(1114,135802303979668),(1115,106115355779241),(1116,30240126828564),(1117,30240126607365),(1119,16712007863),(1120,1153054011127726268),(1121,62129319837744),(1122,3320765255823988736044),(1123,17181909207),(1124,968374537145360519),(1125,17181909175),(1126,117110606307475),(1127,9445818439365111021737),(1128,968384434159108228),(1129,1153058958325850293),(1131,120960709206164),(1132,1107989974219931795),(1134,31131979875570177766735876),(1135,62129319952446),(1136,9445759892569351061664),(1137,1153054010523623612),(1138,855784546259771542),(1139,1108003719122149526),(1140,140752253845613),(1141,6308978750),(1142,9445818464106941554896),(1143,116010759012502),(1144,6308741171),(1145,123709756727450),(1146,1153045214564843725),(1147,633898146454972587195342708905),(1148,46733808001044),(1151,5192891138670758323308363934769321),(1154,968374537145335958),(1155,8892235973167320187016),(1156,136904768807105),(1157,35738154885152),(1158,32989040254996),(1159,35737819299878),(1161,4787215711312250152694669966196900),(1162,53332153090118),(1163,45633759518740),(1164,136904701436071),(1166,33854018585810625662386222),(1168,3800466176181140906025),(1169,35737349390367),(1170,53330676416543),(1171,109960826789897),(1174,12685058222),(1175,32989040255012),(1176,508962287793840164),(1177,100617461989524),(1180,1044961022799618212),(1181,495452588020785190),(1182,34088551882790),(1183,463926291520200745),(1184,486444291267928132),(1186,9076662876011016405140),(1188,16845094974),(1189,454892702644117542),(1190,35738154696735),(1191,35737819324454),(1192,1108009767845642418),(1194,53332018872373),(1195,9664471073),(1196,1153027619760644129),(1198,9445764413763647873230),(1199,70126147164364328548991125),(1201,454914145604223049),(1202,414377898519330836),(1203,34155881069804010671996959),(1204,8191322751502737924134),(1205,81919790981188),(1206,103366375415972),(1211,1031427681043259565),(1212,508960089106333764),(1213,508960090381426720),(1214,53332018757652),(1215,1031448573777649828),(1216,103366375415941),(1217,99517749108884),(1218,4169401049959085973511),(1219,53332622876704),(1220,436895898602676292),(1221,869299193499615293),(1224,609123930057148818479163039817),(1225,30240126844950),(1226,8560320698775009263749),(1227,454892702174330888),(1230,53332622934047),(1231,1108007568553975958),(1232,9076816017641746686098),(1233,53332152950825),(1234,8302025743298779676831),(1236,118211795779732),(1237,9224480046622352752787),(1239,35737685065760),(1240,8892344063958369771656),(1242,1153058409173975221),(1243,508942495712141344),(1244,1153045214430617760),(1246,105565935476894),(1247,1112515014995386537),(1248,9076811512392852299974),(1249,1040455223679312073),(1250,454893802491289620),(1251,118210789040275),(1252,454910296507842580),(1253,118209782145156),(1254,1026924081684324520),(1255,1107994922022486151),(1256,131957435981998),(1257,4095641104608263618604),(1259,8781695141208258961583),(1260,16711999689),(1262,62129655570480),(1263,67627347927110),(1265,1153045213423935648),(1266,140754267111533),(1267,9445818439364976574623),(1268,9445746393866908729503),(1269,9445818456958974943392),(1270,1153054011127783612),(1271,8523251546599468048471),(1272,70428452356703584127434902),(1273,609121814252159281068977610825),(1274,16711999717),(1275,140754200436967),(1277,1153027620096696465),(1278,67074370428967),(1279,279805279438555332391464910852),(1280,132504104657056),(1281,70126147101307335890870441),(1283,609133602644441497256705409062),(1284,75566165630045584893296772),(1287,103366240837765),(1289,1153058959735431356),(1291,9076843046387410083975),(1292,67103426624814251081195662),(1293,124807187701924),(1294,508946894630821896),(1295,124806717800596),(1296,1153045213423829152),(1298,1040432131183132807),(1299,131951059410985),(1300,1031423832416747653),(1301,1108016912255041711),(1302,1107986125795221654),(1303,1130504123932049558),(1304,60480052568102),(1305,1040435979809628310),(1306,8560329696077853819015),(1307,4169256928723025076256),(1309,824241202765029470),(1310,1107986124787925043),(1311,1153058405952585792),(1312,56631627399206),(1314,990895279497388126),(1315,53331481927712),(1316,16712081639),(1317,14228299911),(1318,1121500773102297223),(1319,131954818285649),(1320,123709354033300),(1321,12953559214),(1322,9076870068535266418886),(1324,1130533264211607716),(1325,9445795941160196800676),(1326,1121500773102297238),(1327,4362510367),(1328,9445818460256972906672),(1332,508942496181780497),(1333,1071983720276877513),(1334,15101305038),(1335,9445818456959444811983),(1339,123708011634833),(1340,35737282355232),(1341,16040017982),(1342,1130530513351917630),(1343,103366241173637),(1344,3136320334185749331972),(1345,508960089106317320),(1346,6936790978778857381956),(1348,9445845486803948634293),(1349,382843355748802580),(1351,9445759907413227905192),(1352,91812442480676),(1353,106115355779217),(1354,508963389520142377),(1355,6510305342),(1358,1130538760830238870),(1359,495452590638030889),(1360,508942496047636512),(1361,126451421323334),(1362,9076766464300138512543),(1363,968380035039142047),(1364,53332421550148),(1365,6510305312),(1366,77374979080490209713233961),(1367,1153042463839453344),(1371,1153054010523525294),(1372,16846151742),(1373,9261373528722122129470),(1374,463924642386993193),(1375,60479649619999),(1376,60479649538079),(1377,7674777890300112208007),(1378,117112082899145),(1379,990909030104211589),(1380,1004420928229703839),(1381,62129320009798),(1383,3691388975),(1384,77380144848951916751347888),(1388,508960089911697440),(1389,131956831256656),(1390,118208171532420),(1391,8187682863),(1392,6308634671),(1394,4132561614353581309996),(1396,90712461066248),(1398,33853243727977340482420752),(1400,1040453574143418569),(1401,4132561606655657517102),(1403,103366375415956),(1404,463909248888660009),(1405,5192893615457678886780069335277736),(1406,247725470584791078),(1407,56631425687559),(1408,596741507091464576815783280772),(1409,59380540940324),(1410,106115154485396),(1412,59380540940356),(1414,106115154485412),(1416,100617462071460),(1418,6308741179),(1421,454917444139106381),(1422,1085495068646285488),(1423,56631627014151),(1424,990910129817288852),(1425,140754267373677),(1428,108312969494662),(1429,9445845480204194455720),(1430,22542538678277),(1431,990910129816895557),(1432,968378385771700374),(1433,8892344075504718176401),(1434,122060220710935),(1435,74356870862035935812698271),(1436,118207567093831),(1437,118210788319255),(1438,70126184003803232857030790),(1439,869295345544569001),(1440,118203875909655),(1441,7382483003),(1442,8892371093253319286929),(1445,72846340826361249599316113),(1446,1819489987478298665),(1447,8892375605650314944687),(1448,9445602263833748308127),(1449,968389382095954055),(1450,32988905766931),(1451,50583642480708),(1452,77380144655278989489987729),(1453,32439284416534),(1454,463926292258414633),(1455,508942496047562769),(1456,8191322725117680476198),(1457,122060219670551),(1458,633899657944396606092508446908),(1459,8412674679794329354372),(1461,1153054011127464123),(1463,9445858998149767930030),(1464,981901830849675412),(1465,222657614962764),(1466,217709812637772),(1467,132504104681649),(1468,70126220933327874010955926),(1469,981902929958609095),(1470,486444291670548557),(1472,968391031363379333),(1473,8892375589155761168519),(1474,1044949476249747589),(1475,70126110207823587592184006),(1476,35737819283488),(1477,959382182505652371),(1479,999917328266616967),(1480,1040453574142902404),(1483,1067478469435760772),(1484,12027664488512367419431),(1485,463904850171019311),(1486,463906499438460975),(1487,463901001544548359),(1488,56631426162767),(1491,1992383480595044417540),(1492,136905372541121),(1493,436900845800652817),(1496,53332622876737),(1497,9445746397715132653728),(1498,1031444175731146949),(1499,16712122593),(1501,16711950390),(1503,1153058959735431388),(1504,77379554490056520390819860),(1506,222105711386670),(1507,130298906689604),(1508,508960090515644448),(1509,16712122561),(1511,136904567349449),(1512,609136020496080754009288392838),(1513,454914145604149268),(1514,9445746397716005118153),(1515,30225949719762040749342724),(1516,1126025815689494701),(1519,463922444504735782),(1520,990909029164556421),(1521,1085497268072390820),(1522,1153058410315260133),(1523,66498779337626646268231814),(1525,1108003720128938134),(1527,74357424264358147099312296),(1528,55314702643485448174116900),(1529,140754200355045),(1530,16711868609),(1532,120960709206212),(1533,454917444139032612),(1534,7121298999747663880337),(1535,1031445275242807497),(1536,98966181159044),(1537,1153051262080164028),(1538,77380144848956865694474416),(1539,968391031162069127),(1540,9224480049372071608498),(1541,35737819299862),(1542,120960574963845),(1543,66498779337639292866560134),(1545,9445818456959444811977),(1546,53330676514871),(1547,53330676473909),(1548,633898146602645627224366383278),(1549,9076883578784056991945),(1550,1031427680908943508),(1551,8302025743298712903840),(1553,46733606690866),(1554,1040449725517054102),(1556,454892702778163205),(1558,72846340934458086889406640),(1559,8707908163812835532964),(1560,1108003719927685270),(1561,1121518367436087446),(1562,136904701649097),(1563,117112082899092),(1564,292768063391268881),(1565,1108007568553951367),(1566,1080994217999245484),(1567,999917328669073543),(1568,16712007895),(1569,1121518367436087431),(1570,609139043437913678975786860679),(1571,74357461301979076927676551),(1572,1085495068914892964),(1573,140754200436965),(1575,1085497815747567748),(1576,35737685082132),(1577,118211795853513),(1578,74357129229057803783684231),(1579,16845594770),(1581,1112516666678870180),(1582,138003609215111),(1583,35737819324436),(1584,1013428127148531847),(1587,27203967239142594794635270),(1588,1153054010523426990),(1589,35738289045535),(1590,1126023616666280117),(1591,35738154885168),(1592,9076798001593969688708),(1593,132504104706225),(1595,35737819324438),(1596,508967236401635369),(1597,6308716599),(1598,16712081609),(1599,8892362086054467592393),(1600,19042611007968290875162628),(1602,9150634525732254580777),(1603,53330676531260),(1604,8228180212511533465736),(1605,1031445275377049801),(1606,1108007568822427798),(1608,131407076245681),(1610,1085493419378966716),(1611,7932955736241568268438),(1612,1108001519562055830),(1614,1040432131183288470),(1615,1008928925903593630),(1617,4169419074803425943564),(1619,7859249834636969386117),(1620,71637415128354257066598598),(1622,9076694401208206639236),(1626,125359158239381),(1628,3320765255824324354092),(1630,6845816885),(1633,123709689569481),(1636,9445818456959310471328),(1637,136905708339425),(1639,16711688375),(1640,77380144848956864352297136),(1642,53332622876703),(1643,116010624778388),(1644,250091091644622525645818544165),(1645,1044961022799421613),(1646,1031442526463664276),(1650,122603734704231),(1652,8449599694789079015572),(1655,140752253198397),(1658,222105442885678),(1660,454899300049428500),(1661,954875284611965093),(1662,8892398102755180732585),(1663,123709488275604),(1665,9445818460806795600017),(1666,9224480048822248685746),(1667,140751247286460),(1669,995412079304810661),(1670,56628540219439),(1676,54432000286740),(1677,508962288800735305),(1678,117110136283270),(1680,51131653275669),(1681,508963389251969086),(1682,508960090515644447),(1684,62127776063527),(1685,62128715882575),(1686,34156213138218936416452684),(1687,84023517582450822507380754),(1688,122060220211335),(1689,279804977871408416812245041188),(1691,60477300727830),(1694,9445858997602294005933),(1696,53332622811168),(1697,136905372795095),(1698,16712081623),(1699,1157562007659872340),(1701,53330676514847),(1702,18611017558423014092934938014148599854),(1704,508967237542346769),(1707,62129320009766),(1708,30225285519868054475153412),(1709,17531416839961858464342022),(1711,508967237542551600),(1713,846776246754943110),(1715,122060220588179),(1716,1026935627428962436),(1717,9445795938410880925884),(1718,454892702778335252),(1719,1044931881915957381),(1720,140753327849651),(1725,74357498236005668642668679),(1726,77380144817425069285744660),(1727,596757225156310956348273844374),(1728,7674750867053080649861),(1729,8117526773515532419205),(1730,3726656680787848798228),(1731,9076870068535266394151),(1733,83017490423861),(1736,136905708413129),(1737,463904850171043881),(1738,508963389251854384),(1740,508960090381090833),(1741,136905372770497),(1742,53332018855968),(1743,140754200338633),(1744,9445746396615688069265),(1745,67102393503549038198374535),(1748,954875284611965077),(1749,71335183677961894102401192),(1750,441404995788070962),(1751,81917643251765),(1754,4362469407),(1755,108312298430598),(1756,121502545199136),(1757,26391030702085),(1758,51681207705638),(1760,123709488275652),(1761,123709488275589),(1762,999917327058518166),(1766,463922444504735806),(1767,3800484172986658979881),(1768,179771359150084),(1769,3800484189480675614761),(1771,1153027618150424637),(1772,135802303979684),(1773,1035941177416278183),(1777,495452590168531017),(1778,34156176249234388490338350),(1779,454896551270432809),(1780,116004651442196),(1781,454910297112125460),(1783,67077122302031),(1784,19647184611749197334495236),(1786,454917444138770437),(1788,7382507579),(1790,62128782958640),(1791,143617668984422448746939432964),(1792,508942496182009897),(1794,508967235126427693),(1795,508942496182009901),(1796,62129789599789),(1799,436895898468458528),(1800,30829748429675369062522886),(1801,222105711403052),(1803,508967237945180222),(1805,35737819324464),(1808,8560320698775479427205),(1810,91816603738182),(1811,67627347927078),(1812,62129319952422),(1813,33551012273072582468943916),(1814,3800452665382795665449),(1816,53332622835743),(1817,56631426015279),(1818,19647332235249081842548777),(1819,212944427136656478618158940164),(1820,463906499438485545),(1821,414377899861377029),(1822,508950742452011053),(1823,508960090515800137),(1824,6936790978778857381961),(1825,436884902143926289),(1826,53332018733109),(1827,14647097629632178044934),(1831,16711688246),(1835,67077591801911),(1836,486445391383273513),(1838,1153058406757892148),(1841,954869236157030546),(1843,8412728728486946447528),(1844,17249017920),(1845,1062970470955860062),(1846,9076622340864584360083),(1847,9445746397165309730976),(1848,74357498236005667501957255),(1849,5192905994554511962466671706652840),(1850,123314603001751481291939888),(1852,9445723813186206244884),(1853,88255274414892394825711620),(1854,1153058410315161801),(1859,454899300049461268),(1861,8892371098750475092164),(1862,29140078370836),(1864,106115691372716),(1865,9076667379610442629270),(1867,508960090515800143),(1868,8560320698774204096645),(1870,495452588557656105),(1871,633898146602654639921045250224),(1872,9445818459157058560188),(1873,8560158547195238596744),(1878,77380144817411868233998356),(1879,1085498917339537597),(1880,633898146602654647067132534960),(1881,9445818459156521648305),(1882,1085498917339480236),(1887,1035863652114538537),(1888,77380144848956864553672879),(1891,75869172064397314860966060),(1895,46733606707253),(1896,1040432130780553366),(1897,19647295310230786880356356),(1898,633896635297792659343919120552),(1902,9445858997602831007953),(1903,864796144500637868),(1908,328789163828887559),(1911,77379554490089513927573649),(1912,900818887225442325),(1922,72846304058991486080286888),(1923,121510666346702),(1924,14832804046),(1928,74355690090205254689136660),(1931,1040433780786299047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2691909 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152439180610fb5 0x843ee87d50f9a 0x8401d87cf0fb2 0x843ee403b8f92) (w 0x1a62a4872280c3 0x14f420e831f00ad 0xe341c887ad0a6a 0x62458185ab0c26)) (q (w 0x1f6432a87d70b36 0x1a43ed40578f8e 0x1f5402b87d90127 0x1bcc049403b8076) (w 0xec01080578fba 0x1f243e787d50fb2 0x24e35b87dc8077 0xee01d809d8042))) (q (q (w 0xabc051c6a713e5 0x1f5c2a489210f96 0x1f1c0308a3f0faa 0x1bcc3ee403b8076) (w 0xec02b87d4814b 0x231201dc7d90042 0xec3e740578672 0x5bc2c1403b813a)) (q (w 0xea054c5490902 0x2ae03086f313ee 0x2a63e780a90fb5 0x1e5a073c8eb12cd) (w 0x2a43ea40f1863e 0x39a403040a98156 0x28fc00240ab8152 0xec03080ab0152)))) (q (q (q (w 0x2fea002c0610d6e 0x12fc27c403b8312 0x2ae64c84fc8153 0xcd408fc5410de1) (w 0x2952090c2ed1b8a 0x245c26741238c8a 0x4c622c8d80825f 0x7aa09dc31f1a95)) (q (w 0x6d46ff4015802a 0x174c02a81dc8283 0xc1c08a40558baa 0x1b7405fc147017e) (w 0x54674c800e829f 0x129463084011dba 0x106c3c384ac82bf 0x2ffc76e41738832))) (q (q (w 0x14cc3618173094a 0x34f40af8332831b 0x323427d868f0dba 0x23cc0a781110226) (w 0x16440bc86c30832 0x57e299858d094a 0x211c0d1c4c10319 0xe4c2cd8bc6838b)) (q (w 0x1aa442d86d910be 0x20fc2568c8d101a 0x2134479815f028e 0x106420d81c50006) (w 0x16440bb858d0d86 0x350c3e9415f8a66 0x106420d84ad0cd6 0x71636185330db2))))) (q (q (q (q (w 0x1f0440b82791711 0x1a9435388271096 0x7142528edd1cfa 0x1f420e2c6c30a66) (w 0x9e41ba417382e6 0x20943df8845067e 0x1a44353818d102a 0x5cc2528edd1cfa)) (q (w 0x1b7418a81c50006 0x16340ae86c302be 0x14cc2c8817702f2 0x5ce01087d082bf) (w 0x2d7c425418d8006 0x7260d4800e838b 0xffc2008c8d18b6 0x1f02101cc6109f6))) (q (q (w 0x3b741018827038a 0x5740af818d094a 0x44418a858d02ee 0x5e40898333028e) (w 0x1b7436c82310b22 0x82a088c6c30a66 0x13ec3548ddb04b6 0x19a43e9841b191a)) (q (w 0x52408884ad0cde 0x106c08981470296 0x5dc0af818d0832 0x1b74118858d0b22) (w 0x44636185330db2 0x63408888f30fa5 0xc3e9411182be 0x60416387c88227)))) (q (q (q (w 0x1b7476e85b9062a 0x143434783ff0802 0x53c46984fd09f6 0x129c252859102fa) (w 0x44c26288f30b1a 0x52629981110d86 0x45427d800d07d1 0x52e36e8307017e)) (q (w 0x52c354814f1919 0x52408988f30297 0x14cc2c886c30836 0x106c0a541498222) (w 0x44429985910d86 0x84413414b91e6 0xca443c414f904a 0x130452888070a3a))) (q (q (w 0x1f4429986c30042 0x14cc08886c30dba 0x14720afc1490296 0x13045288c0d0472) (w 0x1b0c0af82bb0fa2 0x21e20afc1490a66 0x1304528851d060e 0x50a0e2c5330d86)) (q (w 0x4241a7855b01de 0x1a44353851d102a 0x1f9c4208847176e 0x52c0af86dd038a) (w 0x14cc2c8815d0d86 0x1f42084c1490222 0x4240a484a70346 0x4262b085330b1a)))))) (q (q (q (q (q (w 0xcbc37041118dfa 0x1f4a0a4c6270287 0xda43ee41118222 0x6343e9414b8006) (w 0x1bf446587dc82bf 0x2382088c111031a 0x2743e841a38602 0x1a3405b8a08813b)) (q (w 0xa7c38882ef05da 0x69c74883831d66 0xc4157832d0dfa 0x71653b8b05161a) (w 0x2104101cd671cc5 0x68c73385390b0e 0x68e04e86fd038a 0x370460188a1172d))) (q (q (w 0x81419781df0fa2 0x1ab407d8e9305e6 0xadc006800b0dfa 0x13e210bc09d0fa6) (w 0x36c528421d87a6 0x1f4c10fc4bf1b86 0x68c04e82170fa2 0x85e2b2839a8347)) (q (w 0x1b8452d832f0269 0x126c1d3862b0882 0x15945ea41358dfa 0x15946b38c708443) (w 0x1ab425f8dc312ba 0x89637e81110fa6 0x68e04e81a30fa2 0x1f4a112c09d0449)))) (q (q (q (w 0x341c47f409d813a 0x8b637e832d0142 0x15941bd8d070839 0xadc07d8d6705e2) (w 0x37041168301043e 0x1bf4112809d0d5a 0x3a4a0d1c1a30222 0xabc59f8e6301f6)) (q (w 0x68e0d187d0844b 0x462112c6ad0449 0x3ec17880c506aa 0x31635682b7098e) (w 0x8b61bd88e514a5 0x96a11cc3931439 0x13e420e846308c2 0x2c2211ec53b0b0e))) (q (q (w 0xdfc03d42438726 0x1f5a03dc37d116e 0x1cc31687cf0472 0x8c0f9823300b2) (w 0x389c37642398336 0x1f6413bc63504b3 0x3a4411c81b303a6 0x9e63ed8383066a)) (q (w 0x8b434c85891b89 0xc0408188c903a2 0x8e43ed42818dfa 0x66c011823319fa) (w 0x66e23086788047 0x161c2c5841d09f6 0x1ec67e86e10a76 0x89406f80c5022e))))) (q (q (q (q (w 0xd9413581a30992 0x9e437e83010222 0xe0c748802305d6 0x45c03d8a770f6e) (w 0xa0400786fd0602 0x132411280df018a 0x4441b2826b0346 0x28741fa8ada8047)) (q (w 0x1cc01487cf149e 0xb140c081f300b2 0x1f6211cc7b70fb6 0x17ac3e787d70486) (w 0x184c11c86030bee 0xbbc6b78d710542 0x294c07981cb047a 0x1ab4011831506f6))) (q (q (w 0x1ec3e48a770a1a 0x3c37e8301022e 0x89406f80c50502 0xd9413581a30992) (w 0x68c00187d30222 0x1ee08981a28047 0x7ba062c5650439 0x1e2079c1b715be)) (q (w 0x1e618a8a53046a 0x3a08bc1c51ccd 0x2e3c6b3821d970a 0x8962b2848f07a6) (w 0x1ec0d184c90405 0x1f1c6c287d68407 0x159410187c90a1a 0x147c03d80230346)))) (q (q (q (w 0x80e088853b083a 0x8e63eb8e790f91 0x68c37e850d0f8e 0x80e01182031cce) (w 0x8f62cf8f170bb9 0x183c76a861315b5 0x2abc193832f047a 0x164c236845b08ae)) (q (w 0x1c0c35686fd042e 0x15940118203038a 0x2c8c56d421780f6 0x125422b84f90d2e) (w 0x230a11ec56508da 0x9ae3ed8a27149e 0x9ac30f874b1929 0x8f437e87c70fb2))) (q (q (w 0x19211ec17b0dfa 0x1f3c3db87db149e 0x5ec11e8f050f8e 0x1ec38186ad042e) (w 0x85e0118203038a 0xb1c54581810435 0x107431586e1062a 0x44437e82170a1a)) (q (w 0x68c0118203038a 0x8c10181c50f92 0x80c0e287c8842f 0xc8c0ca421b8046) (w 0x172457d87d8847b 0x7bc131823b0fb6 0x1df402f8cf5036e 0x1a1425a8a810582))))))) (q (q (q (q (q (q (w 0x134c267838f0d12 0x10742218965030e 0x132437e87c70f9e 0x147c29d850d0436) (w 0x44410181c5042e 0x4d20dbc1a30046 0x15945d941358a76 0x143409a8238838b)) (q (w 0x45c29d87c70dfa 0x6dc0d180230a76 0x1e3c03c89e4822f 0x1e60ae851f0886) (w 0x101c01383ef0b75 0xeb43ec87db144e 0x1e43eb85e30bea 0x398c3db850d0f92))) (q (q (w 0x1a5c34d800f02f6 0x7141128b8f1ace 0x88424783d3018a 0x222c08b841d0aca) (w 0x1ec35681b70f8e 0x1bf40d184c90046 0x115c20e40238222 0x1ee069890c80f3)) (q (w 0x15942ca4111862a 0x1f24286890c822f 0x8c3e585390fa2 0x16bc36d832d062a) (w 0x34c4203840d0772 0x8842b2853918ba 0x2dec0078cc3083a 0x1f5a09ac6fd0212)))) (q (q (q (w 0x1f2c3e387c9138a 0x7cc3e880230a1a 0xcbc196837f0362 0x1442038d07074e) (w 0x278c24d8c53008a 0x2a720d1c3db0dfa 0x6de36c81b18d1a 0xc543e5890d0f91)) (q (w 0x8c3e8850d0dba 0x14ec62981b118da 0x3c0d183db0dfa 0x240824135826a) (w 0x1bc2101c1350347 0xd5a10bc54d0c76 0xd6c287421b865e 0x81c104829e8443))) (q (q (w 0x1a3434b8aba8413 0x9941338aec8473 0x1a4c34f84f884cb 0x205c001881484d7) (w 0xa06242806484f3 0xa0e3ab87a50c39 0x41a143c2b516ed 0x844214107816e)) (q (w 0xc9430342918006 0x7cc0fc8299116e 0xec3428dea855b 0x2c0c10981ea8077) (w 0x187c5f142cb830a 0xb4e5da83b6859b 0x157a16dc42705f9 0x18ac2dd42dd8622))))) (q (q (q (q (w 0xc7c0698a8a85fb 0x33406a8e368623 0x38c44143258546 0xd860668e468667) (w 0x17321b4c3c50e1d 0x133a1b6c1c3078a 0xdd6066836f896e 0x16121bdc16d1755)) (q (w 0x9ea09fc57f027e 0xd1c5a1437d8eb2 0xe8e31a8abe8737 0xee62e48b990b8d) (w 0x364a1dec17913d1 0x14c42c843c7869e 0x23a42d343cb8ac2 0xc5426986850a3e))) (q (q (w 0xd6c17b43d59bd6 0x26921f1c6ad0202 0x2cec69b43ef894e 0xee21fac63511be) (w 0x159461d43f98eee 0x10062b08c3a87ff 0xf7c350851b0839 0x130c187440f8b3e)) (q (w 0x12ac6d044138e36 0x5c444b44198e0a 0x10c644c84cc8847 0x264a091c3df0245) (w 0xd45f0443f837a 0x1a9c3808be4888b 0x113e31085b4889b 0xb92229c56b1919)))) (q (q (q (w 0xc426e445d837a 0x11ce25f845f806a 0x1aa42e9846509f1 0x118423284fa88f7) (w 0x1aa41ef89c0890b 0x122e29b8cc88913 0x252246c4c31715 0xe3475640958456)) (q (w 0x3232115c4d1099e 0x15ac5da44978ac2 0x129e1ec8e8a8947 0x12b626180d709b5) (w 0x12e6108820f058d 0x30e2078c38d01e1 0x18a4668416582ca 0x12be22c84ae89ab))) (q (q (w 0x6cc1dd88e705ed 0x1d42272c5c90b8e 0x2dec27f43f987f2 0x314c4cf856b09cf) (w 0x237a274c101097e 0x184c4a044eb867e 0x142656e8b9089db 0x2d9a286c00901b5)) (q (w 0x4044cf450f9802 0x4f416e45198d5a 0x27741078b028a5f 0xaa40a045378c2e) (w 0xa1e14383828a87 0x27da2a9c4810cbd 0x40405545578e02 0x15663538aa48157)))))) (q (q (q (q (q (w 0x3aca2adc26d0cc9 0x1a822b1c28914a6 0x2dc05d84fd0a2e 0x48e35481228177) (w 0x145e08086ad0a05 0x385a054c6a50151 0x2bfc5cf45698c6a 0x1bec5298ea08ae7)) (q (w 0x158e37d85628aeb 0x322c2becc7f1e11 0x162e2a889868b13 0x162a2c9c5511339) (w 0x2dec202458b82c6 0x140a2cacc530752 0x171a174c69f05d2 0x1a1427c85a98776))) (q (q (w 0x9542ec45ab8962 0x1aa41ec859f0bc6 0x395a2d7c64d0ca2 0x105c64f45b190f6) (w 0x170e58e8b7a8b67 0x48a303c38f1311 0xf41e841238bbe 0x15fa1e8c3f707fa)) (q (w 0x212307c54d08de 0xf946124085845e 0xadc07d82f2845f 0x154469246198d5a) (w 0x30cc05b800e8c3b 0x38cc37646379886 0x1936382848a8c87 0x1472286c00d0a19)))) (q (q (q (w 0xdda32bc4d91b6e 0xecc59046598422 0x303431b88d68cb7 0x11bc2a7465d897e) (w 0x194612b86508a9f 0x19a61d589cb1141 0x88e18282230495 0x1a7c1dd8e25166d)) (q (w 0x92e08084fd09f6 0xf7635583dd1ce1 0x69c2db823112d9 0x69c45585e30b3e) (w 0x95c17b466b8b3e 0x95e35581d713ae 0x28ca182c30515ed 0x30605e83050182))) (q (q (w 0xc3457b80b71465 0x1aac06086a10612 0x19aa060c2af0b3e 0x16dc11882d501ae) (w 0x167c0eb820b034e 0xc16060800b055e 0x1aac18282af1cd9 0x16dc11882d48cd7)) (q (w 0x28ac1054231834e 0xc142ea866b0462 0xabc2cf86ab0182 0x3a644af8a288183) (w 0xf7400743058352 0x8c42dc803312be 0x304157859f034e 0x76c4e787aa8463))))) (q (q (q (q (w 0x3c157859f0d56 0xabc2cf83050182 0x2ed4227841c860b 0xbdc18686a10982) (w 0xabc2e883e700a6 0x167c5a786230416 0xc3632286ab060a 0x22721f3c995001d)) (q (w 0x17640ed83e71652 0xc14060859f061a 0x6a41f3430d8d56 0x17540ed83e7801e) (w 0x1aac18280c10b3e 0x14c12b89d0889f 0x167c1f381db0f56 0x113c18280c1055e))) (q (q (w 0xc341ee815084af 0x3042cf844f04ae 0x167c06083e682a3 0x1aac1f28e7084af) (w 0x2ca419482d4860b 0x16e2019c00f0066 0x8c410580330392 0xabc35585d903ae)) (q (w 0x54418282570182 0x1b3c35040338b3e 0xec416a841d098a 0x6a42dc85b712be) (w 0x30415786ab001e 0xf642cf830504ae 0xce0a8803307be 0x2542060c619001d)))) (q (q (q (w 0xec417e4151898a 0x3040e4c1a9083a 0xabc2cf86ab02a2 0xf7c1f280330b9e) (w 0x1eba118c7d10226 0x69c1af82f700a6 0x8c2029c2af0352 0xcc2f087dd0042)) (q (w 0x10f420e42578fa6 0xbf632d80c30a26 0x18ac2dd80530231 0x104c207851b075e) (w 0xbf400780fb0e36 0xf7c25f8d1d0d42 0x173c118825707ca 0xcc157859f0d56))) (q (q (w 0xebc29e84de80a7 0x15b408c4231897e 0x140c28d8231083a 0x14c07d871b0826) (w 0x167c15784bf0d42 0x1b3406141198d56 0x119432840c38cb6 0x76c28185dd192e)) (q (w 0x30a118c6ab0206 0x35c08c40c381b2 0x1a8411880c3001e 0xabc2cf86ab097e) (w 0x30e02980330bbe 0x25da08cc53d0dbd 0x1f4a118ce91065a 0x178412bc7dd0042)))))))) (q (q (q (q (q (q (q (w 0x1e72061c0c30066 0x28ca17ec2af0462 0xcb453f430d8462 0xbf418680b7001e) (w 0x289217ec2af160a 0x40c3e9430d8206 0x177432882f68763 0xf9e0eb8b1087bb)) (q (w 0x1774325892d059d 0x3c0d481c907ce 0x167c35581510206 0x1f421f3c053055e) (w 0x30c1f3840f8226 0xf9c07d840e87cf 0x271c20743e78186 0xf72209c0530186))) (q (q (w 0x5440e4800f03b6 0x14c06183e7081e 0x167c15780330bbe 0xd9a0e4c4130d56) (w 0x159427d4367834e 0x14c06183e7081e 0x14fc3c643dd8392 0x6c424285dd03ae)) (q (w 0x72420b83dd0e0e 0xbf41f3840f02a2 0x177c2f080530186 0x1aac2cf82af0066) (w 0x14e5da85b48067 0x45a061c3931281 0x93450c411782f6 0x50a0e4c209053e)))) (q (q (q (w 0x342c16641438c5e 0x243a104c61f028a 0x159c28c424d8d06 0x8860808220853f) (w 0xfba17ec4c50801 0x1ab459b417782ee 0xf9e37d8ea087bb 0x11ea1f7c6fb156d)) (q (w 0x1a34763440187be 0x10c61c984308827 0x353221ec6fb11ed 0x1ab4272426584ca) (w 0xa060f18280889f 0x19dc2ea824900a9 0x9261d6840880ab 0x48c4e183a70839))) (q (q (w 0x11dc70743a7894e 0x102657e81ea875b 0x1aa42cf85e3113d 0x187c52c8a1288f7) (w 0x1be460144c58df6 0x6841da805489cb 0x167c35485d30352 0x1562ef814517c6)) (q (w 0xfa20b5c16b1871 0x163462e84f90936 0xed634b868d082e 0xfa62028437170d) (w 0x2ffa289c1bd10dd 0x22e228cc4c10a62 0x319a28dc92f0a96 0x134c26784b5096e))))) (q (q (q (q (w 0x173e15789048a7f 0x2a022e8c34f10f9 0xe4c2698deb085a 0x32e43988d2e885b) (w 0x1a2425a84b7082a 0x17762f688908ba7 0xa2a317ca2b17dd 0x11bc2c1428b852a)) (q (w 0x21e37d8086852b 0xb9a237c86b0dd9 0xcfc0de8af916c6 0x11e02381e08ca3) (w 0x197c331821306f9 0x13e231804e8427 0x1bac19184491971 0x12d4210890d10da))) (q (q (w 0x34c4aa84d30d02 0x2dda1bec5290afe 0xa641968563139a 0x118e4608a8e8893) (w 0x38aa32dc6f911d9 0xd246a085830422 0x253455f8ae1152e 0x19ae1a1816906ee)) (q (w 0x142a204c1b50811 0xcb43e4466d8ac6 0x6f412686ec8cdf 0xffc20e424d867e) (w 0x177c31142fd85fa 0xd1c18143ff8b3e 0x23d2181c6c10552 0x183c29f46238df2)))) (q (q (q (w 0x21b46958cb88d23 0x8be117800e8d43 0x24f22a1c2ab0a85 0x1cd418a8383066a) (w 0x1abe0de8dcf04ba 0x155c41d8e5d0fee 0x1aec2f988390c02 0x20f466788130e02)) (q (w 0x2004357885c8aaf 0x367c44a85ed10b2 0x207c37b8ba90d76 0x2a22357c5571752) (w 0x2f2c19686f7136a 0x155c5d486af0f92 0x11241c54557999e 0x9440f0438b865a))) (q (q (w 0x1abe1a68b9a83c3 0x1012123cacf048d 0x111c2c243d787ae 0x1b262b68516888f) (w 0x11aa143c2871ce5 0x1352235c3d30aca 0x125c5bd46cb8526 0x1b3e35680fb138e)) (q (w 0xd645bb86291831 0x105e20b83551d22 0x13f2314cb6f0f91 0xcb423146d19bd2) (w 0x105a231c6fb0142 0x105e24e84d50bd2 0x12a4203806b001d 0x35ac466817f195a)))))) (q (q (q (q (q (w 0x2cac0d68627082e 0xf9c1c18b51196a 0xe2c224846314fe 0x2841968b0d160a) (w 0x1f6c3e482af0df6 0x6ba050c7cf0046 0xac26e41af88be 0x18643e9402b8756)) (q (w 0x1602196c1df001e 0xec44cf88490fd2 0x19e43298465065a 0x8cc01580830952) (w 0xd641ad85e9035e 0xd545bb8e91082e 0x3a7c0ae86970d1a 0x105c1ac85751402))) (q (q (w 0x1b0c28f835516ee 0x189c37080210db6 0x19e2015c6fb1d22 0xac6b5408394f6) (w 0x189c1aa8b77082e 0xaec01186fb1d22 0xae3ed87cf0142 0xc0421e84a902fd)) (q (w 0x1f3c011802b0c06 0x294c1ad87db0df6 0x39643eb402b86b2 0x1ab427441af8f8e) (w 0x233c35682868467 0x1f6c015815f0df6 0x2440a3817e850f 0xa741498b770ed2)))) (q (q (q (w 0x24637d8a010706 0x104c60d86cb0839 0x1aac04886950d86 0xac01182870bd2) (w 0x2463ed87cf0df6 0x53402584a9012d 0x1a7412d867b05ee 0x2d3c32381d714c2)) (q (w 0x1f6204bc5e90d56 0x25c5004147835e 0x51c04bc2890df6 0x6fc0f5414794a6) (w 0xa9406987b115e6 0x1e5c6f382c70852 0x1f1c3eb87d90312 0xac3e78097028e))) (q (q (w 0x2445298235062a 0x18ba04bc0a10fb6 0x36ac33a868f0d3a 0x25c2fa861f110a) (w 0x1bec05082bb0f9e 0x294c144832f0056 0x5fa015c7db0122 0xa6c6b7806d0f5e)) (q (w 0xc0411681cb1d46 0xc9c144802b0c06 0x1f3c011809114a6 0xd4a015c7db0df6) (w 0x422048c74d0ec2 0x2dcc3b740978dea 0x37ac25b87148143 0x5364ec8004828f))))) (q (q (q (q (w 0x27c20d7c9cb045d 0x75e4e581af056e 0x31c3e880f11351 0x11b431e866281e3) (w 0x8b61c987cf0bba 0x384c31e8b750de1 0xe34116422f8c2a 0xc74225822f0b5a)) (q (w 0x1c5438780f11542 0x33c06482750312 0xf7c2b6850281e3 0xee01d87ce845b) (w 0xbb434f891909fd 0x96e2f787c6845f 0x6bc00781db11dd 0x1f3413a8924850f))) (q (q (w 0x96c3ed87cb199e 0x3c602f80f08513 0x34743e8839312f9 0x2a9c4a28a25018e) (w 0x1f5c3e287cf0202 0xa4e4ec82af0d46 0x7c214dc3930621 0x1f3c0c4803b01e2)) (q (w 0x30c4783403b84ea 0xec3e884bf181a 0xa4c3e4825b0f9a 0x1f6c4ec89f50fae) (w 0x1a8c3e5810108a6 0x8ba01dc2890f8a 0x404351855906b6 0xa1c26381d681e3)))) (q (q (q (w 0x75c0b7803a83af 0x1a8c07887cd0d72 0x1f2c14487c50202 0xa9418b8de68077) (w 0x75e3518bca81e3 0xec207814d0fa5 0x2eec3ea85ef13ea 0x15ba0a6c9f70077)) (q (w 0x532117c64507be 0xb5201dc03b0de6 0x34ca0a6c2b301ae 0xfc192425b8302) (w 0xcfc08f84f8850f 0xb8c14382e0823f 0x6cc5bc42878546 0xa2663b894f01c6))) (q (q (w 0xa4e171854305cd 0xa4c34386170b4d 0xf7c27d80e305c6 0xdda14ec53b083a) (w 0x4414e859102ba 0x25c01d85670a12 0x1f1c37f87db04ea 0x2fcc3eb83930bde)) (q (w 0x4661a87cf0dea 0x9d43e28c6b0f99 0x17bc3e387cd0fb6 0x1f4420780110dfe) (w 0x1f5419f87cd0d6e 0x460eb803b0f9a 0x1f2204bc2a31c69 0x2a143e441d794fe))))))) (q (q (q (q (q (q (w 0x1f342f08908853b 0xfb42f787d1000a 0x2fd43e940058006 0x1f32002c0050f9a) (w 0x143e785ed1212 0xc0650b8a34800b 0x130460482c90dbd 0xdda164c6c30a6a)) (q (w 0x5bc19f832584ea 0xd5618c88c4865b 0xec002832d0021 0x17bc52487db0f8e) (w 0x466618b84800b 0x2b1c06c844519ad 0xec635f82dc8077 0x104e4128003104d))) (q (q (w 0x20d220bc38f1971 0x1adc21d88330006 0x2c0a21ec6f5112a 0x136a222c617031e) (w 0x112e36185350cae 0x164222fcbb509b1 0x18d456044639cde 0x13a65da8bf889ab)) (q (w 0x4f609f813d1105 0x4fe1c48c730709 0x4227fc0f909f5 0x2b8433145439386) (w 0x154433545598c7a 0x15d619f85b08adf 0x5122c8c4a10c45 0x1f222d8c61f176a)))) (q (q (q (w 0xacc3e445dd94ba 0x17864c087c88567 0x17b631e8adf0cc5 0x5222f7c4e3081d) (w 0x3bc22e41498df6 0x117610c89dc81df 0x1f22311c5e51405 0x6643e441a5834a)) (q (w 0xb3e16787c88333 0x1f2217ac2f50f91 0xb543e442d185a2 0xb5e16b87c885ab) (w 0x1f2206dc2bb01b5 0x3643e440d781ae 0x67e0cf87c881b3 0x1f22157c2af0f91))) (q (q (w 0xca43e442b18562 0x6860d087c88653 0x1f220d3c1a70f91 0xaec0d541a98352) (w 0xcc619887c88357 0x1f22317c96d0f91 0x26d43e446539266 0x1a3e50787c88cd7)) (q (w 0x1f22351c9830f91 0x25143e446ab925a 0x1b4e51687c88d97 0x1f2236cca1b0f91) (w 0x27343e446f5943e 0x1c1e54487c88dff 0x1f22388cb310f91 0x2a9c3e44717961a))))) (q (q (q (q (w 0x1c7644487c88e37 0x1f2238fca4d0f91 0x30743e44723981e 0x1cce46987c88e4b) (w 0x37a3a1cb810f91 0x358c3e440df8576 0x1d2e6ec87c88e8b 0x1f223a7ca2f0f91)) (q (w 0xaec58042ff85fe 0x1ce639c87c88ea7 0x1f223acc8b50f91 0xaec778475f99b6) (w 0x1d8e74c87c88ec3 0x1f223b3c9bf0f91 0xaec07647699226 0x1db615d8ede81db))) (q (q (w 0x1f223c1cc690f91 0xaec60042ad855a 0x87e15d821e8f0f 0x1f22256c4ad0f91) (w 0x23343e4448d891a 0x143e15d850e8f17 0x1f22118c2310f91 0xaec286478d9a3a)) (q (w 0xd9e1b387c88577 0x1f22019c0330f91 0x173c3e4405580aa 0xe2e1c587c88a1b) (w 0x1f220a6c14d0f91 0xffc3e444498892 0x173e72087c887ff 0x1f22164c2c90f91)))) (q (q (q (w 0x188c3e4403b8076 0xe7447c8c288c47 0x39c58d8cd88f1f 0x18ec377867f10da) (w 0xee23c8c6f10c7a 0xb723c9c59b0c6a 0xd2c3aa445188a2 0x1c5439680f5068a)) (q (w 0x26e420e4007800e 0x1c521a2c6fd1442 0x1b3a1a5c1411dd2 0x370c007472d98a6) (w 0x1cb639684bf16a6 0x158425f82fd0895 0x169c2ae8de48897 0x1a1c15488f10e8e))) (q (q (w 0x215c42e82e30d06 0x36c37f4795869e 0x26c42c78879017e 0x13ec0718795094a) (w 0x318469883db0fda 0x14741c686570172 0x1a3460684d909b6 0x270c2b0881d0896)) (q (w 0x1cb464584bf0a0a 0x15d409a882c817f 0x3c025846b0c66 0x360c40e84db016e) (w 0x123c24483d301c6 0xf4e39684bf0a02 0x314c1e980bf0839 0x140432b841c817f)))))) (q (q (q (q (q (w 0x12fc3468c0d0f0e 0x25416743d398a6 0x12c33880a7010a 0x34c434984fb1706) (w 0x21625282fd07b6 0xbf4082849709cd 0x1404085841c812b 0x2140be40a787b6)) (q (w 0x1294609858f0e0a 0x12fc26c8c0d18a6 0xc1c61e86de810b 0x5f2085c115040e) (w 0x814127808b026a 0x330c60f846b0c9e 0x214085851d083a 0x29c27b80450096))) (q (q (w 0x303426c80db001e 0x322c25f80950d1a 0x314c05f85bf0e5a 0x15841e98c8c810b) (w 0x12b405b8501083a 0x1e32045cc53001a 0x22c042821f18c2 0x149a042c4bf09b6)) (q (w 0x212045c7050532 0x14ec5bd40858a72 0x1c141de40a78a66 0x1a1c55e40bf894a) (w 0x131c101410b85c2 0xb5208ac4890a02 0x131421b86991b52 0x1bec4608a1307ce)))) (q (q (q (w 0xacc04a41358cde 0x370204ac6930d3e 0x2142728dc3189e 0x9e4011814e8407) (w 0x81627182910042 0x20943f2829f029d 0x341c169414f8046 0x294c37e81091372)) (q (w 0x21429c8dc302f2 0x205c3f188111b82 0x39aa0a7c14f102a 0x10742a084d90872) (w 0x30c422984fd1e12 0x40425f86ad14a6 0x20a43f588431032 0x53e102814f1092))) (q (q (w 0x8163ea80230f95 0x2aa103c1c508c5 0x104c41485670d5a 0x132410287e51022) (w 0xd441a68245029e 0x2ae19a82350682 0x370461884971769 0x16bc535414f897e)) (q (w 0xeec2e28968840b 0xb842b98006843f 0x93e34484b705ca 0xb92085c1bd0215) (w 0x174a13cc1bb01d6 0xa4626784d30852 0x279a169c2751b29 0x4fe37d813f0436))))) (q (q (q (q (w 0x312a0b4c1690b09 0xbe402b421b8de6 0x15e0b78c8714f2 0x90612082451279) (w 0xb9c02082ab01e9 0x1cac0de810b121e 0xc1e19f87510996 0x2b0a056c5230159)) (q (w 0x5b42c243418926 0x255c2c24351890e 0x104e29a841c87a7 0xea420284330922) (w 0x16243e944298bea 0x19ca21bc7dd0042 0x100c230861f0de6 0x10dc0028b3d07d6))) (q (q (w 0x17d41d484290afa 0xfac15d877087d7 0x130c71080da87d7 0xfac26c84e10d36) (w 0xf5a1f5c5f50752 0x3a1ebc41d0922 0x100e1d483eb091a 0xf5e1eb849d06d5)) (q (w 0x10a63b1869b0e39 0x10a41d483d70805 0x1f521ebc5f507d6 0xdac23684a907a6) (w 0x130400784d90a3e 0x123421483d70a32 0xdae2fa83a907d6 0xf4e36a8ec10d55)))) (q (q (q (w 0x1c421a0c06b0681 0x35c00743d79396 0x1c621f5ccdd0e86 0x15441a44403807a) (w 0x10a635385fe8693 0x9c415f82190cc1 0x10c6ad4271863a 0xcde18b83368087)) (q (w 0x389a21bc20f125d 0x112e31a85ed1a52 0xfda125c6ad0495 0xdca230c38f08ee) (w 0x1a2411544638cb2 0x1e2115c0d31846 0x1a5c27c858d076a 0x7a60f4866280f3))) (q (q (w 0xed62aa855d0829 0x1d3433f87750771 0x389a1dccb430dda 0x140a11bcadf046e) (w 0x11de35684c701f6 0x123649e803f1105 0x12dc01e80d51ba1 0x11842698a8307a2)) (q (w 0x1186240838f0c0e 0x321a247c3610a7d 0x2b3c5e244919c26 0x12764b582d48927) (w 0x18d43408ce50b55 0x17e43528cca8983 0x132e06a878e8987 0x1af433f8bc70dbd))))))))) (q (q (q (q (q (q (q (q (w 0x163455c873289c3 0x1f6408a841d0a76 0x330c3ed8a95138a 0x8c3e586fd0212) (w 0x1104016808089cb 0x18ac0a1817b14b6 0xb637e853b13c6 0x2dec08a83f50fb1)) (q (w 0x13943eb802d083a 0x1f6c66187cb069e 0x1bf408481390046 0x36f42a0821e805b) (w 0x6f408587d71462 0x1f2c3ec834f0cda 0xb425380230f8e 0x2ba2016c38d0f8e))) (q (q (w 0x364c085813507e2 0x187c0a287d9037a 0x1f3c1a783930fae 0x1f1c264838d0f96) (w 0x14fc221841c8103 0x42e28f853b0a66 0x123418d80e50b81 0xd3c03d88b91106)) (q (w 0x10742a08eee8287 0x1af4361862b0dde 0x5ec37e87330dc2 0x1a2413c421f8cde) (w 0x87c28f810b099e 0x1f5c14087b70286 0x1f6c3e7834f0726 0x1f1c01680810f96)))) (q (q (q (w 0x2f02016c6b10046 0x1f2c37e82e10d12 0x1bf410340818046 0xd1c42941438ace) (w 0x17c0408ee91cf6 0x20601187cb0376 0x2040858227043d 0x1bf43ed82810f6e)) (q (w 0x20633787d70d62 0x2dac0d38357010d 0x13243378081026a 0x50c3e785670dfa) (w 0x375c3db40818fae 0x4fc3ed828100f6 0xe4c1ca87d70102 0x1f140f381430f9e))) (q (q (w 0x1bf42bb87c70f96 0xb601686b10046 0x1e6a040c53b11c5 0x39743ec8d93069e) (w 0x1f74002843d0f8e 0x15dc3e9840f0042 0xf22043c3ed0dfa 0x2cd2085c109038a)) (q (w 0x1a0c2c682e3014e 0x18d446f86ed0a82 0x330c1de87c5069e 0x1bf404381090fb6) (w 0xa642e18ca88287 0x42404286030116 0x22e33684a50dfa 0x4245bd80a711c5))))) (q (q (q (q (w 0x1a5c2c384f8838b 0x81e36d86e10d1a 0x2c05b81ad05a9 0x1404235804b020a) (w 0x32a420e80950cce 0x71410386270c4a 0x22c3e38d930cde 0xb640a184a50cda)) (q (w 0xd3c0bc8109010a 0x1bf4043810b03ce 0xdfc683404b8aee 0x17a42538625180a) (w 0x1ec337408b8dfa 0x1cca04ac6e1062a 0x36f40c481b314fa 0x1f1c02c8a2703e2))) (q (q (w 0x10e43eb8133080e 0x150404580950c56 0x107424d853b0b1a 0x12c3ec83d9022a) (w 0x5ec0f38179069e 0x2143e881090216 0x1bf42bb82d9010e 0x2e00581a28097)) (q (w 0x136c22b878709f5 0x15946e184bf0b1a 0x1adc3ee80210fa6 0x72202cc6fd0a72) (w 0xe24193832f1526 0x1f140f3813f070a 0x1342043c335069e 0xb6258873f005a)))) (q (q (q (w 0x1f6435483df0a05 0x220c071802d1b26 0x106c37e8577010e 0x16420785650fa2) (w 0x1cfc216402d8f8e 0x166c26582430ae6 0x14b446240878546 0x654000853f0a4a)) (q (w 0xc6c19187130e6e 0x22e39f807b1172 0x110c15186af010e 0x1643e8802d03c6) (w 0x22a043c04b0f9e 0x17640d982e10156 0x15dc3eb859f0bca 0x22e0f184430546))) (q (q (w 0xe4c39f83d500f5 0x1aa41ef808b012b 0x1bf401680870fb2 0x103c3e8804b0f9e) (w 0x10ec3ee402d80b2 0xb402c840f010f 0x1660a587d2805b 0x3abc3064087810e)) (q (w 0x165c1bf8b1d0cf2 0x1bf431286e10942 0x1cfc3e8408b8a76 0x1b8418a890d020b) (w 0x42e37e853b0c4a 0x2efc04ac0950fad 0x1f3c20e85330d86 0x1f44016804b0dfa)))))) (q (q (q (q (q (w 0x193420e410b8216 0x1d4a08ac6fd0796 0x82c03b867904aa 0xae40458d69172e) (w 0x1064193837f0576 0x454528810912ba 0x37046e184bf0406 0x14e401081490fa6)) (q (w 0x1bf404386b10216 0x243203bc02d0096 0x31c20e8d07062a 0x370425f8a510212) (w 0x843e9802d0dfa 0x18ac04a40878126 0x1f3c37e853b0dc2 0x12c04387d10222))) (q (q (w 0x14cc36186dc8117 0x1f44088808b083a 0xb6043802d0dfa 0x341c25682fd001d) (w 0x1a5c04e8dc11b86 0x1f4429c87330d1a 0x21e016866f0dfa 0x1a342b2848900f1)) (q (w 0xd3c37740798d2e 0x10d42c685410f8a 0x1af41a28179083a 0x19bc37e86e10e66) (w 0xb43998079005a 0x107203cc6fd0212 0x14ec37e81090aca 0x19bc168408b80f2)))) (q (q (q (w 0x2f4c3eb40958566 0x13f43468a130f9e 0x131c04a80c7016e 0x147c043802d0cde) (w 0x1bf402580790116 0xf8413582d0812b 0x19bc04a80dd001e 0x107404384c9005a)) (q (w 0x42403c853b0116 0x78415640958dfa 0x1834467819f0d1e 0x112433d86790c3e) (w 0x2c27d848507be 0x107424a80950012 0x19bc02582d90116 0x1bf4084802d0e06))) (q (q (w 0x1072005c0790a76 0x2c0bc808b93d6 0x1e429d86fd0212 0x2561c987d68017) (w 0x1edc52783fd0502 0x1f1c49387cf0fb6 0x45c38180870096 0x14ec084800b083a)) (q (w 0x133a04ec6fd00f2 0x1d9c3ec80c70982 0x173c3eb86230e4a 0x2c04e87cf0fb6) (w 0x132433780790a3e 0x2e0258087005a 0x103a016c34b0ea9 0x2e04384c90016))))) (q (q (q (q (w 0x103a025c257081d 0x1e63e980590042 0x21e1a689fd1279 0x1960f186b100c9) (w 0x664007874f1355 0x1ce431781d70b42 0xabc4648c9d0d56 0x124204ec6ad0da6)) (q (w 0xa5420a40b7978a 0x1d5c5558a4716e6 0x18743e740dd8eaa 0x1f6c34b8ce90217) (w 0x36e452983ef0dbe 0x8c3ea855102c6 0x154466a87d08223 0xd6c3e280230faa))) (q (q (w 0xd6c3e283590222 0x1f4a088ce910c5a 0x1f743c3818d1862 0x10742dd8ccf0062) (w 0x1a5c361853d09ae 0x1b6c370868d0d2a 0x1e1a018c0df0c5a 0x2dec61884f90262)) (q (w 0xea464587b51e12 0x1f3c35684bf18a6 0x1f6c010861d0fa6 0xc437b86fb0fba) (w 0x3a44118811101be 0xd64529835b0f8a 0x26a2018c0230faa 0xeac20380df804a)))) (q (q (q (w 0x30c427c89cb08b2 0x3c2430e87cf16f6 0x1ab43ed853d0a6a 0x44601087d3097e) (w 0x18643ec81b31aad 0x1364606800f0cd2 0x44408584bf16a6 0x42e3ed80210fa6)) (q (w 0x39c3c881810e2d 0x1f44073c349152e 0x1bec3ee87db0216 0x1f542a883350dee) (w 0x1f5c1ad87c50046 0x39c3ed41118062 0x8c3ea87d70aa2 0x147c4ac858081cf))) (q (q (w 0x1f542a880e70292 0x522073c7d10046 0x333c3ee810b1b72 0x1f5c01187d50aa2) (w 0x39c01187d512b2 0x3a4419a80310222 0x1f1a018c35b0f8a 0x4c20140e78e72)) (q (w 0x3542009c3fd07ee 0x42e3ed87b7144e 0xcfc72b868101a1 0x446549846681a3) (w 0x177400780f7020d 0x7f43e340f78e3e 0x45611883d6820f 0x1a4208bc1a10f8d))))))) (q (q (q (q (q (q (w 0x1bec1c541318a52 0x4fe29488328267 0x101a0a1c2b10625 0x52e27a85b3095e) (w 0x1f1a0bcc1f90f8d 0x102428d417b920e 0x68e05587468343 0x1f120e2c4250505)) (q (w 0x5bc3ea41c982c2 0x79e35382fe83c3 0x57c14f8a4b0d45 0x7241af81e1055e) (w 0x79c35b8a4a83f3 0x3f40f081f90fba 0x1ab402541e78392 0x3f40f382f50bba))) (q (q (w 0x14240ef404b8392 0x1b4c355809d03ae 0x1ab408085670a1a 0x7840e482af02be) (w 0x10ec02c404b8096 0x12e02587dd03c2 0x14fa02cc6f90101 0x20a040c287091a)) (q (w 0x180c3e3409d8c26 0x79e2b68c3e8393 0x30b20fcc69305d1 0x2f405d41fd810a) (w 0x2f611d82368177 0x1f1a103c6d707a5 0xa343e3421f8c02 0x8c614787c6844f)))) (q (q (q (w 0x1f1a0ccc1990f8d 0xa643e34237852e 0x90e2fd87c68477 0x1f1a12bc6050f8d) (w 0x17943e3428d8bee 0xa5e2fe87c6851f 0x1f1a14cc5eb0f8d 0xa143e342ad8be2)) (q (w 0x1d603a87c6850b 0x1f1a037c06f0f8d 0x67c3e3406d80da 0x72e0e587c6833f) (w 0x1f1a0e6c1cd0f8d 0x7543e341cf839e 0x74e0e987c683ab 0x1f1a0cec19d0f8d))) (q (q (w 0x7443e3407380e6 0x7d60fa87c683a3 0x1f1a0f9c1f30f8d 0x7dc3e341fb83f6) (w 0x7760f181dc83ef 0x6b20efc1e303bd 0x78c0d541ad83c6 0xba60f186108357)) (q (w 0x182217ac1e30c15 0x52c07041e383c6 0x52e32a828081c3 0x16e2032c65500c9) (w 0x8ec0fd4281822e 0xbf6320864283f7 0xa02189c05f1be1 0xe40034345851a))))) (q (q (q (q (w 0xd2e0e982ec8073 0x3021acc23b0711 0x98c2154027804e 0xdfe2f688c48183) (w 0x82a1c2c0050fb1 0x252a142c231050a 0x16f2189c9970626 0x13ea1c4c621075e)) (q (w 0x38c2a0867f0b52 0xd3c44188df0dda 0x40c176438b8c6a 0xc74703439583a2) (w 0x116c180821c877b 0x29ac2f1859f0b5e 0x310210ec3d90d52 0x2f445f543018486))) (q (q (w 0xf6c0228bea8793 0xf56606878687a7 0x2d821f0c2570d71 0x28ec09085410366) (w 0x2ce42b441218c6a 0x15046de43f191be 0x1aea1fac1bd0ca2 0x3a1fbc6f3043e)) (q (w 0x194a1feccad180e 0x2b2a201c0d908e6 0x1a945f584198776 0xf2625f83c88837) (w 0x37a024c04917d5 0x11402440298052 0xbc412881de808b 0x12615b80fb0c32)))) (q (q (q (w 0x2fc206fc231020d 0x8c6106818304d2 0x22e2128c1170ca5 0x1ad2215c01f003a) (w 0x1a9c1f0442d843e 0x48c1648052886b 0x23041f382090bbe 0x19bc30f82cd0b3e)) (q (w 0x115c0cd443d8d52 0x110656885028337 0x252c0f6805b04fd 0xc6c28d80c90282) (w 0x6246b684090646 0x16e15187a90e6a 0x624069852912c9 0x172c20883cc8283))) (q (q (w 0x1a1446e8bd70eea 0x2554269836f0e1a 0xc8c18d8965030e 0x82213fc0d3025e) (w 0x187c75888c107ce 0x62444c8aac8813 0x158c2ef84088823 0x73402281f28813)) (q (w 0x1a64158800f0c52 0x1d2c16b82cf01b2 0x11611d866f029a 0x1b9a0a6c19b0881) (w 0x1b6a220c299039e 0x6f449d44578cde 0x312458e8cfa88cf 0xc2434a82850b6a)))))) (q (q (q (q (q (w 0xa3430f88c1177e 0xc262b28a6e850b 0x81c235c9ed1891 0x6aa103c28d022e) (w 0x16f20d5c789006a 0x1072239c28d022e 0xf2e4f583cb0916 0x676316819d0b6d)) (q (w 0x1432242c1990c5d 0x12120e8c1d10206 0x84471e43318662 0x4f609e8584890b) (w 0x15fa245c04b0f95 0x22ec541413d827a 0x66406f44a18856 0xe3434e849c81bf))) (q (q (w 0x7ca24ec5bd0b6e 0x41a111c2eb0446 0x1eda175c23700ea 0x1c3a253c9571b32) (w 0x23143c0831b0656 0x128424089fe895b 0x2ec422382bc895f 0x1072223cad90a52)) (q (w 0x19bc16b44c187be 0x167c147811712be 0x13961e289848997 0x1c40358d67001d) (w 0x1394250800680d7 0x26ba038c43f1b26 0x94c0ef44e782c2 0x13d615886c684a7)))) (q (q (q (w 0x1a2a27bcdbb1c75 0x682282c2ab096e 0x2cb445c41a18546 0x6f40728007030e) (w 0xa8c13c8d93087e 0x1360268252830f 0xb9200ac01503dd 0x462058c2ab0162)) (q (w 0x31c21c890d062a 0x46629e8c3709b2 0x2f120f7c0ff18a9 0x7546bd42539a1a) (w 0xaae5da8b2084f3 0xb964e588d9001d 0x1f9221ccc530f9d 0x136a28cc16f02c6))) (q (q (w 0x101403984330f0e 0x12fc1ec88a10816 0x2dcc5e443a5874a 0x147629487d08867) (w 0x2f4c4b2823d025d 0x15e4247800101a6 0x1df45ba873d1b3a 0x261c2a2854d075a)) (q (w 0x1072000c7cf0fa2 0x904378423d8932 0xe3c54143ad869a 0x198c1098cb90136) (w 0x26e1a3834d1c12 0x26a247c1010f89 0x4f42a280810dd2 0x26e30784810afe))))) (q (q (q (q (w 0x20419a86fb070d 0x1f6c307815d0aa2 0xcd437481e8827b 0x134c215870c83d3) (w 0x123469782870e52 0x38421bac3750546 0x2cc2574499877a 0x1b0418b830310ea)) (q (w 0x302c4a7803f067e 0x72c529403f8546 0x40439f86d08167 0x1ab42a885410f8a) (w 0x149e000857b0f96 0x12043e68a010fb5 0x5bc3e585290afe 0x1f3c293800102ba))) (q (q (w 0x14ce0b780008a4f 0x157600081d90a4d 0x134c25a8323082d 0x34c4aa807b0102) (w 0x146441181390c1e 0x105e1c785d28103 0xdf411b83150279 0x1cfc4ab809b121a)) (q (w 0x138c2ae80810f9e 0x1f4429985270002 0x18cc6c38dbc8003 0x2062a88ac1069e) (w 0x12d418d838f06fd 0x4bc269860f0d02 0x34c2948e8d12aa 0xbf4462409b8902)))) (q (q (q (w 0x1a0425a831b071e 0x183c09784d31a32 0x14a40698e8d12aa 0x172204dc09b10ba) (w 0x18d409ec685037e 0x20f441d895504fe 0x138c2d1809b027e 0x34c098409b8002)) (q (w 0x50442b413189ca 0x374c09888588a33 0x4c40a088388263 0x26e000809b0a32) (w 0xdfa098ca450aa5 0x1a0425a84610636 0x3a344aa860f025e 0x4240852901a6))) (q (q (w 0xdfe04d85bf09c6 0x4042dd862d09dd 0x1fbc1c681810b3e 0x134c4b28859105e) (w 0x5040698e450b26 0x41bf881f0a52 0x277a04dc7cf0136 0xdfe6f7863f077e)) (q (w 0xb7e4e982df1189 0x118602f81bf03d9 0xe340c083150989 0x17c07988c489df) (w 0x14fc340838f0636 0x3a344aa84d3025e 0x242079c54501a6 0x21b418d86eb048a)))))))) (q (q (q (q (q (q (q (w 0x25542c9812f0d02 0x183c07980d31d1a 0x24600085291c8a 0x4bc41c84ef1045) (w 0x50472284d312ca 0x26c048813f0ec2 0x123476940918002 0x25e02e833f012e)) (q (w 0x3a344aa841709a5 0x14a42c9860f01a6 0x26e000809109c6 0x1084262865f1079) (w 0x2dcc0c0838d0522 0xdd418a854d0dd2 0x22e426988391046 0x1ec1be859319ea))) (q (q (w 0x1740a08e8d1d9e 0x24404d813f0ec2 0x357a048c00109c6 0xf8204dc63d04c6) (w 0xf8440940f38d5a 0x10742d080ba827f 0xf246188c531916 0x12fc3c382bb01b6)) (q (w 0x12fc46b8c0d0177 0x14352851d01b7 0x128a122c51f0fba 0x1406d42918ada) (w 0x17cc6a140db8d4a 0xcfc6c583f08577 0x1400680488793 0x10ec3ea400d8d4a)))) (q (q (q (w 0x1db2122c2450093 0xc2420e4417937a 0x128e37c85910212 0x136a122c2450fb9) (w 0x19a405d43d587aa 0x12fc46b84d9181a 0x1aa462344c58d5a 0x15842b284e889b3)) (q (w 0xefe1df855e89d3 0x13be011800b0f95 0xd3411f8d29048d 0x91e31c83f8847f) (w 0xe0a1fcc0f90a05 0xd6c059c2ed0166 0x13464b45198202 0x13602785170d3e))) (q (q (w 0x13e28084970839 0x125e29c84e90945 0x42458e8b7b03f9 0x29c1f441fd8df2) (w 0x149e1ec85428a03 0x21c191831b1ab1 0xa8c069807b0586 0x114c784845e810f)) (q (w 0x56a069c4bf1862 0x33c71b404d809a 0x1c3a229c2a30192 0x1f6a072c0eb01ca) (w 0x7843ea87cf12f6 0xa1e19f828681d7 0xc541c3825d1abd 0x18d46c9807b066a))))) (q (q (q (q (w 0x1ec4ac87ca80f7 0x1bdc00287d902ba 0x1f444bd80eb0f9a 0x136080804c80f7) (w 0x1aca075cbf50fb9 0xc043ee42438486 0x1f2c2478c3088bf 0x12fc06d83c91e12)) (q (w 0x143ed87d90d4a 0x123c09040db8fba 0x1f445e982870f96 0x138c22f87d701b6) (w 0x120407587cd02d2 0x1f7400287d90fb6 0x38c21f40db848a 0x1f2c1e387c501a6))) (q (q (w 0x143ec86a5199e 0x1f1424780d281d7 0x1f3471c81690f96 0x143ec86a501d6) (w 0x34c17a86b881a7 0x1f6c24080050d4a 0x1f6c2bb807a81a7 0x1f7412280db01a6)) (q (w 0x106408f407b8f9e 0x34e31a84bf0d4a 0x1263ee807b0091 0x370c29c84e90c6d) (w 0x36e35283ce80f7 0x16545bd84590151 0xea464587b51e12 0x1f72054c4bf158a)))) (q (q (q (w 0x2a43eb40eb870a 0x41462f40a981a6 0x12412b80a901a7 0x1f7406d80eb0fba) (w 0x1a94079813e8153 0x2a402483ed0fba 0x2a7c44d40a98fb6 0x143ec86350d72)) (q (w 0xfb43ed87dd0d4a 0x1f3206dc0a90092 0x36e3ee80db1c9e 0x92a075c0051d7d) (w 0x1bb419a863519ca 0x19fc22740f38c6a 0x9d41bb83350c6a 0x1f1424781e101e6))) (q (q (w 0x1f2c2bb83850746 0x1f7405487db01d6 0xd846c240eb81b6 0x252c0dc81bf0ea2) (w 0x130c3eb80f1088a 0x1f643ea80850fa2 0x36c002824504ea 0x3ac3ee80490152)) (q (w 0x11c08340498fb6 0x3514024404783ea 0x41467c40498fba 0x74c14785d48153) (w 0x74c6bf40db8b3e 0x3c60b88baa81d7 0xb0a079c003108d 0x1f3a083c2bf0a96)))))) (q (q (q (q (q (w 0x143ec87db00d2 0x1f543ee80490fa6 0x4fe02487d2823f 0x1f7412b8e690d75) (w 0x152465e8547182e 0x1f6c08f813f0f96 0x3063d180c0827f 0x2a820b8c4b30fb9)) (q (w 0x5c43ed8435063e 0x5bc25941718fba 0x47c3ee813f02e2 0x12403c411f8faa) (w 0xd0420e411f823e 0x1b4007413f8f6a 0xa8c077417180e6 0x2efc34a8c4881df))) (q (q (w 0x1aec052811e837f 0x2963ee811f043e 0x15243ee8e2d0709 0x1eda10fc0490fa6) (w 0xad408889571756 0x1f2c35380311322 0x1f4c2a48385043e 0x47c3e687010092)) (q (w 0x366c3eb421f8fba 0x1f7408f87cd043e 0xe0c18a8de6843f 0x264415082b516ee) (w 0x1a9c018844d0fae 0x47c3e687cb0e02 0x1243e987dd070a 0x1f4c3ee838501de)))) (q (q (q (w 0x29410f87c50092 0x19d415a828a81df 0x6cc071863305ee 0xcd45ef84f11bc6) (w 0x17cc30f831f190e 0x152407887b70782 0x1f6449087cb0d4e 0x1bcc02487d3000a)) (q (w 0x2e9a078c11f0fba 0x2c7c34484bb0f52 0xf042a4891509e2 0x1f6402487d31242) (w 0x3c43eb87dd000a 0x29607780a50272 0x294078c13b0f89 0xdac3eb40a581de))) (q (q (w 0x10d43e540ef8f9e 0x31f43e7421f8f9e 0x29605287dd023e 0x29402480790fa9) (w 0x1f3c21487ca8093 0x100478484da814b 0x1f643eb828f0b3e 0xb0406387d3097e)) (q (w 0x12426481730546 0x114c01c8992823f 0x2a0c4bc803d095e 0x2dcc3ae40398192) (w 0x18f41a88e3f04f6 0x137c2a986650a3e 0xe41c683910b4a 0x1204063801b0c3a))))) (q (q (q (q (w 0x5cc3e984bf031e 0xb043ed87d5023e 0x132402482a3125e 0x18ec0b983d08037) (w 0x184c1c687730aa6 0x6542db85b90e6e 0x12424084850302 0x1f643eb859f051e)) (q (w 0x4b409285848073 0x132401c88b9007b 0x1f543ed84a10902 0x47e52384328073) (w 0x4a471f8ca316e5 0x8fa094c11f0256 0x33d20b9c2a30482 0xe40b981298252))) (q (q (w 0x6c3ed87d50902 0xc04887d28037 0xfb400d87d50fa2 0xe62468e108037) (w 0x253c0b9848d0931 0x1f54240833f007e 0x357a00dc01b0fb6 0x381201fc2411a1a)) (q (w 0x4a40ca42118422 0x1cec25082a30586 0x3824195803d0ea2 0x1d44387839b0902) (w 0xfc704836d0736 0x1f5424084a10c6a 0x1baa00dc01b0fb6 0xf4201ec63b0a9a)))) (q (q (q (w 0x2842a68779084e 0x6cc03e81f8807f 0x40451d82ed0a82 0x1f631a835b0442) (w 0x27bc3e9861d091d 0x1f6c3e680310696 0x6c3e581d30faa 0x16142a4803e8143)) (q (w 0xfe2408bc90ede 0x1f6c3ec80a102de 0xd2410940a18faa 0x1f3403e87c502ce) (w 0x47a03ec6350f96 0x1f46fc875502de 0x18d422587d31c12 0x1f5424080a100d2))) (q (q (w 0x44200dc01b0fb6 0x27ec193832f06ae 0x2c8405c8c5680fb 0x294c105838d17b2) (w 0x12343d984ac8143 0x1943db817503d2 0x24343eb8315090a 0x15342a2809b138a)) (q (w 0x2f242a887c50902 0x19602487cb0942 0x140c13780e316b5 0x25e41e883bb0eee) (w 0x1940638b21071a 0x32f43e986a9097e 0x15342a285410fb2 0x161428f803f0f9a))))))) (q (q (q (q (w 0x1f2c1518bc90902 0x19604887d0807f 0x1c3c67a80c716a9 0x18c5ba8b731642) (w 0xfec16d838d00be 0xfc28b83bb12f2 0x15042a8851f0f8a 0x26c2408bc90b0a)) (q (w 0x1f4c1f68065097e 0x79449e403f997a 0x15140f483d11cea 0x38fc30787790eae) (w 0x76467a831b0f9a 0x57465e809b005e 0x121418a88b9007e 0x17e24087cb121a))) (q (q (w 0x1232048c56d03dd 0x170425e877f1b5a 0x60c2a287550eae 0x1cd44978e3f0606) (w 0x49409380c9023a 0x132402f82a30136 0xfb465e87d300ca 0x9ba02fc7cb007e)) (q (w 0x174454b821701ca 0x2e62a8834f0692 0xc3c4bc8f090141 0x55c1dd83df011a) (w 0x12fc354850302b6 0x6044bf408d8b3e 0x15b471f841d0f76 0x167c04685410ad6)))) (q (q (q (w 0x4a4163408d82ba 0xc404687d70312 0x26c01789570f9a 0x4041f680650fb6) (w 0x2cba050c01b0faa 0x1f5c1ef87971e12 0xc42a0808d0a06 0x49c4ab87cd1c7e)) (q (w 0x1aa43ed8125005e 0x4041f68065097e 0x6c3ea80a1018e 0x23630e87c4805f) (w 0x1f4c01f805f005e 0x1f6c00d87d5197a 0x262c486402f8fb2 0xcd43e280b102ea))) (q (q (w 0x364c1e381bd00e2 0xb4c3e680690f96 0x357c12e84811c12 0x7943dd403f8c6a) (w 0x15047148e3f0b06 0x16fc2408175009a 0xfb403487d31abe 0x18d4085803f0062)) (w 0x1f5401782d30f9a 0x1f6c04687db0036 0x1b8faa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7933054824773782511656),(1,712789),(2,2040039),(3,212944729368084356829397696516),(5,15101075511),(6,1121514516997365801),(8,8560302679977648242821),(9,15089796980401340850194),(10,26391030841349),(11,1783460090746355756),(12,10773348923201055662093),(13,131956428316725),(16,14295179351),(17,15101075639),(19,7932924201697455186054),(20,118211795296389),(21,869295341517537352),(22,1480759518735630159382039777918980),(24,12953575607),(25,127008962437172),(28,2068959301668795535373010177687591),(29,120960574332980),(30,67077793390671),(33,21460573363691889757585447),(34,633898145827805806685743120424),(35,70126183859674299409661992),(36,983093),(37,100609676443681),(39,9076811512392449597590),(41,71335183677961896652873934),(42,4888650045273899197649841059971124),(43,29319771890910581945237545),(44,132506252320956),(45,4132525571261367492649),(46,30240126918697),(48,16644743255),(50,968390481539768373),(52,508963389251969097),(53,8191322753160126275721),(54,110510113611816),(55,79723788017704),(57,110510113595432),(58,110510650499112),(59,1085491218206875701),(60,1843414),(61,9187509996731512823957),(62,140750441668753),(63,441397847418920998),(64,74357498236005660722913311),(65,77380144848943668265959486),(66,123709488275657),(67,36875927229897140192215044),(69,77380144799409572540940448),(72,9076766473647597805703),(73,15101239416),(74,125350030417989),(75,2398324456701556834308),(77,508960089106145321),(78,77380144722825282889556030),(79,495452587550908438),(81,616549454487871562718372356169),(82,1153058409978331190),(83,1013431426623283399),(84,954818650702258217),(85,66526896447535),(86,3579087227949844643884),(88,30239120072723),(89,77378373754333265394843688),(91,1819507580134080556),(92,34155733401256585957990404),(93,609136020680570719887990751285),(94,6912614447),(95,8892344071655152689311),(96,279804675344751563679820251177),(97,486444291267928137),(98,9076811512392852299977),(104,495442692818870327),(105,116552595071029),(107,117107988783156),(108,117107988668468),(109,9076870067985376010280),(110,3578997144961375633440),(111,8892375573758436868136),(112,4868332969419031669536101363744904),(114,1787959290716413956),(115,1031427681042202664),(116,1783478785061494816),(117,596757225156310956347804008488),(118,5192905991532160519939201430634549),(119,132505446154312),(120,86867928686645),(121,136353669906519),(123,75263528333258758328188980),(130,14227513365),(131,238718271128633350),(132,140752589643991),(133,1080943082788888617),(135,74357793388417197140197542),(137,1753173),(138,8449577165794013380660),(139,125905154768936),(140,9224331419037884407861),(141,648580473110831136),(144,968374535265853543),(145,1085494519158989007),(151,414377898989232148),(152,66497856563543556942970953),(153,132504104468532),(154,8892362084403857621044),(155,103914653884478),(157,53330676457503),(158,495452589429956615),(159,7859231820238325686407),(160,454916894383054889),(161,9224227824150619832372),(162,1085497268072390852),(163,122407465861130195111559172),(164,132505916678317),(165,9150616447001911697425),(166,42540285934638239735802494555430191254),(167,9076829532289255514262),(168,1108009767845683378),(175,1753209),(178,292768063391260689),(180,436899746759057439),(181,35738288988177),(184,110510717607976),(185,508950742049398831),(187,8302025743298309906577),(188,1044926384022028328),(189,8892235973167118614568),(195,31133012942784498808201247),(198,991319),(200,454903698095767557),(201,10773132750418941878293),(203,192968183365676),(204,95118829191208),(205,9445818463005751959728),(206,1044961022799355944),(207,90718635196456),(208,247727119315271686),(209,549505682576769071),(210,95118829854772),(211,125905692565556),(212,125905155432500),(213,5192871331932398137137117482360873),(214,1026915284114505769),(215,8523364151434700537988),(216,138003139313814),(219,9445795936212058947734),(223,9445818460808205271204),(226,4021840612565532917804),(228,132506789158952),(229,100617059360808),(230,96218475716648),(231,127005338427432),(232,968374534258720808),(233,127005875298344),(234,127004801294376),(235,103366039478324),(238,819750800901324841),(239,1035923583015108649),(240,15032918049),(241,9150666052579048063017),(243,118211392823431),(247,74357129229057803783757959),(249,792724804889280552),(250,1044931881714614312),(251,8560081975006121230376),(253,8892375584755567099944),(254,8892375602351042011312),(257,1085491219684565180),(258,8855477612803018834121),(259,633898146344350677795852419112),(260,8892371100950840639688),(264,62129789444141),(265,279807697290302658488111005712),(267,62128917176382),(269,16712081637),(270,8855477612803018793106),(271,136894029938728),(273,57733181580107307199561768),(274,8560302678328783478967),(275,106114751766568),(277,9445818459149272883253),(278,74357461270451130555687062),(279,8892375605649576943782),(280,55314222987560406170837033),(281,968391031363395743),(283,106114751537192),(284,138003138920510),(285,132504104607784),(286,1085487370991141009),(289,1153058410315161640),(291,18777576760563608337073105003390361644),(292,70126147083293487807922309),(294,495452588222111785),(295,2089330851418863430236513585381380),(296,1031424929914322984),(297,14905433118057158860849),(300,60480052248614),(301,408554368845263309126966394926),(304,292763115857379348),(306,2271852729299684337516471925555249),(309,122060220711091),(312,4169459592355054501933),(315,62129319690278),(316,74357498236005668642414632),(319,17115838926879333119116646660031455238),(320,8560320698773867495464),(321,4021840609816753848364),(322,633898146344368698791768424488),(324,574474001885821943890972172341),(326,132506789388328),(327,128108608659496),(328,8449613206687674048671),(329,2287643987311497232388),(330,436900846203641888),(331,128108474212392),(332,132506789404712),(333,454910296508080181),(334,6936430685860395515956),(335,1013428127954034847),(341,69219120722232883017269396),(342,128108608430120),(343,12282388532),(344,12550823988),(345,12013690932),(348,8412728724639796789448),(349,136905372770519),(350,34155475169369098644021280),(356,609137834475191565150976254004),(357,463926289976598566),(358,132506655170724),(359,103366039732276),(360,103366039601204),(361,4169428084751191253033),(362,846774597487591476),(363,103365100077108),(366,29017724957496355706208286),(367,255044061170314536238813904927),(370,9076766462650870710404),(372,9150666052578913615913),(373,8560194579840212541480),(378,8855486620552901754921),(380,35737148137504),(381,81368155865140),(382,67077122310191),(383,1107986123714625588),(384,136904567349288),(385,32989308706842),(386,8560329705974398378119),(387,152464945163502311546685179008287045394462),(388,9445818456959310553295),(389,119859586490514),(390,1040449723704950919),(392,46733808115765),(393,2048704128861739008102404838277124),(402,508942496181854240),(404,12685107252),(406,508960088569339945),(408,100616924201000),(409,83017289097269),(411,35738087759892),(413,1819489987276906528),(414,35737819283487),(418,8892362092100639424552),(420,6510043167),(424,62128917282833),(426,27203708975713965023019052),(427,106115691282591),(428,9445818439365110792232),(431,105015642783903),(433,981899631423725713),(435,1031448572636536884),(436,14647178705423942434820),(437,132506520821961),(438,495452588758982663),(439,50583239294995),(442,27808467073957205939494942),(445,53332622778385),(446,436900846606147637),(447,56631359037513),(450,2039910),(452,8892375604549931081892),(453,7932608915081540313119),(458,968378385771323432),(461,7382458423),(464,9445723839577706635305),(465,508963389251788831),(466,574474001627558523517201195048),(467,8892371100951109099721),(470,51680737927215),(472,37178011155901248191430686),(474,224306748031007),(476,272377941655830038214613516332),(478,508942496181952557),(479,7099098405943902394214522540318750),(481,100059920695328),(484,7932608915082211418165),(485,9445818456958974992544),(488,98531217821736868141146180),(489,9076766475296462413959),(490,990909030103965749),(491,968378385771298868),(494,7932955736241568268447),(496,136905708085288),(497,7932969247040450379935),(499,1085493417768132796),(500,70126110248358183530209478),(501,8449577176790337634356),(503,132505916678318),(504,968356390840885310),(506,7932563858195015458857),(507,16712081448),(508,74357129229057803179778195),(510,74356870965618727242055812),(511,1085494519158644788),(513,968391030155026484),(516,9445818460258449391809),(519,1753300),(520,9445187876035798409257),(521,121510330745036),(522,224306412503116),(523,864796144500457525),(525,75263565330311552818798693),(529,436884902009708561),(533,37936842579973),(534,136905708412968),(536,454914145604149284),(539,270246217769164845),(540,118211795853384),(541,16711950551),(542,77380144826437217619025972),(543,463901001746030614),(544,9076883578784056729640),(547,34155733477834273908514848),(548,132504104607796),(549,62129319837743),(552,33551233697059560227438622),(553,25994192765706785817534470),(554,1121528813736067272),(555,1153058959399591988),(558,508963385963290661),(559,125908510769192),(560,463910896545333255),(561,35738289020960),(563,495452588020785193),(565,9445818460808205009060),(567,495446542250442814),(569,8892393618947298459688),(571,999917328065290387),(573,1040457422434017446),(580,1040455223410835663),(581,35737752207393),(582,34088551882759),(583,118209782145054),(584,1819507580134195244),(585,1819489987679674417),(587,1085493419378925781),(590,584377824689692690899568074804),(593,1085491220154384599),(595,79172421296220),(604,29140346839060),(608,1040451375120089287),(610,8117535783463566106677),(613,69823915646403678931681320),(618,508963389251706911),(620,8523395679382683246727),(624,990895280369737796),(626,4169428084751191056391),(627,35737685065759),(628,8449622218285445210325),(629,508963389050462263),(630,1067408643198722116),(631,1843393),(633,77380144776877828696440991),(634,9076816018191838306356),(635,3394583755666279964677),(637,122060220711062),(639,999917328065093779),(640,574473095302164728314827768009),(642,549493036313665555),(644,1040453574142976132),(645,1085493419378811056),(646,968374536339898420),(647,68916630976875146272342069),(649,463909248217456662),(652,77379185424583307497300008),(653,247727119650816006),(654,14227873885),(656,53332421550112),(659,8560329705424642711685),(663,237713202851810145945258303511),(667,62129320009773),(671,3394583758416736583686),(675,508963389050380329),(679,436892599463444511),(683,136902150586440),(684,62128715857967),(685,508966136889843753),(689,132506520658097),(692,62129319755838),(695,6510092319),(697,463924641380319239),(698,60477502054422),(709,6510256159),(712,132506252460237),(713,6510313503),(718,222108194734179),(728,8892371100950639321294),(729,123160269267102),(744,51680737746966),(745,212951379493263056944465543198),(747,55531042119757),(749,1108003719121903763),(752,103366375022644),(755,250081419315593285390900969476),(759,1736791),(775,53332488609865),(780,118209782268051),(782,62128917127199),(788,9445858998149767872564),(791,103366375276596),(796,508963389318815791),(809,100616321007668),(813,8892402627798036652240),(814,1121518367771648213),(820,8523364153085176357047),(821,1153058409173975092),(823,12953559092),(848,34155622797368732877774892),(849,97868145918004),(853,12685000756),(855,56628540227631),(859,16711950549),(868,7933045821429597528223),(869,9076662876008936013876),(871,8302003219252859297939),(873,1107986125392363572),(876,124807187562548),(890,124805576818740),(899,9445845486803948634164),(900,213856219611140),(901,53332018872340),(902,216055242866692),(903,218254266122244),(905,213858904293420),(906,222652312633348),(907,106115154346036),(909,968380035038961716),(912,3350793),(913,66498779337639290651852852),(915,3186967),(917,3252503),(919,140753327587507),(920,3350807),(921,1153058958325850164),(922,454896551404675113),(927,5704687637),(928,8560329690577946525758),(929,968391031362986036),(930,846766899094143028),(931,67077793103919),(933,135802303840308),(934,216057927548972),(935,1130504123327889460),(936,217707194990636),(938,222105241501740),(939,224854020571180),(940,135802303709236),(943,1044961022799355956),(945,8560320698774203703348),(948,4787215711312250152694669764755508),(956,3318087),(958,222657145061452),(960,217709342736460),(961,1153054010523369524),(962,3318111),(965,117110606028852),(966,117107988676660),(969,98531623726679228825583688),(971,454900949786730537),(979,508963386433019926),(980,55528894382085),(986,14698586308),(990,62128917299277),(1073,35738154885151),(1076,508963389050462239),(1078,6308913214),(1080,2028384578034299038793861311807492),(1089,34088551882774),(1101,128101158518856),(1104,1040449725718405270),(1105,463926290647785513),(1107,454916893846347846),(1110,999917328266420359),(1111,67076518060087),(1116,30240126828564),(1119,16712007863),(1120,1153054011127726268),(1122,3320765255823988736044),(1123,17181909207),(1125,17181909175),(1128,968384434159108228),(1131,120960709206164),(1135,62129319952446),(1137,1153054010523623612),(1157,35738154885152),(1158,32989040254996),(1159,35737819299878),(1166,33854018585810625662386222),(1168,3800466176181140906025),(1169,35737349390367),(1171,109960826789897),(1175,32989040255012),(1176,508962287793840164),(1180,1044961022799618212),(1182,34088551882790),(1183,463926291520200745),(1184,486444291267928132),(1188,16845094974),(1190,35738154696735),(1191,35737819324454),(1194,53332018872373),(1195,9664471073),(1196,1153027619760644129),(1199,70126147164364328548991125),(1201,454914145604223049),(1202,414377898519330836),(1212,508960089106333764),(1213,508960090381426720),(1214,53332018757652),(1219,53332622876704),(1231,1108007568553975958),(1232,9076816017641746686098),(1233,53332152950825),(1234,8302025743298779676831),(1239,35737685065760),(1243,508942495712141344),(1246,105565935476894),(1249,1040455223679312073),(1250,454893802491289620),(1251,118210789040275),(1252,454910296507842580),(1253,118209782145156),(1257,4095641104608263618604),(1262,62129655570480),(1283,609133602644441497256705409062),(1289,1153058959735431356),(1299,131951059410985),(1304,60480052568102),(1307,4169256928723025076256),(1310,1107986124787925043),(1312,56631627399206),(1315,53331481927712),(1317,14228299911),(1321,12953559214),(1327,4362510367),(1328,9445818460256972906672),(1332,508942496181780497),(1333,1071983720276877513),(1334,15101305038),(1340,35737282355232),(1345,508960089106317320),(1349,382843355748802580),(1352,91812442480676),(1354,508963389520142377),(1355,6510305342),(1359,495452590638030889),(1360,508942496047636512),(1361,126451421323334),(1364,53332421550148),(1365,6510305312),(1376,60479649538079),(1380,1004420928229703839),(1381,62129320009798),(1383,3691388975),(1391,8187682863),(1394,4132561614353581309996),(1400,1040453574143418569),(1404,463909248888660009),(1409,59380540940324),(1412,59380540940356),(1418,6308741179),(1424,990910129817288852),(1430,22542538678277),(1433,8892344075504718176401),(1440,118203875909655),(1442,8892371093253319286929),(1445,72846340826361249599316113),(1446,1819489987478298665),(1447,8892375605650314944687),(1449,968389382095954055),(1451,50583642480708),(1452,77380144655278989489987729),(1454,463926292258414633),(1458,633899657944396606092508446908),(1461,1153054011127464123),(1464,981901830849675412),(1465,222657614962764),(1467,132504104681649),(1469,981902929958609095),(1470,486444291670548557),(1486,463906499438460975),(1488,56631426162767),(1496,53332622876737),(1498,1031444175731146949),(1503,1153058959735431388),(1506,222105711386670),(1508,508960090515644448),(1509,16712122561),(1511,136904567349449),(1516,1126025815689494701),(1523,66498779337626646268231814),(1525,1108003720128938134),(1530,16711868609),(1532,120960709206212),(1534,7121298999747663880337),(1541,35737819299862),(1542,120960574963845),(1545,9445818456959444811977),(1546,53330676514871),(1547,53330676473909),(1553,46733606690866),(1559,8707908163812835532964),(1560,1108003719927685270),(1565,1108007568553951367),(1568,16712007895),(1570,609139043437913678975786860679),(1572,1085495068914892964),(1576,35737685082132),(1577,118211795853513),(1583,35737819324436),(1591,35738154885168),(1595,35737819324438),(1596,508967236401635369),(1597,6308716599),(1600,19042611007968290875162628),(1602,9150634525732254580777),(1603,53330676531260),(1604,8228180212511533465736),(1605,1031445275377049801),(1608,131407076245681),(1610,1085493419378966716),(1619,7859249834636969386117),(1620,71637415128354257066598598),(1628,3320765255824324354092),(1630,6845816885),(1633,123709689569481),(1642,53332622876703),(1646,1031442526463664276),(1655,140752253198397),(1658,222105442885678),(1663,123709488275604),(1665,9445818460806795600017),(1666,9224480048822248685746),(1677,508962288800735305),(1680,51131653275669),(1681,508963389251969086),(1686,34156213138218936416452684),(1687,84023517582450822507380754),(1696,53332622811168),(1699,1157562007659872340),(1701,53330676514847),(1707,62129320009766),(1717,9445795938410880925884),(1726,77380144817425069285744660),(1736,136905708413129),(1737,463904850171043881),(1745,67102393503549038198374535),(1751,81917643251765),(1754,4362469407),(1758,51681207705638),(1760,123709488275652),(1761,123709488275589),(1766,463922444504735806),(1769,3800484189480675614761),(1779,454896551270432809),(1781,454910297112125460),(1783,67077122302031),(1786,454917444138770437),(1788,7382507579),(1790,62128782958640),(1792,508942496182009897),(1796,62129789599789),(1800,30829748429675369062522886),(1801,222105711403052),(1805,35737819324464),(1811,67627347927078),(1816,53332622835743),(1820,463906499438485545),(1823,508960090515800137),(1825,436884902143926289),(1826,53332018733109),(1835,67077591801911),(1852,9445723813186206244884),(1859,454899300049461268),(1862,29140078370836),(1864,106115691372716),(1865,9076667379610442629270),(1867,508960090515800143),(1870,495452588557656105),(1882,1085498917339480236),(1896,1040432130780553366),(1908,328789163828887559),(1924,14832804046),(1928,74355690090205254689136660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2691909 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e1e880130ef5 0x237a017c0c11189 0x68c23884790762 0xb1a01fc44b0156) (w 0xefa026c4b908ba 0xcfc72b85690d7e 0x10c2e4405f8c6a 0x84402640438b8e)) (q (w 0x1364007404d8c6a 0x236277801a80e3 0x37f435f84790a5d 0x68c0b989b7075a) (w 0xdca050c049159e 0xc5c181890d023a 0xef424680a11c22 0xa8c487833f1816))) (q (q (w 0x43c325841c8143 0xa3c06d81511272 0x3060e986a90b3e 0x36e14f8a5f0f89) (w 0xb1c15081810181 0x2343e6831f0582 0xa6c3eb40c18fb2 0x1f3406d87d10182)) (q (w 0x36c082801b011a 0x6c2bb80a10f96 0x1f4c3ed808d0f9a 0x297c02f408d997a) (w 0x9c43aa88df0f0a 0x15dc1518b9d067e 0x6c27787cd1bf2 0x28604687db0c6a)))) (q (q (q (w 0x1ab46e189cb029d 0x1a1c0d180428183 0x13462886350d06 0x13bc3e68df90aee) (w 0x1cfc3ed80490c6a 0x2843e580c10fa2 0x2343e9801b0fae 0x2f4273803e809b)) (q (w 0x14dc2cd83c90086 0x13bc3e68df9009a 0x1f4c31a801b0aee 0x10e04687db0092) (w 0x10e021818d0091 0x13bc3e682751c35 0x1363ed80430036 0x1f6c18f8f111c01))) (q (q (w 0x41424786a90086 0x36d400d87cd01b6 0x1f3413a804d0f96 0x10c3ed801b09de) (w 0x13665e87d30fb2 0x8c43e88dd30505 0x1f1401f848f053e 0x1f2c13a89dd0aee)) (q (w 0x31e423c8df91c72 0x1f3402687d30c6a 0x124021801b09de 0x6e43ab408d8fb6) (w 0xd0c1da83bd04ee 0x37e423c808d10d2 0x10c3ed863518f2 0x6c27787cd009a))))) (q (q (q (q (w 0x340a00dc049031a 0x13cc1ab8535047a 0x10e37d817516b2 0xc32026c6fb00f9) (w 0x7d401383050d3a 0x74c14c823b03f6 0x143c20b80ec804f 0x30410185391b86)) (q (w 0x12fc00d83ed0df2 0x824142408d853e 0xa3423540a18df2 0x2ce74880b2817b) (w 0x1df206dc5390945 0x291c5558b73052a 0x58c02687c481db 0x6c3aa80ed12ae))) (q (q (w 0x8bc20e410f8f9a 0xb8429e85350366 0x44611a834d07de 0xa64088831b021d) (w 0x9c3e5890d0546 0x1f643e9801b0f9a 0x43c27787d4821f 0x1dc3ea410f8f9a)) (q (w 0x1f2c1f6810f0002 0x1f643e987cd004e 0x85445c40778036 0x604166410f921a) (w 0x1f2c0878076823f 0x1f6400d87cd004e 0x5bc07640778fa6 0x1a0c56f8754821f)))) (q (q (q (w 0x5bc62889af021e 0x2a2c67785a6824f 0x1f5c6f583930d0a 0x29b404687d10142) (w 0x8bc35483ed0df2 0x23600d829903a6 0xd9404681270fa9 0x1f6462f87cb066e)) (q (w 0x1f5a046c7d300ee 0x3a1c16380a1823e 0x1dc046831d0036 0x14d41f740778fb2) (w 0x187c220808d80a6 0x1aa414c81230b3e 0x49e4ab80ec823f 0xe4170404d809a))) (q (q (w 0x1d5402687c5069e 0x1d2201cc2a30036 0x12343e281c7009a 0xe41a3834905c2) (w 0x13bc3ea80650222 0x1f2c151829907da 0x1f3400d87d9004e 0x47c20440398fa6)) (q (w 0xc8c497404d8df6 0x1343eb818f0223 0xe400d80270f96 0x9e3e987d90f9a) (w 0xe618f810f0921 0x1f4c67f804d8faa 0x4140138077018e 0x10dc637407780ee)))))) (q (q (q (q (q (w 0x123c075411f863a 0x1f2c52f82990f8a 0x6c03b820d023e 0x32f401387d30fb2) (w 0x23c0718154804f 0x107418582e30ada 0xe1c29e8535066a 0x5744ab80af09e6)) (q (w 0x1bec67a80ed0e2a 0x1de18a82a30036 0xd243aa816301d9 0x6442b980770f8a) (w 0xc5405e87d70b36 0x8ec45c890d0302 0x1f54032801b0df6 0x13bc01386af07da))) (q (q (w 0x146a03bc2a30f9a 0x18cc1b6839b10e2 0x187c06480cf0cea 0x9c00d87d7051a) (w 0x320422940eb8546 0xb7a094c0c9019e 0x2a5c31f85c5114e 0xd3c5608551127a)) (q (w 0x166c2b981290692 0xa8c357807701d6 0x1f5400d86fb0476 0x1f4c3e684ef004e) (w 0xd2411a80dc80ef 0x25641c187c514a6 0x1dc3e580310a32 0x1f4c27786fb0faa)))) (q (q (q (w 0x1de00d87cd0476 0x8e408c40dd982e 0x12fc19f84970572 0x3ac06e87d481d7) (w 0x31dc071801b07da 0x1f4206ec0770fa6 0x1dc15180dd1846 0x14e46e180ba81bb)) (q (w 0x16fc02680bb99fe 0x252026c6ad004e 0x25600d83110456 0x1f4400087d50df2) (w 0x3743e5804d0003 0x1dc3e9801b07da 0x294c3248412809b 0x2f41c481bf0cea))) (q (q (w 0x63c3eb828d0c3e 0x6c37d823b0302 0x2f6088804c80ef 0xb140f980c717cd) (w 0x160451e806f0a3e 0x294c2a8817f0396 0x123c07d800f062a 0xd641ca89590706)) (q (w 0xc435680b30a32 0x12fc03b80bd0f96 0x13bc37d87d500ca 0x13410687d307da) (w 0x1be00d87cd0476 0x1ab407d82b71d25 0x1e041b485ca80ef 0x1a1c1ee8def0366))))) (q (q (q (q (w 0x83c15f82a10d06 0x291c55580c9019e 0xc740b78261135e 0x15bc3e2820d06be) (w 0x1ab42df80bb0faa 0x9c026811f0f96 0xfb400087d300de 0x63403787d30036)) (q (w 0x1cd405040018092 0x9e000801b125e 0x177c30f8b4f0119 0x1b22026c1230b3e) (w 0x164c20e87c507be 0x2c8428f853d0a6a 0x1e5c163838d018e 0x1f2c02687d70312))) (q (q (w 0x19425f801b004e 0x104a026c3ed0002 0x187c0a288c1075e 0x195402d406f8246) (w 0x1f12046c0010036 0x14d42c9841d0d92 0x28625f851f0a7a 0x49411a80ed19e9)) (q (w 0x2ce37d8e7907de 0x14f429a84c10141 0xc5403787d70166 0xfb40008065009a) (w 0x2343e5801b0df6 0x13418a806f0fae 0x13bc37d87d500ca 0x1be00d83ed0f9a)))) (q (q (q (w 0x8a429a86c317b1 0x167c2ef82cd00a6 0x6cc18940538c4e 0xa94153801d05e6) (w 0x379c3cb82c70542 0x3b4402987d70312 0x1edc3e58b45091e 0x1aa400d8423004e)) (q (w 0x15bc3e283ed00ca 0x48c2d8401d8002 0x7618f801c804f 0x187c0a28a6d0355) (w 0x48c2cf85df059a 0xe8467f40538df2 0x1f5c20887d10a72 0x400d86f900a6))) (q (q (w 0x23400e87d4811b 0x1d52037c7d900de 0xd1c3e2807d024e 0x46c9805d030e) (w 0x6c37d87d300de 0xd24056859280bb 0x1b241f787c5046a 0x1bec25f819b0142)) (q (w 0x2efc36182aa8143 0x31c5da8d7c8167 0x3c245df80b30d86 0x158c02e87cb0142) (w 0x19400d86fb0c3e 0x1f4c037837f07da 0xbf4153810680bb 0x2b943d086bf0e12))))))) (q (q (q (q (q (q (w 0x2c0c1c883970c36 0x62449f859b08c2 0x1f541bf805d0fae 0x400d865509de) (w 0x1f4202ec7d300de 0x1f5437c80bb012a 0x1ab42df801b0072 0x40378e390f96)) (q (w 0x6e3e9805d0f9a 0x743e683230099 0x6c3e9808d0faa 0x6cc2a08a06803b) (w 0x123c1a983e30dde 0x1f2c35687cd0f8a 0x15440b180e88073 0x1c5438787650072))) (q (q (w 0x32415086830d0e 0x3a340d08107019e 0x60c23081ff0402 0x403284bf0036) (w 0x13bc3ea87d307da 0xe600e87d90f9a 0x6cc15083dd0f89 0x7ac15f83350686)) (q (w 0x9a418e87cb06e2 0x6c0c187d31c72 0x743ec80390002 0x197a000c049031a) (w 0x9ea00dc61516fa 0x197c330875b090e 0x107200ec2830e9a 0x2bc42b6856b074a)))) (q (q (q (w 0x1364e3821c8073 0xa240d985410e81 0xf7202ec33f129e 0x127c1b1406586be) (w 0x11a42b6815a80df 0x962046ca6b040a 0x25632081b90156 0xe2050c63f0799)) (q (w 0xa5c61740ab855a 0x4600885088167 0x1f2a026c3d90099 0x128c4868a6d044a) (w 0x1f3c0428567020a 0xd0c1b840bb8002 0xc7c05d87cd0f8a 0x13bc0fe87cd04ba))) (q (q (w 0x2ee00087cf0392 0x43e782330785 0x414294812e817b 0x78405e80dd8fa2) (w 0x2ec3ea8d4b0f8a 0x5a05ec7d30fb6 0x1abc3878453031e 0x33c0648573125e)) (q (w 0xe43ec859b121a 0x1f3c0e487d301de 0x37409c82a30002 0x1f2c3ed80bb0faa) (w 0x1f4c05e87cd0056 0xf5200bc0490002 0x1f3c4508a611e12 0x179a074c4bf0002))))) (q (q (q (q (w 0x7040e1892f0692 0x24346de80cf0192 0x1f4407780e90fb2 0xd3c2a8800119aa) (w 0x1bec3e580170f8a 0x2f43e6823b0056 0x2ec3ea80010092 0x290200bc7d30fb6)) (q (w 0x7dc0d98a310142 0x1dd438780af02e2 0x41c3a687510302 0x166c2b987a90d5e) (w 0x7243e980390fb2 0x1f5c11d80010f9e 0x174c4aa40398546 0x14a42c2847508fe))) (q (q (w 0x1edc4ab80390fa2 0x1f540e481391696 0xf9c191831b0176 0x1f2c18a87cf0fb6) (w 0x5c18f87cd0056 0xe602480010fa6 0x220c3d480e50ea1 0x3a43ec8dbd0382)) (q (w 0x15441a78cd50fa2 0x1f5c15180390f8a 0xac37d83e70f96 0xc7c19187cd0476) (w 0x12400087cf0636 0x1f4c3ed80bb0faa 0x46a00bc017062a 0x126c4d2817702ba)))) (q (q (q (w 0x404356804f0a76 0x13bc3e680010f9e 0x214082890d0f96 0x3a01cc0010f9e) (w 0x2dec2b681e709fe 0x137429a8f090756 0x36bc027c4bf11ae 0x37421c82330f96)) (q (w 0x43e780390faa 0x1f3a01cc0170fa6 0x1382050c0010156 0xe7c2218def1e12) (w 0x1ea42cd801b0f26 0x10ba055c6350992 0x11f4295842b0c26 0x740ca80190166))) (q (q (w 0x1dac3ba80ab0fae 0x1abc389874d0e6e 0x60405087d90c6a 0x1f2c06382a31172) (w 0x1f3c21c8233009e 0x1f5400b87d30002 0xe0200cc7cd09de 0x1ba400d401d8062)) (q (w 0xdd41be80870ba6 0x8dc0ba801d0f96 0x1a1400f87b7007a 0x1c2c26983510d02) (w 0x1f44082852912ca 0x1f3427787d50032 0xc5418d831f0646 0x6609c80170072)))))) (q (q (q (q (q (w 0x1f142778a5f0f99 0x1bc070401b8032 0x2dec618840709f2 0x14d478480730756) (w 0xc42628b5305ca 0x1f3400b86550d5a 0x10e425f87cf0276 0x1f542a88cd50fa2)) (q (w 0x1f4c00c87c50036 0xd3c199401d8002 0x1f6200fc7c50f96 0x1f2c00f88a10716) (w 0x1f3c66a87d1003a 0x1f542a880170002 0x1f4c00c87c50036 0x270c1ec8010802f))) (q (q (w 0x2b02008c567055a 0x5a00cca6b0c66 0x2a400bc049031a 0x43e780850037) (w 0x196c1128c90803b 0x1f5c029850b0bea 0x8c25287cd003a 0x5c00087cf0fb6)) (q (w 0x13bc00d87cc803b 0x6e00087cf010a 0x10941a183bd0505 0x277463c8df9091e) (w 0x1f6431a80950242 0x9d400d87d7009a 0x7432a84ef0f9a 0x43e787d5002e)))) (q (q (q (w 0x1cfc4e2401b8092 0x2143e880170fae 0x1f1200ec0010f9e 0x364c3e6834f017e) (w 0x741d387d91c72 0x7600b80010f9e 0x33406a80970f99 0x8e00b89c509de)) (q (w 0x81410e84c70189 0x2d0474e40398d52 0x18d42a3843f009b 0x1f5c01c80538fb2) (w 0x1f2c00e87db0046 0x1f3c04287d10036 0x57c3ea80170002 0x3c43e6401b8092))) (q (q (w 0x12400d802b0466 0x16a00ec0010f9e 0x1f641ec85e900ba 0x1f3c00e87cb1146) (w 0x7600b87db0002 0x74011c1410fa1 0x1f4c00d80170fae 0xac72287cc803b)) (q (w 0x1f3c00e836b0fa2 0x12400d87db0002 0x1f3c1b580d28057 0xc5406e405b8002) (w 0x1f2c02d87cd07ce 0x1f3c00e836b0056 0x6343ed801b0002 0x924007401d8092))))) (q (q (q (q (w 0x1194085847700d6 0x814319845b03b6 0xf642f18a6b08f6 0x195400d80010f9e) (w 0x3222015c017003a 0x6bc3da85710052 0x19a45788233138e 0x1f3c01183d9097e)) (q (w 0x5c00d85770002 0x1ed403784048053 0xe341dd810b0046 0x78c49f8acb0c6a) (w 0x1ac43eb80290fb2 0x195400d80010f9e 0x8e00b8049003a 0x176c0378ca7001d))) (q (q (w 0xea43da813f16f6 0x9fa014cc5319ba 0x168c2948955027a 0x18d408580290fa2) (w 0x7432a802b0fb2 0x1f4c3568023002e 0x8e00d80010f9e 0x314c450804f003d)) (q (w 0x8c3e980010f9e 0x5c4e280c7020a 0x23200fc0230f96 0x24f40ba80ff066a) (w 0x6cc3e6810b03ba 0x1743e286330c96 0x64535847b040a 0xf6400f87d70bc6)))) (q (q (q (w 0x195400d80010f9e 0x1f2c00b801d0fa6 0x8c3e580530046 0x63400b801d0fa6) (w 0x1a040d140018092 0x84c0b680ec802f 0x661cd8e090eaa 0xfd200dcc53009d)) (q (w 0x2f1402b401d867e 0x9a400a870c803f 0x2d407a83070e52 0x243c17383c50552) (w 0x18fc0de8af90c82 0x13d200ac33f049a 0xd145da820b0002 0x167c1ff81230882))) (q (q (w 0x102a011c0010d52 0xfac14b83db00da 0xdda014c0010752 0x7840878c1504a6) (w 0x1bec022402b867e 0x1f6401587cd008b 0x45c24b80230faa 0x843e980290f9e)) (q (w 0x38c1f840238002 0xae31a833f0aea 0x2a5c0f08a470579 0xcfc3ed87d5042e) (w 0x1aa43ec40498f9a 0x1e34274802b1876 0x1f340248cff0a72 0x1f6c01087d3097e)))))))) (q (q (q (q (q (q (q (w 0x112c00c40498002 0x9e200cc4810c6a 0x1e3400c87d9051e 0x1f5416b86d90e96) (w 0x1241b284ef0cde 0x1f3c08b80230fb6 0x401087d30052 0x7443c682508047)) (q (w 0x843e980230f96 0x13543e240238002 0x3c2410e81e70fb2 0xfac3ed87d501ae) (w 0x3bc0428cdd1916 0xa600085a30f9e 0x1aa401382c90599 0x1c2013c0010c3e))) (q (q (w 0x13e25f83b30522 0x1f3c3e58b5307d5 0x3c22029c001097e 0x35c06c800f03ce) (w 0x36408a405b8002 0xa6014805280bb 0x249a00ac56f0029 0x69c0f6835716b2)) (q (w 0x164c3b487c50302 0x284c397851f0d2a 0x1f3437d866f1182 0x9c3ec81bd002a) (w 0xfb401086550c3e 0x1342a340158002 0x1f6c3ec86350f4e 0xa441fc4027802a)))) (q (q (q (w 0xeec05c87c5009e 0xe34541897900c6 0x2682026c6a9097e 0xd5c047815901f2) (w 0x15043e2815d0a06 0x38fc2c9858507be 0x12fc28f85351e12 0x38c2027c6a90902)) (q (w 0x15ac4d040538aa2 0x22407f84d902a6 0x14c3e2817506ae 0x13c59080d70f1a) (w 0x1aa42cf804d06ce 0x52c24087b7004e 0x1ac400a87db0092 0xe0a00ac001097e))) (q (q (w 0xc437d85630cde 0x2da013c0010f96 0x29e4026c10f05f2 0x1f2c01387cd0096) (w 0xbea013c001002a 0x1f6c16987cd00ba 0x1f2c01987d9004e 0x40118029002a)) (q (w 0x125c02487ca802b 0x543ea84ef0182 0x5601087d30052 0x102a010c0010089) (w 0xfac1ed85f907a6 0x8e00086a50752 0x1b72013c01508bd 0x1a4c34682d500b6))))) (q (q (q (q (w 0xb4c3ec40298002 0x1ec67f4045800a 0xaec3ed80450faa 0x1f743e680230f9e) (w 0x452011c027002a 0x9e00087170352 0x1f72022c6a90459 0x8c5fa8049802a)) (q (w 0x1be414681be8047 0x1f2a027c001022e 0x1a4275889b117e 0x14e00287d90a92) (w 0x1f3433786f70cd5 0x168c10d87db00a6 0x1adc3ea87d3002a 0x5600080230092))) (q (q (w 0x8e000832916d5 0xe34063897d0fa1 0x187c62484730dea 0x41468117002a) (w 0x2a5c0b784468093 0x1f443ed8053867e 0x12600a80490f96 0x291c5558a79003d)) (q (w 0x7e1bf816f021e 0x2dcc183842108dd 0xbe418c85850a9a 0x29e429489870676) (w 0x15bc19f816f06e6 0x5432a87cb0fa2 0xcb43ed405b8092 0x1263e5805b0092)))) (q (q (q (w 0x45c00a81350f99 0x19bc1f3405b8002 0xb8202ec0010f9a 0x1ae3418e270dca) (w 0x144c37483f30afd 0x1ca407a809f05ce 0x14fc03180b10e1a 0x183c0de846103da)) (q (w 0x23043ec851f0b26 0x4d437d843d0302 0x1f443e787cd0cde 0x1f2c02d801500ba) (w 0xaa4697405b8002 0x2cb4058800680bb 0x1e9c2338e090a7e 0x120431a84e5037a))) (q (q (w 0x32c00940078c1e 0x7340bc401389a6 0x1d8c0b8800f0416 0x1b6415982b1033a) (w 0x45c14b866f059e 0x643ec40638002 0x1f2c03187cf0996 0x1f343e9805b0fb6)) (q (w 0x18e00080150092 0x1c32037c0150a39 0x133c3ba8b2d0162 0x15340208685079a) (w 0x151c3d38e9d0b92 0x368a020c635037a 0xd5c08581dd02ea 0x119432584690f8a)))))) (q (q (q (q (q (w 0x29ac040875f0c66 0x1aa42f1847b040a 0x1bc02087d90b3e 0x16c3ed87cd07da) (w 0x543e887cb0fa6 0x17401740418002 0x1674395855b0a0a 0x1e0430986e30dd2)) (q (w 0xe3c2dd8d2d0efa 0x14240d48013071a 0x15442a2859f0f8a 0x183c71f87d90a82) (w 0x1f3c240806f000e 0x1f443ed80630082 0x1f2c00a85a300b6 0x1e00080490fa6))) (q (q (w 0x1c00a80f3031a 0x4e6a386ba800f 0x4c0018c410fa5 0x1152009c0150bf2) (w 0x1c00987db002a 0xbe00a87d08027 0xc9400183010fa5 0x1c0178013067e)) (q (w 0x2f3c089404182de 0x1f451386628093 0x18d426a82430f8a 0x1f3c24086550dee) (w 0x1a941c287cd0092 0x1c01780410226 0x81a003c7cb0026 0x1be40278a6d092a)))) (q (q (q (w 0x4e00080070faa 0xb42020c0010349 0x416a40498002 0x16e00082d6809f) (w 0x36202ec00101ad 0x415740638002 0x1c600082b080df 0x18ba039c0010cdd)) (q (w 0x4329407b8002 0x20600085e080fb 0x1aaa042c0010d45 0x436940878002) (w 0x23600086d88113 0xa72047c0010e0d 0x438b40958002 0x27e0008628812f))) (q (q (w 0x1c8a050c00103ad 0x439940a98002 0x2be00087428157 0x1d2a058c0010e89) (w 0x43a740b38002 0x2de00082fe816b 0x1d6205cc00105f5 0x43c140bb8002)) (q (w 0x2fe000878a817b 0x1e32060c0010d95 0x401940c58002 0x15600080548067) (w 0x4ca064c0010a19 0x422440cd8002 0x34e00083fe819f 0xea06ac0010e35))))) (q (q (q (q (w 0x41eb403b8002 0x366000828081af 0x3da06ec001022d 0x40a140e18002) (w 0x3ae000819e81d3 0x662025c0010095 0x407340ed8002 0x3be000825081cf)) (q (w 0x37a078c0010661 0x40c940df8002 0x3d6000845681e7 0x100a07bc00103a1) (w 0x424e40f98002 0x6000848a820b 0x1f32009c0130fb5 0x1f5420784ef003a))) (q (q (w 0x4e0098007002a 0x152083c0070fa9 0x1f6400a80d31d6a 0x187c37c87d30046) (w 0x41c009802f0006 0x15607282928027 0x1bba009c0130fb5 0x1f2a069c6bf0a0e)) (q (w 0xac3ec40138026 0x41c00580130f9a 0x21c150804e81cb 0x17540d981cf121e) (w 0xe343e680d10c66 0xe414780d912be 0x54072859f0d52 0x2c06e80130caa)))) (q (q (q (w 0xb2068c02f020e 0x13dc1b784cf002e 0xc6419081250256 0x1f3a00bce0106ee) (w 0x4c32a81070072 0xb400b87d0805b 0xcfc0728007002a 0x1e068801304ea)) (q (w 0x4e238863b18f1 0x39400280070fb9 0x12d40868510800f 0x5e35f85550a4a) (w 0x1c083800b0f99 0x9b41318754800f 0x1c00a840e8017 0x22404340078f96))) (q (q (w 0x5618a894d091e 0xbbc4e580250445 0x1bc04381cb0112 0x1ab407780e701ba) (w 0x960178113000e 0x198c4ee82110389 0x168c5508a791bf2 0x9400382750096)) (q (w 0x15bc3ea402d8c6a 0x18cc2a683b88073 0x1edc2548677130e 0xddc2318e4304ba) (w 0x12c0178a7909c6 0x187c1f68025000e 0xdc1e640878bea 0x9542a685cd03be))))))) (q (q (q (q (q (q (w 0x12a433b89870c66 0x9cc5a687b70ef2 0xbc271804b04ba 0xfb401280070066) (w 0xde0d985f50c3e 0xc540c085290209 0x6cc01b837903d6 0x21c19a833907ba)) (q (w 0x187c2fa87d50f8a 0x94025802f00de 0xde01c87db000e 0xdc3ea801f0f9d) (w 0x1c01987d9004a 0xde35e8082803f 0xc543db8a130956 0x248c4a6816504ba))) (q (q (w 0x187c37c804b0686 0x27a01cc025000e 0x29b4324814d0d2e 0x1edc2558b330cf2) (w 0x159c37c825d04e6 0x29b434b8c308107 0xde418a8c951426 0xe424787c50106)) (q (w 0x1c01286ad0096 0x1f6c37c80230c3e 0xb43ec401f803e 0x7e00f80070066) (w 0x8e0448a4b03bd 0xba00fc01f0fa5 0x7e00f80258006 0x1f32016c4ef0f99)))) (q (q (q (w 0x1f4c003801f004e 0x15bc3e24007804a 0x963ea87cd003f 0x9e05788ad001d) (w 0x31401381e71591 0x6e00d8c5300ba 0x43c643849306ed 0x1f3c013c33f02de)) (q (w 0x1f4c3e887cb0036 0x963ea80250f9a 0xbe05f80a1001d 0x1ab407b80c50181) (w 0x8cc02687ce8067 0x404019804b14f2 0x1f4c012801f0fa2 0x99200fc7cd0faa))) (q (q (w 0x16141bb854d0bae 0x305401383191762 0xcfc54b852902de 0x1f2c003801f0fae) (w 0x175c1aa8056804b 0x21b42288e56804f 0x34c6908deb0d02 0x1cda019c33f0a5a)) (q (w 0x8640798d2f0e4e 0x25042188689096e 0xe61c984cd09a6 0x943ea404d8066) (w 0x963e5801f00a6 0x1f52029c3b5115d 0xd7a012c7cd004a 0x123c3e282f101e2))))) (q (q (q (q (w 0x15e356806f0ade 0x14a417c80270b09 0x29e45d8854d0fae 0x15c003804b0a42) (w 0x19200fc025003e 0x83413481851522 0x7c3ea402580de 0x18c200fc7d30f9a)) (q (w 0x1cc05586df0df6 0x32247844027800e 0x2cc076802709ae 0x2fac27d81b10176) (w 0x1cc05f88d102e2 0x3b40f94057815e 0x2524013405d844e 0x1743e285510a3e))) (q (q (w 0x3c02b80510b02 0x2fc0578c5302e2 0x1f2c1a7855100e6 0x2aa013c7c502c6) (w 0x1bbc2c986bd0a3e 0x1f3c5e487db0df6 0x15441a78163004e 0x2312013c7cb0f8a)) (q (w 0x85c54b820d0ab2 0xcd41ab84810f7a 0x8dc06683810fb6 0x31ec1bd87b702ea) (w 0x1bec1c1405180e6 0xd5a02bc0730476 0x8402b805d81da 0x3c075805a8043)))) (q (q (q (w 0x1f62032c0bf018a 0x14400c854109b2 0x6c01087cf0fb6 0x19407b87cb004e) (w 0x1f441b284bf00e6 0xd5c07680468033 0x1dc007402186ba 0x9e07b80ed01d6)) (q (w 0x663ea8019003d 0x350430e854f1239 0x6d43ec88a10f9e 0x2a5c6de80e3037a) (w 0x58c1a78ac10ba2 0xa40f740478aa2 0x189c78481ad0ada 0x1cc25f80f50156))) (q (q (w 0x2600386fb0012 0x24478488e30839 0x1bec004868d0d86 0x1eda004c073097e) (w 0xd5c2c28b590906 0x3d405586270a3e 0x6b2014c6fb00e6 0x1c0a484df006a)) (q (w 0x19e43228c84806b 0x1b342c2846d0cfa 0x2ddc01a851f1e12 0xa434c86c5009e) (w 0x1c37d87cf00e6 0x2d1464280428053 0x255c2798f090a7a 0x12fc37d802902ba)))))) (q (q (q (q (q (w 0xa6003801b00e6 0x23431d852304b5 0x31ec098857f0b32 0x1142a08c451e12) (w 0x1f6435484d907ca 0xba454a809b0902 0x12fc07f80090fb6 0x1f1400d87cf00e6)) (q (w 0x2600387d7008e 0x104253835717f9 0x16c28f80710fb6 0x2a4017800f0052) (w 0x1cc05f8009018a 0x7c02387c5097e 0x40c06280b88013 0x1bc356803105e2))) (q (q (w 0xd943e880090f96 0x263ea8019003e 0x6603681d502f5 0x8ec02b81c90041) (w 0x91c5d082128037 0x18e429b83510736 0x14a400d87db0c6a 0x1f5c16c87d90b36)) (q (w 0xfb42c587c506ca 0x2c406f401b800e 0x15c00c835701da 0xe0200cc2ad00e6) (w 0x5d411b82eb00ba 0x643ed8529094e 0x162c3e2801b055a 0x6600f800900e6)))) (q (q (q (w 0xe4c03985290129 0x243eb80190f9e 0x25a00cc007003e 0x7c00c87cb004e) (w 0x13b46b540198faa 0x6e264841f0732 0x166c127807f13a5 0x860de8a9f0596)) (q (w 0xd5c105851501d1 0x189431386cd083a 0x11b433d867d0c8e 0x2d945a589570b0a) (w 0x1aa42f483d914c2 0x1442013c6fb00e6 0x842908545023a 0x1ac2e98df5099e))) (q (q (w 0x6f45ae82cb0b36 0x9a010c5290b26 0x6145724027819e 0x30c218860f1552) (w 0x1f6401387cf0726 0x1f6c37d801b0042 0x14a42c987c500e6 0x250200dc0070fae)) (q (w 0x174a010c3990c2a 0x25043408617007a 0x9e2948021099a 0xaa4027874704b5) (w 0x34bc15086830d0e 0x34ba014c0c70196 0xa4385836f0d12 0x6ec03340298a52))))) (q (q (q (q (w 0x2c0c281eb03e2 0x1cc401483471972 0xd4420a877d0e42 0x164c013839d0042) (w 0x153474b400b8a52 0x144408e84ce8053 0x1afc29084b50a8a 0xe4c005402f8a52)) (q (w 0x6c0138029005e 0x1f5c03985290b26 0x162c3e2400b800e 0x1f5400587cb01aa) (w 0x1f4c00f80090032 0x2e00387d68013 0x1f4c35283e10f9d 0xedc07f85b28033))) (q (q (w 0x30345fc865d018a 0x6e00384bf11ae 0x5a403281e70f89 0x6c28f86d51e12) (w 0x1f643ed841b0902 0xf84463842d000a 0x243e980190d4a 0x2200dc00b0f9a)) (q (w 0x14a44bd40198032 0x1f6c00c816f0fa2 0x1f4c00d86a5085a 0x663ea87cd0012) (w 0x1f4c00c8bf50011 0x1a946c887da8033 0xff200dc7cf0012 0x7e352806f01f2)))) (q (q (q (w 0xbd2013c9bd0359 0x1462088c70de6 0x2da014c00707da 0x8e24780c90046) (w 0x2400c80290035 0x1f5c54a87d88037 0x8a014c005000e 0x1f2c006801f0746)) (q (w 0xa435280050f9a 0x1f6400480190036 0x202006c009000a 0x1f2c01880d700e6) (w 0x64004800d0052 0x263e987d50036 0x24006c18d0fb9 0x641fb87da8033))) (q (q (w 0xc8405685808037 0x2c5448586410c7e 0x7e0b7833f049a 0x2092011c0610011) (w 0x6c00180231346 0x7c05240038012 0xfb43ed87d90de6 0x373200fc0050a92)) (q (w 0x1bc0514023866a 0x1f5c3ec89210f96 0x242a4801f0f9e 0x1c00180050036) (w 0x6b436a803a8007 0x1bc03e80850092 0x1f3200dc0071196 0x8c1c140038006))))))))) (q (q (q (q (q (q (w 0xe142a48073019e 0x242ab87db0e02 0x22001c0030032 0x1f6419f80031a46) (w 0x7e00c87cd000a 0x1410f80690fb1 0x1ec07e80268047 0x28dc0d9831505e6)) (q (w 0x31407083351aae 0x1bc353801b00c6 0x1f343e587d90002 0x8c005800509c6) (w 0xc004801f000e 0x17bc00440018032 0x23c5e540018002 0x1c32a80730dee))) (q (q (w 0x1f5400180010032 0x7242808c128003 0x1c06d86f9094a 0xfa44e581b68007) (w 0xf642f485271952 0x1600386f9094a 0x1e410181370795 0x419f87db0df2)) (q (w 0x1ab44e580888013 0x2f43e98dc30f96 0x2429c87db0df2 0x42404540098002) (w 0x9f404c817d0df2 0xc6402c874d0eb6 0x218c56783150642 0x1f6c1b28139067a)))) (q (q (q (w 0x1343e740198002 0x643e285670006 0x42bb87db0fa2 0xe19f80090016) (w 0xc6412f80550ea1 0xcfc4318db50642 0x16b433f809c8033 0x9741ce8df50316)) (q (w 0x1edc2558db50032 0x437c833f02ca 0x2d140b587b68033 0x4242c887d9083a) (w 0x159c37c833f003a 0x1f4400c87c50002 0x2400580030fb6 0x27243e740038fa6))) (q (q (w 0x60400780c70d9e 0x16403d80a10092 0x400a806f0fa2 0x1f2c07b86ad0096) (w 0x1b6a00cc00b0fb6 0x6e00086f9006e 0x2c243e780050fb1 0x231428f83990186)) (q (w 0x42420e84430612 0x6c30986f90fa2 0x12ac02c80170632 0x1edc12e8269062a) (w 0xd0c0b28923129a 0x12c53c87d10002 0x147c4b187ce800b 0x13f425180a70962))))) (q (q (q (q (w 0x123c2b387d109f6 0x1f2c35680050f8a 0x1f4c00180190fb6 0xe004800b0002) (w 0xc002c02d0001 0x2d40e98d048007 0x3c26380fb0c32 0x1ab407b80f10142)) (q (w 0x2dc2004c00700de 0x12240628c0d0a62 0x12fc2b384d90a12 0xc27180788017) (w 0x61449840038002 0xc01587d2801f 0x330c03a840c802f 0xf644e182ad0f6e))) (q (q (w 0xc3e987d914d2 0x1f2a00cc0010686 0x5e0b08019002e 0x5c13a833d0f95) (w 0x107c02940178006 0x37041c683b709c2 0x1c00085391b86 0x133409684d08033)) (q (w 0x346c1da886c8037 0x643e883930036 0xc8418c82670eae 0x1f3c4a68db5062a) (w 0xc00080790fae 0x1f2c00381610686 0x663e28017802e 0x380413583150141)))) (q (q (q (w 0x1f6400883d90a12 0x43e985670056 0x4619f80190006 0xfc6fc819700bd) (w 0x15dc31a88df0a6e 0x6e001833f0002 0x3c350801305b9 0x84266803916ae)) (q (w 0x2c3e883930066 0x1f743e7801b0fb2 0xcfc00880790fae 0x5c00180010aee) (w 0x2e3e580070032 0x1ab402580150011 0xeec1ec8aa28013 0x1f5c3e9800309f6))) (q (q (w 0x3ba40a3400f800e 0x13c3e787d1018e 0x6040c5800f133e 0x940d98e1303d6) (w 0x123c3e283dd0ace 0xddc4918315066a 0x1ab400482751542 0xc00087d30fae)) (q (w 0x1c005804b00de 0xc21d87d28007 0x34001c0050002 0x600080930d62) (w 0x85ef0005 0x0 0x0 0x0)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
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
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u126 := (R (R (R Z3938 u12 12) u62 62) u76 76)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2691909 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4030,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1046 21),Z1850,Z2691⟩,⟨(R (R Z294 u69 69) u78 78),Z1213,Z2028,(R u57 Z2924 57)⟩,⟨Z557,(R u21 Z1467 21),(R Z2221 u108 108),Z3308⟩,⟨Z883,(R Z1653 u92 92),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3665⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4062,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1103 85),(R u37 Z1906 37),Z2791⟩,⟨(R Z377 u136 136),Z1235,Z2051,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u14 Z678 14),(R u14 Z1514 14),Z2330,Z3359⟩,⟨Z924,(R Z1735 u33 33),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3810⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4114,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1142 21),Z1957,(R u63 Z2824 63)⟩,⟨(R u65 Z447 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2096 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z736,(R u63 Z1562 63),Z2382,Z3498⟩,⟨Z954,Z1773,Z2606,Z3908⟩⟩,⟨⟨⟨Z153,Z4162,Z153,Z153⟩,Z1188,(R u101 Z1996 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R (R Z511 u76 76) u78 78),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2169 u108 108) u122 122),(R u126 (R Z3210 u122 122) 126)⟩,⟨(R u14 Z780 14),Z1596,Z2409,Z3608⟩,⟨(R Z988 u81 81),Z1809,Z2675,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4041,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1066 85),Z1867,Z2695⟩,⟨Z331,Z1217,Z2033,(R u57 Z2928 57)⟩,⟨Z618,(R u85 Z1482 85),(R u37 Z2281 37),Z3317⟩,⟨Z898,(R Z1657 u92 92),Z2471,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4070,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1107 85),(R u37 Z1911 37),Z2795⟩,⟨Z403,(R u57 Z1248 57),Z2056,(R u121 Z3039 121)⟩,⟨(R u14 Z685 14),(R u126 Z1533 126),(R u14 Z2342 14),Z3424⟩,⟨Z929,Z1752,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3821⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4124,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1156 85),(R u37 Z1961 37),Z2842⟩,⟨(R u14 Z465 14),Z1319,Z2117,(R u126 Z3186 126)⟩,⟨Z752,(R u63 Z1569 63),(R u63 Z2388 63),Z3505⟩,⟨(R Z962 u17 17),Z1783,(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨Z173,Z1193,(R u101 Z2000 101),Z2888⟩,⟨Z528,Z1381,Z2188,(R u63 Z3231 63)⟩,⟨Z787,Z1609,Z2417,Z3613⟩,⟨Z995,(R Z1814 u97 97),Z2679,Z3971⟩⟩⟩,⟨⟨⟨⟨Z35,Z4050,Z35,Z35⟩,(R u21 Z1078 21),(R u37 Z1873 37),Z2699⟩,⟨Z336,Z1222,Z2043,(R u121 Z2937 121)⟩,⟨Z657,(R u85 Z1493 85),(R Z2299 u173 173),Z3322⟩,⟨Z903,Z1724,(R Z2484 u108 108),Z3746⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4076,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1111 85),(R u101 Z1932 101),(R Z2802 u117 117)⟩,⟨(R u1 Z408 1),(R u121 Z1268 121),Z2064,Z3052⟩,⟨(R (R u14 Z694 14) u142 142),(R u126 Z1544 126),Z2356,Z3430⟩,⟨(R Z934 u81 81),Z1757,Z2580,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4134,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1166 85),(R u37 Z1972 37),(R (R Z2856 u117 117) u127 127)⟩,⟨(R u14 Z477 14),(R (R Z1337 u92 92) u122 122),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u126 Z3198 126)⟩,⟨Z768,(R u63 Z1573 63),(R u63 Z2392 63),Z3521⟩,⟨Z970,(R Z1791 u33 33),Z2639,(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨Z180,Z1197,Z2017,Z2903⟩,⟨Z532,(R Z1390 u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z797,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2432 u127 127),Z3641⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1822,Z2683,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4056,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1083 21),(R u101 Z1891 101),Z2769⟩,⟨Z353,Z1226,Z2047,(R u121 Z2941 121)⟩,⟨(R (R Z668 u69 69) u78 78),(R u14 Z1503 14),(R u101 Z2320 101),Z3327⟩,⟨Z920,Z1729,Z2488,Z3756⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4106,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1131 21),(R u101 Z1937 101),Z2813⟩,⟨(R u65 Z437 65),(R Z1282 u81 81),(R u57 Z2076 57),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨Z724,(R u63 Z1557 63),(R u126 Z2367 126),Z3489⟩,⟨Z943,(R Z1763 u97 97),(R Z2591 u122 122),Z3897⟩⟩,⟨⟨⟨Z141,Z4144,Z141,Z141⟩,(R u85 Z1171 85),(R u101 Z1986 101),Z2863⟩,⟨Z505,Z1341,(R (R Z2164 u108 108) u122 122),(R u126 (R Z3205 u122 122) 126)⟩,⟨Z774,Z1584,Z2400,Z3545⟩,⟨Z981,Z1799,Z2644,(R (R Z3933 u12 12) u76 76)⟩⟩,⟨⟨(R u14 Z261 14),Z1202,Z2023,Z2909⟩,⟨Z551,(R u21 Z1449 21),(R Z2217 u108 108),(R u126 Z3304 126)⟩,⟨Z813,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2437,Z3649⟩,⟨(R Z1039 u92 92),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2687,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4035,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1851,Z2692⟩,⟨(R (R Z295 u69 69) u78 78),Z1214,Z2029,(R u57 Z2925 57)⟩,⟨Z558,(R Z1470 u157 157),Z2222,Z3309⟩,⟨Z894,(R Z1654 u92 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3666⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4067,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1104 85),(R u37 Z1907 37),Z2792⟩,⟨Z400,(R u57 Z1239 57),Z2052,(R u121 Z3027 121)⟩,⟨(R u14 Z682 14),(R u14 Z1517 14),(R u14 Z2333 14),Z3372⟩,⟨Z925,(R Z1737 u33 33),Z2541,Z3816⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4115,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1143 21),Z1958,(R Z2829 u53 53)⟩,⟨(R u65 Z450 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2100 121),(R u126 (R u121 Z3137 121) 126)⟩,⟨(R Z747 u143 143),(R u63 Z1563 63),Z2383,Z3500⟩,⟨Z956,Z1774,Z2610,Z3910⟩⟩,⟨⟨Z157,Z1189,(R u101 Z1997 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z512,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2170,(R u63 Z3225 63)⟩,⟨(R u14 Z781 14),(R Z1603 u127 127),Z2412,Z3610⟩,⟨Z989,Z1810,Z2676,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z1868 u108 108),Z2696⟩,⟨Z333,Z1218,Z2034,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u14 Z621 14),(R u85 Z1487 85),(R u37 Z2284 37),Z3318⟩,⟨Z899,(R Z1658 u92 92),Z2476,Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4071,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1108 85),(R u37 Z1912 37),(R u126 Z2796 126)⟩,⟨Z404,(R u57 Z1251 57),Z2057,(R u121 Z3040 121)⟩,⟨(R u14 Z687 14),Z1537,(R u14 Z2344 14),Z3425⟩,⟨(R Z930 u81 81),Z1753,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4129,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1157 85),(R u37 Z1969 37),Z2851⟩,⟨(R u14 Z466 14),Z1320,Z2135,(R u126 Z3188 126)⟩,⟨Z753,Z1570,Z2389,Z3506⟩,⟨Z967,Z1785,(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨Z174,Z1194,Z2009,Z2897⟩,⟨Z529,Z1384,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u14 Z791 14),Z1614,Z2421,Z3632⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z1817 u97 97),Z2680,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4053,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1080 21),(R u37 Z1879 37),Z2753⟩,⟨Z343,Z1223,Z2044,(R u121 Z2938 121)⟩,⟨Z660,Z1496,(R u101 Z2310 101),Z3323⟩,⟨(R Z904 u17 17),Z1726,Z2485,Z3752⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4103,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1128,(R u101 Z1933 101),Z2806⟩,⟨(R u1 Z417 1),(R u121 Z1271 121),(R u57 Z2067 57),(R (R Z3099 u108 108) u122 122)⟩,⟨(R (R u14 Z695 14) u142 142),(R Z1547 u78 78),(R u126 Z2358 126),Z3446⟩,⟨Z936,Z1758,Z2586,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4137,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1167 85),(R u37 Z1974 37),(R (R Z2858 u117 117) u127 127)⟩,⟨(R u14 Z478 14),(R (R Z1338 u92 92) u122 122),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u126 Z3199 126)⟩,⟨Z771,Z1574,(R u63 Z2394 63),Z3522⟩,⟨Z971,Z1796,Z2641,(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨Z183,Z1199,Z2019,Z2906⟩,⟨(R Z533 u12 12),(R Z1391 u92 92),(R (R Z2196 u59 59) u171 171),(R u126 Z3301 126)⟩,⟨(R Z802 u12 12),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2433 u127 127),Z3642⟩,⟨(R Z1036 u92 92),Z1825,Z2684,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4057,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1085 21),(R u101 Z1895 101),(R (R Z2777 u53 53) u62 62)⟩,⟨Z370,Z1227,Z2048,(R u121 Z2942 121)⟩,⟨(R (R Z669 u69 69) u78 78),(R u14 Z1506 14),(R u101 Z2322 101),Z3328⟩,⟨Z921,Z1730,(R u57 Z2490 57),Z3767⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4107,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1133 21),(R u101 Z1938 101),(R u63 Z2814 63)⟩,⟨(R u65 Z440 65),Z1288,(R u57 Z2080 57),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨Z730,Z1558,(R u126 Z2369 126),Z3491⟩,⟨Z944,Z1765,(R Z2592 u122 122),Z3900⟩⟩,⟨⟨⟨Z147,Z4145,Z147,Z147⟩,Z1180,(R u101 Z1987 101),Z2869⟩,⟨(R (R Z506 u76 76) u78 78),Z1352,(R (R Z2166 u108 108) u122 122),(R u126 (R Z3206 u122 122) 126)⟩,⟨Z775,Z1585,(R u63 Z2401 63),Z3546⟩,⟨Z982,Z1800,Z2645,(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨(R u14 Z262 14),Z1203,Z2024,Z2910⟩,⟨Z554,(R u21 Z1452 21),(R Z2218 u108 108),(R u126 Z3305 126)⟩,⟨Z823,Z1635,Z2439,Z3651⟩,⟨(R Z1040 u92 92),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2688,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4038,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1060 85),(R Z1865 u108 108),Z2693⟩,⟨(R (R Z298 u69 69) u78 78),Z1215,Z2030,(R u57 Z2926 57)⟩,⟨(R Z559 u76 76),(R u85 Z1475 85),Z2276,Z3310⟩,⟨Z896,(R Z1655 u92 92),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4068,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1105 85),(R u37 Z1908 37),(R u126 Z2793 126)⟩,⟨Z401,(R u57 Z1242 57),Z2054,(R u121 Z3028 121)⟩,⟨(R u14 Z683 14),Z1527,(R u14 Z2336 14),Z3384⟩,⟨Z926,Z1749,Z2560,Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4120,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1144 21),(R u37 Z1959 37),Z2838⟩,⟨Z455,(R (R Z1313 u58 58) u154 154),(R u121 Z2102 121),(R u126 (R u121 Z3138 121) 126)⟩,⟨(R Z748 u143 143),Z1565,(R u63 Z2385 63),Z3501⟩,⟨(R Z957 u17 17),Z1775,Z2613,(R (R Z3919 u12 12) u76 76)⟩⟩,⟨⟨Z160,Z1190,(R u101 Z1998 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z524,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2183,(R u63 Z3226 63)⟩,⟨Z785,Z1606,Z2413,Z3611⟩,⟨Z990,Z1811,Z2677,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R Z1869 u108 108),Z2697⟩,⟨Z334,Z1219,Z2035,(R u121 Z2935 121)⟩,⟨(R u14 Z622 14),(R u85 Z1488 85),(R u37 Z2287 37),Z3319⟩,⟨Z900,Z1712,(R Z2482 u108 108),Z3696⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4072,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),(R u37 Z1913 37),(R u126 Z2797 126)⟩,⟨Z405,(R Z1256 u17 17),Z2060,(R u121 Z3041 121)⟩,⟨(R u14 Z690 14),(R u126 Z1539 126),(R u14 Z2347 14),Z3427⟩,⟨(R Z932 u81 81),Z1754,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3824⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1158 85),(R u37 Z1970 37),(R (R Z2853 u117 117) u127 127)⟩,⟨Z469,Z1331,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u126 Z3192 126)⟩,⟨Z755,(R u63 Z1571 63),(R u63 Z2390 63),Z3517⟩,⟨Z968,(R Z1787 u33 33),(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨Z177,Z1195,Z2011,Z2898⟩,⟨Z530,(R Z1388 u92 92),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u14 Z792 14),Z1620,Z2426,Z3635⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1818,Z2681,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4054,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1081 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2765⟩,⟨Z346,Z1224,Z2045,(R u121 Z2939 121)⟩,⟨(R (R Z665 u69 69) u78 78),Z1500,(R u101 Z2311 101),Z3325⟩,⟨(R Z906 u17 17),Z1727,(R Z2486 u108 108),Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4104,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1129,(R u101 Z1934 101),(R u63 Z2811 63)⟩,⟨(R u1 Z420 1),(R u121 Z1274 121),(R u57 Z2070 57),(R (R Z3100 u92 92) u122 122)⟩,⟨(R (R u14 Z696 14) u142 142),Z1553,(R u126 Z2361 126),Z3470⟩,⟨Z941,(R Z1760 u97 97),(R Z2588 u122 122),Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4138,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1168 85),(R Z1983 u167 167),Z2859⟩,⟨Z479,(R Z1339 u122 122),Z2152,(R u126 Z3200 126)⟩,⟨Z772,Z1580,(R u63 Z2398 63),Z3524⟩,⟨Z972,Z1797,Z2642,(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨Z186,Z1200,Z2020,Z2907⟩,⟨(R Z534 u12 12),(R Z1392 u92 92),Z2214,(R u126 Z3302 126)⟩,⟨Z811,(R (R Z1630 u64 64) u160 160),(R Z2434 u127 127),Z3644⟩,⟨(R Z1037 u92 92),Z1831,Z2685,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4058,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1086 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2778 u53 53) u62 62)⟩,⟨Z371,Z1228,Z2049,(R u121 Z2943 121)⟩,⟨(R u14 Z672 14),Z1511,Z2325,Z3351⟩,⟨Z922,Z1732,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3773⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4110,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1140 21),(R u101 Z1939 101),(R u63 Z2815 63)⟩,⟨(R u65 Z441 65),Z1305,(R Z2086 u33 33),Z3105⟩,⟨Z731,Z1559,(R u126 Z2372 126),Z3495⟩,⟨Z945,Z1770,(R Z2593 u122 122),Z3901⟩⟩,⟨⟨⟨Z148,Z4150,Z148,Z148⟩,Z1182,(R u101 Z1988 101),Z2875⟩,⟨(R (R Z507 u76 76) u78 78),Z1355,(R (R Z2167 u108 108) u122 122),(R u126 (R Z3207 u122 122) 126)⟩,⟨Z777,Z1587,(R u63 Z2402 63),Z3550⟩,⟨(R Z983 u81 81),Z1801,Z2646,(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨(R u14 Z264 14),Z1205,Z2025,Z2911⟩,⟨Z555,(R u21 Z1458 21),(R Z2219 u108 108),(R u126 Z3306 126)⟩,⟨(R (R Z824 u76 76) u78 78),Z1640,Z2450,Z3661⟩,⟨(R Z1041 u92 92),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2689,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4040,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1062 85),(R Z1866 u108 108),Z2694⟩,⟨(R Z326 u5 5),Z1216,Z2031,(R u57 Z2927 57)⟩,⟨(R Z560 u76 76),(R u85 Z1481 85),(R u37 Z2278 37),(R Z3315 u127 127)⟩,⟨Z897,Z1656,Z2465,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4069,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1106 85),(R u37 Z1910 37),(R u126 Z2794 126)⟩,⟨Z402,(R u57 Z1245 57),Z2055,(R u121 Z3029 121)⟩,⟨(R u14 Z684 14),(R u126 Z1530 126),Z2340,Z3422⟩,⟨Z927,Z1750,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4121,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1154 u151 151),(R u37 Z1960 37),Z2839⟩,⟨Z459,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨Z751,(R u63 Z1566 63),Z2387,Z3503⟩,⟨(R Z959 u17 17),Z1782,(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨(R Z163 u12 12),Z1191,(R u101 Z1999 101),Z2886⟩,⟨Z525,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2185,(R u63 Z3227 63)⟩,⟨Z786,Z1608,Z2415,Z3612⟩,⟨Z992,(R Z1813 u97 97),Z2678,Z3970⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4046,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1077 21),(R Z1870 u108 108),Z2698⟩,⟨Z335,Z1221,Z2042,(R u121 Z2936 121)⟩,⟨(R Z644 u5 5),(R u85 Z1490 85),(R u37 Z2296 37),Z3321⟩,⟨Z901,Z1723,(R Z2483 u108 108),Z3704⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4075,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1110 85),(R Z1931 u166 166),(R u126 Z2799 126)⟩,⟨Z406,(R u121 Z1265 121),Z2061,(R Z3050 u127 127)⟩,⟨(R (R u14 Z692 14) u142 142),(R u126 Z1541 126),(R Z2350 u62 62),Z3428⟩,⟨(R Z933 u81 81),Z1755,Z2579,Z3825⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4133,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1159 85),(R u37 Z1971 37),(R (R Z2854 u117 117) u127 127)⟩,⟨(R u14 Z476 14),(R (R Z1336 u92 92) u122 122),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u126 Z3193 126)⟩,⟨Z757,(R u63 Z1572 63),Z2391,Z3519⟩,⟨Z969,(R Z1788 u33 33),Z2630,(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨Z179,Z1196,Z2016,Z2901⟩,⟨Z531,(R Z1389 u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R u14 Z793 14),(R (R Z1627 u28 28) u160 160),(R Z2431 u127 127),Z3639⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1819,Z2682,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4055,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1082 21),(R u101 Z1889 101),Z2766⟩,⟨(R Z348 u69 69),Z1225,Z2046,(R u121 Z2940 121)⟩,⟨(R (R Z666 u69 69) u78 78),Z1501,(R u101 Z2316 101),Z3326⟩,⟨(R Z908 u17 17),Z1728,(R Z2487 u108 108),Z3755⟩⟩,⟨⟨⟨Z88,Z4105,Z88,Z88⟩,(R u21 Z1130 21),(R u101 Z1936 101),Z2812⟩,⟨(R u65 Z434 65),(R u121 Z1277 121),(R u57 Z2074 57),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨(R (R u14 Z697 14) u142 142),Z1554,Z2366,Z3488⟩,⟨Z942,(R Z1761 u97 97),(R Z2589 u122 122),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨Z139,Z4141,Z139,Z139⟩,(R u85 Z1170 85),(R u101 Z1985 101),Z2862⟩,⟨Z495,(R (R Z1340 u92 92) u122 122),Z2161,(R u126 Z3204 126)⟩,⟨Z773,Z1582,(R u63 Z2399 63),Z3525⟩,⟨Z980,Z1798,Z2643,(R (R Z3932 u12 12) u76 76)⟩⟩,⟨⟨(R Z189 u76 76),Z1201,Z2022,Z2908⟩,⟨Z550,Z1393,Z2215,(R u126 Z3303 126)⟩,⟨Z812,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2435,Z3645⟩,⟨Z1038,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2686,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4061,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1102 u150 150),Z1905,(R u126 Z2790 126)⟩,⟨(R Z376 u136 136),Z1231,Z2050,(R u121 Z2944 121)⟩,⟨(R u14 Z674 14),(R u14 Z1512 14),Z2329,Z3352⟩,⟨Z923,(R Z1734 u33 33),(R u121 Z2516 121),Z3774⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4111,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1141 21),(R u101 Z1941 101),(R u63 Z2823 63)⟩,⟨(R u65 Z443 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2093 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z734,(R u63 Z1560 63),(R Z2377 u78 78),Z3496⟩,⟨Z946,Z1771,Z2594,Z3907⟩⟩,⟨⟨⟨Z151,Z4151,Z151,Z151⟩,Z1187,(R u101 Z1995 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R (R Z508 u76 76) u78 78),Z1358,(R Z2168 u122 122),(R u126 (R Z3209 u122 122) 126)⟩,⟨(R u14 Z779 14),Z1591,Z2404,Z3560⟩,⟨(R Z985 u81 81),Z1808,Z2674,Z3963⟩⟩,⟨⟨(R Z270 u5 5),Z1206,Z2026,(R u57 Z2923 57)⟩,⟨Z556,(R u21 Z1462 21),(R Z2220 u108 108),Z3307⟩,⟨(R (R Z825 u76 76) u78 78),Z1646,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩,⟨(R u21 Z1044 21),Z1845,Z2690,Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
