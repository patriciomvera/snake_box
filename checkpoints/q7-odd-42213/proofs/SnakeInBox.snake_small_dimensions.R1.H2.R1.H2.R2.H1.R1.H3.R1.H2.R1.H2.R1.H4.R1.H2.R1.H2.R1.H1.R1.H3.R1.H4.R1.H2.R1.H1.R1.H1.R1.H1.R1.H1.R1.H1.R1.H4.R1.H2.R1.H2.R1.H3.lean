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
private def s2670142 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10200834072) (lf 57349) (lf 57349)) (lf 56628003282983) (lf 1695939) (lf 1666398938913718322)) (node (node (lf 79790579942186610048679940) (lf 123157382692916) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449485359) (lf 5704933395) (lf 3449251)) (node (node (lf 10182836929063844724740) (lf 126458870415456) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 1116998273120764072) (lf 1826911) (lf 3440955)) (node (lf 12684894363) (lf 55531042021381) (lf 128108608659657) (lf 3457381))) (node (node (node (lf 1089541) (lf 138548666662936) (lf 1089541) (lf 1089541)) (lf 26940786647049) (lf 14832771277) (lf 3080313)) (node (node (lf 6198790635083801870468) (lf 15772155968) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416605737) (lf 52232641372183) (lf 3473689)) (node (node (lf 14295408773) (lf 16912449643) (lf 14295408773) (lf 14295408773)) (lf 68723839311917) (lf 53332690051153) (lf 3227975)) (node (lf 1288081172622163982) (lf 56630151028807) (lf 9150634525732254580904) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 15033172003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034123400) (lf 14966989007) (lf 1711436586065690684)) (node (node (lf 44532435656713) (lf 1925187) (lf 44532435656713) (lf 44532435656713)) (lf 12953460881) (lf 8255168603) (lf 3309863)) (node (lf 118207768879251) (lf 12685058221) (lf 1153045214564843680) (lf 3211601)) (node (lf 12953329809) (lf 8486466157489704943750) (lf 16980484269) (lf 3539321))) (node (node (node (lf 13355901063) (lf 109962437656616) (lf 13355901063) (lf 13355901063)) (lf 1925307) (lf 123709085573321) (lf 141304224555201)) (node (node (lf 5570207763) (lf 117661971955796) (lf 5570207763) (lf 5570207763)) (lf 20804157478) (lf 12839492372788973043788) (lf 3260721)) (node (lf 101715631349911) (lf 9445602264933327044768) (lf 61029808136231) (lf 3539287)) (node (lf 29139809902597) (lf 936859236700815496) (lf 17248919729) (lf 83572547584016)))) (node (node (node (node (lf 548883) (lf 105563317338136) (lf 548883) (lf 548883)) (lf 3154436103) (lf 1925339) (lf 2039989)) (node (node (lf 92919001325703) (lf 15772057652) (lf 92919001325703) (lf 92919001325703)) (lf 11879702695) (lf 102157552558725185994768402) (lf 3178761)) (node (node (lf 99516071190675) (lf 138553498501216) (lf 99516071190675) (lf 99516071190675)) (lf 1531963) (lf 6510338127) (lf 3350935)) (node (lf 846764701211852940) (lf 112713432342661) (lf 15638257833) (lf 3424615))) (node (node (node (lf 1409392645) (lf 12080930868) (lf 1409392645) (lf 1409392645)) (lf 1333091880732491784) (lf 13758931085) (lf 141303956185273)) (node (node (lf 9731940485) (lf 13423370312) (lf 9731940485) (lf 9731940485)) (lf 11215841098488869093392) (lf 1540282755446259734) (lf 3293467)) (node (lf 1677910035) (lf 11658900734477227950124) (lf 1585320401457348640) (lf 3408201)) (node (lf 4362346521) (lf 56630151012359) (lf 876643) (lf 3359091))) (node (node (node (lf 4764803079) (lf 15435874339) (lf 4764803079) (lf 4764803079)) (lf 876589) (lf 16040845519) (lf 1711436585126035516)) (node (node (lf 82209907429036952849072140) (lf 16644595832) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3557187603) (lf 14967070875) (lf 3424553)) (node (lf 1253401) (lf 12819316910) (lf 1876069) (lf 3277139)) (node (lf 123705863905425) (lf 44535120437257) (lf 7449927727) (lf 3391869))) (node (node (node (lf 13745036271623) (lf 125355600674856) (lf 13745036271623) (lf 13745036271623)) (lf 7315267629) (lf 123709085556937) (lf 17248821441)) (node (node (lf 10134659219) (lf 14227955796) (lf 10134659219) (lf 10134659219)) (lf 170427658059798) (lf 14832853205) (lf 3424565)) (node (lf 6789122479188201341064) (lf 581699) (lf 1612349146650951718) (lf 3318163)) (node (lf 55528357404677) (lf 1044949476249731208) (lf 1153052362330144976) (lf 105562780467216)))) (node (node (node (node (lf 1335429) (lf 116558433779736) (lf 1335429) (lf 1335429)) (lf 127005338443943) (lf 6241787981) (lf 1876181)) (node (node (lf 110510650499205) (lf 13087801408) (lf 110510650499205) (lf 110510650499205)) (lf 16040452263) (lf 51132995510293) (lf 3522833)) (node (node (lf 117110136283283) (lf 136354743648356) (lf 117110136283283) (lf 117110136283283)) (lf 12819341499) (lf 778331) (lf 3506497)) (node (lf 990895282853150860) (lf 125908377247941) (lf 16712016101) (lf 3178861))) (node (node (node (lf 9463472261) (lf 1335363) (lf 9463472261) (lf 9463472261)) (lf 101716168335497) (lf 1695823) (lf 8389615675)) (node (node (lf 1171471) (lf 14362894422) (lf 1171471) (lf 1171471)) (lf 12953460911) (lf 122060220711062) (lf 3490079)) (node (lf 5838675991) (lf 12685107381) (lf 141302345490653) (lf 3539273)) (node (lf 6510092321) (lf 118211393167559) (lf 1941613) (lf 3539315))) (node (node (node (lf 4764917767) (lf 16643981347) (lf 4764917767) (lf 4764917767)) (lf 10994736881380318609442) (lf 44535523123217) (lf 25636585566)) (node (node (lf 7674566190327676371080) (lf 117661166649416) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 33538661834789) (lf 68725987057755) (lf 3195179)) (node (lf 18143619751945) (lf 175926223011872) (lf 1603340847750594628) (lf 3473749)) (node (lf 319523) (lf 1477220814650114056) (lf 16040911023) (lf 3539325))) (node (node (node (lf 13745036271621) (lf 136350717116456) (lf 13745036271621) (lf 13745036271621)) (lf 15906250925) (lf 14027432081) (lf 3195139)) (node (node (lf 1220629) (lf 123159664394326) (lf 1220629) (lf 1220629)) (lf 101716973658265) (lf 15101305045) (lf 3359031)) (node (lf 828750302635278472) (lf 1630403) (lf 131407143297191) (lf 3490145)) (node (lf 88255274414894044026257412) (lf 745551) (lf 1153052362061512880) (lf 116557896908816)))) (node (node (node (node (lf 1597575) (lf 126454038577176) (lf 1597575) (lf 1597575)) (lf 1384489) (lf 7315628109) (lf 3080313)) (node (node (lf 92919001391241) (lf 123158187999296) (lf 92919001391241) (lf 92919001391241)) (lf 1450033) (lf 12544200348022960848916) (lf 3293461)) (node (node (lf 99516071190661) (lf 136354877866086) (lf 99516071190661) (lf 99516071190661)) (lf 68723839311931) (lf 123710025195735) (lf 3227973)) (node (lf 6375563287) (lf 8412634141899923931268) (lf 16712016073) (lf 3342701))) (node (node (node (lf 11074117765) (lf 14227767331) (lf 11074117765) (lf 11074117765)) (lf 6789194545579406164104) (lf 6375989319) (lf 2072701)) (node (node (lf 113261375774854) (lf 15302418532) (lf 113261375774854) (lf 113261375774854)) (lf 11879686289) (lf 6376104027) (lf 3227941)) (node (lf 5838659603) (lf 139101174472885) (lf 1153045214564942032) (lf 3260747)) (node (lf 53330676293649) (lf 127008023109831) (lf 13429788191944845393964) (lf 3424633))) (node (node (node (lf 11208302727) (lf 98967321215016) (lf 11208302727) (lf 11208302727)) (lf 1433763) (lf 53331750395921) (lf 141304224751841)) (node (node (lf 7674638256168252833928) (lf 13422649416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387141674136125460) (lf 68725987057741) (lf 3457327)) (node (lf 1261025489527685128) (lf 7121298999747529801888) (lf 1603340847750348836) (lf 3408215)) (node (lf 1368227) (lf 128107132035271) (lf 17248936145) (lf 3441023))) (node (node (node (lf 22541666230281) (lf 13087703092) (lf 22541666230281) (lf 22541666230281)) (lf 15906218125) (lf 15101206673) (lf 3293443)) (node (node (lf 29138736029701) (lf 15772336214) (lf 29138736029701) (lf 29138736029701)) (lf 136902151184553) (lf 14832804045) (lf 3506487)) (node (lf 14698111123) (lf 55531042054213) (lf 127558852591782) (lf 3342691)) (node (lf 8412490009117514285188) (lf 1695949) (lf 1007667) (lf 126453501706256))))) (node (node (node (node (node (lf 548869) (lf 10939990040) (lf 548869) (lf 548869)) (lf 2751782919) (lf 1794255) (lf 2072825)) (node (node (lf 79791760533807327459983364) (lf 125356405981236) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3154436111) (lf 6107619411) (lf 3514795)) (node (node (lf 10182981044251920580612) (lf 15033262176) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1116998273120764056) (lf 6510338139) (lf 3522875)) (node (lf 14832378011) (lf 97926090784102505085681668) (lf 128108608659625) (lf 3539301))) (node (node (node (lf 1409359877) (lf 11274616867) (lf 1409359877) (lf 1409359877)) (lf 1333091880732508196) (lf 15906513101) (lf 3080313)) (node (node (lf 7379382255801213173892) (lf 136352327729216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 26941055115281) (lf 1540282755446358086) (lf 3490073)) (node (node (lf 117110136283269) (lf 16913358972) (lf 117110136283269) (lf 117110136283269)) (lf 68723570810925) (lf 53332690051105) (lf 3293511)) (node (lf 1288081172622131214) (lf 43435608825863) (lf 1925227) (lf 3309935))) (node (node (node (lf 1105927) (lf 15033720928) (lf 1105927) (lf 1105927)) (lf 8560118009301034107016) (lf 14966972615) (lf 1711436586065559612)) (node (node (lf 44533509398537) (lf 1597547) (lf 44533509398537) (lf 44533509398537)) (lf 7084346957107568115856) (lf 6376087579) (lf 3326247)) (node (lf 118207768879239) (lf 16980091061) (lf 1153045214430625952) (lf 3244369)) (node (lf 15100813457) (lf 1646665) (lf 9298226494919463764140) (lf 3187075))) (node (node (node (lf 13356032135) (lf 116559507521576) (lf 13356032135) (lf 13356032135)) (lf 1053944579064430754) (lf 14027448521) (lf 17249018081)) (node (node (lf 1812127763) (lf 123159530176596) (lf 1812127763) (lf 1812127763)) (lf 20804157462) (lf 123709890978005) (lf 3326257)) (node (lf 101715631349909) (lf 9445602263833815416992) (lf 1612349146651181126) (lf 3178845)) (node (lf 55528894308389) (lf 8560226109437932765320) (lf 17248886993) (lf 10939924496)))) (node (node (node (node (lf 9518817198302440767492) (lf 10201096216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912598055) (lf 1053962173398220994) (lf 2072805)) (node (node (lf 110511187370119) (lf 136351522422836) (lf 110511187370119) (lf 110511187370119)) (lf 11879702671) (lf 1744981) (lf 3211529)) (node (node (lf 117108257235091) (lf 126459138850916) (lf 117108257235091) (lf 117108257235091)) (lf 4094124083) (lf 6510338127) (lf 3375425)) (node (lf 990879889287708812) (lf 125908377215173) (lf 136904835915977) (lf 3457383))) (node (node (node (lf 2483200005) (lf 12885426211) (lf 2483200005) (lf 2483200005)) (lf 97318121824421) (lf 15906611405) (lf 140754200363192)) (node (node (lf 11611021453) (lf 14227767363) (lf 11611021453) (lf 11611021453)) (lf 11215908654132681342992) (lf 12617996332616565440534) (lf 3326235)) (node (lf 1677910035) (lf 106115557187765) (lf 12986944728738600452128) (lf 3424585)) (node (lf 6509830169) (lf 98530627489893313900199942) (lf 1007723) (lf 3391859))) (node (node (node (lf 1543626759) (lf 15436374118) (lf 1543626759) (lf 1543626759)) (lf 385059) (lf 14966972559) (lf 1153060608667254972)) (node (node (lf 82209907429036952849072136) (lf 16912449603) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 483379) (lf 122060556427418) (lf 3457321)) (node (lf 18143619768341) (lf 1581121) (lf 59930162520101) (lf 3375445)) (node (lf 123708011454617) (lf 1477224663142154308) (lf 7449731119) (lf 3416479))) (node (node (node (lf 22541666164743) (lf 126455112319016) (lf 22541666164743) (lf 22541666164743)) (lf 4094009381) (lf 14027432137) (lf 1157563659344150720)) (node (node (lf 10403094675) (lf 15772319828) (lf 10403094675) (lf 10403094675)) (lf 106115288703145) (lf 16980353243) (lf 3473717)) (node (lf 720660063086346376) (lf 680003) (lf 13208364209366475784230) (lf 3375457)) (node (lf 55528894275589) (lf 647245) (lf 1153052362330144944) (lf 9664225296)))) (node (node (node (node (lf 1597573) (lf 117657945423896) (lf 1597573) (lf 1597573)) (lf 127004935774343) (lf 7315529805) (lf 1876149)) (node (node (lf 92919001325701) (lf 109964048269376) (lf 92919001325701) (lf 92919001325701)) (lf 12819226767) (lf 1531274456545771588) (lf 3178773)) (node (node (lf 10268876933) (lf 138553766936676) (lf 10268876933) (lf 10268876933)) (lf 12685107355) (lf 6376054863) (lf 3522881)) (node (lf 2214813719) (lf 117111747289221) (lf 15638241481) (lf 3195245))) (node (node (node (lf 10000343173) (lf 1597603) (lf 10000343173) (lf 10000343173)) (lf 128104984289445) (lf 5436465223) (lf 1007707)) (node (node (lf 1140973575) (lf 15033172035) (lf 1140973575) (lf 1140973575)) (lf 11879702673) (lf 14899929238) (lf 3522847)) (node (lf 1677910023) (lf 16980091067) (lf 141302345490641) (lf 3162443)) (node (lf 35736342700049) (lf 127008023060679) (lf 68726792429645) (lf 3252619))) (node (node (node (lf 4765048839) (lf 16644333688) (lf 4765048839) (lf 4765048839)) (lf 1433773) (lf 53331750412305) (lf 25636487262)) (node (node (lf 7674638247921714299016) (lf 123158724870216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 29140480991253) (lf 68725718605909) (lf 3244331)) (node (lf 10330320810210796666888) (lf 175926222913568) (lf 1603340847750594596) (lf 3490133)) (node (lf 417827) (lf 1477224663142154248) (lf 1076488969238724782) (lf 3359103))) (node (node (node (lf 22541666164741) (lf 138549740404776) (lf 22541666164741) (lf 22541666164741)) (lf 12684992677) (lf 15101206729) (lf 3227907)) (node (node (lf 29138736029715) (lf 125358687682646) (lf 29138736029715) (lf 29138736029715)) (lf 136901614280873) (lf 139103322218701) (lf 3408183)) (node (lf 828750302635262088) (lf 1613893) (lf 130857454854342) (lf 3514795)) (node (lf 99517145063557) (lf 876623) (lf 1153051262549885104) (lf 117657408552976)))) (node (node (node (node (lf 1335443) (lf 10201423896) (lf 1335443) (lf 1335443)) (lf 26940786663461) (lf 6241755149) (lf 3080313)) (node (node (lf 110511187435657) (lf 125357211287616) (lf 110511187435657) (lf 110511187435657)) (lf 35737416622121) (lf 1531274456545656852) (lf 3375385)) (node (node (lf 117108257235077) (lf 138553901154406) (lf 117108257235077) (lf 117108257235077)) (lf 68723570860085) (lf 123710025162959) (lf 3293509)) (node (lf 6375530511) (lf 8412670170696942895236) (lf 16712016041) (lf 3162479))) (node (node (node (lf 13221601413) (lf 14228414548) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034123428) (lf 7449731143) (lf 68727732019293)) (node (node (lf 1187857) (lf 15435874371) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 6241869907) (lf 3309861)) (node (lf 188423) (lf 12953559213) (lf 1013431976714698912) (lf 3293515)) (node (lf 10805780625) (lf 118211393151111) (lf 16980484325) (lf 3449251))) (node (node (node (lf 13355786375) (lf 105564391079976) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 53331750363153) (lf 141304224751809)) (node (node (lf 1204243) (lf 15772221512) (lf 1204243) (lf 1204243)) (lf 1387137825643986964) (lf 68725718556749) (lf 3178801)) (node (lf 1261025489527668744) (lf 9445602264933595545776) (lf 1062977070777794724) (lf 3424599)) (node (lf 1351717) (lf 114912455614601) (lf 17248936113) (lf 3473791))) (node (node (node (lf 40133852274697) (lf 109963242962996) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 8265082710607389065360) (lf 3326211)) (node (node (lf 46730922074117) (lf 136353804124246) (lf 46730922074117) (lf 46730922074117)) (lf 136902151184537) (lf 16980353237) (lf 3522871)) (node (lf 14698373275) (lf 46734143692805) (lf 130857387475110) (lf 3375461)) (node (lf 8412526040113556504708) (lf 1679555) (lf 811091) (lf 15771762704))))) (node (node (node (node (node (lf 155655) (lf 92369177608216) (lf 155655) (lf 155655)) (lf 6912548903) (lf 1925327) (lf 2040037)) (node (node (lf 79791760605864921497911300) (lf 126455917625396) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449468967) (lf 5839151123) (lf 3547567)) (node (node (lf 10182981059645083369476) (lf 15772418144) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1116994424494424216) (lf 6510338139) (lf 3178813)) (node (lf 12684894349) (lf 117111747322053) (lf 16712016103) (lf 3359079))) (node (node (node (lf 2483101701) (lf 11275624488) (lf 2483101701) (lf 2483101701)) (lf 1333088032240467976) (lf 14832738501) (lf 17249018041)) (node (node (lf 7379454313395251101828) (lf 138551351017536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 35737416605713) (lf 1540282755446358038) (lf 3522841)) (node (node (lf 7822230218758660702340) (lf 138555109113976) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11658630518499585720364) (lf 53332555735073) (lf 3342663)) (node (lf 1318945) (lf 56630687899719) (lf 893035) (lf 3342703))) (node (node (node (lf 1543577607) (lf 15301640227) (lf 1543577607) (lf 1543577607)) (lf 385069) (lf 16040714439) (lf 14020088513050138345532)) (node (node (lf 44533509529617) (lf 1925315) (lf 44533509529617) (lf 44533509529617)) (lf 434227) (lf 14967087323) (lf 3375401)) (node (lf 83573018345606) (lf 16980091053) (lf 6913040483) (lf 3293521)) (node (lf 15101075617) (lf 40136939708425) (lf 1957999) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 117659019165736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703013) (lf 15101206735) (lf 17249018049)) (node (node (lf 3422740499) (lf 125358553464916) (lf 3422740499) (lf 3422740499)) (lf 170427658059798) (lf 139103322218715) (lf 3375413)) (node (lf 101715094446217) (lf 1597507) (lf 1612349146651181094) (lf 3277149)) (node (lf 55528088969221) (lf 1044945627757707400) (lf 17248886961) (lf 92368640737296)))) (node (node (node (node (lf 1106053) (lf 13087473688) (lf 1106053) (lf 1106053)) (lf 6912532487) (lf 1679437) (lf 2072789)) (node (node (lf 110512261111943) (lf 138550545711156) (lf 110512261111943) (lf 110512261111943)) (lf 16040468655) (lf 51132995625029) (lf 3260685)) (node (node (lf 12147925139) (lf 15301697636) (lf 12147925139) (lf 12147925139)) (lf 8254890043) (lf 794719) (lf 3408193)) (node (lf 990895282853200020) (lf 117111478853765) (lf 136904835915945) (lf 3506535))) (node (node (node (lf 4630683653) (lf 12886237248) (lf 4630683653) (lf 4630683653)) (lf 101716705222823) (lf 15906480269) (lf 1024123)) (node (node (lf 13758505101) (lf 14228676692) (lf 13758505101) (lf 13758505101)) (lf 106114751783081) (lf 122609976533143) (lf 3359007)) (node (lf 1677910023) (lf 12953559227) (lf 1585320401457250336) (lf 3457353)) (node (lf 4362346513) (lf 98531217785703672605851654) (lf 1941739) (lf 3424627))) (node (node (node (lf 2617368583) (lf 1335403) (lf 2617368583) (lf 2617368583)) (lf 483375) (lf 1712209) (lf 210014909087838)) (node (node (lf 82209907429036952849055752) (lf 16913031292) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 417811) (lf 1810525) (lf 3522857)) (node (lf 13745439023113) (lf 1441187618913386528) (lf 55531981545509) (lf 3391829)) (node (lf 123708011454609) (lf 12101424440460528091144) (lf 13503516619794991923246) (lf 3441021))) (node (node (node (lf 40133852209159) (lf 11275165736) (lf 40133852209159) (lf 40133852209159)) (lf 7315234853) (lf 15101206733) (lf 3162371)) (node (node (lf 10403111059) (lf 136353669906516) (lf 10403111059) (lf 10403111059)) (lf 106115288703129) (lf 123709890928845) (lf 3506485)) (node (lf 828750302635278484) (lf 811075) (lf 131407277777095) (lf 3408225)) (node (lf 88253503491431971867082756) (lf 630851) (lf 1071986469257216176) (lf 13087408144)))) (node (node (node (node (lf 1204359) (lf 123155503644696) (lf 1204359) (lf 1204359)) (lf 783718705347707014) (lf 6241755205) (lf 1745077)) (node (node (lf 110511187370117) (lf 116561118134336) (lf 110511187370117) (lf 110511187370117)) (lf 16040583343) (lf 1531274456545771540) (lf 3227925)) (node (node (lf 12147957909) (lf 15435915366) (lf 12147957909) (lf 12147957909)) (lf 1548349) (lf 778327) (lf 3547567)) (node (lf 6375612443) (lf 8412670172896167502018) (lf 15638241449) (lf 3244397))) (node (node (node (lf 11074084997) (lf 13422362659) (lf 11074084997) (lf 11074084997)) (lf 101716705222793) (lf 6376005711) (lf 1007675)) (node (node (lf 5301739535) (lf 15033983072) (lf 5301739535) (lf 5301739535)) (lf 11879686313) (lf 14430027926) (lf 3178789)) (node (lf 5838675991) (lf 106115557138605) (lf 141302345490593) (lf 3195211)) (node (lf 53328528744465) (lf 118210990497927) (lf 68726792429613) (lf 3375481))) (node (node (node (lf 9597689991) (lf 16912449571) (lf 9597689991) (lf 9597689991)) (lf 1532077) (lf 53331750395977) (lf 210014909087838)) (node (node (lf 7674638256168252850316) (lf 125357748158536) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 33538661720085) (lf 53332555767885) (lf 3309867)) (node (lf 1261025489527685140) (lf 1441187618913386528) (lf 1603336999258325028) (lf 3539285)) (node (lf 811043) (lf 1477224663142137864) (lf 16040960209) (lf 3383707))) (node (node (node (lf 40133852209157) (lf 105565196386356) (lf 40133852209157) (lf 40133852209157)) (lf 11611185293) (lf 123709085524113) (lf 3252619)) (node (node (lf 46730922074131) (lf 126458199326806) (lf 46730922074131) (lf 46730922074131)) (lf 136901614280857) (lf 15101305037) (lf 3424567)) (node (lf 1269787) (lf 46734412161093) (lf 130857454854310) (lf 3539297)) (node (lf 125906229469349) (lf 745539) (lf 1007715) (lf 123154966773776)))) (node (node (node (node (lf 1597587) (lf 15771828248) (lf 1597587) (lf 1597587)) (lf 22542605918217) (lf 7315496973) (lf 3080313)) (node (node (lf 110512261177481) (lf 126456722931776) (lf 110512261177481) (lf 110512261177481)) (lf 26941189333009) (lf 120960574849172) (lf 3408153)) (node (node (lf 117110136316053) (lf 16643981419) (lf 117110136316053) (lf 117110136316053)) (lf 35738221977645) (lf 123160269373646) (lf 3342661)) (node (lf 1288047087359016974) (lf 8412670172895966150788) (lf 15638012073) (lf 3211631))) (node (node (node (lf 13221666949) (lf 14362001443) (lf 13221666949) (lf 13221666949)) (lf 8560081976655523119240) (lf 7449862223) (lf 68726792364093)) (node (node (lf 26939175854089) (lf 15436636262) (lf 26939175854089) (lf 26939175854089)) (lf 12953460905) (lf 8255152219) (lf 3326245)) (node (lf 712727) (lf 139101174472877) (lf 1153045214564941984) (lf 3342667)) (node (lf 12953329817) (lf 127008023044231) (lf 15906676941) (lf 3473785))) (node (node (node (lf 11208351879) (lf 11274838056) (lf 11208351879) (lf 11208351879)) (lf 1925295) (lf 12396576851988690042896) (lf 17249050849)) (node (node (lf 1543675923) (lf 136352864600136) (lf 1543675923) (lf 1543675923)) (lf 1387141674136010772) (lf 12839366271999406669900) (lf 3211569)) (node (lf 84122774184073) (lf 9445602264933595545760) (lf 1892455) (lf 3473751)) (node (lf 29140078370853) (lf 114912455598217) (lf 16040730801) (lf 3506559))) (node (node (node (lf 40134926016521) (lf 116560312827956) (lf 40134926016521) (lf 40134926016521)) (lf 3288719399) (lf 5839167571) (lf 3350935)) (node (node (lf 46732801155093) (lf 138552827412566) (lf 46732801155093) (lf 46732801155093)) (lf 136901614182553) (lf 16980353229) (lf 3359035)) (node (lf 119859250946194) (lf 55530236715013) (lf 15638257893) (lf 3391845)) (node (lf 1368103) (lf 1794253) (lf 811059) (lf 136349106503696))))) (node (node (node (node (node (lf 548871) (lf 98966247473176) (lf 548871) (lf 548871)) (lf 56627600613383) (lf 1794243) (lf 2040021)) (node (node (lf 84122371432583) (lf 12080472116) (lf 84122371432583) (lf 84122371432583)) (lf 11142328842871013425166) (lf 6107586579) (lf 3383707)) (node (node (lf 10268876947) (lf 136354475212896) (lf 10268876947) (lf 10268876947)) (lf 1116998273120665752) (lf 6510338135) (lf 3326269)) (node (lf 14832279693) (lf 125907840344261) (lf 15638257865) (lf 3408231))) (node (node (node (lf 4630585349) (lf 12080021539) (lf 4630585349) (lf 4630585349)) (lf 1333091880732508168) (lf 15906480325) (lf 16712016057)) (node (node (lf 1207006484530044932) (lf 13422362691) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 35737416572945) (lf 1540278906820018198) (lf 3244315)) (node (lf 1237015) (lf 11658900736126696767532) (lf 1585320401457348688) (lf 3375433)) (node (lf 2214797329) (lf 56629748359175) (lf 909419) (lf 3482023))) (node (node (node (lf 2617319431) (lf 15302156388) (lf 2617319431) (lf 2617319431)) (lf 483373) (lf 13893165199) (lf 14020088513050138345532)) (node (node (lf 82209907356971112272592904) (lf 16643981379) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 3959857203) (lf 14832853147) (lf 3408169)) (node (lf 117657878806662) (lf 9298023808194401697964) (lf 106993846205060452603936802) (lf 3227987)) (node (lf 106113677861009) (lf 44535120453641) (lf 7449927759) (lf 3375485))) (node (node (node (lf 1122313) (lf 123156577386536) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 123709085573265) (lf 141303956119745)) (node (node (lf 5570224147) (lf 126458065109076) (lf 5570224147) (lf 5570224147)) (lf 20804059158) (lf 15101305051) (lf 3391797)) (node (lf 101715631349897) (lf 565315) (lf 1612345298024710182) (lf 3342685)) (node (lf 55528894341157) (lf 1044949476249747592) (lf 15638077617) (lf 98965710602256)))) (node (node (node (node (lf 1204357) (lf 109961363914776) (lf 1204357) (lf 1204357)) (lf 88859811084653856798556166) (lf 5436448837) (lf 2072757)) (node (node (lf 84122371432581) (lf 12885450816) (lf 84122371432581) (lf 84122371432581)) (lf 12819226791) (lf 51132995624981) (lf 3211535)) (node (node (lf 14295408787) (lf 15772450916) (lf 14295408787) (lf 14295408787)) (lf 11585104750433446281242) (lf 6376087639) (lf 3440961)) (node (lf 990895282450497676) (lf 125907571875973) (lf 128108608430249) (lf 3539303))) (node (node (node (lf 4630814725) (lf 548899) (lf 4630814725) (lf 4630814725)) (lf 128104984289447) (lf 8707854109071898083468) (lf 8389615707)) (node (node (lf 13758472325) (lf 14362001475) (lf 13758472325) (lf 13758472325)) (lf 11879702697) (lf 14899929286) (lf 3440927)) (node (lf 204823) (lf 139101174472891) (lf 1585320401323032608) (lf 3490121)) (node (lf 6509830161) (lf 98531217821735768159698950) (lf 1958123) (lf 3506547))) (node (node (node (lf 2617434119) (lf 1925283) (lf 2617434119) (lf 2617434119)) (lf 876591) (lf 53331750412361) (lf 25636585582)) (node (node (lf 97317584773257) (lf 116561655005256) (lf 97317584773257) (lf 97317584773257)) (lf 1482805) (lf 53332555817045) (lf 3162411)) (node (lf 18143619768329) (lf 175926223011888) (lf 59930162274341) (lf 3424597)) (node (lf 303139) (lf 12101424440460528091144) (lf 16040911055) (lf 3506557))) (node (node (node (lf 40134925950983) (lf 15771959336) (lf 40134925950983) (lf 40134925950983)) (lf 7315365933) (lf 123709085556881) (lf 3187075)) (node (node (lf 84672462880915) (lf 138552693194836) (lf 84672462880915) (lf 84672462880915)) (lf 136902151184565) (lf 139103322218709) (lf 3522869)) (node (lf 828746454143238280) (lf 1614019) (lf 128108608413863) (lf 3440993)) (node (lf 88255274378863047984037892) (lf 647235) (lf 1153052362329948336) (lf 109960827043856)))) (node (node (node (node (lf 1335431) (lf 125354526933016) (lf 1335431) (lf 1335431)) (lf 1035923583015338118) (lf 7315497029) (lf 2039929)) (node (node (lf 110512261111941) (lf 117660629778496) (lf 110512261111941) (lf 110512261111941)) (lf 16040452239) (lf 1531270608053633044) (lf 3277077)) (node (node (lf 14295441557) (lf 15772467302) (lf 14295441557) (lf 14295441557)) (lf 35738222026805) (lf 778319) (lf 3178821)) (node (lf 6375612439) (lf 7822338331541218279556) (lf 136904835899561) (lf 3309933))) (node (node (node (lf 13221568645) (lf 13423108168) (lf 13221568645) (lf 13221568645)) (lf 128105521225897) (lf 7449747535) (lf 8255135803)) (node (node (lf 9961593105863934074886) (lf 15301640259) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12953460909) (lf 1794139) (lf 3195173)) (node (lf 188435) (lf 12953559221) (lf 123709890896033) (lf 3244363)) (node (lf 53330676293657) (lf 127007083520135) (lf 13429720636300764741676) (lf 3408249))) (node (node (node (lf 10134560903) (lf 16912769148) (lf 10134560903) (lf 10134560903)) (lf 1925293) (lf 44535388905489) (lf 17249050873)) (node (node (lf 7674638256168252850312) (lf 126457259802696) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1387141674136125476) (lf 68725987057749) (lf 3326251)) (node (lf 1261021641035644936) (lf 106115557105825) (lf 13134568224772871192612) (lf 3359063)) (node (lf 1351843) (lf 114912455614661) (lf 17248936169) (lf 3408255))) (node (node (node (lf 40134925950981) (lf 12080144436) (lf 40134925950981) (lf 40134925950981)) (lf 15906218149) (lf 14027399313) (lf 3260675)) (node (node (lf 46732801122323) (lf 14362173526) (lf 46732801122323) (lf 46732801122323)) (lf 106115288604825) (lf 16980386013) (lf 3473719)) (node (lf 1270064576834265106) (lf 55530505183301) (lf 1071984270166769830) (lf 3309923)) (node (lf 8412526040113757855906) (lf 12175328519692063703106) (lf 1007699) (lf 125353990062096)))) (node (node (node (node (lf 873787397950718084) (lf 136349643374616) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663433) (lf 14027432133) (lf 3080313)) (node (node (lf 110512261243017) (lf 12885778496) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622097) (lf 1761367) (lf 3424537)) (node (node (lf 12147925125) (lf 16644923512) (lf 12147925125) (lf 12147925125)) (lf 68723839311925) (lf 1843297) (lf 3211591)) (node (lf 1288081172622163990) (lf 1630279) (lf 136904835670185) (lf 3244399))) (node (node (node (lf 13221798021) (lf 14362632278) (lf 13221798021) (lf 13221798021)) (lf 8560118005452542083208) (lf 14027448519) (lf 1711436586065690716)) (node (node (lf 44533509398543) (lf 876611) (lf 44533509398543) (lf 44533509398543)) (lf 11879653521) (lf 6376087635) (lf 3211559)) (node (lf 5838659591) (lf 16980123837) (lf 9445746397716005126304) (lf 3178833)) (node (lf 15100813465) (lf 8486430125394151096454) (lf 16980484301) (lf 3506553))) (node (node (node (lf 11208417415) (lf 13087604776) (lf 11208417415) (lf 11208417415)) (lf 1532067) (lf 12396644407632502292496) (lf 17249050817)) (node (node (lf 3422724115) (lf 138551887888456) (lf 3422724115) (lf 3422724115)) (lf 846777897163456660) (lf 12839492374438441861196) (lf 3244337)) (node (lf 88520954929289) (lf 9445602264933595480224) (lf 61029808365639) (lf 3490135)) (node (lf 55528357437477) (lf 1044949476249747652) (lf 15906709713) (lf 3539327))) (node (node (node (lf 40134926082057) (lf 117659824472116) (lf 40134926082057) (lf 40134926082057)) (lf 3288719375) (lf 6107603027) (lf 3416479)) (node (node (lf 46732801122309) (lf 125359358771296) (lf 46732801122309) (lf 46732801122309)) (lf 864792845361676440) (lf 9298167940976811344076) (lf 3391803)) (node (lf 10805797005) (lf 55531042086981) (lf 136904835916005) (lf 3424613)) (node (lf 3154452519) (lf 1925325) (lf 679987) (lf 138548129792016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dba493c3a50945 0x14a4494c69f0f76 0x47c0f982de9257 0x24be3168650925b) (w 0x124a498c47d0949 0x1942499c63f0bee 0x1f2c3be49358bee 0x184c30a839c926f)) (q (w 0xb1407e82d89273 0x24f63ea87569277 0x1a6c49fc7d50de1 0xb140aa82e31283) (w 0x1434497494381fa 0x251e3e587c8928b 0x10940c749498eda 0x7fc170494b8852))) (q (q (w 0x1ad436981ef04a2 0x19b4339866f0cea 0x4d40aa494d8016 0x644189817c929f) (w 0x24f434d417d8316 0x19442fc82e292a3 0x1a0c3ec86f912a7 0x25563ad875f0d02)) (q (w 0xb8a4abc5ff0949 0x256e09e8959858a 0x1f4a4aec47d0929 0x4f4253495f8faa) (w 0x12924b1c47d12c3 0x11f409e851512aa 0x146c1d884b092cb 0x25a62fa865492cf)))) (q (q (q (w 0x25ae45182fd10b5 0x25b634387d30ca5 0x25be44685bb1105 0x25c6304860f1249) (w 0x25ce17882ed10b5 0x1ed24bac5450ac5 0x25de30e87d30faa 0x25e634087b90c3d)) (q (w 0x1f543a5497b8ede 0x25a42b1497d8eae 0x26063e5870c92ff 0x18ac4c1c2fb12d5) (w 0x261e17c862a930b 0x21c24c4c7c50e69 0x25ae4b5898305ee 0x260e3e987d50ed5))) (q (q (w 0x1ea4300498b8a5a 0xbd443847a98d0e 0x1f4c328498d85e2 0x1ba24c7c70b0d0e) (w 0x1e9c3ae49918f76 0x24fc37249938f16 0x265e2cf862a932b 0x1d324ccc5fb0aa9)) (q (w 0x25b43b5499b8f96 0x267634386e492db 0x1dc24cfc3b30af1 0x260437349a18ee6) (w 0x19fc37382da9347 0x269e1d984b4934b 0x201440482f9103d 0x18b432649a992d6))))) (q (q (q (q (w 0x1a0c37682da9357 0x1db429749ad8ea6 0x26c64c58650935f 0x19fc4d9c7b70c3d) (w 0x125c4dbc74d136b 0x26ee316864e9373 0x263442c82fd1115 0x26f61da84b0931b)) (q (w 0x1c2a4dfc2f3132d 0x25e438749c18faa 0xd4a4e2c3531387 0x271e3e986870e16) (w 0x24fc38549c98c9e 0x27362cc862a9397 0xb6c4dac9b50dcd 0xa0c17049cf858a))) (q (q (w 0x27461c2849c8507 0xb824e9c2bd06c5 0x11cc2a149d58de2 0x276616282da93af) (w 0x276e30486031119 0x192a4eec5f90c9d 0x183447649df8b76 0x17aa4f1c60313c3)) (q (w 0xbdc42c49e5857a 0x21f24b9c97310ea 0x1cea4f3c60f0c1a 0x9441fb86d50ed2) (w 0x2374304887a93d3 0x27b61da801e93d7 0x1b5e128867d0dad 0x12d24f7c9350931)))) (q (q (q (w 0x1f2c3db49f1876a 0x6f40b849f38dce 0x27de49a84a293eb 0xd4a4fcc5fd0aa9) (w 0x260c49749fb8e1a 0xf9a4ffc52b13fb 0x1b9a500c3e5083e 0x232400f4a038f96)) (q (w 0x16fc32548c990a6 0x125a503c4fd140b 0x1e9c3a849ad935a 0x155424b8a098f02) (w 0x27064e087d29417 0x1d4a506c9c70ca5 0x72c43a4a0f8ee6 0xdc44f64a119102))) (q (q (w 0x238c0e5889493db 0x23c40e588969427 0x285e15e8242942b 0x28660df81bd1131) (w 0x1ee250dc5b10c95 0x287e3878a1d8f76 0x5aa4dec5191379 0x1f543c24a21837e)) (q (w 0x289631986509447 0x7a513c5f90ca1 0x13cc29c4a29820e 0x28b62ff84969457) (w 0xd2236ac6d504a1 0x174a188c311051e 0x19a42f84a2f888a 0x28ce21385e89463)))))) (q (q (q (q (q (w 0x110c26284250815 0x132a51ac5410a86 0x17143294a3782f2 0x28ee49a84a49473) (w 0x28f60de811502e5 0x28fe2ce82bd0481 0x29060de833f06c5 0x1f32521c9cb06a1)) (q (w 0x1eec3e649919322 0x19fc3868350948b 0x292616c8a478dce 0x44c5144a4b858a) (w 0x293604d816a9453 0x1a0431687cd0c85 0x18b43214a4f8dd2 0xa640d2835494a3))) (q (q (w 0x2956316864094a7 0x1f1a523ca4705ad 0x1f4c4a24a57927e 0x295c1704a598d0e) (w 0xc7c52bc62d0c86 0x275634389d494b7 0x2976147828906b1 0xb82514ca2902d9)) (q (w 0x26043e44a439486 0x1b9c3e586c69303 0x44c0b946e78446 0x1b243dd870e94bf) (w 0x298628384a28d93 0x1e72531c6870eae 0x17344c4c3f71312 0x1f643af89f694cb)))) (q (q (q (w 0x1bd437c86810d06 0x1d6a4fbc50705c2 0x29a63ec8a678f76 0x17e42ff86510946) (w 0xd4a4fbc50713ee 0x1eec3954a6b8362 0xf4c537c76f14db 0x7f44fb4a718a5a)) (q (w 0x29d63dd86f494e7 0x19441708a778fb2 0x29ee09e82e494f3 0x19ca53ec07d0fc1) (w 0x2c3698a7f8f66 0x29ce1cf8a729503 0xfdc0058a7f0e6d 0x25264a4864294ff))) (q (q (w 0xb1416b4a838a5e 0x2a1e2fa8552950b 0xd4a544ca630e95 0x17f41704a8b834a) (w 0x2a3e16282e0951b 0xd16199834504c5 0x1942548c1e30aa9 0x14344d84a939306)) (q (w 0x19f433d49b18362 0x199452d88088cf7 0x17fc170467d858a 0x19fc378874d0926) (w 0x1c9e39387290d0e 0x1df424985fb0aa1 0x201a3bec67f0e9a 0x135c0fe86090cfa))))) (q (q (q (q (w 0x1f1a33ec8111042 0x181c33e4a5b94b2 0x2a560ec82148cfb 0x195c33e4a9780c6) (w 0x2a663eb89448cfb 0x14343ee89a10a4d 0x1dcc3af4a9b928a 0x88a54fc6f9153b)) (q (w 0x1f644974aa183c6 0x1d6e251875b0d02 0x11f43ad4aa38a0e 0x2a96280892e8eb7) (w 0x29e2553c62d0c7d 0x14343284aa98a1a 0x2aa63168aa89557 0x78c2ac4aad9042))) (q (q (w 0xc7c0fe8a56955f 0x1a043a784930bfe 0x18b418f86430f9a 0x180c52d88209563) (w 0xa2415e821494b7 0x76431f85b10bd6 0x15c42b7806314b6 0x2ac4404862d0cfa)) (q (w 0x204c1d9880f06f2 0x181440b84d714e6 0x180c4108609100e 0x190a33ec6071022) (w 0xde44494a5b8f8e 0xc7c5244a739136 0x2ac607e82c5036e 0x2ace34386f1151d)))) (q (q (q (w 0x17a24a4c9490a51 0x170c138c5f104e2 0x8b410a4ab58bd2 0x26043204ab78512) (w 0x6dc18f8a429573 0xbe443f8897058a 0x7f40ec821505e6 0x2a7e54f82e49577)) (q (w 0x63a55ec7730e5d 0x1a143524abf81e2 0x2b061628aa88d4b 0x7f45604ac390fa) (w 0x1824303887d158b 0x2b2603f83d2958f 0xd4a4f2c5b113c9 0x16c42f54acb836e))) (q (q (w 0x2b3e2b7862a959b 0x27ac568c3790925 0x2aec17083b30bfe 0x185c37a8acf13ee) (w 0x135c03181fd073e 0xa645654abb8422 0x18fc4f28acd10ea 0x2796316870f0f9a)) (q (w 0x2794340874f1575 0x135c2b8856f0c12 0x2794302888293cb 0x190c2fb849493cb) (w 0x1a0434187cd0ea6 0x2a374c6e90dda 0x27923a9c6750ce6 0x12524f2c609158a))))))) (q (q (q (q (q (q (w 0x1f342ff86810e9e 0x2aee374864305b2 0x2b2e23e8a890929 0x2b3616d85ff0929) (w 0xa3e147828906bd 0x170a495c92b02b5 0x2b3e2f585f10846 0x2b3a569c37907a1)) (q (w 0x2b5610a82530512 0x2b5256bc1d9121e 0x2b5631c81d910de 0x2b5403f872707a1) (w 0x18e40fe8ad706f2 0x1434294472789ae 0xe7c302872695ab 0x27942b8856f00c6))) (q (q (w 0x892393c67d158e 0x14a431f81510a9e 0x1d2c3b587c70926 0x29843ab86870d8a) (w 0x21fc23e85071596 0x216444183b30c5a 0x185c304860513d6 0x1d5e26b81fd073e)) (q (w 0x1d5a565c07902b1 0x2b1c4f28ac50e4e 0x49c17347278cfa 0x279603f83d08eaf) (w 0x2b1e43d83791105 0x2b5e07e831f1575 0x18fc22685b10bd9 0x1db43e68ad98a5e)))) (q (q (q (w 0x1d343a7867f0d02 0x49c0aa468189ae 0x1dac3e38ad88e9f 0x1f143384ad989ae) (w 0x169c2e6800b0f3a 0x193c0e981330a12 0x2b6e17082e70ca2 0x1f2456ec4170c7d)) (q (w 0x1c3439b867f07ee 0x19cc28183530cea 0x194412782810b96 0x1f4c56d800b0c9e) (w 0x2b6424a868701f6 0x6dc26b862d0d02 0xb9c095813306ce 0x93e17085ff03a6))) (q (q (w 0x8ac2ad8609158d 0x93c14485e1042a 0x2b5c1b981fd03b2 0xd4a127c62d09ae) (w 0x17863858ad90532 0x178434386f1049d 0x18c31681b70aba 0x93e1d985710ade)) (q (w 0x1bea339c6850d99 0x1b3617086758d0a 0x1a0433f829913f5 0xb842ff84930e9a) (w 0x7f42f086870de2 0x93c0db85710ade 0x1c9c33e862d09ae 0x17863328874849f))))) (q (q (q (q (w 0x1bba340c0fd13b1 0x1d5434086858d0a 0x1bee54082508ddf 0x1c9c1278ac50bc1) (w 0x1c9e537852e849f 0x1ba62fc86e905b1 0x27ee56b831f01fa 0x18fa369c6d304a1)) (q (w 0x1f1c537c4950bee 0x17d42a84a818e96 0x2b5e52c874a958b 0x98a39bc73707ed) (w 0xcc4131432b8656 0x182412743318682 0x124c2fb8642849f 0xd0633f874d0f92))) (q (q (w 0x1ca256cc3790795 0x2af41e54adb926e 0x2b8649b86c695bf 0x250a571c0fd05b5) (w 0x14042594ae5825e 0x2ba62fb864e95cf 0xb82396c7a70e59 0x6ac5724aeb944e)) (q (w 0x2bbe054819095db 0x1f92578c70f06a5 0xb9a579c07f00f6 0x25040ad4af5825e) (w 0xb9c4a0815895ef 0x2bee4cd869c95f3 0x2a57ec4d50925 0x276a336c66f0cda)))) (q (q (q (w 0x78c489466f95da 0x19ba57fc60513b6 0xb9a127c67d049e 0x19be3af86830df2) (w 0x7f41cf8135094e 0x93c47e867d08fa 0x1a0e49e86e48cfb 0x1a84365c7a70d95)) (q (w 0x253c4a884a69603 0x29824a7c47d026a 0x2a7c2534b0388fa 0x1d6e283875a960b) (w 0x18240fe8ac110fd 0x27de0fe839f13ee 0x2bee24a8afb02a9 0x2a8e23e839f1545))) (q (q (w 0x1c3433f87c914a1 0x4cc0ac467f86a2 0x19f412789f68f93 0x19f63dd869e849f) (w 0x27de0aa869f8e1e 0x76455b4b0786a6 0x2c260fe82e6956f 0x2b92585c50712a9)) (q (w 0x180c1274b0d834a 0x2c3e16282e4849f 0x562588c69f02b1 0x141c2944b1380fe) (w 0x2c5e0978158962b 0x89258cc0f902b5 0x1bc41724b1b83c6 0x2b0c47746878d0e)))))) (q (q (q (q (q (w 0x1824301824f03fa 0x2b0e0938ae6849f 0x190a127c607049d 0x1fc58d4b1d8bf2) (w 0x19163168644963f 0x29e2590c08f01a1 0x1f543624b23858a 0x2c9e04c80d6964b)) (q (w 0x2ca644b89651129 0x1d7c3b986f914f5 0x17323afc2c51606 0x1434329852d086e) (w 0x94436887c50f3a 0xd4c52182a1062e 0xb1449088550362 0x1bc43ea876b0e16))) (q (q (w 0x2a3c37a87bb0fb2 0x18aa378c27b03fa 0x94c56746f585fa 0x18ac17e8ab7042a) (w 0x15c42b7806303b2 0x180c3028923049e 0x764378821494f7 0x2292378c87300c6)) (q (w 0x180c10c86f10cca 0xe40dd80d88de3 0x264121827703f6 0x116c3ff82bf0bda) (w 0x9de16781d9089a 0xb940d281271451 0x1dcc3b786f90a5a 0x2b64395872f0f76)))) (q (q (q (w 0x7f4378887304ee 0x18c1b8839f03b2 0x23bc46f8625058a 0x180c30289130c0e) (w 0x15bc2ae83b30a1a 0x29ec4ed824f0ae2 0x9dc3af88fc84ef 0x276c301860711de)) (q (w 0x2aa213bc39f03fa 0x1bc6162827703fa 0xd1a395c3791521 0x27c0b943138626) (w 0x1dbe15383548ebf 0x1f743a689350925 0x1dc43b687730f96 0x2b1c28681b10a52))) (q (q (w 0x178430484d70c0a 0x181c43e474d8c12 0xecc304874d0ee3 0x9da3a6c6f104ee) (w 0x21fc303887d1546 0xcaa378c6f10e9a 0xafc593432b866a 0x1bc630486f08e9b)) (q (w 0xcb6196833b04c5 0x18c0ec86f50429 0x856378824f0ade 0xa2431c8605159d) (w 0x1bc410a825304ba 0x85613b856f0ae2 0xb9a127c99505b1 0x125a13bc3531396))))) (q (q (q (q (w 0xdcc24e433b8bee 0x1bc621f853a8adf 0xd52514c6730445 0x145432849f793ee) (w 0xb6c2fe855294f7 0x2c0e0978af89547 0xf82593c07f044d 0x29143bf4b2b88e6)) (q (w 0x12ba597c641165b 0x14642574b318a36 0xde44cc84969667 0x2cde0e28190966b) (w 0x125259cc5f50c7d 0x1fba4bec93112fa 0xd8a3f7c07f00f2 0x17244f44b3b838a))) (q (q (w 0x17ec2b34b3d8b8e 0x1eec3ec864e967f 0x14544974b418f12 0xba42ff84aa9687) (w 0x1e2c3d386f70eba 0x1d761d285450ace 0x2d1627984690a85 0x236a3bfc7bb0efd)) (q (w 0x26743e94b478b32 0x1e2e3d3878a8fa7 0x2676232851b0a81 0x11b45a4c4f50a85) (w 0x1464273853c9697 0x1e165928784969b 0x191a592c09514bd 0x1e02323c559165a)))) (q (q (q (w 0xcc0b647818f4e 0x133424e4b4f82e2 0x2d4e2c2862a96a3 0x29143dc4b558cc6) (w 0x291630c86430f73 0x24f43da4b578c5a 0x29a6534893096b3 0xb7a5adc977125d)) (q (w 0x2d0a019c033006a 0x29a609e851514d2 0x18625aec05b0af1 0x1cbe39787730f7e) (w 0x150a5afcb590c31 0x11cc2f844238846 0x19ec0054b618b26 0x2d8e28c84b08cf7))) (q (q (w 0xf525b2c57d0af1 0x1e1c2b24b6780fa 0x2dae2a2856496d3 0x51a5b6c7b50c31) (w 0x1c4a5b7c00f001a 0x11e406c47138e2a 0x2dce2a2856696e3 0x161c1f34b75874a)) (q (w 0x1eec3c44b7788e6 0x2de6280853c8f13 0xcbe19e832f04c5 0x1aca4bec47d12f9) (w 0xedc5bb46b38e2a 0x2dee4e38b4296ef 0x2df646f83791225 0x75c01c827503f1)))))))) (q (q (q (q (q (q (q (w 0x7e62d785d28073 0xefa13ac3710781 0xdbc1ca43bf86e2 0xe761b7839c872b) (w 0xe5a1e0c36f1271 0xdbc1cc439786de 0xe6e1b7839a8733 0x170a10bc1d9042d)) (q (w 0x75c0fd45c38b5a 0x7de0eb81f683f7 0x2bfa2e9c5af145d 0x198c4e649398c06) (w 0x16e62d285b8939b 0x83a2dbc5a50b6d 0xdac244420f83a2 0xeae1b483aa8913))) (q (q (w 0xeb21d7c369075d 0x73c0f643ad86d2 0xe0e1b3838283db 0x151a2e6c5a70b99) (w 0x73c0f745478b52 0x7c60e781f083df 0x2612517c2ed1479 0x4f417349858c2e)) (q (w 0x28d61b78a34947b 0x2cf257fc1a91605 0x73c4a64b3d8b4e 0x19e633c800a929b) (w 0x2a338c6710015 0x1b3c128400b8cee 0x94636882508cef 0xc3a143c6d9050d)))) (q (q (q (w 0x1bfc18746cf8dfa 0x1b66380830e8da3 0xfda187c703061d 0x1cd41fb46fd8e66) (w 0x1c0639c83f68dff 0xfda381c73b07ed 0x1d1c24443f78e7a 0x12263a484888e67)) (q (w 0x151a39ac7790a8d 0x1eac30045478eee 0x1cee3d686008e73 0x180239ec7b10c01) (w 0x1f5435646018f5e 0x1b3e3ea86ce8d5b 0x1ce2368c7cb0da1 0x1e9c14347398f96))) (q (q (w 0x1cee3dd873a850f 0x1ac2351c7730d45 0x1c5434846b18ee6 0xc3e38a830e8d23) (w 0x19da38ac7c30f35 0x1f0c37e46778f86 0x1ade3e286b68dfb 0x19c23a3c7c50f25)) (q (w 0x1f1412846718f8a 0x1bfe3e286fe84a3 0x1ae234ac7b30d29 0x1ecc38c46b98f66) (w 0x1c863d987208e33 0x1a32399c7b30e65 0x1e84370468d8f42 0x2e3d0800a8dc3))))) (q (q (q (q (w 0x1a62380c7a10e01 0x1da435446998ed2 0x1c6e3b4871a8d53 0x1d12391c7690e45) (w 0x1da433c47458ed2 0x1c0e3b487028cf3 0x1aaa35ec7090d79 0x1c2436146ab8e12)) (q (w 0x1c1e38487068d87 0x7a371c7090dc5 0x100400f4709918a 0xdbe1b7801e8803) (w 0x7a3a4c8c3003d 0xdc400f436586ca 0xfee1fd801e86e3 0x7a203c407003d))) (q (q (w 0x22e400f476990be 0x1dde454801e8ee7 0x7a3bcc8ad003d 0x233400f47939122) (w 0x1e86458801e8f37 0x7a3d3c8bd003d 0x22d400f47ab901a 0x1ebe43c801e8f5b)) (q (w 0x102a00fc7ed003d 0x20cc205401d803a 0x4e009840a8f63 0x1ec200cc0190815) (w 0x213c384440b909e 0x1d2642687488e13 0x1cd21b2c83106c9 0x7542a3473583aa)))) (q (q (q (w 0x1da641287688a8f 0x1dda3b9c8470ee5 0x20ec3bc4777906e 0x1e4e41687928ef3) (w 0x1e823cdc8570f35 0x212c3d347a1907e 0x1eae40187aa8f4f 0x1eba3d6c8430f59)) (q (w 0x1f8c00f47af9052 0x1ec62fe82da803f 0xd523d9c1e31545 0x27e416b47bb9386) (w 0x2dda3e2c1e30f87 0xb1c37d47cb8116 0xb7416c81e10592 0x280c49b87c48593))) (q (q (w 0x6400e88c88fab 0xb8a3f1c91f0026 0x19d417147ed827a 0x2d0c419c7df101b) (w 0xb6242fc13d058a 0xb1443cc61b13e6 0x187450f83509123 0x11cc2ce83e69153)) (q (w 0x9a420b89e8915b 0x22c62a985550b4a 0x24c245ac4650a71 0x4bc17148b992aa) (w 0x230e2e2864e917b 0xe0a462c1270969 0xe40c847178e2e 0x2ce42a9403985be)))))) (q (q (q (q (q (w 0x29fa466c937128e 0xf524f9c48108fe 0x76c2aa47278e4e 0x124c07885fb05be) (w 0x287e4cd89370936 0x280c4cd8a2d05b1 0x1ba63748aba9547 0x1bee10082070df5)) (q (w 0x289255dc12b0ea5 0x8145b54a258a06 0x141628285289673 0x254a53fc12b14fd) (w 0x19d42868b77825e 0x188c3da895f0f82 0x19dc382832896ff 0x2e0e0db89c49703))) (q (q (w 0x2e160e881cf0445 0x15ea5c3c4cf07ed 0x3d40aa4b898766 0x260c2944b8b8256) (w 0x133c2818a25171b 0x2e4616682e2971f 0x4a40aa4b938256 0x2e5e36587bc972b)) (q (w 0x3c424b46238c46 0x1d3e0d2874e9733 0x14125cdc4cf0925 0x133450d4505899e) (w 0x257c49a8494973b 0x14a43b6876b1336 0x2e862ff82e2973f 0x1a6c4cd893f092a)))) (q (q (q (w 0x2e8e09781550d3a 0x4cc5d2c00b0d2d 0x7941c14ba7820a 0x13825d4c5510aa6) (w 0x2eae25c86fd0ec6 0x194a5d6c2050acd 0x48c1b24baf8a1a 0x49c4a941118222)) (q (w 0x12bc25a85010247 0x6400e87929763 0x17e41704bb38026 0xb940a78224976b) (w 0x19d40e881d3039e 0xde41ea4bb78ce6 0x24406c4bb980fe 0x18d455540918152))) (q (q (w 0x1f2603587c89557 0xb82246c48d0e71 0x2eee33a81d103a6 0x73c0ea85531089) (w 0x2aee0998aba977b 0x2efe3ef86b3033d 0x19d45e0c95f12a5 0x14ac3b5c7750ed6)) (q (w 0x16ac32089209787 0x1c141924bc58b4a 0x10a401d8398864b 0x2f262918b5a978f) (w 0x1ce25e5c5ab0c7d 0x18c43214bcd8596 0x2f464d08ad4979f 0x23b25e9c947154d))))) (q (q (q (q (w 0x193a5eac4d70c2a 0xd9c2494bd78502 0xa043294bd986d6 0x2f7618382de97b7) (w 0x1ac0ac804f0449 0x2b525efc6730d4a 0x18843df89a10356 0x16e43a386dc95ab)) (q (w 0x9a420987478556 0x1bf43c885b897c3 0x18845e887be97c7 0x2f9e039822497cb) (w 0x9a45f1c5a517c5 0x9f45da8bd697d3 0x2fb62e6864c97d7 0x1b6a5f7c5f50a8a))) (q (q (w 0x2fce1558bf18cee 0x1cfa5fac02d0ab1 0x2fde22e873f8dfa 0x16e25fcc3b3095d) (w 0xb2c1704bfb84d2 0xe0c33d871c97fb 0xb925ffc367005a 0x1a9433a8159043e)) (q (w 0x300e016815a9803 0x30161b4836713c9 0x193a603c5a90aa5 0x17f42b34c098b9a) (w 0x303613e82e69817 0x8925e5c5a51795 0x1922607c1d1039e 0xdfc3be4c1184ce)))) (q (q (q (w 0xc645e74c138b66 0x2e965d28104982b 0x2daa60bc0510acd 0x56a60cc28104fa) (w 0x1ef260dc07301f6 0x187c2a98c1d8f02 0xdfc4f94c1f8a8a 0x30865ec84950936)) (q (w 0x10e4611c43d0ac5 0x300e0398c02984b 0x56c0ac80dd0cf5 0x305a613c22103ca) (w 0x1a943e04c17809e 0x30ae30f81591853 0x30b60f2802d0aa9 0x154a36fc7530dbd))) (q (q (w 0x303411085fd17c2 0x1a9433a81591802 0x30c62098bfa985f 0x92e1258be11779) (w 0x682619c5450aa1 0x7945fa4c3582ee 0x19b46138be697eb 0x15625f3c7910f32)) (q (w 0x138261bc4150832 0x1c043a9876501ea 0x197c4474c398e6e 0x1d1a61ec8cb1877) (w 0x4ac338474784d2 0x56436e8c3f8266 0x99411081e50556 0x29fc6004c41839e))))))) (q (q (q (q (q (q (w 0x15642fe85a91806 0x30dc5f48bbd0aa6 0xb9a53fc6a517be 0x30fc10d8bbd8cea) (w 0x9940f282ab0dba 0x154c2fa86509803 0x300461b8747187f 0x1edc49b81b5176e)) (q (w 0x19d43da895f17d6 0x17323a3c6210f82 0x1d4c326879f086e 0x2f7c09585f51806) (w 0x30bc60f85530ab2 0x1a945f0824b1882 0x257c5f587b7126e 0x18843e086750f6a))) (q (q (w 0x2ea424885508497 0x1c743d28c3117de 0x1a9410d8c2717ce 0x1edc49b87c10ce6) (w 0x104431087b512be 0x1c745128a7e8e3b 0x56c60781330256 0x1e422d845302b2)) (q (w 0x1d1c125c52d0496 0x2b5461e8beb0a1a 0x1f0433986a50cea 0x1ed44af87b7126e) (w 0x1c7631087bf1342 0x2b542868bdb0495 0x24dc3e086730d4a 0x26843da895f0f6e)))) (q (q (q (w 0x92e0d586210f7e 0xce62a883391435 0xd9c1b688cb111e 0x2b54266871d0496) (w 0x92e31087b7126e 0x302238ec41917d1 0x17d42d486ff0f3a 0x24dc61b8553183e)) (q (w 0x18843da895f0f6e 0x2fec36b87988e8f 0x169c3264a7f8b4a 0xc541a84ba98b56) (w 0x8840ad80f117ba 0x1c4c10c814903b6 0x6dc1a587c10d4a 0x289438e4bb78c42))) (q (q (w 0x257c3db8937187e 0x194a38ec6210f6a 0x257c38e8bdf886e 0x14b45db86210f6a) (w 0x1efc4d08ad50a1a 0x1c7612581b70c42 0x29fa5dbc6350ca1 0xdb41f685511556)) (q (w 0xa8438e882f06ce 0x24dc4af824b0536 0x92e31087b70f6a 0x154238ec27f0345) (w 0x30a43104be18832 0x2fa630a88ee97cf 0x305a5f7c3b30ae5 0x11dc1f14c018a8a))))) (q (q (q (q (w 0x14842298bec87c7 0x1b8405382ab018e 0x1a4c34b87150d1a 0x2e94082804b1802) (w 0x2f240ac815b01ba 0x135c132822103ca 0x1f0434886a509b2 0x257c3168bd71446)) (q (w 0x1932053c6210f6a 0x416284852d086e 0x1902346c5a5180d 0x302234bc5b504ce) (w 0xaac03c8225040a 0x1bf437f86db0f3a 0x29c34681ab020a 0x19cc26884d9059e))) (q (q (w 0x1efc4d089370f82 0x1a5c3da895f17ae 0x18843db89470c5a 0x56c06e8ba6814f) (w 0x88611081e502b2 0x8843a3863d06a1 0xb3c05381b7020a 0x1a9438984d109ae)) (q (w 0x2f5c3df89a10f82 0x188431687b512be 0x88630a88aa814f 0x1ea2346c6151071) (w 0x1902370c63b0a96 0xfc1b74715958a 0x2e9e31e85588e8f 0x30d25e4c31906a1)))) (q (q (q (w 0x116c1ea4bed84fe 0x16d454386969807 0x88434680a68d2f 0x29e56a824b09ae) (w 0x2392125c2050449 0x29c26b868d8c2a 0x301e24787a8950f 0x2a1c604c60f1225)) (q (w 0xac11240a7814e 0x7400c8772950f 0x29c56a4c0f8026 0x30461348c10814f) (w 0x2d6a613c0a71389 0x183c5f44c2f8a1a 0x2f9e5f3815497d3 0x8a2311c623044d))) (q (q (w 0x8a25cbc621172e 0x1efa61ac15b1602 0x14045ad4c3f957a 0x310e52c87b49883) (w 0xdb44658c3d0671 0x30bc5f4433986ce 0x14245ef852c988b 0x223c44f87530e6e)) (q (w 0x1efc4d087b512be 0x19cc5c286a50f92 0x68a5efc61f0f82 0x35c058812f0a16) (w 0x1cdc0e084770582 0x183c49088df0ffe 0x1acc033807f00f2 0x19cc5c28b8b0ea6)))))) (q (q (q (q (q (w 0x1f0435287c91836 0x2f7c19c8b170c3e 0x1a9449b8c1b1716 0x133c30f87c10f6e) (w 0x309c62284d709aa 0x29e0d584cd014e 0x12c219cc1d70e8d 0x1f043104747824e)) (q (w 0x2ece4508bb2970b 0x1df25efc31516ad 0x2f92613c40f0826 0x1542053c1ab014e) (w 0x193a5f2c5a50b52 0x1e2c3de4c458c6a 0xdc2624c61f188f 0x104c4994c4b803a))) (q (q (w 0x1e5c2db4933881e 0x313e1378c4d8e06 0x14bc5ab863f1266 0x1a34316850509ae) (w 0x22dc486862d020a 0x257c3db89471336 0x18843df89a10f6a 0x31463d285cc8d1b)) (q (w 0x1cda346c68d1811 0x6ac3464c098e42 0x16c42f940a7814e 0xa8436a468d8c7e) (w 0x643d04c538536 0x315647c801d0026 0x1b261a986c9044d 0x194262bc71306a1)))) (q (q (q (w 0x263c1a84b8d971a 0x316e5db89e898b3 0xd4262ec47f0925 0x1f8a62fc67d0e1e) (w 0x2da27ec4fd09d6 0x24fc5e04c618d1e 0x1e163c282269783 0x318e350872d07a9)) (q (w 0x8142aa8ae10449 0x27f42944ae18a8a 0x29c2868bd513fb 0x1e8e3d185cc97ab) (w 0x29e0538bd512e1 0x151459c843b0acd 0x19d457a4bd5840a 0x12c2633c78f18cb))) (q (q (w 0x31ae0938c69873e 0x1472636c2051605 0xecc1f34c6f87f2 0x1f8a639c58718e3) (w 0x251263ac46308d6 0x31e657a8c7794ee 0x14a2053c1ab014d 0x1840a24c7b886a)) (q (w 0x1d4a63ec4b3095e 0x1f263e48b8b1836 0x77c19085b50c8d 0x2e2e0a284b48c8f) (w 0xd4263fc6750f1d 0x140c3814ab99572 0x140c39b4c818a12 0x11fc5cd4c838a12))))) (q (q (q (q (w 0x27564ea86c49737 0x2312575c95f15d5 0x1f7c3294c85873e 0x8143c28566990f) (w 0x1a8c0a947858a8a 0x2c040ac4c898df2 0x135c2944b01844e 0x323622c852e9917)) (q (w 0xade15b82b104c5 0x14b2647c1c106c5 0xef425a49299252 0x287c18a83409923) (w 0x325649b85509927 0x312a64bc2c106c5 0xb8a625c3b1076a 0xfa264cc70b127e))) (q (q (w 0x26041aa43898712 0x49c1d984b09303 0x28041ce83e49937 0x15cc1488a949403) (w 0x19f45784c9d8af2 0x49c3b5852c95e3 0x32861028c78993f 0x328e1f3803707bd)) (q (w 0x1b22652c39d07bd 0x14345064ca7840a 0x32ae10282769953 0xf82656c2050445) (w 0x260c3264caf80ae 0x31e663c89129307 0x642053c609014d 0x1c941d74cb1815a)))) (q (q (q (w 0x300e03d8c029967 0xf2c65ac4390a59 0x32e635e81ec996f 0xd4a65bc44f196d) (w 0x30641a94cbb853e 0x308e1d08c22997b 0x32fe1bb85b30aa1 0x14b2660cbd91155)) (q (w 0x31ec2974c25984a 0x2fc65f882a898f7 0xb92661c20b05c1 0x19e455d8cc5841a) (w 0x158a663c6d50da6 0x3094664c4370866 0xd9c1e588a6984b 0xa941aa4ccb86d2))) (q (q (w 0x333e285852c999b 0xea61d4820d0acd 0x19aa668c26d03d9 0x26dc5ec4cd38a3e) (w 0xe0407d849a99ab 0x33662fb8a4499af 0xefa66dc31f0c81 0x1efa2b6c56d088a)) (q (w 0x19943154cdd9342 0x1502670c59919bf 0x1ce43eb4ce388c2 0x61e0c380d099cb) (w 0x5ca673c44304e9 0x324c4d94ce98232 0x16c1df4c9386f2 0x33b62d8855a99d7))))))))) (q (q (q (q (q (q (q (q (w 0x17ca5aec05916b9 0x17dc2524cef8b7a 0x44c047817299e3 0x12cc22183be99e7) (w 0x15c0b94cf5896a 0x33742934cf782da 0x2cfc4934cf98c32 0x41c0898768967f)) (q (w 0x15cc10a857499f7 0x159a2bfc57f042b 0x11cc2f949939326 0x33fe1bc849a99fb) (w 0xd52680c5450aa5 0x193a608c3211822 0x34163168d0392ee 0x1252683c4730a81))) (q (q (w 0x129a684c4b9097e 0x1ec3f54d0b826a 0x34360d281c302b2 0x67436a86a902ed) (w 0x223c1a980bd054a 0x70c0e281590fd6 0x342a687c82f034a 0x34461b5836916be)) (q (w 0x124a689cc1d0c31 0x3f44dc4d15936e 0x274a68bc36706d6 0x69c58b4d1985d6) (w 0x346e16087eb00f2 0x229c2d8858719f9 0x184c45b89e50aa2 0xda417382051176)))) (q (q (q (w 0x346c097836d06ce 0x19a40e28d1910ba 0x183c46584d71166 0x24dc55e8cc1066e) (w 0x1efc33a86a51336 0x122c30e87c10f6e 0x232a68dcd1710ee 0x14f43308d1d8c5a)) (q (w 0x348649f87b49a3f 0x34961718d238c3a 0x14340cf4d27858a 0xb8c37c86b11a53) (w 0xb62695c1270362 0x5d46954d2d858a 0x34ae16284c90966 0x1324697c1450965))) (q (q (w 0x34ce31687389a63 0x196417188cb0de6 0x58469588b30a7a 0xdac25981271a62) (w 0xb1426384c906da 0x34ae26484b301da 0x34d626384c9146d 0x14f269bc72d07a1)) (q (w 0x34d46974d398cce 0x1324695888f05f6 0x34ee3968c049a57 0x34f637b878b0acd) (w 0x21dc17a8d351a61 0x5240a24d2b9a56 0x34c626484b301da 0x14f269ac1cb1a71))))) (q (q (q (q (w 0x35060df8d3f8cc6 0x26ba6a1c4c70992 0x1fac18a845b0682 0xc404788a70322) (w 0x44c1b38173164a 0x266c249403189ae 0x1fac15383530e1a 0xdac26b80310376)) (q (w 0x6c430188cb06ce 0x25142868bbe8063 0x23c5178876935f 0x6bc39c87eb058a) (w 0x251431689af0fae 0xc444786031196 0x34c44058d431166 0x3b41b286071156))) (q (q (w 0xdb41b584b3024e 0x34ac26384c902ea 0x35160498a5e8063 0x3b40d28365028a) (w 0x26bc30188ca9a8f 0x5d425981271a8e 0xc442e8d2b0992 0x34c46a1880a8063)) (q (w 0x552018c0311166 0x135c5ec49af8d4a 0xd9c1b483d09a57 0x14544aa84aa9a63) (w 0x4d46a1c36b06d2 0x352607583649a8f 0x22aa6a3cd47115d 0x266c6958d4b8c0e)))) (q (q (q (w 0xdac1b489610eb2 0xc445786031196 0xda45448d2a8eb3 0x6fc29e4a8986d6) (w 0x13243ac88b31a9b 0xc46a3880b098e 0x6c409e819e8eb3 0x298428387610d66)) (q (w 0x2a24465865b111e 0xda43ac86631166 0x22ac457817506d6 0x3522018c0310c0e) (w 0x298c3da465b8236 0x78c42e47598c3a 0x24dc1b1855705ee 0x18742d887b7056e))) (q (q (w 0x22dc1b683670c96 0xcfc61e88311182 0x183c43b81bd02f6 0xd2c26388cb0c16) (w 0x155e4db8d2a856f 0x26de30e8d330f6d 0x2986162836d06d6 0x1854531c5571155)) (q (w 0xade15b8a6110ee 0x347c544c7a916d9 0x14f268fc36d06d6 0x19a40e584c70992) (w 0xc446382b71166 0x344668888ae856f 0x14e2699cd1b0441 0x71468f4d4788e6)))))) (q (q (q (q (q (w 0xe3424e4d1f858a 0x347c43b4d498242 0x231c26384c91a66 0x347e15b880b0062) (w 0x1f04359812f1a51 0x22cc0d581750c3a 0x231c15b880b1a3e 0x154445b42b78062)) (q (w 0xdb41b385b10b76 0x34a660e85509a3f 0x186a699c3151151 0xda44b04d299a52) (w 0x70c29d496186d6 0x197423c853e9a9f 0x354e09384b29aa3 0x348c3f682e3115e))) (q (q (w 0x183c43b84c9058a 0x355601888c71196 0x355e22684731995 0xc8412880bd18c1) (w 0x2f246068159033a 0x19d435286b306a2 0x18744e287c10e26 0x1c45f882f07de)) (q (w 0x14ea05ec12f0352 0x1efc55e81bf1aae 0x231c26384c90c3a 0x2f60ba80bc98c3) (w 0x35546308d599016 0xc446382b7111e 0x31860938d26856f 0x185443b8d5b8966)))) (q (q (q (w 0x24f44b04d5d8992 0x22bc6afc61d0f6a 0x155c4558d5d1ac3 0x231c6aa82b71166) (w 0x155445b40318062 0xbc40fa82de856f 0xdac1b487589aab 0x34c0bf80d68eb3)) (q (w 0x113405f87eb0132 0x18743df89a10a5a 0x1acc0d080b10532 0x6c4389835302ea) (w 0xc341658a88817f 0xa9c05b868f04a2 0x99c13f80bf10ba 0x1acc1a883530342))) (q (q (w 0x20bc1b583ef0e26 0x5d41b68007117e 0x1e2868b850362 0x2f3205bc88f1166) (w 0x2fe1b6836b061a 0xb1418f87a914b5 0x232a069c36d06d6 0x21dc30682c5136e)) (q (w 0x5fe1b6836b0c2a 0x1bc2186c44d0a75 0x2bc0be468f8a36 0x23041b28013015f) (w 0x1bc603383d082fb 0x1a3c0be80ed02d6 0x229c1b383691762 0x1efc33a895f157a))))) (q (q (q (q (w 0x6fc30e87c10f6a 0x2e1607889b894b7 0x22ac1b3836b14b6 0x118429d4a5b82fe) (w 0x44c0be4bb18a36 0x27120becbb106ca 0x35761538bcd835a 0x27c04d885d0fd6)) (q (w 0x5f407580ed02d6 0x350a075c1bf14b6 0xda4253417d827a 0xda437844a786d6) (w 0x30fc1e846f186ce 0x25844574a5b8c3a 0xc444780b701d6 0x8ac2ba40eb96be))) (q (q (w 0x7400983648457 0x33525afc46512c3 0x350e4558cd5899a 0x335666a84f11155) (w 0x155205bc0b701d6 0x22dc075c61f183a 0x358e0de816c983b 0x1bc44534d6581da)) (q (w 0x6bc22d87269acf 0x1fac45384f11166 0x5cc033808f012a 0xd9c6b28365037a) (w 0x2dc6a1865b099a 0x359639786f08e4f 0x35a61b683671521 0x35a26b5c6111a85)))) (q (q (q (w 0x21dc6b588b71a26 0xbdc42e8d430c2a 0x192a393c0b70e4e 0x35ae68f8d43867e) (w 0xbdc6b6c1bd02e5 0x35a41e8885d00ce 0xd9c1b48611116e 0x1efc55e87b7126e)) (q (w 0x35be30a88770cb6 0xbdc6b8c09f02dd 0xd946b480ed10ba 0x229c1c5838d116e) (w 0x127430a88771ade 0xe2e3db89370cb6 0xd940de809502e5 0x5b40b980ed1ace))) (q (q (w 0x359e09382e28cb7 0x35be1b683691759 0x22dc316860b1195 0x21741628d690e72) (w 0x196c17682f710ee 0x2af449b836d06d6 0x2dc3db81bd0f7e 0x266c1c588ab1732)) (q (w 0x2dc1b3836b0f6e 0x2d7a05bc61d0e4e 0xbac16f438b88da 0xd9c075465b83ea) (w 0x184c60e40eb86da 0x1c9e1b6836703b6 0x2d7e1d984731945 0x22ec45385871166))))))) (q (q (q (q (q (q (w 0x35bc60288af014e 0x24f45118abd1a16 0x217430f87b50f7e 0xd9419b82df05d6) (w 0x8ea5ccc36b06d2 0x7f415e82eb0b3a 0x288c6b78b7310ba 0x22dc1b4861f0f6a)) (q (w 0x30744d388ba983b 0x7f45b988ba983b 0xbac12182390b12 0xf4442e8067057a) (w 0x1efc5118abd180a 0xd9c1b4861f0f6a 0x30746884c05916e 0x2e640768c05114e))) (q (q (w 0x2dc40587270c26 0x4444dc88aa8e4f 0xd9c1b5872701e2 0x1c9e3068d1c8223) (w 0xdb430d87b70e72 0x202c68b88ab06d6 0x44443b82c5016e 0x26e649e8d0a8223)) (q (w 0x16fc5cccca31949 0x26da602ccfd08e6 0xdb41b58877058a 0x232c05b8d58936f) (w 0x4463078111111e 0x18743e086751179 0x329643b8c1d858a 0x2de05b880b0222)))) (q (q (q (w 0x22ac68b860f10ed 0x2e02088c60d1016 0xd445f580bf04ce 0x347630188c69a23) (w 0x119c2a04d59816e 0x35d634287829ae7 0x110c25a4d7785b6 0x72c0b64d798966)) (q (w 0x4bc3b585289af7 0x5f44574d7d836e 0x35fe16288bc82fb 0x36066bf87390de5) (w 0x1d846c1c67512b5 0x361628a87618956 0x223c6c3c62d01a5 0x362e3e88a509b13))) (q (q (w 0x19fa6c6c2bf01b1 0x181c4634d8f863e 0x32641a84d91816e 0x22cc56b8d2a9b27) (w 0xd4a56bc8ab1196 0x8145474d95854e 0x35646c88ad69b2f 0xe2e460838a95af)) (q (w 0x18aa6c8c60910ed 0x24ba6ccc2fb0cce 0xdac280862d19ca 0x1ce2672c2c506da) (w 0x339443b4d9b858a 0x60c29c4d9d8c12 0xe2c6ce86630a82 0x367e0d483528307))))) (q (q (q (q (w 0x60a255c1350955 0x2b5c05b88c70062 0x12aa018cd591196 0x35fa05bc36b06d2) (w 0xb146c041838cea 0x12ae316836d06d6 0x180256bc1c50a7d 0x18b41b6836b058a)) (q (w 0x35a40f18d769ab3 0x35bc1028c669ad3 0x12bc03084b298cf 0xc44658d9d00c3) (w 0x35bc2c288ba9aef 0x367627a853c9b03 0x12c26b4c0fd1ad1 0x180c6bb43bb8776))) (q (q (w 0x368618f893a9aef 0xade0ed81f5056d 0x22da358c6b10df1 0x181c30288ab1ad2) (w 0x19c15f823c9ad3 0x15e402f84b49b47 0x18145ae8a009b4b 0x342c583b70c0e)) (q (w 0x356454e89629b4f 0x180c43b88ab1196 0x22bc1b486090c0e 0x3f424b49639aee) (w 0x35de1b3836b1ab3 0x626d4c5010a71 0x150c264844108da 0x6fc0b94dab8a7a)))) (q (q (q (w 0x36be03d81589b5b 0x231a6d8c20514f1 0x1aba6d9c9630eb2 0x1434357c19f12f2) (w 0x17e46924db58356 0x202c0ba8db49a4b 0x202c0978963118e 0x1e00388c69b6b)) (q (w 0xd9c1b58b8502d5 0xdac1628a88970b 0x4746b14a8986da 0x21dc531811d85da) (w 0x30ec465862d1512 0x50c4638007111e 0xc46d98db5115e 0x1c9c544400792c6))) (q (q (w 0x4760a1811d10ee 0x34ac2668d6b1195 0x1edc4cd893717b2 0x47608e88ab0c3a) (w 0xc02393c61510ed 0x6045c2816d0112 0x125c07880310686 0x231c30e87b71336)) (q (w 0x298e1b5836712c6 0x50c5318d1f0c95 0x2f6426689370062 0x231c30e87b71336) (w 0x22ac2ab88cb12c6 0x231c018811d02fe 0x22ba003c00712c6 0x258c46380070eb2)))))) (q (q (q (q (q (w 0x4bc0d586ae800f 0x1c286880b02ea 0xd4a003c963118e 0x47645f882f1a22) (w 0x4464b18111118d 0x5fe0cf86b105c5 0x192a357c65d1b55 0x13dc35744238846)) (q (w 0xc408888c1037e 0x21da088c0071166 0x5ac2588ce5022a 0x1abe0458143076a) (w 0x3582358c1171155 0x2f440581bf0d5e 0x22cc08888c71196 0x1abe0188963000e))) (q (q (w 0x22bc30e8b59094d 0x1ac23acc1270286 0x2af4378816b170a 0x1bc63ac861d0f7e) (w 0x1bc23acc46d0a75 0x229c05e880b037e 0x232c00388b30d5e 0xc44b188c70222)) (q (w 0x3c424b86b0817b 0x1abe1b3836b02d6 0x49c0a184a7115d 0x1ed44cd893d0d5e) (w 0x35940e5861f0f6e 0x22c51789b6894f 0x12c2253c4a7114e 0x11a429d46af9882)))) (q (q (q (w 0x185425588768d63 0x11a41c383e08de3 0x1bc468d88aa94c7 0x223c253880b1196) (w 0x22cc08888cb017a 0xc44b188c7000e 0xc603d8c2a800f 0x2f60e283370319)) (q (w 0xd42088c12f1a19 0x1bc618a84a78352 0x133407880bd10ed 0xdac66084971aee) (w 0x271205ec8ab06ce 0x258e44787eb054e 0x140432e8b5b1195 0xe2a544c53b0a86))) (q (q (w 0x6fc2a1438b8032 0x32ec05f8d0e96b3 0x70c3f5812f094e 0x1acc4cd80bd111e) (w 0x1f043db87130d4a 0x1c1fa8009117e 0x2630e848b034a 0x187c3e0812f135d)) (q (w 0x1fac0e48a88817b 0x1fc03e844d1016 0x2fe4538d311996 0x258a1facc491add) (w 0x21740d281cb0392 0x26f400c49639512 0xc2413149af92ce 0x1ad415a82af0cee))))) (q (q (q (q (w 0x171414281ed0bda 0x158c2b385b104da 0x24dc51185550aa2 0x167430c87b70f6a) (w 0x31cc45d83f510ba 0x20c41b48d5f115e 0xc45f882f1182 0x11cc167836d06ce)) (q (w 0x185400488aa937b 0x11cc544809f1016 0x2630988b7137a 0x342c09389a7115d) (w 0x202c352893d02b2 0x258c45d87c10f6a 0x2442e83f50c3e 0xdac1b489bd00ce))) (q (q (w 0x2a240d28613116e 0x6fc405400988e6 0x1aec3a2845f00f6 0xfb628f83ed07de) (w 0x2a241f680bf03d9 0x332c1e8826d089a 0x24dc55e85550aa2 0x229c30c87b70f7e)) (q (w 0xda430988b70012 0xb3c1b683670006 0x644b0400399aa 0x1194460838a8013) (w 0x264608008817f 0xe2e28d81430775 0x50c1da8a63135d 0x49c0b543bb8116)))) (q (q (q (w 0xfbe18a818c87db 0x5aa1fac5190995 0x13d4544474580ce 0x355c544496188da) (w 0x2af466084cd037e 0x202c3db87bf1336 0x22ac43b8d170c3a 0x146c00449638006)) (q (w 0x349439c49af8a32 0x202c45e812f0de6 0x26f61b6836b037e 0x140428c84a3115d) (w 0x18743da84cb127a 0x2fc003836b06d2 0x26f44b084f11512 0x258c0018877058a))) (q (q (w 0x258604f83e68007 0xf823b0c13d0ec1 0x72c2a04963812a 0x13d43318b58937b) (w 0x2a260018d1c94c7 0x202c54484ab1195 0x12ae00188c714c6 0x3642531c4f50a71)) (q (w 0x12ae00188c70956 0x2a260df81c505fd 0x19525c2c13512b1 0x1f6427385390a02) (w 0x173c004862d0e76 0x232c55a82c50b8a 0x1824301860510ee 0xdb41b588c10b0a)))))))) (q (q (q (q (q (q (q (w 0xdac1b487608013 0x26bc457873b8a02 0x4d433780b68ec3 0xbd442e880b040a) (w 0x22bc3b0887705e6 0x202a05bc501135e 0xbcc17a885d18ce 0x13bc6c388ca8cdf)) (q (w 0xc7c4654761899a 0x1d5434282d90c06 0x1d8445580fd0932 0x202c54482f9111e) (w 0xc463836706d6 0x6fc43b82c5099a 0x2dc29c85410cde 0x231c25580091176))) (q (q (w 0x2a446c840b78006 0x35bc337c787126e 0x16442cd88b710ba 0x2445d80b70c56) (w 0xc463836d06ce 0x139c26540098956 0x231c3318008816f 0x44469f40098006)) (q (w 0x1cc43528003118e 0xd9c004844d079a 0x446273807f06d2 0x139c0018d41118d) (w 0x11cc45381111016 0x44600480bf0012 0x44608889af02f9 0x5f6179873b10ed)))) (q (q (q (w 0x5f4255c59b0c55 0x5f64d78533115e 0x231c0be8007016d 0x44442e80090006) (w 0x1c3a001c009017e 0xa05bc3cf14da 0xb5a001c00908da 0x19d46434009863e)) (q (w 0xecc6d28c9c817f 0x4540b641118b16 0xf3e4c5865282fb 0x34e31684d701a5) (w 0x22ca299c6651b11 0x180c465800301a6 0x2172069c60910ee 0xbec17c880b1ad2))) (q (q (w 0x14cc31580d3111e 0x22cc30188cb09ae 0x21dc16285990006 0x3602069cd4b0c12) (w 0x166c42e836d0cde 0x19be1b38591116e 0x21dc29984d71a95 0x232c00188b30c12)) (q (w 0x282454845338cae 0x181446588b71a56 0x217430388ab0c06 0x18ac17a82fd10ee) (w 0xdb41b3866f0a66 0x2562299c0031166 0x2b406c466f8cea 0x34ec3a8473b88e2))))) (q (q (q (q (w 0x181c4558d911aee 0x34c45385331016 0x22ee6bb8d908ec3 0x223c33282f906c5) (w 0xc540ad81a5036e 0x1a14352893b01fa 0x116c3f582bf0eaa 0x22ec3a8872d079a)) (q (w 0x14cc40586071156 0x34c453836906ce 0x1d8442e80031166 0xadc12143cd9b22) (w 0x166c1b6836705e6 0x19c45d87510f02 0xade03d87eb057e 0x76c11e81fd05c1))) (q (q (w 0xadc43b82c50d02 0x19c03d87eb057e 0x1d5433a8685079a 0x166c30388ab1176) (w 0x14cc405876110ba 0x231a069c0d3114e 0x231a15bc0d31a2e 0x4721e6c0d31a36)) (q (w 0x1ed4389867512be 0x47630e87c10f6e 0xc4598557036e 0xade15b80d3118e) (w 0x88415b83cd111d 0x34c30e88c6856f 0x22fc4178bf0879b 0x231c15b8ca48a67)))) (q (q (q (w 0x8642d042b781a6 0x34c53088c68ec3 0x13ee39384fb1196 0x22aa393c3bf095d) (w 0xdac26684fb1a2a 0x13ee06988c706ce 0x1fae0de81150319 0x231c00185571165)) (q (w 0x26dc465822101a6 0x88606988c71196 0x16c41b683671929 0x155c3db83cc8aaf) (w 0x155e3068220879b 0x22a424b82d501d5 0x18743db81b11336 0xd9c1b585571156))) (q (q (w 0x34c46380031166 0x223c61e8d428007 0x88431c84fb0006 0x69408e4003879a) (w 0x1c1a18115031a 0x18e427d82b71016 0x231c00188770442 0x1fac44740d381a6)) (q (w 0x202c003834301a6 0x21dc11084fb056e 0x88430588b70006 0x1e1fe8c6e8007) (w 0xfa2069c4730a75 0x22c0b840eb88e6 0x8860df816c823b 0x147215bc65d13bd)))))) (q (q (q (q (q (w 0x27c1f443cd898a 0x1ed44af8a7a89f7 0x3ba2abc62d0c32 0xc7c1a8417982f2) (w 0x328c213839c8fd7 0x743bc480b87be 0x20be47580190026 0x290c52b852314f1)) (q (w 0x16c13a488f8c5a 0x9d61ef83e9088a 0x22ae20c84b907ed 0x22ee19f865f0c95) (w 0x22fe07b80ff0cf5 0x1eaa4c5c4d70681 0x20740098019003a 0xfd627283f4935f))) (q (q (w 0x1904015867b1155 0x26de16b864305b2 0x14b2504c3230c85 0xd1a530c45b035e) (w 0xeb21a3c25304b6 0x74c0044a898866 0x2a744984009839e 0x1e742e64bd98df2)) (q (w 0x30ee62f815497e3 0x155261ec4cd16ad 0x7540e78c4986f2 0x186c623856498bf) (w 0x1874614815a988f 0x319e0d488a89853 0x31be23c81c901ad 0x56a5fbc40f17ed)))) (q (q (q (w 0x348c1704c8780f2 0x21440e981d1192b 0x187c69082e4994b 0x4f40e981d11983) (w 0x2a7c25241d390a2 0x332e20b83ca953f 0x12225ddcbbb0f05 0x29dc3274cd58e02)) (q (w 0xd860e5836099cb 0x1932686c6630c55 0x3292687c62d0a0e 0x135c4ae4d118c12) (w 0xaf42c4824092bb 0x20e43038ca49a2b 0x34440048826994b 0x2c560d58b149a2f))) (q (q (w 0x149a652ca691949 0x180c0e94d1b8a0e 0x1b920e9cca510aa 0x181c41c4ab39566) (w 0x15be078856e994b 0x5aa4d2c9a50de5 0x11042a14d1d813e 0x138620884e08883)) (q (w 0x345a68fc44d0a59 0x166441a8c5f1aea 0x181442286071072 0x150a691c60310aa) (w 0x11cc529ccfd14a6 0x16c44208c5f106a 0x294432084cd09ae 0x1a143c0870d0fa2))))) (q (q (q (q (w 0x20e400486eb1406 0xc7c30288450c0e 0x18b46918d11104e 0x345a004c60310aa) (w 0x135c32187d10d0a 0x18b400486631082 0x180c41c8855063e 0x2668888270c0e)) (q (w 0x223a41cc675151d 0x166c4c34841863e 0x2441588558cca 0x2466f882a911f) (w 0x19c1cf83e4930f 0x1554112856706e6 0x317c41a81111092 0x1b2c3c08605108a))) (q (q (w 0x1a0437286eb1446 0x7444c382fb1002 0x74c41e81d5039e 0x223c41180091056) (w 0x317a004cd11104e 0x166442288351776 0x2665280090b22 0x73e30d8d21151d)) (q (w 0x2e720e9c09302e5 0x5044d341d5862a 0x21440e881ce9003 0x2668888270012) (w 0x7462df846d0be5 0x1502211c4f30845 0x281a411c1c908f2 0x18445e34827867e)))) (q (q (q (w 0x17a2415c191093a 0xc541b148358b62 0x20aa422c299107b 0xdb42a34849862a) (w 0xdb61b687348a8f 0x22aa39ac65f104d 0x136c60948278b4a 0x223e00a8cf490a3)) (q (w 0x32a2455c1ad1975 0x99434b49878362 0x2e7632e8c048d2f 0x24ca5ddc411184d) (w 0xf4500493389b6 0x2344644bc787ca 0x78c4e7408d90e2 0x22fc5c38492980b))) (q (q (w 0x1154227806f13e6 0x2407f83cb07a2 0x133c26a83f6970f 0x309e2a28a909827) (w 0x2418d832317e5 0x1fbc53e880e98bf 0x29f66898c268fdf 0x1f5456881d5155d)) (q (w 0x187c3db899b126e 0x187c55187b683ab 0x32a61028838994b 0x81460c89d50445) (w 0x305c06e867893ab 0xb6c2aa82e5005a 0x1b145018937127e 0x151400182c50d8e))))))) (q (q (q (q (q (q (w 0x3066004820503c6 0xe0c31784810e79 0xf1420b8bfb0cf2 0x15542a988b1004e) (w 0x88c0248ca90f06 0x1c6c3c88c19044a 0x2f5400186d50cee 0x27542a282050ace)) (q (w 0x2ce42d381e3058a 0x121c39e471b8012 0x27cc39e44878c6e 0x2f8c38c86310706) (w 0x22c600484170e6e 0x1cf4336847f0e2d 0x1c6c4588637090e 0x154c1e2841704d2))) (q (q (w 0xc65487830aaa 0x88c59c85a717aa 0x8142b382250092 0xb6a1e2c0090a8a) (w 0x1ac112448783d6 0x35d42aa4207840e 0x2544498463785b6 0x14cc36f471782aa)) (q (w 0xb82299c0090552 0x2a342b246df8616 0x303a39ec2810e37 0x3745ff48b1921e) (w 0x2546004815b02b2 0x13c44eac1c50a85 0x14ba546c66908e6 0x124a5fdc61919ba)))) (q (q (q (w 0x251c4cd84db15ba 0x19b43498100981f 0x9940f84c198012 0x504084816c9977) (w 0x337e0e5817299bb 0x28ea67ac1bd1a31 0x24f44af813d0a2a 0x186468bc7b51a23)) (q (w 0x154413685b89a47 0x2102695c5fb0aaa 0x7400f4841858a 0x34c63fd80190026) (w 0x1eca220c4410a79 0x1edc34287b3926e 0x122269dc61f0f82 0x6cc6664d41897e))) (q (q (w 0xb1464c834e999b 0x15c02d84b09933 0x352e1d98b3280af 0x27a26abcd250c9d) (w 0x143e004850f0a26 0x144e30e8adf0f7d 0x2b7e23784670025 0x14a26afc1a902b1)) (q (w 0x2cf26b0c52d0822 0x241644b3d8012 0x1bee00486fa8593 0x2a336c0090cd9) (w 0x24338400b8012 0x27ce00489f28ce3 0x1d4a33dc0090cf5 0x2433c47538012))))) (q (q (q (q (w 0x1b5600486d48cf3 0x1b4a36bc0090dad 0x2433b46d38012 0x94600482508cef) (w 0x316a610c0091841 0x244f44c5b8012 0x314e0048c5293d3 0x2e025f9c00917e5)) (q (w 0x243e44b818012 0x30e60048c388f93 0x2ffa5d2c0091749 0x2453f4bff8012) (w 0x2aee0048aba94ff 0x26da663c009198d 0x2445f49b78012 0x22fe22685f28013))) (q (q (w 0x358e08381131191 0x143451381b11491 0x19e4360820e9acb 0x67c02581a08d83) (w 0x138407b800902ee 0xfdc37e86ab0ec6 0x14a42968d61086e 0x268438586ad0b4e)) (q (w 0x19e436a404b8e22 0x17343a9879e89c3 0xd44001804a8e23 0x289432886351aca) (w 0x143432981b1125e 0x23cc0f188648097 0x237c22d87fe9acb 0x35ae00483f69ad3)))) (q (q (q (w 0x1f7a6b7c1f90bd9 0x12e0d8804b18ae 0x214344c66d0d11 0x1b543538bec810b) (w 0x1eb2353c6790ea6 0x241400e80130032 0x315e33d83f697db 0xd7a59dc32d1675)) (q (w 0x3394547435f8382 0xb6a6bac20b0b92 0x36061628d7783c6 0x361e12080350475) (w 0x5aa6c4c1cb0a85 0x13726c8c14300ae 0x2a3a26ec6fd0ec6 0x134c4f48d05050a))) (q (q (w 0x1d8e191831b09b6 0x369610983bd0af1 0x17326d5c0dd1831 0xdd462b4db38502) (w 0xe3408d849c98af 0x36de2fe8a909b6b 0x13dc3254db985b6 0x1a144cd8acc9b77)) (q (w 0x17a2566c7c10f6e 0x36f62d685af08e6 0x36fe130825d0691 0x1fea6e0c1fd0af5) (w 0x13c429e4dc38582 0x371e2ad890e9b8b 0x8aa6e4c1e30451 0x15ca115c5af0466)))))) (q (q (q (q (q (w 0x8ce2d7857500c6 0x1f02674c03319d1 0x247a514c61b1452 0x81464a4dcb8c3e) (w 0x18344914dcd858a 0x3746083816c9b9f 0x3a60b880e902e5 0xb6a4d2c9a505c5)) (q (w 0x1b9e16282050dce 0x2bd26e9cb3d0c9d 0x144459e4dd5840a 0x89a6ebc64f125e) (w 0x1f043398dd9840a 0x3f40ab4ddb8c3e 0x377e03e8dd89bbb 0x135c6f0c50d0a4d))) (q (q (w 0x17a46de844d17da 0x10141ff85af0b26 0x236a6dec5ad0812 0x19cc4d08dbd1bbe) (w 0x36f630d87c10f7e 0xb542ad83730935 0x2d5c102822303b6 0x1edc26b86731336)) (q (w 0x179430d8bed0f82 0x23ac4918dbd0cd2 0x184c308860b1112 0xb046988605123e) (w 0x102420283ff0532 0x1c226dec86f0b5a 0x377e07481710286 0x1c9a6decdbd121d)))) (q (q (q (w 0x24fc6cb4de380c2 0x81417346c58d8a 0x19c6ec4de5824e 0x19cc14c89f510de) (w 0x18643e086751bca 0x32a44444de790de 0x26bc30d80a70f82 0x102443785491bce)) (q (w 0x379e6de83ff080a 0x37a643780791b85 0x46444481e30dcd 0x72c0b98ddf01e2) (w 0xa640338de9103a 0x24146ed8dbd10de 0x315443782991bce 0x1b9e1ff84050812))) (q (q (w 0x21bc14c8de91bb5 0x8140f18a289bb7 0x376c40e82ed1112 0x21bc6de82990dce) (w 0x28a618d86d48dcf 0x78c65686c510dd 0x22244378dbd0532 0x1b9e373891f0c12)) (q (w 0x186c3e086751479 0x182448f86e7040a 0x46c66f46e790de 0x814362822299bf) (w 0x1b9c4448ddb83c6 0x1b9e4378dbd0532 0xb726dec0f11121 0xaf43734ddf805e))))) (q (q (q (q (w 0x379e55b862a8dcf 0x37a63738585122d 0x85448286671bcd 0x16bc6f485750466) (w 0x23e26f3c6e7122e 0x245c5f78de99a46 0x379c48f85af0dce 0x37b61cf85769bd7)) (q (w 0x1fea6f7c5af0ae5 0xf4c437807b0576 0x31943e04df19592 0x245c2bb81fd0c3e) (w 0x379c48f85af0dce 0xffc2028409135e 0x37c422685e898cb 0x16b430f87bf157a))) (q (q (w 0x379c48f88db0b5e 0x26bc6f58c65073e 0x31961ff84050812 0x22226f5c1fd15e9) (w 0x116c6e14df1814e 0x18544444dc391b6 0x8a41bc81e311d6 0x21bc458807b13ca)) (q (w 0xb0415e857d1a62 0x1f04339829911b6 0x245c30f87bf157a 0x379c48f8c650dce) (w 0xffc2028409135e 0x31941d98de898cb 0x245c6f3891f073e 0x37ac2bd4c658dce)))) (q (q (q (w 0x187c3e086750b5e 0x379c48f86e7122e 0x56403d8d309bd3 0x10141ff81a5039a) (w 0x31946f44deb8812 0xffc2028409135e 0x37a61cf857a98cb 0x31926f9c12f02ad)) (q (w 0x7f42ba4c658bca 0x21bc03f8df5844e 0x18843e08673057a 0x379c48f85af0532) (w 0xffc2028409135e 0x37de63286e7122e 0x2a526fcc1e31111 0x344447c42338466))) (q (q (w 0x31946fb88db17de 0x2db437389170b5e 0x2fb2632cde7123e 0x247c2c28d99042a) (w 0x10141ff85af0c3a 0x319437389170812 0x37de30789229bcf 0x236c458807d1b91)) (q (w 0x10141ff85870afa 0x1f46fa4dfb8812 0x21bc1608d310532 0x10243738917057a) (w 0x37d62d783ff080a 0x236c5f78d1711f1 0x1f0433985af1bea 0x37d637389171bce)))))))))) (q (q (q (q (w 0x34c26fec0dd05c5 0xffc14c82c11bf6 0x1b9c48b8409080a 0x1f043398df510de) (w 0x4e42524df59bce 0x129615e8df48273 0x37d608481190e11 0x345e47c8d171bcd)) (q (w 0x33741b8833719d1 0xbb468b884f0396 0x33a663284a51112 0xde46ffc613121d) (w 0x33a44828dc30796 0x2af42528889073e 0xecc46d8de70f7e 0x33a637389171a2e))) (q (q (w 0x33a46e1c61511d5 0x2032674c4a51112 0xef468b480d824e 0x33a6373891719d2) (w 0x222268bc379121d 0x380663284a5022a 0x38040b4835705bd 0x164437822303b6)) (q (w 0x7f41178a9500be 0xbb4339857b0ae6 0x12946f388890f82 0x319414c825d0b5e) (w 0xd5e67486e7122e 0x9742d782330ae9 0xdcc1bc8dc68467 0x2c2c25444a58b5a)))) (q (q (q (w 0x1c4c53544a98a0e 0x1b9e14c86210f82 0x5ac089810706e1 0x6a44e24c658376) (w 0xd5c450829919d3 0x379e18f8dce9b8f 0x248a06fc0df0dc1 0x38063ea81d5063e)) (q (w 0x6ec701c11502d5 0x9741ab82570586 0x88c02f81e31112 0x20742bd81fd152a) (w 0xa642d7806700fe 0x1f04339858711b6 0x243c2c2891f0c36 0x21bc12e82330afa))) (q (q (w 0x17c6e0822680bf 0x1f0433982990b5e 0x21bc2c2891f0c36 0x36ac5c8405f8466) (w 0x19d446084971832 0x1bc03b89e50f82 0x1efc55e837907a2 0x21bc30d87b71336)) (w 0x161448f805f073e 0x161c46d857d121e 0x778466 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(3,15034212557),(4,15089819494550180372486),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(24,4464440846204373483537),(25,846777897163235461),(28,564567155771016743521914978452),(37,53330676514869),(43,122060220211335),(47,1058472919314079912),(48,14899929223),(59,71032915095351016553070644),(66,178283314408939000453610389508),(70,74960817064825511073480744),(72,7674750854956036792453),(83,1026920227352682521),(87,66498963782546636447826053),(91,11843170023428594368520),(94,66522601168916),(95,20871757918),(105,1013431976714641568),(111,8376944684264916475840321707745299),(116,828750302635253896),(117,1044958822098567304),(130,14094897806459651350560),(136,1121523315238314152),(142,7416419867933875028103),(145,210027525890142),(156,1540282755446358035),(188,120406590783635),(190,828761847977156758),(191,423365854911217686),(193,29058572313),(195,66800826099900788803485832),(231,8120606758),(232,9445872504003465158832),(233,6789163015433339699333),(234,42540427614359049825862208332602187817),(246,10773132750418941878276),(247,10773348923201055662084),(248,10773348927599370608644),(251,1026919682631073957),(252,131407076245678),(253,1026919682631049348),(259,10920936384940078211079),(263,10847144907794660253702),(266,1121527164670107745),(267,126455515504774),(272,1013411081497002132),(277,1058472917904728229),(281,129208187412648),(293,1333122117302255624),(295,1400652473018236948),(296,1769972931565568044),(312,1153052362061512877),(314,72241878047169870420320452),(315,292760366608547862),(321,170427658133519),(323,15680227885003563122702),(327,9445602263833211363488),(347,1139536614907412668),(356,51177427936563469212387987541813526534),(390,1013431976714305617),(391,15975429839976319565850),(392,12819341479),(393,9298023808193998979227),(402,14314961665113761153068),(405,8633945525140149616802),(406,1053948428361777314),(407,9335106449725394895010),(408,1053946228801650850),(412,108312969494662),(413,1531291498975887380),(416,15385147558010427047996),(418,1139539361270186146),(419,1135012671898681519),(427,15772164273),(431,9445602264933595480209),(432,77379554359468630516039833),(434,80273342496835),(438,224307217989731),(439,887298196832829572),(440,896305396087570564),(449,11953868503918762827780),(452,8560226111637156855941),(453,1013428127551135879),(458,1026937276964864197),(459,954875284611965060),(460,1026932878649892996),(461,1026937276696404100),(462,1026937276964839556),(468,1612345298024783879),(469,12027664488512367419398),(470,12027736546106405347334),(471,12027736550504854511622),(477,70730610069669692843434119),(479,1035941177416278150),(480,112163407962244),(482,7261835529744121292993717613133828),(486,123160269398222),(487,495449291633590304),(497,8560194582591139094664),(502,720660062952030231),(503,990879889287708733),(506,1139534415481462938),(507,15053020595190753755202),(509,923326993851793540),(512,932334193106534532),(515,986377388634980484),(517,119860593524899),(529,9445872500153832145056),(544,1153045214430617760),(579,11363649242107861958661),(580,14757800630218742456338),(582,126035018141782973071532082),(594,8671014639922697543749),(595,175926223011865),(596,53332152991766),(597,140754199969961),(622,262472305979671137239970709570),(624,262463237744553761983627837444),(637,8560226109437798326425),(638,1139547059999326328),(642,1585320401255964704),(647,262472003526792244406432153644),(649,544979540276461636),(665,1176501089039917271056484411686916),(675,222108194734179),(683,8389599319),(694,1076488417469587590),(695,120960573808661),(703,1121527164602982497),(731,1639370194458083372),(732,1639378441399271468),(737,1135037413527748780),(742,1648378493358686254),(745,131407076188334),(752,1157562005511995444),(768,1927607717301207090),(785,544961945942671368),(795,30528992813381748808515604),(802,1711436585126035516),(803,309521885785499986357414895657),(813,8449478083853298245780),(822,1751936540138848260),(823,29058572310),(824,1769950938648330244),(825,3547433),(826,3547447),(827,1751958533056086060),(828,1823994134176776196),(829,1842008532686258180),(830,3449113),(831,563000535318757408),(832,1387155418031357977),(833,2810165),(834,3547445),(835,227052506890262),(836,1193490186344906756),(838,940911809669570440879653470300),(839,8302025743298712887456),(840,3547409),(842,3252501),(843,14021128846212858257453),(844,3318037),(847,2629913),(849,3514649),(850,3547417),(851,3189150858733708117910822758813858586238697476),(852,3318043),(853,3350811),(854,3383583),(855,968382781603160185),(856,8302034753246612496544),(857,3547423),(859,3219749),(860,3252517),(862,3350821),(864,252559716987521837668862312452),(865,3350823),(866,163284389371945),(868,2398292924906894262280),(869,3481897),(870,29058547750),(871,15237560077027937501210),(872,15385134029617613914138),(873,1783483730447679532),(874,1819512527466643500),(875,1842030525603495980),(876,15495814494059871223834),(879,170428396429350),(880,1022576255403432186992226877477),(881,3350833),(883,97314900025409),(884,4612100396326377136148),(887,1535774205734584345),(888,175934544551961),(890,1153058409375146137),(893,2150190453584585897409895756611588),(894,14352044320389790793794),(895,14499618272979467206722),(896,14794766178158820032578),(897,14942340130748496445506),(899,3350845),(900,129202415255684),(904,274853519207743932435632537604),(905,3547457),(906,114861087508179586625601596),(907,28412966877236173258014740),(908,3252549),(909,1612459098283761702),(910,10551960975468025610262),(912,3252551),(913,3318087),(915,8486502191234996043910),(917,107598124629404383504146473),(918,3481929),(919,2695289),(921,14647120165776485146642),(922,16980222145),(923,14610298737421724516418),(924,1878068121400131634),(925,923334691372802184),(926,13209264929288661360678),(927,12433582936723997425730),(930,720660063086346249),(931,122060220710935),(932,80273342496875),(934,7674606730971398152334),(935,1261096416483418132),(937,1787965337157812228),(939,20804984870),(940,1013431976714674336),(941,563003285574426694),(942,31133566520765789206003734),(943,7416419872882147139732),(944,9150634525732254580777),(945,51510120437479476006584577754678140981),(948,756685010740740136),(949,23690199062),(951,11806208974137992675345),(952,136901277941812),(953,1026900988382969956),(955,900800198816596040),(956,954843394345042004),(958,15385071001765033975876),(959,3449189),(960,3481957),(962,3800484181232660586504),(964,3449191),(965,3481959),(969,864771401797632064),(973,1134987379439861884),(976,963850593599782998),(977,1819515279198765102),(979,1035908187637710950),(980,1860053722890649650),(981,684627416702812184),(982,1008886589873487968),(983,810728206269186100),(984,1387163114612752404),(985,126041880375618785197236244),(988,3121529),(989,544971293066657824),(993,107605761594952351419375652),(994,107605761594952351419375657),(996,119996218156275477900427289),(997,1040455222470844551),(1001,3137845),(1002,15385039458423552778281),(1009,1117012568181407864),(1013,1441220604597805088),(1014,20804460594),(1015,900803498021822473),(1024,1040449724912705683),(1029,71637415128354257066598598),(1030,29059375154),(1041,1153045214564393105),(1043,15053034108739421585474),(1045,8117526769116613181588),(1047,981901280825409620),(1049,25703104534),(1050,1153052362061512813),(1052,29058572326),(1054,9445602261634255159357),(1056,563003284097769510),(1058,9445602261633180606513),(1060,8117526769114734035005),(1064,1878069770868924493),(1066,16711688361),(1071,8389320757),(1084,544968543817842708),(1095,1035946125218201747),(1096,66524480446484),(1108,66524816048160),(1109,175926222905361),(1110,1013420430365892744),(1112,1026940575633997924),(1114,1153045214564942031),(1116,51682885672982),(1117,139104060408001),(1118,20804157465),(1119,1153051262549622865),(1121,25637544058),(1122,14430027799),(1124,1116972980930379896),(1126,15385147566807594008612),(1171,12618036868861838114889),(1172,1265564827913945120),(1173,29319919527889374464344072),(1174,846777897163497605),(1175,25636610142),(1176,1540282755446382614),(1177,14021056788617746849869),(1178,25636356179),(1179,3416421),(1180,136897519493157),(1181,1387155418501259289),(1182,3383639),(1183,3383607),(1184,2547993),(1185,382835107532316694),(1186,25636610145),(1187,3416445),(1188,37783433305411993916112928),(1189,923346238124015764),(1190,421967749281312230811522458248172875595780),(1191,3210116313278843133972),(1192,5679282685921314877181950060199942),(1193,210027525423126),(1194,23019110422),(1195,1540282755446104086),(1196,20804182038),(1197,20804460597),(1198,12544348973408069525524),(1199,3383679),(1200,8560226109437932544153),(1201,7674750867053080682629),(1202,712789),(1203,1013428127551529110),(1204,210014103691358),(1205,833250051756654632),(1206,23690330206),(1207,1067452076055625780),(1208,12147720312),(1209,833250047998459944),(1210,1612349146651205702),(1211,3137657),(1212,3448953),(1213,2891897),(1214,3468402264857574031380),(1215,14094924821460748582982),(1216,1715907196182986784),(1217,194071990485086),(1218,9445854489600122683432),(1219,60479649620016),(1220,13540387581146570522690),(1221,15385147560759206117436),(1222,833250051756556328),(1223,21542944862),(1224,3121461),(1225,1544791303614152742),(1226,2548021),(1227,1153058407294894249),(1228,1603336998251692068),(1229,3416405),(1230,1153045214095073440),(1231,1044962121573015718),(1232,3514721),(1233,2629941),(1234,238718270457430036),(1235,127008023060630),(1236,833231906056503320),(1237,210015110414430),(1238,25692699239112873404039188),(1239,981897982155882520),(1240,67076719509569),(1241,3407993),(1242,2531449),(1243,34714098371530974360876913147404806476809793323014),(1244,1860034480363323417),(1245,25636610158),(1246,9445746397715199697049),(1247,1153058407294869673),(1248,3137857),(1249,2629753),(1250,66524815949856),(1251,210560839188512),(1252,549499632041197600),(1253,2629943),(1254,136904298799288),(1255,66524010545172),(1256,990909029768831124),(1257,9445602263833815359648),(1258,1153045214430625985),(1259,1153045214430568608),(1260,169328347742228),(1261,16711122996),(1262,25636487219),(1263,1153060608197492924),(1264,139104864895060),(1265,16979525716),(1266,12101392913613734617113),(1267,16979230772),(1268,262470492037476332793191841836),(1269,109959216431156),(1270,7933005284632488460420),(1271,115464959982556156892053524),(1272,118210990096519),(1273,262468981064678267941168398340),(1274,869295893421146248),(1275,19647258394216945212899348),(1276,1603336997244919844),(1277,4612100396326712680473),(1278,563003286044246048),(1279,4612122919274464018464),(1280,70126110207819738898301060),(1281,3416373),(1282,1153060607593390268),(1283,140754468577468),(1284,14020088513049064284205),(1285,30528992889958886600376340),(1286,495447640419729440),(1287,3514709),(1288,6641553030194527731764),(1289,7822144650911939199040),(1290,7895931627206777421888),(1291,8560158546095726952584),(1292,88520954478656),(1293,1153060607593250925),(1294,3449209),(1295,1032498819066746063026261762116),(1296,1013394038865428616),(1297,3383655),(1298,25636380763),(1299,25636356147),(1300,122106119944511073196294188),(1301,9445872500154973159629),(1302,1531270607113969684),(1303,106115020038280),(1304,8781695137908314874032),(1305,9445804950007913750725),(1306,77379886544987041975279776),(1307,122060556427411),(1308,25637544030),(1309,1720563080452825110),(1310,20804460582),(1311,7416460413525734768776),(1312,9445872482560236716185),(1313,292766964483670048),(1314,563017031751532604),(1315,2398346974700297814048),(1316,2398346974700297781268),(1317,292766964684947476),(1318,7416311777694326096017),(1319,169882935853116),(1320,208915598639164),(1321,53174312712632994286043690602081034300),(1322,208915598770236),(1323,563000534983131174),(1324,27716984929),(1325,544975691784421384),(1326,7121289990348647751840),(1327,828750302635163781),(1328,1585320401457192977),(1329,1153045214564843725),(1330,274854729019115366590001463342),(1331,3449175),(1332,8389320789),(1333,175928370536496),(1334,3449161),(1335,114860497212369227316109332),(1336,29319919473868721944264712),(1337,8412616123095850721344),(1338,3449143),(1339,3137847),(1340,67076517937190),(1341,25636585559),(1342,4464575992129231691817),(1343,37480722140567033904218156),(1344,15200680126069894455316),(1345,37783433305410893599178784),(1346,169328817643556),(1347,10920657160112907026437),(1348,12027736547755672788998),(1349,175932665503792),(1350,123709353959617),(1351,20804182054),(1352,13134536697924198768681),(1353,23690428510),(1355,109413085282471),(1356,27918311521),(1357,68725987049552),(1358,3514711),(1359,3468379744108309430294),(1360,10920927384338698674214),(1361,15384967400829514850324),(1362,25637412989),(1363,208915598770268),(1364,68725986705446),(1365,25636380731),(1366,9297843613622644031512),(1367,13134568224770857803817),(1368,4612122914324849532953),(1369,20737073190),(1370,633901471222454571343560704204),(1371,101716705206406),(1372,4612235516959917572128),(1373,1787965337627713540),(1374,3514697),(1375,990895282450432021),(1376,68725986730022),(1377,14429184023),(1378,1603349094557589572),(1379,8412616116498780954676),(1380,12101424440460527869977),(1381,10330361346455935041553),(1382,13909259409475521249300),(1383,633901471222454571343560442028),(1384,12544240884268099321929),(1385,12101519022649973981192),(1386,66526963793945),(1387,9445746397716005126337),(1388,12101519022650443767878),(1389,2924873),(1390,14020088513049064480837),(1391,8634089656273022886021),(1392,3800484180132679155720),(1393,11363577184513824161817),(1394,46732801212441),(1395,14429634655),(1396,25636487251),(1397,227069955653670),(1398,53332018634777),(1399,8117414157133011886213),(1400,154485746171936),(1401,756683907134595081),(1402,20804059161),(1403,1400637077976154120),(1404,171154379704025096),(1405,27808430166941764950343700),(1406,12544222866021097775172),(1407,35736678244360),(1408,14508622639543973983731720),(1409,20892868616200),(1410,3210102802481169088534),(1411,2398292919958219440148),(1412,20805115926),(1413,188572754436118),(1414,88516390723609),(1415,170427859386390),(1416,1445673074249875464),(1417,10330505466592283009046),(1418,1585320401323089945),(1419,153933775577096),(1420,10330415389651463372805),(1421,10920927384338228887560),(1422,1711436584052031539),(1423,89464237222577360865640473),(1424,62870046267194771252543621),(1425,67076517961766),(1426,905324690909896837),(1427,10920801280799883444249),(1428,117661972824128),(1429,1013420430366113928),(1430,3121509),(1431,1607853794636169276),(1432,123709488226502),(1433,123709756727494),(1434,107606942186582415551791124),(1435,8302025731202809495692),(1436,1612349146651205673),(1437,633896030576466285619334987938),(1438,33551491928950896100589612),(1439,886468435086361993005006110758),(1440,24093081710),(1441,25636610135),(1442,9445872500153832251552),(1443,136904970149960),(1444,1153045213625295008),(1445,140752589529248),(1446,1153045214363574432),(1447,828750302635278469),(1448,117111142907997),(1449,140754200355000),(1450,136904701649080),(1451,68727597662268),(1452,1153045214430625945),(1453,8389599326),(1454,127558852092039),(1455,8560329705424642711685),(1456,9445804948359787126960),(1457,1013430327111630998),(1458,127008962560166),(1459,12101424440460393652241),(1460,1873557925038669862),(1461,1612349146651205670),(1462,3375225),(1463,14362534021),(1464,8301827554674377588872),(1465,1612345298226036774),(1466,13208332683068834390054),(1467,210027525423129),(1468,1153045214430232671),(1469,562997786539589664),(1470,9298185943824139460677),(1471,8120967193),(1472,37480611392548597437677612),(1473,544988885588246553),(1474,170430141210649),(1475,3791573151829844753678697739414803464728158229),(1476,1071983719337238694),(1477,968382781737549958),(1478,549492487162134560),(1479,53332421550112),(1481,20803952659),(1482,1261025489527668755),(1483,544961945942654984),(1484,70126110207823587592184006),(1485,1531277205727518788),(1486,626467785988668791680526762160),(1487,3579091739247865233428),(1488,20804427798),(1489,414377897109954580),(1490,25389877416323669033009156),(1491,107599010086635118155767844),(1492,25636462686),(1493,307041169782294350802996265026),(1494,1612345298024710185),(1495,25636487265),(1496,8302025743298712903840),(1497,981897982156210240),(1498,20804755494),(1499,25636356155),(1500,99135643833552435346219033),(1501,1878056575655616589),(1502,29058449430),(1503,1724930336477102102),(1504,27716730902),(1505,3579091739247529689110),(1506,208924121587772),(1507,70126110207819738898407560),(1508,1441220604597854240),(1509,208915598762076),(1510,66524815949841),(1511,1711436584052031547),(1512,235851754471456),(1513,229256563884124),(1514,1612345298226110505),(1515,210014908588079),(1516,1400671166997897238),(1517,210013029539887),(1518,614076294861681134167680811156),(1519,103912238424156),(1520,13134536697925876686916),(1521,37480722203628425615786028),(1522,195720251220036),(1523,544953148775776276),(1524,12147720276),(1525,210027525054511),(1526,1008926177124515936),(1527,1071984270166909129),(1528,1765472083670319150),(1529,32038895664264827462058000),(1530,13134568224769045602309),(1531,262470492148165807733977137168),(1532,127008492937417),(1533,544988887400448032),(1534,20804231206),(1535,25390246441303524251942918),(1536,1612345298225651719),(1537,12101501001654058819601),(1538,544991083806138388),(1539,124826092322168343896670229),(1540,12064648055249806393410),(1541,1612345296145506342),(1542,170427591024662),(1543,15385147574503101579341),(1544,114859759342597481028755488),(1545,123314344747336099095494722),(1546,1711436584052072507),(1547,1612345298024325127),(1548,19949194593122984313012228),(1549,10330559509787811454981),(1550,8120606745),(1551,544994935452770340),(1552,6896281739058667973788143892611076),(1553,13208332681420103868489),(1554,108211847827261846859669536),(1555,13134545706772720951337),(1556,544953148775759880),(1557,544953148775776264),(1558,13134536697922386567173),(1559,8389599329),(1560,1639378441399312433),(1561,1603340847884836932),(1562,14508622630536774728974344),(1563,1603336998922854436),(1564,168797668150216573936684183442075429158916),(1565,2398346963153747886100),(1566,121504424468540),(1567,3088713),(1568,14966300793),(1569,25301065825),(1570,25636487227),(1571,544996034964373542),(1572,13134536697925339783204),(1573,579421832775745762476176982148),(1574,269902968788186869195566759980),(1575,269902968788186869195566759997),(1576,1837529677708247086),(1577,14905446628855839596585),(1578,981902380337037398),(1579,17614096571487847391846150224063021060),(1580,549490835948273696),(1581,7748142940296344128765738736795692),(1582,1531274456948449348),(1583,309517048717022846550349824016),(1584,10134429749),(1585,1265555480655724552),(1586,60150036960040899428024454),(1587,66524816048153),(1588,122060220317767),(1589,122060219670551),(1590,463893303755218952),(1591,8301827550826086908040),(1592,8560329699926614810760),(1593,1040449725382860936),(1594,1117012568382709880),(1595,20871880801),(1596,9298185888846745747481),(1597,1585320401323024416),(1598,122060220334226),(1599,2941239),(1600,14942340134597927993410),(1601,14610298741271156064322),(1602,14428987415),(1603,10330361346455935025169),(1604,11474018942780788867080),(1605,12987070831177568526368),(1606,12986944727638081798161),(1607,9445602263833815416977),(1608,127008022642823),(1609,455616642962588512646844817481),(1610,8120582182),(1611,9445602263833815285905),(1612,292766964685078550),(1613,1040453574143320087),(1614,1044962120431894662),(1615,680096876355780640),(1616,563006584780038169),(1617,1044949476249747589),(1618,4464494909193460293652),(1619,3800322039550977507336),(1620,238051180060713),(1621,3800322039550977507350),(1622,1333122117772058660),(1623,7674750867053080666247),(1624,8117490733720645304465),(1625,15053002578593220976646),(1626,12986944721041146568736),(1627,106397573627092320303743008),(1628,15089670863666976956420),(1629,10773348927599706152964),(1630,108210667235642776568061984),(1631,13134644785966536564809),(1632,66523809234966),(1633,170431214927919),(1634,1396172512689307655),(1635,421967749342159459622477478531062644752388),(1636,1612345298024800335),(1637,12101555048698482335814),(1638,11806208974138261053457),(1639,1585320400517718048),(1640,10773389459995748507652),(1641,1157563659343888481),(1642,2150158273189152981948456065581074),(1643,12544240884268098854917),(1644,563016480049487932),(1645,14020088513050138124341),(1646,7932928713543084351635),(1647,68009936535594184767242373),(1648,136902688121016),(1649,9445746397715132653728),(1650,20871856238),(1651,1035950524204638342),(1652,66524815949849),(1653,1035941177416278153),(1654,1044961020786016365),(1655,9445777926760882086064),(1656,1540298698834763798),(1657,828750302635237509),(1658,9445602263833614033049),(1659,828750302635262087),(1660,544988887534764112),(1661,756688860038086696),(1662,9445795942809799827632),(1663,12544240884268099248148),(1664,1603340847884836900),(1665,8188272750),(1666,8389599342),(1667,1153045214564786336),(1668,1531276106215890964),(1669,1540278906820018201),(1670,136904768757944),(1671,1720443784515035223),(1672,3383383),(1673,2924665),(1674,8523265057948307865736),(1675,1058471262462484549),(1676,9445602263833614033056),(1677,1585320401323090000),(1678,7416352313939464470676),(1679,1585381974309847072),(1680,3088695),(1681,991319),(1682,8255381526),(1683,8120606742),(1684,544994935318528068),(1685,110025384225213620800815172),(1686,169328817643540),(1687,999917324977979526),(1688,981897982155816976),(1689,103911969529888),(1690,9187491980684071280793),(1691,1914069978505052168),(1692,9187491980684071280800),(1693,4464598510126361813012),(1694,1400676115538296870),(1695,1121520017173348512),(1696,14757823148216879308818),(1697,1153060608667254977),(1698,828755250907390085),(1699,1153045214564942025),(1700,120960574890117),(1701,1040455223679312073),(1702,1153045214564941977),(1703,1013431976714698897),(1704,9335065933273747423377),(1705,14899929111),(1706,8449455562006065258644),(1707,210014841978902),(1708,12544168821175362166809),(1709,122060220080181),(1710,66524815892497),(1711,1261043631469543432),(1712,1585320401457225760),(1713,1116976830227726456),(1714,8412679160296561352741),(1715,20804984882),(1716,9298059812248247607377),(1717,2150158272886700134584118252052486),(1718,869295893421129864),(1719,71335183682455599869984942),(1720,7416419872881677353108),(1721,9445746397715132317841),(1722,67077121941551),(1723,11363649242107862130708),(1724,14430101654),(1725,8301904129062719373460),(1726,436900847075991577),(1727,20804182041),(1728,1387164214124421140),(1729,29058850869),(1730,391858252256026646),(1731,8560118009301034123397),(1732,9445746396615688069273),(1733,237502900961340),(1734,7674606730970861240456),(1735,563000535318700064),(1736,8191322730618124664967),(1737,292766964483620886),(1738,1441187617638187025),(1739,170431214952489),(1740,1121523865665151129),(1741,1878068121400131637),(1742,1153045214564819104),(1743,175926222913561),(1744,11363757346092111798297),(1745,8560050449808729710601),(1746,1044962121572753543),(1747,136904701452423),(1748,1153045214430625887),(1750,1013411081496985736),(1751,10330505461644010897425),(1752,549495785696673833),(1753,1648378493358686257),(1754,990909029500002437),(1755,13134536681430517702697),(1756,881506398985849658978429337620),(1757,1153060608667295932),(1758,81921736933429),(1759,1925311),(1760,130857387474983),(1761,15772065876),(1762,1153045214564884640),(1763,129204495523865),(1764,10920927384338698674184),(1765,25234964715),(1766,66527366127657),(1767,15772328060),(1768,828750302635278483),(1769,945823066051963421149261938732),(1770,170431214854169),(1771,945823973447362953717261746220),(1772,1333122117772058632),(1773,463926290513526825),(1774,10330559516384411435016),(1775,11363505130768278126597),(1776,193520556802128),(1777,1035949974515990728),(1778,170434436587561),(1779,1058463014783000629),(1780,130857387212871),(1781,693317454693619429820489474070),(1782,1071984270166507591),(1783,129208187412678),(1784,8670996588688333676569),(1785,153933305774088),(1786,1058445428503257222),(1787,15772065916),(1788,1058444875256897573),(1789,732931536246070581207148863505),(1790,170427657920531),(1791,15772065892),(1792,4650053862085888763830310009024278166294143017),(1793,815239503753166984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2670142,get4 s2670142 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2670142 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ec2aa821d05c1 0x1da54ac3790bfe 0xe7c1e88a951c02 0x236c2f2837900be) (w 0x1f0433a88a10b0e 0x1efc55e87b7126e 0x243c2c2891f0c36 0x21bc1ab82330afa)) (q (w 0x78c6f382d680bf 0xa641a74077858a 0x2e46278853e952b 0x6945c88a6b1209) (w 0x248c49783530a02 0x23ac03b88890c1e 0x1c4c342895f00be 0x243c30d87c10f6a))) (q (q (w 0x17942f3857d123e 0xa6443782330b0a 0x228202fc3571142 0x372a03bc3570362) (w 0x162402f42338b1a 0x36ae4e2891e9723 0x16bc03b8b91042a 0x24141ab88a10532)) (q (w 0x1ed433a8aea80ef 0x372e30e8aeb8f82 0x2bac1a9819705cd 0xd5c450829903fa) (w 0x38063e086750e26 0x19d409a8ba11a15 0x2e863da893d0f82 0x18742d78e010ae9)))) (q (q (q (w 0x23ac1868ad89c03 0xc7c49184f70c1a 0x2e8447c430d834a 0x4541b8881d077a) (w 0xe7c427892d021a 0xe7c186888905be 0x1dc2d7822b0af6 0x161c46d8237045e)) (q (w 0x243c4e287bf157a 0x1c4c1a783150b06 0x17c70082330f82 0x8ae1ab88a10532) (w 0x16342ba822d16a9 0x17c2d7822b123e 0x18b4591407780ee 0x196430489231112))) (q (q (w 0x247c10a862b120a 0x15d40fe822d1c02 0x140402f85af1722 0x504384405f80ee) (w 0xb5424d40778286 0x9ac13785528457 0xafc0d687fa845b 0xd5c4508299138a)) (q (w 0xc5c18e86d6845f 0x8de4d1834e8467 0x18aa186c6631209 0x2441346598cae) (w 0x294410685c7109f 0x193c32882d90c82 0x257c5018947151e 0xd3c385870d127e))))) (q (q (q (q (w 0x268e18f862d058a 0x180c30489231112 0xd5c45082991182 0x181c475805f122e) (w 0x8be117891f15b3 0x320a591c09b07cd 0x15846824b918ea6 0x18546fc4e0187a2)) (q (w 0x12942ad88eb121e 0x8a41e881db06e6 0x2af43e086730b5a 0x2dcc48744a58f7e) (w 0x16b40ed821d0ab6 0x245c14c8cac9bf3 0x18441cb4cad80be 0x37e45b9803d121e))) (q (q (w 0x19c0b58cad043a 0x245c14c83ff094a 0x288c3e0867300be 0x1aba01ec8db0f6a) (w 0x37940e4803d073e 0x1f0433a8dc7103a 0x247c02f89170c36 0xf453d88f8807b)) (q (w 0x186c3da895f0c5a 0x11e42f4865d1246 0x247c48285af0b5a 0x95c1ab82c315b2) (w 0xf6117886f04ba 0x19d41028c0b05c1 0x8763da8a230f82 0x12961d5867b0e49)))) (q (q (q (w 0x9416684a10876 0x88c173864f008a 0x24bc6ec82e1043a 0x19cc33a862d040a) (w 0x186c3da895f0f82 0x1974491803d0786 0x16b416184790bd2 0x241412e82570b5e)) (q (w 0x8bc4378ad9123e 0xa641ab805f122e 0x1b9c48f403d9182 0xf41ab88a115b2) (w 0x8be1bc8c26807b 0x20a12bc3a5167d 0x134c31f40838d12 0x87430d42c38c5e))) (q (q (w 0x14041028aea8d13 0x179c15f854110de 0x6b448287fb0bca 0x1c4c1a98a6b034a) (w 0x245c01e82990f82 0x18841ab88a100be 0x8a201ecad9123e 0x33ac0b5405f80fe)) (q (w 0x288c12b4357896a 0x1b5c3d24257927a 0x1b9e4608be28bcf 0x16b42d7803d0bd5) (w 0x1e9253dc6650f4b 0x20cc3294ad98cae 0x141c09a8b0b12ae 0x302e18f804a967f)))))) (q (q (q (q (q (w 0x29ec4508ad91246 0x210253dc6091112 0x29ec1864ad9840a 0x158453c430d8f4a) (w 0x141c58584a912ae 0xc32254c135167e 0x32a43c147a58b0a 0xde44378a7b984e)) (q (w 0x245c1868b470b36 0x181c44488eb0f4a 0xcdc1b147a58c12 0x1e942c8890e968f) (w 0x3f4551430d861a 0x154456d83ca8f4b 0x32b608b816c95b7 0x25544abc9571065))) (q (q (w 0x2d42675c135125e 0x78c16b4b5186e6 0x37e618a86e89b8f 0x33fa702c379092d) (w 0x183426688eb01fa 0x2d1a703c33f0c96 0x10141ff847b0382 0x78c6f84e09807a)) (q (w 0x243c3fd8079044a 0x373a6f8c59308ee 0xb5c11481ff18be 0x22240f182c51636) (w 0x19cc03f85a3014e 0x2ee447587c10d0a 0x247c30f87bf157a 0x21bc46d844d061a)))) (q (q (q (w 0x24142be890f0b12 0x17bc202847b0176 0xf42f5858707fe 0x2d1a62fc5ad0b5e) (w 0x12725a3c03d1bd6 0x55c0788dcf89e2 0x23ac3e086a5025e 0xf541b9890f1772)) (q (w 0x247c30f87bf157a 0x207403f844d061a 0x16b42d785ef10de 0x162446d8c5f007a) (w 0x17ac40e857d0b0e 0x317e01e85ad0b5e 0x167443782051be1 0x37c61758e089bd7))) (q (q (w 0x248a703c5ad1c0d 0x37c44448e07128a 0x1edc4cd8595121e 0x37ac46d87b512be) (w 0x247c30c87c10ce6 0x17ac48b8905061a 0xf42d685af0bde 0x1b745c986709be3)) (q (w 0x99439e82ab005e 0x89c11283d5074e 0x21bc102807f1592 0x236c23d80bb1be2) (w 0x230420283ff1bd6 0x19d448b85ef089a 0x1ed451187c10ce6 0x17ac30c87bf157a))))) (q (q (q (q (w 0x22842d685af007a 0x37ae186891f120a 0x140428384b111f1 0x6d40ac852d024e) (w 0x11dc43787fb00f2 0x11342f5859d07b2 0xf42d685af0bde 0xbac0978b4687b3)) (q (w 0x247c30f87c10d4a 0x17bc23988db061a 0x2d1e2d685af007a 0xc345a386130b41) (w 0x16bc2f784730bd6 0x19325a3c03d0b5a 0x15843d4800b1a82 0x55c172862d01e6))) (q (q (w 0x23ac306812f1246 0x23042a2837906fa 0xb141d283a712be 0x16546cb886e9a83) (w 0x2d1c4448d41121e 0x1a9455e83d307aa 0x1f043da87bf0cea 0x245c22685eb0c3e)) (q (w 0x1fec03d830d123e 0x17bc23988db08f2 0x37ac01e85ad0b5e 0x2d1e40e88a118be) (w 0x154262fc4d71925 0x248a668c55519a2 0x19a4482865f185e 0xb5a6a0c30d123e)))) (q (q (q (w 0x35044504deb858e 0x14242e3864c9a83 0x2d1e6a08b469be3 0x334e31c834b19a5) (w 0x2c5a6a0c30d168e 0x11e43fd807b0366 0xf42d685af0bda 0x3f41bc8aa29c0f)) (q (w 0x382e34b84e09c13 0x34144e28b930b92 0x24dc33a88c10b46 0x1c4c5e487b7128e) (w 0xc3448f861d0f82 0x2c5c03a806d1c1b 0x247c30e87c10d4a 0x38460d48e0f861a))) (q (q (w 0x3172709c6bb03d9 0x385e1bc8e1589a6 0x165448b8e11121d 0x1f043528e070b12) (w 0xc3448f89050c3a 0xa9c0d989c49c0f 0xc3448f84790ff6 0x386633b87909c23)) (q (w 0x106413485b717ae 0x168c5ab864106aa 0x257c3db89470c5a 0x1f043898bc90f6a) (w 0x386e186891f0c3a 0x89437d802d1c01 0xc844448bdd03b6 0x3c470d8315063e))))))) (q (q (q (q (q (q (w 0x2f240ac815b01ba 0x1c4c1a588c10b46 0x2af43e086730d4a 0x247c5a3861d0f7e) (w 0x2074437807f061a 0x15742d081a90a92 0x38442f6830d0786 0x20745a3890510de)) (q (w 0x2f762d685af007a 0x13c700c67918a5 0xc7c58d8b1906aa 0x56406e88c10b46) (w 0x2e9270dc07f02b6 0xf545dc805106fa 0x37403f88c11592 0x7f46298b26974b))) (q (q (w 0x127c1d7857b0e46 0xe7c48b85a30b5e 0x77c15082288e47 0x194425088f8964f) (w 0x128602884330e46 0x12844f283791b85 0x56c70d8889174a 0x1c4c3168bc902b2)) (q (w 0x2af43da895f0d4a 0x245c2be890f0f7e 0x16bc01e8e110bda 0x1f04339807f0b5a) (w 0x1286186891f0c3a 0x1282391c73f08bd 0x381c4378bdd0352 0x2d1c40e8d41120a)))) (q (q (q (w 0x17b4239866a8943 0xf42d685af0b3a 0x236c18686390696 0x1cfe1868cd28cd7) (w 0x19e437d8c53044d 0x37461688c10b46 0x5640ad8b271802 0x1cc7064ba58a8a)) (q (w 0x1c4c5e48ba500d6 0x1edc49b87b51446 0x186c3e086a50ce6 0x245c437830d123e) (w 0xe042aa406b903a 0x6a40354ba583ca 0x164c2c3890f103a 0x1cfc48284730bda))) (q (q (w 0x16bc25088db0cd6 0x1ae5a3803d0b5a 0x6cc48284790ff5 0xf6448244a1836e) (w 0x16bc2f788db08e6 0x1f04352803d0b5a 0x17ba335c7bf1342 0xf42d685af1c22)) (q (w 0x136421c87368e7f 0x2414297852d09a2 0x37401687530e7e 0xf540ac815b00a2) (w 0x26843358ac900fe 0x1f043df86a5157a 0x247c46085a30c42 0x17bc250844d061a))))) (q (q (q (q (w 0x19ae01e85ad0b5e 0x167446d84a11c1d 0x16544878589122e 0x17ac2f7866b10de) (w 0x1ac2d685af007a 0x1d4a035c81d168e 0x2b8c39b815501ca 0x168c60d850501fa)) (q (w 0x1f0434286a51182 0xd42335c7bf1342 0x105c33588eb1bce 0x78c53e8c1f040e) (w 0x151461280a71112 0x164c2c3890f122e 0xf42d685af0bda 0x1c4c46d81b710de))) (q (q (w 0x1ed451187c10ce6 0x2d1c31087bf1342 0x1ac491865d120a 0x19ae40e830d123e) (w 0x134014841b1871 0x32c066822702b6 0x12e428482a700f2 0x11dc297852d0ff6)) (q (w 0x1a444d0866b089a 0x1f043df86a50ce6 0x21bc46085a30c42 0x19744828b47036e) (w 0xc3448f806b1246 0x14ba014c8db103a 0x13622a83d5082a 0x1574065c60b0b41)))) (q (q (q (w 0x248c18680290786 0x13c58d40cd80d6 0x29c5fa88890ea6 0x140c2848c8317c6) (w 0x37403f88c10b46 0x314c1a9441b921e 0x113c32886330e06 0x2c9c20d8bb70a5a)) (q (w 0x33448b857d121e 0x19cc38988c10b46 0x1ed44af87b7126e 0x1f04352815b02b2) (w 0x1efc55e89a1009a 0xa4437807f0c42 0x2d1c0db830d123e 0x248c32e8905103a))) (q (q (w 0xb45c840cd80d6 0x2b241ea852d00a2 0x13406685ed089a 0x26840ac815b01ba) (w 0x1f043df86a5157a 0x6dc014807f0c42 0x168c2d7865d120a 0x2d1c01e88c10b5a)) (q (w 0x248c186891f103a 0x36aa014c86f00d6 0x11e43fd82a7061a 0x17bc5a384a110de) (w 0xf42d685af0052 0xf6446d40cd903a 0x183448788eb1772 0x1a9455e89a10c16)))))) (q (q (q (q (q (w 0x241431087c10f7e 0xa42f7844d019a 0xf42d685af10de 0x248c186891f103a) (w 0x30046ff402980d6 0x3f407d88891872 0x23ac26a88c10b46 0x248c0ac815b0c1a)) (q (w 0x1ed451187c10d4a 0x3362d78bef122e 0xf6661c8b950ea5 0x12e446085a31906) (w 0x30cc487441b8a12 0x105420c88eb0c22 0x1c4034841b09aa 0x23e45f78917019a))) (q (q (w 0x1fec25c85090a0e 0x113423b8bfb0a5a 0x16bc46d859d0bda 0x1f04352803d0b5a) (w 0x1efc4d087b7126e 0x1c6186891f0c42 0x1d4c1be802b0aa9 0x5640ad8c0101ba)) (q (w 0x125a066c5451182 0x168c4f9837901ea 0x1834475441b9182 0x1b43a9841b0943) (w 0x168c64180cd00ea 0x2f84297441b9182 0x19421bbc45506ee 0x1686294895f097a)))) (q (q (q (w 0x33403a806d07b1 0x106c29485a10e6e 0x168c2a28c2506ee 0x1a940db89231182) (w 0x1edc49b899b0f82 0x1efc4d087b51446 0x336186891f0c42 0x1b721ecc60b121d)) (q (w 0xaa403a806d0ce2 0x2fac13383d30837 0xd4c1a88b93073e 0x113423d8def0176) (w 0x33448b85890bda 0x2af403883c307b2 0x1efc389867512be 0x16bc31087c10f6a))) (q (q (w 0x23042d6840507fe 0x24140db8219007a 0xc3448f89230cba 0xf541bc84a080e3) (w 0x113423c87fb00f6 0xf64066890487b3 0x243c30f87bf157a 0x16242ca88db122e)) (q (w 0x1c42f585ef0b3a 0x2d1c03589230052 0x247c01e85ad0b5e 0x3292014c81d061a) (w 0xb3c182406b81fa 0x33623a853a80e3 0x1d4a182c07f07a9 0x124a1ecc6d30406))))) (q (q (q (q (w 0xc6c32043ff95d2 0x12864f4847b8c62 0x1d4a2d0c3150c95 0x6dc3f5466b8046) (w 0x1c043b284de8e7f 0x14ba40ec4150ecb 0x94435f4ae989aa 0x10d421c83ca968f)) (q (w 0x2d1e5a3820e9723 0x37da5eecbc116d9 0x2fd6186891f0aae 0xf4260dc08f18c9) (w 0x24ba616c57d1a2e 0x257c5fa88f915ce 0xc3448f861b0f6a 0x80c3884c399bee))) (q (q (w 0xb8c16688c11bca 0x8409382e7050a 0xa40a181410e12 0x21bc17881d2994b) (w 0x5046fa8709194a 0x1f0433a8c390286 0x18b4327892f087a 0x37dc30d87b512be)) (q (w 0x2fd447c830d123e 0x74e01481bf0052 0xa25fac33706b1 0x360c3e04c39822a) (w 0xc3448f8ca58c36 0x334e48281d31112 0x21bc1538dfb0195 0xc546de40cb861a)))) (q (q (q (w 0x13dc2c4864b06ae 0x11e43fd80cb037e 0x19742f585ef08e6 0x23e416282e3024e) (w 0x10142d7892319a6 0x19d4014803d0b5a 0x228430d87c10ce6 0x247c48281d31112)) (q (w 0xdc24e40cb861a 0x13c00484dc86af 0x193c21e84b9104e 0x2a3c497889105c6) (w 0x19045288419058a 0x257c065862d063e 0x1edc3da8675128e 0x168c450861b0f82))) (q (q (w 0x24140e988891182 0x350a065c30d123e 0x16b4669c66109ee 0x345c42f89229a2f) (w 0x14f26a0c1d31112 0x365c48b4dab8cd2 0xb146b384b29b7b 0x74c6ad88889bcb)) (q (w 0x23e4552830d123e 0x186c3da895f1a82 0x24140658d171246 0x17ba065c30d123e) (w 0x348c48f41d388f2 0x17d42b24905861a 0x350621b89e89a2f 0x1c1633b8705064d)))))))) (q (q (q (q (q (q (q (w 0x32326f7c65f1245 0x6c41a84c8d89b2 0x37d631087c10e26 0x2284065830d123e) (w 0x2a3c10d82d69bf7 0x1c4c33a8685069e 0xf40d28bf48437 0x37ba5fac02905da)) (q (w 0x185447585ef09ae 0x2fd4294852d089a 0x32c01e85ad0b5e 0x247c31087bf1342) (w 0x29843fd45ad861a 0x37ea530c8db0132 0x15f44874bf58b5a 0x15d41cf8c2c9bdf))) (q (q (w 0x7f410289170af6 0x36fc5fa4c2d8b5e 0x78c6f7857497eb 0x365c16b81fd122e) (w 0x1f0433a8685151e 0x247c2d782c50c36 0x2fd4444886f061a 0xbdc04f89f49b7f)) (q (w 0x35c4530823893eb 0xb5c07881fd03b6 0x26841628891151e 0x1f043df86750d0a) (w 0x2fd444480cb007a 0x36fc17b830d123e 0x247c30d8dfb0052 0x2fd44448c61061a)))) (q (q (q (w 0x245a530c30d123e 0x16bc0fe82051712 0xa6c26b8b8097eb 0x168c1a9852904ce) (w 0x1fea6dfc86f0196 0xa40d281b9149a 0x36fc6e14def8196 0x21bc5fa86df1bde)) (q (w 0x30e43e086750e26 0x2fd644487bf1342 0x32c616821f14d5 0x2af43e0871310de) (w 0x6c46df4c2d8f7e 0x29840658c2d0dbe 0x26843e086750e26 0x2fd446d8dc30f7e))) (q (q (w 0x2224530890511f2 0xd4c13386d297eb 0x80c0d880210ea6 0x1c2416582cd03fe) (w 0x50c0a082e305ce 0x1c4c33a8bf5024e 0xa446085a30f82 0x32c530890511f2)) (q (w 0xc3448f862110de 0x23ac62f8df697eb 0xc3448f88db0c2a 0x35c2616c90f0196) (w 0xb7c0f98c2d00ee 0x241447c8c391aaa 0x2fd41788a61062a 0x36f203bc0291112))))) (q (q (q (q (w 0xde46dc4bf5934e 0x236c305890f03c6 0x21bc47580f117ea 0x307c61286e697eb) (w 0x243c48b81e30a8a 0x3584267860b134e 0x241447c8def0a52 0x288c18f8923063a)) (q (w 0x18843df89a10f6a 0x32c5308de711d6 0x1b9e186891f00ee 0x7f4111829b14fd) (w 0x2e1c26a839f0af6 0x245c2fd87b10926 0xde41178a910ab2 0x23042d185af03c6))) (q (q (w 0x266c3e086850ce6 0x1efc55e87b7126e 0xc3448f80cb0c42 0xc5c18e860b121e) (w 0x379c475831f1246 0x16be437807714c2 0x241447c8bf50dcd 0x1a1433a831f1246)) (q (w 0x18843db89370f82 0x247c03b8a611bce 0x16bc46d886f061a 0x1b9e1628d668b5f) (w 0x18843e086750b5e 0x2284186891f00ee 0x76c2ce823c8b5f 0xf454789cf03fa)))) (q (q (q (w 0xa4044830d123e 0x1d4c3ca85b8807b 0x13542fd84810aa2 0xde467f8487092e) (w 0x236c162860b121e 0x41c3848043007a 0xa446080f10226 0x19d418f8923063a)) (q (w 0x24dc4cd87c10d0a 0x379c47586210f6e 0x2284186891f0196 0x22ac22989e8807b) (w 0x6ec26787fb0e13 0x5ac294852d1ac2 0x23042d1809f1bde 0x27a2014c0cb0052))) (q (q (w 0xd4c267844f04fa 0x168c294852d1ac2 0x2a3c0d880cb1182 0xc7401e802911b6) (w 0x1f0433a8713062e 0x23ac31087bf1342 0x1dc0658a611bce 0x16bc450830d123e)) (q (w 0x247c450807718c2 0xd242d64029861a 0xa6014826104ba 0x101401ec51d0965) (w 0x23e4065851f0812 0xa44448c61120a 0x32b2014c30d123e 0x14340654077837a)))))) (q (q (q (q (q (w 0xde44cc40298052 0x365212ecad10197 0x3fc3a942618372 0x10160ed89ce861b) (w 0x124a204c13f0cf5 0x1ea21bfc37f17c2 0x10ec4d545a3897a 0xfc61f884de8b5b)) (q (w 0x291226fc4390b59 0x16d432045ad8c5e 0x139c27a8bb28b5f 0x1fee31886408f63) (w 0x21be1128cbb044d 0x1c12444c63d05b9 0x79c16e48a184ce 0xc842d748c1863a))) (q (q (w 0x236e23983de8b5f 0xb2c36a48eb8b0e 0x45419b803891f3 0x164c2f9403985da) (w 0x28e42bb49058b76 0x1fee18c87fa8aef 0x2a1a01cc1bd0071 0xac114490f8046)) (q (w 0x1c8c1ea49178046 0x16ac2d487a8923f 0xa7614e86d29247 0x26662d28aa71241) (w 0x28e60ee831d05b9 0x194421d863307ed 0xde40ea4a618ca6 0xb140ee894c83ab)))) (q (q (q (w 0x18cc39b494d83c6 0x151e3818546950f 0x1cda4ebc1bf13ad 0xa725c3c4db09a6) (w 0x13dc44c429d8546 0x2f8618d8dea8547 0x1b3a1f8c3eb07e1 0xbb416f41938326)) (q (w 0x30b627b89d697eb 0x1d9261cc5bb1175 0xc741a74cad8a42 0x36e610285689977) (w 0xf526dec65d1101 0xa41314dbf8046 0x28d60148a3484c7 0xd12567c029159d))) (q (q (w 0xa419843458052 0xcae014832a8663 0x2ad2196c0290659 0xa41974ab58052) (w 0x4e0148012865f 0x7200cc0290031 0xa4625401d8052 0xeee01483ba9897)) (q (w 0x2cea56fc02915bd 0xb2c3d440298052 0x87c5fe829c9677 0x20e00187530106) (w 0x2cea14ec0031831 0x4c3d74b3b8c62 0xc9633b832497fb 0x1e9a60cc01d0f35))))) (q (q (q (q (w 0x370e009801d0032 0x34626f3c5c50be1 0x2ff26f5c337038a 0x37be00e8bfd8032) (w 0x37de009801d0ed1 0xb5a324c31f0c91 0x6460c4dfb8bf2 0xc7436a4c198026)) (q (w 0x6fc3af4dff862e 0x205407e88808ebf 0x37ee6fd86429c0f 0x1552706c09f1159) (w 0x11e46c64e0f8a8a 0xd143254d8d8392 0x386e2ce8cfc9c23 0x387608381130f59))) (q (q (w 0x8f415782b504c5 0x2640b54e1f8b3a 0x11cc2ce85f09c43 0xc740f382d69c47) (w 0x389e5c384929c4b 0x37aa6fbc0191bed 0x16542f54deb8cd2 0x315a4b7c88312de)) (q (w 0x3ec33d4c5786f6 0xd9c40e4e2981ea 0x266c2a2837e9c57 0x36cc1a74e2d926e) (w 0x19744524e2f8c9e 0x2f5c1a74e318cd2 0x38d620883ca9c67 0x125a3afc1150ebd)))) (q (q (q (w 0x17442ba4e3798ae 0x38ee27387e29c73 0x150a4c9c9931a15 0x38fe32e8e3d88f2) (w 0x34326aac1151aa9 0x2243cd4e418b36 0xcc416f4e438126 0x17142ba4e45822a)) (q (w 0x38a41fb4e478c9e 0x19662cd86589c93 0xfda4eec9dd05c5 0x13d400e4e4b9c5a) (w 0xcfc43a4e4d89ce 0x2c9407487ae9c9f 0xa143274e51837e 0x395614285cc9ca7))) (q (q (w 0x562578caf102b1 0x283c5684c6398c6 0x38ee27a8e3a9caf 0x2ff62738e4d17f9) (w 0x396627284f31bdd 0x2e1272dc06d02ad 0x1f8a72ec93b132a 0xbc5514e5f88d2)) (q (w 0xb5c2a786489cc3 0xc7c50189471316 0x2daa324c2c509ae 0xa2410b4b6b9682) (w 0x136c26989e8842f 0x15362a684968513 0x2c52731ce190b6d 0x135c24a899b0eda))))))) (q (q (q (q (q (q (w 0x150a58ac0fd08fa 0x11ac2f94e6588da 0x39a617e8e409ccf 0x33f2735c4f5135d) (w 0x1634315480b9016 0x250e0d489429cdb 0x39be0de832d06c5 0x8ea45fc5b1117d)) (q (w 0x7ea738c1d703b2 0x6941b14e739b0e 0x39de1bf87649ceb 0x1fb273cc0910ff9) (w 0x207424a4bd997b2 0x13cc3f1481d892e 0x13dc29f4e7b89ca 0x39fe13587049cfb))) (q (q (w 0x25fa740c08107a9 0xc71b497f967a 0x3a0e51183c49c6f 0xb6c31b86e50702) (w 0xb140f185450d8a 0x25360f0894c9d0b 0x8941e28c7f0105 0xb140f18ddb0d8a)) (q (w 0x1b141134083840a 0x3a2614c82289d0f 0x15cc0fe839f1609 0x116c5b34e8b8aea) (w 0x16142c8890a9d1b 0x1dec3398e829d1f 0x15140f185530f06 0x6d45654e83858a)))) (q (q (q (w 0x3a460da8c869597 0x37da749c5fd1415 0xd9c62b4e9589ca 0x2f6628a8bd886cf) (w 0x21ea62bc5c50429 0x2f6274bc881139a 0x2a7a5ecc2c5027a 0x232209fc13f0406)) (q (w 0x2e941e24a9f8116 0x1bdc49b86cb0f16 0xb140f185450de6 0x1c610c80709d33) (w 0x244257dc13115f5 0x11cc4824e9b8c16 0x4c00c8776920b 0x161c46e4e9d803a))) (q (q (w 0x25454f4e9f8b0a 0x3a8674c8d96953f 0x289a4cac9951b2d 0x133c5f14ea39382) (w 0x3a565a28e949d4b 0x30d2753c6851509 0x37fa61ac0790366 0xe7c64e4ea98cf2)) (q (w 0x3ab60ee82d69d57 0x2922577c11315dd 0x289c16c4ea39d46 0x1c2c386895f1406) (w 0x1bc1134eaf869e 0x74632e81d09d63 0x1d7a616c65d1859 0x2646c6475f85e2))))) (q (q (q (q (w 0x3ace3318d069b1b 0x27ca482c65d1209 0x9a453f49f386d6 0x250e097894294ff) (w 0x1cf2482c9051739 0x78c1e2473d8416 0x2ea41b48a60878b 0x6942808eb294c3)) (q (w 0x2de60d28b78973b 0x3ad60d9807b02b5 0x3ade51186cb0789 0x4a75cc1a9103d) (w 0x1a6a75dc46908c2 0x78416d46878d0e 0x3afe6b1816c9d7b 0x2c12751cea306a1))) (q (q (w 0x264e09a89930bfa 0x2bc603c81b315e1 0x330a760cbb71701 0xe5a05fc5c9017e) (w 0x3aa21ebc3d7083e 0x181c3bc4ec381fe 0x4400b88531d8b 0x280c3d94ec78036)) (q (w 0x3b2614d89e88f67 0x20ba765c07f1851 0x27e2766c4e509e6 0x27e60f5848706fa) (w 0xb62767c41f0731 0x37b45d04ed1858e 0x257c6ab861d0b8a 0x4d449f8b09026a)))) (q (q (q (w 0x43c3d74b0996da 0x2e8608788c896db 0xc7416e826506a9 0x259469189e29bdb) (w 0x3b5630688109da7 0x8a26a8c1c31aa1 0xdcc3ea4ed7854e 0xda41b584a29db3)) (q (w 0x259465289e28947 0x36be0d98dae994b 0x56276dca370039 0x1a4c08149299252) (w 0xb5a081c0030cda 0x4e276ec1030056 0x17fc16b4139890a 0x37606e8102890b))) (q (q (w 0xb7276fc1ff151d 0x31422b7c7d50ade 0x3b746964c518dae 0x13dc220882e9dbb) (w 0x371a770c3150846 0xb146e34237846e 0xbec17a88749dc7 0xb141028cc09dcb)) (q (w 0xbdc04f8a3e9983 0x1ff403d88dc947f 0x120e24183f69dcf 0x95612982550691) (w 0x19cc342890f1aed 0x78c7418d010f06 0x2fca741c205058a 0xbf432c4ee984fa)))))) (q (q (q (q (q (w 0xb942fd8d3c8cb3 0x264e4c985ff160a 0x2dd2582c373155d 0xdf42aa4b75840a) (w 0xb2c270437d83ca 0x25862c789609a7b 0x8141d281351325 0x3bae23085389327)) (q (w 0x245a127c24f1709 0xd4a081c1031142 0x1f476b48a18536 0x25544ab8a3a922f) (w 0x2edc4a64955827a 0xace159826292af 0xf8251dc3431c9d 0x14544aa4b858136))) (q (q (w 0x128c09c840892ab 0x10260f282228273 0x216a251c0731631 0x28fc41b4e4f8cbe) (w 0x8146e54a3f83b2 0x1f0438986f09b97 0x72429d46f18c42 0x3bb623689ae9daf)) (q (w 0x228a066c1c30199 0x1b6a777c6570cbe 0x33c236dc2a90cee 0x141c09a84a91616) (w 0x94418b82d68953 0x83c36086bf03d6 0x131c27f46bf9c4a 0x13fe0e1853e898f)))) (q (q (q (w 0x14fe1d9858f0af1 0xde431b85ff1415 0x169c6234a0b83c6 0xde45f24b0b8b52) (w 0x311e2e7857297cb 0x129a56bc66915ad 0xc7c678c7d10e26 0x71469c4ef199b6)) (q (w 0x3bce4bb89aa9a73 0x15ca77ac0fd02a9 0x7fc1ec4ef78b16 0x3be62d88cda87b3) (w 0x1b0277dc6631211 0x105c2db4efd809e 0x2dae1058b6a9dff 0x15ca780ca69112d))) (q (q (w 0x353254bc575152e 0x13946a34f0389ca 0x1ec07e8c289e0b 0x1fcc40988d110fe) (w 0x139451b8c7c9e0f 0x28dc4b28f06946f 0x3c1429e81a50c1e 0x139429c84791e06)) (q (w 0x28dc30188fa98fb 0x14f40df8c7d12ca 0x6fc51b4c7d89ca 0xc251bc4e50a7a) (w 0x1fc447088cf0262 0x225a018c60d1022 0x70c0184f059a46 0x139429e81a51e06))))) (q (q (q (q (w 0x31f44f18a3718fa 0xc6272853908e6 0x2af40ac8c6b07a5 0x28de3e087bf0d4a) (w 0xfdc094812d0cf5 0x6a40d387e898fb 0x170419e864a9e07 0x21f44b2887e867b)) (q (w 0x3c1e4b289e28b83 0x25943bc4f0991f6 0x3c36691883e9e17 0x8a2787c3b1095d) (w 0x78c03f8b1b04fa 0x3bae28d8eea9e23 0x30ca789c1a51851 0x3c5e49b8f1586f2))) (q (q (w 0x2182787c51b1e1d 0x338a78ccaf30fde 0x312c4754ce38a36 0x740098dc306de) (w 0x7145a24f1b8032 0x3baa78fc6611e3b 0x25944174f2189ee 0x11b44174f2398aa)) (q (w 0x14f428c84411b12 0x22c2792c6610396 0x34c42dd8b6706f2 0x192c2118e9d1bee) (w 0x186c3df8abd067e 0x2d9e22686610882 0x1f8c74ec33f0845 0x11046c4860316ce)))) (q (q (q (w 0x19840e5853d0a32 0x3c9e27b8b679e4a 0x122c0e58e3f16cd 0x35cc7934b6789ee) (w 0x19842778ecd0a36 0x3c92766cb670396 0x2d9e5b38ecd0c1a 0x1d4a6b9c51b1ae5)) (q (w 0xab45204ecd8276 0x3c965b382f70cc2 0x3a72793c5190061 0x274a74ec1cb0cc2) (w 0x3c9474e840b065e 0x72c17b86611e4e 0x13dc220432f96ce 0x30b4330832f0396))) (q (q (w 0x274e0a289a6865f 0x2e2a5b3c1450961 0x19847938c4b065e 0x2e2c79080189717) (w 0x259a5c5c6611e4e 0x2e2c00b840b028a 0x3c743308f27065e 0x2e2e00e80130cc2)) (q (w 0x1d3e671874f12cd 0x2e2e3308f271715 0x3a760ac802302a9 0x1b4a0f4c1e90aa5) (w 0x308278ecc11182a 0x335c0aa815b008a 0x3ca6772888a9e4b 0x3cae3f3809b10f5))))))))) (q (q (q (q (q (q (q (q (w 0xfda756c3231d59 0x9c4f94f2d89a2 0x56c24d8495008a 0x1242b34f2f82aa) (w 0x3cc66008159008e 0x271430e8d211819 0xb2c02384e09a43 0xb8c1738e9d02b2)) (q (w 0x19d45c986a51a42 0x2faa799c61d0f82 0xdc42574f3592ee 0x3ce6620853a9e6f) (w 0x1de426b87ad08f2 0x1cc279dc4cd0c2a 0x27940f186810d0a 0xbec17c87ab0ed2))) (q (q (w 0x1c342534f3d86f2 0x1f4c3274f3f9c12 0x1da416281e305ae 0xc7c79f87ab05fa) (w 0x1ebc3bb8f3d0f26 0xe7c1d985c50c5a 0x1e6c30487730ef2 0x181430385790aea)) (q (w 0x1f4e2c2860316aa 0x3cf626b86150ef1 0x25e43e68d130e29 0x1dbe0d9876e92f3) (w 0x344e2e285011355 0x76c2fc8ef90ab5 0x3be618f82dd05b2 0x2162127c2c5049d)))) (q (q (q (w 0x21f4563887b060a 0x282c2fd8e049e7f 0x3d0e0ec85789e83 0x21fa7a2c83f0766) (w 0x139c2054f479a46 0x39c615e8e709e93 0x77c68082690445 0x1edc49b87c10ce6)) (q (w 0x12407284a48447 0x1cf46ec82e705c2 0x12963398675040a 0x15ea680c3c3147d) (w 0x165c4234f4b83b2 0x1dcc750883a9e9b 0x39a430286070ed2 0x4400b86090f5e))) (q (q (w 0x1f4c4254f4f8036 0x76402588431e9e 0x1e4c30487af063e 0x1f4e00b80110036) (w 0x3d3e0f189951509 0x1f4e3e9860310ad 0x3b1a63fcc7f16e9 0x214c3e9883f12ca)) (q (w 0x32b2763c8030fa7 0x2b441bf85131722 0x17dc306883b06f2 0x194c46184c10bea) (w 0x266c49b895f157a 0x186c3db87b50f7e 0x2134418860b0ee6 0x17142bc839f0eee))))) (q (q (q (q (w 0x6c00888570aea 0x3d22260c1d9002e 0x17146824b9189ea 0x212c26081d90aea) (w 0x32b630a88288983 0x443bc8f49863e 0x38d27a8c0170036 0x106426e4e35882a)) (q (w 0x19044a285111ea7 0x1ed44a3895f14a2 0x2d6c30d843d0f6e 0x20c47a8862d1a0a) (w 0x183442b4f55909a 0x443bc8f551eaf 0x443c980170036 0x316a7aac0170036))) (q (q (w 0x22a44e288a104ce 0x34ac56885250a42 0x1c0c2c487970ed2 0xde41e5844f1776) (w 0x6c512857d0ee6 0x213441880170022 0x24dc4cd87c10e26 0x2af43da895f0f6e)) (q (w 0x14ea7acc61d0f7e 0x6fc5c8853d0bc6 0x2d6c4a285011086 0x13dc32e853c8bc7) (w 0x1afa7adc501037e 0x182c3d787730e56 0xa1402781370c1e 0x289c5758bc10bea)))) (q (q (q (w 0x210c7ad86510ca6 0x257c2f188571eb2 0x1edc3da8685126e 0x2134418861d0f82) (w 0xee47aa839f0f26 0x1304786884b1e96 0x6c00b80110eee 0x1afe28086528bc7)) (q (w 0x1afc25881271aad 0x15b431087b512be 0x5c2f185c50982 0x257c4ee44c19e1a) (w 0x161c7a2456d8cea 0x13044258d230bc7 0x127426686448983 0x1edc4a38a548c8b))) (q (q (w 0x348c76346bf8c32 0xdcc2a786448e57 0x2c1d487008c8b 0x1b8425d80e10912) (w 0x288c2a2884d1062 0x33241d083ca8017 0x16cc0058a508753 0x2a140f5864512f2)) (q (w 0x1a147a88779058a 0x1ed43db89470f82 0x5c00d80110c36 0x3d5c7a8889101e2) (w 0x443bc87930982 0x211a005c0170036 0x6c3bc800b0c22 0x1de465680170022)))))) (q (q (q (q (q (w 0x2e00b80110036 0x210a244c1151051 0x133426b81a501a6 0x24bc52883510a02) (w 0xd440d6801e8c8b 0x317c42181bf1e76 0xc5432287771926 0x1f0438981d705be)) (q (w 0x1ed44af87b7128e 0x6c3c988570c36 0x12d2322c0170022 0x8145b9839f0eae) (w 0x288c32282f10ed2 0x186c3e087b50cea 0x122430786130ee6 0x5c008801b0f42))) (q (q (w 0x1304414872b0016 0x352244c8031d8e 0x37343b446458172 0x6c00b80110982) (w 0x1ac627a86b08e03 0x32045308a2512fd 0x20c4503865d1086 0x37fc36b840d109a)) (q (w 0xc7c18b831d10ae 0x288c4268891062a 0x19d466187b512be 0x1d5e162861b0f82) (w 0x37fc33c820d151d 0xb924bfc84d1062 0x1d4c0f7820d1802 0x213441886d30d72)))) (q (q (q (w 0x277431a819293bb 0x25641a7835104ca 0x2a1438987010432 0x1d5c07b80ff12fe) (w 0x1ed451182c51986 0x186c3e086850cea 0x122400587930982 0x444018ec70e56)) (q (w 0xc02380c01b002e 0x38823abc16d1a3a 0x365c1718825024e 0x22443e080f10cea) (w 0x6940d6801f0c3e 0xb143c984c106a2 0x5c00888031d8e 0x3b1c4e184890036))) (q (q (w 0x102c32e8f2692ff 0x1a3c63084b094c3 0x13dc0df8a610a36 0x2eec2fb89b08d1f) (w 0x27a430587731c5a 0x257c3db8831144a 0x330c18b831d0f6a 0x210c30e87c10cea)) (q (w 0x2c18f88570d1e 0x25fc42682c50982 0x3b1c39587a10e02 0x4400d87931006) (w 0xc32005c489002e 0x171c5d7430d81ee 0x18743da895f0016 0xc7c42b868f1086))))) (q (q (q (q (w 0x1c04260848912fe 0x6c3c9872b0f42 0x3b1c40180170022 0x8341d385688017) (w 0x15a624084948913 0xbdc03b468f81ee 0x1c0633284aa80ef 0x200c005872b85f6)) (q (w 0x1814750877292ff 0x4400d897f0ed2 0x4400d8ec5002e 0x49c03b497f802e) (w 0x200c6cb82e3104a 0x1f0433a82c50016 0x6c00887790c3e 0x444bf88c9002e))) (q (q (w 0x27d203bc0170036 0x365c1718825024e 0x200c30f87c10cea 0x25fc46482c50016) (w 0x27d600b801b0022 0x27cc3cb8b3b0b71 0x79c0f589dd0cf2 0x3c5462483d50826)) (q (w 0x1dcc033854506f2 0x39c415e85950472 0x4dc09d820b05ee 0x365c1718a8f104a) (w 0x213441881d903ae 0x1dc162800b1006 0x1edc49b87c10cea 0x1efc55e87b51446)))) (q (q (q (w 0x23244fa87770c3e 0x5c00d801112fe 0x814680882480ef 0x2c401850d15d6) (w 0x277621f83be92ff 0x30f24fac2fb19c1 0x19a41ae853d062a 0x24bc42185010396)) (q (w 0x96412f8349128a 0x25dc401800b05da 0x97e03b88571052 0x214a1a4c60f1051) (w 0x20a41a4825f0c12 0x27d4401407780ee 0x186a12fc8370016 0x6c12f88c912fe))) (q (q (w 0x97e41b80170022 0x257c2b185f51be1 0xe8430c87b51446 0xd7603b85c704be) (w 0x209442385971ce1 0x26aa2b1cdb912ea 0x158c42b878b0fb6 0x14241ae88530c06)) (q (w 0x2c12f83a10b8e 0x1f6c32a425f80ee 0x18b403b85c70f16 0x20921aec60310ae) (w 0xd746dc89751e9a 0x171c1d0800b1b32 0x1dc12f88430a2e 0x273441b435d9006))))))) (q (q (q (q (q (q (w 0xd7612f884306ba 0x36e42b2843912d1 0x215a2b1c5c7040a 0x1e8419785171de6) (w 0xd7446485c71a46 0x4400d825f1086 0x1dc0058803002e 0x288c4af856284bf)) (q (w 0x1da403b861f0f6a 0x97c17d88c905ee 0x6c00888030016 0x18644644077802e) (w 0xd7669188c884bf 0xeaa2b1c0fd1e81 0xeae42688311812 0x3d122cbc0fd0691))) (q (q (w 0x1eda421c5811a46 0x29ba423c62117a6 0x18743db899b128e 0x25d625487a692d3) (w 0x1baa4bfc2f9132d 0x265e16286e51d6e 0x25fa530c62d1571 0x1a0c6854a6f8cce)) (q (w 0x78c37785628d07 0x3e407984e08ac7 0x35dc75682030636 0x1a147888b1b150a) (w 0x78c42688310ce6 0x1e4a270c2c500fe 0x138c29e46ef9286 0x6cc64348318a32)))) (q (q (q (w 0x2f4e6208d5a909b 0x1eaa50dca1b0aa1 0x25dc4644c098352 0x134c3214977925e) (w 0xb1418f8d92987b 0xb8c0368d3c98bf 0x29d40ac8e9d1726 0x3ec33c4a758cfa)) (q (w 0x1fc6ee4c8781ea 0x20ce1628832995b 0x3152664c58b1939 0x17e45224d019a46) (w 0x146c030487990f2 0x347628c80609a17 0x24ea5bdc1ad16f5 0x371a69ec47d0d06))) (q (q (w 0x2c765018947163a 0x356e50189471bf5 0x36e615381ad06a9 0x377633285850be1) (w 0x124a6fdc5451849 0x38864cd89370196 0x3ade22a84d90a5d 0x2c3a623c3b9188d)) (q (w 0x1a1c0ac4b0f840a 0x92a343c06d041a 0x13c0ac4ec780fe 0x13a40094f3b80da) (w 0xee459844e989f2 0x3d361788d709e97 0x1eea7a8c4ed1cc9 0x30aa7aac26f04d2))))) (q (q (q (q (w 0xf627acc06d0266 0x10d422e4f5b8636 0x64222ec52f0a52 0x18aa0c5c18b0626) (w 0x3d7633183138b22 0x125c18a85fb1435 0x286e4cd89370f4a 0x14e27afc5190965)) (q (w 0x3be27b0c4650cc6 0x1f043db8685128e 0xbac15e823a9ec7 0x23ae1d988ea9ecb) (w 0x3a6a6e7c1171b9d 0x6b46ca4e9b8c06 0x312c1d880129b2b 0x11b42328bfc9897))) (q (q (w 0x11bc2338dee9ecf 0x58421f84b09ed3 0x10fe28d84410a72 0x2ba7b5c07d194d) (w 0x2da057c3fd09ea 0x1f9c2268d9500fa 0x21ec56388230a82 0x51c1cf8111095a)) (q (w 0x2d5442c8161193a 0x3c3028e690cc6 0x21f46cc8875001a 0x2b9c43f40b78c0e) (w 0x51e4af8d11125e 0x1c2c6ca8c1b0fcd 0x39a442c8c9d028e 0x366443a800d1052)))) (q (q (q (w 0x5aa05bc0b713b6 0xa5c05c41478226 0x23c63785f10896 0xa9c3f384791046) (w 0x2ce214bc00d0532 0x58c0204ae79682 0x109c215842d0a86 0x2ad413885e903ee)) (q (w 0x21ec0d68f6a8083 0x58e23c84730fce 0x10421581670a85 0xa5c0b18ab50bd2) (w 0x2b9c2e282fd0c72 0x366443a8617131a 0x220c05b88850c5a 0x276c68686630c0a))) (q (q (w 0x338c0b089668083 0xee43c28884816f 0x12c4153807d073e 0x146c0e481610fce) (w 0x26343028883133a 0x1043148ee50c2e 0x3b945bd89da82c3 0x61a0b1c16110fe)) (q (w 0x2b7c0b585410896 0x58a0b3c403011e 0x26340b387e7054e 0x5845b78ee50c2e) (w 0x5860df80410c52 0x6b42c28ca71109 0x58e43d82a700fa 0x3c08980af17f9)))))) (q (q (q (q (q (w 0x21ec0b081bf02cf 0x1f343bf8f1482c3 0x15042328166830f 0x33cc3f341f78cc6) (w 0x19443ef87131b2a 0x276c31681f70a02 0x5840df8e6910b2 0x284428d816683ef)) (q (w 0x267439381f70a3e 0x199c0068b5516de 0x7dc5088b4f10ea 0x39420b0c1610a3e) (w 0x7de0b08095001a 0x59c0b580b716dd 0x7dc31481bf0226 0x2de0208161012a))) (q (q (w 0x21f20b0c5990081 0x2d620b3c60712ca 0x146c28c8def08da 0x198c05b816710fe) (w 0x21d40b187e682cf 0x2dc0b38d351046 0x39a442c804102c2 0x31fc74b40418cc6)) (q (w 0x2de28f8205147a 0x4f4533893110f9 0x140449787d909e2 0x223427785c0827b) (w 0x37ba09ec49f027a 0x21fc28d816189ea 0x38f209ec4c5027a 0xa9c5bd41638392)))) (q (q (q (w 0x2d5405b888482cf 0x146443f81671e52 0x150c220846d1bde 0x216430288830c2e) (w 0x198c0b187e71cd2 0x27046ca4167827a 0x147c0b38a11125e 0x1f9c73488590a02)) (q (w 0x276c09e866302c6 0x58e0a087ae827b 0x4f402084b300c2 0x10405b887e8083) (w 0x18144418b55110a 0x15d2020ce6910b2 0x329c0fe88850b0a 0x2164153807d0d92))) (q (q (w 0x17a42158ab4816f 0x21ec2cc84730a72 0x257c32785c5016e 0xa9c31683530e16) (w 0x6b44ed863910b2 0x208c3f380411dca 0x10609e86051cd2 0x10205bc14302c5)) (q (w 0x1dac68f40418cc6 0x8145da8ae6827b 0x58e59c878f0cea 0x3ad20b3c95510fd) (w 0x182c56341f79c52 0x19d43c4871a852f 0x17060e08c968897 0x266c49b8d2b1c09))))) (q (q (q (q (w 0x39647328dee8e37 0x37ba393cf27133a 0x150a3bfc46508da 0x14647b447858386) (w 0x5823e6c53d0a86 0x70c3e684e71ae6 0x14f24c6c7e70f9b 0x28f64ce8d9d17fa)) (q (w 0x2b1c0ac8c8507a1 0x1c3c43e8a6d0cfa 0xf0c30283530c0e 0x1f343f3807b0366) (w 0x27a233ec041100e 0x11444cd8bc91c2e 0x318c34e870f08ae 0x220c563815914ea))) (q (q (w 0x181c097860510fa 0x221c43b82a5053e 0x1ec0d983c313b6 0x1f9c33e8041100e) (w 0x1dfa14fc8750f9a 0x115e29e85430a32 0x28f422b851902c1 0xa7c0b0c1c5133a)) (q (w 0x19f60d38c62853f 0x58251ec2f91cd9 0xe9c1e841618cce 0x17a415881f894cf) (w 0x2b7e16583d894db 0x4d430388b910f9 0x222c17d88070a0e 0xb9c56f82e29173)))) (q (q (q (w 0x16d449787df0cea 0x18b444388770c7e 0xb041388ace95cf 0x149c3f385c5089a) (w 0x257c4d08acb1356 0x1f443e387cf0d4a 0x21644ed863915ce 0x222c17d880705f2)) (q (w 0x2a4c64542719106 0x3d407d82710296 0x1814303862710fa 0x201c4ed862d0c4a) (w 0x2212138c88b05f6 0x32844ed46259942 0xbec40382f910b2 0x257c54046279116))) (q (q (w 0x171443e85b11356 0x16146ee86070be6 0x2a06445866513b6 0xb0454086271109) (w 0x9c4226845b0fce 0x9c4549852684e3 0x9c644589db0c5a 0x1892313ca6d0be5)) (q (w 0x276c138887b0222 0xbec40382f910b2 0x9c644588b910fe 0x18964ed84d70ee1) (w 0xecc43d8ac713c9 0x14341384771873e 0x374a138c88b0c4a 0x190c2da85b30dbe)))))))) (q (q (q (q (q (q (w 0x19d44a387db0c7e 0x18b43c787870f16 0x1f7c22587d88c4b 0x276c316844b8c9e) (w 0x385a3edc88b040a 0x18963c386251336 0x27ca3c3cbbd0ea9 0x1bcc49b885106fa)) (q (w 0x1e1c56885ff05ca 0xe7c1d384b5024e 0x21f426b86250ace 0x81444388770c0e) (w 0x18962a289db10f6 0x32fc49381390905 0x1e343bd8a9d06fa 0x141c5ba82570eba))) (q (q (w 0x220c2a2862510fe 0x3384315887b0b22 0x8143ed85c70cca 0x222c4ed888710ee) (w 0x17845a9425784e2 0xdf61a5888b04e2 0x2212241c66516a5 0x216212bc25706fa)) (q (w 0x222c13882570e02 0x9c62838cea84af 0x15cc2ba8063156d 0x95c0b0888086fb) (w 0x30a20b0c1671116 0x18344464257836a 0x1d403687528ae7 0xe62312ca370bc3)))) (q (q (q (w 0x143467c47018c22 0x3d9c44084cd089a 0x1e1e28689fe8ebb 0x26c23c6cf671101) (w 0x58443a878d089a 0x1d7444589db0c5a 0x2cf42ff8c0e8ebb 0x1e36316864f05c6)) (q (w 0x38623edc12f17b9 0x22e65f185b90b96 0x2baa27dc59d09f5 0x13ec42c8dcb1caa) (w 0x113421b86ff0f3a 0x13ee445888710ee 0xf8405b83b518c9 0x1f9c7958aef08ee))) (q (q (w 0x6940d881af1476 0x13ec293852d099a 0x194c41487db100e 0x22347a386510c66) (w 0x222c30c87bf1342 0x21d227dc92f13b6 0x994711834f057a 0x372c59e8859045a)) (q (w 0x22046de88eb110a 0x21dc563837909f6 0x194431985f5176e 0x22347a386530b8a) (w 0x1edc49b87c10e26 0x24bc4ed888b0c32 0x15ca3cec3730a92 0x372c42c47db925e))))) (q (q (q (q (w 0x17a4475859d110a 0x22046de85b108e6 0xde43ce84fb0aa6 0xdcc3ed887d158e) (w 0x194c2e286510bea 0x1edc49b888d1e8e 0x24bc4ed888b0c32 0x9b445c44fb8a92)) (q (w 0x21dc27d85510aaa 0x17d43298bb7110e 0x1edc49b86510c66 0x24bc4ed888b0c32) (w 0x13ec1bf89e689f7 0x19442fa888d126a 0x18643db89371336 0xdfe49789db1116))) (q (q (w 0x331227dc60b1119 0x3ac43d479d982e 0x3c9a45cc06700f6 0x222c7a388811b7a) (w 0x1eba493c63913b6 0x288c5d647af820e 0x3bac5a28dee93ff 0x198479384f7038a)) (q (w 0x18e44ed888b1e8e 0x1ed44af837e946f 0x34cc43a437f8c36 0x14341bf4a3b8c96) (w 0x22a21bfc60b1106 0x13cc51d45a18b42 0x1c9c0d285bf146e 0x222c7a388811b7a)))) (q (q (q (w 0x37ba51bc63913b6 0x36f44938a371e42 0x276c4458f471102 0x2eec6f049278c72) (w 0x249a51dc4d5146f 0x18e44ed888b06fe 0x249e562865086ff 0x125a1afc2c106bd)) (q (w 0x7c60f8837b0056 0x311a536c37515f9 0x10ec3294a818afa 0x2f8c284844f0796) (w 0x18e41bf887b10ee 0x31242a8826d1476 0x2af43da895f126e 0x266c5cd87bf1342))) (q (q (w 0xdfc43d86190f6e 0x28ee31c89db1116 0xf2c549c5210ca1 0x1c840808005075e) (w 0x1a4e37e87370d26 0x193437ec43b0795 0xf42326c509089e 0x1c840008023075e)) (q (w 0x381432687370d26 0x17ec2a28a6d15a2 0x2b1c5cd8a3b0bea 0x3d1c24f888710ee) (w 0x1ed44af87b71336 0x220c30c87bf157a 0x276c445837f10f6 0x5244f386938c72)))))) (q (q (q (q (q (w 0x6942df85a093cf 0x3c9c39388751bde 0x22046de832f1cb2 0x276c4458f4713ce) (w 0x1241d745a18c72 0x149a4f3c3cb07aa 0x14f251dc509089e 0x124a54ec5410eba)) (q (w 0x335255bc0fb13e6 0x74a070c4bf01c2 0x19e20e9c2c10cd2 0xc8438e86d51d3a) (w 0xd441a98bc91726 0x1c2c34d86750d66 0x6a44978bc10fbe 0x21dc5ad816110ea))) (q (q (w 0x10c1bf888d110e 0x14044f88127100e 0x12d225fc87b00c2 0x21ec1da84bf0286) (w 0x1c765ad888c897f 0x12cc05b80371b9d 0xd5e08d8356806f 0x1c76280860d0e39)) (q (w 0x30bc2b94037806e 0x2b1401b8880958b 0x2b16303888a806f 0x1d740c84037806e) (w 0xa6405481bb01b2 0x6c46fa89c5062a 0xc040548d8c9597 0x2b2c44081c902e6)))) (q (q (q (w 0x2b2e1a586170236 0x68c0ce84c302ed 0x1b5435486790166 0x6b445588a90642) (w 0xb2c1668acb0fce 0x1f0433a86b305c6 0x221c43b89c30c36 0x16d42a940b38042)) (q (w 0xf64308888303be 0xb9c2fe82cb059a 0x1edc33a893705c6 0x5cc4b9861b0f82) (w 0x844438877037a 0x2b1405988750236 0x2ce01b8127016e 0x6760e382c101b1))) (q (q (w 0x1f6a059c0b30ae5 0x28822b9c7b512be 0x143444087db822e 0x2cc01b861b0ae6) (w 0x4845b64037958a 0x181c38e888a8167 0x1c7613585588ae7 0x181c4b9cb7f1115)) (q (w 0x2204510c037100e 0x101a565c4f1158b 0x312c1c684cb01da 0x11346a787e68997) (w 0x2af41e883cb00f6 0x132c43d86190f7e 0xdcc2598061073e 0x2b14565849d095e))))) (q (q (q (q (w 0x222c01b88071052 0x19ea265c5730c0e 0x6941fb8e9d1eb2 0x14ec28b85110d4a) (w 0x18644408b5b0f82 0x3cdc43d80db1442 0x127420f8393070a 0x201c414888710ee)) (q (w 0x49c030840d006e 0x183444685730966 0x13e4303888b0996 0x70c79c40db8996) (w 0x3c475a87e71ed2 0x18643e086a509f2 0xff4562860d111a 0x201c06d80b3097e))) (q (q (w 0xde303888b006e 0x2d6c25fc5010eb1 0x15ce3348f508997 0xdc43a81c50995) (w 0x2b14306888d09f2 0x37ba01bc6071116 0x1f9a265c5190a36 0x13e61ea807b08f2)) (q (w 0x220426580610165 0xde06d80371442 0x333a059c6251905 0x251c38a40db889e) (w 0x44c0574625926e 0xe5a38ac1bf001e 0x20823acc03b0852 0x273a414c87305fa)))) (q (q (q (w 0x288658c80f9004a 0x18da562cf1902ad 0x182c42b4acb8bf6 0x296e03f8a5a95cf) (w 0x2c4257ec1a902b5 0x204a588cd9f0352 0x1fd258cc81112ca 0x3d1c4454b39835a)) (q (w 0x23b44b288fa9683 0x10f425c8a64969f 0xd3c328864f0502 0x1ed44af87c10e26) (w 0x336c20c8639178a 0x251c18f8a510c5a 0x161c1f24b538f6e 0xfa25b6c37106de))) (q (q (w 0x17e464a4b6f88d6 0x38bc20c898896eb 0x12e43168b570c82 0x1f04389862d0c86) (w 0x1ed44af87b7128e 0x34145ad843d0c36 0x13fe23c84fe9313 0x19b464384811c09)) (w 0x1b403a86b50d76 0x16f7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(3,15034212557),(4,15089819494550180372486),(5,12886237208),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(20,77379554359465331444269218),(24,1153060607929073883),(25,846777897163235461),(27,118211795648564),(28,8412706195644597207193),(30,1008926177728512150),(32,1121520014354227252),(37,53330676514869),(38,106397573627091220791820296),(43,122060220211335),(47,10920801280799883427865),(48,14899929223),(53,4464494909193460293657),(56,1116994422614433833),(59,10939588632),(65,17614360282424961993968521563647033348),(66,178283314408939000453610389508),(70,74960817064825511073480744),(72,7674750854956036792453),(83,1026920227352682521),(87,8301958159063772708997),(89,34439108004986886699923227392420700019599834554386),(91,7932910683750807928884),(94,66522601168916),(95,56631157473327),(101,13134536690778379984932),(102,1013431976714641553),(105,1013431976714641568),(109,1585320400450560032),(110,3099161103420054618116),(111,8376944684264916475840321707745299),(112,2150170652589545835751205056823317),(116,828750302635253896),(117,1044958822098567304),(129,27039163081117694652061855594541856641097146712070),(130,14094897806459651350560),(136,1121523315238314152),(142,7416419867933875028103),(145,210027525890142),(156,15090976935049859096580),(158,941305654742876182),(159,3468379744108309454855),(163,720660063086248069),(176,106114952658996),(177,60480052568105),(179,14362771508),(188,120406590783635),(190,828761847977156758),(191,423365854911217686),(193,29058572313),(195,14056905429558061867081),(197,623988277804270929959900577932),(201,124826092151012864009969687),(206,7674714813513627435144),(231,8120606758),(232,1139538264174731440),(233,1071986468787331217),(234,5192923292768438699446070352977961),(244,13134568224772871004165),(246,10773132750418941878276),(247,10773348923201055662084),(248,6896742252450792412416171626037285),(251,8296198800007900205067312054804486),(252,131407076245678),(253,1026919682631049348),(259,10920936384940078211079),(263,10847144907794660253702),(266,1121527164670107745),(267,126455716831366),(269,15975173134797156794409),(270,207264854622249),(272,1013411081497002132),(273,13909308957866978517030),(277,102762089250996398223433765),(278,1603336999258267693),(279,107598198429891477224464425),(281,15089914069593136472110),(283,30527775292244086959243305),(293,1333122117302255624),(295,391846156487041044),(296,1769972931565568044),(298,1564845),(299,4464548928746804092936),(302,107606942186586264648097828),(303,1693489809132142724),(304,1441205211434917905),(305,102266259734690),(312,68725987008537),(314,72241878047169870420320452),(315,292760366608547862),(321,170427658133519),(323,15680227885003563122702),(324,2535563671855448907461402672087084),(327,9445602263833211363488),(331,9334953320184258535476),(334,1918569481602930360324),(335,77380439947313100276441140),(337,1139532214645293120),(345,837766849014022289),(347,1139536614907412668),(353,1711436585126027349),(356,51177427936563469212387987541813526534),(386,12101424440460393652249),(390,14647097636781151133702),(391,15975429839976319565850),(392,12819341479),(393,140754200338616),(402,32038895677780574549164076),(405,869298644079460514),(406,106115557081250),(407,1139534415212847257),(408,103915996954786),(412,108312969494662),(413,1531291498975887380),(414,1153060607593291949),(416,15385147558010427047996),(418,139100905914530),(419,1135012671898681519),(420,16979877940),(427,990909026278645893),(430,1116972980930379863),(431,1153027620231151761),(432,77379554359468630516039833),(434,80273342496835),(435,262470492295739760873408970758),(438,224307217989731),(439,887298196832829572),(440,896305396087570564),(443,881519697170000552079844253728),(446,1071984270166663345),(447,139101711269940),(449,11953868503918762827780),(452,8560226111637156855941),(453,1013428127551135879),(458,1026937276964864197),(459,954875284611965060),(460,1026932878649892996),(461,1026937276696404100),(462,1026937276964839556),(468,108210962383546307593183300),(469,403595656811166602008797437958),(470,12027736546106405347334),(471,12027736550504854511622),(477,8449622213886123122823),(479,1035941177416278150),(480,112163407962244),(482,886454532439467931273647169540),(486,123160269398222),(487,495449291633590304),(491,954878033323925636),(492,262463237744544753136515039236),(497,8560194582591139094664),(502,720660062952030231),(503,990879889287708733),(504,1567320846489067599),(506,1139534415481462938),(507,15053020595190753755202),(509,923326993851793540),(511,14094843756666717642820),(512,932334193106534532),(514,90717829898260),(515,986377388634980484),(516,10920927381589449818117),(517,119860593524899),(525,12130544221903226470881691335905116169),(529,9445872500153832145056),(543,77379554481079565893968025),(544,1153045214430617760),(549,67077592113190),(555,77379554481079564081823796),(558,871611341004838065631303827472),(573,1711436585125765173),(577,136904701386936),(578,1387154318989631524),(579,11363649242107861958661),(580,1612349146650976263),(582,126035018141782973071532082),(592,517249969098023311461261407400700556984364),(593,10330415394599735599109),(594,589428544549177932143466537935363283165188),(595,175926223011865),(596,56631359103001),(597,140754199969961),(607,1013430876196044895),(608,864780748921446502),(611,9298167940976408625307),(613,8302039254097393516596),(622,262472305979671137239970709570),(623,210015110160455),(624,1072105342360429536326994698265),(628,121510330744965),(636,6653187486188441583237419772575769),(637,125906161991732),(638,1139547059999326328),(639,1153045214564941969),(642,1585320401255964704),(647,262472003526792244406432153644),(649,544979540276461636),(665,1176501089039917271056484411686916),(671,1040449724912836774),(675,262474119626695511910847709250),(678,102762421355449467036540948),(683,8389599319),(689,3726625148993387438105),(692,1531274456545263635),(694,238071984275478),(695,8458527442285725207711897794977828),(697,1013427027905618080),(699,14094357434434529312862),(703,1121527164602982497),(715,1139500321626857493),(720,9335079435273852100660),(721,15237452008780970213426),(726,563016480049553468),(727,14020088513049668362285),(731,1639370194458083372),(732,1639378441399271468),(736,1153027620096901265),(737,1135037413527748780),(742,1648378493358686254),(745,131407076188334),(752,14647043593583743614985),(753,127007083225174),(755,1652879341253935148),(768,1927607717301207090),(785,544961945942671368),(786,15385147566807593812028),(787,77379960363500629437038785),(795,30528992813381748808515604),(802,515045322516465976012119834758),(803,309521885785499986357414895657),(804,126035128835760413234176053),(806,115464517386801925805645892),(812,139104932405401),(813,8449478083853298245780),(821,14647012043646870560774),(822,1751936540138848260),(823,29058572310),(824,1769950938648330244),(825,3547433),(826,3547447),(827,1751958533056086060),(828,1823994134176776196),(829,1842008532686258180),(830,24181209923185865121734664),(831,563000535318757408),(832,1387155418031357977),(833,1391660119116791833),(834,3547445),(835,31132533304909038075691015),(836,66527366266921),(838,940911809669570440879653470300),(839,1531274456545533971),(840,3547409),(841,76472970616624171801018392),(842,3252501),(843,14021128846212858257453),(844,3318037),(847,2629913),(849,3514649),(850,3547417),(851,3189150858733708117910822758813858586238697476),(852,3318043),(853,3350811),(854,3383583),(855,968382781603160185),(856,1013431975708008608),(857,3547423),(859,3219749),(860,3252517),(862,3350821),(863,68727597793340),(864,252559716987521837668862312452),(865,3350823),(866,163284389371945),(868,2398292924906894262280),(869,3481897),(870,29058547750),(871,15237560077027937501210),(872,15385134029617613914138),(873,1783483730447679532),(874,1819512527466643500),(875,1842030525603495980),(876,15495814494059871223834),(877,32038674262801896899411984),(879,170428396429350),(880,1022576255403432186992226877477),(881,3350833),(883,20804984885),(884,4612100396326377136148),(887,58033826394326647114735641),(888,103911969529881),(890,1153058409375146137),(893,2150190453584585897409895756611588),(894,12101564055897871294532),(895,14499618272979467206722),(896,959378884239335556),(897,14942340130748496445506),(898,37480611406061045989883948),(899,3350845),(900,435579043897361968613270922097335309008913),(904,274853519207743932435632537604),(905,3547457),(906,123708816695429),(907,28412966877236173258014740),(908,3252549),(909,8458666062551773356830278761873428),(910,13134568224770857869357),(912,3252551),(913,262472305868950137102397882384),(915,77380587521265689953566772),(917,136902151053465),(918,3481929),(919,2695289),(921,14647120165776485146642),(922,16980222145),(923,14610298737421724516418),(924,1878068121400131634),(925,923334691372802184),(926,1612459097813557295),(927,11806479210458210803737),(930,720660063086346249),(931,122060220710935),(932,80273342496875),(934,7674606730971398152334),(935,693323801554271511112816205844),(937,1787965337157812228),(939,614079015092344711674588217492),(940,116561655931021),(941,563003285574426694),(942,121510062096436),(943,1013420429225042073),(944,9150634525732254580777),(945,51510120437479476006584577754678140981),(946,307041169819187842248950251586),(948,756685010740740136),(949,23690199062),(951,11806208974137992618001),(952,54503033628365639344476548960744710169),(953,1026900988382969956),(955,900800198816596040),(956,954843394345042004),(958,15385071001765033975876),(959,1013429776953016372),(960,3481957),(962,1153045214430625937),(963,563003285909930016),(964,3449191),(965,3481959),(966,567654464948780580064839830327915513741334),(969,864771401797632064),(973,1134987379439861884),(974,13209264929291949719559),(976,963850593599782998),(977,1819515279198765102),(978,15384967400829514850329),(979,1035908187637710950),(980,1860053722890649650),(981,684627416702812184),(982,1008886589873487968),(983,6641516999201036206132),(984,1013431426019229760),(985,15385071001762416369684),(988,3121529),(989,544971293066657824),(993,107605761594952351419375652),(994,107605761594952351419375657),(996,119996218156275477900427289),(997,1040455222470844551),(998,9445746393865029558324),(1001,105564056264824),(1002,15385039458423552778281),(1005,1013427024415604872),(1009,1117012568181407864),(1013,1441220604597805088),(1014,20804460594),(1015,900803498021822473),(1021,1711436585125814331),(1024,1040449724912705683),(1029,5192871331630129752722565481676976),(1030,29059375154),(1038,56494705102122083274512523221138948116),(1041,1153045214564393105),(1043,15053034108739421585474),(1044,9298280511169976664088),(1045,8117526769116613181588),(1047,981901280825409620),(1048,9445746396066402181280),(1049,25703129110),(1050,1153052362061512813),(1052,29058572326),(1054,9445602261634255159357),(1056,563003284097769510),(1057,1040457421494182009),(1058,9445602261633180606513),(1059,68727597793372),(1060,8117526769114734035005),(1062,10330469437794794242065),(1063,2211017883516157902312198535028742),(1064,1878069770868924493),(1066,16711688361),(1071,8389320757),(1079,732948758531360015135107252228),(1084,4612231004563861577748),(1092,93091900287288364071419924),(1095,1035946125218201747),(1096,66524480446484),(1104,1441187618040913952),(1108,66524816048160),(1109,175926222905361),(1110,1013420430365892744),(1112,1026940575633997924),(1114,1153045214564942031),(1116,574472187537704123860321968137),(1117,139104060408001),(1118,20804157465),(1119,1153049059767722065),(1120,11363649248705133256724),(1121,25637544058),(1122,14430027799),(1124,1116972980930379896),(1126,15385147566807594008612),(1133,1044958822098583748),(1141,1040455223410761924),(1148,1819512526996881452),(1154,76473118393301974413525168),(1159,1333088032240345093),(1163,10920801290145732263953),(1167,446468079618549588933752905927079955136520),(1169,227056332455986),(1171,14094915813161847996484),(1172,29319919473846178935914504),(1173,29319919527889374464344072),(1174,846777897163497605),(1175,25636610142),(1176,1540282755446382614),(1177,14021056788617746849869),(1178,25636356179),(1179,3416421),(1180,136897519493157),(1181,1387155418501259289),(1182,3383639),(1183,3383607),(1184,2547993),(1185,46733606690841),(1186,25636610145),(1187,3416445),(1188,37783433305411993916112928),(1189,923346238124015764),(1190,6287809440369762416709180925820934),(1191,3210116313278843133972),(1192,5679282685921314877181950060199942),(1193,210027525423126),(1194,87),(1195,63476924608178565469458703892888043526),(1196,20804182038),(1197,20804460597),(1198,12544348973408069525524),(1199,3383679),(1200,8523332621290513440921),(1201,7674750867053080682629),(1202,712789),(1203,1013428127551529110),(1204,4612231013362102345748),(1205,833250051756654632),(1206,23690330206),(1207,633897237842002364171157274676),(1208,12147720312),(1209,1116991670144368665),(1210,69518621680665625080029209),(1211,9150242659781672149086),(1212,4612231013362706186300),(1213,2891897),(1214,3468402264857574031380),(1215,1153058407294967977),(1216,1715907196182986784),(1217,194071990485086),(1218,9445854489600122683432),(1219,60479649620016),(1220,37783396452460639445065788),(1221,15385147560759206117436),(1222,9445746393865028796432),(1223,21542944862),(1224,3121461),(1225,463918595274252313),(1226,169881459138601),(1227,11400551763843016368132),(1228,208924121587804),(1229,3416405),(1230,1153045214095073440),(1231,1044962121573015718),(1232,3514721),(1233,37782732275078602449920048),(1234,238718270457430036),(1235,127008023060630),(1236,833231906056503320),(1237,210015110414430),(1238,25692699239112873404039188),(1239,981897982155882520),(1240,67076719509569),(1241,3407993),(1242,2531449),(1243,34714098371530974360876913147404806476809793323014),(1244,1860034480363323417),(1245,25636610158),(1246,9445746397715199697049),(1247,1153058407294869673),(1248,3137857),(1249,2629753),(1250,66524815949856),(1251,210560839188512),(1252,549499632041197600),(1253,2629943),(1254,136904298799288),(1255,66524010545172),(1256,990909029768831124),(1257,8523364146484817838214),(1258,1153045214430625985),(1259,1153045214430568601),(1260,169328347742228),(1261,16711122996),(1262,1035942826683719814),(1263,1153060608197492924),(1264,139104864895060),(1265,16979525716),(1266,12101392913613734617113),(1267,812187196989031197201966637124),(1268,262470492037476332793191841836),(1269,109959216431156),(1270,7933005284632488460420),(1271,115464959982556156892053524),(1272,118210990096519),(1273,32039670540121858879045636),(1274,136902688120985),(1275,19647258394216945212899348),(1276,107605761594955099728412677),(1277,4612100396326712680473),(1278,563003286044246048),(1279,1860043277530087465),(1280,70126110207819738898301060),(1281,3416373),(1282,1153060607593390268),(1283,140754468577468),(1284,14020088513049064284205),(1285,30528992889953937791459348),(1286,495447640419729440),(1287,3514709),(1288,6641553030194527731764),(1289,7822144650911939199040),(1290,7895931627206777421888),(1291,8560158546095726952584),(1292,88520954478656),(1293,69291202203611429227845843461616115732),(1294,3449209),(1295,1032498819066746063026261762116),(1296,10330721645971466559493),(1297,3383655),(1298,25636380763),(1299,25636356147),(1300,122106119944511073196294188),(1301,9445872500154973159629),(1302,1531270607113969684),(1303,106115020038280),(1304,8781695137908314874032),(1305,9445804950007913750725),(1306,9445746390018014355616),(1307,126043503657569877840535629),(1308,11363487112520941248532),(1309,1585320401323024457),(1310,1153058409308233897),(1311,869287647755051080),(1312,9445872482560236716185),(1313,292766964483670048),(1314,563017031751532604),(1315,2398346974700297814048),(1316,2398346974700297781268),(1317,292766964684947476),(1318,7416311777694326096017),(1319,169882935853116),(1320,208915598639164),(1321,53174312712632994286043690602081034300),(1322,208915598770236),(1323,563000534983131174),(1324,27716984929),(1325,4464440867097980248089),(1326,7121289990348647751840),(1327,828750302635163781),(1328,563009331411779616),(1329,1153045214564843725),(1330,274854729019115366590001463342),(1331,12101528023251822903303),(1332,8389320789),(1333,175928370536496),(1334,12544222866021097775177),(1335,1121520015763841193),(1336,29319919473868721944264712),(1337,8412616123095850721344),(1338,8539156908491013134474557767491606),(1339,3137847),(1340,67076517937190),(1341,463926291520200745),(1342,4464575992129231691817),(1343,4575283464424686755886),(1344,127008962699471),(1345,37783433305410893599178784),(1346,169328817643556),(1347,14610375307411482837058),(1348,12027736547755672788998),(1349,175932665503792),(1350,123709353959617),(1351,20804182054),(1352,13134536697924198768681),(1353,1720442134375145553),(1354,175933739245628),(1355,1071984270166573224),(1356,27918311521),(1357,68725987049552),(1358,9445746397713320378420),(1359,9150490368207477612664),(1360,10920927384338698674214),(1361,15384967400829514850324),(1362,25637412989),(1363,208915598770268),(1364,68725986705446),(1365,25636380731),(1366,9297843613622644031512),(1367,13134568224770857803817),(1368,4612122914324849532953),(1369,20737073190),(1370,77380550686333686760734924),(1371,56494339984083571455687906377395773446),(1372,4612235516959917572128),(1373,1787965337627713540),(1374,3514697),(1375,990895282450432021),(1376,68725986730022),(1377,14429184023),(1378,693306874489584320478529634324),(1379,8412616116498780954676),(1380,12101424440460527869977),(1381,30528439411059537521967124),(1382,13909259409475521249300),(1383,77380550686333686760472748),(1384,12544240884268099321929),(1385,12101519022649973981192),(1386,66526963793945),(1387,1013431976714698945),(1388,4612149942519683522601),(1389,32644723813294625893433412),(1390,14020088513049064480837),(1391,262463237486290336104581316612),(1392,3800484180132679155720),(1393,11363577184513824161817),(1394,46732801212441),(1395,15369265276),(1396,12986944723789992796192),(1397,25300811814),(1398,53332018634777),(1399,8117414157133347430533),(1400,2398292924906021765137),(1401,756683907134595081),(1402,20804059161),(1403,1400637077976154120),(1404,171154379704025096),(1405,27808503967456346931142676),(1406,1261043631469527048),(1407,35736678244360),(1408,14508622639543973983731720),(1409,20892868616200),(1410,13134969048988199067689),(1411,2398292919958219440148),(1412,1044962115263848473),(1413,66527634972710),(1414,88516390723609),(1415,1396172512890789910),(1416,292760365736050696),(1417,10330505466592283009046),(1418,4612122915425703338009),(1419,153933775577096),(1420,117661972496408),(1421,10920927384338228887560),(1422,126035128835757662777286697),(1423,89464237222577360865640473),(1424,62870046267194771252543621),(1425,8560226109437932413073),(1426,905324690909896837),(1427,10920927390935567114248),(1428,117661972824128),(1429,1013420430366113928),(1430,3121509),(1431,1607853794636169276),(1432,123709488226502),(1433,123709756727494),(1434,107606942186582415551791124),(1435,8302025731202809495692),(1436,1008885487811174433),(1437,1860055372158091323),(1438,33551491928950896100589612),(1439,60479649800217),(1440,136353804615732),(1441,25636610135),(1442,9445872500153832251552),(1443,262474118076930293647676858374),(1444,1153045213625295008),(1445,140752589529248),(1446,1153045214363574432),(1447,136353804877944),(1448,117107921231941),(1449,13909408037609945964597),(1450,136904701649080),(1451,68727597662268),(1452,1153045214430625945),(1453,8389599326),(1454,127558852092039),(1455,8560329705424642711685),(1456,9445804948359787126960),(1457,1013430327111630998),(1458,127008962560166),(1459,8191322751508778467462),(1460,1873557925038669862),(1461,549499634591768623),(1462,69822882403525879189782660),(1463,1044947826982289544),(1464,8301827554674377588872),(1465,1612345298226036774),(1466,8255381542),(1467,210027525423129),(1468,1153045214429700129),(1469,841887784256970507512711421961),(1470,9298185943824139460677),(1471,8120967193),(1472,37480611392548597437677612),(1473,544988885588246553),(1474,7674750867053080682641),(1475,119688268305299409180672066),(1476,1071983719337238694),(1477,76472860093845647872565441),(1478,549492487162134560),(1479,53332421550112),(1480,123709890871459),(1481,20803952659),(1482,1261025489527668755),(1483,544961945942654984),(1484,70126110207823587592184006),(1485,1531277205727518788),(1486,1121520015763038241),(1487,3579091739247865233428),(1488,9150544409203177455736),(1489,414377897109954580),(1490,13134536697925339521029),(1491,107599010086635118155767844),(1492,25636462686),(1493,307041169782294350802996265026),(1495,25636487265),(1496,8302025743298712903840),(1497,981897982156210240),(1499,25636356155),(1500,99135643833552435346219033),(1501,1878056575655616589),(1503,1724930336477102102),(1504,27716730902),(1505,3579091739247529689110),(1506,208924121587772),(1507,70126110207819738898407560),(1508,1441220604597854240),(1509,208915598762076),(1510,66524815949841),(1511,1711436584052031547),(1512,235851754471456),(1513,118205889585205),(1514,1612345298226110505),(1515,210014908588079),(1516,5839167541),(1517,210013029539887),(1519,103912238424156),(1520,1387177408666705956),(1521,37480722203628425615786028),(1522,1603340297994674249),(1523,544953148775776276),(1524,12147720276),(1525,210027525054511),(1526,1008926177124515936),(1527,1071984270166909129),(1528,1765472083670319150),(1529,32038895664264827462058000),(1530,7121289988698641997972),(1531,262470492148165807733977137168),(1532,127008492937417),(1533,544988887400448032),(1535,25390246441303524251942918),(1536,1612345298225651719),(1537,12101501001654058819601),(1538,544991083806138388),(1539,124826092322168343896670229),(1540,5608467797629437747233),(1541,68725986828341),(1542,170427591024662),(1543,15385147574503101579341),(1544,114859759342597481028755488),(1545,123314344747336099095494722),(1546,1711436584052072507),(1548,1135026966690889852),(1550,8120606745),(1551,544994935452770340),(1552,6896281739058667973788143892611076),(1553,13208332681420103868489),(1554,108211847827261846859669536),(1555,13134545706772720951337),(1556,544953148775759880),(1557,544953148775776264),(1558,139103322054809),(1559,8389599329),(1560,1639378441399312433),(1561,1603340847884836932),(1562,19646815640836177815306257),(1563,1603336998922854436),(1564,139103590645953),(1565,2398346963153747886100),(1566,14020088513048997437500),(1567,3088713),(1568,14966300793),(1569,25301065825),(1570,25636487227),(1571,127558852731087),(1572,13134536697925339783204),(1573,8043748802220925706402),(1574,269902968788186869195566759980),(1575,269902968788186869195566759997),(1576,33551602663459632861003820),(1577,14905446628855839596585),(1578,981902380337037398),(1579,1121523866067132513),(1580,549490835948273696),(1581,7748142940296344128765738736795692),(1582,1531274456948449348),(1583,562985691106246678),(1584,10134429749),(1585,24181209923189713613799432),(1586,60150036960040899428024454),(1587,66524816048153),(1588,122060220317767),(1589,122060219670551),(1590,463893303755218952),(1592,8560329699926614810760),(1593,1040449725382860936),(1594,1117012568382709880),(1595,20871880801),(1596,9298185888846745747481),(1597,1585320401323024416),(1598,262470492037476332790977060868),(1600,14942340134597927993410),(1601,14610298741271156064322),(1603,14942245541958624911366),(1604,11474018942780788867080),(1606,12987070831176427241489),(1607,9445602263833815416977),(1608,127008022642823),(1609,455616642962588512646844817481),(1612,292766964685078550),(1613,1040453574143320087),(1614,1044962120431894662),(1615,680096876355780640),(1617,1044949476249747589),(1618,16979255349),(1619,3800322039550977507336),(1620,238051180060713),(1621,3800322039550977507350),(1622,84627943648308485461057558),(1623,7674750867053080666247),(1624,8117490733720645304465),(1625,15053002578593220976646),(1626,12986944721041146568736),(1627,106397573627092320303743008),(1628,15089670863666976956420),(1629,1441187618443624493),(1630,108210667235642776568061984),(1631,13134644785966536564809),(1632,544992183317766166),(1633,170431214927919),(1635,421967749342159459622477478531062644752388),(1636,9187518990735486812294),(1637,12101555048698482335814),(1638,11806208974138261053457),(1640,881501563282706316697627066372),(1641,139104060448961),(1643,12544240884268098854917),(1644,563016480049487932),(1645,14020088513050138124341),(1646,7932928713543084351635),(1647,68009936535594184767242373),(1649,9445746393866841956512),(1650,20871856238),(1651,1035950524204638342),(1652,66524815949849),(1654,1044961020786016365),(1655,9445777926760882086064),(1656,209461327659033),(1658,9445602263833614033049),(1659,828750302635262087),(1661,756688860038086696),(1662,9445795942809799827632),(1663,12544240884268099248148),(1664,981902380337037433),(1665,8188272750),(1666,8389599342),(1667,1153045214564786336),(1668,1531276106215890964),(1669,123709488226439),(1670,136904768757944),(1671,1720443784515035223),(1673,210022761750653),(1674,8523265057948307865736),(1675,1612356293946564646),(1676,9445602263833614033056),(1677,1585320401323090000),(1678,123709756727431),(1680,544971292194111510),(1681,991319),(1682,8255381526),(1683,8120606742),(1684,544994935318528068),(1686,169328817643540),(1687,999917324977979526),(1688,981897982155816976),(1691,1914069978505052168),(1692,1121520017173348545),(1693,4464598510126361813012),(1694,3210116313280722411545),(1695,1121520017173348512),(1696,2251609936497483573855380341899308),(1697,1153060608667254977),(1698,828755250907390085),(1699,1153045214564942025),(1700,120960574890117),(1701,1040455223679312073),(1702,1153045214564941977),(1704,1139534415682830481),(1705,14899929111),(1706,1031427680908943513),(1707,210014841978902),(1708,12544168821175362166809),(1709,15385147558008749203492),(1710,66524815892497),(1711,1261043631469543432),(1712,1585320401457225760),(1713,1116976830227726456),(1714,8412679160296561352741),(1715,20804984882),(1716,9298059812248247607377),(1717,2150158272886700134584118252052486),(1718,869295893421129864),(1719,71335183682455599869984942),(1720,7416419872881677353108),(1721,9445746393866841620625),(1722,67077121941551),(1723,11363649242107862130708),(1724,14430101654),(1725,8301904129062719373460),(1726,436900847075991577),(1727,20804182041),(1728,1387164214124421140),(1729,29058850869),(1730,391858252256026646),(1731,8560118009301034123397),(1732,9445746396615688069273),(1733,237502900961340),(1735,563000535318700064),(1736,8191322730618124664967),(1737,292766964483620886),(1738,175926222856209),(1739,170431214952489),(1740,1121523865665151129),(1741,1878068121400131637),(1743,175926222913561),(1744,11363757346092111798297),(1745,8560050449808729710601),(1746,1044962121572753543),(1747,136904701452423),(1748,1153045214430625887),(1749,1013431976714576032),(1750,1013411081496985736),(1751,10330505479785952755729),(1752,549495785696673833),(1753,1648378493358686257),(1754,990909029500002437),(1755,13134536681430517702697),(1756,1441187618913329169),(1757,1153060608667295932),(1758,1157564204535513140),(1759,12101424440460393488389),(1760,130857387474983),(1761,1035947774888738918),(1762,1153045214564884640),(1763,11363649245956354228265),(1764,10920927384338698674184),(1766,66527366127657),(1767,123709353918617),(1768,828750302635278483),(1769,945823066051963421149261938732),(1770,170431214854169),(1771,945823973447362953717261746220),(1772,1333122117772058632),(1773,463926290513526825),(1775,11363505130768278126597),(1777,1035949974515990728),(1778,170439202234421),(1779,1153049061915754607),(1780,130857387212871),(1781,123708011618473),(1782,96725429056282854917668884),(1783,981897982156111924),(1784,1720442134777831503),(1785,153933305774088),(1786,66526963572796),(1787,981897982156013608),(1788,6973432260398871388180),(1789,108211847827263496127111200),(1790,170427657920531),(1791,14905446628856040955950),(1792,2150098845719447346883892655210500),(1793,815239503753166984),(1794,12544240880419607224340),(1795,8264952076524132671509),(1796,126034243319974085320417305),(1797,4237626170582651432904893260144566382616428548),(1798,1013420430365892761),(1799,1603338098971279396),(1800,9445872506202152616098),(1801,14905203422929881440260),(1802,1531292598890307652),(1803,12544348975607361216585),(1805,9445795938959898312873),(1806,1008890439170834528),(1807,60755385385630143480086664),(1808,126034243351505880654315556),(1809,9445804946159153053865),(1810,11363649248705133297709),(1811,8032676040055618502021884586524738),(1812,15089819494548301324294),(1813,37480611550193828399530053),(1814,15385048483766427336781),(1816,141302344679488),(1817,14094753691269427855407),(1818,1477231810236194886),(1819,56494339979131811446129347815173931014),(1820,127558852403366),(1821,1117016417478754424),(1823,1139534415548121233),(1824,136904298660009),(1825,9297920205609078169724),(1826,6789217066326187851929),(1827,1720502616507859066),(1828,2150158272886700134584116373004294),(1829,69294284765881451651647282066041192514),(1830,123709890871443),(1831,1157564203729944616),(1833,210014908571687),(1835,15827761329388399509577),(1837,10330505457795518857223),(1838,391859900852379673),(1839,74961702832839809687953528),(1840,126033652911562739270451205),(1841,32947139744644019507281964),(1842,1153045214430601376),(1843,9445795942808457650352),(1844,136904298537113),(1845,8302030248547540205592),(1847,77378373727307819205804185),(1848,1044941228771451043),(1849,4706083584322330994628697534021797),(1850,9445602263833815416865),(1851,32522202726094008448461711847363246010570252075074),(1852,614081131044552416202563977232),(1853,9335169517714511872120),(1854,9445872500154973159584),(1855,37480611406061045989883941),(1856,54503702581409386520854173716939063300),(1857,486445391383273513),(1858,3800484189479333339156),(1859,3800267996355449110536),(1860,1333162799232483336),(1861,71939646596699985308696598),(1862,12101501001654058950673),(1863,136904834859108),(1864,10330613552982870097937),(1865,30528513261094473547677716),(1866,5192923324204937773005101417627688),(1868,11474338740140002156585),(1869,16979525732),(1870,1261025489527685125),(1871,128108607766600),(1872,463926292661051433),(1873,3468280652822080651284),(1874,2515288691101253948370709012561964),(1875,238048294379556),(1876,2150098845719558045365482201071620),(1877,1044962118418350151),(1878,11363757328498919055401),(1879,3468280652822080782356),(1880,10920801280799883444231),(1881,1121520017173192864),(1882,10330505479785952739345),(1883,12987070831176427577376),(1884,1116976278525190177),(1885,1013429776953188485),(1886,11363433067675876753413),(1887,74960189938586197033009272),(1888,945823670625571699057339252780),(1889,17613995112394178188941906138840055814),(1890,1121476580557750356),(1891,10920936402532599889945),(1892,17614096554156082120668583234478899241),(1893,4464440851152645595156),(1894,1787965337493454852),(1895,1026935627428962436),(1896,1387141674538803220),(1897,2072663),(1898,139098422149144),(1899,8302034753246813429905),(1900,15385471822129722204201),(1901,999920077381402771),(1902,762596453855854163665327636486),(1903,170427859460137),(1904,633901772974222060490687414333),(1905,1387164214594281513),(1906,1121498022309003316),(1907,9150485859658302169097),(1908,32038895664264827327799312),(1910,8302016732800855769112),(1911,141304223694912),(1912,4612235516959917514777),(1913,68727597809758),(1914,10330559516384881221654),(1915,1121527164602753222),(1916,7708078290577981584557795260669972),(1917,1157563659410440288),(1918,252559716987521837669197955076),(1919,1639370194458026028),(1920,963875881762857024),(1921,105562780213273),(1922,117660630065216),(1923,16979525719),(1924,139104865665144),(1925,954843394345042007),(1926,14362632313),(1927,123709488226505),(1928,89464237222577361268318233),(1929,725146062138015752),(1930,13134568225872584286281),(1931,15385071002865149583433),(1933,557138912068617926376649146470),(1934,8032775134194596109512938606673952),(1935,1139534414541824193),(1937,981902380739707084),(1938,56497869158021764166160151371535556628),(1939,1153060607929049303),(1942,1010196854899879905402200621122),(1943,56497869158019043824780075127055523860),(1944,886449696736189497494751879175),(1945,299613528476544790095561170966),(1946,170432422879279),(1949,10330505465492771381255),(1950,54709280390386419569008733),(1951,6653194914736109980405179775090713),(1952,102762421292392473237463060),(1953,127558852591779),(1954,1044962120633180246),(1955,117659824758836),(1956,959356339216719933),(1957,127008694264015),(1958,7416406362082795241620),(1959,463926290983329833),(1960,1153045213960839328),(1961,269902968640626434002379194434),(1962,544995482657988640),(1963,14295523452),(1964,544975689233932295),(1965,20771337532983820851159295846537904132),(1966,136904567431352),(1967,123709756727446),(1968,1121520017173348559),(1969,933476915768205935775851126804),(1970,8560158544446459527332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2670142 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179a55bcab70935 0x19022f3cdb31e6a 0x2eb6190834f04d2 0x38d455384131995) (w 0x1efc55e87b7128e 0x14642a04bb58c32 0x130626087d2977b 0x2bba3e9c6031e11)) (q (w 0x13dc6a84aef8376 0x2be00780ae97bb 0xf125fec5a718a1 0x102c78d43c5858a) (w 0x306e1bc8e20982f 0x2bc261ac2a71869 0x5245624af1854e 0x1a1e0998686958b))) (q (q (w 0x286a5e5cbcb1e39 0xa2c05c4a1b81fa 0x2232068c0d901a2 0x341a145c82101fa) (w 0x3cca628c6690396 0xc846664c6f8642 0x28ce5198ab498ff 0x151e49185470e71)) (q (w 0xc8c52a826d1509 0x1edc4a387c10d0a 0x321626b8a449247 0x322e31784b90c85) (w 0x325623684651161 0x2d0e5a189c1094d 0x56c0ac81331c51 0x2ba622a8ae8992f)))) (q (q (q (w 0x1b433d8e291729 0x228a036cc9700ea 0x50c3d64b959e0a 0xc2c1714c978282) (w 0x16062c0899e8617 0x55a4cfc965119d 0xf62650c07301f6 0xb3416585f9175a)) (q (w 0x70c27b8e3e998b 0x1bc63788a069997 0x146c29d4ccd8cba 0x348c3e94ccf88ce) (w 0x146c7b04cd591ea 0x33ae0d688a899c3 0x281c18a833f113a 0x180c48c8ccb0ff2))) (q (q (w 0x22d628d88b49997 0x13dc7938ccb1b86 0x1a72665c65d19aa 0x30aa66ac3791436) (w 0x33ce03d81a7025e 0xc1718cc505cd 0x10dc21a89aa998b 0x248e491861c99f3)) (q (w 0x23ba675c31f19d5 0x30624a1c6071286 0x17845334d1189ea 0x12041d4873713e6) (w 0x259447e4a6788fe 0x34ae3038d1f91de 0x208417c89431149 0x147c77d86f50c56))))) (q (q (q (q (w 0x1bd6439859b13b6 0x203625a880d0fbd 0xf52699c4f11a8d 0x24dc6244d3596fa) (w 0x2c9c0ef86c71a9f 0xb9c2fe82cb07b2 0x161448d41df85c6 0x24e44898b7d15c2)) (q (w 0x23bc37a80670c0a 0x2b864e6862b0c0e 0x5cc09380f11349 0x24e416281bf02e2) (w 0x269657086f513b6 0x3442570c60711dd 0x6fc2a08bbd0a36 0x3062593cb591a56))) (q (q (w 0x6fc29e851908da 0x2c9c69589a5087e 0x2d342328c18887f 0x2c9c21f84210a6e) (w 0x2540a344219a56 0x147c77d8420828f 0xf7c2128b988843 0x14de2b18912887f)) (q (w 0x1bdc039878b0789 0x78c36282e5044a 0x223448982c500e7 0x108441086090c0a) (w 0xf124d2c6f5040a 0x1bcc5018d7701f2 0x2c9e37b878b0d96 0x1084410812f1349)))) (q (q (q (w 0x1b9423e89b8934b 0x444340839f11fa 0x276c49c88ef1992 0x1bd410c86071b4e) (w 0x269448d84211042 0x269649f8d7e9273 0x2ef66bb89b98dca 0x276c489856315c1)) (q (w 0x1bd449c88df0c0a 0x2cd2210c4211042 0x26b249cc99b126e 0x2e4c3364ae19d26) (w 0x383c0158cd10d6a 0x312a59ac9370a8a 0x4646d64c198d62 0x464084879a9993))) (q (q (w 0x24f409c89309a23 0x35dc4d686e50702 0xb1423e813f0012 0xa9c364413983c6) (w 0x23c043879a8d93 0x24c61d98b22811f 0x24f60a181410f35 0x3d32695c1bb0ffd)) (q (w 0x23f408a892d127a 0x24b630a88ef12ca 0x354646f8df5062a 0x76c09d8e0f041d) (w 0xb7c126830b0dbe 0x1b0c38381150652 0x2df450f8cb71826 0xb3c46589211226)))))) (q (q (q (q (q (w 0x1edc49b87c10cea 0x18743df89a1157a 0xf0c10c861511de 0x99c18a8d55062a) (w 0x1c4c0d889c506a2 0x3b02107c61d0f82 0xa8414d8df512be 0x18744e288730f6a)) (q (w 0x6c41678921041e 0x2e02107c50d114a 0x19d41a8830b04ce 0x271469087c10e26) (w 0x342194c1b10c3a 0x1ffc23a80a91e1e 0x6fc43989c31b2a 0x248419489090ebe))) (q (q (w 0x2540a18127059e 0x23bc4b288fd127a 0xbc449643298c2a 0x17762ee8bee8d87) (w 0x24246a883371149 0xbc47a6893d1992 0x23bc4b288fd0786 0x454361809f0c2a)) (q (w 0x83a361c609124a 0x1d7e36188df05e2 0x5bc721818101dd 0x1d7a077c2f105be) (w 0x57c6648909066e 0x259447e80ef127a 0xbc416f861511de 0x5cc66e8e4281df)))) (q (q (q (w 0x23bc4b288fd01de 0x34d2077c2f10c2a 0x19c04c8d690c26 0x185447786c311be) (w 0xbc40de820e82bf 0x57a0c0c6c311be 0xbc40c081690e5e 0x23bc4b288fd127a)) (q (w 0x57e07781f30c2a 0x24f40af82211211 0x259447e80ef03e6 0x3be30a88ef05e2) (w 0x3bc0afc6091249 0x11fc240836681df 0x3be08a80ee8303 0x60624d81810929))) (q (q (w 0x5f208ec1430239 0x23bc4b288fd0286 0x87448d417d8c2a 0x23c0a18e02841f) (w 0x3bc4398d5d0ffe 0x1854477896511fa 0x5f417688a5002a 0x8144d3891a802b)) (q (w 0xecc107408f95d6 0x23c28084b1073e 0x186c4b288fd0652 0x185447780ef10e6) (w 0x259425988fc811f 0x244a0bec61511de 0x15d40338ad30afa 0x246c0b58de90b8a))))) (q (q (q (q (w 0x194c0fe82050b8a 0x34440be850115d6 0x2af43da895f002a 0x3bc439861b0f7e) (w 0x23c46f861511de 0x144414e881c811f 0x14342ff82cd0406 0xb8c1738021087a)) (q (w 0x49c49e8d571782 0xb3c4658921011e 0x19d44b288fd0292 0x257c3db899b0f82) (w 0x3bc439861b0f6a 0x24f2047c61511de 0xd66bd8173006a 0x2fd401a850d1211))) (q (q (w 0x23bc4b288fd066e 0xbb400a8d110c2a 0x5b201ac08f114a 0x229417680350246) (w 0x1ed433a895f011e 0x54688861b0f82 0xa9c695401582be 0x5443981a5138a)) (q (w 0x6f40af80ef114a 0x15146944015802a 0x381420c89f2806b 0x27ca047c3790936) (w 0x136c39140ef974a 0x314155412389a6 0x89c1128265181a 0x2aec371806d0406)))) (q (q (q (w 0x10cc39b83f70ea6 0x2af470b8bb913ca 0x1a94339899b10a2 0x1f043db87bf0cea) (w 0x23f430488fb0c36 0xde447b88af0c1e 0x21fc07a80fb00fe 0x144714417d81fa)) (q (w 0x1c8c0d9884d02b2 0x385c5dc843307ee 0x1efc4cd8851157a 0xde43108a5b0f6e) (w 0x52c0ef420f80fe 0x2c5c07d80f500fe 0x23dc03f86a50cea 0x1a9403f8afd115e))) (q (q (w 0x158c307887e8443 0x1444fb42ab91fa 0x19ec0d982a70c7a 0xfdc0918ba50aa2) (w 0x10cc20885fb0902 0x2794702849b1c2e 0x1cc43aa87831772 0xde447b88af0442)) (q (w 0x21fc2a480a70556 0x19a42a143298ac6 0x23ea208cbb9089a 0x2af43df861f0c12) (w 0x126c26681c50822 0x152405388f106f2 0xca444b856310fe 0x17ec65f80ee8653))))))) (q (q (q (q (q (q (w 0x1d543528df281df 0x2b42194c07f0652 0x1440778753170e 0x1e0c5dc89e50866) (w 0x5f411087310eaa 0x23dc45780f501f6 0x3922077c2ab06f2 0x10462a283a7197e)) (q (w 0x2b42361ce291965 0x1b8e65f84db0bf6 0x117c0d982a71601 0x14c37186ff0e82) (w 0x385c21984110d86 0x1d543c18bb913ca 0x3bc11080a70e62 0x21fc155832902fa))) (q (q (w 0x23dc457807f0ac6 0x24aa077c3790a92 0xdc43e417d80fe 0x9e421685c28443) (w 0x16d42e4832484f3 0x2a9c32189ab176e 0x115c54e84cd0a02 0xd2c443862d038a)) (q (w 0x1ed44af87b7128e 0x22141bf888d0cd2 0x58430b8b410b0e 0x16d41168a548557) (w 0x3d1a192c947126e 0x882194c88b006e 0x198c14f422189ae 0x10460d387c8853f)))) (q (q (q (w 0x7960f28dc10449 0x10b618c82cb1b25 0x386a1c9c3930939 0xae4159472f846a) (w 0x11162228ab48567 0x198c2cd84af0c0a 0x201c6a98af08e63 0x21d44aa887f0082)) (q (w 0x1cc442c861702c2 0x1f3427387e71bde 0x132c29c89db0c72 0x1cc64aa887f0cc6) (w 0x255443f829f10f5 0x10ac39780ea853f 0xb0c0bb472f884a 0x33f436a85b10d52))) (q (q (w 0x67c2d78299181a 0x1acc4a383531726 0x1f7c3eb87130cea 0x18b4497812f085a) (w 0x115c29c81a50a02 0x21d44ed88870e5e 0x104403861702c2 0x21f42cd87310cc6)) (q (w 0x390430288830c0e 0x14ca0cfc95510fe 0x3a742d78c0d1e76 0xd4c1738b931b5e) (w 0x19d43528947085a 0x1f5c0d4812f0e26 0x201c280892f0fbe 0x21d44ed862d0082))))) (q (q (q (q (w 0x21ec531861702c2 0x8643028883033e 0x2632020c7310cc6 0x21d44aa887f1b2a) (w 0x14044c7861702c2 0x216453189db0c5a 0x10633187310082 0x1060208473053d)) (q (w 0xe220cfcc870da9 0x82c2b54097812e 0x6c42868b8c853f 0x220411089da8713) (w 0x18b41c442218082 0x21d4020888108af 0x276c110861702c2 0xed404d8c648083))) (q (q (w 0x106020816682c3 0xc8415089810b5d 0xfdc2db82c28443 0x12e432842c38f32) (w 0xeba319c7650c66 0xf441ea87250866 0x3342398c14d1c52 0x381403a8b7b0bf6)) (q (w 0x2b1c01a475f82b6 0xadc32588830b62 0x147c1bf8dbd09ee 0x168215bc0411116) (w 0x146c552888d09f6 0xa0468b863e89f7 0x32f44e285b704fa 0x1e5c5e48c1113d2)))) (q (q (q (w 0x251c3e087130e06 0x18843da8a230f6e 0x149c209863e8b43 0x1cd4446441389b2) (w 0xaac2c988828ecb 0x1f2602089728557 0x21f43e4860b0d25 0x1a4c4a2888c8d27)) (q (w 0x220430e87b512be 0x159a349c0411116 0x17fc2fd82e518d6 0xca602083288acf) (w 0x1f260df86938d26 0x222c7a3865d0e4d 0x1682393c6930082 0x2d6c5da81ad0a22))) (q (q (w 0x21ec3a688850fce 0x259c1cf84470772 0x222c43b88870962 0x132c3ae84cd0082) (w 0x13d42738def0862 0x1686393888d0d26 0x257c5e085110f19 0x1edc3da8bfd0cea)) (q (w 0x18746828d210f82 0x1e345fe474d885a 0x2f041738511050a 0xc64190867512be) (w 0x29143e087b70f6a 0x1684093861d1a0a 0x13d42738def0862 0x222c3498877099a)))))) (q (q (q (q (q (w 0x1c9c446862d0082 0x2d8a2d0c03710fa 0x27a40938bb5073e 0x6b4455874d1792) (w 0x18b43db8947175a 0x24bc21e87c10e26 0x341430e87b512be 0x11e43bf87e7096e)) (q (w 0x1ed44af8aa50a76 0x1a4c43b88870c3a 0x1044458727111a 0x1eba3a6c03710fa) (w 0x12b41da816b028e 0x11cc706809f0a76 0x1a4c2d0874d10f6 0x12b643a87c902ce))) (q (q (w 0x1a4c23c8d950fcd 0xee410e88848b43 0x84662474d873e 0x1d342588127016e) (w 0x223427a84e71bde 0x208c0e4865d0a76 0x16846ae84fb0fce 0x1c4c33a894712be)) (q (w 0x186c3e087b70f6a 0x222c691887f110e 0x12b442c86930082 0x9ec54b40b790ea) (w 0x10f418c857d17fa 0x24bc4c488830b8a 0x18b41078d05175a 0x1c4c28f8877110e)))) (q (q (q (w 0x1edc4a387c10d4a 0x201c30e87b512be 0x21f44428875016e 0x10444588590652) (w 0x18cc55b41c98d26 0x7940ef8133086e 0x77e03f8b930b8a 0x77c219863307fd)) (q (w 0x1dc479f8ad31776 0x22343058883158e 0x21dc44388850392 0x1a4c691887f0a3e) (w 0x266c3e086730cea 0x2af43da895f0f6e 0xca443e861d0f7e 0x10444583c310ea))) (q (q (w 0x216405b880700fe 0x2aec5d281f08393 0xb2c33b86d30d6a 0x99414d85fd0bfe) (w 0x3b1c6ec82e105ce 0x221c03f81c9040a 0x1f04339867510ee 0x18743db89371336)) (q (w 0x201c42c832910fa 0x1044458875016e 0x87463582e68393 0x77e3e08675040a) (w 0x22140f2c58717dd 0x341455285c503be 0x72443d837f111a 0x187443f87b512be))))) (q (q (q (q (w 0x2164020888b1a46 0x4bc0d48c6e8393 0x113427c41f1894e 0x2b1c78a85b10bde) (w 0x83e43d86931106 0x171c55387fb0511 0x34142d88bad0b92 0x25bc2f583ff8c5a)) (q (w 0x221c10785490b2a 0x1c4c44281c910ee 0x1edc4a389370f82 0x21f430e87bf157a) (w 0x222c43a80b7100e 0x6cc3f3420f8082 0x201c14c82bf06a6 0x12b643a81c9016e))) (q (q (w 0x3ad45e48f59033d 0x18b45d686a50366 0x1f0438987b7128e 0x2f2436d44f98c3a) (w 0x172427c81a906a6 0x22343168d05175a 0x221c43d820f0cba 0x72410c869310ee)) (q (w 0x12b43db8947110a 0x21f430e87c10e26 0x21d401b80b7100e 0x17b2107c0411116) (w 0x11cc2ce888d07fe 0x251c256820f06fe 0x18743e087b70e26 0x21dc443803710fa)))) (q (q (q (w 0x21d444281c90d26 0x125a107c0411116 0xc542fb88a90296 0xa5c15b8d570c9e) (w 0x22344cd895f06fe 0x187468287b70f6a 0xdc107887d0b8a 0x21d4349888502ce)) (q (w 0x2dc40380411116 0x4cc398833a82cf 0x1f9a107cd570c9e 0x113423c83d51172) (w 0xe5410785c50be2 0x2af425681d10c16 0x1efc389899b12be 0xa5c3e087b70f6a))) (q (q (w 0x21ec01b887d0c3a 0xdfc6918f470cba 0x2dc403869310ee 0x7240b385890aba) (w 0x38da107c0411116 0x52c2ff81331a12 0xa141a982e105ce 0x10f45c98bfd0bce)) (q (w 0x136c2698a64852f 0xb9a126c24d182a 0xa5c142887b1936 0x24bc21e824d17fa) (w 0x251c4af8bad154a 0x1ed438986751336 0x187468287c10f6e 0x2c2443f803710fa)))))))) (q (q (q (q (q (q (q (w 0x221c107888d0c5a 0x104445887510ee 0x16242ae80b7100e 0x2b5c01bc1c902ce) (w 0x2d6c3b240b78d26 0x1a4c05b85010996 0x3d1c020888b006e 0x3d1a05bc0411116)) (q (w 0x1a4c020888b0a32 0xdc334803082cf 0x69c03640318d26 0x21dc443837507ee) (w 0x222c30f87c10d4a 0xca443e41c98082 0xc444684df0392 0x257c55e83d507a6))) (q (q (w 0x59c30f87b50f7e 0x1dfc3f384b700f6 0x21ec05b844d08f2 0xc6020888b0d26) (w 0xdc05bc6691a8d 0x1ed44af8aa50d26 0xc41bf888d0c36 0x2a9a018c0411116)) (q (w 0x34144a385c5106a 0x223430e87b70556 0x1a4c01b866906fe 0x1d7426680411116) (w 0x83453241678062 0x1444249837506ce 0x193c14285ff0a2e 0x2bd45c988bd0ca2)))) (q (q (q (w 0x1ed433a899b12be 0x349430e87c10f6e 0x133443b8887025e 0x21f40b3887b0062) (w 0x396a0b3c0411116 0x13c40b341c98266 0x2a72018c6930062 0x1c9c44686691882)) (q (w 0xd2c50880411116 0x201c349851f006e 0xecc4b040318062 0x1062058c4a806f) (w 0x23ea0b3c33719e9 0x183c00a8665185e 0x59e0b3866911e2 0x126c4998dbf0cf1))) (q (q (w 0x2f5c14489e90daa 0x65c1b38bc9138a 0x2af44cd81370276 0x1f043898bad0f7e) (w 0x145c3db89470c5a 0x1ed44af892f0a22 0x303c4f4420f8c3a 0xb9c2ff82cb050a)) (q (w 0x19d4682820f05c6 0x18b43e08713175a 0x144428b87b7128e 0x18743da895f125e) (w 0x14b41338d40841f 0x2f6c5128bb71ac2 0x257c4d08351175e 0x1f043da87bf0e26))))) (q (q (q (q (w 0x1b32126c1b1138a 0xcac018429783fe 0x23444eb88128557 0x1834470837915c6) (w 0x13dc66985b1155e 0x1f043db8685126e 0x182c4798d650c36 0x204a15bc2c510ca)) (q (w 0xaf41b182f7183a 0x2b7215bc2b7067e 0x1c4c0f84329882a 0x112a0f8c61d0f82) (w 0x2382195c20516ea 0x342c00c40ef81de 0xb2c368433b9a3a 0x1974515437f8c6a))) (q (q (w 0xffe4da893a872b 0x193c66d843d1899 0x1a144af87d1125e 0x13b41c944158dca) (w 0x132e0a18c90895b 0x3d3a27cc2cd15bd 0x13ee6ed8299107a 0x3d3c18a81bd06c5)) (q (w 0x27ac4308ddb0532 0x166c24188d70c2e 0x1994315859111aa 0x81455445a185f6) (w 0x16864fa85a08bcf 0x204a2f5c3370061 0x1824018463394d2 0x1b361d98c9c8d27)))) (q (q (q (w 0x2fca368ca6f0221 0x335c610472780f2 0x135c24a473189ae 0x1d76332897e8e9b) (w 0x1d7434086051ac9 0xb0423b868c8ecb 0x12543f9868d8bee 0x1a8c50787d11d22)) (q (w 0x21943b286ed0d0a 0x166433284d7162a 0x1a023b2c0fd0eba 0x182c6b287719372) (w 0x1d743b28d1f12ca 0x1ce10280728ecb 0x1d943bfc95511c1 0x8145938a8e8ecb))) (q (q (w 0x181c3b2478d858a 0x1b7c39347658d26 0x8942d282691dbe 0x376c3628b271e9e) (w 0x81416281e31d06 0xd2c1028c790dbf 0x1fe2393c6050c06 0x1f44748874d0d1a)) (q (w 0x1bb434286a3141e 0x3f416284d71aee 0x1c9c473890b1236 0x44430286070c06) (w 0x1a363ae85990cca 0x1c9e07e81ab1745 0x1d36431887309ae 0x1d9430186070d1a)))))) (q (q (q (q (q (w 0xd8a346c6930eba 0x199417c82bd1bf2 0x180c46f84d701fa 0x26ea3b2c607119e) (w 0x3a7c10a895f0b8a 0x3a1434088d70dca 0x21840f180fd0c2e 0x233c46f88d50eca)) (q (w 0x1d9630386030c0a 0x1d923d7c607119d 0x2352346c6930d1a 0x4444704765977a) (w 0x23923e4c60711ce 0x264450447cd8c0a 0x2f6440947e79d5a 0x1a3430288168ff3))) (q (q (w 0x181c40847fb8b42 0x20761628db0900f 0x20643ad8da71d55 0x18b44078507103a) (w 0x20d640286031042 0xb9411280450105 0x3a6436280f701fe 0x44440c82051d0a)) (q (w 0x203c40d88351026 0x1664162880503c6 0x20e403880f0eba 0x2a2421d89831a35) (w 0x1c9440e875b075a 0xc1628139027e 0x141c31684d708fa 0x1a3404187fa8273)))) (q (q (q (w 0x189a041c6930b42 0x338c36889af0856 0x150c26285991632 0x181c759866508e6) (w 0x3aa09fc815101e 0x11cc51a8ce700b6 0xeb617c8e4080b7 0x2ad2283c0fd12f9)) (q (w 0x141c41784490c0a 0x131426685010b32 0x3acc33284730a86 0x185c30387d3026a) (w 0x1994239854309ea 0x19942398b488a0f 0x1a8c0d381528d1b 0xb0403386f90fe6))) (q (q (w 0xf9c07e812f1afe 0x112422188e10be2 0x141c3468c550c0e 0x11cc2a184c50b32) (w 0x102283ceb30cca 0x181c21f86270856 0x141c67186050da2 0x11cc7598543098a)) (q (w 0x2402283c5990cca 0x181447f86df0222 0x23fa313c8670696 0x8141728b270c0a) (w 0x1a3609a8867058a 0x11f41cf86831aed 0x238c47f8c9d01fa 0x240430386051b4e))))) (q (q (q (q (w 0x166431388f10d1a 0x1d742838867058a 0x16843498083027e 0x3f430287648a0f) (w 0xb141d688610f5e 0x234c2d08693027e 0x2e7a041c0830a0e 0x31dc6bf413f8a1a)) (q (w 0x141e77a87ae875b 0x4bc28389a50d35 0x2bea283c083034a 0x69407e84d708fa) (w 0x3f428a87168c4f 0x238a098c131034a 0x1dfa098c131038a 0x4c604181310c4e))) (q (q (w 0x2382313c2051581 0x347c0988d650ee2 0x1b7a098c6050c06 0x2c3447246838696) (w 0x4bc77a46838d06 0x3f46bb86ed0d46 0x69434187c91216 0x4c41628111093e)) (q (w 0x4c630280830a0e 0x4c43a681c510cd 0x4c630380830c06 0x1a0e0d28ae511c1) (w 0x4c6283875d0261 0x16840988bd9100d 0x1a3630188208a0f 0x44440a85e71031)))) (q (q (q (w 0x204c3018821038a 0x1d7440282c50a0e 0x20c2d08131101e 0xb1403940838d26) (w 0x82c39e828680e7 0x2aea098c2830b92 0x18c452242839442 0x7146e242878636)) (q (w 0x35fc53b892e8a0f 0x18f4582849c8bcf 0x8245474631899a 0x1abe63086ae8da3) (w 0x3c9238bc4ed13a1 0x5046b8473d98f6 0xa2424a474d8212 0x1d7621585c28eb7))) (q (q (w 0x1d962c383b31945 0x150a3b8cd231025 0x2b32262c541098a 0x131420547af81fa) (w 0x1fee28c8d468f93 0x1afa40ec32513d1 0x11fc62648358b62 0x78c24a849b0652)) (q (w 0x2b34137899b128e 0x18744b48a450f6e 0x3134250483d8c5a 0x295413682dc8943) (w 0x54410484d8646 0x17bc2e28d0290b3 0x21d669188f28bdf 0x343a43bc41717fd))))))) (q (q (q (q (q (q (w 0x18b4778487b92be 0x21fe14c898690fb 0x21ee4ae887b0e95 0x336a440cc0b0061) (w 0x108448448838bf2 0x221e4b288f0910b 0x225a445c96d0a51 0x3c4318488d92ca)) (q (w 0x78c49b88cd0f66 0x11be23785428c63 0xb623d9c3210dad 0x158c44948839106) (w 0x15ba45cc89b112a 0x2c722b7c1e31406 0x1bb2466c56f099a 0x135c12e48d79cae))) (q (q (w 0x1bb450786eb0f02 0x29e053803084bb 0x24ae50585fb15c1 0x2022496c1a91029) (w 0x139c00948b99172 0x16c4529495d89ea 0x1f445288cdb099a 0x11cc50186850e1a)) (q (w 0x3a8a4b0c31f0c5a 0x39ac2a1496d8352 0x14044b6496f898a 0x3f443d889692e7) (w 0x78c495487b9562 0x2704497492b86f2 0x25fe60588fc92fb 0x1f124c0cc0b1041)))) (q (q (q (w 0x199c51e47c5863e 0x62626381889307 0x8ea263c4f70f09 0x2b3a3c2c211055a) (w 0x161412985d10afe 0x4c27483928aff 0x7f44af8e468727 0x18b45288a570f8e)) (q (w 0x261e17e880689d3 0x181c3318c0b11c5 0x1a4c2c689870c56 0x181c30188ee931b) (w 0x120a4c6c98d131f 0x181c4c68895130e 0x180c3198d1e930f 0x261a319c9870916))) (q (q (w 0x15fc737498d94d2 0x180c3198665057a 0x15fe2c682f91ce2 0x18ce4098d9911e1) (w 0x122c301898d1a3d 0x16342bf8633130e 0x204c17e8b548aff 0x18ce4c38887131a)) (q (w 0x18cc4c6c6031109 0x225c18f84e88c67 0x182401882c50b1a 0x122c3018d1f09ae) (w 0x122c3018d1f14d2 0x15fe319857f130e 0x194a319c4d708ad 0x12d428081271066))))) (q (q (q (q (w 0x135c3464833895e 0x3bf45474991930e 0x9f477e49a592b2 0x256454780f701fe) (w 0x1c4c33a8aa3069e 0x193c1bc87df0fae 0x15d429f85c5101e 0x14fe10c80030aba)) (q (w 0x29e40d285011a7d 0x205c29f81fd1486 0xc7c266862d0c0a 0x16342bf8603110a) (w 0xb144c38991102a 0x13a229fc6090062 0xc418f82c50b1a 0x3b0a29fc53f0c12))) (q (q (w 0x256416b82db0276 0xb1400186750d0a 0x1d1e3a389589323 0x12ca29fc53f0d19) (w 0x6942808d45192e 0xc7c3168a4314f2 0x8542ba888503fa 0x163417e8603058a)) (q (w 0x3c40bc851c8d1b 0x194c3ef868505b6 0xdc40a084b30a02 0x15c411d8d8703b6) (w 0x1a342e285db1066 0x18ac6d28c470cc6 0xc4162853f05fa 0x2c2bf858d0c12)))) (q (q (q (w 0x26a424141798696 0x5e440482190c2e 0x1cdc76682e28a7f 0x385c51d80f701fe) (w 0x266c42889a10936 0x1f7c3eb87dd0cea 0x135c16280030c9e 0x17142b8c3790c5a)) (q (w 0xdc44945db913e 0x176444d88a50bb6 0x180c30289870906 0x8544c286090062) (w 0x26a42c6857f0a7e 0xde10c861702f2 0x1f5c1748ac3125d 0x2d5444c42e98de6))) (q (q (w 0x5e410c86171352 0x325c0b645db806e 0x260c0de8e1d1a8a 0x14fc6d280370bb6) (w 0x16342bf81791352 0xf6201bc6170432 0x3ab45f0813701fe 0x1a1454782e31aee)) (q (w 0x78c16280030cea 0x120e17d848282f3 0x2d344ce8eed12dd 0x120c40a8667038a) (w 0x14fc53488f08a7f 0x2d5417d87f88aff 0x14fe2bf853f0d26 0x238a2bfcd99100d)))))) (q (q (q (q (q (w 0x16142bf85db8c0e 0x221c471453f8a7e 0x14fe29f898c8aff 0x18ac346c60905fd) (w 0x205401b86630b0a 0x13e417347f98a7e 0x86a27cc00305c6 0x8dc2db421b858a)) (q (w 0x29943cb82450536 0x12e420c843d0e06 0x8de320892f0c9e 0x86c3e887df14a2) (w 0x15743048031058a 0xdc43389030006 0x201e29f88990c5a 0x2264403831f0d25))) (q (q (w 0x8da403c98d0a7e 0x1f443ef8a51178a 0xb14001862d0436 0x130c3674237863e) (w 0x130e21e8bfd14ca 0x180c442855d046d 0x1f7c6c188648d9f 0x14046fb892f0a32)) (q (w 0x2d64220853d08da 0x198c27484cd037e 0xb1418f86cf0b0a 0x1fe44038603110a) (w 0x2b3a367c693006e 0xdf61be8a9704a6 0x14040df87b10a79 0x173c0bc87df0caa)))) (q (q (q (w 0x181c44a837d0b8a 0x15242c28b550cc6 0x1b3c42d8639113e 0x14fc3fc8807006e) (w 0xdf6302889a82f3 0x18b429f86cf02f2 0x5e47728b5482f3 0x5e636787f9100e)) (q (w 0x5e43fcc6031149 0xc20bcc53f0d9e 0x255444b453f8c2a 0xc1918f5a8c2b) (w 0x2a8476f8bf28d9f 0x2f841ec86f30d8e 0x3dc07f8c1b0fce 0x24ac26b862d04ba))) (q (q (w 0x24c43018893114a 0x2ec2c2889f0006 0x5e444681e3058a 0x2252403c03710b6) (w 0x226c23888070c0e 0x1ca2403c6930c0a 0x29cc419ce8d1836 0x225a443c5491126)) (q (w 0x221c1e181110272 0x78c30188a509ae 0x181c44a88070fd2 0xdf40bc803710b6) (w 0x44430a41398d26 0x28ec626437d806e 0x135c2b884130c7e 0x26847568607112a))))) (q (q (q (q (w 0x1f5c3ee8685128e 0x12dc4a2850d0fbe 0x8542e285cf1766 0xb14316837d1126) (w 0x18243018031114a 0x216c44f85850272 0x120c0bc80370006 0x3a345f98aa08273)) (q (w 0x1b1c39486cf1dbe 0x306c7718be10de6 0x18b426b825d0fce 0x3dc1bc81e3058a) (w 0x20841bec92b01fe 0x206c30288170c06 0xdc3048031100a 0x5e409c86071022))) (q (q (w 0x3dc07f86ce8827 0x202420980828907 0x45401841398272 0x104e13e834e822b) (w 0x262a11bc639046d 0x15c626b8a1f062a 0x4e40bc86091101 0x182430189128c13)) (q (w 0xa5c4c846158c0a 0x24ac3c180f70d9f 0x237c49088ef1892 0x1f7a3eec1e3058a) (w 0x17d407b864f0d9e 0x248447787dd1256 0x181c0f182c511be 0x4e42c282150b8a)))) (q (q (q (w 0x5e401b88730c2a 0x185c0af80310c12 0x142c60941398c12 0x21841bc886282bf) (w 0x14bc5d5852c82f3 0x4e630181388a17 0x182401b81111a3d 0xde30186070272)) (q (w 0x4464ae8e4d06e1 0xf9209ccebb1945 0x23c21dbc3b716ba 0x2594431460992aa) (w 0x3be07788f28c2b 0x357a237c1c308dd 0xcc401846cf825e 0x1f765eb83528663))) (q (q (w 0x24ea403c5e11905 0x158c43348819372 0x223656589ac910f 0x1a8c0ab495d83d6) (w 0xc5c52449878df2 0x3e40f186c0931b 0x364c5248a470256 0x2a3a4d5c2c50006)) (q (w 0x250465649ad968e 0xf6455d82e51283 0x26d616280030da6 0x221e47f888711a5) (w 0x250609789411afd 0xdc43d8b3f11c1 0x21ee34986031a3e 0x21ea4dccab111c1))))))))) (q (q (q (q (q (q (q (q (w 0xda4e1c57f18ae 0x15fa4e8c693075a 0x17645cc457f90f6 0x32722ecc58b1dee) (w 0x162c3328a3d1b4e 0x341ce83b693af 0x8c42ec862a876f 0x181c1db8c9d0af2)) (q (w 0x15fa118c58b0c0a 0x8c4500800f13a6 0x52477b85c513ae 0x181430383b7006e) (w 0x162c4e1400f8b16 0x4d423e8e8a8463 0xb1410a88f111c6 0x361210ac0370d26))) (q (q (w 0x23c4471813508fa 0x17141a5887a876f 0x225210ac58b042a 0xf0c58a82150106) (w 0xecc3018d1f076e 0x85601b8693073e 0x23845588083112d 0xecc68f83b7042a)) (q (w 0x1a4c303800f073e 0x3e1e18603006e 0x140401b85e70d25 0x20a10ac3b3095e) (w 0x147425743b78786 0xfe430382310766 0x3e1db800f07fa 0x8c63168ce512b1)))) (q (q (q (w 0x3c2108f011129 0x198c71143fd8c06 0x3f42e2829910c6 0x4d412782311932) (w 0x108411b831f006e 0x8c62ae86930c06 0x24ec127c66312c1 0x162c01b823111c2)) (q (w 0x3c2108693063e 0x8c630383fd0c06 0x3c30182150841 0x85628085e6801f) (w 0x3e1db800f0461 0x180c118caed11dd 0xede3038693006e 0x11fc39b8abb12b1))) (q (q (w 0x28ec31f86010b66 0x1db433a80030c5a 0x121c50787cf1336 0x33fc3aa8685058a) (w 0xeda1fec4d701fa 0x39cc3c243b793a2 0xab61298211055a 0x1a4a23ec3151ce9)) (q (w 0x2504349451d875a 0x4bc33e457f806e 0x150c57987e5089a 0x21a41bc84f508de) (w 0x162c7a58df68b17 0xdc0e28b4d0afe 0x20c00788870cce 0x323a2bfc693006e))))) (q (q (q (q (w 0x69c57242bb8576 0x199415d87f50b17 0xbe473882ad065a 0xb3c2bf858d1306) (w 0xaee30280370d26 0x85469c432d8bb6 0x181c7a5882f09ea 0x1a4c01b81c5169a)) (q (w 0x221415d832d0cce 0x130c32742bb8c06 0x24bc26d8e330b5e 0x13340d2853c865b) (w 0xb1418f84e918be 0x1ec4586853c8987 0x12cc09384c3112a 0x161433182151e96))) (q (q (w 0x180c4428693006e 0x1a7475a44c38576 0x181c26144e981fa 0x1f5c3e8832c8987) (w 0x1b9434286e90e1a 0x238c07e893b1c12 0xc2ae862d0c0e 0x3c4698037058a)) (q (w 0x226418f88ff1206 0x130c30188850d26 0x1f445d642bb8576 0x280c34284150e1a) (w 0xc49d84db09a6 0xaea196c62d063e 0xa215dc3b70c0a 0x163417c82ad057a)))) (q (q (q (w 0x20fc16780ef10ca 0xdc30386930cce 0x181400782bb11a2 0x23dc19689fa855b) (w 0xdc349860311fa 0xab444b88e10a92 0x230c2f8432d8576 0x163433182bf08f2)) (q (w 0x3bc70288650bee 0x3ad43f9832d11e6 0x1bb44af86a3141e 0x238407e893b0dca) (w 0xc7c00788d1006e 0x23f434982ad112e 0x3e30386030576 0x18b432789c10e7d))) (q (q (w 0x180c28e88fc855b 0xaec01b800f11e2 0xa1409989aa801f 0xc7c15688411b26) (w 0x3a01bc2c5036e 0x8d45b0400f92aa 0x110c2248b99115a 0x16a156c47307f2)) (q (w 0x1cbc21f840b1896 0xab42398543098a 0x94c2e18cfc80b7 0x2e6455a85d3051a) (w 0xc7c53042bb88e6 0x26fc01886030842 0x2734302805b034a 0xcb6007859b0cc6)))))) (q (q (q (q (q (w 0x225407e8af71afd 0x387c033832d1012 0x96c67e81fb0b62 0xa34148825304b2) (w 0x26fc0188e690ba6 0x25c4e6805b034a 0x20c30186050576 0x11cc2cd800f0cc6)) (q (w 0x28cc11a80ea80b7 0x202a04bc4730be2 0x25c0fc828d00b6 0x166c00782ad0c0a) (w 0x180c23989cd0cc6 0x179c4a1405b8c0e 0x390417980310c06 0x224c734880f0a02))) (q (q (w 0x3be202dc05b0106 0x1194222409786e6 0x180c2578de307f2 0x267c46886630b36) (w 0x8d62a4805b001e 0x181c11a860511a9 0xaec3978538846b 0x3c3318e4108e6)) (q (w 0x8d402d86050b3e 0xb44246425b8c06 0x96c3318d32851b 0x11ba02dc05b046a) (w 0x2d346fb823589ea 0x14646fb425b9ae6 0x338c2a1853d08d2 0xab61858b808523)))) (q (q (q (w 0x16c431e864b10e5 0x126c78a8315099a 0x3f44cd89371c12 0xbce177803085a3) (w 0x21a2185c60310e5 0x2554432432d8c0a 0x1f9418a85c0876f 0x2a6c3eb845b0682)) (q (w 0xcb40bc8665128a 0x218c26b80830786 0x1056433830b0c0e 0x26a417783fd0061) (w 0x15143038863082a 0x21b4433830b065a 0x3c43586170696 0xc2e0e282ef8106))) (q (q (w 0x1464196cb4b1bed 0x2594432899d1bc6 0xc2c00783c30cca 0x20c303886305de) (w 0xc2e2668d4285df 0xff61c081eb0c6d 0xc5419b83ff0061 0xffe0cb8958866f)) (q (w 0x67e105820d033d 0x140420acb5b10e5 0x11cc2a085431d2a 0x71417788710cd2) (w 0x110c0e2899c8887 0x2fda221c3b70cd2 0x14a42938493035e 0x16c40f48868888b))))) (q (q (q (q (w 0x183443941e98cf6 0x1ed44af8863125e 0x188422188670a1a 0x2192224c2ef10e2) (w 0xbbc438846f9a46 0x182c0f48b3c891b 0x111426a8c130616 0x4dc5c4886b0b8e)) (q (w 0x17d469281fd009e 0x289449a8aeb0b8a 0x21cc7278baf0ca2 0x26845db848d185e) (w 0x1efc4cd893712be 0x112430e87b70f6a 0xd2c436885d0a1a 0x21c422188670786))) (q (q (w 0x2d6c43841e985de 0x17ec2a68ae28617 0x266c3e086850bfa 0x211a221c0fd0f6e) (w 0x135c5da8c85189e 0x111628485030c5a 0x1884126c50d0499 0x1f042b687b48893)) (q (w 0x130e30e8870891b 0x6fc280853d0cc6 0x257c33f892f099a 0xd443878a1d0e16) (w 0xd443858a5910ce 0x70c12d451d900a 0x37dc2798e6484b7 0x11b41ca454d933a)))) (q (q (q (w 0x119427b8ad6872b 0x115c42d456d8a36 0x218c43984d705de 0x13444a4457f8c0e) (w 0x266c53645858c5e 0xcf632f833c8b1b 0xc2176c2ed0061 0xcd401842f585ea)) (q (w 0xb7e16f8030866b 0xc2092c2cf0249 0x47c01843c18782 0x4360868030823f) (w 0xc2084c1090061 0x183c01841198232 0x170e30980308b3f 0xc2175c2eb0061))) (q (q (w 0x7cc01842f185e2 0x7d60fa803083e7 0xc0a17fc2cf05fd 0xb3c1804303859e) (w 0x7ee16781fa8603 0xc21a1c3430061 0x28bc01845d992e2 0xce01980308bb7)) (q (w 0xc2300ca1f0061 0x196c018460f97d2 0x18de68c80308c27 0xc21a3c2cf068d) (w 0x324c018465b99ba 0xe601c80308cfb 0xc2397c2cf1c0d 0x3914018473f9bd6))))))) (q (q (q (q (q (q (w 0x1ec679e80308f0b 0x1d5a3e7cbf50061 0xb3c0c54757859e 0x202e7b280308317) (w 0xc2145c2cf0515 0x21640184015802a 0x59e0b38030859f 0xc23a6c74d0061)) (q (w 0x28b424340318ae2 0x17fc57145718702 0x20be0138025092e 0x239a238c47101b1) (w 0xada41fc8ed001e 0xade0e2859f0cc2 0x4dc09d843d136d 0x2564327892f062a))) (q (q (w 0x18b433482bd06c6 0x23dc17b8167058a 0x71415b8d1f115e 0x251c3e086850cea) (w 0x18743da895f0f6e 0x59c0c1881282cf 0x59e39f861d0f82 0x133449785011b55)) (q (w 0x257c0e282b71a3e 0x23420c1c61d0f6a 0x204c62882ed0cfa 0x23dc62687370822) (w 0x21943e086a5115e 0x1404321826f02ce 0x17140e987f3087a 0x2a9c2d8862d0c9e)))) (q (q (q (w 0x14443db89470306 0x257c15b8d1f125e 0x1cfe470861d0f6a 0x65c064821f018d) (w 0x17fc17182e10336 0x1cfc4998c0f083a 0x266c3e086910cea 0x1fcc497816710ca)) (q (w 0x257c32785c503a6 0x2a9c2d8862d0f6a 0x18743db89470306 0x31e15b8d1f11c2) (w 0x31c54784831079 0x23dc327892f087a 0x257c3e08675115e 0x190c0b388650f6a))) (q (q (w 0xadc68f862d0306 0x238430e87b7128e 0x33e426f83d2818f 0x3fc0f089ce8193) (w 0x3fc73082dc82cf 0x60e3e086850f6e 0x27a20cdc1dd05b9 0x15920f0cc4d1e22)) (q (w 0x1f4a10fc4950bf6 0x181c47042b78c2e 0x1be43518cad083b 0x4bc10282c505ca) (w 0x20c179800f11ea 0xb92179c2f910ca 0x3e475e4565930e 0x112e102844a8d23))))) (q (q (q (q (w 0xbcc6b286650625 0x1a0420e43138432 0xc4e1028ab30626 0x219220ec00f11ea) (w 0xbcc332841d0956 0x187c097848c883b 0x20fc4b288f48957 0x2d3472f85428d03)) (q (w 0x1eca351cce31c76 0x3ac433c473f8632 0x35245d047b387b2 0x280c4a38882907b) (w 0x12cc630853e9083 0x1464303891910b3 0x2f4c48d487b9a96 0x305a441c53f0c1a))) (q (q (w 0x246243dcf0f10f6 0xe1447586071106 0x32bc25a487b90f6 0x1dc1b84883876a) (w 0x221e0a48db50216 0x35240878c410f35 0xe1444187170c1a 0x1dc1fd48ad88d2)) (q (w 0x230e0a48db50216 0x230c08788ad1a5d 0x1c5c23483851106 0x220c303883d10f6) (w 0x11a638b8469070a 0x5147af80410969 0x2caa020cf0f0676 0x221c1b784b502ba)))) (q (q (q (w 0x42c6da84690676 0x51643d814900ee 0x11a40a2810f0081 0x3b6c28c801c8083) (w 0x23245e9853e821f 0x3c3c087879b0c0e 0xe34234833b0c1a 0x375a020c041093a)) (q (w 0x516165810f8c5a 0x57633482bd1c35 0x312a020c4f10081 0x1a4a19dc4e509e6) (w 0x3c473812f00e6 0x376c509884480e7 0xb144778aa91e9e 0x204417d86930c06))) (q (q (w 0x19941a5820500e6 0x218c3e6800f11ce 0x3b44a5407390aa 0xe6266803881db) (w 0xb921c6c1e31835 0x150a234c2030276 0x306a38bc99d1cf6 0x1f361bc8937174e)) (q (w 0xd4c65b85051d91 0x6c438687290eda 0x22c0a1816a907b 0x44c08383fa908b) (w 0x21ee28b8bfc90ab 0x19d41a889590559 0xbec40942ad8e26 0x10642db42f385e6)))))) (q (q (q (q (q (w 0x220e18f864319b6 0x23f2443c10513d1 0x22b618a831f1b76 0x1e041128027184d) (w 0x3b8c37589970d96 0x81474185b1115a 0x23d44328d650cc6 0x23ec73488f3001e)) (q (w 0x2192013c8fb0d26 0x23d43498e6909f6 0xbcc50a88f3001e 0x147c01388970cce) (w 0xbcc7ae402791f6 0x345a27dc8fb004e 0x13345bc46678f16 0x18b452b8a4314f2))) (q (q (w 0xb1430188fd063e 0x23d41028f5d05ea 0x198c44b8865001e 0x39a447d802709f6) (w 0x18cc470402791f6 0x23ec01388f10c0e 0x196447d44fb912e 0x383a27dc4fb11fa)) (q (w 0x199427d46598f02 0x166c4c248c391f6 0xd2c47d82191186 0x76c62444fb89f6) (w 0x309c01683c49187 0x25fa49dc2c51aee 0x1a4c01388f10fa6 0x199c37b494191f6)))) (q (q (q (w 0x1fcc03e8e868ccf 0x250e10282990582 0x250c5208ac111f9 0x20c33282050d26) (w 0x9c478800f11ea 0x225c17984fb10ca 0x73a27dc8fb1282 0x11244784941850a)) (q (w 0x252e08a81729287 0x21da4b8c11502d1 0x154c4ec8e0f01e6 0x21de162854515c6) (w 0x7360e685eb06c5 0x25fe18f84f11211 0x33e2a080cf0be1 0x95e3d58257003d))) (q (q (w 0x13724c1c95511f5 0x15ca26ec5110a2e 0x183420a4573838a 0x21ca20ac8590a02) (w 0x10542374859925e 0x2616024867a882b 0x13441348bc9110d 0x6dc71987bb09b2)) (q (w 0x18b418f8a5119b6 0x1ed44af87c10e26 0x9a630e87bf1342 0x221e28184d10a51) (w 0x300a261cc430985 0x216a4c3c621187e 0x181c43849978892 0x182c4394415882a))))) (q (q (q (q (w 0xc2e302830b133f 0x2b5a4d5c60510e1 0x21c4237851b08ca 0x394562446f85de) (w 0xfdc1b387391c52 0xdd41d3855f13e6 0x12dc1ea83d306f6 0x11b423c8df715e6)) (q (w 0x218c42e886d089a 0x16b2072c861082a 0x3ad22d6c9e90512 0x25c3d249b781fa) (w 0x25e4a3831f01fa 0xb0a4dfc2651509 0x143418549c1886a 0x3f444487ae9387))) (q (q (w 0x170a3d7c7c10d0a 0x21c42ba81fd039e 0x354c6ab4889801e 0x18743da895f0b8a) (w 0xc2c280800f10e2 0x279a444c57d1112 0x34741df49d18e3e 0x34144cf43bf9666)) (q (w 0x1724302887113a7 0xf2a4ebc88910d6 0x27024edc37508aa 0x1d4c1d383d3176a) (w 0x3ec5e486d30dae 0x3ad40d98c7f01ea 0x216c27f87e515e6 0x1c4c280885d10da)))) (q (q (q (w 0x1edc4a387c10d4a 0x218c30c87bf157a 0x27064028873082a 0xf4c21c80e513a5) (w 0x2b5c226847915e6 0x152440289c108de 0x1edc1e1830b0a02 0x2af43e086a513ae)) (q (w 0x181443886190f7e 0x21cc316888910d6 0xc2c2808d4d0c16 0x19e4514829c81cb) (w 0xf54240802302a2 0xdd422a8c0f15d2 0xe9c1378181189a 0x135c6428445108e))) (q (q (w 0x1edc4cd85030a12 0x18643df89a1157a 0xe9c33541518c5a 0x24cc5da848107aa) (w 0x3bfc2db849b0926 0x1edc4a3899b108e 0x10e630c87bf157a 0x10e426d84b91ba5)) (q (w 0xc8439f86d30f32 0x18643da895f0632 0x10f462244398c5a 0x2eb4222cc4d1cc6) (w 0x1afc6458b5709b6 0x394334885b0872 0x21cc316815110ce 0x1c4c4a3895f0c16)))))))) (q (q (q (q (q (q (w 0x1f043db87b513ae 0x21b430288710c32 0x152420a886310ba 0x396444886b0616) (w 0x145c4558c7f0511 0x6940df8bc9100a 0x11cc0f4853b10b6 0x3343f2885d10da)) (q (w 0x218c26b88670a02 0x394430830b082a 0x54630d87c10e26 0x10e6288851707ed) (w 0x17b43f282991799 0x341423985c5019a 0x216c280850d10ce 0x2a9c2d8859303d2))) (q (q (w 0x394430830b02a2 0x54630d87b7128e 0x11be5eb827d1a2d 0x219c2dbc65d1a8d) (w 0x14040a888730a1a 0x26ac07288610616 0x39428a886481cb 0x100c1df40e58616)) (q (w 0x21b41074151801e 0x26ac20a886310ba 0x39427b887310c2 0xefe20a86148617) (w 0x100e42e886d03e1 0x1b4c6ba8f4b10d5 0x21744368181061a 0x105443180e5099a)))) (q (q (q (w 0x14564cd862d0862 0x1856547804f12b1 0x19d42e1831b0a2a 0x211c13787c10f6e) (w 0x348c522861d10ca 0x216c17788710c5a 0x139c4398df70616 0x39426684f709ea)) (q (w 0x15fc26142ef90c2 0xbbe17788670c72 0x6263ac84250311 0x267a185c30d0301) (w 0x103c79742ef85de 0x180c2bf440f8936 0x13d42738df68987 0x14564e1886701ca))) (q (q (w 0x21cc20181e910b5 0x394302887109ee 0x201417789c310ce 0x1da41c789628807) (w 0x312c23089670282 0xeec27a84e70a2a 0x219c1df88650806 0x209407282ef1386)) (q (w 0x37dc6258b3081cb 0xbbe41284f509ce 0x2bc6fb851901a5 0xbbc5d881410ed2) (w 0x43a057ccfb037e 0x2edc32e8873064a 0x186c3db87b512be 0x37dc206866310e2))))) (q (q (q (q (w 0xf6c29d85010a32 0x15141488bb110ba 0x12d443580e510d2 0x51c0b587691002) (w 0xbbc0df8cfb015e 0x257c32e8858815f 0x1404438861b0f6a 0x47450084b10c52)) (q (w 0x341da81430116 0x6fc1778291015e 0x265a006c0e5082a 0x21c442e886d03d2) (w 0x3443380af8986 0x21c43788df6801b 0x197430185190a36 0x3440284f70b6e))) (q (q (w 0x2bc43381e910b6 0x194439f843881a7 0xa04428895f1152 0x271468287b70f6a) (w 0xa460d4862d0c3a 0xaec4b684f51b51 0x166433180fd063e 0xa44438800f0d26)) (q (w 0x394434885d10da 0x34402841510c6 0x219c23981e910b6 0x360698873015e) (w 0x105443180fd0b3d 0x34e37f89d0815f 0x15c20f4c1150f9d 0xb5465c42ef81fe)))) (q (q (q (w 0x2e6c24d83f70056 0x16d43db899b1836 0x2d5c51d86210b66 0x135c438897b108e) (w 0x217443688730afe 0x2184072886902f2 0x1c721ddc41510c6 0x8ac60d43bf84de)) (q (w 0x17d4326422b9336 0xf6e2ac855517c6 0x17ec3268be30aa1 0xf6c16a84970bee) (w 0xefc2cf822b09aa 0x266c5cd89370c72 0x17d454989e6877f 0x1bfc78a85510e3e))) (q (q (w 0x1e521edc4d517c6 0x15441d185b9061a 0x193422785f50796 0x2f8a1d1c4d507b6) (w 0xe8c3be8a3b146e 0x21b455187c303ce 0x1f04342849f10ba 0x2af43da895f126e)) (q (w 0x266c5cd87bf1342 0x39443486210f6e 0xefc2cf841510c6 0x1ed43df895f157a) (w 0x5e442e86210f6e 0x218c43080e510d2 0x341dd8639082a 0x3430183ba8747)))))) (q (q (q (q (w 0x21ca1d1c3a310e2 0x133427b880513f6 0x146c4ce8f61037e 0x218c33181511bee) (w 0xe8c433800d082a 0x6fc793854c8777 0x1e9432e83db900a 0x16cc20c822b10e6)) (q (w 0x340bc886110c6 0x219c0728869082a 0x21c431087b70746 0x3812201c40d0776) (w 0x279c2fd87250012 0xf5478a85510092 0x2af42018bbb0796 0x1edc3df899b126e))) (q (q (w 0x21741dd88710c42 0x5e4430849f10c6 0x3944348415001a 0x21ca1ddc40d07d6) (w 0x1edc42884038b3e 0x218c00788710c42 0x11860728869082a 0x5e401a85b30805)) (q (w 0x3944348415001a 0x100c34988708807 0xeee1dd846110d6 0x24fc59a8a2d05c5) (w 0x1a7434d820d1336 0x8360d98daf15f2 0x198c196c99d0659 0xe8c433800d02a2)))) (q (w 0x218c16884e88807 0x21a420a817910c2 0x4bc10642d181ca 0x6fc4028af305a2) (w 0x198c12d87e50806 0x5e4430886310ba 0x219c0728869082a 0x106c00d0746))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(3,15034212557),(4,15089819494550180372486),(5,12886237208),(6,118210990243880),(7,2040039),(9,119860593524869),(10,138548733771828),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(19,1013427574171172950),(20,77379554359465331444269218),(24,1032497607963850357529677168692),(25,846777894210412596),(26,544994935452770372),(27,37782695453665091498975257),(28,8412584584708883193908),(30,1008926177728512150),(32,123709488275657),(37,53330676514869),(38,106397573627091220791820296),(43,122060220211335),(45,136904298537032),(47,10920801280799883427865),(48,14899929223),(53,4464494909193460293657),(54,123622995615123215392964633),(56,1116994422614433833),(57,136903426318420),(59,10939588632),(65,16711688264),(66,178283314408939000453610389508),(70,74960817064825511073480744),(71,56494400865979539472231711412655800324),(72,7674750854956036792453),(75,8458527445913093070466279782391833),(83,1026874044844417049),(87,1139503067386028053),(89,34439108004986886699923227392420700019599834554386),(91,1013431976714641601),(94,66522601168916),(95,56631157473327),(99,8301998720050741059670),(100,14094789721716653891592),(101,13134536690778379984932),(102,1013431976714641553),(103,633897239760684453361387446409),(104,62871743399174749788635270),(105,446468079740244048973662164175008142229570),(109,1585320400450560032),(110,3099161103420054618116),(111,8376944684264916475840321707745299),(112,2150170652589545835751205056823317),(114,15369306152),(116,828750302635253896),(117,1044958822098567304),(118,7564052382711735812243),(119,68916667879307815548166169),(129,27039163081117694652061855594541856641097146712070),(130,14094897806459651350560),(132,84122639949876),(134,10000425012),(135,115457027923128061063020588),(136,8302030241950000758918),(138,10268876852),(140,84122639835188),(142,7933005276386017091719),(143,10000310324),(145,2535563672762438451610998977085456),(146,7822104116319625445429),(152,15681344921750932439087),(156,8560302679977648242821),(158,941305654742876182),(159,436899747094331412),(162,115457027923128061062963244),(163,905311496300576901),(168,1121520016971981000),(174,1062973220608024745),(175,123314344747337199144050754),(176,64987179291709345937670289),(177,60480052568105),(179,544982287713116165),(188,7822320299544079278120),(190,240188780772654411993527296020),(191,423365854911217686),(192,841831266642862133021270769670),(193,1697903792789823493),(195,14056905429558061867081),(196,5111721884058794651221616871342228),(197,623988277804234894565006475317),(201,124826092151012864009969687),(205,11363464594522804396052),(206,7674714813513627435144),(207,2150190459327278751536607739977749),(228,1261048029516038151),(230,77379554359465331444031540),(231,8120606758),(232,1139538264174731440),(233,1071986468787331217),(234,5192923292768438699446070352977961),(239,1697979119738609705),(240,27038995825529702877376009950071206872135468654617),(242,130857387614409),(244,869298093182623796),(246,10773132750418941878276),(247,10773348923201055662084),(248,4612231012260845723673),(249,92919806599220),(250,125905424130100),(251,8296198800007900205067312054804486),(252,131407076245678),(253,1026915284114505781),(259,10920936384940078211079),(262,9187446914993130840104),(263,37783396452451294065999937),(266,122603935539225),(267,126455716831366),(269,1950094376806293545),(270,207264854622249),(271,886467830881747137868582928404),(272,37783433323410446352719904),(273,13909308957866978517030),(277,1032472521535536174320153239605),(278,1603336999258267693),(279,107598198429891477224464425),(280,9298113844446847475737),(281,15089914069593136472110),(282,140752589529233),(283,563006032876838953),(293,1333122117302255624),(294,13909390025412540121153),(295,765122208470938691180482273333),(296,1769972931565568044),(298,1564845),(299,3083287781772799063560334965112840),(302,93394131706165425517174820),(303,1693489809132142724),(304,1441205211434917905),(305,102266259734690),(308,7707625170971373296140291330711577),(312,68725987008537),(314,72241878047169870420320452),(315,292760366608547862),(316,138554371768461),(321,983009020464374294864457834519),(323,563016480049291317),(324,2535563671855448907461402672087084),(325,9297843628468399939605),(326,8458066891714446257373109501206565),(327,9445602263833211363488),(328,309521583738553065179779178521),(331,238047623241769),(334,1918569481602930360324),(335,13208364209366475784239),(337,1139532214645293120),(341,869298643609600052),(342,1072093554632549874460981985302),(345,102266460979345),(347,16980582614),(349,5192920850440811527055868341878985),(353,67798335410197147198151780023988142124),(356,51177427936563469212387987541813526534),(359,138546787024920),(367,846777896022474804),(372,1873615650875129894),(373,106115288604724),(374,106115288473652),(375,12545173134338767101957),(376,101716168220724),(377,1121513967912951894),(378,136901614051380),(383,864792844556238901),(384,1116998273120665653),(385,1116998273120534581),(386,12101424440460393652249),(389,65969835572562788519445135619644628998),(390,14647097636781151133702),(391,15975429839976319565850),(392,12819341479),(393,616558824216375890056673828889),(402,1878069770869030957),(404,1711436586065436741),(405,66527836299305),(406,77379554472072364021776424),(407,1139534415212847257),(408,103915527094324),(410,106115557072948),(411,869298640052199449),(412,108312969494662),(413,76472860120872193237770402),(414,139102986444973),(416,15385147558010427047996),(417,16980090932),(418,139100905914530),(419,1135012671898640437),(420,16979877940),(427,990909026278645893),(430,1116972980930379863),(431,1153027620231151761),(432,77379554359468630516039833),(434,80273342496835),(435,262470492295739760873408970758),(438,224307217989731),(439,887298196832829572),(440,896305396087570564),(443,881519697170000552079844253728),(446,2535563674273743300077476135739433),(447,229252201406490),(449,11953868503918762827780),(452,67076719607873),(453,1013428127551135879),(454,126034243351505880654192681),(457,981901830580764805),(458,139103322226893),(459,954875284611965060),(460,1026932878649892996),(461,1026937276696404100),(462,1026937276964839556),(465,118208775069736),(468,108210962383546307593183300),(469,403595656811166602008797437958),(470,68725986730009),(471,12027736550504854511622),(475,14362673192),(477,968366284029304872),(479,567654465314180864976422299922906521026621),(480,112163407560756),(482,108209781791927237704228868),(486,123160269398222),(487,495449291633590304),(491,954878033323925636),(492,262463237744544753136515039236),(493,77380587521265689147277336),(497,8560194582591139094664),(502,720660062952030231),(503,990879889287708733),(504,1567320846489067599),(506,1139534415481462938),(507,15053020595190753755202),(509,923326993851793540),(510,30528992889942942473682949),(511,170430678081569),(512,932334193106534532),(514,90717829898260),(515,986377388634980484),(516,10920927381589449818117),(517,119860593524899),(519,56497869158019043824793587025449263124),(520,119996218156275477900369937),(521,1441187618913378343),(522,14295564328),(525,12130544221903226470881691335905116169),(526,9187442425136257867801),(528,138555177050236),(529,9445872500153832145056),(534,562985691508899862),(540,1837526928459399234),(543,70126110248358183530209478),(544,1153045214430617760),(545,13909299949570896601113),(546,63472847843850045942510721143908188204),(548,544993835538202689),(549,67077592113193),(555,68725987049537),(558,871611341004838065631303827472),(564,170427658084359),(567,14094924821460748214319),(568,7563957791725995524232),(573,1711436585125765173),(574,9445602261634254348321),(577,309517049491786097645614063637),(578,1387154318989631524),(579,11363649242107861958661),(580,1612349146650976263),(582,25300942870),(592,517249969057443636973486641989507264921644),(593,10330415394599735599109),(594,589428544549177932143466537935363283165188),(595,175926223011865),(596,56631359103001),(597,8121073689),(598,1013427027905249413),(607,1013430876196044895),(608,105564056264806),(610,1153045214363517088),(611,1153060607928959121),(613,127008022667399),(622,32040076422542922892279874),(623,210015110160455),(624,1072105342360429536326994698265),(636,11437458731452430729220),(637,117658012811350),(638,1139547059999326328),(639,1153045214564941969),(642,1585320401255964704),(643,1153045214564884673),(645,58488547095799759093939688387044196384),(647,262472003526792244406432153644),(649,544979540276461636),(654,50779496402599816538095640),(665,1176501089039917271056484411686916),(667,623990693146725068796143673369),(671,1744948),(675,567659611894114294978831787170373013356594),(683,8389599319),(689,3726625148993387438105),(690,1844845557902167146504),(691,108210298836752332747333670),(692,1531274456545263635),(694,1139534415212961985),(695,126038634221539773659914281),(697,123709353992385),(699,14094357434434529312862),(704,1040457422434017446),(706,4612122919274396745760),(709,46732801155089),(710,15385021453372368724041),(715,1139500321626857493),(719,2072628),(720,136902150922312),(721,15237452008780970213426),(726,170161290184051369954878238237849739968556),(727,14020088513049668362285),(732,1639378441399271468),(736,1153027620096901265),(737,1876020),(742,1648378493358686254),(745,131407076188334),(748,8322482228),(749,106113140850740),(750,8560329699926681919665),(752,14647043593583743614985),(753,127007083225174),(755,68725785403417),(757,12953559092),(759,9445795929612371312761),(768,1032498819066385770107799896116),(772,15034138720),(775,8322187316),(777,8449478083852492767284),(778,20804182023),(785,544961945942671368),(786,15385147566807593812028),(787,563006584780136489),(792,1032506372676074090985997901865),(793,68725986992193),(795,9445602263832808652852),(802,515045322516465976012119834758),(803,309521885785499986357414895657),(804,126035128835760413234176053),(812,1914086473259843620),(813,7932928701997742448692),(819,1400687111460151334),(822,1751936540138848260),(823,29058572310),(824,1769950938648330244),(825,3547433),(826,3547447),(827,1751958533056086060),(828,1823994134176776196),(829,1842008532686258180),(830,455599717853449878307902922804),(831,563000535318757408),(832,1035945576267448422),(833,7896161315185148469273),(834,3547445),(835,3800358069446904061959),(836,66527366266921),(838,1121501872748036248),(839,1531274456545533971),(840,11363433067675876794373),(841,2039860),(842,3252501),(843,14021128846212858257453),(844,3318037),(847,2629913),(849,77380403053824954267336824),(850,3547417),(851,3189150858733708117910822758813858586238697476),(852,3318043),(853,3350811),(854,3383583),(855,968382779925405749),(856,1013431975708008608),(857,3547423),(859,3219749),(860,3252517),(862,3350821),(863,68727597793340),(864,252559716987521837668862312452),(865,2069018730951779147328130038013958),(866,163284389371945),(868,2398261398059832451080),(869,3481897),(870,8560329699926144778374),(871,153935990169608),(872,170427859460103),(873,1783483730447679532),(874,1819512527466643500),(875,1842030525603495980),(876,15495814494059871223834),(877,32038674262801896899411984),(879,3800484177934461247513),(880,1022576255403432186992226877477),(881,107606942294677603507347529),(883,20804984885),(884,4612100396326377136148),(887,58033826394326647114735641),(890,1135044010395533352),(893,2150190453584585897409895756611588),(894,12101564055897871294532),(895,14499618272979467206722),(896,959378884239335556),(897,14942340130748496445506),(898,37480611406061045989883948),(899,3350845),(900,435579043897361968613270922097335309008913),(904,274853519207743932435632537604),(905,3547457),(906,123708816695429),(907,633901773822803814731207671928),(908,3252549),(909,8458666062551773356830278761873428),(912,3252551),(913,262472305868950137102397882384),(915,436899747094503449),(917,136902151053465),(918,3481929),(919,8264825944947502260245),(920,56494725384533198341711880284211937286),(921,14647120165776485146642),(922,16980222145),(923,14610298737421724516418),(924,1878068121400131634),(925,923334691372802184),(926,479174070493839378320782106385083955093524),(927,15089999660526313381934),(930,720660063086346249),(931,1396237944705564725),(932,80273342496875),(934,64987179224159199817785396),(935,693323801554271511112816205844),(937,1787965337157812228),(939,614079015092254635833548767285),(940,116561655931021),(941,462804790350056342200316459122524237955092),(942,1135037413527888044),(943,32522202938429374315049488352220407727767217709076),(944,9150634525732254580777),(945,51510120437479476006584577754678140981),(946,1040449725382860933),(949,23690199062),(951,11806208974137992618001),(952,117657945710616),(953,1026900988382969956),(955,900800198816596040),(956,954843394345042004),(959,14363033684),(960,3481957),(962,6789185535631103828020),(963,563003285909930016),(964,3449191),(965,3481959),(966,463926290513469465),(969,864771401797632064),(973,1134987379439861884),(974,13209264929291949719559),(976,963850593599782998),(977,1819515279198765102),(978,15384967400829514850329),(979,1035908187637710950),(980,1860053722890649650),(981,684627416702812184),(982,1008886589873487968),(983,113945870675636319288590361),(984,44130736737889595836571700),(985,551306617997880529880193097510144595607556),(988,3121529),(989,544971293066657824),(993,107605761594952351419375652),(994,881506399871442001552139001897),(996,77379554427031422361690272),(997,1040455222470844551),(998,126035128835753815359070244),(999,7121289979352054923316),(1001,16980295800),(1002,15385039458423552778281),(1005,1013427024415604872),(1006,14094753691269427748896),(1009,1117012568181407864),(1011,37783433282871452972195881),(1013,1441220604597805088),(1014,20804460594),(1015,900803498021822473),(1020,136902083575872),(1021,9445746396616426447049),(1024,1040449724912705683),(1027,2150175607069490878457444177166345),(1029,8560158537849188417588),(1030,210570906746930),(1038,567611759361745007864439024749683822510126),(1041,1153045214564393105),(1043,15053034108739421585474),(1044,9298280511169976664088),(1045,8117526769116613181588),(1047,841892317138354110433968857093),(1048,9445746396066402181280),(1049,2048763558144870203021163397152785),(1050,130300517490748),(1052,29058572326),(1054,4638699297136557733245304599129342490255392809),(1055,116556286443604),(1056,126035128867268016761905172),(1057,1040457421494182009),(1058,7933005263191407755399),(1059,68727597793372),(1060,8117526769114734035005),(1062,14020912673427523215380),(1063,2211017883516157902312198535028742),(1064,1878069770868924493),(1066,923326994321678470),(1071,8389320757),(1079,732948758531360015135107252228),(1082,125358687854692),(1083,7221300421097760886842462541389830),(1084,4612231004563861577748),(1085,4095636603756207259692),(1086,563009331411722265),(1087,97314161827905),(1088,46733271146521),(1089,940944446718709452740103675948),(1090,138555176222816),(1091,1585335794821455904),(1093,495449291633688608),(1094,30528513198035832360173588),(1095,1035946125218201747),(1096,66524480446484),(1104,1441187618040913952),(1108,66524816048160),(1109,175926222905361),(1110,633896635039470614642577350709),(1112,1026940575633997924),(1114,1153045214430683343),(1116,564564738362135384879714967593),(1117,139104060408001),(1118,20804157465),(1119,1153049059767722065),(1120,11363649248705133256724),(1121,13134824929951631450185),(1122,14430027799),(1124,1116972980930379896),(1126,126038375570805974517588009),(1131,11400542751698107121737),(1133,1044958822098583748),(1141,1040455223410761924),(1148,1819512526996881452),(1154,76473118393301974413525168),(1159,1333088032240345093),(1163,10920801290145732263953),(1167,446468079618549588933752905927079955136520),(1169,68727597342765),(1171,14094915813161847996484),(1172,29319919473846178935914504),(1173,3726625148993387438100),(1174,1008889885857685537),(1175,25636610142),(1176,70126220901798828529885329),(1177,14021056788617746849869),(1178,25636356179),(1179,3416421),(1180,15385039467770273890324),(1181,886472673890805450350734516265),(1182,9298127371192272715900),(1183,3383607),(1184,66527902998575),(1185,67707741649876616271642689),(1186,25636610145),(1187,3416445),(1188,37783433305411993916112928),(1189,828750302635163700),(1190,6287809440369762416709180925820934),(1191,3210116313278843133972),(1192,5679282685921314877181950060199942),(1193,210027525423126),(1194,87),(1195,63476924608178565469458703892888043526),(1196,20804182038),(1197,20804460597),(1198,30528513198035832360042501),(1199,3383679),(1200,765124324091123016781538009141),(1202,712789),(1203,1013428127551529110),(1204,4612231013362102345748),(1205,833250051756654632),(1206,3468280652822080593940),(1207,77379554427031419408810008),(1208,6789122479188201242676),(1209,8227540623839144910868),(1210,69518621680665625080029209),(1211,9150242659781672149086),(1212,4612231013362706186300),(1214,21542969438),(1215,76170481055921719178928181),(1216,9297843613623650787352),(1217,16644751480),(1218,15089756444153048276996),(1219,4464548955138304450577),(1220,37783396452460639445065788),(1221,15385147560759206117436),(1222,2398342471100670410772),(1223,16711123028),(1224,1072088113691598361382319587346),(1225,463918595274252313),(1226,169881459138601),(1228,208924121587804),(1229,3416405),(1230,1153045214095073440),(1232,3514721),(1233,37782732275078602449920048),(1234,767553654400544877282775416836),(1235,127008023060630),(1236,833231906056503320),(1238,6287809451250094793243592747188230),(1239,981897982155882520),(1240,67076719509569),(1241,3407993),(1242,144293848102692641370713890090665956753412),(1243,84627943648315083336130577),(1244,529902414494705247877689942041),(1245,25636610158),(1246,9445746397715199697049),(1247,1387141674136117293),(1250,66524815949856),(1251,210560839188512),(1252,549499632041197600),(1253,2629943),(1254,136904298799288),(1255,66524010545172),(1258,1153045214430625985),(1260,169328347742228),(1261,12101501008251732959302),(1262,1035942826683719814),(1263,1153060608197492924),(1264,139104864895060),(1265,16979525716),(1267,812187196989031197201966637124),(1268,262470492037476332793191841836),(1270,7933005284632488460420),(1271,115464959982556156892053524),(1272,118210990096519),(1273,32039670540121858879045636),(1276,107605761594955099728412677),(1277,4612100396326712680473),(1278,563003286044246048),(1279,1860043277530087465),(1280,70126110207819738898301060),(1281,3416373),(1282,1153060607593390268),(1283,140754468577468),(1284,14020088513049064284205),(1286,495447640419729440),(1287,3514709),(1290,7895931627206777421888),(1291,8560158546095726952584),(1292,88520954478656),(1293,8458398706495535794414775813185561),(1294,3449209),(1297,3383655),(1298,25636380763),(1299,25636356147),(1304,8781695137908314874032),(1305,77380550686333686760734917),(1306,9445746390018014355616),(1308,11363487112520941248532),(1309,1585320401323024457),(1311,869287647755051080),(1312,9445872482560236716185),(1313,292766964483670048),(1314,563017031751532604),(1317,292766964684947476),(1318,7416311777694326096017),(1319,169882935853116),(1320,208915598639164),(1324,27716984929),(1325,4464440867097980248089),(1326,7121289990348647751840),(1327,828750302635163781),(1330,274854729019115366590001463342),(1331,32704756601788351189812915342715224059542629457924),(1332,8389320789),(1333,175928370536496),(1336,29319919473868721944264712),(1337,8412616123095850721344),(1338,8539156908491013134474557767491606),(1341,463926291520200745),(1342,4464575992129231691817),(1343,4575283464424686755886),(1344,127008962699471),(1345,37783433305410893599178784),(1346,169328817643556),(1347,14610375307411482837058),(1349,175932665503792),(1350,123709353959617),(1351,20804182054),(1352,13134536697924198768681),(1354,175933739245628),(1356,27918311521),(1357,68725987049552),(1359,9150490368207477612664),(1360,10920927384338698674214),(1361,15384967400829514850324),(1364,68725986705446),(1365,25636380731),(1366,9297843613622644031512),(1367,13134568224770857803817),(1368,4612122914324849532953),(1371,6896281736338326593711902633959430),(1372,4612235516959917572128),(1373,1787965337627713540),(1374,3514697),(1375,990895282450432021),(1380,12101424440460527869977),(1382,13909259409475521249300),(1383,77380550686333686760472748),(1384,12544240884268099321929),(1385,12101519022649973981192),(1386,66526963793945),(1387,1013431976714698945),(1388,4612149942519683522601),(1389,32644723813294625893433412),(1394,46732801212441),(1395,15369265276),(1396,12986944723789791436832),(1397,25300811814),(1398,53332018634777),(1399,990895282383364229),(1402,20804059161),(1407,35736678244360),(1409,20892868616200),(1411,2398292919958219440148),(1413,66527634972710),(1415,1396172512890789910),(1416,292760365736050696),(1417,10330505466592283009046),(1420,117661972496408),(1421,10920927384338228887560),(1423,89464237222577360865640473),(1424,62870046267194771252543621),(1425,8560226109437932413073),(1426,905324690909896837),(1428,117661972824128),(1429,1013420430366113928),(1430,3121509),(1431,1607853794636169276),(1435,8302025731202809495692),(1436,1008885487811174433),(1437,1860055372158091323),(1438,33551491928950896100589612),(1441,562997786539687961),(1442,9445872500153832251552),(1443,262474118076930293647676858374),(1444,1153045213625295008),(1446,1153045214363574432),(1447,136353804877944),(1448,117107921231941),(1449,13909408037609945964597),(1451,68727597662268),(1452,1153045214430625945),(1453,8389599326),(1454,127558852092039),(1455,8560329705424642711685),(1458,127008962560166),(1459,8191322751508778467462),(1460,1873557925038669862),(1461,549499634591768623),(1462,69822882403525879189782660),(1463,1044947826982289544),(1464,8301827554674377588872),(1465,1612345298226036774),(1467,210027525423129),(1469,841887784256970507512711421961),(1470,9298185943824139460677),(1471,8120967193),(1473,544988885588246553),(1474,7674750867053080682641),(1475,119688268305299409180672066),(1476,1071983719337238694),(1477,76472860093845647872565441),(1479,53332421550112),(1480,123709890871459),(1481,20803952659),(1482,136353804714048),(1483,544961945942654984),(1484,70126110207823587592184006),(1485,1531277205727518788),(1486,1121520015763038241),(1487,3579091739247865233428),(1489,414377897109954580),(1490,13134536697925339521029),(1492,25636462686),(1494,14020966716627682336813),(1495,25636487265),(1498,563016479042773062),(1499,25636356155),(1500,99135643833552435346219033),(1501,1878056575655616589),(1503,1724930336477102102),(1504,27716730902),(1505,3579091739247529689110),(1507,70126110207819738898407560),(1508,1441220604597854240),(1509,980563370873363775201135149088),(1511,1711436584052031547),(1512,235851754471456),(1513,118205889585205),(1514,1612345298226110505),(1515,210014908588079),(1517,210013029539887),(1518,139103322226833),(1519,103912238424156),(1520,1387177408666705956),(1521,37480722203628425615786028),(1522,1603340297994674249),(1523,544953148775776276),(1525,210027525054511),(1526,1008926177124515936),(1527,1071984270166909129),(1528,1765472083670319150),(1529,32038895664264827462058000),(1532,127008492937417),(1533,544988887400448032),(1534,4095636594410358423596),(1535,25390246441303524251942918),(1536,1612345298225651719),(1537,12101501001654058819601),(1538,544991083806138388),(1539,124826092322168343896670229),(1540,5608467797629437747233),(1541,68725986828341),(1543,15385147574503101579341),(1545,123314344747336099095494722),(1548,557140121105158536195325837472),(1549,15385039471619370197028),(1550,8120606745),(1551,544994935452770340),(1553,13208332681420103868489),(1554,108211847827261846859669536),(1555,13134545706772720951337),(1556,544953148775759880),(1557,544953148775776264),(1558,139103322054809),(1559,8389599329),(1560,1639378441399312433),(1561,1603340847884836932),(1562,2398261396959851085841),(1563,1603336998922854436),(1564,139103590645953),(1565,2398346963153747886100),(1566,14020088513048997437500),(1568,14966300793),(1572,13134536697925339783204),(1573,8043748802220925706402),(1574,269902968788186869195566759980),(1577,14905446628855839596585),(1580,549490835948273696),(1581,7748142940296344128765738736795692),(1582,1531274456948449348),(1583,562985691106246678),(1585,24181209923189713613799432),(1587,66524816048153),(1588,122060220317767),(1590,463893303755218952),(1592,8560329699926614810760),(1593,1040449725382860936),(1594,1117012568382709880),(1598,262470492037476332790977060868),(1599,11806479192864682352657),(1600,14942340134597927993410),(1601,14610298741271156064322),(1603,14942245541958624911366),(1604,11474018942780788867080),(1605,1711436584253612092),(1606,12987070831176427241489),(1610,1026944424730042468),(1611,8265109703064537825376),(1615,680096876355780640),(1616,10330559509787341668357),(1617,1044949476249747589),(1618,16979255349),(1619,3800322039550977507336),(1620,238051180060713),(1621,3800322039550977507350),(1624,8117490733720645304465),(1626,12986944721041146568736),(1629,1441187618443624493),(1630,108210667235642776568061984),(1632,544992183317766166),(1633,170431214927919),(1635,421967749342159459622477478531062644752388),(1637,139103657795686),(1638,9335065923921254031385),(1639,8302025743298712567953),(1640,881501563282706316697627066372),(1641,139104060448961),(1642,5699991000398908616757949973831705),(1644,563016480049487932),(1645,14020088513050138124341),(1647,68009936535594184767242373),(1648,1121520017039089871),(1649,9445746393866841956512),(1651,1035950524204638342),(1652,66524815949849),(1653,563016478237302801),(1654,1044961020786016365),(1655,9445777926760882086064),(1656,209461327659033),(1657,66525352632337),(1659,828750302635262087),(1660,210015110176847),(1663,12544240884268099248148),(1664,981902380337037433),(1666,8389599342),(1667,1153045214564786336),(1670,136904768757944),(1673,210022761750653),(1674,8523265057948307865736),(1679,138552828133500),(1681,991319),(1683,8120606742),(1686,169328817643540),(1688,981897982155816976),(1691,1914069978505052168),(1693,4464598510126361813012),(1694,3210116313280722411545),(1699,1153045214564942025),(1701,1040455223679312073),(1703,15385039474917905080356),(1705,14899929111),(1707,210014841978902),(1708,12544168821175362166809),(1709,15385147558008749203492),(1710,66524815892497),(1712,1585320401457225760),(1713,1116976830227726456),(1714,8412679160296561352741),(1715,20804984882),(1717,2150158272886700134584118252052486),(1718,869295893421129864),(1719,71335183682455599869984942),(1722,67077121941551),(1723,11363649242107862130708),(1724,14430101654),(1726,436900847075991577),(1727,20804182041),(1728,1387164214124421140),(1732,9445746396615688069273),(1733,237502900961340),(1735,563000535318700064),(1736,8191322730618124664967),(1738,175926222856209),(1739,170431214952489),(1741,1878068121400131637),(1743,175926222913561),(1744,11363757346092111798297),(1745,8560050449808729710601),(1751,10330505479785952755729),(1754,990909029500002437),(1755,13134536681430517702697),(1756,1441187618913329169),(1761,1035947774888738918),(1763,11363649245956354228265),(1764,10920927384338698674184),(1766,66527366127657),(1767,123709353918617),(1768,828750302635278483),(1769,945823066051963421149261938732),(1770,170431214854169),(1772,1333122117772058632),(1775,11363505130768278126597),(1778,170439202234421),(1779,1153049061915754607),(1782,96725429056282854917668884),(1784,1720442134777831503),(1789,108211847827263496127111200),(1790,170427657920531),(1791,14905446628856040955950),(1792,2150098845719447346883892655210500),(1794,12544240880419607224340),(1796,126034243319974085320417305),(1797,4237626170582651432904893260144566382616428548),(1799,1603338098971279396),(1800,9445872506202152616098),(1801,14905203422929881440260),(1802,1531292598890307652),(1803,12544348975607361216585),(1806,1008890439170834528),(1810,11363649248705133297709),(1811,8032676040055618502021884586524738),(1813,37480611550193828399530053),(1814,15385048483766427336781),(1816,141302344679488),(1817,14094753691269427855407),(1820,127558852403366),(1821,1117016417478754424),(1829,69294284765881451651647282066041192514),(1830,123709890871443),(1833,210014908571687),(1838,391859900852379673),(1841,32947139744644019507281964),(1843,9445795942808457650352),(1847,77378373727307819205804185),(1848,1044941228771451043),(1851,32522202726094008448461711847363246010570252075074),(1852,614081131044552416202563977232),(1854,9445872500154973159584),(1855,37480611406061045989883941),(1856,54503702581409386520854173716939063300),(1857,486445391383273513),(1858,3800484189479333339156),(1860,1333162799232483336),(1862,12101501001654058950673),(1863,136904834859108),(1868,11474338740140002156585),(1869,16979525732),(1871,128108607766600),(1872,463926292661051433),(1874,2515288691101253948370709012561964),(1875,238048294379556),(1876,2150098845719558045365482201071620),(1878,11363757328498919055401),(1879,3468280652822080782356),(1881,1121520017173192864),(1882,10330505479785952739345),(1883,12987070831176427577376),(1884,1116976278525190177),(1887,74960189938586197033009272),(1890,1121476580557750356),(1891,10920936402532599889945),(1893,4464440851152645595156),(1895,1026935627428962436),(1896,1387141674538803220),(1897,2072663),(1898,139098422149144),(1899,8302034753246813429905),(1900,15385471822129722204201),(1902,762596453855854163665327636486),(1903,170427859460137),(1904,633901772974222060490687414333),(1905,1387164214594281513),(1907,9150485859658302169097),(1908,32038895664264827327799312),(1911,141304223694912),(1913,68727597809758),(1914,10330559516384881221654),(1921,105562780213273),(1922,117660630065216),(1923,16979525719),(1925,954843394345042007),(1926,14362632313),(1927,123709488226505),(1928,89464237222577361268318233),(1929,725146062138015752),(1930,13134568225872584286281),(1931,15385071002865149583433),(1935,1139534414541824193),(1937,981902380739707084),(1939,1153060607929049303),(1942,1010196854899879905402200621122),(1944,886449696736189497494751879175),(1945,299613528476544790095561170966),(1952,102762421292392473237463060),(1953,127558852591779),(1954,1044962120633180246),(1956,959356339216719933),(1957,127008694264015),(1959,463926290983329833),(1960,1153045213960839328),(1961,269902968640626434002379194434),(1962,544995482657988640),(1963,14295523452),(1967,123709756727446),(1969,933476915768205935775851126804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2670142 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96e07d8c871c25 0xb466d78eb51802 0x125c0a7847f123d 0x383c600825b0ebe) (w 0x299a0a7c5450752 0x100e24b8157004a 0x299c43986b91c4d 0x100c07d80af03da)) (q (w 0x217443682d1029e 0x1f0435283bb0746 0x1ed451183a91336 0x21843df8abd0a8a) (w 0x1edc49b8e0f04da 0x5e401a88630c42 0x8344388415001a 0x125a057c0e510d2))) (q (q (w 0x2bc07e82ef14ce 0x2184431885d10da 0x15141dd841502f2 0x1f0434280e510d2) (w 0x1ed451187b71336 0x21c431087bf157a 0x2f8a057c00d041a 0x2a8c24b831f08fe)) (q (w 0x33645f1414f9336 0x2f8a168c47f091e 0x124c37087a9097a 0x53c16a82d305a2) (w 0x18843db899b0f6a 0x6b428e414f84da 0xf5424d845f0c7a 0x1d0466880250056)))) (q (q (q (w 0x38541fb86ff0d7a 0x2bc0a7859f10e6 0x288c55e8e0f0752 0x1ed43df899b126e) (w 0x21c431080350f6e 0x21744368545041a 0x10540bc886110c6 0x341d180e510d2)) (q (w 0xebc56940af8776 0x1c7c6688001004a 0x11fc1fb86ff0d7a 0x2b4a106c5fb1892) (w 0xb92168c3d50866 0x1ad43368045008e 0x834168802503da 0x1204624855104da))) (q (q (w 0x217443685ff0bf6 0x5e4430849f10c6 0xeec0728869082a 0x1edc49b87c10cea) (w 0x21c431087bf157a 0x34057886b001e 0x1a6406f8100841b 0x154466886bb16f6)) (q (w 0x124c49b87b510ba 0x167c439802b02f2 0x266c07288691c0a 0x105443186210f6e) (w 0x40206fc00d10c2 0x1aec5bd86991bfa 0x17f42fa85af03da 0x1f0433a885d01be))))) (q (q (q (q (w 0x167c439802b128e 0x394434820d1c0a 0x21c431087b71336 0x218c057886b001e) (w 0x37e0068861082a 0x33440f685f50b5d 0x37c16883f70d7a 0xac2cf88731c2a)) (q (w 0xeec0bc885d10da 0x1efc55e8947126e 0x394434820d1c0a 0x21c431087b71336) (w 0x218c057886b001e 0x37e0068861082a 0x140288daf0201 0x48c34a8721075e))) (q (q (w 0xd0c3254005970e 0x30c1aa41018cba 0x41d740c18182 0x117c0608ad3000a) (w 0x1bfc390874113ce 0x1f043528713170e 0x266c70a87bf157a 0x144a000c6210f6e)) (q (w 0x1f3400084df19f2 0x15642d8810110e6 0x381424984cd01be 0x218c42e886d041a) (w 0x10540bc8861093e 0xe8c43380e510d2 0x1edc49b899b0776 0x21c431087b512be)))) (q (q (q (w 0x34057886b001e 0x18ec1698c068003 0x1f0c55183410a96 0x5e4431831f12f2) (w 0x1ed40728869082a 0x1edc49b87c10d0a 0x21ac00788710c42 0x16000800d015e)) (q (w 0x197427b8a1b07b5 0x1edc000800510e6 0x21ac00788710c42 0x10540bc8863015e) (w 0xe8c43380e510d2 0x2d341964001801a 0xe8c43381c50cd2 0x3631e849a800b))) (q (q (w 0xedc000800510b5 0x162798a048003 0x2be2458965018d 0x3063bf8965004e) (w 0x3c7c5c581c519c5 0x255406340c38cc2 0x2d3a072c0c301bf 0x30e06180e5056e)) (q (w 0x13bc33081c50881 0x30e54680c281cb 0x37a080c2f70001 0xcbc06040df865e) (w 0x15b458c40c181ca 0x39f2060c0e50182 0x6940d387fd08ce 0x2d3c476851b15ca)))))) (q (q (q (q (q (w 0x180c06080e50cc2 0x39460e80c081cb 0x1f8c0078dc28183 0x9c20e881281cb) (w 0x1f8a0bcc95511f6 0x1cd45ee81ed8a32 0x30457281a70ffa 0x5e4197881f11da)) (q (w 0x20420bcc6030c1a 0x2f94486420d9afe 0x30740bc42b791b2 0xa3c71c881885a7) (w 0x16c42ef82631e2a 0x334c19f8ad702f6 0xcf43058817038a 0x26bc272851907ea))) (q (q (w 0x1984169880f1006 0x1edc49b80c10186 0x83405781790c3e 0x187c3e086750e6a) (w 0x18340bc80df02f2 0x1ecc36a40af8b3e 0x373c47040c18006 0x2382061c37306f2)) (q (w 0x23dc04780df8c1a 0x6b46188e8082f3 0x19c434588a9069e 0x238400480f70f32) (w 0x7ac0bc82d50c1a 0x30c01a8e0f0752 0x15143ce8c1d1026 0x1c4c10c86390006)))) (q (q (q (w 0x1edc49b899b0cea 0x1efc55e87b51446 0x167c162861f0f82 0x1f4c43a80af1e0a) (w 0x11c0298ad2806b 0x11c20986c0808f 0x20456941798006 0xfc44e283af035a)) (q (w 0x1c943b3827d0d16 0x2436086710456 0x3dc547804702f2 0x18e428f800305de) (w 0x1edc4cd86750e26 0x204c06187bf157a 0x3c1430f87c10d0a 0x11e10c80df015e))) (q (q (w 0x15442d8865d1159 0x18344708e050bf6 0x204c061804705b2 0x1a143db89371336) (w 0x167c162861f0f82 0x1f4c43a80af1e0a 0x197450d4035806a 0x187c3db88e106f2)) (q (w 0x21d401a860d09ee 0x19d43f6859f0fa6 0xb143e9861f0f82 0x264c34040358b3e) (w 0x2d3c58c80ef001e 0x11e01a80010c1a 0x9e0238f07004d 0xc5c61b8a7f0181))))) (q (q (q (q (w 0xbbc557829701ee 0x3d047128ee30456 0x19cc00082c51aca 0x23dc49b899b0d0a) (w 0x3b4c470859f06f2 0x18e430f87c10f6e 0x9c01a8f0510ea 0x1d4201ac60d015e)) (q (w 0x11e67f83790cb2 0x24fc4af8e53151d 0x30622286508103 0x30f2061c7cd0fa9) (w 0x1f436440df8c5e 0xf2c011898481df 0x12414e417987aa 0x8e1ea83cb0046))) (q (q (w 0x12609581330cd9 0x20fa106c2f7142d 0x1574007892509ae 0x6260c48190851f) (w 0x1f043db8685012d 0x24bc47740978c3a 0x14e02983d0852f 0x2d40d0429d80de)) (q (w 0x1acc3ef42d38a2e 0xcb65df865085cb 0x30b4305803511a1 0x22a43ee873e806b) (w 0x6e4646888707ee 0x257c3e087130c5a 0x18743df89a10f6a 0xcf661784fa8373)))) (q (q (q (w 0xcf619e859f11f9 0xcf4478853f018d 0x90c000433d89f6 0x4641768d6c8487) (w 0xe8c2f580328747 0x2f7c31b403385da 0x208c29e80a5099a 0x19a40e58b5b0a02)) (q (w 0xf0c19780150bb6 0x72c32d86931192 0x310468343a385da 0x19a41d183b78eee) (w 0xcbc32d80151192 0xe8e17686930396 0xcc1d1865b0f59 0xe8e0de82ed067a))) (q (q (w 0x3a221ddc5930739 0x17ac16f835903b6 0x430f87c10ce6 0xbb40b480670112) (w 0x50c3498115120e 0x50c044897085bf 0x230c47f435985da 0xb842fe85c30f0a)) (q (w 0x1f043db8675126e 0xd6400082050c3e 0xbb408e88d3002e 0x39ba1acc693120e) (w 0x8a42bd82990bae 0x76c033805916ba 0xbb408a878502d2 0x19cc1de8143002e))))))) (q (q (q (q (q (q (w 0xd64480861f0f82 0x1664718693120e 0x404482131a29 0xbb41ac890100b2) (w 0xef42bd405991c6 0x224125800086b3 0x7d4000424b80ce 0xe7c49c868911fe)) (q (w 0x92c0b4806501e2 0xd6448081e903b6 0x18643e087b70ce6 0x16452e82950526) (w 0x47446982df0286 0x238c349890705da 0xcf429f83a3037a 0xac41b140598bd6))) (q (q (w 0x45467b40658cd2 0xbb41d180590396 0x7a603b884a80b3 0x1f3a0facc2f00b1) (w 0x2db2125c1150bd6 0x167c00a42938bc6 0x28020fac1f5052b 0x8342e181f313da)) (q (w 0x1d3404f859d147e 0x1f5a106c2ed0786 0xc64a283790062 0x184c2cf8911002a) (w 0x23b417681150bd6 0x14fc106869311ba 0x5602c81f5067a 0x83608e865b1191)))) (q (q (q (w 0xac60fa85c31221 0xb7e0a081431191 0x8321acc3791065 0x76c1ac88dd037a) (w 0xe400082ed0496 0xcf4019853f11da 0x16400a82b10a92 0xa5200ac1f50ffa)) (q (w 0x71c10688dd0062 0xcc29f88ed002a 0x16419e82ed0562 0x10ba00ac69303ea) (w 0x255400a40318b62 0xce0448000802b 0xf1201cc1411ba1 0x1b143bd80ff1446))) (q (q (w 0x362202cc22f1d0a 0x394044c4f508da 0x1644808151133a 0xf0c00a800f037a) (w 0x13ec39580010cca 0x3962d0861714d2 0x26744588c951691 0x39447f81cb02a2)) (q (w 0x199430285a10786 0x39630b8a6909f6 0xdf20fac6271d1d 0x7d40008059122a) (w 0x1cac315800101ca 0x3c17d834b0cca 0x223a072c5a1002a 0x244a0fac00f0282))))) (q (q (q (q (w 0x18145be800114f6 0x246c2d083c30e56 0x3c00a80e50c06 0x2072c60700e6) (w 0x1a144ec420d847e 0x127c4008292847f 0xa4e2e88b888497 0x1edc247822b0fa9)) (q (w 0x187c0ea83791256 0x4cc042422b8002 0x2165f38c290256 0xa56450823306a1) (w 0x289c158c87b0c9d 0xabc0fc42ed8bf2 0x37217dc5e90be6 0x6c449640dd8056))) (q (q (w 0xd660d88b38867b 0x1f821becd230f41 0x197400243a3835a 0x8ae1158776800b) (w 0x2ffa1e2c4771709 0x4ac099841701fa 0x3a0c6608a7d139e 0x2d121edc0a703c6)) (q (w 0xfec3bc85971e26 0x197430188c90c1a 0x2cac26380a087eb 0xf6c3d6865d08e6) (w 0x1e9c1e186031192 0x2863d580010ee6 0x187c050839f0439 0x430188c90f4e)))) (q (q (q (w 0x100e2c386cc8143 0x165c5a281a50179 0x10432e8779073a 0x2841ed836f0f5a) (w 0x1eac1e180010ee6 0x180c46484030f4e 0x146c20540a18c16 0x159c6ac40bd8a32)) (q (w 0xdcc1c380bd0b86 0x1b5c165879c87b7 0x2e941fb84a50756 0x15141118bd516e6) (w 0x38541ed877310a2 0x19d44cd89371446 0x187c3e087b70f6a 0xf0c1b983650e92))) (q (q (w 0x127c2f187a7040a 0x88e020877906de 0x214c041868d1399 0xdbc00083c30446) (w 0x181c1cd42238292 0x138429f43ab8c0a 0x187c3e087730736 0x1ddc1b783ab1192)) (q (w 0xe4405e8b6687b7 0x31403644038292 0x385420683f70e46 0x37642018779072e) (w 0xe7c1ed8b650f4e 0x2af418283d10866 0x1efc35286731336 0x232430f87c10f6e)))))) (q (q (q (q (q (w 0x88c3bb807f0756 0xdcc00083650e92 0x1b628f836f03b2 0x264c425800f06b9) (w 0x88e1b780010eee 0x2a2a1edcf0d06dd 0x171475985f10532 0x1f7c497864f0a02)) (q (w 0xb9c49f86750e16 0x1e9c41682050c5a 0x3c33180830b32 0xf0c23983db10a6) (w 0x43d081350446 0x1b43cd413586de 0x178c0f481490142 0xbea036c36f093e))) (q (q (w 0x1e6a050c3f90cba 0x57441680a10522 0x11cc1b287490b3a 0x1de41ce84270ee6) (w 0x127c2f181e90082 0x28ca036c06d06de 0x198c301859903f2 0xe741fc806d10a6)) (q (w 0xdbc24f85e304b2 0x12ba036c4730082 0x211c2d885e90ba6 0xf02050c539099a) (w 0x31fc087415d93f6 0x6940668bc9003e 0x57426684db0a76 0x257c0508669105a)))) (q (q (q (w 0x18743e087b50e26 0x164c3cd80bd1192 0x1b430583870c0a 0x11cc0f487a70ef2) (w 0x9641b285e30082 0x1e4a036c49f06de 0x25c2128315166e 0xe5c07e81251546)) (q (w 0x170c3db87790eb2 0xdcc0a4861d0c22 0x1e6c30288c900da 0x18441eb40978c16) (w 0x19a40e58b65146a 0x25c401800b03d2 0x100a04bc36f03b2 0x41b98a5b073e))) (q (q (w 0x25c2be81e90b2a 0x1ddc30288c906de 0x7dc1fb40a180da 0x57655b8e150246) (w 0x3ad424b847f0e45 0x5760ae88570b2e 0x1e6c0918411170d 0x2adc0ae8793015e)) (q (w 0xc141e88433074e 0x1efc352899b157a 0x187c20687c10f6e 0x1fc0508779072e) (w 0x15f400081e90f4e 0x181446480970b2a 0xdbc1b983650e92 0x25e03687770a3e))))) (q (q (q (q (w 0x2c4168f4918cd 0xdbc1d588c90ae6 0x1b404b839b0732 0x1b404b839b1eae) (w 0x348c013406d86de 0x4d42cd85e8812f 0x3c33181e903f2 0x286036836f04b2)) (q (w 0xfe405085571191 0x25c3cd8427083e 0x1b43d083850eee 0x2a341cc40978722) (w 0x2d0a04bc0970c22 0x2c03687a11e92 0x3d5c1b78097105a 0x1b43d08f0b06de))) (q (q (w 0x9640fc85e880db 0x25e1b7800f0b32 0x25c32b86330f35 0x1eb41b78083105a) (w 0x11ac1e1877900da 0xe7421383f90736 0x28661380a6812f 0x3cc45f1825b0e61)) (q (w 0x202c41681b7184a 0x1f04352854503b2 0x1ed451187b71336 0x9b430c87bf1342) (w 0x30945f141358002 0x126c0c884d7034a 0x1ac09280fd062a 0x284000859d026a)))) (q (q (q (w 0x2e6c7078c3304da 0x266c49b8a231342 0x18643db87b50f7e 0x7a43d381490a8a) (w 0xdcc1b287490bc6 0x1dcc1cd836f0672 0xe742148425081a 0x1b43d680971192)) (q (w 0x19da04bcf0b0ef2 0x2f8c3c88503176e 0x183404b41258b72 0xf4209ac36f10ae) (w 0x296c55e80011b46 0x261c1cf87bf003e 0xce41b985790c42 0x1b43d6836f03b2))) (q (q (w 0x1f141378bf282bb 0x17c2ac8be11e22 0x19cc34289370faa 0x261c3e087b703c6) (w 0x1624000861f014e 0x1d242f1877702ba 0x1eb409a877306e6 0x191202fc36f00da)) (q (w 0x10a41b782590382 0x16120aec2bf07f2 0x1b7437f81c19916 0x32f47a487bb0552) (w 0x251c3e08713036e 0x18643da8a230f6e 0x4ac015867a83ef 0x221c6158c2907ee)))))))) (q (q (q (q (q (q (q (w 0x88e30c87bf1342 0x1d240fb815d0f25 0x9b404b836f06ca 0x24dc61985b31c1e) (w 0x288c1d48ecf0f6e 0x7c1cc85450f6a 0x2af41b987771806 0x1dcc3d386190f7e)) (q (w 0x576000806d0f5a 0x35bc0da84310445 0x2741ee879d003e 0xaf411e82c500ce) (w 0xce41b287491016 0x1f0433a825903b2 0x1e9c30c87b51446 0xdbc2ce806d0f5a))) (q (q (w 0x30940dc81f684b3 0x57412c882d036e 0x9b400085b10b66 0x268470780a11866) (w 0x1ed43df89371446 0x1e9c2a286190f6e 0xd943a4813500be 0x1b43d6836f06e6)) (q (w 0x214a02fc0970ee6 0x25c1b7805f0c0e 0x162417b8e7080bf 0x4d60f4800b1006) (w 0x3c400f81c70321 0x371c6bb8e8d062a 0x1a1455e81350002 0x10a430f87c10f7e)))) (q (q (q (w 0x23243bb8399084a 0x14fc07285e3058a 0x17c401800b03d2 0x1b43d6836f06e6) (w 0xd7202fc0970ee6 0xdbc401800b01ca 0x348c02f409780be 0x214c007897482bb)) (q (w 0x1eb404b836f02ba 0x39c202fc05f00da 0x181402f409785f2 0xdbc573805e82bb) (w 0x210c3ac81888373 0x1e4c40181e9037a 0xc5418f80f101fa 0x1edc4cd898b0936))) (q (q (w 0x18e426b86190b86 0x1eb41b987790372 0x17c0ae88c900da 0x17e02f861106de) (w 0x167a036c60310a5 0x182c3b987770ac6 0x3334205415d8016 0x232432e874f1e4e)) (q (w 0x626416800b0c06 0x34ec6f684171d49 0x29c050873d1bf6 0x26840c487ad036e) (w 0x1a144cd89371446 0x1ed43df87130d4a 0x232430f87c10f6e 0x5742f186030f4e))))) (q (q (q (q (w 0x1de44b285970f42 0xd943a480010c1a 0x20b43cd860b0ee6 0xa645c140a18016) (w 0x6dc6148067047a 0x626306883a82bb 0xfd420541b98b2e 0x3c9c1ef80670762)) (q (w 0x1eb432e847301d6 0x180c46481b902ba 0x17c0ec81d70b3a 0xafc2d885ee82bb) (w 0x17ec00f855108f2 0xde47028eb50bee 0x183432e87790b2e 0x24dc4cd87c10d4a))) (q (q (w 0x5743bb861d0f6e 0x3c520e3c60b0ee6 0x3d54092408f811e 0x49630e87b512be) (w 0x4942a883c90a15 0x32f46128377011e 0x8f42c487a70a8a 0x1140338075057e)) (q (w 0x3ad45f38c29003e 0x1a9438981d903ae 0x1edc49b899b0f82 0x1efc4d087b51446) (w 0x71c3d681b70c3a 0x2840ae87490eee 0x182c3b98365105a 0x2c0dc800b0f36)))) (q (q (q (w 0x1b63cd806d0f36 0x12a43d6802700b5 0x3c34429800f0f4e 0x2c050806d0f42) (w 0x25a013c79b0c16 0x27412b405b8b36 0x1d60c4879a80db 0x4d446485e30455)) (q (w 0x52400a80e503d2 0x23e32f860b0ee6 0x25e2cb8c05014d 0x214c04185630691) (w 0xefc7044097812e 0x19c03640a186f2 0x28441b859d047a 0x1ed43df895f157a))) (q (q (w 0x16c464861d0f6e 0x25c000859f057a 0x259404787ab0b2e 0x7640eb836500ea) (w 0x2bc3d6860b0ee6 0x1e6a013c79b004e 0x1674000405b8c1a 0x19d4462895880db)) (q (w 0x1d61b8861f0f82 0xfec203805b1e46 0x1f8a02dc0270802 0x1e6c203805b0c06) (w 0x9e013840107f6 0xe4a02dc6030de9 0x2e44088408f8242 0x2862d28e62812f)))))) (q (q (q (q (q (w 0x2daa053c0411209 0xdac07041118b92 0x4861b486c281c3 0x3132092c5a714c9) (w 0x3fc1fe41358b4a 0x626140846e82bb 0x48a0dcc31f1081 0x18b4719412389ae)) (q (w 0x33e23c80ce838f 0x9a0fbc0fb105d 0x18c4466422b9882 0x96617e800084af) (w 0x166c000425b8c56 0xa0615a800084df 0x2148c2bd0001 0x160c00042a98b2a))) (q (q (w 0xaf62c48000856b 0x217bc58f0001 0xbac00042f985f2 0xafe15f800085d7) (w 0x2157c2af0001 0x27400040998132 0x27e04f8000813b 0x2049c0930001)) (q (w 0x84400041f383e6 0x84e10980008423 0x2178c2f10001 0x8e4000423b8476) (w 0x90612080008473 0xc1a000c23d0001 0x864052423d8432 0xbee10c82fe814b)))) (q (q (q (w 0x167a10cc2190601 0x3cca013c79b004e 0xbf66cf84a704ce 0x1aba17fc12f0352) (w 0xc0601385c306e2 0xc0618086051191 0x24a2182c09f07c9 0x12bc25a8501024e)) (q (w 0x2741f1430786e2 0x1134183433980da 0x6d41f283df00ce 0xc143d58339003e) (w 0x1ddc03688db17da 0x101c1fd837100be 0x83c3c943078802 0x9c1b28749002a))) (q (q (w 0x27c03683e48673 0x40415e823a8693 0x76403b84c103d2 0x1f0203bc14903ae) (w 0x30bc013435d9d4e 0x2c148807686d3 0x373c3d640778292 0x38021b4c05f06d2)) (q (w 0xce4183436b80de 0xfec1b487791a02 0x540058401080e 0x83c3bb43398292) (w 0xd946ae8d31078a 0x9c3bc805f0e92 0x100420383fb06e2 0x543c981490016))))) (q (q (q (q (w 0x211a107c33906d2 0x75c0f4857d19da 0x135c69187a10602 0x1de4013814900be) (w 0x1f2219cc77306d2 0x156c2ba85bd0baa 0x15f454081cb0cd2 0x75c0ec81e90016)) (q (w 0x1eb469187a10602 0x52402f87730672 0x187c06187b68017 0x7a4475877706f2) (w 0x1de40a4805f004e 0x348c3d0820f03c6 0x83c03a83690016 0x73a03acd230f42))) (q (q (w 0x2b343db8d5b0906 0x1d43d684d70c42 0x9c3a4800b03c6 0x2e10783690ef2) (w 0x306c4c582d519fd 0x1d61bc84d71336 0xc1c18087731366 0x19d437341e9804e)) (q (w 0x187c11587c10962 0xfec20384011a02 0x83c005807706e2 0x9641378d0c8017) (w 0x39422b879280ef 0x1eb4303877909ae 0x9c00588c900ee 0xc7c7a78772841f)))) (q (q (q (w 0x1e9c01382f50c0a 0x23240728793001e 0x1e4a115c20f0016 0x1e9c10780e515b2) (w 0x18ac33187ad001e 0x9c00588c90456 0x8ae00588c90d26 0xbd600586931191)) (q (w 0x1dcc0078f4f0f4d 0x9c18f822b0b22 0x3943c9820f05ea 0x1eb2005c00b1192) (w 0x16643c98ab1049e 0x2c3d580270106 0x280c3db825f0eee 0x187c3d78c1e841f))) (q (q (w 0xc7c3c980831192 0x78c2b1820f05ba 0x2c3d580fd004e 0x18146e688c8841f) (w 0x156a107c20f0ee6 0xc042be81d7106a 0x3c464805f004e 0x1ebc310422b8f4e)) (q (w 0x3f401381e31a76 0x83c3d3800f1192 0x2b22127c00b0f56 0x19d455e8763086a) (w 0x1f043df88471de6 0x1ddc1cf85b10b8a 0x3d0c2ad85750c3a 0x8ac0eb81d90bc6))))))) (q (q (q (q (q (q (w 0x93c3b983010afa 0x83c3d3800f1192 0x1eac02f874906ca 0x83e24f80270016) (w 0x19a405e84ff0145 0x135c14887ad0002 0x3d8c4b48793099a 0x16c42de81d901fa)) (q (w 0x75c30288c90ab6 0x83c154805f0602 0x28e013800b0f56 0x3d8c05180b70f25) (w 0x135c3d680bd099a 0x232407e85b112d2 0x9c00587ab0c0a 0xc040eb855b0b7a))) (q (q (w 0x187410782a900be 0x3822051c6051192 0x3f41bc8f15001a 0x1aa05bc9371336) (w 0x3f43d7854f001a 0x1afa006c7b71336 0x15443168847051a 0x110c49b800d0aa6)) (q (w 0x1eac013861d0f6e 0x3605187730016 0x19c78a88bf07a9 0x76c3a882430f02) (w 0x2dc0238cff0e52 0x20c17c866506f2 0x2ac426b87930522 0x2c3d580fd004e)))) (q (q (q (w 0x11e00787a704de 0x198c31582f90ddd 0x2c3d580470f5a 0x83c13780a30ee6) (w 0x3b14006c00d1192 0x2f840278e0a808f 0x78c58f8f111b92 0x18443b9406b80fe)) (q (w 0x2c4c079806b0147 0x19cc3a483651d96 0x1edc4a389370d0a 0x18843e086a50946) (w 0x2324013800d0ef2 0x1ae00587ab008e 0x1c6403c874308b9 0x29f4103838312a2))) (q (q (w 0x14a42808bf90f4e 0x95c0f185b30c7a 0x1ddc3088773119a 0x19cc4d084a300d6) (w 0x1f043db87bf0d4a 0x1eac00687790c42 0x11c46480270016 0x3094111887680d7)) (q (w 0x288c4d08133191a 0x30ac00f8685126e 0x1edc3da87bf0a8a 0x1e9c033809d0f82) (w 0x3d143b980010c42 0x184403681d703b2 0x1d241b28777060e 0x1eac0068779093e))))) (q (q (q (q (w 0x11c46480270016 0x31f2035c06b0522 0x2c3d5874906ca 0x113c65a83d280f3) (w 0x13416a81c100f2 0x1f043528c2902b2 0x268455e87b7128e 0x9c03586210f7e)) (q (w 0x2c3d580471192 0x36c39b404d83d6 0x3cc16a85e10382 0x2c3d5874906ca) (w 0x1edc4a3806b004e 0x36a05ec7bf1342 0x1ac31087bf1342 0x1eaa06dc0471192))) (q (q (w 0xd94403800b0252 0x70600587ab0e92 0x70429484d100f1 0x2f9c31087bf1342) (w 0x70600587ab004e 0x1ac31080bd01b6 0x1340f580471192 0x17f431e8552809b)) (q (w 0x2ca05ec2db05ba 0x14b428080bd01e6 0x1a143a483650a5e 0x1343db89370f82) (w 0x18843df89a11d6e 0x2324035800b0f56 0x562059c027008e 0x3e407985e100f2)))) (q (q (q (w 0x134405e873700f3 0x1a14352874906ca 0x1343db89370f82 0x18843df89a11d6e) (w 0x11c464800b0f56 0x1ac059844f004e 0x2c03c87aa809b 0x1e63a483650e6e)) (q (w 0x1e461489f90381 0x113c02685290a06 0x24dc4d08eb70166 0x1edc3df86a50d0a) (w 0x232401386210f82 0x1ac00587ab008e 0x13600687790146 0x8a411286971dd1))) (q (q (w 0x1e4c0d5804c80d7 0x9a2026c00b0f56 0xd94026861d0f72 0x11c46480270e92) (w 0x1eaa026c00b0f56 0x11c464800b18ce 0x141a03cc027063e 0x1e4c33480271882)) (q (w 0x1de402687ad00f2 0x3602388c9001a 0x1404013860712ed 0x21e2023c6690a0e) (w 0x143c328404d863e 0x18ec20c82c7038e 0x257c16c82dd04da 0x1ed438986850372)))))) (q (q (q (q (q (w 0x13430e87c10f6e 0x127407886071192 0x11c3c9831f09e2 0x9c02f874906ca) (w 0x1eaa023c00d0f42 0x11c3d6800b04e2 0x11e00687a1004e 0xe944a7847d1a79)) (q (w 0xa4417c80830cca 0x1de407e800d0f42 0x1e9c00587ab008e 0x39743d0404d801e) (w 0x11c3bc831f001a 0x1e4c013800b0f56 0x341be404d809a 0xf7c67380ce80f3))) (q (q (w 0x198c23983e904ea 0x2ac461a87ad003e 0x1ddc04185990f26 0x18143b9856303c6) (w 0x1e4464800f009a 0x34023877901fa 0x2c3d5805f004e 0x11e4648693001b)) (q (w 0x11c0058c2b0f55 0x13600587ab025e 0x1b6a03cc621008d 0x16bc67480a397ae) (w 0x1eac3a4862d1792 0x170c3b980270016 0x1fc03d800d008e 0x1c4c00587ab009a)))) (q (q (q (w 0x257c3db89470f82 0x1e63c980790f6a 0x732059c5af0145 0x3403c866905d6) (w 0x1fc03d801f057e 0x1e600587ab009a 0x1dcc3da854513fd 0xe7c03685930c3a)) (q (w 0x11cc1f087a707d2 0x17c03c877711d6 0x1360268067008e 0x69c00f85eb0b81) (w 0x134006800b0f56 0x80c55b401f8cd2 0x2b5c06284cd044e 0x2ee4168844d0e46))) (q (q (w 0x147c1bc88511c2e 0x266c3e0867300fe 0x187c3df8abd0f6e 0x17c2e1877280bf) (w 0x2c3d5874906ca 0x34175804d004e 0x9c620801f008e 0x9c33483b7008e)) (q (w 0x7e02681a5008e 0x136026800b1811 0xb9c165828505d9 0x1343c9405f85c6) (w 0x14fc3bc401f803e 0x1eaa00fc00d003e 0x1ec4023800b15aa 0x9c006801f0f5a))))) (q (q (q (q (w 0x17a013c04706fa 0x11e316864f0b5e 0x13615f81c316e1 0x1f7c512405f8152) (w 0x2f62398c7080f3 0x1fe2062c2bf08e1 0xbac1ad40cf8106 0x7062868d7c81b7)) (q (w 0x57e297815f0a59 0x3c40c80e51139 0xa041578262839b 0x2f8c22789b083af) (w 0x2abc26a831d0bea 0x1f543248b9b1522 0xc4cd89371836 0x7660f18379120e))) (q (q (w 0x7ae48e83791079 0x81e58d836b1541 0x7ae18b831d03d5 0x7ac1f5845513cd) (w 0x1ca41bc80090e4a 0xc7436382070df6 0x3fc48e80f7062e 0xc5c103829d1256)) (q (w 0x3fc07b8379123a 0x7ae39486c71256 0x1b1c03780530449 0x235c16b40538e52) (w 0x10cc16389f31826 0xf541e88c5308aa 0x240f183791b92 0x24ac07b80ff0cf2)))) (q (q (q (w 0xebc1f585b880df 0x9743c0822f155e 0x91c16382d70dd6 0x3842107c1e306f2) (w 0x15ec2bc85d70ba2 0x249455784fd0b62 0x214c375825d0f02 0x246477181e306f2)) (q (w 0x7f41cf84310742 0x24392820f040e 0x78c029830d0f2a 0x3fc36381eb06f2) (w 0xc48e892b01ee 0x1bac2428ad0840f 0x279c61387810ea2 0x1c941e382071826))) (q (q (w 0x14c037892b0012 0x1ca40f5837903c6 0x1be001891d0d8e 0x1a143c08db705ad) (w 0x304c24987550ea2 0xf2c4ed844f13e6 0x7ac029800900de 0xde448e80030e52)) (q (w 0x76449580ff03c6 0x76677789de80df 0xf9a0f5c31f1a59 0x7b2103c09f00da) (w 0x341c4ee41ed8a36 0x49c62f81a50a82 0x140403084b3095e 0x3c349805b125e))))))))) (q (q (q (q (q (q (q (q (w 0x15406a405b8cc6 0x24c66f405581b2 0xb6401581ee80c3 0x94418d82c717c2) (w 0x41c013402b8d6e 0x83e07f86c081b3 0x88e0b789f11c39 0xf3424e83570e01)) (q (w 0x164c5b74225800e 0x4dc7544229870e 0x77c2808aea8457 0x11a128c205049f) (w 0x1ed433a894712be 0x96a023c7c10f6e 0xf9212bc65704de 0x15ac1cf8a01007e))) (q (q (w 0xfe120824303fa 0x5b40b880331c39 0x90c10b820c84b7 0x97604c8168842f) (w 0xb6017802d13b1 0xd4a017c31b1da1 0x65c454425f86b2 0x9c62e489ba84d3)) (q (w 0x154a13ac62d1ba5 0x16d459785b503ce 0x40452042818646 0x1a14771428d8522) (w 0xb4665487c0853b 0x187a0fdc27303f5 0x101411c427386ba 0x78c06581d48473)))) (q (q (q (w 0xaf41088e388197 0xb6e0368e6683ab 0xb6c2f482af03f1 0x2bc44a41f980da) (w 0x23bc29b882085db 0x4040e5836285eb 0xc1e08083608603 0x4c00e80190019)) (q (w 0x6400980268673 0x365c48d4013803a 0xd5e7a88012803b 0x14f423284e30025) (w 0xd660e589bd1ea2 0xd5a1adc99d0025 0x4a1abc99d1062 0x72c4ce8b4d0112))) (q (q (w 0x8ec18883068113 0xaf414881010602 0xd8c0ea82aa860f 0x4a155c2eb0522) (w 0x338c26285430856 0xcc049800c8623 0xce078825c801b 0x5e607b849102f1)) (q (w 0x187c3e0867507fd 0x4bc17e425d97f6 0x1ae43ca42fd8006 0x12ec2d141ef83de) (w 0xd86049802686bb 0x246a12ec25d0a4d 0x6a417e43659996 0x7be0f7888285fb))))) (q (q (q (q (w 0x6c0088017003d 0xda60de8a5e803f 0x1a94001828317cd 0x3062141c61d0f82) (w 0x3340e183e709ce 0x7e00f8475013a 0xbc4066c1bf1295 0x18c10b436b813e)) (q (w 0x1d44524063841a 0x92a03ac8931136 0xbdc04f8305071e 0x8362c082130766) (w 0x2082109c46d0025 0x32c2182c8a505fa 0xa1c369436f8376 0xa1e001868f0ea6))) (q (q (w 0x7fc4ac822b0435 0xb1433a8469151e 0xb3424087a88457 0x53435a886e86e3) (w 0x282024c90f0092 0x286321864109b6 0x3ab20a6c0f10315 0x5440b4377858a)) (q (w 0xe0e18d8bce86fb 0x24c21bec37d1135 0xc7c10d438588ee 0x1ee03d841a870f) (w 0x6c0088017004d 0x1c4c48182fc8023 0x6e05680c4802f 0x316123813508f5)))) (q (q (q (w 0x2a123c11706dd 0x3b64489400b8236 0x91c308849d062a 0x242208dc013022e) (w 0x33ba123c31f0c1a 0x38c0bb42a98552 0x68c0bbc1a101c7 0xa3632f828c8343)) (q (w 0x2f6c4e242fd913e 0x18643da895f18b6 0x99451382d68723 0x1c4c1c8831d06aa) (w 0x1ed44af87c10d0a 0x2ba4282852d089e 0xd5630c87bf1342 0xe464e78e7f1121))) (q (q (w 0x35c058817712a5 0x1fa404c81bb057e 0x17411c40b19556 0x5a4078810703d2) (w 0x67406b80a9127a 0x6f414687ff0132 0x2c400881010522 0x257c3e086b30cea)) (q (w 0x14b422685050f6a 0x17630c87bf1342 0x16c440b8379124d 0x197c19f88bb13be) (w 0xd5402e88091042 0x133409183f70d56 0x14b4294845b089e 0x1414574850d1752)))))) (q (q (q (q (q (w 0x257c3db89370006 0x18643df89a10f6a 0x2c6474824c80bb 0x2c444a828d052d) (w 0x257c02e88110a1a 0x307400186190f6a 0xa34126889280bb 0x143429484d711be)) (q (w 0x268446c88a7101e 0x19ea06bc6190f7e 0x2364453815f0256 0x48c290840e8247) (w 0x3bd407e88d90a12 0x21422987368247 0x48c6b0852d0506 0x3bd461481f7008a))) (q (q (w 0x268428280d701fa 0x1efc35286851336 0x236430c87c10f6e 0x17602e88cf114e) (w 0x2162d585a70c9d 0xc9a06bc1b100b9 0x5e444889cf04d6 0x250432941238e0e)) (q (w 0xe420bbc39102d3 0x2bac30a8137041e 0x2ebc4a989410b8e 0x257c5db87c10cea) (w 0x2edc0918c130f6a 0x148c26b8ba90247 0x1ed44af80030a4a 0x17430f87bf157a)))) (q (q (q (w 0x18546b5419d81ae 0x7a66178391144a 0x2edc0b481f788aa 0xc107c50d0a4e) (w 0x1ed44af87c10cea 0x187c3df89a11476 0x8e417e89988473 0x187c3db8947033a)) (q (w 0x135c091419d81ae 0x257c00185250a46 0x187c3df8abd0f6a 0x28ec10741239036) (w 0x35c0ce881b0246 0x1efc33a895f1342 0x17430f87c10f6a 0x2d6c46f40d78006))) (q (q (w 0x6c4449850d051a 0x35e02e80d7101e 0x148c26b8bb702ed 0x1740d580d68247) (w 0x1fc4093803281af 0x2d6c0d789530722 0x1f0433a88e9034a 0x1ed44af8169176e)) (q (w 0x143444a81010c32 0x35c02e88110362 0x932019c05d0356 0xa54609405d8006) (w 0x194a06bc5090a46 0x2141264177967a 0x257c107c003033b 0x1bf211cc6210f6a))))) (q (q (q (q (w 0xe440f48491089e 0x135426b8baf1556 0x18544f9854683d3 0x48c31a81051b2e) (w 0x1ed44af87b70722 0x59c16287bf1342 0x3b7c26a84cf09ae 0x41631087c10cea)) (q (w 0x2af43da895f03d1 0x1f0433a8edf0f7e 0x30e449041238c42 0x8e409182b7113e) (w 0x24dc00184cd09ae 0x48e01986210f6e 0x28ec55581f704b9 0x257c3df89a11dbe))) (q (q (w 0x18843e086750f6a 0x7a42d38bae83d3 0x257c00181230472 0x48e01986210f6a) (w 0x7a63e081670455 0x2352082cc050209 0x22ec2d885bb155e 0x7a444981050922)) (q (w 0xc26684d711be 0x236431087b7126e 0x86c30a8ea8820b 0x1e8a0f4c6751dbe) (w 0x97433c8d97086e 0x1ed44af8469175e 0x3b7c16287bf1342 0x1a3c31087c10cea)))) (q (q (q (w 0x266c0018123020a 0xcc0b386210f6e 0x1f0404281e8820b 0x2632091c7b512be) (w 0x38c0d141e9858e 0x283422986da81c7 0x68e28483cf017e 0x20e20fbc38112b9)) (q (w 0x194c50687df04fa 0x26b2115c5090b96 0x1dac5388675008a 0x57c59e843b0eea) (w 0x27a4640844f079e 0xc740f482331bfe 0x199c6ba41e99496 0xb1459e8cc30416))) (q (q (w 0xa0e09b875284bb 0x34dc37b4295918e 0x116368804500a2 0xb140fb8379052a) (w 0xb8c38d86f283ef 0xb1431c837903ee 0x1c0c39b87971d36 0x231c48e81e90456)) (q (w 0x7a626784d50c06 0x2644227877502bd 0xc5c18e823313d2 0x5e42908bda82bf) (w 0x19d413b872d0fbe 0x1b4410480450dee 0x57c1158c130012 0x3dc248804b05aa))))))) (q (q (q (q (q (q (w 0x180c463891d03d2 0x68a022c4cf09aa 0x113464f415f967a 0x57c48c8c73134e) (w 0x24746ff89e91902 0xc7404f82c5118e 0x63c26484ae82bf 0x28045e38c750076)) (q (w 0xecc1068c730692 0x246201dc09f00da 0xc5c01d815f04ba 0x23740258315063a) (w 0x2bb440f81b1008a 0x135430188c70916 0x68201dc4cd099e 0x28343ef827f0d66))) (q (q (w 0x11612285c902ee 0xf3a0afc6ab0a1a 0x5de284844f0b8e 0x249201dc03b13c5) (w 0x27a20bcc03b1816 0xc5c0bb8c1302be 0x1354267804b063a 0x237c30388ef0362)) (q (w 0x3c48d89211196 0x23bc0db8ae482bf 0x21fc01f41a18c0e 0x2cf45d787d90f12) (w 0x1514025831d062e 0x23bc48984cf09aa 0x20843038605013e 0x246c0af81a11052)))) (q (q (q (w 0x3c1378c0b1196 0x249201dc03b02f2 0x57e605803f8c1a 0x5e60af8aed11d9) (w 0xfe605803f11d9 0x237428f849f00dd 0x328a037c9251d36 0x12d40138127027a)) (q (w 0x14341d988010996 0xec03785870362 0xfc0bc881f1816 0x6ec526406f9232) (w 0x2ebc65487de827b 0x12c18e8317167a 0x1354267803b118e 0x246a01fc06f007e))) (q (q (w 0xfc0078c0b0c06 0x2cf41508cba80df 0x1f7c06b8bb70ca6 0x2a3c49f86750e16) (w 0x263c01f40d7840a 0xa743c141799816 0x135426780d68343 0x5e430189210006)) (q (w 0xec605803f00de 0x198c3fd81508077 0x198c5ac8213007f 0x181c471806f99c2) (w 0x3c0c0978c5e81af 0x198c01f8013046a 0x181c471881119c2 0x3aba06bc34b01ae))))) (q (q (q (q (w 0x35c4424179863e 0xec266860301af 0x7a62b188fe8347 0x1dba0fbccd5136d) (w 0x7ba104c9b70d3e 0x377c33d41ef86f6 0x4a44138a031546 0x30ec28b870d025a)) (q (w 0xcf443e896d094e 0x1cbc4598885063e 0xec0d18603102a 0x145c06280a08253) (w 0xddc49781c70c5a 0x280c4a3870b0fbe 0x1bcc49f86751d32 0x22cc18f8205151e))) (q (q (w 0xba2050c00f1202 0x90c0fe81db1a9e 0x234c0fa800d0482 0x240430288ff0a8a) (w 0x31612c82c5001e 0x325c62f81a51649 0x31404f8223024e 0x22cc13789a30532)) (q (w 0x316007890104b2 0x136c26981290142 0x68c01d8603110a 0xc7c3168c588143) (w 0x14e42a181a50a02 0x198c01f801308da 0x180c44284cd19c2 0x9a050c0a10076)))) (q (q (q (w 0x27c592811d01d2 0x316420c84dc823b 0x231c48e8eb910fa 0x4a6316831f103e) (w 0x4a2096c0a113c1 0x28409689250076 0xdcc3d2870c8253 0x614153842f069a)) (q (w 0x8d418a87170ffa 0x1f8c50385bf08da 0x207c79388b51d72 0x7dc46e412d8cba) (w 0x75c15482db1222 0x11b411a83330ffa 0x22d43f18a070b7e 0x4b4008865d1e4e))) (q (q (w 0x3ae4572412d903e 0x4a6050881f0252 0x7b405680550c89 0x1ff423c8ccf1dae) (w 0x1c341a78db90532 0xd1c492831f119a 0xd2c30680411056 0x6fc08b86111222)) (q (w 0x1ff40d68c58830b 0xb7c3ed80990347 0x140428d8519011e 0x23e30689250c5a) (w 0x49c3fe81ad18bd 0x23c29d84b308f2 0x1834492831f030a 0x11b40f6408f837e)))))) (q (q (q (q (q (w 0x61632e87170a7a 0x59405c82530315 0x2b439d805501aa 0xae40a681788173) (w 0x3afa06ac34b0532 0x2b406a80550172 0xb7c0d189250696 0x7b438a846d0c5a)) (q (w 0x249418f85010a36 0x8da02ac1bf030a 0x3654385893f1b2e 0x15429d84790ffa) (w 0x1560df8185124a 0x18b40d180990035 0xc7c0df850103da 0x13c28b884e8037))) (q (q (w 0x290c62f8ab918b2 0x18b40d682c51496 0x6c29d84790ffa 0x614492831f00aa) (w 0x6fc463808f11da 0x133401d89070252 0x22d4009401b8142 0xee32e83951e4e)) (q (w 0x3c2b180591031 0x23e1d68808809f 0x23bc47183ad1021 0x2292050c6030c0e) (w 0x18aa05cc89909ae 0x356332826f05f2 0xbd426b81e91029 0x2e4302808301aa)))) (q (q (q (w 0x6c30180a10916 0x2e605c88948143 0x207a094c3230335 0x241c30688ed15da) (w 0x24920b2c0a1029b 0xeb440f4179875a 0x207c0b281788317 0x23b2050c0a1120e)) (q (w 0x13fc1ab87fd0b16 0x19a440f84cd038a 0x85400d88a30142 0x228c0578925103e) (w 0x27520b2c0a10036 0x338401f801308da 0x2840b28663099a 0x181c572889482f3))) (q (q (w 0x150c0d281791012 0x198c01f801308da 0x1334050816519c2 0x24c16f403f8036) (w 0x133419f81d88143 0x132463441659146 0x12cc26487e282f3 0x6bc3fe419b9af2)) (q (w 0x49c16f817f15de 0x358c0c681750336 0xb1474189190996 0x22ec0de85b10a1a) (w 0x594488833f0e6a 0xfc2668925051a 0x596483801b1146 0x5cc0b681410019))))) (q (q (q (q (w 0x5ce01f801b12d6 0x3a0c613863d0341 0x36d416f89a682ff 0xc542b78a988337) (w 0x5fc48c819b1056 0x18441b9891102e6 0x23b408b81bd093a 0x1334483816509ae)) (q (w 0x59600d88a3007e 0x2220b9c66906ad 0x228c0b280898cd2 0x2e20b2c03f0036) (w 0x59407286070c06 0x594037801b007e 0x1b4a00dc4cd007e 0x320a01fc31b0646))) (q (q (w 0xfc4a48a8308aa 0xb146ba86870ea6 0x2aec01f406f8c5a 0x24940c589068173) (w 0x3adc0f0414d829a 0x1dd4094802f0c7e 0x1a9450189470d96 0x140c284869d0d42)) (q (w 0x18b403f817d02b6 0xe0c5f982268253 0x1bcc37b89470d96 0x1f9c1028b0f1aea) (w 0x4d20adc62d058a 0x126c31f847f06ea 0x4d64cd8947092a 0x5964b38f5f0025)))) (q (q (q (w 0xd120bec01104c5 0x44198417f8022 0x66e0088c4a8317 0xaca014c0110051) (w 0x440b041a18022 0x68e008833a82c3 0x27b20d7c01110a9 0x4415541d78022)) (q (w 0x121c3a9803e8023 0x1a140408b930392 0x1d543a586750d4a 0x1ba416283790936) (w 0x4d201fc62d01fa 0x35fc2f386f30a2e 0x231c48e862d007e 0x3f446e86e90646))) (q (q (w 0x6c0e2835711da 0x53433480af124a 0xd5a01fc81f1146 0x1a8a0e4c669038a) (w 0x19a401f81d9838a 0x294201fc14d1146 0x207c00d81e199e2 0x7a6492803f063e)) (q (w 0x13dc306812d11d9 0xfe0f4803f029a 0x3c9c0e8819b014d 0x68c21f40a78cba) (w 0x53618f81e0825b 0x1be20cdc10b0019 0x320d1cd9717a2 0x7860b8816d020e)))))))) (q (q (q (q (q (w 0x50416f800d06d1 0x26a401f81bd03c2 0x7a6451803f0292 0x8143068aa91249) (w 0x182c49241f59232 0x23b402c89111552 0x246410282c503ea 0x27a20fac1e911ba)) (q (w 0x17dc3b685c90b1a 0x222c18e831702ee 0x12c1c48b8f0a52 0x23b40fbc1b10a1a) (w 0x2474463801b02be 0x241c0fa891911ba 0x182c750891083eb 0x7a4492860d11da))) (q (q (w 0x81416289071552 0x2802106c91903d2 0x41c08981d70c16 0x856306809f00da) (w 0x88e23183b1040d 0x1c22115c13b0505 0x2f04295870b08b2 0x90628681b10ed6)) (q (w 0x1bb44af8a0f13dd 0x3a6c24383810dca 0x90409d822b061a 0xb1448e88c7096e) (w 0x12c18b831d0a1a 0x1ff401e8c0b124a 0x1834476801b027a 0x302c4928223042a)))) (q (q (q (w 0x1c2201ec907007e 0x1f7c3fe8459144a 0xab4577852b0e16 0x49c16f876b1782) (w 0x249436984fd007a 0x2fc18a831d062e 0x6c286804b1816 0x6c4162891d118e)) (q (w 0xf601f8223120e 0x3a41f38b2503ad 0x164c04d84770376 0x24ec13089110ffa) (w 0x24dc365878b0e16 0x1bcc37b893f1406 0xb14102821905c2 0xf4483834b007e))) (q (q (w 0xf6106891903ea 0x249418f8a4f03d5 0x358c1c58e3b030a 0x6fc00d816b01e2) (w 0x13dc0c240e9807e 0x17c16f80e8830b 0x363c0d687fd0132 0x61449281e90036)) (q (w 0xf402fc03f037e 0xfc044803c8133 0x294465487d081d3 0x228c0c28925063e) (w 0x246400d809901d2 0xf601f803d037e 0x29aa04cc50d1785 0x4ec38986b30d4e))))) (q (q (q (w 0xc5c3ba80ff01ee 0x14a45cf876b063a 0x231c286804b171e 0x3a647681b1123a) (w 0x241c0f4801b02be 0x11545438654830b 0x7a63cf89e70b9a 0x1f8c1e581790319)) (q (w 0x7a4218844f09fa 0x3b7c1718725024e 0x1f5c078830d0012 0x24ac02986f30e52) (w 0x14340f18379071a 0x23b43058911058a 0x127c306833f0e6a 0x157448e88c70036))) (q (q (w 0x14e01f81bd007a 0x2f84093874500d5 0x1a1449b894705c6 0x1f7c3eb86750ce6) (w 0x78c54d894508b6 0x45c3088911058a 0xfc0de891d0036 0x6144518053124a)) (w 0x35c8dd120e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8560081975006121230376),(1,67),(2,139103322087612),(3,15034212557),(4,15089819494550180372486),(5,959350843269857414),(6,689131016530862120),(7,2040039),(8,9445773403366822936616),(9,14631420108),(10,12953264180),(11,15975889240675899154457),(12,119860593524871),(13,118205553811509),(14,11438116359258178494505),(15,70125999572398989697490984),(17,812112846981132661042488451090),(19,9798992004),(20,9445746381770670342318),(21,7971749583082149293950498632990760),(22,169329421623301),(23,1387177408666705940),(24,8117504253867792105581),(25,64987585124560023427915816),(26,1139534415145410646),(27,37782695453665091498975257),(28,968375085693083795),(29,1139534415682830551),(30,1117019165854466101),(31,1117010915289399349),(32,123709488275657),(34,46857376172367391662708058796509749280),(35,13909408037612294774806),(36,6003840850637946191236890502553621),(37,53330676514869),(38,1013389640147730472),(39,75261240536119370337132585),(41,5132063712970241953859061066145833),(42,5030594721222145554135640688730153),(43,122060220211335),(44,3800484189480675614761),(45,14094433992330799751208),(46,1697923587086491713),(47,9150598488681649446952),(48,68009936535594184767217704),(49,70126183936239890450153512),(50,8301904131263823208608),(53,614085967264506363958702637109),(54,15638011944),(55,1393940871747516491519869498468576115982221316),(56,1116994422614433833),(57,136903426318420),(58,8458388795418697678852360197636149),(59,136904298405928),(60,28991823963),(61,1480779323962796200058800211902473),(64,227057338851375),(65,16711688264),(66,3129451),(68,123709488111769),(70,74960817064825511073480744),(71,7084234340173814956085),(72,7674750854956036792453),(73,84121834528808),(75,1013431426019287174),(76,436899746758787094),(78,110510650499112),(79,110511187370024),(80,74961333605192469249458216),(81,945823066162499755558559875088),(82,7379346223155702169641),(83,9335097460120071250096),(87,16980385985),(88,113949080463154939429404737),(89,520014597520597045542304521628014304624656),(91,1032479775496354295908254785561),(92,2535563663694314068746129669021700),(94,8560329705424642711688),(95,56631157473327),(96,63473111522604347223135376788427227180),(97,8458074320261081132416805602926628),(98,41376765160917187435738147433291882536),(99,8301998720050741059670),(100,14094789721716653891592),(101,7221171720669131443227399329062953),(102,1013411081496887348),(103,136897519747136),(104,62871743399174749788635270),(105,446468079740244048973662164175008142229570),(106,16711688232),(107,623997043549638388349567246389),(108,84122639843460),(109,77378373754336014173110312),(110,3099219650765100589062),(111,1711436583985127484),(112,262472003489934794403223273493),(113,708186935209913590310959800334),(114,16711688345),(116,74961222776079549454622773),(117,1044958822098567304),(118,7564052382711735812243),(119,2693517391279912386577),(128,106115288473640),(129,27039163081117694652061855594541856641097146712070),(130,64987585124560023428177973),(132,84122639949876),(134,10000425012),(135,115457027923128061063020588),(136,67077122334767),(138,10268876852),(140,84122639835188),(141,567632863168662500950301876354677299650601),(142,7933005276386017091624),(143,10000310324),(144,252565763055637102942576877574),(145,113943693761659644965699588),(146,33551455035463848864268334),(148,170158797699034916453775237150932119789588),(150,5132024102819174781986969403130057),(152,15681344921750932439087),(154,567611759686261083829213983907959919706132),(156,8560302679977648242821),(158,905307647808536721),(159,436899747094331412),(162,115457027923128061062963244),(163,905311496300576901),(166,563000535318700057),(167,1349343464406571562632085282144689357234544677),(168,1121520016971981000),(173,20771337624600753339248351582292672520),(174,3726683702385613094917),(175,9150544393257775276085),(176,7933005284631884513425),(177,60480052568105),(178,1013428127350202518),(179,544982287713116165),(180,1720441584417677359),(185,1013428127954116768),(187,463924093235306528),(190,12483674284),(191,16980091054),(192,841831266642862133021270769670),(193,1697903792789823493),(194,9150593985082022076456),(195,14056905429558061867081),(196,1720571877149515823),(197,12685000756),(201,124826092151012864009969687),(205,7859002108066067292200),(206,14095010395900579692609),(207,2150190459327278751536607739977749),(208,12483698833),(209,3800466178929114554400),(215,112710210723974),(220,15385147566805177770004),(224,53332488495129),(227,14094753692918695297071),(228,123709488275649),(230,136896043286552),(231,8120606758),(232,1139538264174731440),(233,1071986468787331217),(234,15503581224),(235,968384434159108228),(236,77380403053824954267607160),(239,1697979119738609705),(240,6789122479188200562728),(242,130857387614409),(246,9150598493086072537208),(247,4237311749177034253275722508598415967643828261),(248,4612231012260845723673),(249,90718635196456),(251,2150190462955015562685462830653493),(252,633896635223911099762002698280),(253,1026924629963341877),(259,936859236700463144),(260,210471871973069588414983249937),(263,1720582323718332481),(264,127005338427432),(265,123709689569486),(267,70126183868674899044253736),(268,1116998273119723561),(269,1950094376806293545),(270,207264854622249),(271,886467830881747137868582928404),(272,37783433323410446352719904),(274,554664543073534705616236478601),(276,125907840344200),(277,218257487486980),(278,1603336999258267693),(279,107598198429891477224464425),(280,9298113844446847475737),(281,15089914069593136472110),(282,140752589529233),(283,563006032876838953),(284,8120967233),(285,8560118009300832780328),(286,1116998273120534569),(287,238047824478228),(288,17614238565689860022720849764189126673),(289,8560118009300698333224),(291,8265100664523429748789),(293,69823399088004176815374468),(294,13909390025412540121153),(295,1697975263931211814),(296,207272371085353),(298,1564845),(299,139104932274216),(300,136901614051368),(301,67706635020898421984460840),(303,1441275035725078576),(304,1441205211434917905),(308,544987786076717079),(311,16712015912),(312,210015110357039),(313,66524480446500),(314,945823972746328132121142968364),(316,138554371768461),(320,4612235513113841410093),(323,462804790654344482759314246353491280838660),(324,2535563671855448907461402672087084),(325,9297843628468399939605),(326,139101174177832),(327,9298199461219823001693),(328,12953460776),(329,1040449724912885926),(335,13208364209366475784239),(337,1139532214645293120),(342,1072093554632549874460981985302),(343,11879702568),(344,115456917238170464001835052),(346,128108608659496),(349,5192920850440811527055868341878985),(350,15638257704),(351,11879456808),(353,67798335410197147198151780023988142124),(356,51177427936563469212387987541813526534),(359,138546787024920),(360,207264854482985),(361,1288072926284955665),(367,9150553418602596302968),(370,3137823),(373,106115287646248),(374,1139534415010627648),(375,12545173134338767101957),(376,101715093651496),(377,1121513967912951894),(379,128108608430120),(381,864792843481686057),(383,11806461201007570853913),(384,77379554359467530467352616),(385,1116998273120534581),(386,96723363592958183251845226),(387,77379775864514351031590952),(389,65969835572562788519445135619644628998),(390,14647097636781151133702),(391,15975429839976319565850),(392,77379997225455333127299232),(393,616558824216375890056673828889),(402,1878069770869030957),(404,1711436586065436741),(405,66527836299305),(406,549490833733402646),(407,1139534415212847257),(410,106115557072948),(411,869298640052199449),(412,119860593524789),(416,15385147558010427047996),(417,16980090932),(428,9445746397715535241369),(429,9445746395516646293664),(430,1860040528415645746),(431,1153027620231151761),(432,689131016531525672),(434,126458937704550),(435,262470492295739760873408970758),(436,869295893421031557),(437,1013420427345035304),(438,224307217989731),(439,8117490733720175542417),(440,1860053722890674195),(443,1387177408263987241),(446,1026875694917255192),(447,229252201406490),(449,1711436584052023349),(450,8560329699926144655505),(451,1950127362490671145),(452,67076719607873),(453,1013428127551135879),(456,307045703659815656599488675860),(461,1026937276696404100),(462,1026937276964839556),(465,684626312559861784),(468,108210962383546307593183300),(477,8597137613633330126980),(492,262463237744544753136515039236),(502,720660062952030231),(503,990879889287708733),(504,1567320846489067599),(507,15053020595190753755202),(516,10920927381589449818117),(528,138555177050236),(529,9445872500153832145056),(534,562985691508899862),(540,1837526928459399234),(543,70126110248358183530209478),(546,63472847843850045942510721143908188204),(548,544993835538202689),(549,67077592113193),(564,170427658084359),(573,1711436585125765173),(577,309517049491786097645614063637),(580,1612349146650976263),(582,25300942870),(592,517249969057443636973486641989507264921644),(595,175926223011865),(597,8121073689),(598,1013427027905249413),(607,1013430876196044895),(613,127008022667399),(623,210015110160455),(636,11437458731452430729220),(637,117658012811350),(639,1153045214564941969),(649,544979540276461636),(665,1176501089039917271056484411686916),(671,1744948),(689,3726625148993387438105),(690,1844845557902167146504),(692,1531274456545263635),(699,14094357434434529312862),(719,2072628),(726,170161290184051369954878238237849739968556),(727,14020088513049668362285),(736,1153027620096901265),(737,1876020),(748,8322482228),(750,8560329699926681919665),(757,12953559092),(768,1032498819066385770107799896116),(772,15034138720),(775,8322187316),(778,20804182023),(785,544961945942671368),(786,15385147566807593812028),(803,309521885785499986357414895657),(823,29058572310),(825,3547433),(826,3547447),(828,1823994134176776196),(829,1842008532686258180),(830,455599717853449878307902922804),(831,563000535318757408),(833,7896161315185148469273),(834,3547445),(836,66527366266921),(840,11363433067675876794373),(841,2039860),(847,2629913),(849,77380403053824954267336824),(850,3547417),(852,3318043),(853,3350811),(854,3383583),(856,1013431975708008608),(857,3547423),(863,68727597793340),(864,252559716987521837668862312452),(869,3481897),(871,153935990169608),(873,1783483730447679532),(874,1819512527466643500),(875,1842030525603495980),(876,15495814494059871223834),(879,3800484177934461247513),(881,107606942294677603507347529),(883,20804984885),(897,14942340130748496445506),(898,37480611406061045989883948),(904,274853519207743932435632537604),(905,3547457),(906,123708816695429),(913,262472305868950137102397882384),(915,436899747094503449),(918,3481929),(919,8264825944947502260245),(921,14647120165776485146642),(922,16980222145),(923,14610298737421724516418),(924,1878068121400131634),(925,923334691372802184),(927,15089999660526313381934),(930,720660063086346249),(931,1396237944705564725),(937,1787965337157812228),(939,614079015092254635833548767285),(941,462804790350056342200316459122524237955092),(942,1135037413527888044),(944,9150634525732254580777),(946,1040449725382860933),(952,117657945710616),(963,563003285909930016),(964,3449191),(965,3481959),(966,463926290513469465),(997,1040455222470844551),(1013,1441220604597805088),(1014,20804460594),(1015,900803498021822473),(1020,136902083575872),(1024,1040449724912705683),(1030,210570906746930),(1038,567611759361745007864439024749683822510126),(1045,8117526769116613181588),(1058,7933005263191407755399),(1059,68727597793372),(1060,8117526769114734035005),(1062,14020912673427523215380),(1064,1878069770868924493),(1071,8389320757),(1082,125358687854692),(1085,4095636603756207259692),(1088,46733271146521),(1090,138555176222816),(1094,30528513198035832360173588),(1096,66524480446484),(1104,1441187618040913952),(1108,66524816048160),(1109,175926222905361),(1114,1153045214430683343),(1116,564564738362135384879714967593),(1117,139104060408001),(1118,20804157465),(1120,11363649248705133256724),(1124,1116972980930379896),(1141,1040455223410761924),(1148,1819512526996881452),(1159,1333088032240345093),(1163,10920801290145732263953),(1169,68727597342765),(1175,25636610142),(1177,14021056788617746849869),(1178,25636356179),(1179,3416421),(1181,886472673890805450350734516265),(1182,9298127371192272715900),(1183,3383607),(1185,67707741649876616271642689),(1186,25636610145),(1187,3416445),(1190,6287809440369762416709180925820934),(1193,210027525423126),(1194,87),(1195,63476924608178565469458703892888043526),(1196,20804182038),(1197,20804460597),(1199,3383679),(1200,765124324091123016781538009141),(1203,1013428127551529110),(1207,77379554427031419408810008),(1209,8227540623839144910868),(1214,21542969438),(1215,76170481055921719178928181),(1216,9297843613623650787352),(1217,16644751480),(1220,37783396452460639445065788),(1224,1072088113691598361382319587346),(1226,169881459138601),(1229,3416405),(1230,1153045214095073440),(1232,3514721),(1234,767553654400544877282775416836),(1235,127008023060630),(1242,144293848102692641370713890090665956753412),(1243,84627943648315083336130577),(1244,529902414494705247877689942041),(1245,25636610158),(1247,1387141674136117293),(1250,66524815949856),(1251,210560839188512),(1252,549499632041197600),(1253,2629943),(1254,136904298799288),(1260,169328347742228),(1268,262470492037476332793191841836),(1272,118210990096519),(1277,4612100396326712680473),(1278,563003286044246048),(1281,3416373),(1283,140754468577468),(1284,14020088513049064284205),(1290,7895931627206777421888),(1292,88520954478656),(1294,3449209),(1297,3383655),(1298,25636380763),(1304,8781695137908314874032),(1308,11363487112520941248532),(1314,563017031751532604),(1320,208915598639164),(1324,27716984929),(1337,8412616123095850721344),(1338,8539156908491013134474557767491606),(1344,127008962699471),(1346,169328817643556),(1351,20804182054),(1354,175933739245628),(1356,27918311521),(1357,68725987049552),(1359,9150490368207477612664),(1361,15384967400829514850324),(1364,68725986705446),(1365,25636380731),(1366,9297843613622644031512),(1368,4612122914324849532953),(1372,4612235516959917572128),(1374,3514697),(1375,990895282450432021),(1383,77380550686333686760472748),(1384,12544240884268099321929),(1385,12101519022649973981192),(1387,1013431976714698945),(1389,32644723813294625893433412),(1397,25300811814),(1398,53332018634777),(1402,20804059161),(1407,35736678244360),(1409,20892868616200),(1411,2398292919958219440148),(1413,66527634972710),(1416,292760365736050696),(1424,62870046267194771252543621),(1425,8560226109437932413073),(1428,117661972824128),(1430,3121509),(1437,1860055372158091323),(1438,33551491928950896100589612),(1443,262474118076930293647676858374),(1448,117107921231941),(1449,13909408037609945964597),(1451,68727597662268),(1453,8389599326),(1455,8560329705424642711685),(1460,1873557925038669862),(1467,210027525423129),(1471,8120967193),(1475,119688268305299409180672066),(1481,20803952659),(1482,136353804714048),(1483,544961945942654984),(1484,70126110207823587592184006),(1486,1121520015763038241),(1489,414377897109954580),(1490,13134536697925339521029),(1492,25636462686),(1494,14020966716627682336813),(1495,25636487265),(1498,563016479042773062),(1499,25636356155),(1501,1878056575655616589),(1504,27716730902),(1507,70126110207819738898407560),(1508,1441220604597854240),(1509,980563370873363775201135149088),(1513,118205889585205),(1515,210014908588079),(1525,210027525054511),(1527,1071984270166909129),(1528,1765472083670319150),(1532,127008492937417),(1534,4095636594410358423596),(1536,1612345298225651719),(1541,68725986828341),(1543,15385147574503101579341),(1550,8120606745),(1553,13208332681420103868489),(1558,139103322054809),(1559,8389599329),(1561,1603340847884836932),(1565,2398346963153747886100),(1568,14966300793),(1572,13134536697925339783204),(1580,549490835948273696),(1581,7748142940296344128765738736795692),(1582,1531274456948449348),(1585,24181209923189713613799432),(1590,463893303755218952),(1593,1040449725382860936),(1594,1117012568382709880),(1599,11806479192864682352657),(1603,14942245541958624911366),(1604,11474018942780788867080),(1605,1711436584253612092),(1611,8265109703064537825376),(1616,10330559509787341668357),(1618,16979255349),(1619,3800322039550977507336),(1620,238051180060713),(1621,3800322039550977507350),(1635,421967749342159459622477478531062644752388),(1640,881501563282706316697627066372),(1645,14020088513050138124341),(1649,9445746393866841956512),(1653,563016478237302801),(1657,66525352632337),(1659,828750302635262087),(1666,8389599342),(1673,210022761750653),(1679,138552828133500),(1681,991319),(1683,8120606742),(1686,169328817643540),(1699,1153045214564942025),(1701,1040455223679312073),(1705,14899929111),(1707,210014841978902),(1710,66524815892497),(1712,1585320401457225760),(1715,20804984882),(1722,67077121941551),(1724,14430101654),(1727,20804182041),(1728,1387164214124421140),(1733,237502900961340),(1735,563000535318700064),(1736,8191322730618124664967),(1738,175926222856209),(1739,170431214952489),(1741,1878068121400131637),(1743,175926222913561),(1744,11363757346092111798297),(1751,10330505479785952755729),(1766,66527366127657),(1770,170431214854169),(1772,1333122117772058632),(1778,170439202234421),(1779,1153049061915754607),(1784,1720442134777831503),(1791,14905446628856040955950),(1794,12544240880419607224340),(1796,126034243319974085320417305),(1799,1603338098971279396),(1803,12544348975607361216585),(1813,37480611550193828399530053),(1814,15385048483766427336781),(1816,141302344679488),(1821,1117016417478754424),(1829,69294284765881451651647282066041192514),(1830,123709890871443),(1851,32522202726094008448461711847363246010570252075074),(1852,614081131044552416202563977232),(1871,128108607766600),(1872,463926292661051433),(1884,1116976278525190177),(1891,10920936402532599889945),(1897,2072663),(1898,139098422149144),(1899,8302034753246813429905),(1902,762596453855854163665327636486),(1903,170427859460137),(1904,633901772974222060490687414333),(1905,1387164214594281513),(1907,9150485859658302169097),(1927,123709488226505),(1930,13134568225872584286281),(1931,15385071002865149583433),(1939,1153060607929049303),(1942,1010196854899879905402200621122),(1957,127008694264015),(1961,269902968640626434002379194434),(1967,123709756727446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2670142 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251c0c084830c85 0x80c22787d71336 0x2aa454d89450c5a 0x249448e801b058a) (w 0x228c03588ed00a6 0x14e46e8907030a 0x3a4029815f120d 0x14e02989070036)) (q (w 0x3d2c71d405f80be 0x224451805f00aa 0x14e01e803f00a6 0x13ac45d85d517dd) (w 0x1cd43058b9918ea 0x1562c383b30c1a 0x17e1d9880d1289 0xb7c04c844d0ec9))) (q (q (w 0x228c0d884b5024e 0xb1402f892500aa 0x14c01e83b30036 0x232202ac907007e) (w 0x1546a587cb0272 0x14c40083b30b0e 0x89a01ec03f007a 0x60201fc2010312)) (q (w 0x1a4405c40538266 0x26546968d7502b6 0x156316807f058a 0xdc4098802f198d) (w 0x288c07e862d058a 0x1d543c7821e80bf 0x26d2035cca9040a 0xddc01786910256)))) (q (q (q (w 0x1ac4ca85650b92 0x3f403f82c5040a 0xc7c1c38d8a8133 0x3a600181f68173) (w 0x242a095caed11cd 0xde40c891b006e 0x4aa09cc06b11c9 0x14046f2412b801e)) (q (w 0x2084303823082bf 0x35404741798c06 0x17a047c03d02f2 0x1d2c3a8868503ce) (w 0x126c44686f30eaa 0x3f4539815d016e 0x226c2a28607112a 0x224c404889d113e))) (q (q (w 0x3c162800301aa 0x23c30188850c0a 0xf202fc03d0036 0x6d402a408f8c0e) (w 0x239a02ac0030252 0x3c0e6890b0ac6 0x1d542e38052816f 0x3f465481390aca)) (q (w 0x205c48688e500fe 0x2042029c205058a 0x2dc029878d00b2 0x1ce303807280a7) (w 0x32a42e387550301 0x1fc2b2813300d6 0x2482035c205058a 0x20c039806b0c06))))) (q (q (q (q (w 0x152039c6070256 0x4d45b4405591d2 0xfcc12485a70b52 0x814001806b0c5a) (w 0x20c2a4807300aa 0x56a02ac6070256 0x23bc03781b50296 0x3e407988e90c06)) (q (w 0x1fc095805501fa 0x15600186070106 0x206410286031559 0x14c162800f00aa) (w 0x17c00d86070106 0x1b7c47f4053807a 0x243404c88e480ab 0x1543c680af0842))) (q (q (w 0x181c3028083016e 0x1814027881680ab 0x14c30380551022 0x17c01e801b0106) (w 0x181430388b8809f 0x13e02f803d009e 0x14e477892103ed 0x7dc40840558006)) (q (w 0x1ae0a6888480bf 0xda037c6031301 0xde0db8d8f00aa 0x1564678ab111bd) (w 0x257c4fd805b11c5 0x221418f8a510f8e 0x1ce0e086070c06 0x206c001860700bd)))) (q (q (q (w 0x17e407800f1032 0x29443e3895f00b5 0x20543018421063e 0xf202dc07300be) (w 0xdc02a405f8c06 0x13c302800f00be 0xde047801b007a 0xf400d805f00d5)) (q (w 0x35a01bc037009e 0x156245803d09e2 0x13c01b805f1301 0x2054306805480bf) (w 0x156027803700be 0x204440c881b01d1 0x70c1ad405f901e 0x20540a88663046a))) (q (q (w 0x19cc48b87e100be 0x154408822f0f06 0x2064407881703c6 0x6c302805b006e) (w 0xde027803d001e 0x6c04787271129 0xdc1e1803d0106 0x35fc0338c88809f)) (q (w 0x109c0d280eb025e 0xaec23981f90622 0x166430286030cc6 0x10444a80fd001e) (w 0xbec78783c30106 0x20c0278899139a 0x13e01e80370786 0x6dc477828b027d)))))) (q (q (q (q (q (w 0x1ac30186071816 0xf4301801b009e 0x20c0378808809f 0x2e7449740558786) (w 0x257c02a88150cfe 0x18b418f86430f8e 0x6c02788091042 0xdc1e180830c06)) (q (w 0x1d454c4037807a 0x95c30388a5112a 0x1fe2027c0e50c0a 0x227416282051552) (w 0x3940278055801e 0x246c02988de809f 0x95c30380539816 0x16e0278003001e))) (q (q (w 0x68a02fc2371235 0x3c306805f0362 0x14a02dc05b009e 0x16c0278003001e) (w 0x314471404f8c06 0x2264303888500a7 0x13c072807704ae 0x181402c889a80b7)) (q (w 0x3c449889d112a 0x2e4442405981ca 0x181c02c805f8c06 0xa7a027c05b009e) (w 0x282423f89e9167a 0x366c3c4839f0706 0x1f5c3ec8207128e 0x1fa4226845308b2)))) (q (q (q (w 0x6940dd8787128a 0x18b444f8003023a 0x225444d8545113a 0x39400780cf113a) (w 0x96430386050786 0x302c48d4059809e 0xab403c824080b7 0x5bc01080d880d7)) (q (w 0x1ac093822b13e2 0xc7418b80bf0da6 0x6ec025850d0ffe 0xc49081b1023a) (w 0x964007805b058a 0x13c3018c0b013e 0x39402a804b80b2 0x5841c7893c80ab))) (q (q (w 0x26c23b8b2307d2 0x24ec13089130ffe 0x24dc365878b0e16 0x1bcc37b893f1406) (w 0x2e448d8205151e 0x13c2cc8603001e 0x226a025c04b00aa 0x181403b88951d42)) (q (w 0x3c44e88990082 0x181c029405581ca 0x12c442805500ee 0x152029c04f0c06) (w 0x14c027804b00be 0x6e00d803d006e 0x9b40f740379306 0x6e45518e0905ba))))) (q (q (q (q (w 0xf618f8a03128e 0x2c82005c10b0015 0x204a025c0d1088e 0x180c47e404f89f6) (w 0x23d4189889680a7 0x3e01b800f0036 0xda02ac9b911e1 0x16600d88e10c0e)) (q (w 0x1a0c1b1405b9102 0x1994245805b062a 0x6c44b829105e6 0x17c202dc059006e) (w 0x11e415f84ff1a26 0x1a743eb89b70fe6 0x18b44fd803d099a 0x154331826f01fa))) (q (q (w 0x6c029848b00b6 0x368201ec059006e 0x198c01e88d112c2 0x14c137805b00aa) (w 0x164245801b006e 0x13fa007c00f007b 0x82426687f312e6 0x198c18f80fd13f6)) (q (w 0xf4029800f00aa 0xdc02c848b0036 0x234417d89cc80b7 0x3c1a5805500b6) (w 0x14c02c848b007a 0x25540a480370036 0xde0e382c8801f 0x13a01ec2c51db9)))) (q (q (q (w 0x3e00d800f12aa 0x18545a3401b983a 0x3c082881080a7 0x166057889680ab) (w 0xb1c5db8195061d 0x1ed44af87c10636 0xbb4477405b8c5a 0x16602c88fc80bf)) (q (w 0x3a035c0af1041 0xcc470406f9a46 0x4a039c00f11c6 0x41447340758a32) (w 0xd944804077801e 0x341443d892e80f3 0x11ec7a983828107 0xee277803a811f))) (q (q (w 0x2edc6458517011d 0x257c0ce408f8636 0xc00786190f6a 0x6c30688208133) (w 0x1ed44af8945016f 0x205205cc00f0c36 0x202405c80bf8392 0x20a05cc01b1026)) (q (w 0x1ac017862d0102 0xf0c05c8033102a 0x1ed44af87c10d0a 0x6c40988090c36) (w 0x9ac11f4083801e 0x3c30d88910f82 0x31630588208173 0xd4a041c0b90105))))))) (q (q (q (q (q (q (w 0x8ec5f582bf0746 0xc5c0fe81db168e 0x2a3c4ec83030c2a 0xaf440d86171122) (w 0x19d4389834b1032 0x1ed44af87c10d0a 0x2e6007801b0c36 0x6c30d881b00b9)) (q (w 0x33e40a805d801e 0x20a068c00316a5 0x31440b40b98172 0x1a144a388c1109a) (w 0x187400d87c10f6e 0x20e00780830172 0x1ac40a860d00a9 0x6c02ac3c31042))) (q (q (w 0x186c3da8a590173 0x6c4098809001e 0x6c4098809017e 0x3dc07f89a4818b) (w 0x18b404080c51022 0x1ed404180030172 0x202430d87c10cea 0x2e6007801b1026)) (q (w 0x19d44ac82690ca1 0x186c3da895f0f82 0x17d416a80c5801e 0x192c2d885510ab2) (w 0x205c1bc81d502fe 0x1cbc305865d09ee 0xf0c30688110066 0x1edc49b80831032)))) (q (q (q (w 0x2e400d88130c36 0x2d4c4104083801e 0x6c30d80030106 0xd3a041c00f0172) (w 0x208205cc31d137e 0x6c0418ed310be 0x204c02a88088107 0x30bc00740558036)) (q (w 0x171c144830a81ab 0x7244088d050c2a 0x206c001802f0da6 0x19d400d862d1aea) (w 0x1edc4cd87c10d0a 0xb0a017c00f0c36 0x12246008bb50b8e 0x20441868959074e))) (q (q (w 0xc36986d70392 0x6c3168d751036 0x1edc4a387c10cea 0x3c30d87b51446) (w 0xdfc0cc82e281af 0xbc06b8bb70636 0x202440980d5102a 0x19d416280550036)) (q (w 0x1ed44af87b70f82 0xbe00780830c36 0x2edc36c819506a1 0xf2c1d3830b0da6) (w 0x106413d85ff0bee 0xc540bf8e2d1776 0x16c41d4864b029e 0x151478a83791892))))) (q (q (q (q (w 0x197430584f7102e 0x2dc4088033102a 0x206c00183c31042 0x1c4c50e801b1026) (w 0x1edc49b899b0f82 0x2af43da895f1446 0x20c017861b0f7e 0x18b406240b7801e)) (q (w 0x148c5e440d7863e 0x37c42688c5b13d2 0x23c08740d98c5a 0x257c40d80030916) (w 0xc7c5ab84190f6a 0x1edc4a3862d19b6 0x53a047c00f0c36 0x15141bc8c491846))) (q (q (w 0x204406f8651088a 0x336c20c80d9011e 0x9c4316831f16ae 0x251c511895f016e) (w 0x1edc3da8713126e 0xc017861b0f82 0x6c00780831036 0x2de3058816805f)) (q (w 0x154072c923001d 0xde47074055805e 0x2044305881703ce 0x24dc017801b0c1a) (w 0x3c041861b0f6e 0x20843168bac8107 0x1edc38989470106 0xbc02a861b0f82)))) (q (q (q (w 0x3c691800f0036 0x6c77180b6805f 0x186c3e08685005e 0x2aac3824055801e) (w 0x1f0433a881b1dbe 0xbc30d87b512be 0x20240358815001e 0x6c41080550036)) (q (w 0x205c0658ed48107 0x1edc49b865d0c16 0x3c017801b0c36 0x208404180cf01d3) (w 0x3c61780838036 0x3ce18f8988819f 0x12e428b84db0941 0x59c2348b5b050e))) (q (q (w 0x206c00182c51dbe 0x251c4cd87c10cea 0xbc00d861b0f6e 0x72440880f7801e) (w 0x6c06788150106 0x20441bc80c281f3 0x1edc07c81e30392 0x20c007802f0c36)) (q (w 0x30e00d80cf102a 0xc06180f31011 0x6c00780831036 0x204411780b68107) (w 0x20c3db89370c1a 0x6c017800f0c36 0x2de00d88131042 0x204c05f800f185e)))))) (q (q (q (q (q (w 0x3da05fc01b1012 0x186c3db8937045e 0x2044007802f0106 0x2dc00d8813017e) (w 0x8bc06f80c0817f 0x106406c808f1022 0xc7c1388cdb16ae 0x1c4c40d8003017e)) (q (w 0x1edc4a389370f82 0xbc30d87b512be 0x204c05b862d0106 0x1702041c01b001e) (w 0x99c5cb87ef00e2 0x202432f8055062a 0x185c074881500ba 0x20c0ee800f0786))) (q (q (w 0xddc00d8821005e 0x186c3e086850106 0x3c691800f005e 0xb5c2a58738805f) (w 0x1563e086850f6e 0x238a02cc05911e1 0x14c547405d80be 0x7f4280857680a7)) (q (w 0x1f0433a8a8f0e8e 0x1122038c7b512be 0x348c47b40838006 0x224c05788d2811f) (w 0x2de30588d4815f 0x30ca05fc4d91e59 0x28c2060c3290b66 0x31c44b40c38522)))) (q (q (q (w 0xde18f8036818f 0x3c40d80031311 0x16c59e40cf8036 0x186c68284db09a6) (w 0x15141408b571152 0x20443168003019e 0x3c017880f0082 0x146c03a405b8036)) (q (w 0x1b404e801f0452 0x1d467587e080eb 0xbc407805b102e 0x25ba02dc01b001e) (w 0x202433481c519c6 0x203c239805b00eb 0x1d202dc02f0036 0x203c239805b063e))) (q (q (w 0x205202dc01b005e 0x16c00d800f185e 0x4a02dc01b1026 0x13dc0bf88b5000a) (w 0xabc03ac65d1e4e 0xbc407806d014e 0x392a04ec01b1042 0xa14360867b0b8e)) (q (w 0x2ebc49a8a25026e 0x257c30a895905de 0x2bac33a86851336 0x18743e087b70f6a) (w 0x182c30688171022 0x208404e88150a1a 0x204c40d800300b6 0x16e037800f0036))))) (q (q (q (q (w 0x2761d9858700e1 0x16c30d82d11032 0xbc00d880f001e 0x6e00d800f0ee2) (w 0xbe304803511f9 0x26ec015851717e1 0x4c25f86528057 0x3d7c0df80970b8a)) (q (w 0x25640fe81270aea 0x19d44af83bd151e 0x18743e087b500e2 0xd600d800f1502) (w 0x9a02dc1cb02e5 0x5040a1800d06d2 0x2624007400d83c2 0x25e18f88f70006))) (q (q (w 0x18418081fb060d 0x31c08082910cd2 0x23d40178097112e 0x18600d800f0c12) (w 0x25e15e809f0179 0x6fc27888490079 0x2c4ac813b026e 0x6c0a4848b0996)) (q (w 0x186c3e086850cea 0x75403a403d801e 0x74418a8a9480eb 0x6bc3a24005800a) (w 0x244c4778ad3037e 0x3d7c009800511be 0x49c1cf83b9077a 0x34401e895900e2)))) (q (q (q (w 0x19d43898097057a 0x186c3df8abd0f82 0x6a002c00f0036 0x57c497403d8112) (w 0x1f043da867512be 0x29e5e9800e812f 0x29c03a803d1149 0x1e2002c061000a)) (q (w 0x3c30d800316a6 0x1d4044889c80eb 0x18400d800500eb 0x19ec21c8168800b) (w 0xbbc5dd81370d82 0x234c03983790a26 0x24241cf83b30c1a 0x2a3c4ac80710c2a))) (q (q (w 0xaf4481800316a6 0x266c3e086850cea 0x18643da895f0f6e 0x96a039c00f1202) (w 0x19d40de801b0dce 0x40400786190f82 0x23fc00d80731132 0x32002c061000a)) (q (w 0x1844063400d8202 0xbc30d8b53001e 0x1400d8003001e 0x2040158b5a80c3) (w 0x1f043da868512be 0x3c072862d0c36 0x1415a80348057 0x1d400d403580c2)))))))) (q (q (q (q (q (q (q (w 0x6a01ac03500c2 0xac484400d801a 0x1448185490c16 0xae4aa8005806a) (w 0x5c201ac1170035 0x18600d816d0336 0x52416b80dd05b1 0xa145d740738036)) (q (w 0x214039831700a6 0x257c05c82e10c2a 0x1ed438986750d0a 0xac30e8d270f82) (w 0x3c162848b0aba 0x1574617802a80a7 0x6f40064075801e 0x20630688a480f3))) (q (q (w 0x23f2029c07500a6 0x6c14681bd001a 0x36029807512aa 0xc04784491651) (w 0x3c006855d0056 0x3c038861c80a7 0x14c01982f70766 0x3c006855d0056)) (q (w 0x6f437381e0801b 0x19d400d800d0202 0x36007861d0f82 0x16cc02a843d01c1) (w 0x1afc4488b5b1a0a 0xb1430888f30c36 0x3c31688f70916 0x182015c06f063e)))) (q (q (q (w 0x19d406a8a151ace 0x225c080861b0f82 0x3c00d806f0056 0x183447e402b858a) (w 0xae037802b00a7 0x16b43f5819312b1 0x136c2e387130cea 0x291468287c10f6a)) (q (w 0xb14001861d1246 0xc7c007862d1aea 0x238400688f511ee 0x182202ac9550056) (w 0x255402a80c7185e 0x20a02ac00f0056 0xbc007895511ee 0x1864aa80550036))) (q (q (w 0x347c594828d0035 0xae015806100aa 0x257c10780d50101 0x156007861b0f6a) (w 0x20aa030c0970101 0x183401a897f037e 0x1cc18a82470082 0x19d416289590c2a)) (q (w 0x3c30d87c10d0a 0x184015801b0916 0x3c015861b00aa 0x186042808280ab) (w 0x1d5c1fb81a51ac1 0xe4409380f10012 0xb8c30a8a250b8e 0x185c2868baf1556))))) (q (q (q (q (w 0x26844af801b0006 0x225444f80330f7e 0x2274162813100aa 0x19d404c87b51446) (w 0xac30d87bd0f82 0x3c617800f001a 0x81c08381d68013 0x6fc2398757028e)) (q (w 0xac00786170036 0xce616801a801b 0x1cc32e8f271dc1 0x36006890880df) (w 0x97a038cc2d11c5 0x1b40008299057e 0x26440ed80330003 0x6c04f800d00e2))) (q (q (w 0x1c4c4af808500aa 0x2400282c50262 0x1ef43da8a23093e 0x4dc54781fd024e) (w 0x186c3e0867512b2 0x193a006c00f0056 0x125c1e885f70ac2 0xb5433c802d004a)) (q (w 0x14ca016c0031bfe 0x22a41a78635035a 0xb4019c0c50306 0x266c47788df1322) (w 0x2143df8abd0f6e 0x1a1438980b912be 0x141628131151e 0x1ef43da8a23093e)))) (q (q (q (w 0x19d44ac81370c2a 0x3c015861b0f82 0x238c0df806e80e3 0xca037c2c50036) (w 0x185434287130172 0x1f0433a8959026e 0x2da019c00f0c36 0x37fc016867905de)) (q (w 0x266c34280030066 0x2a3c3df8abd0f6e 0x256409b89910c2a 0xb14098895f010a) (w 0x1ed4511849f000a 0x186c3de87c10cea 0x1c4037800f0056 0x256402a8685001a))) (q (q (w 0x1f0433a86150012 0x16007802b0c36 0xa8c4ce82130a85 0x38c444c8f27037e) (w 0xac00d8899114a 0xaa002c009000a 0x16002800f17a6 0x1401580790035)) (q (w 0xf9c1dd83e0800b 0x1404003852d089a 0x41c08981d70962 0x6c0b881a502de) (w 0x1400786170432 0x186c3df89a1006a 0x3c30b821902de 0x1f02003c01b000a)))))) (q (q (q (q (q (w 0x1c004c1270cde 0x3a003c00f0c36 0x365c44e400d80c2 0x2004002800d0057) (w 0x257c3e086750036 0x9c007861b0f6a 0x6c00380950116 0x1b9c4d38900800f)) (q (w 0x1f0433a80071b2e 0x1e00780050c36 0x1f0433a80990055 0x3600780050c36) (w 0x6942948b5107a1 0x5b4280839f00ce 0x2c25984b502de 0x224c373801b0996))) (q (q (w 0x19d430b82190132 0x1efc4d08abd0f82 0x3400780050c36 0x2c444a400d800e) (w 0x186c001800d020a 0x38aa003c007001e 0xdb424b83f106ba 0x48c6c084810ad2)) (q (w 0x238c3b38167061a 0xc5c12382330da6 0x365c06b82030436 0xb1405c8a8f1dbe) (w 0x1ed400188991206 0x1f0434286750e26 0x1430d87b71336 0xd3a003c007001e)))) (q (q (q (w 0xc16480050536 0x5b2006c0051472 0x185c10c861b0012 0x1c0df800f000a) (w 0x35743ff40098036 0x108a015c005001e 0x146400c802b0cba 0x8640b8808700ae)) (q (w 0x50c1c581bf0c2e 0x21401b800d062a 0x28e401380430006 0x1a143da895f0e26) (w 0x3c002861b0f82 0x3c400d81070226 0x255a004c0070012 0x3c425989d90a02))) (q (q (w 0xb8c093813702da 0x185c10c82c508d2 0x19d444f801b0006 0x1ed44af87c10d0a) (w 0x3c00280090c36 0x6c003851f1432 0x200401340078012 0x2d7c1254009812a)) (q (w 0x365c48040098012 0x3c4422400d800a 0x3b7c4a28391037a 0x34003834b1556) (w 0x14045d487c10cea 0x6c1da81430962 0x1430d87b512be 0x37340024019801e))))) (q (q (q (q (w 0x19c5cb402b801e 0x41c382816b04ce 0x51c4a68027150a 0x18540938137037a) (w 0x2aac4a28edf12a6 0x6401589150a1a 0x1c1a58003001a 0x1f0434286750036)) (q (w 0x1430d87b512be 0x27430d4019801e 0x6600c802b801e 0x140409386b102c9) (w 0x1ed44af892f12b2 0x1f0433a801d0396 0xcbc002800f0c36 0xac003801b0032))) (q (q (w 0x263e580088033 0x640028d9700ed 0xcbc006860d0057 0x19d4003801b003a) (w 0x3c002861b0f82 0x35402d800c803b 0x1f0433a80070036 0x7600e800f0c36)) (q (w 0x6c01580890019 0x186c3e08675000e 0x5aa006c01d001e 0x2c6bc84b3044a) (w 0x6400381bd0996 0x29200ec01b001a 0x5ac25684ed0236 0x14640e5832f0672)))) (q (q (q (w 0x646bc84b3003a 0x2c002861b0f6e 0x3c00d800d0996 0x1f0433a86e7000e) (w 0x12ca005c00f0c36 0x1b9c005800f1882 0x3c30d87c10cea 0x4dc08180728017)) (q (w 0x2514555839112b2 0x19cc00d814908d2 0xb143da895f0d0a 0x186c3e086751dbe) (w 0x23a4006c00f000a 0x64003834b020a 0x242200ec00b001e 0x182c47f402b8112))) (q (q (w 0xac00d402d865e 0x197c065402b800e 0xd2c00d80af005a 0x1edc49b8019000e) (w 0x7400780050c36 0x2c00e805d0056 0x2e1a00cc0070696 0x256414385170456)) (q (w 0x3b7c0b3846916b6 0x19d400188e31206 0xddc16287b71336 0x1430d87c10d0a) (w 0xf4003402b801e 0x2c00e80190056 0x1ed44af80c8800f 0x32005c7bf157a))))))) (q (q (q (q (q (q (w 0x3c30d8003049a 0x19d43f68052801b 0x3c003861b0f82 0x35c44b4019858a) (w 0x1f0433a895b000e 0x7600780190c36 0x6c3348c4106b1 0x1c06a8609001e)) (q (w 0x9ca00cc01d0032 0x25341ec8875045a 0x194409b85f50c16 0x14340b381cf12b2) (w 0xc234800d1556 0x1edc49b87c10cea 0x1430d87b512be 0x347c0478609058a))) (q (q (w 0x25140078019000e 0x186c3da895f0c12 0x6a002c00f000e 0x347c6528007005e) (w 0x1c00c80050a3e 0x1406b80c6801b 0x34003800f0032 0x186c3e0867512b6)) (q (w 0x14040ef4005801e 0x8141278620800f 0x3e002853e801b 0x170a00cc0050d25) (w 0x142cf401b800a 0xae0d085ec803b 0xb9c17181ff11f1 0xc04282fe805b)))) (q (q (q (w 0x1ed44af87c10e26 0x2f24158892e805f 0x3162019c62d1142 0x11439f40358a1a) (w 0x134405f83190d56 0x14341c4803509b2 0x24c10b40358c5a 0x1c5ad4037804e)) (q (w 0xf9a01ec61b000f 0x30bc167404383ae 0x5444b4045800a 0x17aa029c0051026) (w 0x1419a4055800a 0x16e002810880af 0xd0a02ec0050231 0x142ec4061800a))) (q (q (w 0x1c6002818a80df 0x183a039c0050c01 0x1433e4075800a 0x1e60028cd080ef) (w 0x432040c005059d 0x1408a4083800a 0x226002811e810f 0xbc200ac0050029)) (q (w 0x14175408b800a 0x8e0028022811f 0x36a049c00503e5 0x141b54095800a) (w 0x26600280cc812f 0xdf2008c0050021 0x14024409d800a 0x360068906800b))))) (q (q (q (q (w 0x1aa405a80e305a5 0x1cfc36a82890872 0xc8418c88ab035a 0x25f2024c4d309b6) (w 0x1ff429d8d950a02 0x16c0df813d1c9a 0x54451814112ce 0x29e0d680ee814b)) (q (w 0x1d4c194890f0931 0x14414486d3021e 0x2eb41b885ff0596 0x257c2af82e105ce) (w 0x19d4339899b128e 0x8742e485c70e26 0xcac3e087b70f6a 0x2c2c5ca861b0c5a))) (q (q (w 0x125a028c2050c2e 0x10e41b3867b121e 0x17fc1668c0f0a22 0x2d6c17084df074e) (w 0x19d431682050d12 0x1edc4cd87c10ce6 0x2c630d87b512be 0x1cfc35f80df0889)) (q (w 0x257c3db89470586 0x21ea05ac61b0f6a 0x2d6c68283190642 0x8ac27c40b79312) (w 0xb2c002875a8173 0x1617082e70bfe 0x1cfc25389cb1ba9 0x134c2e485c707ee)))) (q (q (q (w 0x2eb459e40bf89b6 0x1edc2468713128e 0x122062c62d0f82 0x31fc1a8810f05ca) (w 0x10a063c4db0366 0x10e0448083011a 0x6a457a820b14e9 0x67c57f4083825e)) (q (w 0x2f2419080f500f6 0x6a433f8ba31b3e 0xa2428b8bc080f7 0x10b40ff82a10d36) (w 0x4bc57f8b110d9e 0x52475c8b028113 0x7fc28b87108193 0x32846ab8b930406))) (q (q (w 0x19d40978af516ee 0x1ed44af87c10d4a 0x99400240cb8c3a 0x3b1c0058dd9007e) (w 0x1f04339867500fe 0x257c51187b71336 0x814585861d0f6a 0x4d42408022800b)) (q (w 0x136c60783291266 0x2d6c5d685c7016a 0x18b44a3899b1a0a 0x8e05788de8017) (w 0x5b201fc019103d 0x21c0df80990142 0x112447140a18116 0x2d61dc84ae815f)))))) (q (q (q (q (q (w 0x23b2066c5870709 0x3c4748895015e 0x2dfc45140af8006 0x1740eb8bc6819f) (w 0x1b404f816f00b6 0x7f4000405b8036 0x49c64b82e70126 0x6045809f00b6)) (q (w 0x22a45e480490145 0x1f043598713138a 0x18b430e87b512be 0x11c16580c48093) (w 0x1dc024819705c6 0x2d6c70b85af10a2 0x266c3e086750c5a 0x12630e87b7128e))) (q (q (w 0x12402ec01d0101 0x122c045800111a6 0x1c4c40a890311fe 0x6c30e87c10cea) (w 0x33400689008003 0xcc0cb8046801b 0x2d6c2d780b10067 0x251c3e087130c5a)) (q (w 0x18743da895f0f6e 0x1fd400688d300ba 0x23fc00180011b2a 0x1f0438988151206) (w 0x2bc11c801b0c3a 0x1f0411c80168003 0x31ca000c0010c3a 0x24c01b82430bba)))) (q (q (q (w 0x1b40a1814105be 0x36045809f00b6 0x2e409e802105bd 0x9844508bcb0ffa) (w 0x1f5c3898675128e 0x135c4a282210fbe 0xc043806f0c5a 0x344888907123a)) (q (w 0x6c400d848b103e 0xd402e400d920e 0x27f200bc1b102ee 0x246400e8081051e) (w 0x2474001848b002e 0x1ca00bc50d0362 0x5c46e4021862a 0x448380af001a))) (q (q (w 0x70426b806e801b 0x2bc000800d120e 0x7402288988003 0x226406780011146) (w 0x23dc4a140018002 0x444b88af11f6 0x2dfc00e80448003 0x5e0498026801b)) (q (w 0xd6006800f11c5 0xa4a01bc5cf0ec1 0x48470240458422 0x1edc428881c80e7) (w 0x145c45e82cb0bfa 0x355c1428b770a22 0x2bd43da895f025e 0x1de30e87c10cea))))) (q (q (q (q (w 0x23fc03b801d1211 0x5440a89031166 0x3400080350036 0xd66ea80ca801b) (w 0x27f426b800f11d9 0x5440f81ab0a1a 0x40068925120e 0x3c5a000c019003a)) (q (w 0x24bc62c87d70c7a 0x10d456d400d8c5a 0xc8431e82890742 0x24e1bc85450632) (w 0x1c3c2da893f0105 0x24c1a88ab90e16 0x6a43168111001a 0x860108340801b))) (q (q (w 0x351a000c9550001 0x1974239806d025a 0x244a01dc01b0076 0x5a00ec01b003a) (w 0x16c1da80630282 0x11cc103806d013e 0x239200bc08b0082 0x1c4c55e800f0016)) (q (w 0x17243e087b70f7e 0x5c46a8d050c36 0x243445b855d007a 0x205c00c8911003a) (w 0x6c04e800111e6 0xe467b83608017 0x22c0df80870132 0x161c00440178002)))) (q (q (q (w 0xb9c04383ec8013 0x188c33a81a500ce 0xa6c0ff87c1138a 0x2c00b80b70c36) (w 0x27440b80191222 0x23cc00e890d116e 0x22dc0f8400b8036 0x6c005801d121a)) (q (w 0x1b46f38d56802f 0x19a4003812f0522 0x257c23980171136 0x4479861d0f6a) (w 0x16e00d801d0016 0x33cc3fb83370b81 0x226c0028669011e 0x239402d88d5002e))) (q (q (w 0x400e88b7001e 0x42002c01b0016 0x242c45b80cb038a 0x239400d80010cd2) (w 0x1400b889b001e 0x2442002c01b0016 0x255400d80050032 0x1974793835a800b)) (q (w 0x197403081bf140e 0xe41b0400b8002 0x21c0df80991b22 0x45ad85010116) (w 0x124468401180ba 0x22c0028001012e 0x27a200bc8e111ee 0x144405b801d8182))))))))) (q (q (q (q (q (q (w 0x34145ad8bd7087a 0x1ed44af8937138a 0x16bc3e087131792 0x18b430d87b7128e) (w 0x4400b4039800a 0x5e02e800f0006 0xf4019c033125d 0x251c2d787c10e26)) (q (w 0x257c02e862d0f6e 0x5c002861b0f6a 0xc0288032807b 0x16bc3e087130696) (w 0x17431687b7128e 0x5c30d87b512be 0x3c01e88e1000a 0xb8c0608144802f))) (q (q (w 0x19d401c8197008e 0x251c2d789370f82 0x257c497862d0f6e 0xc002861b0f6a) (w 0x5e02e80171036 0x2005c00b0101 0x39e2019c0190142 0x49c6558299054e)) (q (w 0x246454f802702d6 0x11cc0048845014a 0x40df80870032 0xdbc0f68ed6804f) (w 0xe6043801908f2 0x7fc5fe86ad05a5 0x29c4e4870b194e 0x1ff41538d9500fa)))) (q (q (q (w 0x640c681750072 0xf600081bf010e 0x271a023c1870c7d 0x16cc2f6810f0532) (w 0x1d842e280470b62 0x18b4110855d02c6 0x2d448c40498036 0x38ec0f684650092)) (q (w 0xc6401e84cd09ea 0x143168221062a 0x3c476802711ba 0xb2013c0010032) (w 0x145c381893f1aa6 0x134c26d870b0a02 0x9c33f835118b2 0x2474002862d0442))) (q (q (w 0x9e00c800f11da 0x24402585e51645 0x4f404d82df0152 0x21c00c86a3108a) (w 0x1892016c479037e 0x2b43eb839b0062 0x14040f6892f0e2a 0x11e401c8ed7062a)) (q (w 0x23b401688dd06f2 0xc600d80010032 0x19d449b8ba50171 0x16cc08787df0fae) (w 0x151408880470da6 0xc2401540398c5a 0x11c01c85c50b62 0x2d448c876102c6))))) (q (q (q (q (w 0x13d471d864703da 0x23741bc8031099a 0x6b43fe8479005a 0x24743168005004e) (w 0x400c800f11da 0xcc00580030036 0x2e00b804f007e 0x7fc5eb807d0c45)) (q (w 0x1b8c06981250e46 0x2444a889314e6 0x145c288889d001e 0x147c5ad80071a0a) (w 0x18b444f80010006 0x1edc49b899b00ba 0x1efc55e87b512be 0x14c00a80110c36))) (q (q (w 0x1e00d80050016 0x26239806d0185 0x1ccc56980251891 0xb8c07385610456) (w 0x1cdc1658b3b05c2 0x1514060832504ea 0x144428b8d050c5a 0x24dc3e0867516b6)) (q (w 0x1ed44af87b7128e 0x4630d87bf157a 0x5e02b82550129 0x203c15e80111031) (w 0x34142e28009159e 0x1ac31c881b0006 0x43348291002e 0x94440c40178036)))) (q (q (q (w 0x102405c402583ca 0x1cdc12281ff17ae 0x2042013c005024a 0x16cc42384db001e) (w 0x94008880e8057 0x145c28885c5004e 0x206c0018b5b1a0a 0x1f0433986750c5a)) (q (w 0xac30d87b512be 0x4404806b002e 0x140058053000e 0x5400c88a2800f) (w 0x1e0058007007e 0x1a005c03b0609 0x2a008c61d005e 0x2ddc2e285010012))) (q (q (w 0x52400084ab006a 0x1f0433a87130006 0x17c30d87b512be 0x257c0088007010a) (w 0x4020861b0f6a 0x79412888e68017 0x225425585c50012 0x1da004c0010082)) (q (w 0x2400184ab0b4e 0x186c00880070016 0x39dc5684009800a 0x17f42ff85170a22) (w 0x428f88bd16ee 0x266c3e086750006 0x1ed44af87b7126e 0x21401180750c36)))))) (q (q (q (q (q (w 0x4400380010a3e 0x1430d87b512be 0x745fe40098012 0xa142fe82cb064a) (w 0x22f42d385170a22 0xc2558b5b15ea 0x251c49b87c10cea 0x18b4002861b0f6e)) (q (w 0x2600380090017 0xa2005c00b000d 0x19a40e2805500ca 0x560008291011e) (w 0x460048011112d 0x441a5800b00b1 0x2600480010a3e 0x5d40c7400b80de))) (q (q (w 0x140455c832d062a 0x7e46a385b104f2 0x18e415d83f909ea 0x423980410c5a) (w 0x3b2008c01b00da 0x2345cc84b500e2 0xecc05e88eb008a 0x11cc021804116be)) (q (w 0x43a00bc01b00da 0xfba00ec63f0b66 0x14d462c832d02ea 0x8e00085010a62) (w 0x2e8c0aa869f018d 0x96097842d0006 0x32458882a5033d 0x9e097891d0006)))) (q (q (q (w 0x1b5403c8b2d0b5d 0x3ac64383730d76 0x3ec013806700d2 0x8c00f87fd004a) (w 0x3ae4097842d0022 0x11cc021891d0006 0x2464088854500da 0x52402088ed002e)) (q (w 0x72008c62d0002 0x19d405f89470fbe 0x18b46ea844b0de6 0x2afc0a940178006) (w 0xcb418a869b02ea 0x10a42808c591782 0xe7421f806717f2 0x2d7c1d980bd11d6))) (q (q (w 0x10b400b89191d3e 0x18b475c812f0442 0x23b423983c3123a 0x440a480010082) (w 0x19a40ec40118036 0x4600080111146 0x1ec2da8a750e1d 0x140068111008e)) (q (w 0x1c09780030c5a 0x27a41448c5c801b 0x114413e82a51336 0x2bfc588869d1776) (w 0x1ff47738daf18c6 0x3ae4216891d0006 0x23b41bc812f0292 0x257c051401791ba))))) (q (q (q (q (w 0x55461d869b0642 0x63200ec62d160e 0x1c40be801302f6 0x2ac2f685d10b9e) (w 0xaf4026873b04f2 0x6c0e182bf08f2 0x251c4af80b28027 0x1b3c588869d0d36)) (q (w 0x7e097862d000a 0x9e471d85cf0bd9 0x7c033804d0026 0x11e415f801d01e2) (w 0x246415e80170176 0x400788ed001a 0x4446e891d0c72 0x52475c842d000a))) (q (q (w 0x2c0038009025e 0x8434e400d8036 0x23b41bc80890d9e 0x8f403f891d0006) (w 0x3c0a48eb90696 0x340048007000a 0x1c005801111ba 0x1ca001c009000a)) (q (w 0x22f41e885ff0866 0x1a844cd893f0e5a 0x318c101869d0d36 0x1fc581815918da) (w 0x22f2006c379025e 0x266c49f8e050bfe 0x4bc0ab869d0d36 0x64405681ec8027)))) (q (q (w 0x1540e2847915ae 0x74c01b85f2802f 0x95400b8e3b0eba 0x11e4334805506be) (w 0x3c400d82c10002 0x340d387fd0026 0x1fc31c800f11da 0x237400188a3002a)) (w 0x14003800b0022 0x23ea000c0190012 0x255400080090032 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h27 h28 h44 h52 h58 h59 h63 h64 h78 h91 h108 h120 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2670142 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3920,(R u1 Z3 1),(R u1 Z3 1)⟩,Z943,(R u101 Z1894 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z162,Z4041,Z162,Z162⟩,(R u21 Z1133 21),(R u57 Z2074 57),Z3333⟩,⟨⟨(R Z480 u14 14),Z4134,(R Z480 u14 14),(R Z480 u14 14)⟩,(R Z1442 u91 91),Z2382,Z3593⟩,⟨(R u78 Z700 78),Z1732,Z2676,Z3780⟩⟩,⟨⟨⟨Z35,Z3938,Z35,Z35⟩,Z1001,(R u101 Z1933 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z188,Z4074,Z188,Z188⟩,Z1193,Z2188,Z3436⟩,⟨⟨(R u78 Z503 78),Z4158,(R u78 Z503 78),(R u78 Z503 78)⟩,Z1515,Z2437,Z3645⟩,⟨(R (R u15 Z748 15) u31 31),Z1771,Z2697,Z3823⟩⟩,⟨⟨⟨Z87,Z3999,Z87,Z87⟩,Z1040,(R u101 Z1986 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z371,Z4092,Z371,Z371⟩,(R u120 Z1228 120),(R u37 Z2290 37),Z3505⟩,⟨Z542,(R u78 Z1543 78),(R Z2486 u108 108),Z3690⟩,⟨(R u78 Z817 78),Z1817,(R u120 Z2794 120),Z3864⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4022,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1073 85),Z2042,Z3306⟩,⟨⟨(R u1 Z415 1),Z4114,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R Z2354 u14 14),Z3548⟩,⟨Z597,Z1657,Z2613,Z3724⟩,⟨Z897,(R Z1866 u108 108),(R u120 Z2900 120),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3925,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u27 Z953 27),(R u101 Z1901 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z175,Z4045,Z175,Z175⟩,(R u85 Z1156 85),Z2086,Z3351⟩,⟨⟨Z488,Z4139,Z488,Z488⟩,Z1447,(R u63 Z2390 63),Z3613⟩,⟨(R u78 Z718 78),Z1751,(R u120 Z2680 120),Z3787⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3984,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1938 101),Z3096⟩,⟨⟨(R u78 Z284 78),Z4080,(R u78 Z284 78),(R u78 Z284 78)⟩,(R Z1205 u56 56),(R (R Z2195 u44 44) u59 59),Z3447⟩,⟨(R u15 Z513 15),(R Z1525 u14 14),(R (R Z2458 u44 44) u64 64),Z3653⟩,⟨(R u15 Z783 15),Z1784,(R u37 (R u21 Z2719 21) 37),Z3833⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4003,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1048 21),(R u101 Z1998 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z377,Z4098,Z377,Z377⟩,(R u57 Z1245 57),(R u101 Z2317 101),Z3510⟩,⟨Z565,(R (R (R Z1605 u79 79) u91 91) u127 127),Z2541,Z3703⟩,⟨Z821,Z1831,(R u63 Z2824 63),Z3874⟩⟩,⟨⟨⟨Z146,Z4026,Z146,Z146⟩,(R u21 Z1080 21),Z2048,(R u120 Z3310 120)⟩,⟨⟨(R u65 Z434 65),Z4118,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R u27 Z1367 27) u31 31) u59 59),(R u78 Z2362 78),Z3566⟩,⟨Z612,(R u37 (R u1 Z1672 1) 37),(R (R Z2619 u52 52) u59 59),Z3756⟩,⟨Z902,(R Z1870 u108 108),(R u120 Z2906 120),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3929,(R u65 Z22 65),(R u65 Z22 65)⟩,Z969,(R u37 Z1907 37),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z180,Z4066,Z180,Z180⟩,(R u85 Z1168 85),Z2135,Z3399⟩,⟨⟨Z495,Z4145,Z495,Z495⟩,(R u85 Z1475 85),(R u63 (R u15 Z2398 15) 63),Z3618⟩,⟨(R u78 Z723 78),Z1755,(R u120 Z2684 120),Z3810⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3991,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1023,Z1958,(R u57 Z3112 57)⟩,⟨⟨Z300,Z4084,Z300,Z300⟩,(R u120 Z1217 120),(R (R Z2218 u105 105) u108 108),Z3465⟩,⟨(R u15 Z519 15),(R u78 Z1532 78),Z2464,Z3660⟩,⟨(R u15 Z787 15),Z1796,Z2753,Z3841⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4011,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2018,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z401,Z4104,Z401,Z401⟩,Z1293,Z2332,Z3519⟩,⟨Z576,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z2562 u52 52) u58 58),Z3712⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1842 u44 44) u52 52),(R u120 Z2839 120),Z3879⟩⟩,⟨⟨⟨Z152,Z4031,Z152,Z152⟩,(R u85 Z1106 85),(R u120 Z2053 120),Z3319⟩,⟨⟨Z459,Z4124,Z459,Z459⟩,Z1434,(R u78 Z2368 78),Z3572⟩,⟨(R Z616 u108 108),(R u101 (R u65 Z1698 65) 101),Z2639,Z3762⟩,⟨Z908,(R u37 Z1879 37),(R u120 Z2910 120),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3933,(R u65 Z27 65),(R u65 Z27 65)⟩,Z989,(R u37 Z1913 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z184,Z4070,Z184,Z184⟩,Z1182,(R Z2142 u58 58),Z3418⟩,⟨⟨Z499,Z4151,Z499,Z499⟩,Z1504,Z2409,Z3635⟩,⟨(R u15 Z737 15),Z1761,(R u120 Z2690 120),Z3817⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3995,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1036,(R u37 Z1969 37),Z3158⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4088,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u120 Z1224 120),(R u37 Z2278 37),Z3491⟩,⟨(R u27 Z528 27),Z1539,(R Z2482 u108 108),Z3666⟩,⟨Z797,Z1808,(R Z2777 u56 56),Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4017,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1065 85),Z2026,Z3302⟩,⟨⟨Z405,Z4108,Z405,Z405⟩,(R (R Z1311 u28 28) u58 58),Z2343,Z3540⟩,⟨(R (R Z590 u28 28) u44 44),Z1653,(R (R Z2567 u52 52) u58 58),Z3718⟩,⟨(R u85 (R u65 Z868 65) 85),Z1850,(R u120 Z2893 120),Z3883⟩⟩,⟨⟨⟨Z158,Z4037,Z158,Z158⟩,(R u85 Z1112 85),(R u120 Z2057 120),Z3325⟩,⟨⟨Z473,Z4128,Z473,Z473⟩,Z1438,(R u78 Z2373 78),Z3578⟩,⟨(R u78 Z651 78),Z1726,(R (R Z2644 u113 113) u123 123),Z3774⟩,⟨Z932,(R u101 Z1889 101),(R u57 Z2925 57),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3921,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u27 Z944 27),(R u101 Z1895 101),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z163,Z4042,Z163,Z163⟩,(R u21 Z1141 21),(R u57 Z2076 57),Z3337⟩,⟨⟨(R Z481 u14 14),Z4135,(R Z481 u14 14),(R Z481 u14 14)⟩,(R Z1443 u91 91),(R u63 Z2385 63),Z3596⟩,⟨(R u78 Z701 78),Z1734,Z2677,Z3783⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3981,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1934 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z189,Z4076,Z189,Z189⟩,Z1194,(R (R Z2191 u44 44) u59 59),Z3437⟩,⟨⟨Z505,Z4159,Z505,Z505⟩,Z1518,Z2439,Z3649⟩,⟨(R (R u15 Z749 15) u31 31),Z1772,Z2700,Z3824⟩⟩,⟨⟨⟨Z88,Z4000,Z88,Z88⟩,Z1041,(R u101 Z1995 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z372,Z4093,Z372,Z372⟩,Z1229,(R u37 Z2291 37),Z3506⟩,⟨Z547,(R u78 Z1545 78),(R Z2487 u108 108),Z3691⟩,⟨(R u78 Z818 78),Z1818,Z2804,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4023,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u120 Z2043 120),(R u120 Z3307 120)⟩,⟨⟨(R u1 Z417 1),Z4115,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2356,Z3551⟩,⟨Z603,Z1658,(R (R Z2615 u52 52) u59 59),Z3742⟩,⟨Z898,Z1867,(R u120 Z2902 120),Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3926,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z954 27),(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z176,Z4047,Z176,Z176⟩,(R u85 Z1158 85),Z2117,Z3352⟩,⟨⟨Z489,Z4141,Z489,Z489⟩,(R u21 Z1452 21),(R u15 Z2391 15),Z3614⟩,⟨(R u78 Z719 78),Z1752,Z2681,Z3789⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3987,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1016,(R u101 Z1939 101),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u78 Z287 78),Z4081,(R u78 Z287 78),(R u78 Z287 78)⟩,(R Z1206 u56 56),(R Z2196 u59 59),Z3449⟩,⟨(R u27 Z515 27),Z1527,(R Z2459 u64 64),Z3654⟩,⟨(R u15 Z784 15),Z1787,(R u37 (R u21 Z2720 21) 37),Z3835⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4004,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1049 21),(R u101 Z1999 101),(R Z3208 u125 125)⟩,⟨⟨Z378,Z4099,Z378,Z378⟩,(R u57 (R u27 Z1248 27) 57),(R (R Z2325 u105 105) u125 125),Z3512⟩,⟨Z566,Z1606,Z2548,Z3707⟩,⟨Z822,(R (R Z1839 u44 44) u52 52),(R u63 Z2826 63),Z3875⟩⟩,⟨⟨⟨Z149,Z4027,Z149,Z149⟩,(R u21 Z1081 21),(R u120 Z2049 120),(R Z3313 u127 127)⟩,⟨⟨(R u65 Z437 65),Z4119,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1431,(R u78 Z2365 78),Z3568⟩,⟨(R Z613 u108 108),(R u37 (R u1 Z1677 1) 37),(R Z2620 u59 59),Z3758⟩,⟨Z903,(R u37 Z1873 37),(R u120 Z2907 120),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3930,(R u65 Z23 65),(R u65 Z23 65)⟩,Z972,(R u37 Z1908 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z181,Z4067,Z181,Z181⟩,(R u85 Z1169 85),(R (R Z2138 u44 44) u58 58),Z3412⟩,⟨⟨(R u78 Z496 78),Z4146,(R u78 Z496 78),(R u78 Z496 78)⟩,(R u85 Z1481 85),(R u63 Z2399 63),Z3619⟩,⟨(R u15 Z725 15),Z1756,(R u120 Z2685 120),Z3811⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3992,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1028,(R u37 Z1959 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u15 Z305 15),Z4085,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u120 Z1218 120),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3467⟩,⟨(R u27 Z520 27),(R u78 Z1536 78),Z2469,Z3661⟩,⟨Z794,Z1799,Z2770,Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4012,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1060 85),Z2020,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z402,Z4105,Z402,Z402⟩,Z1296,Z2335,Z3521⟩,⟨(R Z586 u28 28),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z2563 u52 52) u58 58),Z3713⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1843 u44 44) u52 52),(R Z2858 u127 127),Z3880⟩⟩,⟨⟨⟨Z155,Z4032,Z155,Z155⟩,(R u85 Z1107 85),(R u120 Z2054 120),Z3321⟩,⟨⟨Z462,Z4125,Z462,Z462⟩,Z1435,Z2369,Z3574⟩,⟨(R Z617 u108 108),Z1712,(R (R Z2641 u113 113) u123 123),Z3763⟩,⟨Z923,(R u37 Z1880 37),(R u120 Z2911 120),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3934,(R u65 Z31 65),(R u65 Z31 65)⟩,Z990,(R u37 Z1914 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z185,Z4071,Z185,Z185⟩,Z1187,(R (R Z2143 u44 44) u58 58),Z3432⟩,⟨⟨Z500,Z4152,Z500,Z500⟩,Z1507,Z2413,Z3639⟩,⟨(R u15 Z742 15),Z1762,(R u120 Z2691 120),Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3996,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1037,(R u37 Z1970 37),Z3166⟩,⟨⟨Z353,Z4089,Z353,Z353⟩,Z1225,(R u37 Z2281 37),Z3495⟩,⟨(R u27 (R u15 Z529 15) 27),(R u78 Z1540 78),(R Z2483 u108 108),Z3668⟩,⟨(R u78 Z814 78),Z1809,(R u120 Z2790 120),Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4019,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),Z2029,Z3303⟩,⟨⟨Z406,Z4109,Z406,Z406⟩,(R (R Z1312 u28 28) u58 58),Z2346,Z3545⟩,⟨(R (R Z591 u28 28) u44 44),Z1654,(R Z2590 u113 113),Z3719⟩,⟨Z883,Z1851,(R u120 Z2894 120),Z3884⟩⟩,⟨⟨⟨Z159,Z4038,Z159,Z159⟩,Z1129,Z2059,Z3327⟩,⟨⟨Z474,Z4130,Z474,Z474⟩,Z1439,(R u78 Z2374 78),Z3579⟩,⟨(R u78 Z654 78),Z1727,(R (R Z2646 u113 113) u123 123),Z3775⟩,⟨Z934,(R u101 Z1890 101),(R u57 Z2926 57),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3922,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u27 Z945 27),(R u101 Z1896 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z164,Z4043,Z164,Z164⟩,(R u21 Z1142 21),(R u57 Z2080 57),Z3339⟩,⟨⟨(R Z484 u14 14),Z4136,(R Z484 u14 14),(R Z484 u14 14)⟩,(R Z1444 u91 91),(R u15 Z2386 15),Z3598⟩,⟨(R u78 Z711 78),Z1749,(R u120 Z2678 120),Z3784⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3982,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1936 101),(R u122 Z3091 122)⟩,⟨⟨Z190,Z4077,Z190,Z190⟩,Z1196,(R (R Z2193 u44 44) u59 59),Z3439⟩,⟨⟨Z509,Z4165,Z509,Z509⟩,(R Z1521 u14 14),Z2450,Z3651⟩,⟨Z777,Z1773,(R u37 (R u21 Z2710 21) 37),Z3825⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4001,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1044 21),(R u101 Z1996 101),(R Z3182 u64 64)⟩,⟨⟨Z373,Z4094,Z373,Z373⟩,(R u57 (R u27 Z1239 27) 57),(R u101 Z2304 101),Z3508⟩,⟨(R (R Z559 u79 79) u91 91),(R u78 Z1546 78),(R u57 Z2490 57),Z3694⟩,⟨(R u78 Z819 78),Z1822,Z2806,Z3868⟩⟩,⟨⟨⟨Z139,Z4024,Z139,Z139⟩,(R u21 Z1077 21),(R u120 Z2045 120),(R u120 Z3308 120)⟩,⟨⟨(R u1 Z420 1),Z4116,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2358,Z3563⟩,⟨Z605,Z1659,(R (R Z2616 u52 52) u59 59),Z3746⟩,⟨Z899,(R Z1868 u108 108),(R u120 Z2903 120),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3927,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z956 27),Z1905,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z177,Z4048,Z177,Z177⟩,(R u85 Z1159 85),Z2122,Z3376⟩,⟨⟨(R u78 Z491 78),Z4142,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u21 Z1456 21),(R u63 (R u15 Z2392 15) 63),Z3615⟩,⟨(R u78 Z720 78),Z1753,Z2682,Z3791⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3988,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1020,(R u101 Z1941 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u78 Z288 78),Z4082,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1213,Z2214,Z3460⟩,⟨(R u15 Z517 15),(R u78 Z1529 78),(R (R Z2460 u44 44) u64 64),Z3656⟩,⟨(R u15 Z785 15),Z1788,(R u101 (R u85 Z2736 85) 101),Z3837⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4007,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1050 21),Z2011,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z379,Z4100,Z379,Z379⟩,(R u57 (R u27 Z1251 27) 57),Z2329,Z3515⟩,⟨Z567,(R (R Z1627 u28 28) u31 31),Z2551,Z3708⟩,⟨Z823,(R Z1840 u44 44),(R Z2829 u56 56),Z3876⟩⟩,⟨⟨⟨Z150,Z4028,Z150,Z150⟩,(R u21 Z1083 21),(R u120 Z2051 120),Z3317⟩,⟨⟨(R u65 Z443 65),Z4121,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1432,Z2366,Z3569⟩,⟨(R Z614 u108 108),(R u37 (R u1 Z1678 1) 37),Z2626,Z3759⟩,⟨Z904,(R u37 Z1874 37),(R u120 Z2908 120),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3931,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z983 u91 91),(R u37 Z1910 37),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z182,Z4068,Z182,Z182⟩,(R u85 Z1170 85),(R (R Z2140 u44 44) u58 58),Z3415⟩,⟨⟨(R u78 Z497 78),Z4148,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1500,(R u63 (R u15 Z2401 15) 63),Z3620⟩,⟨(R u15 Z728 15),Z1759,(R u120 Z2686 120),Z3813⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3993,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1032,(R u37 Z1960 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u15 Z309 15),Z4086,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u120 Z1221 120),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3488⟩,⟨(R u27 Z522 27),Z1537,Z2471,Z3663⟩,⟨Z795,Z1800,Z2771,Z3858⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4013,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1062 85),Z2022,(R u63 (R (R Z3237 u31 31) u59 59) 63)⟩,⟨⟨Z403,Z4106,Z403,Z403⟩,Z1305,Z2340,Z3524⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1632 u28 28) u64 64),(R (R Z2565 u52 52) u58 58),Z3715⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1844 u44 44) u52 52),(R u120 Z2888 120),Z3881⟩⟩,⟨⟨⟨Z156,Z4035,Z156,Z156⟩,(R u85 Z1108 85),Z2055,Z3322⟩,⟨⟨Z463,Z4126,Z463,Z463⟩,Z1436,(R u78 Z2370 78),Z3575⟩,⟨Z618,Z1723,(R (R Z2642 u113 113) u123 123),Z3764⟩,⟨Z924,(R u37 Z1882 37),(R u57 Z2923 57),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3935,(R u65 Z32 65),(R u65 Z32 65)⟩,Z992,(R u37 Z1915 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z186,Z4072,Z186,Z186⟩,Z1188,(R (R Z2165 u105 105) u108 108),Z3433⟩,⟨⟨Z501,Z4156,Z501,Z501⟩,Z1511,(R (R Z2432 u79 79) u127 127),Z3641⟩,⟨(R (R u15 Z745 15) u31 31),Z1763,(R u120 Z2692 120),Z3820⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3997,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1038,(R u37 Z1972 37),Z3178⟩,⟨⟨Z359,Z4090,Z359,Z359⟩,(R u120 Z1226 120),(R u37 Z2284 37),Z3496⟩,⟨(R u27 (R u15 Z531 15) 27),Z1541,(R Z2484 u108 108),Z3670⟩,⟨(R u78 Z815 78),Z1811,(R u120 Z2791 120),Z3862⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4020,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1068 85),(R Z2034 u56 56),(R u120 Z3304 120)⟩,⟨⟨(R u1 Z408 1),Z4111,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1314 u28 28) u58 58),(R Z2351 u14 14),Z3546⟩,⟨Z593,Z1655,Z2594,Z3721⟩,⟨Z894,Z1857,(R u120 Z2895 120),Z3885⟩⟩,⟨⟨⟨Z160,Z4039,Z160,Z160⟩,(R u21 Z1130 21),(R u57 Z2067 57),Z3328⟩,⟨⟨Z475,Z4131,Z475,Z475⟩,Z1440,(R u78 Z2375 78),Z3589⟩,⟨(R (R Z670 u69 69) u79 79),Z1728,(R u120 Z2674 120),Z3776⟩,⟨Z936,(R u101 Z1891 101),(R u57 Z2927 57),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3923,(R u1 Z11 1),(R u1 Z11 1)⟩,Z946,(R u101 Z1898 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z172,Z4044,Z172,Z172⟩,(R Z1154 u31 31),(R u57 Z2083 57),Z3341⟩,⟨⟨(R u78 Z486 78),Z4138,(R u78 Z486 78),(R u78 Z486 78)⟩,(R Z1445 u91 91),(R u63 Z2388 63),Z3604⟩,⟨(R u78 Z715 78),Z1750,(R u120 Z2679 120),Z3786⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3983,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1937 101),(R u122 Z3093 122)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4079,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1199,(R (R Z2194 u44 44) u59 59),Z3445⟩,⟨Z512,(R Z1524 u14 14),(R (R Z2456 u44 44) u64 64),Z3652⟩,⟨(R u15 Z782 15),Z1775,(R u37 (R u21 Z2716 21) 37),Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4002,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1046 21),(R u101 Z1997 101),(R Z3183 u58 58)⟩,⟨⟨Z375,Z4097,Z375,Z375⟩,(R u57 Z1242 57),(R u101 Z2311 101),Z3509⟩,⟨(R (R Z564 u79 79) u91 91),Z1548,Z2511,Z3701⟩,⟨Z820,Z1825,(R u63 Z2823 63),Z3873⟩⟩,⟨⟨⟨Z141,Z4025,Z141,Z141⟩,(R u21 Z1078 21),Z2046,Z3309⟩,⟨⟨(R u1 Z421 1),Z4117,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R u78 Z2359 78),Z3564⟩,⟨Z608,(R u37 (R u1 Z1666 1) 37),(R (R Z2618 u52 52) u59 59),Z3749⟩,⟨Z901,(R Z1869 u108 108),(R u120 Z2904 120),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3928,(R u65 Z21 65),(R u65 Z21 65)⟩,Z959,(R u37 Z1906 37),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z178,Z4065,Z178,Z178⟩,(R u85 Z1166 85),Z2124,Z3384⟩,⟨⟨(R u78 Z492 78),Z4143,(R u78 Z492 78),(R u78 Z492 78)⟩,(R Z1470 u31 31),(R u63 Z2394 63),Z3616⟩,⟨(R u78 Z722 78),Z1754,Z2683,Z3792⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3989,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1022,Z1957,(R u57 Z3111 57)⟩,⟨⟨(R u78 Z291 78),Z4083,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u120 Z1215 120),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3463⟩,⟨(R u27 (R u15 Z518 15) 27),Z1530,(R (R Z2461 u44 44) u64 64),Z3658⟩,⟨(R u15 Z786 15),Z1791,(R u101 (R u85 Z2742 85) 101),Z3840⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4008,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1052 21),Z2016,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z396,Z4103,Z396,Z396⟩,Z1288,Z2330,Z3517⟩,⟨Z570,(R (R (R Z1628 u28 28) u31 31) u64 64),Z2560,Z3710⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1841 u52 52),(R u120 Z2838 120),Z3878⟩⟩,⟨⟨⟨Z151,Z4029,Z151,Z151⟩,(R u21 Z1085 21),Z2052,Z3318⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4122,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1433,Z2367,Z3570⟩,⟨(R Z615 u108 108),(R u101 (R u65 Z1692 65) 101),Z2630,Z3760⟩,⟨Z906,(R u37 Z1878 37),(R u120 Z2909 120),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3932,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z988 u91 91),(R u37 Z1911 37),Z3052⟩,⟨⟨Z183,Z4069,Z183,Z183⟩,(R u85 Z1171 85),(R (R Z2141 u44 44) u58 58),Z3417⟩,⟨⟨(R u78 Z498 78),Z4149,(R u78 Z498 78),(R u78 Z498 78)⟩,Z1501,(R u63 (R u15 Z2402 15) 63),Z3632⟩,⟨(R u15 Z731 15),Z1760,Z2688,Z3816⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3994,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1033,(R u37 Z1961 37),(R u57 Z3124 57)⟩,⟨⟨(R Z323 u5 5),Z4087,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u120 Z1223 120),Z2276,Z3489⟩,⟨(R u27 (R u15 Z524 15) 27),(R u78 Z1538 78),Z2476,Z3665⟩,⟨Z796,Z1801,(R Z2776 u56 56),Z3859⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4014,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1064 85),Z2024,(R u120 Z3301 120)⟩,⟨⟨Z404,Z4107,Z404,Z404⟩,(R (R Z1310 u28 28) u58 58),Z2341,Z3525⟩,⟨(R (R Z589 u28 28) u44 44),Z1646,(R Z2566 u58 58),Z3716⟩,⟨(R u85 (R u65 Z862 65) 85),Z1845,(R u120 Z2890 120),Z3882⟩⟩,⟨⟨⟨Z157,Z4036,Z157,Z157⟩,(R u85 Z1109 85),(R u120 Z2056 120),Z3323⟩,⟨⟨Z469,Z4127,Z469,Z469⟩,Z1437,(R u78 Z2371 78),Z3577⟩,⟨(R (R Z643 u5 5) u14 14),Z1724,(R Z2643 u113 113),Z3773⟩,⟨Z931,(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57),Z3910⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3937,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z995,(R u101 Z1932 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z187,Z4073,Z187,Z187⟩,Z1190,Z2170,Z3434⟩,⟨⟨(R u78 Z502 78),Z4157,(R u78 Z502 78),(R u78 Z502 78)⟩,Z1513,Z2435,Z3644⟩,⟨(R (R u15 Z747 15) u31 31),Z1765,Z2693,Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1039,(R u101 Z1985 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z363,Z4091,Z363,Z363⟩,(R u120 Z1227 120),(R u37 Z2287 37),Z3500⟩,⟨(R u27 Z532 27),(R u78 Z1542 78),Z2485,Z3689⟩,⟨(R u78 Z816 78),Z1814,(R u120 Z2793 120),Z3863⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4021,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1069 85),(R Z2035 u56 56),(R u120 Z3305 120)⟩,⟨⟨(R u1 Z414 1),Z4112,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1335 u89 89),(R Z2353 u14 14),Z3547⟩,⟨Z596,Z1656,Z2606,Z3722⟩,⟨Z896,(R Z1865 u108 108),(R u120 Z2897 120),Z3886⟩⟩,⟨⟨⟨Z161,Z4040,Z161,Z161⟩,(R u21 Z1132 21),(R u57 Z2070 57),Z3331⟩,⟨⟨Z479,Z4133,Z479,Z479⟩,(R Z1441 u91 91),Z2376,Z3591⟩,⟨(R u78 Z699 78),Z1729,Z2675,Z3778⟩,⟨(R u27 Z941 27),(R u101 Z1892 101),(R u57 Z2928 57),Z3916⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
