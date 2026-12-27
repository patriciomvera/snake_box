import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2601304 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1482921) (lf 123710025195735) (lf 3408193)) (node (lf 927837190414786694) (lf 125908377182341) (lf 132506789388489) (lf 3408241)) (node (lf 86441664369572614550798350) (lf 15906611405) (lf 1007715) (lf 14228570196)) (node (lf 1053944579064430754) (lf 1098999269653364932) (lf 8255299647) (lf 1053944579064430754))) (node (node (lf 11074084997) (lf 499765) (lf 12986944728738600452128) (lf 3162443)) (node (lf 14161240211) (lf 127007083520135) (lf 1958123) (lf 3539325)) (node (lf 794657) (lf 14966972615) (lf 2056403) (lf 2031811)) (node (lf 7449600047) (lf 1108007568553853078) (lf 3187075) (lf 7449600047))) (node (node (lf 11208302727) (lf 1441185969645944864) (lf 1603336999258325028) (lf 3473751)) (node (lf 10671546515) (lf 1477224663142137864) (lf 132507057627309) (lf 116558836432926)) (node (lf 55528088969221) (lf 123709085573321) (lf 16712130775) (lf 138552827412566)) (node (lf 3288702993) (lf 6241869909) (lf 3211543) (lf 3288702993))) (node (node (lf 9731907717) (lf 55530505183301) (lf 127008828350631) (lf 3424613)) (node (lf 1237129) (lf 1794243) (lf 1080995317913600174) (lf 98967321215016)) (node (lf 6715398561535624495238) (lf 1728595) (lf 2072701) (lf 16913465468)) (node (lf 12282388627) (lf 139103322218701) (lf 3522857) (lf 12282388627)))) (node (node (node (lf 1597573) (lf 4228341787) (lf 123710025097375) (lf 3522881)) (node (lf 7674638256168252850316) (lf 1630279) (lf 128108474212521) (lf 3539313)) (node (lf 8191210140627843104918) (lf 1695823) (lf 811059) (lf 15436529766)) (node (lf 12685025453) (lf 9003002017000365523092) (lf 210014909087806) (lf 12685025453))) (node (node (lf 13221666949) (lf 1024061) (lf 141302345474257) (lf 3342667)) (node (lf 46732801122323) (lf 8486466157489772093634) (lf 62129722662957) (lf 3441023)) (node (lf 123705863954577) (lf 16040714383) (lf 9224480056518695862450) (lf 16644636744)) (node (lf 16040468655) (lf 14967087323) (lf 3293443) (lf 16040468655))) (node (node (lf 11208417415) (lf 175926021586976) (lf 9003074085041039229092) (lf 3318163)) (node (lf 12282224791) (lf 1044949476249747652) (lf 8855504637150434525356) (lf 15771877406)) (node (lf 125905692565637) (lf 123709085573265) (lf 16577650871) (lf 16644833376)) (node (lf 62125695639569) (lf 6510321749) (lf 3391773) (lf 62125695639569))) (node (node (lf 13490266249) (lf 55531042086981) (lf 8781695141208057757862) (lf 3408231)) (node (lf 6107160603) (lf 6241787981) (lf 1657386792662171696) (lf 123156577386536)) (node (lf 1333088032240467976) (lf 14430150867) (lf 14020088513050138345532) (lf 1333088032240467976)) (node (lf 1387141674136125460) (lf 6510338139) (lf 3309867) (lf 1387141674136125460)))) (node (node (node (lf 1335443) (lf 12550824091) (lf 1008928926708908190) (lf 3342661)) (node (lf 1543675923) (lf 56630687948871) (lf 9150634525732254580904) (lf 3187075)) (node (lf 1318945) (lf 5302181903) (lf 2056437) (lf 2031798)) (node (lf 11611185293) (lf 1540282755446358038) (lf 141304224751857) (lf 11611185293))) (node (node (lf 1543577607) (lf 516155) (lf 1153045214564843680) (lf 3391829)) (node (lf 14295408787) (lf 8486466157489704943750) (lf 110016382146554406048989228) (lf 12214992912)) (node (lf 1351843) (lf 62127843434569) (lf 16712114357) (lf 126458065109076)) (node (lf 12819226767) (lf 16846151899) (lf 3416479) (lf 12819226767))) (node (node (lf 1122313) (lf 680003) (lf 9003074085041038983332) (lf 3473761)) (node (lf 14429905047) (lf 1044949476249731208) (lf 7584211047) (lf 1491107)) (node (lf 1368103) (lf 132506252353741) (lf 1153058410315284712) (lf 16644866148)) (node (lf 132503030833321) (lf 6241820749) (lf 3227943) (lf 132503030833321))) (node (node (lf 94567664820356) (lf 117111747322053) (lf 132506789404901) (lf 3539303)) (node (lf 102265185853586) (lf 5167947789) (lf 132507057856721) (lf 116560312827956)) (node (lf 11342766217) (lf 14430134419) (lf 141304224653533) (lf 11342766217)) (node (lf 12685058213) (lf 6510338127) (lf 3391797) (lf 12685058213)))) (node (node (node (lf 2483134469) (lf 4094124085) (lf 53332690051153) (lf 3408201)) (node (lf 14161191059) (lf 127007486189767) (lf 909419) (lf 3416479)) (node (lf 2214846481) (lf 14027448519) (lf 2056439) (lf 14228676692)) (node (lf 3288719399) (lf 1108007568553951430) (lf 141304157634800) (lf 3288719399))) (node (node (lf 2617434119) (lf 105015642808479) (lf 106993846205060452603936802) (lf 3539285)) (node (lf 954862087049461892) (lf 44535120437257) (lf 132507057823949) (lf 131951059927056)) (node (lf 29140078370853) (lf 62128917192777) (lf 16443547861) (lf 16644735060)) (node (lf 3288719377) (lf 9224371956933029675162) (lf 3383707) (lf 3288719377))) (node (node (lf 9740205138888510980100) (lf 1728707) (lf 1612345298024710182) (lf 3228003)) (node (lf 118209782210711) (lf 1679555) (lf 7449927759) (lf 14362632278)) (node (lf 127005338443943) (lf 123709085524113) (lf 1007675) (lf 16644882534)) (node (lf 1466419) (lf 139103322218715) (lf 3408169) (lf 1466419))) (node (node (lf 96217938927759) (lf 125907571875973) (lf 132506789404873) (lf 3211631)) (node (lf 10478164998020239933460) (lf 14027432077) (lf 8892402629997261095088) (lf 16644472884)) (node (lf 1532077) (lf 1531274456545771540) (lf 9445872513900345000124) (lf 1532077)) (node (lf 9076653868811560468630) (lf 6376087583) (lf 3522869) (lf 9076653868811560468630))))) (node (node (node (node (lf 1106053) (lf 2039989) (lf 123710025195679) (lf 3440961)) (node (lf 927837191354310790) (lf 7822338331541218279556) (lf 132506789388457) (lf 3441009)) (node (lf 88521357615255) (lf 14832738445) (lf 1007699) (lf 14362787926)) (node (lf 1417261) (lf 990909030104334484) (lf 8255168575) (lf 1417261))) (node (node (lf 13221568645) (lf 8389107765) (lf 1585320401457250336) (lf 3195211)) (node (lf 7748434236364146507923) (lf 127008023109831) (lf 1941613) (lf 3359103)) (node (lf 6509830161) (lf 16040714439) (lf 2056371) (lf 125357748158536)) (node (lf 91277957943850287122137102) (lf 9076798001593970114710) (lf 3195139) (lf 91277957943850287122137102))) (node (node (lf 13355786375) (lf 175926021685296) (lf 1603340847750348836) (lf 3490135)) (node (lf 12282159251) (lf 114912455614661) (lf 139104127590605) (lf 117658348077086)) (node (lf 55528894341157) (lf 132505178595529) (lf 16712130743) (lf 125359358771296)) (node (lf 7583703085) (lf 8389369947) (lf 3227927) (lf 7583703085))) (node (node (lf 13490004101) (lf 55531042054213) (lf 131407143297191) (lf 3457381)) (node (lf 1319061) (lf 1053962173398220994) (lf 1076488969238724782) (lf 12215189544)) (node (lf 8486285992611741450374) (lf 5839167571) (lf 1711436586065690716) (lf 8486285992611741450374)) (node (lf 6863008549520194945170) (lf 139103053717709) (lf 3162411) (lf 6863008549520194945170)))) (node (node (node (lf 1204359) (lf 94905178124558541550665754) (lf 122610245099679) (lf 3547567)) (node (lf 7674638256168252850312) (lf 47834058006599) (lf 136905372803273) (lf 3359091)) (node (lf 8191210140627843104910) (lf 5436465223) (lf 679987) (lf 1491051)) (node (lf 11879686285) (lf 1098999269653250196) (lf 210014908956734) (lf 11879686285))) (node (node (lf 13221798021) (lf 8389107765) (lf 1153045214564942032) (lf 3359055)) (node (lf 3556941829) (lf 7896134315035445444742) (lf 68727060930637) (lf 3506559)) (node (lf 15100813457) (lf 8781650092566125265038) (lf 16980582645) (lf 117661971955796)) (node (lf 12819226791) (lf 16846135515) (lf 3318163) (lf 12819226791))) (node (node (lf 13355901063) (lf 175925887369248) (lf 8707908163813707907236) (lf 3375457)) (node (lf 14429708439) (lf 936859236700815496) (lf 9298240007368015970476) (lf 131951999451166)) (node (lf 125906229436549) (lf 132505178595473) (lf 17249018103) (lf 138553498501216)) (node (lf 7583703057) (lf 68725987057741) (lf 3490077) (lf 7583703057))) (node (node (lf 1155085) (lf 55531042021381) (lf 9076843046387410583718) (lf 3424615)) (node (lf 6107127827) (lf 7315529805) (lf 1657386792661942320) (lf 125355600674856)) (node (lf 1333091880732508168) (lf 14698586323) (lf 1711436585126035516) (lf 1333091880732508168)) (node (lf 1387137825643986964) (lf 53332690001999) (lf 3326251) (lf 1387137825643986964)))) (node (node (node (lf 1597587) (lf 16845856923) (lf 1008928926440472734) (lf 3211591)) (node (lf 10134659219) (lf 56630687883271) (lf 9150666052579047833768) (lf 3219847)) (node (lf 2214846481) (lf 7449862223) (lf 2007267) (lf 16912924796)) (node (lf 15906218149) (lf 1540278906820018198) (lf 141304224751841) (lf 15906218149))) (node (node (lf 2617319431) (lf 516143) (lf 1153045214430625952) (lf 3424597)) (node (lf 117110136283283) (lf 1646665) (lf 110016824881924623630434348) (lf 109960827043856)) (node (lf 1368227) (lf 62128917192783) (lf 16980549861) (lf 14227955796)) (node (lf 1450033) (lf 14967070875) (lf 3449251) (lf 1450033))) (node (node (lf 40134925950983) (lf 811075) (lf 1892455) (lf 3490145)) (node (lf 118208171532435) (lf 745551) (lf 62129856897103) (lf 1597603)) (node (lf 56628003282983) (lf 123709085556881) (lf 2056315) (lf 138553766936676)) (node (lf 132503030833297) (lf 8389369941) (lf 3309863) (lf 132503030833297))) (node (node (lf 112161729912964) (lf 125907840344261) (lf 136904835916005) (lf 3178861)) (node (lf 119859250946194) (lf 14027432133) (lf 141303419314353) (lf 125356405981236)) (node (lf 876591) (lf 8043744303020015894674) (lf 139104127525053) (lf 876591)) (node (lf 9002857884217955877012) (lf 6510338079) (lf 3424565) (lf 9002857884217955877012)))) (node (node (node (lf 4630618117) (lf 499771) (lf 53332689952801) (lf 3424585)) (node (lf 10403111059) (lf 113812943986823) (lf 876643) (lf 3441021)) (node (lf 6509830175) (lf 14966989007) (lf 2023651) (lf 14362001475)) (node (lf 4228259887) (lf 999917328870719638) (lf 141304157569248) (lf 4228259887))) (node (node (lf 4764917767) (lf 105015844192430) (lf 15504023779) (lf 3359063)) (node (lf 1237015) (lf 1477224663142154308) (lf 132507057823917) (lf 16644177936)) (node (lf 55528357437477) (lf 53331750363153) (lf 16443547829) (lf 138552693194836)) (node (lf 7583703087) (lf 1810525) (lf 3178761) (lf 7583703087))) (node (node (lf 9731907719) (lf 1859779) (lf 1612349146650951718) (lf 3309923)) (node (lf 118209782145159) (lf 1794253) (lf 7449927727) (lf 1925283)) (node (lf 127005875364007) (lf 132506252353681) (lf 16980599003) (lf 2031723)) (node (lf 3959857203) (lf 139103053766869) (lf 3424553) (lf 3959857203))) (node (node (lf 113810124972175) (lf 125908377247941) (lf 136904835915977) (lf 3244399)) (node (lf 10478164998020239884300) (lf 14832738501) (lf 9445818464107209818288) (lf 1491011)) (node (lf 1532079) (lf 1531270608053633044) (lf 9445872513899808129212) (lf 1532079)) (node (lf 1499317) (lf 6376054863) (lf 3522875) (lf 1499317))))) (node (node (node (node (lf 1204357) (lf 2039977) (lf 123710025162959) (lf 3473729)) (node (lf 79724190736521) (lf 8412634141899923931268) (lf 136904835899593) (lf 3457393)) (node (lf 7010483411371519295630) (lf 15906480269) (lf 1007667) (lf 15033876576)) (node (lf 7315267629) (lf 1098999269653364884) (lf 7449862207) (lf 7315267629))) (node (node (lf 11074117765) (lf 499757) (lf 1585320401323032608) (lf 3244363)) (node (lf 1220629) (lf 118211393151111) (lf 68727060930661) (lf 3383707)) (node (lf 10805829777) (lf 13893165199) (lf 1859795) (lf 126457259802696)) (node (lf 11879702695) (lf 1794139) (lf 3227907) (lf 11879702695))) (node (node (lf 11208351879) (lf 175926021685280) (lf 130307766132933) (lf 3539287)) (node (lf 14429642899) (lf 128107132035271) (lf 139104127590573) (lf 123155906297886)) (node (lf 55528894275589) (lf 114912858284177) (lf 16577781975) (lf 126458870415456)) (node (lf 3288670225) (lf 53332555767885) (lf 3293463) (lf 3288670225))) (node (node (lf 11342585993) (lf 46734143692805) (lf 9076870068535266394310) (lf 3539301)) (node (lf 87970997764232) (lf 1679437) (lf 1974385) (lf 109962437656616)) (node (lf 1384489) (lf 6107619411) (lf 1711436586065690684) (lf 1384489)) (node (lf 1482805) (lf 1135030266232520908) (lf 3195179) (lf 1482805)))) (node (node (node (lf 1335431) (lf 12685107355) (lf 122609976598687) (lf 3178821)) (node (lf 7674638256168252833928) (lf 56630687899719) (lf 132506789159081) (lf 3252619)) (node (lf 8191210140627843072142) (lf 7449747535) (lf 1666398938913718322) (lf 1925302)) (node (lf 15906250925) (lf 1761367) (lf 210014103650366) (lf 15906250925))) (node (node (lf 7231862348606289805445) (lf 103916332548268) (lf 1013431976714698912) (lf 3178833)) (node (lf 5704687637) (lf 8486430125394151096454) (lf 68727060930605) (lf 3539327)) (node (lf 319523) (lf 1712209) (lf 16712114405) (lf 123159530176596)) (node (lf 11745419407) (lf 14832853147) (lf 3326211) (lf 11745419407))) (node (node (lf 13356032135) (lf 565315) (lf 9003056068993060733092) (lf 3408225)) (node (lf 12282159239) (lf 1044945627757707400) (lf 9298226494919463764140) (lf 16644292638)) (node (lf 6641602578041397330052) (lf 123709085556937) (lf 17249018101) (lf 126459138850916)) (node (lf 132503030849705) (lf 6510321741) (lf 3359007) (lf 132503030849705))) (node (node (lf 9887797121270329483268) (lf 97926090784102505085681668) (lf 9076870068535266164902) (lf 3457383)) (node (lf 102815008776339) (lf 6241755205) (lf 1657386792527724592) (lf 16644374568)) (node (lf 1333091880732491784) (lf 14295916691) (lf 141304224768221) (lf 1333091880732491784)) (node (lf 11363464594523139899412) (lf 6510338135) (lf 3359023) (lf 11363464594523139899412)))) (node (node (node (lf 873787397950718084) (lf 9224227824150620029082) (lf 1004422578034032798) (lf 3227975)) (node (lf 10403094675) (lf 98530627489893313900199942) (lf 9150666052578913616040) (lf 3375485)) (node (lf 270367) (lf 7449731087) (lf 2007251) (lf 13423370312)) (node (lf 15906349229) (lf 1540282755446259734) (lf 141304224686305) (lf 15906349229))) (node (node (lf 4764803079) (lf 516127) (lf 1859683) (lf 3473749)) (node (lf 14295408773) (lf 44535120453701) (lf 110016824868412175078228012) (lf 116557896908816)) (node (lf 1859747) (lf 53331750395977) (lf 16980549845) (lf 15772319828)) (node (lf 3288719401) (lf 14698569883) (lf 3514795) (lf 3288719401))) (node (node (lf 40134925950981) (lf 1614019) (lf 1612349146651181126) (lf 3514795)) (node (lf 118209782145171) (lf 12175328519692063703106) (lf 7584211023) (lf 13423108168)) (node (lf 56627600613383) (lf 132505178579089) (lf 1024123) (lf 15435915366)) (node (lf 797232803100295312) (lf 8389369933) (lf 3326247) (lf 797232803100295312))) (node (node (lf 1171471) (lf 125908377215173) (lf 128108608659657) (lf 3309933)) (node (lf 6241345557) (lf 14832771277) (lf 9445818464107210014928) (lf 12080472116)) (node (lf 10994736881380318609442) (lf 1744981) (lf 9445872513900345131228) (lf 10994736881380318609442)) (node (lf 12819292339) (lf 6376087639) (lf 3473717) (lf 12819292339)))) (node (node (node (lf 4630683653) (lf 68723570860085) (lf 1585320401457348688) (lf 3457353)) (node (lf 12013723795) (lf 127008023060679) (lf 1007723) (lf 3473789)) (node (lf 270353) (lf 16040730831) (lf 2023635) (lf 14362894422)) (node (lf 7449485359) (lf 1108007568553951382) (lf 141303889133792) (lf 7449485359))) (node (node (lf 4765048839) (lf 4228358193) (lf 1876069) (lf 3408215)) (node (lf 47830836371475) (lf 1477220814650114056) (lf 139104396091597) (lf 12215107614)) (node (lf 29139809902597) (lf 62127843385361) (lf 16443416757) (lf 15772336214)) (node (lf 3288703017) (lf 53332555817045) (lf 3293449) (lf 3288703017))) (node (node (lf 110510650499207) (lf 1613893) (lf 128108608643271) (lf 3375461)) (node (lf 1237141) (lf 1695939) (lf 110620845065368920025317422) (lf 2031651)) (node (lf 127005338427527) (lf 8855378520966094717072) (lf 16980598971) (lf 2031851)) (node (lf 3557187603) (lf 123709890928845) (lf 3457321) (lf 3557187603))) (node (node (lf 113810124955783) (lf 117111747289221) (lf 128108608430249) (lf 3342703)) (node (lf 1302559) (lf 15906480325) (lf 9445818464106941382832) (lf 1597622)) (node (lf 1925295) (lf 12544200348022960848916) (lf 9335178535360133824700) (lf 1925295)) (node (lf 1499305) (lf 6376054815) (lf 3350935) (lf 1499305))))) (node (node (node (node (lf 1335429) (lf 136351657132200) (lf 123710025162911) (lf 3506497)) (node (lf 7674566190327676371080) (lf 8412670172895966150788) (lf 136904835899561) (lf 3482023)) (node (lf 8191075032088930599054) (lf 8707854109071898083468) (lf 811091) (lf 15302312036)) (node (lf 11879686309) (lf 1098995421161226388) (lf 210014909087838) (lf 11879686309))) (node (node (lf 11074183301) (lf 8389107757) (lf 123710025113761) (lf 3293515)) (node (lf 3556941843) (lf 127008023044231) (lf 62129722662989) (lf 3408255)) (node (lf 15100813471) (lf 16040845519) (lf 1728691) (lf 131954818023496)) (node (lf 11879702671) (lf 104576584825608357357961242) (lf 3252619) (lf 11879702671))) (node (node (lf 13355835527) (lf 1441185969645944864) (lf 9003074085041039229124) (lf 3359067)) (node (lf 10671546503) (lf 114912455614601) (lf 130307497500845) (lf 126454441230366)) (node (lf 125905692598437) (lf 132506252353743) (lf 16577781943) (lf 131956428636256)) (node (lf 7583703081) (lf 68725987057749) (lf 3375389) (lf 7583703081))) (node (node (lf 13490069641) (lf 55530236715013) (lf 9076870068535266394278) (lf 3359079)) (node (lf 1269787) (lf 5436448837) (lf 1657386792662171728) (lf 116559507521576)) (node (lf 1333091880732508196) (lf 5839151123) (lf 1711436586065559612) (lf 1333091880732508196)) (node (lf 1387141674136125476) (lf 1826911) (lf 3244331) (lf 1387141674136125476)))) (node (node (node (lf 1597575) (lf 12819325083) (lf 1008928926708973774) (lf 3227973)) (node (lf 1204243) (lf 47833655336967) (lf 8855486620552901755048) (lf 3449251)) (node (lf 8191210140077751713934) (lf 7449731143) (lf 2023669) (lf 16107618416)) (node (lf 12684992677) (lf 1540282755446358086) (lf 1720442135247568958) (lf 12684992677))) (node (node (lf 1105927) (lf 1564735) (lf 1153045214564941984) (lf 3375445)) (node (lf 46732801122309) (lf 8486466154191170060422) (lf 68726792429613) (lf 86871082516496)) (node (lf 811043) (lf 53331750412361) (lf 16712114389) (lf 125358553464916)) (node (lf 16040452263) (lf 14967070931) (lf 3350935) (lf 16040452263))) (node (node (lf 7305658333200028598407) (lf 581699) (lf 9003074083391570215076) (lf 3440993)) (node (lf 14429642887) (lf 1044949476249747592) (lf 1957999) (lf 1490979)) (node (lf 8412490009117514285188) (lf 132505178579145) (lf 17249018089) (lf 131956697071716)) (node (lf 132503030849681) (lf 8389402717) (lf 3211559) (lf 132503030849681))) (node (node (lf 112711552868493) (lf 97926681079912863791333380) (lf 9076870067985174806694) (lf 3506535)) (node (lf 120407194820755) (lf 7315497029) (lf 141303419363565) (lf 12215287860)) (node (lf 11879653543) (lf 14698602707) (lf 139105067049149) (lf 11879653543)) (node (lf 1387141674136010772) (lf 53332690001951) (lf 3375413) (lf 1387141674136010772)))) (node (node (node (lf 1089541) (lf 1548349) (lf 1843297) (lf 3342663)) (node (lf 12013707411) (lf 118211393167559) (lf 893035) (lf 3391869)) (node (lf 6509830175) (lf 100949364644900102929432590) (lf 2007219) (lf 14227767363)) (node (lf 15906218125) (lf 122609976533143) (lf 141303956250849) (lf 15906218125))) (node (node (lf 1543626759) (lf 105015911309471) (lf 6913040483) (lf 3490133)) (node (lf 14295670933) (lf 44535120453641) (lf 139104396091621) (lf 126453501706256)) (node (lf 1351717) (lf 62128917192781) (lf 16980549813) (lf 131955623329876)) (node (lf 26941189333009) (lf 16846119067) (lf 3547567) (lf 26941189333009))) (node (node (lf 40134926016521) (lf 1630403) (lf 1612349146651181094) (lf 3539297)) (node (lf 100615985488007) (lf 1695949) (lf 7584210991) (lf 14228414548)) (node (lf 10847144907794593103878) (lf 132506252353737) (lf 1007707) (lf 131956831289446)) (node (lf 1080961229026328744) (lf 123709890978005) (lf 3375401) (lf 1080961229026328744))) (node (node (lf 87420906365063) (lf 117111478853765) (lf 136905372803303) (lf 3342701)) (node (lf 10478020867438598586380) (lf 15906513101) (lf 9445818464107210014896) (lf 131953475846196)) (node (lf 1433773) (lf 1531274456545771588) (lf 9445872513900345131196) (lf 1433773)) (node (lf 12282290327) (lf 52232909938719) (lf 3506485) (lf 12282290327)))) (node (node (node (lf 4630814725) (lf 4094074925) (lf 1585320401457348640) (lf 3490121)) (node (lf 12013756563) (lf 118210990497927) (lf 1941739) (lf 3506557)) (node (lf 6509830161) (lf 14027448463) (lf 2056419) (lf 2031683)) (node (lf 4228243495) (lf 1108003719927611542) (lf 3162371) (lf 4228243495))) (node (node (lf 10134560903) (lf 4228358177) (lf 1603340847750594596) (lf 3424599)) (node (lf 1252017190627065862) (lf 1477224663142154248) (lf 139104396091565) (lf 109961766567966)) (node (lf 55528894308389) (lf 101553901283135817486237712) (lf 16712130791) (lf 16644751446)) (node (lf 26941055115281) (lf 6510321755) (lf 3293453) (lf 26941055115281))) (node (node (lf 13490004103) (lf 46734412161093) (lf 128108608413863) (lf 3391845)) (node (lf 1319063) (lf 1794255) (lf 132507192058063) (lf 2031779)) (node (lf 127005875298439) (lf 8855446076609906966672) (lf 1135045110511911098) (lf 16644964464)) (node (lf 12550856883) (lf 139103322218709) (lf 3506473) (lf 12550856883))) (node (node (lf 783713206245908614) (lf 125907840311429) (lf 136905372803301) (lf 3375473)) (node (lf 86441664369572614550798358) (lf 13758931085) (lf 9445818463007429755056) (lf 13423263816)) (node (lf 1532067) (lf 121510330785941) (lf 9445872510601273245884) (lf 1532067)) (node (lf 2039991) (lf 6375989279) (lf 3375425) (lf 2039991))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x162a3b1c28d071d 0xd8c1c847658aaa 0x1da6281858a8ecf 0x1dae02f80630029) (w 0x1a0432fc6990cbd 0x15fc288857a8edb 0x15fe352863a8af7 0x19343b7c6990d2d)) (q (w 0x112c28984508ee3 0x114626885888897 0xe1425b80290509 0x14d42ad85750702) (w 0x254078451386d6 0xe2c28a83828ee7 0x15d429083848707 0xd8c1bc438b8a6a))) (q (q (w 0x1dde35286a28eeb 0x159c2c587798d2a 0x1df62aa83fd0ef7 0xe6e1cd851d0741) (w 0x1a021d0c405052e 0x1dfe27385630ede 0x1e060f081df01e5 0x16322c7c5010b1d)) (q (w 0x17223c1c5b90d46 0x1e0c2ff45c98d32 0x1a9431747838482 0x163c22a47858c76) (w 0x1e1e34c86008b1f 0x192a3c4c6930c45 0x1e36351878b8d4a 0x14362dc868b0a19)))) (q (q (q (w 0x1542345c52b0aa1 0x80c376478f8a5e 0x1a8c2c547918402 0x17ca3c9c5ff0b72) (w 0x193421047958d1e 0x19b434386408f2f 0x1e6e28384408f33 0x19343cec6990c61)) (q (w 0x1e8624484468f3f 0x1e2e1c7878b0c75 0x181c329c6550ca5 0x91c3d2c4230f47) (w 0x1ea63c385f08f4f 0x91a3d5c29d073d 0x15542c342478c02 0x1ebe34786328f5b))) (q (q (w 0x18dc2da85f703d5 0x1ece203839c8f63 0xe3c3dac5030b0d 0x1ee613883808f6f) (w 0x1be23ddc5550b11 0x1b863c886e1040a 0x17fa3c8c7a50495 0x17fc12447a58d4a)) (q (w 0x2fa3dec6a30b72 0x1e540f745c18b82 0xe0a3dfc2410c06 0xd5c21947c184e2) (w 0x1f1628285868f87 0x199c3e3c6a50cfd 0x1f2e25b857a8f93 0x172a2d5c5ab0b89))))) (q (q (q (q (w 0x14d439c45c58b6a 0x192431345cb8a56 0x1f360ba82d50bd2 0x14de29b852b0df1) (w 0xc4618883150f6d 0x17ae0ba85af0bd5 0x11023dbc3690709 0x1a342e147cf8a12)) (q (w 0x1f46268858c8b87 0x1f4e16682f3059d 0x523eac6990be1 0x1c42390c6df0e42) (w 0x15ea3ebc1fd040a 0x19542fb47d9897a 0x1ec41bd47db8c6e 0x198c34386348f63))) (q (q (w 0x1a8a3eec44106f6 0x1ef42c647a58f4a 0x1f863d4824a8fbf 0x7b60f6850b06f9) (w 0xe7a3f1c6550c6d 0x128c2bd47e58a4e 0x1fa6203839a8fcf 0x162a3f5c6a50ccd)) (q (w 0x14142c547ed8aae 0x1fc62ad83b88fdf 0xdea3f9c3e10855 0x17a40ba47f58a16) (w 0x13ac3e386a28bd3 0xc8c27146a38b1a 0xea417d82e28f8f 0x1e563ca869a8fef)))) (q (q (q (w 0x159a3fcc68f0d35 0x1fee0f787958f2a 0x4fc0e387e103dd 0x1ffe1e785668ffb) (w 0x9c416882f50705 0xdac1b682e30ed6 0x133427c859a8ed7 0x9d416182e307b6)) (q (w 0x1dac1c3838504e2 0x2c400a476b84ae 0x95c3b58801816a 0x200e03380e48ed7) (w 0x16cc2aa869b0acd 0x7fc38148058be6 0x20262aa8566900f 0x202e0d981110495))) (q (q (w 0x20041c387f70709 0x20061b4839d0fef 0x1bba378c2030de1 0x1c02406c1ff0406) (w 0x15b4294480f83fe 0x374062838503c6 0x1dea06ec3691002 0x1e1c34b456d8aaa)) (q (w 0x17623c3c2450ef7 0x59c408c5f10d32 0x204e09f81c703ce 0x20562ed868f0c05) (w 0x41419083b3081d 0xa643b54817821a 0x118c22f804d0266 0x206613a844c8ed7)))))) (q (q (q (q (q (w 0x8ac1e7879503cd 0x20761f6838e9037 0x7a240fc5b90c76 0x1e2433c48218a16) (w 0x1e2611984dd05aa 0xe3c354868f0c7d 0x46c11a82489047 0x186e347861a904b)) (q (w 0x108c15f88278c9e 0x179c34685a49053 0x64c265482b8002 0x176a416c447089a) (w 0x1dc42b345db8d1e 0x1892418c425105f 0x207c31748338d1a 0x18c434c8618903f))) (q (q (w 0x1a6626184468c63 0x110241ac4c30891 0x16bc2d64837827e 0x16be0ef85288b5b) (w 0x59a41cc6550c85 0xed4294483b827e 0x159c11f8764907b 0x192c34a86a9083e)) (q (w 0x18ec31f85b90b66 0xf1c2aa8363071e 0x16e62aa8562847f 0xde231dc55b0a51) (w 0x154231fc3c9015a 0x4fc221483f8a7e 0x1e2e3c5841e8887 0x912420c7870acd)))) (q (q (q (w 0x21160f488438f52 0x13d2417c82f083d 0x13d426684fd031a 0x6940b78160831b) (w 0x92c3bd856482df 0x195430f48478446 0x5ac15f85df8bbe 0xdda15fc1c70672)) (q (w 0x1ebc34d461f84c6 0x159c28183788f5f 0x16cc2da869b0c6e 0x22dac5f30bee) (w 0xde22d2c5a70b4a 0x1a6c28585b30c66 0x169e2da856703d2 0xde22d9c52d088d))) (q (q (w 0x5a22dac363103e 0xbdc26645f382a2 0x1b0a27bc4f709fa 0x532319c3ed07e6) (w 0x17ac33e46378056 0xcb425184f88d87 0x1c1c13186fe903f 0x17862db85e09093)) (q (w 0x5d22fcc5b70bf1 0x179c0ba482b9056 0x189631282d48bcf 0x1a122b5c77b0ad5) (w 0x212e32886858d0e 0x20ea426c2630575 0x16dc344484f838e 0x18722dbc60909da))))) (q (q (q (q (w 0x27c0f1461d8d0e 0x18c6318837a813f 0x2428c3c9083d 0x16d22cfc5a10b3e) (w 0x1a1c2ee45a18792 0x8fe1f6823e8b6b 0x5ba3c5c3ed0f15 0x8c4361416f8266)) (q (w 0x161c2c581a109ba 0x214e140844c8d87 0x108c2b281b3103d 0x17fc32586950496) (w 0x215609f8168903f 0x7a442bc5050acd 0x16c42f8869710b3 0x17c614083828b63))) (q (q (w 0x1a5e19083b1081d 0x216e1b681e10a51 0x217634f85f710b1 0x213a2d0c0ad0b41) (w 0x1c3c19c884d0bbe 0x18dc223484d8dfe 0x113231bc4c3106a 0x78c002814d0506)) (q (w 0x18dc171855b0a52 0xa0c1b782e28507 0x213438342838c6e 0x164414481510c6f) (w 0x5f42a880dd0506 0x1340b0817702f6 0x4cc12b81e5040a 0x20d635285d68507)))) (q (q (q (w 0x154406e8283101d 0x1340b0817b02fa 0x4cc12b81e5040a 0x14fc15182050dc6) (w 0x7fc406846108be 0x88411a87a681bb 0x22c08881250d7a 0xce402880570d62)) (q (w 0x71c1f686ff057e 0xc64144870f0e06 0x164427e4283864a 0x58437181a50506) (w 0x117c0998151040a 0xc640ff880d08c6 0x13412b80dd0556 0x7fc14e870281bb))) (q (q (w 0xa0c2d087008507 0x5bc0bb876b0512 0x4cc0b0841702fa 0x14fc2a88205009a) (w 0x20340ff80dd08be 0x3cc050852881bb 0x7fc06e871282df 0x7fc295871281bb)) (q (w 0x2b42d340dd81ba 0x1dae42181e68507 0xa0a2b1c4a50ac5 0x155406e83c70456) (w 0x157c0b7428381ba 0x5bc1db883c82df 0x6ac087809f02df 0x1af40bd817d035a))))))) (q (q (q (q (q (q (w 0x134099820502c2 0x2004380409f83ca 0x1fdc380410f8266 0x4cc087840f075e) (w 0xc8420b804d04ae 0x157e1028160821f 0x7fc04f810f02fa 0x1184026853f0266)) (q (w 0xa0c06e854d0ac2 0x43e1b4839c813f 0x30408581e302dd 0x5ec0d681ab0d7a) (w 0x7fc10280df02c2 0x42e0f285610266 0x5be10982110a51 0x1184026853f0215))) (q (q (w 0x42e04f854d01ba 0x78c102817b02c1 0xebc06480c10a52 0xc8434b840f0826) (w 0x6ae0268133072e 0x5f436480c90abd 0x4cc04f81ab0216 0x105c230804d0a7e)) (q (w 0x207a04fc54d03ca 0x8d408d858b0eee 0x158420b859b0446 0x118c22f83f30aaa) (w 0x92a04fc09f01ba 0x1a1c34e410b838a 0x213c28285dd0aca 0x6ae25282231026)))) (q (q (q (w 0x157a04fc09f1019 0x1cda0f1c04d0266 0x14b427b872f0356 0x15840a885510de2) (w 0x6ae3c786e70f1e 0xa7437186370ddd 0x14b427b823f100e 0xa240a885510406)) (q (w 0x6940ac81ab0ac2 0x7fc0f1817702fa 0x14fc22f8463013e 0x101c216409f81ba) (w 0x56612e838281bb 0x162a0bec369070d 0x169a0d2c3fd046a 0x10fa0d5c22b07a6))) (q (q (w 0x8460f581e38a12 0xf4c3ba87af0acd 0x22a109c22b015a 0x13442c3423f80f2) (w 0xe5e34786a88507 0xe621d7c7f90cc1 0x1c82209c36f0802 0x1e141bc445f81aa)) (q (w 0x195433744618ece 0x1f32231c64308b6 0x116227bc4d909b6 0x19fc275455f8a0e) (w 0x17763b684e88b4f 0x7b231bc4d108a9 0x7b6056822b07a6 0x118e2688463071d))))) (q (q (q (q (w 0x10ca321c50108a9 0xe9a32ac3e1069a 0x1a3c330466f81d2 0x15a41d7843e8cc3) (w 0x171a09dc4af0276 0x19bc07c86470d4a 0x19aa074c36501d2 0x1a1c3364397872e)) (q (w 0x12be1a38430875f 0x10c22b4c4070861 0x199a2e3c347080a 0x12942b24667906a) (w 0x133c144846e8cdb 0x17d40f6466f82a2 0x1a1c33141ed8c6a 0x1a1e05a83848cc7))) (q (q (w 0x15da34bc28908d5 0x1344398469d896e 0x10c23546c98e6e 0x1cbe05b83868de3) (w 0x1ca3b6c33d0581 0x16b40004785860a 0x1e9e200839a8b5b 0x159a3bec2350ef9)) (q (w 0x13443c147af87a6 0x1fde21b84568f07 0xaf23fcc1c70f05 0x8d43c146318c62) (w 0x71435c480187fa 0xf4c3be46b9838e 0x182c30448138452 0xa3421b84588c13)))) (q (q (q (w 0xd5c23c82ce903f 0x19ae347866a906b 0x1192347c3df0709 0xd8c230483d8876) (w 0x210e2aa821288c3 0x69241ac2a11069 0x20cc307484d8aaa 0x1ef2307c26f05aa)) (q (w 0x113a3dec84d046a 0x138a419c5750a3e 0x95c15844e38942 0xaa612b82a88563) (w 0xaaa156c2570559 0x9641b942ab84ae 0xa1e12a828686e7 0x582142c2550509))) (q (q (w 0x4cc0b141618266 0x58e12b82ae8267 0x1322157c4a109c1 0x127c26544c9893e) (w 0x127e24f84cc8997 0x5320a7c131029d 0x12843e341318262 0x12862a0878e829b)) (q (w 0x12ca25ac4970969 0x125c25844b3892e 0x4b609681568963 0xa520abc24d04dd) (w 0x934136426f849e 0xa5624c84dc84db 0x206221cc49b0871 0x14e442944cd8a72)))))) (q (q (q (q (q (w 0x138629e872e89bb 0x6aa397c5331065 0xb8428941ab815a 0xc461fd831085c3) (w 0x13da074c3f701d1 0x16a400043f78932 0x62d1800089ef 0x5d2289c5e302e9)) (q (w 0x17b40d141758bca 0x82e2fd820a8347 0xb522d1c62105a9 0x189c16a45a98c46) (w 0xb5631482d48bc7 0xe9a18bc62b062d 0x196421c43a78c8e 0x10e632d84388bcb))) (q (q (w 0x68a2e6c6a50b99 0x1a9418b41a38d4a 0xe9e35283a6862f 0x144a105c60b0415) (w 0x1a442d145138d22 0x634980008b47 0x16a20bac69302e9 0x1a342e845a98d26)) (q (w 0x17b634686148ba3 0x16f22f2c68d0bc9 0x19242df45bd8c92 0x13de32484f68b7f) (w 0x17522f1c6490bc5 0xb7400a45d58bfa 0x96612c801485bb 0x5212ac2550029)))) (q (q (q (w 0x96c00a425784ae 0xb6616c801484b7 0x522fdc7150029 0x1c7400a45fd8e32) (w 0x5637e80148c17 0xb8a009c01305c5 0x2417146158da6 0x3e00782e28013)) (q (w 0x96a171c6db0c29 0x4bc21c4135826a 0x4be09785e484b7 0x17f221cc6d50bf5) (w 0x1b6430545e58dae 0x5636880148bf7 0x842170c2db05c1 0x1f3c0f34211827e))) (q (q (w 0x17c41a45fd827e 0xdb413b82588c17 0x14d41ef83850706 0x7740ed882a8c2b) (w 0x7bc0f4813d0c43 0x1f5432f85fc8c47 0x3c00987208bfb 0xb42313c75d0012)) (q (w 0x18a6240835704f2 0x92c315c5b10c01 0x191e056822107a6 0x30e06680c30e41) (w 0x19840f1c1e303cd 0x1594350869b0bf2 0x15e2324c13f094a 0x14840cac4c9032a))))) (q (q (q (q (w 0x14d41c2838305fa 0x1f3232cc3df0716 0x110424b818505de 0xa3c2d242ef887e) (w 0x196e1c8839506ce 0x10aa0cac1950ae9 0x198c21f468d868e 0x19240f385010bea)) (q (w 0x79a348c4a5027e 0x9741c446938fc2 0x192428286908d4b 0x1a4619c82c08c93) (w 0x1f543ce87f503d1 0x54c0aa882a8da7 0x1b5e1f487ec8dab 0x1b66199833705a9))) (q (q (w 0x13a236dc1c70495 0x12d237ec4970932 0x107a25ac5e30cea 0xeec3f3471587d2) (w 0x1c7603b82548e33 0xb2a38ac3bf0e29 0xf8c3dc47c78536 0x103420586268f9f)) (q (w 0x152406c839d0fc3 0x18da3f6c3690f9e 0x15543364637886e 0x1fd6206839a8cdb) (w 0x117a2dcc4a50b71 0x6742c4445f81b6 0x19cc259419b8336 0x20660c284970b46)))) (q (q (q (w 0xcfe19f85a30c59 0x168e2a2829d0731 0x1842259c1850965 0x93400e826d0b5a) (w 0x184624d843e84db 0x1fda316c03b08b1 0x18b20cec19d0332 0x74220462d8072)) (q (w 0x20ae1978624803b 0x125c25985eb0ced 0x127424c85868967 0x8c42ac858a893b) (w 0x18b621b862c8cef 0x161a419c4a30ae9 0x20d61f88423061a 0x1eaa308c4970c21))) (q (q (w 0x3640fc485386d2 0xa241f3839a90bf 0x19ee33d829490c3 0x95a2acc5590b11) (w 0x19d425848638026 0x19f414a46758bc6 0x6d40de85e88cfb 0x2400785fa90cb)) (q (w 0xb022fdc73d0026 0x20ba39ec423104e 0x117c1ce48278452 0x1824122445f8a92) (w 0x21a63c9824490cf 0x1f322f9c5f303f1 0xda42d146778cee 0x11e414e82ce8b47)))))))) (q (q (q (q (q (q (q (w 0xd0c1a7862690d7 0xe1c17d828490db 0x1e1c404486f870a 0xbec00482848f0f) (w 0x2102438c385070e 0x178a420c3cf0452 0x1892439c3f107d2 0x90243ac3f107d2)) (q (w 0x1e8c20f4815902a 0xa5c14f886290ef 0x21e6425842090c7 0x89c256856b0495) (w 0x15ae14e839a844f 0x21ee3e982870599 0x11ac23281af02c1 0xb3c3e9835e82c3))) (q (q (w 0x6bc18d82ce835f 0xb3c01182c8835f 0x21f614382c886bf 0x21fe11a83f30fbd) (w 0xde2059c0b3070d 0x194c20f48818f3e 0x221601f82ca9107 0x222443c37104b1)) (q (w 0x1d9203cc1cf00f2 0xc7415740898f1a 0x6760ce8248863b 0x9ba3c6c2fd0509) (w 0xbcc3134889807a 0x159611185649117 0x21420a7c275029d 0xd0421848518242)))) (q (q (q (w 0x202447c409111b 0x100c08481070362 0x14bc1c341b185be 0x224e2ca85749123) (w 0x15d244ac3df0705 0x1f8c1be4897896e 0x1ece06587b29133 0x112a378c0410de1)) (q (w 0x1dc4210489b8972 0x2276068839c8ee3 0x15b61e7822b0ad9 0xab244fc05f04b1) (w 0x228e1ce88a18642 0x229611a83f30fa1 0x229e212864b0eee 0x55a0a7c277029d))) (q (q (w 0x1d8a0abc59f0c1a 0x27c233455f8abe 0x10ec224409f88ca 0x18361b4839e88cf) (w 0xe520a7c14f0705 0x10ec04f48a9851a 0xc5a455c53f08e6 0x15fc26a828b0622)) (q (w 0x1e6422a43118eee 0x22b61b48380862f 0x15ea457c2750701 0xd5c27f48b187be) (w 0x22d606d860c9167 0x192245bc437087d 0x14bc34348b98446 0x168612785a09177))))) (q (q (q (q (w 0x214245ec127085d 0x1f6c0f4485187da 0xeb41d9842e917f 0x230e1ab842a9183) (w 0x432462c32d0859 0x231e218831f863e 0xe7a464c0ad03d1 0x64c09848cb8a8a)) (q (w 0x944056837a919b 0x15143d548cf849a 0x234614083888f57 0x21f2469c275070d) (w 0x14d4347487d86be 0x235e304824a91ab 0x199246cc3490861 0xc841cf48db8bf2))) (q (q (w 0x15041ce48dd873a 0x200e092880291bf 0x143628685ef03d1 0x20fa470c3e30f6d) (w 0x17640b648e388f6 0x238629588e091cb 0xe1a347c52b0d1d 0x1542473c38505f6)) (q (w 0x20fa474c53f08ee 0xf741c148eb88e6 0xe64025839c91db 0xa96152839a91df) (w 0x23c62a0836911dd 0x11940ae8327055d 0xdbc007415d88d6 0x1f4c1cf839b0636)))) (q (q (q (w 0x1040248541059e 0x15042cb8550859f 0xe6c28a815d11e7 0xa9c2358049073e) (w 0x1241cf415d8a82 0x23de263813091eb 0x225428e84450aa1 0x14e4469438b8716)) (q (w 0x1f3e29a87ce888b 0xedc07948d386d2 0xa8416643b78aba 0x225e299889691f3) (w 0x23ee28c852111dd 0x2dc47ec2750705 0xa9606782a491ff 0x132a314c0630c51))) (q (q (w 0xf641dc4901832e 0x24161b684449207 0x1fc2483c4090859 0x14cc34e47f18802) (w 0x22fe45f837a8d3b 0xbdc1c085210ae9 0xb2a484c53505e6 0x49c20a490b80c6)) (q (w 0x72c19e84ea921b 0x6ae2aa81aa867b 0x1eaa487c1c709d5 0xb3c235491186e2) (w 0x11ec14e854102c2 0x112a489c43b059f 0x5942484915826e 0x24660908244922f)))))) (q (q (q (q (q (w 0xe6c02f831b0595 0xab41cc491b819e 0x247e1b7839c923b 0x149422688cd088d) (w 0xd5c16849218a2a 0x241605889049247 0x249637d81ff0e3d 0x174a493c54903f1)) (q (w 0x14d41c045bd8b7a 0xfbc1c745d387be 0x43a494c251049e 0x644098492b8a92) (w 0xd7c17e8286925b 0x4c2f242878592 0x179639a800f0012 0xe6c1ce82a7110d))) (q (q (w 0x151442947358a8a 0x16be2a385ae90a7 0x1fc2443c02b0261 0x3ca3f8c3d906de) (w 0xd3400740f3841e 0x18840f4492f8682 0x3ce07981068c43 0x1ffe2aa822b0ffd)) (q (w 0x1ee2498c0d10735 0x7fc36747b987ba 0x24ce08880e48d9f 0x209a441c8830bed) (w 0x3441cf4827879e 0x24de1318440926b 0x10fa49cc1150489 0x4ac045493b8946)))) (q (q (q (w 0x1ed41c8493d86b6 0x15541f685868f6b 0x25062fc81e6927f 0x10723f3c2170fcd) (w 0x1b3c36e494387da 0x1b7629083888d9f 0x10ca0acc0a502b1 0x140c40e49458636)) (q (w 0xde2185c8350616 0x202c21949478fb6 0x8840f7480b9166 0x244606289109293) (w 0x252e095835b0861 0xa0a4a6c36911a9 0x94c12d494f872e 0x4be129812e84b7))) (q (q (w 0x1eda129c3051201 0xda446f47b78a5e 0x27e29f809e91bf 0x2422457c539115d) (w 0x152445a490185ea 0xb861ed82e0916b 0x12d23f6c5350fd9 0x48442044b5892e)) (q (w 0x21fe08d887e9083 0xc42113c1c3044d 0x146c236431187f6 0xcc4188446988d2) (w 0xb34014887a8623 0x11b621b88368053 0x7ba0abc6cf02ad 0xeec10b83790fb6))))) (q (q (q (q (w 0x15ea3edc5750aee 0x236c220487b85fa 0xa3422a490983d6 0x2e24a9c43712a3) (w 0x10ba05cc00b0006 0xfd42c34945928a 0x4a408349558aae 0xfd41fd87cc92af)) (q (w 0x13142ba49598d9e 0xba420f495b832a 0x164434542e98846 0x1b3c361468b8a82) (w 0xfde36783f68d87 0x1b52311c6cf0c45 0x1b3c17746d58d9e 0x167e367859e85df))) (q (q (w 0x16b2000c6cf0001 0x1b3c2d245ad8d9e 0x13de36784f68b4b 0x17aa2f4c6cf0bd1) (w 0x1b3c2f345eb8d9e 0x144e36785128bcf 0x196a0bac6cf02e9 0x1b3c33b465b8d9e)) (q (w 0x1f3636787cc8cef 0x9b2432c6cf10c9 0x1b3c259426d8d9e 0x188636786208967) (w 0xfcc3f7811b1089 0xdc2d646cf846a 0x3d405380ff0202 0xdc080495d8156)))) (q (q (q (w 0x257416a403781fe 0x107c21182e9061a 0x194c2ff85cd0932 0x91438f80ff8c0e) (w 0xfcc36b858d0236 0x1f32186c6cf046a 0x1eda0e0c33f0382 0x107c38d87170776)) (q (w 0x1e743298929119e 0x180430380ff0afe 0x29418682450bfe 0x163408d86d70d9e) (w 0x13e207fc3f3046a 0x219c356430d89c6 0x46c11a80ff0d9f 0x64c0c384f881ff))) (q (q (w 0x167e2cf85ba89f3 0x16322ddc33909d5 0x16b416a46d787da 0x152406a839c8b5b) (w 0xbec43d471b86e2 0x21ee09f81ea90cf 0x1702467c0d11255 0x5ec11640018002)) (q (w 0x2b442c417b82ee 0x17063b787d507a6 0x16b242cc2211191 0x2d41c148c984be) (w 0x13442dd492984ee 0x25762aa84509257 0x16243b283f907ed 0x258614682ba92bf))))))) (q (q (q (q (q (q (w 0x111a408c81102d9 0x1eca443c449110e 0xda42e9496386d2 0x14d41b4868692cb) (w 0x87c2f5496787be 0x1da43b149698432 0x17fc4b5c57f0eee 0x1ea63d4824292db)) (q (w 0x25be0ed81dd0da9 0x11b248ec8ef1239 0xa342af497184c6 0x167e2cf80588abf) (w 0x23d24b9c0cb0735 0x1fac2af48f5809a 0x199c3fb455f8afe 0x7fc38646679076))) (q (q (w 0x1fde09b81ee8e1b 0x250a4bac28d0c6d 0x1f244a849438672 0x21de43b824a92ef) (w 0x25e609f82210d25 0x25ee25484a70f99 0x2542411c8230505 0x1aa4283866b8cd6)) (q (w 0xa3426882831046 0x25f609f81e69047 0x25764ae87a50485 0xdea4bfc0470559) (w 0x4dc227498184c6 0x26160ed81e69307 0x261e1f884d90b0d 0x1162289c5130ce5)))) (q (q (q (w 0x13dc43246738daa 0x1566118855889ef 0x173a4c4c5550505 0x8c42f4417582ea) (w 0x190c22845cf8466 0x7bc09c86229317 0x1c36386875c931b 0x1344141850108ad)) (q (w 0x67c0d084568ebb 0x187c131879a833f 0x2164285863e8c3f 0x263e02381068f37) (w 0x1e6e2fc879d0f35 0x1eb2057c0af0b49 0x26461fd838f061e 0x5a40b681990259))) (q (q (w 0xf601e81689327 0x12724cac13f1291 0x50c0f749978eee 0x16543e14999843e) (w 0x11e41ab82c89337 0x12dc24084fe933b 0xa440a987cc933f 0x49c09586ae9343)) (q (w 0x6de0db85e68d5f 0x268e09c821f03dd 0x16324d2c18502d9 0x1dc02749a789ae) (w 0x6de0df81b69353 0x6dc0cc859f02d1 0x66649285a50bce 0x59a0dbc21d1309))))) (q (q (q (q (w 0x59e49286d50332 0xa3416a85d50259 0xbb40ab41998516 0xf20abc37906f6) (w 0xc40b44035806a 0xc601a83930072 0xd622780251259 0xaf201ec1db02cd)) (q (w 0x111a0b3c28f00a6 0x11c422341698a3e 0x8762628130837f 0x6020dfc43b037d) (w 0x1c3441641818e1a 0x636386818c857b 0x3a004c70d0011 0x1c34009400f8e1a))) (q (q (w 0x167e38688708027 0xb3a2eac70d10c5 0x1c3448942cf8e1a 0x1c36386892e905b) (w 0x24649280910001 0x52431c1c709d9 0x1c34438c0090026 0x1a424689229227)) (q (w 0x24be34284e8925b 0x31c03e80f30219 0x159c28281e680fb 0x8e411b8180930b) (w 0x7e00f8156846f 0x55e10f814303cd 0x2322438c00f10e1 0x135c2c4426584ca)))) (q (q (q (w 0x254428084509193 0x66e0cd82429357 0x1b32425c84b09d5 0xf2444049ad846a) (w 0x189a428c36310a2 0x10ca440c34906a6 0x102431349af86b6 0x6c607781b09363)) (q (w 0x190a4d9c595112d 0x30400a464389a2 0x10cc486842a8183 0x15d416b82db05ee) (w 0x1e7c4a1490d832a 0x1e663cc89528f3f 0x1b824a1c04b131d 0x1aac2c746e182ca))) (q (q (w 0xe3c3208839075e 0xebe14883fb09b2 0x163e25c82730895 0xac20cdc2330335) (w 0x190616682d10632 0x1aa2234c4cf08d1 0x146c226466b8cd6 0x31c06046a98a1e)) (q (w 0x31e3cc87628183 0x12c2355c0ad10a1 0x140418b44b18a26 0xc5e411828d0ec6) (w 0x7e2280c4d107da 0xd4421942398472 0x1e66334881e8a27 0x16b614982910b59)))))) (q (q (q (q (q (w 0x1d22234c28908d1 0x16dc121481f8d56 0xf641f086269073 0x223c1ec862690a3) (w 0x254e3948655085e 0x19563a486550e51 0x263e44784030c4d 0x254e3a4812712a5)) (q (w 0x263a4dac2350fa1 0x49c39489530caa 0x251c42c46558e92 0x7ba4a3c3bb015a) (w 0x1f543ce86d3003e 0x254e1258601003f 0x130c13981690ae9 0x7fc38441698a66))) (q (q (w 0xc5e2688316931f 0x1ec609f82630f61 0xaaa4dbc47b0aa1 0x238c37f42ab808e) (w 0x15c3b649b98e12 0xd8c3cf83788edb 0x1c1c23f870e8f3f 0x1ec428487dc9377)) (q (w 0x244a3d8c13f04c6 0x10bc218888f07b2 0x17e433182109227 0x8424dec6390c6a) (w 0x15ec2fc865f0946 0xe441dd86450c7a 0xde24dfc36308c2 0x17e40f749bd937a)))) (q (q (q (w 0x26fc3b382170c8a 0x1f9c10849bf827e 0x12142a847e783de 0x100c46089029383) (w 0x240e0c781309183 0x1ec227ec4df09f9 0x87422649c3815a 0x1c8210ec533088e)) (q (w 0x12423549c580be 0x1fac3bb875c8093 0x271e3eb86ec8ebb 0x197c1bc87190421) (w 0x1e02108c7d50f3a 0x1c6608681050806 0x267a4e4c5330ea1 0x17e43fb499f86ae))) (q (q (w 0x231e20488c68fef 0x13f234cc2730d31 0xa2414344fd8686 0x6cc31e84ff071e) (w 0x2b411087bf0422 0x1b341fe8115046a 0x1d2432a813f06ae 0xd8c1ba883f0df2)) (q (w 0x272e35586f8850f 0x2522143c28711c6 0x25261bc86390bf2 0x20fc39449cd8776) (w 0x1ca2143c287139f 0x1d424e8c47708f2 0x274414389d391c6 0x27564e8883e850f))))) (q (q (q (q (w 0x1aec04180671279 0x1efc0d981c509fa 0x5ec11a80ad022a 0x1d2432a860b0d9a) (w 0x20e37c821713a2 0x20a11fc1cf047d 0x275437c813f0d56 0x27444e7828713a6)) (q (w 0xa1e03189c48107 0x165427ec81f0df1 0x14da041c0830b22 0xa244ce49c58d56) (w 0xdec1fe825d071e 0x19542bf87e30d9a 0x8840f785ef0bee 0xd8c4e28749015a))) (q (q (w 0x14ac3948537027e 0x207e2ca881e933b 0x14ac29b8751133a 0x2b44de40838106) (w 0x15dc2bc84a30776 0x146438385910a56 0x7fc37f848b0aa2 0x20342c8852b06c6)) (q (w 0x128c33188b68a6f 0x4fc0f787db0bea 0xd8c38480ad133b 0x122c2a885190e0e) (w 0x14ac04181ff0dfe 0x14de29b82170b22 0x1fba4dec29308b1 0x271612287a58f4a)))) (q (q (q (w 0x3a229bc5371019 0x2f42d683c10aae 0x88408a89bf071e 0x9a432a86cd07fa) (w 0x8443ee863d04d6 0x4fc38f875b06c6 0x2f635580ad086e 0x8d435d81c50f7d)) (q (w 0x266c36681110256 0x1f8c1bc83bb0caa 0x1ca41b181ef0bee 0x1aac3a48217027e) (w 0x20c3ac881f017a 0x2b429b86f90ea2 0x1122041c5370df2 0x146c34e8887031e))) (q (q (w 0x164425b85330a32 0x2f623f855108fe 0x3a604185330b22 0x61e44381870891) (w 0x624193894b03a9 0x147c21d869d09c6 0xd5c27a81a9030e 0x12dc2998749133e)) (q (w 0x3a44e587290902 0x3a437c881f0106 0x3a62a186e28107 0x122c2c8852b0aa2) (w 0x20e04186ed0dca 0x162c2c3823107ed 0xfde1b189c2830f 0x14de0ff87070106))))))))) (q (q (q (q (q (q (q (q (w 0x14dc40fc1ff0ddd 0x2f62c8852b017a 0x2f429bc1ff0dc5 0x254227ec4fd017b) (w 0x59c3ac862309b6 0x113c224825d08e2 0x18744d181ef026e 0x18bc31a85f90fd6)) (q (w 0x2b411083790c72 0x147c1dd89470a12 0x1d6c1b1869d0f96 0x1d4425b85330e3e) (w 0x119a0b3c59507ee 0xa34339446788e2 0x4f43f584670eb2 0x1f6c31781370272))) (q (q (w 0xde428481dd03b6 0xd8c1dd89470ade 0x12dc299871f0eb6 0x59c2ca83f70ea2) (w 0x18c402a86d48a3f 0x14240ee81db08b2 0x1b4c45f828d0cd2 0x1cbc233825d0eb2)) (q (w 0x15741168183031e 0x1d6c1b1851f112e 0x1d4425b85330e3e 0x59c10b859507ee) (w 0x1bb427e86f9015a 0x10e2041c083017a 0x24009800f11c6 0x59e0ff870e817b)))) (q (q (q (w 0x25221fbc68109d1 0x7fc382443986c6 0x4fc21c83c908b3 0x10e435587428873) (w 0x128c1fb4439815a 0x16b2108c57b0422 0x77431b89550c22 0x14343f587770cc6)) (q (w 0x7bc2a985ef0bea 0x9a41088217133a 0x13443ee824d04d6 0x71c09f8363086e) (w 0xd4c20180bc8423 0x1acc4a2842f0866 0x44408a811d0d7e 0x4fc11087fd139a))) (q (q (w 0x14fc4db87270e46 0x4fc4a440bd8a56 0x10cc1ac86b684d3 0x8843fe8111023a) (w 0x9a41dd82110e4a 0x846295836302ce 0x844134c1ff0e0d 0x10e40418363017a)) (q (w 0x8462ee88b6817b 0x2f629b80ad0179 0x23404381a703ad 0x7ac0ee803c811b) (w 0x116201ec5d70bde 0x75e2c981a78d56 0x18f401840bd817a 0x180412140318bb2))))) (q (q (q (q (w 0x1ba21fbc5fd03d7 0x24543ed44398d56 0x5a60b484c305f6 0x92c12686d30c01) (w 0x5e411d42fb92a6 0x13f611986228477 0x21c228fc68510c5 0x1c1435e88c71182)) (q (w 0x1d9c11782350176 0x180431e81110486 0x7e1b1801f05f6 0xa4e0aa829308c5) (w 0x2ec49942fb931e 0x1d9c1258021004e 0x15fc30086a9043a 0x22fc2f787d504ba))) (q (q (w 0xbec00f81dd03d2 0x147428d8167038e 0x150c1b1851902d2 0x12142a8883f0442) (w 0x10f435589250a56 0x1af40938912803f 0x7c1f383fd0e0a 0x154428c854302d2)) (q (w 0x1aac2958363090a 0x860ff86fe803f 0x7e04180bd003e 0x7c37280e91381) (w 0x1af200fc0bd0a56 0x2b400f40bd846a 0x13a417584b4803f 0x22ac38440e9921e)))) (q (q (q (w 0x7a0b4c4cf09a2 0x268a00fc81f03ae 0xbdc0ca41d78bf2 0xbee284885885d7) (w 0x1f32175c2eb0ae9 0x17e4188843d9346 0x1a144d180e888c7 0x71c31c86350bf2)) (q (w 0x8e60ad823881d3 0x1ec429588eb04d1 0x161412144e986c6 0x71c31c80e90c12) (w 0x1bf44bb87548adf 0x113a2c2c4990936 0x2554074418f831e 0x1ddc188898f09a2))) (q (q (w 0xd8c3d885610c5e 0x22f435e45ad924a 0x263c18b83e707fa 0x1c3c2d687750776) (w 0xd8c0d384e903fe 0x1d1a0d3c537015a 0x13a60d385930d56 0x19fc118823308c5)) (q (w 0x71c2dd86a30d12 0x20e2231c33907da 0x9a22d6c4b50b9e 0x19fa2eec3630f62) (w 0x71c2dd8463132e 0x22ac2ee446387da 0xf141de8463099e 0x16b21dec5a10f3e)))))) (q (q (q (q (q (w 0xef44c743c58bc6 0x1a221dec3630a02 0x71c27583c503ae 0x164c1de845883af) (w 0xc4426a85a6877b 0x2b41de43118662 0x164c21c81a709d2 0x177c34841a7834e)) (q (w 0x7c0d3881e8663 0x16f4096401f8106 0x90c135823300b2 0xc4427816d06f6) (w 0x1f542da87e30c02 0x7bc08e85f50bee 0x114c1b182210ffa 0x1d7c37681c7027e))) (q (q (w 0xc600f86f90106 0xaba02cc7a903dd 0x11ac0ad831d120e 0x1be20adc54708ca) (w 0x18e20d3c01f0442 0x15c41bc84490fee 0x1132157c5330776 0x18c13c80e5004e)) (q (w 0x4c201842c84f3 0x87439082730586 0x56c150829904f2 0x11d421d85330192) (w 0x19541578711024e 0x1aac3a48363034e 0x11d421d80830df2 0x7c39480310ea2)))) (q (q (q (w 0x56e3d288448063 0x8d411081150486 0x71c01886cd07fa 0x20c37c86ed0ebe) (w 0x15644d04031803e 0x1fac3bb863712aa 0x12a4253826b007a 0x199c10887dd02aa)) (q (w 0x1d6c1b1813f086e 0x1bb437c81c70e3e 0x1d7c018875909a2 0x3a201ec083003e) (w 0x1ddc1c789550522 0x9ae268862f0afe 0xebc02c813d0c1d 0xb2c03386ba84f3))) (q (q (w 0x92c144832d023a 0x1a14300838f121e 0x17bc2fa87d50afe 0xf0413c8233131a) (w 0xdec1bc825d05da 0x15841b1829304d6 0x1ca40e3871f0eb6 0x23140eb426b89a2)) (q (w 0xdec1bc82ed0776 0xfd436680e9024e 0x9ac1f383fd07f6 0x1d64268803d0442) (w 0xd8c35587490062 0x1bb438f875b0ac2 0x20c00f875f0df2 0xc600f86f9015a))))) (q (q (q (q (w 0xdca01ec5470471 0x7a2050c0a1076a 0x18043bb87d50fde 0x422074c2430bfe) (w 0x189c29484090142 0x251c1ec83e103b2 0x8e61b1838d06ea 0x77c2d780a10429)) (q (w 0xe3c15a8862842b 0x17bc2fa857f0d0a 0xf40ec8859117e 0x128c26282150302) (w 0xd8c1c683750afa 0x1b4a10ac43b0a66 0x5ac18385d904ba 0x2640728051010a))) (q (q (w 0x189c1b984c306a6 0x41420484030102 0x2840a8815f0212 0x14cc1ba852903f2) (w 0x49c06485470876 0x974262818e8103 0x7640ef88bf045a 0x8e410a817b0102)) (q (w 0x10ec29986df071a 0x151c1b187b10ea2 0x1b3409380c9045e 0x1d7c0e380e9046a) (w 0xc40d386ab0e92 0x7c04186f90dda 0x1784029816a8103 0x1dd42308639017e)))) (q (q (q (w 0xf041e885e2810b 0x4bc28681dd010a 0x60c2e785e70b56 0xf40fc818102a2) (w 0x20429185530aba 0x8d411986cd0192 0x1d6c074822f0462 0xd8c3d886df0e3e)) (q (w 0x71c2a384530622 0x1bb4041875f034e 0x20600f80310df2 0x8dc02c84c51305) (w 0x7aa042c533045e 0x216428687d50b06 0x175c26b81a28133 0x60c0b585cf12b2))) (q (q (w 0x9940c0815100a6 0x7740ed803d03f2 0x28404c816f03b2 0x214086810900ea) (w 0x97412f85e304b6 0x15bc064812706f6 0xf9c1fe83f50d9a 0xe341ba85470102)) (q (w 0x1b7c38f875b0ac2 0x1d7c0e383110a66 0x1ec43a8843b08a6 0x69c355874906c6) (w 0x20c37c86ed0062 0x12d4497403d803e 0x16412181390c0a 0x20444d14059838e))))))) (q (q (q (q (q (q (w 0xae402c85cf0272 0xdec12f85e303ae 0x134418b83f50ade 0x69c388803d0eb2) (w 0x15841b187b10622 0x71c37c871f0eb6 0x7c3af86ed0062 0x16c39040318106)) (q (w 0x1be40568030807b 0x3240604059803e 0x206240858e80eb 0x2702041c52d11d5) (w 0x61425940858a5a 0x649280008133 0x1f2050c00b0361 0x125c4bd407d8016))) (q (q (w 0x4be14781988183 0x17020b5c49d0d85 0xb7c03e416f8456 0x4be127812e80fb) (w 0x616295859311c5 0x7a0c7c1e51019 0x49c447401f8406 0x68e102801e8333)) (q (w 0x69e2ad83d91219 0xc20d8c4031361 0x7ec38840318fae 0xc601881a303af) (w 0x9120d1c02f0e41 0x17f42ec415b82b6 0x7ae198816c83bf 0x16210ac0ad0ddd)))) (q (q (q (w 0x23a200fc01f03ae 0x2b401840598b22 0x1e2200fc01f0dc2 0x12743b48587106a) (w 0x140c32b86ad05d2 0x197c3f3403184a2 0x188211cc13f0faa 0x5164cc81ef028a)) (q (w 0x93e3a881850e85 0x4b212dc5930f1d 0x156c0ca412d8066 0x15c4013814e84bf) (w 0x15442d9821d0326 0x22520a7c275099a 0x9d4266821d004e 0x10b210ec43b08ea))) (q (q (w 0x212c21142658692 0x9e62ad885a84d7 0x17a202ec05d1351 0xc2c21142918b7e) (w 0x57c150805c8527 0x102403d810c80bb 0xbb63c08104855f 0x1ec086831b0115)) (q (w 0x130c13d844e8617 0x8840ad431b8a6a 0xf6c1f18626863b 0xdce1dd88828663) (w 0x78a1bdc52703f1 0x7140b641e3827e 0x3c0098254875f 0xed6140827b05c6))))) (q (q (q (q (w 0x1ed432d830f0cf5 0x6843b4430f872a 0xc3e18787b50722 0xef62c980830cb1) (w 0xc3a1c9c6970725 0xef2187c57f0eee 0x20aa1dec52b00b2 0xf1617484230e2a)) (q (w 0x14c1ca8039057d 0x71c3c842bf851e 0x13f407443f58672 0x1dc38c43fb9346) (w 0x174c21d82848873 0xedc0fa836b0a52 0x255c08683531102 0xf7c2a38535085a))) (q (q (w 0xdea0fac72100ee 0xbfc0378381046e 0x7d40d88353010e 0x1b3435d807700b6) (w 0x14d40888115023a 0x30c36f83df0a8e 0x2d4058872102be 0x10b40fa835c876f)) (q (w 0xff4366812700fa 0x1c8406183df07ce 0xc6c1fd80b50162 0x1f5421d81ef026e) (w 0x92c3fe86010ea2 0x1bb401781c7076e 0xacc492875b0e42 0x2c405a822103fa)))) (q (q (q (w 0x1aea0fac75f014a 0x45408e86cd00ba 0x1ca410e824f0ffa 0x1d7c06187210dda) (w 0x1d240fa822103fa 0x17605280b1016a 0xcb41da83270859 0x10c160849508de)) (q (w 0x57c07280510de2 0x9741598547019a 0x7dc1c941f58706 0x2ee2a380e50176) (w 0x1db40fa812b0d75 0x8bc12186030c36 0x30c390815f03f2 0x71c1c1825d0a8e))) (q (q (w 0x2ea0fac75f0dda 0x18f411a876d0d5e 0x1d442fe83f70c32 0x7d41408023092a) (w 0x7f43af86ed038e 0xdb41b5825d0442 0xe0c29383610a4a 0xacc29a83df070a)) (q (w 0x13a011c05d0e92 0x57c237800f0652 0xa84138805f019a 0xdac36f87290c2a) (w 0x151c46a88950a4a 0x1be43a4802300ba 0x13e03b80868047 0x174a011c0230e21)))))) (q (q (q (q (q (w 0x4c171825904aa 0xb841a8800f0012 0xf7c3e18433128a 0x25f43a8405d8b2a) (w 0x154c0fe89b30dda 0x1f540d287ef0e22 0x9142ff86010eee 0x1b3411a83fd0442)) (q (w 0x174093811107be 0x29435240238046 0x2ee29a82390bfa 0x3362fe815903dd) (w 0x1d220acc5eb0cf9 0x174a011c6f90046 0x240429081f5850a 0x38c2398433121a))) (q (q (w 0xf7c2c98185016a 0x16429f83bd04b6 0x8c22c81f78a6a 0x14cc2334023871a) (w 0x7c0118738843b 0xa163d4897c849f 0x7c011880f049d 0x7bc0ee826c849f)) (q (w 0x12fc0c484fa83bb 0x22ec3c6838084db 0x2072150c5350aea 0x17e42bf897d0a16) (w 0x1542160c6650cba 0x1474150431b8916 0x97422142a18a32 0xca629084a30712)))) (q (q (q (w 0x1484284893b1125 0xf7c29a80bb12fa 0x15e21c9c13f0cbe 0xe4c10b88b10652) (w 0xf7c29a8239014a 0x14841c043298cbe 0xede46d81ee8727 0x1102194c7d50651)) (q (w 0x7d20a0c14104ce 0x7d61ef85350d0e 0x71412343bd8a42 0x1af43588329046a) (w 0x49c09586e30442 0x91e02e81ff0222 0x14d417589010779 0x146412d43f787be))) (q (q (w 0xfee1ef847f112e 0xf7c29a838b0d1d 0xb8e17182588717 0x118619a83cd0849) (w 0xeba231c1b50491 0x29436e43af80ae 0x8e629a82390aea 0x602231c23308c5)) (q (w 0x2940f741cf839e 0x208c2818316892b 0x14d41c98578862f 0x78c29088328727) (w 0x2ee32f85350176 0x4fc4be81dd0bf9 0x154133869083bb 0x1ddc2bf829283c7))))) (q (q (q (q (w 0x8940de824a84cf 0x161c0d082948527 0xa5628187690343 0x50c284801d0121) (w 0x5ac01d81571332 0xd942ab8391071e 0x1a424482d0803b 0x1224266403b84ea)) (q (w 0x12ce004825882af 0x6941fe85030ec5 0x225fc7770afe 0x4ac21644c586ce) (w 0x13a605a8920899b 0x24e227ec0d703f1 0x1ddc4d545018442 0x1402286c4d10fd6))) (q (q (w 0x13f2291c6c7046a 0xa0422744fd82be 0x18b4262456f8296 0x1a9c0d28763072a) (w 0x8e42a9863d0cd2 0x69614685350aea 0xe5431680550989 0x25ac11e816d0ec6)) (q (w 0x17842bf87eb097e 0x4fc332865d0582 0x235a11cc3ed051a 0xefc32284d91032) (w 0xa343c5881d018e 0x31e09083ed062e 0xd840f383730701 0x88409080c70a16)))) (q (q (q (w 0x9841f6813f124a 0x8e422088b704ba 0x1d6437c8437027e 0x1d2439487510dda) (w 0xbba11ec5350ac2 0xd9443b82310466 0x31c090830902b6 0xe1c1108871014a)) (q (w 0x69428e83bb07c6 0x97413084a30f1e 0x50445b859105c2 0xc5c11c870f0882) (w 0x1c1c21b813f07da 0x1c2437786e30dfe 0x158411e81ff0e0a 0x206211ec9250a6a))) (q (q (w 0x31c184887706ca 0xf8c11088710242 0x98425181a50776 0x11b445b814104ba) (w 0x10dc09f83ed0472 0x1c2437786e30dfe 0x24942b089bb0e0a 0x16440ff82e109ca)) (q (w 0x31e11e8491091e 0x1baa0a0c3ed062d 0x6962ca86ed048e 0xca40e2805711c9) (w 0x16543a886bb027e 0x8e412382688473 0x165402e812b034a 0x7d416b8414834b)))))))) (q (q (q (q (q (q (q (w 0x10ac2198521024e 0x14d41fb81a7121a 0xae448741a787be 0x197c33f816d08da) (w 0x19c433487eb0bc2 0x4fc26881c712ea 0x164c3a886ed0ebe 0x31c0d2838d034e)) (q (w 0x6944c78758834b 0x96c123848e834b 0x1ca439185930542 0x31e06383df034a) (w 0x31c0d2c80d0df1 0x31c10181d7018f 0x69e11887cc818f 0x193405dc5f90175))) (q (q (w 0x77c4c941f58cae 0x77e09f828f056a 0x2ee32280bb0c79 0xc628589410061) (w 0xc440e82b703bd 0x108c1e285d10176 0xfb409f81f50e2a 0x7433b40bb8442)) (q (w 0x17f42bf877704c2 0x193432585f90cbe 0xc240da81bd0cae 0xeec1988877083e) (w 0x1c7c11080ff0176 0x139422983ed0eb6 0x48439487510df2 0x760eb86ed018e)))) (q (q (q (w 0xd9c07583bf074d 0x218c2d285810182 0x179c12482bf03c6 0x18242bf861b0d0a) (w 0x194426b82250436 0xfd432b864b0c9e 0xce4090842304d6 0x2ee0e3831107da)) (q (w 0x1d7c3a8875b0e3e 0x1ca43a4801d0dda 0x87c0ba401d8b3a 0x20ec1258231025a) (w 0x178409f824902da 0x7ba060c60908c6 0xc3c11080ff0122 0x4fc1f6805500a6))) (q (q (w 0x15632b85f90c96 0xa2c097855702d5 0x1cf4414885504c2 0x118c06081bd00aa) (w 0x195c2f0860907da 0xfb4211864b0eee 0x5ac2ab867680ab 0x3043bb8463037a)) (q (w 0x3ae32b864b0c12 0x21942e781db0ed5 0xad440e412d837a 0x30430086450bfa) (w 0xc42f1812d0496 0xcd407582210e2a 0x114c0908055065e 0x4fc272875b0e3e))))) (q (q (q (q (w 0x31c394875107da 0x75c37c40318dda 0x1d2400e803100ab 0x11dc29f878e803b) (w 0xc600e8591018e 0xfd2060c12112f1 0x72075c1210442 0x19bc2dd412d88b2)) (q (w 0x1864340883b0576 0x3aa097c3390bb2 0x1bda075c16707da 0x3ac37986f50176) (w 0x4b41018537124a 0x74010801d0062 0x31c1c681f6803b 0x105c01181d7003a))) (q (q (w 0x1eaa00ec0c7003a 0x11f4235402381a2 0x142c3ee4031853a 0x2ee09f82631212) (w 0x1d6a063c3690731 0x20f2075c70b03fe 0x20841bc412d89be 0xf3c115882e82eb)) (q (w 0xd3c27184f8836b 0x3fa0ebc17705ae 0xf0c31241df8442 0x10b20f1c9250b4a) (w 0xe020fac40307ae 0x9920fbc38309d2 0xc7c216421b8812 0x25438e421f8812)))) (q (q (q (w 0x424086838506ba 0xed4201836b085a 0xa0413d8275043e 0x221c0bb823a812b) (w 0x1dbc21d85650946 0x90c4ae86010e12 0x1c1c0e38555045e 0x7da084c6e31172)) (q (w 0x26f204ac127012a 0x1ecc384870312de 0x97422685250876 0x142c09b813d06fa) (w 0x7bc4c689a30a12 0x1f8c2fc823310b2 0x19a442e86a10486 0x5bc10a88090c02))) (q (q (w 0x71c385892507a6 0x1d210fc8b90e0e 0x2560fb80950502 0xa0401282530895) (w 0x1ec0708075010e 0x92c08e86b1055e 0x202443886a10c12 0xeec1eb83dd0852)) (q (w 0x49c10f8701012a 0x1c1c0e386d10442 0x1b8c389870f1172 0x2c40ae8014812b) (w 0xeec3db843b016a 0x1e1c38187010e12 0x8d43de864712ba 0x42404a86bd022a)))))) (q (q (q (q (q (w 0x1c3c0e388b90e0e 0x1b8c38987050b2e 0x153c2a682050a96 0x2034110820303fe) (w 0x88407f86bc812b 0x254406810983fe 0x83c0e9818082bb 0xabc03d8107127a)) (q (w 0x83e0958347047e 0xab210fc1230845 0x8961ce839f081a 0x8e6287851b0579) (w 0x40c04d820d01e1 0x64c3b9802c8477 0xb1c12b8179032e 0xe6447784c90586))) (q (q (w 0x15e42bd850f0a66 0x40e04d81030476 0xb6c16f82e106b9 0xd5c45782ea82f3) (w 0xdac1ec855b02f2 0x8f639c85cb02f3 0x2142a085430e05 0x8fe295835705d6)) (q (w 0x22f20bcc53502f1 0x5fc078424787b2 0x8b2081c09b0206 0x256c106844d03e2) (w 0xb0c162857905d6 0xe741cd850f0a36 0xb6c1b787f10206 0x10ac1ab82470ab6)))) (q (q (q (w 0x92a081c3d9085e 0x2c156417f8b6e 0x83411d80f10736 0x15e4287891c8017) (w 0x40c39f400b8016 0x7c215855b047e 0x201c39f40f187b2 0x151406f891e8207)) (q (w 0x40c1b787f10016 0x156c16f801f01e2 0x3c612383d9085e 0x247c11d85cb0af1) (w 0xdbc3f8800b0a8a 0xf64217855b05be 0x1dca005c0f1048e 0xdac46a83b9041a))) (q (q (w 0x20020f8c3d90ab6 0x121c39886e7038e 0x13c417587370106 0x10bc088842b0aa2) (w 0x8ee2bc82170aea 0x1ce411d85430e01 0x15e40f886c10e56 0xf642ad800b0b96)) (q (w 0x1812005c0f1048e 0x80412586e70a3e 0x1ad4088822d0396 0x10bc1dc820d042e) (w 0xd640bc8737065a 0xd5c16d895b01e2 0x128c2bc842b0016 0x5e62ad83d90aea))))) (q (q (q (q (w 0x5e428e80850479 0xd5c1ac855b05d6 0x3c41ec842b0016 0x1b2005c0f10b96) (w 0x1004005406d8522 0x101414b83988017 0x5e6202888c81e3 0x17920f8c5491269)) (q (w 0x11ba100c5fb003e 0x8362a283990a4a 0x8b618c800f0559 0xe3a11dc40511b1) (w 0x239a11ec7ad08d2 0xcfa11fc5170a4e 0x1c020dcc1b90376 0x1132123c703003e))) (q (q (w 0x88c07f425388e6 0x15c40a816c84c3 0x88c1214265838a 0xa460e3895c8517) (w 0xa8616b82f30619 0x260215ac98303dd 0x16ca05dc0bb0a0e 0x11fc296844d119a)) (q (w 0xae60ff8014856f 0x1b7c00680070022 0x3625b821c800f 0x34446788a1073d) (w 0x2ba008c3690a92 0xc6415640a98152 0x876268887e815f 0xaee22b888908a9)))) (q (q (q (w 0x10ba15ec2f5085d 0xb0620082bf87ae 0x1fa2018c5450061 0x152400a42c38196) (w 0xe7c0688014858f 0xb1c003825904ae 0xae615c8720858f 0x1f6204812700f9)) (q (w 0x23ba170c40511dd 0x4643de42eb8802 0xbbe05a83868233 0x67621b819f0339) (w 0x67e23d829910f9 0x1f543b7885712f9 0x42e091810a8533 0x48e3ea876f1309))) (q (q (w 0x4b2179c38b0cb1 0x9d4490430d8546 0x102c48f4311888a 0xa2e0e3828a863f) (w 0xda401580271121 0xea419083b48057 0x15141b48735073e 0x119419383988653)) (q (w 0xc9c1cd433f8a8a 0x1240b043238646 0x58621b89088093 0x144a059c53d0165) (w 0xdb4059432787ba 0x8a408e824a8167 0x58609f81608453 0x10aa1aec401123d))))))) (q (q (q (q (q (q (w 0x94a1b2c3470b2e 0xed2129c52d0876 0x9dc17743738816 0x195c3cd864c85df) (w 0xe2e245868a86f3 0x26521cac52b1391 0x19c49143a7814a 0x175414b8008882b)) (q (w 0x9ee13d88ec8853 0x10ac06f83190735 0xe82232c405128a 0x1e1a0bcc17901be) (w 0x4ac4d74469846a 0x4660e2811888d7 0xa0a237c4170129 0x17b42d488750aae))) (q (q (w 0x1f940fc44878c26 0x115c22a81510512 0x102c214839e88af 0x10a61b488d3021e) (w 0x10a2247c5910635 0x364087442981b2 0xa9c45a44918a92 0xc6e297831a898b)) (q (w 0x1ddc15dc4870575 0xec429444878fd6 0x25e0498097073a 0xeac194809d0a51) (w 0xda404b8385070e 0x25e21d85450a72 0x6fa04ec5450619 0x25a186c3b50972)))) (q (q (q (w 0x15241d14005800a 0x152444e432981b2 0x8d40448420870f 0x32c48f408987e6) (w 0x1504063439d8a82 0x1fac3bb898a818f 0x32c40143a389a2 0xfce02f82ca8757)) (q (w 0x272264c063113d 0x6842c5409d88e2 0x13e02d804e8343 0xfc61f8832f0839) (w 0x139a20ec2a71195 0x8d442044d78f92 0x237c049825689b3 0x22ec3db80c711e2))) (q (q (w 0x15540da409386d2 0x2b4410863e818f 0x19343ce86570bf2 0x26d41cb8636836b) (w 0x99e1f68266872f 0x209a01ac035060d 0xdbc31d44e78242 0x13c61f1857c89d3)) (q (w 0x1b6a27cc54709f9 0xed422344fd842e 0x7c39f45138a72 0xbe401a45178e72) (w 0xbe6181830505fe 0xed428988f704a5 0xb72129c4730876 0x8a216ec0b1016a))))) (q (q (q (q (w 0xd3c1684229838a 0x103a182c2710607 0x189a207c2d705b6 0x162289c3d707ba) (w 0x101c24840598a56 0xe76205839c8923 0xaba28fc5330d31 0x14ec2b742af8252)) (q (w 0x4b6238812c8a53 0xbca175c36f05d5 0x14ac24742f38b26 0x14ce2a4885e891f) (w 0xcfa278c53509e1 0x12640ac433f8546 0xa8617e82a082b3 0x10e20cfc2d7033d))) (q (q (w 0x14e40fb40d781ae 0x83e204820e83ef 0x53a0b9c1730371 0x1f540ee414f8a5a) (w 0x5ce0b981c08373 0x2220e0c54908ad 0xd1c19540898236 0xbf600482b883bb)) (q (w 0x95c12c81f10029 0x96623f88f283e3 0xaf620382bd0ad1 0x23ec1cc834d0559) (w 0x148428c82d70856 0xafe20182be8873 0x10c2201c48b11e5 0x140222bc42f05ea)))) (q (q (q (w 0xe8c2ff453b8bfe 0x150e0ff87128a7b 0x10ca283c5071131 0xf5c457454b81c6) (w 0x150c3b0454d86d6 0x4bc21a89368aa7 0x4fc31a879d0cc6 0x9f41c1412f84c6)) (q (w 0x73e0e981ce84fb 0x20a0e9c52d04b1 0xfb427342598b36 0x14e423344e78aaa) (w 0xa8c202893088cf 0x75c49681308ab7 0x120404082730c52 0x15c619784228adf))) (q (q (w 0x1e122c0c0a50b3d 0xc944bf4583832e 0xbac170800e8b0f 0x163e2ca87f285c3) (w 0x16860728065040d 0xc4c3e688c90ce9 0xa0a2c4c7650b12 0x2c415c45a58c86)) (q (w 0x169e1b488d512ce 0x107213ec3dd04f9 0x4fc40d45ad819e 0x16d61f680c68b5f) (w 0x244414e83f30571 0x8ac1e9879487e7 0x16f61ee87c08b6f 0x10602680410595)))))) (q (q (q (q (q (w 0x13606d80d50571 0x35623c829d06bd 0x10a206dc4011185 0xf3c091435f8a92) (w 0x112449f81370d4e 0x133c111825909de 0x10ec2968705013e 0x694381808308e6)) (q (w 0x63c041846f0e26 0xa9c024841c813f 0xed40598252831f 0x1b4400a809710e2) (w 0x8141b4818f067e 0x25e29f843b08e6 0x10ec04b802b09b9 0x11bc2cd402b88e6))) (q (q (w 0x1c040d5880c812f 0x27e389809f0056 0x1a24340879b1019 0x91c41686ff0b76) (w 0x81437181c706ea 0x1c142c8870f02d2 0x2ce04f80830b26 0x1bfc19c812104d5)) (q (w 0x14fc40681e5029e 0x81437181c70876 0xfb42c8870f02d2 0x2cc380802b0e06) (w 0x27c04185930e0a 0x1554423402b88e6 0xae0ff802a8107 0x2204fc5930015)))) (q (q (q (w 0x88412540b384fe 0x1424253843e829f 0xcc11080c10372 0x197c2ed884f02da) (w 0x4fc1ba86010c06 0x53a0c7c2b3038e 0x614382818f0242 0x22e438981c7003a)) (q (w 0x1c1c10286e30e1e 0x9dc15c414f8056 0x33c07082cd030b 0x11ec429829d1222) (w 0x238446e8870831f 0x1af405280cb073a 0x1c1409081df0ffa 0x8841b4853f04b6))) (q (q (w 0x1c1c37188b90e26 0x13a42c042538056 0x30409081d90ffa 0x237422e85a70e0a) (w 0xda40e3839f083a 0x1c3c45c87130442 0x3fc38240c18e0e 0x33c06585a70d7a)) (q (w 0x8840c782530182 0x22e4389814f0e06 0x1c1c29f852f101a 0x814371870f0056) (w 0x4bc10a80ba8183 0xf841a984328177 0x4be095823b10e2 0x5b42ec82210bf9))))) (q (q (q (q (w 0x27c09786b100ae 0x2ec382412f827e 0x11ec4dc8849025e 0x1c0429f84530a9e) (w 0x14ac0e382030182 0x1b8c38788b90e26 0xac383880d040a 0x1c0405d86fe825f)) (q (w 0x2ee37181c70e0e 0x1af433286091049 0xa412e83ab0882 0xa740338435059a) (w 0x80c29f80bb059e 0x164c38281c7027e 0x22e4389852b107e 0xac383880d0dc6))) (q (q (w 0xe7c07081ae8053 0xb3c14e85250732 0x15c0f540bb8a7e 0x1ac405d86ff1092) (w 0x20fc2c987050052 0x71c389852b025e 0x1b8c406813f1172 0xac383870f040a)) (q (w 0xa638180c10e02 0x7c2a988b91019 0x1c1c06087010052 0x814371870f0056) (w 0x21bc05881f08053 0x7fc01440bb86d2 0x4fc3ea80cc8053 0x3041dd82988183)))) (q (q (q (w 0x198c1e3861e819b 0x4be2fb87e30bea 0x76c10c82310509 0x63e11a8264829f) (w 0x85411188051329 0x1c1c4718531034a 0x1e3c38083d30056 0x14fc01484770b2e)) (q (w 0x17dc2838836835f 0x2b40f681ef0cc6 0x7661e9813f0456 0x128c40541eb9092) (w 0x1a8440485650776 0xd5c3ea85f90c02 0x1b8a0f6c2230aaa 0x1642a18205035e))) (q (q (w 0x7ac22c802903fe 0x1b8c02c81a50a86 0x1c1c38082050406 0x11642cb878f03fe) (w 0xa423b802b0a7e 0x88c09781e6835f 0x142c10181a5027e 0x88c406412f8e0e)) (q (w 0xddc3f1869f0ace 0x6bc1e38555025e 0xac383870104c6 0x5440de883a825f) (w 0x1a9c4c8823d02d6 0x88c06685d90c7a 0x1394229855507da 0x1c1c0d7802908ee)))))))))) (q (q (q (w 0x2ea0b5c12f0056 0x107446e859f016a 0x98435e80cb073a 0x14fc0b5870306d2) (w 0xacc36881af0056 0x2ee406812f0a5e 0x142c28185af1019 0xac38381af0176)) (q (w 0x2ec10286e28177 0xd0c1a788708177 0x4bc070886a825f 0x1c0c37f88530052) (w 0x102c26c86bc81c3 0x15540d785a301c2 0x38605d86ff0e06 0x21f435e832d0111))) (q (q (w 0xf1c14e82db0816 0x34c00a40898e02 0x1bc400a403f807e 0xfc1cf852506e2) (w 0x21ac06a819f0822 0xac29f8089025e 0xa740d7841708ee 0xa405d86ff0e06)) (w 0x1581c2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,135120634412843012),(2,69823915677937124003561619),(3,163),(4,119860593524869),(5,1153060607929049303),(6,1139543212379906212),(7,119860593524871),(8,8486470664937690030214),(9,119860593524883),(10,9187519002829040623702),(14,9335079439123485098071),(15,16979255381),(16,16711745608),(17,1040449725517078711),(20,16712073447),(24,8523413693780588830886),(26,40546241087151246336802813209816236200),(27,86441664369572614550798343),(29,1031441426616492201),(30,1116972981668618372),(32,936859236566360199),(36,609136625549358428175966994583),(38,118209782145156),(39,7674566198024459092103),(42,2031668),(44,139104932995303),(46,1139543211977121952),(54,262466260059102798556430442500),(58,10671546500),(60,72845455265533977341075596),(62,123708950962311),(64,1085493418036633764),(65,563009330606374944),(66,1153058410315161801),(70,594274089346039146732810502280),(72,135120634614169604),(73,9187478468785342161058),(74,141304157642848),(75,141304157642992),(76,37480832969660160073408558),(78,1085494519158989007),(79,1139547610023682263),(80,68010157747890537482051728),(84,14647097636781151133702),(87,1035942826683719814),(89,1031444175261311109),(92,116560313360519),(93,1121523313023098953),(94,12215107647),(96,126038634221539773659914281),(97,136351724003460),(99,563003286043926560),(102,126038375570805974517588009),(106,8892371093253386739845),(107,557130448407167381873001373831),(109,77380144799410672321093833),(110,8302025743298779676831),(116,3468267142023198670868),(117,107),(120,9076811512392852299977),(121,549711270947254738863902572686),(127,53330340913183),(129,1753174),(132,136899801653301),(133,1441205211099373585),(135,1108007568553975958),(140,562997784928837649),(145,15385147558008749203492),(150,9076883578784258318534),(151,1085487370991116470),(152,810742502202318980),(153,1035923583082487942),(154,124804368744580),(157,309521885785527021148983107625),(160,508963389251969097),(162,6247244631740855176926266120110086),(166,131407076188334),(167,454896001514602537),(171,8449626716386238996644),(172,33854018585804027250196524),(173,3468267142023198539796),(174,141304157642910),(176,31133566403653505653219348),(177,1035945575462789254),(179,16712073328),(180,9187509973085166887009),(183,229256563695669),(185,18611342099260499994968271632409772081),(186,102770058275970783923052564),(188,1153045214095073481),(189,12685050031),(190,1098996520874180756),(191,4169450593402606714912),(192,102266259734690),(194,959377234770149510),(195,945823066051981443245023969324),(198,633901471333153050184327495884),(199,22065110001923205663809553),(202,633901773896676373164203933900),(204,1153045213558153375),(205,1720550987703746607),(206,13209309965288424726560),(208,115465919339359775612452942),(209,136349240819719),(210,1474612),(211,262470492037476332793527386156),(213,8389304373),(215,16711999584),(216,1117016417612955807),(218,1589824000480477237),(219,1387177408666705956),(220,8458014894000928654900112006651910),(223,9003096605238333579460),(224,886430054901723552358106718306),(231,1085469776657268881),(233,1121528813736173783),(235,72846340956972236735357093),(236,4612140928723560341545),(238,72846562295392469364818062),(239,6509994015),(241,309517049787010576661472133124),(246,765124324423195948504941830197),(250,8302021238599640678559),(251,70126147137343280272277672),(256,9335034403677772824780),(261,130870721258093759498174490),(262,8781690632659889864870),(263,596755108650588332469085413512),(264,34156213174254881670037540),(265,563017029469773877),(269,8302025738897511932049),(270,508963389251649567),(271,1585320401457250321),(274,609136020496080754006604038278),(275,563012082002665504),(276,175930249388049),(278,8486484173537817460935),(283,860288145685758111),(284,76171440408285519812329668),(285,9445746393866841620625),(287,117111747141780),(291,139102583947446),(295,1139537711398125655),(298,887298196832829572),(299,896305396087570564),(303,633901773675297423283573186764),(304,68725986730015),(307,15238595925285077114912),(308,16711975012),(310,77380587593335930254500013),(311,12027664488512367419398),(316,626472017819337760690067136659),(317,1031448024021835924),(318,1013427027905249413),(321,1720442135448969310),(322,30527664611779644701933609),(323,136352931922057),(325,11806479219254102499369),(328,4612194981814290841641),(329,175924880678944),(330,115465919294318281243648078),(332,126035128835757662777286697),(336,72846340956972236466946222),(338,122060220784775),(340,1035945575865450695),(341,963883583378350223),(342,1035941177416278150),(343,8301967182756440096913),(344,1035945575865442438),(346,6247586343998958740120056403238932),(347,616566985794377865346520776836),(348,9798992004),(349,34897343578491753037052001610801300593439343706178),(350,9445746393866707402911),(351,9445746396066267529375),(352,9445746396066402181280),(353,123709488152735),(355,118207298977924),(362,15053020595190753755202),(364,923326993851793540),(366,959380530956247174),(368,9076811512392852275335),(369,65894242622850078675615876),(372,1585320401457225760),(373,1108009218089869447),(374,539799287857172058024413675662),(375,1098995421161267333),(377,9335174029560744943764),(380,73752924623204366440267917),(381,169331435151413),(382,981897982155833478),(385,8892375591354986168456),(386,8892375595753301155976),(389,512564606734553706001419346056),(390,604187585475324561788092661965),(391,8376912495708016590183997720674308),(392,574473397090807682966138028164),(395,508963389050642505),(397,9445854497302610878665),(398,423372453390319636),(399,1108005919286091926),(401,131406069620886),(403,9445818456958840709280),(404,8191322758108935544991),(408,1139547059999383758),(414,1657386792661884945),(430,1108009218089869462),(431,76472491149954224238117023),(434,9187564039927511089359),(441,69219231389185426411004063),(444,194070312558645),(445,9076748448252361490582),(449,120960574849172),(451,122060220809399),(453,1139547611097391305),(457,9445872497405590012092),(458,16980549732),(459,4169428086951623835679),(461,122060220711062),(462,136903896260767),(464,1013428127551529110),(465,1860048775423770686),(467,1387190605624811561),(469,968384431474770065),(471,1333105624627838993),(474,1031444175731146949),(475,1607818055877165076),(478,76473819383094721889534152),(482,980554900497293909559706402848),(504,1585320401323024457),(505,8523364150336397279364),(506,34155733495842075012571168),(507,633901773527669425848631042248),(509,77380587629366377950486741),(513,9187577559522687508681),(519,123160269340877),(521,1108009218089869510),(522,8892375602350102446225),(540,633901168695811224612172914893),(542,419245490143150343068998153411226543398932),(545,13134568224770857803817),(546,1031441426750709908),(549,1062977070777794724),(552,1720442135448969278),(555,1153045214564819104),(556,16711942240),(559,9150584977888808198276),(560,1585320400316342304),(561,175925014896672),(562,1153045214430683343),(563,8892393620049025999012),(564,563000534982983711),(565,1153054010859290769),(566,13134545706772720951337),(579,4605257709405457075418461952541329095368704066),(583,1139547611433148617),(584,1013428127954034847),(586,1387190602873348132),(590,25636462686),(591,1135037413527748780),(592,1153058409375523029),(599,9445818456959444705440),(600,277331515939669825596911108140),(601,65894242622850079749456006),(602,307042076661112988414421516332),(607,1860043276791914527),(610,1040449725718257799),(612,950370033166598281),(613,1135039063399170220),(614,1013431976714698897),(619,1616854396015837264),(624,117112082825397),(625,131407076245678),(627,8389402711),(632,9335178530960543686844),(635,262463237744567271133242507268),(636,8523251546600273862791),(638,1441255792191021088),(640,175926021627935),(646,15237519568272670400574),(649,1117016417478811854),(651,139104865665236),(655,9335097462319832735945),(657,1441278335199789109),(660,8707894651364685815941),(665,7932955736241568268447),(667,16711483432),(669,226503556505631),(670,1445717609705685054),(673,16913473660),(677,1153045214430625941),(678,1031448024424554697),(681,2064508),(684,25636487227),(685,1040455223410811063),(687,15237474527328594370598),(689,14020088513050473963612),(692,9445746393866908729503),(693,1040453574143320214),(694,563003286044000309),(695,72846267165503337654722740),(696,12986944728737727979552),(701,1153060608667254972),(703,3383639),(705,15905955972),(706,8486011239493997764656),(707,126457260597391),(708,4259612494375747470105333765986047986839797804),(711,9335137992517187403981),(719,604183655986723406334272274580),(720,74960116241685743033024657),(722,14094924823110016024646),(723,1139534415213011078),(724,14499618272979467206722),(725,3318039),(726,127008023134343),(728,15385147558008749203476),(729,9187541525778134745284),(730,563003285574164512),(731,1391681012522197045),(732,1711436585461653596),(734,1013427027905683604),(737,3252503),(738,3514653),(739,9445818456958974943392),(740,3416349),(741,16980549716),(742,3383583),(749,3449129),(752,3547433),(753,14942340130748496445506),(755,1783483730447679532),(756,1819512527466643500),(757,1842030525603495980),(760,1031445275242299525),(761,6004202366610951594332700040003592),(764,3547445),(772,3547457),(773,1085494518890438791),(774,1108003720128938134),(778,76472860084835697019748486),(781,3449161),(787,136354073264332),(789,11843372695856515293204),(793,117658348167263),(795,1612350795918647366),(800,70126184003803232857030790),(803,562996686222655520),(804,4612194980714644938793),(809,3514721),(815,3416421),(816,3449189),(817,3481957),(819,33249260523574189116170278),(821,14130701413051953504329),(822,1711436585461653564),(826,2271899778577775274351287710793772),(834,3481969),(835,1098999269653364869),(837,1139547611097530583),(838,9445818456959444811983),(839,9335174021313602404500),(841,2213848007116409045024),(852,1112516666678870180),(853,53332153114677),(860,131951059410985),(868,1080990368634101844),(871,210560637960224),(875,1720435537305329726),(876,123314603042287727034376258),(877,1441214007192395808),(902,1013429776953188487),(906,193520556793888),(909,122060220588179),(912,136349240836228),(922,8523395679379461947524),(942,1860048775423967270),(945,12618036868861838114889),(946,210015110283326),(951,3416445),(952,14056855885013754445856),(955,3383679),(956,3137917),(957,3121473),(958,563000536795152415),(959,37783433377478385121067088),(961,34155954856764912213295136),(967,1153058410315186389),(969,176479804309566),(971,15348127970173423058976),(972,15348154995619142377510),(974,3416405),(976,73753182891143743537709225),(977,2892097),(979,1013430327111630998),(981,1040449725517078678),(983,1711436586065502268),(985,1108009217821393055),(987,1121517267924459668),(988,9003024534998502449353),(989,210015110414398),(991,18740564052032768300023828),(994,210014103650355),(995,7674777890300112208007),(999,1139527817807634633),(1000,1720437186975481918),(1001,1044947826982305928),(1002,3416373),(1003,169),(1004,9445872508950931939516),(1006,30528992889958886600376340),(1007,495447640218402848),(1008,1117015317564457119),(1009,3514709),(1013,3383655),(1014,76473708644076886601162911),(1018,968387732626989206),(1020,34155954856764912213237792),(1021,37783433282875301464145940),(1022,34155880916661280966967316),(1023,208915598680117),(1025,905310946343420049),(1028,208915598639164),(1030,2039860),(1031,16711843924),(1033,68725315903519),(1035,554661822473859659052858130574),(1038,1540284404713799750),(1047,37783433305411993916112928),(1048,37783433305410893599178784),(1053,10920927384338698674214),(1057,68725315903541),(1058,2287666510258040471572),(1059,4612235516959112167456),(1062,210015110225951),(1063,10920981453922841731110),(1064,1139547060267884750),(1065,1040449725718405270),(1066,10920927384338228887560),(1068,169330495365170),(1070,15790975927630359339028),(1072,118207567093831),(1074,1819512527466668073),(1075,1153060606586691772),(1076,549490835746947104),(1077,8892371093253386739848),(1078,1117025213370474697),(1081,14942340134597927993410),(1083,3579091739246187642912),(1084,13614134027244725207072),(1085,11363649242107862130708),(1086,70126110207823587592184006),(1088,1117016417277452433),(1090,7674750867053080666247),(1093,1117012568382750917),(1096,1121513419298078868),(1097,76473782561672966145056988),(1098,1139534415078654100),(1101,8892375604549394137252),(1105,609136020496080754009288392838),(1106,1720437186975506463),(1107,34155954870292205111869471),(1108,12618036868861838041110),(1110,1098999269787607236),(1111,1031445275242807497),(1113,77380144848956865694474416),(1114,968391031162069127),(1115,1603340847884836900),(1116,563012082606710825),(1117,1121517267790217349),(1123,77379554422519023688474774),(1124,1720442135448633391),(1127,122060220833975),(1128,73752924596187168735658117),(1129,1139528917520589001),(1134,1108003719927685270),(1135,1121518367436087446),(1139,1098995421161300116),(1146,1108003719927357575),(1148,8560329692229227577479),(1150,1031445275242733716),(1151,1031445275242733749),(1152,1153060607123661005),(1153,851279296895164548),(1154,125908377215123),(1157,936859236700815493),(1159,1657386792661942313),(1160,127008023060627),(1163,9150634525732254580777),(1164,175928370511932),(1165,7933032307332180639879),(1167,1108007568822427798),(1168,70126147096801536703266948),(1169,8892375602350102446216),(1170,67),(1171,7932955736241568268438),(1172,120960574890117),(1173,13577312601639481843760),(1176,122060220711095),(1185,8191250673024489439367),(1186,1153045214430617760),(1189,1153054010859307153),(1190,1139534415213011092),(1191,1616859344019447902),(1192,13208364209366475923529),(1196,262472003526792244406432153644),(1198,4612194981814290841648),(1199,63473172402018691619650015179443634207),(1200,12101528030949210136644),(1201,1108009217821417631),(1202,1139534415213011140),(1203,1139534415213011077),(1204,1842030525804879918),(1206,11843273617766036873278),(1208,107598198429891477224464425),(1209,122060220711071),(1219,1720442134777831503),(1220,1720443784716410974),(1222,6247244621162532862840330308976646),(1223,16711991398),(1226,1387164214124421140),(1233,1387137825308483604),(1234,10920963408737201324040),(1235,1720437186371239983),(1236,59847953106111429574983815),(1238,16644292671),(1245,1121524412534620260),(1250,423372453860237344),(1251,2031656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601304,get4 s2601304 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601304 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4097817110d5 0xe64292836f0092 0x1c0c14e80150736 0x1bfc01484770a7e) (w 0x560d784e70176 0xa400a80590e25 0x14bc456401583fe 0x4841bc84248053)) (q (w 0xc606782b88057 0x10ca01fc26303b1 0x802024c3df07ee 0x240078013058e) (w 0x1cd202cc3e107be 0x38c02440318062 0x31439a404985e6 0x32c3fa40318062))) (q (q (w 0x13e092804e8113 0xd341a0870d0965 0x31600482e28177 0x22c043818b00e5) (w 0x4c00782fc80e7 0x31600780c481a7 0x34a070c2191089 0x34a097c3db07c6)) (q (w 0xb9c276416b869a 0x1f3c0ca41718886 0x127c459418b915e 0x6340a681a902ee) (w 0x15420a6c35710fa 0x121a0bbc52b0b26 0x158c3bf8695066e 0x155421b84d1094a)))) (q (q (q (w 0x106426b82ba831b 0x26244c3818d0796 0x13442528555086e 0x12a40a18210831b) (w 0xc18841438386 0x224426482030c82 0x241413a8485002a 0x6562a084128007)) (q (w 0xac20cfc3b50701 0xda407841a99286 0xb6c12f41af8a82 0x6343bc85b88387) (w 0x70e1ed81c2831b 0x246a044c2970111 0x9d40fb41d9852e 0x7ae202836483cf))) (q (q (w 0x15c20f8c3510b1d 0x14e418641f787d6 0x80e05a827c8403 0x69205bc0b70349) (w 0x7ec0d241f383e6 0x52e0a581a483f7 0x4c2103c1e5040d 0x13840d2413183ca)) (q (w 0x85647f81a48423 0x2e210cc1e51241 0x7940bd40b983ca 0x8f60f2824e82f7) (w 0xada0d2c5290349 0x794481424f83ca 0x9660f282f884a7 0x15ba01ac1e50069))))) (q (q (q (q (w 0x7942d0425b83ca 0x7960f281e684bf 0x5aa0f3c62b0db5 0x14e40cf416b8682) (w 0xeec1e9873906d2 0x155416d82d70ace 0x1a9c3b7866d0ea2 0xfb43ae419f8eca)) (q (w 0xa7448583f284c7 0xf3c3b887fe84cb 0x2d4129844e84d7 0x94e1c083830a4a) (w 0x183213bc0b50be1 0xb6213ec29f110a 0x9f449480b1000e 0x9c41b487b90a1e))) (q (q (w 0x3a138c5bd069a 0x9f614f83a10f4e 0x9c41b482e10571 0x9f213fc0b11252) (w 0x143c1c08255019e 0x24a4058800704fe 0xe0a12ac27106d2 0xe1428782e1030a)) (q (w 0x616138836904aa 0x100448f809b0771 0x144407881850026 0x9c412a83850a1e) (w 0x15544af401386d2 0x3c42a487108137 0xf5c1b480d3035e 0x154a009c01307ba)))) (q (q (q (w 0xd741da401f803e 0x3c61b4896511ba 0x7a0c2c22b0f5d 0x1e740ba41af9086) (w 0x4e44d241758faa 0x171c428843284ab 0x9c0c9813084e3 0x147435485b31122)) (q (w 0x71c49540278a36 0x46e08d88a684fb 0x69a13fc11704d5 0x48448c84630526) (w 0xa4e2b984ca834f 0x52422781970059 0x167444a8598805b 0xb4424282068293))) (q (q (w 0x2414264803b04ea 0x6641f24197800e 0x1d84111877d0d9a 0x98a0ccc3bb05ae) (w 0x3242ff81f902a2 0x1f7c36686db045e 0xfb40ef81210442 0x71c0cc86150e92)) (q (w 0x1d64376875f09a2 0xdac29381490e7e 0xa6c16e88fd0902 0xb2c168848508ea) (w 0x2414264803b04ea 0x65c003851d06d2 0x69414981f28293 0x23f401681490296)))))) (q (q (q (q (q (w 0xb5c14d82dd04ae 0xb2c29285270a72 0x1c26482d10902 0x152016c275120a) (w 0x132413a82d1090a 0x1d2a02ac905000e 0x15fc0918741103a 0x8bc12285ff0c02)) (q (w 0x4dc110820703f2 0xc04072844f0222 0xeec1bf83e307ba 0x12141b085270a3a) (w 0xac402580410512 0xb2c168847506d2 0x15400384c904ea 0xdac01680c50a72))) (q (q (w 0x48e01d8525120a 0x1d7c3b086b912b9 0x8bc04687590dda 0xac402581f901c6) (w 0x131c26182070442 0x96409188fd006a 0x314158804100aa 0x12142408475005a)) (q (w 0x14e401d82d10596 0x1494293851d04ea 0x1c264836906d6 0x4840f3402d920a) (w 0xee17a83e4806b 0xd61e7822b0069 0x1bb43b087490ebe 0x2940f284850902)))) (q (q (q (w 0xb405d803b11fa 0x106003890506d6 0x51c43682f70995 0x14e40ab82050f42) (w 0xb41b5852504ea 0xc6400440418082 0x8ac1e785b08013 0xbdc18c80c480ab)) (q (w 0x14e424487a1059a 0x13241b5852504ea 0x2360168905000e 0xb3410c851f0011) (w 0x94c27840098a4a 0x14e4062812f05ee 0x15f2091c36b0a42 0x13aa0a3c53904a6))) (q (q (w 0x72426883ed10f2 0x1d7c3ac86bb023e 0x47e08186ed0e92 0x14840a381498776) (w 0x2294366414786d2 0x8bc38881f90192 0x134413186d702a2 0x19fc3bb85270a3a)) (q (w 0x1d6435d81c909da 0x40c37687490ebe 0x48c1a281470946 0x24242848108ea) (w 0x13241b482750082 0x1c01680bb065a 0x26046890506d6 0xb3423a832d0291))))) (q (q (q (q (w 0x3141a183450632 0x85405b82f50006 0xb405d808d0012 0x1c1b583690992) (w 0x34a001c90504ea 0x15341ee870d0f8e 0xae402f88af04ea 0x14e400182ef120a)) (q (w 0xb623a88f88013 0xb2c09783a90075 0x33c14f81d90736 0x18cc13f403b80be) (w 0x2143a487610d9a 0x45c1f787968083 0x1d243b086cd00aa 0x41c020815d00ab))) (q (q (w 0xeb408180a501c6 0x4bc06982390752 0xb1418c804b008e 0xec1dd84450422) (w 0xbbc48282b90012 0xbd419682750a72 0x1d82020c003115e 0x1d7c3a4812f006a)) (q (w 0xd1408f40358dda 0x1041668485006a 0x11140528211065a 0xec02f802d0776) (w 0xbbc48282b90012 0x9d400188af0a72 0xa6c01a403b8fae 0xec16882cb090a)))) (q (q (q (w 0xae402f80090fae 0xbbc13a8211120a 0x22bc22280a50a72 0x17c12b40358006) (w 0x93a01dc2d10592 0x1c8409a82cd00d2 0x844482800704ae 0x14e400182ef04ea)) (q (w 0x572020c0350902 0x9c2a880e30352 0xb42228211040a 0x3c1ed83ad0752) (w 0xbbc01d834305ea 0x22bc00389050a72 0x17c166829f0006 0x9e13a80350902))) (q (q (w 0x29407181a900a9 0xf6c14f80270206 0xb416683a9075a 0x844020805f001e) (w 0xbd419683bb088a 0xec1a18357115e 0x14e400182ef0902 0xd40038275120a)) (q (w 0x9e0b9824a8007 0x2632016c4b509d9 0x116c2fc815502a6 0x16c42b386690d42) (w 0xd611584d10aaa 0x1f5407b801903dd 0x4a421640198b92 0x10619d821e8077))))))) (q (q (q (q (q (q (w 0x12e42682350d9d 0x38c3474055822a 0x14dc376405f80ba 0x2ee11989a6811b) (w 0x15040ca82eb0559 0x10ac21c822c818b 0x156207bc5210732 0x45e33a84b10626)) (q (w 0x31208fc813003d 0x5da062c01505be 0x2162091c4850a82 0xdf428585030b6e) (w 0x162097c85d0fc6 0xd4c266405987b2 0x51e1f087d8826b 0x52639488a90e7d))) (q (q (w 0x189a0a5c05d0a2d 0x49c02e41578802 0x15e443383bc82e7 0x5de29a83df0726) (w 0x18da0cac50d0eb1 0x19c00e4197929e 0x45c0c3401d80ca 0x45e0ed820a80cb)) (q (w 0x61e39f83170eb1 0x4ba0ccc26f032d 0xd2c313412f815a 0x6a60ff8738834b) (w 0x1bfa0c2c5550309 0x3a0ecc7070006 0x17aa0f2c3e307b6 0x9141258231037a)))) (q (q (q (w 0x51a0dec46312d2 0x123404641478b2a 0x7ce00a898e83cf 0x70a100c2d70401) (w 0x4a410d41c38a6a 0x846109801e8417 0x12c2018c0070061 0x4a406b4213892e)) (q (w 0x66055801881af 0x5c2094c5550335 0x146407b4171894e 0x4be115812e81ef) (w 0x2320cdc2050119 0x120c04641d183a2 0x85623e808c840b 0x2320e6c1cd0119))) (q (q (w 0x7f4046406980d2 0x4ce0b28132811b 0x752098c1650261 0x59424941d582ca) (w 0x5960b2820683fb 0x4c2103c4970b11 0x64e22684470326 0x60210cc05309ed)) (q (w 0x20ea0e6c1d1039a 0x55a10cc8550432 0x940984157880a 0x9622783070322) (w 0x1c0c38488a90dfd 0xd4425c80248323 0xf9c14485a4804b 0x87e451860c8437))))) (q (q (q (q (w 0x4c20bec28102f9 0x120418141d783ae 0x21841d1423984e6 0x25c2127c7770fa2) (w 0x17fa129c13f076e 0xda410f4257849e 0x894021860c843f 0x10e2a0801506d2)) (q (w 0x1eea112c4590e91 0x1a3212cc23309b6 0x6b403f4263880a 0x252c15282c3041a) (w 0x1fe20282a303ba 0x138c13681d509f5 0x13ec48b81cc83bb 0x74427f41cd89ea))) (q (q (w 0x1c401282050976 0xe0418380b70a4a 0x14e41da827b0972 0x961a8820308d6) (w 0x1c61a884c109f5 0x171c160832701a5 0xafc20480d2816f 0x81608e884483a3)) (q (w 0x1c1a06ec16b01b9 0x6b4099420d92e2 0x6b612e82648267 0x7ea022c0450265) (w 0x14e40be41338516 0x99605a82b882fb 0xcd420d81bd05a9 0x76c070426d87d2)))) (q (q (q (w 0x2c42d682b881c3 0x66c4e341db86d2 0x274100862684df 0x4fc1db846c813b) (w 0x9d6206837284e7 0x13b448784d30969 0x18143ea86851346 0x71c19c86db0c02)) (q (w 0x1c4213fc1210442 0x77c3668275070e 0x974139875106d2 0x2940ed87590442) (w 0xda41c286870702 0x9bc1dd85cb0e72 0xb2140c3cf0ec2 0x18143ea86851346))) (q (q (w 0xa02016c1c70c02 0x134c48742818792 0xa4e302802d0d0a 0x1c0214bc1f30501) (w 0xeec05287b70352 0x14140cb41a98502 0xf3413f416182c2 0x9d41da86bf074a)) (q (w 0x71c0b0821d04d2 0xa412e809307ce 0xa7c14488dd124a 0xae42a080cf0c1a) (w 0xda445d87b70162 0x1d3a067c0070776 0x77c13986cb04ea 0xa412e80cf0442)))))) (q (q (q (q (q (w 0x33e00383bb0126 0x106405d85590879 0xa4c3bb87d50666 0x92c3fe85ff0c02) (w 0xf341df82210242 0x1c5c39b86c9038e 0x9bc0d480cf0e66 0xa5c1408015079e)) (q (w 0x1ddc3e2887a8177 0x243c344867f0bf2 0x1f72067c8730db2 0x17ac0678251049a) (w 0x50c33381530bd2 0x134409f8437029e 0xf2405d40cf838e 0x1a2c0ff89ba8177))) (q (q (w 0x574250416189ca 0xa423f827502bb 0x58439d87530126 0x8841394161800e) (w 0xa43db825d014a 0x9bc1dd8161101e 0x2ec14b8281079e 0x36c06240bb8792)) (q (w 0x4fc0c740db8b2e 0x15e430484fc82c3 0x5ac48780f70d12 0x10bc2158111065a) (w 0xd241a980d281ef 0x65e05e8290831f 0x60427181cf00e1 0x224c0bd81dd0aba)))) (q (q (q (w 0x34c25e8351028e 0x164c295801503d6 0x572038c007013e 0x1fe43a3847f0d16) (w 0x9d43628115046a 0x543a282730e86 0x66c12e83e70442 0x24c01487b7014a)) (q (w 0x1220aec0070e5a 0x27c0148013076a 0x203c024c59308ca 0x7fc35e418180e2) (w 0x44443482350353 0x10ac21983e7080e 0x165c06d80d306a2 0x9cc3a740db83d6))) (q (q (w 0x100412e80a5076a 0x24c01487b7080a 0x1c020f5c0070e6e 0x8d40ff86bd12c6) (w 0x36c2a081eb0522 0xed43a641eb8aaa 0xa445c84050802 0x7ac39887570126)) (q (w 0x150c110855501b6 0x1c0ae80150302 0xf4c2a140298336 0x11641dd80710127) (w 0x101c05e80e880e3 0x71c26880f707ce 0x7fc05682210e1e 0x542958593013e))))) (q (q (q (q (w 0x11641dd8093013f 0xa40cd81f300e2 0x1d42014c0bb0776 0x3c41f38289072e) (w 0x13422f88b50d9a 0x259c1b485490922 0xd440ab404d8ebe 0x1c62ca8271085e)) (q (w 0x7c4005826301a5 0x138c0e6400b8b2a 0x9444981db0aba 0x172c009894d12ce) (w 0x100420285950e72 0x55c25e8071084e 0x1d42012c0070016 0x1efc09b813f001a))) (q (q (w 0x3635d81c503ba 0x32049c0d10e21 0x5ec01289c7015a 0x1b3425e8147046a) (w 0x55c088812b084e 0x1c42ca8405080e 0xc72005c2210016 0x1b3411a811507ce)) (q (w 0x253439c400d880e 0x1c42012c0a5015a 0x3439c8071919e 0x135419e40bd804a) (w 0x1ff4302802d0d0a 0x1ca435d808d0db6 0x10b406e832d1102 0x232016c71f024e)))) (q (q (q (w 0x23240f785e90272 0xffc3bb87d50bc6 0x3842ff86010a0a 0x8d4280884502b6) (w 0x1c7c3ad802d0d9a 0x15241ae82210e22 0x2ba016c75f0e22 0xe1c2a2825f0172)) (q (w 0xd64440836f06ba 0x44408e842d0d76 0xf44049839b005a 0x3405e83750782) (w 0xeec2b0800b004a 0x9605d80290e92 0xdc2c6831503c5 0x17fc2e687770202))) (q (q (w 0x140405380ab01ea 0x1b3408a823502b6 0x2ec3a483e7080e 0x1d841ea82210eb6) (w 0x1ce40388029004a 0xa4012876107a6 0x1b3411a819e804b 0x8841f3840702ae)) (q (w 0x77c36640298ebe 0x1d841f380c6806f 0x1b3406c87ed021e 0x9b2055c54903be) (w 0x20bc350832f0c12 0x88c2aa88091062 0x2e60d58760815f 0xca42938045124d)))))))) (q (q (q (q (q (q (q (w 0xd7406940458b0e 0x1c11b40bb8742 0x36e003820e81b3 0x1322002c0070009) (w 0x1c0e740dd800e 0x1e003835e81c3 0x82400d82f100d9 0x171412280f901f6)) (q (w 0x21740e581bb0c02 0x89c323812f02de 0x1d84110875b0ebe 0x1600282b88037) (w 0x1b62cf868703b5 0x5f2022c0450219 0x6d421240f1816a 0x10841f3807081eb))) (q (q (w 0x3d430387390ca6 0xce44e381c70496 0x4843af80250e52 0x1ce2038c7490442) (w 0x1d8400381c105f6 0x93c3ff86cd045e 0x1fac06881df09a2 0x17fc30087d50ede)) (q (w 0x1c444e381c70496 0x884090875f0eb2 0x25ca003c0710e92 0x1f4c0ef86cd0fc2) (w 0x3de14e8069042a 0x10841be832d0359 0xd8439c83e7015a 0x1e7432988530ad6)))) (q (q (q (w 0x180430380d10046 0x1c07b86db0e22 0x1d24090822100e2 0x271a003c75f004a) (w 0x1343b0402382ca 0x1d6400888cf0052 0x49c0798044809b 0x1c6c2a480d106ba)) (q (w 0x92a022c9310b0e 0x1b3408a82350a7a 0x71c4988289008a 0x26b407440458eb2) (w 0x2b402283e7080e 0x71c110804d0e72 0x8c3af8007138e 0xa42d38760808b))) (q (q (w 0xad2014c8cf098a 0x1d443ea84c30166 0x47412587fd0c02 0x4d428a85250d76) (w 0x3442883870062 0x34c3af81c70442 0x1524068835d0ab6 0xc60148739015a)) (q (w 0x44408a82bd0d99 0x2b401885990036 0x34c01280290e72 0x1524068835d0ab6) (w 0x271c01180450037 0xfe43c14029800e 0x72c01686cd046a 0x10b435d8111024e))))) (q (q (q (q (w 0x15840068851026a 0x3617282210ebe 0xf9c366812708ad 0x1ddc2288283046a) (w 0x16640c285550d2a 0x2b43af800d0ec2 0xe8400987390eb2 0x152406880bb069a)) (q (w 0x3400d808c801b 0x1e00380290e22 0x361b4833100d9 0x16b404e80f10009) (w 0xdd405e400586d2 0x9d413987508037 0x29412e89c70d9a 0x7941c2838103be))) (q (q (w 0xda41ba82210b96 0x14cc09282ec8053 0xcec18f822f0d76 0x77c13586cd0ada) (w 0x11c47a81210e52 0xa43b083e70c1a 0x1524068836911ba 0x1d643888011119e)) (q (w 0x180413640118e92 0x5d407a841f07e2 0x2b40908221036a 0x1c7c3ad808d0053) (w 0x1d2400887290e72 0x32008c0250e22 0x14306831f0642 0x1b3439c85cb119e)))) (q (q (q (w 0x1c7c01280ff0052 0x88439480070eb6 0x271c00885450e92 0x2ba002c71101a2) (w 0x1ca43ad871f004a 0x1d843a489c70242 0x21440054005800a 0x1d8408a8468801b)) (q (w 0x94248801b0d9a 0x752008c0050442 0x14842bb818902f6 0xd1c46e894b09f6) (w 0xf8442881570646 0x16541ca84b70016 0x15240688005000e 0x88405682530ea2))) (q (q (w 0x1c440088739138e 0x1ce405c87590e52 0x1fa00dc7110022 0x1654005885109be) (w 0x2e00d8005000e 0x97409b84711135 0xfc09787fb0ea2 0xd7439c8627015a)) (q (w 0x1c4406880110ab6 0x1ca400380250aaa 0x15144e380050442 0x1600587610036) (w 0x75a005c1210156 0x120411c808100c6 0x82440480988023 0x22dc07c89190496)))))) (q (q (q (q (q (w 0x171430086a1033a 0x1f542fc87eb0cc6 0x26542f785f50bee 0x2b40088751027e) (w 0xb94046800b0e72 0x1c442a4831f0c4e 0x3fc36680cb0112 0x1400384e5004a)) (q (w 0x1d2409082210eb2 0x21b406e886a8017 0x1514065831f0f56 0x77c3a4401b9222) (w 0x14005801b0d9a 0x34003400b800e 0x1400580930742 0x248c12e812e801b))) (q (q (w 0x1c01281e700d2 0x1400580130e72 0x1d4200dc00d0ec2 0x6c4ca80bb04b6) (w 0x1a8438885f90a92 0x24c00687611012 0x2b400380250442 0x1400580130e72)) (q (w 0x182c06a8720801b 0x2c1ab800d1222 0xa2a002c007000a 0x88c11a88090ef6) (w 0x183410d88de800f 0x12005c7eb0eee 0x32c005400d8336 0x46c13e86bd0cfe)))) (q (q (q (w 0xce42a080150e12 0xac407400b83fe 0x2e22c83390016 0x8b200dc3df0091) (w 0x49c1618569057a 0x150c00381a88057 0x15041b4801b0f66 0x37c12b8248800f)) (q (w 0x884102401b8222 0x10c40c786b1015a 0x11443e8850507ce 0x8d400d853b0eee) (w 0x7fc2c9802b0d7a 0x6e0e380c5002a 0x203c00d81ab0a85 0x3400581f3000e))) (q (q (w 0x140b38025000a 0x1c1a003c0050042 0x2e07586fb031a 0x33c16985570331) (w 0x1c22006c0a910e6 0x48436d401b802a 0xa2422a86710c12 0x147c2928435073e)) (q (w 0x32c044839d01a6 0x7fc0b4821d0d7a 0x8840e38541090a 0x150404284170b36) (w 0x150c0918704805b 0x7fc38781ff005a 0xb42b08096805b 0x66c0f98541010a))))) (q (q (q (q (w 0x32016c005000e 0x17a42f3880f0c2e 0x54c0aa88d30bd6 0x50c0a786670e26) (w 0xacc38384d10016 0xe3407581c7124a 0xe7406981ff05ca 0x2e0cd81f30112)) (q (w 0x2c0ff821d0d79 0x2e0cd81f3038e 0x164c0bc8059013d 0x22e40098543101e) (w 0x66c0f987070e0a 0x14003802d0016 0x59c00281ff004a 0x23742cf4007800a))) (q (q (w 0x5ec04381dc8017 0x38c1c0857b05fe 0x16440f284bd1202 0x3629788e7002a) (w 0x3ec1aa806b009d 0x171408586b10242 0x1c4c2d8885d0c02 0x29400681ff0442)) (q (w 0x23742c3800f11ce 0x14bc306821f0086 0x66c2a0801506d2 0x1c02006c39d0196) (w 0x249407586ff0052 0x4240ff800d0336 0x542cb802a801b 0x3e0068459073a)))) (q (q (q (w 0x2dc06f80e30015 0x150406281d30b2e 0x2e22c852f06d2 0x11ac095823b00b1) (w 0x19942f083af0d62 0x1c04383813f12e2 0x11fc0f987050dfe 0xa62c8868b03fe)) (q (w 0x1a8430480150a45 0x832015c2231012 0x7fc38286ff03a6 0x1a6c330880f0056) (w 0xa42a182231012 0x66c006800f0016 0xeac09f84948017 0x42c00886b10e0e))) (q (q (w 0xe7430485f901a6 0x159c35e86a10112 0x1c4c2aa82610446 0xe2c00a819b03fe) (w 0x8d404d400d8016 0x1a9c35e81b70276 0xb943d9813f086e 0x145438381ed0532)) (q (w 0x74c2cb8555029a 0x1c1438480130806 0x150c111819b03fe 0x24942a08015001a) (w 0x1c005848b0716 0xea002c025000a 0x1c5401340078362 0x180421182e904ce))))))) (q (q (q (q (q (q (w 0x17bc2fb87d50ca6 0x56c1198231028a 0xc94155400b8442 0xfd4046400d902e) (w 0x3e1f681210442 0x462aa87930265 0x1ca4388800f0ebd 0x2462007c0050e7e)) (q (w 0x992009c3ed12da 0x9e03b80258162 0x103c1d981a500e5 0x1c8403b810d020a) (w 0xa609280b1016a 0x16ac09e88650d25 0x142c1b380bf0002 0x5243b1800182aa))) (q (q (w 0xfb43ad857f0abe 0x4c11881df0242 0x1cfc39489c70442 0x7dc16a402b800a) (w 0x192c0de84610e2a 0x42a016c1210bfe 0x2fa018c0410f46 0x141414781e9014e)) (q (w 0x6843ea881d0722 0x69c33c8601052a 0x1c540fb85a90b86 0x4841f68461078a) (w 0x1ddc2bf81df0442 0x2444c6403b805a 0xd844688750807f 0x14c01c838f10aa)))) (q (q (q (w 0x5c187803f051e 0x118c2fc85e10b96 0xc2c19880290afe 0x1c440648919045e) (w 0x195c304824b0366 0x1394016802b0076 0x49438f875b001e 0x271c11080310d76)) (q (w 0x1ce40ef86cd0e52 0x48406387610d56 0x1439f83ed082e 0xe60af89a8802f) (w 0x641da82190ea1 0x7e407380ef02a2 0xdb40f080a30712 0x5c01c82b9011e))) (q (q (w 0x1ce4014830b0662 0x1aac06387610b96 0x178432687590a8e 0x48412581b30462) (w 0x182448c822f001a 0xb4015803b0cae 0x1c7c3ad800f09ca 0x1aec09287110192)) (q (w 0x1ca44e382210062 0x77c366873f07da 0xae200bc005082e 0x10ec09683b504f2) (w 0x18402d84b7037e 0x8bc0068017003a 0xec32b86091232 0x151c01886bb024a))))) (q (q (q (q (w 0x172c016802b0eb2 0x1b3439c87610192 0x8840ef86ab018e 0xfb43ad871f0242) (w 0x1439f87290e22 0x271c00784e5082e 0x3e030803c801b 0x21dc30083bb0181)) (q (w 0x4841f681c50216 0x68c00540178442 0x29405880b50ffa 0x1d4400b86bb1006) (w 0x88435587390006 0xfb43ad871f0242 0x3415980050e7e 0xdc38880c9138e))) (q (q (w 0x5b401981b8801b 0x176c3428171109e 0x180430186050cbe 0x71c09082210db6) (w 0x9c0454019827e 0x76064812501ca 0xafc21989451115 0xa61e9812e804f)) (q (w 0x3411e82350329 0xae3b080050e7e 0x1b6c36685ff0096 0x1439f8111024e) (w 0xc60068749138e 0x9dc21a825d0325 0x186c3a8895112c2 0x19fc34180c10fd6)))) (q (q (q (w 0x10b4196890f0d02 0x7f40c384d107ce 0x1cfc2e5823d0eb2 0xc40068749138e) (w 0x1d7c39c80050442 0x8bc1bd40338e52 0x941c0854702be 0xe0c29c81870022)) (q (w 0x10bc013875107ce 0xcc3b085991172 0x343a48023138e 0x1ce400282210062) (w 0x4ca013c7290ebe 0x231c350822f0c12 0xf7c3b085991012 0x8c01383bb0a26))) (q (q (w 0xc44e3800d0e92 0x1ca43af87390442 0x4401585fe804f 0x271c11a83fd0a02) (w 0x1439f80230e52 0x1b3406480268023 0x6bc3af80230022 0x17fa008c0050e7e)) (q (w 0x8d40e28241097e 0x4ac36686bb0442 0x1439f8111024e 0x9e0068749138e) (w 0x9541e183d500c9 0x3342ed82591012 0x180430187770ede 0x47411480830bfe)))))) (q (q (q (q (q (w 0x1d841158555038a 0x1c7c0d7873900ba 0x139400687490eb6 0x9c002873f0022) (w 0x1ca44e380570eb2 0x3043cc402b8d76 0x13cc098844b0ea2 0x160c03782ff02a2)) (q (w 0x3c02789a9003a 0x1439f80b1004a 0x11ac39489c70046 0x441ad80070406) (w 0x382018c00d0e92 0xa841b680a301da 0xbfc48b800f00f2 0xe0c13d80e5047e))) (q (q (w 0x82c00382a90062 0xac1ad89c7000a 0x4402e87610456 0x1d243948759004e) (w 0x133c3dd400f801a 0x58c11787770656 0x1024157807b0d2a 0xeec289880900fa)) (q (w 0x15436680c9001e 0x1ce402e87610456 0x9c002873f035e 0xac1ad87290eb2) (w 0x343a480230022 0x84c1198206801f 0x4dc09881b70306 0xf0c1ea827708ce)))) (q (q (q (w 0x33440487510776 0x1ce43bb87d50ede 0x6bc2ff86010946 0x71408e82290106) (w 0x13944e3871f0d76 0x1d842aa822b0022 0x1439f800d047a 0xae06b84f8804f)) (q (w 0x39411f80510be5 0x162c117802b004a 0x4fc06685d90d4e 0x10b410083e70ea2) (w 0x3242aa8547000e 0x8ac02a86cd03ea 0x440d7873906b6 0x271c11e87610046))) (q (q (w 0x9c09580050e7e 0xae0068749001e 0x39c094811702b1 0x18243bb87bb0306) (w 0x1a5411780d9020e 0x1024157807b0d42 0xeec28988090612 0x1b3439c80c90056)) (q (w 0x9c0958055035e 0x8f43b0822b0aaa 0x1439f800f08a6 0x1394011800d0e92) (w 0xf7c28b400f8022 0x1ff400487508023 0x294110811d0a2e 0x28414380e50b32))))) (q (q (q (q (w 0x324217842d02d6 0x3c4e38005024e 0x1d7c35d800d0e92 0x241428750804f) (w 0x8d443487390a0a 0xae0898221023e 0x1c4401386cd07fa 0x1cfc007800d0e92)) (q (w 0x1aec3af81c9000a 0xe9c3a84027938e 0x242de87d50063 0x47412585170c02) (w 0xd3421985990442 0x3c00281270362 0x1d7c0e4800d0e92 0x1b32019c9c70d76))) (q (q (w 0x9c1f380330056 0x1cfc007800d0e92 0x1aec3af81c9000a 0x18241144027938e) (w 0x1554015c5670d42 0xeec00887610456 0x1d244e38005004e 0xaa013c6bb001a)) (q (w 0xae1ab842d0776 0x1ce400180310b79 0x92c30087d502de 0xac0d881c5023a) (w 0x52c3b0822b0aaa 0x3c4e38005024e 0x9c35d800d0e92 0xae08c8760804f)))) (q (q (q (w 0x71411a89c50509 0x145c00187510442 0x1cfc1fe800f138e 0x9c3668113000a) (w 0x9c366802b0d76 0x1aec002873f138e 0x1c28e87ce8007 0x9436680d703f2)) (q (w 0x39408a822f02a2 0x30c36d8243109e 0x30438886010bb2 0x24a43a881c70442) (w 0x1428b80110012 0x3c0338359138e 0x343a480030256 0xd43ac40118ebe))) (q (q (w 0xb2c168828908ea 0x21743f1837d04ba 0x1ce41b180ad07a6 0x8ac32487510012) (w 0x1d6c38f80110ec2 0xd64002873f138e 0xc033800d0e92 0x1052008c75f001e)) (q (w 0xa43a8825d0902 0x144c3fd8739027e 0x29406d85550776 0x15436680c901ca) (w 0x440a587610456 0x8c002873f138e 0xc095800f00ce 0x72013c00d0e92))))))))) (q (q (q (q (q (w 0xf4c39c830509e6 0x8e43a8813f0ff6 0x2940138433000e 0x15436680c901ca) (w 0x271c39f822b0046 0x1554007806706b2 0x4ac008814b0ec2 0x1400687490006)) (q (w 0x540a0898e8007 0x59c00281030006 0x89400180210006 0x360028102800f) (w 0x1e3c28c851d0315 0x640cd400f8a56 0x7c159870103b2 0x1c3c003800d0006))) (q (q (w 0x460ff8002800f 0x48400685b5000e 0xf740e84007844a 0x7cc001400d8866) (w 0x5fc08a86bc8033 0x34c1d885750946 0x2514196890103a2 0xbcc0718433085e)) (q (w 0x164c295822107be 0x150c0cd8247038e 0x1c0200ec0050006 0x169200fc5550422) (w 0x12ac3f5877712b2 0x1b6c42385ff095a 0x8cc1188555038e 0x3421840218522)))) (q (q (q (w 0x25409382bf031e 0x65c010811d0d62 0x15844928221082e 0x71c2c2801b051a) (w 0x740cd801f002a 0x1408180070006 0x59c00181ff0dfe 0x5ac2a5400d8006)) (q (w 0xbcc00784850386 0x66c001400f87be 0x91c2c9800e8037 0xc0038543000a) (w 0x3e00181ff001a 0x2438788b90e0d 0x6c007800d000e 0x1c0d58700800f))) (q (q (w 0x34a003c011001e 0xc9c15f81d1095e 0x126c335849c8013 0x440e400d8932) (w 0x8c42bf855f0322 0x8840908013005a 0xacc4928003002a 0xfb4006828d01fa)) (q (w 0xc0ff80050206 0xa000c01b0032 0x6000800d8212 0x3e00283ed0205) (w 0x294012802f0015 0x5c03a86b11006 0x123c28e82ef0242 0x1bfc38581d9001a))))) (q (q (q (w 0x3c297892503fe 0x1c00084e50036 0x150c00281030006 0x139c08140018006) (w 0x7fc0ec400b800a 0x60058000801b 0x6000880f0005 0x582005c59707f5)) (q (w 0x1af435887070222 0x5cc23581ff00ba 0xf7c0058177042e 0xc00385970a86) (w 0x22005c2250566 0x1af2004c597024e 0x88c0ff800900aa 0xc00381030016))) (q (q (w 0x1400082250036 0x213406686a68017 0x147402f85430446 0x2437f86bd0636) (w 0x2c0cd800d03fe 0x411285970206 0x203c0038003000a 0x1408181af0006)) (w 0x7ea001c80d0003 0xc38840018002 0x2 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h27 h28 h32 h44 h52 h58 h59 h63 h64 h76 h92 h108 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2601304 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u92 (R u76 Z1434 76) 92),Z2409,Z3615⟩,⟨(R Z349 u69 69),Z1758,Z2685,Z3827⟩,⟨Z748,(R u101 Z1939 101),(R u57 Z2923 57),(R Z4054 u27 27)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2164 u108 108),(R u63 Z3226 63),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z64 65),(R u32 (R u14 Z1512 14) 32),(R Z2459 u64 64),Z3661⟩,⟨(R u65 Z450 65),Z1801,(R u101 (R u85 Z2742 85) 101),Z3879⟩,⟨(R u32 (R u14 Z793 14) 32),(R u101 Z1995 101),(R u121 Z2940 121),(R Z4098 u60 60)⟩,⟨(R u21 Z1144 21),(R Z2221 u108 108),Z3318,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 (R Z1627 u28 28) 32),(R (R Z2565 u52 52) u58 58),Z3721⟩,⟨(R u76 Z539 76),(R (R Z1844 u44 44) u52 52),Z2795,Z3970⟩,⟨Z899,Z2042,(R u121 Z3028 121),Z4131⟩,⟨(R u32 Z1196 32),(R u14 Z2336 14),Z3424,(R u32 Z1196 32)⟩⟩,⟨⟨(R u76 Z178 76),Z1724,Z2636,Z3778⟩,⟨(R u92 (R u76 Z599 76) 92),(R u101 Z1898 101),(R Z2856 u127 127),Z4017⟩,⟨Z983,Z2064,Z3158,(R Z4165 u60 60)⟩,⟨(R u121 Z1277 121),Z2369,Z3515,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1461 21),Z2417,Z3619⟩,⟨Z403,Z1765,Z2689,Z3832⟩,⟨Z773,Z1958,(R u57 Z2927 57),(R Z4058 u27 27)⟩,⟨(R u85 Z1104 85),Z2168,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u32 (R u14 Z1516 14) 32),Z2475,Z3670⟩,⟨Z469,Z1812,Z2766,Z3883⟩,⟨Z812,(R u101 Z2000 101),(R u121 Z2945 121),(R Z4111 u60 60)⟩,⟨(R u85 Z1159 85),(R u101 Z2304 101),Z3325,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z128 65),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2589,Z3756⟩,⟨(R u76 Z544 76),(R Z1865 u108 108),Z2802,Z3976⟩,⟨Z928,Z2046,(R u121 Z3041 121),(R Z4138 u60 60)⟩,⟨Z1201,(R u14 Z2342 14),Z3452,Z1201⟩⟩,⟨⟨(R u76 Z187 76),Z1729,Z2643,Z3786⟩,⟨(R u14 Z622 14),(R u37 Z1907 37),(R (R Z2881 u52 52) u64 64),Z4025⟩,⟨(R (R Z1013 u28 28) u52 52),(R u121 Z2093 121),(R Z3183 u58 58),(R (R Z1013 u28 28) u52 52)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u63 Z2385 63),Z3524,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1490 85),(R Z2432 u127 127),Z3641⟩,⟨(R u1 Z408 1),Z1782,Z2697,Z3866⟩,⟨Z777,(R u37 Z1971 37),(R u121 Z2931 121),(R (R Z4062 u27 27) u60 60)⟩,⟨(R u85 Z1108 85),(R (R Z2193 u44 44) u59 59),Z3301,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u63 (R u32 Z1557 32) 63),(R Z2486 u108 108),Z3708⟩,⟨(R u76 Z489 76),Z1817,Z2776,(R Z3902 u27 27)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2017,(R u121 Z2976 121),Z4117⟩,⟨(R u85 Z1169 85),(R u101 Z2316 101),Z3331,(R u85 Z1169 85)⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1677 1) 37),Z2593,Z3761⟩,⟨(R u76 Z548 76),(R Z1870 u108 108),(R u63 Z2811 63),(R Z3986 u27 27)⟩,⟨Z936,Z2051,(R Z3099 u108 108),(R Z4145 u60 60)⟩,⟨Z1221,(R u14 Z2347 14),Z3501,Z1221⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z1749,Z2674,Z3792⟩,⟨(R (R Z665 u69 69) u78 78),(R u37 Z1912 37),Z2897,Z4039⟩,⟨(R u92 Z1023 92),(R u121 Z2106 121),Z3198,(R u92 Z1023 92)⟩,⟨(R u92 Z1325 92),(R u63 Z2390 63),Z3564,(R u92 Z1325 92)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u32 Z1501 32),Z2437,Z3653⟩,⟨(R u65 Z441 65),Z1797,(R u37 (R u21 Z2716 21) 37),Z3875⟩,⟨(R u32 Z785 32),(R u101 Z1985 101),(R u121 Z2935 121),Z4082⟩,⟨(R u21 Z1130 21),(R Z2217 u108 108),(R (R Z3312 u96 96) u127 127),(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1596,Z2511,Z3715⟩,⟨(R Z510 u78 78),Z1831,Z2791,Z3914⟩,⟨Z894,Z2028,(R u121 Z2980 121),(R Z4121 u60 60)⟩,⟨(R u32 Z1190 32),Z2325,Z3341,(R u32 Z1190 32)⟩⟩,⟨⟨(R Z163 u12 12),(R u101 (R u65 Z1703 65) 101),(R (R Z2618 u52 52) u59 59),Z3769⟩,⟨Z557,(R u101 Z1890 101),(R u63 Z2823 63),Z3998⟩,⟨Z969,Z2055,(R u63 (R u57 Z3118 57) 63),(R Z4151 u60 60)⟩,⟨Z1235,Z2358,Z3509,Z1235⟩⟩,⟨⟨Z334,Z1754,Z2679,Z3820⟩,⟨(R u14 Z694 14),(R u101 Z1935 101),Z2908,(R Z4047 u60 60)⟩,⟨(R u85 Z1062 85),(R (R Z2140 u44 44) u58 58),Z3207,(R u85 Z1062 85)⟩,⟨Z1393,(R u63 Z2398 63),Z3570,Z1393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u92 (R u76 Z1436 76) 92),Z2412,Z3616⟩,⟨(R Z352 u69 69),Z1760,Z2686,Z3828⟩,⟨Z751,(R u101 Z1940 101),(R u57 Z2924 57),(R Z4055 u27 27)⟩,⟨Z1076,(R Z2165 u108 108),(R u63 Z3227 63),Z1076⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1513 32),(R (R Z2460 u44 44) u64 64),Z3663⟩,⟨Z455,Z1808,Z2753,Z3880⟩,⟨(R u32 Z797 32),(R u101 Z1996 101),(R u121 Z2941 121),Z4106⟩,⟨Z1154,Z2222,Z3319,Z1154⟩⟩,⟨⟨(R u65 Z118 65),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z2567 u52 52) u58 58),Z3722⟩,⟨(R u76 Z541 76),Z1845,Z2796,Z3971⟩,⟨Z901,Z2043,(R u121 Z3029 121),Z4133⟩,⟨(R u32 Z1197 32),(R u14 Z2339 14),Z3425,(R u32 Z1197 32)⟩⟩,⟨⟨(R u76 Z182 76),Z1726,Z2639,Z3780⟩,⟨(R u92 (R u76 Z603 76) 92),(R u101 (R Z1904 u69 69) 101),(R Z2858 u127 127),(R Z4018 u27 27)⟩,⟨Z985,(R u57 Z2067 57),(R (R Z3179 u58 58) u64 64),Z985⟩,⟨Z1282,Z2372,Z3517,Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1470,Z2421,Z3620⟩,⟨Z404,Z1770,Z2690,Z3833⟩,⟨Z774,(R u37 Z1959 37),(R u57 Z2928 57),(R Z4059 u27 27)⟩,⟨(R u85 Z1105 85),(R Z2169 u108 108),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u14 Z1519 14),(R Z2482 u108 108),Z3680⟩,⟨(R u14 Z476 14),Z1813,Z2767,Z3885⟩,⟨(R u76 Z821 76),Z2009,(R u121 Z2973 121),Z4114⟩,⟨(R u85 Z1166 85),(R u101 Z2310 101),Z3326,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2590,Z3758⟩,⟨(R u76 Z545 76),(R Z1866 u108 108),Z2803,Z3977⟩,⟨Z929,Z2047,(R u92 Z3085 92),Z4139⟩,⟨(R u32 Z1202 32),Z2343,Z3456,(R u32 Z1202 32)⟩⟩,⟨⟨Z247,Z1732,Z2644,Z3787⟩,⟨(R u14 Z625 14),(R u37 Z1908 37),(R (R Z2884 u52 52) u64 64),Z4026⟩,⟨(R (R Z1014 u28 28) u52 52),(R u121 Z2096 121),(R (R Z3184 u58 58) u64 64),(R (R Z1014 u28 28) u52 52)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2387,Z3525,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1493 85),(R Z2433 u127 127),Z3644⟩,⟨(R u65 Z434 65),Z1785,Z2698,Z3868⟩,⟨(R u14 Z779 14),(R u37 Z1972 37),(R u121 Z2932 121),(R Z4063 u27 27)⟩,⟨(R u85 Z1109 85),(R (R Z2194 u44 44) u59 59),Z3302,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u63 (R u32 Z1562 32) 63),(R Z2487 u108 108),Z3710⟩,⟨Z495,Z1818,Z2777,Z3906⟩,⟨(R u85 (R u65 Z868 65) 85),Z2019,(R u121 Z2977 121),Z4118⟩,⟨Z1182,(R u101 Z2317 101),Z3333,Z1182⟩⟩,⟨⟨Z151,(R u37 (R u1 Z1678 1) 37),Z2594,Z3762⟩,⟨Z551,(R u37 Z1879 37),Z2812,Z3992⟩,⟨Z943,Z2052,Z3105,Z4146⟩,⟨Z1224,(R u14 Z2348 14),Z3505,Z1224⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1750,Z2675,Z3810⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1932 101),Z2903,Z4042⟩,⟨(R u21 Z1052 21),Z2112,Z3204,(R u21 Z1052 21)⟩,⟨Z1339,(R u63 Z2392 63),Z3566,Z1339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u32 (R u14 Z1503 14) 32),Z2444,Z3654⟩,⟨(R u65 Z443 65),Z1798,(R u37 (R u21 Z2719 21) 37),Z3876⟩,⟨(R u32 Z787 32),(R u101 Z1986 101),(R u121 Z2936 121),Z4083⟩,⟨(R u21 Z1131 21),(R Z2218 u108 108),(R (R Z3314 u96 96) u127 127),(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1601 u96 96) u127 127),(R u121 Z2516 121),Z3716⟩,⟨Z512,(R (R Z1839 u44 44) u52 52),Z2792,(R Z3915 u60 60)⟩,⟨Z896,Z2029,(R u121 Z2981 121),Z4122⟩,⟨(R u32 Z1191 32),Z2329,Z3351,(R u32 Z1191 32)⟩⟩,⟨⟨(R u76 Z172 76),(R u101 (R u65 Z1704 65) 101),(R (R Z2619 u52 52) u59 59),Z3773⟩,⟨Z558,(R u101 Z1891 101),(R u63 Z2824 63),Z4008⟩,⟨Z980,Z2057,(R u121 Z3137 121),(R Z4156 u60 60)⟩,⟨(R u57 Z1242 57),Z2361,Z3510,(R u57 Z1242 57)⟩⟩,⟨⟨Z335,Z1755,Z2681,Z3821⟩,⟨(R u14 Z697 14),(R u101 Z1936 101),Z2909,(R Z4051 u27 27)⟩,⟨(R u85 Z1066 85),(R (R Z2141 u44 44) u58 58),Z3208,(R u85 Z1066 85)⟩,⟨(R u92 (R u76 Z1423 76) 92),(R u63 Z2399 63),Z3596,(R u92 (R u76 Z1423 76) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u92 (R u76 Z1440 76) 92),Z2413,Z3617⟩,⟨Z380,Z1761,Z2687,Z3829⟩,⟨Z771,(R u101 Z1941 101),(R u57 Z2925 57),(R Z4056 u27 27)⟩,⟨(R u21 Z1080 21),(R Z2166 u108 108),(R u63 Z3231 63),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u32 (R u14 Z1514 14) 32),(R (R Z2461 u44 44) u64 64),Z3665⟩,⟨Z459,Z1809,Z2764,Z3881⟩,⟨(R u76 Z808 76),(R u101 Z1997 101),(R u121 Z2942 121),Z4107⟩,⟨(R u85 Z1156 85),Z2276,Z3321,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z126 65),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2579,Z3724⟩,⟨(R u76 Z542 76),Z1850,Z2797,Z3972⟩,⟨Z903,Z2044,(R u121 Z3039 121),Z4134⟩,⟨(R u32 Z1199 32),Z2340,Z3428,(R u32 Z1199 32)⟩⟩,⟨⟨(R u76 Z184 76),Z1727,Z2641,Z3783⟩,⟨(R (R u76 Z613 76) u108 108),Z1905,Z2859,Z4022⟩,⟨Z989,(R u57 Z2076 57),(R (R Z3180 u58 58) u64 64),Z989⟩,⟨Z1288,(R Z2379 u78 78),Z3519,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1481 85),Z2426,Z3632⟩,⟨Z405,Z1773,Z2692,Z3854⟩,⟨Z775,(R u37 Z1961 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4060 u27 27)⟩,⟨(R u85 Z1106 85),Z2170,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u85 Z1106 85)⟩⟩,⟨⟨Z87,(R (R Z1547 u78 78) u96 96),(R Z2483 u108 108),Z3689⟩,⟨(R u14 Z478 14),Z1814,Z2768,Z3886⟩,⟨(R u21 (R u1 Z842 1) 21),Z2011,(R u121 Z2974 121),Z4115⟩,⟨(R u85 Z1167 85),(R u101 Z2311 101),Z3327,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 (R u1 Z1666 1) 37),Z2591,Z3759⟩,⟨(R u76 Z546 76),(R Z1868 u108 108),Z2804,(R Z3978 u60 60)⟩,⟨Z930,Z2048,(R u92 Z3091 92),Z4141⟩,⟨Z1215,(R u14 Z2344 14),Z3460,Z1215⟩⟩,⟨⟨(R Z270 u5 5),Z1734,Z2645,Z3789⟩,⟨Z656,(R u37 Z1910 37),(R (R Z2885 u52 52) u64 64),(R Z4031 u60 60)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u121 Z2100 121),Z3187,(R (R Z1015 u28 28) u52 52)⟩,⟨(R Z1313 u58 58),(R u63 Z2388 63),Z3536,(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1496,(R Z2434 u127 127),Z3645⟩,⟨(R u65 Z437 65),Z1787,Z2699,Z3873⟩,⟨(R u32 (R u14 Z780 14) 32),(R u37 Z1974 37),(R u121 Z2933 121),Z4080⟩,⟨(R u85 Z1111 85),(R (R Z2195 u44 44) u59 59),Z3304,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u63 (R u32 Z1563 32) 63),Z2488,Z3712⟩,⟨(R u76 Z500 76),Z1819,Z2778,Z3907⟩,⟨(R u85 (R u65 Z875 65) 85),Z2022,(R u121 Z2978 121),Z4119⟩,⟨(R u32 Z1187 32),(R u101 Z2320 101),Z3337,(R u32 Z1187 32)⟩⟩,⟨⟨Z157,(R u101 (R u65 Z1692 65) 101),(R (R Z2615 u52 52) u59 59),Z3763⟩,⟨Z554,(R u37 (R Z1888 u5 5) 37),(R u63 Z2814 63),Z3994⟩,⟨Z946,Z2053,(R u63 (R u57 Z3106 57) 63),Z4148⟩,⟨(R Z1229 u96 96),(R u14 Z2349 14),Z3506,(R Z1229 u96 96)⟩⟩,⟨⟨Z300,Z1752,Z2676,Z3816⟩,⟨(R u14 Z678 14),(R u101 Z1933 101),Z2906,Z4044⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2117,Z3205,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u92 Z1368 92),(R u63 Z2394 63),Z3568,(R u92 Z1368 92)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1507,(R (R Z2456 u44 44) u64 64),Z3656⟩,⟨(R u65 Z446 65),Z1799,(R u37 (R u21 Z2720 21) 37),Z3877⟩,⟨(R u32 (R u14 Z791 14) 32),(R u101 Z1987 101),(R u121 Z2937 121),Z4084⟩,⟨(R u21 Z1133 21),(R Z2219 u108 108),(R (R Z3315 u96 96) u127 127),(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1608 32),Z2541,Z3718⟩,⟨Z525,(R (R Z1842 u44 44) u52 52),Z2793,(R Z3965 u27 27)⟩,⟨Z897,Z2030,(R u121 Z2982 121),Z4128⟩,⟨(R u32 Z1193 32),Z2330,Z3357,(R u32 Z1193 32)⟩⟩,⟨⟨Z174,Z1712,Z2623,Z3775⟩,⟨(R u92 (R u76 Z594 76) 92),(R u101 Z1894 101),Z2829,(R Z4011 u60 60)⟩,⟨Z981,Z2060,(R u121 Z3138 121),(R Z4157 u60 60)⟩,⟨(R u57 Z1245 57),Z2366,Z3512,(R u57 Z1245 57)⟩⟩,⟨⟨Z344,Z1756,Z2683,Z3825⟩,⟨Z724,(R u101 Z1937 101),Z2910,(R Z4052 u27 27)⟩,⟨(R u85 Z1068 85),(R Z2142 u58 58),Z3209,(R u85 Z1068 85)⟩,⟨(R u92 (R u76 Z1428 76) 92),(R u63 Z2401 63),Z3613,(R u92 (R u76 Z1428 76) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u92 Z1442 92) u96 96),Z2415,Z3618⟩,⟨Z401,Z1763,Z2688,Z3830⟩,⟨Z772,Z1957,(R u57 Z2926 57),(R Z4057 u27 27)⟩,⟨(R u85 Z1103 85),(R Z2167 u108 108),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1515 32),Z2470,Z3668⟩,⟨(R u14 Z465 14),Z1811,Z2765,Z3882⟩,⟨(R u76 Z810 76),(R u101 Z1998 101),(R u121 Z2944 121),Z4110⟩,⟨(R u85 Z1158 85),Z2299,Z3322,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z127 65),(R (R u32 Z1630 32) u64 64),Z2588,Z3733⟩,⟨(R u76 Z543 76),Z1851,Z2798,Z3974⟩,⟨Z922,Z2045,(R u121 Z3040 121),Z4137⟩,⟨(R u32 Z1200 32),Z2341,Z3451,(R u32 Z1200 32)⟩⟩,⟨⟨(R u76 Z185 76),Z1728,Z2642,Z3784⟩,⟨Z618,(R u37 Z1906 37),(R (R Z2880 u52 52) u64 64),Z4023⟩,⟨(R (R Z1011 u28 28) u52 52),(R u57 Z2080 57),(R (R Z3181 u58 58) u64 64),(R (R Z1011 u28 28) u52 52)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2382,Z3521,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1487 85),(R Z2429 u127 127),Z3635⟩,⟨Z406,Z1774,Z2696,Z3861⟩,⟨Z776,(R u37 Z1970 37),(R u121 Z2930 121),(R Z4061 u27 27)⟩,⟨(R u85 Z1107 85),(R (R Z2191 u44 44) u59 59),(R u63 (R Z3237 u59 59) 63),(R u85 Z1107 85)⟩⟩,⟨⟨Z88,Z1553,(R Z2484 u108 108),Z3707⟩,⟨Z479,Z1815,Z2771,Z3897⟩,⟨(R u21 (R u1 Z849 1) 21),Z2016,(R u121 Z2975 121),Z4116⟩,⟨(R u85 Z1168 85),(R u101 Z2313 101),Z3328,(R u85 Z1168 85)⟩⟩,⟨⟨Z139,(R u37 (R u1 Z1672 1) 37),Z2592,Z3760⟩,⟨(R u76 Z547 76),(R Z1869 u108 108),Z2806,(R Z3985 u27 27)⟩,⟨Z932,Z2049,(R u92 Z3096 92),Z4144⟩,⟨Z1218,(R u14 Z2345 14),Z3500,Z1218⟩⟩,⟨⟨Z289,Z1735,Z2646,Z3791⟩,⟨Z657,(R u37 Z1911 37),Z2887,(R Z4034 u27 27)⟩,⟨(R u92 Z1020 92),(R u121 Z2102 121),Z3194,(R u92 Z1020 92)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2389,Z3563,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z35,Z1500,Z2435,Z3651⟩,⟨(R u65 Z440 65),Z1796,(R u37 (R u21 Z2710 21) 37),Z3874⟩,⟨(R u14 Z781 14),Z1983,(R u121 Z2934 121),Z4081⟩,⟨(R u85 Z1112 85),Z2214,Z3307,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z99 1),Z1591,(R u57 Z2490 57),Z3713⟩,⟨(R u76 Z501 76),Z1825,Z2790,Z3911⟩,⟨Z883,Z2025,(R u121 Z2979 121),Z4120⟩,⟨Z1188,(R u101 Z2322 101),Z3339,Z1188⟩⟩,⟨⟨Z160,(R u101 (R u65 Z1698 65) 101),(R (R Z2616 u52 52) u59 59),Z3764⟩,⟨Z555,(R u101 Z1889 101),(R u63 Z2815 63),Z3996⟩,⟨(R Z962 u27 27),Z2054,(R u63 (R u57 Z3117 57) 63),Z4150⟩,⟨(R Z1230 u96 96),Z2356,Z3508,(R Z1230 u96 96)⟩⟩,⟨⟨Z331,Z1753,Z2678,Z3817⟩,⟨(R u14 Z692 14),(R u101 Z1934 101),Z2907,Z4046⟩,⟨(R u85 Z1060 85),(R (R Z2138 u44 44) u58 58),Z3206,(R u85 Z1060 85)⟩,⟨(R u92 Z1375 92),Z2395,Z3569,(R u92 Z1375 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z1511 32),(R (R Z2458 u44 44) u64 64),Z3658⟩,⟨(R u65 Z449 65),Z1800,(R u101 (R u85 Z2736 85) 101),Z3878⟩,⟨(R u14 Z792 14),(R u101 Z1988 101),(R u121 Z2939 121),(R Z4097 u60 60)⟩,⟨(R u21 Z1140 21),(R Z2220 u108 108),Z3317,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1609 32),(R (R Z2563 u52 52) u58 58),Z3719⟩,⟨(R (R Z533 u12 12) u27 27),(R (R Z1843 u44 44) u52 52),Z2794,Z3969⟩,⟨Z898,Z2034,(R u121 Z3027 121),(R Z4130 u60 60)⟩,⟨Z1194,(R u14 Z2333 14),Z3378,Z1194⟩⟩,⟨⟨(R u76 Z176 76),Z1723,Z2630,Z3776⟩,⟨(R u92 (R u76 Z597 76) 92),(R u101 Z1895 101),Z2838,(R Z4012 u60 60)⟩,⟨Z982,Z2061,(R Z3155 u127 127),(R Z4162 u60 60)⟩,⟨(R u121 Z1274 121),Z2367,Z3514,(R u121 Z1274 121)⟩⟩,⟨⟨(R Z347 u69 69),Z1757,Z2684,Z3826⟩,⟨Z747,(R u101 Z1938 101),Z2911,(R Z4053 u27 27)⟩,⟨(R u85 Z1069 85),Z2150,Z3210,(R u85 Z1069 85)⟩,⟨(R u92 (R u76 Z1430 76) 92),(R u63 Z2402 63),Z3614,(R u92 (R u76 Z1430 76) 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
