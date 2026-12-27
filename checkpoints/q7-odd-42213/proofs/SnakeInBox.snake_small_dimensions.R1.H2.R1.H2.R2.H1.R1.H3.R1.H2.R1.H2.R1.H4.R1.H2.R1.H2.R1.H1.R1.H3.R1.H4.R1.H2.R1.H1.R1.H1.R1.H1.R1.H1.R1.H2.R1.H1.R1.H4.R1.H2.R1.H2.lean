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
private def s2692197 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (lf 1053944579064430754) (lf 132505178595473) (lf 1657386792527724592)) (node (node (lf 13490069641) (lf 13087703092) (lf 13490069641) (lf 13490069641)) (lf 29140480991253) (lf 16846151899) (lf 1135045110511911098)) (node (node (lf 10671546515) (lf 126459138850916) (lf 10671546515) (lf 10671546515)) (lf 46734143692805) (lf 1585320401457348640) (lf 3178789)) (node (lf 319523) (lf 1695949) (lf 136905372803273) (lf 3473749))) (node (node (node (lf 4630585349) (lf 138548129792016) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 6107619411) (lf 811091)) (node (node (lf 783713206245908614) (lf 14362001475) (lf 783713206245908614) (lf 783713206245908614)) (lf 20804059158) (lf 68725718556749) (lf 9445872513899808129212)) (node (node (lf 1269787) (lf 16644964464) (lf 1269787) (lf 1269787)) (lf 125908377182341) (lf 106993846205060452603936802) (lf 3457327)) (node (lf 88253503491431971867082756) (lf 14027432133) (lf 1941613) (lf 3490145))) (node (node (node (lf 7231862348606289805445) (lf 12080021539) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1450033) (lf 1531274456545656852) (lf 1859795)) (node (node (lf 12013707411) (lf 16913031292) (lf 12013707411) (lf 12013707411)) (lf 8389107771) (lf 6510338139) (lf 3195139)) (node (lf 6241624097) (lf 98531217821735768159698950) (lf 1892455) (lf 3522875)) (node (lf 6912548903) (lf 7449731143) (lf 132507057627309) (lf 3539303))) (node (node (node (lf 7305658333200028598407) (lf 16912769148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030833297) (lf 122609976533143) (lf 16577781975)) (node (node (lf 14295408787) (lf 138552693194836) (lf 14295408787) (lf 14295408787)) (lf 175925887369248) (lf 123710025162959) (lf 3293449)) (node (lf 1318945) (lf 44535120453641) (lf 132506789404901) (lf 3375433)) (node (lf 1333088032240467976) (lf 1712209) (lf 132507192058031) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (lf 7315267629) (lf 123709085556881) (lf 141303419347153)) (node (node (lf 3020038157) (lf 123157382692916) (lf 3020038157) (lf 3020038157)) (lf 1387137825643986964) (lf 9224371956933029675162) (lf 1711436586065559612)) (node (node (lf 14429642887) (lf 138553766936676) (lf 14429642887) (lf 14429642887)) (lf 97926090784102505085681668) (lf 123710025212113) (lf 3309863)) (node (lf 1368227) (lf 1794255) (lf 9150666052579048063144) (lf 3408215))) (node (node (node (lf 4630814725) (lf 10603749406) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 14698586323) (lf 2023669)) (node (node (lf 82209907429036952849055752) (lf 15301640259) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 2039989) (lf 123709890978005) (lf 25636585582)) (node (lf 102815008776339) (lf 8412670172895966150788) (lf 1603340847750594628) (lf 3473717)) (node (lf 125906229469349) (lf 14832738501) (lf 68727060930637) (lf 3342691))) (node (node (node (lf 1543626759) (lf 1597603) (lf 1543626759) (lf 1543626759)) (lf 7583703087) (lf 990909030104334484) (lf 16980582645)) (node (node (lf 12013756563) (lf 125357748158536) (lf 12013756563) (lf 12013756563)) (lf 499757) (lf 6510338127) (lf 3293443)) (node (lf 10478164998020239884300) (lf 127008023060679) (lf 1612345298024710182) (lf 3473729)) (node (lf 88859811084653856798556166) (lf 100949364644900102929432590) (lf 8855504637150434525356) (lf 3342701))) (node (node (node (lf 22541129293829) (lf 109962437656616) (lf 22541129293829) (lf 22541129293829)) (lf 1466419) (lf 1108003719927611542) (lf 16712114409)) (node (node (lf 14295670933) (lf 14362173526) (lf 14295670933) (lf 14295670933)) (lf 565315) (lf 122609976598687) (lf 3490067)) (node (lf 2214846481) (lf 1477220814650114056) (lf 136905372803303) (lf 3490121)) (node (lf 15637815465) (lf 62127843418185) (lf 1080995317913600174) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 109960827043856) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 132506252353681) (lf 9445818464107210014896)) (node (node (lf 112161729912964) (lf 15772057652) (lf 112161729912964) (lf 112161729912964)) (lf 12685058213) (lf 68725718605909) (lf 141304224768221)) (node (node (lf 10134659209) (lf 16644882534) (lf 10134659209) (lf 10134659209)) (lf 125907840344261) (lf 1153045214564942032) (lf 3457321)) (node (lf 29140078370853) (lf 5436448837) (lf 893035) (lf 3539287))) (node (node (node (lf 11074084997) (lf 117658348077086) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 14698569875) (lf 2007219)) (node (node (lf 7674638256168252850316) (lf 876611) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11585104750433446281242) (lf 139103322218709) (lf 141304224751857)) (node (lf 119859250970779) (lf 56630687899719) (lf 130307766132933) (lf 3408183)) (node (lf 125906229436549) (lf 14832738445) (lf 110016382146554406048989228) (lf 3457381))) (node (node (node (lf 10134560903) (lf 15033720928) (lf 10134560903) (lf 10134560903)) (lf 7583703085) (lf 1098999269653250196) (lf 16980549861)) (node (node (lf 3556941843) (lf 138551887888456) (lf 3556941843) (lf 3556941843)) (lf 139100906021045) (lf 6376087583) (lf 3391749)) (node (lf 10551960966121102950414) (lf 118211393151111) (lf 127008828350631) (lf 3178821)) (node (lf 1035923583082487970) (lf 14027448463) (lf 7584211047) (lf 3375473))) (node (node (node (lf 9731907719) (lf 125355600674856) (lf 9731907719) (lf 9731907719)) (lf 483379) (lf 6376104027) (lf 1024123)) (node (node (lf 2080563219) (lf 138552827412566) (lf 2080563219) (lf 2080563219)) (lf 1614019) (lf 1008928926440472734) (lf 3293463)) (node (lf 794657) (lf 128107132035271) (lf 136904835915945) (lf 3244363)) (node (lf 1417379) (lf 53331750363153) (lf 62129856946225) (lf 3391869)))) (node (node (node (node (lf 873787397950718084) (lf 125353990062096) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185293) (lf 1728595) (lf 9445818463007429755056)) (node (node (lf 96217938927759) (lf 13422362691) (lf 96217938927759) (lf 96217938927759)) (lf 3422871575) (lf 68725987057749) (lf 139104127525053)) (node (node (lf 1319061) (lf 2031723) (lf 1319061) (lf 1319061)) (lf 125907571875973) (lf 1153045214564843680) (lf 3195179)) (node (lf 55528894308389) (lf 7315497029) (lf 1941739) (lf 3375457))) (node (node (node (lf 13221601413) (lf 131951999451166) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 1531274456545771588) (lf 2023603)) (node (node (lf 1543675923) (lf 16107724912) (lf 1543675923) (lf 1543675923)) (lf 16845856923) (lf 1135030266232520908) (lf 141304157634800)) (node (lf 6241345557) (lf 47834057990151) (lf 8707908163813707907236) (lf 3522871)) (node (lf 1368103) (lf 5436465223) (lf 132507057823949) (lf 3408231))) (node (node (node (lf 13355835527) (lf 1925283) (lf 13355835527) (lf 13355835527)) (lf 7583703057) (lf 1540282755446358038) (lf 16443547829)) (node (node (lf 5704425477) (lf 126458065109076) (lf 5704425477) (lf 5704425477)) (lf 4094042145) (lf 6375989279) (lf 3522821)) (node (lf 8191075032088930599054) (lf 8486466154191170060422) (lf 8781695141208057757862) (lf 3211591)) (node (lf 26940786663433) (lf 16040845519) (lf 7449927759) (lf 3482023))) (node (node (node (lf 9731907717) (lf 131952670539816) (lf 9731907717) (lf 9731907717)) (lf 12550824083) (lf 14967087323) (lf 1007675)) (node (node (lf 47830836371463) (lf 15772418144) (lf 47830836371463) (lf 47830836371463)) (lf 1613893) (lf 53332690051105) (lf 3359007)) (node (lf 123705863954577) (lf 1044945627757707400) (lf 132506789388457) (lf 3359055)) (node (lf 1532079) (lf 132505178595529) (lf 1657386792662171696) (lf 3506557))))) (node (node (node (node (node (lf 548871) (lf 3441023) (lf 548871) (lf 548871)) (lf 1417261) (lf 123709085556937) (lf 141303419363565)) (node (node (lf 110512261177481) (lf 109963242962996) (lf 110512261177481) (lf 110512261177481)) (lf 33538661720085) (lf 14967070875) (lf 2072701)) (node (node (lf 14429642899) (lf 15772450916) (lf 14429642899) (lf 14429642899)) (lf 55530236715013) (lf 12986944728738600452128) (lf 3309861)) (node (lf 417827) (lf 1679555) (lf 136905372803241) (lf 3490133))) (node (node (node (lf 4630618117) (lf 10940039198) (lf 4630618117) (lf 4630618117)) (lf 8707709976289488437388) (lf 5839151123) (lf 811059)) (node (node (lf 927837190414786694) (lf 14362894422) (lf 927837190414786694) (lf 927837190414786694)) (lf 170427658059798) (lf 6241820749) (lf 9335178535360133824700)) (node (node (lf 3959676955) (lf 138554572243056) (lf 3959676955) (lf 3959676955)) (lf 7822338331541218279556) (lf 15504023779) (lf 3375413)) (node (lf 88255274378863047984037892) (lf 14832771277) (lf 68727060930661) (lf 3514795))) (node (node (node (lf 1105927) (lf 12080930868) (lf 1105927) (lf 1105927)) (lf 3288719401) (lf 121510330785989) (lf 1859763)) (node (node (lf 10403111059) (lf 116561655005256) (lf 10403111059) (lf 10403111059)) (lf 4094074925) (lf 53332690001999) (lf 3227907)) (node (lf 4093812749) (lf 118211393167559) (lf 56631493189671) (lf 3375425)) (node (lf 56627600613383) (lf 5302181903) (lf 139104127590605) (lf 3178861))) (node (node (node (lf 1122313) (lf 98967321215016) (lf 1122313) (lf 1122313)) (lf 132503030800529) (lf 1108007568553951430) (lf 17249018103)) (node (node (lf 117110136283283) (lf 123159664394326) (lf 117110136283283) (lf 117110136283283)) (lf 21475229728) (lf 123710025162911) (lf 3244303)) (node (lf 2214846481) (lf 44535120437257) (lf 136904835916005) (lf 3408201)) (node (lf 1333091880732508168) (lf 53331750412361) (lf 132507191861423) (lf 3506547)))) (node (node (node (node (lf 1335429) (lf 92368640737296) (lf 1335429) (lf 1335429)) (lf 7315234853) (lf 132506252353737) (lf 141303419347121)) (node (node (lf 5167521805) (lf 125356405981236) (lf 5167521805) (lf 5167521805)) (lf 11363464594523139899412) (lf 1810525) (lf 14020088513050138345532)) (node (node (lf 118208171532435) (lf 15435915366) (lf 118208171532435) (lf 118208171532435)) (lf 97926681079912863791333380) (lf 123710025212065) (lf 3375401)) (node (lf 1466531) (lf 1794243) (lf 8855486620552901755048) (lf 3424599))) (node (node (node (lf 78582687194285503361908741) (lf 13087522846) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7449468967) (lf 14295916691) (lf 2056437)) (node (node (lf 6493974569610265067656) (lf 15302418532) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 2039977) (lf 139103322218715) (lf 25636585566)) (node (lf 120407194820755) (lf 1630279) (lf 1603340847750594596) (lf 3506485)) (node (lf 125905424130181) (lf 15906480325) (lf 68727060930605) (lf 3375461))) (node (node (node (lf 2617434119) (lf 13423108168) (lf 2617434119) (lf 2617434119)) (lf 3288703017) (lf 1098999269653364884) (lf 16712114405)) (node (node (lf 14161240211) (lf 126457259802696) (lf 14161240211) (lf 14161240211)) (lf 8389107757) (lf 6510338079) (lf 3318163)) (node (lf 1302559) (lf 118210990497927) (lf 1612349146650951718) (lf 3506497)) (node (lf 127005338443943) (lf 14027448519) (lf 9298240007368015970476) (lf 3211631))) (node (node (node (lf 40134925950981) (lf 116559507521576) (lf 40134925950981) (lf 40134925950981)) (lf 434227) (lf 1108007568553853078) (lf 17249018089)) (node (node (lf 117110136283269) (lf 15772336214) (lf 117110136283269) (lf 117110136283269)) (lf 581699) (lf 1008928926708973774) (lf 3162391)) (node (lf 6509830175) (lf 1477224663142154248) (lf 132506789404873) (lf 3539273)) (node (lf 385069) (lf 62128917192781) (lf 1076488969238724782) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 116557896908816) (lf 1597575) (lf 1597575)) (lf 11879686285) (lf 8855446076609906966728) (lf 8892402629997261095088)) (node (node (lf 9961593097067841052678) (lf 131953475846196) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 12685058197) (lf 6241869909) (lf 139105067049149)) (node (node (lf 1237141) (lf 138553901154406) (lf 1237141) (lf 1237141)) (lf 112713432342661) (lf 1013431976714698912) (lf 3506473)) (node (lf 24741763391493) (lf 6241787981) (lf 909419) (lf 3359067))) (node (node (node (lf 13221568645) (lf 123155906297886) (lf 13221568645) (lf 13221568645)) (lf 16040468655) (lf 8043744303020015894674) (lf 2056439)) (node (node (lf 7674638256168252850312) (lf 1925187) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685107355) (lf 139103322218701) (lf 141304224751841)) (node (lf 119859250946194) (lf 47833655336967) (lf 128108474179749) (lf 3424567)) (node (lf 6641602578041397330052) (lf 15906480269) (lf 110016824881924623630434348) (lf 3506533))) (node (node (node (lf 11208302727) (lf 15302156388) (lf 11208302727) (lf 11208302727)) (lf 3288670225) (lf 1761367) (lf 16980549845)) (node (node (lf 5704425491) (lf 117661971955796) (lf 5704425491) (lf 5704425491)) (lf 139100905971885) (lf 6376054863) (lf 3416479)) (node (lf 88521357615255) (lf 127008023044231) (lf 131407143297191) (lf 3227973)) (node (lf 1384489) (lf 14966972615) (lf 62129856897071) (lf 3408241))) (node (node (node (lf 110510650499207) (lf 126455112319016) (lf 110510650499207) (lf 110510650499207)) (lf 417811) (lf 8255152219) (lf 8389615707)) (node (node (lf 47830836371475) (lf 125359358771296) (lf 47830836371475) (lf 47830836371475)) (lf 1630403) (lf 1004422578034032798) (lf 3375389)) (node (lf 6509830161) (lf 114912455614601) (lf 128108608430249) (lf 3293515)) (node (lf 1532077) (lf 62127843385361) (lf 62129856716849) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 126453501706256) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 5839167571) (lf 1007715)) (node (node (lf 113810124972175) (lf 13423370312) (lf 113810124972175) (lf 113810124972175)) (lf 20804157478) (lf 6510321749) (lf 9445872513900345131228)) (node (node (lf 1220745) (lf 2031851) (lf 1220745) (lf 1220745)) (lf 125908377247941) (lf 1153045214430625952) (lf 3244331)) (node (lf 55528088969221) (lf 7315628109) (lf 1958123) (lf 3408225))) (node (node (node (lf 11074183301) (lf 16644292638) (lf 11074183301) (lf 11074183301)) (lf 12819226767) (lf 1531274456545771540) (lf 2056419)) (node (node (lf 82814444134824463330082835) (lf 2031683) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1548349) (lf 1135028616763703500) (lf 141304157569248)) (node (lf 6241624091) (lf 56630687883271) (lf 9003056068993060733092) (lf 3359035)) (node (lf 3154452519) (lf 6376005711) (lf 132507057823917) (lf 3424615))) (node (node (node (lf 11208417415) (lf 16107462768) (lf 11208417415) (lf 11208417415)) (lf 132503030849705) (lf 1540278906820018198) (lf 16443416757)) (node (node (lf 5704687637) (lf 15772319828) (lf 5704687637) (lf 5704687637)) (lf 175925887369248) (lf 105784551419033653416149022) (lf 3547567)) (node (lf 8191210140627843104918) (lf 8486466157489704943750) (lf 9076843046387410583718) (lf 3227975)) (node (lf 26940786647049) (lf 14966972559) (lf 7449927727) (lf 3506545))) (node (node (node (lf 11342520453) (lf 16644374568) (lf 11342520453) (lf 11342520453)) (lf 837768498751226002) (lf 16846135515) (lf 8255135803)) (node (node (lf 5838725143) (lf 131956428636256) (lf 5838725143) (lf 5838725143)) (lf 46734412161093) (lf 53332689952801) (lf 3440927)) (node (lf 15100813457) (lf 1044949476249747592) (lf 136904835899593) (lf 3375445)) (node (lf 1925295) (lf 114912858284177) (lf 13577312605488510795824) (lf 3539325))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473791) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703013) (lf 132505178579145) (lf 141303419363537)) (node (node (lf 13490266249) (lf 116560312827956) (lf 13490266249) (lf 13490266249)) (lf 1387141674136125476) (lf 14698569883) (lf 1711436586065690716)) (node (node (lf 10671546503) (lf 131956697071716) (lf 10671546503) (lf 10671546503)) (lf 55531042086981) (lf 1585320401457250336) (lf 3211559)) (node (lf 811043) (lf 1794253) (lf 132506789159081) (lf 3539285))) (node (node (node (lf 2483200005) (lf 92369580261406) (lf 2483200005) (lf 2483200005)) (lf 1433647) (lf 6107586579) (lf 679987)) (node (node (lf 927837191354310790) (lf 15033172035) (lf 927837191354310790) (lf 927837191354310790)) (lf 1482921) (lf 8389369941) (lf 9445872510601273245884)) (node (node (lf 6107160603) (lf 16913465468) (lf 6107160603) (lf 6107160603)) (lf 8412634141899923931268) (lf 8634112179769926238370) (lf 3391797)) (node (lf 99517413531813) (lf 15906513101) (lf 62129722662989) (lf 3539297))) (node (node (node (lf 1543577607) (lf 548899) (lf 1543577607) (lf 1543577607)) (lf 26941189333009) (lf 121510330671253) (lf 1728691)) (node (node (lf 12013723795) (lf 117661166649416) (lf 12013723795) (lf 12013723795)) (lf 499765) (lf 6510338135) (lf 3252619)) (node (lf 6241624085) (lf 127007486189767) (lf 1612349146651181126) (lf 3408193)) (node (lf 6912598055) (lf 7449862223) (lf 139104127590573) (lf 3195245))) (node (node (node (lf 22541129293831) (lf 11274838056) (lf 22541129293831) (lf 22541129293831)) (lf 797232803100295312) (lf 999917328870719638) (lf 16712130793)) (node (node (lf 12147925125) (lf 125358687682646) (lf 12147925125) (lf 12147925125)) (lf 175925887369248) (lf 123710025097375) (lf 3457297)) (node (lf 270367) (lf 1477224663142154308) (lf 128108608659657) (lf 3424585)) (node (lf 1333091880732491784) (lf 62127843434569) (lf 131407143362735) (lf 3539315)))) (node (node (node (node (lf 1597573) (lf 98965710602256) (lf 1597573) (lf 1597573)) (lf 7315365933) (lf 123709085524113) (lf 141303419314385)) (node (node (lf 3020005381) (lf 126455917625396) (lf 3020005381) (lf 3020005381)) (lf 1387141674136010772) (lf 53332555817045) (lf 14020088513050138345532)) (node (node (lf 118208171532423) (lf 15772467302) (lf 118208171532423) (lf 118208171532423)) (lf 97926681115943859833552900) (lf 141302345490641) (lf 3408169)) (node (lf 1859747) (lf 1053962173398220994) (lf 9150634525732254580904) (lf 3473751))) (node (node (node (lf 9463472261) (lf 109961766567966) (lf 9463472261) (lf 9463472261)) (lf 11142328842871013425166) (lf 14698602707) (lf 2007267)) (node (node (lf 7674566190327676371080) (lf 15435874371) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16644473000) (lf 139103053766869) (lf 25636487262)) (node (lf 102265185853586) (lf 47834058006599) (lf 1603336999258325028) (lf 3522869)) (node (lf 125906229502117) (lf 13758931085) (lf 62129722466349) (lf 3391845))) (node (node (node (lf 4764917767) (lf 14228414548) (lf 4764917767) (lf 4764917767)) (lf 26941055115281) (lf 1098995421161226388) (lf 16712114389)) (node (node (lf 7748434236364146507923) (lf 131954818023496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1024061) (lf 6376087639) (lf 3326211)) (node (lf 10551960966121102983190) (lf 127007083520135) (lf 13208364209366475784230) (lf 3522881)) (node (lf 127005338427527) (lf 14966989007) (lf 9298226494919463764140) (lf 3285391))) (node (node (node (lf 40134926016521) (lf 117659019165736) (lf 40134926016521) (lf 40134926016521)) (lf 3959857203) (lf 9076798001593970114710) (lf 1153058410315284712)) (node (node (lf 954862087049461892) (lf 131955757547606) (lf 954862087049461892) (lf 954862087049461892)) (lf 680003) (lf 1008928926708973726) (lf 3211543)) (node (lf 270353) (lf 1477224663142137864) (lf 132506789404841) (lf 3162443)) (node (lf 10994736881380318609442) (lf 53331750395921) (lf 1974385) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 117657408552976) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 8855378520966094717072) (lf 9445818464107209818288)) (node (node (lf 87420906365063) (lf 16644472884) (lf 87420906365063) (lf 87420906365063)) (lf 12148056213) (lf 8389369947) (lf 141304224653533)) (node (node (lf 1319063) (lf 16107044971) (lf 1319063) (lf 1319063)) (lf 125908377215173) (lf 1153045214564941984) (lf 3522857)) (node (lf 55528357437477) (lf 7315529805) (lf 876643) (lf 3211615))) (node (node (node (lf 10000375941) (lf 125354929586206) (lf 10000375941) (lf 10000375941)) (lf 12819226791) (lf 1744981) (lf 2023651)) (node (node (lf 7674638256168252833928) (lf 1597547) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819325083) (lf 139103053717709) (lf 141304224686305)) (node (lf 2214813717) (lf 56629748359175) (lf 9003074085041039229124) (lf 3473719)) (node (lf 8412526040113757855906) (lf 8707854109071898083468) (lf 110016824868412175078228012) (lf 3539301))) (node (node (node (lf 13355786375) (lf 15436374118) (lf 13355786375) (lf 13355786375)) (lf 7583703081) (lf 52232641372183) (lf 16980549813)) (node (node (lf 46732801122323) (lf 123159530176596) (lf 46732801122323) (lf 46732801122323)) (lf 103916332548268) (lf 52232641437727) (lf 3449251)) (node (lf 122606218043535) (lf 7896134315035445444742) (lf 9076870068535266394310) (lf 3293509)) (node (lf 26940786663461) (lf 16040714439) (lf 7584211023) (lf 3441009))) (node (node (node (lf 11342520455) (lf 11275165736) (lf 11342520455) (lf 11342520455)) (lf 12550840499) (lf 6376087635) (lf 8389615675)) (node (node (lf 5838659603) (lf 126458870415456) (lf 5838659603) (lf 5838659603)) (lf 1728707) (lf 1843297) (lf 3440925)) (node (lf 10805829777) (lf 1044949476249747652) (lf 136905372803301) (lf 3342667)) (node (lf 1925293) (lf 62128917192721) (lf 62129722499121) (lf 3441021)))) (node (node (node (node (lf 1409359877) (lf 131951059927056) (lf 1409359877) (lf 1409359877)) (lf 12684992653) (lf 6107603027) (lf 1007699)) (node (node (lf 113810124955783) (lf 14227767363) (lf 113810124955783) (lf 113810124955783)) (lf 20804157462) (lf 6510321741) (lf 9445872513900345131196)) (node (node (lf 1319049) (lf 16912449643) (lf 1319049) (lf 1319049)) (lf 117111747289221) (lf 1859683) (lf 3309867)) (node (lf 55528894341157) (lf 7315496973) (lf 1925347) (lf 3440993))) (node (node (node (lf 13221666949) (lf 138549069316126) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 1531270608053633044) (lf 2056403)) (node (node (lf 10134659219) (lf 2031811) (lf 10134659219) (lf 10134659219)) (lf 4094124085) (lf 1826911) (lf 3162371)) (node (lf 4093911061) (lf 98530627489893313900199942) (lf 9003074083391570215076) (lf 3391803)) (node (lf 56628003282983) (lf 7449747535) (lf 139104396091597) (lf 3457383))) (node (node (node (lf 13355901063) (lf 2031651) (lf 13355901063) (lf 13355901063)) (lf 132503030849681) (lf 1540282755446259734) (lf 16712130791)) (node (node (lf 46732801122309) (lf 131955623329876) (lf 46732801122309) (lf 46732801122309)) (lf 21475328048) (lf 123710025195735) (lf 3383707)) (node (lf 8191210140627843072142) (lf 1646665) (lf 9076870068535266164902) (lf 3293511)) (node (lf 10920688686960707141640) (lf 16040714383) (lf 110620845065368920025317422) (lf 3539313))) (node (node (node (lf 13490004101) (lf 138549740404776) (lf 13490004101) (lf 13490004101)) (lf 1482805) (lf 14832853147) (lf 16980599003)) (node (node (lf 5838659591) (lf 16644833376) (lf 5838659591) (lf 5838659591)) (lf 55530505183301) (lf 53332555735073) (lf 3490079)) (node (lf 123156108132496) (lf 1044949476249731208) (lf 136904835899561) (lf 3391829)) (node (lf 1532067) (lf 132506252353743) (lf 13577312605488510795824) (lf 3359103))))) (node (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (lf 4094042157) (lf 132506252353741) (lf 132507057856721)) (node (node (lf 7379454313395251101828) (lf 117659824472116) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1387141674136125460) (lf 16846119067) (lf 1711436586065690684)) (node (node (lf 14429708439) (lf 16644866148) (lf 14429708439) (lf 14429708439)) (lf 55531042021381) (lf 1585320401323032608) (lf 3227943)) (node (lf 1351843) (lf 1695939) (lf 136904835670185) (lf 3359063))) (node (node (node (lf 4630683653) (lf 98966650126366) (lf 4630683653) (lf 4630683653)) (lf 3288719399) (lf 14430150867) (lf 1666398938913718322)) (node (node (lf 18143082831881) (lf 15033983072) (lf 18143082831881) (lf 18143082831881)) (lf 16711590057) (lf 8389369933) (lf 210014909087838)) (node (lf 6107389979) (lf 8412670170696942895236) (lf 1876069) (lf 3424565)) (node (lf 125905692598437) (lf 14027432077) (lf 62129722662957) (lf 3195235))) (node (node (node (lf 4764803079) (lf 1335363) (lf 4764803079) (lf 4764803079)) (lf 62125695688745) (lf 1098999269653364932) (lf 9224480056518695862450)) (node (node (lf 14161207443) (lf 123158724870216) (lf 14161207443) (lf 14161207443)) (lf 8389107765) (lf 53332690001951) (lf 3260675)) (node (lf 10478164998020239933460) (lf 113812943986823) (lf 1612349146651181094) (lf 3440961)) (node (lf 6912532487) (lf 7449731087) (lf 130307497500845) (lf 3309933))) (node (node (node (lf 40134925950983) (lf 13087604776) (lf 40134925950983) (lf 40134925950983)) (lf 1080961229026328744) (lf 1108007568553951382) (lf 17249018101)) (node (node (lf 14295408773) (lf 126458199326806) (lf 14295408773) (lf 14295408773)) (lf 1597507) (lf 122610245099679) (lf 3391763)) (node (lf 6509830175) (lf 12101424440460528091144) (lf 128108608659625) (lf 3457353)) (node (lf 11879653543) (lf 53331750395977) (lf 1080995317913796814) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 9664225296) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 132505178546321) (lf 9445818464107210014928)) (node (node (lf 94567664820356) (lf 12080472116) (lf 94567664820356) (lf 94567664820356)) (lf 12148170901) (lf 6510321755) (lf 1711436585126035516)) (node (node (lf 963857191810515078) (lf 131956831289446) (lf 963857191810515078) (lf 963857191810515078)) (lf 117111747322053) (lf 123710025113761) (lf 3424553)) (node (lf 1351717) (lf 1679437) (lf 9150666052578913616040) (lf 3490135))) (node (node (node (lf 10000343173) (lf 116558836432926) (lf 10000343173) (lf 10000343173)) (lf 11879702695) (lf 14430134419) (lf 2007251)) (node (node (lf 7674638247921714299016) (lf 15436636262) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8254890043) (lf 123709890928845) (lf 210014909087838)) (node (lf 119857371898002) (lf 56630151028807) (lf 1603340847750348836) (lf 3359031)) (node (lf 125905692565637) (lf 15906611405) (lf 110016824881924623630630956) (lf 3424613))) (node (node (node (lf 4765048839) (lf 14362632278) (lf 4765048839) (lf 4765048839)) (lf 62125695672361) (lf 9003002017000365523092) (lf 16712114357)) (node (node (lf 1220629) (lf 16644636744) (lf 1220629) (lf 1220629)) (lf 8389107765) (lf 52232909938719) (lf 3350935)) (node (lf 10551960966121102983182) (lf 127008023109831) (lf 128108608413863) (lf 3547567)) (node (lf 783718705347707014) (lf 16040730831) (lf 1957999) (lf 3342703))) (node (node (node (lf 9740205138888510980100) (lf 123156577386536) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3557187603) (lf 1794139) (lf 2056315)) (node (node (lf 1237015) (lf 16644751446) (lf 1237015) (lf 1237015)) (lf 811075) (lf 1008928926708908190) (lf 3277079)) (node (lf 6509830161) (lf 114912455614661) (lf 136904835915977) (lf 3195211)) (node (lf 1433773) (lf 62128917192777) (lf 62129856946257) (lf 3375485)))) (node (node (node (node (lf 1597587) (lf 123154966773776) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 8855446076609906966672) (lf 9445818464106941382832)) (node (node (lf 113809185431687) (lf 138550545711156) (lf 113809185431687) (lf 113809185431687)) (lf 9002857884217955877012) (lf 53332555767885) (lf 141304224522429)) (node (node (lf 1237129) (lf 16108052592) (lf 1237129) (lf 1237129)) (lf 117111478853765) (lf 9445746397716005126304) (lf 3162411)) (node (lf 29139809902597) (lf 6241755205) (lf 1007723) (lf 3318163))) (node (node (node (lf 11074117765) (lf 126454441230366) (lf 11074117765) (lf 11074117765)) (lf 11745419407) (lf 51132995510293) (lf 2023635)) (node (node (lf 1204243) (lf 16107044931) (lf 1204243) (lf 1204243)) (lf 12550824091) (lf 9298167940976811344076) (lf 141303956250849)) (node (lf 6241394715) (lf 56630687948871) (lf 9003074085041039229092) (lf 3506487)) (node (lf 8412490009117514285188) (lf 1695823) (lf 139104396091621) (lf 3359079))) (node (node (node (lf 11208351879) (lf 1335403) (lf 11208351879) (lf 11208351879)) (lf 62125695639569) (lf 1540282755446358086) (lf 16443547861)) (node (node (lf 3556941829) (lf 125358553464916) (lf 3556941829) (lf 3556941829)) (lf 12819316910) (lf 6376054815) (lf 3514795)) (node (lf 7010483411371519295630) (lf 8486430125394151096454) (lf 9076870068535266394278) (lf 3342661)) (node (lf 22542605918217) (lf 13893165199) (lf 7584210991) (lf 3457393))) (node (node (node (lf 13490004103) (lf 15771959336) (lf 13490004103) (lf 13490004103)) (lf 12148170899) (lf 104576584825608357357961242) (lf 1007707)) (node (node (lf 2080563207) (lf 15033262176) (lf 2080563207) (lf 2080563207)) (lf 1859779) (lf 53332690051153) (lf 3490077)) (node (lf 15100813471) (lf 936859236700815496) (lf 132506789388489) (lf 3391821)) (node (lf 1433763) (lf 123709085573321) (lf 1657386792662171728) (lf 3473789)))) (node (node (node (node (lf 2483101701) (lf 16644177936) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 5704933395) (lf 1007667)) (node (node (lf 113811198828687) (lf 14228676692) (lf 113811198828687) (lf 113811198828687)) (lf 170427658059798) (lf 8389402717) (lf 9445872513900345000124)) (node (node (lf 87970997764232) (lf 16913358972) (lf 87970997764232) (lf 87970997764232)) (lf 125907840311429) (lf 6913040483) (lf 3326251)) (node (lf 55528894275589) (lf 100344827939109294114897932) (lf 2056427) (lf 3473761))) (node (node (node (lf 13221798021) (lf 11275624488) (lf 13221798021) (lf 13221798021)) (lf 16040452239) (lf 12544200348022960848916) (lf 2056371)) (node (node (lf 10403094675) (lf 16912449603) (lf 10403094675) (lf 10403094675)) (lf 499771) (lf 53332690034775) (lf 3187075)) (node (lf 6241394709) (lf 98531217785703672605851654) (lf 9003074085041038983332) (lf 3440955)) (node (lf 2751782919) (lf 6375989319) (lf 139104396091565) (lf 3506535))) (node (node (node (lf 13356032135) (lf 2031779) (lf 13356032135) (lf 13356032135)) (lf 132503030833321) (lf 12617996332616565440534) (lf 16712130775)) (node (node (lf 12147925139) (lf 16644735060) (lf 12147925139) (lf 12147925139)) (lf 21475328032) (lf 123710025195679) (lf 3178761)) (node (lf 8191210140077751713934) (lf 40136939708425) (lf 9076870067985174806694) (lf 3342663)) (node (lf 1333091880732508196) (lf 8781650092566125265038) (lf 132507192058063) (lf 3359091))) (node (node (node (lf 11342585993) (lf 12080144436) (lf 11342585993) (lf 11342585993)) (lf 33538661834789) (lf 14967070931) (lf 16980598971)) (node (node (lf 10256777031044682629126) (lf 138553498501216) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 55531042054213) (lf 1585320401457348688) (lf 3522847)) (node (lf 303139) (lf 12175328519692063703106) (lf 128108474212521) (lf 3424597)) (node (lf 1925307) (lf 123709085573265) (lf 1657386792661942320) (lf 3383707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x115a493c16505bd 0x130c22b49298662 0x19c4355492b866e 0x24be20d8458925b) (w 0x62498c61d0d55 0x1eb2499c07700fa 0x18ac35049358fe6 0x1ffc3c346a18d4a)) (q (w 0x1cba49bc7610d4b 0x132c49649398ffe 0x24f63f987f09277 0x2506342893f8f36) (w 0x14e629c862d0a7d 0x68c0f681bb0535 0x1afc36287010e36 0x14fe00286bd0d86))) (q (q (w 0x2ba4a1c5d10d51 0x25e1c68091012e 0x112c2db803d0649 0x194c33e869b088e) (w 0x2fc09649458852 0x1aac30f829c928f 0x1b5c40187371293 0x252e3c5878f0daa)) (q (w 0x253627284df0719 0x11224a7c62508b1 0x112a224c4510c5e 0x1146329869b0c7a) (w 0x3ec4a8c26b0539 0x255620d843a92a7 0x1fbc4abc7ff0ff9 0x256e34486ab12b3)))) (q (q (q (w 0x106c4aec0fb08b5 0x135c4a5845892bf 0x11aa4b0c41b01f6 0xd0c232c4650c6e) (w 0xc5c226446b89c2 0x1f4a4b2c0eb12c7 0x17dc3428967927a 0x25ae30d86ae92d3)) (q (w 0x25b636e87fd0d59 0x25be32786551249 0x15124b8c6330d35 0x3a422549738a3e) (w 0x25de4b6874292eb 0x1ffc3bd497985b6 0x15124bec78712f7 0x1fa437a496b92d6))) (q (q (w 0x1fcc3a2497f8e4e 0x260e3f6876e9303 0x1ff44c2c7ff0f31 0x189a4c4c505130f) (w 0x19b23efc6dd0fbe 0x1934336498b8c92 0x263e154887a931b 0x5dc08f4991854a)) (q (w 0x1b743fe86aa9327 0x1c9a4cbc743132b 0x1e6c28149998fd2 0x1861a580609337) (w 0x26763de87d90f19 0x14b24cfc9390e45 0x1fcc3be49a18c42 0x14d24d2c79b1347))))) (q (q (q (q (w 0x26143c349a78afe 0x25b43cc498588ae 0x26a636e872292db 0x1d2c3d0c7a30f41) (w 0xb844d6c5051357 0x26c64c08724935f 0xd2423449b385b6 0x26de3a282e0936b)) (q (w 0x1dfa4dcc6710d4d 0x10fc37a89bb8fd2 0x1cac14446f58292 0x119a4dec7830dae) (w 0x187435349bf89c6 0x1e6c28349c188ae 0x111a4e1c77d0da6 0x19c435449c5861e))) (q (q (w 0x218c1558894938f 0x196c4ba49919322 0x6a4481820092eb 0x11920d2c187034a) (w 0x1ffc3a149c98696 0x1b743a182e29397 0x24e43a149cd8ffa 0x1d1c4cc828c939f)) (q (w 0x1bb407f49d185b6 0x274e18784488ddb 0x146a4eac72f0535 0x3a443149d78816) (w 0x1ffc3e849d990d6 0x225a4eec7b713b7 0x237a4efc64f0c92 0x1a824f0c89501d2)))) (q (q (q (w 0x1b2c37849e38b6e 0x18c431f869c8d97 0x1bc636b86f68c63 0x1bde324865311bd) (w 0xdfc38e87970ee5 0x192444a49e583da 0xf1c4e049e78caa 0xd2c00c43c38786)) (q (w 0x27a615d869e9383 0x1c7e0f686cf0e3d 0x115a4f5c4270895 0x188c29649ed9262) (w 0x27c633f820093df 0x1ab24f9c9ad05c5 0xe841bd49f58ba2 0x1fcc39249f786f2))) (q (q (w 0x217c45e801893f3 0x27ee2de86a0917b 0x27f63c187a30e55 0x9ac4dec9bd0879) (w 0x28063ec878093ff 0x14b421e8a038f62 0x281e1a58468940b 0x1ab24e5c9cb0ff9)) (q (w 0x270c2204a09939a 0x28363d187829417 0x1a824e0c2f31381 0x13744e44a0f8b42) (w 0x284e27184649423 0x1eac50ac7ff0f6d 0x286633b86aa942f 0x1aaa50dc5b70c1d)))))) (q (q (q (q (q (w 0x19f42444a1d8c3e 0x28862598510943f 0x7b2511c6250879 0x276c3fe471d8e3a) (w 0x289635685ff13b7 0xe324edc9db0d51 0xf4c513c4790752 0xa22514c5190a36)) (q (w 0x1ff439286ab0c3e 0x1162515c6dd0da6 0x40c00c4a2d9262 0x20ac00c4a2f8212) (w 0x273c16f48239046 0x28c64cc87f49057 0x1a22519c7e90fe9 0x9544e84a319462))) (q (q (w 0x1d1416f4a358332 0x28e639286d3146f 0x28f61358a3b850e 0x191a51fc49f0d11) (w 0xe8c2244a4188f6 0xe34499830f06fa 0x1aea499c4290856 0xe3425685cd0c26)) (q (w 0x112c187831506de 0x24ce1798933089a 0x290e07380e10031 0xa1a499c2f31266) (w 0x20408f4a459362 0x19c43fa8688948f 0xb1c14287270daa 0xaac436819904d6)))) (q (q (q (w 0x192c472864f110e 0x234c32488f10932 0x19c43444a498c9a 0x9040b082e49497) (w 0x2cc08b815c949b 0x5cc0b588151062 0x41c0ae4a4f82c2 0xc7423d84b894a3)) (q (w 0x191c529c44d0896 0x44c0818a2f04f6 0x1134513844a94ab 0x24e43f74a279486) (w 0x109c51384669487 0x1a24521829a944f 0x295e1638a438ce2 0x28ba52cc2a91109))) (q (q (w 0x28be213811314a6 0x112c13d86910c8d 0x109c51381130206 0x256e338895a8d23) (w 0xb7a4eac6dd13a9 0x20ac14d4a538e86 0xb1452dc26b1057 0x1fc252fc17114bb)) (q (w 0x9ac52b4a619302 0x1c943f9870c94af 0x66412a828503be 0x1c3c3f4874694c7) (w 0xf4c24184ea94cb 0x1e42533c15d02ae 0x29a639c845f0db6 0x17c0c483451265))))) (q (q (q (q (w 0x14ea499c5530a9e 0x131422b4a6b862a 0x29be36e878714db 0x1f2a538c625050d) (w 0x260e2ee837f1306 0x1b5c401878f13d9 0xa6c39987370daa 0x122c22349ed898a)) (q (w 0x29d63f4878a94e7 0x1aac53bc4571006 0x27b430f862514f3 0x5ac17149ed898a) (w 0x29f63f4876494f7 0x2a061b58a7f8f3a 0x1fa43994a838a0a 0x1aac14d87339006))) (q (q (w 0x2a1e3f386c2950b 0x172a544c0050e36 0x2a2e29a853b0436 0x1c3a546c2d30401) (w 0xb445464a8f8fd2 0x145438770951b 0x250427f4a8786fe 0x2a4649f86889283)) (q (w 0x9ac1424a938a0e 0x2a5e3f38770952b 0x1dea54cc61b0a55 0x1fcc3b14a9b94de) (w 0x27543cc4a9d8efa 0x2a862e18534953f 0xa6a551c6230535 0x5c41714aa584d6)))) (q (q (q (w 0x2aa60cc852c954f 0xb5a555c9870d55 0xb5e0ae8159056a 0x332366c6cf0d99) (w 0x189414d46cf84ee 0x14a2557c439155b 0x1df43d684390c42 0xb3434447ad8da6)) (q (w 0x2ac633884990fe2 0x1cdc559c7a30f1d 0x2ade0cc81de956b 0x24b255cc4850c8d) (w 0x115c3c586d51006 0x1a1255ec41b1577 0x188421e4abf8ce2 0x2b0e33e86469583))) (q (q (w 0x126c562c0db0875 0x1b74564c77b158f 0xcac26284570f0e 0x19743364acb8836) (w 0x19c42658a84959b 0x2b460cc852e959f 0x141a569c3ef0a09 0x1fbc3444ad5927e)) (q (w 0x2b664d582de95af 0x26142804adb8a02 0x2b763128438930b 0x140256fc41b08ad) (w 0x8543074a919522 0x183c2e68ae18c2e 0x8bc0f381ce95c7 0x2b9e163882a95cb))))))) (q (q (q (q (q (q (w 0x1174574cab5053d 0x2bb62d5868695d7 0x1c4c3b4c7a30ed1 0xfbc0f1836b0e27) (w 0x17c43434aef84aa 0x2bce1fa850495e3 0x1fd257ac2ff0871 0x187421d4af79376)) (q (w 0x1b5c3fa87830d12 0x1b5e393872b0daa 0x1b0e36286c30009 0x189436a877f0875) (w 0x1b5c34482870fea 0x1b5e32585348d8b 0x1c9e20d8a9b0875 0x184430b83a50b99))) (q (q (w 0x131426588308f07 0x1cbc3bf8aae9537 0x1fbc3fa86dd0daa 0x1dfe07782a08dbb) (w 0x2abe44182ff1115 0x2be61f085a10c25 0x1c5257dc3990d09 0x1b6c39c47158db6)) (q (w 0x2bf655488788e73 0x7b257fc6db0e59 0x29fc2834a899512 0x2c0e1f783649603) (w 0x10ea38dc71b03d9 0xdfa582c68515ee 0x298434747718ee2 0x10e430e8688960f)))) (q (q (q (w 0x2c26369877d0fe2 0x1e7c3ebc7d90fad 0x2c3628386011617 0x2c3e2838a7f06c9) (w 0xd92588c3ef05fe 0x126c5054b1385fe 0xa4410b81b4962b 0x2ade12a8ab6962f)) (q (w 0x1f7258cc49b1621 0x1b6e3a686010db6 0x1d1c36a870f03bd 0x1c3e3ec87668dab) (w 0x10f258dc0c904f5 0x1df42204b1d953a 0x171429b4b1f8da6 0x14ec17c843c9643))) (q (q (w 0x2c9624d85009647 0x12593c4970871 0x242235ec6bf0d7a 0x1afe32589df0332) (w 0x2ca6369877d0875 0x10ea393c49b0e4d 0x1f643884b2b8936 0x2cbe20d8a6c965b)) (q (w 0x2af2598cae908b5 0x1fc45254b33898a 0xb7c59ac7450da6 0x26162628984966f) (w 0x1df2572c18915c9 0x122c22549819302 0xf841be4b39819e 0x2cf6190853a9677))))) (q (q (q (q (w 0x2be259fc64b0a6d 0xb9428286870482 0x2be63a187990fde 0x1a225a0c4bd08cd) (w 0x1fc45a1c2870c3e 0x1122369c6d30e4a 0x120427547258642 0x131443647f187a6)) (q (w 0x2d1e1668b36968b 0x2d0a345c6710d15 0x1a423fcc7f90e56 0x7e44f68887069e) (w 0xaac44b8891039e 0x6240dc866d0552 0x17c179832b0cba 0x1a464ef85510a9e))) (q (q (w 0x26ae17189ab0a0d 0xfbc0b88b438936 0x27b444383491106 0x225c358889304aa) (w 0x6e4154899114b2 0x2c62348c6910656 0x27b44434b1982e2 0x1a443364b498552)) (q (w 0x1a464ef854f0cba 0x1c9a5a5c1711309 0x1d84589472781b6 0x2d3e03c80ac969b) (w 0x104a5a8c26b1509 0x206405980ab074e 0x2414577806300da 0x298a1d3c4f51192)))) (q (q (q (w 0x2bf2209c26b058a 0x2d443ff861b0f56 0x2a9417f84cb0e5e 0x2bbe20988cd1072) (w 0x1c2a57ec16114b9 0x1cbe3978b538ffe 0x2425aac6b10c2d 0x2d5e05980b100f2)) (q (w 0x291252fc1b914bd 0x32c3234a4581b6 0x297c3484b598266 0x297e077829e8d23) (w 0xa125adc0db0d89 0x59c2804a399472 0x2d7e2d1868496bb 0x1a4424c82cf16b5))) (q (q (w 0x2d625adc6910ce2 0x121c55c46818d02 0x57c58d84878d02 0x2ae60dc8b508d03) (w 0x7ec5acc2ab039d 0x1a443388ab896c3 0x23ac21384669573 0xd3c5134b6391b6)) (q (w 0x1a044184a2785e6 0x7e411b8235144e 0x19740c482ab039e 0x1a44341855100be) (w 0x5740b0882a8d03 0x9ac11b8235058e 0x1a0441782ab039e 0x2ae425e84c516c6)))))) (q (q (q (q (q (w 0x19740c481b916b6 0x199c13e869100be 0x9ac2628aea8d03 0x6e4417810711a6) (w 0x2d42418c0ef0656 0x2ae633881b9098a 0x293c573c26b15cd 0x6e41aa83cb1572)) (q (w 0x293e02f8ae505e6 0x24cc527842714a9 0x7bc0fc8237046a 0x6241558ae5039e) (w 0x154402f82f30cba 0x9f4348868309ea 0x295a499c6810cce 0xadc3234a4f8372))) (q (q (w 0x12645274a558572 0x1a0434889331062 0xaac0fc81ce9063 0x11fc080864704f6) (w 0xf4c3f884eb09e2 0x13ae02f818908c2 0x1a042758b611061 0x154402f865d0312)) (q (w 0x13ae333827d09ea 0x5ac355895715f1 0x1a0c27a86bb058e 0x154c2a784cb0ce2) (w 0xb92275c4eb0d22 0x1f643fb468184a6 0x2adc30f87110d0e 0x1c462d182c714c6)))) (q (q (q (w 0x209c25e848702bd 0x24ec355826901de 0x1cc4400829b0542 0x8dc11a8ab10fe6) (w 0xaac33381cf03f2 0x224402f81890372 0x57e15486830ce2 0x209c3238269159d)) (q (w 0x109c5138107145e 0x22440af88850c9a 0x19740c481b90552 0x13d42a8805f05e6) (w 0x57e27586910d06 0x13ac19581b91691 0x6245ac415f82be 0x1c4446e448780be))) (q (q (w 0x2964325878311ae 0x263434181b90cda 0x2942275c98d10d6 0xe9c5a88aef097a) (w 0x1b7434243a795fa 0x224c4458aaf0b46 0xe9e3388499074e 0xd3c1d38a5710c5)) (q (w 0x1e0c5998a490692 0x6e433682a90c96 0x126411b86830656 0x8bc0e5823509d6) (w 0x57c24381ef03f6 0x1a4432e854f0aa6 0xb8c4e782a082bf 0xe9e57b84388397))))) (q (q (q (q (w 0x1eaa243c4270899 0x58416f44eb8ffe 0xb3c25286c48a9f 0x154e311852a8aa3) (w 0x1cb43d786918512 0x1fec3fa874f0fd2 0x1b7657b86888d8b 0xb3c06d84a512aa)) (q (w 0x1cb64ed85f88e23 0x19c425286dd0875 0x1e0e2e886a68dbb 0x27923f8c4a50875) (w 0x1622418c123024a 0x16261bb83790816 0x156a499c7e91005 0x276e32e85630a46))) (q (q (w 0x1eba513ca9d06d9 0x13842314a2f9466 0x10b426e84629467 0x24bc4be843a9493) (w 0x152c4ce845a949f 0x295e3f987b894a3 0x2792531c3d50bd1 0x152254ec5d90bb6)) (q (w 0x24dc1b44ab18c42 0x2ae63f487d4926f 0x1aa2567c7bb0bf2 0x2b963dd87e91006) (w 0x174433881c10a96 0x2bbe3e885fe95d7 0x2b3e2d18acf0a8d 0xcc44aa897d08b5)))) (q (q (q (w 0x1744567497d8836 0x135c4964acf8a3e 0xa8c312845e95f3 0x1522151c7350f1a) (w 0x1e3c31187a30f7e 0x2bf62e885448f1f 0x2cc2599c61b0a89 0xa8a3c7c45b0f1e)) (q (w 0x4ca151c0fb09ae 0x146a0abc15709be 0x2d462598b498806 0x1a3223bc12508ed) (w 0x1eba5acc43f15ee 0xd842ff47af8fd2 0x2d6e501852886c3 0x1a724d4c9a90ff9))) (q (q (w 0x1ffc3794b618b42 0x49423b81470f26 0x24cc3dd41258842 0x1bce25e851888ef) (w 0x209a3c9c97b0ff9 0x1ff64408891129a 0x1df23dec7d90f79 0x2abc21e477d94ae)) (q (w 0x1462499c35d0836 0x138c28c494d87fa 0xff4270851892f7 0x1ede5a987b694af) (w 0x20f25a9c5a30d0d 0x10fa5b1c8f109ae 0x1f643d84b6593fa 0x2d9e073844a8f63)))))))) (q (q (q (q (q (q (q (w 0xdb43008ab90ec9 0x116a3b2c06d07e6 0xcac2a44ab99562 0x2dae2db869c96d3) (w 0x1e1a5b6c69d123d 0xbfc22d852d09d6 0x1fc2275c51f0662 0x1542ad4b6f819e)) (q (w 0x2dce25e815c96e3 0x18025bac0e90899 0xdb24b3c68512ce 0x109c5ba4b7787e6) (w 0xe9428d4b798cb6 0x2df61d9809096f7 0x20c2366c6cd0009 0x58c0a381490112))) (q (q (w 0x2dfe0e089108113 0x259a5c0c4dd08c9 0x280421c49678ce2 0x1b41b647678ece) (w 0x2e0e25286889403 0x10f421c81390299 0x1ffc3f4877b0df6 0xbfc22c87870f16)) (q (w 0x17444bc47878836 0x25e628f85468f17 0x117a5c2c34d06f5 0x1e2a5c3c8071566) (w 0x2c741b44b8984aa 0x1e2e26b878a963b 0x2e2e12a82531039 0x18023a6c74f0e99)))) (q (q (q (w 0x147c2a44b8d87e6 0x19bc3514b8f8662 0x17441988a509723 0x208412b892294a3) (w 0x102c2b5837a9727 0x1b7620d86dc972b 0x1eea5cbc4770d59 0x12c422547bb8fd2)) (q (w 0x2e6625e85148fd3 0x15523f8c0db0fe1 0x106c5274b9b8a46 0x2e76019844c949f) (w 0x1bfa388c6710e21 0x122c5cc46ff8e9e 0x2e561a68b94973f 0xc2c1bf8a970ea5))) (q (q (w 0x2e864e68af8952f 0x14f25d1c0fb1079 0x24225d2c69b0c76 0x7425d3c8d105fe) (w 0x62c13d41d18312 0x17ae2cd85ea84f7 0xd6a2f3c59b0bcd 0xbcc1ab435b85e6)) (q (w 0x149617b852486af 0x10ca1aac2f306a9 0xbc4194443385ea 0xc8e17883228653) (w 0xc9a192c2f10649 0x6240e7432785e2 0xd661798358839f 0x17222f4c59b0bd1))))) (q (q (q (q (w 0x16642e545c98b32 0x17362cc85cc8b97 0x6ca0dbc187036d 0x61c0da41b3830e) (w 0x2c5e0c38b16836b 0x1afa5d4c65f1319 0xadc58d46bf8c92 0x298e2cd8a629637)) (q (w 0x16ca2dac5910b69 0x16442d845b38b22 0x16be2c885ae8b63 0xc320e4c1810391) (w 0xba4185430d85d2 0xcf6175833c8617 0xcfa1a0c2eb0681 0x5fc0d0433f85d6))) (q (q (w 0xc2617483088343 0x14822eec5930bb9 0x5fc0d145218b2a 0x29ae32b8a6a8347) (w 0x2cf2590c6511641 0x196c5ba4b3d8cae 0x2e963288ba496eb 0x1542514c2f11451)) (q (w 0xe2c4a2455181b6 0xf0e26983c2928b 0x4923b2c2570ec9 0x164c54e4125899e) (w 0x25e0098096953b 0x1229fc17f0a7d 0x1b0400246c98d92 0x1636380048d83)))) (q (q (q (w 0xaa363c6d10055 0x1b9c05d402b8db2 0x2ee37480ba8da3 0x7b236cc71703d9) (w 0x1c8411641ed8e32 0x1b9e39d82b0845b 0xac2374c73d0561 0x1d0415847178e7e)) (q (w 0x1c663b6837e8563 0xdfa390c76f06fd 0x1dd41bf473b8ee6 0xe7e3bb839e86ff) (w 0x14821e4c7790791 0x1e9c290473d8f52 0x1cfe3f086268a43 0x189a3a0c7e50c4d))) (q (q (w 0x1ffc37c46278fc6 0x1b9e3ff86e68df3 0x1b1a1e4c7ff0791 0x1fcc36846c78fe6) (w 0x1ba63f986e88da3 0x1cfa1cfc7f3073d 0x1f64372473f8fe6 0x8b63ec822c8dcb)) (q (w 0x2ea37ec7a30df9 0x1d3c01540bb8f46 0xac63a782b08057 0x1b62375c7eb0dd5) (w 0x1fac38c46d98fd6 0x1d3e3f687c48e33 0x7b2360c7ed0d81 0x1fb439041ed8fda)))))) (q (q (q (q (q (w 0x14863f685208e43 0x1d4a383c7e70e0d 0x1f9c3ad47538fce 0x163e680048eb7) (w 0x1d52370c7970dc1 0x1e5c3ae47558f2e 0x1b263cb86c88ebb 0x6239dc7970e75)) (q (w 0xbd400c4387870e 0xbc6178801885eb 0x623b6c8b50031 0xbcc00c42e785ce) (w 0xbde17b801885e7 0x621c1c3830031 0x219c00c438b8716 0x1dce45580188edf))) (q (q (w 0x623bac89b0031 0x230400c4777913e 0x1e5e45c80188ef3 0x623d1c8a30031) (w 0x229c00c47a7915e 0x6644080188f53 0xe3200bc0170719 0x341c647c59092)) (q (w 0x4e009838c801b 0x14921c6c8590f89 0x62c58d4525831a 0x1db642b876c8317) (w 0xbda173c84705cd 0x61439e42f7831a 0x6160c285208e7b 0x1dca290c83f0edd)))) (q (q (q (w 0x212c3ba476f90a6 0x1dd642687768ee7 0x1e5a3bbc8610ef1 0x213c3d1477990b6) (w 0x1e8e42a87a68f2f 0x623d3c8510f51 0xe144a240199086 0x25e00380968f53)) (q (w 0xb6a348c1990d21 0xa123e2c953139e 0x2e523e6c19913de 0xc5c17a47d980ee) (w 0x12c422584490856 0x9b454447e18ca6 0xa1c0cb87e384de 0xc541be47e5851a))) (q (q (w 0x1f323f3c40b0aee 0x22f23e6c9f9126a 0x246c0068013002e 0x102c18c837c8fd7) (w 0x1b4c3a247ed8aee 0x1ebc2a982848fe7 0x1a1c3fd87f515fe 0xa722a9c1990b46)) (q (w 0x1ce414e47ff81f6 0x1a7a425c8091093 0x18f442bc5c9043e 0x194c22584490756) (w 0x148242cc4b108a2 0x2e32433c0e101ce 0xdea440c2590b46 0x27922c2c40b0b0a))))) (q (q (q (q (w 0x14b42c882090732 0xcc4446489b8a56 0xccc361489f9106 0x117622c845d0846) (w 0x228e44985d11119 0x144242bc8570d35 0x10ac17848a787fa 0x1f12455c44912ea)) (q (w 0x252c49747c5858a 0x22d63d8852a915f 0xa1430d88b98e52 0x23062d181990aa6) (w 0x14024a2c9b30509 0xbe42274b1b8916 0x154c30f88c0971b 0x23062e786a88aa7))) (q (q (w 0x2e5631d866f0abe 0x2a1a5d5c7510611 0xdb2543c41f083a 0x2c041b64bad87de) (w 0x268c51182869603 0x8544f84a2393f2 0x2a2210ac6a10d3e 0x151a0dec1bd0386)) (q (w 0x70e28f85d10382 0x17da4f8c4c11431 0x18f42344a898b4a 0x17ce2f986ac975f) (w 0xb925d8c1c112f1 0x164c2fc4bb384aa 0x42c0664bb58b22 0x12341bf4bb7885e)))) (q (q (q (w 0x1cec3e385b49773 0x27c44c385008b6b 0xa724c3c48d0982 0x13042804bbb84e6) (w 0x2efe2458a0e977b 0x2ef25e0c67f0d3d 0x7042a44bbd891e 0x2f1626586ac9787)) (q (w 0x27125e3c34706ed 0x139c3f54bc9896a 0x2f362338bcb89d2 0x244457ec51f15f9) (w 0xa6a5e7c32b0692 0x4344e44bd18c3e 0x2f4e37f814c9393 0x1ce44a4c9571291))) (q (q (w 0x140c5eac7a50f32 0x22fc2d1852897af 0x2f6617482ef1152 0x16442cb86871239) (w 0x2f763388b5297b7 0x281a5efc5970d09 0x13a42324a07821a 0x259632d896497c3)) (q (w 0x22f255fc5a3157d 0x1aa25f1c10b021a 0xba421c4be58452 0x1f0c2d94be785da) (w 0x1c662c8871917d3 0xa6a5f5c2090b65 0x16542954bed84e2 0x2fc6311854897df))))))) (q (q (q (q (q (q (w 0x1a3a5efc59117bd 0x1342a44207840e 0x8a4113897897e7 0x2fce0258bf297eb) (w 0x14a25fbc39517d5 0xf8c3b84bf98a3e 0xe5c1cd852e97f7 0x165c2c986a697fb)) (q (w 0x300633c86aa97ff 0x2382601c39b0a51 0xd242aa4c058cb6 0x30262d0869a980f) (w 0x132428283bd0d4d 0x2fbe2c88bee9817 0x782606c03f05e1 0x4c3b74c0f804a))) (q (q (w 0x81a608c00d002e 0x109c4da42078412 0x301632a8c049827 0x1192606c1871819) (w 0x12f42324c1581de 0xe441ca87ac982f 0x305e1958c169833 0xbca60dc6790d51)) (q (w 0x1f1c2d84c1d802e 0x1f3c2ee4c1f8e76 0x90c125871c8f9f 0x3400987969843) (w 0xdb23cbc8eb002e 0x78a475c50514fe 0x30961718c2394ca 0xb7a613c2cd1521)))) (q (q (q (w 0x2a042834c298e9a 0x265e4cb82de9503 0x1a8a615cc0113c9 0x2e5c5d84c2d8cfe) (w 0x2f8c5e58464985f 0x252649c894897c7 0x2dfa618c2e30e86 0x1edc0f14b7f8abe)) (q (w 0x30ce33e87ea8f6f 0x147c5d883c10a91 0x127c4924c358382 0x30e62ef87ea986f) (w 0x30ee2b5834906f5 0x30f61fc84050fd5 0xc925b4ca1516d1 0x30fe225844d0752))) (q (q (w 0x12e2620c00901c6 0x19fc34e4c438712 0x2a342df869c988b 0x19c45484c478402) (w 0x312e00683249893 0x3136225844d0752 0x1cea627c7390f81 0x1dc2628c4c90982)) (q (w 0x2a12629c4c90982 0x1c2a62ac67904e2 0x299416d49d593aa 0x315e195836894cb) (w 0x152262cc8090d59 0x316e28f81c10f6e 0x156a62ec1b91849 0x14a2236c46d0c82))))) (q (q (q (q (w 0xd2c60e4c5f926a 0x4c3bc4c1d8686 0xa72630c917002e 0x140a631c7431272) (w 0x109c4b24c659616 0x31a617c8b3a98cf 0x31ae1a184e908c5 0x31b64fb832906f1)) (q (w 0x156c2aa8239039d 0xdec4fb841698df 0x105c1e6837a882f 0x31c62ce8524882f) (w 0x31ce1bd803306e9 0x309263ac32906e9 0x132c5044c778382 0x31ee0e081ca98f3))) (q (q (w 0xdda63ec9a50875 0xaec5b04c7f80a2 0x25e40ea85f896c3 0xbd2640c7d70a56) (w 0xf3c2f44c83885e 0x321e5f3889c990b 0x1c1e38d87070391 0xcf2644c3ab0649)) (q (w 0x71414d4c8b809e 0xba41b28898991b 0xb40584c8f85d6 0xb1c343402d8166) (w 0x324618a81b68163 0x140a592c1711649 0xfdc28c43ed87da 0x25a264ac4e51927)))) (q (q (q (w 0x28a4b4c5d10ce2 0x28e0ad81590476 0x20020adc38909be 0xec4048423b8e7e) (w 0x2b40598213006a 0x3266326844c992f 0x1cb62d186710e59 0x112264dc6b50d35)) (q (w 0x16dc34d4c9d8962 0x186c3108b58993f 0x1ecc506843e96b3 0x2d6434685290c3a) (w 0x2d6615981328d1b 0x2dc2650c107137d 0x16e429c4b7180a6 0x24fe49f85029947))) (q (q (w 0x14a2652c49f10f9 0xb3c4ad4ca78b42 0xfd43004ca9893e 0x32b603b82f49957) (w 0x32be23383d306ad 0x32c632f842f08d2 0x141a659c4cb13e9 0x312265ac5ff1616)) (q (w 0xc5c6484c49968a 0x1af43a8830a9923 0x1a3e56a868e8617 0xf042eb867913c9) (w 0x255c22b86ad0d56 0x2ac449447518d4a 0x16ec0d6853695ab 0x15540af8556996f)))))) (q (q (q (q (q (w 0x32ee29185369973 0x32f62b185230dad 0x112265fc42708d1 0x38c2904cc19922) (w 0x2aac28040eb81d6 0x158c2918cb89557 0xf0c1e44cc38cba 0x255c35285d5065a)) (q (w 0xf264ce85448787 0x2812662c427088d 0x111a663c51f05fe 0x12c43504cc9862a) (w 0x333620586189997 0x10f2667c13b0299 0x106c5284cd196b6 0x334e17f844094a3))) (q (q (w 0xb9266ac51f0a55 0x1462103c2cb040e 0x11d421d4cd78816 0x148c323447588e2) (w 0x132c0a64cd98c96 0x5ac14e87370dfa 0x9ac1434cdb81de 0x336c083882899bb)) (q (w 0x121432f84670242 0x154a66dc26b0906 0x19c439f4cdf858e 0x1acc14e88bf0e62) (w 0x45466d88a50a2a 0xbbc176846701de 0x197c23e8483090a 0x19345b34cdb84d6)))) (q (q (q (w 0x1cd43de854899c3 0x3396154887e99c7 0x5945a34cdb99b6 0x2f9a674c4a519cf) (w 0x252c22f4ceb8932 0xb9a677c4d719db 0x13144a54cf1817e 0x22b45e1886499e7)) (q (w 0xfbc45b85690b06 0xbbc17482eb06ca 0xb5267ac7bd0e1e 0x33846784cf78552) (w 0x11f4242864d0896 0x33e6175872699e3 0x1aa267dc1190a29 0x20043f782dd15e2))) (q (q (w 0xb1c39f87df0e8a 0x19c417782ed04d6 0x22dc45f8ce515e3 0x145467ec6b70d66) (w 0x2be426b8b8699ff 0x2e1e17682eb01f6 0x292a680c1770a29 0x340e25282cd074e)) (q (w 0x3402682c2e905da 0x34264528d078d66 0x2c92685c2eb165e 0x1e646848b25898a) (w 0x11f42418d0b0d4a 0x229435985149a13 0x1bfc0a6816102d6 0x3ec26b845f0f22))))) (q (q (q (q (w 0x341445f8d091052 0x120c09082ed05d6 0x33c444e4d0588fa 0x12945f34cf19a0a) (w 0x336c67888a097cf 0x33c64fe828699b7 0x341623e84830a29 0x144266dccdb1175)) (q (w 0xbac5814d098816 0x5c416f4b0385d2 0x294a686c2c51a17 0x144c0b086710fbe) (w 0xb1c13582ef05da 0x34464d18be69a1f 0x257617682eb12b9 0xb34689c4a5166d))) (q (q (w 0xd142aa4d1582c2 0x2f4e5e987909a2f 0x9ac16387df15ad 0x144a56bc2ef05da) (w 0x5dc0974d1987c2 0xbb41758cee9a37 0x2f4c22f4cef81f6 0x2f4e26b82ed05d6)) (q (w 0x347617682eb08b5 0x347e00b800d05cd 0x22cc1d18d2187fa 0x2d965b282869a47) (w 0x349628c83d102b9 0x11a2693c0db050d 0xba45544d298cc2 0x86c0d94d2b85de)))) (q (q (q (w 0x34be06d843c9a5b 0x26d2698c2e905da 0xbac5e149b58cc2 0x101c6904d3385de) (w 0x34d618a844c9a43 0x1e4263acc7318e9 0x194c3f44d379092 0x34ee57f82869a73)) (q (w 0x338431e8b590d3d 0xb9c32486b30962 0x34fe15588649a7b 0xb7c3a289351552) (w 0x22a414b887f058a 0xbbc1748321181a 0x22826a0c2e701ce 0x1124213848b130a))) (q (q (w 0x5c41598d411932 0x34f445280e70266 0xb9c32482ed05d6 0x10fc4c082de9a7b) (w 0xba417680db058a 0x35060b88ce51303 0x15bc4564d438936 0xbb433787de9a8b)) (q (w 0x17cc2824d4785de 0x1d343cc880705c6 0x13143c886a51566 0x350c44e45f3965e) (w 0x352666d88bb1a7a 0x21fc153876510c9 0x22dc407816d1302 0x146444c8d2307fe))))))))) (q (q (q (q (q (q (q (q (w 0x122c27282e9192a 0x12cc2d0800d02ee 0x4bc15c869f0d3a 0x22943598b590266) (w 0x22cc69e889d1a92 0xb9c45d864919b6 0xa9c15b8132854f 0xffc28c42a799b6)) (q (w 0xae657f87b4856f 0xf4c23447658512 0x197c233498188ce 0x22cc4c080169a47) (w 0x34f632f80c30196 0x31c44da8b191131 0x227445288b71152 0x27ac35986b10b86))) (q (q (w 0x2fc175869f0d46 0x197c32480c90c8e 0x2272064c0c30196 0x12cc25a88a51a82) (w 0x32669e80c90916 0x122c2598b4b1149 0x1e2258cc2ed05d6 0x22944548a6d18be)) (q (w 0x1a8c35985a10b86 0xba417682eb0d3e 0x2c6658c864905de 0x2612523c175148d) (w 0x122c0b882ed05d6 0x203c27282b69697 0x5840b2816d1052 0xa1c4bf814698bf)))) (q (q (q (w 0x21fc13582c501b6 0x12c444e8c5f0552 0x122c5a588a50d66 0x5c42f941478242) (w 0x1ac444e88a5116e 0x51c34f844b0d66 0x192405f80cb05d6 0x3244508b19002e)) (q (w 0x1c8c14340c99166 0xb1406d81478fbe 0x17ce17782ed04d6 0x1fa444e497f99ca) (w 0x2fc065864912fe 0xb7c1628ce492ff 0x12f435588090e9a 0x29e258cc8a108ce))) (q (q (w 0x22940b88b19098a 0x32c17682eb12fe 0x12d44f5497f8186 0x25fa58cc89d14f3) (w 0x32606486330cde 0x22924bfc56f1599 0x19243f4844b1696 0x10fa5a5c0cb017e)) (q (w 0x1cac34d8a0d0916 0x2294143866f0d66 0x227439380db0be6 0xba417682eb1696) (w 0x21fc13582bb0c92 0x36c5b245f38552 0x17ca393c2e905da 0xacc15482d5043e))))) (q (q (q (q (w 0x2d2e38681e48be7 0x4c44df8d431149 0x2c6406180cb0cbe 0x119c23483d3002e) (w 0x22cc2f988a10cbe 0x30c06580bf0c92 0x29e2064c0c90566 0x19243f445f38c92)) (q (w 0x336c06482a6937f 0xea422640c99176 0x19c456b42a78896 0x127c154887f14f3) (w 0x2d9645288bf1633 0x22ea62fc7fb1495 0x1f7a5b2c0c916ca 0x318c16f4d3d84d6))) (q (q (w 0xaa406d887e9a83 0x352612982e29a87 0x352e1a4856f13ed 0x249a690c8b31a41) (w 0x9ac16787df0e86 0xbb441482a910fe 0x22826a6c67105de 0x12f46a684e31576)) (q (w 0x343a55dc2ed05d6 0x2b5c45b848b1a42 0x19c4154887f15e2 0x24b255dc8bf1576) (w 0x12f4687c6710476 0x353613582ef05da 0x250c6a7c4770a89 0x354617782eb0ba2)))) (q (q (q (w 0x2f6443f8d3d0f55 0xbbc176864f0c96 0x17446a787829a7b 0x353e33882ef05d6) (w 0x32445d8cdb1575 0x34ac43240c996ca 0x19742b4866c9577 0x336e2b18acc96cb)) (q (w 0x5841f0848b0a25 0x1fdc17186010d0a 0x24d43d8874d0fa6 0x22a42d18bd90f6a) (w 0x9ac3134d53917e 0x189e33882ef05da 0x34ca6aac4af0891 0x285e4328bd9142e))) (q (q (w 0x1d9669581990ec9 0x355e231805d08cd 0x35666758cf50f01 0x346c08f82a901d9) (w 0x15444c8d59114a 0x355c232842d0696 0x42432f8007001e 0x138c0974d5b913a)) (q (w 0x22da6aec483001e 0x285e2c08587142e 0x35744528d591132 0x357e45f8d5b113a) (w 0x2f643d589571259 0x357c4568569116e 0x357e45f8d5b097a 0x22646ae8d591149)))))) (q (q (q (q (q (w 0x22746ad8d5f0af6 0x353c45b4d59917e 0x295463885751a9f 0x120c1a988ad0266) (w 0x109c6ab8469097a 0x22fc0848d590c9a 0x356632f80c9001e 0x4cc18d852514a9)) (q (w 0xd4400984b5088e 0x3c084846906a6 0x109c6ab84830c92 0x22cc0648d590cbe) (w 0x324007812e8a4b 0x1e0424d8af494ab 0x295427188a519ea 0x22a42b7889905da))) (q (q (w 0x1496292889d0ac6 0xd4c292810908c9 0x120c6ab45258192 0x197c0648525090a) (w 0xd461a884648a4b 0x2a9443f4a55821a 0x1f0439c81c10552 0x22b415588651a66)) (q (w 0x197c33645258a4a 0x22644e4882899eb 0x229445b8b031966 0x1efc3b486b30d62) (w 0x192467a87bd100a 0x32ce3248cf49607 0x22dc2e88b030a89 0xbbc1758cb30d62)))) (q (q (q (w 0x197c2138d569607 0x2bfc6a182869967 0x9ac1638d330f82 0xaa4155887f10ca) (w 0x32cc44e8b03117e 0xaa46a6887e9607 0x2e5c2a24cf59606 0xbac35888b70ba2)) (q (w 0x22fc324866d05de 0x32458184bd19ea 0x17a2581c5250cbe 0x156c2aa81cd07b2) (w 0xf342168012839b 0xdec4fb846908ca 0x33d6029805b0cbe 0x350e32f86b70cd9))) (q (q (w 0x19046acc10908d1 0x7326adc3530cbe 0x11a4232862f1a86 0x197c1a9855b00b6) (w 0x33ac3c9892c9abb 0x19b444e86b1117e 0x11943178427097a 0x14da3c9c65f08d2)) (q (w 0x7342324d5f8b6e 0x16c6ae88a50f26 0x22b41a98d5b0ab6 0x197c06485251606) (w 0x14962e381b2839b 0xaac4548abb10fd 0x1ab42e78cc30552 0x1e245598935100e))))) (q (q (q (q (w 0xbac2e3ca6d098a 0x33f4452479385da 0x158c5ec47938f26 0x34f43ef866d0f56) (w 0xbbc17688bf0ce2 0x4ca55dc26b0cba 0x11f41d785c903e6 0xa1415d869f0d3a)) (q (w 0x1ed43d58aff1a8e 0x219445481991552 0x192433685710ac6 0x9ac32e82ef05d2) (w 0x17b4154887f1576 0x189c5068be69577 0x21fc44e8627917e 0x19b4327864d0c92))) (q (q (w 0x1e4c55d88b70ad2 0x73445080c9001e 0x13dc21c47938cba 0x1da45068adf06ca) (w 0x2aa43d587b30d4a 0xbbc17482ed05d6 0x22dc3388d5089ef 0x2aee35986b7117e)) (q (w 0x1442581c2910a6d 0xaac2c54be7897a 0xacc6654d3d86ba 0x120c00981330b86) (w 0x3ec4148d0709ca 0x34cc3e08739053e 0x34f42be88650382 0x9ac55d800f1166)))) (q (q (q (w 0x229425882a910fe 0x120c6834d3d915a 0x1a7c1598133025a 0x3c69e866d0c66) (w 0x12c445686491576 0x14c43364d3d914a 0x356e2288c9d0c6e 0x32742db85bd0649)) (q (w 0x34fa6aec4b108a2 0x33c43f88a90eca 0x278a3b2c35d1aba 0x34f43d4876516b2) (w 0xd74003800f0962 0x21fc13588a51576 0x4a3b2c8ad0552 0x146c24183cd080e))) (q (q (w 0x341c4144b598a2a 0xbac56f895f097a 0x1e244d18d2e9a0f 0x229417482ed1a0e) (w 0x341e154887f113a 0x25f40778d1b02b9 0x27415a80db09ca 0x12cc09781330026)) (q (w 0x2274683848b08fa 0x22cc154887f0eca 0x1d9645288ad001e 0x1dec50a8d331a7d) (w 0x5724bec435190e 0xad40078d1b020a 0x4bc09984e5013a 0x25f444e84af0026))))))) (q (q (q (q (q (q (w 0x3c459848b08fa 0x12f46a7497d914a 0x22cc0bb851516b2 0x120c1e684f296b3) (w 0x20a2643c5150a36 0x22fc4be8b59170e 0x22b44528abb0eca 0x5845e947659142)) (q (w 0x3ec4528121190e 0x4ba4bec8a11052 0x4be007897d08fa 0x4bc3598b87117d) (w 0x4be45288a11052 0x1f044bec7390535 0x15345c3c61f16b3 0xbbc17585d11aa2))) (q (q (w 0x28a41be454d8382 0x102c03b817706f6 0x34fa514c0c91166 0x28a445b8bd38a9a) (w 0x1d9444c8abb025e 0x7343c988ad114a 0x1534432412f8192 0x4bc2c08587116e)) (q (w 0x1e4c45687651132 0x285a064c0c9039a 0x7044f6412f8af6 0xbac15588650ecb) (w 0x22b40e688a113db 0x24b2064c0c90f26 0x33c14341cd898a 0x285e32b8d348f27)))) (q (q (q (w 0xde2514c6531791 0x194464f4bc9869a 0x327e31e869e990f 0x33725bdcb7b0d41) (w 0x34744504d07859a 0xdda68dc0ef0212 0x22ea68ec4030622 0x4c69040c98192)) (q (w 0x34be18a84489a43 0x10bc0664d3581d2 0x33608180df04ee 0x28462358a110025) (w 0x34f64ae81771051 0x311268fc0131a3d 0x22cc6904c458b6e 0x22cc68f4d2187fa))) (q (q (w 0xd4608483509a3f 0x28423f6c07d0fd9 0x1dc084834b1a3a 0x347625584889423) (w 0x287a69fc42b142d 0x5941714d4f89ba 0x2dae3288b6a9aa3 0x347a6aeccf10879)) (q (w 0x1c9a6b0c4dd09c2 0x29a44a94d63859e 0x18f434d4a6981f6 0x194c1d083a5088e) (w 0x359e1628a3a9acb 0x358a6b4ccfd0a21 0x22fc154887f04d6 0x12bc259889d1ad7))))) (q (q (q (q (w 0x35a66b48d6d8916 0x22da6b7c17709e5 0x1acc35b88bf15e2 0x227452282da9ae3) (w 0x46443285f304a6 0x353445f84f30556 0x5dc0bd880f058a 0x9ac6b8851b02c2)) (q (w 0x35a46b682a910fe 0x1c1a522c3850702 0x22c4422825104aa 0xb2c57640038006) (w 0x15a469988ac8e0f 0x22c652288ba908b 0x22ea522c48b1ac5 0xfcc2ff4aed8556))) (q (q (w 0x29a44144d4d84b2 0xbb417584df1ac7 0x13946b14d69897a 0xbb41758d691a3e) (w 0x33946b088a1097a 0x12c453c88be9ac7 0x1c9c44e4d698916 0x9ac2458d69058a)) (q (w 0x358c28882a910fe 0x22ec67e88bb1162 0x22c62168d568e4f 0x16420a88450ab5) (w 0x22b40ac8057012a 0x346c4ae8d331052 0x3243528a151a7a 0x1d8464740579176)))) (q (q (q (w 0x22c445083e100ae 0xb9a02bc3890e4e 0x10a45b3844b01c2 0x122c6b548b18952) (w 0x22ec68a8cfe92bb 0x15c458889d12ba 0x351202bc6831176 0x33f4336412f825e)) (q (w 0x22ec02b8683025e 0x6e42af88ac80af 0x1c5450a81e31a66 0x1b41b3876b0ec2) (w 0x22dc44c880f04ae 0xfdc1ff83cf0796 0xbac02b8d1f1a42 0x15e39383e105d2))) (q (q (w 0x6e445689db17b1 0x24d450a81e31a66 0x1dac3b187610e2a 0x203c12b806d06ce) (w 0xffc1e588b71132 0xbac68f8d2107ee 0x4be34183e105d2 0x1224254895d1139)) (q (w 0x32402b863b0c82 0x22ec393812f0d06 0x34cc68887b880af 0x122445684a9113a) (w 0x32431986370cba 0x9ac52248b19176 0x1934244887f113a 0x15c315862f0c9e)))))) (q (q (q (q (q (w 0x22ec064812f1162 0x2bd445440578e4e 0x34cc0dc88ad13b6 0x1c544d18a1503c6) (w 0xd9c3b587630ec2 0x2264407825700da 0xfdc1ff83cb116e 0x12ac44e8d1f1a42)) (q (w 0xbb4175848b0962 0x215a097c3e105d2 0x22b44ed855f0c76 0x28540f18d330372) (w 0xd9c3b587610e2a 0x2264407825700da 0xffc1e783cb116e 0xbac68f8d2107ee))) (q (q (w 0x1acc32483e105d2 0x15ec0bd84149163 0x1a6c10f86070b92 0x22c41c4867d0d3e) (w 0x1c9c336812f0a2a 0x15c45f86b30c92 0x27742fd412f9176 0x203c12b85d11a66)) (q (w 0x347c69083ff116e 0x32434d84890b42 0x22ec359864907c2 0x34cc03687b68193) (w 0x22dc44c880f04ae 0x347c69083f707fe 0x22b40e080c90956 0x4bc31986370cba)))) (q (q (q (w 0x1c9c45d8057117e 0x137c677882880af 0x35841e688a11a3e 0x219202bc72700ae) (w 0x323a02bc05715da 0x3262a287bf0ed2 0x2522097c6710aa1 0x192434d8d470532)) (q (w 0x32f45ec83a50746 0x28540f18d33115a 0x1d8c3b08715126a 0x1b412b83670ed6) (w 0xbac25e8aed10ca 0xe841f088bb05d2 0x22dc2018899074a 0x15c204880f080e))) (q (q (w 0x29f43a3421f8e4e 0x1b4172855186ce 0xaec155886504aa 0x58417482eb0d42) (w 0x32f445645fb8a2a 0x24d450a8bd91a66 0x1b41b387630ec2 0xaac43282e905d6)) (q (w 0xf8445d821f0bf6 0x22641d283a10746 0x203c20388b70806 0x87e39380570812) (w 0x2aec4568cbd1aa5 0x143445f867104b2 0x22dc407821f0d66 0xe8420383a50812))))) (q (q (q (q (w 0x15e45d872700ae 0x22b210fc2550bfd 0xaac432854d0b8e 0x15c45282ed05d6) (w 0x153639c8c588a1b 0x156a2e3c42f1369 0xd2432f8c6f19ea 0x1eac69545fb8ade)) (q (w 0x22a407784bd1292 0x190429189b508c6 0xaa4432887f0bf6 0x197c45983490556) (w 0x22b2286c50d1142 0x322286c50d17a6 0x32617782eb0ba2 0x187c12480030535))) (q (q (w 0xe3548c1b0bfe 0xbbc17485f10a51 0x1c9c3a68aa68e4f 0xc2e78cc31152) (w 0x1d844ab87690fb6 0x1d8c49a876b0e72 0xfbc06488ad191e 0x143402b88a51132)) (q (w 0x3264c486ac8007 0x2b5a286c5230bf5 0x1ac445f86710932 0x22dc02b88a50cda) (w 0x192431347278006 0xaa443f865f0e4e 0x189e00188b70b02 0x122c57f879313d5)))) (q (q (q (w 0x19c41638a790e82 0x19345d486b1117e 0x21fc1358627113a 0x160417782ed0552) (w 0x343a313c003116e 0x229417782ed098a 0x189c450826b00ae 0x1974456472799ca)) (q (w 0x15c452866d13da 0x192431388a10b02 0x22fc00188b70d62 0x2aa467246278e4e) (w 0xbbc42287b9126a 0x15d4454858310ca 0x1c9e1748003116e 0x22fc02b8b191149))) (q (q (w 0xe00188b70d62 0x227432584f71151 0xaa443f898d0cda 0x1c9c00182ab10ca) (w 0x15c45286271132 0x19743b288ac89ef 0x15c45282eb09ee 0x2aa227bc2ab10ca)) (q (w 0x22fc4548ceb1406 0x19b444e86490c96 0x13dc450865f1752 0xaa4155887f10ca) (w 0xbbc17487270006 0xe45d8057114a 0x163202bc18f0a71 0xf341bb44f783a6)))))))) (q (q (q (q (q (q (q (w 0x189e084846500ee 0x118a393c077023d 0x5c4529476b86ae 0x27aa3dfc2c50f6f) (w 0xc5466247db81d2 0x20a62168466901f 0x190429d8d2d0a69 0x102c1be48458c5e)) (q (w 0x22a60708d3e9133 0x22b635185a10c01 0x22c6294848b1811 0x22de2588653088d) (w 0x115a4aec38509dd 0x262617682eb098e 0xca24f6c2190365 0x280e1ba8c730756))) (q (q (w 0x4c00680170ee9 0xd4c64148db91b6 0x2916330846508ce 0x20ac52184f91509) (w 0x75c1b444f98ce2 0xdfa529cb8f0662 0x304a53cc39b08e2 0xfc0d94abb8cc2)) (q (w 0x14dc36b821715af 0x16dc4f1869b0c76 0x3743664aed8d62 0x12645844b1981aa) (w 0x12ac2168d4e9613 0xad615a813297a7 0x2f661fb84030025 0x302648b800d18c1)))) (q (q (q (w 0xa3e060828f04f5 0x1a1c01286cd14f1 0x29e61428689050e 0x203a3f1c7e3050d) (w 0xad40ac480f8cae 0x19c41678a3e9827 0x271625789c4947f 0x24ba62cc3b9067d)) (q (w 0xa7c39b8ab3098a 0x1cdc559892e98c3 0x58408f4c8381f6 0x13ae20d84ea991f) (w 0x24bc35287991649 0x127c6134ce5898a 0x33ae17f852c984f 0x2ca677c5a10a55))) (q (q (w 0x1a1a67ac41102f6 0x12c43ed4cfd859a 0x2ba422c4cff8caa 0x285a687c4c515d3) (w 0xaa442e4d11884e 0x301e2918c0690bb 0x1aa25cbcb970a8d 0xfc42834d1b8e66)) (q (w 0x34862e785f69a3f 0xdf2695c62d0aad 0xe9429a4d33874a 0x34fe57f82849a7b) (w 0x283a562c48b1589 0x131427f4a0f8576 0x27e416282849a8b 0x60c0c0829b0e62))))) (q (q (q (q (w 0x5fe42e884102fe 0x1fa20c0c085023d 0x60e32984b1193e 0x1cfa3f4c3cd0a35) (w 0x187453648418cee 0x141242ecc0b0772 0x27f421d4c0b87c2 0x3334526851a993f)) (q (w 0x333639c8aa4949b 0x171a6a3c2c50519 0x109c4b145c78206 0x354e01f83229a9f) (w 0x14625bdc4b316f5 0x34e26b0c17b0822 0xbbc39e4d63884e 0x61617781848e7b))) (q (q (w 0x27aa177c5f517ed 0x109c69145f58c9a 0x1f6e32d87da93d7 0x33225fbc65d1971) (w 0xe8c6b24cb98cae 0x31163288c449993 0x1ea266cc65d19b1 0x5943e247a9895a)) (q (w 0x310632d8c408f8b 0x22aa658c00f1961 0x16442da48ab81d2 0x31e60b58c788b6b) (w 0x2e52576c64b15d9 0x19546234b958c66 0x310e1c08c42988f 0x13c21e1c4d30785)))) (q (q (q (w 0x1572276c4ed0712 0x3102278c5590c6a 0xe4c60c45598856 0x2bb62ba8aec8abb) (w 0x31b21e1c3e50785 0x10e260cc379007a 0x19c5438b191772 0xd941b483e707c6)) (q (w 0xdfa5dcc17f01ba 0x2aa2620c48d092e 0x7046664aa98a3e 0x2fd44ea81de98db) (w 0x2e436449d58382 0x14b414f802717e6 0x27e449a89390512 0xc135870d0e16))) (q (q (w 0x5fc0e081990a3e 0x19cc20f874097e7 0x17c45f586c90612 0x226c010835f0732) (w 0x31b43da852d0a56 0x2fcc0f081df008e 0x1c7436c87550f86 0x7042a48c350006)) (q (w 0x66413589d50a3e 0x1d560bf8bb10b26 0x109633d84250e81 0x19d41848a870e81) (w 0xe643b887190ea6 0x10745d5430982fe 0x19ec21287410d7a 0x17c410487550612)))))) (q (q (q (q (q (w 0x14b4295835f0732 0x30d40018c6d0f6a 0x11c0ef8bb10b26 0x147c0e0854903c2) (w 0x67c144430982fe 0x19ee5138438884b 0xc2a3a0c41b05fe 0x27f4146430b82fe)) (q (w 0x1a7424582bb0876 0x1df45c747538d36 0x1ec4529852c8eab 0x1dec3c08a150e1e) (w 0x1df628f841b15ea 0x354a44dc3ab0d41 0xae429649d58752 0x2a8c2a34a278512))) (q (q (w 0xfc299832494a7 0xcc42a24533854e 0x2eae4818c109547 0x2fae2df82d30d41) (w 0x3b6007800701d9 0xa7a5f9c33108b5 0x10e25fac0f504e6 0x24f44d184a115f6)) (q (w 0x3ec26b8a2c95f7 0x9ac16384f89823 0x1fa63f4851489f3 0x30d6113822b0bfd) (w 0x16d2636c9350d21 0x33362fb85ff0412 0x348e1358c6305b9 0xa7414d804b01fd)))) (q (q (q (w 0x14402a84649aa7 0x138c0858a449acb 0x27926b4c0150012 0x14b429583990b4e) (w 0xd245244d6b82fe 0x3ec1504d6d8cc2 0x19dc26686a69ae3 0x35ce3af833e8d4f)) (q (w 0x5fc26684d313c9 0x35de3a682dc9aeb 0xffc0064d798ff6 0x171434d4d7b8812) (w 0xe4c2804d7d90ae 0x1ac44c543938a0a 0x5fc418498b8cbe 0x2260bf80889063))) (q (q (w 0x1f9254ec17f1539 0x5fc0de47e582fe 0x1af60bf86bc837b 0x1b02002c17f0009) (w 0x5fc54346c182fe 0x1b360bf86cc950f 0x1b22361c17f0d85 0x5fc38e46c982fe)) (q (w 0x1c7e0bf871e8e3b 0x1b6238dc17f0e35 0x5fc0f646d982fe 0x11760bf845c83db) (w 0x2792615c17f1855 0x5fc61049e582fe 0x1d460bf87509843 0x29e23f1c17f0fc5))))) (q (q (q (q (w 0x5fc58c4a7982fe 0x28740b58a3a82ff 0x1c240e44b198996 0x12436647098d92) (w 0x4e4068814d029e 0x1240a74d7f81ae 0x35fc1bf4049829a 0x14042828393077a)) (q (w 0x1e843a186f90b26 0x159460343bd8e96 0xb7c45d83bc980f 0x132c4f886ad02d6) (w 0x122c2fa4d7f9632 0x34c428088a1113a 0x1a944d187a11312 0x1d0c3a2874b077a))) (q (q (w 0x2c640678d7f05be 0x132c356816b13e2 0x23940cc886c877b 0x26266148808913b) (w 0x184a1dec16b077a 0x2e5a58cc21b041e 0x1b7a614c51f0ba2 0x1b2438146df8d7a)) (q (w 0xfbc5124d318346 0x36061f785fe9aff 0x1e9a6c1c4c50d59 0x23e400b800d0026) (w 0x361e366837e9b0b 0xc1405c804d0772 0x115c49784ff004e 0x29d43d0843b0872)))) (q (q (q (w 0x200440188071346 0xd92026c4c50836 0x151a1dcc3e3065a 0x1ce450a829f0c46) (w 0x226e1d4889a9b13 0x34c26c5c1990511 0x34c61428287004a 0x36360f781f905a9)) (q (w 0x12fe26184bf0ee1 0x130e14e89cf124d 0x361a693c2c51a4d 0x39c2244d8f85f6) (w 0xbc1bb4d91862e 0x200a6c9c3170892 0x70435481df151e 0x7926cac6710ba2))) (q (q (w 0x17c2aa4d978332 0x36662ce859b0aae 0x366e3b8875b067d 0x1a72397c72f03c5) (w 0x7045524d9d8c92 0x36862e88d809b3f 0x368e07a80fd1b0d 0x36726d2c6711285)) (q (w 0x1daa6cec5990b3e 0x369e32f8cb3084e 0x27926d4c3e10de5 0x188c55145ab8b56) (w 0x2bfc50a82871b57 0x1c2c49c8d9e9b5b 0x36c617f877c9b5f 0xd926d9cdaf03bd))))))) (q (q (q (q (q (q (w 0xcac2784db58662 0x35ce3668d729b6f 0x14d26dcc18f0a6d 0x7d456bc53715ae) (w 0x11626ddc59d0b32 0x3bc4244dbd81ea 0x1adc208860e9093 0x16642cd8bf711f2)) (q (w 0x994133891b0b3a 0x30c26dfc1fb03ea 0x370626280fb02d6 0xf601e80bf05e5) (w 0x1dc205fc2cd123d 0x370e36184930946 0x246a0ebc1d70535 0x7d41338dbf0ad2))) (q (q (w 0x69429b4dbf83f6 0x16640ff81fb1206 0xb1416e41a58b3a 0x15c40f385569b8b) (w 0x16742cd891b0cba 0x109c5b341e79b7e 0x6926dfc4b10ca6 0xa820d2c9030cb2)) (q (w 0x940d04dc788aa 0xaf4161871e8343 0x255c49889289b93 0x26c416e4dcb8d4a) (w 0x3736155891a9363 0x36ce0e081991b65 0x22426e7c08106f5 0x9044818db30552)))) (q (q (q (w 0x79e43b81e7121a 0x79c32582a91b75 0x355c3b54dcd9b9a 0x374617f8aa88ed7) (w 0x374e14281991205 0x246a376c6c10dd9 0xcc456a4dcd9b9a 0x1b7e36f806e95ab)) (q (w 0x2ae619d80fd1571 0x28545f8cbf10535 0x15d40f34dd58e72 0x37340fd81f504ce) (w 0xb1469f880883cf 0x37340f481e69a7f 0x7a6083846483cf 0x167c15d82c716d9))) (q (q (w 0x79c48d459f8b32 0x2db639c8dc683cf 0x2b563528a1515a9 0x2cfe2ce8599167d) (w 0x19742ab8d99039d 0x7fc0fa8cf69b33 0x36620fac91f1b3a 0x7ee2ce81fb0b36)) (q (w 0x3654481818f167d 0x95448681c1159e 0x7d4155887703f6 0x166c0f38611122e) (w 0x36cc48141e78b32 0x21dc6dd889104aa 0x245c32482ab0552 0x23e45fb890d0d62))))) (q (q (q (q (w 0x16742cd81e70d66 0x7ee12a887683eb 0x22440ffc1c109f1 0x243415582a910ee) (w 0x247c2ce859b17ee 0x2e4698459983ea 0x9ac6cf8287053a 0x2a943838b53038e)) (q (w 0x2bfc39c8671058e 0x3694400893d1012 0xb740d281fa8c23 0x7d405f41a596a6) (w 0x24f43088891034a 0x369440488010e9a 0x245c459865d121a 0x166447c86710d6e))) (q (q (w 0x2fe0fa891f03ce 0x166c2ab81b91549 0x369448641a58b3a 0x255c3fd8739034a) (w 0xb1c3388b530fde 0x245c05f82a91122 0x247c2cc88f90d6e 0x36ea05fc1e703ea)) (q (w 0x2fc481864b0556 0x9ac51c40bf8552 0x28543d78c80834b 0x147c3f787f50fee) (w 0x7d61988afc83cf 0x2a8a0fdc3ef1a89 0x12e4223459993ba 0x66416289448b37)))) (q (q (q (w 0x1c1e2d289e48b3b 0x273435548b38b4e 0x212e4a7884a91f3 0x1a1448fcaf715e9) (w 0x253e53b8782928b 0x200c31087bb1545 0xcc42e88783129e 0x27364cf8284929f)) (q (w 0x374a53bc1990509 0x27e46cf890d0ac6 0x2b3e3a187451272 0xb7257bcd7916a5) (w 0x32066d28b3f9396 0x273267bc05906ad 0x24344818d9f0332 0xaac43b85690aea))) (q (q (w 0x2fc33586690b3e 0x240e154889104d6 0x245c12a8acf05b9 0x22442cf826b1206) (w 0x19ac15582a910ee 0x10f205fc0bf0cd2 0x133422b459f85fe 0x152243bc3310842)) (q (w 0x92c0f24891837a 0xc1c2964903832a 0x1574300490d8336 0x129434249178b4a) (w 0xeec2ea85fe939b 0x35162068512959f 0x1c6c6cac1bf0d85 0x36762eb871a9b33)))))) (q (q (q (q (q (w 0x141a6ddc05d06a9 0xefc1b24dc7892e 0x27362d189cc9b9b 0x250a1ddc3bb1b99) (w 0x106c57d4b339666 0x374e09f82de9b9b 0x151a05fc0bf1235 0x17443c1891b8c36)) (q (w 0x37660b885069baf 0x2ae26edc0fd0d85 0x7541424ab9838e 0x1ce457f82dd154a) (w 0x143774ddd8e9a 0x6fc36440059aa6 0x268617f89a08ddf 0x5626efc1731a91))) (q (q (w 0x194429b4de180b2 0x37960ca871c9bc7 0x50416e4de78e76 0x4f609e82dc9bd3) (w 0x1b325c1c2cd1705 0x300c21c4deb81fa 0xf044dc4c03860a 0x115a4dcc4d308ae)) (q (w 0x106c5954ded98b2 0x37be02781e09657 0xa326f8c6750d0d 0x10ea6f9c2c3033a) (w 0x1ad44eb4df58926 0x15ac20583749bef 0x16dc2bb86189bf3 0xc041968d869bf7)))) (q (q (q (w 0xabe15787de9bfb 0x303a6ffc0d91b85 0x940f24c0f803a 0xbec1bf4e01803a) (w 0x916122871a9c07 0x38160c882c30519 0x1aac1e0867706fd 0x175c35643c18d5a)) (q (w 0x9ac0c8853e9c0f 0x91c38d4e098332 0x9341224247849e 0x16dc2bb8538848b) (w 0x10f41cb830a849b 0x380c21c424f8876 0x1a1630f86849c07 0x37f617d83331bf9))) (q (q (w 0x7826f7c0471bdd 0x37bc22d804b008a 0x27b601b89ec808b 0x1f7a6f7c3990b69) (w 0x3d405d427f84fe 0xccc03383688177 0x38360e0854a9c17 0x37fa707c63b0a69)) (q (w 0x158429a4dff81a6 0x2eee07a8bba9c23 0x374a2e2c5c50365 0x148c7084145828a) (w 0x80605f82009ba7 0x2a2a04bc0bf012d 0x2fc5714a8b817e 0x2a3605f8a8c95c7))))) (q (q (q (q (w 0x852006c0bf0019 0x2fc0094215817e 0x5e05f80168027 0x3132623c0bf188d) (w 0x2fc6254c4d817e 0x307605f8c1c9897 0x17ea508c0bf1421 0x2fc28645fb817e)) (q (w 0x2f6605f8bd88a1b 0x1f7a05fc0bf1af5 0x2fb412247df84e2 0xc36186df03b2) (w 0x91613882ae83b3 0x1f7a157c4a50871 0x3400c46df8cea 0x35ee12a86008fbf))) (q (q (w 0x34708c0170eed 0x384e20183f717b2 0x1e8a6f2c6c91bc9 0x385600680170026) (w 0x1f7a70bc9a315e9 0x14823efc0170026 0x57270cc00d002e 0x41404e8c139826)) (q (w 0x340098e10813b 0x34c410282dc9c23 0xb0c38e4d31850a 0x2142c24e1b857a) (w 0x3f4199845a8b0b 0x96c12f82009c3b 0x3886014824e9c3f 0x388e161819d0509)))) (q (q (q (w 0x2d4470cc0131c31 0x389e1838d869c4b 0x34c6ff86cd1c05 0x8ac0e44e0381b2) (w 0x363e1808d8e9c53 0x250a715c5d70d51 0x380a716caa30c36 0x1cf44204e2f8cee)) (q (w 0x268c28f8c029c63 0x13943ef4e33926a 0xf846664e3589be 0x1ad41fe85169c6f) (w 0x2f965f282dc9c73 0x1ab271dc5d70bf1 0x38c2714caa51c52 0xc0417f8d8f0d9a))) (q (q (w 0x2fcc4ce8b8e9c63 0x38fe53185569c7b 0x17fa4cec99d17e5 0xc4c1bb4b0b9616) (w 0x126c63e43138806 0x1bd263ec41b164a 0x1bd625183050116 0x390608081051179)) (q (w 0x57611b823502b9 0x8d61ff84090fd5 0x146a68fc1731a3d 0x391635a8e438822) (w 0x38e2723c4e50fd5 0x4ac0ad4e3989ca 0x13342eb87068257 0x353430082c9057e)))))))))) (q (q (q (q (q (q (w 0xf0c3eb82e1125e 0x1dec3c0874d0d4a 0x106c57a83f30f0a 0x22f20adc25902da) (w 0xb8606f80e5013a 0x1c1e57a83ef1385 0xf0203ac0751179 0x1b344d189351806)) (q (w 0x1aac06c879b0c36 0x261c262804d130a 0x126c20d8c7d164a 0x339407a80fd02e2) (w 0x26162668e02809b 0x1faa4e1c6b5190d 0x247c34442e185c2 0x14dc1d585ca923f))) (q (q (w 0x1b0c25f4c038a76 0x126c0b887069c07 0x146c6b785108e0f 0x1a6c1c08385074a) (w 0x1d343ee4d6f90ae 0x392e2d3852e9c93 0x2bd41dd801d1b85 0x1da45068adf06d2)) (q (w 0x3f43d587b30d4a 0x331c275852d01ea 0xbfc20d851f0662 0x13ae2e785568777) (w 0x7ea3b4c9a515e9 0x331e57a89a5934a 0x370e36487c70b65 0x1e3a102c2050bf1)))) (q (q (q (w 0x306a726c33b038e 0x8ee33c82710476 0x174e2e981c50a8d 0x622d5c5a90b55) (w 0x2d6c21c4e4f8202 0x394672482e296b7 0xee26b5c61b1ad5 0x10e21dcc3c30ec2)) (q (w 0x1746f048b19162 0x394e27889109bc3 0x36de2e78db71221 0x24de70e8333126d) (w 0x2a2a72ac4d31b1d 0x74c4c84e578646 0x1ef4403896a9cb3 0x176422b878d1566))) (q (q (w 0x14e24b5c33709a6 0xa7272dc5b90622 0x1e3439c87bd1b56 0x1f7a5f9cbf30f22) (w 0x14b26d5c4ab0966 0x24d439f843d0502 0x67c4ff42819346 0x134c1968abc8e7f)) (q (w 0x39763888e58957b 0x37cc0cf8be50fc5 0x20043c28aff051a 0x397e21e8a230e8a) (w 0x38ea72ece5d1249 0xce422b4e3b8492 0x38ec3f18d7513ca 0xd6a19cc28704da))))) (q (q (q (q (w 0x1f8e1bc837d0796 0x1dea730c5cf09e1 0x9fe21e8a0504fe 0x2c272ec2ab1cb9) (w 0x2bfc69845f18be2 0x26643ea4e638e9a 0x39964fc8d268fab 0x9ac733c29d0e62)) (q (w 0x18a431a853a9cd3 0x25e657289789cd7 0x3964736c0db18f9 0x2b1c4fe8d269cdf) (w 0xb0c54e4e7184d6 0x12444f24e738726 0x186c1e444918942 0xf264a783311252))) (q (q (w 0x73273ac5d1098a 0x13fa0e6ca4b12b2 0x101c28d4ded9bda 0x257c55a87fe9cef) (w 0x257e1628d5c8fff 0xcde19d83371b0d 0x398273cc0db1cb1 0x106c4af4e618656)) (q (w 0xda273dc26b05fe 0x1ce4387853f003e 0x1e143c082c3057a 0x9ac4ff843d1aba) (w 0x133433b894e8a7f 0x3f407a853f1b1e 0xcc42e8896b17e6 0x1c14714453f8836)))) (q (q (q (w 0x1b0449c895717e7 0x27fc14483010e46 0x3bc7334e7d84d6 0x3a0673688fc9cff) (w 0xa2412780290879 0xb8a014c9f91346 0xb72741c17304b2 0x26c05946db8db6)) (q (w 0x20143eb8c349d0b 0x1c145528e290e12 0x37d46c74c358d82 0xf0c5068bbb1c3a) (w 0x1c8c39589390d4a 0x36c1628d271aba 0x106c47e86b51242 0x396413588bb1cba))) (q (q (w 0x106c72c8e71119e 0xa2416181a29beb 0xc1471341a3850e 0x12c1628d5d1c53) (w 0x1cc4552829d1776 0x9ac45d841b1cca 0x257a743c4cd09a6 0xb0c6f74e8984d6)) (q (w 0x207c12c82dd0c02 0xbe41be83e1081a 0xa43a287d31d12 0x15fc73480fd01ea) (w 0x133406d8e87120e 0x3974341841b09a6 0xd7472c826b1176 0x2fca6f7c8fd010a)))))) (q (q (w 0x1ce44ab86c113ea 0x27fc3c2877b033e 0x15cc59d49ff887a 0x22ec0e98911186a) (w 0x210642088009677 0x147c4b589f506fe 0x2acc1958ade97e7 0x2cec2b987371832)) (q (w 0xc1c3668bf31222 0x149c4ff82f9060a 0x22ec0e9841b086a 0x3d407e8e5904d6) (w 0x9ff915e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,767548818697252899169624965124),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,810728206269186100),(20,567607605098280528745254893184366885879814),(21,130868728892618215167950853),(22,7674638256168252850309),(30,7342691439533838475398),(34,103374078441400680801665031),(36,10551960966121102983175),(38,3911164660520942477378),(43,1062977070777794597),(48,64987179143083960426365063),(58,1116985626119446660),(68,386578382959305069783817540949021254909969),(75,539804728798110070748749037703),(78,67103426701361151028117639),(81,549707643026093256057979797638),(88,1711436586065690677),(93,129660504256460463429287955),(95,1013429776952729733),(100,495449291633590304),(102,118209647952019),(117,7859128219301800099880),(118,116560313360519),(146,302085178237183191116620750868),(149,557139212270719283052967755910),(151,8389304373),(158,175925081939989),(162,21475598357),(163,36875853429412795251048468),(171,4564094339509986466144403921715342),(173,18777495625971620221445480066129772561),(174,8191142590481790394518),(175,1121523314164293729),(191,15089819494550180372486),(192,905316444572663956),(193,9445872500154369015956),(194,216060880781411),(197,12081062043),(208,10773132750418941878293),(209,762659319474213650280250245124),(210,32988905898016),(217,810742502202318980),(218,1026919682631073957),(219,1026915284316102788),(222,2150190453584585897409895756611588),(225,1612350795918647337),(228,10847144907794660253702),(229,26390829465622),(230,563003285909987388),(231,95668787273862),(232,126455515512999),(235,1396143375027314697),(236,6287809442182819050681956124639236),(243,115154353777909426801123369),(244,122060220711071),(246,1769972931565568044),(250,13208377720165559361609),(253,12987016787981905879113),(255,563006584780136489),(256,102266259734690),(258,13577312605488510509093),(259,14020966716625668907040),(266,633901773675207329297907171490),(271,1657386792661942313),(278,15680227885003563122702),(282,1117016417277452433),(285,60479716868155),(290,1860040527677202491),(291,14610330271413866733609),(294,9335137994714801275044),(295,56494218272293882079899336603882012676),(317,102266662445202),(319,2474704065155258334920596617863188),(320,1032478868728189097843257540661),(327,12483715221),(337,1909574075458830367),(339,1098995421161300116),(343,1531292598487629892),(344,15975429839976319565850),(346,119859586490514),(347,9445746397715132317841),(348,2924853),(363,8191138083033805144206),(368,614085362912236478247050928277),(371,80273342496835),(375,1639378441399312433),(376,887298196832829572),(377,896305396087570564),(378,950348591616016516),(379,124804368744580),(388,7261835529744121292993717613133828),(389,247610980104290664207699984388),(390,11953940565911115702276),(393,8301958181607116439685),(401,954875284611965060),(402,1026932878649892996),(403,1026937276696404100),(404,1026937276964839556),(411,2150190460839210870385628521054212),(412,18481884193361577964923049771372461268523542346890838244753412),(414,12027664488512367419398),(415,12027736546106405347334),(416,12027736550504854511622),(424,122060220784775),(426,963883583378350214),(427,1035941177416278150),(428,1035945575462789254),(429,1035945575865442438),(432,111225344864142638381924361),(447,15053020595190753755202),(449,923326993851793540),(451,932334193106534532),(453,986377388634980484),(454,119860593524899),(457,1585320401457225760),(463,126034501605920164077404172),(467,1715922041267961924),(476,4169401057656271609924),(477,262474421894989857770917347364),(478,53330340913183),(480,123324527390597732566097986),(481,1860048774350102601),(484,34156213151731934791614537),(502,106389051217826614702506001),(521,508962286787174438),(523,594281344819665938696702656648),(530,11363649242107861958661),(537,981902380739747986),(548,120960574849172),(552,9445872506202152935572),(558,983027757818548728225922727940),(562,122060220711062),(565,1013428127551529110),(566,609136625549340423124380074134),(570,1531276106215890964),(571,3137895),(579,1098996520874180756),(584,2535563671855448907461402672087084),(607,119687567288493311217205314),(609,32988704530454),(629,9076843046387410321519),(630,123160269340830),(632,1071984270166769830),(635,9150634525732254580777),(636,68725986730022),(646,9187519006129790722216),(656,756685010740740136),(658,71637304344289428509073540),(665,604185166959516967586600624276),(668,1062977070777794724),(671,18777495630925798230226230424075935764),(678,20871757918),(679,21476155452),(680,11843170023428594368520),(681,4612194980714644938793),(684,1026937826452086931),(686,1878056575655616589),(706,1085491218744918185),(708,5030607103040759198264794079887496),(716,13614192578988086059081),(717,623995532539951397781544468676),(718,3726481021160592318496),(719,12544240880419607224340),(725,2535581007852476998544656895000622),(727,13429788193594314358828),(728,13429734148748914294828),(729,13429788193594314162220),(730,307042076661112988414421516332),(738,76473302878739515617616004),(739,127008023060627),(740,1080994217999302828),(741,1135039063399170220),(742,1135037413527748780),(745,1612350795918622767),(750,13503521126143398363182),(755,131957436235982),(756,131957436039342),(757,131407076245678),(760,114852565098909483380678705),(761,9335174015816044224660),(762,1121517267924459668),(765,9187519004480523280552),(776,563012082741035061),(787,7933032307332180639879),(792,1153060608666992819),(829,27808430166968156451012616),(832,1441184868859117585),(834,1711436585126035507),(837,1711436585126035516),(838,7707625167042179892444456842395668),(839,37782916796576829731733536),(840,107605761626495690282967060),(848,1153060608667254972),(850,3383639),(851,210014103625815),(862,1751936540138848260),(863,1121531005711491109),(864,1769950938648330244),(865,1787965337157812228),(866,14056905428455328612372),(867,126033025614159698469126149),(868,1823994134176776196),(869,3318039),(870,1842008532686258180),(871,7748447747163028619411),(872,126033542186047456325828627),(873,15385147558008749203476),(874,1445681871416770596),(875,9187541525778134745284),(876,1751958533056086060),(877,508966136889966640),(878,562997787881865236),(879,1860055372158091323),(880,3318025),(882,3481873),(883,15237560077027937501210),(884,15385134029617613914138),(885,3186967),(886,25994340227052891329839108),(887,14942159959822749024260),(888,3514653),(889,1153045213624926303),(890,250089580634926464646756073489),(891,16980549716),(892,3383583),(894,3514655),(895,3547423),(899,4169419077552741957705),(900,252559716987521837668862312452),(903,3481929),(904,68725315903541),(905,2695465),(906,3547433),(907,15495814494059871223834),(908,307042983687519092713074475052),(909,1783483730447679532),(910,1819512527466643500),(911,1842030525603495980),(912,14499618272979467206722),(914,1031445275242299525),(915,905311496099233927),(918,563012083211083824),(919,1400645875143065608),(921,3137847),(924,3547447),(925,14942340130748496445506),(926,224307217989731),(927,30528513261094473681764357),(928,30528771538038851413549064),(934,3547457),(935,3219821),(936,68623687457153195983484299110966116396),(937,42540427933790804630471768255534235668),(938,12581143384562709635110),(941,3252551),(942,3318087),(946,463924093772152873),(947,1481734860644696132),(948,13023856230184547663945),(949,74357424408490929508958408),(950,80273342496875),(951,1026900988382969956),(952,14610298737421724516418),(953,900800198816596040),(954,954843394345042004),(955,1134987379439861884),(956,1080944183911415920),(958,255046176864326375480163336233),(959,20804984870),(961,1720442135448969310),(963,250092300902524074243339313174),(965,34155954825238614504636447),(967,3800421137436423536662),(969,1387190602873348146),(971,981902380337037398),(976,3514721),(977,1035908187637710950),(979,1008886589873487968),(980,9445872508950864896200),(982,15385071001765033975876),(983,3449189),(984,3481957),(987,27649646652),(989,3449191),(990,3481959),(991,27649646645),(994,47832312971295),(998,15385039458423552778281),(999,15053047628335000698926),(1002,3023157),(1003,3481969),(1004,1085494518890438791),(1005,120960709206197),(1007,981897982156111924),(1008,76472860084835697019748486),(1009,70126184003803232857030790),(1010,51177427936563469212387987541813526534),(1011,8892362091552025682056),(1012,1153045214430617760),(1013,136354073264332),(1014,1085493419378811013),(1016,1531292598487629877),(1017,11843372695856515293204),(1020,15790975927630359339028),(1022,8302039248048467902494),(1023,391859901523443743),(1031,1031445275377049801),(1041,711649014467035166),(1044,1108007568822427798),(1045,32988704587808),(1048,262466865186185465618499887131),(1056,1724932539460239410),(1058,70126147096801536703266948),(1060,29059375154),(1061,1725066680080195606),(1067,633901773896676373164203933900),(1068,77380587588826834210037908),(1070,945892588104166460805685567520),(1075,959359089606967336),(1083,1540287703517159497),(1088,13577366650332836864017),(1096,487301963791058876397327476192998517260292),(1100,8892375602350102446216),(1101,1153060606586691772),(1102,8412679160296561352741),(1103,8486403092793753395252),(1105,1080990366486618164),(1107,9445818456959444811983),(1108,125908377215123),(1109,8117526758669507674244),(1110,7464553207370559846349260808912944),(1111,51682885672982),(1112,484618587878160562658016075672232953266244),(1113,2292182188181463838263381710028846),(1114,1914089222039158820),(1115,1139534415078768836),(1116,1391671665264181284),(1118,136349240836228),(1120,25637544058),(1133,981901280825409620),(1141,29319919473868721810046984),(1148,67076517920800),(1153,1333121018059104264),(1158,13134536697925339521029),(1163,126044094007425630628061232),(1165,1612356293946564646),(1167,309521885785499995704404811836),(1171,21475328031),(1172,12618036868861838114889),(1173,12618036870511105556559),(1174,25636610142),(1175,1540282755446382614),(1176,25636356179),(1177,841868142126996347231526092820),(1178,3416421),(1179,3210102804131644243975),(1180,3383607),(1181,210015110307871),(1182,3416445),(1183,14056855885013754445856),(1184,37783433354953239219109968),(1185,210014909112423),(1186,309521886043794948981476966473),(1187,102265185853589),(1188,27716730902),(1189,23019110422),(1190,9445818456959444705440),(1191,4501514517374181236809),(1192,20804182038),(1193,170430141210655),(1194,1531274456680013844),(1195,3383679),(1196,3137917),(1197,68725785722940),(1198,1008928925903593630),(1199,3136315825087020679188),(1200,5839167519),(1201,9002970490153102114949),(1202,959382182841196677),(1203,4612194984565083340848),(1204,4612194984565821636688),(1205,56630687973455),(1206,23690330206),(1207,16443154556),(1208,9445872512251077689564),(1209,1612349146651205702),(1210,120960574963893),(1211,21542846558),(1212,549499634591768614),(1213,9445746393866908729503),(1214,29058547750),(1215,1153058410180960457),(1216,1108003719927685270),(1217,2271904730338006202848682145497134),(1218,462801633210464800051949072153440669573126),(1219,53332421550112),(1220,25703186464),(1221,1139547611097530583),(1222,1153058410315186389),(1223,12148080680),(1224,426024),(1225,1013397337400311944),(1226,27716960350),(1227,67076518019104),(1228,3449141),(1229,15348127970173423058976),(1230,13245226163519336554518),(1231,2548021),(1232,13134536690778379984932),(1233,3416405),(1234,12581188418360295743561),(1235,73753182891143743537709225),(1236,3137845),(1237,436899746758918176),(1238,1445708813008764960),(1239,3579091732649117876256),(1240,20737130544),(1241,169878573416480),(1242,1040449725517078678),(1243,228702445502496),(1244,14094852772111974023247),(1245,3449173),(1246,25692699239112873404039188),(1247,9335174021313602404500),(1248,7933005284632488460420),(1249,9335178533710396661980),(1250,9003024534998502449353),(1251,25636610158),(1252,999917328266420359),(1253,3137857),(1254,14020088513050473963605),(1255,2629943),(1256,2213848006016092078100),(1257,990909029768831124),(1258,995412079304810661),(1259,9445818456959310438560),(1260,756686656652083240),(1261,1121523316177813670),(1262,3023207),(1263,136905640345652),(1264,136349441753140),(1265,9445872508951536042172),(1266,262470492037476332793191841836),(1267,16980549684),(1268,9445872513900344999997),(1269,1121518367436087446),(1270,98967322140813),(1271,1603336997244919844),(1272,25636380763),(1273,436900846270545952),(1274,210014305050718),(1275,1044947826982305928),(1276,3416373),(1277,9445872508950931939516),(1278,2793781),(1279,2765566019723765530816192284171071175669751828),(1280,12101424440460393652241),(1281,71637415128354257066598598),(1282,30528992889958886600376340),(1283,9076766473647195152519),(1284,60479448154144),(1285,29319845709414273399390228),(1286,3514709),(1287,1153060607592603709),(1288,1031448024156020871),(1289,1013428126947205270),(1290,3383655),(1291,1031441426750709908),(1292,25636356187),(1293,77380587593335931865440464),(1294,25636356147),(1295,9335052421375286984858),(1296,9445872500154973159629),(1297,15384967400829514850324),(1298,508967237341282352),(1299,30528992813381748808515604),(1300,1139527817807634633),(1301,15386444595800473632788),(1302,1720563080452825110),(1303,3121509),(1304,1391681012522254396),(1305,9076811512392852299974),(1306,34155880916661280966967316),(1307,27917778976),(1308,270245118056103968),(1309,270245118056071188),(1310,32988905865236),(1311,208915598680117),(1312,74357940935342691024781490),(1313,563000534983131174),(1314,8523395679379461947524),(1315,905310946343420049),(1316,1108009218089869510),(1317,208915598639164),(1318,53174312725013603862994049607858200636),(1319,3468402264857574031380),(1320,34155954825252360077754390),(1321,1612459098283761702),(1322,999917328669073543),(1323,9445818456958974943392),(1324,136903425425460),(1325,32988905914400),(1326,3557081120),(1327,170434436153382),(1328,3121473),(1329,131957435981998),(1330,163281503649824),(1331,554661822473859659052858130574),(1332,3468379744109651730463),(1333,8560320698775009566884),(1334,1540284404713799750),(1335,1860039978257104966),(1336,1387154318989631508),(1337,1098995421161226333),(1338,3449175),(1339,11363649245956354228265),(1340,34714098371530974360876913147404806476809793323014),(1341,175928370397215),(1342,3449161),(1343,2892105),(1344,29319845686892427106058248),(1345,29319919473868721944264712),(1346,67076517937190),(1347,262468981064678267941168398340),(1348,13577312605488041033805),(1349,623995533130310267332200071364),(1350,1139514621721690274),(1351,3449129),(1352,37783433305411993916112928),(1353,37783433305410893599178784),(1354,169328817643556),(1355,2150183033198643116711202311913476),(1356,1603349094557589540),(1357,117658348167263),(1358,33551491928950896100589612),(1359,23689838630),(1360,76473561146694288360972484),(1361,13208364209366475923529),(1362,20804182054),(1363,21475631152),(1364,13134545706772720951337),(1365,549492487162134560),(1366,20804427814),(1367,8412616116498780954676),(1368,1612345297018077222),(1369,3514711),(1370,2810167),(1371,10920981453922841731110),(1372,1612476689999912967),(1373,1040449725718405270),(1374,562997787882020937),(1375,1711436585461653596),(1376,1531278304836354068),(1377,76473634987712128990462130),(1378,1531345375045763125),(1379,1531277205324841013),(1380,1855536378495516725),(1381,896269657999843381),(1382,1153058410180968679),(1383,1657386791655301168),(1384,13134568224770857803817),(1385,12987016787982039982112),(1386,15237474527328594370598),(1387,604186074354943536044875022504),(1388,23689920544),(1389,436900847075950624),(1390,1531274456545656883),(1391,1540282755446382662),(1392,9445818464106941382829),(1393,633901471333153050184327495884),(1394,24093081710),(1395,68723033817120),(1396,3468379744108309430294),(1397,563012082741067817),(1398,76473745654667421699965096),(1399,1855545176266244144),(1400,68727060586549),(1401,12987016787982039646225),(1402,12544240884268099321929),(1403,4612235519711112560688),(1404,210015110225951),(1405,15385147574503101579341),(1406,1612350795918647366),(1407,3547445),(1408,29319845686892426971840520),(1409,73753182904656193364926645),(1410,37783433354950489835978772),(1411,1445724207111176252),(1412,15385147560759206117436),(1413,1589832798251384880),(1414,34156139337732942207516704),(1415,29319845686892427106353184),(1416,279804977834523939713378205728),(1417,12101519022650443767878),(1418,3579051200253008281620),(1419,125357010518181),(1420,8892402627796626940069),(1421,1585388571379613728),(1422,25692699261640218597556232),(1423,1878051627853185044),(1424,9335097462319832473764),(1425,6896623450106886374054148761600020),(1426,193520556761173),(1427,12544222866021097775172),(1428,1878051627853299732),(1429,1531277205459083284),(1430,3481897),(1431,1540284404713824326),(1432,3210102802481169088534),(1433,14094924823110485860422),(1434,176480005619772),(1435,68725651243040),(1436,1098995421160382485),(1438,8560320698775009263749),(1439,25703186480),(1440,1108003719927218271),(1441,436895898468220960),(1442,963862685744357416),(1443,8389361696),(1444,9445746396615486808224),(1445,1873523836016951304),(1446,15200572027033648439366),(1447,7674566190327676371077),(1448,9445872500153832251552),(1449,14020088513050473963580),(1450,76473745654672370307825840),(1451,62871669684270893737582734),(1452,24092491814),(1453,32644723813301223768604740),(1454,1585320401457348639),(1455,14020088513050473963612),(1456,9445872513900344090685),(1457,1135024764445753439),(1458,1153058410181042407),(1459,1098999269653364869),(1460,1860096054423994406),(1461,9445872513900143747260),(1462,1950110871292796966),(1463,1531305795311542354),(1464,9076843046387410083975),(1465,7010483411371250794591),(1466,117112082825397),(1467,12101573059248096681992),(1468,118211795779765),(1469,9445872500153832145056),(1470,130303671771268),(1471,614092617205123017508533903399),(1472,1013430327111630998),(1473,208915598884949),(1474,8560329696077853819015),(1475,24093089830),(1476,4169428083101051199520),(1477,131951059410985),(1478,9003002017000365129797),(1479,13208332683068834390054),(1480,9335151509363249086587),(1481,9298239956233342033961),(1482,1720513061868585126),(1483,495452590437023782),(1484,1153045214430232671),(1485,9076870068535266418886),(1486,9002970490149545255045),(1487,1153045210403168349),(1488,562997785398607903),(1489,1134993975838171159),(1490,77380587570812985120686244),(1491,9298185943824139460677),(1492,1153058409375523029),(1493,1026940575633997924),(1494,12101573072442572177416),(1495,1130538760830238870),(1496,1612349146651205673),(1497,1441214007192395808),(1498,202317723689008),(1499,7932901679850289528979),(1500,3791573151829844753678697739414803464728158229),(1501,20804460563),(1502,193520556793888),(1503,1153060605445120093),(1504,9445872510600199241915),(1505,1612345298024710185),(1506,210014103674911),(1507,7674777890300112208007),(1508,8560329692229227577479),(1509,1117015317564457119),(1510,74962477582580656228262038),(1511,108208011408954305232642149),(1512,20804755494),(1513,1139534415481462938),(1514,23690199062),(1515,3579091739247529689110),(1516,1013429776953188487),(1517,208924121587772),(1518,1711436585461653564),(1519,208915598762076),(1520,968387732626989206),(1521,9150553446643297149060),(1522,1720550987703746607),(1523,1153045214430625887),(1524,14315231909132372639788),(1525,9445872508950931742893),(1526,20804231206),(1527,195720251220004),(1528,1612459097813729318),(1530,170430141087763),(1531,9187550532977523703905),(1532,1603340847884836932),(1533,980480551227314684194674253890),(1534,1603336998922854436),(1535,25636462686),(1536,25636356155),(1537,623995533130310267332199809188),(1538,134702322122836),(1539,9076870067985376272585),(1540,1080983771162443888),(1541,1585381974309847072),(1542,108312969494662),(1543,1333088032240345093),(1544,210029672849439),(1545,67103426489691418181910670),(1546,122060220710935),(1547,118207567093831),(1548,70126110207819738898407560),(1549,25636487227),(1550,65894390187793823386845316),(1551,2271899778577775274351287710793772),(1552,1819512527466668073),(1553,1445681871416770568),(1554,216195324652552200),(1555,563017030140936224),(1556,508963389520461862),(1557,7748142940296344128765738736795692),(1558,9335151509363249086651),(1559,495452590638350377),(1560,51680267993110),(1561,1139548711078707404),(1563,138555108892765),(1564,9150670559477277343948),(1565,8892371093253386739848),(1566,1117025213370474697),(1567,73752887671172173986431108),(1568,123314344747336099095494722),(1569,138553499295951),(1570,9445872508951535780027),(1571,633901773896662832675353378978),(1572,529889116310689490254967406624),(1573,8412697195593711812805),(1574,604183655986723406334272274580),(1575,2941239),(1576,14942340134597927993410),(1577,14610298741271156064322),(1578,6308716582),(1579,1477290084083990536),(1580,12027736547755672788998),(1581,3800484181232660586504),(1582,752127528801665032),(1583,237502900961340),(1584,3579060210199834181654),(1585,21542354966),(1586,13614134027244725207072),(1587,968391031363379333),(1588,1044945623596015685),(1589,9076766473647598149791),(1590,126041880375618785197236244),(1591,74357498236005667501834374),(1592,15436906723),(1593,1044949476249747589),(1594,70126110207823587592184006),(1595,463897152649953288),(1596,60479649480735),(1597,463897152649953302),(1598,53332153114644),(1599,7674750867053080666247),(1600,563012082740985904),(1601,1400671166997897247),(1602,131957436063918),(1603,9445872513900143747292),(1604,1067478469435760772),(1605,12027664488512367419431),(1606,170431214927919),(1607,82473305309217),(1608,7859218307238809895077),(1609,9445746397715132653728),(1610,9445746389468392456351),(1611,66800826099900788803485832),(1612,1121513419298078868),(1613,76473782561672966145056988),(1614,1139534415078654100),(1615,1391662868097286164),(1616,1108009217821393055),(1617,8892375604549394137252),(1618,1134999471584419880),(1619,1603411766250586180),(1620,68725987065909),(1621,13577312604388260708369),(1622,7785431311700773118084),(1623,609136020496080754009288392838),(1624,9187514494832574906515),(1625,1121518367436087431),(1626,34156213124709237045723168),(1627,73753367372096930460377261),(1628,1031445275242807497),(1629,9003074085041173471396),(1630,1121526065091354820),(1631,1108003720128938134),(1632,66498779297098099254927508),(1633,1121527164602982497),(1634,1098999269787607236),(1635,279804977834523940813695238217),(1636,1153060607123661005),(1637,9445872506202488479932),(1638,61147003104704680988997221355635703874),(1639,86441664509200145985036310),(1640,32644723813297375276466196),(1641,12544240884268099248148),(1642,1603340847884836900),(1643,9445818456959444656288),(1644,9224493560170953719986),(1645,1153058410180960485),(1646,169328817643540),(1647,563012082606710825),(1648,1121517267790217349),(1649,1400676115538296870),(1650,53332153114646),(1651,8389361695),(1652,8389304351),(1653,13134536697925339783204),(1654,423386199232135190),(1655,1603411766250586148),(1656,1535760461839351828),(1657,188572754436118),(1658,8892344050210917433480),(1659,1035941177416278159),(1660,436896998315548725),(1661,1153045214564941973),(1662,208915598884972),(1663,1139534415213011125),(1664,1153045214564941983),(1665,68725181661252),(1666,1153045214363123867),(1667,169333179719700),(1668,9445818456959444811977),(1669,21475631164),(1670,21475631157),(1671,3579060208550566739990),(1672,1031442526463664276),(1673,68725181480992),(1674,10805551189),(1675,74357719601440902302261449),(1676,1013431976714305617),(1677,20871856238),(1678,76473782476094126723580058),(1679,1585320401322975249),(1680,1657456062096048208),(1681,32988905996310),(1682,633893310382754741953678794902),(1683,169330495365170),(1684,1040449725517054102),(1685,9076901597031260020902),(1686,1067452079008948356),(1687,1031445275242733716),(1688,53175367061162516977590561641689399302),(1689,8744801638765309755528),(1690,1031445275242733749),(1691,23018749974),(1692,1139534415078768788),(1693,1950091627557437460),(1694,73753035317191154398240964),(1695,210560033898532),(1696,32988704538646),(1697,9187577559523157352663),(1698,8302034753246343725201),(1699,169328347742228),(1700,175924612169745),(1701,9187518998432538239112),(1702,1657386792661884945),(1703,9002979499001624297605),(1704,21475229727),(1705,11438233373678686683154),(1706,1013427027905642644),(1707,1108007568553951367),(1708,1108003719927611527),(1709,42540427931314924294277170498675302548),(1710,25692699239116721896177684),(1711,76473561187228334476247204),(1712,1153054010859307153),(1713,1139534415213011092),(1714,122060220211335),(1715,29140413841428),(1716,1040455223410417811),(1717,484582529668026324083056306060420844994596),(1718,1040455223679312073),(1719,5192923331761572848961158962184406),(1720,170430141087775),(1721,252563344724350999821138575364),(1722,262472003526792244406432153644),(1723,29058629680),(1724,25568968752),(1725,1657386792527724585),(1726,633901773896676373163666931885),(1727,4169459609949992198192),(1728,13577312605487772540976),(1729,210014103674967),(1730,1008926177124515936),(1731,262470492037476332790507159556),(1732,15976740414958627766294),(1733,11363649242107862130708),(1734,12685050031),(1735,2150158272886700121074969509773318),(1736,120960574890117),(1737,8117526773515532419205),(1738,14647012054643396198404),(1739,10920927384338698674184),(1740,2150098843603384418182525842767876),(1741,2150187984958800258232302042628102),(1742,14610330274165867102252),(1743,170431214952489),(1744,13577312601639481843760),(1745,262470492369526738817313333252),(1746,210015110439015),(1747,75264118773201901591314632),(1748,1153045210403168337),(1749,9335065932723052249140),(1750,8783305930102883478211016738119700),(1751,163284389371945),(1752,31133566511758590756855849),(1753,463926290513526825),(1754,12101528030949210136644),(1755,9150629986940402581575),(1756,9003074085041039228965),(1757,963883583378350231),(1758,1540282755446358035),(1759,1139534415213011077),(1760,53332152811551),(1761,2515296122367639844610651296153604),(1762,21475270704),(1763,12986944723789992796192),(1764,1842030525804879918),(1765,1860043277261791305),(1766,15385147574503235821645),(1767,1044949476249747601),(1768,107598198429891477224464425),(1769,9003096605238333579460),(1770,1950285694715346982),(1771,14094924823110016024614),(1772,193520556802128),(1773,14647106643978392584196),(1774,1950091627557437481),(1775,175928370339857),(1776,8191250673024489439367),(1777,9335115478367811158180),(1778,17614319630945720442027993338986151940),(1779,17614319690372888063741565640026431525),(1780,175928101961761),(1781,15089828501747421822980),(1782,479174403733819261588376388718254826782726),(1783,5030535284682692308322512192331861),(1784,1711436585125773371),(1785,1387164214124453908),(1786,77682634396113325733371989),(1787,9335137992517053128864),(1788,8892371098750475092164),(1789,77380587593330982452273328),(1790,2150158273491421285300415744196626),(1791,32039965697034236815646726),(1792,1333091880732368901),(1793,2150175607069896720337864199553028),(1794,1387137825308483604),(1795,210014304976943),(1796,51509734935509093717681610144325091332),(1797,12101455965657785245703),(1798,1612349146650951721),(1799,9261364533069216522436),(1800,1135026966690889852),(1801,9298172442926567202940),(1802,1035947774888738918),(1803,15385039471619370270793),(1804,981897982156013608),(1805,1819512527668027438),(1806,1540278906820042759),(1807,1085469776657326242),(1808,462800636086631481998646253099472864296966),(1809,1387164214124494893),(1810,5192923324204827092540659160317992),(1811,17614319690375003757757909580850020358),(1812,2150185509078979950894333829464070),(1813,210014909112367),(1814,115465624150921100168716361),(1815,56494684819709154781658723718304800774),(1816,4649849670566590557038436692010579754137829382),(1817,15385048483766427336781),(1818,8302039248048468779060),(1819,61148727136756579308606256859679653954),(1820,76473450434699699634307231),(1821,202317723697199),(1822,31133566489237843035340822),(1823,609139043437913678974176051366),(1824,136350113390724),(1825,9445818456959310102673),(1826,9335137992517052792977),(1827,9150598493086273863839),(1828,3023169),(1829,13134590742768994590756),(1830,463918595878076423),(1831,6641544021898312056884),(1832,24763564064),(1833,9150657044827889516646),(1834,17614197995917986568886079444981268486),(1835,41875631369449486008200261808541991044),(1836,1384500),(1837,8892375604549394178212),(1838,138549807210581),(1839,166075409377095964866428367900143725477894),(1840,1044962118283944007),(1841,8782530966338520241272636886368262),(1842,229253879078962),(1843,46732801359894),(1844,5704687638),(1845,1112516666678870180),(1846,53332153114677),(1847,92915242819669),(1848,53332018872373),(1849,479136017752451250220988877174956072804384),(1850,4169428084752130916425),(1851,9445818456959310471328),(1852,11342094357),(1853,3726634162791054221332),(1854,1137465965419734846642009414559371579250327558),(1855,83018832584754),(1856,1117015858729361461),(1857,175929444540433),(1858,62871780364728738858016904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692197,get4 s2692197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27d435681b91b6d 0x1e244008aa515be 0x241c014857f0e62 0x3d406d818113fe) (w 0x37bc45780ef01fa 0x24844b0883b02ee 0x397420d88fd0d6a 0xd7472c826b1176)) (q (w 0x1cfa0c0cdf5010a 0x39c40c0473f860e 0x24ba0c0ce590836 0x26b474149ff9a6e) (w 0x397a59dc3f502e6 0x38a4311861f04fe 0x169471d427f84de 0x1b34361837f0e36))) (q (q (w 0xb0c15e8aff084a 0x38a421e8d5d0f0a 0x9fe13f8e650fa6 0xa2e50286230515) (w 0x1faa161ce691cb1 0xa2a5f9c4ab0966 0xc1c0cf843d13fa 0x3e4079837f0d9a)) (q (w 0xb1437a84cf09aa 0x5ec0bb881f1076 0x3e645d841b02c2 0x145464a84ab0fd5) (w 0xbfc145c8cf16a2 0x9ac07d883b12be 0x23f416180db01f2 0x60472e8e590836)))) (q (q (q (w 0xcec59840f9897a 0x131407c433b838e 0x1e4439c895081f3 0x135672c84cf925e) (w 0x1bd647e8b51119d 0x1faa26ac0f909a9 0x2b7a4fecc9509be 0x1a944ab86cd0782)) (q (w 0x35743918305060e 0x3f407a82c51a4e 0x22ec72c841b04d6 0x3e673c84d501f2) (w 0x30ca26ac2591955 0x30ce71c89c3080e 0xa2e47e81770515 0x1cac50684751ca9))) (q (q (w 0xc0436487030346 0x20ec73c895f0516 0x9ac07d80fd01ea 0x74c20d84bd0586) (w 0x3e40c088bb1cb2 0x19fc70f41a39cba 0x16dc61989c30c32 0x27f2161c85f0af2)) (q (w 0x5dc467828b0dea 0xbe46ae428b91fa 0x159c0c782c50a76 0x14fc4888e7d0a46) (w 0x106c16189211cf2 0x3f413588bb03a6 0x20ec145817701ea 0x194447e84cf01f6))))) (q (q (q (q (w 0x396407c89070346 0x349a07cce5d0302 0x60624580db193e 0x396420d826b01f2) (w 0x68e0a08cce81f3 0xa3207cce6f01f1 0x27e44d18a231c42 0xc44707869a8587)) (q (w 0x2bca23ac6510b86 0xfd412c8b0b02e6 0x159e5318cc287eb 0x1cf21e4c5d10791) (w 0xc0417f86f58d9a 0x22c2381cd5d028e 0x268c49a82810cde 0x2c4c2f789728503))) (q (q (w 0x334414087630f72 0xa022f7c2ff0a3e 0x2c8a140c51f05fe 0x2854184473d831e) (w 0x289c39183071163 0x66428f8daf0512 0x65c704495f84d6 0xc2462781d892e7)) (q (w 0x6646d98daf03c2 0xcea0ecc1c104d6 0xbfc4de433b81fa 0x2e7c21d49fd8332) (w 0x1cac3528a0d08b2 0x29b2579c41b0e46 0x1c8c33b86a51bfa 0x106c1438d5d0e06)))) (q (q (q (w 0x1ce412289728e07 0x65c37a87850ef6 0x1e1457f82870512 0x15bc336424584d6) (w 0x6fc1998b308deb 0xa43988d9e8667 0x257c13580031617 0xf641ee82d69627)) (q (w 0x299c4ed45e58bca 0x17a411c823d047e 0xa1c09d843a94cf 0x1cc44fc89a30da2) (w 0x9ac20d80f517ea 0x1da63b484fe8da3 0x10ea591c06d16ed 0x24024d2c41b134a))) (q (q (w 0x22c25bbc5690aea 0x14ac3da87ab0e2a 0x22c6135851f0332 0x331a5cfc93917d9) (w 0x224a619c49b0836 0x30d644688891cea 0xd744458aaf0ef9 0x327e24582148efb)) (q (w 0x2812533c5e514cd 0x27f64fe8cab8c46 0x78419581b913b5 0x1ca43528b2d08ae) (w 0xbfc4fe4cc78e46 0x12ac70c49fd8332 0x34de1748d8e999f 0x1a424ffc4d713fd)))))) (q (q (q (q (q (w 0x1e143c08aff0f62 0x24d42d086909b1f 0x1e443c486a115fe 0x106c52784590916) (w 0x363e6c7843a9b67 0xaec3c88aff0519 0x36ce0cc8db3125e 0x283e1468a0f0d21)) (q (w 0x34726dbc57b0cd9 0x334268ec4df1a0a 0x177c2784cd185fe 0x37d610b81b29bdf) (w 0x27f2704c5df0c2d 0x3ec4ff4e0f81b6 0x3f40df8ae893ff 0x387e13589fe95d3))) (q (q (w 0x35aa64fcc9f149d 0x1ab435585d70baa 0x171429d4d6b9802 0x22f22e2c6510a6a) (w 0x6c429d4e2180ee 0x16c2ad4e298632 0x357e3288d5e9c73 0x3d42e2801b049d)) (q (w 0x2bcc17c8a0d01fa 0x9ac1438d5d0e56 0x149c13e841b11f6 0xa1c09d80ba95e7) (w 0x106c06d843b0052 0xc2205dc9a304d6 0x24d459687bd121a 0x66428f87310e6a)))) (q (q (q (w 0x19bc542413b84d6 0x28544ab8dd69c77 0x1c8c49c8bf49baf 0x9ac19d82871626) (w 0x222589c41b0382 0x21ea044c1490116 0x2efc348408b81f2 0x27e44d189350876)) (q (w 0x1a4671f855a8293 0x10ec3c28d890ef5 0x36262058dfa977f 0x5c00680130ee5) (w 0x34962728d249bf7 0x2a826f7c3451bdd 0xfe47044aa18622 0x115c1958a029c13))) (q (q (w 0x52412087890c32 0x59406d82c513a2 0x664205883b09ae 0x2b3444a88fd0516) (w 0x225272ac41b086a 0x39544bf8e5f9cda 0x1e1457f8d469cab 0x39be2458d478876)) (q (w 0x3954738cacd119d 0x15a42b588ce9cab 0x39e64bf89069ceb 0x2b3272ace751caa) (w 0x20467a4e7d9cea 0x94c704881f014a 0x36c0b289d10482 0xa2c3ec883b1b1a))))) (q (q (q (q (w 0x225415d8e7511fa 0x39f444a81991cda 0x39d47388e551cf2 0x29be1958a6e9c13) (w 0x2252710c07d1c41 0x1ac435a8e559d02 0x177c68b4e099c12 0x39c673689e69a2f)) (q (w 0xbe422b832b1bf1 0x283441d843d09ae 0x1c8c395828b0d4a 0x23f406d82c5051a) (w 0x279c0cc841b1ce2 0x3a02738c649119e 0x241c7388e798d6a 0x3826704864913ce))) (q (q (w 0x232c738c13b1b3d 0x36c6c74e7d9192 0x1a7434f85a10916 0x367a6c7c6b10c92) (w 0x3a1e6938e81933e 0x363c4808e8984d6 0x39f42c0866d0c66 0x1ac43248e090836)) (q (w 0x21fc447804c9b1f 0x2262745c88b009b 0xf4c17c8cd7023a 0x280c2458dab16b6) (w 0x18cc34e869f0b42 0x3a2c444866d0816 0x222c44685810a3e 0x106c21a8d8f1106)))) (q (q (q (w 0x226635886491c12 0x1ca42d087b119a9 0x280e0cc828d0ea6 0x275a5adc5e30c1d) (w 0x1cac0bb8a0d158a 0x9ac70f8285106e 0x2b160cc841b11ea 0x106c56280db1405)) (q (w 0x1cdc4fc80ba958b 0x9ac19d8d9f0e62 0x19b43198ac51202 0xc73e85811cda) (w 0x1ac43248e090836 0x287205dc8990576 0x20ac16f88999396 0x275c64a8daa958b))) (q (q (w 0x320c6b84d8f82ee 0x22246c7882709ae 0x222c44681c1009a 0x382435880bb1106) (w 0x124c33b8124809b 0x36cc22b80f3066e 0x20ec26b82c502ca 0x1e2418383050516)) (q (w 0x246420d8149140a 0x36c28f81991176 0x5cc03740bb9cda 0x207c12989d080df) (w 0x122c6fb816102f6 0xa343958a0d0876 0xaec0cc88cf0836 0x39e405d8e6d11fa))))))) (q (q (q (q (q (q (w 0x22544838e091222 0x13444a80db009a 0x2b5c10b8536809b 0x1944319863516d6) (w 0x2ee2ba86b10b6e 0x1ac4079c5750cda 0x320e0268651024b 0x83e56b820f0a6d)) (q (w 0x8441ec8d6104c9 0x18ec2918b6b0bd6 0x102c3078233041e 0x16dc32888fd1b12) (w 0x320c72f88cf0aee 0x320c44a8e79009a 0x83e7368862809b 0x275c64a8b51199d))) (q (q (w 0x218c70f882502ee 0x83c4374c838d62 0x13443d88691906 0x83e1988764809b) (w 0x1e344d1870f1771 0x31041968a6d0f12 0x83c381817f086e 0x9ac5748ce501ea)) (q (w 0x383a21bc41b098a 0x2ee602687038836 0x2dda641c7231a4d 0x2402667c26b1d0e) (w 0x9ac6678acd1d0e 0x2ee635886491772 0x24d435e8be90a51 0x1ee407e80f50946)))) (q (q (q (w 0x6540cd8b8f1c7a 0x1df41dd851f0382 0x222c5578b65111a 0x106c5dc888f10fe) (w 0x1341ae85ed0d06 0x22221ddc6b10c92 0x3cc1dd46bd841e 0x36a21ddc6b10c92)) (q (w 0x20941b2845702ee 0xa043ff87630f12 0x21bc5b288730662 0x106c17f826b1cda) (w 0xa0643186b10c92 0xeec14080f310e1 0x3ce02686490d62 0x176c55142819caa))) (q (q (w 0x158470589110fca 0x63c29e853705f2 0x28543878e05051a 0x1e143bd878115fe) (w 0x188c06d82c50876 0x278c31d848b0302 0x22ec48c841b16d6 0x1c0c48385b70ca2)) (q (w 0x158465d43bb8d6a 0x244419888908efb 0x6440cb8a150efa 0x9b43a9877b031e) (w 0x1a4c21d862304de 0x246420d848b0302 0x241c2db86511176 0x6061dd86b50e06))))) (q (q (q (q (w 0x152458e806b0379 0x1ee4311826f04da 0x24445118d5d0662 0x85c5d2877d05f2) (w 0x321c33f82d50406 0x22ec48c841b0302 0x1c0c48385b70ca2 0x36c1dd82bb0d6a)) (q (w 0x3cc43d8281112a 0x25fc464404d809a 0x4c4bf877281e7 0x17e20c0c00d002e) (w 0x39c448741bd8fa6 0x85e20d8d468407 0x85c24d897f118d 0x192407986490332))) (q (q (w 0x126c73888f481e7 0x23ca10bc199042e 0x36c07982171cda 0x5242d081bc81e7) (w 0x2fbc19b41498d42 0x1ec41378afd0d4e 0x1ca40a38a1512ae 0x280c146866f0e46)) (q (w 0xc1c18281490576 0x147c2e88a0505d2 0x52612a81990836 0x146c20484df0301) (w 0x20b440887e90a2a 0x39bc0b0816502da 0x23240cc82c5146a 0x192432e86f5119a)))) (q (q (q (w 0x6f60cc8d468303 0x5b428d840d1035 0x232c1628a3502c2 0x80c0de848b0292) (w 0x2c4a0a4c6490836 0x6040a48901058a 0x36c079804d0836 0x24e45dd827e81e7)) (q (w 0x51c4b587230cee 0xb14135833b1a4e 0x106c4bf88730a3e 0x219443a88690c92) (w 0x3cc06d887110f2 0x1b2470d40f3809a 0x2eec02282dd0376 0x1a945968745154a))) (q (q (w 0x1c8c39489f91272 0x106c135873f0512 0x229447b82550332 0x13473688fb11e6) (w 0x104a022c0f30d66 0x1d1416e41478376 0x11606d80448293 0x1140c0ce6d10dd)) (q (w 0x1d4a022c0f30d66 0x11d42e183a900ae 0xedc11289e480af 0x6f6014873081e7) (w 0x6f2101c7d71af5 0x7046cf8ae90da2 0xc20d890f04d6 0x5261618148837b)))))) (q (q (q (q (q (w 0x9ac57442178836 0xec0778c8e84db 0x171449782e50062 0xbe435287451cd6) (w 0xa1c6ae872313f2 0x954136821704de 0xb1420d8635037a 0x19242bd866d159a)) (q (w 0x20e20dec5270006 0x85e47d8af302ee 0x3d412a80030291 0x85c12a8d2301fa) (w 0x18d416281bd09ae 0x192420d857b0cda 0x5260018e6d0a4e 0x3f401487451b89))) (q (q (w 0x9541358e6901ea 0xc0a488cd037b 0x13402285270836 0x325468e8e188293) (w 0x15c70f882502ee 0x15ec6db86330c6e 0x39b40a4886910de 0x15e02286490836)) (q (w 0x5266cf873313e9 0x15a10bc9730509 0x13f4594405781b6 0x27d45128a091002) (w 0x16d2136c2550ba2 0x9fe10f85f9072a 0x23ec43788a50379 0x1acc293841b1cda)))) (q (q (q (w 0x24c05382e2837b 0x2cb4116874303ba 0x6ec55287351272 0x1b0c70d86e30bae) (w 0xa0c049c2550d92 0x15c06d81bc814f 0x77a022c04d008a 0x2ae42e9890d1bca)) (q (w 0x6f655a845880af 0x106c4bf826d1119 0x131444988830c92 0x3bc523880c845b) (w 0x339441383f504db 0x33c4bf88a318f2 0x9544418649045a 0x38d2116c4c51126))) (q (q (w 0x25f2140c51516a2 0xb0e5cb88090c46 0x25fc44681c10d5a 0xa0219bc8630c92) (w 0x209c0bb8c951b56 0x228c444833709ae 0x220c324822d12fe 0x8b60228863009a)) (q (w 0xa063598c7d1111 0x339459d826d104d 0xa0406784c512c2 0x1acc44488931106) (w 0x1160268045045a 0x8b634d83a510ad 0x9fa136c66f13d1 0x1e0457f87d71c0a))))) (q (q (q (q (w 0x250a13fc2550f0a 0x14fc47a4281967e 0xeee19185c4866f 0xfd613589b11a4d) (w 0x2414209c2c504aa 0x13f600483ba88eb 0x27f43248cdb08e9 0x35dc3c244758836)) (q (w 0x166448545d384aa 0x16562c98595176a 0x349a2ccce89121d 0xb144d8469384d6) (w 0x104c2cc46d18d26 0x2d3223ac4750827 0x166619683e50786 0x21c223ac0db08e9))) (q (q (w 0x11d43248cdb1cf6 0xcc42f7853e8dc7 0x192420d86e310e6 0x11d443c886510ea) (w 0x39b447d447581b6 0x289229fc4750d66 0xfbc26285ef84aa 0x1cec70d84368dc7)) (q (w 0x1b8c2c985d70baa 0x33e44d28497091a 0x63c663828c886f 0x158c17c83630a76) (w 0x200435344978a46 0x125c21e8a2304fe 0x192434185ef07ca 0xa3224bc41b13fa)))) (q (q (q (w 0x16840c785f90faa 0x10f417c8cbd0a76 0x125c26984cd04fe 0x9543248683058a) (w 0x23cc2918563114a 0x9fe20d89fd086e 0x1c544d1873d03bd 0xce224bc7910f12)) (q (w 0x128c1808e050b6a 0x255421e89f90fae 0xb742e987450e92 0x125c22b84cd058a) (w 0x15542ab832b0372 0x148c13f85cf0baa 0x1924341865d0ac6 0x23cc47b88a504aa))) (q (q (w 0x106c4fe86b3086e 0xce672482dc84ff 0x229447b827f066d 0x1acc20d89fd086e) (w 0xf0c2ea8aee84ff 0xfa41b2433787ca 0x14fc06d827e886f 0x11d4359818108ea)) (q (w 0x9fe29389328303 0x7470087131759 0x330c2e78d7e88eb 0x131412a8c331116) (w 0x106c44984f5186a 0x14641ff8daa892f 0xaec5bd8e350a2a 0x5ec4b0882705ba)))))))) (q (q (q (q (q (q (q (w 0x1d343878b23101a 0xbfc13f87850f02 0x222a13fc6b304aa 0x192413f853f99b6) (w 0x125c44486b31126 0x1d0213fc18110c6 0x12cc71a45d39bfe 0x5dc359851b0a32)) (q (w 0x47c03185d28bdf 0x174e06780ef01fa 0x36ac0ad83ff1019 0x22bc25e85150916) (w 0x5dc2f783e10ba6 0x21fc4478961104e 0x1acc4498255066e 0x9fc29f84971112))) (q (q (w 0x125c44486b30c92 0x87a0adc18110c6 0x17bc1f08e0d13ba 0x227c1e484d7104e) (w 0x22240ad88a3111a 0x6044498863092e 0x13420d804506ba 0x1141628894808b)) (q (w 0x21ec490825507ea 0x136022804d112a 0x28ea0adc9571439 0x121421941819132) (w 0x26c414340cb8196 0x1c445e427f84d6 0xcce07e83328867 0x396a242c661180d)))) (q (q (q (w 0x15ac6f744978aee 0x174e3258cda8a7f 0x36da371c17b1a89 0x1adc66b47038c96) (w 0x1cf632c8e288e27 0x345a39fc6b51b11 0xbb454347418ad6 0xc2e174830a8ea7)) (q (w 0x35ca236c66108d9 0x3c095478985d6 0x1f4e1748a968257 0x37f23eac2eb1b35) (w 0x3c04e47e585d6 0x16ae2c885aa813b 0x39323ffc5911165 0x664184481181fa))) (q (q (w 0xf0617583c08613 0x272174c2e91c61 0x2ffc1e0409d8712 0x1924359897e8783) (w 0x1ec45fa80569123 0x1c543528a15173e 0x1e143bd87810e72 0x167a02bc51f0382)) (q (w 0x1e2a3aac41b0eaa 0x12f4389489982ca 0x5845cc48b382c2 0x25ce1cb87d49267) (w 0xaa4022497d837e 0x26960bb8c94808b 0xb0e2e882c313e9 0x361a4eec20f11e5))))) (q (q (q (q (w 0x243a4f4c3e900d6 0x37924fec8fb041e 0xa6c4868a050376 0x280e30f861b0cf2) (w 0x3344297862303ad 0x1ac366837f072a 0x1ce417f8b1d06ca 0x1e043d8870f0f0a)) (q (w 0x7043aa41d78b3e 0x1d5669b843c872b 0x185a511c3ff1c31 0xaac0224a258bc6) (w 0x6e45338556946b 0x19744a88aa501de 0x32547124a678a46 0x19f42558d6e950f))) (q (q (w 0x2a1e0bb8a86952f 0xc22551c2c504fd 0x391a55aca15165a 0x3e40264ab989be) (w 0x36ea577ca351232 0x31f447e4af387aa 0x1dc1bd4b13946a 0x17542e887889647)) (q (w 0x268c22b843d060e 0x92c4184b298d4a 0x1abc0dd82db078e 0x35c40a681510346) (w 0x1d3439c86ff100e 0x187c3c88ab30946 0x3ec4ff8459149e 0xa2c41d84d702ca)))) (q (q (q (w 0x21ec63e88fd0d6a 0xd7445d89190836 0x2bbc1528a351242 0x1d0c594874482a3) (w 0x3d420d82e31412 0x8c40ab41a381fa 0x84c13386e303f2 0x2540598c97015a)) (q (w 0x103406f80e5117a 0x55e0bb8081148e 0x1f5c21e89171c4d 0x1d2426984cd1346) (w 0x5b417181a30e8a 0x3d407e8157103e 0x22ec48c841b01de 0x9542f6835d15de))) (q (q (w 0x2c4c0a889611076 0x1f520d1ca3510f6 0x116c0e18917037e 0x1a9450a87d70542) (w 0x1d0c3a287491272 0x22bc26684d30836 0x100c1fb800c8427 0x116c0df87888463)) (q (w 0x1a9400d82a11776 0x1dec02b8e410e72 0x207c21d81570f0a 0xb8c16e816d0282) (w 0x68c45784d30426 0x9544b0883b1626 0x22ec48c841b10f6 0x5442f6835d15de)))))) (q (q (q (q (q (w 0x28d448c80f9146a 0x3ec5468c9e80af 0x183c41d823309ae 0x1ad4205873f0516) (w 0x15dc2db8c7d11fa 0x15c483835d0caa 0x3e651a885f15de 0x10f421d847312e5)) (q (w 0x255c4d18adf0d56 0x1d142ea85d10d4a 0x5b41718a090e86 0x3bc07e8157103e) (w 0xd7448c841b115e 0x24844b0883b04aa 0x3464054415190f6 0x93c010848b0046))) (q (q (w 0x268c372843d0876 0x5b417187450e92 0x3d407e8157103e 0xd7445d841b01de) (w 0x5dc43d892104aa 0x10f44be843a8047 0x1a944d182a108b6 0xb8c3a187451272)) (q (w 0x39040ab881f02da 0x244429185650e7a 0x9541ae89190836 0x144a054c87b1242) (w 0x122c25187d71c6e 0x17441508bbf0e6a 0x133401180a90382 0x106c0a884bd09a6)))) (q (q (q (w 0x20ec0bb89071176 0x2c4c43d892112c2 0x1a0c02b82a501f2 0x2a32011ca3515de) (w 0x101c44d860f0bc2 0x1df429a81b10646 0x1ad432a85610a46 0x37543bd40578b6e)) (q (w 0x280440f40a98f0a 0xb8207cc3e10822 0xe3c14b84ab1572 0x8942d98a8d042a) (w 0x1b0c38d86150f8e 0x63c0ca85a10d92 0x9c42968cd1121a 0x246434182690c46))) (q (q (w 0x1ad432a885f1176 0x1e0438780f90f62 0x5dc49082ff0b3e 0x14bc1ce85b282a3) (w 0x1ac0cd802b1206 0xae38a874f0d82 0x20ec11581510535 0x3ec19685cf0bba)) (q (w 0x2bbc22c8adf0d5e 0x246450189571626 0x1a9470e802b0f96 0x1ec439c8bbb0ef6) (w 0x106c2cf87850f02 0x22ec01188cf05fe 0x542015c683146a 0xa7425984ab1872))))) (q (q (q (q (w 0x75c0bb84550a2e 0x135c26984cd1076 0x2464488802b097a 0x2eec35a8aef1176) (w 0x1a9470e87850e72 0x1e0438780f90ef6 0x248417f841b0b3e 0x28d401188cf1626)) (q (w 0x28d401188cf072a 0xae51a89190116 0x10f421d84931a6d 0x25ac3c780a901ea) (w 0x244419881c11022 0x241c152805710f6 0x246420d84350056 0x8c4678aef10be))) (q (q (w 0xae51a89211626 0xa6456f835f03c5 0x200c38a82e914ea 0x19dc35588091002) (w 0x3f407a841b1a6e 0x1ac33d4057915e 0x1c6c07cc3e90d86 0x175c0a082c90ea2)) (q (w 0x1aac3568c010cee 0x1d344ab82e305ba 0x15c21e87850ef6 0x106c45780f501fa) (w 0x95419b88bb1232 0x28d4011802b119e 0x1c3c21b837e80af 0x10f403587810d9a)))) (q (q (q (w 0x3f422a8d37163a 0xb8a0a8c41b01ea 0x268c3a1843b1bd2 0x35d20abc7311272) (w 0x504164871b01f2 0x1e143a682e305ba 0x6fc0dd8d37087a 0x2eec14e82a104e2)) (q (w 0x15c266815102ae 0xcdc45d89190836 0x8c467802b04aa 0x5443c74057946a) (w 0xcc41e481c1099a 0x22ec48c841b00ae 0x233c0158255066e 0xda2011ca350046))) (q (q (w 0x22a015c36513d2 0x8e51a89190046 0x391405983db17e5 0x207c040817b1ac2) (w 0x102c35a824104a6 0x1c34515870a80af 0x3e60c082de8117 0x28220a0c0390651)) (q (w 0x15ec1bc415182e2 0x1bbc70d41578632 0xb0a0c0c147156e 0x4f417141a38382) (w 0x1d3415f8c21027b 0x126c36487a515b6 0x131406c8b2502e2 0x131445780b901fa))))))) (q (q (q (q (q (q (w 0x246445d887b11fa 0x47a0ebc023008a 0x19c49b421580f2 0x37fc70b8744849f) (w 0x6f46b84267827a 0xaa0dec4d701f6 0x1ccc15042699a6e 0x106c4c288ae85c3)) (q (w 0x36c44542e98006 0x1c6c16482da872b 0x6ec3c886c30e9a 0x6f41388459037e) (w 0x135c0b289ff01f6 0x233c14580571076 0x24640eb84f50836 0x34c06c887b1176))) (q (q (w 0x253202bc0450046 0x6f62598bf31572 0x146c28a84071571 0x1e1a0dec177037a) (w 0x20ec26b816501f6 0x241c0eb8057037a 0x93c1334057808a 0x24642cc82ff0836)) (q (w 0x95401189071176 0x20ea127c04510f6 0x93c145826792c2 0x75c27a80571242) (w 0x49c3b84057808a 0x306c33c86e90baa 0x9dc14b871b0576 0x22f40c781bb0532)))) (q (q (q (w 0x1f40f2890303c6 0x1c9c08f86c300c6 0x1f5c07780fd122e 0x1d241098957151e) (w 0x4f43a187450e8e 0x22ec48c80cf02ee 0x233c12a80d301b2 0x1954483824f04ce)) (q (w 0x1ad44908023009a 0x11443d81d700ae 0x1ce43de8bf080af 0x75a093c7910f1a) (w 0x9a2109c045037a 0x38bc35584cd08aa 0x268c53e8e1d05d2 0x1d143a386a512ae))) (q (q (w 0x34c127c13d0e86 0x84c4908255066e 0x13d4011841b0516 0x21ec45d891903ae) (w 0x84e0228267008a 0x73a134c7d70e69 0xd141ef84f1013e 0x4ac00b83f70bca)) (q (w 0x2ae45238727117a 0x159439e8aa11c82 0x27e0bb86510a46 0x704095c91b1285) (w 0x27c48885d10517 0x4f43a18a1512ae 0x27e43d8255019e 0x27c4678337049d))))) (q (q (q (q (w 0x15c45d89190836 0x1ad4490887b04aa 0x34c02681d70426 0x1141338023008a) (w 0x176c2a68c8c808b 0x15e3588b64809b 0x11472c80db0045 0xdbc1d083228047)) (q (w 0x12ac26f8514808b 0x75e1a682f2813f 0x19545468bc10401 0x93e0828e4e8427) (w 0x263214cc0ef12a1 0x4442f87750d62 0xba62b580150016 0x6644fc8935141d))) (q (q (w 0x10de4fc8c6c873b 0x215a22ac6b31319 0xec660445b8cfa 0x1b5c2e2821b0d2a) (w 0x11ce18a8a6b0cda 0x124e25684b51c31 0xc8459e803b0891 0x145e42e85048947)) (q (w 0x1536291856514d5 0x1faa2ccc2c501f1 0x17da2cfc4ad096a 0x6ac59e465587d2) (w 0xb2438e41ab8a46 0x169432a467b857e 0x27ba32ac6a706fe 0x1a9e0cf84250606)))) (q (q (q (w 0x22b2357c4df0911 0x276a16cc2bb05b2 0x1bd443446c19c7e 0x33243ef46e58cba) (w 0xd3427846ef8fd2 0x105405f83248deb 0xbc237fc3a10796 0xc6c1c68013002e)) (q (w 0xbd4227470d8642 0x4c0068c4b002e 0xbb422b4727871a 0xa0c16e42eb85d6) (w 0x1acc2e988588507 0x33cc3998a2c85db 0x28b23a7c4c512a2 0xbb23a8c6a512ae))) (q (q (w 0x1c32176c64900ae 0x173c6a6477b8852 0x12b425a87de8f0f 0x1e3e1958b948f13) (w 0x18042ff85ad1b39 0x16b63b8824707d2 0x2fea211c4231b79 0xe4e1c98505177a)) (q (w 0x29b223ac02708e9 0x24c435681b91cc2 0x24e435289570536 0x5c44d747d5898a) (w 0xcdc07e80b9014e 0x9543a78dc108ea 0x29e1f784c50006 0x11d613587d50f7d)))))) (q (q (q (q (q (w 0x27923dfc1bb1549 0x9544d747d5893a 0xf6c289483187de 0xc8405f8727169e) (w 0x10a4224831d0072 0x96440540bf8896 0x2e2c43c485d84aa 0x25405648ad90ba)) (q (w 0x245e1358d3a915f 0x48433e84290d5d 0x2cc33c8717046a 0x1c1440f81ed012a) (w 0x724120825904a2 0x1d1455282dd044e 0x1c8c4fc89991272 0x74c258854119ba))) (q (q (w 0x9ac02189211232 0x1e444048c111076 0x46445e82c5122e 0x33c07080e70236) (w 0x9643e241c9855a 0x5ec0bb881f1076 0x47c03d80748d5f 0x34e421589210d5e)) (q (w 0x1d644a82ad0392 0x9ac03dc2c50985 0x39c45e81051076 0xb8a0e4c0ef01c2) (w 0x9641f98d2305b2 0x233c40f87d70e86 0x1f8405f87351272 0x217c49088bd12a2)))) (q (q (q (w 0x194c229810f02ee 0x10ac31e80ef0962 0x116216cc1c91a72 0x20ec39b84d71566) (w 0x106416c810512a2 0x1d407781c91a72 0x22da03ac8fd112a 0x5c1c682f505e2)) (q (w 0x1ea42038013001a 0x12c44eb851b0fd2 0x24e44a941c98d6a 0xb6616282df0e86) (w 0x7240bb81611076 0x33c5c6407580ea 0x130e329839d0f9a 0x23f2357c71f0f9d))) (q (q (w 0x22da03ac89500ea 0x332431e8705864a 0x4642b1851b1ade 0x12c4359889101ce) (w 0x15c32e82ed08aa 0x158c53342ed8ca6 0x24e44fc8a7711e6 0x3ec3a187451066)) (q (w 0xb141358d2305ba 0xaac437825508a6 0x1c5e329805711f6 0x11cc2ab8787118d) (w 0x29dc47985230ac6 0x6e40ba82c5102e 0x1f5c4a98aa51066 0x1d143a4893913f2))))) (q (q (q (q (w 0x58413582e30e86 0xaac43782550e2e 0x15c176888911f6 0x114c32980750cba) (w 0x1c5e328877c80eb 0x1e1e011807511bd 0xb143c8c9b114ed 0x9ac46b82550f9f)) (q (w 0x15c2e9886b11ba 0x1e1c32486b30556 0x8c03a888511aa 0x1f861358a768f0f) (w 0x194c2568429088d 0x245e0708778902f 0x1ef46c580d70611 0x1cc439a89f9165a))) (q (q (w 0x84430a493784d6 0x322422342118b7e 0x16fe329869b19c2 0x362a49bc9371b3d) (w 0x1ed438a8aff181e 0x9ac0cc88b119aa 0x160433647b58382 0x1ed45b08a76929b)) (q (w 0x18dc2df497384d6 0x188467145bf8c66 0x30224becb31053e 0xbe456849858cfa) (w 0x113e31e85a1089e 0x18f43118cef1935 0x12c432984c314ee 0x1a7a261c199126a)))) (q (q (q (w 0x130c15d8ccb089e 0x12c4329839d019e 0xae4146444f926a 0xae64fc844e851b) (w 0x5ec0b08681103d 0x7045c7444f8392 0xa840dc8b7e8987 0x24e428883d301f6)) (q (w 0x1fac3a183fd0bc6 0x10a415d85bd089e 0x114441d86370c82 0x3a40de89750306) (w 0x2fac42f821310f6 0xc0c29641bd8962 0x16f4393444f8336 0x14b63d4865308a2))) (q (q (w 0x12c43298b670e09 0x1c164c288568d03 0x278c576863b1605 0x1c9e2ba85b7190e) (w 0x1a023c9c2bb0f25 0x18f445b49858c7a 0x22c453488249333 0x130c3de82a29163)) (q (w 0x22c443188270382 0x1ed444148b18662 0x22c645889af90d2 0x206c4d8c2530f89) (w 0x22c4439888d106e 0x3224288801b097a 0x327420c83fd0b42 0x4644df852d08a2))))))))) (q (q (q (q (q (q (q (q (w 0x12c40e4817702f6 0x26da296c65300ae 0x26c440c48b184a6 0x7240bb817b106a) (w 0x206643882a91116 0x194c1168cc91309 0x18cc22a49858962 0x12c42ba8c8713af)) (q (w 0x194c6ad89be93c7 0x14c44cc49e98962 0x12c43298ccb0d3e 0x26661c682f48a63) (w 0x194c34f853113ad 0x2bfc4b945318962 0x2fac10949d78f82 0x25ce74089728427))) (q (q (w 0x27be43982c514ed 0x27fe0f7825d16ad 0x141a500c67b05bd 0xb8a501c3e7093a) (w 0x28065008a0f8486 0x112c08f842b1959 0x26c5ab4a2b9b22 0x41408082f0946b)) (q (w 0x28ae6c88a2b0892 0x3ec4a5884b1459 0x252e0368a809097 0xf2212ec25d0401) (w 0x375a1e4c94f0c3a 0xf24439494f8382 0x293e26b884a945b 0xc0e03583031759)))) (q (q (q (w 0xbae17584231bd5 0x145e4ab86a50a2d 0xb9204cc09913fd 0x245a4ffc2c90496) (w 0x15fc1be491781ce 0x376a533c315010a 0x19045504a6981ea 0x29de1fd8e8494db)) (q (w 0x14ba540c57f14d5 0xde200fc01f0042 0x214454831503ae 0x6ae2a681870356) (w 0xd6c0098a6d1451 0x299c40b83790796 0x75e18a8653010a 0x2b12297c00d05e9))) (q (q (w 0x12f41e4454d8382 0x2bbe074885894db 0x2112581c17b0a25 0xb144934b1381ce) (w 0x135c07d8948963b 0x28544ab8e2c964b 0x2dc408f4b298ba2 0x7f40fc82129663)) (q (w 0x6c4190853c9677 0x24443da8894967b 0x130a59fc87b120e 0xb1456d49d793ae) (w 0x2d364378b4502e2 0x28e25a8c7b513b9 0x6645abc2c502e2 0x2d4447a890116c3))))) (q (q (q (q (w 0x2d46229826b169a 0x2234444820f10c5 0x23225a8cb5116f7 0x122c5a888cb135e) (w 0x26be59f898d0b7e 0x233c43d820f1221 0x275c4ee4b3f91fa 0x5c40cc8a3893af)) (q (w 0x2d344eb88f51202 0x18cc329845304d6 0x25cc44149d796f6 0x25ce46588c910d2) (w 0x1a7424582bb13ae 0x2cfc4c686330b7e 0x26be32989af0b42 0x21cc5a283c910f1))) (q (q (w 0x2ada4ebc45310de 0x83c4fe88f31b5e 0x1ac04949dd8382 0x3d419b827f03ca) (w 0x954425808b01fa 0x13140cc874f014e 0x23d44858901121e 0x2232045c00313ba)) (q (w 0x22e4eb808b0d7a 0x220c46684c50291 0x22c46588c710d2 0x22e4d78b3f0d62) (w 0x24e210884113e1 0x67c17e83b71b45 0x16f42958bf91c32 0x29e28f88750b42)))) (q (q (q (w 0x526229848b1699 0x524350879308a1 0x1c8c3d58093014e 0x21c428f874f1b96) (w 0x114c4378873168a 0x2a64355409384d6 0x1c8c39489570f62 0x66413585a113de)) (q (w 0xaec0b88ada814f 0x194c34d869d0916 0x19bc69f86aa866f 0x66426280a7066e) (w 0x29e135820f1202 0x7042618c4f1549 0x29c47a88f3066f 0x1d92049c0030126))) (q (q (w 0x22344448863113e 0x162c35887a90126 0x38ea049c08b0b1a 0x25cc0e0826b098a) (w 0x232c46388691106 0x162c35886530126 0xf22045c08b0b1a 0x14b44384093898a)) (q (w 0x2d2a053c6b510f6 0x66415c825300da 0xae635a8907103e 0x29c15c852d1031) (w 0x29e35a81c902f6 0x5dc340838109e5 0x35bc288851b0c7a 0x12c43298985152e)))))) (q (q (q (q (q (w 0x2aa41b1821e8987 0x1c5449a87d103ca 0x7d43e087b9142a 0x24840cc85d104aa) (w 0x130c359890710f6 0x29e04580a708a6 0x16fc22a852d0b15 0x244448083638d66)) (q (w 0x29e04584b1014e 0x29c46783631191 0x222a053c08b0962 0x12c4053889506c6) (w 0x1d9447e40a78116 0xaa4053898f0662 0xf8c6154363814e 0x13ce15480a688ab))) (q (q (w 0x233a1b1c3631222 0x29a1b1c36309e6 0xd8c5778363037a 0x29e05382a9014e) (w 0xb7435482bb1721 0x1f4440285f90b42 0x1f0450a87bd0e9a 0x248412a85d103ea)) (q (w 0x233c483887b1222 0x12c405386b30d6a 0x2d5a053c65306c6 0x1aaa1b1c19904d6) (w 0x1d344ab82df04da 0x27ca136c7a50f32 0x1314279c3ef02e2 0x19dc615452d84aa)))) (q (q (q (w 0x1d344ab8a0f0d56 0x1e6417e832d0b1b 0x14144758a830f4a 0x16343cc42fd898a) (w 0xbac3a8432d8f4a 0xdfc50087430d4a 0xf9c1968bbd0e76 0x66c0ca82fd07c6)) (q (w 0x241c43d8171098a 0x11522c6c8bb1232 0x280c2828bbd0486 0x2a3c3d081e51206) (w 0x1d0c3a3874b12ae 0x1cec500445582e2 0xf8c1f3832d177a 0x27fc0b884c505fa))) (q (q (w 0x246445d858d08aa 0x5c4262887b120e 0x108c5348cf285fb 0xb7c36482bf0e36) (w 0x131450789ff1402 0x29a41c9432d82e2 0x1d0c3a587510f42 0xbf40358067065a)) (q (w 0x131443d89191176 0xbf647e88cf02e2 0x2632196cbd51635 0x1ac405385690cba) (w 0x5c42ce439385fa 0x163612a826b08ab 0x16762c6852d1105 0x222c0b882c51061))))) (q (q (q (q (w 0x1676262859d1192 0x167448283631125 0x52413685048b3b 0x218c43c83ef02e2) (w 0xe4c329859d0dca 0xaa426280a705fa 0x9ac3c8414985fa 0xaa4444826d858a)) (q (w 0x167647d825511e6 0xe4c17e814910de 0x16fe50c8d6a8293 0x1672340cb250e85) (w 0x167617e886f0726 0x11d235ec7cd136d 0x14b444944758cd6 0x2b64282447588ea))) (q (q (w 0x2d14296c171058a 0x218c43c83ef08a6 0x167415480a708ea 0x52617e81490726) (w 0x21a4441858d1199 0x167415481491192 0xbb20a4c2fd0726 0xbb60a480a708a6)) (q (w 0xbf60a484530985 0x5ec0de82b91129 0xbb4467887b0392 0x2cc20dec2fd0292) (w 0x207c05f88ab1c82 0x5840b2816d1076 0x18dc074885f0ca6 0xae625889750c82)))) (q (q (q (w 0x18dc0198b711155 0x144a17ec9750c82 0x252463784bd0dfe 0xbf408f80ef020a) (w 0x1d0c592883b02ee 0x190421482b905c6 0x3a44ba8c9d0c6e 0x163c42f84b1014e)) (q (w 0x6f435a892104aa 0x1d40a482ed10f6 0x1d6053814909ea 0xbfc51386251409) (w 0x109c23140a78332 0xae62ef8b9a837b 0x31e217ec62f08c5 0x29c421d439384aa))) (q (q (w 0x130e2b7855488eb 0x163e24f82cf1521 0x20f42cec2c50779 0x9c42d586868dcb) (w 0x148c2ab81b90536 0x134444685cf1116 0x1aa47158b5309b2 0x224c338892d1286)) (q (w 0x24ec44446ff8d6e 0x24e44ab893d0dfe 0xb3449387430e8a 0x5c424f8b368dff) (w 0x5723a8c2cd0e2b 0x17c15081cf01de 0x148c2aa85570372 0x2d4c25e85cf1116))))))) (q (q (q (q (q (q (w 0x255c49e892d0d52 0x22343a187451272 0x19c412a8c8105ba 0x222435b81771126) (w 0xb3437f88270ea2 0x198c001889710c6 0x576154866b0556 0x2a9437fc1bb1b31)) (q (w 0x1a2409c86e70ecb 0x24f43a189390006 0x34414281970322 0x1d144fc826b050e) (w 0x1d923c9c25505ba 0xc06887930cea 0x64414387431272 0x27e41358285032e))) (q (q (w 0x2f6c12a82dd0e8a 0x95416e8745127a 0x8fc5b94675858a 0x173c53186ad047a) (w 0x3bc0dc89db0aae 0x148c0bb8951154a 0x242447f883d1226 0x17b433586630cea)) (q (w 0x367c4ab826b0f22 0x95416e87431272 0x282211ec15d058a 0x27ac2ab84bd0b9e) (w 0x254455280ef0372 0x148c693816511c2 0x198c484891311e2 0x1d144fc826b0cd6)))) (q (q (q (w 0xb743a1893912a6 0x136453c4663858a 0x254449680f701e2 0x1dc233ac26b0ce2) (w 0x125600186c3092a 0x8f43318bdb0ce9 0x255c4fc893d1b3e 0x1e443a187451272)) (q (w 0xb14001825505ba 0x248a11ec15d04d6 0x1bfa331c8ff0d6e 0x28e441586e70322) (w 0x4e40a2813f0e86 0x51606b80d104d6 0x1ce457f82b1042d 0x290c3fd8135037e))) (q (q (w 0x3440a28a4b166e 0x279209ac67104d6 0xf141cd81370dce 0x1aa452580b108e2) (w 0x92c4ab87fb125a 0x9fc3918aff0486 0x19c409a8a3b050e 0x9ac35b8915026b)) (q (w 0x4dc47b8134826f 0xb14001823d0cc6 0x1aa209ac15d04d6 0x2bfc4ab87fb0be2) (w 0x9ac143827f0e46 0x148c6dc41378ce2 0x4fc2d088711472 0x19c452580b116a6))))) (q (q (q (q (w 0x38ac0258708828b 0x1ce44ab8951154a 0x35c0a287fb0fde 0x1844439813701a2) (w 0x21bc35b88790ce2 0xaac001813510fa 0x9ac162866b0cce 0x2c4c223413582ba)) (q (w 0x95422a41458892 0xb1438a86e48323 0x234210bc13502ba 0x23fc47089090fce) (w 0x11a42748356847b 0x7144bc42b188ce 0x155402f81ce8be3 0x33c43f8405f8aae))) (q (q (w 0xc044de466381b6 0x18d45454667832e 0xacc09646758c52 0x102372c1530186) (w 0x7cc110821b128e 0x17241b7837305e6 0x18a432884631aae 0x54c372869f0d42)) (q (w 0x1ea420a41538186 0x8b21b9c3850712 0x19f41b9840b1972 0x1bdc1b9c4290956) (w 0x39242fe45c991be 0x239c2e8825905c6 0x1c0c32f88ed102a 0xf844bf840b045a)))) (q (q (q (w 0x17f6324869b0b42 0x34021b9c65306e5 0x7f409646e78956 0xb520a9c0c302a6) (w 0x35f4159853b0522 0xdbc1b8869f045a 0x119c23286290c6a 0xe142168bd302a6)) (q (w 0x144420586e70cfa 0xd5a0a9c4ab0a2a 0x1b940968465001e 0x18a43b5412d8566) (w 0x17f2096c12d0d3e 0x23ba0fec40d02c2 0x145433e81fd02a6 0x54e25580230a22))) (q (q (w 0x16843da82a9110d 0x15c34d886d11ce 0x23bc47286490556 0x45441441fd9386) (w 0x10b45e9812d0cc2 0x5ec0a9841503fa 0x19f41c283890046 0x1b9c25585110a2a)) (q (w 0x1b9437b869e82a7 0x2f4c09686611052 0x145433e8389085a 0x4b60a986e70956) (w 0x34e424482b3128d 0x7f6255867d0852 0x236443582550f15 0x8b446e85d30afa)))))) (q (q (q (q (q (w 0x584288866d0c0e 0x1a7c15d869b0a2a 0x201c498845e86df 0x53437d86fd14ea) (w 0x48426b80fb0662 0x18dc32e848911b2 0x234c46188df06de 0x1bdc34f81fd105e)) (q (w 0x14540b0867d025a 0x4860a986e70956 0xb9443582030e91 0x58416a8259054a) (w 0x122415982bb1026 0xdcc46e83e10a2a 0xe146be8153081a 0x1a7c28881210816))) (q (q (w 0x19f4255869b0b42 0x18dc38185c8825b 0x103433e822d025a 0x12ac28881210816) (w 0x13740a986f702a6 0x221401188868243 0x23bc01186f6825b 0x54e1a18462829b)) (q (w 0x362a0fec2ff17f1 0x13840a942039172 0xa9663982f482a7 0x37e216ac4e11925) (w 0x302470a82f1183a 0xdbe0098017001a 0xdce3cb802311b5 0x198423186410abd)))) (q (q (q (w 0x39ac32084628afb 0xd5a2e4c6510a76 0x33722fec3cb0026 0x138415b460781b6) (w 0x1b963148970856f 0x2eba17ec62905f9 0x11fc27746e78c66 0x1ab223fc46508d2)) (q (w 0xad237dc4c90baa 0xbd423142b59a0a 0x26a435446fd85e6 0x9ac0cc82850e2b) (w 0x6416382ab0a42 0x193c3b785cf0ce2 0x2d942e985570eee 0xbdc35b85691316))) (q (q (w 0x19c457b47658cc2 0x1e2e1f58a888ed7 0x1dc23c9c5630a75 0xf0c22c845d0842) (w 0x25043cc85a90d4a 0x7ee1f7867103f6 0x7921e1c2c70779 0x1086129806d14ca)) (q (w 0x156a22ec2c705b9 0x19841a48189031a 0x1adc5b245a9909e 0x14ec69686d68ee3) (w 0x1c6a3dcc5750c96 0x22cc42847e78eb6 0x9ac27c8a851056 0x6443082c70ce2))))) (q (q (q (q (w 0x1de42c082a91316 0x4400580150ba2 0x14842fd87a30382 0x4400580150556) (w 0x346c6cf47f1831a 0x14842fd80190f46 0x63433882ab0552 0x1fc4008800b002a)) (q (w 0x262c095885a902b 0x20245d888530af6 0x367c39a87390f7a 0x642fd87a30382) (w 0xaac290818d0552 0x218400a80110016 0x300a3f8c7f1102a 0x337c429864b0ac6))) (q (q (w 0x6340c381f10d06 0x39c442641f190b6 0x192c32685210ede 0x18443bc8d430556) (w 0x441548019108e 0x1c2240ac0150016 0x1c2602580b9004a 0x2a5414381d5044e)) (q (w 0x1ce457f82dd12a2 0x13e446088090e9a 0xb1c338884704d6 0x298c3b281d590a2) (w 0x5442a855b0aae 0x6340c480110016 0x20fa113c65f03ee 0x214427c81c10556)))) (q (q (q (w 0xaa400c8227102a 0x89e008800b002a 0x13e60cc8e811529 0x15d42c1876f0a42) (w 0x2c00a86110ef2 0x160e16388470022 0x15a42b881f10a41 0x2c00a858310aa)) (q (w 0xaa442145718022 0x62113c2270ae2 0x216c12a82a904da 0x4400582ab0a42) (w 0x159c4ed4571802a 0x87a2b3c1f70312 0x1e8c2e88d9f04d2 0x2c00a83ef0ace))) (q (q (w 0x152a134c85b0022 0x1ef43eb81e306c2 0x7046cf8735165a 0x1acc2e987a30ba2) (w 0x15c4429826910a2 0xaa400c885b04aa 0x4400582ab0a42 0x24dc3b74269802a)) (q (w 0x15c2ba87a306c3 0xaac29082691316 0x218432482a90032 0x543f88773044e) (w 0x1482113c0110016 0x2c00a82ab126e 0x4415480190022 0x752134c0150016)))))))) (q (q (q (q (q (q (w 0xba432688610ee2 0x4400580150eea 0x217c32e85690aae 0x75642a8189031a) (w 0xb1c33887151529 0x6640ea802310c2 0x177c1aa82ab0a42 0x15a42ad85570b9e)) (q (w 0x62413488550cba 0x64113884f031a 0x2c008885f0552 0x25fc1aa41d5802a) (w 0x276c2ab85df0c06 0x14dc0c480110cba 0x63432581870aea 0x367c0e38d3084d3))) (q (q (w 0x1ce457f8aa51776 0x9ac34387fb0e9a 0xb1c13487a30ce2 0x14dc2d085b710c2) (w 0x754429864b0aea 0x213c423818d030e 0x217c1548019044e 0x61e00a800b0022)) (q (w 0x4aa0eac2ab10bd 0x1cd439c87bd1012 0x75429081c11b3e 0x4415480190ba2) (w 0x61c42d80150016 0x15bc34841d590be 0x19740fb818d0312 0xbb42b186c084d3)))) (q (q (q (w 0x2184011877504d2 0x1974155852103e2 0x640c381d510aa 0x217c113884f0552) (w 0x540fb818d0312 0x1c5a005c0110016 0x19c3a940118b6e 0x61e2048512802b)) (q (w 0x120c4c5c30a79 0x63613580d501ba 0x2d220eac3cb06ad 0x39446c041f1895e) (w 0x89e690855e83ef 0x9a62a38c8b0a89 0x1ca2174c61b1169 0x15161358723156a))) (q (q (w 0x14522a3c3a30a29 0x159e26e855f8952 0x284a2b8c65f08c5 0x5944114583820e) (w 0x1a4600582f30b06 0xe2c34881711b09 0x1a460058383070e 0x1482360cc6305c5)) (q (w 0x1d0c17182550556 0x11a407787eb1292 0xe0c34882f505e6 0x12f4005838b070e) (w 0x1a4432f88bc8d23 0x1c5660a829c8d23 0x1a4437e865f0fd5 0x2c1c583870706))))) (q (q (q (q (w 0x155411c85e88d23 0x24405747178ab6 0x1d9632d84468ea7 0x31ba38ac61f0e29) (w 0x192c54547738ade 0x337c5d587f18af6 0xe2c17b85ed0fd6 0x2c1c1838705e2)) (q (w 0x22dc1b948158d06 0xbd417888150eee 0xe2c1c183870d22 0xba43c048158016) (w 0x66406d843b160a 0x1fc424c876f0b46 0x1dd41b9841b0eee 0x1e5c17882f70bda))) (q (q (w 0xe1c40a8d850d22 0xba6005838b0706 0x2d7c342861b0405 0x1dbc2d181990d8a) (w 0xbdc2f686830fe2 0x122c64c80cf0706 0xbc417a864d088e 0x1712101c2e90016)) (q (w 0x9ac0c88bab0af6 0xbc417b82030eee 0x20546c281d304fa 0x2c1c58383070e) (w 0xe1c1c58dfb117a 0xde20c8c00b0706 0x14843f58587010a 0x37ec17982f10322)))) (q (q (q (w 0x2c1c183870716 0x2dd2101ce590323 0x1dca174c2f505e2 0x70c3d185c58cba) (w 0x19c45af87ef142a 0x1dbc101852105e6 0x37ec34187eb0fe2 0xbc41c183870716)) (q (w 0x80e2f682f70016 0x122c22384a50ee9 0x80c00582f105ea 0x1ddc5ba83728407) (w 0x1a4417a82f10406 0x2c1c183870716 0x22f2101c1910032 0x64400c82030c9e))) (q (q (w 0x80e13e8e588323 0x2eaa174c00b05d1 0x1a162d085a3197a 0x1dbc20d84a51289) (w 0xbdc32e8c6f0ac6 0x1ddc342820305e6 0xba43ba82f106e6 0xe0c1c386910f2e)) (q (w 0x1b160c8800b0716 0x14a43d98a0d055d 0x1dbc17f86c50c36 0x19743428c6f0ac6) (w 0x80c17982f105ee 0x1ddc0c887970836 0xe0c1c5869106e6 0xba43ba800b070e)))))) (q (q (q (w 0xdcc2528776855f 0xe0c34882e90eea 0x1b16005838b070e 0x3d469b87670055) (w 0x134c266841b01fa 0x70436283c914a2 0x1dd415787a30662 0x1db4101852105d2)) (q (w 0xe1c348879705ce 0x644005838b0706 0xac38880188057 0x1a443cb80230eee) (w 0x2c1c58383070e 0x1fec6d687ee8407 0x1e8c33885d10d12 0x154c5d58a8b0ac6))) (q (w 0x122c0678777059e 0x17b42238c99116e 0x1e5c17a82f105ee 0xe2c1c183870d22) (w 0x193401580190016 0xaac29082030eea 0x2b8322 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,767548818697252899169624965124),(5,163),(6,119860593524869),(8,1139543212379906212),(9,119860593524871),(10,2150145892881844370977902158749700),(11,119860593524883),(12,810728206269186100),(15,1603340847749865477),(17,16979255381),(20,567607605098280528745254893184366885879814),(21,9187491938896857563249),(22,7674638256168252850309),(30,7342691439533838475398),(34,954878033323925636),(36,10551960966121102983175),(38,56631157473327),(43,1139547611298930919),(47,74357719601440902301991080),(48,64987179143083960426365063),(55,79792683087193140900184068),(58,9335079439123485098071),(61,29140413833238),(68,386578382959305066761281567925472438943761),(69,5132019151058980710940676883546199),(73,508963389251969097),(75,539804728798110070748749037703),(76,72845455396146612939251857),(78,999912927468445831),(79,9445872500154771439775),(81,549707643026093256057979797638),(83,30528992889953937791459348),(84,187473645322278),(88,1711436586065690677),(93,76473745681695617137934504),(95,4949465082807465297154735135137925),(100,495449291633590304),(101,117661972979867),(102,118209647952019),(117,7859128219301800099880),(118,116560313360519),(121,512560070679870683213390626860),(124,423371353878691860),(144,1153060607929049303),(146,76473745668184818255823016),(147,188573156950054),(149,14094924823110485860390),(150,1139528367697461300),(151,8389304373),(154,141304157642848),(155,563012079855247380),(157,11474338740140002156585),(158,21475229717),(160,1026937276964839565),(162,604184865318402917431044898984),(163,508962286787223593),(164,76472970814846334798200919),(166,139104865919190),(168,60479649857584),(169,9076811512392852299977),(171,9187509983536231809157),(173,27716730931),(174,141304157642804),(175,1121523314164293729),(191,15089819494550180372486),(192,49183728018800916076889621381783896068),(193,9445872500154369015956),(194,216060880781411),(195,8302034753246612160657),(196,76473561133181838802059428),(197,12081062043),(198,767548819398301244209815003142),(200,657599221734449224),(208,10773132750418941878293),(209,62129319952425),(210,32988905898016),(213,8560329707623531749545),(217,810742502202318980),(218,1026919682631073957),(219,1026915284316102788),(222,1108007568553976006),(225,1612350795918647337),(228,1139543211977121952),(229,26390829465622),(230,563003285909987388),(231,95668787273862),(232,126455515512999),(234,1035942826683719814),(235,626467786062473783474191409321),(236,2150190464163203368404360139685892),(243,115154353777909426801123369),(244,122060220711071),(246,1769972931565568044),(248,9445746392767196111008),(250,13208377720165559361609),(251,4169459609948582707232),(253,170159960956085300436241852409001980116996),(254,13134568225872584286281),(255,563006584780136489),(256,102266259734690),(257,9187136147929091154005),(258,13577312605488510509093),(259,14020966716625668907040),(263,463924093772177449),(264,77380587593335930254500013),(265,77380587593326032837787810),(266,720658413684662405),(267,141304157642910),(271,1657386792661942313),(275,7464535870466948025977983667634256),(278,633901773896676373164203933905),(280,1013429776953188485),(282,1117016417277452433),(285,60479716868155),(286,623994622598536329341751165000),(290,464162762820157606665100910309029334630406),(291,14610330271413866733609),(294,9335137994714801275044),(295,810735354235617332),(302,8892168410377017901201),(307,136350045757525),(308,886463599641378489965073776712),(310,55528894365737),(317,102266662445202),(319,32988905996308),(320,549501283858874416),(321,1441181021038223381),(325,14094924823110485860393),(326,1607818055877165076),(327,12483715221),(332,20804984885),(337,1909574075458830367),(338,574467956740151986292958314630),(339,1098995421161300116),(344,609136020496080754006604038278),(346,9445746380669547929746),(347,9445746393866841620625),(348,74357830281905344760897734),(353,62129319952422),(362,9445746393866841956512),(363,8191138083033805144206),(364,47832312840223),(368,25703006230),(373,15090976935049859096580),(374,76473745596111829108850775),(375,1639378441399312433),(376,887298196832829572),(377,896305396087570564),(378,950348591616016516),(379,124804368744580),(382,134705074331846),(385,99136086627477144262221829),(388,886454532439467931273647169540),(389,30225949719762040749342724),(390,11953940565911115702276),(393,8301958181607116439685),(401,954875284611965060),(402,1026932878649892996),(403,1026937276696404100),(404,1026937276964839556),(406,995348850271322134),(409,3210102804130436554759),(411,3800484190580187242537),(412,24763662384),(413,463918595878305799),(414,12027664488512367419398),(415,12027736546106405347334),(416,12027736550504854511622),(424,122060220784775),(426,963883583378350214),(427,1035941177416278150),(428,1035945575462789254),(429,1035945575865442438),(432,68914158770858310895050793),(433,55531847196713),(439,4564081967666118052877509807964262),(441,9335034403677772824780),(447,15053020595190753755202),(449,923326993851793540),(451,932334193106534532),(453,986377388634980484),(454,119860593524899),(457,508967237542289439),(458,1026919677798555669),(462,1032519373351505834276999733268),(463,126034501605920164077404172),(467,1715922041267961924),(476,4169401057656271609924),(477,42041541452770861791971978035911262340),(478,53330340913183),(480,1837678660996923463),(481,68725986730015),(484,508963389050642505),(502,106389051217826614702506001),(506,46733271146544),(521,1080990360110800937),(523,594281344819665938696702656648),(528,2693494873281641316369),(529,188022797295635),(530,11363649242107861958661),(537,1116972981668618372),(539,15385071001762416369684),(548,120960574849172),(551,13134536697924534214661),(552,9445872506202152935572),(554,3726679181193598337065),(557,633901773675297423283573186764),(558,175930249486384),(562,122060220711062),(565,1013428127551529110),(566,70126220933327874010955926),(569,344407132535435477895108587945753616744616),(570,102770058275970783923052564),(571,3137895),(575,74357203016031898994720918),(578,1071983720276877513),(579,1098996520874180756),(584,2535563671855448907461402672087084),(585,9335047913926496157736),(586,309517049787010576661472133124),(587,1085493418036633764),(593,8560320698775479427205),(607,119687567288493311217205314),(609,75264709141078651300290758),(615,423386199433322518),(618,1657386792527863825),(629,9076843046387410321519),(630,123160269340830),(632,1071984270166769830),(633,508960090515644464),(635,9150634525732254580777),(636,463926290983329833),(638,42041541452770861791971978035911262355),(646,9187519006129790722216),(651,124834577819939200553312288),(656,756685010740740136),(658,71637304344289428509073540),(662,53332622835765),(663,65894242622850079749456006),(664,77380587629359780612186300),(665,604185166959516967586600624276),(668,1062977070777794724),(671,1085494517682479270),(674,11400551763843016368132),(675,9445746397715266904224),(678,463922442692534304),(679,21476155452),(680,11843170023428594368520),(684,1026937826452086931),(686,1878056575655616589),(687,9445746397715938058400),(691,9445746396066402181280),(696,1121518367436062918),(702,8781690632659889864870),(705,123709488152735),(706,1085491218744918185),(708,5030607103040759198264794079887496),(710,508962289740062761),(711,4612235510914549719072),(714,8486011239493997764656),(716,51680603537428),(717,623995532539951397781544468676),(718,6509994015),(719,1139547059999383758),(724,1044962120633180246),(725,309519165997544756919495245870),(726,65804249997893968256935446047940362281),(727,13429788193594314358828),(728,13429734148748914294828),(729,13429788193594314162220),(730,307042076661112988414421516332),(735,945893788581417829769985671204),(738,75264155684696749931561094),(739,127008023060627),(740,626467786025548770678129852580),(741,1135039063399170220),(742,1135037413527748780),(745,140754200355045),(750,13503521126143398363182),(754,8818584112557280452758),(755,131957436235982),(756,131957436039342),(757,131407076245678),(759,76473745582598280105418804),(760,549499634591768623),(761,9335174015816044224660),(762,1121517267924459668),(765,9187519004480523280552),(766,8486484173537817460935),(771,169330495422517),(776,563012082741035061),(787,7933032307332180639879),(792,1153060608666992819),(810,555404300915976843947222932127814867558466),(817,4612068869479718101042),(819,210474592351280099663320088581),(826,76171440408285519812329668),(829,222108462850094),(832,21542658079),(834,5050891985501473927647611834998893),(837,1711436585126035516),(838,7707625167042179892444456842395668),(839,37782916796576829731733536),(840,968354193227153521),(841,20670226485),(848,1153060608667254972),(850,3383639),(851,107605761594955099728412677),(855,277332120402588641210264829996),(862,30527885972708529082277920),(863,1121531005711491109),(864,27491012182038),(865,1787965337157812228),(867,126033025614159698469126149),(868,1823994134176776196),(869,3318039),(870,1842008532686258180),(871,7748447747163028619411),(872,5704687664),(873,15385147558008749203476),(874,1445681871416770596),(875,9187541525778134745284),(876,1751958533056086060),(877,508966136889966640),(878,562997787881865236),(879,1860055372158091323),(880,3318025),(881,1013431976714641553),(882,1153060609405583580),(883,138003139313814),(884,15385134029617613914138),(885,3186967),(886,25994340227052891329839108),(887,42540427871886548447778810661801558068),(888,3514653),(889,1153045213624926303),(890,8781695141206379774087),(891,16980549716),(892,3383583),(893,210014305001551),(894,74357129229031411410845828),(895,262463237744544753136515039236),(897,1153058410315161801),(898,5192923329948036491539030673555568),(899,4169419077552741957705),(900,252559716987521837670137520149),(902,1031444175731146949),(903,3481929),(904,68725315903541),(905,9187564039927510933664),(906,1396237944705564795),(907,74357793388417197140459718),(908,307042983687519092713074475052),(909,1783483730447679532),(910,1819512527466643500),(911,1842030525603495980),(912,14499618272979467206722),(914,1031445275242299525),(915,633901773859782885566607753384),(918,563012083211083824),(919,1400645875143065608),(921,3137847),(924,3547447),(925,14942340130748496445506),(926,8560320698774204096645),(927,9335137994716411928752),(928,9076883578784056991945),(934,3547457),(935,53332152852502),(936,1024097),(937,515044718053547153251739172996),(938,56494339979131811446129347815173931014),(941,3252551),(942,3318087),(946,990909030104334517),(948,250093207855174734044971270217),(949,563012082606768176),(951,1026900988382969956),(952,1121530463808970977),(954,954843394345042004),(955,1134987379439861884),(956,1080944183911415920),(957,1031441426817859781),(958,9003096605238333579428),(959,20804984870),(961,1720442135448969310),(963,1139537711398125655),(964,9335047913926496256052),(965,13577312605488041173069),(967,1720513061868322887),(968,3726512548007385628713),(969,75264635322576059558822052),(971,981902380337037398),(976,3514721),(977,1035908187637710950),(979,1008886589873487968),(980,9445872508950864896200),(982,15385071001765033975876),(983,3449189),(984,3481957),(986,486445391383273513),(987,27649646652),(988,616566985794377865346520776836),(989,3449191),(990,3481959),(991,170427859460137),(994,47832312971295),(998,15385039458423552778281),(999,454892702778392617),(1001,262473514794756239832910438404),(1002,2150175606465544500002193808932908),(1003,3481969),(1004,1085494518890438791),(1005,120960709206197),(1007,981897982156111924),(1008,1387164214594281513),(1009,70126184003803232857030790),(1010,262470492369558262365773406226),(1011,1472735356159115308),(1012,1153045214430617760),(1013,136354073264332),(1014,1085493419378811013),(1017,11843372695856515293204),(1020,15790975927630359339028),(1022,8302039248048467902494),(1023,279807395833728110513388732462),(1031,1031445275377049801),(1032,56630687973383),(1035,139102919499972),(1044,1108007568822427798),(1045,32988704587808),(1058,70126147096801536703266948),(1060,29059375154),(1067,633901773896676373164203933900),(1068,77380587588826834210037908),(1070,92368641335345),(1075,959359089606967336),(1083,1540287703517159497),(1088,13577366650332836864017),(1096,1139547610426384585),(1100,4169428079252760559647),(1101,1153060606586691772),(1102,8412679160296561352741),(1103,8486403092793753395252),(1105,1080990366486618164),(1107,9445818456959444811983),(1108,125908377215123),(1109,8117526758669507674244),(1110,131952670801969),(1111,62870046294216368882516103),(1112,1873530433086685201),(1118,136349240836228),(1120,25637544058),(1133,981901280825409620),(1148,67076517920800),(1158,13134536697925339521029),(1163,1080981018557595760),(1165,1612356293946564646),(1167,309521885785499995704404811836),(1171,21475328031),(1172,12618036868861838114889),(1173,12618036870511105556559),(1174,25636610142),(1175,1540282755446382614),(1176,25636356179),(1177,1153045214429700129),(1178,3416421),(1179,56631627259945),(1180,3383607),(1182,3416445),(1183,14056855885013754445856),(1184,37783433354953239219109968),(1185,210014909112423),(1188,27716730902),(1189,240188175867022762853433344017),(1190,9445854497302812434633),(1191,1860048775423967273),(1192,20804182038),(1193,170430141210655),(1194,1531274456680013844),(1195,3383679),(1196,3137917),(1197,68725785722940),(1198,1008928925903593630),(1199,3800484189479333339156),(1200,5839167519),(1201,9002970490153102114949),(1202,959382182841196677),(1203,4612194984565083340848),(1204,4612194984565821636688),(1205,56630687973455),(1206,23690330206),(1207,16443154556),(1210,120960574963893),(1211,21542846558),(1213,9445746393866908729503),(1214,3800421130838011592726),(1215,1153058410180960457),(1216,1108003719927685270),(1217,2271904730338006202848682145497134),(1218,633901773527669425848631042248),(1219,53332421550112),(1220,25703186464),(1221,1139547611097530583),(1222,1153058410315186389),(1224,426024),(1225,1013397337400311944),(1226,27716960350),(1227,67076518019104),(1228,65894242622850078675615876),(1229,15348127970173423058976),(1230,13245226163519336554518),(1231,2548021),(1232,13134536690778379984932),(1233,3416405),(1234,1153045213558153375),(1235,73753182891143743537709225),(1237,436899746758918176),(1238,1445708813008764960),(1240,391842307391086609),(1241,169878573416480),(1242,1040449725517078678),(1244,14094852772111974023247),(1245,3449173),(1246,25692699239112873404039188),(1247,9335174021313602404500),(1248,7933005284632488460420),(1250,9003024534998502449353),(1251,25636610158),(1252,999917328266420359),(1253,3137857),(1254,14020088513050473963605),(1255,2629943),(1256,2213848006016092078100),(1257,990909029768831124),(1258,995412079304810661),(1260,756686656652083240),(1261,1121523316177813670),(1263,136905640345652),(1264,136349441753140),(1265,77380587629366377950486741),(1266,262470492037476332793191841836),(1267,16980549684),(1268,77380587629359780612186260),(1269,1121518367436087446),(1270,98967322140813),(1272,25636380763),(1274,210014305050718),(1275,1044947826982305928),(1276,3416373),(1277,9445872508950931939516),(1279,175924880678944),(1280,1819630178432000032),(1281,1585320400316342304),(1283,9076766473647195152519),(1284,60479448154144),(1285,29319845709414273399390228),(1286,3514709),(1287,175925014896672),(1288,1031448024156020871),(1290,3383655),(1291,1031441426750709908),(1293,77380587593335931865440464),(1294,25636356147),(1295,9335052421375286984858),(1296,9445872500154973159629),(1297,68010121075103512023670824),(1298,77380144830929271837294767),(1300,1139527817807634633),(1301,604181237950562666751932489876),(1302,69519433242808384733388840),(1303,3121509),(1304,1391681012522254396),(1305,9076811512392852299974),(1306,515045625780947561594479698065),(1307,27917778976),(1308,270245118056103968),(1309,270245118056071188),(1310,32988905865236),(1311,208915598680117),(1312,74357940935342691024781490),(1313,563000534983131174),(1314,8523395679379461947524),(1315,905310946343420049),(1316,1108009218089869510),(1317,208915598639164),(1318,53174312725013603862994049607858200636),(1319,712735),(1321,1612459098283761702),(1322,999917328669073543),(1323,9445818456958974943392),(1324,136903425425460),(1325,32988905914400),(1326,3557081120),(1327,170434436153382),(1328,3121473),(1329,131957435981998),(1331,1031441426616492201),(1332,1787976885251268612),(1333,8560320698775009566884),(1334,1004364846223515721),(1335,1860096054021251154),(1336,1387154318989631508),(1337,1098995421161226333),(1339,62569327548896197049720968),(1340,34714098371530974360876913147404806476809793323014),(1341,175928370397215),(1342,3449161),(1343,2892105),(1344,8449626716386238996644),(1346,67076517937190),(1347,633901772974222054443910946856),(1349,623995533130310267332200071364),(1350,1139514621721690274),(1351,3449129),(1353,37783433305410893599178784),(1354,169328817643556),(1357,117658348167263),(1358,33551491928950896100589612),(1359,23689838630),(1360,76473561146694288360972489),(1361,3557163028),(1362,20804182054),(1363,21475631152),(1364,13134545706772720951337),(1365,549492487162134560),(1366,20804427814),(1367,8412616116498780954676),(1368,1612345297018077222),(1369,3514711),(1371,10920981453922841731110),(1372,1117016417612955807),(1373,1040449725718405270),(1374,562997787882020937),(1375,1711436585461653596),(1376,1531278304836354068),(1377,76473634987712128990462130),(1378,51681073348640),(1379,1531277205324841013),(1380,1855536378495516725),(1381,896269657999843381),(1382,1153058410180968679),(1383,1657386791655301168),(1384,13134568224770857803817),(1385,12987016787982039982112),(1386,15237474527328594370598),(1387,604186074354943536044875022504),(1389,436900847075950624),(1390,1531274456545656883),(1391,1540282755446382662),(1392,9445818464106941382829),(1393,633901471333153050184327495884),(1394,24093081710),(1395,68723033817120),(1396,3468379744108309454855),(1397,563012082741067817),(1398,76473745654667421699965096),(1400,68727060586549),(1401,1076477972109123735),(1402,12544240884268099321929),(1404,210015110225951),(1405,15385147574503101579341),(1406,1612350795918647366),(1407,3547445),(1408,29319845686892426971840520),(1409,1013431976714698897),(1411,1445724207111176252),(1412,15385147560759206117436),(1413,1148624504795806258260020316160552317694918662),(1414,34156139337732942207516704),(1415,29319845686892427106353184),(1416,279804977834523939713378205728),(1418,3579051200253008281620),(1419,125357010518181),(1420,8892402627796626940069),(1422,21475270687),(1423,1878051627853185044),(1424,9335097462319832473764),(1425,1044949476249747591),(1426,27716673567),(1427,12544222866021097775172),(1428,1860048775423909961),(1429,1531277205459083284),(1430,3481897),(1431,1540284404713824326),(1433,14094924823110485860422),(1434,176480005619772),(1435,68725651243040),(1436,1098995421160382485),(1437,9445872508950931792053),(1438,73753182891143744342892677),(1440,1108003719927218271),(1441,436895898468220960),(1442,963862685744357416),(1443,8389361696),(1447,7674566190327676371077),(1450,76473745654672370307825840),(1451,53329871126564),(1452,24092491814),(1453,77380144848956864553672879),(1454,1585320401457348639),(1455,14020088513050473963612),(1456,454916892235546665),(1457,1135024764445753439),(1459,1098999269653364869),(1460,1860096054423994406),(1461,9445872513900143747260),(1462,1950110871292796966),(1463,1531305795311542354),(1464,9076843046387410083975),(1466,117112082825397),(1467,1121528814003601508),(1468,118211795779765),(1470,130303671771268),(1472,1013430327111630998),(1473,208915598884949),(1474,8560329696077853819015),(1475,24093089830),(1476,4169428083101051199520),(1477,131951059410985),(1481,9298239956233342033961),(1486,9002970490149545255045),(1488,562997785398607903),(1489,1134993975838171159),(1491,9298185943824139460677),(1492,1153058409375523029),(1493,1026940575633997924),(1494,12101573072442572177416),(1496,1612349146651205673),(1497,1441214007192395808),(1499,7932901679850289528979),(1501,20804460563),(1502,193520556793888),(1505,1612345298024710185),(1506,210014103674911),(1507,7674777890300112208007),(1508,8560329692229227577479),(1509,1117015317564457119),(1510,74962477582580656228262038),(1511,108208011408954305232642149),(1512,20804755494),(1514,23690199062),(1515,3579091739247529689110),(1516,1013429776953188487),(1517,208924121587772),(1518,1711436585461653564),(1519,208915598762076),(1520,968387732626989206),(1521,9150553446643297149060),(1522,1720550987703746607),(1523,1153045214430625887),(1526,20804231206),(1529,1139547060267884750),(1530,170430141087763),(1531,9187550532977523703905),(1532,1603340847884836932),(1534,1603336998922854436),(1536,25636356155),(1538,134702322122836),(1540,1080983771162443888),(1541,1585381974309847072),(1542,108312969494662),(1543,1333088032240345093),(1545,67103426489691418181910670),(1547,118207567093831),(1548,70126110207819738898407560),(1549,25636487227),(1550,65894390187793823386845316),(1551,2271899778577775274351287710793772),(1552,1819512527466668073),(1553,1445681871416770568),(1554,216195324652552200),(1555,563017030140936224),(1556,508963389520461862),(1558,9335151509363249086651),(1559,495452590638350377),(1560,51680267993110),(1563,138555108892765),(1565,8892371093253386739848),(1566,1117025213370474697),(1567,73752887671172173986431108),(1568,123314344747336099095494722),(1569,138553499295951),(1570,9445872508951535780027),(1571,633901773896662832675353378978),(1572,529889116310689490254967406624),(1573,8412697195593711812805),(1574,604183655986723406334272274580),(1575,2941239),(1576,14942340134597927993410),(1577,14610298741271156064322),(1578,6308716582),(1579,1477290084083990536),(1580,12027736547755672788998),(1581,3800484181232660586504),(1582,752127528801665032),(1583,237502900961340),(1584,3579060210199834181654),(1586,13614134027244725207072),(1587,968391031363379333),(1588,1044945623596015685),(1589,9076766473647598149791),(1591,74357498236005667501834374),(1592,15436906723),(1593,1044949476249747589),(1594,70126110207823587592184006),(1595,463897152649953288),(1596,60479649480735),(1597,463897152649953302),(1599,7674750867053080666247),(1600,563012082740985904),(1601,226505100009522),(1602,131957436063918),(1604,1067478469435760772),(1606,170431214927919),(1608,7859218307238809895077),(1610,9445746389468392456351),(1612,1121513419298078868),(1613,76473782561672966145056988),(1614,1139534415078654100),(1616,1108009217821393055),(1617,8892375604549394137252),(1618,1134999471584419880),(1619,1603411766250586180),(1620,68725987065909),(1621,30528513261094473547677716),(1622,7785431311700773118084),(1623,609136020496080754009288392838),(1624,9187514494832574906515),(1625,1121518367436087431),(1626,34156213124709237045723168),(1627,73753367372096930460377261),(1628,1031445275242807497),(1630,1121526065091354820),(1631,1108003720128938134),(1633,1121527164602982497),(1634,1098999269787607236),(1636,1153060607123661005),(1638,61147003104704680988997221355635703874),(1641,12544240884268099248148),(1644,9224493560170953719986),(1646,169328817643540),(1647,563012082606710825),(1648,1121517267790217349),(1651,8389361695),(1652,8389304351),(1653,13134536697925339783204),(1654,423386199232135190),(1658,8892344050210917433480),(1659,1035941177416278159),(1661,1153045214564941973),(1662,208915598884972),(1663,1139534415213011125),(1664,1153045214564941983),(1665,68725181661252),(1667,169333179719700),(1668,9445818456959444811977),(1669,21475631164),(1670,21475631157),(1671,3579060208550566739990),(1672,1031442526463664276),(1673,68725181480992),(1674,10805551189),(1679,1585320401322975249),(1681,32988905996310),(1682,77379554422519023688474774),(1683,169330495365170),(1684,1040449725517054102),(1685,9076901597031260020902),(1687,1031445275242733716),(1689,8744801638765309755528),(1690,1031445275242733749),(1691,262470492295739760873408970758),(1692,1139534415078768788),(1694,73753035317191154398240964),(1696,32988704538646),(1697,9187577559523157352663),(1700,175924612169745),(1701,9187518998432538239112),(1702,1657386792661884945),(1703,9002979499001624297605),(1704,21475229727),(1705,11438233373678686683154),(1706,1013427027905642644),(1707,1108007568553951367),(1708,1108003719927611527),(1711,9335137996365948010660),(1712,1153054010859307153),(1713,1139534415213011092),(1714,122060220211335),(1715,29140413841428),(1716,1040455223410417811),(1718,1040455223679312073),(1720,170430141087775),(1722,262472003526792244406432153644),(1724,25568968752),(1725,1657386792527724585),(1727,4169459609949992198192),(1728,13577312605487772540976),(1729,210014103674967),(1730,1008926177124515936),(1731,262470492037476332790507159556),(1733,11363649242107862130708),(1734,12685050031),(1736,120960574890117),(1737,8117526773515532419205),(1738,14647012054643396198404),(1739,10920927384338698674184),(1743,170431214952489),(1744,13577312601639481843760),(1745,262470492369526738817313333252),(1746,210015110439015),(1747,75264118773201901591314632),(1749,9335065932723052249140),(1751,163284389371945),(1752,31133566511758590756855849),(1754,12101528030949210136644),(1759,1139534415213011077),(1760,53332152811551),(1761,2515296122367639844610651296153604),(1763,12986944723789992796192),(1764,1842030525804879918),(1766,15385147574503235821645),(1767,1044949476249747601),(1768,107598198429891477224464425),(1769,9003096605238333579460),(1772,193520556802128),(1774,1950091627557437481),(1775,175928370339857),(1776,8191250673024489439367),(1777,9335115478367811158180),(1779,17614319690372888063741565640026431525),(1782,479174403733819261588376388718254826782726),(1784,1711436585125773371),(1785,1387164214124453908),(1786,851279296895164548),(1788,8892371098750475092164),(1792,1333091880732368901),(1793,2150175607069896720337864199553028),(1795,210014304976943),(1798,1612349146650951721),(1800,1135026966690889852),(1801,9298172442926567202940),(1802,1035947774888738918),(1803,15385039471619370270793),(1804,981897982156013608),(1805,1819512527668027438),(1807,47834460495903),(1808,136352931922057),(1809,1387164214124494893),(1813,210014909112367),(1817,15385048483766427336781),(1818,8302039248048468779060),(1820,74357498236005667501695111),(1824,136350113390724),(1825,9445818456959310102673),(1828,3023169),(1829,13134590742768994590756),(1833,9150657044827889516646),(1835,41875631369449486008200261808541991044),(1836,1384500),(1838,138549807210581),(1841,8782530966338520241272636886368262),(1842,229253879078962),(1843,46732801359894),(1844,5704687638),(1845,1112516666678870180),(1848,463926292661051433),(1849,479136017752451250220988877174956072804384),(1850,132506789404744),(1851,9445818456959310471328),(1855,83018832584754),(1857,175929444540433),(1860,56630553518121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c43428a731281 0x1c5c2b180750eee 0x24c26287a30cba 0xbcc17882f70bda) (w 0x1dd4326835d05ea 0x1a443cb82ab0406 0xe1c0158d8507de 0x644005838b0706)) (q (w 0x646326859a8057 0x272015c02b1179 0x355a04ec4e502ee 0x13746ab420389c2) (w 0xb9e0b48ba0855f 0xba61ba8d3d1515 0x11322a9ce070e39 0x29845d9459b81ce))) (q (q (w 0xd1463a46858d16 0xb3c331468b8ade 0x1b164f488588cc7 0x268c49a89a10871) (w 0xae61a782b88ecf 0x2eca3b6c2551b01 0x1dce59682cd0e92 0x2112299c5330899)) (q (w 0x77a3cbca17062a 0x139c41447b384aa 0x20561638a388fe3 0x25f20fbc25503ed) (w 0x117240cc1c10662 0x109c64c482384aa 0x21060f785e89063 0x11a423c83d30e19)))) (q (q (q (w 0xf4e3308427148a 0x19842aa83d908c5 0xf541ec8464908f 0x213671c8c6e9097) (w 0x213e330834f1465 0xc32428c4af1ced 0x5b4172430d8722 0x137441442e5859a)) (q (w 0xff435b85108723 0x192c291879290a7 0x2166273870c8f27 0x166a42dc3491bf1) (w 0x1824336459b862e 0x285c320853a8c13 0x262a42fc3150af6 0xf1435448b38b02))) (q (q (w 0x12c4ab8495125a 0x129c3a1802501a2 0xb7c40a8a3b1a82 0x19c4135882b166e) (w 0x2ac422f4815859a 0x70415181270f7a 0xcc407d84d710fa 0x117e0b48d488547)) (q (w 0x11a2342c2cd0d09 0xd0c00648b58206 0x31c15248b7983a 0x212c42383cf00b6) (w 0x330c29189db0e2e 0x1a2a063c3490cbe 0x130c38b8381079e 0xf341d187de854b))))) (q (q (q (q (w 0x24f467e44c388f2 0x3552345c5a31002 0x95464048b98636 0x1f7a475c5d3111a) (w 0x146428a83fd0952 0x23ac44988511c6a 0x5dc34182cd02ba 0x27c37748eb9322)) (q (w 0x5dc35984b10bde 0x146c20387fc8ddf 0x5b45a347fd8a2a 0x36ac40688971207) (w 0x1ff424583fd0822 0x256a49dc14b02ee 0x225c25e8941859a 0x122c49d85ef0a32))) (q (q (w 0x17be0bb814b0ffa 0x1ff637788eb112d 0x222c475c2cd0ed5 0x1bbc44b87fd1277) (w 0x26442f7889304aa 0x25161f089668ffb 0x264449dc2551275 0x1f7a4a3c5ef1126)) (q (w 0x35c24adc40907fe 0x221c4b3caf90e66 0x17bc2ba88271a86 0x192c15588630382) (w 0x32024b8c5d3111a 0x218c4b9c255059a 0x224c2e9888d0556 0xaec44c49798aea)))) (q (q (q (w 0x4b43778531104e 0x225c2e9888d110e 0xaac431897904aa 0x1192298c5751126) (w 0x13841a8851903aa 0xaec33782809133 0x1f7c2e186a10d36 0x1192140c8971b56)) (q (w 0x1fa428881150796 0x1b463b497d89c2 0x5840bd880d131f 0x954441888d1132) (w 0x1b439748999126 0x45415b880d0542 0x484140889901de 0x25e444b82550a62))) (q (q (w 0x15d42bd88931106 0x192c15588630382 0x2022140c5d3111a 0x36941618aeb16da) (w 0x218c0e089711126 0x221c2e9888d0556 0xa04325866d0cbe 0x209c26b82c28a63)) (q (w 0x49409688930dde 0x197c4438531112e 0x218c0e082810cda 0x192c2e982ab111a) (w 0x14c6359815c8503 0x14c456642818502 0x1dac16689de8a63 0x277c140888b04aa)))))) (q (q (q (q (q (w 0x1542377c5311322 0x20341f0845f00da 0x220c5578d610a32 0x43c19585fb08c2) (w 0x218c413811518de 0x224c15586b70bde 0x1c00482810dde 0x1934442862d0cba)) (q (w 0x2d04443410f8a62 0x15464ab8b25125a 0x1cbe25e848b1281 0x10440bd8d610a36) (w 0x15443a1845f101a 0x1adc2f78863104e 0x277c317865d0556 0x224a087c10f0a62))) (q (q (w 0x292087c10f0dde 0x33d430b83db047e 0x20342088d6100f2 0x296003824104a6) (w 0x10211fcae51761 0xecc28d85318232 0x183c0da83ab075e 0x263a0dacae315c2)) (q (w 0x102c406888302d2 0x47428d45518822 0x2b8c30781b5075e 0x17bc41380a50aa2) (w 0x8fc2e782ab0d06 0x43c44686711322 0x228c35b82811116 0xa044458991047e)))) (q (q (q (w 0x296338810f111a 0x197c09684b116cd 0x277c359866d0c6e 0x1d2052c0a5112e) (w 0x43e443812d1b22 0xe9428d811d0a61 0x1a6c58b83ab0766 0x94c47c411d8d3e)) (q (w 0x5840bd84bd101a 0x19bc4c8851b0a22 0x25f409087df023a 0x1acc14082ab021e) (w 0xd9a0dac9df112e 0x255c53e81b90f1e 0x1b43a18747184a 0x2e2c406845f02d2))) (q (q (w 0xf84203895b0b16 0x26444418aaf036a 0x32844138dbf110a 0x47405286650c7a) (w 0x43c4be81210fbe 0xa044ef86b30556 0x228c11f41b5912e 0x6d42fd8581111a)) (q (w 0x1f7c08e863b0cde 0x222c087812112fa 0x264415580a50502 0x4764ef88970d66) (w 0x6d616a811508d5 0xcac1a78c5b1119 0x2034232825300da 0xb56270817b022a))))) (q (q (q (q (w 0x15f40b6806d18b9 0xf3c2c58b8b101a 0x146452b82b70796 0x13840da888305aa) (w 0x4742588dab025a 0x225c35982ab1322 0x47605282811116 0x117a16acc771119)) (q (w 0x15a444988811c92 0x94c036816905aa 0x339c41342d59106 0x474052866b128e) (w 0x2d2298c48b0502 0x2c1c1724035806a 0x24b44ac8b5e8aa3 0x58434246178ce2))) (q (q (w 0x79c4e6462f894a 0x22142d186711146 0x36444498863111a 0x2942c085870ade) (w 0x14c4140888b023a 0xa0449d811c83cf 0x227c67646659322 0x1064213888701f6)) (q (w 0x209c0f3853119c2 0x224c2b486b70bde 0x36c207dc0a50cca 0x220c08e888b094a) (w 0x15a444682ab10c6 0x221405286651126 0xa040f384bd01f6 0x101c68a851a8cd7)))) (q (q (q (w 0x221c27084dd0fbe 0x12f407d88850cd6 0x224c35b8531023a 0xb5440640fb8cca) (w 0xa0444580fb1ac2 0x218c05281e7023a 0x1adc2f788270556 0x316a052c6651126)) (q (w 0x223444f888300da 0xa0444585690b02 0x146a07dc2ab10c6 0x225a08ec17b12b6) (w 0x12c409641e79282 0xb56229872f112e 0x221c2708dab03cd 0x79e25e848b05aa))) (q (q (w 0x222c338868b1259 0x390a16ac4bd0502 0x272c22f453182f6 0xaac43184bd125a) (w 0x14c440685ef104e 0x79c16a88930d6e 0x1a8410e808e85ab 0xc9c20385bd076a)) (q (w 0x48427088b30fbe 0x14c40528281025a 0x79c16a88970d66 0x18dc07d866c864f) (w 0x4642fa844b110e 0x203412983270392 0x1acc4c881e70a62 0x3ee16a89df112e))))))) (q (q (q (q (q (q (w 0x8b4664867d0fbd 0x1b1408c851b0fd2 0x225c35981e70502 0xc9e07d82d513be) (w 0x30042df86771bcd 0x17544ab89350d56 0x28243a187450bae 0xe3c406816908be)) (q (w 0x138c3ef811d104e 0xc9c096812109c2 0x264407d889304aa 0x79c16a88970d66) (w 0x222c447887f097a 0x45423340fb8502 0x4b4116865f0c7a 0x144428a82810c92))) (q (q (w 0x12942a8411d81f6 0x47444b85a3059a 0x14540bd880d04b2 0x224c07d82811116) (w 0x251428c411d910a 0x168c4c8862f04aa 0x221444980fb112e 0x47424582811116)) (q (w 0x64217884e83cf 0xaac1a8866d0b16 0x36ac096865f036a 0xa0408e81e70c92) (w 0x1b12052c0fb014a 0x1b6a08ec4b119f6 0x79e28883e1059a 0x1ff43428165104d)))) (q (q (q (w 0x225c2d181e70916 0x222c4c88255023a 0x29444980fb0502 0x4760818018814b) (w 0x4b42588d0900e9 0xa0422982e7112e 0x203412985ef104e 0xaac43180fb1ac2)) (q (w 0x24e43bf41e7814a 0x78c195870b08ca 0x220c0e0806d18b6 0x277c02b88b3111a) (w 0x34ac3b842d5912e 0x31dc0dc888d0ad2 0x218c129806d184a 0x183c1d78ae285cf))) (q (q (w 0x220c2c0840b0a22 0x255c35485cf05ce 0x94c33882e30e86 0x197c16a868310c6) (w 0x5a412981e7110e 0x35844318827101a 0x222c05282ab0bde 0x472052c0fb0502)) (q (w 0x70c4c840fb8212 0x1acc27a8134823b 0x17400c40a5814a 0x70e320842b109a) (w 0x3a0a0aec4ad02b9 0x203444987a50e9a 0xf841fd83f90a06 0x5743ef834506f6))))) (q (q (q (q (w 0xa9c61f844b0916 0x19b408b816b0386 0x131c32682ab0cba 0x93c41380fb110e) (w 0x89a0f3c0a51112 0x1e3402e805b0fae 0x10ac22c85a30032 0xfbc44b84190c82)) (q (w 0x224c44182ed187e 0x222c0f385690ade 0x1934155865d01de 0x209c07d8887098e) (w 0x16e0528889049e 0x70c4268a1715e5 0x16c66185630a46 0x1974052888901f6))) (q (q (w 0xfc44a5405b8556 0xf2c5a7880d02e6 0x310a0b9c32b07ae 0x20320e1c88705da) (w 0x25245a787431bbe 0x118c25e84c307b6 0x1f7c44181730386 0x5741908039062e)) (q (w 0x338464c82a70916 0x218c07780a51112 0x1934336805b0556 0xdf20aec65d022a) (w 0xd5418e8d910746 0x21345fb83d50fbe 0x57432084270852 0x19740528889022e)))) (q (q (q (w 0x57602d80070556 0x225c0b9c4c503f5 0x21fc418888705da 0x6c15580ef111e) (w 0x15a4449856300b6 0x22240ae856f1106 0x5ca0e1c48b014a 0x223c077805b0036)) (q (w 0x221c176889710fe 0x15bc441848b0556 0x15a444980a51112 0x185a0f3c15d0ac6) (w 0x313425688970996 0x7ee245888b069e 0x118c25e817117ad 0x79c083882703f6))) (q (q (w 0x3bc24581c30886 0xfbc2b1864d0cba 0x15bc44185691126 0x70e052888902ba) (w 0x223c43f849f02e5 0x43c44388970036 0x224c44181c30bea 0x5742b185690ade)) (q (w 0x29444482ab00b6 0x1314614405b81de 0x29444489910382 0x30043ff84d4821f) (w 0x17544ab87d713e2 0x28243a187490bae 0x291c40681711d06 0x9542628dc1104e)))))) (q (q (q (q (q (w 0xaac02d88630292 0x222443f810f111a 0x43e2938897014a 0x174408e8b87047d) (w 0xdea08ec9910382 0xb8c031874316d2 0xfe45aa824118ee 0xaec34f84ad0fbe)) (q (w 0x30bc2e78171158a 0x18cc31b84c51452 0x224c3588581129a 0x22244ef851f023a) (w 0x150405282ab0116 0x114c44b812d0a4e 0x32d2045c9910382 0x41c413414984aa))) (q (q (w 0x5ce155886282bb 0x22cc44988a30726 0x225c4418435025a 0x3bc2658c308387) (w 0xdec5ea8c0a83cf 0x964431880d0106 0x11a407781e704aa 0x15bc1a482a50c82)) (q (w 0x224c32f85270386 0x220c21a812d1166 0x5ca041c4cb112e 0x31c4518a0904aa) (w 0x210c041888b0af6 0x10d409688b31126 0x5ac26588971106 0x190408384688107)))) (q (q (q (w 0x31e32f83490bf6 0x31c44688a30515 0xb8c3a18a1512ae 0x22cc449825503a6) (w 0x1e0a063c897025a 0x1d6c3908c530cee 0x10d406341c38eb2 0x5cc04188271106)) (q (w 0x2f4411f408382e2 0x2ec43e087390382 0x5ce0528888818f 0x1ac44a640838106) (w 0x221c08389ea83cf 0x31e425e84c5104e 0x224c45182550586 0x22340e080a51112))) (q (q (w 0x221c045888a83f7 0x22340fd88b3024a 0x221444189df112e 0x31a2045c8630106) (w 0x43c6bd85290236 0x3004445851d0ffe 0x1f5c6618bf713e2 0x175c2ea8957126a)) (q (w 0x1d0c3a287490b9e 0x13140b882e31412 0x294444888510fe 0x224c12a88830ade) (w 0x277c44b808300ae 0x2aec089805a821f 0x220c045810f110e 0xaac4318083110a))))) (q (q (q (q (w 0x24c092889280b7 0x114c096807513be 0x20e02d835d112e 0x224c045c2551afd) (w 0x330c2e985cf0d62 0x218c03a8083111a 0x4b4262805b06ba 0x20e155889708a6)) (q (w 0x12f4265815d13d5 0x279417d8438821f 0x255c4a18c1b0c3a 0x9243cd87991346) (w 0x261c65a850704a2 0xfbc2e880c90992 0x43408586fc825b 0xcb4670415d948a))) (q (q (w 0x109c0b880ef01f6 0x3ee0418887021e 0x49444988a30115 0x277c2778385064a) (w 0x218c44b84f506ba 0x1532045c05b0556 0x7ee358889b0576 0x222c0fd811d1125)) (q (w 0x22c27387df0e1a 0x38400c8353111a 0x1e242fa844716ce 0x3ec4f584691302) (w 0x218c4ef8427021e 0x197c44b81710556 0x1db200cc083110e 0x2bd2045c8931146)))) (q (q (q (w 0x22c092888b1262 0x1e7c4d189570fae 0x277c280879b0f32 0x225c0b882ab10c6) (w 0x64442849b00b6 0x7040548af48117 0x225c4ef81251116 0x223400c88850936)) (q (w 0x106402d82ab10c6 0x1194195865f08ce 0x12f42658827020e 0x20e04188870116) (w 0x224c45183ef0291 0x5c415588630106 0x64442849b00b6 0x169400a8bac8107))) (q (q (w 0x222c55787070606 0x173c2ea8a7d1986 0x141c65a8b0d0f3a 0x15c44983ef04aa) (w 0x64442849b0106 0x277c44b888f02e2 0xaac431805b06ba 0x1ce43dd8a52802b)) (q (w 0x5600a81728033 0x80c2b881d50a31 0x1bfa02dc65f09c2 0x19344a6408384e2) (w 0x3ee326897e8117 0x1aa440480191005 0x43e0e182688033 0x30423384810c8d)))))))) (q (q (q (q (q (q (q (w 0x31432340c1817a 0x112c226847b07a6 0x198432b84270182 0x198415c411d8a46) (w 0x5262dc8dd2824b 0x2408e41738e1a 0x197c08388288387 0x89e32f81bc83f7)) (q (w 0xe8c1c483cb096e 0x28544ab8b32847f 0x9c3e9424f8ba2 0xa2e0838a468503) (w 0x148c2b282390ab5 0x179c2f486610692 0xb0e03e8cac8573 0x2c9a16ac38112b9))) (q (q (w 0x158409242e785f6 0x1c603888ae824b 0xd941b680470681 0x13241f184fe85db) (w 0x24610e80908607 0x34a210ecd370871 0x39c5ce432586a6 0xcb63308466864f)) (q (w 0x5405287511111 0x27ac05e82f2814b 0x369a1c9c2271966 0x4a45db43d39886) (w 0x8ae115871c8253 0xf6223803d0911 0x17d2221c64d088d 0xe4e2138ce10726)))) (q (q (q (w 0x2b1a226c6710b1d 0x1e9457f80db14e2 0xc8a22cc79b1346 0x2bf223dc039075a) (w 0x21f223bc9f508ee 0x131428b44b78556 0x13560b88c268987 0x25446a980b90511)) (q (w 0x13be13587350e52 0x13fe36c87c30b5d 0x23c211ec23d1245 0xe5c18545178f8a) (w 0x2902185c43d0876 0x196465b43978862 0x15c601587788a9b 0x6222c7c42d1585))) (q (q (w 0x19640d8800d063e 0x6b416982968313 0x12d435141ad8cb2 0x21ac011886c85a7) (w 0x14d638685348b5f 0x248c476841b0cc5 0x195c29a45bf91ba 0x237c01188ee8a6b)) (q (w 0x14d429287928bcf 0x14962b185230e1a 0x17be1d983ad1979 0x185e07080e7070d) (w 0x18be25484af1c31 0xde2331c25305c9 0xbcc17885710ad6 0x1016202837c8ccb))))) (q (q (q (q (w 0x16dc6e989d50021 0x1a1635b85d28cd7 0x1a2e2db85771bc5 0x1b6625484af0fd5) (w 0x1b6e1668b3505b9 0x15a0a6c6490299 0x139c0fd40578c92 0x4a613c812883f7)) (q (w 0x27a213cc6511541 0x15fc0d546ef8d66 0x1bf632c8b3c8357 0x1b12157c42d055d) (w 0x10bc45a46c58d66 0x1c86326885e8dff 0xb4a0f3c64903cd 0x2bc430842d38ca6))) (q (q (w 0x1c9e32587268c23 0x572397c34f108d 0xf3411f415d8cc2 0x13fe2c884fe847f) (w 0xc22357c5930d5d 0x6ac0eb430984d6 0x75e1c6836e8357 0x2fa1b7c2ff0ecd)) (q (w 0x195c0a240bf9b22 0xe361668550828b 0x199a239c64b08e5 0x58c044455181ba) (w 0x58e32e82a48113 0x225a0c6c0030319 0x2f7c14042a581b6 0x20f2140c4390876)))) (q (q (q (w 0xc440a4466792c2 0x155c117805e8eb7 0x373414047678c26 0xf7e1fe83de8503) (w 0x3223b6c00d0ae1 0xf9c6e347798996 0x159418c853a8eff 0x40c08487a68f13)) (q (w 0x6a402287668f1b 0x148c33085550362 0x19642b08dd30efa 0x15562ba8d42808b) (w 0x151e271854712f5 0x1d9e1ff84e10a25 0xc361b5830d06d1 0x157a00ac2a90029))) (q (q (w 0x32f4484436989be 0x2e4c0d189130f22 0x101c20483a11246 0x1fa425e8e11074a) (w 0x21a1b5c26b0a2a 0x56408f82b50012 0xffc692809d0c2e 0x14241d18e1107a2)) (q (w 0x5dc1b48e1306d6 0xb1425b82ab10c2 0x145a004c2a9112e 0xffc1e58b93044e) (w 0xe8c2548e1107fa 0x109c28b40878a12 0x10241d08b93088e 0x2e8c03d42b5880e)))))) (q (q (q (q (q (w 0x1fa470884dd11e2 0xaa444b826b0a2a 0x26c4478407b907a 0x5ec28789eb1042) (w 0x21c15a807b022a 0x225c25b864d107a 0x16046a1407b8552 0x36bc0e08ab6810f)) (q (w 0x15bc484887d1226 0x146215ac57b0b0e 0x359a1b5c5150746 0x145e13583d181b6) (w 0x157e28c8161002a 0xf46135816107a1 0x20222c3c1650b31 0x106435484691092))) (q (q (w 0x35023c7c6250c3a 0xb146914799858a 0xaa4491889704aa 0x1e7625b864d0ee2) (w 0x244c3ce896111c1 0x74c41e8ba30546 0xf0422b479d896e 0xe3c64186a512ae)) (q (w 0x1e7426f84e51c22 0x12f457480f50d9a 0x541358551117e 0x24a21e0c4b70836) (w 0x106c0e08331024e 0x541e084ce88af 0x9543c843c1897a 0xcdc48987711246)))) (q (q (q (w 0x146a267c26b096e 0x22e408981350012 0x225c16284cf1212 0x238432684af0552) (w 0x137c2728e110782 0x2627a879d02ee 0x44e28981770ccd 0x174470883fd1245)) (q (w 0x146428a854b095e 0x1cd40bb87bd06d2 0xcc41518d9f107a 0x24242e989130382) (w 0x13d41628135099e 0x193400484b703a6 0xa8e47082a9112e 0x25ac05484cd0ea9))) (q (q (w 0x106c0e0833108ae 0x2a2c1d281128783 0x255417c848b197a 0x148c3428563087a) (w 0xa941e08913048a 0xccc45f891d01ea 0x12dc20d889704d6 0x2473389090c96)) (q (w 0x26154889704d6 0x2b440c08bfd0b65 0x1f341b78b2d1c46 0x1cc439a89f9126a) (w 0x66413588bf123a 0x315c2ad411385fe 0x18b4334876300c6 0x6e426787cd023e))))) (q (q (q (q (w 0x25445528e1b01de 0x1b243e481130f7e 0x197406780d502fe 0xcdc17f8913137a) (w 0x15440bb80090332 0x9ac70f8333107a 0x247420d82a9112e 0x2615184b7117e)) (q (w 0x2742089c8c10aad 0x204410825302da 0x25fc2b786bf06fa 0x1c8c49c8d9f1226) (w 0xea416280db1a4e 0x12dc7098e110a36 0x916154889704d6 0xb142068b9307e9))) (q (q (w 0x91426f85190e26 0x32541548897096e 0x12bc28d424582ee 0x23841b48e131c22) (w 0x9160bb8c95048a 0x151c4bd83cb1c21 0xa8e0bb858303f6 0xa8c478800911a1)) (q (w 0x387c4784245848a 0x91441e82a9112e 0x8f408d8a168547 0x46e47088d11212) (w 0x46c6c58c0f0611 0x27d4491808b0c6e 0x238407d89130382 0x2cb43de88090546)))) (q (q (q (w 0x1cc439a873913f2 0x2d8c004895311a2 0x20f425b84f511e2 0xaa444b826b048a) (w 0x21c15a89228013 0x46e08c851a81f7 0x4544c0423d8bea 0x12bc708884f00b6)) (q (w 0x1ec07d823d0952 0x914213864d1752 0x2432f82a9112e 0x2384285855e80b7) (w 0x36c2c3407b80b6 0x20f403d8519097a 0x225c02d88e1048a 0x27e4458407b8552))) (q (q (w 0x5840bd8d271042 0x12dc03d851b058a 0x2384154889704d6 0x365c484407b80b6) (w 0x244c3a385d3151e 0x68c0b4806d05c6 0x10244918b931042 0x384c70888d1080e)) (q (w 0xf4428a84bd09ba 0xaa444b84b712fa 0x23840048245107a 0x20a207dc07b00b6) (w 0x1b0211ec26b1cfe 0x2084232816901de 0xff41ff83cb1726 0x14241d1823d1c22))))))) (q (q (q (q (q (q (w 0x16c470807b01f6 0x225c13580090cbe 0x12dc122883d0552 0x31a004c4f5026a) (w 0x32ac4de405b8ba2 0x10a42548cb880f7 0x8f63ff85f681f7 0x25fa122c0091249)) (q (w 0x192c49282450d76 0x1c72b42a3924a 0x148c38b8c6f0702 0x192c2b182a31596) (w 0x23fc492865d086a 0xee462042a3848a 0xfbc4de817f0ed2 0x22fc48e88d1174e))) (q (q (w 0x91447f84c50836 0x29a412342a59212 0xbac49742478bfe 0x26f439183070d4a) (w 0x106c574817f1b16 0x91a15ac19904d6 0x24d43eb851d121a 0x1e6c3cf81630baa)) (q (w 0x3004195833f18b2 0x255c597892f1bda 0x17b420d84350d4a 0x2b242b7835d098a) (w 0xa9415a875f0936 0x247415189090332 0x244c2f68925117e 0x91447f84c515d2)))) (q (q (q (w 0x225c135887d0836 0x91e1aa8c6e82c7 0x762151c323000e 0x15120ecc91d01ba) (w 0x7644de8289060e 0x21f40e0813b17ea 0x76620d826b0676 0x2fd40f080210615)) (q (w 0x1cac49c8b2d141a 0x26f414487230e52 0x106c135833b0382 0x21f40ec80db054b) (w 0x58c049889702c6 0x23fa0ecc24511fe 0xa0a049c2450126 0x1cc449c80290e86))) (q (q (w 0x66413582550536 0xcec0e080f5117e 0x21f4049841b04d6 0x23fc13581c11a1e) (w 0x76443e841b048a 0x23fa014c89702c6 0x24e0e0824518c2 0x3d420d833b1615)) (q (w 0x9ac0cc88bf0126 0xb9c25f892882c7 0x1cc439b89a31566 0x24c53481631b3e) (w 0x23fc13588bf123a 0x24e0cb841b048a 0xcc4468860906e9 0x39ac28e85490656))))) (q (q (q (q (w 0x10e417c853b0a72 0x1ef4559892b1882 0x1cc439a87371346 0x15d4049817f1b3e) (w 0x63c35f81991212 0x248c49288bf123a 0xcec43e81c10052 0x91447f889704d6)) (q (w 0x380c56a40938836 0xc220b1c30105f6 0x58c0f082a50042 0x1c8c3948a15165a) (w 0x247406d89bd0512 0xcec43e81c1117e 0x91447f889704d6 0xa920b1c0930836))) (q (q (w 0x2fd406a88190276 0x704049816301ea 0x24e44b826b10fa 0x1c8c35284c50845) (w 0x91447f80d50512 0x131447f416384d6 0x18144bf417f848a 0x13c4468862d06ea)) (q (w 0x2b7c19587e50ab6 0x1a94506843b091a 0xa2417c87230e56 0x23fc20d891d137a) (w 0x15a432e826b048a 0x244c0b1817f124a 0x225c0dc80db02c7 0xd7c1bc88d0832f)))) (q (q (q (w 0x2cb456f81e100c6 0x1c8c394815f0d4a 0x26f4144816305f2 0x24942b4819701b6) (w 0x244c0bf826b0836 0x225c01489230126 0x18e12288ff10fa 0xeac301897f0545)) (q (w 0x148c3be87930bbe 0x1afc0cc89091986 0x19742b48063031e 0xa449180931226) (w 0x23fc21a8453112e 0xaa443e8925048a 0x94c6124029924a 0xa672e802880c7))) (q (q (w 0x1dda049c3491b9d 0x24920afc1090206 0x12a44ba41638552 0x91447f417f8852) (w 0x107420f8d36832f 0x28020ecc4410876 0x1e94033874d0d92 0xdea122c5071602)) (q (w 0xecc2e64283868e 0x96417242a38442 0xb046bc8df0854b 0xb041388d40856b) (w 0xb9618e84488583 0x155212ec26104b9 0x129436d42618c96 0x5ac2658aaa85cf)))))) (q (q (q (q (q (w 0xc0633884d485d7 0x130a185c67105d5 0xc763a1874b0f42 0x188c312899d1785) (w 0x268c10e43339032 0x19c426284d4843b 0x32c0c58646867f 0xf8c1978b0e8197)) (q (w 0xcbe1f185048317 0x2df21aac2cd05bd 0x29444a435f8442 0xece1eb8cf6814b) (w 0x112a1dcc6b51435 0x26cc14343c18c9a 0xf4606d826b058a 0xa7470080b90301))) (q (q (w 0x1d1c49c8437151e 0x9ac12a87430e8a 0x7c1f7806e87af 0x77c0f28d7b037e) (w 0x13bc59687b10fae 0x22841eb82e314f6 0x386c36586e10332 0x23a412a826b0f22)) (q (w 0x2e46c5401f828e 0x202439c8aff053a 0x36042ea87ff13e2 0x1b8415e818100de) (w 0x51c13587911c36 0x9540ef81bf03ca 0x267c212406f8332 0x1bc0008e011aa6)))) (q (q (q (w 0x5ac2778b2d0fae 0x386c36581991142 0x23a412a826b0f22 0x1ffa000c01f028e) (w 0x1d0c2ea895713e2 0x314400082e31412 0xaf470d801f0b4a 0x23a413581470f22)) (q (w 0x4a000c2551142 0x153200fc2af0406 0x1ba2037c5230ac2 0x28820a3c67904e2) (w 0x1fc15641818d6a 0xf345d541e5823e 0x36fc070857084e3 0xb9215ec4271a72))) (q (q (w 0x42419242e5895e 0x20e139808287af 0xfd6478802911c1 0x285c535803b0f71) (w 0x113220ec581062a 0x353c2b84423898a 0x10960848103122e 0x10de16784a51461)) (q (w 0x3a421dc4af13a5 0x15ac1a48c72887b 0x115e26e8d08889b 0x2d72246c56b0b51) (w 0x311c05244bf8996 0x133e01783868987 0xc961a9884d0649 0x117622e8a610161))))) (q (q (q (q (w 0x13562f481ef15ad 0x3226fc6b30241 0x2447f44ef863e 0x14264b685008a0b) (w 0x45c1bc83170055 0x2aec1a485c70212 0x45c20b402b8ade 0xd24320846308d2)) (q (w 0x386220bc65d0bf6 0x1674412451d8812 0x132c4d68a7a8a73 0x188403d454982d6) (w 0xbfc06d807b814e 0x19044da40a78332 0x122c2d08a4c8a97 0x1d143fd8a4b0162))) (q (q (w 0x19c420589f915fe 0xaa405240b1858e 0x1ea2a8c2c70a9b 0x13c203dc2ff0332) (w 0x32122aac5df069e 0x8e4029837b0c0a 0x8e629189db0b8a 0x2c0420f806b0489)) (q (w 0xc0b8849b0e0e 0x38c14b424587de 0x193466240e384ee 0x9406886ec8aaf) (w 0x44a2adcb571476 0x290c3f781b912ae 0x632089c6711496 0x2a94144818d8096)))) (q (q (q (w 0x9ac39c8aff12a2 0x126416681cc8abf 0x1ab43998950839b 0x118c23484bd01de) (w 0x157e2af88088b0f 0x9ac14e818d0535 0x3bc0dc846c831b 0x15c2236c951154a)) (q (w 0x298c11c45a58212 0x158c291865d00be 0x20c150405f8ba6 0x23ca041c003053a) (w 0x1aec166876b0ba6 0xaac43785ed04aa 0x9ac6ee45a98d06 0x90c3c885b08b67))) (q (q (w 0x1cec4c187c703d6 0x1aa4238839b078a 0x292c0f5c687125a 0x9ac2d987fb1012) (w 0xc2a082a9014a 0x19c4155886f11ee 0x2921cdc2cd0b52 0x15321e2c2a9058a)) (q (w 0x16a6077847192a2 0x13bc6c285c31979 0x16a41a78829148a 0x197415480a508da) (w 0x13ac356446d8ac6 0xaa43c344eb8372 0x12f42758aa48b53 0x238c154846d014a))))))))) (q (q (q (q (q (q (q (q (w 0x197429185630b52 0xb743a189571272 0xf1402b88fb04aa 0x1f842a6446d90de) (w 0x1d144fc846d11e6 0x23ec12a83c505ba 0xe6c282886f00ae 0x14421cdc00b0556)) (q (w 0x18f400684b3045a 0x29142328467069e 0x1cc473288dc845b 0x3bc0848951057a) (w 0x2e2a116c26b045a 0xb1428d87910812 0x1fa438243c58966 0x23b4270822c88db))) (q (q (w 0x12c460488dd0046 0x9ac1e2846d0956 0xb1451c422d920a 0x24140cc822d02c2) (w 0x235a116c26b10f2 0x349c43543c59a4e 0x1d144fc83c504da 0x46442e86c505c6)) (q (w 0x9b6135816102f6 0xadc41285471c31 0x28ec26f885d02ca 0x10d406d85af04fe) (w 0x11b6162826b0d66 0x13ae25889850a35 0x2a8a2d4c46d10d5 0x95413587cf072a)))) (q (q (q (w 0xe543e788d6872b 0x9b427585a904aa 0xaa44488649045a 0x5413585d300ae) (w 0x8b6341865d0d66 0x4c00b869106e5 0x9b625984b1001a 0x20245258bdb03d5)) (q (w 0xc33885b30ff6 0x15040f5c2c704d6 0x2c1cd822d0a0a 0x129408943958556) (w 0x1dc44c6862d10d6 0xe5443c85690d6e 0x141432e826b058e 0xaac005839b045a))) (q (q (w 0xe562d28a448227 0xb9a089c1130a99 0x6fc53c456984aa 0x24b43548aa50baa) (w 0x2e42c8893913f2 0x1d0c3a287fb1012 0x208c2d98d2308ba 0x9ac338800304aa)) (q (w 0x174a05cc2c7026e 0xb1c5ee8871026a 0x117628282a9014a 0x2a941428e2b0e11) (w 0x1ce457f895712a2 0x2e422e87fb0fde 0x29413582c7026e 0xc2a086710552))))) (q (q (q (q (w 0xe6c11685050226 0x13aa089c2ab0016 0xbc2116c6c50232 0x155c67080e107ae) (w 0x2912142c4270bea 0x11a21cac3950206 0xd246a58641022e 0x2f8208bc65d0bf6)) (q (w 0x3bc4c0439b820e 0x13ae00683ba88bb 0x1cbc38680c105e1 0x155c2fa84a3064a) (w 0x192c155865d084e 0x44a060c5630a46 0x5d403844a38ea2 0x263430186ba80e3))) (q (q (w 0x19743c985370646 0x158c291864b09ea 0x2e122c8c1131986 0x1a0c0f545a596e2) (w 0x152e2a585fa83d7 0x20d22d4c07511ad 0x6e407789db0bca 0x1aa430f829b053a)) (q (w 0x1f440b0873912ae 0xf546c081f70fba 0x173c089825518f2 0x13140ae88c483ef) (w 0x179400381611412 0x148c2b1884d18de 0x31e40fb88c9105a 0xaac005865d04aa)))) (q (q (q (w 0xf541ec85cf0226 0x28241cd8b4483ef 0x17940b0817510ba 0x148c42685cf0226) (w 0x21c42b183d50cba 0x5ac3bc45b18556 0x21a41f785b1104a 0x173c08982ab03ee)) (q (w 0x1d4c10c8b2083ef 0x16c61208b8b015e 0x2824262839b11d9 0x31e441c85e502c2) (w 0x31bc02980070b62 0x148c2b189db109a 0x7dc4918879120a 0x177c1ee83d5079e))) (q (q (w 0x128c155865d0b9e 0x16a2029c3810226 0x152441a41f78046 0x7dc472834f0736) (w 0x15c482825507de 0x330c48488711192 0x44c25182ab00a6 0x23241f78b4280a7)) (q (w 0x21c402b890504aa 0xaac25189090226 0xa121eec11302e2 0x23941ee88d7096a) (w 0xaac4848bab03ee 0xf7602984a30016 0x109c34a83af0321 0x13d4060870d0a6a)))))) (q (q (q (q (q (w 0x158c291800b0226 0x15c26a40c18ba6 0x236c47085c30323 0x128c15582a90182) (w 0x158c291864b00a6 0x30608983dd1986 0x1d340388ddf1025 0x293c40483a1105e)) (q (w 0x16bc2e18d83197a 0x173c25183f511a6 0x158c12381131986 0x197402982ab0a46) (w 0xaa429244d58bde 0x91c003801309aa 0x14c155865d0182 0x3061ee85630a46))) (q (q (w 0x148c32582a90321 0x2bb442041918ac6 0xea4154864b15ae 0xfd41b985c3197a) (w 0x148c02984a30556 0x44c1ee8cc30ac6 0x6421d4c0c1086a 0x52c2af44d58b86)) (q (w 0x291425e82d50d5a 0xc7c29b815f031e 0x135435d81490c06 0x128c00584f50556) (w 0x330c2e785230c96 0x2942e984530226 0x38420a4c5630552 0xea4154814909d6)))) (q (q (q (w 0x148c2b180c1086a 0x128c155805307ba 0x3844239837280a7 0x9e43ad86ba8183) (w 0x174c11c83d50182 0x192c2918cc30a1a 0x44c27a82ab0cba 0x2eaa060c56f0946)) (q (w 0x13c432083451452 0x2b142e781b917ee 0x235c0b882c51412 0x2940898023098a) (w 0x242402b890504aa 0xaa406088710946 0x52615580530ade 0x19046e7827108c5))) (q (q (w 0x17ec1a48117082e 0x242402b814911ca 0x14c2b782a90182 0x44c27a82ab0cba) (w 0x2b4c46440538946 0x25243d080ef0a96 0x132c53d87430e96 0x44c0fd883502d6)) (q (w 0x15c482825500a6 0xaac43884a31212 0x173c0dc86f48183 0x3845048ac50716) (w 0xc5c2258171058a 0x10a440b84ad014a 0x7dc46b856f0552 0x3044728023098a))))) (q (q (q (q (w 0x192402b890504aa 0xaac005890910e2 0x30602981130946 0x10a4239841d1515) (w 0x45e3258385062a 0x13b45238b8b02a1 0x9ec062828f097a 0x173c27a8cd9143e)) (q (w 0x1a5433e80cb0b5e 0x192c4bf83890322 0xfd402b805f03f2 0x148c2b182a9022e) (w 0xaac251865d00a6 0x17e08980c11986 0xbd43c4818f16ad 0x294135805f0862))) (q (q (w 0x25fc11c82a9069a 0x192c02982ab0016 0x30466185630a46 0x9ec66c405f8226) (w 0xeec2f4842903f2 0xe141c480570cfa 0x2082065c5630a46 0x1d3441e8ddf00e2)) (q (w 0x18144f68809149e 0x21f435d85911b06 0x174c15480cb11e2 0x173c1c284a309ea) (w 0x1c00781131986 0x148c2b1805f048e 0xaac02983890182 0x13f413d400f8cba)))) (q (q (q (w 0x17a434a81f9050a 0x197402b81910b1e 0x14c1c283890016 0x44c66185230c96) (w 0x158c15482ab0a1a 0x17e060800f0ba6 0xfc606811d0645 0x1aec3018537197a)) (q (w 0x10b42e9832500be 0x158c661800f0a1a 0xe14060864b0a46 0x13d4155865d00a6) (w 0x44a007c00b0226 0x2940cc826b16ae 0x14e43e800f02c6 0x21aa02fc4a30556))) (q (q (w 0x1532038c86905fe 0x21e446688dd014e 0x17c02b800f0556 0x44c2c6854c814f) (w 0x11a2060c00f014e 0x106419587a51092 0x1c1c58885070c4a 0x30443581710936)) (q (w 0x3c155865d07de 0x1532060c113014e 0x21a412a800f08aa 0x30408980a70556) (w 0x29c135854c814f 0x90405788ac814f 0xf6c4a48743154e 0x89c07784bd079a))))))) (q (q (q (q (q (q (w 0x312c019834f1302 0x17cc61f8039095a 0x29c2138487050a 0xaac00581130cba) (w 0x15c324800f0a4e 0xfac6f340c180be 0x1ffc30d86010a56 0x1f5c4f886ab1802)) (q (w 0x175c2ea8957126a 0x1d0c3a287490b26 0x95400182e31412 0x2c5208bc1710197) (w 0x15c208ec3ef02e2 0x109c07380e107ae 0x17c02b80c1014e 0x234c17f8244814f))) (q (q (w 0x32c26288c511d2 0xaac05385af02e2 0x306089805f001e 0x17c02b802311ba) (w 0x52406088ec8293 0x306053805f00ae 0x21b447680010a99 0x15c05380c100ea)) (q (w 0x149c155811300be 0x44764057801e 0x1634089400190da 0x29e15480a5001e) (w 0x255c3648c010aa5 0x67406887430096 0xb7c4158d41033e 0x5c41628b5701f2)))) (q (q (q (w 0x44c00180a710ea 0xaa4052826b0556 0x2d8443c40a7801e 0xaac08984c5014e) (w 0xaa4052826b03ce 0x29e007865d00ae 0x42a5802b0849 0x79c15480a5014e)) (q (w 0x193400781130556 0xaac02980570cba 0x41c29c40018946 0x408985af0a96) (w 0x2d8402f80570556 0x1534007826b0226 0x3e1188c728003 0x100c1fb8bd90a5d))) (q (q (w 0x14e00689988057 0x15e0718b191921 0x1db202fc2cd10f9 0x2d7a053c0170026) (w 0x3062508305074e 0x762029c01300a5 0x12d405341139346 0x100c0534149895a)) (q (w 0x4de163813682a3 0x2054525813f050d 0x215a0afc2cd04d6 0x36920c8ccb91452) (w 0x76655f87ef12ae 0x7e632486b30cd9 0x8c60538bd90505 0x8e649e8491157d))))) (q (q (q (q (w 0x1f5c37d878b021d 0x1c8c3948a1512ae 0x1eca087c51f0ba2 0x1c3cb42458382) (w 0x326416182a90fc6 0x22a418a857b0002 0x9c632f8a48848f 0x112a13dca6d10f1)) (q (w 0x19f42568653007a 0x202439c8470807b 0x17440838825178a 0x1ac4359887910de) (w 0x3bc000887310fa 0x2f146008e728507 0x219426583bd13e2 0x3862142c00110e6))) (q (q (w 0x48428c836b0796 0x1a0c141811508c2 0x21bc0b58284851f 0x1ce43d08809051e) (w 0x2094135829d0e6e 0x1a0c0778107002a 0xa3e6708520850b 0x18bc154c70d088d)) (q (w 0xc8e6f0835a863f 0xc9632f842702a5 0xd36256838508b5 0x189a1b5c3430735) (w 0x35b400743a78686 0x169c102852a801f 0x51618a8144840b 0x124c3ac83b70679)))) (q (q (q (w 0x2afc102887d03da 0x3aa19ec48b10ea 0x15ec688837900a2 0x8ec19e8871062a) (w 0xa840278543038a 0x1f4405288090e72 0x1e3c4fa87ef0f56 0x114c1ae89490b0e)) (q (w 0x3bc11384bd084e 0x21cc2e8865f197e 0x13e195887b0002 0x13c075c9750149) (w 0x197c43985d10b0e 0x109c195887b0002 0x1a0c02f8d12809f 0x17c0b28b368477))) (q (q (w 0x109c43d83c10916 0x205219ec8250d06 0xcf44ec83a982ca 0xcf6412843510ea) (w 0x17a1ddc1650475 0x443943c18d06 0xf5643c86b90ba2 0x295c70c84b31ced)) (q (w 0xfae270885287bb 0x28f20c0c4070301 0xa9c067887d058e 0xfd60b8864d084e) (w 0x21ac24c8171166d 0x153443e82c707ea 0x127c3698a3687eb 0x108c4364417858e)))))) (q (q (q (q (q (w 0xfd443e854d02e2 0x1d340b8835487eb 0x33c43e8b2b0f0a 0x27640b8841686ab) (w 0xd56067887d06aa 0x386427383c31049 0x219c6ab81091302 0x105e43589d9084e)) (q (w 0x10760fd836b1c31 0x197c20b81710475 0xfd443e835510da 0x386445b8be08477) (w 0x15321aac83f0fe2 0xfd420e88250786 0x1544584441790fa 0x21a417d877f0f36))) (q (q (w 0x85220bc87d082e 0x19cc60f421582ea 0x17c1528a930d1e 0x268c49e8af5040e) (w 0x347c3d2879b0e9a 0x148410a880b07e2 0x13a44c083510832 0x41c70c8cb1076e)) (q (w 0x443a886503f6 0x105c43e84990cbe 0x21a41fa823b02e2 0x81c1858824840f) (w 0x81e435887d0932 0x1aa2152c4990615 0x1c7c54e81c505c2 0x132459b837f0596)))) (q (q (q (w 0xb0433889870602 0x21d4432835501de 0x5c432f800110e6 0xa9441242c18932) (w 0x5c420b82070582 0x81e43e83f510d6 0x11e4152c4e91c31 0xc2c41283d30583)) (q (w 0xfd427a800110fa 0x8ec10385f50916 0x22dc062839685c3 0x27ac65982270a42) (w 0x316326865f107e 0x29429082bb00ad 0xdec1e18051166e 0x20944c0823f07b2))) (q (q (w 0x11e41608e19116e 0x76443c8581018a 0x344418b887118e2 0x20c42fa848b05c2) (w 0x5c4103864d084e 0x21cc43e883f0cbe 0x8ec1fa84f50002 0x31613b80a480af)) (q (w 0x3122103c2c7166d 0x15c652817100be 0x195c0b9423b90fa 0x8fe07382e482e7) (w 0x29213bc1091575 0xa5c05240e981d2 0x37e06f80a4852f 0x292072c0e50149))))) (q (q (q (q (w 0xa5405242938526 0xb0632780a4852b 0x292170c65b0149 0x9d405242e58cb2) (w 0xb4616880a484eb 0x2920d4c1a90149 0x9f415641b18362 0x6ce13e81b2855b)) (q (w 0x292148c2910149 0x2dd4052430192de 0xe5e5bc80a486ab 0x2921e1ca8d0149) (w 0x301405243d39156 0xfd62ac80a487e3 0x29220bc9650149 0x33405244199a6a))) (q (q (w 0x107667f80a4819b 0x2112212c6cf0149 0x319c052443184fa 0x116e3ed80a488ab) (w 0x3632076c27d01d9 0x9f405d446184fa 0x11c639e80a48177 0x292239c27d0f0d)) (q (w 0x2cec05244918dfa 0x84e10980a48933 0x292250c27d0f71 0x9f46fa44a38eca) (w 0x6260c480a489ab 0x2920d6c1ad0149 0x114052417f82fe 0x58e0b180a4808b)))) (q (q (q (w 0x2920f2c27d03c9 0x10f405240e381c6 0x1be03780a4887b 0x2362052c27d0289) (w 0x9a20a2c8df0002 0x239a134c51f0ba2 0x2eca13ec1450046 0xfdc0a844eb8fe6)) (q (w 0xfde23e813082a3 0x237c21386570551 0xe04344848b094a 0x2f744838671070a) (w 0xe164968801127a 0x28fa276ca151785 0x1a32278c49f127e 0x14f227ecbf9145e))) (q (q (w 0x112432080e709aa 0x39c39244d5888e 0x364c52481508a1b 0x149632680868a43) (w 0x75e0eb85ed014d 0x137442a83931221 0x213c488452f9ada 0x75a29ac427064a)) (q (w 0x24420ebc5350a5e 0x109c0eb830f0886 0xddc02885708887 0x2aec1a48521017a) (w 0x2714314844310b6 0x75c201830f0876 0x31fc65f4051884e 0x2c17940bd8696)))))))) (q (q (q (q (q (q (w 0xe0a0ebcd9101c2 0x2f46c880e10016 0xc3c21389c50c52 0x4a05ec43b0806) (w 0x100e1a5846b1702 0x161429281110b11 0x75c2b882f1197e 0x15044078427003e)) (q (w 0x2c0708d91017a 0x424201405180a2 0x144314844705e2 0x109c6c880e10016) (w 0x2c1784051817a 0x7c22483170223 0x109c028844b0c52 0x30c244401f817a))) (q (q (w 0x7c00b84dd1052 0x112c314862b02a6 0x7e21380bd00a2 0x12a400b810308d5) (w 0x1f9a028c01f095e 0x1f5c1348c1b040a 0x1fdc50a89570f5e 0x2afc2f887ef0fea)) (q (w 0x2f633885d10a3e 0x285c1bb8d650c2d 0x249405e8907062a 0xd7422989191242) (w 0x2f61db800b084e 0x11141bb8d65099d 0x213c05e89108187 0x54445b832509c2)))) (q (q (q (w 0x122c213800b014e 0x7c25784a90962 0x30c4b18386817b 0x2c1a182fd084e) (w 0x14400f84e106a2 0x149436c80bd0816 0x21aa00fc01f017a 0x14646f82ab126e)) (q (w 0x2f605d857503f1 0xaac05e805111ad 0x14646f854d11be 0x285414d86231785) (w 0x21e16080868187 0x1212014c0230051 0x45423241d78572 0x9a63888028840b))) (q (q (w 0x11d2160c19906dd 0xa7a178c9f91346 0x146a0dfc1bf01ee 0x47a14fca5717e6) (w 0x1e6217ec0770212 0x71c2ad431784d6 0x6ca192c82b1a82 0x1b5c64c803b0436)) (q (w 0xee31a86371cd6 0x1adc47881ff11c5 0x19b400088e70d62 0x7fc436434390da) (w 0x10ee12a8da08807 0x100c473800111dd 0x57e49e815e8807 0x1ec40f080211551))))) (q (q (q (q (w 0x1f843948545165a 0x21b444e81c1058a 0xaac472800111ce 0x86477854d11de) (w 0x78630f8b591235 0x1ef448d44438032 0x2a942e887350032 0x70405e88ed088b)) (q (w 0x2f600088e710da 0x20ac542848b1265 0x23c416386711486 0x7042a6826b017a) (w 0x2f6436800111ce 0x174400cc1c10031 0x23c44b988ec88d7 0x21b405e86b30d6e))) (q (q (w 0x23bc010800111ce 0x30fa010c8ef0556 0xaac47740bd8856 0x11d60b384f08857) (w 0xc22244c1c114b9 0x9ac6c58aa9004e 0x15d405d8342804f 0x2cb43de802711ca)) (q (w 0x1cd447689f9126a 0x70455284450e62 0x21b4477800111ce 0x23c20a6c14d0856) (w 0x84471814d0806 0x536477854d0856 0x1021a1c6990b95 0x1060d7853d0442)))) (q (q (q (w 0xab20d7c1c114b5 0x88618a837d0af6 0x2c45482c314ce 0x12441a182968807) (w 0x34bc02084030362 0xe041a3861705e6 0xddc32086450cae 0x2c161837d0aee)) (q (w 0x912020c3151152 0x244443d89210ee6 0x58c29e8161031e 0x3a425a83af023e) (w 0x299c32086570832 0x10a402985770af6 0x109c020835b00ba 0xc541bb837d0aca))) (q (q (w 0x106454800b0586 0x10400582c30441 0x13aa020ca671152 0xe8c25c422182e2) (w 0x127c1678220848b 0x249447e89210443 0x2942bd857710f6 0xac1228d2f019e)) (q (w 0x2c45484290082 0x30f41d285ca814b 0x2a0415589a7034e 0x10a432083150cae) (w 0x32052c0a50082 0x127c36941a78796 0x123c3ea42cf859e 0xe941e580528687)))))) (q (q (q (w 0x195c2bf89a706f2 0xb0c2148641062a 0xd6e02088a90016 0xde42188279034d) (w 0x135416941a78c82 0x195c0298149074a 0x1a8a13cc4290c7a 0x17fa169c65709aa)) (q (w 0x95c2e884c518ca 0x2484488881f02de 0x5be0a6887b11fa 0x18f416983a58916) (w 0x17446c142d3884e 0x95c30087d112ae 0x23f44908911103e 0xb4c2d0814d10f6))) (q (q (w 0x15dc2b2827907f6 0xc5405281a70af6 0xac1f082c3084e 0x22a4214800b0082) (w 0xf841d240a586b6 0xfec1e583790aca 0xe8c123805307f2 0xd6c052841901d2)) (w 0x109c16180410056 0x22a418a800b0852 0x57 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,67),(2,767548818697252899169624965124),(4,138555177050236),(5,163),(6,119860593524869),(7,70126220946838673094656133),(8,1139543212379906212),(9,119860593524871),(10,16711122996),(11,119860593524883),(12,67077592113193),(15,123709488275657),(16,15101247574),(17,16979255381),(19,886472673890805450350734516265),(20,8322211925),(21,125908377297097),(22,7674638256168252850309),(26,62870636594532526574338181),(29,616568799293801271878344835125),(30,626464763342024317485643481222),(34,596759038729724023150615363636),(36,10551960966121102983175),(38,56631157473327),(39,64987622022577610071531560),(40,9335137992516515455060),(43,9298280527665604337704),(45,62129320009769),(47,138549739888680),(48,64987179143083960426365063),(49,184668477590741000),(55,1085494519158644788),(56,7822320299544079278120),(58,9335079439123485098071),(61,3726625148993387438100),(65,11437458731452430729220),(67,9187564039927041171508),(68,47189744013587044282383003897085198353),(69,9445854497302610878665),(72,112162870763652),(73,8560329699926614810769),(75,539804728798110070748749037703),(76,72845455396146612939251857),(78,123708950962311),(79,9445872500154771439775),(81,549707643026093256057979797638),(83,131956026753228),(84,187473645322278),(88,765124324423195948504941830197),(92,68727060471849),(93,76473745681695617137836085),(94,73752887671166672938623108),(95,604182749366145644165545992325),(96,37783433377473435775156301),(97,15238406777398121275430),(98,12013690932),(99,60480052568105),(100,495449291633590304),(101,4169419077553345601568),(102,118207835955252),(111,10000425012),(113,9002970478055991173172),(114,10000310324),(116,14295408692),(117,120960574963764),(118,116558232870965),(121,512560070679870683213390626860),(124,423371353878691860),(125,1031448024424554697),(135,6267544374017579360925579597119554),(136,108311694327940),(137,1032474032692810695355735900166),(139,508962289740398633),(141,1153045214430625941),(142,4169401056556357287956),(144,1153060607929049303),(146,1085494519158989007),(147,188573156950054),(148,968376734893375635),(149,14094924823110485860390),(150,2292174759634386196329218773106720),(151,8389304373),(154,141304157642848),(155,68727060471828),(157,11474338740140002156585),(158,21475229717),(160,1026937276964839565),(162,14227914836),(163,229252201406490),(164,1139542661952872654),(166,1753174),(168,1080987620258488521),(169,9076811512392852299977),(171,9187509983536231809157),(173,27716730931),(174,8523395679379462021252),(175,1878170377793650741),(177,16912449588),(183,5030631862445970980719758221738064),(185,72846304058987637320040653),(191,123709756710964),(192,1139543211977195725),(193,9445872500154369015956),(194,216060880781411),(195,8302034753246612160657),(196,76473007717344430653481012),(197,31133418937801602228584480),(198,11437368682000677060629),(200,5192923331761572848956760110285001),(203,16912449632),(208,10773132750418941878293),(209,62129319952425),(210,32988905898016),(212,125905424130100),(213,76473118411317473239965865),(214,9335083923479846879284),(215,463903750525100064),(216,125905155432500),(217,774711505958502453),(218,1153045214095073481),(219,1026915284316102788),(222,1108007568553976006),(223,1396143375027265543),(225,69823915677937124003561619),(228,1139543211977121952),(229,26390829465622),(230,68725987008597),(231,95668787273862),(232,126455515512999),(234,1035942826683719814),(235,8855477612803018834121),(236,563012082741321820),(240,67627347927078),(242,9150305718973622263861),(243,1139547611433148617),(244,122060220711071),(245,563011532918005801),(246,1769972931565568044),(248,9445746392767196111008),(250,13208377720165559361609),(251,9335079431974511476823),(252,1139547611433074913),(253,136903896260767),(254,13134568225872584286281),(255,563006584780136489),(256,102266259734690),(257,9076811512392852299911),(258,122060220711073),(259,68725651185696),(263,463924093772177449),(264,77380587593335930254500013),(265,77380587593326032367927348),(266,716154814057291909),(267,141304157642910),(270,69288159443514898147943011749539758086),(271,1657386792661942313),(272,4612194978515151822868),(275,1121518367436087494),(277,14905469169393964777511),(278,633901773859764864021004198088),(280,594281344856536910495453610119),(282,1117016417277452433),(284,567611759503734255396903468784800263159852),(285,1135044006570106920),(286,61146779990768680132836224800051904558),(287,123709353992325),(290,1135030266232520913),(294,9335137994714801275044),(295,227056735281222),(302,1085469776657268881),(304,1121528813736173783),(307,136350045757525),(308,5839167541),(310,9335065932723857768561),(312,1121520016971980998),(314,12550823988),(315,1040449725718405255),(317,72543777181395993028534312),(318,1139537163924963430),(319,32988905996308),(320,38094624027329168798692464821819042187176074395720),(321,77682671357154920827420712),(322,76473745537557335224016936),(325,968384431474770065),(326,1607818055877165076),(327,616560638343457005195165220904),(328,12684927028),(329,12684795956),(330,11074183220),(331,9002857882567748780084),(332,20804984885),(335,633901773822875877823273894048),(337,138554371768461),(338,67405658192317795200655400),(339,1098995421161300116),(340,73752924596189917716562126),(342,16644374581),(343,1108009218089869447),(344,609136020496080754006604038278),(346,68726724976688),(347,9445746393866841620625),(348,8855513641600037798089),(350,9335133488917090312326),(352,126034243351505880654192681),(353,950370033166598281),(359,1878069770600226836),(360,139100906020916),(362,123160269267102),(363,8191138083033805144206),(364,47832312840223),(368,16443416628),(370,16443547700),(371,8389304368),(372,5111771407403501709985382783303876),(373,67076719607839),(374,812187196989031197201966637124),(375,1639378441399312433),(376,15384998935372755279892),(377,896305396087570564),(378,950348591616016516),(379,124804368744580),(382,968384431541878919),(384,16442687540),(385,1585320401323024457),(388,108209781791927237704228868),(389,68725987049503),(390,812186592452325402544458235908),(393,8301958181607116439685),(395,3557031958),(398,1445708812538994720),(399,4949474987839121380730244731043880),(401,569519521350397852855865434266),(402,2089328375538083779617272285626398),(403,1098995421160743045),(404,1026937276964839556),(406,1040453574143393942),(407,12986944728737727979552),(409,3800421132488621236246),(411,3800484190580187242537),(412,24763662384),(413,463918595878305799),(414,7933059310785318068264),(415,8389402711),(416,12027736550504854511622),(417,262472608211071987804788867116),(422,77380587606847829990662357),(424,122060220784775),(426,117112082825268),(427,1035941177416278150),(428,1035945575462789254),(431,15905955972),(432,68914158770858310895050793),(433,55531847196713),(436,9445746396066267529375),(437,118211393167519),(439,15385039471619370197028),(441,9335034403677772824780),(447,15053020595190753755202),(449,923326993851793540),(450,74961333839365354610737212),(451,932334193106534532),(453,986377388634980484),(454,563009333223620625),(456,1108009218089869462),(457,9187478468785342161058),(458,8855477608954727776388),(459,118211795779636),(461,118211393142943),(462,1032519373351505834276999733268),(463,126034501605920164077404172),(467,968387732828618887),(468,68726590709791),(473,126457260597391),(476,76473450493253093336817872),(477,756673462579560479),(478,53330340913183),(480,92367365840936),(481,1139514621251829812),(482,11364221286675068133426),(484,508963389050642505),(488,46732801343520),(489,8117526748222268145716),(490,9482761492945477427240),(491,127008023134343),(494,5192923329040788679467099902705704),(495,72846562295392469364818062),(501,9187564039927376830671),(502,106389051217826614702506001),(504,134698496589876),(506,1026937826451808308),(507,121508518412443),(514,8892375591354986168456),(521,1080990360110800937),(523,959382182840803380),(526,1139534415213010996),(528,2693494873281641316369),(529,563003285574164512),(530,7748326147773932134452),(533,14362681430),(537,1116972981668618372),(539,1391681012522197045),(541,13577312601639481843753),(542,1013427027905683508),(545,7382818854),(546,62129319616550),(548,120960574849172),(550,8892371093253386739845),(551,13134536697924534214661),(552,9445872506202152935572),(554,968391031362986036),(555,77380144799410672321093833),(556,1589824000480477237),(557,120960709206068),(558,1108003719927685143),(559,175924612161553),(560,12685008949),(562,122060220711062),(565,67077793439785),(566,5132066191871712916605280316727336),(568,8560320698774203703348),(569,1139537705760907317),(570,4612122919273658490911),(571,508963389520461894),(573,116561655931021),(575,74357203016031898994720918),(578,1071983720276877513),(579,1098996520874180756),(580,56628405936160),(582,1085494517279514710),(584,8707894651364685422644),(585,9335047913926496157736),(586,309517049787010576661472133124),(587,1085493418036633764),(588,9445872508950931791924),(592,616566985794377865345715175477),(593,990909030104334388),(603,138555176222760),(607,193520556802079),(609,633901773896662832674883518516),(623,1139547610023682263),(630,1860043277530087465),(631,1031444175261311109),(633,508960090515644464),(635,9150634525732254580777),(636,463926290983329833),(638,2535568626638510956890274725855252),(639,37480832969673354212917292),(642,138555176222816),(644,495449291633688608),(646,125908847075461),(651,5704687648),(654,68010121075104611535298600),(662,53332622835765),(664,1153054010859290769),(665,73753072138612911082086548),(671,1085494517682479270),(675,9445746393866707402911),(678,2039860),(679,21476155452),(682,8892375605649576943782),(683,1121517267924459716),(686,1878056575655616589),(691,9445746396066402181280),(692,68727060733993),(696,131951194325124),(702,8781690632659889864870),(705,123709488152735),(710,508962289740062761),(714,8486011239493997764656),(716,51680603537428),(717,1098995421161267333),(718,6509994015),(719,1139547059999383758),(722,74357498236005668173193351),(725,309519165997544756919495245870),(726,65804249997893968256935446047940362281),(727,1139528367697362984),(729,238048294379561),(730,307042076661112988414421516332),(735,76171182036763894597722162),(739,127008023060627),(740,626467786025548770678129852580),(750,13503521126143398363182),(755,139104865665236),(757,131407076245678),(762,1121517267924459668),(766,8486484173537817460935),(771,169330495422517),(776,68727060881461),(791,8302030245798761267240),(792,1153060608666992819),(810,555404300915976843947222932127814867558466),(817,175930249388049),(818,69822882403525879189782660),(821,626471413245770012429454573768),(826,76171440408285519812329668),(829,222108462850094),(832,21542658079),(837,9335137994716479037604),(841,20670226485),(848,1153060608667254972),(851,107605761594955099728412677),(855,33854018585804027250196524),(862,30527885972708529082277920),(865,1787965337157812228),(866,9335174029560744943764),(867,126033025614159698469126149),(868,1823994134176776196),(869,3318039),(870,1842008532686258180),(872,5704687664),(874,1445681871416770596),(875,9187541525778134745284),(876,1117016417478811854),(877,8389361712),(878,562997787881865236),(879,1860055372158091323),(881,1013431976714641553),(882,1153060609405583580),(883,138003139313814),(885,3186967),(886,25994340227052891329839108),(887,9335174023513430990996),(888,3514653),(889,1153045213624926303),(891,16980549716),(892,3383583),(895,135254360244371),(897,1153058410315161801),(902,1031444175731146949),(903,3481929),(906,1396237944705564795),(908,307042983687519092713074475052),(909,1783483730447679532),(910,1819512527466643500),(911,1842030525603495980),(912,9187509990133503131796),(915,77380587629366377950445736),(918,563012083211083824),(924,3547447),(925,14942340130748496445506),(927,9335137994716411928752),(928,9076883578784056991945),(934,3547457),(935,53332152852502),(936,1024097),(941,9003096602489420095689),(942,3318087),(947,8302025743298712567953),(949,563012082606768176),(951,1026900988382969956),(954,954843394345042004),(955,1134987379439861884),(957,1031441426817859781),(958,9003096605238333579428),(959,12986944723789791436832),(961,1720442135448969310),(966,1008924524165496928),(976,3514721),(977,1035908187637710950),(980,9445872508950864896200),(982,15385071001765033975876),(984,3481957),(986,486445391383273513),(987,27649646652),(990,3481959),(1003,3481969),(1004,1085494518890438791),(1008,1387164214594281513),(1012,1153045214430617760),(1013,136354073264332),(1014,1085493419378811013),(1016,1108005919286091926),(1020,15790975927630359339028),(1031,1031445275377049801),(1032,56630687973383),(1034,68726590709792),(1036,3800421132487279058966),(1041,1441220607819030569),(1044,1108007568822427798),(1045,32988704587808),(1061,131406069620886),(1064,9445818456958840709280),(1068,69219231389185426411004063),(1070,92368641335345),(1075,959359089606967336),(1083,1540287703517159497),(1107,9445818456959444811983),(1108,125908377215123),(1113,1139547611097391305),(1115,8043748802220925706402),(1116,1031448024021835924),(1118,136349240836228),(1141,68727060865072),(1153,8389361681),(1158,13134536697925339521029),(1167,309521885785499995704404811836),(1171,21475328031),(1174,25636610142),(1177,1153045214429700129),(1178,3416421),(1179,56631627259945),(1180,3383607),(1182,3416445),(1184,8389378140),(1185,210014909112423),(1191,1860048775423967273),(1193,170430141210655),(1195,3383679),(1199,3800484189479333339156),(1203,68725315518495),(1204,4612194984565821636688),(1211,21542846558),(1213,9445746393866908729503),(1214,1153045214430683343),(1216,1108003719927685270),(1219,53332421550112),(1220,25703186464),(1221,1139547611097530583),(1222,1153058410315186389),(1224,426024),(1225,1013397337400311944),(1226,27716960350),(1227,67076518019104),(1229,15348127970173423058976),(1231,2548021),(1233,3416405),(1234,1153045213558153375),(1237,436899746758918176),(1242,1040449725517078678),(1244,14094852772111974023247),(1245,3449173),(1247,9335174021313602404500),(1248,7933005284632488460420),(1251,25636610158),(1252,999917328266420359),(1255,2629943),(1256,2213848006016092078100),(1264,136349441753140),(1265,77380587629366377950486741),(1266,262470492037476332793191841836),(1267,16980549684),(1269,1121518367436087446),(1272,25636380763),(1274,210014305050718),(1275,1044947826982305928),(1276,3416373),(1277,9445872508950931939516),(1279,175924880678944),(1280,1819630178432000032),(1281,1585320400316342304),(1283,9076766473647195152519),(1285,29319845709414273399390228),(1286,3514709),(1287,175925014896672),(1288,1031448024156020871),(1290,3383655),(1291,1031441426750709908),(1294,25636356147),(1297,68010121075103512023670824),(1298,77380144830929271837294767),(1300,1139527817807634633),(1301,604181237950562666751932489876),(1302,69519433242808384733388840),(1306,515045625780947561594479698065),(1309,270245118056071188),(1310,32988905865236),(1313,563000534983131174),(1314,8523395679379461947524),(1315,905310946343420049),(1317,208915598639164),(1319,712735),(1322,999917328669073543),(1323,9445818456958974943392),(1324,136903425425460),(1327,170434436153382),(1328,3121473),(1332,1787976885251268612),(1335,1860096054021251154),(1339,62569327548896197049720968),(1341,175928370397215),(1342,3449161),(1343,2892105),(1346,67076517937190),(1347,633901772974222054443910946856),(1351,3449129),(1354,169328817643556),(1357,117658348167263),(1358,33551491928950896100589612),(1359,23689838630),(1362,20804182054),(1363,21475631152),(1364,13134545706772720951337),(1365,549492487162134560),(1366,20804427814),(1369,3514711),(1372,1117016417612955807),(1374,562997787882020937),(1376,1531278304836354068),(1378,51681073348640),(1383,1657386791655301168),(1389,436900847075950624),(1390,1531274456545656883),(1395,68723033817120),(1404,210015110225951),(1405,15385147574503101579341),(1406,1612350795918647366),(1407,3547445),(1409,1013431976714698897),(1422,21475270687),(1423,1878051627853185044),(1425,1044949476249747591),(1426,27716673567),(1428,1860048775423909961),(1430,3481897),(1435,68725651243040),(1436,1098995421160382485),(1442,963862685744357416),(1451,53329871126564),(1453,77380144848956864553672879),(1459,1098999269653364869),(1461,9445872513900143747260),(1463,1531305795311542354),(1467,1121528814003601508),(1473,208915598884949),(1476,4169428083101051199520),(1477,131951059410985),(1492,1153058409375523029),(1497,1441214007192395808),(1501,20804460563),(1502,193520556793888),(1505,1612345298024710185),(1506,210014103674911),(1507,7674777890300112208007),(1508,8560329692229227577479),(1509,1117015317564457119),(1510,74962477582580656228262038),(1511,108208011408954305232642149),(1512,20804755494),(1515,3579091739247529689110),(1516,1013429776953188487),(1521,9150553446643297149060),(1522,1720550987703746607),(1523,1153045214430625887),(1526,20804231206),(1529,1139547060267884750),(1536,25636356155),(1543,1333088032240345093),(1545,67103426489691418181910670),(1547,118207567093831),(1548,70126110207819738898407560),(1549,25636487227),(1552,1819512527466668073),(1553,1445681871416770568),(1558,9335151509363249086651),(1563,138555108892765),(1565,8892371093253386739848),(1566,1117025213370474697),(1567,73752887671172173986431108),(1568,123314344747336099095494722),(1570,9445872508951535780027),(1574,604183655986723406334272274580),(1575,2941239),(1576,14942340134597927993410),(1578,6308716582),(1581,3800484181232660586504),(1583,237502900961340),(1589,9076766473647598149791),(1593,1044949476249747589),(1595,463897152649953288),(1596,60479649480735),(1597,463897152649953302),(1604,1067478469435760772),(1606,170431214927919),(1613,76473782561672966145056988),(1614,1139534415078654100),(1616,1108009217821393055),(1617,8892375604549394137252),(1619,1603411766250586180),(1620,68725987065909),(1623,609136020496080754009288392838),(1628,1031445275242807497),(1631,1108003720128938134),(1636,1153060607123661005),(1638,61147003104704680988997221355635703874),(1641,12544240884268099248148),(1646,169328817643540),(1647,563012082606710825),(1648,1121517267790217349),(1652,8389304351),(1653,13134536697925339783204),(1658,8892344050210917433480),(1664,1153045214564941983),(1665,68725181661252),(1667,169333179719700),(1669,21475631164),(1670,21475631157),(1683,169330495365170),(1689,8744801638765309755528),(1691,262470492295739760873408970758),(1692,1139534415078768788),(1696,32988704538646),(1702,1657386792661884945),(1704,21475229727),(1705,11438233373678686683154),(1707,1108007568553951367),(1708,1108003719927611527),(1711,9335137996365948010660),(1712,1153054010859307153),(1713,1139534415213011092),(1714,122060220211335),(1716,1040455223410417811),(1718,1040455223679312073),(1722,262472003526792244406432153644),(1725,1657386792527724585),(1728,13577312605487772540976),(1730,1008926177124515936),(1731,262470492037476332790507159556),(1736,120960574890117),(1738,14647012054643396198404),(1743,170431214952489),(1745,262470492369526738817313333252),(1746,210015110439015),(1751,163284389371945),(1754,12101528030949210136644),(1759,1139534415213011077),(1761,2515296122367639844610651296153604),(1764,1842030525804879918),(1768,107598198429891477224464425),(1769,9003096605238333579460),(1772,193520556802128),(1775,175928370339857),(1785,1387164214124453908),(1798,1612349146650951721),(1802,1035947774888738918),(1803,15385039471619370270793),(1804,981897982156013608),(1805,1819512527668027438),(1808,136352931922057),(1813,210014909112367),(1817,15385048483766427336781),(1824,136350113390724),(1829,13134590742768994590756),(1833,9150657044827889516646),(1836,1384500),(1841,8782530966338520241272636886368262),(1844,5704687638),(1848,463926292661051433),(1850,132506789404744),(1860,56630553518121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2692197 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12bc5ec8bc7014d 0x1dc65c831501f6 0xac2cd88a90ae2 0xfec5e340418cae) (w 0x2962b28bc880a7 0xddc0a484790489 0x4241a583a708ca 0x184449240fb80ee)) (q (w 0x6ac15589211222 0x1dc05283550afe 0x22a42b8804101f6 0xac65c86570b36) (w 0x2a6c23a41a7862a 0x1c0c47e89251076 0x59c263899a8357 0x23f4492883b059e))) (q (q (w 0x5640d5821702cf 0x11f40a680cf0232 0x524053867508f2 0xdc41e5805d00b2) (w 0x3ec2458a1706aa 0x166c45485710082 0xe8c1f083150cae 0x249202cc02b1972)) (q (w 0x248447e81490442 0xfec0b7405d90f6 0x1641bc857b00ba 0x285c067835507c2) (w 0x3ec03b80a50916 0x166c45485710082 0xc540158cb90cae 0xd1c02e4059834e)))) (q (q (q (w 0x1641be83770af6 0x15c403b8041034e 0x166c18a83551152 0x32e450b80cf0cae) (w 0x1dc17940598056 0x128202ec37d06ea 0x22f417b8379010a 0xd54454800b05e6)) (q (w 0x195c015859b062a 0x85a07dc0590aee 0xec33681190646 0x29450b83550556) (w 0x4c256847d08f2 0x166c02e83f90746 0x32e400588a90cae 0x1dc1bc834b0056))) (q (q (w 0xee18a80590aee 0x33c08c832302cd 0x12b41a5803b029a 0x2941bc847908fa) (w 0xd5407d80770026 0xe8c1f0848b142e 0x1741fc840b1972 0x195c015859b0aee)) (q (w 0x16400583151152 0xee3a289268057 0x1661a58d6506f1 0x1760dc81c11ca5) (w 0x29634b8b5b0785 0x14a07dca4f1075 0xb144c8405380e6 0x3862039c17105be))))) (q (q (q (q (w 0x292a0acca5710a2 0x11c366416780be 0x1b24600871c808f 0x69e27382a482df) (w 0x118a0d5c4cb1801 0x281c0d380a7007a 0x20fc0f38a2918d6 0xf643d865f084e)) (q (w 0x4340858493051d 0x109c113846909d2 0x2ba053c87b0cbe 0x35346c0880b0482) (w 0x174457e8a150fa2 0x370a057c00110e6 0x37cc353852904de 0x265439187ab050e))) (q (q (w 0x1a6c15d82930cde 0x2bc43c86b10d42 0xe841d588710a3e 0x33c17c83ad0e1a) (w 0xa9c223804300aa 0x21bc2498357071e 0x138c27384e9034e 0x21cc3268865097a)) (q (w 0xcac4348683084e 0x21ec00080a70766 0xa14233403d807a 0x197c21380a7007a) (w 0x16742a6403d90f6 0x29e43d803d104a 0x21ec2138867137d 0x2bc053886e815f)))) (q (q (q (w 0xc540298492815f 0x31e4438885d101e 0x21bc02785d108ee 0x21cc0f3801f10f2) (w 0x12f401e88250002 0x21ec32f80af1aae 0xfbc064404f884e 0x1744027886902d6)) (q (w 0x12f4000887310f2 0x109c32f80af1aae 0xf601e882510f6 0x21bc26f8203063d) (w 0x197c213864d007a 0x356201ec0af10f6 0xf443884770656 0x12f4000887310f2))) (q (q (w 0x21ec32f80af1aae 0x4641ee403d884e 0x1ea461f80a710de 0xf4358898b0aea) (w 0x1c43d84270c9a 0xcf201ec04f015e 0x197c2138467020e 0x13e43d803d10fa)) (q (w 0x1adc3a6854f02b1 0x24b42c583c11012 0x12f427084dd063e 0x21f4213864d009e) (w 0xf402b886f003e 0x2632027c87b0002 0xf402b804f026a 0x264201ec87b0cbe)))))) (q (q (q (q (q (w 0x4439804f8c22 0x1adc680405390f6 0x5dc28c40a790f6 0x1adc053862f07fa) (w 0x14e43d805310f2 0x2435984b11a01 0x2642029c87b00a6 0xf4436816105b2)) (q (w 0xb7a053c053104a 0x20243a680af80be 0x21f401e886d15f2 0x29c28a86b302ca) (w 0x29e029882510f6 0x42e0b2898915f1 0x29c258887d00be 0xf44368053104a))) (q (q (w 0x19b42ba807480a7 0x29e32686b103ce 0x27d4404874d00e5 0xf45a2800110e6) (w 0x21ec029886f00e7 0x35c0ce816e821b 0x1d0c51e8b5712ae 0x342c07a80fd009a)) (q (w 0xb1418b826b10e2 0x21e4053854d0176 0x21d40b88b45021a 0x21cc01e886d10ca) (w 0x14c437823b0002 0x54408d405390f6 0x1acc25886c5069a 0xac43d85ed0c9a)))) (q (q (q (w 0x21bc039887a814f 0x45164073814e 0x21a402984bd10f6 0x1ce01e886d00e6) (w 0x124c1e683d90c1d 0x14c2ba85b70e4e 0x21ec03988790d62 0x29a4600871a814f)) (q (w 0x1d0c012819d12ae 0x342c5ab83171476 0x9613582c502e2 0x21bc0e48119137d) (w 0x1534135804d004a 0x21c403a81e70c6e 0x21d40398879014e 0x21cc01e886d10ca))) (q (q (w 0x14c25e887b0002 0x200457f815e804b 0x12f443a892d1012 0x1534012887d00a6) (w 0x2eec731402590f6 0x2a1440481c70e72 0xf6163826b125a 0x9442fc820d05b9)) (q (w 0x14e349854c809b 0x202457f802510d6 0x1c9a039c87b13ea 0xf42a640a78d62) (w 0x19c4437826110da 0x2194053887d0476 0x21ec03988790a4e 0x98402b886e807b))))) (q (q (q (q (w 0x1ce000887a80af 0x2d201ec03d10e6 0x5c409640bb88f6 0x219443a871f1882) (w 0x3602086c02510d6 0x434128820d0672 0xcac38a410d8ba2 0x1ce44ab824f0d52)) (q (w 0x4342fb87dd0fa2 0x4361f788730ba2 0x432096c1710efd 0x202a086c4bd0992) (w 0x12f41f083f31606 0x9c4157835682b3 0x5e40c3415f8cbe 0x93c3e88d4d1016))) (q (q (w 0x1364412815f1c32 0xd7425e83b7077e 0x14720b7c8730ba2 0x5e423785130ece) (w 0x114c25e882509b6 0x288c288417990de 0x21f41c786b309be 0x5e426885ab13ca)) (q (w 0x202c10481ed0f2a 0x21d46a685ff0bee 0x5e643784bd10ca 0x1a7c28a82bb0a9d) (w 0x1aa443e866f0d66 0x1f743a685d11b4a 0x2c0a0c3c7d112ae 0x35340bc880b07c2)))) (q (q (q (w 0x21ec325816f030e 0xf425e810d10de 0x43603988730ba2 0x14440b086b3015d) (w 0x57c70c40af8a26 0x202c057840907fe 0x1d343eb887b1a9a 0xd7460d8809100a)) (q (w 0x3332057c8730ba2 0x201c3eb87a1025a 0x8ec3418c1b100a 0xfbc26084c910f6) (w 0x21ac43280af10de 0x21cc2e884bd004a 0x93c19581e8815f 0x17441248d810fa2))) (q (q (w 0x21cc25e84cb104a 0x4b40ac886e825b 0xf403980af021a 0x9242ff41598a4e) (w 0x56443d864b030e 0x2bc086812d10de 0xf425e85270ba2 0x15a057c07310e6)) (q (w 0x21e443d8057814e 0xa0c23340a7815e 0x1904027c04f0cbe 0x1cc439803d097a) (w 0x21a4381805710f2 0x2be43d865f014e 0x21cc01e84bd009d 0x1c0c02b887900e6))))))) (q (q (q (q (q (q (w 0x21ec32f80a710d2 0x8c4265886e809f 0x27246b28311104a 0x172202cc4bd00b2) (w 0x192c0ab82e90062 0x34ca039c3190af6 0x1cc29d88b70062 0x16417a83190dae)) (q (w 0x2bc027842f085a 0x21ec32580570af6 0x12f441f80a710d2 0x306c2d5404f807a) (w 0xf8443c83d512d2 0x5dc28a85130d6e 0x1fbc3a6895717ca 0x17c25286890ff6))) (q (q (w 0x13342698671104a 0x8ec439886f09ae 0x16bc014887b0002 0xf425e804f10da) (w 0xf6012886b10ca 0x19c45c18b290fdd 0x21cc012886b0052 0xecc609404f8002)) (q (w 0x32840838583085e 0x13c436865f03f6 0x52027c00110d2 0x21ac1dd887d08da) (w 0x13e0278825004a 0x98443682690a99 0x21e202bc02510d6 0x57a027c057009e)))) (q (q (q (w 0x21b202cc0010712 0x1ce000887304f6 0x59443e805f166d 0x138c270882504da) (w 0x11e402b887900e6 0x28f202bc03d0916 0x145c2a64073858a 0x584053c02510d6)) (q (w 0x21a402b804f015f 0x5c4039404f90f6 0x9443580db00af 0x13e4c8804f10de) (w 0x29e0b880a710f5 0x1e0c400893d02cd 0x21cc011803d0916 0xa443d86710002))) (q (q (w 0xa02086c02510d6 0xa420d89a3127a 0x4b44008942825b 0xd7401e848b0a4e) (w 0x443980290ce2 0x13c08684d3099a 0x436012886b10f6 0x1fec06a81c71cc5)) (q (w 0x2c45258cdd1486 0x1adc4c882c704d6 0x15ec439810d10f2 0x2194014887b0002) (w 0x122c293802510d6 0x29c437804f007a 0x15ec32f81f8807b 0x43409a8702821b))))) (q (q (q (q (w 0x13c01e886d0cbe 0xf643d80a710de 0x1a8a027c8b30475 0x29e337861b194e) (w 0x1b72096c12107b9 0x21ac014802300be 0x36c2a64157804a 0x21ac43d815702b3)) (q (w 0x76443e4157804a 0x4439803d10e2 0x20944fc803a82bf 0x5454382c50c0e) (w 0x21ac34186b309be 0x560ab886d004a 0x5443e84a502bd 0x5643c802510d6))) (q (q (w 0x21ac432810f00a5 0x21cc1ae886f004a 0xf443881570002 0x5600a887910ea) (w 0xee012815910d5 0x17c25285a309f9 0x47443781f910fa 0x21a4038858b0076)) (q (w 0xf44388879002a 0x21b432f802510d6 0x56000887302ae 0x189430e84371a4d) (w 0x15343fc8a0d087e 0x1c4435887d00be 0x14e01e8871004a 0x21b402980af0259)))) (q (q (q (w 0x14e00a86b702ae 0x4b40b080730a99 0x55c43680150d6e 0x21ac02984a510fa) (w 0x944358159004a 0x82c5de871880a7 0x1ec43cd81fd19d6 0x282c3c089a307ce)) (q (w 0x1a0c0c5803b19a6 0x21bc11d849b02e2 0x2194434807100a6 0x21cc28f802510d6) (w 0x17b401e88710002 0x2c4349403b802a 0x21bc43e80870d6e 0xec02785811166))) (q (q (w 0x21b4012886b002a 0x27ea00ac87b02ae 0x470a40258966 0x1440a2403b8fd6) (w 0x13743f5403d8046 0xb7c6e48654809f 0x1ef43a187d1100a 0x174459484d3038a)) (q (w 0x24441e4844503ea 0x248448c800308e6 0x722029c90709ea 0x293c41d805f82ee) (w 0xf8460d823c80e3 0x1ef43e88513100a 0x12f426984cd038a 0x11140fa85d11652)))))) (q (q (q (q (q (w 0x58423989110792 0xc038892100a6 0xaac48384b109ea 0x179a029ce590856) (w 0x2372029c0530556 0xf40fb814500b6 0xd74010802300ea 0x1a8a010c053002a)) (q (w 0x8d4048835f0cfa 0xf605980ab0812 0x4aa029c16505b1 0x1c62e88a1512ae) (w 0x1a22017c02f090d 0x1b403140759672 0xd9400e804680c7 0x126c0a2401d86da))) (q (q (w 0x328a043c541008f 0x2442048c00d09de 0x1a72055c8ef0792 0x15d435885370c76) (w 0x1d1468540af8b6e 0x6a400a40b193f2 0x19942468570821f 0x4ae6278bc2823b)) (q (w 0x40e08181091179 0x1eac06e8a150611 0x4b66e8895f1b5e 0x27e449e807519b9) (w 0x12d4256801280eb 0x114c2e3811c82af 0x13a42738d84823b 0x283c6e482de82b3)))) (q (q (q (w 0x102c2bb83b882bf 0x9635a802482cf 0xaac00a84a106c1 0xbdc2b887eb0076) (w 0xe0c1c583870222 0xbd408883550016 0x4ec52f416f8016 0x11a40e0876f04d6)) (q (w 0xbdc15580150942 0x1dd417a82f30222 0x1fac32f85710076 0x1ddc1c5816f06e6) (w 0x153400583870706 0x4ee20581508077 0x2952071c2e101c5 0x138c0ac415189d2))) (q (q (w 0x5be1c0817282b3 0x19aa0b9c6530699 0x2c1ca41798ca2 0x2fe0bd80be830f) (w 0x27820c5cabd0051 0x1a6405241a796de 0x6a61558014814b 0x520e2c25f0029)) (q (w 0x15b400a41d98af2 0x7b62b9801483cf 0x520fac2630029 0x1fc00a41f784b6) (w 0x56042801480ff 0x73a042c1d303a1 0x74c0db41cf83a6 0x6ce0e981b2836f))))) (q (q (q (q (w 0xab20e8c1d304c9 0xec45e41d383a6 0xb94087853a8077 0x14ec10d81b2821f) (w 0x43a0fcc64b0dae 0x6a445e410f83b2 0xb1c27c876e83fb 0x44401d854d03f2)) (q (w 0x22f400087a305ee 0x153445e411183fa 0x427c87a283f3 0x15c408885750ede) (w 0x7f40fc803b058e 0xb8414b403b917a 0x2464000890a8223 0x7140fb820083f3))) (q (q (w 0x13e270804e83ef 0x5c009800d0075 0x3854270827c801b 0x428284b30962) (w 0x6ca00bc47909ea 0x14f41da8219006e 0x237a01bc4070b72 0x31cc01d41b384ce)) (q (w 0x148c15c83cf0b4a 0xd2433084850aca 0x414080803a83fb 0x4166578cbe8203) (w 0x367a101c321090d 0x15dc202412b8256 0x305c12742098622 0x7f2106c95713ea)))) (q (q (q (w 0xc841cb42198b8e 0x47c0e980e48437 0x89e10687428443 0x32fa082c4270209) (w 0x421382b100aa 0xcc01740558cbe 0x37406a8494805f 0x292c4dc833b15f6)) (q (w 0x106c33882c71a0e 0x23cc01588d50052 0x1ef45598809004e 0x27e449a893d165a) (w 0x1cc439a87370e72 0x153413588f70536 0x447a81a90382 0xaec0c780ae8067))) (q (q (w 0x341c143828911fe 0xc32057c64b04d6 0x1d5c09e8a9503b6 0x303c36486cd1c36) (w 0x1d0c70685db015e 0x27e4596870f0f7a 0x1cd449c80fd01ea 0x9a447d88190e62)) (q (w 0x11141358aa511e6 0x23dc45281c1066e 0x2be00088f50662 0x153206ac3e90b69) (w 0x6a401988c7015e 0x2fb4610403391fa 0x3760e08444815f 0x4f625984ab0019)))))))) (q (q (q (q (q (q (q (w 0x2820edc4e1114d 0xd442c1857d046e 0x13841a783df1ac2 0x8440e886148143) (w 0x13dc0fb41d18bd6 0x1120fbc60f0c2a 0x71430c42118b6e 0xea0e2c1d90b76)) (q (w 0x7120ecc7ed1422 0x3a4320808f006e 0x22e42dc8447076a 0x8fc29886570e1a) (w 0xff40064037880e 0x101c2e08614811f 0x8c6428800c838b 0x8c211bca570019))) (q (q (w 0x32118ca570ace 0x238a11dc36909ca 0x41c10a423d8066 0x24e2078092847f) (w 0x32122c2c70b65 0x195c1014247895a 0x926073803a8407 0xb8421380e9054d)) (q (w 0x13ec0af837e849f 0x1ab20afc4c107ce 0x273c0c64251953a 0x96e1de82df04af) (w 0x13241f185d90191 0x96e12d8a3c8193 0x15a114c2290d5d 0x109c2258057819e)))) (q (q (q (w 0xea12fc8df0dee 0x98e21380e107ae 0x6a4245849b04bd 0x12da132cc3704bf) (w 0x97e12f8265093e 0x5be092816f0fd5 0x9960cc828d1551 0x6ba133c4e910b1)) (q (w 0x24440d7c2c502e2 0x109c2258b6704c6 0x97c24586f711be 0x9b624d849f124a) (w 0x24042ce8267106d 0xbe416281710d7a 0x95400083930aae 0x122c023826f8016))) (q (q (w 0x9b4000890f04be 0x200433786aa84e3 0x2ddc644839d0d36 0x2ea425e80cf0aea) (w 0xe4c2ab85f519c2 0x22cc3588649084e 0x244c13880470016 0x424f825f0916)) (q (w 0x8bc042404784da 0x85e10b8ba8845f 0x11e02381af04bd 0x97e35b845700b1) (w 0x83649c82990419 0x9b61ff84090019 0x8042f5825d0389 0x326c23081d10cfe))))) (q (q (q (q (w 0x342de8407004a 0x1acc324800107d6 0x85a0e2c00b09be 0x2e2447d85751316) (w 0x23cc133883302ca 0xb1400088f504ca 0x33c0d482f9097a 0x23541c985570bea)) (q (w 0x1c3411642178016 0x25f426f8557003e 0x3740a2422d8d66 0x99e0e2822d11ba) (w 0x146c25e8161132d 0x97c00684070a22 0x241212fc3eb0d6e 0xbe4067870d04ca))) (q (q (w 0x155c2fa84e109ba 0x37400588dd0726 0x2402132c67104be 0x337c27084dd0e1a) (w 0x236448783930aae 0xb14338825f04ca 0x85c00082670a0a 0x23ca10bc1a90016)) (q (w 0x262c463857500f6 0x37447d425f9166 0x23d428280db04be 0x97e25281a90002) (w 0x122c0e284a50a09 0x6a4000841304be 0x85e023848b042e 0xa7c28a8407009d)))) (q (q (q (w 0x76c006425f8d6a 0x76e35a81810242 0x98c33f85eb03ed 0x358c6df80371936) (w 0x1ad446f86f7003e 0x97c28784dd09c2 0x2c0ed804f0b7a 0x6640088906806f)) (q (w 0x94c0e889d1031e 0x9041e841f7903e 0x99e2f5861504cb 0x99c0f382650c31) (w 0x3bc73442658b7a 0x99406d81f684cf 0x16f40128461006e 0x13c0b0817b0a1e))) (q (q (w 0x76c12f86b509c2 0x12f42cc4037858a 0x7de271883b02ca 0x33c06d8d6311bd) (w 0x90401e881e84bf 0xb7c16e8d4d02c2 0xecc2e887430fa2 0xf5c2328911041a)) (q (w 0x36fc46781091aca 0x1bdc213801f057a 0x7dc49082c511be 0x752132c03704be) (w 0xe4433081e501da 0x144c40f840d046a 0x1194039816102da 0x7dc132843504ce)))))) (q (q (q (q (q (w 0x85c47e848b04be 0xf1c24a40ed808e 0x255c0a780490d5a 0x35c09c87430df2) (w 0x59407c8b1d01a2 0x23f425e84e31076 0x129c1628919008e 0x12610b80ed124a)) (q (w 0x5b42898411103d 0x122c024881502c2 0x249402388fd1232 0x13a024c21701da) (w 0x248416284bd070a 0x14540b0881481f3 0x249402486b901f2 0x23f448c848b01da))) (q (q (w 0x1faa023c047042e 0x1264c084670906 0x802076c7f10019 0x2c1e140f98016) (w 0x53e00584c28273 0x2912100c00b116d 0x2c51542178016 0x84e005821284bf)) (q (w 0x70a0aec00b02b9 0x2c16141c38016 0x976005825c84e3 0x29213cc00b07a5) (w 0x2c4e040a58016 0x3e1a4800e8017 0x26043f881490551 0x70c01d427b884e)))) (q (q (q (w 0x31345b382628503 0x26043f8814904c7 0xa0e08384270cc2 0x1a8a073c0e70405) (w 0x20ea101c67d08fa 0xa1625e84cb03d2 0x2444162820d0f6d 0xa2622c8506850f)) (q (w 0xa1e47e82871241 0x41c37b827b0505 0x96c41d892511be 0x2464229859d102a) (w 0x23f433082c502e2 0x2f2c0f4427b850e 0x7b44fb859d1076 0x237a0f4c349002a))) (q (q (w 0x1d1401589f90d26 0x5c42c68bb3120e 0x9ec14381e9058a 0x9920f4c92111fa) (w 0x1a4c46f81ed8962 0x184410689250e46 0x83648881e91242 0x20ec4928165040d)) (q (w 0x109c1eb8ca1057a 0x61a103c661008e 0x1fc0f28235006a 0x5b4120881f03ee) (w 0x28f413f839102c2 0x81c46f80db04ce 0x7a41068661058a 0x167c131403583a6))))) (q (q (q (q (w 0x39c14041e9884e 0x5be21383d702de 0x9ac06880d70009 0x114c2ce8324800b) (w 0x5c413582c51176 0x7b621a81ec83ef 0x1ce457f80051a0d 0x290c0b287fb038e)) (q (w 0x9ac16288151496 0x114c0f68005924a 0x71e45d8919008e 0x5dc40f80891075) (w 0xedc2708a571ac2 0x11c35a803717e6 0xb1401a88bb1232 0x24e43788c8d000a))) (q (q (w 0x36c34987230e56 0x11c22981c711be 0x23f413588bb1232 0x57a002c91103ee) (w 0xa2428083030e8a 0x5c4162845905e2 0x1fc40f4408981b6 0x6e4083816f0aaa)) (q (w 0x20ac41d88df0dee 0x198422983bd04b6 0x14162803504d6 0x249206dc8fd02e2) (w 0x23f40b88919102a 0xd40f380db81b6 0x2c43f0415f800a 0xd406d8561120e)))) (q (q (q (w 0x57c00288fd058a 0x24941d4883a8163 0x246421381ed1942 0x36e05880050cc2) (w 0x24942aa8bf3006d 0x1fec14d8a4b0372 0x1a4c3918aff1272 0x79c13580db11be)) (q (w 0xb1401a8047000a 0x177c05040db8162 0x1ad401b8bf30143 0xde00280b1006a) (w 0x36c01a85ed03d5 0xdc49280050a82 0x23f40fb8910806f 0x30f41388c3a8163))) (q (q (w 0x198408387f1136a 0x167447e40db8b8e 0xdc05880db1076 0x113445e40b1806a) (w 0x102c00285c70fb2 0x1601a80370162 0xd607b80f10d85 0x1e844f883ed04a1)) (q (w 0x117c3a1874b12ae 0x2f5a01bc4cb02d6 0x1cc40c640b18996 0x208a03dc2c100f6) (w 0x3de1638a4b14c2 0xc5a0afc1a90009 0x9bc0a4817108ba 0x1d120a4c4270cbe))))))) (q (q (q (q (q (q (w 0x208c163867100ea 0x109c00081491226 0x23620a4c0dd0c9a 0xc000890b0112) (w 0x23d20a4c14901ba 0x526000814901ba 0x17f20b7c4b10459 0x6362c1897b0a8e)) (q (w 0x3de0b780f70011 0x6e6163824518bd 0x407b86d111b1 0x5dc0c640f784aa) (w 0x57c06e80f6831b 0xb8a0e3c047000a 0x71c0a441e7844e 0x526023800502be))) (q (q (w 0x23ec00081af121d 0x7a674488dc838f 0x5be000890f02de 0x11c0b781b90011) (w 0x5240e3800502be 0x232a004c15f000a 0x24466800101ba 0xb72004c00502be)) (q (w 0xb141de827f04ae 0x236412a80f711ea 0x6a40008453121e 0x3740f441498056) (w 0x240d481490056 0x32a0a4c047000a 0x23d20afc4cb02d6 0x66413580f716ae)))) (q (q (q (w 0x3de000890f0352 0x24020b5c59d106d 0x37407bc00101ee 0x11c00281490352) (w 0x71e1b181a882df 0x23ec00f8e7111b9 0x3dc0b78905038e 0x11c00280090352)) (q (w 0x260462640098292 0x118405681d081ef 0x46422386a1075a 0x1ac40ab85bd1992) (w 0x2b632682a70002 0x26040098057054d 0x4213864d020a 0x4e0fd81070cbe))) (q (q (w 0x232c480807b11b1 0x4ac30d8a8480af 0x11a425e832b00f7 0x4ae0e0826b08ce) (w 0x2cb43de80270789 0x1cc439a89f9126a 0x9ac02b80279b3e 0x6a42ba800108a6)) (q (w 0x244a02bc0130296 0x2474044414983d6 0x5240ff88e111a2 0x402b898b0006) (w 0x4e00981a90bda 0x40b8848902d5 0x632009c0130352 0x15e0fd80010d6e))))) (q (q (q (q (w 0xecc05689410a09 0x1544c084bd02b2 0x109c4f58cbf020a 0x6a4083865f0002) (w 0x4b447940558026 0x447a898b0aea 0x22409785048113 0x231c0d4805511aa)) (q (w 0x3da02ac01300ae 0x1adc11881150232 0x109c32f805904c2 0x1e3409540578c9a) (w 0x27e43f088f301ce 0x23d41628d9f0e62 0x197c000842700ae 0x10846b0881a80af))) (q (q (w 0x6641628165002e 0x23d441b8901038a 0x1ac434180011196 0x9a00bc98b0aea) (w 0x9e4c5857504d6 0x14c40bd82b70279 0x5e013801680b3 0x5c013c1b90a09)) (q (w 0x6a4009805500ae 0x6e40d789128027 0x6a400988b30002 0x5c4598026802f) (w 0x1400481a90026 0x70403d4005808e 0x361a004c26b0662 0xc741f380d70cee)))) (q (q (q (w 0x34342968073132e 0x3d42628171058a 0x233c009c74f01fa 0x1447789191176) (w 0x1b2411586ac802f 0x344025867912ae 0x265c3a1819f033a 0x2d5c0398ac5062e)) (q (w 0x9ac0b882c51a1a 0x5c0158907004f 0x246445d89250bce 0x32a400288ef098a) (w 0x5e00288ef098a 0x254023c0e10491 0x15603c84328097 0x105202bc4011469))) (q (q (w 0x146c3f48cc9046a 0x9b437940798962 0x5b409f881f1282 0x1e44928815026e) (w 0x5dc490891906d2 0x1447780531076 0x333203cc01711fa 0xf846da85f70732)) (q (w 0x134c3b087d10a26 0x174459484bd099a 0x11cc29389110156 0x1ae434184b10042) (w 0x233c13488df00f2 0x20ec0bb89211176 0x23f400288ef00a6 0x7c43f54079802e)))))) (q (q (q (q (q (w 0x1ee0bb8369134a 0x96440f80950079 0x33c023827f0482 0x1bdc258825f1b22) (w 0x248421a807b0d72 0x14c41d8177058a 0x5c47e800511de 0x11e13488de807b)) (q (w 0x23bc03c8015007a 0x12c0f24015800a 0x5dc0fa807f19ea 0x26c36c8512807b) (w 0x1fc67a803d02aa 0x5b440f841103ea 0x5dc02f8925102a 0x5c47e80151232))) (q (q (w 0x54029883a802b 0x23bc023800511de 0x34da00ac1d3000a 0x2a4093843910ee) (w 0x179a00bc3310836 0x1d34331403d8962 0x144c24586890ff6 0x245400940478816)) (q (w 0x13141f7852c8097 0xc0258005029a 0x6a2025c005029a 0x233400a807981ba) (w 0x54000804b1196 0x12e002814d0066 0x64203dc0050299 0x19244c686330c6e)))) (q (q (q (w 0xac013890080ff 0xc002890b04fa 0x3432044c0150002 0x2a604485d112ee) (w 0x405480791225 0x244a03cc015098a 0x22600a80010112 0x1e6025807900f5)) (q (w 0x63c06787211209 0xb140d28073004e 0x131403c891511ba 0x1ec00180290096) (w 0x2402013c171002a 0x108c013404b8056 0x1411e817100f6 0x146c257823a804f))) (q (q (w 0x3324136841480e7 0x1e604f851b0fd2 0x12c436288370232 0x534000827d00a6) (w 0x1ee00a86b3000a 0x16846bd894f0fa1 0x12f400684810d36 0x14543f483e11992)) (q (w 0x12c436281190a36 0x1ea04fc6b30c92 0x5428281a901ba 0x4fc40a407b89ea) (w 0x1462054c1b9026e 0x5dc1b4826d00e6 0x9542ca80a880e7 0x5403d81a90002))))) (q (q (q (q (w 0x1ee002814d004e 0xa4461809f0351 0x446584f50a0a 0x1ec4658611002a) (w 0x53401380150002 0x1e441c407b800a 0x12c436280530232 0x141401486b311ba)) (q (w 0x198a03cc01509ea 0x20745c5806d1846 0x704029883900e6 0x4d4000890f0352) (w 0x233427a826b0b7e 0x1ec03c8683002a 0x14e0138005029a 0x15ec0b9813b0235))) (q (q (w 0x1ce25886c500fe 0x1ca03cc1a90029 0x37413e40738d66 0x4002807900e6) (w 0x5401384f50a0a 0x1cc46e407b80a6 0x14140a6802300f6 0x5402984f5000a)) (q (w 0x18440254023804e 0x12e00a800119be 0x12c48789371209 0x9c00a80010082) (w 0x9e03c802300a6 0x9c05c81e9121d 0x1e401180150002 0x9e03a87308047)))) (q (q (q (w 0x15d446386b71319 0x1adc04540418056 0x10602088c911e6 0x140a680030025) (w 0x4e00a80011216 0x4c002820f0299 0x2f401d401380f2 0x14262814c8097)) (q (w 0x404488ca80a7 0x6bc03c4073802a 0x4e009805300e6 0x17b400a80010291) (w 0xcfc0a640538046 0x278a009c013000a 0x141401080738d6e 0x1411e80150046))) (q (q (w 0x122c4998ae680eb 0xb1c1358a430012 0x53402980098382 0x5401186b7000a) (w 0x8f403c80750d06 0x254a03ac0050026 0x240441b87e1133e 0x140a680150002)) (q (w 0x168415d80410f6a 0x34e422881830c6e 0x1cc02f81c90232 0x8c35b85050962) (w 0x1e400a8005047a 0xa6c31b802680e7 0x193401180410ce2 0x704163826b002a))))))))) (q (q (q (q (q (q (q (q (w 0x13e403c868300a6 0x1cc3418053058e 0x9e03a801300f2 0x446c86b70011) (w 0x540d48005029a 0x2f9c54240098046 0x9ac0dc86710916 0x141400488c30816)) (q (w 0x23640d480510382 0x4c11e86b7004e 0x1401180150002 0x16002814d04d2) (w 0x26176801d0ebd 0x4e2cb85930d51 0x1cea00ac407011d 0x280c5de8c51065e))) (q (q (w 0x12d4123401d82e2 0x9e04a803a8047 0x75c0fe842f02a5 0x109c19640418cc2) (w 0x41c1b580ec80a3 0x1f42e3803a80a7 0x1cc007811c80e7 0xe9c2428328801f)) (q (w 0x85c23f82d507b2 0x1984003810904ee 0x1f6400740738692 0x1d61a7839a801f) (w 0x1e664e877b1a71 0xb5a03dc0051321 0x1bfc01d407d8132 0x1fe33083d7069e)))) (q (q (q (w 0x29ea044c0050a99 0x100430982410daa 0xdc0c78533103e 0xaec16482bf0222) (w 0x5c40e084cb158a 0x19c07f4037800a 0x184c12081cb18ee 0x19ec08886cb0a66)) (q (w 0x19e00281c10576 0x342c31184ed0e85 0x3e411280671056 0x75445e80b70252) (w 0x20ec5f181510656 0x114c0018171006e 0x233c0e08919084e 0x212c31c81ad1222))) (q (q (w 0x16dc04481031302 0x93c01580e905ca 0x8c03f807b0916 0x14213821b08b6) (w 0x248412a81e6806f 0x107447e8171006e 0x40c03f891100f6 0x109c22d80230436)) (q (w 0x140b180050112 0x142a688ce806f 0x1abc3a68a0e80cf 0xedc16482bf0f4a) (w 0x8c56d85090a02 0x29ba045c1710916 0x17843a1805d0c3a 0x4e46858ac5132e))))) (q (q (q (q (w 0x140b884c50576 0xb2415f80f2811f 0x1fac07c849d091e 0x19f433f8aab132e) (w 0x22c04786a30cde 0x1bc6e9831b02e2 0x131400189110ac2 0x83c0fc85b70bda)) (q (w 0x1ec172802b00ce 0x13ca047c089000a 0xac467892104aa 0x153404784c500f6) (w 0x1244720408f800a 0x23e047814c812b 0x143413c809d01f5 0x8f425886ef00f2))) (q (q (w 0x140a680e9011e 0xde0028163006e 0x1e600282d11889 0x1c32047c751006d) (w 0xf5c01d81c300fe 0x1410d8397084e 0x207c03e883a80ff 0x2cdc0b0816d02ca)) (q (w 0x17f41d98921059a 0x24440bf846508d6 0x1fc47e804f0206 0x116c127821b0916) (w 0x1401b802b0ce2 0x1f6047807b029a 0x207a03fc33f006d 0xf7c59b809b02da)))) (q (q (q (w 0x27428983590916 0x42c41d81771572 0x244400c85cf059a 0x341fe84530ce2) (w 0x1df200cc00502fe 0x10841c6818f0b42 0xb34172816d04a6 0x182c04a408f800a)) (q (w 0x26c02b809905ae 0x144c245808f103e 0x20ec0bb8ab90a32 0x148c03782cd0216) (w 0xac46780370032 0x22e40bf800d07fa 0x1403f803301d2 0x207c48180368033))) (q (q (w 0x1fa428c848b046a 0x42c41d81771572 0x1a0c00c86b9059a 0x22e40bf800d006e) (w 0x1403f803301d2 0x30a00cc07b00fa 0x342c3a1802b9272 0xcac5e140338382)) (q (w 0x142a68018806f 0x15e19883328033 0x11c402980730075 0x148c330875b0b8e) (w 0x14e002857705ca 0x1ce002875102c5 0x1f60b8801d1401 0x17841488c2d01f1)))))) (q (q (q (q (q (w 0x5e4108801100de 0x142db801905ca 0x11a4066800a8023 0x190418c81030092) (w 0x1a2c24b824d0c6a 0x80c2124049800a 0xdec0058201085e 0xb94040840f0412)) (q (w 0x1fe00285770b6e 0x19403484cb0dd9 0xa6c0ee8273143a 0x72c49c8957151e) (w 0x377c12987430e8e 0x40c0b8807f103e 0x63c0d882950522 0x14c48881c10092))) (q (q (w 0x2a7a024c00509ea 0xbac25f80538c3e 0x97430680ba80cb 0x18c46af853d00aa) (w 0xb9432180c504ea 0x1a600285b70032 0x1fe3a687a100f9 0x1cec3cd82fb163d)) (q (w 0x261c24d8a0100fa 0x44c3a2408f82e2 0x37c01d8043011e 0x1424d80cf01ca) (w 0xb9403482968087 0xcd410e4069800a 0xcc3a2862504e6 0x1a415d8d0b1056)))) (q (q (q (w 0x18c40f81750086 0x261c06480651076 0x237c48c849b02e2 0xce46781c10032) (w 0x50c17d83e7073d 0xafc39d84ff0f36 0x27fc03e8a0f011e 0x261c24d8d0b1402)) (q (w 0x74057404382e2 0x24e454787a103be 0x10c3a187470e96 0xcc0c781710192) (w 0x4446789110382 0x1a0c46f89190092 0xc00c852700e6 0x3562008c5ed00f6))) (q (q (w 0x23ba005c03b0016 0x7040f040118022 0x2444019c5d108d6 0x1ec021c9210432) (w 0x2a9a024c01111de 0x3762031c92104aa 0x1e8421d8911010e 0x18c3a4874b0fae)) (q (w 0x233c49083ef0032 0x4603d80110092 0x2622080d30011 0x6446f81cd0051) (w 0x6452c40118022 0x268c56e4049800a 0x42031c7451056 0x1c2008c0050a9a))))) (q (q (q (q (w 0xa40a640658382 0x6402488de80d3 0x1c600282968093 0x392039c00501bd) (w 0x140624087800a 0x25600289e6811f 0x9d204cc00505c1 0x14168409f800a)) (q (w 0x2ae00281b08153 0xc02056c00501d5 0x144f040af800a 0x2e60028396816f) (w 0xfc205dc005034d 0x140a740bd800a 0x31600283f48187 0x332067c005082d))) (q (q (w 0x1422a40cd800a 0x34e002845a81a3 0x84a06bc0050931 0x1425140dd800a) (w 0x386002818881bf 0x112072c0050359 0x140b14045800a 0x38e00280e281cf)) (q (w 0x1ba075c0050879 0x1420e406f800a 0x3ce002817e81db 0x292074c00501d1) (w 0x1408740a5800a 0x3ee00281a081ef 0x93a07ec0050221 0x39407c4005800a)))) (q (q (q (w 0x1e4119808f00e6 0x1ad439f816703b2 0x162047c08911fa 0xcac37340598d6a) (w 0x188c15d8bc316d6 0xa8414d82db01de 0x2cb449c8a150e92 0x94c03681e30e16)) (q (w 0x20ec0b28059103e 0x1ad4090818d119e 0x7042a0808f11fa 0x124014814d0112) (w 0x23e03d80e70022 0x23c072c0891241 0x4404488fc811f 0x285401b858281ff))) (q (q (w 0x59431187ef1076 0xb3459b8a431496 0xde04481c1094a 0x207c4dd80bb148d) (w 0xb9c52582530fea 0x20ec08084a5059a 0x259c20d87ed0112 0x204407a80168177)) (q (w 0x233c0c584a500ae 0x70405d80891232 0xaa00bc14d0836 0xdc00b402b8382) (w 0x124047807b01fe 0x447e401781ca 0x4600b801111ea 0x1bc02285e101f1))))))) (q (q (q (q (q (q (w 0x1e413089110032 0xa42db86b5029a 0x2ac048403781ce 0x41c27187f102ba) (w 0x11633081250ac2 0x24440228ce91075 0xbe4681404584c2 0x15e291841b01ee)) (q (w 0x8a43e581850dbd 0x24b44e384d30bba 0x90c12587ef12ae 0x129416682e71496) (w 0x53420d852700ae 0x24440248037008a 0x460088089002e 0x6c01bc0350105))) (q (q (w 0x44904045830e 0x4600b8011121e 0x19dc0268acf01a9 0x1d0c3e8821f0bf2) (w 0x1942e881a308d6 0x434021401784aa 0x12604489108087 0x149c00b804300cd)) (q (w 0x3fc00885ed0006 0x5e02480e700f6 0x1d40ae87f101c1 0x1984291810709c6) (w 0x12609181468087 0xfa417d806b06cd 0x6fc1bf80350682 0x13630f8677053a)))) (q (q (q (w 0x13435584bd0089 0x1c7438f871b0eba 0x1162a084530bda 0x64c035808d0d8d) (w 0x3c401a8d3701b2 0x19dc14e81bf0b5a 0x1d0c49c87450c3e 0x59417187490fae)) (q (w 0x9cc6ca404d84aa 0x6c01a829d0542 0x12f426881870b5a 0x17b4022804d0d56) (w 0x29f43a189571272 0xb8c3a487d70e8e 0x87a00dc25502ca 0x38aa01ac3e50baa))) (q (q (w 0x255c49c81bb17a2 0x13615f8048808b 0x1f5c01a80450036 0xb8c3a187450e92) (w 0x233c021883b02ca 0x6407388df1232 0x5c02080010006 0x4412a85ed01fe)) (q (w 0xb9c0a2401780f6 0x1ec00c825508d6 0x5e00880170ce2 0x6600c80330289) (w 0x1ec00c856900d1 0x8fa008c0170022 0x25a00bc15d010e 0x5f4042822f03de))))) (q (q (q (q (w 0x6617e807700c2 0x7cc15981b701c5 0x4406980cd07ee 0xd441ed80188083) (w 0xfe4020803b0212 0x6600280e901a2 0x5f403884010149 0x13dc08282210c72)) (q (w 0xbc05c803f000e 0x12b40118019187e 0x264074842701a6 0xf8405840078022) (w 0xee1208c7a805f 0x3e2020ca250185 0x1a5430982230bc6 0x27c01d80a50082))) (q (q (w 0xbc05280710c7e 0x442a084f70916 0xe400380ef1076 0x8c00c8c3f007e) (w 0x34c05c807b095a 0x109c0b8809901d2 0x20ea003c0110a82 0x22c03d40198616)) (q (w 0xd3c33081bd097a 0x1c48880d30046 0x1c00c80e6800f 0x1e49080d30916) (w 0x53200cc7410019 0x24a003c8fd000e 0x1c46f402f8ad6 0xa2c10a8c3e800f)))) (q (q (q (w 0xac3a18ddf103e 0x14423289110656 0x140838bcb00f6 0x237c04c842701d2) (w 0x23f4003814d0022 0x20ec0838bcc800f 0x16c488866102be 0x241c213800500f6)) (q (w 0x23bc46f80070022 0x1bac380400591fa 0x107c10580fb1aa6 0x11043d6836f0c4a) (w 0x1e17f89a30872 0x140c53d82ef0a51 0x1e843a183050f92 0x24e439d871f126a))) (q (q (w 0x19ec16487310e6e 0x176c2ec8ac50536 0x126c67484cb0382 0x47c07781ca8073) (w 0x388402e8c1904a6 0x171c1a4881f02fa 0xe44888e75005e 0x1aac50e85cf0c36)) (q (w 0xc4f88bc50356 0x1ec1ae89071232 0x23f441d84cb086a 0x147c48640398022) (w 0x1c6c01780371222 0x283c4ff82bf103e 0x1ce449a82df1bbe 0xe440488010e9a)))))) (q (q (q (q (q (w 0x241c48c80031076 0xbe008807b11fa 0x2cc1108073004d 0x5d4040828b081e) (w 0xb8c6ef8241103e 0xa140ad4027820e 0x24e4015829b0656 0x24440e080270e86)) (q (w 0x1ec47e802f01b6 0xa12013c8fd02e2 0x16c06589110692 0x23f40b8890700f6) (w 0x9e01380111242 0x1e943cd8739000d 0x1e6c30e8e16800f 0x1e6c719873a805f))) (q (q (w 0x2aac280867b0c3a 0xe624d8987158a 0x1e6c71987391559 0x7600e8c510f4a) (w 0x74500867b00c5 0x70406485db0072 0x7624d82ff018e 0xbe555802f0a01)) (q (w 0x15745018a7f0011 0xdbc3d681950e32 0x2624d82ff1346 0xe63a2879b00f9) (w 0x132401c87510011 0x261c24d801d005e 0x1ec48389190006 0x1a004c1710022)))) (q (q (q (w 0x141c4d584cb04aa 0xfbc24d8171005e 0x1401388cf0012 0x23bc00888fd120e) (w 0xc1c560890c800b 0x160448004800f 0x241a004c1c10885 0xcfc002401d8022)) (q (w 0x3f40f781b6804f 0xbe59180a5039e 0x8c29f834507f2 0x18dc31c844b019e) (w 0xc3c00c403b8022 0x2b422486410852 0x190c639802e8033 0x14fc1a2874107f2))) (q (q (w 0x4401d80190046 0x140200cc9111cea 0xb241a18aab00a6 0x315456285db0bb2) (w 0x640b881c10012 0x3f2004c91906ba 0x37c2958645031e 0x29c35182f90b42)) (q (w 0x368a00cc66f0c36 0xb7c6a0849d063a 0x6422782bb15b6 0x131430f861b0cee) (w 0x6601c893502e2 0x1aac404807f100d 0x233c107808b0032 0x246405e84c50012))))) (q (q (q (q (w 0xa405b8921120e 0xc0738011000a 0x1401488df00f6 0x1ea004c089004e) (w 0x14262801d022e 0x114c11e80890012 0x2244834005800a 0x3e2b5800e8013)) (q (w 0x8da004c0110011 0x1c6a00cc6b50242 0x60400c401d806e 0x4f2011c4e302ee) (w 0x9e35a81db036a 0x3884015832b0625 0x18f406687430016 0x1a6c372813105b6))) (q (q (w 0x942de80d70576 0x2444013804f0a16 0x484205800f053e 0x16440f82530d6a) (w 0xcac102400b8112 0x64050891118b6 0x1ad40ed8181027a 0x12400e400f8112)) (q (w 0x66c3a187451272 0x89421082db032a 0x4f401280dd0576 0x1b400784e1009e) (w 0x5a4129800b119e 0x22402c8919103e 0x20ec0a580050d6a 0x1ec04489210046)))) (q (q (q (w 0x2400280e7015e 0x122c069400b8006 0xb340b288df166e 0x30fa007c08919d2) (w 0x109c00f811f064e 0x4446f80b70132 0xac00b89108033 0x94c525881f0fde)) (q (w 0xb3400c82e7094a 0x5dc08385830656 0x224007883b09c6 0x53403d800b000a) (w 0x3e08182168017 0x117a00bc0e91325 0x14c441d881f0d02 0x1ad401e85e700be))) (q (q (w 0x2a00cc453000a 0x20453b401d949e 0x1b6c0238241103e 0x2ae4006848b059a) (w 0x26433880eb04be 0x140bb80f301d2 0x5c05f8e40801b 0x207c52580550916)) (q (w 0x265c400816d127a 0x2643388005125a 0xb200bc2cd01d2 0x94c025881f0136) (w 0x1b6436d809d0482 0x5c25e85130916 0x5dc00680c5002a 0x3a4079801d1076)))))))) (q (q (q (q (q (w 0x6407380050132 0x36008800b00f6 0x15ac191814106ed 0xa8c25d861308fa) (w 0x1b8c05a8a770762 0x10440bb88cf0102 0x12f42e7891f0022 0x207c4ab86ab0d52)) (q (w 0x292c12082530fde 0x6cc16684a505ce 0x1400688df0836 0x39c004867108a6) (w 0x224005807b0032 0x532005c0891242 0x2a006c005003e 0x65472540158066))) (q (q (w 0xdc06c8006802f 0xc15f80078e36 0x6402480068033 0x4ec1bb82f9002e) (w 0x2f3c2e38d6d1c42 0x241c0a681451222 0x1144d189350026 0x1d1449c8a1512ae)) (q (w 0x9546a880150e86 0xc005800500f6 0x2312003c011001a 0x6a006c0110042) (w 0x5144888067006a 0x1f5c001800501da 0x1d0c02280150e92 0x9541718745009a)))) (q (q (q (w 0x1400681650016 0xb8c3a189570026 0x1c0b2807b04aa 0x1e41d80e70016) (w 0x1448883490b05 0x12c4074825e8027 0x53200bc177012a 0x1c03d80150026)) (q (w 0x1c405481328027 0x85401886450146 0x21c1108ca11052 0x1d43308d6906a6) (w 0x160c00a8911001e 0x2540bb807b020e 0x4c002800d09c6 0x23aa003c00701ce))) (q (q (w 0x2c483807b04aa 0x2402003c0070022 0x1a006c011002a 0x540a240078112) (w 0x241c000800c801f 0x1d0c6a840018022 0x19c00b883b164a 0x1400384530042)) (q (w 0x44005807b04aa 0x344758196801b 0x954002800909ea 0x16044800b00f6) (w 0x200449680c11ae9 0xb2c2eb85d50472 0x16c3b5872d03f2 0x106c33885a3056a))))) (w 0x954000800f0052 0x1c005800500f6 0x6 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h27 h28 h32 h44 h52 h58 h59 h63 h64 h76 h92 h108 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have u91 := (R u27 Z1341 27)
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2692197 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2047,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u76 Z185 76),Z4037,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1296,(R u101 Z2316 101),(R Z3155 u127 127)⟩,⟨⟨(R u76 Z539 76),Z4141,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1727,(R (R Z2458 u44 44) u64 64),Z3488⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),Z2690,Z3712⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3916,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),(R u57 Z2076 57),(R u57 Z2926 57)⟩,⟨⟨(R Z347 u69 69),Z4083,(R Z347 u69 69),(R Z347 u69 69)⟩,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2346,Z3208⟩,⟨⟨Z618,(R Z4162 u60 60),Z618,Z618⟩,Z1758,Z2511,Z3540⟩,⟨Z904,(R u101 Z1932 101),Z2753,Z3762⟩⟩,⟨⟨⟨Z87,Z3983,Z87,Z87⟩,Z1182,(R (R Z2143 u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z440 65),Z4100,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1504 32),(R u63 Z2385 63),Z3319⟩,⟨(R u14 Z687 14),Z1791,Z2594,Z3596⟩,⟨(R u27 Z945 27),(R u37 Z1970 37),Z2795,Z3792⟩⟩,⟨⟨⟨Z139,Z4014,Z139,Z139⟩,Z1224,Z2214,(R u121 Z3039 121)⟩,⟨⟨(R u76 Z489 76),Z4122,(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2413,Z3357⟩,⟨Z777,Z1825,Z2674,Z3652⟩,⟨(R (R Z1013 u28 28) u52 52),Z2011,Z2839,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1080 21),Z2052,Z2899⟩,⟨⟨(R u14 Z261 14),Z4041,(R u14 Z261 14),(R u14 Z261 14)⟩,(R (R Z1312 u28 28) u58 58),Z2325,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u76 Z547 76),Z4146,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1734,Z2463,Z3505⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1895 101),Z2695,Z3718⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3967,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1133 21),(R u121 Z2096 121),(R u121 Z2930 121)⟩,⟨⟨Z379,Z4087,Z379,Z379⟩,(R u92 (R u76 Z1436 76) 92),Z2356,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨Z656,Z1763,(R (R Z2562 u52 52) u58 58),Z3568⟩,⟨Z924,(R u101 Z1936 101),Z2767,Z3774⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3992,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1191 32),(R Z2165 u108 108),(R u121 Z2973 121)⟩,⟨⟨(R u65 Z449 65),Z4106,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 (R u14 Z1514 14) 32),(R u63 Z2390 63),Z3325⟩,⟨(R u14 Z697 14),Z1799,(R (R Z2618 u52 52) u59 59),Z3617⟩,⟨Z959,Z1983,Z2802,Z3817⟩⟩,⟨⟨⟨Z153,Z4022,Z153,Z153⟩,Z1235,(R Z2220 u108 108),(R u92 Z3093 92)⟩,⟨⟨(R u76 Z501 76),Z4127,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u37 (R u1 Z1666 1) 37),Z2426,Z3408⟩,⟨(R u32 Z785 32),(R (R Z1842 u44 44) u52 52),Z2678,Z3658⟩,⟨(R u92 Z1033 92),Z2023,(R Z2856 u127 127),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3906,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1104 85),Z2057,Z2907⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4045,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u92 Z1325 92),Z2335,Z3187⟩,⟨⟨(R u76 Z593 76),(R Z4151 u60 60),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1750,(R Z2482 u108 108),Z3512⟩,⟨Z894,(R u37 Z1906 37),(R u37 (R u21 Z2710 21) 37),Z3724⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3971,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1157 85),(R u121 Z2109 121),(R u121 Z2934 121)⟩,⟨⟨Z403,Z4091,Z403,Z403⟩,(R Z1470 u31 31),Z2367,Z3301⟩,⟨(R (R Z668 u69 69) u78 78),Z1773,Z2579,Z3574⟩,⟨Z929,(R u101 Z1940 101),Z2776,Z3780⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4000,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1197 32),(R Z2169 u108 108),(R u121 Z2977 121)⟩,⟨⟨(R u14 Z465 14),Z4112,(R u14 Z465 14),(R u14 Z465 14)⟩,Z1533,(R u63 Z2398 63),Z3330⟩,⟨(R Z749 u31 31),Z1809,Z2636,Z3632⟩,⟨(R Z984 u91 91),(R u101 Z1988 101),(R u63 Z2811 63),Z3826⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4026,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2278 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u27 Z524 27),Z4131,(R u27 Z524 27),(R u27 Z524 27)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2433 u127 127),Z3428⟩,⟨(R u32 (R u14 Z793 14) 32),Z1850,Z2682,Z3665⟩,⟨(R u85 Z1061 85),Z2029,Z2863,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3910,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1108 85),Z2064,Z2911⟩,⟨⟨Z334,Z4079,Z334,Z334⟩,(R u27 Z1355 27),Z2341,Z3204⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R Z4156 u60 60),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,Z1754,(R Z2486 u108 108),Z3519⟩,⟨Z898,(R u37 Z1911 37),(R u101 (R u85 Z2736 85) 101),Z3758⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3977,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1168 85),(R (R Z2138 u44 44) u58 58),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z408 1),Z4096,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1493 85),(R Z2379 u78 78),(R (R Z3312 u96 96) u127 127)⟩,⟨(R u14 Z678 14),Z1783,Z2590,Z3579⟩,⟨Z936,(R u37 Z1959 37),Z2791,Z3786⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4008,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1202 32),(R (R Z2193 u44 44) u59 59),(R u121 Z2981 121)⟩,⟨⟨(R u14 Z477 14),Z4117,(R u14 Z477 14),(R u14 Z477 14)⟩,(R u32 Z1620 32),(R u63 Z2402 63),Z3338⟩,⟨Z772,Z1815,Z2643,Z3644⟩,⟨Z995,(R u101 Z1998 101),(R u63 Z2823 63),Z3830⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4030,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u121 Z1280 121),(R u101 Z2304 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z530,Z4136,Z530,Z530⟩,Z1712,Z2439,Z3460⟩,⟨Z812,(R Z1868 u108 108),Z2686,Z3680⟩,⟨(R u85 Z1066 85),Z2043,(R (R Z2881 u52 52) u64 64),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1076,Z2048,Z2887⟩,⟨⟨Z186,Z4038,Z186,Z186⟩,Z1305,(R u101 Z2317 101),Z3158⟩,⟨⟨(R u76 Z542 76),Z4143,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1728,(R Z2459 u64 64),Z3495⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1890 101),Z2691,Z3713⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3962,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1128,(R u57 Z2080 57),(R u57 Z2927 57)⟩,⟨⟨(R Z349 u69 69),Z4084,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R (R u27 Z1367 27) u31 31) u59 59),(R u14 Z2347 14),Z3209⟩,⟨⟨(R u14 Z621 14),Z4163,(R u14 Z621 14),(R u14 Z621 14)⟩,Z1760,(R u121 Z2516 121),Z3563⟩,⟨Z906,(R u101 Z1933 101),Z2764,Z3763⟩⟩,⟨⟨⟨Z88,Z3984,Z88,Z88⟩,(R u32 Z1187 32),Z2148,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z443 65),Z4103,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1511 32),Z2387,Z3321⟩,⟨(R u14 Z688 14),Z1796,Z2610,Z3614⟩,⟨Z946,(R u37 Z1971 37),Z2796,Z3810⟩⟩,⟨⟨⟨Z141,Z4017,Z141,Z141⟩,Z1227,(R Z2217 u108 108),(R u92 Z3085 92)⟩,⟨⟨Z495,Z4124,Z495,Z495⟩,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2415,Z3385⟩,⟨(R u14 Z779 14),Z1831,Z2675,Z3653⟩,⟨(R (R Z1014 u28 28) u52 52),Z2016,Z2842,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3900,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1083 21),Z2054,Z2900⟩,⟨⟨(R u14 Z262 14),Z4042,(R u14 Z262 14),(R u14 Z262 14)⟩,(R Z1313 u58 58),Z2329,(R Z3182 u64 64)⟩,⟨⟨Z551,Z4148,Z551,Z551⟩,Z1735,Z2465,Z3508⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1898 101),Z2696,Z3719⟩⟩,⟨⟨⟨Z61,Z3968,Z61,Z61⟩,(R u21 Z1142 21),(R u121 Z2100 121),(R u121 Z2931 121)⟩,⟨⟨Z400,Z4088,Z400,Z400⟩,(R u92 (R u76 Z1440 76) 92),Z2358,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨Z657,Z1765,(R (R Z2563 u52 52) u58 58),Z3569⟩,⟨Z925,(R u101 Z1937 101),Z2768,Z3775⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3994,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1193 32),(R Z2166 u108 108),(R u121 Z2974 121)⟩,⟨⟨(R u65 Z450 65),Z4107,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1515 32),(R u63 Z2392 63),Z3326⟩,⟨Z724,Z1800,(R (R Z2619 u52 52) u59 59),Z3618⟩,⟨Z969,(R u101 Z1985 101),Z2803,Z3820⟩⟩,⟨⟨⟨Z157,Z4023,Z157,Z157⟩,(R u57 (R u27 Z1239 27) 57),(R Z2221 u108 108),(R u92 Z3096 92)⟩,⟨⟨Z505,Z4128,Z505,Z505⟩,(R u37 (R u1 Z1672 1) 37),(R Z2429 u127 127),Z3422⟩,⟨(R u32 Z787 32),(R (R Z1843 u44 44) u52 52),Z2679,Z3660⟩,⟨(R u21 Z1044 21),Z2025,(R Z2858 u127 127),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3907,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1105 85),Z2058,Z2908⟩,⟨⟨(R Z322 u5 5),Z4046,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u92 Z1326 92),(R u14 Z2336 14),Z3194⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4152,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1751,(R Z2483 u108 108),Z3514⟩,⟨Z895,(R u37 Z1907 37),(R u37 (R u21 Z2716 21) 37),Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3972,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1159 85),Z2112,(R u121 Z2935 121)⟩,⟨⟨Z404,Z4092,Z404,Z404⟩,(R u85 Z1481 85),Z2369,Z3302⟩,⟨(R (R Z669 u69 69) u78 78),Z1774,Z2583,Z3575⟩,⟨Z930,(R u101 Z1941 101),Z2777,Z3782⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4002,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1199 32),Z2170,(R u121 Z2978 121)⟩,⟨⟨(R u14 Z466 14),Z4114,(R u14 Z466 14),(R u14 Z466 14)⟩,Z1544,(R u63 Z2399 63),Z3331⟩,⟨Z751,Z1811,Z2639,Z3635⟩,⟨Z989,(R u101 Z1995 101),Z2813,Z3827⟩⟩,⟨⟨⟨Z174,Z4027,Z174,Z174⟩,(R u57 (R u27 Z1251 27) 57),(R u37 Z2284 37),(R u57 Z3111 57)⟩,⟨⟨Z525,Z4133,Z525,Z525⟩,(R u101 (R u65 Z1698 65) 101),(R Z2434 u127 127),Z3451⟩,⟨(R u32 Z797 32),Z1851,Z2683,Z3668⟩,⟨(R u85 Z1062 85),Z2030,Z2869,Z3875⟩⟩⟩,⟨⟨⟨⟨Z35,Z3911,Z35,Z35⟩,(R u85 Z1109 85),(R u57 Z2067 57),(R u57 Z2923 57)⟩,⟨⟨Z335,Z4080,Z335,Z335⟩,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u14 Z2342 14),Z3205⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z4157 u60 60),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1755,(R Z2487 u108 108),Z3521⟩,⟨Z899,(R u37 Z1913 37),(R u101 (R u85 Z2742 85) 101),Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3978 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1169 85),(R (R Z2140 u44 44) u58 58),(R u121 Z2939 121)⟩,⟨⟨Z429,(R Z4097 u60 60),Z429,Z429⟩,Z1500,(R Z2380 u78 78),(R (R Z3314 u96 96) u127 127)⟩,⟨(R u14 Z681 14),Z1785,Z2591,Z3589⟩,⟨(R u27 Z941 27),(R u37 Z1960 37),Z2792,Z3787⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4010,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1215,(R (R Z2194 u44 44) u59 59),(R u121 Z2982 121)⟩,⟨⟨(R u14 Z478 14),Z4119,(R u14 Z478 14),(R u14 Z478 14)⟩,(R u32 (R (R Z1627 u28 28) u31 31) 32),Z2404,Z3339⟩,⟨Z773,Z1817,Z2644,Z3645⟩,⟨Z1001,(R u101 Z1999 101),(R u63 Z2824 63),Z3831⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4031 u60 60),(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1282 u91 91),(R u101 Z2310 101),(R u57 Z3124 57)⟩,⟨⟨(R u27 Z531 27),Z4137,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1723,Z2444,Z3463⟩,⟨(R u76 Z821 76),(R Z1869 u108 108),Z2687,Z3707⟩,⟨(R u85 Z1068 85),Z2044,(R Z2882 u52 52),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3884,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1077 21),Z2049,Z2893⟩,⟨⟨(R u76 Z187 76),Z4039,(R u76 Z187 76),(R u76 Z187 76)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2320 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u76 Z543 76),Z4144,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1729,(R (R Z2460 u44 44) u64 64),Z3500⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1891 101),Z2692,Z3715⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3963,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1129,(R u57 Z2083 57),(R u57 Z2928 57)⟩,⟨⟨(R Z352 u69 69),Z4085,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u92 (R u76 Z1434 76) 92),(R u14 Z2348 14),Z3210⟩,⟨⟨(R u14 Z622 14),(R Z4165 u60 60),(R u14 Z622 14),(R u14 Z622 14)⟩,Z1761,Z2537,Z3564⟩,⟨Z920,(R u101 Z1934 101),Z2765,Z3764⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3989,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1188,Z2161,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z446 65),Z4104,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 (R u14 Z1512 14) 32),(R u63 Z2388 63),Z3322⟩,⟨(R u14 Z690 14),Z1797,(R (R Z2615 u52 52) u59 59),Z3615⟩,⟨(R u27 Z954 27),(R u37 Z1972 37),Z2797,Z3811⟩⟩,⟨⟨⟨Z147,Z4020,Z147,Z147⟩,(R Z1229 u96 96),(R Z2218 u108 108),(R u92 Z3087 92)⟩,⟨⟨(R u76 Z499 76),Z4125,(R u76 Z499 76),(R u76 Z499 76)⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2417,Z3395⟩,⟨(R u32 (R u14 Z780 14) 32),(R (R Z1839 u44 44) u52 52),Z2676,Z3654⟩,⟨(R (R Z1015 u28 28) u52 52),Z2017,Z2851,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3901,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1085 21),Z2055,Z2902⟩,⟨⟨(R u14 Z264 14),Z4043,(R u14 Z264 14),(R u14 Z264 14)⟩,(R (R Z1314 u28 28) u58 58),Z2330,(R Z3183 u58 58)⟩,⟨⟨Z556,Z4149,Z556,Z556⟩,Z1737,Z2469,Z3509⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R Z1904 u69 69) 101),Z2697,Z3721⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3969,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1154 u31 31),(R u121 Z2102 121),(R u121 Z2932 121)⟩,⟨⟨Z401,Z4089,Z401,Z401⟩,(R (R u92 (R Z1442 u91 91) 92) u96 96),Z2361,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨(R (R Z665 u69 69) u78 78),Z1770,(R (R Z2565 u52 52) u58 58),Z3570⟩,⟨Z927,(R u101 Z1938 101),Z2769,Z3776⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3996,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1194,(R Z2167 u108 108),(R u121 Z2975 121)⟩,⟨⟨Z455,Z4110,Z455,Z455⟩,(R u32 (R u14 Z1516 14) 32),(R u63 Z2394 63),Z3327⟩,⟨(R Z747 u31 31),Z1801,(R Z2620 u59 59),Z3619⟩,⟨Z981,(R u101 Z1986 101),Z2804,Z3823⟩⟩,⟨⟨⟨Z160,Z4024,Z160,Z160⟩,(R u57 Z1242 57),Z2222,(R Z3099 u108 108)⟩,⟨⟨(R Z510 u78 78),Z4129,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2431 u127 127),Z3424⟩,⟨(R u32 (R u14 Z791 14) 32),(R (R Z1844 u44 44) u52 52),Z2680,Z3661⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2026,Z2859,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3908,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),Z2060,Z2909⟩,⟨⟨Z331,(R Z4047 u60 60),Z331,Z331⟩,(R u92 Z1328 92),(R u14 Z2339 14),Z3198⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4154,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,Z1752,(R Z2484 u108 108),Z3515⟩,⟨Z896,(R u37 Z1908 37),(R u37 (R u21 Z2719 21) 37),Z3752⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3973,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1166 85),Z2117,(R u121 Z2936 121)⟩,⟨⟨Z405,Z4093,Z405,Z405⟩,(R u85 Z1487 85),Z2372,Z3304⟩,⟨(R u14 Z672 14),Z1775,Z2588,Z3577⟩,⟨Z931,Z1957,Z2778,Z3783⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4004,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1200 32),Z2188,(R u121 Z2979 121)⟩,⟨⟨Z469,Z4115,Z469,Z469⟩,(R (R Z1547 u78 78) u96 96),Z2400,Z3333⟩,⟨Z768,Z1813,Z2641,Z3639⟩,⟨Z990,(R u101 Z1996 101),(R u63 Z2814 63),Z3828⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4028,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u121 Z1268 121),(R u37 Z2287 37),(R u57 Z3112 57)⟩,⟨⟨(R u27 Z528 27),Z4134,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u101 (R u65 Z1703 65) 101),Z2435,Z3454⟩,⟨(R u76 Z808 76),(R Z1865 u108 108),Z2684,Z3670⟩,⟨(R u85 Z1064 85),Z2031,Z2875,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3914,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1110 85),(R u57 Z2070 57),(R u57 Z2924 57)⟩,⟨⟨Z344,Z4081,Z344,Z344⟩,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u14 Z2344 14),Z3206⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4158,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,Z1756,Z2488,Z3524⟩,⟨Z901,(R u37 Z1915 37),(R u101 (R u85 Z2745 85) 101),Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3979,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1170 85),(R (R Z2141 u44 44) u58 58),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z434 65),(R Z4098 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1501 32),Z2382,Z3317⟩,⟨(R u14 Z683 14),Z1787,Z2592,Z3591⟩,⟨Z943,(R u37 Z1961 37),Z2793,Z3789⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4011 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1218,(R (R Z2195 u44 44) u59 59),(R u121 Z3027 121)⟩,⟨⟨Z479,Z4120,Z479,Z479⟩,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2409,Z3341⟩,⟨Z775,Z1818,Z2645,Z3649⟩,⟨(R Z1010 u28 28),(R u101 Z2000 101),Z2829,Z3832⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4032,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1288,(R u101 Z2311 101),(R u121 Z3137 121)⟩,⟨⟨(R u27 Z532 27),(R Z4138 u60 60),(R u27 Z532 27),(R u27 Z532 27)⟩,Z1724,Z2450,Z3465⟩,⟨(R (R Z827 u78 78) u96 96),(R Z1870 u108 108),Z2688,Z3708⟩,⟨(R u85 Z1069 85),Z2045,(R Z2883 u64 64),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1078 21),Z2051,Z2897⟩,⟨⟨Z190,Z4040,Z190,Z190⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2322 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u76 Z545 76),(R Z4145 u60 60),(R u76 Z545 76),(R u76 Z545 76)⟩,Z1732,(R (R Z2461 u44 44) u64 64),Z3501⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1894 101),Z2693,Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3964,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1130 21),(R u121 Z2093 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z358,Z4086,Z358,Z358⟩,(R u92 Z1435 92),(R u14 Z2349 14),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u14 Z628 14),Z1762,Z2541,Z3566⟩,⟨Z922,(R u101 Z1935 101),Z2766,Z3767⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3991,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1189,(R Z2164 u108 108),(R u121 Z2945 121)⟩,⟨⟨(R u65 Z447 65),Z4105,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1513 32),Z2389,Z3323⟩,⟨(R u14 Z694 14),Z1798,(R (R Z2616 u52 52) u59 59),Z3616⟩,⟨(R u27 Z956 27),(R u37 Z1974 37),Z2798,Z3816⟩⟩,⟨⟨⟨Z151,Z4021,Z151,Z151⟩,(R Z1230 u96 96),(R Z2219 u108 108),(R u92 Z3091 92)⟩,⟨⟨(R u76 Z500 76),Z4126,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1659,Z2421,Z3403⟩,⟨(R u14 Z781 14),(R Z1841 u52 52),Z2677,Z3656⟩,⟨(R u92 Z1020 92),Z2022,(R Z2853 u127 127),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3904,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),Z2056,Z2906⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4044,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,(R u92 Z1317 92),(R u14 Z2333 14),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z564 u91 91),Z4150,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1749,Z2470,Z3510⟩,⟨Z883,Z1905,Z2699,Z3722⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3970,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1156 85),(R u121 Z2106 121),(R u121 Z2933 121)⟩,⟨⟨Z402,Z4090,Z402,Z402⟩,(R u21 Z1456 21),Z2366,(R u63 (R (R Z3237 u31 31) u59 59) 63)⟩,⟨(R (R Z666 u69 69) u78 78),Z1771,(R (R Z2567 u52 52) u58 58),Z3572⟩,⟨Z928,(R u101 Z1939 101),Z2775,Z3778⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3998,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1195,Z2168,(R u121 Z2976 121)⟩,⟨⟨Z459,(R Z4111 u60 60),Z459,Z459⟩,(R u14 Z1519 14),Z2395,Z3328⟩,⟨(R Z748 u31 31),Z1808,Z2630,Z3620⟩,⟨(R Z983 u91 91),(R u101 Z1987 101),Z2806,Z3825⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4025,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u57 Z1245 57),Z2276,Z3105⟩,⟨⟨Z512,(R Z4130 u60 60),Z512,Z512⟩,(R u37 (R u1 Z1678 1) 37),(R Z2432 u127 127),Z3427⟩,⟨(R u14 Z792 14),Z1845,Z2681,Z3663⟩,⟨(R u85 Z1060 85),Z2028,Z2862,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3909,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),Z2061,Z2910⟩,⟨⟨Z333,Z4048,Z333,Z333⟩,Z1339,Z2340,Z3200⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4155,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1753,Z2485,Z3517⟩,⟨Z897,(R u37 Z1910 37),(R u37 (R u21 Z2720 21) 37),Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3974,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1167 85),Z2135,(R u121 Z2937 121)⟩,⟨⟨Z406,Z4095,Z406,Z406⟩,(R u85 Z1490 85),Z2376,Z3307⟩,⟨(R u14 Z675 14),Z1782,Z2589,Z3578⟩,⟨Z932,Z1958,Z2790,Z3784⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4007,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1201,(R (R Z2191 u44 44) u59 59),(R u121 Z2980 121)⟩,⟨⟨(R u14 Z476 14),Z4116,(R u14 Z476 14),(R u14 Z476 14)⟩,(R (R (R Z1601 u91 91) u96 96) u127 127),(R u63 Z2401 63),Z3337⟩,⟨Z771,Z1814,Z2642,Z3641⟩,⟨Z992,(R u101 Z1997 101),(R u63 Z2815 63),Z3829⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4029,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u121 Z1271 121),Z2299,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u27 Z529 27),Z4135,(R u27 Z529 27),(R u27 Z529 27)⟩,(R u101 (R u65 Z1704 65) 101),Z2437,Z3456⟩,⟨(R u76 Z810 76),(R Z1866 u108 108),Z2685,Z3672⟩,⟨(R u85 Z1065 85),Z2042,(R (R Z2880 u52 52) u64 64),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3915 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),(R u57 Z2074 57),(R u57 Z2925 57)⟩,⟨⟨Z346,Z4082,Z346,Z346⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u14 Z2345 14),Z3207⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4159,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z1757,(R u57 Z2490 57),Z3525⟩,⟨Z903,Z1931,(R u101 (R u85 Z2746 85) 101),Z3761⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3982,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1171 85),(R Z2142 u58 58),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z437 65),Z4099,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 (R u14 Z1503 14) 32),Z2383,Z3318⟩,⟨(R u14 Z684 14),Z1788,Z2593,Z3593⟩,⟨(R u27 Z944 27),(R u37 Z1969 37),Z2794,Z3791⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4012 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1221,(R Z2196 u59 59),(R u121 Z3028 121)⟩,⟨⟨(R u76 Z488 76),(R Z4121 u60 60),(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2412,Z3351⟩,⟨Z776,Z1822,Z2646,Z3651⟩,⟨(R (R Z1011 u28 28) u52 52),Z2009,Z2838,Z3833⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4036,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1293,(R u101 Z2313 101),(R u121 Z3138 121)⟩,⟨⟨(R Z534 u12 12),Z4139,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1726,(R (R Z2456 u44 44) u64 64),Z3467⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),Z2689,Z3710⟩,⟨(R u85 Z1073 85),Z2046,(R (R Z2884 u52 52) u64 64),Z3881⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
