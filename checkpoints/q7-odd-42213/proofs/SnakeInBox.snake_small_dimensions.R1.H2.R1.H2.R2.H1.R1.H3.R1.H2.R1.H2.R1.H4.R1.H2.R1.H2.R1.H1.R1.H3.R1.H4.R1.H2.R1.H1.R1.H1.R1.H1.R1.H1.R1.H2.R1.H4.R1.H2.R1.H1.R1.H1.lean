import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2696131 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335368) (lf 57349) (lf 57349)) (lf 11879686285) (lf 5436465223) (lf 1859763)) (node (node (lf 94567664820356) (lf 14362869846) (lf 94567664820356) (lf 94567664820356)) (lf 29140480991253) (lf 1540278906820018198) (lf 3547567)) (node (node (lf 963870385950048390) (lf 2031851) (lf 963870385950048390) (lf 963870385950048390)) (lf 68723570860085) (lf 6913040483) (lf 3539273)) (node (lf 56628003282983) (lf 117111747289221) (lf 110016382146554406048989228) (lf 3187075))) (node (node (node (lf 4630585349) (lf 16912449571) (lf 4630585349) (lf 4630585349)) (lf 4228243471) (lf 14966972559) (lf 136904768684216)) (node (node (lf 1543675923) (lf 15435874371) (lf 1543675923) (lf 1543675923)) (lf 34638307680295) (lf 6376104027) (lf 3211559)) (node (lf 499739) (lf 1135011022429913260) (lf 1044961022799544484) (lf 3539285)) (node (lf 127005338427527) (lf 98531217821735768159698950) (lf 7584211047) (lf 1294480))) (node (node (node (lf 1105927) (lf 138549740404776) (lf 1105927) (lf 1105927)) (lf 62125695672361) (lf 6107603027) (lf 1711436586065690684)) (node (node (lf 172037) (lf 16107044936) (lf 172037) (lf 172037)) (lf 9076653869361651826838) (lf 68725718556749) (lf 3178801)) (node (lf 303139) (lf 106115691421881) (lf 132506789404901) (lf 3309923)) (node (lf 128105521160357) (lf 12175328519692063703106) (lf 62129856946257) (lf 16107307120))) (node (node (node (lf 1122313) (lf 12214362166) (lf 1122313) (lf 1122313)) (lf 1466419) (lf 1531274456545771540) (lf 210014103650366)) (node (node (lf 3691175955) (lf 16644751446) (lf 3691175955) (lf 3691175955)) (lf 4228358203) (lf 14967070935) (lf 3211583)) (node (lf 55528894341157) (lf 1630403) (lf 893035) (lf 3285391)) (node (lf 1532079) (lf 7315497029) (lf 1085497268139327664) (lf 1294443)))) (node (node (node (node (lf 1204357) (lf 14362632278) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 5302181903) (lf 16712130775)) (node (node (lf 96217938927759) (lf 1925312) (lf 96217938927759) (lf 96217938927759)) (lf 1387141674136010772) (lf 9076798002144061571270) (lf 3391763)) (node (node (lf 1269787) (lf 138554572243056) (lf 1269787) (lf 1269787)) (lf 8389107765) (lf 1876069) (lf 3260747)) (node (lf 56628540203047) (lf 954875284410613892) (lf 132507057823949) (lf 3416479))) (node (node (node (lf 78582687194285503361908741) (lf 12886278184) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12819243183) (lf 62127843434569) (lf 8389615675)) (node (node (lf 10403094675) (lf 16107044931) (lf 10403094675) (lf 10403094675)) (lf 1396149973036711958) (lf 14832853203) (lf 3375401)) (node (lf 761877) (lf 4228309039) (lf 1612349146651181126) (lf 3473751)) (node (lf 8486322024707295297670) (lf 127008023044231) (lf 7584210991) (lf 12080775220))) (node (node (node (lf 4764917767) (lf 13087703092) (lf 4764917767) (lf 4764917767)) (lf 106114751783057) (lf 6107586579) (lf 1711436585126035516)) (node (node (lf 5704425477) (lf 125358553464916) (lf 5704425477) (lf 5704425477)) (lf 136901614297269) (lf 14832853205) (lf 3391797)) (node (lf 1351843) (lf 869299194305118384) (lf 132506789404841) (lf 3424613)) (node (lf 8560118009301034123428) (lf 1925325) (lf 1657386792662171728) (lf 1335454))) (node (node (node (lf 2751537157) (lf 117659958689846) (lf 2751537157) (lf 2751537157)) (lf 3959873587) (lf 121510599237829) (lf 3195139)) (node (node (lf 5838921751) (lf 15772450916) (lf 5838921751) (lf 5838921751)) (lf 12819341499) (lf 14966972575) (lf 3178821)) (node (lf 88255274414894044026257412) (lf 46734412161093) (lf 1941739) (lf 3441009)) (node (lf 1053944579064430754) (lf 14027432133) (lf 811091) (lf 16912728188)))) (node (node (node (node (lf 1335431) (lf 15436374118) (lf 1335431) (lf 1335431)) (lf 8707709976289488437388) (lf 14027448519) (lf 16577650871)) (node (node (lf 113811198828687) (lf 589891) (lf 113811198828687) (lf 113811198828687)) (lf 101716973625493) (lf 9076798002144061472918) (lf 3473689)) (node (lf 120409073901723) (lf 139100906021045) (lf 1603336999258325028) (lf 3359055)) (node (lf 88859811120685952352403462) (lf 47834058006599) (lf 139104127590605) (lf 3539325))) (node (node (node (lf 13221568645) (lf 116559507521576) (lf 13221568645) (lf 13221568645)) (lf 11745419407) (lf 14027448465) (lf 16980599003)) (node (node (lf 14161207443) (lf 16912449603) (lf 14161207443) (lf 14161207443)) (lf 101717107957911) (lf 14967070875) (lf 3506473)) (node (lf 105014031999119) (lf 106115691372719) (lf 128108608413863) (lf 3391835)) (node (lf 1333091880732508196) (lf 44535120453701) (lf 132507192058063) (lf 1597584))) (node (node (node (lf 11208302727) (lf 125356405981236) (lf 11208302727) (lf 11208302727)) (lf 106114751766673) (lf 14698602707) (lf 139105000063164)) (node (node (lf 46732801122309) (lf 131955623329876) (lf 46732801122309) (lf 46732801122309)) (lf 106115288703145) (lf 16980353237) (lf 3522869)) (node (lf 1351717) (lf 106115624272048) (lf 136904835899561) (lf 3359079)) (node (lf 483375) (lf 1794243) (lf 1657386792527724592) (lf 1573022))) (node (node (node (lf 92918464454791) (lf 15772074038) (lf 92918464454791) (lf 92918464454791)) (lf 12282405043) (lf 990909030104334484) (lf 3293443)) (node (node (lf 118208171532435) (lf 15435915366) (lf 118208171532435) (lf 118208171532435)) (lf 12819325107) (lf 14832836817) (lf 3211591)) (node (lf 125906229469349) (lf 46734143692805) (lf 1941613) (lf 3539313)) (node (lf 3288702989) (lf 14832738501) (lf 2056439) (lf 12080930868)))) (node (node (node (node (lf 873787397950718084) (lf 16107044899) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449485359) (lf 14966972615) (lf 136905708339416)) (node (node (lf 7674638247921714299016) (lf 14362001475) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 828761849185206420) (lf 16711885015) (lf 3490077)) (node (lf 119859250970779) (lf 139100905971885) (lf 130307766132901) (lf 3391829)) (node (lf 127005875314855) (lf 56629748359175) (lf 8855504637150434525356) (lf 3441023))) (node (node (node (lf 11074183301) (lf 11275165736) (lf 11074183301) (lf 11074183301)) (lf 16040452239) (lf 16174948497) (lf 2072701)) (node (node (lf 1220629) (lf 15301640264) (lf 1220629) (lf 1220629)) (lf 7010591510958326464662) (lf 1810525) (lf 3244331)) (node (lf 999903581552459918) (lf 105015642808479) (lf 8781695141208057757862) (lf 3318163)) (node (lf 101716168335525) (lf 12101424440460528091144) (lf 1080995317913796782) (lf 15302000740))) (node (node (node (lf 11208417415) (lf 131953475846196) (lf 11208417415) (lf 11208417415)) (lf 132503030800529) (lf 51132995624981) (lf 7449862207)) (node (node (lf 116558232961156) (lf 126458199326806) (lf 116558232961156) (lf 116558232961156)) (lf 864792845495992488) (lf 1826911) (lf 3473719)) (node (lf 29139809902597) (lf 581699) (lf 1117020816129425576) (lf 3506535)) (node (lf 1417379) (lf 5436448837) (lf 1085498367919587536) (lf 14228373588))) (node (node (node (lf 95117487743109) (lf 1572931) (lf 95117487743109) (lf 95117487743109)) (lf 12282388627) (lf 52232641470487) (lf 3449251)) (node (node (lf 118209782210711) (lf 138553901154406) (lf 118209782210711) (lf 118209782210711)) (lf 16845856923) (lf 14899970256) (lf 3408201)) (node (lf 6641602578041397330052) (lf 97926090784102505085681668) (lf 68727060930605) (lf 3506547)) (node (lf 7315365933) (lf 14832738445) (lf 2056419) (lf 1573027))))) (node (node (node (node (node (lf 155655) (lf 14227767331) (lf 155655) (lf 155655)) (lf 15906250925) (lf 6376005711) (lf 1728691)) (node (node (lf 112161729912964) (lf 15302393956) (lf 112161729912964) (lf 112161729912964)) (lf 1387141674136125476) (lf 1540282755446259734) (lf 3383707)) (node (node (lf 188425) (lf 16912449643) (lf 188425) (lf 188425)) (lf 8389107771) (lf 106993846205060452603936802) (lf 3162443)) (node (lf 30239321546759) (lf 125907840311429) (lf 110016824881924623630434348) (lf 3219847))) (node (node (node (lf 2483200005) (lf 16912769148) (lf 2483200005) (lf 2483200005)) (lf 7449600047) (lf 16040714383) (lf 2056315)) (node (node (lf 1812111379) (lf 15436636262) (lf 1812111379) (lf 1812111379)) (lf 34638307680279) (lf 8255152219) (lf 3227943)) (node (lf 4093861909) (lf 1135012671898681516) (lf 1062975421309026468) (lf 3359063)) (node (lf 127005875298439) (lf 127008023109831) (lf 62129856897103) (lf 1179683))) (node (node (node (lf 2617319431) (lf 100067638165556) (lf 2617319431) (lf 2617319431)) (lf 1369121227842879528) (lf 5704933395) (lf 1711436586065559612)) (node (node (lf 434197) (lf 2031688) (lf 434197) (lf 434197)) (lf 9076653868811560468630) (lf 6241820749) (lf 3211569)) (node (lf 319523) (lf 106115691421873) (lf 136904835916005) (lf 3342691)) (node (lf 128105521225897) (lf 1695949) (lf 62129856946225) (lf 2031760))) (node (node (node (lf 2751537159) (lf 13087719478) (lf 2751537159) (lf 2751537159)) (lf 3691421747) (lf 1531270608053633044) (lf 1720442135247568958)) (node (node (lf 5838659603) (lf 138552827412566) (lf 5838659603) (lf 5838659603)) (lf 4094124083) (lf 14967070879) (lf 3277119)) (node (lf 55528894275589) (lf 1728707) (lf 909419) (lf 3342703)) (node (lf 1925295) (lf 7315628109) (lf 1007715) (lf 1925278)))) (node (node (node (node (lf 1335429) (lf 15301640227) (lf 1335429) (lf 1335429)) (lf 12684992653) (lf 7449862223) (lf 16712130743)) (node (node (lf 113810124972175) (lf 16107700336) (lf 113810124972175) (lf 113810124972175)) (lf 101716973740197) (lf 8191327264458147414166) (lf 3490067)) (node (node (lf 1270064576834265106) (lf 16913465468) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 8389107757) (lf 55531981545509) (lf 3293515)) (node (lf 56628540137479) (lf 1026932878448541828) (lf 132507057823917) (lf 3441021))) (node (node (node (lf 9463472261) (lf 11274838056) (lf 9463472261) (lf 9463472261)) (lf 11879702671) (lf 62127843418185) (lf 1007707)) (node (node (lf 12013707411) (lf 16107724912) (lf 12013707411) (lf 12013707411)) (lf 1396146124410372118) (lf 16846135515) (lf 3408169)) (node (lf 761869) (lf 1432179320012849198) (lf 1612349146651181094) (lf 3490135)) (node (lf 1384489) (lf 963883583311200390) (lf 7449927759) (lf 12214992950))) (node (node (node (lf 4765048839) (lf 12080185396) (lf 4765048839) (lf 4765048839)) (lf 132504104607919) (lf 14430150867) (lf 139105067180253)) (node (node (lf 5704687637) (lf 126458065109076) (lf 5704687637) (lf 5704687637)) (lf 106115288719529) (lf 16980353243) (lf 3424565)) (node (lf 1368227) (lf 869299194305118384) (lf 136904835915945) (lf 3457381)) (node (lf 8560081976655523119240) (lf 1695939) (lf 1657386792662171696) (lf 11275583528))) (node (node (node (lf 4899020805) (lf 125356540198966) (lf 4899020805) (lf 4899020805)) (lf 3691405331) (lf 990910679573217476) (lf 3227907)) (node (node (lf 47832446984211) (lf 131956697071716) (lf 47832446984211) (lf 47832446984211)) (lf 12685107379) (lf 122610245099679) (lf 3227973)) (node (lf 99517413531813) (lf 55530505183301) (lf 1958123) (lf 3457393)) (node (lf 1417261) (lf 14832771277) (lf 811059) (lf 11274616867)))) (node (node (node (node (lf 1597575) (lf 1925155) (lf 1597575) (lf 1597575)) (lf 1433647) (lf 14966989007) (lf 136905775456441)) (node (node (lf 927837190414786694) (lf 1597512) (lf 927837190414786694) (lf 927837190414786694)) (lf 103915996881045) (lf 9076798001593970114710) (lf 3490073)) (node (lf 120409073868947) (lf 106115557138605) (lf 1603340847750348836) (lf 3244369)) (node (lf 100617059377319) (lf 56630151028807) (lf 139104127590573) (lf 3359103))) (node (node (node (lf 10000375941) (lf 117659019165736) (lf 10000375941) (lf 10000375941)) (lf 16040452263) (lf 132505178595473) (lf 16980598971)) (node (node (lf 12013756563) (lf 16913031292) (lf 12013756563) (lf 12013756563)) (lf 105015777091751) (lf 14698569883) (lf 3522857)) (node (lf 855771350710796430) (lf 106115691372703) (lf 131407143297191) (lf 3440987)) (node (lf 1333088032240467976) (lf 40136939708425) (lf 132507192058031) (lf 1179720))) (node (node (node (lf 13355786375) (lf 126455917625396) (lf 13355786375) (lf 13355786375)) (lf 132504104607917) (lf 14430134419) (lf 139104999932092)) (node (node (lf 117110136283283) (lf 16644735060) (lf 117110136283283) (lf 117110136283283)) (lf 136902151184565) (lf 16980353229) (lf 3359031)) (node (lf 29140078370853) (lf 106115490054320) (lf 136905372803241) (lf 3408231)) (node (lf 876603) (lf 1925339) (lf 132507192107217) (lf 1294403))) (node (node (node (lf 92918464454789) (lf 131953610063926) (lf 92918464454789) (lf 92918464454789)) (lf 12550840499) (lf 990910679573102740) (lf 3326211)) (node (node (lf 118209782145171) (lf 15772467302) (lf 118209782145171) (lf 118209782145171)) (lf 12819325083) (lf 122060556402896) (lf 3227975)) (node (lf 125905424130181) (lf 55530236715013) (lf 68727060930661) (lf 3359091)) (node (lf 7315267629) (lf 15906480325) (lf 2023651) (lf 12214255651)))) (node (node (node (node (lf 1089541) (lf 16107462768) (lf 1089541) (lf 1089541)) (lf 4228243495) (lf 16040714439) (lf 136905708339384)) (node (node (lf 936845489248256140) (lf 14362894422) (lf 936845489248256140) (lf 936845489248256140)) (lf 846776247694688404) (lf 16711885013) (lf 3178789)) (node (lf 119859250946194) (lf 864795044787683500) (lf 128108474179749) (lf 3424597)) (node (lf 127004935774343) (lf 56630687948871) (lf 9298240007368015970476) (lf 3473791))) (node (node (node (lf 13221666949) (lf 15771959336) (lf 13221666949) (lf 13221666949)) (lf 8781505959783715618958) (lf 1080978823360118928) (lf 68727732019293)) (node (node (lf 172051) (lf 15435874376) (lf 172051) (lf 172051)) (lf 9076653869361651925158) (lf 68725718605909) (lf 3309867)) (node (lf 999903581552427150) (lf 864796144299327662) (lf 9076843046387410583718) (lf 3514795)) (node (lf 101716705222823) (lf 1477220814650114056) (lf 1080995317913600174) (lf 15436218470))) (node (node (node (lf 13355901063) (lf 16644472884) (lf 13355901063) (lf 13355901063)) (lf 132504104607889) (lf 46734814781461) (lf 210014909087838)) (node (node (lf 116560313360530) (lf 14362173526) (lf 116560313360530) (lf 116560313360530)) (lf 1116994424628740264) (lf 6376087639) (lf 3506487)) (node (lf 55528894308389) (lf 680003) (lf 1117024664621465768) (lf 3539303)) (node (lf 1532077) (lf 6241787981) (lf 1085498367919587504) (lf 14362591318))) (node (node (node (lf 112709673787525) (lf 1597632) (lf 112709673787525) (lf 112709673787525)) (lf 6863008549520194945170) (lf 52232641372183) (lf 3482023)) (node (node (lf 118209782145159) (lf 16107044971) (lf 118209782145159) (lf 118209782145159)) (lf 9224227824150620029082) (lf 14899937488) (lf 3424585)) (node (lf 8412490009117514285188) (lf 97926681079912863791333380) (lf 62129722466349) (lf 3539315)) (node (lf 7315234829) (lf 15906480269) (lf 2056403) (lf 1335363))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14228414548) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992677) (lf 6375989319) (lf 1126035161941164210)) (node (node (lf 87420906365063) (lf 15436611686) (lf 87420906365063) (lf 87420906365063)) (lf 1387141674136125460) (lf 119311441649815) (lf 3244301)) (node (node (lf 172041) (lf 16913358972) (lf 172041) (lf 172041)) (lf 4094074925) (lf 15504023779) (lf 3195211)) (node (lf 56628540153895) (lf 125908377182341) (lf 110016824868412175078228012) (lf 3375485))) (node (node (node (lf 4630683653) (lf 98967321215016) (lf 4630683653) (lf 4630683653)) (lf 91277957943850287122137102) (lf 8781650092566125265038) (lf 1024123)) (node (node (lf 82814444134824463330082835) (lf 1925187) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 34638307581975) (lf 6376087635) (lf 3309863)) (node (lf 172045) (lf 1564735) (lf 1062977070777794724) (lf 3408215)) (node (lf 6715398561535624495238) (lf 118211393151111) (lf 62129856897071) (lf 1335440))) (node (node (node (lf 4764803079) (lf 12886376500) (lf 4764803079) (lf 4764803079)) (lf 1369155862660497452) (lf 6107619411) (lf 14020088513050138345532)) (node (node (lf 696341) (lf 16912449608) (lf 696341) (lf 696341)) (lf 106115288719541) (lf 8389369941) (lf 3277107)) (node (lf 417827) (lf 106115691389105) (lf 128108608659625) (lf 3375461)) (node (lf 128105521160329) (lf 1679555) (lf 62129856716849) (lf 16912613500))) (node (node (node (lf 4899020807) (lf 12214403126) (lf 4899020807) (lf 4899020807)) (lf 3959857203) (lf 12544200348022960848916) (lf 3162371)) (node (node (lf 3691175943) (lf 126459138850916) (lf 3691175943) (lf 3691175943)) (lf 4228341787) (lf 14967038159) (lf 3350935)) (node (lf 88253503491431971867082756) (lf 1859779) (lf 876643) (lf 3375473)) (node (lf 1532067) (lf 7315496973) (lf 1007699) (lf 16107421808)))) (node (node (node (node (lf 1597573) (lf 15302156388) (lf 1597573) (lf 1597573)) (lf 15906349229) (lf 7449731087) (lf 16577781975)) (node (node (lf 113811198713999) (lf 2031808) (lf 113811198713999) (lf 113811198713999)) (lf 103916265447589) (lf 9076798002144061571222) (lf 3375385)) (node (lf 102815008776339) (lf 106115557187765) (lf 1603340847750594628) (lf 3342667)) (node (lf 88858040197222780681601030) (lf 1026937276495052932) (lf 139104396091597) (lf 3473789))) (node (node (node (lf 10000343173) (lf 13087604776) (lf 10000343173) (lf 10000343173)) (lf 16040468655) (lf 1513271052884099148) (lf 1007675)) (node (node (lf 14161191059) (lf 2031683) (lf 14161191059) (lf 14161191059)) (lf 1396149973036613654) (lf 14832853147) (lf 3424553)) (node (lf 761917) (lf 106115691405495) (lf 1612345298024710182) (lf 3539287)) (node (lf 26940786663461) (lf 1035941177349128326) (lf 7449927727) (lf 1573008))) (node (node (node (lf 9597689991) (lf 116560312827956) (lf 9597689991) (lf 9597689991)) (lf 132503030849681) (lf 14698586323) (lf 139105067180221)) (node (node (lf 3556941829) (lf 14227955796) (lf 3556941829) (lf 3556941829)) (lf 136902151184567) (lf 139103053766869) (lf 3473717)) (node (lf 1466531) (lf 106115624304824) (lf 136905372803301) (lf 3506533)) (node (lf 8560118005452542083208) (lf 1794255) (lf 13577312605488510795824) (lf 12080889908))) (node (node (node (lf 40134925950981) (lf 126456051843126) (lf 40134925950981) (lf 40134925950981)) (lf 3959840787) (lf 990910679573217428) (lf 3252619)) (node (node (lf 47832446984199) (lf 16644866148) (lf 47832446984199) (lf 47832446984199)) (lf 12685107355) (lf 122609976598687) (lf 3293509)) (node (lf 125905692598437) (lf 42336097181701) (lf 1925347) (lf 3482023)) (node (lf 3288703013) (lf 15906513101) (lf 679987) (lf 11275624488)))) (node (node (node (node (lf 1335443) (lf 1335403) (lf 1335443) (lf 1335443)) (lf 3288719399) (lf 16040730831) (lf 136905775325369)) (node (node (lf 927837191354310790) (lf 14227767363) (lf 927837191354310790) (lf 927837191354310790)) (lf 846777897163571364) (lf 14564384981) (lf 3522841)) (node (lf 102265185853586) (lf 139101174472885) (lf 130307766132963) (lf 3293521)) (node (lf 127005338443943) (lf 56630687899719) (lf 130307497500845) (lf 3383707))) (node (node (node (lf 11074117765) (lf 125355600674856) (lf 11074117765) (lf 11074117765)) (lf 12819226767) (lf 16174948557) (lf 16846119099)) (node (node (lf 14161240211) (lf 14227767368) (lf 14161240211) (lf 14161240211)) (lf 101717107859607) (lf 16846119067) (lf 3162411)) (node (lf 999886538786652302) (lf 106115691307167) (lf 9076870068535266394310) (lf 3490139)) (node (lf 1333091880732508168) (lf 44535120437257) (lf 131407143362735) (lf 14228258900))) (node (node (node (lf 11208351879) (lf 12080472116) (lf 11208351879) (lf 11208351879)) (lf 106114751733905) (lf 8043744303020015894674) (lf 139104060407996)) (node (node (lf 117110136283269) (lf 138552693194836) (lf 117110136283269) (lf 117110136283269)) (lf 136901614280873) (lf 139103053717709) (lf 3408183)) (node (lf 24741763391493) (lf 1597507) (lf 1117024664621465828) (lf 3424615)) (node (lf 10994736881380318609442) (lf 1053962173398220994) (lf 132507192107185) (lf 1597598))) (node (node (node (lf 92368171745412) (lf 16644489270) (lf 92368171745412) (lf 92368171745412)) (lf 12148170899) (lf 1761367) (lf 3350935)) (node (node (lf 100615985488007) (lf 131956831289446) (lf 100615985488007) (lf 100615985488007)) (lf 16845889723) (lf 122060556402896) (lf 3342663)) (node (lf 125906229502117) (lf 55531042086981) (lf 62129722662989) (lf 3391859)) (node (lf 4094009381) (lf 13758931085) (lf 2023635) (lf 12215148598)))) (node (node (node (node (lf 1409359877) (lf 2031651) (lf 1409359877) (lf 1409359877)) (lf 3154436111) (lf 13893165199) (lf 136905708208312)) (node (node (lf 936845489248256136) (lf 15301640259) (lf 936845489248256136) (lf 936845489248256136)) (lf 846777897163456660) (lf 136354006221012) (lf 3227941)) (node (lf 981886983952621714) (lf 1135012671898730676) (lf 1062977070778040516) (lf 3473749)) (node (lf 100617059360903) (lf 56630687883271) (lf 9298226494919463764140) (lf 3506559))) (node (node (node (lf 13221798021) (lf 131952670539816) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 1728595) (lf 68726792364093)) (node (node (lf 3556941843) (lf 876616) (lf 3556941843) (lf 3556941843)) (lf 9076653869361651925142) (lf 6241869909) (lf 3326251)) (node (lf 8191210140077751713934) (lf 864796144299262110) (lf 9076870068535266164902) (lf 3195235)) (node (lf 128104984289445) (lf 1477224663142154248) (lf 1076488969238724782) (lf 1179755))) (node (node (node (lf 13356032135) (lf 138550545711156) (lf 13356032135) (lf 13356032135)) (lf 8855301943827497320616) (lf 51132995510293) (lf 210014909087806)) (node (node (lf 116560313360516) (lf 15772336214) (lf 116560313360516) (lf 116560313360516)) (lf 1116998273120780456) (lf 6376054863) (lf 3522871)) (node (lf 55528088969221) (lf 811075) (lf 1117024664621449384) (lf 3178861)) (node (lf 1925293) (lf 7315529805) (lf 1085498367919390896) (lf 15302115428))) (node (node (node (lf 112711552868493) (lf 1572936) (lf 112711552868493) (lf 112711552868493)) (lf 1482805) (lf 1540282755446358086) (lf 3514795)) (node (node (lf 819742003734659206) (lf 16108052592) (lf 819742003734659206) (lf 819742003734659206)) (lf 1548349) (lf 14765719760) (lf 3457353)) (node (lf 1368103) (lf 97926681115943859833552900) (lf 68726792429645) (lf 3252619)) (node (lf 11879686309) (lf 8707854109071898083468) (lf 2056371) (lf 1597603))))) (node (node (node (node (node (lf 1106053) (lf 14362001443) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 7449731143) (lf 16712130791)) (node (node (lf 96216999387271) (lf 1572971) (lf 96216999387271) (lf 96216999387271)) (lf 1387137825643986964) (lf 135804250415255) (lf 3358995)) (node (node (lf 153933104447496) (lf 16644964464) (lf 153933104447496) (lf 153933104447496)) (lf 68723570810925) (lf 8634112179769926238370) (lf 3244363)) (node (lf 56627600613383) (lf 1026937276964839618) (lf 139104396091621) (lf 3391869))) (node (node (node (lf 4630814725) (lf 100066832859176) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 1712209) (lf 8389615707)) (node (node (lf 10134659219) (lf 1597547) (lf 10134659219) (lf 10134659219)) (lf 1396149973036711974) (lf 104576584825608357357961242) (lf 3326247)) (node (lf 499733) (lf 4228341815) (lf 1892455) (lf 3424599)) (node (lf 8486285992611741450374) (lf 127007486173319) (lf 7584211023) (lf 11275468840))) (node (node (node (lf 2617434119) (lf 12080144436) (lf 2617434119) (lf 2617434119)) (lf 106114751783081) (lf 5839151123) (lf 14020088513050138345532)) (node (node (lf 3556941829) (lf 117661971955796) (lf 3556941829) (lf 3556941829)) (lf 101717107974313) (lf 8389369933) (lf 3375413)) (node (lf 811043) (lf 106115557171377) (lf 136905372803303) (lf 3391845)) (node (lf 6789194545579406164104) (lf 1794253) (lf 62129722499121) (lf 1294371))) (node (node (node (lf 40134925950983) (lf 116560447045686) (lf 40134925950983) (lf 40134925950983)) (lf 3557187603) (lf 1531274456545656852) (lf 3187075)) (node (node (lf 5838659591) (lf 15301697636) (lf 5838659591) (lf 5838659591)) (lf 94905178124558541550665754) (lf 14967038111) (lf 3547567)) (node (lf 88255274378863047984037892) (lf 1613893) (lf 1007723) (lf 3408241)) (node (lf 1925307) (lf 100344827939109294114897932) (lf 1007667) (lf 2031774)))) (node (node (node (node (lf 1204359) (lf 15435874339) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 100949364644900102929432590) (lf 16577781943)) (node (node (lf 96217938911367) (lf 16913006716) (lf 96217938911367) (lf 96217938911367)) (lf 103916265447573) (lf 9076770979996205891734) (lf 3408153)) (node (lf 120407194820755) (lf 139101174472891) (lf 1603340847750594596) (lf 3490125)) (node (lf 88859811084653856798556166) (lf 1630279) (lf 139104396091565) (lf 3506557))) (node (node (node (lf 11074084997) (lf 11274879016) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 16174948559) (lf 8255135803)) (node (node (lf 10403111059) (lf 2031811) (lf 10403111059) (lf 10403111059)) (lf 11437260579116744491030) (lf 14967070931) (lf 3457321)) (node (lf 10478164998019837231116) (lf 106115691405471) (lf 1612349146650951718) (lf 3359067)) (node (lf 22542605918217) (lf 1035945575395639430) (lf 110620845065368920025317422) (lf 1179715))) (node (node (node (lf 10134560903) (lf 117659824472116) (lf 10134560903) (lf 10134560903)) (lf 106114751766697) (lf 14295916691) (lf 139105000063196)) (node (node (lf 5704687637) (lf 15772319828) (lf 5704687637) (lf 5704687637)) (lf 136901614297257) (lf 14832804045) (lf 3506485)) (node (lf 1859747) (lf 106115624304816) (lf 132506789388457) (lf 3539301)) (node (lf 8560118009301034107016) (lf 1925327) (lf 1657386792661942320) (lf 12215107638))) (node (node (node (lf 4899282953) (lf 12214689846) (lf 4899282953) (lf 4899282953)) (lf 92484965266054652776169490) (lf 972894631594852500) (lf 3260675)) (node (node (lf 100615985488019) (lf 138553766936676) (lf 100615985488019) (lf 100615985488019)) (lf 16845873339) (lf 14967087321) (lf 3342661)) (node (lf 99517145063557) (lf 55531042054213) (lf 2056427) (lf 3506545)) (node (lf 4094042157) (lf 14027432077) (lf 1666398938913718322) (lf 12080021539)))) (node (node (node (node (lf 1597587) (lf 1925283) (lf 1597587) (lf 1597587)) (lf 4228259887) (lf 14027448463) (lf 136904835801273)) (node (node (lf 936828446616682632) (lf 14228676692) (lf 936828446616682632) (lf 936828446616682632)) (lf 846777897163571348) (lf 136903762043093) (lf 3244315)) (node (lf 119857371898002) (lf 139101174472877) (lf 130307766132933) (lf 3375445)) (node (lf 100616656707719) (lf 47833655336967) (lf 139104127393965) (lf 3408255))) (node (node (node (lf 13221601413) (lf 126455112319016) (lf 13221601413) (lf 13221601413)) (lf 16040583343) (lf 14027432081) (lf 1135045110511911098)) (node (node (lf 7748434236364146507923) (lf 14362001480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105015642742935) (lf 9224371956933029675162) (lf 3195179)) (node (lf 999903581552459926) (lf 105015911309471) (lf 9076870068535266394278) (lf 3211615)) (node (lf 1333091880732491784) (lf 1477224663142154308) (lf 1080995317913796814) (lf 14362476630))) (node (node (node (lf 13355835527) (lf 15772057652) (lf 13355835527) (lf 13355835527)) (lf 132504104607913) (lf 1744981) (lf 8255168575)) (node (node (lf 98966046916740) (lf 125358687682646) (lf 98966046916740) (lf 98966046916740)) (lf 136902151184553) (lf 1135028616763703500) (lf 3424567)) (node (lf 55528357437477) (lf 565315) (lf 1080992019110461608) (lf 3457383)) (node (lf 1433773) (lf 1679437) (lf 132507057856721) (lf 1294408))) (node (node (node (lf 1207006484530044932) (lf 138550679928886) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 12550856883) (lf 52232641470535) (lf 3416479)) (node (node (lf 118208171532423) (lf 16644882534) (lf 118208171532423) (lf 118208171532423)) (lf 12550824091) (lf 14899970264) (lf 3375433)) (node (lf 125906229436549) (lf 55531042021381) (lf 68727060930637) (lf 3424627)) (node (lf 7315234853) (lf 15906611405) (lf 2023603) (lf 1572899)))) (node (node (node (node (lf 2483101701) (lf 2031779) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 16040845519) (lf 1121531562716496056)) (node (node (lf 936845489248239752) (lf 15302418532) (lf 936845489248239752) (lf 936845489248239752)) (lf 1499191) (lf 1794139) (lf 3309861)) (node (lf 221205) (lf 1135012671898730668) (lf 1062977070778040484) (lf 3490133)) (node (lf 127005875364007) (lf 98531217785703672605851654) (lf 1957999) (lf 3539327))) (node (node (node (lf 7231862348606289805445) (lf 16644374568) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62125695688745) (lf 5839167571) (lf 1711436586065690716)) (node (node (lf 5704425491) (lf 1925192) (lf 5704425491) (lf 5704425491)) (lf 9076626847213796245654) (lf 8389369947) (lf 3457327)) (node (lf 1335331) (lf 860289795624386718) (lf 9076870067985174806694) (lf 3228003)) (node (lf 101716168319113) (lf 1477224663142137864) (lf 1974385) (lf 1925264))) (node (node (node (lf 7305658333200028598407) (lf 12886392886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8855234388183685070992) (lf 1531274456545771588) (lf 210014908956734)) (node (node (lf 1237015) (lf 131955757547606) (lf 1237015) (lf 1237015)) (lf 1531963) (lf 1576312102422495310) (lf 3391803)) (node (lf 29140078338053) (lf 1614019) (lf 1925227) (lf 3309933)) (node (lf 1433763) (lf 6241755205) (lf 1085498367650955440) (lf 15436333158))) (node (node (node (lf 112711552835717) (lf 14228652116) (lf 112711552835717) (lf 112711552835717)) (lf 33538661834789) (lf 1540282755446358038) (lf 3522821)) (node (node (lf 963857191810515078) (lf 2031723) (lf 963857191810515078) (lf 963857191810515078)) (lf 4094124085) (lf 1859683) (lf 3490121)) (node (lf 30239724216359) (lf 125908377247941) (lf 68726792429613) (lf 3449251)) (node (lf 12685025453) (lf 1695823) (lf 1859795) (lf 589859))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb02486c39508f9 0xaf215cc2b90bee 0x189432f42c184e2 0x244621f847e921f) (w 0x244e31f85e508bd 0x19e433d878b0e3a 0xdbc28987490e96 0x1e243a349158ae6)) (q (w 0xa1248cc767122f 0x2476131891b8196 0x1bdc48fc7950e45 0x14b42f582aa9243) (w 0x19ec33e87570db6 0x61424187290e56 0x1e54369467b872a 0x1e1a492c68d1247))) (q (q (w 0x5fc15349278f12 0x1ae40b381d50652 0x19ac333866d0d36 0x24a494c0050cca) (w 0x180429b492b8472 0x168432e492d8bee 0x161c01d838a925f 0x18c4327846b08da)) (q (w 0xbb408e4931889a 0x24d648f868c9267 0x1b6c32f85e70551 0x1cac33c867d0f32) (w 0x138c1ea49378e4e 0x17b423f493989d2 0x193c2fd846c9277 0x24fe13182a8927b)))) (q (q (q (w 0x1e4a4a0c43f08c1 0x25163c289438f2a 0x122e24585f50921 0x18fc248c9270ecd) (w 0x30c14249478b92 0x9e413b811a9293 0x25362f186629297 0x216442e858710a1)) (q (w 0x25462f8864e929f 0x254e197833503d1 0x1c5a4aac5010a51 0x14a24abc7230f2a) (w 0x1e0c382494d929a 0x256e4ab846292b3 0x1dce34187730bdd 0x1ca24aec77f0d95))) (q (q (w 0x1b1a4afc7570eda 0x1e2438c49619246 0x22342a8888292c7 0x1b2414349659052) (w 0x189432d49678cee 0x25ae00e828692d3 0xa1a4b6c77f0e35 0x25be38f867d0d9e)) (q (w 0x196a4b8c4e70919 0x25d623e89738bca 0x7a24bbc6250cb9 0x5240b5817111d2) (w 0x25ee3ca878492f3 0xa9a4bec24f03d1 0xd4a10ec221043a 0x1b4c153422184ae))))) (q (q (q (q (w 0x2606131828692ff 0x19524c1c7950ec9 0x19f434c49858b0e 0x1aec39c870a8d33) (w 0x18724c3c1d50782 0x182c30e49898c12 0x34c13a82969317 0x10242068974931b)) (q (w 0x103618a86528813 0x25d625c82fd0ca5 0x1af60ea86750d79 0x11f24c7c5eb0a21) (w 0x18cc0f44991871e 0x19862d086609327 0x1b224cac1fd03d1 0x22bc00c49978f12))) (q (q (w 0x1cec36748af903e 0x25bc23149998e3e 0x266e3b6871c92df 0x1444231899d8e96) (w 0x26860c982b8933f 0x186a4d1c73b0e3d 0x15c432a49a585aa 0x26a610181e8934f)) (q (w 0x1d144d5c7950ea1 0x26be31884b6935b 0x7524d8c5ed08c5 0x260c3c946bb8d76) (w 0x194a4d9c65d1307 0x1f5400c49b58be2 0x184415f47c98f92 0x25764ae878a8fab)))) (q (q (q (w 0x190a4dbc77f0f15 0x26ee14489b992ba 0x19024dec6250c85 0x1e2435549bf8c4a) (w 0x18d430249c18d92 0x27162f682849387 0x1e64393c77f0e4d 0x1dfc37d49c788fa)) (q (w 0x1e643bf86d69393 0x19aa4e5c2a70daf 0x1435c89cd8efa 0x1484104859a939f) (w 0xc640f449d18a3a 0x1ab63bf86ac93a7 0x1c1a4e9c31113a5 0x27361e08005139a))) (q (q (w 0x19024eac2630505 0x1df438349d78f0e 0x276e138829893b3 0x277638c87890df1) (w 0x147a341c68312fd 0x17ac153497f8b22 0x278613182a693bf 0x14424f1c1710a3d)) (q (w 0xbcc19d49e582b6 0x19ca19dc13b026a 0x9d405b46738cea 0x19d62f4850c816f) (w 0x19dc38c874708be 0x279e10281e88e8f 0xb0414c8297066e 0x9dc30249e984e2)))))) (q (q (q (q (q (w 0x1cae39d872a93d7 0x9dc0f449ed8db6 0x27c6312863e93df 0x144a4f9c6310c09) (w 0xdbc43e49f582b6 0xbf41a749f79106 0x21ac2b9887293f3 0x27f624b861893f7)) (q (w 0x6ee11381bb0349 0x275a4f6c9ed0555 0x1bfa4ebc5710cee 0x1a0434a49ff8e76) (w 0x280603783bc8d2b 0x1e2a501c36f08bd 0x18fc2338a0592da 0x190c2f28460940f))) (q (q (w 0x19e433e878b0e3e 0x12365c6cb0d9e 0x190a335c66d0cd6 0xbf448e466d8612) (w 0x19e438d84609413 0x190c142878b0bda 0x27741dc46798d96 0x89c1a5471b88ce)) (q (w 0x5f40d94a0b845e 0x8bc113834e941b 0x284621385de941f 0x284e45c85731181) (w 0xeea4e1c4511385 0xdbc4284a1580de 0xdbc4324a179096 0xf8431f4a1990d6)))) (q (q (q (w 0x67c4f782bc9437 0x32c42149ef8296 0x287e0628466943b 0x1812510c2710529) (w 0x9c442b4a2385ea 0x1ace34086b2944b 0x1a0436e4a27836a 0xd24192865c8dbb)) (q (w 0x2602514c23d0b86 0x1a043684a2b8196 0x1b463908a2b0d03 0x28b61bb83711171) (w 0x276a4e7c9cf03a9 0x1b2c1424a2f8592 0x752518c5e70d97 0x281423046b98d72))) (q (q (w 0x179431f4a338c7e 0x28d638b878508c2 0xf0251bc5e30a19 0xc340f447078e0e) (w 0x1dae3b6876a9473 0x1a3a51dc36f076d 0x1be251ec6c90f12 0x26c41434a3f922e)) (q (w 0x290633b86c90e32 0xa5a521c9170d55 0xbc03a4a458072 0x290652086f8948f) (w 0xa1a524c205052d 0x1db437e4a4b8196 0x9ea527c691149b 0x27742314a518166))))) (q (q (q (q (w 0x19dc38c846694a7 0x295e1648a2094ab 0xb0252cc06f0f4d 0x164c28f4a5b8592) (w 0x14841b3846294bb 0x2986062871a94bf 0x12531c9630d1d 0x6ca332c6670cca)) (q (w 0x1c64230466780de 0x1b1a532c68f0cee 0x1db43574a67923e 0x1202534c6910d5f) (w 0x27b42404a6b926a 0x29be3408a4a94db 0x29c60a081451495 0x5440ad85211105))) (q (q (w 0x6ee0a581ba94e7 0x29d644082cd10d1 0xaaa53bca3d050d 0xe142904a7984c6) (w 0x834177831e94f7 0x19f633e878e94fb 0x190a53fc15b0365 0x1b243c382850bce)) (q (w 0x37c09d46778cee 0x113c13c86048d93 0x191631286448f0f 0x1b4c540c7950d51) (w 0xc2406786ca8da7 0x2a0e05481348d97 0x1232542c5730c7d 0xbdc3024a878896)))) (q (q (q (w 0x256439b4a8985f2 0x8c404947378782 0x25663c78a848127 0xc7a51cc3131471) (w 0x78418f4a8b840a 0x76c191431f83ae 0x260c2e5431d863a 0x258414243238cb6)) (q (w 0x2a3e164861a951b 0x1484548c3f30a3d 0x2a561b384729527 0x11ba54bc41109e9) (w 0x13143654a998896 0x2a6e3ca87448d97 0x2a7618484c50cf1 0xa1c54fc5eb0a1d))) (q (q (w 0x2a8e50286429543 0xc2406784c51282 0x177c1f685da954b 0x2aa624b861e954f) (w 0x172a555c06f0369 0x4407f49b39366 0x17a42944aad802a 0x92451c4aaf8902)) (q (w 0x2502558c351069a 0xa52559c0c5098a 0x17dc55ac6510a32 0x2ade310861d0be2) (w 0x262255cc0a701b1 0x7f414a49898932 0x2aee10186510bfa 0x18942628aa308c1))))))) (q (q (q (q (q (q (w 0x2af62d0865a9547 0x1e4a55fc4c508c1 0x1dfc3cc47939536 0x2b0e24d861c9583) (w 0x2b1630385470c35 0x2b1e0eb81db0679 0x181c2a185050a75 0x2400380fe9593)) (q (w 0xd440ff834c9597 0x2b3e4ee83be959b 0x19044dbc9b70e91 0x13942444ad18a26) (w 0x9c45228a5695a7 0x11442708488948b 0x2b5e07988ae95ab 0x143456cc5e30c7d))) (q (q (w 0x2b760628aa295b7 0x2b7e488895708c1 0x28e2570c06f0f65 0x1d62571c315120a) (w 0x1c5c2304ae58e76 0x2b9e39184c50f2a 0x118a574c3670a45 0x25ec3a84aeb93ee)) (q (w 0x14042b9852b0c82 0x14bc4af848092f7 0x1bfe57286fe95db 0x76c139817b0529) (w 0x2bbe3c4875295cb 0x2bc602d805d057d 0x16ea579c1510539 0x28fc1dd4af58836)))) (q (q (q (w 0x16ac2d6898695ef 0xc0c26289bc95f3 0x2bf649083ba95f7 0x1da257fc5050a6d) (w 0x1d542e587698efe 0xca426d89869603 0x100c1ee8579064e 0x173c2e5865d0cb6)) (q (w 0x1e543bf87650f32 0x61429787510eaa 0x14aa581c5a10c4a 0x25ea580c5731602) (w 0x12024bdc6250b42 0x10fc1ca894112ae 0x14042d08b00960b 0x246648c85ca9603))) (q (q (w 0x172a583c5a10a51 0x28143234b098b42 0x1d22586c4651617 0x267428647498efe) (w 0x2b065608754961f 0x212442b89390f99 0xd4c12989529273 0x1db43ab4b11869a)) (q (w 0x1c6657787188eaf 0x2bbe21f8a1708c5 0x13ea589c42f09f5 0x139427d4b1589ce) (w 0x2a043a84b17885e 0x2a062b986408ea3 0x2b461b7857315a1 0x2c660be80df057d))))) (q (q (q (q (w 0x187a3a5c76d0e95 0x188258dc6070a86 0xba45454b1d8a8e 0x1bea545c299052e) (w 0x89c1a846fb8ed2 0xc4c51c89530ed3 0xd4c1288952963f 0x22411d4b21869a)) (q (w 0x2c7c4a982491647 0x2c7e59083131472 0xcb4198825303d1 0x14ea592c34d06a6) (w 0xaea593c17d071e 0x134406c4b29833e 0x2cae003800f0ca6 0x2a1a596c32d03d1))) (q (q (w 0x2e45794a87892a 0x2cbe2c3865095e7 0x2cc6465843f11b1 0x2cce46f83951181) (w 0x1c8a59ac5a10a55 0xdbc24085111536 0x2652391c501072a 0x14c29d49958452)) (q (w 0xa7413989949537 0x174259bc353052e 0xa5259cc63f0922 0x180414c4b3b8c02) (w 0x2cfe1f684fc967b 0x125a0c3fb0105 0x189459c46738ce6 0x1bf44cd845e9673)))) (q (q (q (w 0x266e192834c8dfb 0x92c51c4b4385fa 0xcc43b482ba968b 0x2d260d182be968f) (w 0xd4c1a883311471 0x2d361ca852e9697 0x190a19ec2e90679 0x5dc14c4b4f898a)) (q (w 0x2d4e11982ba96a3 0x9c4160822f057d 0x2d5e280852a96ab 0xb025acc60f1651) (w 0x2d5419e4b5b8c1e 0x292414c42c18582 0x292652983ba867b 0x2d760be83250571))) (q (q (w 0x4ea5afc2ef0c09 0x2d8619c82b90462 0x14b25b1c2270571 0x19425b2c3950a02) (w 0x7f412e4b678c46 0x2d544f482c084bb 0x2bb25b4c271052e 0x2a8a576c5a1072a)) (q (w 0xd425b5c0c5087e 0x1c06c4b6d92a6 0xaea5b8c00f16df 0xecc2314b7380b2) (w 0x1d563bf875496eb 0x7a25bbc4d108d9 0x2afa5bcc317061e 0x7841904b7b819e)))))) (q (q (q (q (q (w 0x141429a432183ae 0xcc45b1835096fb 0x2b7e21f8ade96c7 0x19225bfc6251549) (w 0x2b42324c71f0cfa 0x145c327467d8c4a 0xf044ec86ea8e3f 0x2c92568c37b13b3)) (q (w 0xd4a5a2cb4b168a 0x148a5a5c31304a6 0x2e0e3278b818bf2 0x2cdc2fe85690ca1) (w 0x2cde18a834d052e 0x2e16462836f11dd 0x2e1e01a820702f5 0x24a495c4231255))) (q (q (w 0x5245c3409380aa 0x9ee0a6827a970f 0x16f231bc56f0c6d 0x15ac2db45bd8ad6) (w 0x16e62b585b88b6f 0x141a1d6c3610759 0xd841d5450786ca 0xe1e1af83868757)) (q (w 0xe2222ac36308a9 0xd7c1c5438986be 0xe361af838c8717 0x6a20d2c14b0349) (w 0x52c0d341a98296 0xebe1b083ae834f 0x16622ddc56b0b75 0x15a42cd45998ad2)))) (q (q (q (w 0x16762b4859c8b37 0x5e20bdc14902f5 0x182c52d41798292 0x27f630489fc94b7) (w 0x2a3a528c2f714a1 0x18245544a8f8c16 0x29f63268a7c9553 0x2bd24cac1491329)) (q (w 0x15842c24af58ad6 0x160e2b085828b0b 0x6322c0c5610b01 0x50c0c8418d8286) (w 0x63e0a1818e8323 0xdf2137c14504dd 0xd5c1bd437d86ae 0xe861ac83a086f7))) (q (q (w 0x5921cfc359073d 0xd5c1bc41658282 0x16be2b185ae86f3 0x59a281c5650a05) (w 0x5040b441678282 0x29161648a4482d3 0x2aea5c4c2d31315 0x183c4f74abb8632)) (q (w 0x2a760678a9c93df 0x24c2572c1e515c9 0x1374204493187a2 0x2be62b18af88813) (w 0x24a24f4cb5513d1 0x19c400249298282 0x19a633480048ce3 0xa2002c66f0009))))) (q (q (q (q (w 0x1a1c05240298cfe 0x19fe34480a48cdf 0x752052c68b0149 0x1adc0ea46878d6a) (w 0x89635f822483ab 0xb9a137c6c504dd 0x1c0c1e042e78dbe 0x1a2e38283c08d13)) (q (w 0xf0235ac7090781 0x1c341e046b78e16 0xf9e38783e68783 0x129a207c711081d) (w 0x1cc425346bf8e5e 0x1b7e39a84a68d8b 0x140a253c733094d 0x1d0c28147038e7e))) (q (q (w 0x1c2639e85028e0b 0x17ba281c7410a05 0x1ddc2f7470b8eea 0x1c3e3bd85ee8e1b) (w 0x19ba2f7c7790bdd 0x1e54207466f8f2a 0x1afe3ca86be881f 0xb9a33fc7890cfd)) (q (w 0x1e2436242e78f12 0x1c2e3c4870a8d8b 0x1c32112c76d0449 0x1cec349470d8efe) (w 0x29639d80a48d27 0x1b7a1f3c73b07cd 0x1b9c01446df8e76 0x1a1e3c086868053)))) (q (q (q (w 0x19a2344c7810d11 0x1e0c0ea46698f06 0x1a2e3c1868a83ab 0x1a72373c7830e11) (w 0x1df4351469d8efa 0x1bae3be86ea8d47 0x1c0a379c77d0de5 0x1d8400247038efa)) (q (w 0x1ad63b086b4800b 0x1c52376c7390dd9 0x1ce433847098e72 0x1ade39c86b68ce3) (w 0x62353c6e50d4d 0xd8c00c43cb8796 0xd7e1af801886c7 0x62372c8a70031))) (q (q (w 0xd8400c435586aa 0xd961b2801886c3 0x621e2c3c50031 0x20b400c43d187a2) (w 0x1c5644f80188e23 0x62397c8930031 0x21ec00c4731912e 0x1cd645980188e67)) (q (w 0x6239cc8ab0031 0x218c00c473b9136 0x1cfe45180188e7b 0x623a0c8490031) (w 0x5c1ea40198f62 0x1d0e3fe83d4802f 0xf52006c00d07a9 0x205c3a140138026)))))))) (q (q (q (q (q (q (q (w 0x141e0a7850687ab 0x1b923a1c14d14a1 0x1fec1aa46e5902a 0xd960a7836486ab) (w 0x140a382c1470e09 0x51c3734503828e 0x1c0e0a387028dcf 0x1c52388c7ed0e21)) (q (w 0x20043974715901a 0x1cc640287308ec3 0x1cd2399c7f90e65 0x206c39c47359046) (w 0x1cee404873a8e73 0x1cfa39ec7f50e79 0x1fc43a0473f9022 0x663d280188e83))) (q (q (w 0x24c23b6c9ef0571 0x56c5504775878e 0x56c4c782828eef 0x99c13289ce8ef3) (w 0x1dee144828502b2 0xa6419e802f02f5 0x265c48b87788efb 0x4c00b88ae8ef3)) (q (w 0xa0a3bfc901001a 0x1e2c3408749153e 0x56c2b986410f22 0x1e0e307853a8f03) (w 0x1e7c3c4c6dd0551 0x166410686528f2b 0x11cc1f985fb0f4b 0x1ec6268893d08da)))) (q (q (q (w 0x15840f983e1130d 0x214a3fec50f0a22 0x19aa40bc84b072a 0x11fc2418447072e) (w 0x21642d08852905b 0x1e963d2864e9093 0x143a431c42f09e5 0xa0c2f186cd0e96)) (q (w 0x21ee2b9815b0f02 0xd3412482511659 0xcc41a8489386a6 0x224c5bc8249112f) (w 0x227e1b384709137 0x179e3c085e710f5 0x188c29f859f0cb9 0x37c24747818bf2))) (q (q (w 0x228e01c829490f7 0x7a4453cae504e6 0xd4c1a68abb0452 0x1ba41bc48ab966e) (w 0x249c56c850e9167 0x11044e64931922e 0x8242cc498f8886 0x1944329829507ee)) (q (w 0xa124f7c5f10bee 0x29464cb89631362 0x195432982031325 0x19e651886789327) (w 0x28c630484970c39 0x61e0c08187139d 0x5ea455c3151155 0xa5414b80390412))))) (q (q (q (q (w 0x2a7e32a86530bfa 0x229e13988a7052d 0x946128824903d1 0x14aa550c0e10cd5) (w 0x2b6628085a1030a 0x2d5a572c5fb091d 0xec06c4b2d830a 0x240412887c2966f)) (q (w 0x3142314b8b903e 0x2e3e1ad8357171b 0x161635b875f0b09 0x3845c8c26b0551) (w 0x2e5619982bc9727 0x184413882c501f2 0x2e6643a87e7172f 0x16625cdc2c51441))) (q (q (w 0xaa25cec65107ee 0x18cc3294b9f8bda 0x2e8e042813a9743 0xd525d2c1850a59) (w 0x11b25d3c0d301aa 0x14045834ba981aa 0x4c00b87329757 0xdbc1df4bad801a)) (q (w 0x60c1554baf80de 0x2ece16283489763 0xaf25d1c0f71745 0xccc5d94bb5858a) (w 0x51c287880a9767 0x3945504bb78282 0x2ee62b9850c9543 0xd5c1ae889d1162)))) (q (q (q (w 0x2ef63128a809777 0x190a5dfc5670c7d 0x27c25e0c3030c52 0x2e42374bc38af2) (w 0x27c62b989f0978b 0x2f1e07880f7115d 0x197256bc0fb15ad 0x117a5e4c2170432)) (q (w 0x160a5e5c35b06ae 0x2f362b086890eba 0x91612286870d81 0x160a5e7c0250a25) (w 0xb1414b4bd183e6 0xce45914bd384e2 0x2efe2b08bbe9647 0x2f560a181410365))) (q (q (w 0x2b6e2be83d915b5 0x2d5a5ebc0490a59 0x263a5ecc219042a 0x2f2c230846706ea) (w 0x102e205852897b7 0x2f5a5eec31517a5 0x14042864047808e 0x2f3e0ae8bce97af)) (q (w 0x2f7e16283151441 0xa6c5f0c5fd0ca5 0x158c32d4be3862a 0x112c2384be58ace) (w 0x2fa62b8864e97cf 0x2fae2bf81ef0c81 0x2ed25f6ca370c81 0xf41af4bb584e2)))))) (q (q (q (q (q (w 0x2fc60cf82c297df 0x6ca5f9c58f02f5 0x4c38a40238046 0xaaa5fac00d002e) (w 0x29a40db4bf7835e 0xc544118ae294d3 0x2fbe0a48bee95c7 0x2eb25fcc4d90915)) (q (w 0xe3c5fc4bad9112 0x15942864bf981be 0x18b432e4bfb8ac2 0x22c219809a97fb) (w 0x16cc0cf853697ff 0x34009873a9803 0x26f2601c8dd002e 0x110422f4c0585fa))) (q (q (w 0x30261b983ba980f 0x1432605c1850365 0x15f41ec863f136e 0x303612d834e936f) (w 0x140459684070a59 0xca435d4c0f830a 0x37c1c7848a9823 0x229e17788a69827)) (q (w 0xfc41c54c158c6e 0x24069846d08de 0x30663198650982f 0xb245108a4502f5) (w 0x54417e8a569837 0xb045638c1a983b 0x341c542c194b6 0x11b423783f1158f)))) (q (q (q (w 0x308636e875a983f 0x1442341c6830d51 0x5040a38bd51486 0x1c745268a149487) (w 0x112c24b846c97ab 0x21ee1c7887a9847 0x13ae27584ed1759 0x2c7c55882371471)) (q (w 0x92c0f444ed9642 0x52414a425384a6 0x17fc29d4b1f829a 0x13b43d94c258926) (w 0x309e40088bf0fae 0x233c3ec84ed0f69 0x13b43e04c29900a 0x13b43dc4c2b91fa))) (q (q (w 0x34c1b04c2d91d2 0x14d411981a4985f 0x15b42834c318a76 0x228e45182968a0f) (w 0x143c5ab81ad0b95 0x114c1b14c338ed6 0x934044809a986b 0x2ca619c8b28986f)) (q (w 0x19444518bf30529 0x16ea5f9c5f10bee 0x31455f4c39882a 0xdac2be850c9877) (w 0x30fe5e58894987b 0x117a620c3f30715 0xaaa621c74d1346 0x1ae43388aa10316))))) (q (q (q (q (w 0xedc4484c458d76 0x26a623c35906ae 0xaea624c09d0056 0x341b04c4b8326) (w 0x11bc26784c9014e 0x18da626c05b08d6 0x2c422a4c4f85ea 0x274015808298a3)) (q (w 0x37c15c402b8136 0x1684312894698a7 0x1684312832298ab 0xcc1fc80828647) (w 0xce04b809d0402 0x26ce2b986251365 0x193a62bc4d108e5 0x94c44b4c598b0e))) (q (q (w 0x316e592830f16f2 0x2c325a4c60f1691 0x191a586c5e30bd2 0x268c3c684650bca) (w 0x3176286874d0e96 0x2a6a62fc2ed0235 0x1d5c5d54a9b80a2 0x123420c83ac98c3)) (q (w 0x168c1c9852898c7 0x27be5f989ee98cb 0x2fce33286e906f5 0x319e14c833d02f5) (w 0x147a634c44d08e1 0x186a635c58b02ea 0x141428f4c6d8c0e 0x31c62a6861a98df)))) (q (q (q (w 0x31ce2a185050a39 0x123a5a9c23716a5 0x68c5644c758896 0x182c5b98a5a98ef) (w 0x109c2ee4b7384e2 0xdbc50f4c798ae2 0x31ee02c81a6943f 0xaec05380590e21)) (q (w 0x150c30d4c7d857a 0x39c3394c7f8c0e 0x1c1c1e0882d01c6 0xe44204840e9903) (w 0x10264a1891f0b4e 0x120c207c95f0a51 0x161c4a88c709907 0x2ee62808bb892a3))) (q (q (w 0x1722642c95f0a59 0xdbc4cf49839306 0x26ac5574c878a02 0xcb44ca4aaf923e) (w 0x1bdc1de4c899442 0x323626886549917 0x118a647cac10cb9 0x10fc5764c91961e)) (q (w 0x324e280850e95db 0x129625084a508c1 0x88264ac0e90901 0xbcc4ca422185a2) (w 0x2e324cac353069a 0x14143024b8d92c6 0x32661318284992f 0x292264dca4d0775))))))) (q (q (q (q (q (q (w 0x224444a806f0196 0xd5c1ad8359092e 0x11ac01d846c993b 0x1b643ab852c993f) (w 0x12b425884f69943 0x2e9c2364ca38932 0xd641dd4ba78936 0x4142314ca586ae)) (q (w 0x1c944b18357194a 0xd6c64a8729149a 0x12cc5d3889506b2 0x126c2364ca5895a) (w 0x329e05c80cb112a 0x13dc24d84631129 0x258c6528847194e 0xd644488c950e4a))) (q (q (w 0x12c4259835706b6 0x328c4308899095a 0xd6c1ac8c949947 0x1c944b18b8e994b) (w 0x13145e54ca7994a 0x329e65388949797 0x22b2654c9990509 0xbf44a44ca39946)) (q (w 0x32b621c84f89957 0x4ea5e5c9631795 0x109c27a4caf8122 0x139454b4cb1988e) (w 0xd6c1ac8480952f 0x32d621383b69967 0x32de00b800d06a9 0x105c09d4cb9885e)))) (q (q (q (w 0xd5c4f24cbb89f6 0x33c2314cbd86ba 0x2e9265fc35706b6 0x32e2660c35d06b2) (w 0x265414e4cb9886a 0x4641238b6c932b 0x265417683131472 0x32ba4cac8a50ff6)) (q (w 0x247c64a4caf89d2 0x1e263c4872c9987 0x327c2fd8c5f0ca5 0x33161aa849b09a2) (w 0xd741ad86230ee5 0x332616988a2998f 0x32c663871708c5 0x2254131835706b6))) (q (q (w 0x333621884fa9997 0x22642c3849904be 0x20ac0ad8ca5113a 0x1a0448f82d7050e) (w 0x1c8438b834d069e 0xd6c067846509d2 0x333e13184b906ae 0x2252668c6810e9d)) (q (w 0xfdc0068ccf198a 0x33243298651108e 0xbdc17682f905e6 0x46c08b81db03c2) (w 0x2184452835510f2 0x123a17bc8ad1946 0x1f4a17cc48d0832 0x8a44d4410d821a))))) (q (q (q (q (w 0x22943fd834d06a6 0x182424b848c9353 0x329452a8724998b 0xd5c06184d1112a) (w 0x327417c4a558972 0x20ac52a88990c12 0x26a416982d7108e 0x19441fb8017021a)) (q (w 0x2bc05a88a50ca6 0x1b1c142410d90f2 0xb4c14b42f98ee6 0x295624d8cca9353) (w 0x211c52a8b771995 0x12644b84a559352 0x21e405a8a5492e3 0x43608680a90166))) (q (q (w 0x2dda52ac6070c31 0x29443924c9d8936 0xd5c64e8895194a 0x18244b84ccb8186) (w 0x211c665889912e3 0xbb443c83150232 0x2d4057810d05fa 0x328c43082f70152)) (q (w 0x98c423410d915a 0x229465c42f78e16 0x332e19283509973 0x333e3ac89ff1429) (w 0x154c448882b1982 0x1c2a669c35706b2 0xb4c17b4cd584c6 0xd741ad875310f2)))) (q (q (q (w 0xb5c43c42f78c4a 0xbdc660882b19af 0x20ac4ca887885ef 0x118c66088470172) (w 0x1c2c4b1875704c6 0x225423e87250e52 0x188424c849b1132 0xd6c1ac8cd305ee)) (q (w 0x1364312835d06ae 0x118c08283ba85ef 0x1c943948963149a 0x226444a889108fa) (w 0xd6c1ac84990936 0x151c30c899586ae 0x136417b88a10c0e 0x1c944b18ab285ef))) (q (q (w 0x225466ccc9519a7 0xd6424c849b1132 0x151c30c4cdb86b6 0x13ea66fc60719bb) (w 0x338665c82f719b6 0x32ca66dccdb1161 0x228407485a1081e 0x18744c486071132)) (q (w 0x32ce66d835d06b2 0x2284671c54314a9 0x1d4c3a28cc11776 0x211c131870b0ee6) (w 0xd6c16b82d31056 0x21e4458862506ba 0x22a466d8cb319cb 0x4344588ca319c2)))))) (q (q (q (q (q (w 0x3392086c861115a 0x1f4a4cac4d9132a 0x32ce44c8ca389ce 0xd741ad82630bdd) (w 0x133c2394cdb8c4a 0x122402d848c99c3 0x10d4217801299cf 0x22a2674c8a509f6)) (q (w 0x11444c48ce919ca 0x339624c860919ce 0xbdc45489951311 0x4344588ce509c2) (w 0x328c67342f790c2 0x43424b844b0c12 0x2e414d8846932b 0x1a5448b8107197a))) (q (q (w 0x1bc1dd87010df2 0x32f61ab835901be 0x139c086800f022d 0x4740ed817a99cb) (w 0x122c30180f7197a 0x20ac003800f19ce 0x3dc499411d913a 0x3c672848b023a)) (q (w 0x224408683a90c12 0x4762a1854b0932 0x47425984b119cd 0x476304810d0932) (w 0x4c07b83a50915 0x32c400784d3022e 0x12646738451114a 0x1d644ff8ca30c12)))) (q (q (q (w 0x2e3a1d2c82b1982 0x22741ac8c610e3a 0xe942a988a90aa2 0x265444a811d1142) (w 0x476086886105ee 0xbde30484990c31 0x1824225849719cd 0x12c666d8846874b)) (q (w 0xbda499c6090c31 0x3dc249411d823a 0x2e3e2c3851e932b 0x3252630c3890a41) (w 0x1bc651c3bb1242 0xd6c1ac82d51056 0x150c5dd4cb186ae 0x18943b986190e8a))) (q (q (w 0x181c1ae835b1162 0x76c08d4bbb84c6 0x194425683f70b32 0x331c14182fd0ca6) (w 0x27943a787450d02 0x150c415889d02b6 0xd741ab86190a96 0x211c5dd82630c0e)) (q (w 0x181c30e85bf1962 0x279466e88a893cb 0x43400788611122 0x2796303811d1132) (w 0x2eee24d8ca71131 0x2796430811d13ca 0x2c1e1ae8359160d 0x329e65287290eae))))) (q (q (q (q (w 0x5440b887231139 0x154c30d85f70532 0x118c05c8ca71152 0xb54074835706b6) (w 0x1ca43ab8cc11056 0x1c944b18cbf108e 0x224424d8895194a 0x194c1478b76913b)) (q (w 0x186431085f10bea 0xa3428f4ca789a2 0x32f626c84f29963 0x35a663c0e90555) (w 0x186266dc007001e 0x24f462b85f50a2e 0x161c2c6838a98af 0x1c5c48f8ca499bb))) (q (q (w 0x13ea61fc457187e 0x32543948a4d196a 0x13a41ab835b06b2 0x22542678013022e) (w 0x229425c84ad187e 0x13f2256c89d001e 0x32543948a4d196a 0x12b41ab835b06b2)) (q (w 0x224444c88a1113a 0x2184086811d13ca 0x18cc25a811a821b 0x4541768652823b) (w 0x17c42fd8ce6895b 0x279659f8654913b 0xa0a086c10d1159 0x4c65c4b3f8d8e)))) (q (q (q (w 0x32d6384842c987f 0x306265bc013196d 0x229461f4c198b0e 0x229465b4c3f885e) (w 0x32e6107859a996f 0x26ba672c5050a41 0x32a423149af89c2 0x33ae673836099d3)) (q (w 0x33b623585fb0c9d 0x13f2677c3e907da 0x32946594cf189a6 0x3142328717123e) (w 0x13f425c84cf112a 0x218427d835706b6 0x329666b88ac88cb 0x1f4a659c4e30fa5))) (q (q (w 0x13ec6598cb709d2 0x8342cd446588ca 0x1324530889499af 0x29861ab83590972) (w 0x109c1dc8bcb0df1 0x1bc1ac835708ca 0x11345d384b099e7 0xee44ff8cf3112a)) (q (w 0x22b4430835706b2 0x1194213806f14c2 0x29862288ce68963 0x226464a89210771) (w 0xd6403784b114c2 0x109c430835706b6 0x1eba1dcc89108ca 0xee4258ccb70862))))))))) (q (q (q (q (q (q (q (q (w 0x2f2c3a943b988ca 0x228426488951982 0x17c42fa8607096e 0xee4456810d10c2) (w 0x12c21dcc4650962 0x22c423284f70996 0x32cc65b43b98772 0x11941dc84b18826)) (q (w 0xee4652882a8773 0x187a490c8ad0c3a 0x27fc6234a618a96 0xd741ac85290eb2) (w 0x109c30388a10b42 0x2286456892108ca 0x211c54ec6251539 0x132416a88b1112a))) (q (q (w 0x154c25b86210996 0x43445088a9187e 0x17c41dc882b08ca 0x12c445689210bea) (w 0x10dc3d7410d88ca 0x2eea086c465021a 0x2184456810d0932 0xee637f8528821b)) (q (w 0x186a232ca63020d 0x6ac2ac44b185a6 0x1bfe1d68488896f 0xb0a3d7c4510919) (w 0x12e45f448618c22 0xa0438548a18a1a 0x2e9e30182bc9243 0xafa5ddc4d108d5)))) (q (q (q (w 0xb1c14b4bcb8332 0x30fe074885e97d3 0x1cc2623c93b0555 0x233c009800d002e) (w 0x12341d48c34994b 0x16ea61ac60d0916 0x9cc14a4cb3845a 0x91c4be4cb782e2)) (q (w 0x330630782ba92fb 0x2d941ca81af0775 0x27ae30789ea99e7 0x33d61938329130d) (w 0x279a67bc49b0c31 0xfc432789850c66 0x147c119803d0712 0x2b242c385350a3a))) (q (q (w 0x151c3038cf70a0a 0x33e601e817893cf 0x147c67dc51d040a 0x261432785f919fb) (w 0x87c0c64cff8b0e 0x2da0c6c5290a5a 0x2a0a680c44f01a6 0x11444d74a83814e)) (q (w 0xbcc08d49af8996 0x3a449d82a885e7 0x7a2681c91f1246 0x194c327820d05d2) (w 0xe401681c69a0b 0x34262ca85229a0f 0x341a391c43f0e45 0xdbc5214d0b83fe))))) (q (q (q (q (w 0xcc46254d0d80de 0x50c1ca852c9a1f 0x15cc2874d11828e 0x5040a186669a27) (w 0x34561b785108ccf 0x1e8a68bc1470282 0x3466409813f1136 0x2bfa68dc4d908fd)) (q (w 0x15c42874aff833e 0x25ce4b9847e9a3b 0x11fa68fc6030531 0x5d452e49ed93da) (w 0x348e33387ea9a43 0x1fda692c6d70cb9 0xfcc1c44d2785a6 0x34ae26c8abc9a53))) (q (q (w 0x4fc3d184ed0f8d 0x1c9464a413f9026 0x4fc3fb47a38e16 0x50c663413f9a4e) (w 0x50c59a47c7828a 0xc3465b4813828e 0x4fc40e4b3585a2 0x4fc18487ee827f)) (q (w 0x1fbc0a081450506 0xeaa65bc997027e 0x34b629b8d278836 0x2062697c0c3050d) (w 0x154c4058bb70ae6 0x265c6974bb78aa2 0x4fc69787ee9a63 0x2072699c141028a)))) (q (q (q (w 0x1fca69ac7f7059a 0x5140a18d35198e 0x203a663ccb70daa 0x203a409c6071026) (w 0x1d4c3ff8d11158a 0x34d640e8cc7196e 0x1d4c409849b0c3d 0x200c40e8cc7196e)) (q (w 0x348a409cd351032 0x1ffc688880f0a96 0x32dc3a986ab1026 0x5143654813903a) (w 0x204e409813f0fde 0x18943b987851501 0x1f1e4b087c6996f 0x4fc3f781411456))) (q (q (w 0x269e17e89a692c3 0x331e1fd820f0b31 0x34463ff8d171015 0xb344098d191041) (w 0x25843f94d17903a 0x199c3ff49619a2e 0x25864b087f69a2f 0x29c609f8a710fdd)) (q (w 0xbf405c87c70511 0x182c329846d0fe6 0x134467b85f10bea 0x4fc3f781410936) (w 0x204c41089611006 0x204e2fd84708f8f 0x34ba4b0c9670d55 0x203c5b2875b0d02)))))) (q (q (q (q (q (w 0x15442a587ff1016 0x1fbc0a081450286 0x1aaa3e3c7c7027e 0x1fac3ff86671a62) (w 0x1fbc0a081450f8e 0x104c27e4667827e 0x199e333881c8827 0x14b23e3c60f15fd)) (q (w 0x1d2c0d985110766 0x1b1c36689ab0d5e 0x259e0a381410286 0xb5c57fc4990c41) (w 0x1fdc33388070aa6 0x343668687fe9a33 0x2bfe3338aff100d 0x1abc68c8d170fd5))) (q (q (w 0xb343f98a2b0d9a 0x4fc3f787f70282 0x34343f547f395fe 0x1fcc2a6880b1a32) (w 0xa1c1b38bc48fe7 0x203c03789671486 0x15342a3880b0ffe 0x200c225849713fa)) (q (w 0x51468c87eb0fe6 0x201c09f87ef0282 0x1abc68b413f8cce 0x1fbe69981458d9a) (w 0x201c55482d70fed 0x1fce3f787eb0cce 0x144441083671775 0x14ac3a98917176e)))) (q (q (q (w 0x152c405880f0b42 0x1fbc3f587f30aa2 0x20640a381410286 0x201c24b844b027e) (w 0x1544688413f8cce 0xb5c57f813f1006 0x5063fb86cd0e96 0x5060a081450fd5)) (q (w 0x50409f8a711005 0x178420a85bc827f 0xf41c441418bb6 0x51626989e48287) (w 0x2af20a3c2fd0699 0x4fc40e46679582 0x140e1ae8502827f 0x1c12381c35d0e05))) (q (q (w 0xd74373470586ba 0x1b9e1fd8cb886bb 0x33123f5c2c916e5 0x183c59447ef8896) (w 0x1fde1f58cee8fe7 0x1dd23ffc607192d 0xb145a24775899a 0x16162b085849007)) (q (w 0x30b2403c3db136d 0x206c615480b901a 0x1e062f88780901f 0xb02204c4dd0811) (w 0x2406e42c18592 0x17cc29e40db81b6 0x113c60b40dd8a72 0x14f624d8ca68a73))))) (q (q (q (q (w 0x2b6a40cc54d19fd 0x10a4204481d87b6 0xb0630582c08813 0x118a410c16b17bd) (w 0x11c4e749679242 0xa0c10b82e10142 0x278415581b1050e 0x98c36e86b30d02)) (q (w 0xa0a4dbc13f030a 0x1a044db81b103de 0x26de0c282630d66 0x2f6411186830361) (w 0x19c2341cb2d030a 0xaac01280470142 0x245c49182870a22 0x98c35586a9132e))) (q (q (w 0x56c280829f021a 0x26da012c13f030a 0x434131868112d6 0x110c387496b853e) (w 0x2f4433883790c4e 0x841d983e10b86 0x1d3c288850f0ffa 0x6cc0d8804512d6)) (q (w 0x1a1c376875d004a 0x303c14f810d0d76 0x1a0c28081850a5a 0x2cb42b1815b04c6) (w 0x11243874025827e 0x263c38744498c5e 0x2f34375862906f2 0xde609f83e10e0e)))) (q (q (q (w 0x1c3c33284411165 0x941bc862f0892 0xecc1f085c303e6 0x25ac3a785110a1e) (w 0x158c607829f021a 0x6cc02281b1165a 0x4fc28081850a5a 0x1ae457c870286f3)) (q (w 0x196c0fc822305c2 0x1e745df863f121e 0x1cac493870b0d8a 0x3ac05189110e4a) (w 0x10fc14f810d04d6 0xb8460840a3827e 0x2efc31f890f03f2 0x1c9439589270f3a))) (q (q (w 0x7e435c43e1827e 0x1e5c3c28be50c7e 0xb84194870b0ee6 0x1b7a224c13f0546) (w 0x249c5df83c10246 0x112432f87970f3a 0x11f41c883950e0a 0x19ac338867307c2)) (q (w 0x4fc14f810d01da 0x1adc09184a68893 0x1a1c3ae85810b4e 0x196c0fc82e10652) (w 0x1e745df863f121e 0x1cac39383e1124e 0x28c22489110e4a 0xdbc21f829f021a))))))) (q (q (q (q (q (q (w 0x28e09f836906e2 0x19cc091c7050ee5 0xe5c1ca80eb0546 0x250c23e847f121e) (w 0x4fc14f810d123e 0x190c051846087c3 0xdc41f087850e2e 0x16ba051c43f06de)) (q (w 0x1af43b187050ae6 0xb8419481f90bde 0x190c1c883950546 0x243c32d8be50c7e) (w 0x250c3c7847d08fe 0x117c38b89a3123e 0x28e09f843f0146 0x117a1f0c163050d))) (q (q (w 0x10fc1b78449959e 0x16be09f8bf28b03 0x18be30582cf0c35 0x118432fc9990511) (w 0x193c32884b905fa 0x1b162a9861a8d07 0x160c21687090ebd 0x144428683dd02ae)) (q (w 0x1c74526874b175e 0x16fc31c83ff143e 0x140443e85531052 0x21fc4fb8547110a) (w 0x1b7e25c854d1106 0x29343a58cf30a21 0x280c38b871d1356 0x2eb2376c501087e)))) (q (q (q (w 0x55c5e6849f09a6 0x144428683dd0802 0x29343a58baf142a 0x12e436f8a1f0e3a) (w 0x20a42df863910f2 0x2214280887d0aa6 0x220c43f89f70a8e 0x9b42f7449f8a9a)) (q (w 0x274c33282130d0e 0x193c32a875d0c46 0x55c2b88583131e 0xf74200839902ba) (w 0x2ebc50a85110a1a 0x1c744d18a4d0e96 0x221c44487f9143e 0x4fc280863910f2))) (q (q (w 0xe4c2d5852884db 0x14442868157179a 0x18e443c874b0eae 0x25c43e841578a02) (w 0x2204037810701be 0x1a44575843d087e 0x130c06281570e3a 0x27dc24f826d097a)) (q (w 0x154c41485bf10fe 0x15344418547110a 0xfcc32a415790fa 0x354147838b04db) (w 0x125c64e8bbb09a2 0xf76440844b1462 0x27fc27984270779 0x2d9433d875909b2))))) (q (q (q (q (w 0x1bc1ca818501d2 0x12f6164898a893f 0x126c268849f10be 0x15340ab83dd1106) (w 0x20a443e8547110a 0x247c62341578aa6 0x167c50843dd9246 0x130e0ab853c893f)) (q (w 0x258c575858713c5 0xe5421f8c950e4a 0x1824442888110fa 0x217c4d285f30c0e) (w 0x21fc0628157151e 0x24d464a453d8986 0x3a40378395020e 0x20a4062887d0b07))) (q (q (w 0x2a3c42f843f0a7a 0x19ee261887f02ae 0x2bac64a838f13cd 0x1a3c3468963123e) (w 0x221443e806f020e 0x1fe421f80e90cf6 0x21fc062885f1112 0x2a3c29e88290986)) (q (w 0xbdc44044c382ae 0x50a0abc1570986 0x14f628f84c387e2 0xe5422380e30901) (w 0x1b7e11e8c788cf7 0x1442384c5530c5d 0x13da3aec28719a2 0x3a4582475f893a)))) (q (q (q (w 0xb8417182a68ec7 0x1ff64ef852a85c7 0x14a210bc219042e 0x22ce2808219872a) (w 0x2fd24b5c0e9020d 0xc6432a499991d2 0x38c23f43198b1e 0x38c1cd89cc936f)) (q (w 0x273609f891108fa 0x14324e7c3950901 0x17a41b589df8aea 0x279606a8c2e93c7) (w 0x279e075826b0555 0x62508c1ed02d1 0x1efc009800d002e 0x104e20984f68033))) (q (q (w 0x1612521c4951775 0x16162e485cf03e6 0x122a538c27117d1 0x122a554c05900ba) (w 0x196a560c04f00a6 0xe7a56dc62b09b6 0x13744c346f58dea 0x246a57cc13f09b6)) (q (w 0x10c4006491b84ca 0x164c3274aff886e 0x17fc2384b298f4a 0x2c0e09f8b02965b) (w 0x61a3bdc13f0ef5 0x4fc3324187827e 0x1609f80048ccb 0x263a334c13f0cd1)))))) (q (q (q (q (q (w 0x4fc339498f827e 0x19ae09f866a8ce7 0x1aea338c13f0ce1 0x4fc35e46bb827e) (w 0x1ae609f86b88d7b 0x752343c13f0d0d 0x4fc41641d5827e 0x2d1609f8bda905b)) (q (w 0x9124c3c13f130d 0x4fc5504245827e 0x2dce09f8c449543 0x33d25dbc13f1901) (w 0x1544472413f827e 0xdac2864bbf8a96 0x1a940c74bc5930e 0xe642964bcd8ce2))) (q (q (w 0x2f6633983c097a3 0x26ac15585eb0a55 0x1844079848c97b7 0xfc41364be588a6) (w 0x2fa60ad828684db 0x14325f9c5fd0c9d 0x12cc08d4af795ee 0xeb42454bf5816a)) (q (w 0x80c1a74c0f986a 0x100c2e44c11841a 0x75c0f0831a982f 0x30b61638a209857) (w 0x18340cd83a90a75 0xfdc1f684f4985f 0x311e1b48bd8988b 0x1e625e5c60f1795)))) (q (q (q (w 0x61432e81b10d5a 0x148a356c6250b42 0x23cc35681510712 0x15b42b483c918fe) (w 0xdbc2628a068d5b 0x31e656188ce940f 0x15cc45f8345140e 0x15bc32889050c4a)) (q (w 0xf4c63f89990ad2 0x151c47e83cf0792 0xa7405c86070962 0xeaa503c3450686) (w 0x69429f8c818932 0x15ac0ee817b000e 0xf3c303856d03c6 0x18742a58c1b140e))) (q (q (w 0xd140ee84b118fe 0xaa2503c6070686 0x1f8a64bc26301d2 0x325c653c8710666) (w 0x32e619287210dba 0xd9c1b78c7311d1 0x22fc0658cb908c6 0x126446e843f0ad2)) (q (w 0x215c303834518f2 0xd14303861d140e 0x15a42b78650940f 0x33160a1851e98f3) (w 0x15b42b483c90a3a 0x33be0be853699a3 0x62029c0530755 0x96c00c4cf584aa))))) (q (q (q (q (w 0xf4c1e783c919ff 0x33fe67f88fc9a1b 0x14d2503ca071201 0x15ac688c53700ba) (w 0x1bcc1cf4d178ada 0xea44ca4d198e0e 0x13142b98c5c932b 0x6144f04c5d8612)) (q (w 0x24be312892e9a47 0x16844d94d319286 0x23cc192823d1367 0xf3c1e98cff140e) (w 0xd0c63c89050792 0x16846928c9699ff 0x182442b88dd0c4a 0x147c30d887112f2))) (q (q (w 0x95c2a8862f11fa 0x15b42b481e703c6 0x281c4798345064a 0x23a41a18c79120a) (w 0x22fa0f3c90119fe 0x28c435649799556 0x3a41308c031992 0x348c15682a710ae)) (q (w 0x6144bc86a91246 0xc941e983cf0792 0x1ab66538c79120a 0x1534310849b19a1) (w 0x79c41d86ad11fa 0x23cc4808cff11d2 0x8f41a28343140e 0x1ab6065810683cf)))) (q (q (q (w 0x5f40c282bb10e1 0x329e34a8106940f 0x18241d2844b0dfd 0x33fe2bc89869993) (w 0xaac2978bf90cb5 0x1aa449189ab1286 0x215c0c2826312f2 0x126416682d310e2)) (q (w 0x25e25fcc5a11312 0x61413182ab0da6 0xb4c438885701d2 0x1d444bc4d25859a) (w 0x215a3a8c5a10a5e 0x2abc138868d0d5a 0x5f450382b901be 0x2b0c467806f0ea2))) (q (q (w 0xe5458188710c16 0x2fe446e8d25117e 0x22942af823d0c4a 0x1684480883b03ce) (w 0x8623a8cd0d11fa 0x26ac14289798bd6 0x1c8438b8a078d02 0x22fc21f80cf08c2)) (q (w 0x31e417e84d1119e 0x15bc2b4864f0972 0x26246014b038b42 0xc541a388571606) (w 0xf243a8890518f2 0x343447e83d3079e 0x7e401247519202 0x98c6918283064e)))))))) (q (q (q (q (q (q (q (w 0x1aa44d58923132e 0x56c35589170a1e 0x31ec15e4b038a02 0xdbc3764bf98576) (w 0x24145718c788ddb 0x2c0c0d84ae383c6 0x343626888ce98f7 0x1d42692c395076d)) (q (w 0xf4c1e783c919ea 0x188416681ba8ea3 0x2e454a88ce99eb 0x1ddc51585130972) (w 0x1aac4cb89171262 0x24140ad8573036e 0xd1c1698c7910ae 0x23f4303861d047a))) (q (q (w 0xf4c2a189990a8e 0x20ec03783cf0792 0x22fc3a888f30a96 0x56c5128cc0952b) (w 0x28960da81b702fa 0x21c4699c2cd0c39 0x1d444798607152a 0x18940a38a80952b)) (q (w 0x51e355892703ce 0xbf40ad80c30511 0x24145718c7910ae 0x28943558997028e) (w 0x266447e81e7047a 0xf3c1e483d30a86 0x152c41d806f0a8e 0x185c45f875111e6)))) (q (q (q (w 0x27041414a25952a 0xbf40ad8263036e 0x24145718c7910ae 0x317c09987e29a6b) (w 0x15c1a681e707a6 0x12641d5800f00b6 0x51c0da817d0a7e 0x185c51288711a6a)) (q (w 0x266441d806f152a 0x151c2a1854b11fa 0xf4c1e783c9047a 0x1d4447986070ada) (w 0x51e45f856b03ce 0x345c1d5849919e9 0x15ac0a385370a6a 0x23cc303856d079e))) (q (q (w 0x3a41ee41478ea2 0x4e4057811a83cf 0xf4e33986f48793 0x172a0a3c1471201) (w 0x54428f46f58ae6 0x147c67c851c8ea3 0x15b42b481dd144b 0x2a565cf8c9483bb)) (q (w 0x327a521c44b1485 0x7525cfc4d10896 0x222262fc6a103ea 0x7e42874147828e) (w 0x56c63d41f983ea 0x1a7435c4c7b830a 0x18fa67cc16519eb 0x22ca69ac6270976))))) (q (q (q (q (w 0xa5251dca3b0b82 0x1bc0db4d378bee 0x314e1928c529a73 0x222269dc5a5130d) (w 0x345c0d24d3d859a 0x23cc68bc6070a6e 0xa2436389ab15b2 0x20ec47480c302b6)) (q (w 0x2b8c16b885703ba 0x176c47e856d03c6 0x21c42b4856b028e 0x241463c82fd1a7a) (w 0x26b40124d3f9112 0x345a012c15b1926 0x78e2b681e30ad6 0x179c18383010049))) (q (q (w 0x77447480258ae6 0x215c41d81e311e6 0x222443882d305ae 0x51c2ed88fd1a7e) (w 0x77669e85690ad6 0x2abc363891d1a19 0x23741ca85a101d2 0xbf44798609117e)) (q (w 0x193c42b8c6d0c36 0x15bc4828ae318f2 0x15ac0a385db11fa 0x14320f1c1dd0ad2) (w 0x14041b78aaf0e8a 0x23a41ca85a10ae6 0x23f46368cd111e6 0x15a42b581470bb6)))) (q (q (q (w 0x233c24c88dd117e 0x3a40ee86210936 0x18840f1849911ba 0x186a0f1c88903ba) (w 0x78c438856d8c16 0x247c4e741dd83ba 0x63433886a483c7 0x33460a8828895c7)) (q (w 0x23741a88cb91281 0x30c24d8499119e 0x193c25c81470c3a 0xc5442b856f0ad2) (w 0x268c4a04cb998f2 0x233c06782850d9e 0x193c17e84b909a2 0x182446e856f0ad2))) (q (q (w 0x32e4305887104c6 0x32e663c831510ae 0x14aa686c3090bcd 0x245c3aa8c93035a) (w 0x26ac3a48c329a2f 0x14043c2878b0f1a 0x34f6192892e9867 0xd4c69fc2fd16d5)) (q (w 0x233c4c488dd028e 0x350665c89051586 0x34f26a1c3951755 0x1d1269ec7451286) (w 0x10e43df4d459a62 0x15a42b588fd0bba 0xbf41a9456b828e 0x7b4214813e8f7f)))))) (q (q (q (q (q (w 0x17242e5892f15b6 0x1d943cd8c3d1926 0x1d4c4d58757122e 0x15cc2d088bf1166) (w 0x21c446e85010ad6 0x181c305860911e6 0x2414452855f1a82 0x3a4576455f9972)) (q (w 0x332c497456b830a 0xe5429787570f36 0x21c446e85a1030a 0x51c6a0860b0c12) (w 0x154441d8cb9120a 0x150c479854d11fa 0x7742af88e9117e 0x14bc43d82aa8abf))) (q (q (w 0x2abc346487b830a 0x24dc49d8794914b 0x24de5028a028f2b 0x271c55e4cb98c7e) (w 0x157e2af8888938f 0x1e642f487550431 0xe542d08abd138e 0x351e0ad82829a83)) (q (w 0x21c40c28b0314fd 0x157c16982cd10ae 0x23cc474806f1112 0x154c2a3854d1076) (w 0x23f60ee88fd117e 0x233c36789a3143d 0xbf425c84d10506 0x15a42b78c790c9e)))) (q (q (q (w 0x56c166887104c6 0xb4c42b82d71076 0x34344824d498abe 0x20ec47e88bf1a92) (w 0x157c169885705ae 0x348c36b892e9a93 0x21ec21e84609a97 0x237449189ab1346)) (q (w 0x24742b586c70d9e 0x12e426888cf0186 0x15bc63c864f05fa 0x77430986170ad2) (w 0x21c413182d71076 0x157c1698857059a 0x308429745698b42 0x15be07483950556))) (q (q (w 0x233c25c80cb0cf1 0x23742738cc909ee 0x1f8c1a782fd0ade 0x15a44828d4b064a) (w 0x23cc45f85a1030a 0x98c6a488e90a86 0xb3442b883b10e2 0x51c1e782d305ae)) (q (w 0x23f40ee855f0c2e 0x15c1d641479112 0x14040ad8d1283bb 0x157e1b78462879f) (w 0x5e22b4caa10d71 0xbf4142456f8072 0xa0a41dc34f0fc7 0xe3c500485784ca))))) (q (q (q (q (w 0x32c1b78a5090e3 0x222625d8c0690f7 0x38c45fc0bf020d 0x18fc0968a80919f) (w 0x23a606284a491bb 0xefa479c4bf130d 0xb8448d48fd80de 0x1ae40c1866a920b)) (q (w 0x189c250863e9237 0x38c073867294a3 0x18a41808640980f 0x31e616583509843) (w 0xeaa689c5a90d71 0x189455e4d4980b6 0x35361cb866a9a97 0x24026a7c1d50d41))) (q (q (w 0x10141db4147828e 0x353c0c744038806 0x31e61998c789203 0x1dea6a8c6a1031d) (w 0xab26a9c28902a6 0x10e42ee4d5582fa 0x35662f1852a9aaf 0x124a6adc5a1157a)) (q (w 0x39c0834d5d8c06 0xe742404d5f80c6 0x1dca6b0cc070ce6 0x74e2b381d304de) (w 0x1c1c4e6839b0815 0x10fc002866b03a6 0x2ed2002c9ab123e 0x223c3f4860f0666)))) (q (q (q (w 0x6420e9c8f910ee 0x6460d981b7042a 0x2f745ef803901b1 0x9be0318106842b) (w 0x18c240804b0365 0xc5454f406381ce 0x18a631486408817 0x27360d98a110369)) (q (w 0x101401083b315a1 0x12941d9c481020e 0x118423183df1222 0x283c1614a11887e) (w 0x194c1a785f11326 0x9a435d4ad1828e 0xdc41c88bd89ac7 0x359e18a83529acb))) (q (q (w 0x19866ad8b5d0cc1 0x7a25aec1a30a75 0xafc19683310296 0x8a15ec147057a) (w 0x15943b94023803a 0x1a840c84d5b8ace 0x100420385c89ad3 0x2b465f08ad0880f)) (q (w 0x24a25f0c3330699 0x148a494c26302a6 0x56c4944d6b8b26 0xe5435b85029253) (w 0x8fc35c4d6d8722 0x12ec3834d6f8482 0xc0442b4d718982 0x26060ac898090af))))))) (q (q (q (q (q (q (w 0x261417e8cd11705 0xe5c6b24cd18b0e 0x52c15d4d7386d2 0xc141444d75829a) (w 0x3ac0524d7782a6 0x61432b8122814b 0xeea091c2ab0552 0x1dca033c39700ce)) (q (w 0x150428e46578cae 0x2e460758b909af3 0x5e232bc26b0cae 0x14146bc4d7b8b26) (w 0x7a60a381e89af3 0x1db24a9c14712a5 0x51c4f4476d828e 0x27460a389d093d3))) (q (q (w 0x2c4251cc1471471 0x51c4014b11828e 0x2c960a38b249007 0x2db2590c1471641) (w 0x51c5bc4b6d828e 0x274e0a389d296f3 0x2ac25b4c14716d1 0x51c0064ab1828e)) (q (w 0x22ae0a388aa801b 0x264a449c1471125 0x51c1284993828e 0x4e0a3801284a3) (w 0x307a00bc147002d 0x51c5634c1f828e 0x13b60a384ec958f 0x3132129c14704a5)))) (q (q (q (w 0x51c62d4c4d828e 0x226e0a3889a98b7 0x3412644c1471911 0x51c4be4d05828e) (w 0x51e0a38afe92fb 0x35ba0f6c1ed0489 0x7dc0b44aff8d3a 0x35f6262845e83ef)) (q (w 0xae26bfc00d0e81 0x6040d84d8181ea 0xc5458f88aa9b07 0x3400b873c9b0b) (w 0x362600b87349b0f 0x3400b80130e7d 0x363612b8c789b17 0x363e12b8b4b16d9))) (q (q (w 0x28e24abc957139d 0x4c6bf4d918326 0x52414c4d7f802e 0xc3c4be4d93829a) (w 0x3400b87109b2b 0x2cd43198b9c9b2f 0x91c55d897d1326 0x88618a8d670442)) (q (w 0xd4c1a6832d12f9 0x2de44be8896973b 0x63244bcb9d061e 0x1af43824047808e) (w 0x33962a28ce4831b 0x362600680131b11 0x14426ccc3970901 0x3b46cc4d9b8a02))))) (q (q (q (q (w 0x367e38c88b29b3b 0xafa6d0c5730a25 0x30b2556c14b155a 0xcdc0f44da382e2) (w 0x365463c43378672 0x369610286549b2b 0x361a6cbc0131b2d 0xcb40f44d878026)) (q (w 0x2f2e1388bca865b 0x279c5c8821b031d 0x369e1b883ba9723 0x36a60a48bdf1045) (w 0x4ea5cecd951739 0x93c4a94d95864a 0xc3c4be8b6c9b57 0xcc41964dad862e))) (q (q (w 0x36be58f8220865b 0x311a6d8c21f031d 0x3243394c4786e2 0xdbc5084db3817e) (w 0x36cc2314db588c6 0x36e62d4865c9b6f 0x221447c88111739 0x36f621784f89b77)) (q (w 0xd326dfc5a90b95 0x2bf423e4dc196f2 0x36343f44dc3872a 0x1b841954d8d9212) (w 0x7d40b341d583aa 0x371e1ed83b69b8b 0x2c2a6e4c253069d 0x2c2e5bd84c50612)))) (q (q (q (w 0x372e07a80ef115d 0x37364b68a031095 0x2d964e7895f16c9 0x152c696cd2d0a75) (w 0x374657a85369b9f 0x205c4aa895f139d 0x3644399495f90a6 0x3d419b80ef0576)) (q (w 0x28145424d9184e2 0xaf45b44dd39406 0x28e26eac271067a 0x342c19b4d0f9a1e) (w 0x3646c942b7856e 0x2dba685c0150016 0x274c5454b6f814e 0x30145384a8b852e))) (q (q (w 0x131455f89a30f1e 0x23b2538cbdd1216 0x363c6d18907150a 0x2afc4d1878f180a) (w 0x8544858625098a 0x29c5b788af1596 0x29c440f847508ae 0x268210ac43f111a)) (q (w 0x30161898a39065a 0x65c17d80a9115d 0x17c44d082b903d2 0x30b40b582bd065a) (w 0x29c410a8c051146 0x9c421f881f111a 0x5bc6c887d0842b 0x9c45178297067a)))))) (q (q (q (q (q (w 0x2c1443e49a18c16 0x274c442888f098a 0xadc15d81930332 0x2dbc07f80d9148a) (w 0x11d422b89a1014e 0x37c10a860b04e2 0x28e41968c4a856f 0x182c13889a9067a)) (q (w 0x26a61388d0e9343 0x29c4d48a4501b1 0x182c22b82b71342 0xade22b8d0b042a) (w 0xbf44e98aa3111d 0x288c0f449a1887e 0x1ccc0b58507015a 0x26845228a571b46))) (q (q (w 0x2d5452d8bcb1516 0x182c15f81970296 0x295a283c271042a 0x141c4d482bd02d6) (w 0x182c15b82bf0296 0x8560628271042a 0x118a15bc7191755 0x214450b884b1b3e)) (q (w 0x1c2431788490aa2 0x141e42d843f10a6 0x141c38cc54b0c5d 0x856062821510b6) (w 0x2972283c54b18d9 0xb1c42d49a182da 0x85610a82c7859e 0x26f24d4c4911501)))) (q (q (q (w 0x374a49bc4c5126e 0x31451949bd898a 0x15cc52bc4c51447 0x54405c899e94e3) (w 0x26f2545c295052e 0x14da4dec625087e 0x15cc5114aa38b66 0x131440f8d8f120e)) (q (w 0x10fc31287e7111a 0x10c421b877e96df 0x30166428c949797 0x280a616c4e90efd) (w 0x8824abc43f12ae 0x2dbc485888d103e 0x2dbe02888ae8443 0x258c349872b1421))) (q (q (w 0x3542625c6d50db6 0xe44645435d86ba 0x9d459b4c858812 0xa7459d82950a46) (w 0x28cc321857105fa 0x268c3c7862508ae 0x10fc06284c5157e 0x2cde11088ed02e2)) (q (w 0x164c683822f03d1 0x17f413a865101b2 0x25f414e82950696 0x115c4468315166a) (w 0x242c4768171103e 0xfc61f88388966b 0x8861108b371669 0x2a1259ac5530c41))))) (q (q (q (q (w 0x34c43c24a37946e 0x1484694851e966f 0xe5415b84629a0f 0x21944368a1910e6) (w 0x17041db42b7887e 0x310e62185109a17 0x24ba687c97f0711 0x1e8a698cb570542)) (q (w 0x32523d1c9090c4a 0x1e8c5d587590e56 0x32dc46247a38a02 0x14043d183951666) (w 0xa6417e8261110a 0x1c5a599c475053a 0xdbc1ca84631986 0x221443e8cb7887e))) (q (q (w 0x354606282b69987 0x1f7c3d183950fad 0x2ccc189897d16da 0xa6413082731aa2) (w 0x1e8e21f8d93053a 0x20443ef84ed0f75 0x18942628a329667 0x2ccc65b88c51426)) (q (w 0x1e8c05c82b71986 0x85421f89a50aa6 0xe5466c42b78442 0x22e443588ef11ca) (w 0x85421f82b70f47 0x24de21f8936856f 0xade1108507056d 0xbf42628649157d)))) (q (q (q (w 0x24de17e89368c93 0x21dc47c83951929 0x118c38b891f126e 0x24de303843f06de) (w 0xc4c0e4814b16d9 0x24dc3eb887d04ae 0xa6405c8d370aa6 0x32dc47a49378bee)) (q (w 0x1d2c5f689fb0ae6 0x118c4d1878f0e3a 0x23e2519c43f06de 0x28ce5198877196e) (w 0x28cc4628a130c91 0x181c10a843f126e 0xa6405c8d3705fa 0x192611082b70bee))) (q (q (w 0x239449bc4c50ec5 0x2e445c886b11de 0x17dc30382990c92 0xade1108215056e) (w 0x118c6d980e71b31 0x247c20489a30782 0x130425d87450e9a 0x27ec43989150a26)) (q (w 0xdbc086843f10ee 0x36746db83c08c93 0x12ec48f84091346 0x24543a2874d0982) (w 0x3a439188f51b42 0x36fa48ac36f087e 0x141c48a49fb9792 0x24561108215021a)))))))))) (q (q (q (q (q (w 0x1c8c519c50711f1 0x854324891501d2 0x192615b81510442 0x1dcc29582a10cb9) (w 0x324c3a289ab1286 0x22ea48ac5010b42 0x10fc31289150a0e 0x219446288c11426)) (q (w 0x54411082150c92 0x329c3964649856e 0x2efc63688e4922b 0x21ac47780c5126e) (w 0x85436286491172 0x12ec00246498442 0x28406487450982 0x321c2888c4301ce))) (q (q (w 0x10fc43685010e46 0xaba002c36f021a 0x4fc353865d1b62 0x136c2bf857d0782) (w 0x325448885130722 0x247c4a1874b1b3a 0x1c5c38e85eb0dba 0x314231899f0e42)) (q (w 0x1407487230c4a 0x181c0a8810d087e 0x3a4391400586de 0x544002887711f2) (w 0x1c5c55f40058c0e 0xf046b0826b0ee6 0x3254488839b09b6 0x2b9c31280e9087e)))) (q (q (q (w 0x3144cf837506ee 0x219446288bb0a02 0x4340d5843f000a 0x181c15b8151042a) (w 0x273a002c2210c92 0x143d140a199a6 0x85421f86490c0e 0xc5442f40058442)) (q (w 0x10fc36285f71516 0x141c436850106de 0x26ac5268a3a855f 0x324423187170e3a) (w 0xe541578873018a 0x10fc283886d0a02 0xc546d742af86de 0x15f62838885056f))) (q (q (w 0x2e42b88bf30531 0x258c48b84630a1a 0x255c39281510972 0xe540748c950e46) (w 0x88421f857d0a02 0x181c530457d86de 0x8542be82ae8c93 0x21f2157c0050442)) (q (w 0xabe00282af056e 0x41a15bc40d1105 0x2b6c26e8585076a 0x1b1447585a11a82) (w 0x18e415b85f10c46 0x1ca43b5872d0d2a 0x23944e7872b0f3a 0x12e41ef80e90a0e))))) (q (q (w 0x1c944b1876308c6 0x3a428388e5139e 0x22e443580c5087e 0x8540868005055e) (w 0xec69440058442 0xa64157c5210a3e 0x269415bc5f30bee 0x142bec55102e2)) (w 0x2c22108ae 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,55617266184794241875222580),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,119860593524880),(17,1333088032240345093),(18,37783101291044110716018729),(20,130868728892618215167950853),(21,7674764365755724210318),(25,8154397711225463095432),(35,886453927976544622506294968343),(41,117661570228361),(49,103374078441400680801665031),(51,12101455965657785245703),(73,113260906021007),(80,37782732284096248206139414),(81,309521885527245579772184043575),(82,1062178850868946647605405974547),(91,7748447747163028619411),(109,14228553877),(110,1071984270166769830),(134,1491011),(142,139105066508434),(145,68629671273067622827868845546506887190),(159,262470492037476332793527459884),(160,8892393620598848618670),(161,116561924366501),(162,139102718107836),(163,119860794368133),(171,1139547611097202869),(178,10773132750418941878276),(179,10773348923201055662084),(180,10773348927599370608644),(188,810742502202318980),(189,1026915284316102788),(195,2150190453584585897409895756611588),(198,32040297805993102333558828),(199,10847144907794660253702),(200,732949363068065805943653335046),(210,819750800968704134),(211,1035923583082487942),(212,1035927981531652230),(221,833265998501306502),(233,9297974247153862492214),(234,3910993502292410744876),(238,126457663250575),(241,15237474523479968129046),(243,1860038328989442086),(244,102266259734690),(246,4132548085960566751269),(251,10773389486384832880644),(252,1603336999258267693),(266,824251646380515380),(267,108210298300736012535848998),(268,13208364209366475923529),(270,1396146124410445839),(274,128452426897000134244352014),(290,4132548085960566751276),(296,869296994543485073),(297,1085473625552068770),(302,8855301943827497287845),(310,139101979844796),(311,1261030437128667143),(317,837769598330101906),(343,8560320698774942154901),(347,74659729681894428019957924),(348,855785096552431766),(350,74356059178275094828253334),(352,616563055420211393316076634262),(355,101717107875892),(369,1396149423549374502),(371,126035017979635242799349786),(377,119859586490514),(379,16712007895),(380,36875853429412795251048468),(396,1139543211641315501),(398,138551351550132),(399,138551351550127),(400,138551150149807),(401,4612194984565821653040),(406,869299743725289634),(411,860288145685758111),(413,67102467358087024028598414),(414,828761849185280148),(426,80273342496835),(430,30831298194869440427122694),(431,887298196832829572),(432,896305396087570564),(433,950348591616016516),(434,124804368744580),(444,59488956659663841706005026728650768388),(445,11953940561512800755716),(446,11953940565911115702276),(451,125358554316997),(452,116561924366468),(453,125358017388676),(454,125358554259588),(463,12027736546106405347334),(464,12027736550504854511622),(466,1121518367436087431),(469,117661570228358),(470,126457663250566),(471,126458200121478),(473,31242719746572185015320566107893095137332512866324),(476,1481744757457436742),(480,15053020595190753755202),(482,923326993851793540),(484,67103426624814251014021262),(485,932334193106534532),(487,107599010140683813456879657),(488,986377388634980484),(489,252563344724350999821138575364),(490,119860593524899),(494,15237433991081509568534),(496,11363649242107861958661),(499,129661279064764051601522700),(504,121510263562372),(513,1477232909882040388),(515,1657386792527716423),(516,1860048774350102601),(517,76472970796820940098805928),(518,1139548159443738805),(519,1544795152240623686),(521,14765719759),(548,27808430166968156451012616),(554,981902380739747986),(562,187468209094664),(581,999917878962077846),(584,3121521),(591,1085495065357181009),(594,1531276106215890964),(595,126941712488478997090025498),(598,9335178522160759267474),(600,1121531562716307637),(603,1117020816129425449),(606,136903694672053),(609,121510263562405),(629,1004420928095387807),(630,7121271974299998347409),(641,222108194734179),(643,136904701313193),(668,1026939476591943827),(670,71335183677961896854192325),(687,12544240880419607224340),(692,262463237744594295481530769412),(693,34155954825252360077893673),(694,136904768422071),(695,810742502202318997),(702,9187509989582606606505),(704,30528771538038851413549064),(705,31133049957880832020783124),(716,1080994217999302828),(717,1135039063399170220),(718,1135037413527748780),(727,247610980104290664207699984388),(731,131957436235982),(732,131957436235950),(733,131957436039342),(734,131407076245678),(755,4612194980714644938793),(759,1927607717301207090),(788,1711436585125773371),(791,136904768413865),(795,138555311210682),(802,1711436585126035516),(804,1121523315305283753),(811,1022632167816733969073647837203),(815,1535760461839237140),(816,945894395664112099661947134046),(818,1751936540138848260),(819,1616859344019447902),(820,1769950938648330244),(821,1787965337157812228),(822,1711436586065559605),(823,124824616366432827151122451),(824,1823994134176776196),(825,1842008532686258180),(826,1603340847750471748),(827,15385147558008749203476),(828,4612100396326377136148),(829,1540287703248609299),(830,37783101282028116576272420),(831,126033542186047456325828627),(832,3547445),(833,626473226449374387265144651796),(835,1751958533056086060),(836,14352044320389790793794),(837,14499618272979467206722),(841,3514649),(842,3547417),(844,3514653),(846,3252517),(849,3252519),(854,1261054628464869384),(855,3481897),(857,3547433),(858,14794766178158820032578),(859,14942340130748496445506),(860,1783483730447679532),(861,1819512527466643500),(862,1842030525603495980),(863,124826092304153396034289690),(866,1121531563320213673),(868,999903581552361495),(869,68725181423666),(872,1535774205868941348),(873,2548009),(875,3137847),(878,3547447),(879,1085498359395524657),(882,80273342496875),(883,138554573168781),(885,3252549),(886,31133566511758590756855849),(889,3252551),(890,13577366650333441073200),(893,3023177),(894,1481734860644696132),(895,609136020754362200886062203014),(897,218259904036963),(898,224307217989731),(899,14610298737421724516418),(900,136905372393641),(901,1878068121400131634),(902,1896082519909613618),(903,1945622115810689074),(904,756685010740740136),(906,1026900988382969956),(908,136904701305001),(909,227806659853984634505198206984),(911,9335178529312350109893),(913,31133566489239492302766102),(915,3449175),(917,3514711),(919,729663412976517192),(920,954843394345042004),(921,105562915258500),(922,1134987379439861884),(923,12950091770787864870978),(924,1080944183911415920),(925,963850593599782998),(926,819735405523927094),(927,1035908187637710950),(928,810728206269186100),(929,100067639189659),(931,15385071001765033975876),(932,3449189),(933,3481957),(936,1062977070778040357),(938,3449191),(939,3481959),(942,30528992813381748808515604),(943,1117014768144269524),(944,80273342496840),(945,31133234447846165530992660),(948,869299194036609191),(949,3481969),(950,8523251547150365327510),(953,1860053722890649650),(954,1139543211574493397),(955,107605761626495690282967060),(956,15385039458423552778281),(957,51177427936563469212387987541813526534),(958,68915560935102388437680265),(959,136354073264332),(960,14094443002827449352254),(961,8560329705973257527462),(963,9224480046622218576019),(964,1544768760739938326),(969,3137893),(970,14130629346659406372886),(978,9335178533160573698252),(983,9076798003793396162710),(984,9335133490566424862868),(991,106115221553213),(995,8781695141208258961583),(996,86871217586308),(1002,7932928714643804045462),(1009,1387212592636117012),(1013,1121500773102297223),(1015,1121518367436087446),(1017,8523224525002509770911),(1019,1139529467276435661),(1022,108210298332287599078989862),(1023,9224493560170953719986),(1025,1085473625350774946),(1027,4612235513113841639501),(1029,8412584593506855805028),(1031,8855306451275885043824),(1033,1130524467044843668),(1035,1035926876180766772),(1036,76473745654667421699965096),(1038,14021128846212858519629),(1040,9334921796642577686697),(1046,983027757818548728225922727940),(1053,93094409409319588120117268),(1060,1080990366486618164),(1067,1387177408666705956),(1072,7932955736241568268438),(1073,1085489570752692431),(1080,1477290084553793577),(1085,15385039467770274086965),(1092,1531292598890307652),(1097,7121289990349184581777),(1099,9334921797192467685538),(1101,9334921797192467628177),(1102,1130525566757953671),(1103,990909030103941189),(1104,107603733124158732339224644),(1105,846777897163571333),(1106,10367565622014466637846),(1107,9261292448533922095272),(1109,76472970675218802156044450),(1111,136349240836228),(1113,13208364209366677250121),(1119,1261054626384470024),(1127,1261055730123956232),(1134,14020088513050474020965),(1140,186923352809557),(1145,2535563671855190644037171483623468),(1150,1477224663142137897),(1152,262474118076930293647676858374),(1154,1387155418702635061),(1158,12618036868861838114889),(1159,210015110283326),(1160,1540282755446382614),(1161,114860497212369227316109380),(1162,188567720722440),(1163,3416421),(1164,1607847196761096240),(1165,17613609726801645310645872814238875652),(1166,1387155418501275701),(1167,3383639),(1168,126035018141776923609833493),(1169,3383607),(1170,2547993),(1171,3416445),(1172,421967748591690496340153399992239440052228),(1173,131401304367238),(1174,1071984270166614182),(1175,1720443784716410942),(1176,15385147566807594008612),(1177,136904768684247),(1178,2810137),(1180,122609238179892),(1181,1540282755446104086),(1182,9335115471769868869780),(1183,1396149973036736534),(1184,1531274456680013844),(1185,3383679),(1186,3137917),(1187,37783433377478385121067088),(1188,169328817643570),(1189,119859049816219),(1190,115465624137406452391788606),(1191,8744567407048492089396),(1192,9335174030110769250488),(1193,869299742987010207),(1194,1612349146651205702),(1195,31133566511758590756855830),(1196,15790975944126590918748),(1197,1544781406935744532),(1198,3121461),(1199,4665399900503213607970275571695638),(1200,1337598229742911508),(1201,3416405),(1202,128105990357032),(1203,8458606640825314068308624958464037),(1204,210015110414430),(1205,1261055728110698504),(1206,3449173),(1207,25692699239112873404039188),(1208,1121514518809403542),(1209,14094852763866106617878),(1210,139104998891581),(1211,210015110414398),(1212,13208364209365737611315),(1213,4612194981816908087334),(1214,869296994543542434),(1215,9335097462319832735908),(1216,11363442076524398936069),(1217,1724940787072729168),(1218,1139543212245614780),(1219,262470492037476332793191841836),(1220,16711868600),(1221,136903694680247),(1222,959370087072440467),(1223,262468981064678267941168398340),(1224,1540340480276619346),(1225,9335043396581027332258),(1226,74357461301979076927676551),(1227,3416373),(1228,1026940575633997924),(1229,106115490054207),(1230,2924885),(1231,30528992889958886600376340),(1232,9335097462319832473769),(1233,3514709),(1234,1121531562716209321),(1235,139102985756733),(1236,13614260143428863828028),(1237,3383655),(1238,2941285),(1239,139102919516314),(1240,1531270607113969684),(1241,4612194981816908103728),(1242,139104798605500),(1243,1540282755446358035),(1244,1391681012522254396),(1245,37783433282875301464145940),(1246,4612194980716457140297),(1247,208915598770236),(1248,2531625),(1249,9076816018191838306482),(1250,1387154318989631508),(1251,36876406926329292692013126),(1252,3449161),(1253,1724912745834758182),(1254,732948758531360015135107252228),(1255,12618036865013211799574),(1256,76171182117838041390874820),(1257,1139514621721690274),(1258,1387141674270367780),(1259,1878131345130995772),(1260,11990861078954968186946),(1261,828762948898160788),(1262,2793801),(1263,13134590742771008118852),(1264,1396149973036736550),(1265,13134590742770001485897),(1266,7859209291242790887558),(1267,1396163716931960851),(1268,609122116668432939773768941716),(1269,9224412492627606724791),(1270,28412966863738020437475350),(1271,76473671809121789301661864),(1272,1711436585461653596),(1273,9335160511064878760114),(1274,13134568224770857803817),(1275,125357211164741),(1276,106115624206397),(1277,14094969864054763257903),(1278,136904768676053),(1279,3514697),(1280,1477224663142154281),(1281,12544240884268099321929),(1282,3121493),(1283,8783305930102883478211016738119700),(1284,1387212594783641653),(1285,869298094524981415),(1286,1333157301674344456),(1287,106115489980583),(1288,56831393532348857358355310152226357268),(1289,1080989263283986504),(1290,1477220814650114089),(1291,1026919676791791668),(1292,1026920776303419446),(1293,14020088513049064480837),(1294,819754093932625941),(1295,1531279404817883209),(1296,846777897297813668),(1297,4612235516961729716306),(1298,71335183677961894102401192),(1299,1950085029682266120),(1300,945844527621631437004631547953),(1301,1387155418165714980),(1302,125350030385157),(1303,1121496924677243028),(1304,136903627808952),(1305,9298280510623241437286),(1306,15200680126069894455316),(1307,940942028867029695485570678852),(1308,869298644079460514),(1310,2531609),(1311,2924873),(1312,12138340443856163864596),(1313,139102651064516),(1314,1121499673590669445),(1315,92370050818182),(1316,25692699261640218597556232),(1317,1387155418031472676),(1318,3481929),(1319,2695449),(1320,1711436585126060123),(1321,1481731012152557588),(1322,136904768807128),(1323,563017030879060050),(1324,92368641007625),(1325,1121500773102297238),(1326,9335097462319832473764),(1327,841869352861222924863956205588),(1329,2793753),(1330,1265562078530912276),(1331,2810165),(1332,1265537886321934344),(1333,1265559329550417942),(1334,26297162157928486757777430),(1335,1950105371452784676),(1336,4612235519711112765522),(1337,70126036348780892488278053),(1338,1121513967375269942),(1339,1265540635704983572),(1340,1396146124611698710),(1341,8560320698775009263749),(1342,138004615659709),(1343,10920927384338228887560),(1344,14020088513050473963580),(1345,999886538451083406),(1346,14020088513050473963612),(1347,1108007568553975958),(1348,1108009767241474203),(1350,1400652473018236948),(1351,136904768413877),(1352,8560320698774472663204),(1353,1044961022799618212),(1354,103374594950228149008785430),(1355,990910679707410631),(1356,972895731307806868),(1357,9076843046387410083975),(1358,8389304373),(1359,76472970796818191319736488),(1360,1787965339640979460),(1361,74357830281905344559308966),(1362,563017029469773877),(1363,1085498367650930864),(1364,999917878961823879),(1365,1333105625097642022),(1366,74356833941526190629347486),(1367,15237506057473788264470),(1368,7121298997548305105041),(1369,186925366042709),(1370,626473226339342499452137414834),(1371,76473745600617077198487733),(1372,116558367203460),(1373,1139511872942645421),(1374,1720442135448969310),(1375,1531292598487629844),(1376,999917878961578119),(1377,136905708183736),(1378,136905372786872),(1379,1026940575633998021),(1380,1121523316177813670),(1381,117658348609669),(1382,106115624272045),(1383,1535771458297954312),(1384,626464157919780223451028275350),(1385,9076770979996205965510),(1386,1108005919353659590),(1387,1117010917370028164),(1388,13208377720165559099433),(1389,210014103625815),(1390,68725181661244),(1391,3468402264857574031380),(1392,9664012297),(1393,59485042142221567771490256506192969732),(1394,9261373529272213880982),(1396,1062975421308764229),(1397,12544812896396356763668),(1398,34155954825252360077754390),(1399,102767107193236858792738836),(1400,9076694401758298259591),(1401,846777897162416149),(1402,131957435981998),(1403,32644723813290777401393160),(1404,262472003526792244406432153644),(1405,208915598581819),(1406,1544774809060671496),(1407,10810300992229699100713),(1408,4612194981816907989030),(1409,10957829906074121445417),(1410,31133234447846165530722324),(1411,196820165517379),(1412,1657386792527913008),(1413,4612235516961259929653),(1414,309517654471344368206515503124),(1415,1535786853340037188),(1416,8892199941622528753823),(1417,132506051084495),(1418,118761685909663),(1419,132505648423119),(1420,9076626847213795205143),(1421,1121523316177961144),(1422,1121528813870317752),(1423,103366442524835),(1424,7121289990347775271057),(1425,71937838568131166416920721),(1426,8892199941622528925858),(1427,9076843046387409543207),(1428,9335178533160036696237),(1429,1139548157295894663),(1430,1022438075987951764),(1431,1139548160853319868),(1432,1035945576267300947),(1434,1121528812863422633),(1435,1715940185089040446),(1436,4612194984565083340848),(1437,1022420481855627428),(1438,1022418282630906004),(1439,1855516035382657060),(1440,130303671771268),(1441,106115220627517),(1442,6896281739058667973788143892611076),(1443,9076667380160534036655),(1444,8523224525002509566087),(1445,1085473625417883821),(1446,13208364209365737611302),(1447,1711436586065502268),(1448,8449437547608159715461),(1449,9076874545743393079471),(1450,9076626847213997645974),(1451,1612349146651205670),(1452,8523251547150365376687),(1453,8523251547150365401238),(1454,74357498236005667501957255),(1455,9076816013242291151026),(1456,8191183131675536384150),(1457,869295895434616982),(1458,31133566489237843035340822),(1459,139104060145787),(1460,609124534556974674824353988756),(1461,68725315903548),(1462,7121271971551890391199),(1463,1116984526607818884),(1464,14228299911),(1465,421967749342159459622661963987299036446724),(1466,102761830983071316857487369),(1467,1139529467276443796),(1468,1139516821281816738),(1469,1531292598487629877),(1470,9076870068535266418886),(1471,68725315903541),(1472,1130533264211607716),(1473,9335115476717939490980),(1474,1135032458745126981),(1475,125355601207437),(1476,1121515067424563381),(1477,136352395378865),(1478,229253879316548),(1479,9335137996365948010660),(1480,767611684168205080125381959686),(1481,170428463505427),(1482,74356059178275094828146838),(1483,968380035039142047),(1484,1117010918041362486),(1485,869298094457921700),(1486,76471679362600695279927455),(1487,1139529467410686085),(1488,139102986404027),(1489,8191322747111201710215),(1490,13208332681418425950249),(1491,9076748448252428738710),(1492,8117540287063797440645),(1493,1612350795918647366),(1494,119860593524928),(1495,12101519022650443767849),(1496,11437229051169969717255),(1497,7121289989799294664863),(1498,9076667383459068944534),(1499,56826646987983072070380302455825514500),(1500,13134644792563942072388),(1501,1139529467276443844),(1502,1711436585461653564),(1504,208915598639163),(1505,1711436585461579821),(1506,3969679664935280474793129573946818688950059052),(1507,1117010915759415428),(1509,136354073288849),(1510,252559716987521837668862312452),(1511,13134568224769045602309),(1512,13208332681418627137543),(1513,869298094457921684),(1514,1535767609805930537),(1515,1603340847884836932),(1516,262470492037476332790507159556),(1517,124833028351988749761298454),(1518,1139516820879220884),(1519,1139516820879220900),(1520,869298094525046943),(1521,9335043399330074755220),(1522,999917878961954963),(1523,990910129817288852),(1524,11363649242107862130708),(1525,14020088513049668231213),(1526,114861087508179586625601596),(1527,108312969494662),(1528,74357461157846294518423702),(1529,139104060407987),(1530,14161494171),(1531,93693780387184392930508809),(1532,609136019573626447386241253544),(1533,195720251220036),(1534,210014103388219),(1535,8892262985418564313228),(1536,74357830281905344559374511),(1537,981902380337037398),(1538,31133455808773400576843814),(1539,1842020080779714564),(1540,12101519016052702380037),(1541,10920936392636995239944),(1542,1085473625820594321),(1543,549710667369995814319500083332),(1544,130305081458861),(1545,999917878961037335),(1546,76171587928187214358814888),(1547,13577312605488510918735),(1548,1139543212245352635),(1549,75264044833085625088704680),(1550,1121496924676399141),(1551,68916815471344631917691028),(1552,1711436585125765173),(1553,1121517267924459668),(1554,609136625549340423124380074134),(1555,106115221594184),(1556,954869236224139348),(1557,105565801316527),(1558,1117015317765783711),(1559,8560329705974398263431),(1560,609136625549358428175966994566),(1561,115154353777909426801123369),(1562,69823657410009289765077124),(1563,8892267488468435869836),(1564,131957436063918),(1565,186925366026322),(1566,13134644785966536564809),(1567,105565330792471),(1568,130307430326404),(1570,130307027828941),(1571,2150158272886700121074969509773318),(1572,936845489248256133),(1573,770030744659466993303550083092),(1574,534854480019739119655786397847),(1575,138555311210687),(1576,981902380739747991),(1577,828762947890700311),(1578,4612194984565821636688),(1579,626472923960273126203630182548),(1580,1139548160853319900),(1581,9335137974922451017890),(1582,309519165702432884385586257940),(1583,10884056418588134064165),(1584,70126147164364328817426564),(1585,609136020532996765652402487430),(1586,13208377720165357969481),(1587,68915560935102388437680260),(1588,990912328840544404),(1589,8892375604550803300525),(1590,136904768807096),(1591,1062977070912282788),(1592,1121531563320582328),(1593,1121526065091354820),(1594,9076770979996407218326),(1595,9187519006128649724039),(1596,869295345208991903),(1597,3800484172986658979881),(1598,4989943235330579381132507864924200),(1599,136904701681848),(1600,1121515618052923526),(1601,33249260510085932839911446),(1602,4169356017811707207688),(1603,31133566480230643780583444),(1604,58337718299419912026103985),(1605,1855527031841275912),(1606,139104060350652),(1607,197370525368382),(1608,32644723813297375276466196),(1609,1603340847884836900),(1610,1540278906820018231),(1611,1396163717401862197),(1612,1387141674270367764),(1613,1914069978505052168),(1614,1139547609218302100),(1615,990910679573217413),(1616,1400676115538296870),(1617,26297162171447533185196040),(1618,981901280825409620),(1620,1535760461839351828),(1621,169337474687026),(1622,132506051117201),(1623,932349588215685270),(1624,71335183677961894706487477),(1625,131957436039345),(1626,1824019427172663372),(1627,31133566489239492302921748),(1628,309521886043794948981476966473),(1629,8191327260058758406294),(1630,120960776274015),(1631,186922681524277),(1632,8523251547150365376678),(1634,71335183677961896250147013),(1635,131957302001805),(1636,75264118773202451481403598),(1637,106115221553215),(1638,122060287893649),(1639,1616832403098599465),(1640,762647537650246963435265237012),(1642,15385134050509878386741),(1643,1135039063399170237),(1645,12080816263),(1646,1139543212782297220),(1647,136905372786904),(1648,972894631259308180),(1649,136904701681880),(1650,1040457421158686884),(1651,9076798002144061571207),(1652,25692699239116721896177684),(1653,4990022473165680938140083596443780),(1654,9335115471769868869828),(1655,9076870068535266394151),(1656,139102718132429),(1657,7261914757906635710466344683380773),(1658,1319612968828518444),(1659,136905708339413),(1660,262460819671553603842240454660),(1661,584377824689863841435209760933),(1662,71335183677961894706446504),(1663,20771479616327491572077834781940203566),(1664,959366236768223379),(1665,1860038328989499447),(1666,9335178522162974015650),(1667,8560320698774942154884),(1668,8449626711987856973988),(1669,99136086672519737605931076),(1670,563012082606710825),(1671,626467786025566783427304521860),(1672,9076870068535266394247),(1673,14610330274165867102252),(1674,13134536697925339783204),(1675,8539926918379562255679575762018345),(1676,2150187984958800258232302042628102),(1677,1540353673946349590),(1678,1603411766250586148),(1679,950360688592978068),(1680,9335097462319832539309),(1681,11437445230550093045801),(1682,12101528030949210136644),(1683,131406002446470),(1685,1720497661390233703),(1686,74357498236005668575559814),(1687,169328347856932),(1688,7748766871446167756795088470466611),(1689,1121531561642565815),(1690,1711436585126027349),(1691,1112492474403037348),(1692,1333105625097642020),(1693,18777597050402363529304283675741339692),(1694,1607890078721253479),(1695,103912238145621),(1696,4501514517374181236809),(1697,13208377720165559361609),(1698,1607853794032148542),(1699,11363649245956354228265),(1700,117661570228375),(1701,1720443784716410974),(1702,119989097659022580941733892),(1703,1328620168083259436),(1705,6247244621162532862840330308976646),(1706,1396207697866973206),(1707,1085498367919128721),(1708,1612356293946564646),(1709,227056332455986),(1710,9076798001593164652694),(1711,1261055727171174407),(1713,14905446623357811671084),(1714,144294679154210597108698960016868626284550),(1715,1139516820946329776),(1716,970634455073768626038872539142),(1717,9335083949869669654692),(1718,2150183035919168982243682177048642),(1719,14610330271413866733609),(1720,119688268305299409180672066),(1721,2150158273491421285300415744196626),(1722,1107989974287311011),(1723,1387137825308483604),(1724,1085497268072390852),(1725,76473302878739515617616004),(1726,1531292598487629892),(1727,981897982156111924),(1728,7010591510957521100935),(1729,10920936388789107236900),(1730,9335079428127295185064),(1731,981897982156128310),(1732,1135026966690889852),(1733,1035947774888738918),(1734,9298028308494352875632),(1737,101167217795220),(1738,999886538518151231),(1739,981897982156013608),(1741,1603338098971279396),(1742,12617964804669790674951),(1744,13134644792563807584292),(1745,1031427681043259561),(1746,1139540462862180517),(1747,12101446958458664452101),(1748,869295345544487036),(1749,7121303497298836471967),(1750,76471679385119243172593823),(1751,9334921799391558148265),(1753,1842018981268070406),(1754,465562775817001835550563986536251024130068),(1756,1720442135448633391),(1757,69520023853911953873272934),(1758,132506051117263),(1760,9334921800491069718690),(1761,31133308234820811101863944),(1762,10773348932546904498180),(1763,12101482989454908506180),(1764,8892199942722309013666),(1765,1116993323573371012),(1766,127246083797220401680629812),(1767,616568497025439369822693802118),(1768,609139043437913678974176051366),(1770,74355727132377067843403924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696131,get4 s2696131 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696131 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b72110c57719fd 0x8141a9458585fa 0x2bf44e746a796da 0x1e8e4258853102e) (w 0x10fc28380a110a5 0x3a442d884b10ba 0x28610a80051086 0x256249bcb0f08bd)) (q (w 0x117c49b89a30bc6 0x154c42c49598ae6 0x5f403085c1039a 0x1e8c1db850d02a2) (w 0x1404391895f16ca 0x216c21f8851142e 0x73640b88531096 0x205c64a8b8d0e49))) (q (q (w 0x233c62347a3887e 0x172456d83b50852 0x253c57685a10316 0x3a41b3851d0ae2) (w 0x186c2f987a30a12 0x1dac3ce81cd0aa2 0x1cac34a8917149a 0x325439687250e52)) (q (w 0x141c429881701d2 0x210c086843f1096 0x216c0508639042a 0x228422f4005800a) (w 0x73610f865c8143 0x27210ac0dd11ed 0x22320e1c1c50386 0x87e00282d105aa)))) (q (q (q (w 0xed66ce839715f9 0x211222fc38913a1 0x1410f885b05ae 0x87e16a857c800b) (w 0xaa22bec36f126d 0x1ca436e875712f2 0x35fa3d1c9cf0e5a 0x254a40bc4cb09a6)) (q (w 0x2286328834d0b26 0x1c8c392896312cd 0x14041b7843f139e 0x118c14085108e47) (w 0xa064b189170e16 0x3462288cb7f0009 0x244424084dd008a 0x10fc3478725020e))) (q (q (w 0x24de288890a919f 0x3724a7c065020d 0xe6c641495f8b3e 0x301c1e0496789ba) (w 0x3a46258c9692f3 0x1a4c4d18a109477 0x284636386cf123e 0x1482530c68f020d)) (q (w 0x323c5ab4a8b8be6 0x2bf6578836095cf 0xe5c1da804314d9 0x2c3e23d852c876b) (w 0xaaa599c4550ffd 0x8f42e74b5782fa 0x2abc6454b8d884e 0x261a5dfc5a1072a))))) (q (q (q (q (w 0x187a5e4c4c10976 0xdbc4ac4c438aa2 0x24342f1840e92b3 0xe22207cd41072a) (w 0xce41614c8b886a 0x329e21a84fc991f 0x10fc661c6251615 0x33a41b78a1099a7)) (q (w 0x98c065843f123a 0x14444474cd981d2 0x34a62a8862e99ff 0xe544598d0b1921) (w 0x293438c88f90a02 0x118c38b871d1356 0x34a44778b85118a 0x154430d4d0b887e))) (q (q (w 0x2c365868c5c9aa3 0x31760a4814b0391 0x373a6b0c5e31615 0x15c45854d8f8c0e) (w 0x36662a886209b23 0x2472685cd0b1b19 0x342c43b8c971686 0xb5c39086dd0d02)) (q (w 0x28445254d0b8196 0x2a2c13180e902a2 0x1544694861b10ee 0x118c1b38b8506de) (w 0xb5c21f88c51a16 0x1444458893719fe 0x257a288c0050196 0x18ac6a04937871e)))) (q (q (q (w 0x1bec2e4495f89b6 0x1e263c489108df7 0x25e20b3ccf502cd 0xedc1dd842b00d6) (w 0x311c231871d149a 0x1dfa4bcc0e3087e 0x1dfa67fc4cb09a6 0xeac29f4d0b8996)) (q (w 0x367e211813a9b1b 0x1f9a6d8c2471325 0x207c28882cb173a 0x115c3af4511911a) (w 0x27e25cec4d908ea 0x247412a89f9864a 0x1b7434087c3192e 0x2e7425c84610e42))) (q (q (w 0x24725cec0cb087e 0x2b7c3968681025a 0x21d40748b9d1222 0x223400280cb0a22) (w 0x103e2d0840e825b 0xd9c50c84b919a1 0x265c4b1846308c2 0xdbc33987048a23)) (q (w 0xbe667482f906e2 0x282382c2cf1315 0x1c943118963122e 0xdbc21f89cf0e46) (w 0x188c05047238a02 0x2864b189170502 0x19c43a986a5008d 0x58c05080e301ce)))))) (q (q (q (q (q (w 0x321c1b785010e46 0x11e1ca80cb087e 0xd32050c9750509 0x36ac1a6428192a6) (w 0x194c3408a089317 0x2b7c23f84b90e5a 0xd4a504c0cb087e 0x2e766d6898b9316)) (q (w 0x325a643c8010fae 0x336462582fd1336 0x3a40658c87196e 0x266e14f810d000a) (w 0x12e417e89b51aa1 0x32dc3b18cd91106 0x14065899b10fa 0x1f7a4cdc29f021a))) (q (q (w 0x22ec66c82fd1316 0x4344cd88851022 0x266e2838005053e 0x26d63e78d290fb9) (w 0x33463fa8d291019 0x6ac3e980471369 0x1fec0238cd08fa7 0x321c3e98b9d0356)) (q (w 0x25923e9c0051336 0x21e443e862f008e 0x266c0d587d310be 0x36ec3ef4047800a) (w 0x11c283863910da 0x54452f40479336 0x194c51589630bf2 0x220c4b28a110e4a)))) (q (q (q (w 0x1d8c65b89cf0972 0x336417e80cb087e 0x21e40d58c3f10fa 0x11c16b82cf10be) (w 0x317c0c747d3800a 0xaac51583270652 0x1c8436e8681192e 0x14241b78aeb076a)) (q (w 0x336413180cb087e 0xe224cdc87910fa 0x33944bf8d8f000e 0x28ac155815102fa) (w 0x220c5088c4b0a0a 0x1f4c442854b1336 0x21e4065847508ae 0x217c13181ab187e))) (q (q (w 0x1402382d7059e 0x1f4e4d58378808f 0xa1c3ae86c706ee 0x98c0ad85011606) (w 0x24a60ac89289337 0x264a050c0a11609 0xdbc4b742298452 0x104427c49b582b6)) (q (w 0x37c3304a5f8832 0x247c4d5894308fe 0x31b4305886c8cc3 0x2d8c6e04c3f8c36) (w 0x21ac2a6887298bf 0x32de62d8556990f 0x1d3c3a286b30fa5 0x98c280815b0a1e))))) (q (q (q (q (w 0xd3455d89528fa7 0x9cc55a4cd19ace 0x2c7c55d81e90c66 0x2aee6938c30956b) (w 0x16ec1d582331591 0x6bc285883499cb 0x258c0838a2b08c6 0x1cac2f786950d02)) (q (w 0x27b4311872d0e4a 0x3a41318a091222 0xd3a285c0cb087e 0x29c15f4dab84a2) (w 0x2dc40eb80d9034e 0x9c45ee8c1b148a 0x267a6d6c2cd062a 0x56c6dbc9b50bd6))) (q (q (w 0x21ac50c88651b77 0x32c21f850b1433 0x147c26981429b7f 0x14142c3881918e6) (w 0x9f422b8dbf1b9f 0xdd42314dd38a8e 0x1b3c4cb89a3119e 0x56c51548cf9456)) (q (w 0x375e36a8c4b132e 0x376606580e9192e 0x10fc0ad89b5119d 0x233e13180e90196) (w 0x54c34686bd0245 0x28440378a2b020e 0xca446788b91896 0x3a41318dd9064e)))) (q (q (q (w 0x286426d80cb087e 0x26d608680cb087e 0x9f422b8dd31b9e 0x353a50cc5470a4e) (w 0xc9c194818f02c2 0x1a0464b82ab1456 0x118c1da87210dba 0x3a4065843f06de)) (q (w 0x1d4451543b584c6 0x20d450885050b0e 0x209c074882f076a 0x149c06585471432) (w 0x6bc0834751821a 0x27b43968a2b0d2a 0x3a413189111422 0x244250cc0cb087e))) (q (q (w 0x5f45644d4f922a 0x1abc23e81b3071e 0x373e36386cd123e 0x6440db86a31add) (w 0x35bc2cf85cc9ba7 0x195433585350ae2 0x12e41b8838f0762 0x1dc44a0846308fa)) (q (w 0x1aa43598963123e 0x99417e8dd30d56 0x10fc6e78a4b0512 0x142450c85050a4e) (w 0x1bc6a780e301ce 0x247c4c845cd8196 0x118c00387171862 0x14844bf83670712))))))) (q (q (q (q (q (q (w 0x219443985cd02a2 0x36fc28485051432 0x434065843f08ae 0x48c34649918ea2) (w 0x54c0d786bd020e 0xc9c19482ab1456 0x98c6ec8c4b1422 0x48e065843f01d2)) (q (w 0x2b2429a82331871 0x120425c838f09f2 0x1a344b1891f1282 0x32c21f81070d1e) (w 0x11ec4bc4c398a0a 0x21cc0378c3901ce 0x26d4284812310ca 0x264426c84dd09b6))) (q (q (w 0x1d4408685270196 0x150c4da8dbe92f3 0x17ba4bcc52712f2 0x1cac021832906ba) (w 0x27b43c485090c46 0x142c50489111a9e 0x98c07480cb087e 0xca40fa816686bb)) (q (w 0x325c515806b064e 0x312c50885431872 0x20bc66c83b5106a 0x209c074835d09b2) (w 0x43429380cb12f2 0x200444d41678ea2 0x1db21aec06f15c2 0xed6199834d062e)))) (q (q (q (w 0x188e0ad836f1b6d 0x37c1da87d70fba 0x6421dac0cb087e 0x226c3dc475180c6) (w 0x1a843a8815b101a 0x118c23083df0d16 0x258c48f86af197e 0x1a3434884dd09b6)) (q (w 0xed40838d4f0d1e 0x149c065843f06ba 0x226c3d343b5853e 0x150c1da868b8fda) (w 0x59e0b382cd0c36 0x35ba091c1231431 0x1a040db8a4b04ca 0x266c46743b58d66))) (q (q (w 0x266c45d47518196 0x14823c4c62310ca 0x16840a8821909fe 0x1d5c3358873076a) (w 0xdc407380e30a22 0x1cb4392872906ce 0x10fc23e8dc31a9e 0x1bc1ca810d0196)) (q (w 0x24544e7451190ca 0x253448281868f73 0x1e742d081530a5e 0x321c34083b50eae) (w 0x144439687290e56 0xdc4335886b08fa 0x38c07383951492 0x48c432806f0f72))))) (q (q (q (q (w 0x144621f80cb021a 0x144426e84db188d 0x1ee407380e31492 0x1446432839500de) (w 0x10fc3c4812310da 0x1e2608681670196 0x1e9c31983251b55 0xbf46258653192e)) (q (w 0x1d8c66c87230972 0x1fb441380e9105e 0x32c0868789106e 0x29a4083478982ce) (w 0x155c4008c5a919f 0x317a482c5090c46 0x20443ef89158666 0x155c4068c5a92f3))) (q (q (w 0x200448a87d6901b 0x26466ba8dc0922b 0xccc4a685a10fc9 0x1e745b18991064a) (w 0x11f4394872b0eae 0x37c4bc8915072a 0x1eea4bcc43f1a9e 0x1d824dac8111136)) (q (w 0xdec07780f50036 0x26d43dc87d7122a 0x11841ef86890dd2 0x1a3c4b18cbf08c6) (w 0x32c1ae843f020e 0x311a1bdc4db09ba 0x245452489b586ae 0x37c07380e308f6)))) (q (q (q (w 0x25e426e84db06f6 0xd74482880d18e2 0x186c0b380cb087e 0x26420b3c789059a) (w 0x2036199837b96c6 0x1e2416681670d15 0x1bc2328aee82cf 0x1424421884b01d2)) (q (w 0x1a2c1698d848d17 0x3654156468b8a12 0x30c40be805900aa 0x247c240838f1592) (w 0x1f3426c868d1246 0x150c2828d4f020e 0x212c42880e900de 0x22aa02ac43f1086))) (q (q (w 0xc5458f84b10a86 0x314345805505a6 0x6140748b6480ab 0x1a2e42988431096) (w 0x212a3c4c06f0f71 0x160e42988430b06 0xc546b382491569 0xd3419a8ab4920b)) (q (w 0x1f9248ac3151ace 0x24543ef87cf0ad6 0x22ac63889050f66 0xb4c18a8b1f0962) (w 0x10fc02a80c50b06 0x24543e5405582ce 0x1fb416984b11156 0x1560b38055104a)))))) (q (q (q (q (q (w 0x36143f8889b0f51 0x2456166861b0a86 0x1ee419980df06f5 0xdee429884b0f9a) (w 0x29140ba8ab90579 0x9c45ee8bdf1b5a 0xd7448a837b062a 0x314166843f08ae)) (q (w 0x31f40ba832c86bb 0x2f745ef88ab148a 0x20943f6831504e2 0x59c02a835d059a) (w 0x136c3a84055808e 0x11820b3c1230a16 0x1a044d1828912ea 0x15c4287874f0e9a))) (q (q (w 0x21ac0ad85010d06 0x43421f816710da 0x10fc28841678196 0x21b408681230196) (w 0x17c40b385090246 0x154305810d0c0e 0x1c8c4174167808e 0x284417435d81d2)) (q (w 0x3a4131835d1422 0x32c0b38827106e 0x43430385f1008e 0x27ba050c0550c16) (w 0x21420b3c2d3062a 0x181c21f81670d16 0x22843ef435d8c16 0x214c40882d3062a)))) (q (q (q (w 0x10fc062858286f7 0x1f942b587d68a17 0xc5458f8b2f1142 0xd741bd850b05a6) (w 0xd7630586070be2 0xc540b388a10f9d 0xd7442187f505a6 0x15430585f1008e)) (q (w 0x22843e5435d8142 0x1fb4169831502ce 0x17c4050835d104a 0x210a02ac04700aa) (w 0xaaa050c2d3059a 0xd7607482631bae 0x1a0448b85710eed 0x12e439687250caa))) (q (q (w 0xdee21f8adf08fe 0x142e14489a70eed 0x20a421f862310f9 0x144602a80470196) (w 0x353c2c1c06f10f9 0x29cc1338a4a8d07 0x118c24083671ae6 0x258c48f85430a0a)) (q (w 0x1ee4347868d110a 0x284434184db020e 0x220c0658879087e 0xacc30d468b80de) (w 0x22c2a18ac90276 0xe3c1ca87ad110a 0x1c5c274891f08fa 0x134c2658461175a))))) (q (q (q (q (w 0x1c8e43e843f0972 0x339415984e91b3d 0x14d463b8ac90c36 0xe5444285430a0a) (w 0x1c5c48f847d071e 0x17323a8c87d08ea 0x222c2a1850514e6 0x20643a8846306ce)) (q (w 0x37c3e8827d0e46 0x48c42f887d0d16 0x144444188791052 0x10fc0658055008e) (w 0x61c17082848b9b 0x14a4297894d0bd6 0xed43ab879d02a6 0x1cb4394872b0d02))) (q (q (w 0x22142d0839508fa 0x118c1b8866b0b9a 0x1c8c40c888b0ea2 0x48c42f827d087e) (w 0x38c07380df10f2 0x21f403787d10d16 0x11c41485111106 0x29221dac0550196)) (q (w 0x137426d847b188e 0x1a2c07380e3076a 0x10fc288887d00de 0x11c06588791052) (w 0x1bc23243b580aa 0x144621f887d15d6 0x35cc6b6865710bd 0x118c2408a8f06d2)))) (q (q (q (w 0x22144b1891f0a86 0x41c3dc868f0d1a 0x1424625887d00de 0x10fc34184db0a22) (w 0x11c41480c510f2 0x144602a83b5108a 0x1c8435985830365 0x82432a84b908c2)) (q (w 0x5f44e98a2102a2 0xafc5aa83370172 0xb241388a5b13d2 0x37c074885f0fa2) (w 0x11c414843f0a22 0x1541da88450ff2 0xd76065835c876b 0x55c445856b10f9))) (q (q (w 0x217c0c2835d108a 0xed4303860b110a 0x11c02a882910f2 0x1561b78c90808f) (w 0x1b540838bf71455 0x356c385868d0d8e 0xb3441c886f04c6 0x32c2b2856705ae)) (q (w 0x20e43c488f086bb 0x1544738d510a86 0x10fc1ae861b117a 0xd7606585650ac2) (w 0x21bc3f082cd1019 0x1ee21dac0df01d2 0x241441c88f115c2 0x154473821f0a86)))))))) (q (q (q (q (q (q (q (w 0xb4c25888bd018a 0x15942b0843f08ae 0xd7442a4055876a 0x11c44383b500aa) (w 0x1d4c10c88bc80ab 0x158c2b3843f19aa 0xa043f0435d8aca 0xc5469b86510412)) (q (w 0x21bc1ae885505a6 0x17c4303860b11e2 0x11c40a888700aa 0x15651e8106808f) (w 0x2112140c20502f1 0x35ec290415782ae 0x16429d435d8a3a 0x14465bc834e876b))) (q (q (w 0x14ea2b5c12d107d 0x224c3e145839ba2 0xd341928dd910ea 0x173640f88ad11fe) (w 0x20fc02388ff0259 0x136425c875e825b 0x1a0e4a987e68caf 0x4ec09984e31295)) (q (w 0xcb45c5834e8d17 0x1c8e32985930c66 0x2b7c47684b90caa 0x216c065881f06f6) (w 0x1d4604587c286f7 0x1dfc3afc4e90276 0xccc56884cb09a6 0x207c1bd80df0fce)))) (q (q (q (w 0x6ac42d85cd05b6 0xcb41a6437b808e 0x208419645cd82ea 0x1e2602388c28eef) (w 0x1d823cec9531b91 0x1ee600b800d0026 0x2472406cdb1069d 0x208634d8a2b1b8a)) (q (w 0x354a482c3331ae9 0x32ea48ac6810426 0x342c568494b89d2 0x35924a6c81f028a) (w 0x11f44a083690946 0x247c4d18ce905f2 0xb0c36386cf04c2 0x2de4109819f1aa6))) (q (q (w 0x22b447f843f05fa 0xbe647b860f103e 0x38c17c894b1299 0x12746a780df01ce) (w 0x21d4199847508ae 0x23fc21f86230246 0x32c03787e7115a 0xbe63c4804710b6)) (q (w 0x1a5448f80df0765 0x1c8438b894b06d2 0x109c4a0877f0892 0x13ec25c84cb09a6) (w 0x10fc26c84db09ee 0x23fc23a8457093a 0x1cb21d9c7e7115a 0x11f417e8b79122a))))) (q (q (q (q (w 0xbe4073839506f6 0x21d419983b31a9e 0x1bc3f386230246 0x22b447f8789087e) (w 0x11c42d80cb103e 0x353a091c047025a 0x4b6074806f018a 0x13dc08384b914c9)) (q (w 0x10fc09684d9018a 0x11c23a8457093a 0x4b6074878900de 0x173217ccc1904a5) (w 0xb1440f837b862a 0x21d416288ab17be 0x207c09181ab025a 0x11c47f856b008e))) (q (q (w 0x4b606f813c8247 0x11e02381231119 0x1782091c58f03d1 0x14f463943b383fa) (w 0x2cba224c54d0a0a 0x161c2f885f319fa 0xecc28f44a38a9a 0x7f428f43b3944a)) (q (w 0x5f449b453d944a 0x18cc60081e88ad7 0x9b40a145cd8bf2 0x2cbc2fc851d0a3e) (w 0x365a0a1c54d0b0e 0x150463746238c62 0x245648c8c928f13 0x18a311c6230f49)))) (q (q (q (w 0x2892031c6ab0e4a 0x2aea48cc64f0bf2 0xfb43d24937800e 0x67c647494d8c9e) (w 0x524687835c92eb 0xe241ae49798016 0x369452e435d800e 0x81429149918b26)) (q (w 0x27b62d18d3a934f 0x25d24f7c1530505 0x12cc22a49758c1e 0x27ac17d80b5816a) (w 0x8e46c644b384ee 0x2e7a047c091011e 0x183c60049eb892a 0x263e1ad898e9413))) (q (q (w 0x16ba1a1c3431911 0x125c66445af86ae 0x28663068c249423 0x2921e9c35907a5) (w 0x53455640a584d6 0x29261688dae947b 0x225a353c1490d4d 0x364c4f448978596)) (q (w 0x292e1ac8d1893d3 0x27b2110c5610441 0x8c404745638ac6 0x27b66c98b68811f) (w 0x85a051c6250145 0xc5c842178312 0x29762148c848007 0xe2a1bcc15b06f1)))))) (q (q (q (q (q (w 0xfcc3108517193e 0x193c24d85f508d6 0x29a656185f109a2 0x2921a1c2c50685) (w 0xc5452440a5888e 0x25ae037896a9493 0x2f62539c4110a69 0x48a036c42b00da)) (q (w 0x48e32986550c66 0xde2556c8bd0009 0x30b255ac9ab0d5e 0x16841e94aef89c6) (w 0x1b41dd43d38b4e 0x564143406d876e 0x30142f58a6c96cb 0x10c427c4b6981d2))) (q (q (w 0x2e7e218877e9723 0x2fde26584e309ed 0x30062828cfb0f11 0x2e864e98ba103d1) (w 0x194a602c0170f91 0x33dc45a4c198bf2 0x245c2854c259186 0xf4a285c15b132e)) (q (w 0x120c23f8973088e 0x20fc67b883087a7 0x30e631887a4985b 0x161c40c8cf70891) (w 0x2612224c5430c0e 0x311e2a085871802 0x219c43f82cd18d9 0x29a262dc60719ee)))) (q (q (q (w 0xdcc47e4c5f859a 0x1a8427e8669084e 0x357c083819101c6 0x142c34786ab0df2) (w 0x126c268806f02b6 0x21fc43c887d1106 0x241444d4c6d808e 0xb3453487b50fb2)) (q (w 0x1fdc61c8d8698df 0x126c26884fd0826 0x11c6368c6f10ce 0x210c62f88449873) (w 0x316c2a38c39109a 0x30e630380470a4e 0x20c44138c5f1051 0x150c62d4c6d808e))) (q (q (w 0x30e60238c6d1872 0x23b262dc03908e5 0x9244c94c6d8a16 0x39c3bd4993869e) (w 0x2c8c0a9859f12e6 0xd1c1448213033e 0x226c4c982fd16f2 0x250c48f868f132e)) (q (w 0x1812591c3330d1a 0x3bc158811d17ea 0x1364044813b0272 0x264c591830f16f2) (w 0x22b447f87e70666 0x11c46984d10c1e 0x47640f888d1136 0x2de42d9808f0475))))) (q (q (q (q (w 0xccc161834f0c02 0x37c0be823d0fce 0x1aac0838a7f036e 0x56c037850b0d1e) (w 0x11d462388ed1186 0x183c41f885b103e 0xac602388d309a2 0x1d2c1df85c713e9)) (q (w 0xa1c33486cd06e6 0x64407182650d42 0x357c08381b71ba6 0x56c34786ab0df2) (w 0x22b447f88ed18da 0x1a2c4ba4b2380de 0x41c5bc80df011e 0x207c23a811d1326))) (q (q (w 0x11c46984d10c1e 0x1f9c19988c300de 0x2c8c28287c3111a 0x230c26888750a4e) (w 0xac4483804711a6 0x216c43a883f111a 0x52c15f411d9872 0x99414342b1829a)) (q (w 0x67c0f4468b9ba6 0x1a04359868a92eb 0x13a4045813a8d17 0x132c2698ca49647) (w 0xd34114835297eb 0x30e621585c88453 0x33da623c7191119 0x219c636c6070a96)))) (q (q (q (w 0x4740238c4710ea 0x207c5ce87e6988f 0x31de165871918df 0x21d4283c2d70a0d) (w 0x47608e8c4718ee 0x311e2fc814f1a09 0x34146238dd10f01 0x10ac1f34781864a)) (q (w 0x129a623c57506d6 0x129e26d84450c56 0x2b6c1e085751871 0x11144f187068aeb) (w 0xe2a315c47f105a 0x241451e4adb87d2 0x28f61328284920b 0x25ca61cc4471799))) (q (q (w 0x10c4652456b8ad6 0x2234636887e92e7 0x11fc1948c3898db 0x43448f8d0307ba) (w 0x31b261cc0e9053e 0x2e7c04f4c6d808e 0x254c318820f0b2e 0x207c4c98c8d0ca6)) (q (w 0x11c46987e709a2 0x4e408480a48b2f 0x13644a98089179a 0x248c61c87e70556) (w 0x1f8c10986c70d9e 0x9542cb831716f2 0x434293881f0f86 0x18413181ab053e))))))) (q (q (q (q (q (q (w 0x19403580e9020e 0x29628380e9020e 0x325c19287e31019 0x1a3c34689971246) (w 0x134440f8263014a 0x230c023850711a6 0x29608e8c6d0a0e 0x29442d85071089)) (q (w 0x1a4c4b588c2814b 0x21fa084c83f0db6 0xa7c16c888d14d2 0x84e0528047023a) (w 0x8a41a8830f1715 0x13440848c97064a 0xb6c40f804711a6 0x84c08e80a5053e))) (q (q (w 0x104c21b86228213 0x13442a1854709fa 0x20c461687a70936 0x8a6303804712d6) (w 0x13f420987f71b2d 0x1f2c24d84d117ee 0x1fdc4cc45979062 0x1f745fb84fd0826)) (q (w 0x126c2688ce30a16 0x106c659883a8c47 0x150c2248ac90a6e 0x188c5f488c90a0a) (w 0x84c30380470b2e 0xc9434789970212 0x248c155817d192e 0x98c07480a50d1a)))) (q (q (q (w 0x1e5c1e94213823a 0x13dc28584d90e4a 0x126c26888b91182 0x357c03485430a8e) (w 0x8a44178c25116a 0x4740748213020e 0x42430380a5008e 0x104c3fb8d7e814b)) (q (w 0x13443e68bf709fa 0x216c023884d0936 0x264448c40a5814a 0x2fcc2eb892c8213) (w 0x4c00b835e823b 0x84e1c2837f07aa 0x2b1c00b836308e1 0x8a61ea8013001a))) (q (q (w 0xd661ac835b08f9 0xdf21adc6691ad1 0x30c05243d38dd2 0x1ec223ec85b0893) (w 0x126c66f849b19c6 0x11f4023884d0b2f 0x29622480a50172 0x25a224c0e90f9d)) (q (w 0x11fa23ec0370062 0x344a311c4db088a 0x10ac2e885cf0af6 0x27822bdc7071ade) (w 0x17a406c32902fe 0x17e1d3853f0846 0x2ec241dc085012d 0x129c2bd491981da))))) (q (q (q (q (w 0x1de405c889e925b 0x163c3ce47798a16 0x1e7632986550c66 0x2ba244fc38b1775) (w 0x1e743f34ae98ae2 0x2e7e226846a8f3b 0x3341bc4bb1899a 0x265c357875717d2)) (q (w 0x3002066c6d50db2 0xd2a5f9c5870a82 0xa525fbc25705a2 0x3542600c2d102d6) (w 0x35c2384c2585ae 0x5c006801306c6 0x30e62c8821307aa 0x193c64f8c4108d5))) (q (q (w 0x1a040118be898db 0x1f4c649874f0d66 0x8e0c2826302b6 0x14723a7c2cd1209) (w 0x185463647d388d2 0x328230ac5f10bea 0x31b653682ab0bd2 0x31b25abcb570a75)) (q (w 0x59a5b4cb690bda 0xc54169861d156e 0x2ade00b80d682cf 0x27d2636cd5f1aa5) (w 0x17ec2b8847106ce 0x17ac68e864e98ef 0x13443bc8d470bf6 0x194a3bcc15b122e)))) (q (q (q (w 0x1de417e8c8d18ee 0x245c268850b0172 0x31b60618c6c8ef3 0x10d4114800d156d) (w 0x134427e84130eea 0x22cc24f8a00956f 0x31de2fd846a893f 0x177263ecb6d0fcd)) (q (w 0x32162178dbd083e 0x15be291856f08e1 0x1e723bcc9970ef1 0x2de4091479d903e) (w 0x32262e984f88247 0x1dd449e858d0451 0x134464f889e8453 0x227e27487d08eeb))) (q (q (w 0xe545b4c0e916d1 0x30c2854c8f830a 0xf261e4813a8a17 0x16d40d083a70a7d) (w 0x328605380d69923 0x323265dcc8f1185 0x17f418a8c010b32 0x14da600c4d10f4a)) (q (w 0x325a65fc34f1966 0xb142054a8d951a 0x29de53b896a9993 0x261440c85f91961) (w 0x15342c38c5912a2 0x32c63058d3292a3 0x13f266ac5fb0ee9 0x1fdc27e4cd9929a)))))) (q (q (q (q (q (w 0x336666c85fb0eea 0x2eea55bc4d1156e 0x194c6208ce58bf6 0x33a614780d5191a) (w 0x8a626884130451 0x2ada67dc4d119d1 0x33ec1144cfd8936 0x342e24d8a6919fa)) (q (w 0x13444a687f719a9 0x343e2f88cf68fef 0x344e268854d18b2 0x126c2688c571939) (w 0x18c438f8bb098af 0x194c28b8ce48e3f 0x33b25d8c4d1191a 0x327626882131872))) (q (q (w 0x343a672c3d506c5 0x126c26886531762 0x10bc27484fa9763 0x343e2f689ce99db) (w 0x2b2218cc3191741 0x9f40524d198372 0x75c126802a9a3b 0x34ee045802a849b)) (q (w 0x351e04d820b0055 0x17e418b83151449 0x353e2c38c59130a 0x19826adc3951429) (w 0x103a330cabd0bca 0x3302207cd410bca 0x31dc3294abd8346 0x2c7e58f87f098ef)))) (q (q (q (w 0x18aa126c0890499 0x841be462b8722 0x2d5a6a0c3bd076e 0x14a25abc38f08f6) (w 0x198223bc5e908ee 0x24411d46619286 0xc543bb8bf69acb 0x2fde0b88bde8eef)) (q (w 0x359e1f683e90a39 0x103a4d3c9a70add 0x35b627b8d6989b2 0x30226b9c0f50585) (w 0x111c4db4c0980d6 0xe5433d8ae2888f 0x39c1ce8aae936f 0x2abc152852e95c7))) (q (q (w 0x19642414d759356 0xeaa6bdc91f155e 0x361629a853700ba 0x11c2315c62b0905) (w 0x8242fd859904da 0xc545f1840d0caa 0xcd465f459989a2 0x35ca5f1ca0f1922)) (q (w 0x78418c4c918346 0x3d43e84cbf83ca 0x361e1fd809a9ae7 0x36360bb83850a45) (w 0x26de48f89ab136d 0x1862360c6870d81 0x126c6caca690c2a 0x369667e883e9b3f))))) (q (q (q (q (w 0x1be43a9824b093d 0x156444687790246 0xe54268881f11da 0x29a2091cda51a16) (w 0x134441f8c2d0c2a 0x350c2858752893f 0x367c476890709a2 0x155c2688047093e)) (q (w 0x33f447b41238246 0x33f446141238246 0x33f442d41238246 0x332444641238246) (w 0x20fc47b8cbb10ea 0x1ec224fc12309a2 0x126c5348cfb0452 0x292091c123093e))) (q (q (w 0x126c534859719f6 0x35543c042298246 0x250c5d08c11064a 0x1f9c3468be31246) (w 0xb1443a80e912d6 0x29441f881f111a 0x323432985f11832 0x34c06a828f115e)) (q (w 0x230c05284d10172 0x127c2cc888c893f 0x8a409180a50aba 0x127c205888c893f) (w 0x8a42688123014a 0x127e114888c8817 0x29424f83150f39 0x8a426881230816)))) (q (q (q (w 0x1d742f6899e8453 0x2d42205c15b06de 0x26745eb449f81aa 0x1222285c36f0abe) (w 0x12322cbc44b092a 0x37c0834599974e 0x1e0607c8b228ef3 0x2df23cec36f17f5)) (q (w 0x1844699499d8b62 0x126427b499f8932 0x2e9e21e849296fb 0x11825cac2cd1729) (w 0xb3431049c5938a 0x246e0bf891a97c7 0x2fee27184c909e9 0x158a03bc3e500ed))) (q (q (w 0x1d5c64988b302c2 0x12043928729122e 0x190431485e50c4e 0x1d1461e83950ae6) (w 0x2a8415543e58f0a 0x98c05e80c71236 0x1d2c1b98da08ac7 0x2fa408386cd1542)) (q (w 0xc1c18086b90ac6 0x56c037880d0bce 0x624573456384c6 0x1740d246298652) (w 0x191a573c5370a6a 0x33c262828512ba 0xc341294c118612 0x2d2c5888b6d185b))))))))) (q (q (q (q (q (q (q (q (w 0x268c3958db49623 0x2dea664c43f0d26 0x25ba067c0cf1952 0x1da2654c15906e2) (w 0x132c27b422f845e 0x5340a786048ed3 0x342e02e82c299f7 0x7a2699c6310959)) (q (w 0x19525f8c32d17e2 0x2fc46aac58f062e 0x44c0598493075a 0x10ec699800f015e) (w 0x114430883c7079a 0x2cc5f883ac815f 0x2ce1e6800f0226 0x2cc08a82ed15a1))) (q (q (w 0xf1c2428b29065a 0x2bc65686310c22 0x132c4d7876909f2 0x3cc25640af89c2) (w 0x26bc31880af0926 0x138426584510c22 0x2241288510815f 0x24ac08e88608167)) (q (w 0xeb4059843b0126 0x3e409d849300ae 0xf1c1e681110666 0x26bc05784510c22) (w 0x207c27084cb09f2 0x24e27087690932 0x2be4268047109d 0x44e04982cd11c1)))) (q (q (q (w 0x44c08ac89b0f6d 0x1ed2089c0931012 0x11c402811d9136 0x207c44d87c2890b) (w 0x2efa256c48514d2 0x10ec05986c98d92 0x136427c87e7084e 0x31640378907081e)) (q (w 0x234c47b81231186 0x12b41668341103e 0x194c18783c7079a 0x132c20680a5008e) (w 0x2ce0d581130c62 0x12b640f8897107d 0x126c48288971061 0x12b430582cd0c3a))) (q (q (w 0x11c04980b3095b 0x11c40240938226 0xb1445540b39012 0x32dc30d4113912e) (w 0x225c469860b059a 0x48e08980a50246 0xb34242492b912e 0xb141bd448591a6)) (q (w 0x105c364437b97be 0x136427c87e7084e 0x23dc483840f00de 0xcb4209849b1186) (w 0x194c32783171872 0x121426884ad18b2 0x24c495837b014a 0x32142ad441788ea))))) (q (q (q (q (w 0x42416683470426 0x2de43268b470ade 0x17c444b8093062e 0x13441bd85fd0bf2) (w 0x2ec439141098bf6 0x29426881090caa 0x48c20b848506f6 0x317c40f4109912e)) (q (w 0x1cea084c109100a 0x17c430880a71656 0x97c50582bb0572 0x5d4196834b05f2) (w 0x2f7c01c8271062a 0x36a4162889b17ba 0x18e46d481130c72 0x310464641138212))) (q (q (w 0xaf418b87b51486 0x9e4004861101e6 0x48e44d81090f6e 0x12544f580d716ed) (w 0x4743db837b8896 0x44c084889b0246 0x20241bd8804823b 0x125455b4123802a)) (q (w 0xb3446982cd11c2 0x4240898123023a 0x231c4cf88d2823b 0x2f94675437b8212) (w 0x27ac64e84e50b2e 0x105e308844b092a 0x134427c84310f6d 0x105c27487da890b)))) (q (q (q (w 0x24c20b84850126 0x17e42fd89a6890b 0x300c2c8864f191a 0x134420b84850426) (w 0x44c091811d06f6 0x225a089c1090126 0x4245fb811d8246 0x202444b437b8226)) (q (w 0x300220bc1090226 0x36a418a877704da 0x105c521811d0c72 0x426089810906f6) (w 0x225a08ec91717ad 0x4260898109100a 0x2f5a089c36f15ed 0xb3408a437b86de))) (q (q (w 0x424023880911c2 0x4244cf87c28213 0x105e27387e6822b 0x4540498bcb09f2) (w 0x1e02049c109133e 0x24c67f87e70666 0x24e084899f022a 0x141429f814b12e9)) (q (w 0x2964570882e822b 0x12b627387c8890b 0x15be60180471949 0x17f620880130759) (w 0x5c1ea835f1485 0x10dc0a38ca50026 0x1c8e2728ccc8d93 0x3f23b4c4e10ed1)))))) (q (q (q (q (q (w 0x123e247877789ce 0x193c3c0c5f115c9 0x225e00380fc8f93 0x226e0c5839d16d1) (w 0x181c28285430a69 0x1e5c68b87989257 0x14046a585a10646 0x78412f43238ae6)) (q (w 0x133c23541db83b6 0x27ba505c21312eb 0x2cf453d49ef860e 0xd8c2444ad182ee) (w 0x11c4334ae186c2 0x150c2904ae590d2 0xd4413b825295ef 0x14041f2425397f2))) (q (q (w 0x2cae05380fe87cb 0xd2a5a3c3330fb1 0x28e45cd8c1b03fa 0x9c45a382bb033e) (w 0x2b144688d0d109a 0x201408482cd11aa 0x6ac23a88c90c16 0x167c36f4b4790fe)) (q (w 0x22cc0db8a011926 0x26ac3578a4d0e96 0x234414486c70d9a 0x56c68680c30612) (w 0x155a36fc39500de 0x1b7c42684b11006 0x6ac464860b100a 0x42446a8b471196)))) (q (q (q (w 0x31e2084c87f08ea 0x1f643da887f04aa 0x15d626e85748dbf 0x42608486df1061) (w 0x157a36fc2631519 0x14ea546c40b0bd2 0x2ca5a3c14b029e 0x3172059ca691312)) (q (w 0x161c3c44b778aa6 0x52c0088d2c977f 0xf7c6e34bdd829e 0x137e39b84de97bf) (w 0x14ba39bc5910a45 0x11825f2c18b0732 0x8842e44bf18886 0x300620883ac97ef))) (q (q (w 0x16844978c53155d 0xc5458f4c399286 0x5245494b1f8fe2 0x147c2cd8a93829e) (w 0x7660a7814903b2 0x18da360c6c10485 0x18245088cfb079a 0x2ff2620c44b03ca)) (q (w 0x32c5464bfd864e 0xda42bb8912951b 0x9f41698b1e9227 0x1b1c55a86cc963f) (w 0x98c6974ab584c6 0x299e5338c9498a7 0x202440283950225 0x1bc31084990936))))) (q (q (q (q (w 0x1d8429385010aae 0x4400580150e2a 0xa643f841138356 0x1d2c08389f50172) (w 0x280c3a3871d0d1e 0x1bc1b78149029a 0x10fc39e80e9098a 0x15cc24c8809120a)) (q (w 0x2b0c40280b31046 0x54008800b0ec2 0x44c40886070c3a 0x2cc41185730b7e) (w 0x4400580150e2a 0x24bc0fa813e8227 0x1e6c61e8c930c82 0x259c26d8917124e))) (q (q (w 0x3a464187530eae 0x350c2d086250a02 0x202439f873d072a 0x2b0c51886070c16) (w 0x1fec008800b002a 0x2cc4118573102a 0x32c285873e829b 0x11d421f80051b1e)) (q (w 0x1d8440a814f0296 0x7d600a80110016 0x1cea285c4d91a95 0x208c2b981f51312) (w 0x1d840a688050166 0x1fb400a80110016 0x2c00a87150226 0x1b4454641138022)))) (q (q (q (w 0xc244ea414d82b6 0x1fec2b141f582b6 0x1b3c4918693102a 0x2adc41181f50d8e) (w 0x1cf40a687310c2e 0x1d0416b8711059a 0x1c543b0811305a6 0x33dc00880150016)) (q (w 0xb3439e814d0e62 0xb4c3a082d70e22 0x2c38a87610226 0x1cfa0fac011002a) (w 0x2adc3038823004a 0x534398849b03ea 0xb343a087110e7a 0x1d8408982d305ae))) (q (q (w 0x4400580150e2a 0x44e16b8d98804b 0x79462084e10c6d 0x48c304844b19f6) (w 0x323c39d8a3105a6 0x1cfc39e81130e22 0x115c24d8ce31962 0x4400580250ec2)) (q (w 0x134c3274123802a 0xeb41ea87810b22 0x5427384e501fa 0x2c520f2c7690022) (w 0x123424480fd1802 0x38410b8b7283eb 0x24746bb82e185c2 0x26ac69182ab1556))))))) (q (q (q (q (q (q (w 0x1c5c36e86b30d02 0x32a425c84610e42 0x7940fa843d09ee 0x98c30b8613030a) (w 0x1d044bc873b0e22 0x11c06282d70e7a 0x53c0598093163e 0x1d8439f88150ff6)) (q (w 0x54008800b004a 0xb820a7c123100a 0xaac555891d13de 0x1acc34089ab1a46) (w 0x1fec39087170dba 0x2afc1318185102a 0x1d840fa843d1952 0x7642a887111046))) (q (q (w 0x126430485bf029e 0x32c4cf873d04c6 0x944c482d30e82 0x5439f8123100a) (w 0x2c25680110016 0x1d3a091c0150022 0x2024647873d0c16 0x7642a887110246)) (q (w 0x943b0873f029e 0x54008800b0b7e 0x2f741d18c808247 0x181c2a18ac919c6) (w 0x52c00880250246 0x48e1f584f6804b 0x172a0a7c4910de9 0x15cc2d086251352)))) (q (q (q (w 0x54012873283b3 0x2c45780110016 0x13da012c011002a 0x7d627081e58992) (w 0xb862b9862511b9 0x1222256ca5f0755 0x190a2b1c6090932 0xec428646138976)) (q (w 0x185e26089128763 0x1b4605f80c90ce1 0x41a37ac0250e5d 0x8cc2dd472f818a) (w 0x11ba119c53b0a6a 0xb4c4c44747892e 0x1fee16b89888e9f 0x2eb2356c06f0d59))) (q (q (w 0xf141e883cb133e 0x12642474815804a 0x941b183610ac6 0x11aa247c8150c12) (w 0x123c4574815892a 0xdbc2628b0c891f 0x9f406b48dd8ae6 0x241660a860481af)) (q (w 0x8ca489c2d30c39 0x16fc4bcc6070a96 0x941e5836106ca 0x28c62a889d09353) (w 0x11ac25c8a851332 0x1684557849b0f0a 0xd942df87350c4a 0x1bd44d4873f072a))))) (q (q (q (q (w 0x1b94002873101d2 0x300c1af836304fa 0xf441e283cb091e 0x1cc416a8a69004a) (w 0x300c13e86e5000a 0xf441e283cb091e 0x2e2439949a9804a 0x1cc44d4873d0936)) (q (w 0x123c60186e5000a 0x941e883c50796 0x7845fc49a984fa 0x181452fcc4f0c6e) (w 0x1cf430582c904e2 0x1c441b28527191e 0x9c458d8904961b 0x27c2482c6070592))) (q (q (w 0x150c3478715124e 0x241439e8c3112d6 0x2e4586873f0c0e 0x2eec23784b90e6a) (w 0xd841b2849b08d6 0xd7c1b189a90e22 0xf2c2478c030dea 0x241601283d1078a)) (q (w 0x24142b789a914bd 0xf2c1e283d1091e 0x182c13886050592 0x297e1b2802506c6) (w 0x15c42b98c731331 0x18dc2a188a6961b 0x9c43028a5f0466 0xd942df860b0592)))) (q (q (q (w 0x15bc4d4836306c2 0xf141e8848f120a 0x157a453c0250796 0x297e21f896b14c6) (w 0x10fc58fc4c51971 0x181c61885430e2a 0x26a4453836106ca 0xd7c2b78735161a)) (q (w 0x123c60189050e62 0x941e883c50796 0x268c6be4bf98dea 0x2fe42f1850d0e9a) (w 0x30c42a1871506de 0xd7c1b28607161a 0x300c21f89a906c2 0x123c2b787350dea))) (q (q (w 0x941e583c507a2 0x1d3645389050e62 0x1cc42b784c50e69 0xf2c1e2848f120a) (w 0x1b2586c02507a2 0x3b407589b50dfa 0x2bb426e84db087e 0xe540c28b0d081e)) (q (w 0x229c39e874d0e7e 0x26a438889050e62 0x123c60183550dca 0x941e883c50796) (w 0x2dfc3a0406d8dea 0x300c023873500da 0xf441e283cb091e 0x25e439f40eb804a)))))) (q (q (q (q (q (w 0x324c13f864081db 0x1d4c48b89270e16 0x14042b986251a86 0xf2c2478c030e7e) (w 0x1b43a086f507a2 0xf1431c8a310e2a 0x16fc1b2802506be 0x941e5836112f2)) (q (w 0x2eea13fc5bf06ca 0x9fc39a86e58936 0x1cc4012836306be 0xc241f2427f81d6) (w 0x350c20789ab08f2 0xf2c2478c0306aa 0x1d0401283d1078a 0x1cd413f86f500da))) (q (q (w 0xd7c1e28a310e2a 0x3b42df8365004a 0xf2c1b083650b7e 0xd8c1af86e5004a) (w 0x3b60758731004a 0x190c3c88a070f09 0x150c39f86250b42 0xc242f3899913a2)) (q (w 0x2eec25c80b90e6a 0x16fc24d846b08de 0x300c1b1835f06ca 0xf441e283cb091e) (w 0x1cc40368741004a 0x1bd4076871101d6 0x3ae2d0821880db 0x339a036c06d115d)))) (q (q (q (w 0x138467340ed89ca 0x181425a80168433 0x148a13fc5050746 0x113c544435594fa) (w 0x10e427e43c59a02 0x17942f1857c8797 0x19a21f2c63f07a3 0x299c48e4479817a)) (q (w 0xc24067457d887e 0x126c62b87b0819f 0x1ac03289b68dcb 0x1bf61d1899c8deb) (w 0x29da388c18514f1 0xf462d474184c6 0x182c1668c708e9b 0x229e2c4851c8f63))) (q (q (w 0x9541a8820512a5 0x112c3a342059642 0xf401c8746920b 0x9dc0f440398896) (w 0x133c2fe4747857a 0x25e627b84fb0992 0x30c24d4c06f1815 0xe8c56943b5876a)) (q (w 0x132400649b78c1a 0x1d72503c74d099e 0x133c6534a318a02 0x30c184828894cf) (w 0x29e6180891a94ef 0x292a53ec4c918d1 0xf641be4a4b880a 0x28c60ad8a3095a7))))) (q (q (q (q (w 0x2bda3d7c4e10f5d 0x95c0e44af78a0a 0x34c2364b0d85a2 0xc5466b4b7f889e) (w 0x79c59384829777 0x33820f3c0e9123e 0x2d0c4d94b2786fe 0x2cdc32041d983b2)) (q (w 0xd4c1a882fd064a 0x18942b981d9047a 0x10dc2188d7e83b3 0x2cde11c80949367) (w 0x212a5fcc0051099 0x1bb62a388530dda 0x21645428dcd0f15 0x217441286250dda))) (q (q (w 0x2134057843f000a 0x2132542c47510aa 0x8dc0f44c0b8b02 0x30f616b861c982b) (w 0x30d407b80f115c1 0x1b743aa87fc986b 0x1e7c3cc81850ffb 0xc94199865d1086)) (q (w 0x1404667852c9883 0x205c6538d7e98b7 0x18642ab8769162e 0x115c05786090932) (w 0x6ac284852710ba 0x317467e884c98bb 0x2ada62ec50910ba 0x30f44224c5f8932)))) (q (q (q (w 0x317441286090932 0x1fdc65e840e98d3 0x185467b855310b2 0x2bc24d84d114d2) (w 0x31744128c69109e 0x1fde42e884b0a12 0x13446898d6d10b1 0x212c42780af0936)) (q (w 0x2be3fb885110ba 0x13dc3fbc4e70f99 0x126442e881718bb 0x1c8c3d44c69815e) (w 0x2bc24c8c6918f3 0x317463c8816815f 0x214c052884f0932 0x26ca057c85d015e))) (q (q (w 0x205e27b84fd09c2 0x327c65089710f99 0x1314426844b1846 0x285a62ec4b9015e) (w 0xeb4062871b19c6 0x13242b1884d071e 0x13ec4d984510432 0x18243d48723102e)) (q (w 0x109c27d471b80de 0xb5c38d8824902f 0x1324605471b902e 0x13ec27b89b30972) (w 0x31a616b86489817 0x212c62e87f70e35 0x1bb238dc4991312 0x182c561884d098a)))))))) (q (q (q (q (q (q (w 0x212c64788430142 0x154c2a6882510a2 0x34fc1a646ed815e 0x2b0c3e6884d1882) (w 0x323c42180a10c16 0x212431288251096 0x214c38d884f0dda 0x76442847f7815e)) (q (w 0x21643fb82d70aa2 0x213c05788530dda 0x126c5fc46ed8e36 0x213c42a82d70c42) (w 0x15b23fbc6ed0e36 0x212a424c8430142 0x1fdc4128849191e 0x214c38d884f0dda))) (q (q (w 0x1fde21c87a88ddb 0x3052429c9b30f51 0xba42f085df041a 0x184407c8a869367) (w 0x77620e81dc97f3 0x26ac3a483b112a9 0xec628087850f16 0x246a4aac06b077d)) (q (w 0x1ff43cc4c1584d2 0x16623fec65d0f3e 0x2e522ccc33301f2 0x243a620c60b01f2) (w 0x9042e847958f2a 0x17642cf89688ba3 0x15c421388591286 0x2a142c089590e2e)))) (q (q (q (w 0x31fc4288a031972 0x28438c882500de 0x189442580a31086 0x216c22b86ed015e) (w 0x17425640a3887e 0x150c282892b0a6e 0x1314051405d8c0e 0x214a051c85b015e)) (q (w 0x160627b84fd09c6 0x133c59c8939102d 0x21642b985810972 0x126c671885119be) (w 0x28c42687cd015e 0x20b22c0c85b0dda 0x247c3a4896b179e 0x1e443c2878b0d2a))) (q (q (w 0x35bc1a782fd0c82 0xc941938581047a 0x216407485730f2a 0x284425882510a2) (w 0x2b0c6348ce319be 0x211c051884d0936 0x181c057862510aa 0x216a051c85b0dda)) (q (w 0x189458f45818e36 0x181c561884d087e 0x21442b98581109e 0x216c05786ed18fe) (w 0x3534651471b9096 0xdbc6b880bf0192 0x1bc2b98cb914be 0x2bd45734795887e))))) (q (q (q (q (w 0x4dc09c83b5011e 0x108c1da8134811f 0xcd457385bb15ea 0x12d431b408f811e) (w 0x1d0c1daca890c0a 0x150c282808f016a 0x211c22b879510a2 0x1364312863910aa)) (q (w 0x213c05187cd09ba 0x28416680af0b02 0x216438d82d7104a 0x23e42d86ed0c0e) (w 0x205c4288c0b0f51 0x23c426849b19c6 0x213c05184d900de 0x1c6c16b88250b02))) (q (q (w 0x212c42d86ed10b2 0xeec23d872e811f 0x1c8438e8695149a 0x1bc428843f1406) (w 0x285c42580af098a 0x21342c0884f0146 0x181c047854719ee 0x26ca051c85b0dda)) (q (w 0x262c12b83510fee 0x1fc4051882505ae 0x1bb404785470f9a 0x298c4b540a390b6) (w 0x250223dc0c51566 0x209238dc96b14c6 0x28c612884908f6 0x151c67b884b109a)))) (q (q (q (w 0x181c2c0884f011e 0x23e42d80af0dda 0x28e1258b7905f1 0x35e217cc60d0df9) (w 0x122a2c0c2130b12 0x108c59b46ed8bfa 0x1ac032866a8dfb 0x23e04788448f2b)) (q (w 0x182424b844b0911 0xf342708a108f53 0x9240448d468f9b 0x1fde0a88d828fe3) (w 0x17a4244838f0a51 0x150417c4817887a 0x14142a28c2e85f3 0x9e407982be904b))) (q (q (w 0x96c6ab42798c22 0x47608e87669087 0xe943f780a706c1 0xe145f343a58f52) (w 0x327c1d28c228fdf 0x13d21d2c44b092e 0x2fb2422c3ef07f2 0x16ea423c917124e)) (q (w 0x4742e54849846e 0x15144d0411d8b42 0xfd41c4484d8a0a 0x19d42af4037806e) (w 0x245c4b1836f0ae6 0x11e6063847887eb 0x29c016804f0e61 0x121624281068ceb)))))) (q (q (q (q (q (w 0x1ee1c0807b07f9 0x118c23083df0b5d 0x21462f4875c8b5f 0x9c414b82b5016d) (w 0x14140ba8d06816f 0x1f1c11b82c2856b 0x1e0a429c60f033e 0x114c00785051a4e)) (q (w 0xba4159829690ab 0xa3468342e984e2 0x2428284b316b6 0x2c4229844f0bf6) (w 0xba442a85368163 0x141430780ad0162 0x2c607983aa815b 0x1e0c29b82c30836))) (q (q (w 0x2b430282f5001e 0xba6307850504e2 0x29c5ad8291055d 0xbd417480b701a6) (w 0x2b43028a8905de 0x2b613885050c1e 0xad205bc4c510fd 0x147c106829b01a6)) (q (w 0x14140cf81e902ea 0x2b400a800904e2 0x147c2c58848856b 0xb0c15f81e90522) (w 0x5413880a710a6 0x14dc3c1841b015a 0xba63078505056a 0x5d428f820d0535)))) (q (q (q (w 0x7a4058885290ab 0x14dc20d82e910aa 0x5405682b50f06 0x9c4282860f001e) (w 0x5dc1578b50815b 0x7a422a8b5e8163 0xabc2c583cd0536 0x1c0bb851f0756)) (q (w 0x194c1f8851c856b 0x16ec4e985870b9a 0x14dc02d83a710a6 0x9c430781a30f06) (w 0x1cea174c5051a42 0x2b41748731008e 0x16d41d5878285d3 0xa6c4e9819f0f8e))) (q (q (w 0xba40038177055e 0x7a2174c2710a0a 0x215414d859b0622 0x148428f82af0706) (w 0x68c1b08177056a 0x14dc29a87c70296 0x2b413885050c1e 0x5d41578854856b)) (q (w 0x13ca1d3c2710a0a 0xf1c1c4851d0ba6 0x181422a84af0952 0xb24161849d05ea) (w 0x1e0c578805b15ea 0x9c4282860f0346 0x22ba1f8c2b5015a 0x2b41f885cd951e))))) (q (q (q (w 0x13ca1f8c3a703d2 0x181400684af0952 0x166c17785b10ba6 0xb241c1829b093a) (w 0x2c4290851f055e 0x183c0f483f102ee 0xba415a82710a0a 0x35243c140b1874e)) (q (w 0x2c40cf85b510a6 0x2c615a82710a0a 0x2c415aca8f103d 0x84c45380128163) (w 0xb0c17a8605089a 0x9c429983ab00b6 0x14145048c6b03d2 0x16c430780b117ba))) (q (q (w 0x68c0bb88ae85d3 0x148453d835e85df 0xfc454782ee87e3 0x2b4174853b0346) (w 0x183c0588bdd0a0a 0xd840bb83f085d3 0x141429b85350346 0x183c0588bdd015a)) (w 0x5df 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,761166616981053492),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,119860593524880),(17,3984960646211910934569),(18,1335409),(20,130868728892618215167950853),(21,7674764365755724210318),(25,8154397711225463095432),(27,14228693133),(28,1121514519010779269),(35,16979255381),(41,117661570228361),(42,169876023050248),(46,9187550532427633623254),(47,609136323133350497794323972231),(49,15348082927576656674823),(51,12101455965657785245703),(54,80273342496881),(59,1207024626471903236),(61,71334740884036637108084869),(71,1474612),(73,16980123831),(80,1121502422502916148),(81,9335137994714264248482),(82,139103724535895),(86,8560329707621518319763),(87,136901278269492),(88,70126220964852522586398901),(89,139104932528291),(90,117661972979867),(91,116561118470237),(102,93997782959210404992401449),(103,562996688168853554),(107,81923415244853),(109,14228553877),(110,1071984270166769830),(117,13208377720165358035017),(118,9076770979996205965447),(132,75264044941172009836642377),(134,1491011),(137,1121522215793729705),(138,609138438938101360918879723692),(142,4169450606049742061616),(145,122060287910093),(150,8191210140077751648279),(159,262470492037476332793527459884),(160,8892393620598848618670),(161,9335174030110769184956),(162,139102718107836),(163,119860794368133),(166,3726625148993521754153),(167,14056981996249889415216),(171,1139547611097202740),(178,10773132750418941878276),(179,9335174016364457664680),(180,10773348927599370608644),(188,810742502202318980),(189,1026915284316102788),(195,2150190453584585897409895756611588),(198,32040297805993102333558828),(199,10847144907794660253702),(200,732949363068065805943653335046),(210,819750800968704134),(211,1035923583082487942),(212,1035927981531652230),(221,833265998501306502),(225,8597119588787312271502),(230,1720442132025958439),(233,9297974247153862492214),(234,3910993502292410744876),(236,7121271943510383976549),(237,1080966726785761424),(238,15436669071),(241,15237474523479968129046),(242,122060489294037),(243,1022612829947960112727198457911),(244,102266259734690),(246,4132548085960566751269),(250,120411020517589),(251,10773389486384832880644),(252,1603336999258267693),(258,58337459959424040402411665),(265,1031444175731146949),(266,9150657044827889516646),(267,13209264929289064030255),(268,9076784491345179459719),(270,1396146124410445839),(271,1121522215525195945),(272,309519165997544756919495245870),(274,128452426897000134244352014),(276,1139536064345866327),(279,106115221545127),(281,74357793388417197140459718),(290,4132548085960566751276),(294,8892267504412428329105),(296,869296994543485073),(297,40878649500611398897027081660515287202),(302,8855301943827497287845),(310,139101979844796),(311,1261030437128667143),(316,968375087236694163),(317,837769598330101906),(319,40878446674046132131719805835955888275),(320,851279296895164548),(343,8560320698774942154901),(344,1107986675685154966),(346,127555631227043),(347,74659729681894428019957924),(348,855785096552431766),(350,74356059178275094828253334),(352,616563055420211393316076634262),(355,101717107875892),(368,208915598811237),(369,1396149423549374502),(371,126035017979635242799349786),(372,596759340813604974218165280949),(375,71939646596778059493728437),(377,119859586490514),(379,16712007895),(380,1085494519158989007),(396,9335137989765656592546),(398,138551351550132),(399,138551351550127),(400,138551150149807),(401,4612194981816908365865),(406,869299743725289634),(411,860288145685758111),(413,67102467358087024028598414),(414,828761849185280148),(417,869299743725363377),(426,75868544807525020499157156),(428,188022797295683),(429,49183504813245866964854251157456994308),(430,5132024103121443089840328007811207),(431,887298196832829572),(432,896305396087570564),(433,950348591616016516),(434,124804368744580),(444,7261835529744121302002566739337220),(445,13134568225872584286281),(446,11953940565911115702276),(451,125358554316997),(452,116561924366468),(453,125358017388676),(454,125358554259588),(463,12027736546106405347334),(464,12027736550504854511622),(466,9187478468785342161058),(467,70126220964851421128597677),(469,117661570228358),(470,126457663250566),(471,126458200121478),(472,115154243088435036375621705),(473,596758434119231254397359390888),(474,9298267022916855414939),(476,1481744757457436742),(480,15053020595190753755202),(482,74357276793990548076806291),(484,8191336257911895875726),(485,132505916866705),(487,107599010140683813456879657),(488,4538385486423817625673),(489,14315123807345938309124),(490,119860593524899),(494,15237433991081509568534),(496,11363649242107861958661),(498,114852565035852490252918857),(499,129661279064764051601522700),(504,574473397570477063281619124358),(506,126035128889805807785943060),(513,1477232909882040388),(515,1657386792527716423),(516,1860048774350102601),(517,30528992889953937791459348),(518,1139548159443738805),(519,508963389050642505),(521,14765719759),(523,16644825303),(547,188022797295635),(548,100066162040855),(554,981902380739747986),(559,623994323909329235074583462020),(562,187468209094664),(571,13208364209366274596947),(572,1769950940997263366),(573,4612077878329112715305),(574,936857034120347781),(578,1261100264304328724),(581,999917878962077846),(583,968354193227153521),(584,3121521),(591,8449568153646822473861),(593,76473745681695617137934504),(594,1531276106215890964),(595,1891562427138105370),(598,120960641982598),(600,1121531562716307637),(601,5071174397523272421231499501068471),(603,1117020816129425449),(606,136903694672053),(609,121510263562405),(623,32040039506532928642973762),(629,1004420928095387807),(630,7121271974299998347409),(641,222108194734179),(643,136904701386921),(645,1720497661591560295),(648,9334921800490532847778),(668,1026939476591943827),(670,71335183677961894102442152),(687,12544240880419607224340),(689,1121518367436062918),(692,262463237744594295481530769412),(693,7748727289708029658852625431715862),(694,136904768422071),(695,9335034403677772824780),(698,555404300915976843947222932132213518049346),(701,65804249997893968256935446047940362281),(702,3210116313280722427957),(704,72846304058987637320040653),(705,74357793388417197140197542),(706,103912238129234),(715,1108007568553976006),(716,609133602681357527047197876383),(717,1135039063399170220),(718,1135037413527748780),(727,6896266878942124277306173086023684),(731,131957436235982),(732,131957436235950),(733,131957436039342),(734,131407076245678),(742,8560113508448642056324),(744,13577312604387119833129),(755,4612194980714644938793),(759,1927607717301207090),(766,1035947775090065607),(777,14020088513048997437500),(778,76473745681688469708644537),(779,114860497212371975625351241),(785,188022595969046),(788,4501501006575768625199),(789,484618917284410936155224662267531169546244),(791,136904768413865),(795,138555311210682),(802,1711436585126035516),(804,1121523315305283753),(811,1117010369559912541),(815,1535760461839237140),(816,124828380101250448532160599),(818,1751936540138848260),(819,1616859344019447902),(820,1769950938648330244),(821,1787965337157812228),(822,1711436586065559605),(823,124824616366432827151122451),(824,1823994134176776196),(825,1842008532686258180),(826,954846144130785364),(827,15385147558008749203476),(828,4612100396326377136148),(829,1540287703248609299),(830,37783101282028116576272420),(831,126033542186047456325828627),(832,3547445),(833,1116998823279165602),(835,1751958533056086060),(836,14352044320389790793794),(837,589387837002693854732814973197721404506118),(841,3514649),(842,3547417),(844,3514653),(846,3252517),(849,3252519),(851,869295894964773023),(854,10330559527381406916630),(855,3481897),(857,3547433),(858,14794766178158820032578),(859,14942340130748496445506),(860,1783483730447679532),(861,1819512527466643500),(862,1842030525603495980),(863,124826092304153396034289690),(864,3910970979345934680104),(866,1121531563320213673),(868,76472601839430265340043348),(869,68725181423666),(872,1824004582758588422),(873,2548009),(875,3137847),(878,3547447),(879,3210012724991399206932),(882,1139547611030266004),(883,138554573168781),(885,3252549),(886,569519521498016850241197277334),(889,3252551),(890,8376890211578125316253144548966409),(893,1481746407194722384),(894,131402243891334),(895,609136020754362200886062203014),(897,218259904036963),(898,136903694672041),(899,14610298737421724516418),(900,136905372393641),(901,1878068121400131634),(902,1896082519909613618),(903,1945622115810689074),(904,11437445226701668032534),(906,1026900988382969956),(908,136904701305001),(909,27808503967451400672452628),(911,76473155304808919596728533),(913,118761685901457),(915,3449175),(917,3514711),(919,153937332322312),(920,954843394345042004),(921,105562915258500),(922,1134987379439861884),(923,9335083949870273822884),(924,1080944183911415920),(925,963850593599782998),(926,819735405523927094),(927,1035908187637710950),(928,26296830048980065459666964),(929,100067639189659),(931,609124836788429574634028155030),(932,3449189),(933,3481957),(934,990910679572848773),(935,136903627645109),(936,136353334681743),(938,3449191),(939,3481959),(942,30528992813381748808515604),(943,1117006519793344662),(944,80273342496840),(945,31133234447846165530992660),(948,139102919524567),(949,3481969),(950,8523251547150365327510),(953,1860053722890649650),(954,9335079440773625299148),(955,8228216230860037439622),(956,153941761490952),(957,51177427936563469212387987541813526534),(958,68915560935102388437680265),(959,136354073264332),(960,1130522268155822230),(961,8560329705973257527462),(963,9224480046622218576019),(964,1085497268072390820),(969,3137893),(970,1787969188669833225),(974,1603340297994674249),(977,272377941692741541310297989142),(978,9335178533160573698252),(980,1121518367436087494),(983,1108005919353659542),(984,1121528813735911607),(988,119860593524808),(991,106115221553213),(996,76473265944738765915865238),(998,1121522765751050453),(1001,71335183677961896854233301),(1002,7932928714643804045462),(1009,1387212592636117012),(1013,1121500773102297223),(1015,8449599695888791535749),(1016,62871669760841434258464913),(1017,8523224525002509770911),(1019,10921215642202641129513),(1021,136903627645097),(1022,4501501006573151379494),(1023,9224493560170953719986),(1025,1085473625350774946),(1027,4612235513113841639501),(1029,8412584593506855805028),(1030,1396146124611772457),(1031,8855306451275885043824),(1033,1130524467044843668),(1034,990910129817403588),(1035,886439425257565840973453123667),(1036,76473745654667421699965096),(1038,14021128846212858519629),(1040,960734561463297070718536450052),(1042,1040457422433755271),(1046,983027757818548728225922727940),(1053,7674561686727914750087),(1057,1085498367919267985),(1058,122060287877261),(1059,15385147566807593812028),(1060,131957436039359),(1062,1139537714687090857),(1064,30528439411059537521967124),(1065,70126220964835477874401430),(1067,1387177408666705956),(1072,7932955736241568268438),(1073,1085489570752692431),(1080,1477290084553793577),(1085,15385039467770274086965),(1092,1531292598890307652),(1097,7121289990349184581777),(1099,819742003734659205),(1101,56630687752199),(1102,1130525566757953671),(1103,14966972608),(1104,626473226191606417275875508383),(1105,846777897163571333),(1106,10367565622014466637846),(1109,76472970675218802156044450),(1111,136349240836228),(1113,13208364209366677250121),(1119,1261054626384470024),(1127,1771072098453525004296),(1134,309519165702374330992823803924),(1140,186923352809557),(1145,2535563671855190644037171483623468),(1150,1477224663142137897),(1152,262474118076930293647676858374),(1154,1121514519011033236),(1158,12618036868861838114889),(1159,210015110283326),(1160,1540282755446382614),(1161,1121531561642565813),(1162,34156213174254881670037540),(1163,3416421),(1164,11437373169107428777991),(1165,2150098843603716459575852614696964),(1166,1387155418501275701),(1167,3383639),(1168,126035018141776923609833493),(1169,3383607),(1170,2547993),(1171,3416445),(1172,51509734935509093791522631834990166022),(1174,38368834028399932269453856337132774457569570005018),(1175,1720443784716410942),(1176,15385147566807594008612),(1177,136904768684247),(1178,2810137),(1179,4990064567963310287404147288637573),(1181,1540282755446104086),(1182,9335115471769868869780),(1183,1396149973036736534),(1184,1531274456680013844),(1185,3383679),(1186,3137917),(1187,37783433377478385121067088),(1188,169328817643570),(1189,972891331717488790),(1190,9335178533160573698257),(1191,1261048029314711559),(1192,9335174030110769250472),(1193,869299742987010207),(1194,1477224663142137861),(1195,31133566511758590756855830),(1196,37783101282031965672456265),(1197,1544781406935744532),(1198,3121461),(1199,508963388849315913),(1200,1337598229742911508),(1201,3416405),(1202,128105990357032),(1203,4058747620859629395990),(1204,210015110414430),(1205,10330568534580795875348),(1206,3449173),(1207,25692699239112873404039188),(1208,1121514518809403542),(1209,8043735294171023548500),(1210,972894631594926276),(1211,210015110414398),(1212,1035949974583156935),(1213,4612194981816908087334),(1214,869296994543542434),(1215,9335097462319832735908),(1216,11363442076524398936069),(1217,1724940787072729168),(1218,1139543212245614780),(1219,262470492037476332793191841836),(1220,16711868600),(1221,7121289990348245057695),(1222,959370087072440467),(1223,32039670540121858879045636),(1224,9335097462319832858797),(1225,76472675527316921807814801),(1226,74357461301979076927676551),(1227,3416373),(1228,1026940575633997924),(1229,31133566480215799031472148),(1230,74357830281905344760897734),(1231,136903627645111),(1233,3514709),(1234,1121531562716209321),(1235,39216871107069651019518920144669016232),(1236,10920936402533539455012),(1237,3383655),(1238,2941285),(1239,139102919516314),(1240,1531270607113969684),(1242,262470492295739760873408970758),(1243,1040450275608510671),(1244,1391681012522254396),(1245,37783433282875301464145940),(1246,4612194980716457140297),(1247,208915598770236),(1248,2531625),(1249,9076816018191838306482),(1250,102770058275970783923052564),(1251,36876406926329292692013126),(1252,3449161),(1253,1724912745834758182),(1254,732948758531360015135107252228),(1255,12618036865013211799574),(1256,76171182117838041390874820),(1257,1139514621721690274),(1258,1387141674270367780),(1259,1878131345130995772),(1260,11990861078954968186946),(1261,828762948898160788),(1262,2793801),(1263,13134590742771008118852),(1264,1396149973036736550),(1265,13134590742770001485897),(1266,7859209291242790887558),(1267,1396163716931960851),(1268,74355727132377067642077332),(1269,139102651064453),(1270,74356022284786947610296468),(1271,11363757328498919055401),(1272,1711436585461653596),(1273,9335160511064878760114),(1274,13134568224770857803817),(1275,125357211164741),(1276,106114683756605),(1277,14094969864054763257903),(1278,136904768676053),(1279,3514697),(1280,1477224663142154281),(1281,12544240884268099321929),(1282,3121493),(1283,972894631326163077),(1284,8892375605650314944687),(1285,69219046926248289211367629),(1286,1333157301674344456),(1287,106115489980583),(1289,1080989263283986504),(1290,1477220814650114089),(1292,70126220933327874010955926),(1293,14020088513049064480837),(1294,819754093932625941),(1295,1531279404817883209),(1296,846777897297813668),(1297,4612235516961729716306),(1298,71335183677961894102401192),(1299,1950085029682266120),(1300,945844527621631437004631547953),(1301,1387155418165714980),(1302,125350030385157),(1303,1121496924677243028),(1304,31133566403653505653219348),(1305,9298280510623241437286),(1306,15200680126069894455316),(1307,940942028867029695485570678852),(1308,869298644079460514),(1309,2150183032292206961375767593132052),(1310,1387141674538803220),(1311,2924873),(1312,12138340443856163864596),(1313,139102651064516),(1314,1121499673590669445),(1315,92370050818182),(1316,139101174407337),(1317,262474119442187531080121769990),(1318,3481929),(1319,2695449),(1320,1711436585126060123),(1321,1481731012152557588),(1322,136904768807128),(1323,563017030879060050),(1324,92368641007625),(1325,1121500773102297238),(1326,508954591950872584),(1327,30528587061584316315541524),(1328,228699895136264),(1329,2793753),(1330,1265562078530912276),(1331,132505648406733),(1332,139104932765880),(1333,1265559329550417942),(1334,26297162157928486757777430),(1335,1950105371452784676),(1336,4612235519711112765522),(1337,74357719601440902302277839),(1338,1121513967375269942),(1339,169333179719716),(1340,170158797070203461017491916287379673071620),(1341,8560320698775009263749),(1342,120410819035284),(1343,10920927384338228887560),(1344,14020088513050473963580),(1345,999886538451083406),(1347,1108007568553975958),(1349,1112516666678870180),(1350,12544240880419003080745),(1351,136904768413877),(1352,8560320698774472663204),(1353,127558718431395),(1354,103374594950228149008785430),(1355,990910679707410631),(1356,972895731307806868),(1357,9076843046387410083975),(1358,8389304373),(1359,76472970796818191319736488),(1360,1787965339640979460),(1361,74357830281905344559308966),(1362,563017029469773877),(1363,1085498367650930864),(1364,999917878961823879),(1365,1333105625097642022),(1366,761156171486265396),(1367,15237506057473788264470),(1368,7121298997548305105041),(1369,186925366042709),(1370,93393320049403090404974596),(1371,1139536064547561652),(1372,116558367203460),(1373,4990064567963310287404147288637574),(1374,8523251547150365376647),(1375,1531292598487629844),(1376,999917878961578119),(1377,136905708183736),(1378,136905372786872),(1379,1026940575633998021),(1380,1121523316177813670),(1381,117658348609669),(1382,106115624272045),(1383,1535771458297954312),(1384,70126147105802138955186309),(1385,11953940565911451246596),(1386,1108005919353659590),(1387,1117010917370028164),(1388,13208377720165559099433),(1389,125358352932996),(1390,68725181661244),(1391,3468402264857574031380),(1392,609133602681357510002217107588),(1393,1860047126156468231),(1394,1139528367697477686),(1395,609138438975003871658447847592),(1396,1031448570488528965),(1397,12544812896396356763668),(1398,34155954825252360077754390),(1399,136354408792223),(1400,9076694401758298259591),(1401,846777897162416149),(1402,131957435981998),(1403,1121523316177797284),(1404,262472003526792244406432153644),(1405,208915598581819),(1406,609126650177158998776142250116),(1407,10810300992229699100713),(1408,4612194981816907989030),(1409,10957829906074121445417),(1410,31133234447846165530722324),(1411,196820165517379),(1412,1657386792527913008),(1413,4612235516961259929653),(1414,72846340790325854235574436),(1415,108202661326193491427246103),(1416,8892199939423304171679),(1417,132506051084495),(1418,118761685909663),(1419,132505648423119),(1420,9076626847213795205143),(1421,1121523316177961144),(1422,1121528813870317752),(1424,7121289990347775271057),(1425,932349587141869713),(1426,8892199941622528925858),(1427,1031443076219510932),(1428,9335178533160036696237),(1429,963857191810539654),(1430,1022438075987951764),(1431,1139548160853319868),(1432,1035945576267300947),(1433,5071218964876397398796687138766994),(1434,1121528812863422633),(1436,4612194984565083340848),(1437,1022420481855627428),(1438,1022418282630906004),(1439,1855516035382657060),(1440,130303671771268),(1441,106115220627517),(1442,6896281739058667973788143892611076),(1443,1108013067185733795),(1444,8523224525002509566087),(1445,1085473625417883821),(1446,13208364209365737611302),(1447,1711436586065502268),(1448,8449437547608159715461),(1449,9076874545743393079471),(1450,9076626847213997645974),(1451,51512574883901990418802218112551149618),(1452,8523251547150365376687),(1453,8523251547150365401238),(1454,74357498236005667501957255),(1456,8191183131675536384150),(1457,869295895434616982),(1458,11363433067675876753413),(1459,139104060145787),(1460,463918595073040422),(1461,68725315903548),(1462,7121271971551890391199),(1463,1116984526607818884),(1464,14228299911),(1465,421967749342159459622661963987299036446724),(1466,102761830983071316857487369),(1467,9187564017384435294371),(1468,1139516821281816738),(1469,1531292598487629877),(1470,136904097628375),(1471,990910679572979859),(1472,1130533264211607716),(1473,9335115476717939490980),(1474,1135032458745126981),(1475,125355601207437),(1476,1121515067424563381),(1477,136352395378865),(1478,1657439573716639854),(1479,9335137996365948010660),(1480,122060556329105),(1481,170428463505427),(1482,75264708938390276567982230),(1483,968380035039142047),(1484,1117010918041362486),(1485,869298094457921700),(1486,9334921797191528104095),(1487,990912329042010308),(1488,9335043392732535292066),(1489,8191322747111201710215),(1490,13208332681418425950249),(1491,9076798001593164415059),(1492,8117540287063797440645),(1493,1612350795918647366),(1494,119860593524928),(1495,12101519022650443767849),(1496,1139547610292068540),(1497,7121289989799294664863),(1498,9076667383459068944534),(1499,56826646987983072070380302455825514500),(1500,13134644792563942072388),(1501,8855504620655411175605),(1502,1711436585461653564),(1503,1139543212379906212),(1504,208915598639163),(1505,1711436585461579821),(1506,3969679664935280474793129573946818688950059052),(1507,1117010915759415428),(1508,2535563671855448907461402672087084),(1509,136354073288849),(1510,252559716987521837668862312452),(1512,13208332681418627137543),(1513,869298094457921684),(1514,1535767609805930537),(1515,1603340847884836932),(1516,262470492037476332790507159556),(1517,124833028351988749761298454),(1518,1108013067185864867),(1519,1477231810236194886),(1520,869298094525046943),(1521,1121523865061171383),(1522,13208364209364797939719),(1524,11363649242107862130708),(1525,14020088513049668231213),(1527,108312969494662),(1528,1531274456545263635),(1529,76473450461726243993059496),(1530,1139532215988371540),(1531,61147023387114284271687726732105170990),(1532,999917329071923359),(1533,986407079945830559),(1534,210014103363639),(1535,8892262985418564313228),(1536,126457864577158),(1537,981902380337037398),(1538,8043708269821393158276),(1539,1842020080779714564),(1540,1477236208014245893),(1542,1085473625820594321),(1543,549710667369995814319500083332),(1544,4612235516961259692082),(1545,999917878961037335),(1546,2150098842696874520912291057254404),(1547,13577312605488510918735),(1548,139103456428220),(1549,75264044833085625088704680),(1550,1121496924676399141),(1551,68916815471344631917691028),(1552,1711436585125765173),(1553,1121517267924459668),(1554,1121531562514981033),(1555,106115221594184),(1556,954869236224139348),(1557,105565801316527),(1558,8892199942172083364002),(1560,609136625549358428175966994566),(1561,115154353777909426801123369),(1562,609136322985817104540134269060),(1563,8892267488468435869836),(1564,8377090783557078034445216713990214),(1565,186925366026322),(1566,1121531561642565801),(1567,1121523862912942134),(1568,9187446928742395822239),(1569,9187586560124268249257),(1570,130307027828941),(1571,129661463572743782413180940),(1572,936845489248256133),(1573,770030744659466993303550083092),(1574,534854480019739119655786397847),(1575,138555311210687),(1576,981902380739747991),(1577,169328482099236),(1578,4612194984565821636688),(1579,1139547610292068500),(1580,1139548160853319900),(1581,31133566426180850846867494),(1583,9335174022963004088500),(1584,70126147164364328817426564),(1585,609136020532996765652402487430),(1586,13208377720165357969481),(1587,68915560935102388437680260),(1588,1121523315305357481),(1589,8892375604550803300525),(1590,6247675436386458554056759809785897),(1591,1139547058120097961),(1592,1121531563320582328),(1593,1121526065091354820),(1594,9076770979996407218326),(1595,9335043411976606220476),(1597,3800484172986658979881),(1598,9150454356454902431906),(1599,136904701681848),(1600,1121515618052923526),(1601,33249260510085932839911446),(1603,9187527987483609169974),(1604,1085498917742428380),(1605,1085484072456200324),(1606,139104060350652),(1607,463918595274367017),(1608,74357461157846294518292615),(1609,1603340847884836900),(1610,1540278906820018231),(1611,1396163717401862197),(1612,1387141674270367764),(1613,1914069978505052168),(1614,76473007681314534593249460),(1615,990910679573217413),(1616,98966181159044),(1617,26297162171447533185196040),(1618,981901280825409620),(1619,132505916866765),(1621,169337474687026),(1622,132506051117201),(1623,932349588215685270),(1624,136903694753975),(1625,131957436039345),(1626,1824019427172663372),(1629,1116949338275635241),(1631,1139543211641364661),(1632,8523251547150365376678),(1633,563009332754137141),(1634,71335183677961896250147013),(1635,131957302001805),(1636,1062184593451192378466970550292),(1637,106115221553215),(1640,76471679380615644350529695),(1641,563009332888379445),(1642,9335183030162325938380),(1643,1135039063399170237),(1644,9335133490566693322965),(1645,12080816263),(1646,1139543212782297220),(1647,136905372786904),(1649,136904701681880),(1650,65894242622850078675615876),(1651,9076798002144061571207),(1652,626466576767660740024034828437),(1654,132505648357535),(1655,9076870068535266394151),(1656,139102718132429),(1657,7261914757906635710466344683380773),(1658,1319612968828518444),(1659,136905708339413),(1660,262460819671553603842240454660),(1663,139104865722574),(1664,959366236768223379),(1665,1860038328989499447),(1666,9335178522162974015650),(1668,8449626711987856973988),(1669,74356280566225577106915463),(1670,563012082606710825),(1671,12618036865012607639574),(1672,9076870068535266394247),(1674,13134536697925339783204),(1676,75264155698205898673823909),(1677,1540353673946349590),(1678,139103723774005),(1679,950360688592978068),(1680,9335097462319832539309),(1681,11437445230550093045801),(1682,12101528030949210136644),(1684,136904567087273),(1685,1720497661390233703),(1688,7748766871446167756795088470466611),(1690,1711436585126027349),(1691,1112492474403037348),(1692,1333105625097642020),(1693,62871780490838325389942929),(1694,1607890078721253479),(1696,812186592452325406393152118854),(1697,13208377720165559361609),(1698,1607853794032148542),(1701,1720443784716410974),(1702,119989097659022580941733892),(1703,76473450466229845700911272),(1704,1121531562514907305),(1705,6247244621162532862840330308976646),(1706,1139543211641413805),(1708,1612356293946564646),(1709,12101528030948740333609),(1710,9076798001593164652694),(1711,1261055727171174407),(1712,4612172461618674417717),(1713,14905446623357811671084),(1714,71938724074897649618436255),(1715,1044961022799651021),(1716,1004364846223515721),(1717,9335083949869669654692),(1718,8117540232081034633289),(1719,14610330271413866733609),(1720,119688268305299409180672066),(1721,105565398425735),(1722,124825649622825273462874167),(1723,1387137825308483604),(1724,1085497268072390852),(1725,15237474523479162740758),(1728,7010591510957521100935),(1730,74357719601440902302318798),(1731,8744693552372574724238),(1732,1135026966690889852),(1733,1035947774888738918),(1734,8707894651364685815941),(1735,75264155684703894810968198),(1736,8744319707967662997557),(1737,101167217795220),(1738,76473745614134475298111701),(1739,981897982156013608),(1741,1603338098971279396),(1742,12617964804669790674951),(1744,13134644792563807584292),(1745,1031427681043259561),(1747,12101446958458664452101),(1753,1842018981268070406),(1756,1720442135448633391),(1757,250089580634908454647702560788),(1758,132506051117263),(1764,8892199942722309013666),(1765,1116993323573371012),(1770,74355727132377067843403924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696131 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5dc299c06d0e71 0x214c57a473987e2 0x1ce40d1878300b6 0x2f7405682710a0a) (w 0xba4177860f0162 0x5dc2e640b185de 0x141405683f105d3 0xea45ae42b5856a)) (q (w 0x16c42cd42ef8c1e 0xa6c28f800d0622 0xd7c01d8bef0706 0xba429043118a0a) (w 0xe9c0f489c30622 0x14ec29a8b47033e 0xad405682710c1e 0xba628280b105de))) (q (q (w 0x67c551864d0b35 0x270c22881e90c0a 0xabc1c1829b001a 0xd840bb85210a3e) (w 0x2b4138860f074e 0xe8c28282ef056a 0x3182056c0b105d2 0x2b400581491526)) (q (w 0x141405882ef056a 0x96012881a815b 0xf1c17a85910c6d 0x15042a189068163) (w 0x11444f9419f815a 0x341c18736856b 0xb1444642e982ee 0xba4247827905df)))) (q (q (q (w 0x9c4282860f056a 0xea405685310a86 0xaea174c19f0746 0x150c138860f05de) (w 0x1f42188c0ad0a62 0x15040128595066e 0x148a1d3c311015a 0x18121c1c1770706)) (q (w 0xe0c2478453189e 0x9c4282860f074e 0x67c17483c70752 0x1fc108419f8622) (w 0x2bf451c81750b2a 0xcc4196834304f2 0xc440cf8271058a 0x14c42a080250c1e))) (q (q (w 0x335c291407f815a 0x5dc5a888a30076 0x1414307827915fa 0x14c42a0802504e2) (w 0x150c177419f815a 0x1fc0cf8279815a 0xccc07f407f85d2 0xb146608af1057e)) (q (w 0xcf20cfc2710c1e 0x330415f832d014e 0x183c43f82c5033e 0x14c42a0802504e2) (w 0x2202174c07f015a 0xcb431b82ef808e 0xbd40128271067a 0x228c01d835485eb))))) (q (q (q (q (w 0x29c0cf836102ee 0xf34628860505ea 0x330457882bf0756 0x9429882710a0a) (w 0x1fc30780ad0a82 0x2b42a1888c8077 0xba413c803a80ff 0x16c07783608077)) (q (w 0x5dc0ba83370586 0xcc451c427984e2 0xb140cf898d1982 0x14c42a1888d04e2) (w 0xec0568541004a 0x12ac1fb800c833f 0x462174c7ef1b1a 0xdfc058852304f2))) (q (q (w 0xf14430827f096a 0xba41b080f31a02 0xe8c22589e50c0a 0x14c401d819f0752) (w 0x9413885050c1e 0x45201dc0ad0a82 0xc3451c80b196a6 0x183c1628bd3067a)) (q (w 0x2b42a0802504e2 0x183c64841158076 0x67e0ba8d088233 0xcb451c81751735) (w 0xb1455e8b5304f3 0x2b42a0802504e2 0x141430781a30a7e 0x2d5413c427f8076)))) (q (q (q (w 0x1504012860f16b6 0x2c2174c2c5015a 0x228c1868a390626 0x9fc17480a70a66) (w 0x9c430782c5022a 0xec0568541004a 0x2b634a872e8077 0x20ca01dc03b00fd)) (q (w 0x35aa03fc831008e 0x10c404c40b182ea 0x147208ac7ad0116 0x1b2c471427f8426) (w 0x2312174c8c7109e 0x33a17ac8b50d96 0x242446f830d887e 0x11c470431191a2))) (q (q (w 0x78431b433791a6 0x133c6cb41e195ea 0xc54668433d8992 0x97c11583c886ab) (w 0x130c5df41db83b6 0x367212fc5871af2 0x32433543a78bda 0x25a21d4cd71017e)) (q (w 0x118a1e2c90f0446 0x133c3bf43c98cbe 0x13445fa43f18992 0x123e5bb802487ef) (w 0x2fe203bc1fb00ed 0x9f400241fb89ce 0x12d606a8ad08957 0x2672261c60b1729)))))) (q (q (q (q (q (w 0x114410c45318a82 0x9e619882788433 0x1b222e6c4cd0e3d 0x52410246378862) (w 0x8163068c348293 0x37521bcc26306f1 0x16ac4b3464d9b26 0x197e1ac882c8b57)) (q (w 0x18aa364c06f0de9 0x8ac04a435986b2 0x4fa04ac09f012e 0xb2c0e4422b880a) (w 0x34299462b84ae 0x189c25086428deb 0x10d421789988e3f 0x235c02388c88e6f))) (q (q (w 0xb1419682ba8f07 0x1fbe18489488f8f 0x206e2c38b81165d 0x2ad4010801d0eb9) (w 0x61458189d50366 0x760ad850104c6 0x11fa416c54d05ed 0x247c64a8c970456)) (q (w 0x292a115c0e91246 0x11fc26084bb030a 0x118448c82ab192a 0x1a344b18923123e) (w 0x98c074843f0d1e 0x35c45a248538196 0x1b3c37988b91346 0x22ec515839f1592)))) (q (q (q (w 0x6140d7838f080a 0xaac64a847f02fa 0x10fc4488923123e 0x41c0348d5f04c6) (w 0x22f402388c510a6 0x279a1cfc0cb01d2 0x2fa42d781af1896 0xe7c36387171456)) (q (w 0x214c6af810700d2 0x224445e82630196 0x11c46280e9087e 0x11c26288c4835f) (w 0x284c3128a22873f 0x21f41698c7f158a 0xe7c02388c5087e 0x3a415581851176))) (q (q (w 0xe7e46181af1096 0x262a2d7c2d50c91 0x21f416b87d70b0a 0x20041cf882f1186) (w 0xe7e02388c5087e 0xe7e1cf82631559 0x161603480c9020d 0x48e27381231629)) (q (w 0x17c41e1889d0dfd 0x2cb429046ff8bf6 0x86c111852e9097 0xef456983ba8447) (w 0xaa45a1828490a7 0x138c0f2485584c6 0x13dc1f584fa83cb 0x138e53186ac87d7))))) (q (q (q (q (w 0x216621f895b139d 0x247c0f38b571929 0x157e21f855e90b7 0x21da44ec2d7111d) (w 0x238c42080e90c5e 0x103c60385748c5f 0x27fc3b2879b1812 0x16843ac89ab0eae)) (q (w 0x23bc45889031a86 0x23e448488c5072a 0x18bc2a585510aa6 0x28aa2bac8e31082) (w 0x3544545887702a2 0xd9c5c285511a52 0x1a044b180cb08c6 0x273c3968725000a))) (q (q (w 0x28cc462843f1206 0x238c2ba88d51082 0xf0444d86728c5f 0x1cac4e7867b13c6) (w 0x16ac641875909b6 0x23bc28088b31812 0x1884382855110ee 0x1d1437b88b11206)) (q (w 0x16844718395155e 0x2424462864911f2 0x2104317849b166a 0xbda2bac9890aea) (w 0x22742ba42f78aa6 0x297c47745759082 0x16843fe45ab818a 0xab2324c1850c5f)))) (q (q (q (w 0x1bb2382caab0da6 0x1fa42738b150246 0x3622376c0df0f5e 0x1f34225821312ea) (w 0x1f1447788d50e46 0x1abc3498a7f0d5a 0x1bb415586d90db6 0x12643a7885d04c6)) (q (w 0x1bc64788e30c12 0x15d40c28527111e 0x1a43ab83788ddb 0x2c0c15581b30db2) (w 0x244c057437982b6 0x1bb637688c48e57 0x81458a81e5028d 0x1d0447187e909ce))) (q (q (w 0x56c46a80c30f8a 0x338c39588ef029a 0x23e4303888f1046 0x1cae2ba88c50dda) (w 0x1a342a1850510b5 0x32c35688ef1896 0x22c44818263029a 0x53621f80e90c0e)) (q (w 0x2bc1698c7f0b55 0x126c47188d5029a 0x23e4462872b0932 0x5362ba888f0dda) (w 0x41c6ad80df03a5 0x1c8438e8695149a 0x23bc5c280c50abe 0x238c2ba88c500de))))))) (q (q (q (q (q (q (w 0x2bc24d88d50932 0x2dc44f441d3829a 0x2d5415f87e9034e 0x16ae01d827101be) (w 0x273c48f868d0e5d 0x74c01d88f90b56 0x182c0d580af0592 0x2314037814d10ee)) (q (w 0x1264471843f0aea 0x1ab2057c49b11aa 0x74e21f89cf126a 0x16ae21f8a531ab5) (w 0x243425084dd1369 0x1bdc4b1891f1282 0x2422376c43f0df2 0x257c4da472b98e2))) (q (q (w 0x1bb4500872b0852 0xe540a688770c16 0x1bb62ba85ab1206 0x39c37682cd111d) (w 0x21dc47c81d301c6 0x12644718575029a 0x1bb624d88d50196 0x21dc44782cd187d)) (q (w 0x53437685270a86 0x36ea376c0af118a 0x32c37688ef170a 0x238c46a843f015e) (w 0x23142ba84990936 0x1c842f58a6e815f 0x102e0ad8a8d0816 0x32c444745758196)))) (q (q (q (w 0x2be0a68877015e 0x8ca0a6c08b08f9 0x2bc485447d8756 0xf0c003845e8ddb) (w 0x1cae28282331862 0x26a397c1590ce5 0x110c4da43f987f2 0x1d6623384610882)) (q (w 0x22023e2c2710fa9 0x142440488e31156 0x1f360d58575109e 0x1f6c4f88b11101d) (w 0x287c4d1878f1102 0x213c40487cd098a 0xb4c44047cd8aea 0x12742ba884f0f9a))) (q (q (w 0x131423347cd88ae 0x6ac0b388e08fab 0x238c3e68575109e 0xdbc3ea41679102) (w 0xb4c58847d582ce 0x1fa640488e10fb6 0x23840708b8910d1 0x5741d086f10cd2)) (q (w 0x237c2b9851306f6 0x285420080490fd2 0x29343a58107175e 0x1f54390871d0d2a) (w 0xdbc44c87cd1102 0x15d4427816700de 0xfec2ce415d818a 0x6042954167841e))))) (q (q (q (q (w 0x247c54a459d8b4a 0xe0423945a59246 0xe3c5ea8a028703 0x1f36246848b087a) (w 0x2d605a87430c09 0x1742108c0370421 0xe3c5d345d18af2 0x83e1078b408c0b)) (q (w 0x253a0d4c0510351 0x7bc2e547d581ca 0x7cc36041ef8c82 0x137a2e7c5c90b9e) (w 0x30b41a846c191d2 0x261454f47e9869a 0x213e51c808e9047 0x177c20c853f0ab1))) (q (q (w 0x300c11b842f1b7a 0x18c41258a0f1b92 0xc6465f858d0be2 0x323420689851832) (w 0x292418a880909a2 0x132c2698c028497 0xc5618a808e8633 0x231a1efc3df1435)) (q (w 0x8f41a8441982ba 0x86407680128ab3 0x14142a08c6a81db 0x7d624a81f490b7) (w 0x18b4134832705cd 0xe9e1d3891885cf 0x18b622584950ee9 0x30521c0c4cf0701)))) (q (q (q (w 0x130c3f2477584d6 0x254c3eb485d81be 0x20041698b4b0fd2 0xb4c40787e48fd3) (w 0x1fa604787e9011e 0x9121bcc18506f1 0x15840f9880d05c6 0x8c63d80cd003a)) (q (w 0x266a00ec18504c6 0x33469140238196 0x175429e40cd84c6 0x178420a87b883e7) (w 0x161c26684d50bb6 0x8a42a68d4f0146 0x20bc40081af116a 0x916131830c8147))) (q (q (w 0x2312266c2d71669 0x22dc023843f019e 0x98c24d8499116a 0x14f64cb87ee89ab) (w 0x23140c282ab0daa 0x3a466f80a31176 0x1354266882f04c6 0x1eca051c7e91182)) (q (w 0x22dc3eb8b150872 0x1fa446084d50146 0x94c19987d68147 0x2c9419084cd163a) (w 0x182c049880104fa 0x56c53b4253859a 0x1c640a044cd905e 0x1a0426682570aa6)))))) (q (q (q (q (q (w 0x2dec58587210ae2 0x94c24c88b7087e 0x22e419088b50c4a 0x1ec45928ac3118a) (w 0x2194166860b0126 0x9f446088010146 0xde446540a38fd2 0x232413180a501d2)) (q (w 0x9f45728831118e 0x94e29e868e8283 0x8921bcc26306f1 0x8742d68189042e) (w 0x1084099421d8652 0xb140474133826e 0xb16061808e844b 0x23a210c68114ed))) (q (q (w 0x13c15c44cd9006 0x2a74047405180a2 0x14f60078c8089ab 0x2bdc28f837f0b35) (w 0x217a2eac5430a0a 0x97c4a845db85a6 0x126c24c8ae48f73 0x36441d947e999c6)) (q (w 0x322a400c50509e2 0x147c2f08803807a 0x2840f98d910a3a 0x2b1428286250962) (w 0x219c24c8869087e 0x338c3f488770936 0x200402e86070a86 0x189442f84b10142)))) (q (q (q (w 0x21dc2a18607158a 0x1264434843f0fd2 0x7ce671849b10ce 0xe2428f81771449) (w 0xeac1e189d10b36 0x14dc29a81d70342 0x217a0d0c50515ce 0x200630385430962)) (q (w 0x1c844b180630d15 0x147c1b3815108c6 0x330a031c43f0a3a 0x23c50e80630ae2) (w 0x21bc28285271002 0x1bc4338869087e 0x7cc432882710e6 0x338c2a1849b0932))) (q (q (w 0x4ea031c7e910ee 0x269426a41f380b6 0x1fa443b85430c0e 0x18c671849b10ce) (w 0x13564ee846680c7 0x50a345c59b1449 0x1c2601d870917e6 0x5e41e1800708f9)) (q (w 0x31cc57b89d10412 0x11f62a185050c0e 0x21fa3f4c2cd18fd 0x12643b44801953a) (w 0x227624c8ce29137 0x80c04c8a9d0f69 0xc601e80310a3e 0x10741c480370d16))))) (q (q (q (q (w 0x320423e83c30822 0x14d401d808f0936 0x181c2a185370346 0x117a04ccce30a0a) (w 0x1054211868b0062 0x141430382330786 0x11f401b808f0a86 0x1a2a018c49b0076)) (q (w 0x2bd40eb8a2507e6 0x150c282847d0062 0x2bc67180990076 0x2202018c063113a) (w 0xec44e8031014a 0x1c22018c0630fd2 0x161c66f89510fa6 0x220204cc5430a0a))) (q (q (w 0x68e047887f19a6 0x68a23ec6350965 0xec63985710932 0x126c04c80af0fd2) (w 0x147c40183b28347 0x13c42e9805c8767 0xacc23e44b38932 0xc7420f853b001a)) (q (w 0x181c27c805d095a 0x1c01d85430a0a 0x16241c48ac50132 0xecc2c581e90966) (w 0x150c5ee8a090076 0xace30385050932 0x135c31a84a90ffd 0x16240f482770566)))) (q (q (q (w 0x12645ee83b30b16 0x150c504803b0c0e 0x126c0d180990a0a 0x18c0188cdf0fd2) (w 0x22d2018c0631a52 0x28141f240638212 0x1d2c6b0850c8133 0x28742b9855f0e3a)) (q (w 0x10fc25580050dda 0x219c4348ae506de 0x21bc24d849910ca 0x1c64439803110d6) (w 0x2a74433410998d2 0x1c64084885e8347 0x21ac686808e8213 0x21cc08488270bb6))) (q (q (w 0xa3c13642778062 0x21a4372862d1486 0xc40848229156e 0x21a2159c27710ee) (w 0x21dc15984970452 0x9de084803104ee 0x21942ba80a110bd 0xc44358109104e)) (q (w 0x2b92050c27710ce 0x21a213bc4571312 0x21944358989137a 0xc4439827710ee) (w 0x181c56142778142 0x28413b88670567 0x2e40a88a2e8143 0xdbc48b83f51b42)))))))) (q (q (q (q (q (q (q (w 0x21f433e887e84ef 0x9dc530431d9106 0x220c43e887f00de 0xd0c51c835284ef) (w 0x2cac52d8b550582 0x2202160cb710592 0x220c43e887f137a 0x28e413b43438986)) (q (w 0x37c05380d9148a 0x181c16087f30686 0xc41388109004a 0x9de05c80a10592) (w 0x15cc2628099143d 0x220c43e887f0133 0x28e21a1c99f0583 0x193418e80ff0fe6))) (q (q (w 0x54417e8009000e 0x9dc517829718ce 0x42401286070686 0x284164803104e2) (w 0x3fc12e811484ef 0xc7c0038039140e 0x319c3be864d170e 0x9c431c8a2f052e)) (q (w 0x126c5c482c90a72 0x1b46b98b488073 0x14e45c4803901aa 0xc430382770936) (w 0x28416482710212 0x144c60e86468073 0x1c744d1874b0f1e 0xdbc26283d1143e)))) (q (q (q (w 0x20a207fc82f1062 0x15cc07f849b1712 0x2840188039106a 0x1e445de40398212) (w 0xacc166882881ff 0x97624d8cb0822b 0x97418485e71105 0x4240508031022a)) (q (w 0x232208ac039011e 0x20ba13bcd0d153a 0x9dc41a883111ba 0x23c08a82c50612) (w 0xe608480310072 0x2dc4523809f0f59 0x306c5c381fd09e2 0x24c5108a9f052e))) (q (q (w 0x45616484bd04e2 0x1fcc5658ab918cd 0x262408a89d316aa 0x45630382c904e2) (w 0x231c13bc575116d 0x21f214bc07f11ae 0xace43f88830aea 0x45418ec08f1052)) (q (w 0x24c08480250062 0x45601c80af0142 0x29d424d84bd18bd 0x2bc08a8a690452) (w 0x42405080310072 0x23c2ba88c08073 0x456468883d11d6 0x4541a1c25d1115))))) (q (q (q (q (w 0x157c42e8464822b 0x222c3a780c511be 0x9c441e88eb00de 0xd0c46881151182) (w 0x28408480310072 0x2861988b588073 0x235a031c063118d 0x15d43eb410984ee)) (q (w 0xb642ba80a2822b 0x209c04781ab0b7e 0x217c13bc2d705a6 0x219c018886b158a) (w 0x181c01c854719ee 0xb34547831c8663 0xe42a38cf7059e 0xcc456280310c0e))) (q (q (w 0x4543e540318072 0x151c25840398fba 0x12ec11541158c0e 0x1c6c34681530982) (w 0xa7c08686ad0e82 0x3a402386ed087e 0xf0c1ae422b8196 0x141457a85bb1862)) (q (w 0xcc624c8c68863b 0xd0e13a80d30535 0x15cc48b8927146d 0x112c24b846a86bb) (w 0x3fe34080fe8767 0x29a46718ce905b1 0xc414f84d10dca 0xab21e8c49b19be)))) (q (q (q (w 0xa7c08682a90eea 0x15cc1b7884687cb 0x7e60fc8bc488cb 0x29e223ec4d119b1) (w 0x12a614f810d060e 0xa7c30385b50639 0x2bda18ec5430062 0xdbc41844ab9522)) (q (w 0x3a43ed44ad905e 0x13060068ce48967 0x136c185813f07c9 0x248c48f8359177a) (w 0x1a3452e8917124e 0xdac074896b0d1e 0x222c440806f06e6 0x20a4443888310fa))) (q (q (w 0x23f21acc29f021a 0xd64286c96b149e 0x2e4414887d1102 0x109c56d83b308e6) (w 0x337c018800709fa 0xb4c1e880af19c6 0x6921acc08f0b5e 0x104420a853f063e)) (q (w 0xb4c2d7829f0c0e 0x1eb20d2c031011e 0x13040d287d1029a 0x113423983810536) (w 0x3543a686030bfe 0x2dfc1ac85331752 0x16bc16983d119be 0x1d3468f414d811e)))))) (q (q (q (q (q (w 0x18720d2cba901aa 0x1eb20a6c607029a 0x804041431f8862 0x13ea041c09d012e) (w 0x1bd204bc89f063e 0x14e404b82018026 0x133c2648cdf19c6 0x23c0a686071226)) (q (w 0x221c6b88958812f 0x328c1c883970cd6 0x297c1b780c9017e 0x10fc037829f021a) (w 0x11c01886ed1106 0x25c43f888b0a86 0x106446b414d90fa 0x80600b8200863f))) (q (q (w 0x226c39181231759 0x1a3c3bc4359911e 0xd6426283f50f9a 0x181c06287d109ce) (w 0x1eb4441888b00de 0x21f44fb88810a86 0x150c04b814d10fe 0x10a420383b6812f)) (q (w 0x20a20a6c7670df2 0x25e04785af012e 0x14140d0893708bd 0x25e04b8a5486b3) (w 0x23c04b86071225 0x11ec43e409799be 0xc4440882910fe 0x2bc0478ac505aa)))) (q (q (q (w 0x23c56282d50f72 0x150c28284aa8703 0x1ffc0f0872a8767 0xf1c22a83b30516) (w 0xb5455d800f06b2 0xc414f85430a0a 0xa3432a41e18c0e 0xd664bf859109a6)) (q (w 0x194c2da86310add 0x192c59943b39742 0xa2c14683b30996 0xd641c48af718e6) (w 0x3c00381e11a42 0x1414018829f1576 0xb542a1860717ba 0x786177887e801f))) (q (q (w 0x150c16a800f0342 0x181c0478031053e 0x25c24c838118fe 0x6862a589a4801f) (w 0x280a145c499012d 0xe4421f855f0752 0x181c0d0428d872e 0x136c48842ef811e)) (q (w 0x20741e0435981d2 0x1e3c5d78db306b2 0xa3438e89a30e96 0x1c9464a8d9d0722) (w 0x10fc14f810d0df2 0x258c146435994be 0x20a403783591946 0x221c43e89f705de))))) (q (q (q (q (w 0xc414f810d087e 0x368417e8af2851b 0xdbc48b846507ea 0xa36146888085df) (w 0x22dc0ae81a11065 0x181c14680af008e 0xa2c0078883011e 0x1264440400f90fe)) (q (w 0x68618f88b682bb 0x3e04b849b001d 0x25c24d82d31851 0x1f2a145c00f011e) (w 0x309c4b5848509da 0x31461d87210d2a 0xc4074828b087e 0x9428388ab015e))) (q (q (w 0x3c1698c7f022a 0x6844194115811e 0x126c2838c7f022a 0x23c00782d30e9e) (w 0x125c45b400f812e 0xc940964097916a 0x98c4f082ab0fb6 0xa5c283815c822b)) (q (w 0x3c13e80a50936 0xbac29e827a825b 0x316432987ff0466 0x107c2b78631095e) (w 0x1414018829f00ba 0x3c13e812d0a86 0x4f43ed41a18c0e 0x16c68880571092)))) (q (q (q (w 0x316405a82331902 0xc414f856f0c62 0x29409685430a0a 0x684303800f04fa) (w 0x106c6778114827b 0x108c08a428b883a 0xa2c564853502fa 0xbf448e86c71246)) (q (w 0xa7c30380b50ca6 0x231c2a185050062 0x456007827d014a 0x18cc0f485b500b9) (w 0x20240d0813d022a 0x4b42a185051322 0x176007827d014a 0x164451285071101))) (q (q (w 0x150c282899100ba 0x4b4007827d014a 0x14146628c7280bb 0x6e418e41158a86) (w 0x248c1458ac90a6a 0x181c0a88a2b0d8e 0x231c2a185050062 0x4f6007827d014a)) (q (w 0x9ec17881330fb5 0x1c22a81010ffe 0x4f457b83890012 0x13bc08a864b016a) (w 0x132c269825f0632 0xa7c3038c7f00ba 0x3c13e80a50062 0x126424d812d0a0a))))))) (q (q (q (q (q (q (w 0x58c428896e80bb 0x1b6c3498106816b 0x18742a582d88203 0xc414f860714aa) (w 0x45602e800f04fa 0x1c8c31b83f709f9 0x294463889b0f6a 0x4b602e800f04fa)) (q (w 0x3c099c27d156d 0x4b6096850900ba 0x3c13e8ce3156d 0x338c464413d80ba) (w 0x4b602e812d027a 0x9f40528c69052d 0x4b422b805d001e 0xaac49286ac814b))) (q (q (w 0x43435c891b1542 0x121209ec263053e 0x37c25c81a194ca 0x17ec21e848b0f4a) (w 0x26dc1d184e50e46 0x97e3b480cb0402 0x29412f81230071 0x337c0078c6919c6)) (q (w 0x17608a812d00ba 0x343400740a5815e 0x248c5ab81e6822b 0x98c2be891d0d8e) (w 0x20c42be8832825b 0x9ee051887c84bf 0x1ebc09187231949 0x231c3ec87b50932)))) (q (q (q (w 0x4244b880388517 0xb944f0818f0356 0x1dc097810b03a2 0x19a434286970d42) (w 0x15c46398a2d1542 0x10f422083671822 0x131406784670bca 0x37c07080e50516)) (q (w 0x4343038527020e 0x248c18480c3053e 0x268c34c86930d8e 0x17405787ef0d9e) (w 0xe6018800f04c6 0x1bc45c85730145 0x27dc021821b179a 0x31cc08182ab127e))) (q (q (w 0xd9c0108c110ae2 0x33c23385e50886 0xa7c0868527098a 0x268c36389230186) (w 0x3c13187ef0d9e 0xcc443f40218062 0x231c45a806f1062 0x17405780390042)) (q (w 0x133c1098ac68043 0x2a1c1d28c4d0992 0x337c01286070b2e 0x1f7201cc44b136e) (w 0x11ac3f2837f177a 0x139c2708201099e 0x337c22589b70072 0x2ef467188d68073))))) (q (q (q (q (w 0x1a043c8803911be 0xc2401882630fde 0x2bc0108cdf001e 0x86010849b00ba) (w 0xe6320895d1931 0x221c16b898b0fc1 0x181c67b404385fa 0x1a241e940778a86)) (q (w 0x30c02a87ee8207 0x3a4085c06f0213 0x3c010803104c6 0x63e0618038825f) (w 0x158400780310086 0x10e01288390ace 0xb5c56186cb1191 0x3c13186071106))) (q (q (w 0x74609788350062 0xc1c18083290319 0x33240968a3b0bde 0x43429380cb087e) (w 0x18940748263053e 0x636184800e825b 0xaac28f89d70da9 0x2cfa0dcc17d0372)) (q (w 0x175426c815103ce 0x15c0eb82370276 0x160c29b8d8f00b6 0x2c6c0c681b91592) (w 0x1f44096887f0936 0x98c30388290c4a 0xc4074847500ba 0x150c2828021001e)))) (q (q (q (w 0x6363038c2480af 0x4b40c680771061 0x84018800f0c0e 0x74402b85430a0a) (w 0x10e2df812f0086 0x18940218573031d 0x3c1848031001e 0x30c18480388087)) (q (w 0x45403b88b88073 0xc400781af116a 0xbd202bc0430042 0x3c131860719ee) (w 0x20bc2a5803100ba 0x174057804300ae 0x151c2a5883c8087 0x2dd424040578086))) (q (q (w 0x1a5439289a3020e 0x10fc387870b0bde 0x151c67b88cd0196 0x98c303856511f6) (w 0x3c021803101d2 0x346457b40778042 0x59c04283ab18fe 0x27c04e85b1006e)) (q (w 0x96421c85df0bc2 0x11d402e88310f6a 0x1843038cf70042 0xca41838900822b) (w 0x325c155891d064e 0x45466486db0d9e 0x149c4b5810700ca 0x3a4131829f021a)))))) (q (q (q (q (q (w 0x1dc010800f0062 0x9f416280a50c4a 0x3c1318253001e 0xc4203bc0a50062) (w 0xc4007826319ee 0x11d4303804300ba 0x15a02ec0770042 0x3c131805d0216)) (q (w 0x294018802101d2 0x1f6202bc04304f6 0xc3402b860719ee 0x3c018802104c6) (w 0x151c3f2400f814a 0x3e0218057001e 0x2ef2010c2d5011d 0x10e6a58031928a))) (q (q (w 0x262445a8047116d 0xb5c43e405794d2 0x1de2df827a80bb 0x3a40658c4b073d) (w 0x34a410f8865011e 0x22d445e88911172 0x29c424d8499116e 0x2bc31280771182)) (q (w 0x22dc45a8047087e 0x295a03bc4990936 0x142403b8b351426 0x11c0578625087e) (w 0x21f2052c05d116a 0x29605288b70ff6 0x22e42a880770c41 0x22e2052c05d014a)))) (q (q (q (w 0x2bc43e811303b2 0x17459a8a691182 0x29403b800f1176 0x1de2648b9e80bb) (w 0x29622980f10919 0x3de07880f70e65 0x20ca08ac60915a9 0x4b626c84e7081e)) (q (w 0x1094624822d0b71 0x2b343a3412f8116 0x182c166833316c6 0x1d8c582882701be) (w 0x20820c6c7ed0196 0x12b41b886cf0d0e 0x29b442c8cc90312 0x1bb40658301060e))) (q (q (w 0x20c403f825f087e 0x3a413188391056 0x21020c7c833072a 0x12e42b8863d0caa) (w 0x21ec233837b05fa 0x6be0658963122e 0x2ada0dcc2d3011d 0xb4c24d84d112a2)) (q (w 0x10e452c83be83a3 0x1be43e58b15084e 0x20b441a836f035e 0x20dc22b818f0932) (w 0x209c2df80a3001e 0x63e169808f059a 0x7945338ced1b2d 0x20c40d7c49b0f96))))) (q (q (q (q (w 0x13140c6418f831e 0x2624419807f0dda 0x1fb43e58b11011e 0x16fc051800f106e) (w 0x1fe0d78831031e 0x209c06f82710985 0x6343b18b05011e 0x11c42080c5098a)) (q (w 0x1e9a0c6c00f106e 0x13dc27d833d0862 0x3c41b849b025a 0x1fc41e818d1062) (w 0x4b6109846a80ff 0x126400789790f51 0x10f439181a0831b 0x122c2448d9701be))) (q (q (w 0x182424c80cb022a 0x30020c7c74f011e 0x20c40c785fd0432 0x48c27b84b9031a) (w 0x182424c8b1509ce 0x20bc007807f1066 0x15dc6a0407f8f96 0xc4c14a418f8ae6)) (q (w 0x58c3ae41a182ea 0x228c04741af86ee 0x1ac063810683cf 0x86e272886280d7) (w 0x23a10fca5b011d 0x2914047422d84ea 0x94e21b8972846f 0x97e1ef842b077d)))) (q (q (q (w 0x23a0b5c16b011d 0xa640474275852a 0xa36164808e8517 0x23a14ac313011d) (w 0xa7404742978536 0x34e069808e8533 0x23a147c28f011d 0xa4404740d581aa)) (q (w 0xa6e168808e8523 0x23a0b7c16f011d 0x9f418d427184e2 0x9ce139808e853b) (w 0x23a0b8c171011d 0x5dc047417582ea 0xb1613e82da82ef 0x5e2164c27d05b1))) (q (q (w 0xa4c047417984fa 0xb464f4808e8527 0x23a169c27d0e85 0x27b404742d5951e) (w 0xb6e5aa808e85b3 0x23a175cb51011d 0x2cec04742f19562 0xc3659e808e85eb)) (q (w 0x23a188c27d0641 0x2ed404743139732 0xc765cd808e8637 0x23a190cbd3011d) (w 0x2e5c04743318a72 0xd665d9808e867b 0x23a1c0c4ed011d 0x202c047439f8fd6))))))))) (q (q (q (q (q (q (q (q (w 0xece613808e8753 0x23a1e8c80f011d 0x9f440c43d3881a 0x101e4ed808e87eb) (w 0x36a206c9e5011d 0x34dc04740db84fa 0x106e13e8c2a8833 0x23a20ec64d011d)) (q (w 0x2924047441f9b46 0x1106455808e8847 0x128a15bc2b7011d 0x9f44d3444d84fa) (w 0x117e13e8c9c88ab 0x23a232c4b5011d 0x12f4047446b9622 0x121613e8ca088e7))) (q (q (w 0x23a251cb7f011d 0x9f414044ab9776 0x12b63a7808e8503 0x23a257cb0d011d) (w 0x9f462f44b5931a 0x9e613c808e897b 0x23a1aac355011d 0x1ce404743838706)) (q (w 0x67e0cf808e8983 0x336a174c27d05d1 0x127c047427d84fa 0x2c6058808e893f) (w 0x23a01dc03b011d 0x1f1404744c38f8e 0x141e68f808e89db 0x23a1a1c343011d)))) (q (q (q (w 0x92c04745139046 0x14e642d808e8497 0x23a0d2c1a5011d 0x12c404742ef85de) (w 0x23e0d0808e8963 0x6861bb89b107c1 0xf86469800f1195 0xa5a137c0e504dd)) (q (w 0xbcc04d8207045a 0x22c09a834512a6 0x129426f42f39646 0x3d4077873a894b) (w 0x14f60f583e489bf 0xbf448e84d1118d 0x18622a1c1b914ea 0x50c2a6844d08d2))) (q (q (w 0x13a40a3812e8287 0x1c1d787db0f6e 0xc6426884cb0712 0xb5c0dc800f0286) (w 0x20342b4412f84da 0x14aa0a1c2630556 0x4bc46b41478bd2 0x29d413180c317d2)) (q (w 0x150c16b88330372 0x19ac090867e825f 0x2aac5f28d6f1542 0x168429585e9116e) (w 0x5440ac881b11be 0x614131889911b6 0x236416b883314ea 0x1b540dc82ff001e))))) (q (q (q (q (w 0xa1c36c87570d5e 0x29d41318be911ae 0xc6616b88330372 0x20cc0dc898114e9) (w 0xc640a143af85ae 0x61444c88db05fe 0x29d46bb800f11b2 0xebc16b88330372)) (q (w 0x150c097828505ff 0x29d40dc82630186 0xb8e1718142825f 0x6e20a3c14708c1) (w 0x2ec446343198186 0x168429585e908c6 0x3c46c83f511be 0x1d5c36a896306ce))) (q (q (w 0x235c09781850db2 0x6e413183191462 0xd9c16b883314ea 0x1b544cb800f11b2) (w 0xc6436a89970fc6 0xebe53a81b904c6 0x6cc12080690285 0x1b34357844d8362)) (q (w 0xbf419389290512 0x3844f0889911b6 0x6141d782ab01ca 0x28c446b83f511be) (w 0x29d40dc82630632 0x20cc00788d906ce 0xf2404b446985ae 0x1abc29589a90bd2)))) (q (q (q (w 0xa2436386cd1356 0x25840d94097830a 0x25c18282e300d2 0x24a428b85f10c32) (w 0x195432985a1064e 0x236c1fa88df08d2 0xc6451888d71132 0x39407089e106ce)) (q (w 0x6e413183af0556 0x236416b8833030a 0x22da04bca75001e 0x4bc36686af1352) (w 0x236416b883314ea 0x24a204bc097001e 0x39404b812f864e 0xebc4f082ab01c2))) (q (q (w 0x6e4131889911b6 0xb5c4198a75030a 0xbfa04bc00f11b2 0x30c14282e385fa) (w 0x6e413186d5132e 0xa2217fc09714ea 0x24a404b80c305c6 0x236c07089e1064e)) (q (w 0xbfc15580e51132 0x20cc0c281b904c6 0x29d400788d905ae 0x26a422680a2812f) (w 0x24a404b86cd0d5e 0xaac19380e101ca 0x226446d82ff13c2 0x29d40c281b904c6)))))) (q (q (q (q (q (w 0x3c46c82d71066 0x1a41938b72812f 0x6c40d98241047e 0x226446d89a90146) (w 0x3844f086cd0d5e 0x98c36389230556 0xb5c41981850372 0x4bc53a800f11b2)) (q (w 0x278415580e101ca 0x226446d86c71246 0x29d40c281b904c6 0x3c46c82d71066) (w 0x98c04b88e30fde 0xaaa034ca750372 0x31c5b240978202 0x278419381428203))) (q (q (w 0xd4a097c15902a6 0x1abc555823d1956 0x226446d812f0db2 0x3c46c818504c6) (w 0x50e6298069116e 0x1a44048b9d0fb5 0x1abc09789a88363 0xb8e36386cd1246)) (q (w 0x236c17fc1850286 0xc1600788d91132 0x202418ccb9d11c5 0x22dc182883300d2) (w 0xe438f822086a7 0x178c1a98d4b0612 0x1684297852b0726 0x250c4d588b71132)))) (q (q (q (w 0xca43ed86810f22 0x3c46c89e1064e 0xd421a9c6c71246 0xc941a988df04ae) (w 0xc14419806913c2 0xd4e3638923116e 0x5f40e481490f6d 0x154c034825706a6)) (q (w 0x52645b83051066 0x20240a487ef0631 0xc14419806904c6 0x52646f87db116e) (w 0x20cc089849b05d1 0x76446b88b7060a 0x1a400788d90c72 0x50a089c14904c6))) (q (q (w 0x6c4419818506a6 0x3c46c811311c6 0x51420982008227 0x4c0068c048287) (w 0x1f6402387da8293 0xf8402388d88363 0x1254225812c85d3 0xc163f8884e825b)) (q (w 0x15cc2bc8cf503ed 0xc6664f848483ef 0x120a1a9cd451771 0x250c48f83dd0ad6) (w 0x2f040138cf8875f 0x15cc493893106ba 0x27ac66e8a4286bb 0x11c37643c9991a))))) (q (q (q (q (w 0xfd6007888c87bb 0xa2a226c4e70fa1 0xc245a744698bee 0x265c4b189c48907) (w 0xc6018892e8a2f 0x1b643fe87571ab1 0xc7a2a1c1851a46 0x1a40518c711586)) (q (w 0x151e470883311be 0xa143bd85eb0b39 0x12cc434454b9aee 0x16c68544b38892) (w 0x5f40c282148abf 0x92404483f8842b 0xae2124c84f060a 0x19ca1fcc279044a))) (q (q (w 0x6046a94567888e 0x22c01680328303 0x20fc03f88288067 0x15a621485c880ff) (w 0x126408a82190759 0x1bfc2fe41158c12 0x12262fd848909e6 0x45600783cd0229)) (q (w 0x16842f28d2b102d 0x34606881a08ad7 0x104a004c009112d 0x2f2c3e141a189a2) (w 0x2bbc2c5c4f90adf 0x13441e683c30fce 0x2e420d0c1a10936 0x304c297459789d2)))) (q (q (q (w 0x16be5ce81b08b3b 0x2cc0898c8f00fe 0x22d202bc1a100ae 0xb5c023807f191e) (w 0x68419b805700d2 0xc9406f894a80af 0x37c27184608167 0x12e42b1848b087a)) (q (w 0x139458a84f70822 0x1e84208c0cb0932 0x138e24c87230f6a 0x1eca097c12f1455) (w 0xb5c391807f09c6 0x1492271c1a10932 0x312401b81bf041e 0x95404d809d0386))) (q (q (w 0x1f9c3e184310116 0x138c0d0829f058a 0x2c843f88b78806f 0x207c3f387c30862) (w 0xf0c02b80371312 0x1fc20887dc806f 0x23b445c898905ae 0x68401b87831192)) (q (w 0x1fc20887de806f 0x22ec3048499187a 0x15e023800f11b2 0xc5c5bc8953195d) (w 0x139424985fb1142 0x265c4918854837f 0x37c356868f0d1a 0xa7c03f82c5037e))))))) (q (q (q (q (q (q (w 0x6ec28841bf8196 0x14d429d89530b6a 0x2e744128545109a 0x18341d187e7037e) (w 0x207c47688f70a0a 0xf8402b83371186 0xde0d0829f006e 0x1f0a02bc2550f85)) (q (w 0x2f1c09884151892 0x3761d18a1901ba 0x263c6de89e3120d 0x119c23187d50972) (w 0x258c48b869301a2 0xffc36a86db132e 0x3461b780cb11fe 0x22bc66380db007d))) (q (q (w 0x17fc229865100be 0x15240e281c10bf6 0x5f406f80dd0926 0xd3c19282a7127e) (w 0x14241c3826316f2 0x15c30680d10786 0x207c3f38b9d0746 0x234c272857500fe)) (q (w 0xdc0d083371186 0x65419a8d64807f 0x1f9c02b803f0b6a 0x684469857500fe) (w 0x46a01fc8c3006e 0x244657813901e2 0xf341a7830f16f2 0x1f9c19b805709ca)))) (q (q (q (w 0x234c2ba807f103e 0x15e46180370342 0x17e27887510849 0x15c41df8a3f17ad) (w 0x17c27c8655084e 0x15542dc81cb00c2 0x14043ae81510a12 0xfc47b836f0196)) (q (w 0x207c5ce83450682 0x5f419a857500fe 0x37c2458263054e 0x1f9c02b8325127e) (w 0xdc46988c301a2 0x17e0d0833709ca 0x167c38b894317f9 0x163c25c85dd0eb2))) (q (q (w 0x2461ff842f1b7a 0xe3c03083b90775 0x155402f85a10396 0x62c5b98091120e) (w 0xa9c5c9817d0312 0x15c1928953068a 0x1d740d7815102c2 0x34401f88f70a02)) (q (w 0xa7c08687e7173a 0x23fc40f850904c6 0xdbc065833709ca 0x684469857500fe) (w 0x44a01fc8c3006e 0x15d403f82d71312 0x8c45d4057808e 0x3c45a805d105e))))) (q (q (q (q (w 0x33424c80b28047 0xa7c03f814106f2 0xb5c5ce405d8a12 0xf843ec805d00bf) (w 0xfc0118057100a 0xad2011c1a1006e 0x362a01bc9af05a6 0xf8201fc77f001e)) (q (w 0x17602388b5191e 0x17ec318821308a9 0x161c4c28c590bf2 0x11c1fb805d0452) (w 0x44c470405d80fe 0x176011805d0123 0xb5c2478a690b5d 0x35ec36340b384ae))) (q (q (w 0x30c17e86df050a 0xe543f38953069e 0x2cc461881f11ee 0x17412b826301d2) (w 0x8c02383f71aaa 0x1f0a02ec0911a3a 0x8c67f84e7195a 0x3292059c7e700ba)) (q (w 0x33621a87370aea 0x8c65280571331 0x74403f80cd19e2 0x262417b889b105a) (w 0x17405980a30932 0x239a02bc5bf0046 0x162a02ec8bd0f3a 0x241c47b840f09b2)))) (q (q (q (w 0x2ce68e84d11186 0x126c066c45f08f9 0xf1c02b80230166 0x23840348a688167) (w 0x13e2059c0b301a3 0x1f9c26c80890876 0xd042db823b081e 0xe545b4817d120e)) (q (w 0x25f463788f71186 0x230c47b8c8f00fe 0x2de418780d11a3a 0x2cc10086310ca6) (w 0x15c01284d10046 0x109c28687d681b7 0x79427e807f06ce 0x126c05c82d700ee))) (q (q (w 0x80406d86e514d2 0x15c01180d10166 0x1da406640b389a2 0x15c01180b3092a) (w 0x241d687c88167 0xfa45c18281000e 0x134c0a2859109fa 0x30f430c82010aae)) (q (w 0x3c30484991136 0x15c011829f0fce 0x226c0918200800f 0x14540e540098932) (w 0x5cc039803702fa 0x37c5e384870556 0xb14363813b1246 0x254c5b6891d0112)))))) (q (q (q (q (q (w 0x2ca432782fd16f2 0x234c131829f0ca6 0x10ec128863109ee 0x2cc0048cff09f2) (w 0x8044d7811109ce 0x15c01280070046 0x33fc10086310f4a 0x1c01180570012)) (q (w 0xdc21b87c2806f 0x139c0048cff09f2 0x1e02b8023000e 0x2600380470121) (w 0x1fc19b805f0fb1 0x231c45a83e1191e 0x9405980070012 0x108c03f400780ae))) (q (q (w 0x1c46383e1191e 0xcbc08d4009916a 0x2c8c1798a83026a 0x2425688d28047) (w 0x10545394009800e 0x164c11488e0806f 0x126c24a8423191a 0xf4c31883150286)) (q (w 0x1eda02fc00709a2 0x13a410085910452 0x254c1a7899303b6 0x940a1849500be) (w 0xf4c3188315191a 0x17e003842309a2 0x26140dc82290495 0x108c02f85130792)))) (q (q (q (w 0x17e2688007062a 0x261421182290a8d 0x17c418a85bf0792 0x2400384d107a6) (w 0x24600384228113 0x1f9a066c05f0fb5 0x24406682291762 0x2402f8007062a)) (q (w 0x128c076835e80bf 0x290c4f5849504da 0x17ec044802500be 0x2426883d30be2) (w 0x1222004c007062a 0x17ec2f884e5136e 0x1c18a814280bf 0x2b843bb87808113))) (q (q (w 0x3400b83d506c2 0x17c044858d01da 0xf4c32a85f10bf6 0x1da40038315053e) (w 0x1da4272814880bf 0x303a044c05f09a6 0x3400b83d501fa 0xa7c0448b170026)) (q (w 0x22602f84d30ed2 0x2c5458b84390031 0x17c26987690112 0x1c25687c28033) (w 0x6410087230113 0x6602f84d30ed2 0xf0c015808d03d1 0x5d410880b080bf))))) (q (q (q (q (w 0x17e4319825100be 0x1a0a02fc3150ca2 0xcc08b408d903e 0xce1e680a901b2) (w 0x5dc3f38bc705e5 0x9cc17d8033052e 0x2341a7834d04a2 0x13e402f864b0b26)) (q (w 0xc541e684e50862 0x22440f800908ae 0x802019c007095a 0x19544c286310b22) (w 0xc540198cff07a6 0x361a019c007095a 0x139419f877f046a 0xd145e584f909ce))) (q (q (w 0x19544c986310c66 0x12b440f831507a6 0x22c06f802280bf 0x1c8434a87e7020e) (w 0x13bc2788cff08ce 0xdbc02f84b90996 0xcc4768441018a 0x207c461806f0112)) (q (w 0x1c2568315053e 0x24403f80190012 0x6e41aa81b08047 0x11c0118809066e) (w 0x1e003800908ae 0x154c23e40099102 0x2234268849b1b2a 0x3352011c00703c2)))) (q (q (q (w 0x134463b865304da 0x24f42eb84fc8067 0xcc1648557051e 0x3c534849b1b2a) (w 0x11e268822911c2 0xc7c0078c8f05d1 0x1c14f8047066e 0x2eaa011c02300fe)) (q (w 0x7344f040478cce 0x17e19489231286 0x1fc0398071115d 0x67419c88608113) (w 0x107c03f408d81f6 0x2c631386128123 0x5642a5818717a1 0xa242f5826504ce))) (q (q (w 0x24c44040cd850a 0x1972004c00910d2 0x73c03f40d19306 0x36e0b8807e81b3) (w 0x191206ecc4300fd 0x189424140ed8f1e 0x446505803e81fb 0x22ba089c00f11b1)) (q (w 0x1d846478811001e 0x45e39d835f00fe 0x46e04980070e79 0x4c6299882d115d) (w 0xe2c24a8a670a65 0x176209ac131071a 0x3c2de81170aa6 0x4d41af81df0a66)))))))) (q (q (q (q (q (q (w 0xfa41e1873d115e 0x9743fc413987e6 0x4e61af8139103e 0x506299854d115d) (w 0x45c3fa87b1115d 0x45e09a835f0a66 0x1840a1c0e90211 0x12bc0e5873d04c6)) (q (w 0x2fbc08b82570c56 0x504299835f0296 0x4d439d811b0e6a 0xd7c3fc81390716) (w 0x15345498388822f 0xd7c08b881f0a66 0x1b1208bc117071a 0x1da08dc07f05ae))) (q (q (w 0x3e426f40778936 0x4e655983dc826b 0xf720a0c3c30b01 0x2dac1ee4145954a) (w 0x52e13884c28293 0x18a20b8c2b10e8d 0x9426041878b5a 0x62e1668276804b)) (q (w 0xf720cec56103ed 0x17c424441a188f6 0xdec31d8920835f 0x1fc002850112ae) (w 0x1ca43ab8a4d19e6 0x366c42c850900ba 0x10fc4e78725122e 0x1fa002c36f07ba)))) (q (q (q (w 0x93c03f405d8aa6 0x5ae0b5807e8363 0x1fa0ddc24700fd 0x95c03f41bf84aa) (w 0x7162a8807e8387 0x1fa0e5c54f00fd 0x152403f41cd8a8a 0x746167807e839f)) (q (w 0x1fa0edc2d700fd 0xa6c03f41df8596 0x7de12c807e83c3 0x1fa0dec1bd00fd) (w 0x1c403f407380e6 0x5be0b7807e80e3 0x1fa100c2c700fd 0x64c03f41c18382))) (q (q (w 0x6560ca807e8327 0x1fa0cdc19b00fd 0x5b403f41998332 0x5ce0b9807e82db) (w 0x1fa0cbc19700fd 0x72403f40218042 0x1fe0e3807e8393 0x5ea0d3c1ab034d)) (q (w 0x6ac0bc417b8356 0x71e0d582dc82f3 0x156a107c1ab0ab9 0x6ac2ab42118356) (w 0x1d60d580748427 0xc6a0d5c1ab0591 0x36c290422984f2 0x14841048178846b))))) (q (q (q (q (w 0x66429d42098a3a 0x91e0e582348477 0x1cca11dc60f0475 0x28c457424b8146) (w 0x93e03685750e66 0x4c612781310e29 0x1cca127c54d0411 0x17424c862103b6)) (q (w 0x4c645785330262 0x1cc408b80d71209 0x77c15c41318262 0x4c445742558332) (w 0x1864647805c8263 0x97439f85f50e7a 0x1b4007846f0146 0x35c4578533022e))) (q (q (w 0x95e39981310e76 0x9660e181df06a1 0x95e12b849b115d 0x15b439e87bf0af9) (w 0x70c0ed80a3072a 0x1cc4098873b00da 0x1cfc299805d04ae 0x92a098c733001e)) (q (w 0x4c412787150aea 0x1b412b8731115e 0x1b61b281170a66 0xdbc0028b1918b5) (w 0x182c1468c710e2a 0x1b4647873d04e2 0x1cfc3b083950a66 0x3a40024131801e)))) (q (q (q (w 0xb5438a873d0497 0x1d84098805d048e 0x1b41b281170a66 0x188208bc00f0e7e) (w 0x1d84647805d0042 0x1cfc03685330936 0x4c608b8731001e 0x182c036828d1585)) (q (w 0x45c39881310e7a 0x12b43994117915e 0x1b445781170e76 0x45e0b385dc80db) (w 0x2ec33582e71259 0x4340608127023e 0x1ac5e64131853e 0xa1a025c04b072a))) (q (q (w 0x7e0638107003e 0x1ae3688bf10ce1 0x5c009800d00d9 0xfac58b8115001b) (w 0x126410d40138932 0x16241bf8524802f 0x86e225881482cf 0x1843e181bf013d)) (q (w 0xa1c3678693020e 0x1db2030c26301d2 0xcb40ef83ab00b6 0x72c2f0405b8476) (w 0x10843ad423b8386 0x2384327890b01d6 0x9fc123c4ff0bf2 0x86c47b83c70786)))))) (q (q (q (q (w 0x241c46184cf06fe 0x126c1fd83ef0476 0xdfc10d8246849f 0x8ec48388c3099e) (w 0x91e24d83fb07de 0x7040de816d18f9 0x23dc40f82470a46 0x93c24d83fb06fe)) (q (w 0x1e6c28584f88383 0x3ac5c187571216 0x7040a8852309fe 0xfec1f7823b120e) (w 0xdfc10d88e111ee 0x70624d88c3099e 0x207c4a98d69026d 0x2a405387e7048f))) (q (q (w 0x1b4483844f08e2 0x1cc03885890b2a 0x6fc21b809f07fa 0x133c1bf821b11c2) (w 0x8ea039c49b1186 0x27211dc4350b12 0x204036808700e2 0x127c42780d30376)) (q (w 0x180417a830d011e 0x70406d81e10a46 0x207c1bf84cf07fa 0x126c1e3856f0936) (w 0x1b9c03987c280e3 0x23dc11d80710b22 0x89417840718936 0x230c6478875103e)))) (q (q (w 0x252039c49b11ee 0x1d405480a7048e 0x2cb413e88c300da 0x21e10d88e10412) (w 0xb6017802d1095 0xc242e584910c81 0x27c11e85a10c4a 0x242c0398087005a)) (q (w 0x21d440f832d0126 0x238447b88c3191e 0x8443e1849b0436 0xfb43738595120e) (w 0x24c1e185710b12 0x230c0388c8f10ea 0xdfc10d88e111ee 0x16c49b099e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,3800484190580992712726),(3,16980123703),(4,16980295766),(6,14631420108),(7,2040039),(9,136905372713175),(11,1121528813132112079),(12,1139529467410522167),(14,4132534598801587347497),(15,11364455386441161293829),(16,136901613223976),(17,1139536064412196919),(18,594281345004146896826260308020),(20,130868728892618215167950853),(21,7674764365755724210318),(22,71637341345884310970409153),(24,4612194981816908103740),(25,1139536064547561660),(27,9076843046387410673871),(28,563017030878814261),(29,127008962437172),(31,119860593524838),(33,4612194981816908365884),(35,4501514517374651056198),(37,381130707786696948540479439873316269244434),(40,855785096552194183),(41,117661570228361),(42,169876023050248),(43,1139543209828343861),(45,38552297673994586739347457191703756840),(46,136905372803112),(47,1860053720004730927),(48,41210287088417122385290693973844983828),(49,9187505487084369928276),(51,12101455965657785245703),(52,1121513967912951894),(53,122416283436329225825599492),(54,9798992004),(56,69521684214025167406899240),(57,4665491539199355246002279088029737),(58,75325540171817),(59,136903896244420),(61,71334740884036637108084869),(63,6789194543930004275240),(65,7674764348711280640132),(68,1116972981668618280),(70,7932924208295196221575),(71,8449478081654073696308),(72,1031427681042202664),(73,16980123831),(75,2029367048981616689160),(76,563012082606973001),(80,8523265057949247488175),(81,136902150586440),(82,9076798002144061153427),(86,238049971847176),(87,16913473660),(88,1711436583985127484),(89,1139527816665554997),(90,30528513198035832360042501),(91,116561118470237),(102,3992252637190523769439517654388392242075475988),(103,562996688168853554),(104,4501514521223411400766),(105,117107988783156),(106,117107988668468),(107,81923415244853),(108,8560118009300698333224),(109,125905154768936),(110,9187586560124268249128),(117,13208377720165358035017),(118,1927609367239819324),(123,968379483672469636),(126,208915598581813),(127,1391681011918348348),(128,1387137825644027909),(129,2150183033198864486649485104529412),(132,562979093835071496),(133,4612014810340599865366),(134,1491011),(136,69219046926248289211367526),(137,136903559790678),(138,16711901399),(139,76171219038347235610198157),(140,8523251546600273862791),(141,1121531563320287272),(142,4169450606049742061616),(145,118761685885087),(150,8449599697538193727694),(151,6288309580235888089221005045997606),(152,38369068186224516840996842462174637259316927832070),(153,1139536064547561525),(154,824246153117728854),(156,22817726549),(158,144293848102692641975435063323862073753604),(159,262470492037476332793527459884),(160,8892371100950639321293),(161,4612077861835096080392),(162,67076048461877),(163,886467830881747137868582928404),(164,5839167548),(165,74356059173765447081541684),(166,15348200035463169908804),(167,14056981996249889415216),(171,1139547611097202740),(174,136903761854550),(178,10773132750418941878276),(179,8892375604549931081892),(180,10773348927599370608644),(181,95118829191208),(182,125905692565544),(183,90718635196456),(184,74356059178275094559817878),(185,125905155432488),(186,125905692565556),(187,125905155432500),(188,774709854475821097),(189,1026915284114505769),(192,51177428028172845766521490408034435078),(195,549495786166476847),(197,75264524470950633816105014),(198,136904097587413),(199,6653432572926306143529197363601478),(200,732949363068065805943653335046),(201,100617059360808),(202,127005338427432),(203,100616522227752),(204,127005875298344),(205,127004801294376),(206,309519165997400627436425879556),(207,8449626711987856973876),(208,391859901724811305),(209,954863184949723189),(210,8117540287062052216884),(211,1035923583015108649),(212,1035927981531652233),(213,864792845494951977),(215,75868581683011965293363415),(216,106114751766568),(220,136902151184436),(221,106114751782952),(222,128104984256552),(223,106114751537192),(225,132504104607784),(226,136904835899432),(227,1116998273120780329),(228,8560118009300832780328),(229,132506789388328),(230,128108608659496),(231,132506789404712),(232,136901614297128),(233,31133049971391630768676886),(234,3910993502292410744876),(236,7121271943510383976549),(237,136902151184424),(238,15436669071),(239,106115288719400),(240,106115287646248),(241,15237474523479968129046),(242,120411020501151),(243,846777896961876020),(244,102266259734690),(246,4132548085960566751269),(247,940945655644529074519124312109),(249,8191250689517163757703),(250,14698602709),(251,132503030603816),(252,3969679664935280474793129573946818689151483950),(253,118211795673247),(256,101717106917416),(258,69823657410009289765150852),(263,1117024664621449257),(264,1117024664621465641),(265,1080992019110461481),(266,74962182511230063470780455),(267,13209264929289064030255),(268,1108005919353659527),(269,120960709206212),(270,128461577598983638876569647),(271,1121500773102043188),(272,309519165997544756919495245870),(273,1612345296145604655),(274,106115288719412),(276,74357387384380797488382004),(277,32039744336102602784022569),(278,12013690932),(279,106115221545127),(281,74357793388417197140459718),(282,8560320698773867495464),(283,1121499673590276148),(290,562997787881824309),(292,547232368628052524075070922804),(293,3800484190580992712759),(294,8892267504412428329105),(296,869296994543485073),(297,981901281026252884),(298,8523265061247782141992),(300,1085473625820553256),(302,136903493427383),(303,940933566386332928225162371080),(311,1261038134985129991),(312,12282388532),(313,12550823988),(314,846777896962129972),(316,8449478085502699847732),(317,16711024712),(318,10000326709),(319,71335183677961896652873934),(325,828760198978109492),(326,136901614297140),(327,103916265185332),(328,101715899752500),(329,103914923008052),(330,106115557072948),(331,846774597487591476),(332,846777896022474804),(334,864795044787617845),(343,8560320698774942154901),(345,1026937276158353449),(347,74659729681894428019818548),(348,855785096552431766),(350,74356059178275094828253334),(352,1026937276158943345),(360,74355727132364972410175540),(362,136904768413748),(364,74356022284786945529905204),(365,9076626847213594787892),(368,208915598811237),(369,6267527041949228038597257638256678),(373,8449437545956878884916),(375,1032497607963904402924228911156),(378,1022420481855488052),(380,1085494519158989007),(383,338956798216909484035235202137441415110697),(386,515044718680813022298518986804),(392,138551150108725),(393,1117010918040322100),(396,66498890031626626620629045),(398,869298094457782324),(400,869298094457651252),(401,4612194981816908365865),(406,869299743725289634),(408,1026939476591665204),(411,139104865665236),(413,67102467358087024028598414),(414,968380035038961716),(417,959370085729984564),(425,4612194981816908152894),(428,7121289989798958981172),(429,49183504813245866964854251157456994308),(430,69288544861295685473286328869292703784),(433,950348591616016516),(445,13134568225872584286281),(446,11953940565911115702276),(448,7121271963854436442164),(449,8707894651364148551732),(463,1121500773101920308),(464,12027736550504854511622),(466,9187478468785342161058),(467,103374594950229797806350343),(468,8412584593505378926644),(469,117661570228358),(471,124830151204843860328374294),(472,115154243088435036375621705),(473,106115220701236),(474,9298267022916855414939),(480,15053020595190753755202),(482,210015110283311),(485,132505916866705),(487,107599010140683813456879657),(488,8855306451274408263732),(494,8322211925),(495,1711436586065436741),(496,14227914836),(498,767554863178799545422083964932),(499,129661279064764051601522700),(504,136354274648270),(506,1892544),(508,69218124440399974285623348),(513,1477232909882040388),(515,828762947757178932),(516,1860048774350102601),(517,3726625148993387438100),(518,7859209280796557885492),(519,508963389050642505),(521,14765719759),(523,16644825303),(524,1112492474402897972),(525,105565801275445),(526,9076626847211917049908),(547,188022797295635),(548,100066162040855),(550,14967038144),(559,76473007681314534593249333),(562,8560320691626237272116),(564,1112490274037334068),(565,8892199939422029078580),(569,136903694671924),(571,13208364209366274596947),(572,1769950940997263366),(578,83023128199221),(581,999917878962077846),(584,3121521),(591,8449568153646620778548),(594,6896281737245057883437319374520340),(595,1891562427138105370),(596,2535563662182935433296210846433284),(597,8855504620655411175476),(598,136903627644980),(600,1121531562716307508),(601,117659959279639),(602,959370087072161844),(603,1117020816129425449),(606,9335174022963004088373),(614,1085473625350619188),(618,1481734860644581396),(629,1004420928095387807),(630,7932928714642998607924),(641,222108194734179),(643,950360687451996212),(651,15384998935372755279892),(664,9076883578784258318534),(668,1085494519158644788),(670,767575114309623100191906381828),(673,4058747601066272399401),(684,106115624271921),(687,9076694405056833142919),(691,123625283051928448604880900),(692,13577312605488510787657),(693,945894397951657019323762663507),(694,136904768422071),(695,16644784337),(698,454910296507981865),(701,65804249997893968256935446047940362281),(705,74357793388417197140197542),(706,1261054627659563013),(715,120960171892881),(716,609133602681357527047197876383),(717,1135039063399170220),(718,886432171481282662989432143895),(722,15237402456538739040278),(725,31133049971391631775309844),(733,131957436039342),(734,131407076245678),(742,9335101965918990434517),(743,911158025127205117360901308456),(744,13577366650331427348521),(755,4612194980714644938793),(770,9076798001589942640711),(778,76473745681688469708644537),(779,114860497212371975625351241),(785,188022595969046),(791,4501514517372033490982),(802,1711436585126035516),(804,4501514517372033490985),(811,1117010369559912541),(815,119998505593084561550655492),(816,124828380101250448532160599),(818,1751936540138848260),(820,1769950938648330244),(821,1787965337157812228),(822,1711436586065559605),(823,124824616366432827151122451),(824,1823994134176776196),(825,1842008532686258180),(826,954846144130785364),(827,15385147558008749203476),(828,4612100396326377136148),(829,1540287703248609299),(832,3547445),(835,1751958533056086060),(841,3514649),(842,3547417),(846,3252517),(849,3252519),(851,869295894964773023),(854,10330559527381406916630),(855,3481897),(857,3547433),(858,14794766178158820032578),(859,14942340130748496445506),(860,1783483730447679532),(861,1819512527466643500),(862,1842030525603495980),(863,124826092304153396034289690),(864,841831266753547104911782150210),(868,1022569605905532875519182684169),(872,1824004582758588422),(873,2548009),(875,3137847),(878,3547447),(879,3210012724991399206932),(882,1139547611030266004),(883,138554573168781),(885,3252549),(886,2064508),(889,3252551),(893,1481746407194722384),(894,131402243891334),(897,218259904036963),(898,22065183851956492959006742),(899,14610298737421724516418),(901,1878068121400131634),(902,1896082519909613618),(904,11437445226701668032534),(913,118761685901457),(915,3449175),(919,123615100264526885496700934),(932,3449189),(933,3481957),(938,3449191),(939,3481959),(940,841831266642862133021270769670),(943,1117006519793344662),(949,3481969),(953,1860053722890649650),(957,51177427936563469212387987541813526534),(959,136354073264332),(963,9224480046622218576019),(964,1085497268072390820),(969,3137893),(970,1787969188669833225),(977,272377941692741541310297989142),(983,1108005919353659542),(984,1121528813735911607),(1002,1261048031529304071),(1015,169333179719730),(1019,10921215642202641129513),(1022,4501501006573151379494),(1024,116561118470197),(1027,4612235513113841639501),(1033,1130524467044843668),(1046,136905372770519),(1053,7674561686727914750087),(1057,1085498367919267985),(1058,122060287877261),(1060,131957436039359),(1063,869298643609600052),(1065,812186592452325402544458235908),(1067,1387177408666705956),(1080,1477290084553793577),(1092,1531292598890307652),(1097,7121289990349184581777),(1101,139104932815063),(1106,10367565622014466637846),(1111,136349240836228),(1119,1261054626384470024),(1127,1771072098453525004296),(1145,2535563671855190644037171483623468),(1150,1477224663142137897),(1158,12618036868861838114889),(1159,210015110283326),(1160,1540282755446382614),(1162,34156213174254881670037540),(1165,2150098843603716459575852614696964),(1166,1387155418501275701),(1167,3383639),(1169,3383607),(1171,3416445),(1172,51509734935509093791522631834990166022),(1175,1720443784716410942),(1177,136904768684247),(1181,1540282755446104086),(1184,1531274456680013844),(1185,3383679),(1187,37783433377478385121067088),(1190,9335178533160573698257),(1193,869299742987010207),(1194,1477224663142137861),(1201,3416405),(1202,128105990357032),(1205,10330568534580795875348),(1206,3449173),(1208,1121514518809403542),(1211,210015110414398),(1213,4612194981816908087334),(1219,262470492037476332793191841836),(1220,16711868600),(1223,32039670540121858879045636),(1226,74357461301979076927676551),(1227,3416373),(1231,136903627645111),(1233,3514709),(1236,10920936402533539455012),(1237,3383655),(1238,2941285),(1242,262470492295739760873408970758),(1243,1040450275608510671),(1244,1391681012522254396),(1245,37783433282875301464145940),(1247,208915598770236),(1248,2531625),(1249,9076816018191838306482),(1251,36876406926329292692013126),(1252,3449161),(1253,1724912745834758182),(1254,732948758531360015135107252228),(1256,76171182117838041390874820),(1260,11990861078954968186946),(1263,13134590742771008118852),(1271,11363757328498919055401),(1272,1711436585461653596),(1274,13134568224770857803817),(1275,125357211164741),(1276,106114683756605),(1277,14094969864054763257903),(1278,136904768676053),(1279,3514697),(1280,1477224663142154281),(1286,1333157301674344456),(1295,1531279404817883209),(1299,1950085029682266120),(1300,945844527621631437004631547953),(1301,1387155418165714980),(1306,15200680126069894455316),(1310,1387141674538803220),(1312,12138340443856163864596),(1318,3481929),(1320,1711436585126060123),(1323,563017030879060050),(1326,508954591950872584),(1331,132505648406733),(1332,139104932765880),(1333,1265559329550417942),(1339,169333179719716),(1341,8560320698775009263749),(1342,120410819035284),(1344,14020088513050473963580),(1347,1108007568553975958),(1355,990910679707410631),(1356,972895731307806868),(1357,9076843046387410083975),(1358,8389304373),(1360,1787965339640979460),(1361,74357830281905344559308966),(1363,1085498367650930864),(1364,999917878961823879),(1365,1333105625097642022),(1367,15237506057473788264470),(1375,1531292598487629844),(1376,999917878961578119),(1377,136905708183736),(1383,1535771458297954312),(1386,1108005919353659590),(1387,1117010917370028164),(1388,13208377720165559099433),(1390,68725181661244),(1391,3468402264857574031380),(1393,1860047126156468231),(1394,1139528367697477686),(1396,1031448570488528965),(1397,12544812896396356763668),(1398,34155954825252360077754390),(1399,136354408792223),(1404,262472003526792244406432153644),(1405,208915598581819),(1407,10810300992229699100713),(1408,4612194981816907989030),(1410,31133234447846165530722324),(1411,196820165517379),(1412,1657386792527913008),(1415,108202661326193491427246103),(1417,132506051084495),(1418,118761685909663),(1419,132505648423119),(1425,932349587141869713),(1427,1031443076219510932),(1429,963857191810539654),(1430,1022438075987951764),(1432,1035945576267300947),(1436,4612194984565083340848),(1446,13208364209365737611302),(1456,8191183131675536384150),(1459,139104060145787),(1460,463918595073040422),(1462,7121271971551890391199),(1463,1116984526607818884),(1464,14228299911),(1465,421967749342159459622661963987299036446724),(1470,136904097628375),(1477,136352395378865),(1478,1657439573716639854),(1479,9335137996365948010660),(1481,170428463505427),(1489,8191322747111201710215),(1490,13208332681418425950249),(1496,1139547610292068540),(1499,56826646987983072070380302455825514500),(1500,13134644792563942072388),(1502,1711436585461653564),(1505,1711436585461579821),(1507,1117010915759415428),(1508,2535563671855448907461402672087084),(1509,136354073288849),(1516,262470492037476332790507159556),(1517,124833028351988749761298454),(1519,1477231810236194886),(1520,869298094525046943),(1521,1121523865061171383),(1522,13208364209364797939719),(1525,14020088513049668231213),(1531,61147023387114284271687726732105170990),(1533,986407079945830559),(1534,210014103363639),(1535,8892262985418564313228),(1536,126457864577158),(1539,1842020080779714564),(1540,1477236208014245893),(1542,1085473625820594321),(1543,549710667369995814319500083332),(1547,13577312605488510918735),(1551,68916815471344631917691028),(1552,1711436585125765173),(1553,1121517267924459668),(1561,115154353777909426801123369),(1563,8892267488468435869836),(1564,8377090783557078034445216713990214),(1565,186925366026322),(1568,9187446928742395822239),(1570,130307027828941),(1571,129661463572743782413180940),(1578,4612194984565821636688),(1579,1139547610292068500),(1580,1139548160853319900),(1585,609136020532996765652402487430),(1586,13208377720165357969481),(1590,6247675436386458554056759809785897),(1592,1121531563320582328),(1594,9076770979996407218326),(1603,9187527987483609169974),(1604,1085498917742428380),(1607,463918595274367017),(1609,1603340847884836900),(1610,1540278906820018231),(1611,1396163717401862197),(1612,1387141674270367764),(1613,1914069978505052168),(1615,990910679573217413),(1617,26297162171447533185196040),(1619,132505916866765),(1622,132506051117201),(1624,136903694753975),(1625,131957436039345),(1626,1824019427172663372),(1629,1116949338275635241),(1633,563009332754137141),(1636,1062184593451192378466970550292),(1637,106115221553215),(1643,1135039063399170237),(1651,9076798002144061571207),(1659,136905708339413),(1665,1860038328989499447),(1666,9335178522162974015650),(1671,12618036865012607639574),(1674,13134536697925339783204),(1677,1540353673946349590),(1678,139103723774005),(1681,11437445230550093045801),(1682,12101528030949210136644),(1688,7748766871446167756795088470466611),(1690,1711436585126027349),(1692,1333105625097642020),(1693,62871780490838325389942929),(1694,1607890078721253479),(1697,13208377720165559361609),(1701,1720443784716410974),(1702,119989097659022580941733892),(1706,1139543211641413805),(1709,12101528030948740333609),(1710,9076798001593164652694),(1711,1261055727171174407),(1713,14905446623357811671084),(1715,1044961022799651021),(1718,8117540232081034633289),(1719,14610330271413866733609),(1720,119688268305299409180672066),(1722,124825649622825273462874167),(1723,1387137825308483604),(1728,7010591510957521100935),(1730,74357719601440902302318798),(1747,12101446958458664452101),(1753,1842018981268070406),(1756,1720442135448633391),(1765,1116993323573371012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696131 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69a017c49b0f85 0xd3c13e82c30622 0x2cb412d84cd090a 0x148c10885f30c02) (w 0x21e049849b0a4a 0xcb4043817900e5 0x10dc03d83fd00fa 0x323c43a802d005e)) (q (w 0x86c470881f00e2 0x23dc46184cf06fe 0xb624d888d0936 0x15a2017c49b1119) (w 0x8c429f40718b46 0x26c2fa80530472 0x213c1a38471013e 0x13404d4053851e))) (q (q (w 0xdf4651404d813e 0x19cc29d86ef071e 0x113c1b180410336 0x2f423885f5087a) (w 0x115c05c8105018e 0x1cc030888c80e7 0x230c45688e1103e 0x21d402d888c80c3)) (q (w 0x16540a8817300c2 0x8d429085910dce 0xf0c0e6827f1ace 0x207c1bf850907ae) (w 0x18628283c70282 0x1e440be823d144d 0x1d432082c3013e 0x35c13e83090156)))) (q (q (q (w 0x230c0378dcb0c4a 0x1f9a039c49b0fce 0x1e1c30183630232 0x183c40f881308e2) (w 0x1d403987c280eb 0xff42b88595065a 0x242c0308505103e 0xdfc10d88e11a3a)) (q (w 0xb4307849b099e 0x81c0bc402f805e 0x141401783fb0a46 0x86c24d802d00c2) (w 0x148a017c4cf06fe 0x1dea01ac3fb006a 0x1dac6af8d7713f6 0x1e3434a86811286))) (q (q (w 0x189432087910f0a 0x22b447f80c30612 0xbc01a83fd0ae2 0xf1c0a089070a0a) (w 0x238468e890b00c2 0x126c267837f0436 0x126c1e3856f005a 0x21d41318142805f)) (q (w 0x238468e890b005e 0x86c016806100de 0x126c46184cf06fe 0x13640aa8566805f) (w 0x4ec0bf89870782 0x34e416f8a5d0c46 0x8f45c5804f1556 0x134042883b12a6))))) (q (q (q (q (w 0x247c35787c30fce 0x1a343488041111a 0x2e4069896b00da 0x1bc456881f11fe) (w 0x14c3e1403581d2 0x180c2838297038e 0xd2029c81f08e2 0x20ec3f3403581aa)) (q (w 0x14640368a9b0f86 0x14c2fa844f02ee 0x1644373803508e2 0x230c47083d70786) (w 0x1841e38141120e 0xec43a8505033e 0x86c24d802d005e 0x27201ac4cf06fe))) (q (q (w 0x164027853f1966 0x11fc1c784d90276 0x14e04280e9192a 0x25ac02cc1290261) (w 0x1ca439386950ed6 0x104029872d0e4a 0x17d421e844f06c6 0x8f43578d388083)) (q (w 0xa4c4b583490d22 0x10423880b90522 0x22343f3895314ba 0x207c47f83c30102) (w 0xf1c0a0890711c2 0x67c461806100de 0x86c24d803b10ea 0x133c1fe802f0706)))) (q (q (q (w 0x141401a852302a2 0xf1c2b7837f005a 0x12fc110402f8936 0x221201ac9bf0c86) (w 0x124083404187ea 0x318c63a4045808a 0x14140b98a7a8093 0xe1454c4053839a)) (q (w 0x250c2b5877280c3 0x77409d40739356 0x112c02440758916 0x1ee06d84068093) (w 0xf0203ec3011479 0x8842bb88570e5e 0x15602a82888103 0x39c1ce8a6b1abd))) (q (q (w 0x15fc0b0850e810f 0x213c0c9814a812b 0x654551409d852a 0x132c006409f839e) (w 0x24c43340a789a6 0x5e2054c87f000e 0x323c43b403d807a 0xc442de40ab91f2)) (q (w 0x3205ec34f0bba 0x2c5c00640d794ce 0x41624a812303ca 0x35a08cc3931749) (w 0x35e24a8b1703ea 0x48e0f284e90019 0x4c62c9816d0a3d 0x8040cb80fb09d9)))))) (q (q (q (q (q (w 0x5060be8b4c81f7 0xa620a1c37513bd 0x148415783f30956 0x14140e680db0a3e) (w 0xfcc66b414b83c2 0x2aac07084a882ab 0x2a846b741618d5a 0xa7c08686ad02c2)) (q (w 0x22245748d3482c3 0x270a0b6c92712c6 0x110c3b9417384e6 0x10a42e8417984d6) (w 0x67e13189ee832b 0x54005801100d9 0x463ca83ba8017 0x24ca00ac3770169))) (q (q (w 0x9f402440b580ba 0x16f45534049890a 0x7760e6851e8383 0x14720fac1c50c35) (w 0x31642fc8b8f007a 0x3201ec54d0b0e 0x122103c431086e 0x112c24b8c23193e)) (q (w 0x3412024c609001e 0x180c600855f011a 0x13cc246848b0bf6 0x182400784e701f2) (w 0x11b2046c00b0932 0x76c31042098632 0x614171423180ba 0x3462d080d08477)))) (q (q (q (w 0x2652123c02706f9 0x24c43a424f8c1a 0x2a5c6074257800e 0x11b4104827d0916) (w 0x125422584b9193e 0x95c48584c511a6 0x1f9a132c00b111a 0x4b20fdc87503f6)) (q (w 0x992096c4e109ca 0xdc44aa4265882e 0xc242f388ec84d7 0x9de26287d884db) (w 0x99413ec1db1311 0x13cc0d7894c84ff 0x226c30c81c5089a 0x12443f84c5015e))) (q (q (w 0x12e424c8609001e 0x1f3a0d7c26504fe 0x1c24c84f709ce 0x12e45be427f8126) (w 0x139c13b428184ca 0x9fc05780490502 0x1f4213bc2650972 0x2bc4c481ab011a)) (q (w 0x12e402480b6811b 0x9940d78277011a 0x62c64340498972 0x24c4c486190152) (w 0x16fc24c8609000e 0x454653800c8127 0x9940248499002e 0x26e464c40178972))))) (q (q (q (q (w 0x5c31281fb0093 0x95c48583090186 0x31941cc8758816f 0x62e4d5896d0a52) (w 0x234c12b8a9d1215 0x135413540b7816e 0xdc403541af86e2 0x17c4d186bb08ce)) (q (w 0x7ee06586c70d9e 0x4f205bc0b71119 0x17c08084610886 0x1a3c346899712c6) (w 0x58202fc2630196 0x28ac08089290da6 0x1ab43ea80e103f6 0xc1c180826300be))) (q (q (w 0x17e31280cb0cf2 0x58630884e70b31 0x254a0f4c00b03d1 0x2c42741fb8016) (w 0x9de0058b6c84cb 0x942140c00b1125 0x2c68242518016 0xa26005840c850f)) (q (w 0x1332148c00b0659 0x2c10242938016 0x9e60058278840b 0xe0214dc00b0749) (w 0x2c23542b18016 0x9260058248856b 0xc12161c00b07f1 0x2c11442c58016)))) (q (q (q (w 0x16e005805a8453 0x210a005c00b0139 0x834026809b0dfa 0xd4419982910416) (w 0x2da04ec4390502 0x17a40c5420b8932 0x3f456e87850f16 0x3f62d080cb0612)) (q (w 0x4ba0c5cacf08cd 0x4be34086dd030a 0x1872106c1c50c31 0x1824106428183b6) (w 0x2212163c4bd0523 0x1dca164c281001e 0x263c17e857116ce 0x2474632814306f6))) (q (q (w 0x1a044d5874b0faa 0x1c8438b871d0d2a 0x32c2808467002a 0x21fc443888313ee) (w 0xb24140885f04c6 0x5630482c70522 0x182400a81d10c39 0x5605b820b002e)) (q (w 0x5430482811115 0x12200ac20b016e 0x3dc03083090172 0x112c31287d112e2) (w 0x3740ed81d110be 0xec462a41438c12 0xa062d0857313e2 0x9f4148c883110a))))))) (q (q (q (q (q (q (w 0x50e057800f0286 0x5c0a1827d1115 0x50e00a820b016e 0x221443f888701f9) (w 0x5c057827d001e 0xb1e0a180b7002a 0xb2606e81db1115 0x5e410e807d16e5)) (q (w 0x26ac065862504c6 0x76c0b087e482f3 0x58c0bc88731116 0x1a043a58d15012a) (w 0x1c8438b871d0dba 0x23ac280836f08ce 0x23ec46880cb0592 0x5c16388f51152))) (q (q (w 0x2bc1058609001e 0x560a180b7002a 0x2dc00a827d10f9 0x4b4267800c802b) (w 0x4b60c6809589ca 0x1a040664143816e 0x1d4c3c88153160e 0x189433b86431376)) (q (w 0x2dc08a8142819b 0x54e10986188287 0x5410586090286 0x51a0a1c0b7001e) (w 0x4bc0c287210eb6 0xa7c00c81aa82c7 0x29c39187aa82f3 0x18740bc8cb104fe)))) (q (q (q (w 0x1c8c3d641798c12 0x5e431c808d014e 0x267c445408d816e 0x23400a40a790e6) (w 0x17c436408d8416 0x17e08688f11196 0x1f6458a82530f69 0x15940398a3482f3)) (q (w 0x5e406581630ac2 0x68c2d0862504c6 0x3c658805f021a 0x17e40081150c12) (w 0x1f408080e10279 0x8ec04b85ad033e 0x1bc131818502c6 0x234405380978196))) (q (q (w 0x17c47a88a911f6 0x82c00b808d015e 0x50c05b800f002a 0x33dc096821280bf) (w 0x23608a8609001e 0xbf458a8b8d069d 0x150c32187d7064a 0x23143b887910c4a)) (q (w 0x32c44328019025e 0x23042d088bd1122 0x22d443e800f1176 0x82c00b805f011a) (w 0x2d200ac0b7002a 0x182423a811b02ba 0x36200cc0b7002a 0x232a02fc1c90352))))) (q (q (q (q (w 0x3c046c8e50aea 0x239c04b88c8814f 0x740868093015e 0x16fc05180a7053e) (w 0xb340b087d8803b 0x1f72049c49910ce 0x15d443582cd02c2 0x28c00e84990126)) (q (w 0x25e2a680d70b7e 0x2f8c049857510d5 0x28c4168499003a 0x5c04b89fd0b7e) (w 0x5e00c8015016e 0x5c41680d70565 0x5600c8015016e 0x1b1c2bc8409027d))) (q (q (w 0x131c3f780390dbe 0x98c31280c3097e 0x8e40f983aa802f 0x361411988490b76) (w 0xc2400b4019806e 0x230c12b890b002f 0x23fc00a88e1120e 0x30e200ec88d115a)) (q (w 0xe542d089ab0282 0x99c1238010806f 0x1c1c37587ef14ee 0x1b1c37b8011898e) (w 0x103c25084dd006e 0x23fc45688f7072a 0x24e00a88c311c2 0x14c0cc8dcb0571)))) (q (q (q (w 0x242c3f383330126 0x115c28481df04ae 0x75c2da805a8127 0x183c0cc85830a6e) (w 0x234a02dc505039a 0xdc38b80930272 0x230c470805b11ee 0x241c12b890b002a)) (q (w 0x27ec0fc409383be 0x1d943cd8a811842 0x13743ab87850e8a 0x350c28080370942) (w 0x25e2b98625081e 0x29e18480ff0fdd 0x241c19982bb04c2 0x1f9c0ef82571216))) (q (q (w 0x2d60cc860f11da 0x24c476809711ee 0x242c00e887503be 0x241c47f88ad04ae) (w 0x54461888d11c2 0x1dfc08788ae803b 0x2c8c09b801b010a 0x22b406f8c070276)) (q (w 0x24c45281068127 0x30c26387c30782 0x23dc1ca88ff115a 0x24e461801511c2) (w 0xf8c1ed86fb17bd 0x211462283fc816f 0x24c016837f086e 0x9aa016c4b90f86)))))) (q (q (q (q (q (w 0x109c4da81591482 0x13d407380e3180e 0x234c24e80cb03a6 0xccc05b83c1005a) (w 0x21d426c84a10fce 0x323c2d08395081e 0x12e447f88ad11ee 0x223412b890b14ba)) (q (w 0x230c037801511c2 0x19ac5268066805b 0x99c3488159048e 0x1bc084810700aa) (w 0x15637583090186 0x56453b89c10321 0x1a8c02a80e7180e 0x12fc26387070782))) (q (q (w 0x1bc52e845700de 0x23842848527002e 0x241c45688ff002a 0x19c0a288d280cf) (w 0x95c4858625005a 0x5448388e1111a 0xf3a016c8c3003a 0x9b2033cd43135a)) (q (w 0x7412b890b005a 0x242a00ec88d120e 0x271a016c88d04ae 0x11a049c39b09ba) (w 0x11e312839b09ba 0x2de088802f0efd 0x16a07fc2571119 0x196464b887518da)))) (q (q (q (w 0x241c47f88ad0b52 0x40600a88e1111a 0x29dc02a8159180d 0x1e54025885280ab) (w 0xca41558003003e 0x16c43a826301d2 0x22b4080897700aa 0x230c47b888d11c2)) (q (w 0x1a0434a86dd002a 0x27243c289430f22 0x23b437586a30f16 0x326403e832a8007) (w 0xf144878bb7018e 0x1a0400186b50dc6 0xf044a1891f0f22 0x102447f88ad0e0e))) (q (q (w 0x238448388c30f0a 0x21d2001c457002a 0x22342f380b50072 0x241c2b985090c4a) (w 0x190c47b8003005a 0xe00e802d0c4a 0x17441cb80c30ef5 0x21d402d801f9402)) (q (w 0x27ec2e48659192e 0x223431288ff115a 0x230c483842b0aee 0xeba025c01511c2) (w 0x73402d887501d2 0x27ec025801f11c2 0x1b7444688ff115a 0x1e144a187910d02))))) (q (q (q (q (w 0x1e343b5878b1392 0x5447086250c86 0x230c483842b0aee 0x11e4024401f91da) (w 0x90c05a86c310ea 0x27d41df81f100ca 0xdac62389fb1672 0x15dc215801f0a12)) (q (w 0x23dc44688ad0006 0x1d244e487851286 0x1e3c3c6876b0f16 0x7401686250c86) (w 0x2502001c8c3120e 0x25b400188d30196 0x5447086430f16 0xe0168625003a))) (q (q (w 0x3a4194817f0e09 0xc24016401f847e 0x57c53b40038006 0xcac0ea86e10cd2) (w 0xf1417280e901ce 0x1afc3118447121e 0x1e14340891f1286 0x189447f88ad0f22)) (q (w 0x54470844509b6 0xb4312801d0cda 0x6b458440038006 0xae40ef80810506) (w 0x5f4192822310ea 0x24bc06f80e90bd6 0x1dac33d80eb169a 0x26ac4a18ae3155e)))) (q (q (q (w 0x1e143c68681123e 0x23fc45686430f22 0x136c1ca85a10c4a 0x2384461840f09ba) (w 0xc4468309002a 0xe483802d003a 0x77200ec02f164d 0x17b40f1404b8a0a)) (q (w 0x165c05e40558d1a 0x1f0c19284b90872 0xe436f80490ae2 0x242c31280c30612) (w 0x23dc4618c8f0386 0x16e001801511c2 0x1bc0848055020d 0x1f0c12d809d03be))) (q (q (w 0x230c00188e10186 0x223402d8875002a 0x15647b80ff1216 0x15c402dc4390bc1) (w 0x21d400180390f86 0x73c00181c30c4a 0xc4708d1d1216 0x42c4614039802a)) (q (w 0x242c01c887504c6 0xe600a88e11a3a 0x1e2429a83f11911 0xe3c2a085050a62) (w 0x56c24084d911da 0x29dc2f6893b02a2 0x347448580030fde 0x1a3c4cb801511c2)))))))) (q (q (q (q (q (q (q (w 0x30c083868d123e 0xccc307825900de 0x223400180550072 0x70c4fc40399186) (w 0x1b3c1158c97123a 0x22b443a8cc90db6 0x32c446800311fe 0x244202ac01511c2)) (q (w 0x258c48f84610cae 0x964356868f0d1a 0x32c21f80550666 0xc470803911a6) (w 0xe600a88c3111a 0x303425b83110381 0xf2c577802f04b6 0x1f0c59183f1195a))) (q (q (w 0x32d202ac2570006 0x302435283bf0722 0x29341ad819106e6 0x56c53b86cd0d5e) (w 0x2bbc1eb802f11da 0xfc43e18cad0796 0x1bc02a85270ebe 0x22b412b890b04b2)) (q (w 0x37c46180030b7e 0x21d419980e301ce 0x54470803901d2 0x6042964055911a) (w 0x1c842f587530d02 0x131409c80cf0a2e 0xf7421f80cb0612 0x23dc1ca825900cb)))) (q (q (q (w 0x230c00188ff115a 0x3a443a833301ce 0x234c44688e10072 0x16a03ec01500aa) (w 0x330c2b887c304b6 0x238446983dd087e 0x23b42a08003002a 0x234c03e82550aea)) (q (w 0x3a443a833300aa 0x2384461803901be 0x1f9c4468003002a 0x247c68782848007) (w 0x41c347868d132e 0x1562198d3a8073 0x36428f81b10b35 0x3c074886c80b7))) (q (q (w 0x30c00b804880fb 0x235a00bc6250612 0x126c31081c5014e 0xc00a800911c6) (w 0x131407e408184c6 0x236c040809d918e 0x24471800f11b2 0x206001801500d2)) (q (w 0x348c0da83250ab1 0x1abc040806f030a 0x326436386cd1246 0xc2400788d90186) (w 0x54034800911c6 0x97404e40698006 0x238c440806910d2 0x236c00488d9116e))))) (q (q (q (q (w 0xc007801511be 0x136409b87d080d3 0xa1c14e840f05da 0x17d420d81310412) (w 0x2ec40e285f10be6 0x217c4428023041a 0x5400781db10fa 0x2a4534849b09a2)) (q (w 0xc057806907ba 0x21946b6886c8047 0x3c01181ab0166 0x2a424d8a6909a2) (w 0xc057806907ba 0x21cc003888a8047 0x8e00180af0046 0x20613180a71171))) (q (q (w 0xd440df87bd002d 0x76c31081c50102 0xc2406186df064a 0x221c00b40818936) (w 0x233400b409d90fa 0x4e404e8081116a 0x30c64c86cf1346 0x76443540178612)) (q (w 0x21b424d8621038a 0x219a040c1db001e 0x5c42f80810292 0x22ea00bc309021a) (w 0x248c349871112d6 0x3a464c86c70d9e 0x13f42678122813b 0x126c0f2820709f6)))) (q (q (q (w 0x12cc3d5806510ce 0x1bc1ca803901ce 0x274437886510da 0x1a408680c3002a) (w 0x2761848003001e 0xc941a881bf0f81 0x21cc44586df03b6 0x8c184809d002e)) (q (w 0x5e03480c30006 0x84c2e6841308bd 0x29a424d8cf703a2 0xf7405780a909a2) (w 0x18a011c60b001e 0x5412e81f50292 0xc0e883090c16 0x259404b8290813b))) (q (q (w 0x182c24d861f01ba 0x2214443887903a2 0x21fa04bc003001e 0x27443e80970292) (w 0xc03480230612 0xc240a488ca812f 0x1bdc00880cc813b 0x233444a84db0d8e)) (q (w 0x103c033803714ba 0x1bc18480c30292 0x974007809d072a 0x52445a4011859a) (w 0x8c184825d0022 0x1c041b380288023 0x280403b81590256 0x1c1c21382070cd6)))))) (q (q (q (q (q (w 0x136c25c84c709ea 0x103c52e80cd09b2 0xe407380e3072a 0x126c18480c300de) (w 0x39c3d6806510fe 0x221c03783950072 0x4443c887d110a 0x8c184800f012e)) (q (w 0x4600180c300d2 0xd341a881ff02e1 0x1f9426c833316c2 0x2c1448f80df121a) (w 0x10fc09c84c50e2e 0x222c12e82cd11a2 0x8c00888f51182 0x30c03480170c16))) (q (q (w 0x24ba008c003001e 0x5e2d089431aea 0x2762011c00911c5 0x34942e4818f07be) (w 0x136c1ca85a10c4a 0x1bdc3c2840f09ba 0x3d403640298eca 0x22dc17f88808073)) (q (w 0x3c00a88db11b2 0x19e14f810d0006 0x1a6440825d10d1 0x54440849b0461) (w 0x5446380030022 0x231c033806880ef 0x19e03b8003002a 0x17a034ca670245)))) (q (q (q (w 0x1de353827703ae 0x19c00a8a9d0045 0x17c462c861480cf 0x2a45348cf709a2) (w 0xc008805d015e 0x27666586de812f 0x70c03383090186 0x29e00181db0022)) (q (w 0x219a059c7b100c5 0x8c424d80b3014e 0x29e0088003002a 0x12425c806909ed) (w 0x1f4406186250612 0x1a636b86628093 0x33dc305804910bd 0x25c053887f0936))) (q (q (w 0x126001801100ba 0x32c1ee83090139 0x3c03b87ce812f 0xc0ed809700ba) (w 0x15b403380110386 0xc00881db00ba 0xf74122885e80ef 0x25e024807700ce)) (q (w 0x1c741ca86c91935 0x2bac43e85010e2e 0x7440fa888313ee 0x221404b829f0c16) (w 0xc007807710f2 0x19c02480cb087e 0xf66aa803c8093 0x3c442805710d9))))) (q (q (q (q (w 0x4ca02bc0110006 0x2b9424d84d1007a 0x5402b8c8f10be 0x12403380110006) (w 0x1f41318108807b 0xf4055806f10da 0x124001800f00ce 0x48c589800c807b)) (q (w 0x15e24d8a6703ca 0x21c03240778f9e 0x1dc433843f0196 0xf4647839510de) (w 0x19c08680490022 0x16fc001827b0006 0x29a4433403d8022 0xf203ec3dd015e))) (q (q (w 0x1f4204bc00304ba 0xc008809700ae 0x2343d8888480af 0x1240088003001e) (w 0x2cc43f408d807a 0x21c1ca8064812f 0x239a032c0cb087e 0x192043c8870f62)) (q (w 0x102c2d5808706ae 0xc04680970196 0x19c01e80490022 0x16fc13d8057002a) (w 0x2352001c0030022 0x35341dd40118152 0x5ca00ac1030e0e 0x2a6c036403d8006)))) (q (q (q (w 0xfcc66b805b096a 0x7340258053046a 0x78406d860d0a0a 0x35403040498006) (w 0x15e003888c80a7 0x315c534828f1761 0x186376802d0006 0x196001802103e9)) (q (w 0x73402581550a41 0xc06d80610c72 0x1fc0dd826480cf 0x339c5608aa90832) (w 0x5dc53d40878006 0x5fc6b1408d8006 0xa2a04bc2ad0552 0xcea04ec22d01a6))) (q (q (w 0x22c02a807901ee 0x9345fd800d17fe 0x13ac24a81f70872 0x72c0b387d10f5a) (w 0x36c14f88e11116 0xa2423440558006 0xc24a8a870916 0x14e001805280f3)) (q (w 0x21c03c80f100da 0x35c24a87e509ce 0x1540f088e10896 0x1e202ac00301b6) (w 0x37c3f384e7010e 0xc0f084950896 0x139c5e3807480f3 0xd203ac3250fce))))))) (q (q (q (q (q (q (w 0x9a413a8c6505fa 0x1d5415482610bd6 0x1e640c486dd124e 0x24bc3fe879f0f2e) (w 0x18942d0807900ea 0x22340f0804911ee 0x125402980550b7e 0x434030863911c2)) (q (w 0xc46180db053e 0x126001809c806b 0x119406c8b6f0391 0x78402481cb0386) (w 0x16a02ac00301b6 0x941f984191536 0x7340258067046a 0x12403086390a0a))) (q (q (w 0x9600180db03c2 0x5f40df808900fd 0x23dc1ca8b690f86 0x78402a8049004a) (w 0x36c4618035111a 0x1ebc04a40258006 0x241a01ac495150e 0x189403a80d70c5e)) (q (w 0x1840c28527092a 0x238424a8053004a 0x8641448ad48097 0x26dc1f880b708da) (w 0x125402588f70c1a 0x12e00188e10896 0x1f0c21c82c51819 0x223429c87e703f6)))) (q (q (q (w 0x230c0258c8f11ee 0x299a02ac003004a 0x25a02ac055005e 0xa7c08686b7027e) (w 0x10ac1f380ec80b7 0x188c5ec40678aee 0x434491891f074e 0x171c47e4079853e)) (q (w 0x1aa437b86451a72 0x49c03380790f0a 0x2ec06081250252 0x19e0378a5d01d2) (w 0x188c47e842b00b5 0x904491891f149a 0x25ac467868d0d22 0x1bc52e80e900ce))) (q (q (w 0x22bc00c804c80cf 0xa5c1a182030bee 0x147c3738cd70b36 0xd9c3e1806702a2) (w 0x23fc31c808d13a2 0x323c47b850508ea 0x1843f3801d15de 0x230c0258055120e)) (q (w 0xaa00cc003004a 0x944042813f03d6 0x98413988af0552 0xe1428d82970686) (w 0x297447f829f021a 0x247c31189230032 0x109c162842b0d1a 0x3a4446806f0fce))))) (q (q (q (q (w 0x154483801d0f86 0xc01288c30096 0xae11e802a8033 0x1dbc1d38059020d) (w 0x272436e8695123e 0x1c0437c86f713fe 0x1360378a5d01d2 0x15dc32284910b91)) (q (w 0x49c33286e906fa 0x16605d80c10252 0x1dac3118bfd17ed 0x1a34348891f1286) (w 0x10942cf805912d6 0x29f45e5800d0116 0x28041b3838f072e 0xa7c086845711fa))) (q (q (w 0x1bc52e801f01d2 0x129a02cc7c315de 0x4a400a86230e4e 0x5605d80c1023e) (w 0x5440ba802b036d 0x80c04d402b8006 0xac29186e70b36 0x1abc53e800d0116)) (q (w 0x544b586910032 0x13402c84270856 0x115c284801d0f86 0x23fc14f810d0c72) (w 0x297464788f70a0a 0x154483806f0fce 0x230c074802500c2 0xdb402d400d8096)))) (q (q (q (w 0x346a00ac62307ca 0x10dc05b84f5087a 0xf0c1e3802f099e 0x172432c865e8033) (w 0x4fc110857b06da 0x23f42e88015064e 0x297400f829f021a 0x56074862300de)) (q (w 0xc940fd81eb012d 0x20c35b804f0276 0x2bbc00a84270856 0x188c3e180850032) (w 0x248c48f8a4d0ed6 0x25ac457868d0d22 0x3405c80d301aa 0xa7c0868a5d0fce))) (q (q (w 0x2234647806f11fe 0x940308055120e 0xc02588c301d2 0x560018292801b) (w 0x99402881bb00fd 0x65c04880db04f2 0x127c457888d0006 0x9c406d82010092)) (q (w 0x66001800d10ea 0x23c15e849f15ad 0x2384308888d044a 0xc006887504e2) (w 0x9c50682c2803b 0x28046e583d90206 0x1aa437b87e71ab6 0x103c52e803709b6)))))) (q (q (q (q (q (w 0x115c2848015120e 0x1bc45688ff00c2 0x230c00e83950032 0x89424f803b11ee) (w 0x3443a8271111a 0x714310400d8006 0x56001800d0042 0x12b401a80f70fa1)) (q (w 0x3424b80530c12 0xac43db40198006 0xc00681b90fb6 0x2f6a00cc0191102) (w 0x126c00a401d9246 0x6e41d94015801a 0x640068c8f10fa 0x1eea00ac003002a))) (q (q (w 0x22140dc87df0562 0xc006800f002a 0x1f3c15887aa802b 0x3400a885f0372) (w 0x182c56140158006 0xc00a800d051a 0x566d98758801b 0x9d200cc3dd0045)) (q (w 0xc14540258006 0xbe00181b88057 0xa5201ac0030449 0xc14b40498006) (w 0x13600182988097 0xa3a027c00301a5 0xc06a40518006 0x156001822c80a7)))) (q (q (q (w 0x9c202cc00302c9 0xc0b4405b8006 0x19e001821e80c3 0x8da03cc00305a1) (w 0xc13240838006 0x21e00182d4810b 0xbaa045c00305b5 0xc17a408d8006)) (q (w 0x25e0018312812b 0xc8204dc0030639 0xc198409d8006 0x2a60018358814f) (w 0xea2055c003073d 0xc1d940af8006 0x2d600183d08167 0x55a05bc00303cd))) (q (q (w 0xc20c40bb8006 0x30e00189cc817b 0xada063c0030839 0xc23940cb8006) (w 0x33e00184aa819b 0x12d2069c0030959 0xc13c40d58006 0x36600182d881af)) (q (w 0x13b201dc0030075 0xc29c40dd8006 0x23e001808e81c7 0xa32073c0030679) (w 0xc25840eb8006 0x3c600182b081db 0xbba07bc0030349 0xc15a40fd8006))))) (q (q (q (q (w 0x406001835c81ff 0xb0a081c0030491 0xc0ce41098006 0x8600180208217) (w 0x78206dc00301b5 0xc114410f8006 0x456001816e8223 0x5aa08dc0030401)) (q (w 0xc048411f8006 0x1ee001807a8123 0x2a07dc00301f5 0xc0a5400b8006) (w 0x48e01780fe8007 0xe4c33887951b4d 0x4965e486bb0d72 0x7a42c4803d007d))) (q (q (w 0xbe4306809f0f12 0x36c47b850501c6 0x840658064807b 0x72c06d800d007f) (w 0x27e08780fe80cb 0x149c0e4822f00bd 0x223401e810f0386 0xf641680db0396)) (q (w 0x10e460681031959 0x6d410b81ec80bf 0x1c5c35989ab1352 0x17b41348c3b0e42) (w 0x61403788ff054e 0x1a7c06141039186 0x119c137837100d6 0x1b6c4b186af0d26)))) (q (q (q (w 0x1ae03786d50db2 0x1bc4d481ed0369 0x4643ac412b830a 0x1a4c61d826f0bd2) (w 0x1aa435889631356 0xc9c194812b0d56 0x314262806b0206 0x23fc0868509030a)) (q (w 0x223446180071216 0x20b400688d3007a 0x7ec02f87c2807b 0x23dc07187e709ce) (w 0xf6416888d007a 0x22040328c8f04f5 0x3fc3f3406b911a 0x19408cc10f01c7))) (q (q (w 0x4ae65d88e080cb 0x28c64780ff0fb5 0x1ac032812b005e 0x684461406b807a) (w 0x4b600683e111c2 0x3c05181a111b1 0xf840208065025a 0xf601e800d00d6)) (q (w 0x17cc2fb82af0095 0x12641064065801a 0x34c483406b8c12 0x4b601e80a39116) (w 0x7d406d81c50195 0x222c460802f191e 0x34483800f11ea 0xf601e812d11be))))))))) (q (q (q (q (q (q (q (q (w 0x217c01780ff0f9d 0xf601e887310ea 0x17b4221837116e5 0x249c61d84671786) (w 0x2622065c4c512c6 0x15c485412d8042 0x5b417e809480af 0x15a04ac9270162)) (q (w 0x13fc574405780d6 0xe4c6328071076e 0x1e643aa89c90852 0x1f0a038c79b0ed6) (w 0xbf41a480b1837e 0x18944d1878f0c86 0x173a097c325021e 0x10a463289ab0eca))) (q (q (w 0x119c2f48369094a 0x314262812f157e 0x2ff432e8d4b0652 0x168447f8475021a) (w 0xf402b888d0c4a 0x23dc461800d11a6 0x8840f7412f80d6 0x131400a41319792)) (q (w 0x1d5430b8be50782 0x1c44b18927012a 0x43c09787970f32 0x230c2d08057111a) (w 0x3446988ff11ee 0x1ac06d803d021a 0x54001888c802b 0xf42df800d00d6)))) (q (q (q (w 0x1eb41038b14802b 0x1f44003889b0932 0x15e3768007111a 0x1c6120823f0d75) (w 0x7204ac0e1117d 0x34c469412f8b3a 0x34c47b413390fe 0x34c43e413b910a)) (q (w 0x314065413d9186 0x4340a889a90d56 0x3572065c8ff007a 0xfcc067804b00ca) (w 0x32c290851f055e 0x14bc06f84ff071e 0x248c4d5801d0a56 0x61401e85bf001a))) (q (q (w 0x3240928466803b 0x1a74030800106e2 0x26a455582411ade 0x1aa437b8717012a) (w 0x139c037801d0d1a 0x23fc44687e70422 0x4cc2df810d0a12 0xc9c2d08185001a)) (q (w 0x4f409d86490652 0xf400a80570c4a 0x764d5812e8003 0x1a74036801b00c1) (w 0x1eb41208d6f1746 0x7435489a91556 0x221c3e884e7014a 0x4304849901a6))))) (q (q (q (q (w 0x16843248325064e 0x1894284813b030a 0x5401e813d00ae 0x17040d7891a8003) (w 0x314262863f1786 0x3c47f803d021a 0xeec1b486c0803b 0x4343c5896d1392)) (q (w 0x72025c06f11fe 0xe3c025806195f6 0x243c2cf85a70a7e 0x189423a8b9312ee) (w 0x15c0068133007a 0x3c3068505027a 0x5f44a189230002 0x48456e4065802a))) (q (q (w 0x7406284430cde 0x4f402b8625002a 0xa94193800d0266 0x7600080650542) (w 0x1b4422d85030e19 0x1a544e481070776 0xe3c00e87910f16 0x434284859f0a7e)) (q (w 0x141429380570c4a 0x1bc00681330c1a 0x60c0be813d0002 0x19415082a5002a) (w 0x10a42028a00803b 0x258c5268617094a 0x1bc083868f0d22 0x1dcc22c863e814b)))) (q (q (q (w 0x1b4448d85030af2 0x60c05280c9017e 0x2fc0568790817f 0xa94150801d0cb6) (w 0x4342848065064e 0xf402b862508ea 0x3409988ff0a4e 0x54000800f00de)) (q (w 0x9aa00ec943027a 0x1acc5268aab0b8a 0xdc423187210e3a 0x35c42bc863e80cb) (w 0x2b6338866b0d76 0x12a032c0c900c9 0x19a405686f10742 0x3942f6826900ca))) (q (q (w 0x36e415682a70b4e 0x4345c98977121e 0xf4312801508ea 0x3c47f852700ae) (w 0x34099813d0002 0x12e00e89431246 0x26541da805500d9 0x2f1c21e813700ab)) (q (w 0x1834007801b00ca 0x38407280ac80cb 0x2aac1208bc8817f 0x1a444b186af08c2) (w 0x31403781070d1e 0x43405f82ab0bda 0x30a05fc8ff007a 0x1acc55580cb95fe)))))) (q (q (q (q (q (w 0x169c03280bf0f22 0x15c31286390a12 0x4cc47f8505007a 0x4f400a806f001a) (w 0x400787e709ce 0xc9c192801d1246 0x289a032c04b0652 0x118c38187211ade)) (q (w 0x10f402a40cf8ee6 0x29409b82a3019e 0x6c1b880c9178e 0x18e423a810d0a12) (w 0x23fc30685050a4e 0x54037800d0266 0x3c3f384e7027a 0xc9c192801d0002))) (q (q (w 0x250c032865b0096 0x6e01e80570c4a 0x1dbc0d9810b0b91 0xef438089ff0d66) (w 0x6c05f8429080a 0x54037800d0266 0x248c000800f027a 0x12c1948327003a)) (q (w 0x18944a180650cb6 0x129200dc03d00ae 0x32413584030856 0x35bc34e80c306e2) (w 0x1acc4b689c91556 0x196c00d87910f16 0x74025832700ca 0x11d408685091286)))) (q (q (q (w 0x23fc01e80570c4a 0x3c037800d0266 0x6e09e80150002 0x119c44484290261) (w 0x761b880c904d6 0x7448d81950159 0x118a025c17f0306 0xdc406483bb0c0a)) (q (w 0x124c214887080ab 0x140c385843d131e 0xaa406f80550ce2 0x25dc3cf87970dba) (w 0x9a4193806f0c4a 0x14240c180610096 0x23fc3068527021a 0x1d9438b87e709ce))) (q (q (w 0x1bdc12f868d012a 0x4cc312801b0f0a 0x3c0378057001a 0x5401e813d0002) (w 0x26d422e80448097 0x34d431f88fd1402 0x18942d385c30b8a 0x1bc00e80ca808b)) (q (w 0x2ff200ecaab047e 0x7413483271396 0x2540258aab008a 0x1aa437b87170eca) (w 0x1bc00d87850d1a 0x4f4000800f11fe 0x5402b86250266 0xf4086800d0a12))))) (q (q (q (q (w 0x5601786208003 0x85200dc11311c1 0xab44bb838f0b3e 0x7649189430b4a) (w 0x230c43e802f0165 0x884098863e808b 0x62419387850eca 0x2bb43d184db002e)) (q (w 0x1684049840f072a 0x1894446800311ee 0x23fc07486ed087e 0x34470833711a6) (w 0x401e85bf021a 0x71401f4003808a 0xe00680db0006 0x234a00bc00111c1))) (q (q (w 0xc00680170342 0x3c43db4017808a 0xf644087db005e 0xf464781a11195) (w 0x340018017001e 0x1f3c000c0450002 0xbc07887aa8007 0x443a800310be)) (q (w 0x2c035888c8003 0xe00080910c22 0x64c03f86750211 0x3443f80850376) (w 0x46c03d809101b6 0x52447040178002 0xc000809105fa 0x524440403d802e)))) (q (q (q (w 0x5c01e860b0016 0x404882fd0006 0x22c5b881a68007 0x3e403c80dd002f) (w 0x1844001803b001a 0x1e201ec00101d6 0x16c00682bf002e 0x3ac30580030076)) (q (w 0x343ec40178002 0x1b405c808c807f 0x39c4634045820e 0x12e000800d10fe) (w 0xa7c446809711c1 0xd407140558002 0x1860008057911a 0x26c57c8a290fed))) (q (q (w 0x15dc35989430cc2 0x1c5c17e83030616 0x4e456e8a570e42 0xc3128061120e) (w 0x23dc456888d006a 0x6447f80010076 0x34469843f08ea 0xf43e8405580aa)) (q (w 0x31c201ec88100aa 0x402a80eb0c16 0x3bc346804480c3 0xdc03780df01ea) (w 0x184445887d002e 0x3ac001805b0fa2 0x3443f83dd00aa 0x401d8885007a))))))) (q (q (q (q (q (q (w 0x1544cf87da801b 0x51a00bc001001a 0x1e143c589ab12da 0xbf405c84c50c86) (w 0x20c04685a10c4a 0x4d446c801911be 0xec00b8c410096 0xaec0be81110f62)) (q (w 0x182c075800d01ae 0x5e000805b00aa 0x27417e8149007d 0x2ac00b84751656) (w 0x154305811101ae 0x23c13b800d0002 0x3ac15d81a7044e 0xc01d805b0c16))) (q (q (w 0x15400680d70156 0x14c03640018002 0x4540154003809e 0x3cc06c400d80a6) (w 0x3ec006806d009e 0x5e308805b0236 0x43c0d8811f00fd 0x14c08a804c8033)) (q (w 0x1af2015c0d500da 0xa01bc30b0606 0x5ea01dc2bf032e 0x84c076403d83fa) (w 0xfe0008609001e 0x46c0c983390571 0x46c0cb8d80808b 0x16c01d80c68097)))) (q (q (q (w 0x5f4587890e8077 0x37c03382bf064a 0x26ac30580eb00b6 0x3fc3ee404d9286) (w 0x23b40698882809f 0x8402e862080a7 0x220c017804e80ab 0x13e00088ed11d6)) (q (w 0x5e43f801710bd 0x307a030c0850055 0x26dc0018c9f0992 0x112c273824f040a) (w 0x2232001c001092a 0x34c12b40658176 0x1bb400486ed00ca 0x135c1eb842c8013))) (q (q (w 0x124c37984510e26 0xe3c200860d0742 0x1f541dd813b01be 0x29341928103020e) (w 0x17c65686dd0d2a 0x62c3e187210e3a 0xdbc06284c5143e 0x1f9c273810511a6)) (q (w 0x230c446811900de 0x260048639009e 0x19600480d30fa1 0x2403284e70025) (w 0x126406687ce8013 0x2232032c0090fce 0x1942738013012e 0x4e3ed80098012))))) (q (q (q (q (w 0x238400981231101 0x28c46f40098012 0x46444640098012 0xc9429e81fa8027) (w 0xd407f405f80be 0xf942cf806880cb 0x191c2b8857f1086 0x1f0c06081270252)) (q (w 0x340c3c2868d12d6 0x189443a80e911fe 0x2402782571216 0x19e009888d1186) (w 0xfc45ff85b1022d 0x1f0c21c825b195a 0x23dc12b806709b2 0x21d444687e70256))) (q (q (w 0x400484750026 0x16cc08b8c3680cf 0x10e412d8c0d010a 0x19c19287c30002) (w 0x4c23a812b11ee 0x1f9c12b800910ea 0x161402f4067911a 0x1b7434a87c309b2)) (q (w 0x4e4262872115be 0x1f9c03388d3018a 0x3a444682571216 0x23fc009800910ea) (w 0x143ef401380ae 0x13c224827b0fb2 0x21c02a849b001e 0x15e004801300ba)))) (q (q (q (w 0x10443f824b10bd 0x126c02b809f04f6 0x13c02e8055010e 0x1f7a02ac0130012) (w 0x323c442802f01fe 0x2413d8077001e 0xf8202bc0550026 0x9ec02a8c8f0342)) (q (w 0x176004801300ae 0xbc00280ff0965 0x17442f886710da 0x11d4027805704f6) (w 0x15e009800f0012 0x146ad804d0ded 0xdbc00483dd0a02 0x1943ef4005809e))) (q (q (w 0x18c13d8005110a 0x15c30580eb1586 0x11d4009800f00aa 0x241c002c0010012) (w 0xbc05a87e48013 0x1600480051116 0x162004c7931771 0xb2009c6870d36)) (q (w 0x54a026c023025a 0xfc007815d0c12 0x13401185bf005a 0x14a011c001000a) (w 0x246a5403f8002 0xa6c10d84d906ce 0x34c40394009800a 0xdec3a289ab1286)))))) (q (q (q (q (q (w 0xa0425c80090266 0x4ec43e85a10a02 0x217c007815d0c12 0xfc2b98625111a) (w 0x1d41a94009800a 0x12e410d80f706ce 0x149c24a88c30502 0x4c2026c005007e)) (q (w 0x1d9c3cb878d17fa 0x3f425d874b029a 0x230c140837b06de 0x16840c3804d0266) (w 0x1401f85730c4a 0x13606988ff021e 0x4ca001c0030fcd 0x4ec46180030132))) (q (q (w 0x34c43a804d0007 0x1401f810d0012 0x305c09f40098046 0x27c45f58765098e) (w 0x30cc5808a511356 0x19240c2832315b2 0x3c09d804d8b42 0x1894443888d10be)) (q (w 0x1401f8573021a 0x15cc312804c809f 0x21d4001804d800a 0x2402780d311fe) (w 0x14011810d007e 0x5c04c887c8007 0x2601f829f000a 0xa7c00480d3012d)))) (q (q (q (w 0x3ac109861e8013 0x16fc446800f02ba 0x400480050c22 0x34c14f80968013) (w 0xe01180030012 0x1446b81d90045 0x2204470802f0036 0x4a001c0010006)) (q (w 0xf40544009804e 0xd402d80b7004a 0x14401940138002 0x16fc0e3849b0dca) (w 0x29a200bc001000a 0x1bb401680110042 0x245200dc00307ba 0x142d0811d0012))) (q (q (w 0x201c47981008013 0xc9449780d10f2e 0xc2c004823d0692 0x23fc08682fd0606) (w 0x11c2b9888d021e 0x23b40c385010006 0x21d400d8625000a 0x11dc38640098002)) (q (w 0x1e143c582a11356 0x2ef4018804312f6 0x168428080090047 0x21d43128003000a) (w 0x26000801b11da 0x66c00c80890f85 0xac06a834903f6 0x12413b4019821e))))) (q (q (q (q (w 0x1f9c058810f0032 0x26446800911ee 0x234c00cc43f14ad 0xc47685730012) (w 0x4002801b0c4a 0x13d421380288013 0x103c25c89ab09b2 0x43400182911a86)) (q (w 0x126c22b800f000a 0x6c44188870012 0x8c00140258002 0x140400285a10c4a) (w 0x96012887c8047 0x9e00080af0fb9 0x6f46498d3d0695 0x8c17e80bd02a2))) (q (q (w 0x5456180270ae6 0x8400d8005004a 0x1eea011c0090936 0x8c44287df01e2) (w 0x8e0048021001e 0x14011808110bd 0x12011c0090036 0x9a012c0010582)) (q (w 0x22ea014c00503b2 0xa447288cb0132 0x3c002801b004a 0x2401180010042) (w 0x1c00b8a688013 0xf74376802d0022 0xb82003c0090006 0x251a008c0050f0a)))) (q (q (q (w 0x2ef200bc4c70856 0x1adc01b8071029e 0xc9c32c80170782 0x247c00e83af0c46) (w 0x7c0378a5d0022 0x18942df88c3041e 0x23dc002857301d2 0x2400188ff009a)) (q (w 0x4003810d11da 0x221c02688848023 0x1c004810d1106 0x5e0008011001e) (w 0x5200dc0010fb9 0x142df849b0426 0x4400b800f0012 0x643ec40098002))) (q (q (w 0x295a00ac6250006 0x15cc0ec88cb1662 0x18940018475004e 0xbc0078005000e) (w 0x1e0048011002e 0xbc43681d900f9 0x21d442f886b001e 0x40018005000e)) (q (w 0x12c0228060800f 0x22343f383331b96 0x1c08d805b001a 0x15cc3128a568013) (w 0x10fc4768005005a 0x4001800911a6 0xbf4009888c8013 0x16846198bbd0fce)))))))) (q (q (q (w 0x23b40168573000e 0x4600080050012 0xd405080850025 0x24003805b111a) (w 0x263f3801111ee 0xf743768a6900c5 0x24075800308ea 0x1f42008c001000e)) (q (w 0x4e003800904ba 0x4c00d85730029 0xe2009c011000a 0x126c006803b014e) (w 0x2430580eb00b6 0x360008013000e 0x182c075800b17c1 0x2e00980070012))) (q (w 0x3f43a98d430081 0x18c005888310fa 0x3ac0018475001a 0x1400880070012) (w 0x84c30d40038002 0x3ac00780050b7e 0xc00380090c16 0x2)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h12 h14 h16 h28 h44 h52 h58 h59 h63 h64 h100 h112 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u80 := (R u16 Z777 16)
  have u15 := (R u16 (R u14 (R u12 Z778 12) 14) 16)
  have u8 := (R u16 (R u14 (R u12 Z788 12) 14) 16)
  have u32 := (R u16 (R u14 (R u12 Z789 12) 14) 16)
  have u48 := (R u16 (R u14 (R u12 Z790 12) 14) 16)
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
  have good : Claims4 f s2696131 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3994 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1105 85),(R u37 Z1959 37),(R u121 Z2943 121)⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R Z4069 u32 32),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1296,(R (R Z2194 u44 44) u59 59),Z3339⟩,⟨⟨(R Z562 u76 76),(R Z4157 u60 60),(R Z562 u76 76),(R Z562 u76 76)⟩,Z1507,(R u57 Z2490 57),Z3660⟩,⟨Z943,Z1756,Z2776,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4013,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1143 21),(R u101 Z1999 101),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4089,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1352,(R u37 Z2278 37),Z3500⟩,⟨(R u16 (R u14 Z674 14) 16),(R Z1551 u78 78),(R Z2591 u122 122),Z3715⟩,⟨Z981,Z1791,(R u63 Z2811 63),(R (R Z3897 u8 8) u15 15)⟩⟩,⟨⟨⟨Z88,Z4032,Z88,Z88⟩,Z1195,(R u57 Z2070 57),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R Z4110 u100 100),(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,Z1392,Z2346,Z3545⟩,⟨(R u21 (R u1 Z836 1) 21),Z1633,Z2674,Z3773⟩,⟨Z1030,(R u37 (R Z1888 u5 5) 37),Z2862,(R Z3914 u8 8)⟩⟩,⟨⟨⟨Z141,Z4051,Z141,Z141⟩,Z1235,(R (R Z2140 u44 44) u58 58),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u12 Z515 12),(R Z4130 u60 60),(R u12 Z515 12),(R u12 Z515 12)⟩,(R u21 Z1449 21),(R u112 Z2409 112),Z3608⟩,⟨Z901,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3823⟩,⟨(R u85 Z1066 85),(R u37 Z1911 37),(R Z2911 u128 128),(R Z3975 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3998,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),(R u37 Z1971 37),(R u121 Z3028 121)⟩,⟨⟨Z334,(R Z4074 u32 32),Z334,Z334⟩,(R (R Z1314 u28 28) u58 58),Z2217,Z3403⟩,⟨⟨Z618,Z4163,Z618,Z618⟩,(R u14 Z1519 14),Z2541,Z3666⟩,⟨Z954,(R Z1760 u100 100),Z2791,Z3875⟩⟩,⟨⟨⟨Z61,(R Z4019 u32 32),Z61,Z61⟩,(R u85 Z1157 85),Z2017,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z437 65),Z4095,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2307 101),Z3508⟩,⟨(R u16 (R u14 Z684 14) 16),(R u63 Z1571 63),(R (R Z2615 u52 52) u59 59),Z3721⟩,⟨Z988,Z1811,(R u63 Z2815 63),(R Z3901 u8 8)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4037,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1216,(R u57 Z2083 57),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u12 Z474 12),Z4116,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1424,(R u112 Z2356 112),Z3564⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1653 u80 80),Z2680,Z3778⟩,⟨Z1037,(R u101 Z1892 101),(R (R Z2880 u52 52) u64 64),(R Z3962 u15 15)⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4055,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u57 Z1248 57),Z2154,Z3319⟩,⟨⟨(R u12 Z522 12),Z4143,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u85 Z1475 85),(R u112 Z2417 112),Z3632⟩,⟨Z908,Z1723,(R u101 (R u85 Z2736 85) 101),Z3828⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1932 101),(R u57 Z2926 57),(R Z3979 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4004,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1128,(R u101 Z1985 101),(R u121 Z3041 121)⟩,⟨⟨Z346,(R Z4079 u100 100),Z346,Z346⟩,Z1328,Z2221,Z3436⟩,⟨Z660,Z1533,(R (R Z2565 u52 52) u58 58),Z3680⟩,⟨Z962,Z1770,Z2796,Z3879⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4023,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1167 85),(R u112 Z2046 112),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z447 65),Z4099,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1370,(R u101 Z2317 101),Z3514⟩,⟨Z767,Z1584,Z2630,Z3735⟩,⟨(R (R Z1011 u28 28) u52 52),Z1819,Z2838,(R Z3905 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4042,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1222,(R u121 Z2102 121),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z479,Z4120,Z479,Z479⟩,Z1431,(R u112 Z2367 112),Z3570⟩,⟨Z883,(R (R Z1657 u80 80) u128 128),Z2688,Z3784⟩,⟨(R u21 Z1050 21),(R u101 Z1898 101),(R (R Z2885 u52 52) u64 64),(R (R Z3966 u15 15) u32 32)⟩⟩,⟨⟨⟨Z173,Z4060,Z173,Z173⟩,(R u121 Z1265 121),(R Z2168 u122 122),Z3325⟩,⟨⟨Z551,Z4148,Z551,Z551⟩,(R u85 Z1484 85),(R u112 Z2472 112),Z3644⟩,⟨Z924,Z1727,Z2753,Z3832⟩,⟨(R u21 Z1079 21),(R u101 Z1936 101),(R u121 Z2935 121),Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4009,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1133 21),(R u101 Z1995 101),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z402,Z4083,Z402,Z402⟩,(R Z1338 u122 122),(R u112 Z2255 112),Z3456⟩,⟨(R (R Z668 u69 69) u78 78),Z1544,Z2580,Z3708⟩,⟨Z971,Z1775,Z2802,Z3883⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4028,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1171 85),(R u112 Z2057 112),Z3158⟩,⟨⟨Z459,(R Z4106 u100 100),Z459,Z459⟩,Z1388,Z2329,Z3521⟩,⟨(R Z774 u80 80),Z1596,Z2643,Z3756⟩,⟨Z1017,(R Z1840 u44 44),(R Z2854 u127 127),(R Z3910 u8 8)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1227,Z2124,(R u63 Z3231 63)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4126,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,(R Z1441 u76 76),Z2382,Z3577⟩,⟨Z897,(R u37 (R u1 Z1672 1) 37),(R Z2697 u100 100),Z3791⟩,⟨(R u85 Z1061 85),(R u37 Z1906 37),(R Z2906 u128 128),(R Z3970 u15 15)⟩⟩,⟨⟨⟨Z285,(R Z4065 u32 32),Z285,Z285⟩,(R u121 Z1277 121),Z2183,Z3333⟩,⟨⟨Z557,Z4152,Z557,Z557⟩,(R u85 Z1493 85),(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3653⟩,⟨Z930,Z1734,Z2768,Z3840⟩,⟨(R u21 Z1085 21),(R u101 Z1940 101),(R u121 Z2939 121),(R Z3988 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3995,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1106 85),(R u37 Z1960 37),(R u121 Z2944 121)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4071 u32 32),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3341⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4158,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,(R u14 Z1510 14),Z2511,Z3661⟩,⟨Z944,Z1757,Z2777,Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4014,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1144 21),(R u101 Z2000 101),Z3105⟩,⟨⟨(R u1 Z411 1),Z4090,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1353,(R u37 Z2284 37),Z3501⟩,⟨(R u14 Z677 14),(R Z1552 u78 78),(R Z2592 u122 122),Z3716⟩,⟨Z982,Z1808,Z2812,(R Z3898 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4034,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1203 u8 8) u32 32),(R u57 Z2074 57),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R (R Z4111 u60 60) u100 100),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,Z1393,(R u14 Z2347 14),Z3546⟩,⟨(R u21 (R u1 Z842 1) 21),Z1634,Z2675,Z3774⟩,⟨Z1033,(R u101 Z1889 101),Z2863,(R (R Z3915 u8 8) u60 60)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4052,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u57 Z1239 57),(R (R Z2141 u44 44) u58 58),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u12 Z516 12),Z4131,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u21 Z1452 21),(R u112 Z2412 112),Z3610⟩,⟨Z903,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z3825⟩,⟨(R u85 Z1068 85),(R u37 Z1913 37),(R u57 Z2923 57),(R Z3976 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4001,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1110 85),(R u37 Z1972 37),(R u121 Z3029 121)⟩,⟨⟨Z335,(R Z4075 u32 32),Z335,Z335⟩,Z1316,Z2218,Z3408⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R Z4165 u60 60),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R u14 Z1520 14),Z2551,Z3668⟩,⟨Z956,(R Z1761 u100 100),Z2792,Z3876⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4020,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1158 85),Z2023,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u65 Z440 65),Z4096,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2310 101),Z3509⟩,⟨(R u16 (R u14 Z686 14) 16),(R (R Z1574 u15 15) u32 32),(R (R Z2616 u52 52) u59 59),Z3722⟩,⟨Z989,(R Z1813 u100 100),(R u63 Z2823 63),(R Z3902 u8 8)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4038 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1217,(R u121 Z2093 121),Z3192⟩,⟨⟨(R u12 Z475 12),Z4117,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1425,(R u112 Z2358 112),Z3566⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1654 u128 128),Z2682,Z3780⟩,⟨Z1038,(R u101 Z1894 101),(R (R Z2881 u52 52) u64 64),(R Z3963 u15 15)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4057,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u57 Z1251 57),(R Z2164 u122 122),Z3321⟩,⟨⟨Z528,Z4144,Z528,Z528⟩,(R u85 Z1478 85),Z2421,Z3635⟩,⟨Z920,Z1724,(R u101 (R u85 Z2742 85) 101),Z3829⟩,⟨Z1076,(R u101 Z1933 101),(R u57 Z2927 57),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4006,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1129,(R u101 Z1986 101),Z3087⟩,⟨⟨(R Z349 u69 69),(R Z4080 u100 100),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1331,Z2222,Z3437⟩,⟨Z663,Z1537,(R (R Z2567 u52 52) u58 58),Z3691⟩,⟨Z967,Z1771,Z2797,Z3880⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4024,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1168 85),Z2047,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z449 65),Z4100,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1372,(R u101 Z2320 101),Z3515⟩,⟨(R Z771 u80 80),Z1585,Z2639,Z3737⟩,⟨(R (R Z1013 u28 28) u52 52),Z1822,Z2839,(R (R Z3906 u8 8) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4043,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1223,(R u121 Z2106 121),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z495,(R Z4121 u60 60),Z495,Z495⟩,Z1433,(R u112 Z2369 112),Z3572⟩,⟨Z894,(R (R Z1658 u80 80) u128 128),Z2691,Z3786⟩,⟨(R u21 Z1057 21),(R u101 Z1901 101),Z2888,(R Z3967 u15 15)⟩⟩,⟨⟨⟨Z179,Z4061,Z179,Z179⟩,(R u121 Z1268 121),(R Z2169 u122 122),Z3327⟩,⟨⟨Z554,Z4149,Z554,Z554⟩,(R u85 Z1487 85),(R (R u112 Z2482 112) u128 128),Z3645⟩,⟨Z925,Z1728,Z2764,Z3833⟩,⟨(R u21 Z1080 21),(R u101 Z1937 101),(R u121 Z2936 121),Z3985⟩⟩⟩,⟨⟨⟨⟨Z35,Z4010,Z35,Z35⟩,(R u21 Z1140 21),(R u101 Z1996 101),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R Z403 u80 80),Z4084,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1339 u122 122),(R u112 Z2261 112),Z3488⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1547 u78 78),Z2583,Z3710⟩,⟨Z972,Z1782,Z2803,Z3884⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4029,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1180,(R Z2060 u100 100),Z3166⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4107 u100 100),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,Z1389,Z2335,Z3524⟩,⟨(R Z775 u80 80),(R Z1601 u127 127),Z2644,Z3763⟩,⟨Z1020,(R (R Z1842 u44 44) u52 52),(R Z2856 u127 127),(R Z3911 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4047 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1228,Z2126,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4127,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,(R Z1444 u76 76),(R u63 Z2394 63),Z3578⟩,⟨Z898,(R u37 (R u1 Z1677 1) 37),(R Z2698 u100 100),Z3792⟩,⟨(R u85 Z1062 85),(R u37 Z1907 37),(R Z2907 u128 128),(R Z3971 u15 15)⟩⟩,⟨⟨⟨Z286,(R Z4066 u32 32),Z286,Z286⟩,Z1282,Z2188,Z3335⟩,⟨⟨Z558,Z4154,Z558,Z558⟩,Z1496,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3654⟩,⟨Z932,Z1735,Z2769,Z3841⟩,⟨(R u21 Z1086 21),(R u101 Z1941 101),(R u121 Z2940 121),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3996,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1107 85),(R u37 Z1969 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z331,(R Z4072 u32 32),Z331,Z331⟩,(R (R Z1311 u28 28) u58 58),Z2205,Z3375⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4159,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,(R u14 Z1517 14),(R u121 Z2516 121),Z3663⟩,⟨Z945,Z1758,Z2778,Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4017,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1154,Z2009,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z429,Z4092,Z429,Z429⟩,Z1358,(R u37 Z2287 37),Z3505⟩,⟨(R u16 (R u14 Z682 14) 16),Z1553,(R Z2593 u122 122),Z3718⟩,⟨Z983,Z1809,Z2813,(R Z3899 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4035 u32 32),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1206 u8 8) u32 32),(R u57 Z2076 57),(R Z3182 u64 64)⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4112 u100 100),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,Z1421,(R u14 Z2348 14),Z3559⟩,⟨(R u21 (R u1 Z847 1) 21),Z1637,Z2677,Z3775⟩,⟨Z1035,(R u101 Z1890 101),Z2869,(R Z3916 u8 8)⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4053 u100 100),(R u12 Z150 12),(R u12 Z150 12)⟩,(R u57 Z1242 57),(R Z2142 u58 58),Z3317⟩,⟨⟨(R u12 Z520 12),Z4141,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u21 Z1461 21),(R u112 Z2413 112),Z3613⟩,⟨Z904,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37),Z3826⟩,⟨(R u85 Z1069 85),(R u37 Z1915 37),(R u57 Z2924 57),(R Z3977 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4002,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1111 85),(R u37 Z1974 37),(R u121 Z3039 121)⟩,⟨⟨Z336,(R (R Z4076 u32 32) u60 60),Z336,Z336⟩,Z1325,Z2219,Z3432⟩,⟨Z656,Z1527,(R (R Z2562 u52 52) u58 58),Z3670⟩,⟨Z957,(R Z1762 u100 100),Z2793,Z3877⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4021,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1159 85),(R (R Z2035 u8 8) u48 48),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u65 Z441 65),(R Z4097 u60 60),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2311 101),Z3510⟩,⟨(R u16 (R u14 Z687 14) 16),Z1580,(R (R Z2618 u52 52) u59 59),Z3724⟩,⟨Z990,(R Z1814 u100 100),(R u63 Z2824 63),(R (R Z3903 u8 8) u32 32)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4039,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1218,(R u121 Z2096 121),Z3193⟩,⟨⟨(R u14 Z476 14),Z4118,(R u14 Z476 14),(R u14 Z476 14)⟩,Z1427,Z2361,Z3568⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1655 u80 80) u128 128),Z2684,Z3782⟩,⟨Z1039,(R u101 Z1895 101),(R Z2882 u52 52),(R Z3964 u15 15)⟩⟩,⟨⟨⟨Z157,Z4058,Z157,Z157⟩,(R u57 Z1254 57),(R Z2166 u122 122),Z3322⟩,⟨⟨Z532,(R Z4145 u60 60),Z532,Z532⟩,(R u85 Z1481 85),Z2426,Z3639⟩,⟨Z922,Z1725,(R u101 (R u85 Z2745 85) 101),Z3830⟩,⟨(R u21 Z1077 21),(R u101 Z1934 101),(R u57 Z2928 57),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1130 21),(R u101 Z1987 101),Z3088⟩,⟨⟨(R Z352 u69 69),Z4081,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1336 u122 122),(R u112 Z2250 112),Z3439⟩,⟨(R (R Z665 u69 69) u78 78),Z1539,Z2568,Z3694⟩,⟨Z969,Z1773,Z2798,Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4026,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1169 85),(R u112 Z2051 112),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z450 65),(R Z4103 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1375,(R u101 Z2322 101),Z3517⟩,⟨(R Z772 u80 80),Z1587,Z2641,Z3739⟩,⟨(R (R Z1014 u28 28) u52 52),Z1831,Z2851,(R Z3907 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1225,Z2112,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z505,Z4122,Z505,Z505⟩,Z1435,Z2372,Z3574⟩,⟨Z895,Z1659,(R Z2694 u100 100),Z3787⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),Z2889,(R Z3968 u15 15)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4062 u60 60),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u121 Z1271 121),Z2170,Z3328⟩,⟨⟨Z555,Z4150,Z555,Z555⟩,(R u85 Z1488 85),(R u112 (R Z2483 u80 80) 112),Z3651⟩,⟨Z927,Z1729,Z2765,Z3835⟩,⟨(R u21 Z1081 21),(R u101 Z1938 101),(R u121 Z2937 121),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4011 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1141 21),(R u101 Z1997 101),(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R Z404 u80 80),Z4087,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1340 u122 122),(R (R Z2273 u76 76) u100 100),Z3491⟩,⟨(R Z670 u69 69),(R Z1549 u78 78),(R Z2588 u122 122),Z3712⟩,⟨Z979,Z1785,Z2804,Z3885⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4030,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,Z2064,Z3178⟩,⟨⟨(R u12 Z462 12),(R Z4108 u100 100),(R u12 Z462 12),(R u12 Z462 12)⟩,Z1390,(R u14 Z2336 14),Z3525⟩,⟨Z776,(R Z1603 u127 127),Z2645,Z3767⟩,⟨Z1028,(R (R Z1843 u44 44) u52 52),(R Z2858 u127 127),(R Z3912 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1230,Z2135,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4128,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,(R Z1445 u76 76),(R u63 Z2399 63),Z3579⟩,⟨Z899,(R u37 (R u1 Z1678 1) 37),(R Z2699 u100 100),Z3810⟩,⟨(R u85 Z1064 85),(R u37 Z1908 37),(R Z2909 u128 128),(R Z3973 u15 15)⟩⟩,⟨⟨⟨Z289,(R (R Z4067 u32 32) u100 100),Z289,Z289⟩,Z1288,(R (R Z2191 u44 44) u59 59),Z3337⟩,⟨⟨(R Z559 u76 76),Z4155,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1500,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3656⟩,⟨Z936,Z1737,Z2770,Z3854⟩,⟨(R u85 Z1103 85),Z1957,(R u121 Z2941 121),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3997,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),(R u37 Z1970 37),(R u121 Z3027 121)⟩,⟨⟨Z332,(R Z4073 u32 32),Z332,Z332⟩,(R (R Z1312 u28 28) u58 58),Z2206,Z3401⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z4162 u60 60),(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,Z1518,Z2537,Z3665⟩,⟨Z946,(R Z1759 u100 100),Z2790,Z3874⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4018,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1156 85),Z2011,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z434 65),Z4093,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1363 u28 28) u59 59),Z2299,Z3506⟩,⟨(R u16 (R u14 Z683 14) 16),(R u63 Z1566 63),Z2594,Z3719⟩,⟨Z985,Z1810,(R u63 Z2814 63),(R Z3900 u8 8)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4036,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1213,(R u57 Z2080 57),(R Z3183 u58 58)⟩,⟨⟨(R u12 Z473 12),Z4114,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1422,(R u14 Z2349 14),Z3563⟩,⟨(R u21 (R u1 Z849 1) 21),Z1643,Z2678,Z3776⟩,⟨Z1036,(R u101 Z1891 101),Z2875,(R Z3961 u15 15)⟩⟩,⟨⟨⟨Z151,Z4054,Z151,Z151⟩,(R u57 Z1245 57),(R (R Z2143 u44 44) u58 58),Z3318⟩,⟨⟨(R u12 Z521 12),Z4142,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1470,(R u112 Z2415 112),Z3620⟩,⟨Z906,Z1712,(R u37 (R u21 Z2720 21) 37),Z3827⟩,⟨(R u85 Z1073 85),Z1931,(R u57 Z2925 57),(R (R Z3978 u15 15) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4003,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1112 85),Z1983,(R u121 Z3040 121)⟩,⟨⟨Z343,(R Z4077 u32 32),Z343,Z343⟩,Z1326,Z2220,Z3433⟩,⟨Z657,Z1530,(R (R Z2563 u52 52) u58 58),Z3677⟩,⟨Z959,Z1765,Z2794,Z3878⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4022 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1166 85),(R u112 Z2045 112),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z443 65),(R Z4098 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1367 u59 59),(R u101 Z2313 101),Z3512⟩,⟨(R u14 Z696 14),Z1582,(R (R Z2619 u52 52) u59 59),Z3733⟩,⟨Z992,(R Z1815 u100 100),Z2829,(R Z3904 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4040,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1219,(R u121 Z2100 121),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u14 Z478 14),Z4119,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1429,(R u112 Z2366 112),Z3569⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1656 u80 80) u128 128),Z2686,Z3783⟩,⟨Z1041,(R u101 Z1896 101),(R (R Z2884 u52 52) u64 64),(R Z3965 u15 15)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4059,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1256,(R Z2167 u122 122),Z3323⟩,⟨⟨Z550,Z4146,Z550,Z550⟩,(R u85 Z1482 85),(R u112 Z2462 112),Z3641⟩,⟨Z923,Z1726,(R u101 (R u85 Z2746 85) 101),Z3831⟩,⟨(R u21 Z1078 21),(R u101 Z1935 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4008,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1131 21),(R u101 Z1988 101),Z3098⟩,⟨⟨(R Z401 u80 80),Z4082,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1337 u122 122),Z2252,Z3445⟩,⟨(R (R Z666 u69 69) u78 78),Z1541,Z2579,Z3707⟩,⟨Z970,Z1774,Z2799,Z3882⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4027,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1170 85),(R u112 Z2052 112),(R Z3155 u127 127)⟩,⟨⟨Z455,(R Z4104 u100 100),Z455,Z455⟩,Z1384,Z2325,Z3519⟩,⟨(R Z773 u80 80),Z1591,Z2642,Z3752⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z1839 u44 44) u52 52),(R Z2853 u127 127),(R Z3908 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1226,Z2117,(R u63 Z3227 63)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4125,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1438,(R Z2380 u78 78),Z3575⟩,⟨Z896,(R u37 (R u1 Z1666 1) 37),(R Z2696 u100 100),Z3789⟩,⟨(R u85 Z1060 85),Z1905,Z2897,(R (R Z3969 u15 15) u100 100)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z4063,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,(R u121 Z1274 121),Z2181,Z3331⟩,⟨⟨Z556,(R Z4151 u60 60),Z556,Z556⟩,(R u85 Z1490 85),(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3652⟩,⟨Z929,Z1732,Z2767,Z3837⟩,⟨(R u21 Z1083 21),(R u101 Z1939 101),(R u121 Z2938 121),(R Z3987 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4012 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1142 21),(R u101 Z1998 101),(R Z3102 u122 122)⟩,⟨⟨(R Z405 u80 80),Z4088,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1341,Z2276,Z3495⟩,⟨(R u16 (R u14 Z672 14) 16),(R Z1550 u78 78),(R Z2589 u122 122),Z3713⟩,⟨Z980,Z1788,Z2806,Z3886⟩⟩,⟨⟨⟨Z87,(R Z4031 u60 60),Z87,Z87⟩,Z1189,(R u57 Z2067 57),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u12 Z463 12),(R Z4109 u100 100),(R u12 Z463 12),(R u12 Z463 12)⟩,Z1391,(R u14 Z2339 14),Z3540⟩,⟨Z830,(R Z1605 u127 127),Z2646,Z3769⟩,⟨Z1029,(R (R Z1844 u44 44) u52 52),Z2859,(R Z3913 u8 8)⟩⟩,⟨⟨⟨Z139,(R Z4050 u32 32),Z139,Z139⟩,Z1231,(R (R Z2138 u44 44) u58 58),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z512,Z4129,Z512,Z512⟩,Z1447,(R (R Z2404 u15 15) u48 48),Z3591⟩,⟨Z900,(R u101 (R u65 Z1692 65) 101),Z2700,Z3816⟩,⟨(R u85 Z1065 85),(R u37 Z1910 37),(R Z2910 u128 128),(R Z3974 u15 15)⟩⟩,⟨⟨⟨Z292,(R Z4068 u32 32),Z292,Z292⟩,Z1293,(R (R Z2193 u44 44) u59 59),Z3338⟩,⟨⟨(R Z560 u76 76),(R Z4156 u60 60),(R Z560 u76 76),(R Z560 u76 76)⟩,(R u14 Z1506 14),Z2488,Z3658⟩,⟨Z941,Z1755,Z2771,Z3861⟩,⟨(R u85 Z1104 85),Z1958,(R u121 Z2942 121),(R Z3993 u100 100)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
