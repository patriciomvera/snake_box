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
private def s2692884 : Store4 := (node (node (node (node (node (lf 57349) (lf 34638307581975) (lf 56631426072614) (lf 57349)) (node (lf 14161191059) (lf 125907840311429) (lf 62129722499121) (lf 14161191059)) (node (lf 10773348923201055662084) (lf 16040714383) (lf 139105000063164) (lf 10773348923201055662084)) (node (lf 15906218149) (lf 16846135515) (lf 98967321215016) (lf 15906218149))) (node (node (lf 13221568645) (lf 136901614297269) (lf 136904835915945) (lf 13221568645)) (node (lf 117110136283283) (lf 117661570228358) (lf 811091) (lf 117110136283283)) (node (lf 56628540153895) (lf 6107619411) (lf 3326211) (lf 56628540153895)) (node (lf 16040468655) (lf 139103053766869) (lf 1867876) (lf 16040468655))) (node (node (lf 13355835527) (lf 16845856923) (lf 68726792429613) (lf 13355835527)) (node (lf 12282159239) (lf 6241787981) (lf 16712130775) (lf 12282159239)) (node (lf 1035923583082487942) (lf 50583239688212) (lf 3211583) (lf 1035923583082487942)) (node (lf 132503030833321) (lf 14832836817) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 112161729912964) (lf 4228309039) (lf 62129856897103) (lf 112161729912964)) (node (lf 761917) (lf 5436465223) (lf 1007707) (lf 761917)) (node (lf 1532077) (lf 8191327264458147414166) (lf 3211601) (lf 1532077)) (node (lf 33538661720085) (lf 59380406698020) (lf 33538661720085) (lf 33538661720085)))) (node (node (node (lf 1204357) (lf 34088551759894) (lf 131407143297191) (lf 1204357)) (node (lf 1220629) (lf 1630279) (lf 62129655382064) (lf 1220629)) (node (lf 125905692598437) (lf 7583965261) (lf 7449862207) (lf 125905692598437)) (node (lf 1433647) (lf 16846119067) (lf 138549740404776) (lf 1433647))) (node (node (lf 11074183301) (lf 136351858475176) (lf 136905372803241) (lf 11074183301)) (node (lf 1237015) (lf 5436399625) (lf 2056439) (lf 1237015)) (node (lf 10846928735012546469894) (lf 14698586323) (lf 3227941) (lf 10846928735012546469894)) (node (lf 16040583343) (lf 139103053717709) (lf 2064508) (lf 16040583343))) (node (node (lf 2751537159) (lf 68723570860085) (lf 139104396091621) (lf 2751537159)) (node (lf 1543675913) (lf 7315628109) (lf 16577650871) (lf 1543675913)) (node (lf 26391030841352) (lf 990910679573217428) (lf 3178821) (lf 26391030841352)) (node (lf 1466419) (lf 14899970256) (lf 1466419) (lf 1466419))) (node (node (lf 11745222791) (lf 105015844192430) (lf 7449927759) (lf 11745222791)) (node (lf 122058542629006) (lf 7449731143) (lf 16846119099) (lf 122058542629006)) (node (lf 3288703013) (lf 9076798001593970114710) (lf 3342687) (lf 3288703013)) (node (lf 32988905898004) (lf 130307497435301) (lf 32988905898004) (lf 32988905898004)))) (node (node (node (lf 1409359877) (lf 105015642742935) (lf 9076843046387410583718) (lf 1409359877)) (node (lf 46732801122323) (lf 5839052807) (lf 1085498367919587536) (lf 46732801122323)) (node (lf 125906229502117) (lf 16174948559) (lf 7382745150) (lf 125906229502117)) (node (lf 4228243495) (lf 6241869909) (lf 1490998) (lf 4228243495))) (node (node (lf 2617319431) (lf 4228341811) (lf 1117024664621449384) (lf 2617319431)) (node (lf 5838659591) (lf 5369266184) (lf 2056419) (lf 5838659591)) (node (lf 127005338443943) (lf 981902380739747986) (lf 3309863) (lf 127005338443943)) (node (lf 62125695688745) (lf 1576312102422495310) (lf 138552693194836) (lf 62125695688745))) (node (node (lf 73733) (lf 8389107765) (lf 139104396091565) (lf 73733)) (node (lf 119859250946194) (lf 15906513101) (lf 136905708339384) (lf 119859250946194)) (node (lf 128105521160359) (lf 1761367) (lf 3342663) (lf 128105521160359)) (node (lf 3959873587) (lf 6913040483) (lf 3959873587) (lf 3959873587))) (node (node (lf 936845489046913160) (lf 6778691653) (lf 132507192058031) (lf 936845489046913160)) (node (lf 29140078370853) (lf 4058707078566841466894) (lf 68727664902236) (lf 29140078370853)) (node (lf 7315234853) (lf 16711885013) (lf 3342701) (lf 7315234853)) (node (lf 103915996881045) (lf 1062975421309026468) (lf 103915996881045) (lf 103915996881045)))) (node (node (node (lf 4630814725) (lf 9076626847213796245654) (lf 136904835916005) (lf 4630814725)) (node (lf 3556941829) (lf 12027736550504854511622) (lf 1085497268139327664) (lf 3556941829)) (node (lf 1368103) (lf 1728595) (lf 3227907) (lf 1368103)) (node (lf 7449600047) (lf 8389369941) (lf 126456051843126) (lf 7449600047))) (node (node (lf 4765048839) (lf 16845873339) (lf 62129722662957) (lf 4765048839)) (node (lf 10256777044238822162438) (lf 1794255) (lf 1859763) (lf 10256777044238822162438)) (node (lf 100617059360903) (lf 50583239802948) (lf 3244331) (lf 100617059360903)) (node (lf 11879702697) (lf 1827031) (lf 138552827412566) (lf 11879702697))) (node (node (lf 92368171745412) (lf 103916332548268) (lf 1080994217999302828) (lf 92368171745412)) (node (lf 172045) (lf 15906611405) (lf 2056315) (lf 172045)) (node (lf 8560118005452542083208) (lf 47834259308566) (lf 3260747) (lf 8560118005452542083208)) (node (lf 12148170899) (lf 1876069) (lf 12148170899) (lf 12148170899))) (node (node (lf 1204243) (lf 55531042021381) (lf 131407076245678) (lf 1204243)) (node (lf 55528088969221) (lf 14966972615) (lf 139105067180253) (lf 55528088969221)) (node (lf 12685025453) (lf 6376087635) (lf 3342703) (lf 12685025453)) (node (lf 846776247694688404) (lf 56631493189671) (lf 846776247694688404) (lf 846776247694688404))))) (node (node (node (node (lf 155655) (lf 34088551858214) (lf 60480052314150) (lf 155655)) (node (lf 14161207443) (lf 125908377182341) (lf 62129789829200) (lf 14161207443)) (node (lf 10773348927599370608644) (lf 8781650092566125265038) (lf 139104999932092) (lf 10773348927599370608644)) (node (lf 12684992653) (lf 14967070931) (lf 1376296) (lf 12684992653))) (node (node (lf 10000375941) (lf 136901614297257) (lf 136905372803301) (lf 10000375941)) (node (lf 117110136283269) (lf 126457663250566) (lf 811059) (lf 117110136283269)) (node (lf 56627600613383) (lf 5839151123) (lf 3350935) (lf 56627600613383)) (node (lf 12819226791) (lf 14832804045) (lf 1884262) (lf 12819226791))) (node (node (lf 13355901063) (lf 9224227824150620029082) (lf 13429734148748914294828) (lf 13355901063)) (node (lf 14429642887) (lf 7315529805) (lf 16712130743) (lf 14429642887)) (node (lf 1384489) (lf 117112149942421) (lf 3277119) (lf 1384489)) (node (lf 16174686381) (lf 122060556402896) (lf 16174686381) (lf 16174686381))) (node (node (lf 1171591) (lf 1432179320012849198) (lf 62129856897071) (lf 1171591)) (node (lf 10403111055) (lf 6376005711) (lf 1007675) (lf 10403111055)) (node (lf 1532079) (lf 9076798002144061571222) (lf 3211615) (lf 1532079)) (node (lf 32988906012708) (lf 55531914428452) (lf 32988906012708) (lf 32988906012708)))) (node (node (node (lf 1204359) (lf 105015777091751) (lf 9076870068535266394310) (lf 1204359)) (node (lf 172051) (lf 5839118407) (lf 132507192107217) (lf 172051)) (node (lf 99517145063557) (lf 1513271052884099148) (lf 8188182622) (lf 99517145063557)) (node (lf 3288719399) (lf 9224371956933029675162) (lf 100067638165556) (lf 3288719399))) (node (node (lf 13221666949) (lf 136351858458792) (lf 1080992019110461608) (lf 13221666949)) (node (lf 3691175955) (lf 5369282628) (lf 2023651) (lf 3691175955)) (node (lf 10847144907794660253702) (lf 14295916691) (lf 3162407) (lf 10847144907794660253702)) (node (lf 16040452239) (lf 1826911) (lf 126458065109076) (lf 16040452239))) (node (node (lf 73735) (lf 8389107771) (lf 132507057823949) (lf 73735)) (node (lf 172041) (lf 3984911095072614285324) (lf 2039929) (lf 172041)) (node (lf 26391030824968) (lf 972894631594852500) (lf 3227973) (lf 26391030824968)) (node (lf 3691421747) (lf 14899937488) (lf 3691421747) (lf 3691421747))) (node (node (lf 13892968591) (lf 1613893) (lf 7449927727) (lf 13892968591)) (node (lf 122058542596238) (lf 5302181903) (lf 138555311210682) (lf 122058542596238)) (node (lf 4094042157) (lf 14564384981) (lf 3309923) (lf 4094042157)) (node (lf 103916265447589) (lf 1062977070778040516) (lf 103916265447589) (lf 103916265447589)))) (node (node (node (lf 4630585349) (lf 7010591510958326464662) (lf 9076870068535266164902) (lf 4630585349)) (node (lf 172037) (lf 6912794631) (lf 1085498367919587504) (lf 172037)) (node (lf 125906229436549) (lf 16174948557) (lf 3162371) (lf 125906229436549)) (node (lf 3154436111) (lf 8389369947) (lf 116560447045686) (lf 3154436111))) (node (node (lf 4764803079) (lf 4501284810151336230938) (lf 1941613) (lf 4764803079)) (node (lf 5838921751) (lf 181425459019852) (lf 2056403) (lf 5838921751)) (node (lf 100616656707719) (lf 1744981) (lf 3326247) (lf 100616656707719)) (node (lf 62125695672361) (lf 14967070935) (lf 126458199326806) (lf 62125695672361))) (node (node (lf 335881) (lf 8389107757) (lf 139104127590605) (lf 335881)) (node (lf 221205) (lf 14832738501) (lf 136905708208312) (lf 221205)) (node (lf 6789194545579406164104) (lf 52232641372183) (lf 3162443) (lf 6789194545579406164104)) (node (lf 3691405331) (lf 194620404039779) (lf 3691405331) (lf 3691405331))) (node (node (lf 114361021612172) (lf 5704818693) (lf 132507191861423) (lf 114361021612172)) (node (lf 55528357437477) (lf 14027448519) (lf 68727664902204) (lf 55528357437477)) (node (lf 7315365933) (lf 136354006221012) (lf 3244399) (lf 7315365933)) (node (lf 846777897163571364) (lf 1062977070777794724) (lf 846777897163571364) (lf 846777897163571364)))) (node (node (node (lf 9463472261) (lf 9076653869361651826838) (lf 128108608659625) (lf 9463472261)) (node (lf 5704425477) (lf 127008023109831) (lf 1007715) (lf 5704425477)) (node (lf 30239724216359) (lf 5839167571) (lf 3252619) (lf 30239724216359)) (node (lf 4058562945784431820814) (lf 8389369933) (lf 138550679928886) (lf 4058562945784431820814))) (node (node (lf 10134560903) (lf 12819325083) (lf 68727060930637) (lf 10134560903)) (node (lf 12282159251) (lf 14631420108) (lf 1728691) (lf 12282159251)) (node (lf 127005875364007) (lf 50583239802900) (lf 3309867) (lf 127005875364007)) (node (lf 132503030849705) (lf 1827023) (lf 136354743648356) (lf 132503030849705))) (node (node (lf 1155085) (lf 138551150198956) (lf 1135039063399170220) (lf 1155085)) (node (lf 499733) (lf 15906480269) (lf 1024123) (lf 499733)) (node (lf 8560118009301034123400) (lf 51682885550102) (lf 3293515) (lf 8560118009301034123400)) (node (lf 12550856883) (lf 59930162520133) (lf 12550856883) (lf 12550856883))) (node (node (lf 3025491222364862709779) (lf 11953940565911115702276) (lf 1974385) (lf 3025491222364862709779)) (node (lf 55528894341157) (lf 16040714439) (lf 139105067180221) (lf 55528894341157)) (node (lf 15906250925) (lf 8255168603) (lf 3252619) (lf 15906250925)) (node (lf 846777897163456660) (lf 61029808136231) (lf 846777897163456660) (lf 846777897163456660))))) (node (node (node (node (lf 141838207991812) (lf 34088551858198) (lf 131407277777063) (lf 141838207991812)) (node (lf 14161240211) (lf 116561924366468) (lf 62129789829168) (lf 14161240211)) (node (lf 99517413531813) (lf 1712209) (lf 1139548160517701820) (lf 99517413531813)) (node (lf 15906349229) (lf 16846151899) (lf 131952670539816) (lf 15906349229))) (node (node (lf 11074117765) (lf 136901614280873) (lf 132506789388457) (lf 11074117765)) (node (lf 98966046916740) (lf 5436399685) (lf 679987) (lf 98966046916740)) (node (lf 56628540203047) (lf 6107586579) (lf 3277079) (lf 56628540203047)) (node (lf 11745419407) (lf 16980353237) (lf 1966192) (lf 11745419407))) (node (node (lf 13356032135) (lf 1548349) (lf 13429788193594314162220) (lf 13356032135)) (node (lf 14429905047) (lf 6241755205) (lf 16577781975) (lf 14429905047)) (node (lf 22542605918217) (lf 121510599237829) (lf 3309887) (lf 22542605918217)) (node (lf 16174686377) (lf 122060556402896) (lf 16174686377) (lf 16174686377))) (node (node (lf 1433743) (lf 12819325111) (lf 7584211023) (lf 1433743)) (node (lf 122056126677134) (lf 7449747535) (lf 16980599003) (lf 122056126677134)) (node (lf 12483674284) (lf 9076770979996205891734) (lf 3293535) (lf 12483674284)) (node (lf 32988906012692) (lf 59380406452260) (lf 32988906012692) (lf 32988906012692)))) (node (node (node (lf 9798992004) (lf 105015777091735) (lf 9076870068535266394278) (lf 9798992004)) (node (lf 3556941843) (lf 6912860231) (lf 132507191877809) (lf 3556941843)) (node (lf 125906229469349) (lf 16174948559) (lf 8188182590) (lf 125906229469349)) (node (lf 4228259887) (lf 1810525) (lf 1474612) (lf 4228259887))) (node (node (lf 13221798021) (lf 1531963) (lf 1117020816129425576) (lf 13221798021)) (node (lf 5838659603) (lf 4698177544) (lf 2023635) (lf 5838659603)) (node (lf 10847144912193109417990) (lf 14698602707) (lf 3211559) (lf 10847144912193109417990)) (node (lf 8781505959783715618958) (lf 6376087639) (lf 131955623329876) (lf 8781505959783715618958))) (node (node (lf 2751537159) (lf 4094074925) (lf 132507057823917) (lf 2751537159)) (node (lf 1476558856) (lf 14027432133) (lf 136905775325369) (lf 1476558856)) (node (lf 101716705222823) (lf 990909030104334484) (lf 3293509) (lf 101716705222823)) (node (lf 3959857203) (lf 14765719760) (lf 3959857203) (lf 3959857203))) (node (node (lf 96766553849992) (lf 5704884293) (lf 13503521126143398363182) (lf 96766553849992)) (node (lf 999903581216882830) (lf 7449862223) (lf 2072701) (lf 999903581216882830)) (node (lf 7315267629) (lf 136903762043093) (lf 3178861) (lf 7315267629)) (node (lf 103916265447573) (lf 1062977070778040484) (lf 103916265447573) (lf 103916265447573)))) (node (node (node (lf 2483200005) (lf 9076653869361651925158) (lf 9076870067985174806694) (lf 2483200005)) (node (lf 434197) (lf 56630687948871) (lf 1085498367919390896) (lf 434197)) (node (lf 810742502202318980) (lf 1712333) (lf 3187075) (lf 810742502202318980)) (node (lf 7449468967) (lf 68725718556749) (lf 117659958689846) (lf 7449468967))) (node (node (lf 2617434119) (lf 12819341499) (lf 68727060930661) (lf 2617434119)) (node (lf 47832446984211) (lf 1695949) (lf 2056371) (lf 47832446984211)) (node (lf 127005875314855) (lf 51132995624981) (lf 3162411) (lf 127005875314855)) (node (lf 1369121227842879528) (lf 1827035) (lf 131955757547606) (lf 1369121227842879528))) (node (node (lf 11342520455) (lf 139100906021045) (lf 139104127590573) (lf 11342520455)) (node (lf 499739) (lf 15906480325) (lf 1121531562716496056) (lf 499739)) (node (lf 8560118009301034123428) (lf 51682885648454) (lf 3195211) (lf 8560118009301034123428)) (node (lf 12282405043) (lf 15504023779) (lf 12282405043) (lf 12282405043))) (node (node (lf 114361021612168) (lf 6778560517) (lf 131407143362735) (lf 114361021612168)) (node (lf 29139809902597) (lf 14966989007) (lf 68727664771132) (lf 29139809902597)) (node (lf 3984766962290204639244) (lf 1794139) (lf 3285391) (lf 3984766962290204639244)) (node (lf 846777897163571348) (lf 1892455) (lf 846777897163571348) (lf 846777897163571348)))) (node (node (node (lf 10000343173) (lf 9076653868811560468630) (lf 136905372803303) (lf 10000343173)) (node (lf 5704687637) (lf 127007486173319) (lf 1007699) (lf 5704687637)) (node (lf 56628003282983) (lf 6107603027) (lf 3260675) (lf 56628003282983)) (node (lf 12819243183) (lf 14832853205) (lf 1736788) (lf 12819243183))) (node (node (lf 11208302727) (lf 16845889723) (lf 68727060930605) (lf 11208302727)) (node (lf 14429642899) (lf 1679437) (lf 1126035161941164210) (lf 14429642899)) (node (lf 127005875298439) (lf 46734747664404) (lf 3326251) (lf 127005875298439)) (node (lf 16174686383) (lf 14967070935) (lf 131956831289446) (lf 16174686383))) (node (node (lf 11610988677) (lf 1564735) (lf 1957999) (lf 11610988677)) (node (lf 761877) (lf 8707854109071898083468) (lf 8389615707) (lf 761877)) (node (lf 163831125229612) (lf 118211661586583) (lf 3342667) (lf 163831125229612)) (node (lf 12282388627) (lf 55531981545509) (lf 12282388627) (lf 12282388627))) (node (node (lf 10134659219) (lf 125908377247941) (lf 62129856946257) (lf 10134659219)) (node (lf 55528894275589) (lf 13893165199) (lf 139104127525053) (lf 55528894275589)) (node (lf 12684992677) (lf 4501428942933745877018) (lf 3187075) (lf 12684992677)) (node (lf 1499191) (lf 60480052543558) (lf 1499191) (lf 1499191))))) (node (node (node (node (lf 1106053) (lf 30239925518358) (lf 128108608413863) (lf 1106053)) (node (lf 7748434236364146507923) (lf 125358017388676) (lf 62129789599792) (lf 7748434236364146507923)) (node (lf 95119098552453) (lf 7583965263) (lf 139104060407996) (lf 95119098552453)) (node (lf 15906218125) (lf 14698569883) (lf 136350717116456) (lf 15906218125))) (node (node (lf 13221601413) (lf 101717040857256) (lf 136904835899561) (lf 13221601413)) (node (lf 116558232961156) (lf 4765294601) (lf 67076786634802) (lf 116558232961156)) (node (lf 56628540137479) (lf 14430150867) (lf 3178789) (lf 56628540137479)) (node (lf 16040452263) (lf 16980353229) (lf 2031736) (lf 16040452263))) (node (node (lf 1122313) (lf 4094124085) (lf 13429788191944442740780) (lf 1122313)) (node (lf 118209782145159) (lf 7315497029) (lf 16577781943) (lf 118209782145159)) (node (lf 22542538801160) (lf 990910679573217476) (lf 3350935) (lf 22542538801160)) (node (lf 1080961229026328744) (lf 14899970264) (lf 1080961229026328744) (lf 1080961229026328744))) (node (node (lf 1695887) (lf 12819292335) (lf 7584210991) (lf 1695887)) (node (lf 122058542629014) (lf 6375989319) (lf 16980598971) (lf 122058542629014)) (node (lf 1417261) (lf 9076798002144061472918) (lf 3318163) (lf 1417261)) (node (lf 29140413874196) (lf 130307766132933) (lf 29140413874196) (lf 29140413874196)))) (node (node (node (lf 1089541) (lf 101717107859607) (lf 8781695141208057757862) (lf 1089541)) (node (lf 5704425491) (lf 6912925767) (lf 132507057856721) (lf 5704425491)) (node (lf 125905424130181) (lf 1712335) (lf 8188051518) (lf 125905424130181)) (node (lf 7449485359) (lf 68725718605909) (lf 136351522422836) (lf 7449485359))) (node (node (lf 1105927) (lf 4228358203) (lf 1117024664621465768) (lf 1105927)) (node (lf 3691175943) (lf 5369282568) (lf 2023603) (lf 3691175943)) (node (lf 100617059377319) (lf 14430134419) (lf 3227943) (lf 100617059377319)) (node (lf 1450033) (lf 6376054863) (lf 136353669906516) (lf 1450033))) (node (node (lf 2751537157) (lf 68723570810925) (lf 139104396091597) (lf 2751537157)) (node (lf 14698373275) (lf 14832771277) (lf 136905708339416) (lf 14698373275)) (node (lf 101716168335497) (lf 990910679573102740) (lf 3211591) (lf 101716168335497)) (node (lf 3557187603) (lf 1859683) (lf 3557187603) (lf 3557187603))) (node (node (lf 114358739894408) (lf 6778626117) (lf 132507192058063) (lf 114358739894408)) (node (lf 1351717) (lf 7449731087) (lf 68727732019293) (lf 1351717)) (node (lf 4094009381) (lf 16711885015) (lf 3309933) (lf 4094009381)) (node (lf 101716973625493) (lf 1044961022799544484) (lf 101716973625493) (lf 101716973625493)))) (node (node (node (lf 4630683653) (lf 9076653869361651925142) (lf 132506789404901) (lf 4630683653)) (node (lf 696341) (lf 56630687883271) (lf 1085498367650955440) (lf 696341)) (node (lf 1026915284316102788) (lf 1974481) (lf 3195139) (lf 1026915284316102788)) (node (lf 4228243471) (lf 6241820749) (lf 125356540198966) (lf 4228243471))) (node (node (lf 4764917767) (lf 12685107355) (lf 62129722662989) (lf 4764917767)) (node (lf 47832446984199) (lf 1794253) (lf 1859795) (lf 47832446984199)) (node (lf 127004935774343) (lf 51132995510293) (lf 3195179) (lf 127004935774343)) (node (lf 1369155862660497452) (lf 14967038159) (lf 136353804124246) (lf 1369155862660497452))) (node (node (lf 11342520453) (lf 139100905971885) (lf 130307497500845) (lf 11342520453)) (node (lf 761883) (lf 13758931085) (lf 136904768684216) (lf 761883)) (node (lf 8560081976655523119240) (lf 51682885648406) (lf 3244363) (lf 8560081976655523119240)) (node (lf 12550840499) (lf 15436906723) (lf 12550840499) (lf 12550840499))) (node (node (lf 114361021595784) (lf 46734412128261) (lf 131957436039342) (lf 114361021595784)) (node (lf 55528894308389) (lf 16040730831) (lf 563017030879117372) (lf 55528894308389)) (node (lf 11879686309) (lf 6376104027) (lf 3309935) (lf 11879686309)) (node (lf 828761849185206420) (lf 61029808365639) (lf 828761849185206420) (lf 828761849185206420)))) (node (node (node (lf 11074084997) (lf 101717107974313) (lf 132506789404841) (lf 11074084997)) (node (lf 5704687637) (lf 127008023044231) (lf 1007667) (lf 5704687637)) (node (lf 30239321546759) (lf 5704933395) (lf 3293443) (lf 30239321546759)) (node (lf 11879702671) (lf 16980353243) (lf 1753174) (lf 11879702671))) (node (node (lf 13355786375) (lf 12550824091) (lf 68726792429645) (lf 13355786375)) (node (lf 118209782145171) (lf 5436448837) (lf 16712130791) (lf 118209782145171)) (node (lf 819750800968704134) (lf 414377900465750036) (lf 3178801) (lf 819750800968704134)) (node (lf 11879686313) (lf 14967038159) (lf 138554572243056) (lf 11879686313))) (node (node (lf 13758734477) (lf 4228341815) (lf 7584211047) (lf 13758734477)) (node (lf 499725) (lf 1695823) (lf 8389615675) (lf 499725)) (node (lf 1433773) (lf 9076798002144061571270) (lf 3178833) (lf 1433773)) (node (lf 1482805) (lf 59380406698052) (lf 1482805) (lf 1482805))) (node (node (lf 10403094675) (lf 117111747289221) (lf 62129856946225) (lf 10403094675)) (node (lf 10773132750418941878276) (lf 16040845519) (lf 139105000063196) (lf 10773132750418941878276)) (node (lf 11611185293) (lf 14832853203) (lf 3219847) (lf 11611185293)) (node (lf 34638307680295) (lf 60480052543526) (lf 34638307680295) (lf 34638307680295))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x86a2e0c28f06a9 0x85a109c213095e 0x136c287421b83aa 0x171618d83568b87) (w 0x7922e3c49d0a1d 0x172e0e585c9813a 0x574130811b0405 0x146c29385390202)) (q (w 0x1428985190a2a 0x12bc25c840c8b9b 0x112401582868b9f 0x139427f83470692) (w 0x12941ab45d18652 0x13fc25983488ba7 0x175e18d833a8bab 0xd861b084ad06cd))) (q (q (w 0x13fa1b3c09503c9 0x15fc2aa45d98952 0x169c21385a08bb7 0x136c28545dd8b06) (w 0x17861dc83628bbf 0xd542f1c49d0a15 0x179e18d833c8bcb 0x79a2f4c4db0a19)) (q (w 0x64c10145eb8396 0x11242834193832e 0x14ec2b3855a832f 0x134a2f6c15d0566) (w 0x130c26945ef8982 0xbac17785e48be3 0x574291853c85d7 0x14f625183e285df)))) (q (q (q (w 0x84a2f2c45f0a21 0x10cc28345f3825e 0x12b425d82188beb 0x17e61d383c28bef) (w 0x5722fdc4a50679 0x70424c453b8a76 0x132410c45fd88a2 0x180626d84f48bff)) (q (w 0x12f2301c4db09e5 0x12940f244e989d2 0x181e2bd85188c0b 0x116a304c0050a72) (w 0x182e1f583ef0302 0x183612a825702c9 0xacc00286070aad 0x183e0ea81f68c0f))) (q (q (w 0x80a308c4a30405 0x8ec13446138396 0x1482072c0eb01ca 0x764043423b8a46) (w 0xce425083de84d3 0x9940be81648a43 0x75410d81f703ea 0x18560ed84bc8a47)) (q (w 0x13c230bc1db02c9 0x139425e461989b6 0x187604f833a8c37 0x168230fc0f707c9) (w 0x14c157462184e2 0x146c28c80048c47 0x79c252833a8a33 0x189613882ac8a37))))) (q (q (q (q (w 0xab2274c32d09d1 0x9c42cb462780a6 0x18ae16384f08c53 0x185e09d8617042d) (w 0xd022c5c09d0b15 0x2241a0462d812e 0x18c60ea81f28c5f 0x1432098c13102c9)) (q (w 0x2742f5463384ba 0x1826304815c8c6b 0x183a31bc43309e1 0x14e40ae46398442) (w 0xcec24e84f08a73 0x18f624d83de8c77 0xaaa2abc5570565 0xa40fa463f84e2))) (q (q (w 0x16600f80588c83 0x79a321c17d03e9 0x8843184645813a 0x192622a83ec8c8f) (w 0x144e28a85130009 0x81a28ac0a906b5 0x1294103464b8396 0xa0c1f7464d86b2)) (q (w 0x61411c825a8c9f 0x194e07b81468ca3 0x19560f2849f09e9 0x12f2329c0530ca5) (w 0x160a32bc32b03ba 0x196e2c88659826a 0x13c227bc4db09ed 0xc9c1b1465d886a)))) (q (q (q (w 0x90411f84bc8cbf 0x10f412784f2847f 0xacc2ed85628483 0x19860be825a8bb7) (w 0x198e0af816304b5 0xfb2332c22109a1 0xc9c1a546678866 0x9441cc84f48cd3)) (q (w 0x79c25183e08cd7 0x19be1cc85d68cdb 0x14c0a44671813e 0xd6425083fc8ce7) (w 0x19be04b866e8ceb 0xcea2f7c36f0bdd 0x117c28546778732 0x19ee1b884d28cf3))) (q (q (w 0x19f625f841d09a1 0x191a33fc3b706bd 0xd7a320c1d50c82 0x13c2323c32d0766) (w 0x19da340c3df0936 0x188419e4683812e 0x10c02282188d0b 0x1a2617d84768d0f)) (q (w 0x1a2e234846b0bd9 0x92c346c3990c01 0x1a461ea840c8d1f 0x1a4e1e8845f07fd) (w 0x121234ac45f07f9 0xc341e5469788be 0x1a6e1dc83ca8d33 0x198234ec43509e5)))))) (q (q (q (q (q (w 0x19860fb81f5046a 0x85234fc0650359 0xa3c1ad46a18276 0x197e1b5865e8d47) (w 0x1042352c4490a01 0x9ac15846a7807e 0x8ee11d80048d53 0xf5420b84c50821)) (q (w 0x1ab609e82188d57 0x7da357c28f0805 0x69c10a46b18226 0x86c0d182188d67) (w 0x139c0b281a383aa 0xf441ff46b58952 0x86e263821a8d6f 0x12f2321c64303ed))) (q (q (w 0xf4420046b98472 0x71a35ec28f0d77 0x68c29146bf82ee 0x1b060c085068a47) (w 0x29a361c2450d19 0xd22362c00b000e 0xf9c27f46c7874a 0x13fc25883f08d93)) (q (w 0x940bf81168d97 0x1996261866482ff 0x1902328c4fb0ca1 0x131c30b46418442) (w 0xbae1d782ea8c2f 0x1228fc51f0009 0x147400245178a2e 0x147629a815c800b)))) (q (q (q (w 0xaca0aec53702b9 0x155415945358aa6 0x154e2ac82b28a6f 0xaca2aac55b0565) (w 0x15ac1e942b38aba 0x14ae2be852a87a7 0x14d228ec57d0a39 0x15fc28b45358afa)) (q (w 0x5762bf815c8a2f 0x14a229bc57f0a6d 0x15ec29745298af6 0x152e2bd854a8a5f) (w 0x154a002c5750009 0x159c2a645538aea 0x15662b385648a9b 0x155228fc5670a3d))) (q (q (w 0x151c29945558ace 0x151e30b82128a67 0x19b22adc2b70ba1 0x14f40f1455d81ee) (w 0x734304456581ee 0x79407a8567839e 0x7c08b456b83d2 0x104200fc1f70c86)) (q (w 0x15ee09a8575898e 0x15f622c81850a05 0xd241a782d50966 0x7922bfc3a50baa) (w 0xa4428c45d18396 0x185e1ab835b0646 0x754336c10b03ed 0x15f62be84fe8d9b))))) (q (q (q (q (w 0x78a367c30d0785 0x9ac1a641e381ee 0x1a7424f81e28da3 0x105422e850c8da7) (w 0x7ca36ac4b109b2 0xc7430346d78052 0x17ec0f246d9863e 0x47409186088bf7)) (q (w 0xa40c081168c13 0x140c25a81f303ea 0x2ac28c41f38a0e 0x117c09083fe8db7) (w 0x1429246dd87a2 0x15bc22340058172 0xc7419d40b98aaa 0x1b7e0e982048a4b))) (q (q (w 0x129410246e18156 0x1b9622e84868dc7 0x140a1edc3db094d 0xb5c03046e789ce) (w 0x1bae05183488dd3 0x80a34ac3d10d29 0x9c415846ed893e 0xe3419d46ef80a6)) (q (w 0x1b6e05786da8de3 0x1a72379c43507bd 0x137c27a46f589b6 0x10f430c46f78496) (w 0x1bee21a86188df3 0x2f605e80c30019 0x1bf60c6818f0a19 0x1bfe0c6818f0a21)))) (q (q (q (w 0x7ec0fc81d50451 0x14d42b6844483f7 0x62c37686fc8453 0x147429f4445831a) (w 0x157a0dbc1b70ddb 0x97c101455f8a6a 0x99c34f470183a2 0x10fc15f86808d3f)) (q (w 0x1c0e01b84008d03 0x1c0a382c3d107c1 0xf441ef4703806a 0x1c2630681f88e0f) (w 0x140a114c2c90451 0x143a385c1f9096a 0xc9c1a6470d89c6 0x1c4631e84f28e1f))) (q (q (w 0x52a389c02d0019 0x81a027c0f9009e 0x9742874145828a 0x1c5e062821c8e2b) (w 0x148615f82c30a41 0x14322b9c57308d9 0xc44039471989c6 0x1174319471b80ce)) (q (w 0x15542b784428e3b 0x15be2bc846c8887 0x15e6238813b0819 0xce238fc2450c01) (w 0x4840a34339863a 0x1c8e22e850a8e43 0xd241a582d3050d 0x14021a5c0090142))))))) (q (q (q (q (q (q (w 0x190408b472589ce 0xd22320c2210c62 0xaea393c32706da 0xef61de83bf877e) (w 0x7d2394c0a10019 0xe0427546d78dae 0x1cb6197800c8e57 0x11da350c2670d41)) (q (w 0xb54143472f85ee 0x1b6c09382068e63 0x1cce29d85390a3e 0x1cd617282e107f9) (w 0x15602a80570019 0x18239bc23d09d5 0x6e03980750036 0xd3a030c0a90425))) (q (q (w 0x112427f4739874a 0x1ab626386ac8e77 0x1a9a19fc4a1067d 0x10cc1ef46a7807a) (w 0xd8c17c82a28e7b 0x118414683fc8e7f 0x7dc32181168e83 0x190e194834c822f)) (q (w 0x1d0e226811107d9 0x13423a2c3d507d9 0xf541f547478846 0x6a435947498832) (w 0x1d2e19383648d67 0x18b2394c0a30e51 0x1194285462d84e2 0x2b4058823a8e9b)))) (q (q (q (w 0x155c15986170e9f 0xbae17582f08ea3 0x1d1a178c4650516 0x155a2ecc4490bb2) (w 0x9c41f147478a52 0x96012806c8ea7 0x18b23aac3a50a0d 0x31c3a547578732)) (q (w 0xddc1bc833a8eb3 0x1d6e059835886f3 0x1d761a3802b0691 0xf2204fc09f0bcd) (w 0xfa41a645e7862e 0x1d8618783ca8ebf 0xbe61b182f906c9 0x133a1b2c36f0bc1))) (q (q (w 0xdc436345e1897e 0xd9626083648ec7 0x1d9625f841d099d 0xd8a3b3c4190bc1) (w 0x133a3b4c35f0086 0x133a3b5c4c106de 0x30c1b4476d8982 0x1dbe22483ec8187)) (q (w 0x2923b8c1eb07d9 0x133a3b9c0070016 0x175439c84ad07ce 0x1dd624f82048e73) (w 0x1dde25484b30ed1 0x1c923bcc45f0bd1 0x61c22d47258892 0x1dee1ea83ee830f))))) (q (q (q (q (w 0x1df61a384b309fd 0x116a3bfc2cd05a2 0x108426a4781830a 0x19ae26d866a8f07) (w 0xfca3c2c1cb06cd 0x11cc249478781de 0x1e2e151835e8f13 0x18023c6c32d06c5)) (q (w 0x4d40ac478f84a2 0x1e4e18283c88f23 0x132410e47958756 0x1e661d283468f2f) (w 0x14123cdc1350431 0x87c0fa479d871a 0x87c086860e8f3f 0x1e8e2e982068f43))) (q (q (w 0xd841b1829f0e59 0x68423b472d898a 0x1e9e26382148f4b 0x1ea616483770565) (w 0x17b230ac4c70c29 0x133a3d5c25f04c2 0xb408a47ad86e2 0x5f61f5817d0f5f)) (q (w 0x65c27f84b107da 0x65409447b18892 0x15ea200c3fd0802 0xb1415547b387aa) (w 0x1ed621d830909e2 0x1ede19580a104d1 0x1ee605985d30409 0x13fc0c2823502c9)))) (q (q (q (w 0x740a947bb8a06 0x159c0f247bd8052 0x41c0df81568acf 0x115c1f8405780ae) (w 0x1ece20d87b2837f 0x19b23dfc38d0c01 0x4ec348466d8146 0x1f0621983e08d23)) (q (w 0x19222f1c5e306ad 0x91428247c38222 0xb1e16382aa8f8b 0xa823e3c2d50509) (w 0x15ec20687c985f6 0x1f3612285f48f97 0x1a423e7c2f50799 0xb41424691898e))) (q (q (w 0x113c18984988fa3 0xc9c1b586c68933 0x61e16d81868fa7 0x1a82366c21f0d99) (w 0xb3c3bf46a1898e 0x1d6626487588eff 0x1b522adc3a10ab5 0xebc17846d58952)) (q (w 0x103c255841285e3 0xd2e195834a881f 0x1ec2209c2c10a41 0xb0434045218846) (w 0xbc618382f08d03 0x1d7a3d8c0f70bd5 0x140c283870b0966 0x1d7e06285908e17)))))) (q (q (q (q (q (w 0x13423eac0fd03cd 0x12f2268c4c30446 0xe9c15d43d787ae 0x1f6616a85068faf) (w 0x3322f8c2210be1 0x1f7605987db80a6 0xd623efc2d30fa1 0x1f861478323015a)) (q (w 0xffa3f1c42909a1 0x18460c7818d0c22 0xf443f2c28f07f9 0x1fa618c86d08fcf) (w 0x1cba3f5c0b30199 0x95c283472f8342 0x128419d47ed88a2 0x2d40e982068fdf))) (q (q (w 0x1f3e3e783c68fe3 0x1fce0c58195090d 0x1e623a6c49d0e99 0x7543cf47f586d6) (w 0xec01f83608f3f 0x13841d6850a807f 0x1fe63ba850c8fef 0x172213bc2770679)) (q (w 0xc3c15d45c9839a 0x14c409547fb862a 0x106c20647fd8a3e 0x5923ffc3d5026a) (w 0x12d42738219025e 0xb4c3ec48018952 0x200e07b81e68fb3 0x342402c4b509fd)))) (q (q (q (w 0x120a068c085070e 0x201e232850b05c6 0x20260af816304b1 0x1042405c21f0c61) (w 0x20362628137053e 0x1e6a407c26d0c0d 0x87c336479b898e 0x2046051834c8cdb)) (q (w 0xa82409c39909e1 0x2cc102481586de 0x131c3ff48178396 0x30e14f80c29033) (w 0x17b240dc09d0199 0x484325481d887a 0x20860908148903f 0x1aa2411c289081d))) (q (q (w 0xa2428a46a980a6 0x14562638415043a 0x1ebe1f687af07d5 0x1b8e05986e30eb5) (w 0x1d723fac3270fe9 0x572412c3a5064e 0x852413c52d02de 0x5407f482983aa)) (q (w 0x5bc0b983e081ff 0x7340e7860887c3 0x14a629485388c13 0x182415c0530295) (w 0x118c2f6406184ba 0x100428f8530905b 0x14c607781e88803 0x1a52417c2510da5))))) (q (q (q (q (w 0x10dc2f64831851e 0x10415148338872 0x20d6138833c8083 0x17ea380c701036d) (w 0xf1241bc09d04e2 0x20ee1dc883986d6 0xa3c19083ad06a9 0x157e2af830a907b)) (q (w 0xf8a41fc08f0199 0x1aea13cc0f904f2 0x17ea35dc123052e 0x119424345fb813a) (w 0x14c158484185c6 0x21160c881489087 0x211e29c811f0a31 0x212627084e30bd9))) (q (q (w 0x212e26e837709e1 0x17b2426c2450a0d 0x10c150484f82d6 0x214e26d867890a3) (w 0x121c42ac16d0905 0xcc018864c90af 0x57429648598166 0x13c4160848290b7)) (q (w 0xb9c155485d8876 0x216c095485f85c6 0x218608c820890b7 0x332431c49b07fd) (w 0xce2432c0490162 0xba42ef433986ee 0x62c096486785ce 0x332096c1470296)))) (q (q (q (w 0x137c27940498092 0x188c17182b289bf 0x332434c3530e9e 0x21b61ac886b854e) (w 0x7a2437c31b067a 0xe443a8487181c2 0xb14439c3550516 0x25c18d833b067a)) (q (w 0x26c139833c90eb 0x21d618d887510ef 0xb141bc886910d9 0x21d418d833b067a) (w 0xc6c43b4869812e 0x21c2434c58310d2 0x181a436c74f0032 0x1042438c2730516))) (q (q (w 0x1c5410b4875827a 0x52a43cc4a909b2 0x4b2008c011002a 0x97c38640158a5a) (w 0x72c07885cc8e1b 0x8bc287487b81ee 0x6c429c487d89c6 0xb24223487f8366)) (q (w 0xe541c785569103 0x163438485a89107 0x91429886ca8e13 0x21c2298c449032e) (w 0x7a2438c26d0522 0xab2078c0f1049a 0xfaa442c291009a 0x105c1f548878962)))))))) (q (q (q (q (q (q (q (w 0x1b7e05a86de9113 0x40a444c3d51111 0x304109488b82e2 0xf6e27783da911b) (w 0x1dea277c21f10d1 0xa441ac477b8836 0x22461e883e2911f 0x1dea05bc0b7111d)) (q (w 0x194036477b821a 0x6ec0e0816480db 0x224e059886e911f 0x202a44ac7b30b45) (w 0x9940b24897821a 0x13bc2c8426584ce 0x2cc2e244ef8b1a 0x226e18282b09133))) (q (q (w 0x4aa3cdc1d50f35 0x1fc436f889d8322 0x227e05d800c8fe3 0x4bc13382130182) (w 0x1e7e366879f0c1a 0x39a450c1331119 0x2284006807d00fe 0x202c36b810504ca)) (q (w 0x6e43de48a383aa 0x4bc109807d014e 0x228c12b860d04ca 0x16a444985910f3e) (w 0xeac4348333012e 0x224a053c58d0cde 0x29e05384ef012e 0xf6c25383f707a5)))) (q (q (q (w 0x142c43e84df0462 0x664131423189b6 0x142c17485550a8a 0x21c21edc31b06aa) (w 0x155411883db016a 0xcf41aa850b05d2 0x175c2e28395071e 0x2d618d84db0b86)) (q (w 0x4bc03f824302c9 0x20044508213001a 0x202c36b810504ca 0x17ca03fc79f03aa) (w 0x1fc12b860d04ca 0x2d42d485c50152 0x22642778591012e 0x1fe2c680a710d2))) (q (q (w 0x8ea053c273101d 0x143205ac08f0136 0x6740a9423188ce 0x1a243ff43db8c1a) (w 0x1fa1fbc4c70f66 0xc341e4409f813e 0x13be233848489bf 0xcdc03f886d10dd)) (q (w 0xebc1d682c50566 0x25c2eb4337813e 0x11244434337866e 0x21ca2a2c73b084a) (w 0x171618d82c504e6 0x5760ae854104c5 0x27e04f83370b89 0xaaa19bc16f0201))))) (q (q (q (q (w 0x27c30e42c18582 0x103203fc07f0636 0x7c41ed409f8d12 0xf6e21084d08637) (w 0x10322a0c1090c91 0xb4c14245c588e2 0x175e31e865c85a7 0x17ce1f787c707d9)) (q (w 0x204a30ec6290679 0x1bf4277463d89b6 0x14423387fc8c93 0x12fc3c1465d8a1a) (w 0xfb401587c68cdf 0x4941ff478387de 0x10ec40e446388c6 0x1f1e0ca850c8f7b))) (q (q (w 0x1ffe24482e50909 0x1f5a400c2850c15 0x12c06647d7873e 0x203e22e840e9017) (w 0x122618281af0911 0x3240ec2910c0d 0x109c26a48698d0e 0xf761ee833c90db)) (q (w 0xf32437c2670439 0x109c26848718626 0xcfe19f86f289a3 0x203a23cc30d08f1) (w 0x14a408046f38512 0x21ce1508414901f 0x12e40ed85c502c9 0x221e2638265043a)))) (q (q (q (w 0x21ea095c8270255 0x14bc43f482781ea 0x157243dc12d0296 0x206a2aec1e90f9a) (w 0x25c3ed47cd80a6 0x226604f84109127 0xcde31a83370b95 0x59409884750819)) (q (w 0x12a427284e70576 0x141c22881648c6b 0x140c25884e70af2 0x11440bc84929147) (w 0x12462398490914b 0x592379c1190de5 0x229e25884e70af2 0xfac1f687d90fa1))) (q (q (w 0x108c22486a50962 0x1d1620b87449153 0x1dc037819f038d 0x151e1328546833f) (w 0x15f627f82d10af9 0x20b2437c13b10dd 0x131c437446188c2 0x2141c38330905b)) (q (w 0x2160ed86150486 0x21ca026c04d0291 0x1a603580690356 0x19b20d5c0270dd1) (w 0xdac412438783aa 0x19b610f879a8c2b 0x1a22bcc4c70af1 0x4943084069834a)))))) (q (q (q (q (q (w 0x184625a8878834b 0x1fc218dc1ed0635 0x12c431a40038006 0xf9c3ae82868c6b) (w 0x12b41a382d509ae 0x12a41d284ff06e2 0x87c3cf46e98cf6 0x1e7e07083408f37)) (q (w 0x79a3f8c1730909 0x5f43a2482581ea 0x1b9c0b2417d87aa 0x6a41fb46e78c1a) (w 0x1a7e0de869e87ef 0x65a2aec0f70ab9 0x21be20b844902fa 0x21ce25f87ad0b39))) (q (q (w 0x16742d083a50ab9 0x21ca43cc58d00fe 0x1fc2c188790832 0x21e6238849690e7) (w 0x169a014c029069d 0x4ec0b2487390e6 0x15ac12e82309157 0x13fc122821709b2)) (q (w 0x11542d28755100a 0x15740b385a110de 0x8ac2ce83a50a8e 0x1fc43284c70996) (w 0x1f6c2c688730152 0x3aa432c5910b06 0x1d2437c3bb00ce 0xbd603380eb05ea)))) (q (q (q (w 0x21ce229827d07e1 0x592456c7a502ad 0x131c3e5419d833a 0xc2424147cb826a) (w 0xf54087864e915f 0x3bc17d88ac9163 0x12e42e781e70af6 0x1eea2bdc1350392)) (q (w 0x123439748ad8962 0xa240ab83c9081e 0x174c1ac80470756 0x1f2a246c4a5019a) (w 0x131c25c857b0d4e 0x1fec16d806e8af7 0x141406780e308b2 0x55a067c4e70486))) (q (q (w 0x5940dc8065004a 0x41c3c84025819e 0x2ec006820d04ca 0xfdc40c40cf8182) (w 0x87438e88a481c7 0x1232083c4c7110e 0x127c07781070152 0x9140f281e90392)) (q (w 0x41e09a84c71146 0x1eec456809f0da9 0x27e10e882d04ba 0x41c2bd8135098e) (w 0xd4403f859d074a 0x15c1d28024841b 0x6bc372840e804b 0xd640ab82890552))))) (q (q (q (q (w 0x7940f484a501de 0x33c4588025048a 0x2ec066800d008e 0x15ec10680a90182) (w 0x4d41a881070b4a 0x163403f859d074a 0xc24165402590ca 0xdf202bc43704de)) (q (w 0x33e1d6832109c2 0x1fdc1598437115d 0x91c126853a820f 0x7a407d8566841b) (w 0x147c0838467041a 0x2b605880ad0e9e 0x3f43ea82750a79 0xc8c0e7807a81fb))) (q (q (w 0x15c06782b30476 0x35607080df01aa 0x8ec2b38467020d 0x7940f481cf01f6) (w 0x2b4066804b01aa 0x3f420f85a505e2 0xa1a056c41b0b42 0x2b42c640d5859a)) (q (w 0x962c88865004a 0x4aa056c1cd03c9 0x1744130825f10b2 0x17ac10282070fd6) (w 0x1faa06fc0b30396 0xa4410486df0cba 0x3ee05987750dc6 0x1fe422e88230dc5)))) (q (q (q (w 0x4ae05988610166 0x50c1fa80df0b19 0xc8c3fe41cd804a 0xb3637985e28487) (w 0x72c2f5814501bd 0x1f742c041458166 0xfd40e687eb028a 0x9841214025804a)) (q (w 0x2cc3dc87a306ae 0x73601c835a828b 0x12d426c87230a29 0x90e26c87150962) (w 0x207216dc27d0575 0xc8e15882af04de 0x15ca1bec7e90559 0xd6c2f1861705d2))) (q (q (w 0xd3418486a885d3 0x185c18c83210aae 0x145c00a43f786ae 0x163404a8024802b) (w 0xd5c0cc85c6804b 0x512174c2e90bc6 0x51605987a3039a 0xdf20e6c26b0c4d)) (q (w 0x8dc12c42918522 0x9c010806e86fb 0xeb4190835688b3 0x1be031806e891b) (w 0x1b4224fc82d02c9 0x14562ae85650112 0x1e6229ec2ef0add 0x139c24f4287850e))))))) (q (q (q (q (q (q (w 0x141c2818455096a 0xe841948346893f 0x112420b817c8a0f 0x1596250835482fb) (w 0xd1a2b3c4530575 0x15be27f875d0e62 0xfaa2b9c4b10d49 0x13342b74345868a)) (q (w 0xb6a266c4a9095a 0x151639d854509ca 0x10cc1a6826b0c3d 0x1f0427f456f8966) (w 0x14540f184b30946 0x140a0f1c0f7074a 0x78c12287550ade 0x78e1d2855d0112))) (q (q (w 0x1f3c2ad83130575 0xd1a28ac3a5079a 0x224298455d8966 0xbfc24a456f869a) (w 0x1ac1dd80ec8af7 0xf3c39e84fe81db 0x11c426384150962 0xa3c14485a30276)) (q (w 0xe941a6826b0c4e 0xa2403583028b03 0xc0e1ab83590756 0xc0c054826501d9) (w 0x113c15d830d08e6 0xc6419480d109fe 0x3b60b183a50966 0x3e607c827507c5)))) (q (q (q (w 0x1504447878902c9 0x109422484b109ce 0x175422782ba84eb 0xdf41c543038ab6) (w 0x13fc2818451076a 0xdf61d284e50652 0x107c22e87e70b45 0x223c1c5c499092a)) (q (w 0x113c18984ff09ce 0x16841d2837d0576 0x994450800c86fb 0xe941da85e687c7) (w 0x113c189838a88e7 0x6ec2d084730576 0xe941be87ed0dce 0xe943ae82868717))) (q (q (w 0xe941dd84de850f 0x9d613a8544889f 0x48414780b30c99 0x29603e80a488e7) (w 0x65c29084b10ee1 0x108c224873b0bb2 0x13fe259828689bf 0xf32290c57d0799)) (q (w 0x148425982870efe 0x14861d28515050f 0x1cc42a2c4b30f31 0x7b405187550a06) (w 0xe943e783028ab7 0x174e1d2855a8607 0x1eb22ecc3710a41 0x1ce43b145e38952))))) (q (q (q (q (w 0x141a30bc371074a 0x1512283c4e50d92 0xe943aa850307ce 0xb6c2b3877c87cf) (w 0xf9c2f14545874a 0xf9e1b883a50a06 0x922b3c7ed0dcd 0x6f400d45e383be)) (q (w 0x19c00d461f82be 0x1cc0c1801a8c9b 0x1d60d780748037 0x60e36581f10699) (w 0x189a0d7c1bd02c9 0x12742e041f1851e 0x10cc1f545c18cf2 0x15762ae85028cbb))) (q (q (w 0x11b230fc0650c3d 0x1ba236c50b0332 0x22542c8406f8912 0xaac009827a8913) (w 0x6ec43c46a9855e 0x78c2c646c98ace 0x15ba365c5830b42 0x12cc2c6828f039a)) (q (w 0xe942c186cb0e76 0x11740de84968adf 0x14c15787e7060a 0x10b42d08583051e) (w 0x15bc1d285670996 0x60c14781cc837b 0x65c39d85830966 0xe942b781bd0892)))) (q (q (q (w 0xeac1e441838b46 0xa3c31183050b82 0x60c2c185a30b4a 0x30410e4183874a) (w 0x736227837c837b 0x2cc37185090d45 0x99c0d6437d851e 0xdf42c8838b00d6)) (q (w 0x4640e685670376 0x60c3f386bd08ba 0x1682035c5a1074a 0x1ae03585a51062) (w 0x6b614787e10801 0x2c605882970ce9 0x7361d282750e75 0x9d633a82010805))) (q (q (w 0xa5e35185090ce9 0xdf614780b3102e 0x145c1848051055d 0x644094852d0a6e) (w 0x1f94201849b0a1a 0x117c17880b10fee 0xa3c3f0837d0b4a 0x1b8a058c1cd0286)) (q (w 0xf8a094c0b3052e 0x225c10f80a104ae 0x16342c887a1070e 0x1ac058828f0252) (w 0x94035c5a30306 0xba41d585e68163 0x24c3ee418388f6 0x1ac1fa85830306)))))) (q (q (q (q (q (w 0x160214bc0b3074a 0x16442c185a101da 0xe943f68567052e 0x1f742c140ed8162) (w 0x11c409d869e852f 0x1ac14b85910ace 0x3b404483a50162 0x6cc079817481db)) (q (w 0x33c02b88330bda 0x36c06e80d901a6 0x1f74178826104be 0x160c2d085a50256) (w 0x132c076843100d6 0x5d6044829681e7 0x33c191879507ed 0x374069808b0126))) (q (q (w 0x1b9a14bc053019a 0x20b430687090d82 0x1ac27682970152 0xbc40ea81df074a) (w 0x160c2d085a50b22 0xa5e07980ed0162 0x4f406680a9013d 0x3402984c703aa)) (q (w 0x28405185830b22 0x1ac07982970112 0x3b421880b1074a 0x4f40de409f8996) (w 0xe2c18686c881db 0x27c20f80b1074a 0xa4405b40f380d6 0x33c02b82b30476)))) (q (q (q (w 0x37406c80d30116 0x8ea02bc0cb0126 0x142408385330006 0x33442c8051028a) (w 0x22e05982f101f6 0x1e6c2c8405780ae 0x16842d282f100ae 0x2c41d2806b07ea)) (q (w 0x15e079809f0286 0x22c2c880c10cd9 0x28c2d085a5001a 0x3cc02b80890142) (w 0x50c058806b07ea 0x7ac0ad4057813e 0x131c414408b82ae 0x7e204fc135043e))) (q (q (w 0x190a05bc50507d2 0xc3c42182bb04d6 0xeac1e48305062a 0x60c2d282f107ee) (w 0x160c05987dd0126 0x5d403583a507ea 0xd5c1d580e88127 0xa0c1a6831901a2)) (q (w 0x2a405d80c1001a 0x754034882d04ce 0x9543068591098e 0xe941ea83510e16) (w 0x2c4049806b00ae 0x32e14183f080d3 0x2a4416860d093d 0x164402981d5019a))))) (q (q (q (q (w 0xe9403480890b06 0x24c03580570162 0x24e08980ca80d3 0x22c03980471135) (w 0x4c40d581b900ca 0x1ce13582550c1a 0x1a9c2e781a102ad 0x75c006813102ca)) (q (w 0x2da045c4af03b2 0xf5420d854100e6 0x1bc0ab40738ef6 0x131c2c887eb008e) (w 0x340d584bd026e 0x1cc04480a10686 0x7342d286350116 0xe943bd85411162))) (q (q (w 0x4341f6843310e6 0x1a4058841b07aa 0x133a02bc06b00ae 0x161a034c6e9099a) (w 0x16ea035c0570bb2 0x1ac2ec805703c6 0x1ac2ec858e80d7 0x15c2d3406b80ae)) (q (w 0x174c181857e80df 0x1ac03783710dd2 0x1be07b875280d7 0xda2039c0a30d61) (w 0x181419d408b8632 0x2de04c85188163 0xf12065c11b108d 0x1592067c3b5073a)))) (q (q (q (w 0xf1a068c73505c6 0x15c2cf40d3873e 0x11410e40d98b3a 0x3a61388706808b) (w 0x1052079c2fb0929 0xaea07dc3d51156 0x91c2e6410785e6 0x4c61db87608237)) (q (w 0x32069c3b301a5 0x1e1209bc0c7017e 0x53410b414584a2 0x132413280c50f2e) (w 0xfbc0108156829b 0x2fc043410f821e 0x167a043c32f03ba 0x56e06c815780fe))) (q (q (w 0x5d61778571088d 0x7a20c1c41907dd 0x20d20d0c09504a2 0x1d12037c06f0942) (w 0xb1416041ab8892 0x7362ed83b0837b 0x78e39a828d0555 0x100a148c45307e1)) (q (w 0xcea093c1270526 0x2460488297863e 0x19d2160c2f30545 0x18622f877900c2) (w 0x1c62174c6ed0369 0x274037430384be 0xb3e16783c680df 0xf7a18ac39d078d))))))))) (q (q (q (q (q (q (q (q (w 0x147a191c38d0bea 0xda21a1c08f0136 0x69c23b43578772 0xcfa0d3c4110816) (w 0x1c4219fc2710732 0x9c441a83e503c2 0xdf622f87e483c3 0x92c12986490bd9)) (q (w 0xe1e34e839b0726 0xd56190884b06a9 0xd621c5c3b30ed1 0xe2415d4359893a) (w 0xe7e1ea829b097a 0x7ec1f784170f01 0x1e8414181130126 0x19441f841fb87aa))) (q (q (w 0xcac11f43e383d6 0x94c27943e98f6e 0xe1a177c2ef0f7a 0x10d426d8619100e) (w 0xdc430b857e870f 0x14402581ac87ef 0xa60168028835b 0x41a200c44b07d5)) (q (w 0xf1c1e5839d0746 0xf2e0298720878f 0x19fa046c08d016d 0xaea05bc4c50536) (w 0xa4216c3a3073a 0x113e1d18870888f 0x60a238c3b30f19 0x2841a4418387aa)))) (q (q (q (w 0x5a40f444978656 0x2f4396449f82d6 0x133643882ba895f 0x1f5a279c36f0a41) (w 0xe343c945058262 0xf22290c6190906 0x31432f45418f7e 0xbf402045658992)) (q (w 0x1a5c0b487048083 0x14415845678872 0x12f41c484ea8adf 0x13241b44571847e) (w 0x12c28c457f818a 0xc9c1af458180a2 0x1aa22c3c4c106da 0xa241fe458f8a96))) (q (q (w 0x11b6236850e8b77 0x17361ea841b1019 0x13240ee80bf0431 0x174e1d182ba8b9f) (w 0x1c3a1f2c16f07c9 0x6a423b45d98506 0x9c16b82848bb7 0x34617080d0804f)) (q (w 0x5e611a81790339 0x14cc11787a90c01 0x9a20cec12d10f6 0x9a60ea81f5041e) (w 0xb5e1ea81110be5 0x1a440d4c1a90439 0x15d2299c4c70276 0xcbc00583d50f92))))) (q (q (q (q (w 0x8d410581f48beb 0x7ac2f9420b83aa 0x241ea80850436 0x20c197832b0966) (w 0x82c2fa840c8107 0xf5426380810106 0x20e05f82a08103 0x15d4206821d05f6)) (q (w 0x20425e823d0016 0x21626383d503aa 0x1f410d81ef0f05 0x8f404282690142) (w 0x20425e823f0472 0x2060ea83d5098e 0xb5a042c3990b39 0xfb40c281f90142))) (q (q (w 0xf5409d81650222 0x82e040800903aa 0x7bc1f6844d0bb5 0x14cc10e821902ca) (w 0xbec04081d500fa 0xf54105840d0aea 0x6140fc407d898e 0x14ca0c2c11107da)) (q (w 0x1f40c281650106 0x82c2ba840d05f6 0xf54263800b0102 0x1e0c358400b83aa) (w 0xcc435c407d8226 0x113415c81f902ca 0x44c1f682a10f06 0xb4c1f54081800e)))) (q (q (q (w 0x183422488a70a06 0x10c14e853308ee 0x131c09e8575081a 0x341ea87c303aa) (w 0xa842ba40838016 0x183409d869108ea 0x1c089878303f2 0x20e0ea83d50106)) (q (w 0x7e422d825502c9 0xfb43c18281030a 0x34089808107de 0x10342058691027a) (w 0x2c0ea83d5098e 0x4443c181848103 0xf0a105c1d507aa 0xadc14283eb0916))) (q (q (w 0x12f4198838306fe 0x88410e8373047a 0x15d434380430d12 0x7541ea84c7027a) (w 0x2c00680810016 0xf0a10dc20b02ca 0x12f415d838306fe 0x116c11c846f0916)) (q (w 0x88414081f906e6 0x1f41f783ed0f06 0x131c0b2821b0226 0x20c04081d507aa) (w 0x21442ba407d8416 0x1f409d84750a66 0x1f604081d507aa 0xca416d84010575)))))) (q (q (q (q (q (w 0x10c10e823d097a 0x5940ea84090542 0x1f41ea85790e86 0x32040c46f098e) (w 0x86e09e80838226 0x86c11ac64f0019 0x204208821b827a 0x131c03e83d50016)) (q (w 0x3408982348103 0xf5410d840c846b 0x86e263807d0016 0x15d402185330d11) (w 0x7541ea8235027a 0x20410d807d0016 0x2c11a407d8436 0xa7c43a408187aa))) (q (q (w 0x11bc22d421b898e 0x7e41f682bb04aa 0x3401587130502 0x20c1f7423587aa) (w 0x82c0b284e9046a 0x131c208840b0276 0x86c040800b03aa 0x116a041c3d500fa)) (q (w 0x12f409d85c509f6 0xaec274832d02ca 0xfb43c1828103f2 0x82c006811307de) (w 0x20400581d5098e 0x20c14d83d50436 0xe6431d400b80fa 0x139404484330b7e)))) (q (q (q (w 0xa1415d808707e2 0x12f42d6829b073e 0x105c14f800d065e 0x131c1ea81d50016) (w 0x8f422984ea80fb 0x4441324081856e 0xaec040808387e2 0x7bc043420b89ca)) (q (w 0xadc1c4807d03df 0xcbc25e84070b9e 0x754005829f001a 0x82c27584c707aa) (w 0x12f411e862704d6 0x3405f832f0f2e 0xa240ea83d5098e 0x161414d829f080e))) (q (q (w 0x1f600584170836 0x9ac1f884330c79 0xa241ea85bf0c4e 0x106c20b85850226) (w 0xcb430d420b8016 0xaec1408290846b 0x44c1058235047b 0xf5426385ad00fa)) (q (w 0xa6c005841703aa 0x82e089823c80fb 0x160428783390aad 0x9ac15682ab060e) (w 0x97426c808300f2 0x1e5c25e82bd08a6 0x3405f832f0576 0xf5426382350416))))) (q (q (q (q (w 0x2c203828903aa 0x1e603e829b053e 0xb440fc801d033d 0xfc41f1818708ae) (w 0x3425e81130502 0x85410e80bf06ba 0x106c0ea83d5098e 0xa7c0058407082e)) (q (w 0x115c132407d80f2 0xa041f8408380fa 0x1cdc25e41878226 0x20c0c3800d065e) (w 0xa7c0ea83d5098e 0x1f603e8079056e 0x1b5c015878107e1 0x173c43481130d62))) (q (q (w 0x105c0ea83d5098e 0xaaa015c00b080e 0xe041c283c9060a 0xfc4196826b097a) (w 0xf5426381130576 0x1f414d828903aa 0xe7c0f783f08107 0x20c0068285065e)) (q (w 0xa7c0ea83d5098e 0xae03c807d0056 0x188a041c8130b11 0xe041c280830f26) (w 0xaec19684bd09b2 0x131c03e802b0866 0xa2420d81d507aa 0x167403c829b0016)))) (q (q (q (w 0x10642d3402b82ae 0xae015859c80f3 0x99410e8043113d 0x1f60ea81130222) (w 0x20e00584170b49 0x9ec00080190259 0x14dc29a852d0a92 0x1f603e83f08003)) (q (w 0xc1c00083550866 0x189c13586230612 0x3642cf85a900a6 0x7f404185a70b06) (w 0x10641ea83f507b2 0x2c20382890836 0x4b60158333098e 0x24c1c082d90575))) (q (q (w 0x20403e41878bb2 0x1edc3cb839f04fa 0x12f40c3800d017e 0xa7c14d83270e52) (w 0x131c203802b025a 0xae00581d507aa 0x9f41a683a909d5 0xe241df8389064e)) (q (w 0x2fc3db83e906d2 0x75419384bd0056 0x1e0203ec4c707aa 0x24c0fc84f905b2) (w 0x176a040c5d90226 0xda420a879705fe 0x4b626380c7027a 0x1f2040c0a30101))))))) (q (q (q (q (q (q (w 0x4b4040800d0142 0xf542638327097a 0xac005841703aa 0x44412b81f880fb) (w 0x3ec09d81a88103 0xac0ea84c702ca 0x4b404084ea825b 0x7543db83e90712)) (q (w 0xf5426386570142 0x8e40fc40bb8176 0x10140a380fb01de 0x2c0ea84c70232) (w 0x4408141878056 0x33421e8481033a 0x148415888850a4e 0x87400085350152))) (q (q (w 0x9741d583ad10ba 0x105436a824308ba 0x136426383f503fa 0x2042000c2f100a6) (w 0x340b082830e56 0x14c000813d030e 0x167c2c185a50b52 0x106c20b81df07b2)) (q (w 0x1f4199802b0016 0xf540ea84bd0176 0xea41a64001898e 0x59423a82db0576) (w 0x1394273808101f6 0x75425e802b0002 0xaea000c4c707aa 0xca40f5825b10e6)))) (q (q (q (w 0x44c060800c8023 0x1acc23a801103f2 0x131c07d812d02ca 0x2ec01581d507aa) (w 0x1e400540118002 0x20626380ec80f3 0xad410586030b51 0x7e412284330652)) (q (w 0x20400680930226 0xf5400080bb03aa 0x3b60b184768003 0x207dc111037d) (w 0xf5413e80fb04ca 0x3b4060812c8003 0x28c006813d082a 0x2c20b84c70002))) (q (q (w 0x3ec15a80bb0056 0x16a2000c3d504fa 0x11742d3815b0bd2 0x131c09e841504ba) (w 0x106403e802b07aa 0x1f60ea80810016 0x7e422a82550021 0x28c089809303f6)) (q (w 0xf54000807d001a 0x2ec005841903aa 0xcbc2b880868003 0x10542ed821c8023) (w 0xf54263801080fb 0x2a4449401183aa 0x42ce841b0b06 0x8b443d40818016))))) (q (q (q (q (w 0x444006812d005e 0xfd40fe80ef0226 0x4361859c805f 0x4401781f8810f) (w 0x167403f859f03aa 0x160c04380530002 0x20c040800b0836 0xc641ab40118b52)) (q (w 0x131c00880890cee 0x1fc2cf85a90056 0x604080010b3a 0xaec12b87d901f5) (w 0xda427383b7025a 0x56c11a832f097a 0x401580790102 0x4626383d503aa))) (q (q (w 0x82c006813d00f9 0x1e4040815b046a 0x400584170056 0x4426383d503aa) (w 0x140422a8264805f 0x101423a821d0c1a 0x131c1b484b303aa 0x2040ad802f076e)) (q (w 0x1e4005802b0002 0x19c187807080fb 0x71c011801d0107 0x1404089845503f2) (w 0x4ec09e860d001a 0xda4259807d082a 0x1e4040815b076e 0x2c20b841b0056)))) (q (q (q (w 0x131c1ea81d50002 0x16da000c02f0022 0x1672005c5af00fe 0x1f7c0d5401180fe) (w 0x81a011c4491112 0xcf2015c205113a 0x154429b80b5063a 0xb0c163402f8a9e)) (q (w 0x177a03cc1bd0c32 0x159203ec5c30332 0xcb41c540818772 0x24e2648716810f) (w 0x6b205dc3a10a0d 0x136c17740ed80a6 0xddc27a40fb8566 0x55c2ce410389ba))) (q (q (w 0x4b612883668227 0x19ba09dc4230ed5 0xb3c34d4157844a 0x15c2d541618772) (w 0x5d4241416380fe 0xad43bb878a830f 0x18020cec4b30952 0x177a06dc0db01ba)) (q (w 0x100a06ec2e505c6 0xc520cfc1910332 0xbc14c41a9876a 0x6b60338458805f) (w 0x29a0dec2a1034d 0xd0419d831d063e 0x71e0ea85fe837f 0xd0441a82c90db1)))))) (q (q (q (q (q (w 0xf8430141eb84e2 0x157c15741ef8882 0x9bc34082b083f7 0x82e13f834e840b) (w 0xfc20d7c1c3035d 0xc5c1e241c38866 0x4c00c814a845b 0x20d4144808a8027)) (q (w 0x2bc405408b8c7e 0x121c0b682e88297 0x36c3ee416d8906 0x8f604b86f0846b) (w 0x4a211fc2c50c55 0x97c1194129851e 0x110a119c4e303a2 0x143417685ed0462))) (q (q (w 0x1d343d542438b86 0x2fc10e425b8b8e 0x131c2e6800d03ba 0x82e1d1820a83bb) (w 0x9a624b875d0019 0x51a137c4790925 0x2bc41385eb0192 0x184c40f825f0156)) (q (w 0x6940cd40c98242 0x9840c9846b024a 0x64e1288602824b 0x1e1a0cdc09d0a35) (w 0xec10941a584d6 0x5c40f4403b807a 0x16ca01ec24f0c06 0x116c3d7416382c6)))) (q (q (q (w 0x1f8c0be88a88427 0x1c0de417d8002 0x182c0c08115056a 0xf5425f87490306) (w 0x19ac2ce41158832 0x60e1b780d28303 0x1c20dec36f0ecd 0xb401083ed02f6)) (q (w 0xa140138213005b 0x45415a82f305fa 0x102c0008371102a 0x12fc20c840d027a) (w 0x2002038c76707aa 0xbdc1808213005a 0xf5425f81a7056a 0x408a80270832))) (q (q (w 0xb54109402d86e2 0xb4344815f0f5e 0x420c83d5022a 0x16440de876700e2) (w 0xb4012859e805b 0xb62c88001037a 0x1d9426f834502f9 0x1c620c83d50892)) (q (w 0x16342ce86710b3d 0x1c42d4800106de 0x1644016876506e2 0x1872016c59109a2) (w 0x18a41ef84a10b16 0xf6c2c840718b2e 0x16843ab859c822b 0x1afc041413d805a))))) (q (q (q (q (w 0x7c0bf8663088e 0x13b431c81f5022e 0x7e1b8822103aa 0x28c00680c10d59) (w 0x4f41b8834b003e 0x8840ea8115005a 0x1b4c2d0401f8b22 0x454016858304a2)) (q (w 0x1da00fc01f0b1a 0x5dc1e086c500b2 0x7cc0fa864102fe 0x8842f881d50c62) (w 0x164350860c80b3 0x168202cc22103aa 0x160c037c59d00de 0xb402c80838b1a))) (q (q (w 0x7c2d48591022a 0x1ac279859e80b3 0xb400f85a900b2 0x20a00fc5a5022a) (w 0x10743d682230cca 0x19f401684bf003e 0x103a00fc01f0b22 0x175a016c46f0536)) (q (w 0xdb41a34059886a 0xcd40f04083864e 0x16621a8059067e 0x1ba43b3855b044d) (w 0x7c0fe83a507ee 0xa1a08ac3710eca 0x1f742cf4117874a 0x20c1a780890b06)))) (q (q (q (w 0x7c00383cd01aa 0x1e2c681570ece 0xbdc20a8663027d 0x55c0fe84bf05e6) (w 0xaec0d6801f0b1a 0xca41a7820b03f2 0x28c01484bb096e 0x125c003800d0dd6)) (q (w 0x1e2c68157022a 0xe7415d83bb0ec1 0x44003c0070746 0x4c40b082ba8053) (w 0x25c19f85a90306 0x167c20c85a10b4a 0x178400380290b3a 0xa627081cc800f))) (q (q (w 0x44a003c765000d 0x167a041c00706de 0xdc404140d586de 0x11943de4007800e) (w 0x77c01280d48107 0x10841134025800e 0x7f425f85e109a6 0x9400381df003e)) (q (w 0x9409685a8804b 0x1e00f80070396 0x191a00fc2250b19 0xc9428c40258982) (w 0xb6c1a34115894e 0xdbc1e38586827b 0x55e36b858c827f 0x21741d7826101f5)))))))) (q (q (q (q (q (q (q (w 0x1fdc2ef85e90606 0xf74322416189b6 0x5de04e84a30942 0x5ee23386ff090d) (w 0x17e20bec3b70d9d 0x7642c6417f8626 0x119c37e8486835b 0x5c60b88696837b)) (q (w 0x76611f83090561 0x1632082c1050b19 0x8842c641e183ee 0x7d60fc858c83e7) (w 0x1632050c0a10b19 0x28c2c641ed83da 0x42e085858c8147 0x16320fbc21f0b19))) (q (q (w 0x77c12c41d583aa 0x75e0eb858c83f3 0x1632105c2550b19 0x4442c6410d821a) (w 0x84e0ef822a8223 0x163210fc1df044d 0x18c42c6422184ae 0x89e291858c844b)) (q (w 0x1632115c6610b19 0x68c2c6424f8c1a 0x956366858c8347 0x202212bc60f0b19) (w 0x1ad42c6425983be 0xa06336858c84ff 0x1632143c31b0b19 0x27c2c64291912e)))) (q (q (q (w 0x2960ef80a4813f 0x1dca0c2c1850b19 0x1cc2c6429983be 0x6000858c80e7) (w 0x16320e3c1c70b19 0x77c038426984d2 0x16bc00385aa80e3 0x126057804883bf)) (q (w 0x14342e182ed0399 0x219c157429d89b6 0xde40e6429f81ba 0xaae04c88248543) (w 0x212c11786fd109d 0x17a43018807090a 0xad626d885d0bbe 0xade0ef807f0b65))) (q (q (w 0x4f61b583270279 0xaf6065804d0a3d 0x10d421e85291115 0xb1e3ae80a48587) (w 0x14243d182cd06b5 0x362095c0b30256 0x2042cd42c986a2 0x362166c5b10b72)) (q (w 0xb342c8859d0102 0xb2616485a881b3 0x21bc3eb40d981b2 0x169424383050792) (w 0x223c0ed814c859f 0xbd43eb414d8382 0x1e5c10b85e7029e 0x314264816503b6))))) (q (q (q (q (w 0x53e089814d0772 0x196c0a8826f0bf9 0x16442648797042e 0x1f5a0a8c4510286) (w 0x12ec402836905fa 0x5340a7845102a2 0xee407584c9059e 0x5362c88113018a)) (q (w 0x72425a87c503c9 0xccc0a685a8829f 0x5343398582829b 0x6340c8819901b2) (w 0x36612e818904c2 0x1fd417c847105b5 0x12ba0a6c32706d6 0x5142d4415186d6))) (q (q (w 0x3142c881510c2a 0x10b413484c50cbe 0xdac05b83b90ed2 0x19ca05bc4c5064e) (w 0xbc1ef80390902 0x69c2098307079e 0x188421886ef0c4a 0x169400383f50b42)) (q (w 0xf220a8c58300a6 0xc64196823d0ff6 0x43e680a906d2 0xee4262835102a2) (w 0x5462c180b70b3a 0xe341d3878f0b51 0x17e02f845705ba 0x1f5c22a814f0979)))) (q (q (q (w 0xaec196866b0b52 0xa84308854700be 0x27410987cd0152 0xc1418383d50002) (w 0x188c2d0826b04da 0x5441448625055a 0x13141a8858300a6 0x1c2d280b70b3a)) (q (w 0x1e9408781dc80bf 0xf5420d881901c6 0x11f431940e3826a 0x53c3af808b043a) (w 0x16a424e838d0866 0x164342834107be 0x7f4262809d02ee 0x55a02cc6210b42))) (q (q (w 0x154085815302f2 0xa040fb80bf026e 0x38c02c81d5013e 0x16741dc805f026a) (w 0x55a02fc5a5016e 0x7dc02a8255050e 0x1560ea8135013e 0x22e2d283870b51)) (q (w 0x224077882d0e11 0xe406681470ebe 0x189c209802f006e 0x1542c180530dde) (w 0x7f41fa83510012 0x431085a103aa 0x2627680b70b3a 0x12dc197821b0019)))))) (q (q (q (q (q (w 0x4dc14083690862 0x42d0808b0012 0xb7c00383b9098a 0x2122004c05f0536) (w 0x19cc28784670366 0xa8408c825d0a22 0x160c10985f7042e 0xcec19e87b3058a)) (q (w 0xda425d83190d0a 0x27400384c506a2 0x196c2448058805f 0xbc05487cd0b06) (w 0x17c16f829b0012 0xee405b859d07ea 0x184a004c5a503fa 0x112017c1950332))) (q (q (w 0x124412740398086 0x11618988388087 0xaea02ac36b0261 0xee402a842d008a) (w 0xe741d9822c808b 0x1502022c36b008a 0x21c1514055862e 0x96260836f004a)) (q (w 0x117c0de87f310c5 0xf0c0ce810680b3 0x218a02fc4b306be 0x2102043c6fd0316) (w 0x92045c2e310aa 0x1d1a012c0070572 0x64080831d04da 0x2740cd833b0682)))) (q (q (q (w 0x38e31781f4813f 0x1892080c17307c9 0xec2083c2b105c2 0x1434288810b86f6) (w 0x4c615e853a821f 0xdc40348429022d 0x56c08985a7074a 0x140c3ec84fe822f)) (q (w 0xf3209ac3a50aba 0x10ac0f685d5091e 0xdc40348135043e 0x1ac2db80070dd2) (w 0x11cc15b4069874a 0x1a4005859f000e 0x56c08b858303fa 0x9843e386128017))) (q (q (w 0x155c2af858e80d3 0x11a41d782ea80d7 0x99c3cb40dd81ba 0x160a08bc0c70272) (w 0x2bc28941358522 0xc401541398156 0x14ac09c864b1036 0xae0e583370a4e)) (q (w 0x160a018c10d0b05 0x5642c1410d90da 0x53e11787188273 0x8c20a8c2ed0a79) (w 0x8fc383415981b2 0x1c0c0664189887e 0x9b42ab81bf0b02 0xd041bc8741063e))))) (q (q (q (q (w 0x3a20c5c7ef0676 0x58c15b418d83d6 0x21e0c7808682c7 0x10a041c4670105) (w 0xa5406e404389fa 0x17e254805e81bb 0x160a0c7c4290b05 0x4142c141918382)) (q (w 0x6562138582820b 0x160a0ccc4250b05 0x107c2c1419b8836 0x69e1118582833b) (w 0x160a0dec1c50b05 0x6e42c141bb8376 0x7060fb85828373 0x160a097c12f0b05))) (q (q (w 0x4cc2c141098212 0x7e00f85828267 0x160a0aac1550b05 0x50c0a0415382a6) (w 0x7160a1842e8283 0x87a0edc1430855 0xc41f741438286 0x7ae41e855e83bb)) (q (w 0x3e641e80f90c0d 0x7d621f839b0c31 0x13ba0c6c28d0319 0xa5c28f41f78362) (w 0x6ec0b242138686 0xdbc0be41918322 0x112c13e83f28377 0x87603181408437)))) (q (q (q (w 0x2cc3ad83f90c95 0x15c0b1421f8942 0x168a0b1c3510bc6 0xd400a40b7816e) (w 0x3f406681cf0c12 0x194c02980f71006 0xcc01b80cc802b 0xd639f874a8067)) (q (w 0x3aa01bc2830cd1 0xd207bc3610082 0xc412b4035864e 0x6400b85ea81fb) (w 0x2b612480ac802f 0xda2079c2f301e5 0x1f42079c0f30af6 0x6441f5876f0932))) (q (q (w 0x65c39d82390962 0x1c0a0c8c1990892 0xcec0df87cd0942 0x9ac2fd4223813e) (w 0x2740cb8531048a 0x78c0808228845b 0x20dc0748341063a 0x1684310868507a2)) (q (w 0x11ec276809d045a 0x10cc426883681d3 0x1c611680710b2e 0x2c4126862d0445) (w 0x15cc3b740b1812e 0x196032821c8203 0x78e0d483bb0575 0x42622a810907d9))))))) (q (q (q (q (q (q (w 0x71a082c1050449 0x31e0e08133018e 0x4160e082210209 0x1ee36d81d300f5) (w 0x38a0e9c1190d5d 0xfcc1f6826b0972 0x8761e7866681c7 0x54e108817902a5)) (q (w 0x1462108c16f09ed 0x132001c52f0006 0x6941a0404d8246 0x11840c341a583ce) (w 0x189c18380a6830f 0xb0c10842218c46 0x1642098c82b0262 0x5cc27840098012))) (q (q (w 0x1604156417389ea 0x88e36d864a8423 0xbe130802f0a21 0x1db2112c87d0b91) (w 0xa6401a4229831e 0x66c1f64035814a 0x1c9c3ae8034814b 0x1304003832706da)) (q (w 0xe408b87ba845b 0xd8425984bb0582 0xee406283c306c6 0xe61b784c1000e) (w 0x5fc069817d0575 0x45e163834881a7 0x9ea036c1b900d9 0xedc09e40198032)))) (q (q (q (w 0x9cc2b7413d8766 0xf0c02f857c82fb 0x60c26781950772 0x8b42ce83990b52) (w 0xe341b784c1000e 0xe40a1405f8b4e 0x21201cc5a90bde 0x17c01c838d045a)) (q (w 0x133202fc38d0b4e 0x17c1b781bb004a 0x1e5a02fc38d0b4e 0x1042bf84bb00ca) (w 0xe9409e80d28083 0x104075408586d6 0x5fe1b785a68083 0x522020c0c50081))) (q (q (w 0x133a043c11d010e 0x60e260811d832a 0x2741a041b989e6 0x6e40c1859d0c42) (w 0x60e2d3817f00be 0xdc12880890ba1 0x16441938365017a 0x436260810d034e)) (q (w 0x16a408686fb0b41 0x5fc2d3805f0b4a 0x6042d4405f8306 0x17e02f8183021b) (w 0x60e1db85d30279 0x169c01285a7027e 0x940ed84ce804b 0x1c02f817f0982))))) (q (q (q (q (w 0x141401c40258b4e 0x5fc02f85a709da 0x8a2012c025021a 0x169c012835101aa) (w 0x4ec022806e8073 0x9601c80250b4e 0xa3c22f81d300c1 0x73c00c82108073)) (q (w 0x155c2a5812d0342 0x194075405f8736 0x2543ed4061841e 0x1d3c07a81a080cb) (w 0xe4c1cd82b300ca 0x1744056826280cb 0x1f42e187510132 0x332037c5530a86))) (q (q (w 0x1f40ae409986a6 0x29206ac3ad0b86 0xc4432640a587aa 0x2e605c81f681d7) (w 0x39a07ac0250b3d 0x7e42e082370756 0x96408481170f76 0x65425484ab095a)) (q (w 0x168c005811d07ce 0xe9401280070b22 0x3d403f859d06e2 0x1ba40a185a70b52) (w 0x16a407a807f0b3a 0x1642005c5a50b4e 0x1512005c00b028a 0x69c0ed80bb0f9e)))) (q (q (q (w 0xe9437483710f5a 0x1c03f85a90b3a 0x20c42ee40258986 0x69c261837109aa) (w 0x442d380070b46 0xc1431140bb81ea 0x19541d5838d078a 0x94404a828f0b82)) (q (w 0x168c03f859d06e2 0x3d401280070176 0x2e00585a50b4e 0x9639d84b10edd) (w 0x6a40f186990575 0x2c05dc371089e 0x4407a400b8b4e 0x216c111400b8016))) (q (q (w 0x10dc0e640f58a72 0x11141bd884109de 0x91c07a8159005e 0x3d2017c16f0016) (w 0xbc26d824900d2 0x52c0f387d502de 0x452017c1cb01be 0x17b43ea83d109c2)) (q (w 0xc1c184848502ea 0x14e4093816d036a 0x72c092851d0a7e 0x2340a2845f0606) (w 0x49c0e581250a72 0x1fc2034c45f0606 0xcc157408d82d6 0xaac08d40338096)))))) (q (q (q (q (q (w 0x17442f580ab015e 0x25407881cb0f62 0x1407080908097 0xcc0bd817d0ad6) (w 0x254066804b01e2 0x1e7c2fd400580a6 0x6c44224033812a 0x2b41c9824302ba)) (q (w 0x20bc0a2878f0326 0x136c0ec8241012a 0x2114118409180a6 0xc1c31140f58362) (w 0x1943c7410d8516 0x9043da87aa80cb 0x1d6c1ac87410642 0xa3c0598817043e))) (q (q (w 0x45e1dc84ae822b 0x274015802f0b95 0x242d1402b8b3a 0xac00b80328013) (w 0x167c05b80090b3a 0x167402587cc802f 0x5c2cf80b70012 0x2a4144874a802f)) (q (w 0x22413580cd0c4e 0x14c1b587d30fea 0xb9c150402b898a 0xcc1368623000a) (w 0x2e42f64005813a 0xbc1c88524805f 0x1418382a1044a 0x274078803304da)))) (q (q (q (w 0x1bf442081cc800b 0xa74041815d0bbe 0x1e3c056843b0726 0xbe26d80950326) (w 0xc1c18480290bc9 0xa602c80d902b2 0x12e24f817103d1 0xd202cc08d012a)) (q (w 0x1b1c30a85910992 0xccc1b58327059a 0x172440781e88107 0x27c183816c8173) (w 0x9c405c80e1029e 0x20c2ce803304e6 0xa422f83f500d2 0x117c02c80950016))) (q (q (w 0x12a019c0170b3e 0x1a4017404b811a 0x5c01984db0482 0x54002859c805f) (w 0x162cf80f10106 0x12019c45f0095 0x1672002c0c907ea 0xb34025c59f0fa6)) (q (w 0x3240028089013a 0xbc048802f002e 0x5e0b185a8800b 0x572017c00b000a) (w 0x7940ac850d029e 0xdf401984a30936 0x14017812908be 0x160404c402f8016))))) (q (q (q (q (w 0x73c2ab806f00be 0x180c37a81e50876 0x944178807f0c02 0x37c056803d01aa) (w 0xcc08680648067 0xf40cf815c8067 0x45414780ad0ef2 0x254002802f0066)) (q (w 0x12141828074800b 0x5442f4402f8906 0x1692019c15d0b86 0x67c2f44005800a) (w 0x1e401e868b0bda 0x2b414780dd107a 0x4dc0a64059812a 0x167a02fc4c90c2a))) (q (q (w 0x5dc1914065816e 0x167431085a10682 0x174412281ab00d3 0x2542d485eb01de) (w 0x1be00280650b46 0xd0203ac36b0a29 0x1c41c680230c52 0x166403a8593013a)) (q (w 0x1403785950b36 0x17ec12280688047 0x1a62ce8621013a 0x196401687d70322) (w 0x2dc2d48005033a 0x5c2cf80230b46 0xa2435540238016 0x9ac0a386270232)))) (q (q (q (w 0x11240d5888901de 0xac034802d80a6 0x8c00285a30b3e 0x5e00580170b52) (w 0x8e01e80ad0065 0x1f41d5825100a9 0x11ec0a280950046 0x40200bc017000a)) (q (w 0xe9406940238332 0xe340d2402b86d6 0x27407481990892 0xee4015859d00d2) (w 0x2c2015c5a90396 0x3a41c687d705be 0xdac30a80348067 0x1324019859d0096))) (q (q (w 0x167c2d4802b0b22 0xae00b83f5000a 0x16442cf80810301 0x16a2015c02b028a) (w 0xb24005403380ae 0x5c015807f00b2 0x5241fd810e8017 0x8340db815d0ab2)) (q (w 0xa4c2b5828d048e 0x324029808701e2 0x79425187028057 0x84c00c40358ad6) (w 0x1534415804d0026 0x91c10680e1036e 0x14c06680f1006a 0x543138623057e)))))))))) (q (w 0x14c07880c9010e 0xee402040158056 0x1423d80148033 0x5604a800b002e) (w 0x7c415f847b03d5 0x54147862301a2 0x1600280170016 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,127008962437172),(1,119989651124386389173518340),(2,53),(3,2040039),(4,131955824574518),(8,1736791),(9,37936372719621),(12,1035946124547383337),(13,936860885364113550),(15,136901613223976),(17,9335137994713928597544),(18,9335137996365947961508),(19,14228693133),(20,4575337527964200517679),(22,9335137995816192106537),(23,639585921461502060),(24,125905154768936),(25,117106310848599),(27,8449581681490282053765),(28,6789226046583984676951),(29,855785096552194183),(31,999917878961578119),(33,626470506219318860588716105780),(34,16174997717),(36,30239321391111),(37,139098153730132),(39,55528558764037),(43,139102516093015),(47,1139536614236266679),(48,69521425837995550894776361),(50,14295023702),(53,33853612703394509988921414),(54,96216663785512),(57,8449568153646620778548),(60,8389238854),(61,119988913110492308454924292),(62,8389378095),(63,712789),(66,1139543212245573845),(67,56628003282952),(69,508967237408383021),(73,968378385771675814),(80,117107988783156),(81,117107988668468),(82,1062976521021718568),(83,3320796782121629925382),(90,224855832305670),(91,14430150758),(93,16712081621),(94,14429642884),(97,9076838537839242788999),(99,968374534258720808),(101,17531453724441157293981700),(103,120411020501200),(109,1024021),(110,68726389661775),(113,584377824689692690899568074804),(114,999899184512549006),(117,1085481323341414572),(118,463924643527835657),(121,4990069520931802880668626459164822),(122,549501280100622344),(123,8486502191785355755670),(124,2089338282685950365831891876200454),(125,37783101232484672585809966),(126,8449437548705657290792),(127,10773132750418941878293),(129,68725852823612),(130,1139511322648936488),(131,454910296910757896),(132,9335097462319832473640),(133,1576327495920828494),(136,125905692565556),(137,1753300),(139,127008090284164),(147,60480052191239),(148,6912925751),(149,1044962114592759863),(151,100617059360808),(152,170159960672034994873551550388536560730116),(153,100616522227752),(154,1031427681042202664),(155,118209782145156),(156,8560118003803140194344),(158,1031446924980052181),(160,1035923583015108649),(169,472950223541218124266982146088),(170,8560118009300832780328),(171,846777896961876020),(173,16980295801),(174,283758665985802284),(176,563012083210969143),(182,4169459600601727221800),(185,68727664771117),(188,12819341489),(190,5704908805),(193,1031446924845834453),(194,70126147164345635039248436),(195,20605326101997283227819880855571382316),(196,563017030543646797),(197,4169428083652954857492),(198,31133566480224592909615108),(199,136905372803112),(202,136904835899432),(203,1139543212245614780),(204,132506789388328),(205,128108608659496),(209,9076626847213594787892),(214,12013690932),(215,16174760113),(222,16174686248),(223,414377900196921350),(224,101717106917416),(225,1031448572636463213),(226,1117024664621465641),(227,7932928714642998607924),(230,427891448395448396),(234,12282388532),(235,12550823988),(236,563017031214538760),(238,8560320698773867495464),(239,116556286443604),(240,828760198978109492),(246,103916265185332),(247,68726255534125),(248,56630687858729),(249,136901614297140),(250,8389435469),(253,4132476039363457237000),(258,68726255362056),(261,139100906020916),(269,8892375604549931081892),(270,1044961018638082147),(272,34155475200890995889815558),(275,9076626847211917049908),(277,9298019301845458124852),(280,67077793103919),(281,32989308706842),(282,68725315657769),(285,224851335888900),(287,68727664648261),(295,139100905914420),(301,34155622797368732877774892),(306,12819292332),(308,8117540287063797055540),(314,4058747614811174461495),(315,382851053470777349),(316,454917444138770437),(319,76473819184913245789143092),(334,562999437216546878),(335,8389255176),(336,3505268730307247964180),(345,224306412503116),(346,68727060938860),(365,1031444175731146949),(372,261235719509737512),(385,7382458423),(417,222656809050118),(432,999917878962077846),(444,52232909922324),(446,62129319985239),(451,8389533797),(478,14967038156),(483,122060287942855),(485,56628540153892),(489,222108194734179),(491,9224480048822248685746),(499,1139547610292068540),(561,508963389318815791),(566,13503566162689428013134),(568,1108005919353659542),(569,56630687752233),(582,6107619350),(649,213856219611140),(651,216055242866692),(652,218254266122244),(654,213858904293420),(655,222652312633348),(667,216060075294796),(669,222105241501740),(682,222657145061452),(683,217709342736460),(684,3318111),(691,62129320009773),(696,9298267022916855414939),(703,999917328870719671),(733,109408789782626),(737,8389378110),(743,968375087236694163),(754,62129319952446),(755,16175055068),(756,8389509182),(769,8389492796),(779,1139547610292068500),(780,8389492828),(783,132505111462063),(784,15301517381),(785,5369282601),(790,6778749013),(795,130300517498972),(812,127005875298344),(813,127004800630824),(814,1044961022799544429),(815,1108007568553975958),(827,68725181661204),(828,67077793439838),(829,136905708183736),(833,8389304402),(837,4095641104608263618604),(838,8389304380),(839,8389304379),(841,62129320009766),(842,62129320009798),(850,1139548160853319868),(859,60480052568102),(861,463926292795170823),(866,14228299911),(876,3136320334185749331972),(878,508963389520142377),(880,4161200147),(881,47833453936695),(884,139104932765880),(891,8389361723),(892,68727060791341),(896,4132318397431567188006),(900,6567824606745649446964),(902,6308716599),(909,132505044123788),(911,12684599388),(914,1139543212245352635),(921,255033179546539802133392408580),(940,7969961830873688367239),(941,47834259308599),(943,14429642806),(956,68727060881470),(961,8560320698774942154901),(974,1139548160517439581),(979,8523251547150365376678),(981,3320765255824324354092),(1003,16980353230),(1005,2751643668),(1008,6912925715),(1013,47832446959624),(1018,139102651064516),(1020,60477300727830),(1023,62129655373872),(1027,67077793480783),(1040,463901001410486280),(1048,62129320009815),(1050,55531042127892),(1053,120960709206224),(1054,6912958551),(1055,46730720731144),(1057,5369266217),(1061,68726725271643),(1065,68727060881502),(1067,62129789599789),(1068,47832446869511),(1069,30829748429675369062522886),(1071,6375989316),(1073,67627347927078),(1075,8389255239),(1077,39037293477908),(1079,13893091478),(1083,5704925189),(1087,1783487578738401321),(1088,13429788191944442880044),(1089,1783494178157273166),(1094,855785096552431751),(1096,56631627382820),(1097,5704589334),(1100,74357793388417197140197542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692884,get4 s2692884 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692884 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xa40b683051075 0x2dc2d2845f0606 0x16a40428057074a 0x1cc050800c8017) (w 0x7540e080c701fa 0x2c2c88015800a 0x5e0ad85a88017 0x2142d4400b8016)) (q (w 0x210c240802e8053 0x9ac22f882100c6 0x2dc09e8269007e 0x16941d2836b0fea) (w 0x16a40028053064e 0x1642005c0290016 0x167c2d4800b00be 0xda005c5a900ae))) (q (q (w 0x2c2d340298146 0xc40cc80248017 0x7b41f34025800a 0xae00286170dd2) (w 0xbe002820b0e49 0x2e2d4802b0015 0xae0d680a103c1 0x39201ac07900d5)) (q (w 0x19c075805d017a 0x187c06782bb0e36 0xef41b581bd062e 0x167c2d281990436) (w 0xde002803103fa 0x180a014c0050051 0x294219861901c2 0xc400581290b46)))) (q (q (q (w 0x3da01bc037000a 0x167c1b58029017a 0x1de4429825d0756 0xf6032800b07ea) (w 0x5842d1819b0255 0xdc005803d0252 0xae002802a806f 0x208404381690e01)) (q (w 0xf602981210796 0x16f201fc0450b3d 0xa408b4041807a 0xfc2da804106d6) (w 0xad410e83fe807f 0x4841e5845f01de 0x2a41e383608083 0xdac06d80cd0772))) (q (q (w 0x1042d9800b00a6 0xfc005847b038a 0x11c40c14041806e 0x210a026c36b0cbe) (w 0x11f423f81310026 0x40c42583770496 0x3d42f485c3053a 0x1402984db03b2)) (q (w 0xb6c0e186188027 0x51c1ba839301de 0x97c100886f01f6 0x2a4055801304ba) (w 0x1041ea80db019a 0x136c14f80f503b2 0xdc01f800b00a6 0xfe06d87ea8027))))) (q (q (q (q (w 0x2c0098235006d 0x20f401a40138b22 0xd6029829f051e 0x9ac15a83cf0cb9) (w 0x7c422f837d038a 0x5cc0ae403787ea 0x5e401d40418dee 0x4cc0e081550272)) (q (w 0x974446403b800a 0x42d985b50ef2 0x4cc09a803b0332 0x1cc018802b001a) (w 0x2c0e0801503aa 0xe42d14015800a 0x2c00080150b4a 0xac006803b0332))) (q (q (w 0x4d40ea81c100e6 0x4da00ac0050062 0x13241b5804d0052 0x168a015c0130b3e) (w 0xf641998001006a 0x168a01ac0050016 0x401a847b006e 0x2c00980150056)) (q (w 0x65426b400b800a 0x4e002800b003e 0xa426080bd0099 0x562cf800b06da) (w 0x4e00583710025 0x168c00984730029 0x4e2c8800b000e 0x2c0f984c30cf5)))) (q (q (q (w 0x38a005c0050026 0x38a009c0050f3a 0x6fa00ac0050c6e 0x1405040298092) (w 0xd600280a28057 0x75201bc0050359 0x140eb4039800a 0x13600281108077)) (q (w 0x8aa02ac005044d 0x141274057800a 0x17600281a280b3 0x9fa02fc00502ad) (w 0x143844063800a 0x1a6002818480cf 0x71a000c0050001 0x140f9406b800a))) (q (q (w 0x10e002804280df 0x7a038c00503b9 0x14018401f800a 0x1ce00281c08063) (w 0x3f203ac0050269 0x140824079800a 0x20e00280fe8103 0x10a002c005018d)) (q (w 0x9401187d7061a 0x52011c1990062 0x167200ac4db0e3e 0xe6400a40258016) (w 0x16a401281990062 0xb42d440158046 0x8e00a803d0b46 0xa7c04b83990051)))))) (q (q (q (q (q (w 0x54011802500a6 0x8e0058112802b 0x562c885a5002a 0x11943ff88571101) (w 0x29c2b6887f060e 0xe4428985190466 0xcec13980e101ae 0x9cc3994029867a)) (q (w 0xd0437c84a5063e 0x61a016c3990d06 0x2d413b403d8116 0xec42b185690a2e) (w 0x13841fe82e7039a 0x1794057849b093a 0x117c3fc850d0dc2 0x25c435833c8087))) (q (q (w 0x127443183fd0402 0xf2042c45f0936 0x62c1cb82a1060e 0x21433c809706f2) (w 0x10c130845f0606 0x5400583d90b3a 0xd0c016403d86a2 0xad421e853b024e)) (q (w 0x1de4130845f0606 0x168c00a803d004a 0x59401d8066805b 0x1e0c2d4810900da) (w 0xb541428021004e 0x1c4005803107da 0x8601683d50336 0xe3c40387ab0405)))) (q (q (q (w 0x2c30c859d072a 0x72408c801509b6 0x57c0b380691132 0xb5401084ed08b6) (w 0x1e0c1f680710866 0xb41ea84c50336 0x5423d800b0062 0x6cc0d8853a8043)) (q (w 0xee055883e804f 0xc741b482890441 0x33401480a90632 0xee401d80970092) (w 0x131401083d900a6 0x54016800b0b3a 0x11f40be80ca8053 0x541cc84f10df2))) (q (q (w 0x136c37085e90d1e 0x84014800b0b3a 0x129c19a84f08077 0xd0c06583d3087a) (w 0x47c3ed809b011e 0xec12f820103fe 0x5401484db07b2 0xb4005859d07ea)) (q (w 0x10f4278403b8042 0x147c28c853b1106 0x12940e88877007b 0x8241018465015e) (w 0x136c37085e90462 0x2c2ce8029002a 0xdc006403b8076 0xc6407380c30ae2))))) (q (q (q (q (w 0x3e0078877017a 0x2bc01e4037898a 0xf600a88930156 0x136c2768465006e) (w 0x16741ea80150052 0xb41dc80210016 0xec130825f04ba 0xf54276800e806f)) (q (w 0xee4005859d098a 0xa401d825d005a 0xc1c17382ae801f 0x2c2ce800f007a) (w 0x98412f802100a6 0x136c01b850b0076 0x442cf80150052 0x54a007c5910016))) (q (q (w 0x17410a8137003a 0x13240398039025e 0x16434685a88023 0xc4005859d0022) (w 0x1d4122807300f2 0x3ca008c023001e 0x1a943eb84b3061a 0x112400784c9032e)) (q (w 0x3c0008060802b 0x1b140a0401d8022 0x31402a806b00ba 0x132400880010016) (w 0x6a005c00f00de 0x1f5c1d380150602 0xc5c2f381af092a 0x1d7c2d48449005e)))) (q (q (q (w 0x16941dc800f03fa 0x15fc34585ba802b 0xc64250831d047e 0x19dc12582530682) (w 0x136c04b868d0732 0x42d18025002a 0x562cf83b9001e 0x13422a84d90025)) (q (w 0x99c132850d00b2 0x440e2801904ba 0x42d1845f08f6 0x7410b4011801e) (w 0x16a43bc825d0126 0x13241dc80150022 0x7f42d1859f0ebe 0x9400780010072))) (q (q (w 0x3e1a880228003 0x3c2cf800b0002 0xac01a800c8003 0x8ec36c807a8017) (w 0x1c3401380d7009e 0xa8415985570aaa 0x3e1cb83910092 0x3e2008c0330b4d)) (q (w 0x4e35d83d10fc2 0x135a00ac0010b41 0xf5a00cc01f031e 0x2fc2e780630cb2) (w 0x20402f800d065e 0xe42648073000a 0x1142ce40058002 0x18b41c685e6801b))))))) (q (q (q (q (q (w 0x3600a800d0772 0x17200dc0650b39 0x1cc00280590ebe 0x162d485910992) (w 0x362d2800d0b3d 0x81c0f7827510b5 0x97c25284a10a12 0x1b8c3ad835b04c2)) (q (w 0x7600680b3002a 0x16c21f839b0595 0xc5c0de80770aae 0x14415382a90006) (w 0x216400e88670252 0x2cc246803f008e 0xd4408985910022 0x7e0398015001a))) (q (q (w 0x4603f80110b39 0x14400181f50aad 0x216400e88670252 0x34059848d007e) (w 0x20f40fd4003802a 0x62406e80ed051e 0x136c00a800d07a2 0x304005401d8006)) (q (w 0x131c3d3821900ae 0xe400e85a30cb6 0x167427680030b22 0x3403f801f0022) (w 0x46008800c8007 0x5200ec2350019 0x188a009c00d0026 0x36c18580cd06a6)))) (q (q (q (w 0x14dc2bb856108da 0xa7c00984db0aaa 0x3400a8053040a 0x170c03e80408027) (w 0x7400983ad0726 0xc008800d09b6 0x641b881128007 0x46001800d06a2)) (q (w 0x77a009c0bb0005 0x44265847300fe 0x164400680030026 0x9c40f8800c8027) (w 0x19ec2ce85a3002a 0x4400984c300de 0xe2d28003000e 0x179428682e70215))) (q (q (w 0x332006c00308be 0xa9415488910106 0x1a5422f82e9090e 0xf44231851d0a4e) (w 0x80400a80030ace 0xc0c29d8559001a 0x1a542b383d108c6 0xc22f80150d6e)) (q (w 0x217c150400d8b22 0x12841ef843904b6 0x25c1c88397106a 0xc00d86210c5a) (w 0x16440068001002a 0x160fe8004801b 0x32008c6930005 0x1642002c59f000a))))) (q (q (q (w 0x5400180050dba 0x25c007862c801b 0x41c0018015000a 0x3400d862100a6) (w 0x16440008005002a 0xdac3ac800a801b 0x2e2cf859d0096 0x2c13c80970319)) (q (w 0x48c14483d10b52 0xf441fe80150022 0xc002800d08be 0xc23d8009002a) (w 0x162cf800d03fa 0x1400183870b41 0xd4400b40058002 0xe1c00a4009800a))) (q (w 0x262d380090006 0x168400188310009 0x2400385a30002 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h14 h16 h28 h44 h52 h58 h59 h63 h64 h96 h100 h112 h122 h128 h188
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
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u127 := (R u63 Z3211 63)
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
  have u72 := (R (R (R Z3903 u8 8) u32 32) u96 96)
  have u79 := (R (R (R Z3966 u15 15) u32 32) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u36 := (R (R (R Z4067 u32 32) u96 96) u100 100)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2692884 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1358,(R (R (R Z2618 u52 52) u59 59) u179 179),(R u1 Z3 1)⟩,⟨(R u65 Z441 65),Z1757,Z2875,(R u65 Z441 65)⟩,⟨(R Z906 u17 17),(R u101 Z2000 101),(R (R Z3206 u122 122) u128 128),(R Z906 u17 17)⟩,⟨(R u85 Z1109 85),(R u101 Z2310 101),Z4017,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1424,Z2682,(R u65 Z65 65)⟩,⟨Z495,(R (R Z1813 u97 97) u100 100),(R u57 Z2926 57),Z495⟩,⟨Z945,(R u57 Z2076 57),Z3327,Z945⟩,⟨(R u85 Z1159 85),Z2361,(R (R Z4071 u32 32) u96 96),(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1493 85),Z2771,(R u65 Z127 65)⟩,⟨(R u79 Z555 79),(R u37 Z1907 37),(R u121 Z3028 121),(R u79 Z555 79)⟩,⟨(R Z985 u81 81),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3608,(R Z985 u81 81)⟩,⟨Z1221,(R u112 Z2472 112),Z1221,Z1221⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u63 Z1571 63),Z2812,(R (R Z298 u69 69) u78 78)⟩,⟨(R u16 (R u14 Z687 14) 16),(R u37 Z1959 37),(R u63 (R u57 Z3117 57) 63),(R u16 (R u14 Z687 14) 16)⟩,⟨(R u85 Z1062 85),Z2218,Z3690,(R u85 Z1062 85)⟩,⟨Z1305,(R (R (R Z2563 u52 52) u58 58) u178 178),Z1305,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2639,(R u65 Z21 65)⟩,⟨Z459,Z1765,(R (R (R Z2885 u52 52) u64 64) u184 184),Z459⟩,⟨Z922,(R u36 Z2023 36),(R u63 Z3231 63),Z922⟩,⟨Z1129,(R u101 Z2322 101),Z4032,Z1129⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1445 u76 76) u96 96),Z2691,(R u65 Z69 65)⟩,⟨Z512,(R u36 Z1825 36),(R u121 Z2935 121),Z512⟩,⟨(R Z957 u17 17),(R u121 Z2096 121),Z3491,(R Z957 u17 17)⟩,⟨(R u85 Z1170 85),Z2372,(R (R Z4077 u32 32) u96 96),(R u85 Z1170 85)⟩⟩,⟨⟨(R u12 Z149 12),Z1507,Z2790,(R u12 Z149 12)⟩,⟨(R u12 Z567 12),(R u37 Z1913 37),(R u121 Z3041 121),(R u12 Z567 12)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z2166 u122 122),Z3632,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1235,(R (R u112 (R Z2485 u80 80) 112) u128 128),Z1235,Z1235⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1601 u96 96) u127 127),(R u63 Z2823 63),(R u79 Z343 79)⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 Z1970 37),(R u121 Z3150 121),(R (R u79 Z774 79) u80 80)⟩,⟨(R u21 Z1077 21),Z2222,Z3757,(R u21 Z1077 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2586,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1384,Z2644,(R u1 Z37 1)⟩,⟨Z469,(R u36 Z1774 36),(R Z2906 u128 128),Z469⟩,⟨Z927,(R u72 Z2047 72),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z927⟩,⟨(R u21 Z1140 21),(R u14 Z2336 14),(R (R Z4050 u32 32) u96 96),(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1458 21),(R Z2699 u100 100),(R u1 Z91 1)⟩,⟨(R u12 Z521 12),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u121 Z2939 121),(R u12 Z521 12)⟩,⟨Z969,(R Z2112 u97 97),Z3505,Z969⟩,⟨Z1189,(R (R Z2404 u15 15) u48 48),Z4122,Z1189⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u14 Z1519 14),Z2794,(R u36 (R u12 Z156 12) 36)⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1934 101),(R (R Z3100 u122 122) u128 128),(R (R Z669 u69 69) u78 78)⟩,⟨Z1024,Z2170,Z3651,Z1024⟩,⟨(R u57 Z1248 57),(R u57 Z2490 57),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u72 Z402 72),(R u36 Z1726 36),Z2839,(R u72 Z402 72)⟩,⟨Z894,(R Z1983 u167 167),(R (R (R Z3179 u58 58) u64 64) u190 190),Z894⟩,⟨(R u21 Z1083 21),(R u112 Z2261 112),Z3817,(R u21 Z1083 21)⟩,⟨Z1331,(R Z2592 u122 122),Z1331,Z1331⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1391,Z2675,(R u1 Z45 1)⟩,⟨(R u12 Z473 12),(R Z1791 u33 33),(R Z2911 u128 128),(R u12 Z473 12)⟩,⟨Z936,Z2064,Z3321,Z936⟩,⟨(R u21 Z1144 21),(R u14 Z2348 14),Z4058,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1482 85),Z2766,(R u1 Z104 1)⟩,⟨(R Z538 u15 15),(R u101 Z1895 101),(R u121 Z2943 121),(R Z538 u15 15)⟩,⟨Z979,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3521,Z979⟩,⟨(R u72 Z1214 72),(R u112 (R u79 Z2415 79) 112),Z4131,(R u72 Z1214 72)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z1547 u78 78) u96 96),(R Z2802 u117 117),(R (R Z191 u76 76) u100 100)⟩,⟨(R u16 (R u14 Z682 14) 16),(R u101 Z1939 101),Z3105,(R u16 (R u14 Z682 14) 16)⟩,⟨Z1039,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3666,Z1039⟩,⟨(R u121 Z1271 121),Z2541,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z406,Z1732,(R (R Z2858 u117 117) u127 127),Z406⟩,⟨Z899,(R u101 Z1995 101),Z3192,Z899⟩,⟨(R u85 Z1104 85),(R u37 Z2287 37),Z3825,(R u85 Z1104 85)⟩,⟨(R Z1339 u122 122),Z2610,(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2619 u52 52) u59 59) u179 179),(R u1 Z9 1)⟩,⟨(R u65 Z447 65),Z1758,(R (R (R Z2880 u52 52) u64 64) u184 184),(R u65 Z447 65)⟩,⟨(R Z908 u17 17),Z2009,(R (R Z3207 u122 122) u128 128),(R Z908 u17 17)⟩,⟨(R u85 Z1110 85),(R u101 Z2313 101),(R (R Z4019 u32 32) u96 96),(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z66 65),Z1429,Z2684,(R u65 Z66 65)⟩,⟨Z505,(R (R Z1814 u97 97) u100 100),(R u57 Z2927 57),Z505⟩,⟨Z946,(R u57 Z2080 57),Z3328,Z946⟩,⟨(R u85 Z1166 85),(R u112 Z2366 112),(R (R Z4072 u32 32) u96 96),(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1496,(R Z2776 u53 53),(R u65 Z129 65)⟩,⟨(R u79 Z556 79),(R u37 Z1908 37),(R u121 Z3029 121),(R u79 Z556 79)⟩,⟨Z989,Z2152,Z3610,Z989⟩,⟨(R u72 Z1224 72),(R (R u112 Z2482 112) u128 128),(R u72 Z1224 72),(R u72 Z1224 72)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R (R Z1574 u15 15) u32 32),Z2813,(R u79 (R u72 Z331 72) 79)⟩,⟨(R u79 Z761 79),(R u37 Z1960 37),(R u63 (R u57 Z3118 57) 63),(R u79 Z761 79)⟩,⟨(R u85 Z1066 85),Z2219,Z3752,(R u85 Z1066 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1372,Z2641,(R u65 Z25 65)⟩,⟨(R u14 (R u12 Z460 12) 14),(R u36 Z1770 36),Z2888,(R u14 (R u12 Z460 12) 14)⟩,⟨Z923,(R (R Z2035 u8 8) u48 48),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z923⟩,⟨(R u21 Z1130 21),Z2325,Z4034,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1446 u76 76) u96 96),(R Z2696 u100 100),(R u65 Z70 65)⟩,⟨(R u12 Z515 12),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u121 Z2936 121),(R u12 Z515 12)⟩,⟨(R Z959 u17 17),(R u121 Z2100 121),Z3498,(R Z959 u17 17)⟩,⟨(R u85 Z1171 85),Z2382,Z4117,(R u85 Z1171 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u14 Z1510 14),Z2791,(R u36 (R u12 Z150 12) 36)⟩,⟨(R u16 (R u12 Z576 12) 16),(R Z1931 u166 166),Z3052,(R u16 (R u12 Z576 12) 16)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z2167 u122 122),Z3635,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1239 57),(R (R u112 (R Z2486 u80 80) 112) u128 128),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u79 Z346 79),Z1712,(R u63 Z2824 63),(R u79 Z346 79)⟩,⟨(R (R u79 Z775 79) u80 80),(R u37 Z1971 37),(R (R Z3155 u117 117) u127 127),(R (R u79 Z775 79) u80 80)⟩,⟨(R u21 Z1078 21),(R u112 Z2250 112),Z3773,(R u21 Z1078 21)⟩,⟨Z1325,(R Z2588 u122 122),Z1325,Z1325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1388,Z2645,(R u1 Z39 1)⟩,⟨(R u14 (R u12 Z470 12) 14),(R u36 Z1775 36),(R Z2907 u128 128),(R u14 (R u12 Z470 12) 14)⟩,⟨Z929,(R u112 Z2051 112),Z3317,Z929⟩,⟨(R u21 Z1141 21),(R u14 Z2339 14),Z4054,(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1470 u157 157),Z2753,(R u1 Z92 1)⟩,⟨(R u12 Z522 12),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2940 121),(R u12 Z522 12)⟩,⟨Z970,Z2117,Z3506,Z970⟩,⟨Z1195,(R u112 Z2409 112),Z4126,Z1195⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u14 Z1520 14),Z2796,(R u36 (R u12 Z161 12) 36)⟩,⟨(R u16 (R u14 Z672 14) 16),(R u101 Z1936 101),(R (R Z3101 u122 122) u128 128),(R u16 (R u14 Z672 14) 16)⟩,⟨Z1036,Z2188,Z3661,Z1036⟩,⟨(R u57 Z1251 57),(R (R (R Z2511 u17 17) u33 33) u53 53),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R u36 Z1727 36),Z2842,(R (R u72 Z403 72) u80 80)⟩,⟨Z896,(R u101 Z1985 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z896⟩,⟨(R u21 Z1085 21),(R (R Z2273 u76 76) u100 100),Z3821,(R u21 Z1085 21)⟩,⟨(R Z1336 u122 122),(R Z2593 u122 122),(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1392,Z2677,(R u65 Z62 65)⟩,⟨(R u12 Z474 12),Z1808,(R u57 Z2923 57),(R u12 Z474 12)⟩,⟨Z941,(R u57 Z2067 57),Z3322,Z941⟩,⟨(R Z1154 u151 151),(R u14 Z2349 14),Z4063,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1487 85),Z2767,(R u65 Z116 65)⟩,⟨(R u79 Z550 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2944 121),(R u79 Z550 79)⟩,⟨Z980,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3524,Z980⟩,⟨Z1215,(R u112 (R u79 Z2417 79) 112),Z4145,Z1215⟩⟩,⟨⟨Z247,(R (R Z1550 u78 78) u96 96),(R Z2803 u117 117),Z247⟩,⟨(R u16 (R u14 Z683 14) 16),(R u101 Z1941 101),(R u63 (R u57 Z3106 57) 63),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1040,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3668,Z1040⟩,⟨(R u121 Z1274 121),Z2547,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R Z429 u137 137),(R Z1737 u33 33),Z2859,(R Z429 u137 137)⟩,⟨Z901,(R u101 Z1996 101),Z3193,Z901⟩,⟨(R u85 Z1106 85),(R u37 Z2290 37),Z3854,(R u85 Z1106 85)⟩,⟨(R Z1340 u122 122),Z2613,(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2627,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u65 Z450 65),(R (R Z1760 u97 97) u100 100),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u65 Z450 65)⟩,⟨Z920,Z2011,(R Z3209 u122 122),Z920⟩,⟨(R u85 Z1111 85),(R u101 Z2316 101),Z4030,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1435,Z2686,(R u65 Z67 65)⟩,⟨(R (R Z506 u76 76) u78 78),(R u36 Z1819 36),(R u57 Z2928 57),(R (R Z506 u76 76) u78 78)⟩,⟨Z954,(R u57 Z2083 57),Z3427,Z954⟩,⟨(R u85 Z1167 85),(R u112 Z2367 112),(R (R Z4075 u32 32) u96 96),(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1500,(R Z2777 u53 53),(R u65 Z130 65)⟩,⟨(R u79 Z557 79),(R u37 Z1910 37),(R u121 Z3039 121),(R u79 Z557 79)⟩,⟨Z992,Z2154,Z3611,Z992⟩,⟨(R u72 Z1227 72),(R u112 (R Z2483 u80 80) 112),(R u72 Z1227 72),(R u72 Z1227 72)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R u79 Z1591 79),(R u63 Z2814 63),(R u79 (R u72 Z334 72) 79)⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 Z1961 37),(R u121 Z3137 121),(R (R u79 Z772 79) u80 80)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2220,Z3755,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2567 u52 52) u58 58) u178 178),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1373,Z2642,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u12 Z462 12),(R u36 Z1771 36),Z2895,(R u12 Z462 12)⟩,⟨Z924,(R u112 Z2045 112),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z924⟩,⟨(R u21 Z1131 21),Z2329,(R (R Z4035 u32 32) u96 96),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1447,(R Z2697 u100 100),(R u65 Z71 65)⟩,⟨(R u12 Z516 12),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u121 Z2937 121),(R u12 Z516 12)⟩,⟨(R Z962 u17 17),(R u121 Z2102 121),Z3500,(R Z962 u17 17)⟩,⟨Z1180,(R u63 Z2394 63),Z4120,Z1180⟩⟩,⟨⟨(R u36 Z151 36),(R u14 Z1517 14),Z2792,(R u36 Z151 36)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u101 Z1932 101),Z3088,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z1020,(R Z2168 u122 122),Z3639,Z1020⟩,⟨(R u57 Z1242 57),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R u36 Z1723 36),(R Z2829 u53 53),(R (R u72 Z400 72) u80 80)⟩,⟨(R u79 Z776 79),(R u37 Z1972 37),Z3158,(R u79 Z776 79)⟩,⟨(R u21 Z1080 21),Z2252,Z3810,(R u21 Z1080 21)⟩,⟨Z1326,(R Z2589 u122 122),Z1326,Z1326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1389,Z2646,(R u1 Z43 1)⟩,⟨(R u14 (R u12 Z471 12) 14),Z1782,(R Z2909 u128 128),(R u14 (R u12 Z471 12) 14)⟩,⟨(R Z930 u81 81),(R u112 (R u72 Z2052 72) 112),Z3318,(R Z930 u81 81)⟩,⟨(R u21 Z1142 21),Z2346,Z4055,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1475 85),Z2764,(R u1 Z102 1)⟩,⟨Z528,(R u101 Z1889 101),(R u121 Z2941 121),Z528⟩,⟨Z971,Z2124,Z3517,Z971⟩,⟨(R (R Z1203 u8 8) u32 32),(R u112 (R u79 Z2412 79) 112),Z4129,(R (R Z1203 u8 8) u32 32)⟩⟩,⟨⟨(R u72 Z173 72),Z1533,Z2797,(R u72 Z173 72)⟩,⟨(R u16 (R u14 Z674 14) 16),(R u101 Z1937 101),(R Z3102 u122 122),(R u16 (R u14 Z674 14) 16)⟩,⟨Z1037,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3663,Z1037⟩,⟨(R u121 Z1265 121),(R u121 Z2516 121),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R u36 Z1728 36),Z2851,(R (R u72 Z404 72) u80 80)⟩,⟨Z897,(R u101 Z1986 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z897⟩,⟨(R Z1102 u150 150),Z2276,Z3823,(R Z1102 u150 150)⟩,⟨(R Z1337 u122 122),Z2594,(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1393,Z2678,(R u65 Z63 65)⟩,⟨(R u12 Z475 12),Z1810,(R u57 Z2924 57),(R u12 Z475 12)⟩,⟨Z943,(R u57 Z2070 57),Z3323,Z943⟩,⟨(R u85 Z1157 85),(R u112 Z2356 112),(R (R Z4068 u32 32) u96 96),(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1488 85),Z2768,(R u65 Z117 65)⟩,⟨(R u79 Z551 79),Z1905,(R (R u121 Z2945 121) u122 122),(R u79 Z551 79)⟩,⟨Z982,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3525,Z982⟩,⟨(R u72 Z1218 72),(R u79 Z2421 79),Z4150,(R u72 Z1218 72)⟩⟩,⟨⟨(R u72 Z285 72),Z1553,Z2806,(R u72 Z285 72)⟩,⟨(R u16 (R u14 Z684 14) 16),Z1957,(R u57 Z3111 57),(R u16 (R u14 Z684 14) 16)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2211,Z3670,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u121 Z1277 121),Z2551,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z434 65),Z1755,Z2862,(R u65 Z434 65)⟩,⟨Z903,(R u101 Z1997 101),Z3204,Z903⟩,⟨(R u85 Z1107 85),(R Z2299 u173 173),Z3866,(R u85 Z1107 85)⟩,⟨Z1341,(R (R (R Z2615 u52 52) u59 59) u179 179),Z1341,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2630,(R u65 Z19 65)⟩,⟨Z455,(R (R Z1761 u97 97) u100 100),(R (R (R Z2884 u52 52) u64 64) u184 184),Z455⟩,⟨Z921,(R u36 Z2017 36),(R (R Z3210 u122 122) u128 128),Z921⟩,⟨(R u85 Z1112 85),(R u101 Z2320 101),Z4031,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1441 u76 76) u96 96),Z2688,(R u65 Z68 65)⟩,⟨(R (R Z507 u76 76) u78 78),(R u36 Z1822 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z507 u76 76) u78 78)⟩,⟨Z956,(R u121 Z2093 121),Z3488,Z956⟩,⟨(R u85 Z1168 85),(R u112 Z2369 112),(R (R Z4076 u32 32) u96 96),(R u85 Z1168 85)⟩⟩,⟨⟨Z141,(R u14 Z1506 14),(R Z2778 u53 53),Z141⟩,⟨Z558,(R u37 Z1911 37),(R u121 Z3040 121),Z558⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z2164 u122 122),Z3613,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R Z1230 u96 96),(R (R u112 (R Z2484 u80 80) 112) u128 128),(R Z1230 u96 96),(R Z1230 u96 96)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R u79 Z1596 79),(R u63 Z2815 63),(R u79 (R u72 Z335 72) 79)⟩,⟨(R (R u79 Z773 79) u80 80),(R u37 Z1969 37),(R u121 Z3138 121),(R (R u79 Z773 79) u80 80)⟩,⟨Z1076,Z2221,Z3756,Z1076⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2579,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨Z35,Z1375,Z2643,Z35⟩,⟨(R u12 Z463 12),(R u36 Z1773 36),Z2897,(R u12 Z463 12)⟩,⟨Z925,(R u112 (R u72 Z2046 72) 112),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z925⟩,⟨(R u21 Z1133 21),Z2335,Z4047,(R u21 Z1133 21)⟩⟩,⟨⟨Z88,(R u21 Z1449 21),(R Z2698 u100 100),Z88⟩,⟨(R u12 Z520 12),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u121 Z2938 121),(R u12 Z520 12)⟩,⟨Z967,(R u121 Z2106 121),Z3501,Z967⟩,⟨Z1182,(R u63 Z2399 63),Z4121,Z1182⟩⟩,⟨⟨(R u12 Z155 12),Z1518,Z2793,(R u12 Z155 12)⟩,⟨(R u79 Z660 79),(R u101 Z1933 101),(R (R Z3099 u122 122) u128 128),(R u79 Z660 79)⟩,⟨Z1023,(R Z2169 u122 122),Z3644,Z1023⟩,⟨(R u57 Z1245 57),Z2488,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R u36 Z1724 36),Z2838,(R (R u72 Z401 72) u80 80)⟩,⟨Z883,(R u37 Z1974 37),Z3166,Z883⟩,⟨(R u21 Z1081 21),(R u112 Z2255 112),Z3816,(R u21 Z1081 21)⟩,⟨Z1328,(R Z2591 u122 122),Z1328,Z1328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1390,Z2674,(R u1 Z44 1)⟩,⟨(R u14 (R u12 Z472 12) 14),Z1785,(R Z2910 u128 128),(R u14 (R u12 Z472 12) 14)⟩,⟨(R Z932 u81 81),(R u112 (R u72 Z2057 72) 112),Z3319,(R Z932 u81 81)⟩,⟨(R u21 Z1143 21),(R u14 Z2347 14),Z4057,(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1481 85),Z2765,(R u1 Z103 1)⟩,⟨Z532,(R u101 Z1891 101),(R u121 Z2942 121),Z532⟩,⟨Z972,Z2135,Z3519,Z972⟩,⟨(R (R Z1206 u8 8) u32 32),(R u112 Z2413 112),Z4130,(R (R Z1206 u8 8) u32 32)⟩⟩,⟨⟨(R u72 Z179 72),Z1544,Z2798,(R u72 Z179 72)⟩,⟨(R u16 (R u14 Z675 14) 16),(R u101 Z1938 101),(R (R Z3104 u122 122) u128 128),(R u16 (R u14 Z675 14) 16)⟩,⟨Z1038,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3665,Z1038⟩,⟨(R u121 Z1268 121),(R (R (R Z2537 u81 81) u97 97) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z1730,(R (R Z2856 u117 117) u127 127),(R (R u72 Z405 72) u80 80)⟩,⟨Z898,(R u101 Z1987 101),(R (R Z3182 u64 64) u190 190),Z898⟩,⟨(R u85 Z1103 85),(R u37 Z2278 37),Z3824,(R u85 Z1103 85)⟩,⟨(R Z1338 u122 122),Z2606,(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1422,Z2680,(R u65 Z64 65)⟩,⟨(R u14 Z478 14),Z1811,(R u57 Z2925 57),(R u14 Z478 14)⟩,⟨Z944,(R u57 Z2074 57),Z3325,Z944⟩,⟨(R u85 Z1158 85),(R u112 Z2358 112),(R (R Z4069 u32 32) u96 96),(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1490 85),Z2770,(R u65 Z118 65)⟩,⟨Z554,(R u37 Z1906 37),(R u121 Z3027 121),Z554⟩,⟨(R Z983 u81 81),(R (R Z2142 u58 58) u170 170),Z3545,(R Z983 u81 81)⟩,⟨(R u72 Z1220 72),(R u79 Z2426 79),Z4163,(R u72 Z1220 72)⟩⟩,⟨⟨(R u72 Z289 72),(R u63 Z1566 63),(R u63 Z2811 63),(R u72 Z289 72)⟩,⟨(R u16 (R u14 Z685 14) 16),Z1958,(R u57 Z3112 57),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u85 Z1060 85),Z2217,Z3689,(R u85 Z1060 85)⟩,⟨Z1288,(R (R (R Z2562 u52 52) u58 58) u178 178),Z1288,Z1288⟩⟩,⟨⟨(R u65 Z437 65),Z1756,Z2863,(R u65 Z437 65)⟩,⟨(R Z904 u17 17),(R u101 Z1998 101),(R (R Z3205 u122 122) u128 128),(R Z904 u17 17)⟩,⟨(R u85 Z1108 85),(R u101 Z2307 101),Z3868,(R u85 Z1108 85)⟩,⟨Z1352,(R (R (R Z2616 u52 52) u59 59) u179 179),Z1352,Z1352⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
