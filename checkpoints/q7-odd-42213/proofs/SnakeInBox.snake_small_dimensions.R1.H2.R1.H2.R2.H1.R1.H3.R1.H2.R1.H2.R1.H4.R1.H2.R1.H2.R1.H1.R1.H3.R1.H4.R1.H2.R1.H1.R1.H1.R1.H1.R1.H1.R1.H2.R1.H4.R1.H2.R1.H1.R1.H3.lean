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
private def s2696131 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772057652) (lf 57349) (lf 57349)) (lf 1417379) (lf 7315497029) (lf 62129789829200)) (node (node (lf 79174032212100) (lf 136354743648356) (lf 79174032212100) (lf 79174032212100)) (lf 16174686377) (lf 50583239802948) (lf 68727664902204)) (node (lf 3691175943) (lf 16711622825) (lf 1826911) (lf 3178821)) (node (lf 125905692598437) (lf 1613893) (lf 136905372803301) (lf 1294403))) (node (node (node (lf 1335443) (lf 589891) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 6376005711) (lf 1085497268139327664)) (node (lf 113811198828687) (lf 6863008549520194945170) (lf 52232641372183) (lf 8188182622)) (node (lf 1543675913) (lf 9224227824150620029082) (lf 14899970264) (lf 3211601)) (node (lf 56628540203047) (lf 1026937276964839618) (lf 1925347) (lf 12214255651))) (node (node (node (lf 13221601413) (lf 16643981379) (lf 13221601413) (lf 13221601413)) (lf 3154436111) (lf 14966972559) (lf 1859763)) (node (lf 10403094675) (lf 846776247694688404) (lf 16711885015) (lf 3162391)) (node (lf 499725) (lf 1135011022429913260) (lf 130307497681061) (lf 3342701)) (node (lf 8486322024707295297670) (lf 118211393151111) (lf 132507057823917) (lf 876579))) (node (node (node (lf 11208351879) (lf 14227955796) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 5839167571) (lf 136905708208312)) (node (lf 696341) (lf 105015642742935) (lf 9224371956933029675162) (lf 3244331)) (node (lf 1466531) (lf 12685090993) (lf 56631426072614) (lf 1597584)) (node (lf 128105521225897) (lf 12175328519692063703106) (lf 7449927759) (lf 125355600674856)))) (node (node (node (node (lf 155655) (lf 12214362166) (lf 155655) (lf 155655)) (lf 1532079) (lf 14832771277) (lf 132507192107241)) (node (node (lf 112709673787525) (lf 131956831289446) (lf 112709673787525) (lf 112709673787525)) (lf 1466419) (lf 50583239688212) (lf 139105067180253)) (node (lf 47832446984199) (lf 4094124083) (lf 14967070935) (lf 3342661)) (node (lf 125906229502117) (lf 46734143692805) (lf 1117024664621465828) (lf 14362591318))) (node (node (node (lf 1409359877) (lf 14362001475) (lf 1409359877) (lf 1409359877)) (lf 12684992677) (lf 5302181903) (lf 811091)) (node (lf 936828446616682632) (lf 32988906012708) (lf 51682885550102) (lf 67077592039486)) (node (lf 120407194820755) (lf 8389107771) (lf 1859683) (lf 3211615)) (node (lf 88859811120685952352403462) (lf 1630279) (lf 62129722662989) (lf 1335363))) (node (node (node (lf 7231862348606289805445) (lf 14227767368) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4058562945784431820814) (lf 62127843434569) (lf 16712130775)) (node (lf 14161207443) (lf 34638307680279) (lf 6376104027) (lf 3195173)) (node (lf 999886538786652302) (lf 1432179320012849198) (lf 130307497435301) (lf 3309935)) (node (lf 26940786647049) (lf 1035941177349128326) (lf 139104127590573) (lf 16107044899))) (node (node (node (lf 13356032135) (lf 138552693194836) (lf 13356032135) (lf 13356032135)) (lf 1369155862660497452) (lf 5839151123) (lf 1024123)) (node (lf 3556941829) (lf 9076626847213796245654) (lf 8389369947) (lf 3178801)) (node (lf 24741763391493) (lf 12752224432) (lf 9076870068535266394310) (lf 15302000740)) (node (lf 8560081976655523119240) (lf 1925325) (lf 132507192058031) (lf 131952670539816)))) (node (node (node (node (lf 9518817198302440767492) (lf 117659958689846) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064430754) (lf 15906480325) (lf 132507057856721)) (node (node (lf 112161729937549) (lf 16108052592) (lf 112161729937549) (lf 112161729937549)) (lf 3959873587) (lf 990910679573217476) (lf 139105000063196)) (node (lf 118209782145171) (lf 12685107379) (lf 14966972575) (lf 3342663)) (node (lf 8412490009117514285188) (lf 55531042021381) (lf 1117024664621449384) (lf 1925278))) (node (node (node (lf 4630683653) (lf 15435874371) (lf 4630683653) (lf 4630683653)) (lf 15906349229) (lf 14027448519) (lf 2056439)) (node (lf 936845489248239752) (lf 101716973740181) (lf 9076798002144061571270) (lf 3227907)) (node (lf 119857371898002) (lf 8389107757) (lf 8634112179769926238370) (lf 3342687)) (node (lf 100616656707719) (lf 47833655336967) (lf 62129722466349) (lf 14227767331))) (node (node (node (lf 4764803079) (lf 876616) (lf 4764803079) (lf 4764803079)) (lf 16040468655) (lf 16174948559) (lf 16577650871)) (node (lf 1220629) (lf 30239925518358) (lf 8255168603) (lf 3162407)) (node (lf 8191210140077751713934) (lf 12819292319) (lf 1062975421309026468) (lf 3219847)) (node (lf 26391030824968) (lf 43985364631620) (lf 9298240007368015970476) (lf 16912769148))) (node (node (node (lf 4899020807) (lf 15772336214) (lf 4899020807) (lf 4899020807)) (lf 11879702673) (lf 14698586323) (lf 1007675)) (node (lf 117110136283269) (lf 101717107974313) (lf 8389369933) (lf 3277107)) (node (lf 55528088969221) (lf 565315) (lf 9076870068535266164902) (lf 16107307120)) (node (lf 385069) (lf 1794243) (lf 1080995317913796782) (lf 12080144436)))) (node (node (node (node (lf 1597573) (lf 15772074038) (lf 1597573) (lf 1597573)) (lf 7315267629) (lf 15906480269) (lf 1085498367919587504)) (node (node (lf 113810124972175) (lf 16913358972) (lf 113810124972175) (lf 113810124972175)) (lf 12550840499) (lf 990910679573102740) (lf 139104060407996)) (node (lf 118209782145159) (lf 12819325083) (lf 14967054545) (lf 3260747)) (node (lf 56628003282983) (lf 125908377247941) (lf 876643) (lf 11274616867))) (node (node (node (lf 11074084997) (lf 1597547) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 14966972615) (lf 2056419)) (node (lf 3422740499) (lf 101716973625493) (lf 9076798002144061472918) (lf 3326211)) (node (lf 761883) (lf 12685058221) (lf 59380406698052) (lf 3342691)) (node (lf 127005338427527) (lf 98530627489893313900199942) (lf 110016824881924623630434348) (lf 15301640227))) (node (node (node (lf 9597689991) (lf 16912449608) (lf 9597689991) (lf 9597689991)) (lf 12819226767) (lf 14027432081) (lf 136905775325369)) (node (lf 3556941843) (lf 105015777091751) (lf 14832853147) (lf 3309863)) (node (lf 417827) (lf 860289795624386718) (lf 56631493189671) (lf 11275468840)) (node (lf 128105521160359) (lf 43985364615176) (lf 62129856897103) (lf 13087604776))) (node (node (node (lf 4899282953) (lf 126459138850916) (lf 4899282953) (lf 4899282953)) (lf 132503030833321) (lf 8043744303020015894674) (lf 1135045110511911098)) (node (lf 116560313360516) (lf 136901614297257) (lf 14832804045) (lf 3277119)) (node (lf 88253503491431971867082756) (lf 1614019) (lf 128108608659625) (lf 1335454)) (node (lf 876591) (lf 5436448837) (lf 62129856946257) (lf 117659824472116))))) (node (node (node (node (node (lf 155653) (lf 131953475846196) (lf 155653) (lf 155653)) (lf 1532077) (lf 7315628109) (lf 62129789829168)) (node (node (lf 92368171745412) (lf 138553766936676) (lf 92368171745412) (lf 92368171745412)) (lf 132503030800529) (lf 50583239802900) (lf 68727664771132)) (node (lf 5838659591) (lf 1116994424628740264) (lf 6376087639) (lf 3195205)) (node (lf 99517145063557) (lf 46734412161093) (lf 132506789388457) (lf 1597598))) (node (node (node (lf 1597587) (lf 1597512) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 7449747535) (lf 1007715)) (node (lf 927837190414786694) (lf 1482805) (lf 51682885648454) (lf 8188182590)) (node (lf 172041) (lf 1548349) (lf 14899970256) (lf 3244369)) (node (lf 56628540137479) (lf 954875284410613892) (lf 2056427) (lf 12215148598))) (node (node (node (lf 11074183301) (lf 16644595832) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 16040714383) (lf 1728691)) (node (lf 12013707411) (lf 846777897163456660) (lf 16711885013) (lf 3277079)) (node (lf 761917) (lf 1564735) (lf 130307766132933) (lf 3211631)) (node (lf 1384489) (lf 127007486173319) (lf 139104396091597) (lf 1925155))) (node (node (node (lf 13355835527) (lf 15772319828) (lf 13355835527) (lf 13355835527)) (lf 62125695688745) (lf 6107603027) (lf 1121531562716496056)) (node (lf 3556941829) (lf 7010591510958326464662) (lf 1810525) (lf 3260715)) (node (lf 1859747) (lf 104466222612656) (lf 60480052314150) (lf 1179720)) (node (lf 128105521160329) (lf 1695949) (lf 7449927727) (lf 126455112319016)))) (node (node (node (node (lf 286727) (lf 13087719478) (lf 286727) (lf 286727)) (lf 1925295) (lf 15906513101) (lf 132507192107217)) (node (node (lf 112711552868493) (lf 136354877866086) (lf 112711552868493) (lf 112711552868493)) (lf 3691421747) (lf 119311307530389) (lf 139105067180221)) (node (lf 10256777044238822162438) (lf 4228341811) (lf 14967070879) (lf 3211591)) (node (lf 125905692565637) (lf 55530236715013) (lf 1080992019110461608) (lf 15302115428))) (node (node (node (lf 2483101701) (lf 14362894422) (lf 2483101701) (lf 2483101701)) (lf 11611185293) (lf 7449862223) (lf 811059)) (node (lf 7674638247921714299016) (lf 32988906012692) (lf 119311441748119) (lf 3162371)) (node (lf 120409073901723) (lf 4094074925) (lf 6913040483) (lf 3244383)) (node (lf 100617059377319) (lf 47834058006599) (lf 62129722662957) (lf 1597603))) (node (node (node (lf 1105927) (lf 14362001480) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 62127843418185) (lf 16712130743)) (node (lf 12013756563) (lf 34638307581975) (lf 6241869907) (lf 3227941)) (node (lf 999903581552459926) (lf 12819325111) (lf 1062977070778040516) (lf 3342703)) (node (lf 26391030841380) (lf 44535120453701) (lf 130307497500845) (lf 16107462768))) (node (node (node (lf 7305658333200028598407) (lf 125358687682646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702697) (lf 6107586579) (lf 8389615707)) (node (lf 5704687637) (lf 9076653869361651826838) (lf 68725718556749) (lf 3211569)) (node (lf 55528357437477) (lf 12752191664) (lf 9076870068535266394278) (lf 15436218470)) (node (lf 8560118005452542083208) (lf 1695939) (lf 132507191861423) (lf 136350717116456)))) (node (node (node (node (lf 1106053) (lf 125356540198966) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 13758931085) (lf 132507057856689)) (node (node (lf 112161729912964) (lf 16643981419) (lf 112161729912964) (lf 112161729912964)) (lf 3691405331) (lf 990910679573217428) (lf 139105000063164)) (node (lf 100615985488007) (lf 12685107355) (lf 122610245099679) (lf 3162443)) (node (lf 8412526040113556504708) (lf 97926090784102505085681668) (lf 1925227) (lf 16107421808))) (node (node (node (lf 4630814725) (lf 15436636262) (lf 4630814725) (lf 4630814725)) (lf 15906218125) (lf 14966989007) (lf 2023651)) (node (lf 1204243) (lf 99517816152213) (lf 8191327264458147414166) (lf 3252619)) (node (lf 119859250946194) (lf 12685107381) (lf 1876069) (lf 3195235)) (node (lf 127005875314855) (lf 56629748359175) (lf 68726792429645) (lf 14228414548))) (node (node (node (lf 2617434119) (lf 1925192) (lf 2617434119) (lf 2617434119)) (lf 12819226791) (lf 14027448465) (lf 1117028512710705334)) (node (lf 172051) (lf 34088551759894) (lf 4501428942933745877018) (lf 3211559)) (node (lf 1335331) (lf 12819226783) (lf 1062977070777794724) (lf 1294480)) (node (lf 97318121824421) (lf 360328107062231048) (lf 9298226494919463764140) (lf 98967321215016))) (node (node (node (lf 40134925950983) (lf 131955757547606) (lf 40134925950983) (lf 40134925950983)) (lf 16174686383) (lf 14295916691) (lf 16980599003)) (node (lf 98966046916740) (lf 136901614297269) (lf 14832853205) (lf 3309875)) (node (lf 29140078338053) (lf 581699) (lf 9076870067985174806694) (lf 16644178040)) (node (lf 368675) (lf 1925339) (lf 1080995317913600174) (lf 13087703092)))) (node (node (node (node (lf 1204359) (lf 131953610063926) (lf 1204359) (lf 1204359)) (lf 4094009381) (lf 8707854109071898083468) (lf 8892402629997261095088)) (node (node (lf 113811198713999) (lf 136355548954736) (lf 113811198713999) (lf 113811198713999)) (lf 12148170899) (lf 1761367) (lf 8255299679)) (node (lf 819742003734659206) (lf 16845889723) (lf 14832836817) (lf 3293515)) (node (lf 30239321546759) (lf 117111747289221) (lf 1007723) (lf 11275624488))) (node (node (node (lf 13221568645) (lf 1925315) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 16040714439) (lf 2056403)) (node (lf 5570224147) (lf 846777897163571364) (lf 9076798001593970114710) (lf 3350935)) (node (lf 4093861909) (lf 16980091061) (lf 59380406698020) (lf 3178861)) (node (lf 127005875298439) (lf 98531217785703672605851654) (lf 110016824868412175078228012) (lf 15302156388))) (node (node (node (lf 10134560903) (lf 117661971955796) (lf 10134560903) (lf 10134560903)) (lf 16040583343) (lf 16174948497) (lf 136904835801273)) (node (lf 46732801122323) (lf 101717107859607) (lf 14967070931) (lf 3326247)) (node (lf 811043) (lf 12819341497) (lf 61029808136231) (lf 12080775220)) (node (lf 128104984289445) (lf 745549) (lf 62129856897071) (lf 11274879016))) (node (node (node (lf 9740205152082650513412) (lf 15301697636) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 11879686289) (lf 1744981) (lf 2072701)) (node (lf 1237015) (lf 12416622761) (lf 16980353237) (lf 3309887)) (node (lf 88255274378863047984037892) (lf 1630403) (lf 136905372803303) (lf 11275583528)) (node (lf 876603) (lf 6241787981) (lf 62129856946225) (lf 125356405981236))))) (node (node (node (node (node (lf 286725) (lf 136351522422836) (lf 286725) (lf 286725)) (lf 1925293) (lf 3984911095072614285324) (lf 62129789599792)) (node (node (lf 92368641532038) (lf 15435915366) (lf 92368641532038) (lf 92368641532038)) (lf 16174686353) (lf 46734747664404) (lf 563017030879117372)) (node (lf 5838921751) (lf 1531963) (lf 6376054863) (lf 3227973)) (node (lf 125906229469349) (lf 55530505183301) (lf 136904835899561) (lf 1294408))) (node (node (node (lf 873787397950718084) (lf 14227767363) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686285) (lf 6375989319) (lf 1007699)) (node (lf 927837191354310790) (lf 29140480991253) (lf 51682885648406) (lf 8188051518)) (node (lf 1476558856) (lf 4094124085) (lf 14899937488) (lf 3342673)) (node (lf 88858040197222780681601030) (lf 1026932878448541828) (lf 1941613) (lf 548899))) (node (node (node (lf 13221666949) (lf 16912449603) (lf 13221666949) (lf 13221666949)) (lf 4228243471) (lf 8781650092566125265038) (lf 1126035161941164210)) (node (lf 14161191059) (lf 1499191) (lf 136354006221012) (lf 3326231)) (node (lf 105014031999119) (lf 4228341815) (lf 130307766132901) (lf 3244399)) (node (lf 26940786663461) (lf 127008023044231) (lf 139104396091565) (lf 1335403))) (node (node (node (lf 11208417415) (lf 131955623329876) (lf 11208417415) (lf 11208417415)) (lf 62125695672361) (lf 5704933395) (lf 136904768684216)) (node (lf 5704425477) (lf 9076653869361651925158) (lf 68725718605909) (lf 3309867)) (node (lf 1351717) (lf 104466222612656) (lf 128108608413863) (lf 14228258900)) (node (lf 6789194545579406164104) (lf 1679555) (lf 110620845065368920025317422) (lf 11275165736)))) (node (node (node (node (lf 548871) (lf 12214403126) (lf 548871) (lf 548871)) (lf 1532067) (lf 14027432077) (lf 132507192107185)) (node (node (lf 112711552835717) (lf 138553901154406) (lf 112711552835717) (lf 112711552835717)) (lf 3959857203) (lf 121510599237829) (lf 139105067049149)) (node (lf 100615985488019) (lf 4501284810151336230938) (lf 14967038159) (lf 3227975)) (node (lf 125906229436549) (lf 55531042086981) (lf 1117020816129425576) (lf 15436333158))) (node (node (node (lf 4630585349) (lf 15301640259) (lf 4630585349) (lf 4630585349)) (lf 15906218149) (lf 7449731087) (lf 679987)) (node (lf 936845489248256140) (lf 29140413874196) (lf 119311441649815) (lf 3187075)) (node (lf 120409073868947) (lf 68723570810925) (lf 106993846205060452603936802) (lf 3293535)) (node (lf 96218610196615) (lf 56630151028807) (lf 68727060930637) (lf 589859))) (node (node (node (lf 1543577607) (lf 15301640264) (lf 1543577607) (lf 1543577607)) (lf 12819243183) (lf 1513254010252525640) (lf 16577781975)) (node (lf 14161240211) (lf 34088551858214) (lf 8255152219) (lf 3309861)) (node (lf 999903581552459918) (lf 12819325087) (lf 1062977070778040484) (lf 3252619)) (node (lf 22542538801160) (lf 40136939708425) (lf 139104127393965) (lf 16644333688))) (node (node (node (lf 1122313) (lf 126458199326806) (lf 1122313) (lf 1122313)) (lf 97318524493969) (lf 102157552558725185994768402) (lf 8389615675)) (node (lf 46732801122309) (lf 9076653868811560468630) (lf 6241820749) (lf 3326257)) (node (lf 29139809902597) (lf 12617973936) (lf 8781695141208057757862) (lf 1179755)) (node (lf 8560118009301034123400) (lf 1794255) (lf 131407143362735) (lf 138549740404776)))) (node (node (node (node (lf 1204357) (lf 126456051843126) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 15906611405) (lf 132507057660081)) (node (node (lf 87420906365063) (lf 16644923512) (lf 87420906365063) (lf 87420906365063)) (lf 92484965266054652776169490) (lf 972894631594852500) (lf 139104999932092)) (node (lf 118208171532423) (lf 16845873339) (lf 122609976598687) (lf 3195211)) (node (lf 1368103) (lf 97926681079912863791333380) (lf 893035) (lf 16644292728))) (node (node (node (lf 9463472261) (lf 876611) (lf 9463472261) (lf 9463472261)) (lf 8707709976289488437388) (lf 16040730831) (lf 2023635)) (node (lf 1543675923) (lf 103916265447589) (lf 9076798002144061571222) (lf 3260675)) (node (lf 221205) (lf 16980091067) (lf 55531981545509) (lf 3228003)) (node (lf 127004935774343) (lf 56630687948871) (lf 68726792429613) (lf 14362001443))) (node (node (node (lf 4764917767) (lf 16107044936) (lf 4764917767) (lf 4764917767)) (lf 11745419407) (lf 132505178595473) (lf 2039929)) (node (lf 3556941843) (lf 101717107957927) (lf 14967087323) (lf 3227943)) (node (lf 303139) (lf 105015911309471) (lf 1892455) (lf 1179683)) (node (lf 101716705222823) (lf 40136872591368) (lf 1957999) (lf 100066832859176))) (node (node (node (lf 2751537157) (lf 136353804124246) (lf 2751537157) (lf 2751537157)) (lf 132503030849681) (lf 14698602707) (lf 16980598971)) (node (lf 116558232961156) (lf 12416639145) (lf 16980353243) (lf 3211583)) (node (lf 55528894341157) (lf 680003) (lf 132506789404901) (lf 16912613500)) (node (lf 483373) (lf 1053962173398220994) (lf 1076488969238724782) (lf 12080185396)))) (node (node (node (node (lf 1335431) (lf 136351656640566) (lf 1335431) (lf 1335431)) (lf 7315234853) (lf 1695823) (lf 1085498367919390896)) (node (node (lf 96217938911367) (lf 138554572243056) (lf 96217938911367) (lf 96217938911367)) (lf 12550856883) (lf 52232641470535) (lf 8255168575)) (node (lf 963857191810515078) (lf 12550824091) (lf 122060556402896) (lf 3342667)) (node (lf 56628540153895) (lf 125907840311429) (lf 1941739) (lf 12080021539))) (node (node (node (lf 10000375941) (lf 16107044931) (lf 10000375941) (lf 10000375941)) (lf 7449485359) (lf 13893165199) (lf 2056371)) (node (lf 3025491222364862709779) (lf 846777897163571348) (lf 14564384981) (lf 3227913)) (node (lf 499733) (lf 16980091053) (lf 55531914428452) (lf 3244397)) (node (lf 6715398561535624495238) (lf 98531217821735768159698950) (lf 139104396091621) (lf 15435874339))) (node (node (node (lf 11208302727) (lf 125358553464916) (lf 11208302727) (lf 11208302727)) (lf 16040452239) (lf 1080978823360118928) (lf 136905708339416)) (node (lf 172037) (lf 135802102669463) (lf 14698569883) (lf 3162411)) (node (lf 1351843) (lf 12819341489) (lf 60480052543558) (lf 12214992950)) (node (lf 101716168319113) (lf 876623) (lf 7584211023) (lf 116559507521576))) (node (node (node (lf 92918464454791) (lf 15772450916) (lf 92918464454791) (lf 92918464454791)) (lf 16174686381) (lf 51132995624981) (lf 68726792364093)) (node (lf 3691175955) (lf 16711622837) (lf 16980353229) (lf 3326271)) (node (lf 88255274414894044026257412) (lf 1728707) (lf 132506789404841) (lf 12080889908)) (node (lf 10994736881380318609442) (lf 7315529805) (lf 62129856716849) (lf 126455917625396))))) (node (node (node (node (node (lf 548869) (lf 138550545711156) (lf 548869) (lf 548869)) (lf 1433763) (lf 14027432133) (lf 62129655382064)) (node (node (lf 92368641532036) (lf 15772467302) (lf 92368641532036) (lf 92368641532036)) (lf 8855234388183685070992) (lf 414377900465750036) (lf 68726725247036)) (node (lf 47832446984211) (lf 4228358203) (lf 1576312102422495310) (lf 3293509)) (node (lf 125905424130181) (lf 55531042054213) (lf 136905372803241) (lf 14228373588))) (node (node (node (lf 1089541) (lf 14228676692) (lf 1089541) (lf 1089541)) (lf 15906250925) (lf 7449731143) (lf 1007667)) (node (lf 792713258540826760) (lf 33538661720085) (lf 47834259308566) (lf 7382745150)) (node (lf 1269787) (lf 68723570860085) (lf 14765719760) (lf 3277139)) (node (lf 88859811084653856798556166) (lf 1026937276495052932) (lf 68727060930661) (lf 1597475))) (node (node (node (lf 13221798021) (lf 16913031292) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 1712209) (lf 16712130791)) (node (lf 10403111059) (lf 34638307680295) (lf 1794139) (lf 3178789)) (node (lf 855771350710796430) (lf 4228309039) (lf 128108474179749) (lf 3285391)) (node (lf 22542605918217) (lf 963883583311200390) (lf 139104127590605) (lf 1925283))) (node (node (node (lf 13355901063) (lf 136353669906516) (lf 13355901063) (lf 13355901063)) (lf 1369121227842879528) (lf 6107619411) (lf 2056315)) (node (lf 5704687637) (lf 9076653869361651925142) (lf 6241869909) (lf 3326251)) (node (lf 29140078370853) (lf 12752224440) (lf 131407143297191) (lf 14362476630)) (node (lf 8560118009301034123428) (lf 1794253) (lf 132507192058063) (lf 15771959336)))) (node (node (node (node (lf 286739) (lf 116560447045686) (lf 286739) (lf 286739)) (lf 1925307) (lf 14832738501) (lf 132507191877809)) (node (node (lf 94567664820356) (lf 16107044971) (lf 94567664820356) (lf 94567664820356)) (lf 3557187603) (lf 121510330671253) (lf 139104127525053)) (node (lf 118208171532435) (lf 12819341499) (lf 14967038111) (lf 3293511)) (node (lf 6641602578041397330052) (lf 46734412128261) (lf 1117024664621465768) (lf 1294443))) (node (node (node (lf 2483200005) (lf 15302418532) (lf 2483200005) (lf 2483200005)) (lf 12684992653) (lf 4058707078566841466894) (lf 67076786634802)) (node (lf 936845489248256136) (lf 32988905898004) (lf 135804250415255) (lf 3195139)) (node (lf 102265185853586) (lf 8389107765) (lf 15504023779) (lf 3318163)) (node (lf 127005338443943) (lf 56630687899719) (lf 68727060930605) (lf 1335368))) (node (node (node (lf 2617319431) (lf 15435874376) (lf 2617319431) (lf 2617319431)) (lf 11879702671) (lf 1513271052884099148) (lf 16577781943)) (node (lf 7748434236364146507923) (lf 34088551858198) (lf 6376087635) (lf 3326245)) (node (lf 999903581552427150) (lf 12819292335) (lf 1044961022799544484) (lf 3187075)) (node (lf 26391030841352) (lf 44535120453641) (lf 8855504637150434525356) (lf 16912449571))) (node (node (node (lf 2751537159) (lf 14362173526) (lf 2751537159) (lf 2751537159)) (lf 132503030849705) (lf 14430150867) (lf 1007707)) (node (lf 117110136283283) (lf 12416639157) (lf 8389369941) (lf 3227955)) (node (lf 55528894308389) (lf 1597507) (lf 9076843046387410583718) (lf 1925264)) (node (lf 8560118009301034107016) (lf 1925327) (lf 1080995317913796814) (lf 100067638165556)))) (node (node (node (node (lf 1335429) (lf 12214689846) (lf 1335429) (lf 1335429)) (lf 4094042157) (lf 14832738445) (lf 1085498367919587536)) (node (node (lf 96217938927759) (lf 16912449643) (lf 96217938927759) (lf 96217938927759)) (lf 12282405043) (lf 990909030104334484) (lf 1139548160517701820)) (node (lf 118209782210711) (lf 12819325107) (lf 14967087321) (lf 3244363)) (node (lf 30239724216359) (lf 97926681115943859833552900) (lf 909419) (lf 16912728188))) (node (node (node (lf 10000343173) (lf 1925187) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 14027448463) (lf 2023603)) (node (lf 3422724115) (lf 103916265447573) (lf 9076770979996205891734) (lf 3293443)) (node (lf 499739) (lf 139100906021045) (lf 59930162274341) (lf 3309923)) (node (lf 127005875364007) (lf 56630687883271) (lf 110016382146554406048989228) (lf 14362632278))) (node (node (node (lf 4765048839) (lf 16643981384) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 16174948557) (lf 136905775456441)) (node (lf 5704425491) (lf 101717107957911) (lf 14832853203) (lf 3260711)) (node (lf 319523) (lf 105015642808479) (lf 61029808365639) (lf 1335440)) (node (lf 128104984289447) (lf 43985364631560) (lf 7584211047) (lf 11274838056))) (node (node (node (lf 4899020805) (lf 138552827412566) (lf 4899020805) (lf 4899020805)) (lf 11879686313) (lf 14430134419) (lf 16846119099)) (node (lf 116560313360530) (lf 16711622839) (lf 139103053766869) (lf 3244351)) (node (lf 55528894275589) (lf 811075) (lf 136904835916005) (lf 1294371)) (node (lf 385059) (lf 1679437) (lf 1974385) (lf 116560312827956)))) (node (node (node (node (lf 1597575) (lf 138550679928886) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 5436465223) (lf 1085498367650955440)) (node (node (lf 113811198697607) (lf 138555109113976) (lf 113811198697607) (lf 113811198697607)) (lf 12282388627) (lf 52232641470487) (lf 7449862207)) (node (lf 963870385950048390) (lf 16845856923) (lf 122060556402896) (lf 3178833)) (node (lf 56627600613383) (lf 125908377182341) (lf 1958123) (lf 12080930868))) (node (node (node (lf 11074117765) (lf 16107724912) (lf 11074117765) (lf 11074117765)) (lf 4228243495) (lf 16040845519) (lf 1859795)) (node (lf 10134659219) (lf 828761849185206420) (lf 136903762043093) (lf 3326217)) (node (lf 761877) (lf 139100905971885) (lf 59380406452260) (lf 3309933)) (node (lf 8486285992611741450374) (lf 127008023109831) (lf 132507057823949) (lf 15436374118))) (node (node (node (lf 13355786375) (lf 126458065109076) (lf 13355786375) (lf 13355786375)) (lf 8781505959783715618958) (lf 1728595) (lf 136905708339384)) (node (lf 434197) (lf 100617327796375) (lf 16846119067) (lf 3195179)) (node (lf 1368227) (lf 12819308721) (lf 60480052543526) (lf 1179715)) (node (lf 128105521160357) (lf 876635) (lf 7584210991) (lf 117659019165736))) (node (node (node (lf 92918464454789) (lf 131956697071716) (lf 92918464454789) (lf 92918464454789)) (lf 11879653521) (lf 51132995510293) (lf 68727664902236)) (node (lf 5838659603) (lf 136901614280873) (lf 1135028616763703500) (lf 3350935)) (node (lf 99517413531813) (lf 1859779) (lf 136904835915945) (lf 12215107638)) (node (lf 1433773) (lf 6241755205) (lf 62129722499121) (lf 12080472116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbaa450c3af0945 0xb9a171c2e30c6e 0x19a435242eb852e 0x229623084a49147) (w 0x229e33f86250901 0x22a62d383870a7d 0xaaa455c6250d49 0x22be14588ad81ce)) (q (w 0x7f41a381970599 0x1acc36386e102f6 0x4435586b10d5a 0x22ce12e80a29163) (w 0x22d631b86410ad5 0x124c2de80450749 0x11c433986910922 0x144428583f4916f))) (q (q (w 0x22ee31684a49173 0x22f6348863b0925 0x120a45fc28b059d 0x18d425c48c188c2) (w 0x37c15544b38966 0xa7c14e81328973 0x1b5e3a386d69187 0x200c40385bd0ff5)) (q (w 0x231e3188690918b 0xd361a683530421 0x1c52464c52b0ab9 0x18a429e48cb8ea2) (w 0x233e32882e6919b 0x12d2468c6690d41 0x189435048d38a1e 0x121246bc4a311ab)))) (q (q (q (w 0x19a435148d988c2 0x61443e821091b7 0x84246ec15d02fe 0x18dc15e48df82fe) (w 0x238e13b821091c3 0xb32472c28b0559 0xdb2120c2450482 0x16f434c42458502)) (q (w 0x23a60c282ba91cf 0xf84372872f0e35 0x192433048eb83fa 0x23be0d882e891db) (w 0xaf2478c64b0cc1 0x235a479c0ef0536 0x1a52214c429085a 0xc8c34a442d8676))) (q (q (w 0x1b9a47ac4e311af 0xb8a373c1fd0d76 0x14f247bc3510362 0x19d410848f98c56) (w 0x23f62eb86a691f7 0x842362c6bb0d89 0x210c01248ff8442 0x6ac17148438f9a)) (q (w 0x240e17f865e9203 0x24160ae815f03d5 0x1a92483c5a50d31 0x19cc27049098c4e) (w 0x243606081469217 0x7f2487c62d0909 0x1e0c01246e58dca 0x194417447838ef2))))) (q (q (q (q (w 0x57c0b087a31223 0x245633486829227 0x191248bc6690d01 0x18b415549198cee) (w 0xf8446587429237 0x1d34358491d8bca 0x248600886e1123f 0x152c2a7822d0ba1)) (q (w 0x89c11681ee9247 0xcfc10849258ba2 0x247c38b4927866e 0xafa48fc3e10022) (w 0xa2c15448df91be 0x24ae3a687169253 0x1a02496c6230a75 0xa5c15f492f8646))) (q (q (w 0x24ce2e3854c9263 0xb3249ac62b0599 0x1aec35c49378516 0x33e14d80ce8d73) (w 0x120435dc6290a71 0xd5411482109273 0xa5c17582bf057a 0x24f614e86449277)) (q (w 0x72a49fc0c7023d 0xa74108494182de 0x2516334867e9287 0x19124a3c6290909) (w 0x3ac24149498ce6 0x25360b7853e9297 0x185a4a7c32306d1 0x19724a8c61f044e)))) (q (q (q (w 0x25442e94953897e 0x7540de49518c2e 0x16bc34041d58496 0x255e03c83d692ab) (w 0x12024acc34106c9 0x1ac4008495b870e 0xc8c45746b18d66 0x94c12583648d67)) (q (w 0xab4316848292bb 0x94c125836892bf 0x187c20585d292c3 0xe1c1ea49638c32) (w 0x259e223861e92cb 0x25a642685a710a9 0xf5248cc4751231 0xe1c3fd496b80f2))) (q (q (w 0xe1c406496d8fea 0x100433f496f9026 0x6dc4a182e692e3 0x39c3f7494382be) (w 0x25d6070848892e7 0xaea4bbc0d10911 0xa5c4004979852e 0x25f60d7821092f7)) (q (w 0x17ec1b183430d45 0x39c472497f84c2 0x248649081fc9303 0x7f24c1c5a50cfd) (w 0x189433f46e18dc2 0x6cc40649858906 0x188c29c49878fb6 0x1c5e38b83e09313)))))) (q (q (q (q (q (w 0x237a4c5c3330421 0x237e2d1863d062a 0x12044c6c6250d05 0x26461c383d0931f) (w 0xaf24c9c90f0559 0x8a415e49958086 0x266607382ac932f 0x25e24cdc0cb0541)) (q (w 0x1e43ac499d85e6 0x268617982ea933f 0x424d1c5c90a99 0x732355c6ad0d56) (w 0xc8c1b146ad80f2 0x57c0ea49a584c2 0x269e17b881083ab 0xb424d4c28b05a1))) (q (q (w 0x153a4d5c4a70c5a 0x5bc0e649ad873e 0xaac3138682935f 0x26ce07d814e9363) (w 0x53a4dac079135d 0x1a1249fc14d127e 0x3ec16846858cd2 0x26e619788ac936f)) (q (w 0x19fa4ddc0c10291 0x11bc25a49bd8b4e 0x2706271867e937f 0xc7e18f831d0c89) (w 0x270e2d7832d0d01 0x232e1f088cb0e51 0x262a4e2c2550145 0xbcc32f498b8672)))) (q (q (q (w 0x153c208854c938f 0x272e218851e9393 0x12524e6c5a50a99 0x13bc34149cf88de) (w 0x18ac29d49d1865e 0x13bc46049d3855a 0x73a4ebc0eb13ab 0x7408e49d980f2)) (q (w 0x18a42ae49db8042 0x9c44c549dd894e 0x27524efc36b06ce 0x151415d49e181c2) (w 0x2fc07a49e38d26 0x23b626088ec93cb 0x1a4c31e82210575 0x13bc24149e7844e))) (q (q (w 0x27ae04b80ae93d3 0x19824f6c5d70d41 0x15ec32f49ef8986 0x14bc2b749f18c8e) (w 0x4724f9c6470aee 0x12c24fac0150026 0x26544ce49f78a1a 0x12f44e74995852e)) (q (w 0x11d428484b093f3 0x14e4311867e93f7 0x27fe07089e893fb 0x262a500c0790ec5) (w 0x1542501c33b1132 0x175c2b14a058702 0x1c0a504c3af140f 0x64415d47038ea2))))) (q (q (q (q (w 0xba2505c2030532 0x17ca506c06700d2 0x178c4754a0f8876 0x13bc48a4a118bc2) (w 0x15aa50ac3291427 0x6742b14a178a5e 0x157a50dc5d71433 0x287e2958a1d8bae)) (q (w 0x180a510c5d70ab9 0x22e43be4a238bae 0xd3245cc7f31002 0x28961b3836d04fa) (w 0x1492513c96d0909 0x143c2924a2988a2 0x114428685249457 0x28be2d38680945b))) (q (q (w 0x14fa518c3a90ae5 0x3ec1744a338b4e 0x15dc3314a35832a 0x15ec3324a378c8e) (w 0x28ee125836a9473 0x28f619c898b069a 0xd9c1b6827b0699 0x9c404b825e947f)) (q (w 0xce44c58a3d069a 0x9f41084a3d947e 0xd9c1b6834b069e 0x290e0db82e49483) (w 0x3d2522c3af0951 0x4c00d869509f6 0x29261a58210948f 0x14f24dfc4bd137d)))) (q (q (q (w 0xe41614a4b8702 0x16f43494a4d806e 0x21942eb885e949f 0x21cc1d7885494a3) (w 0x29561d784a694a7 0x15ba47fc24d11fd 0xa6447f4a5780be 0x29661b682bd0586)) (q (w 0xaea52dc03b0a9d 0xe041ec4a5d8c82 0x298632082be94bf 0x24a531c40b0a4d) (w 0x1ae40084a658832 0x15d4326856e8d73 0xd0c1b34a678a5e 0x29ae139898a94d3))) (q (q (w 0xb92536c34d0efd 0xba251dc34f1476 0xd3c4c54a6f8376 0x158a538c36d06d6) (w 0x63415f4a73875e 0x29de12b82e494eb 0xa5c175825305d1 0x29ee2d2861c94f3)) (q (w 0x290a53ec52b0abd 0x193c1754a7f8c9e 0x265e4cb82be9503 0x2a0e0ca834305c5) (w 0x53a542c3150c89 0xd5c1718a8784aa 0x2a2e12582e29513 0xebc546c52b0ac1))))))) (q (q (q (q (q (q (w 0x2a461168698951f 0xdaa549c3231425 0x4c07a4a95869a 0x1941724a978036) (w 0x2a6e27d84929533 0x2a7619e83350421 0x27a254fc52f0aa1 0x8241a04aa181d6)) (q (w 0x14bc2b4434183fe 0xd3c545836a9547 0x2a961a882e29517 0x1c12553c5430d21) (w 0x24ae1ca83e11256 0x2902554c5a70b5a 0xdb2535ca7114d6 0x1542538c33904fa))) (q (q (w 0x2ab63488aab8c72 0x296431e859d0d25 0x296619d8367057a 0x2abe42c83871105) (w 0x2712459c4431165 0x58415049c580c2 0x19e62d186788543 0x17ba2fac59f0be9)) (q (w 0x167c2f845ef8b3e 0xf261bd83c88be3 0xf1a298c37f0a61 0xde41d043c786f6) (w 0x11e61be84788743 0xe921d1c3790745 0xde41d343a586f2 0x6f60af81bc874f)))) (q (q (q (w 0x6fa0e0c15f0381 0x167c2f941bf82be 0x173e2ce85ce8be7 0x174a2e8c59d0ba1) (w 0x5740c845d38b3a 0x63e0ae818e8323 0x26820c9c15d0325 0x19244a949a18c96)) (q (w 0x266e18e899a92a7 0x23fa4e3c64b138d 0x167c50748ff82ba 0x16ee2ca85ba941f) (w 0x16da2dcc5950b71 0x55c0d245b78b2a 0x6a60ab81a8834b 0xa520d3c157034d))) (q (q (w 0xdd4236429582b2 0xe5e1b8839688db 0xee21cac3710729 0xdcc1de43b986e6) (w 0xeee1b983ba877b 0xe4a0bcc15502f1 0x165c2f2439386e2 0x14b62cc852c8bcb)) (q (w 0x5f20bdc15502f5 0x44c47b417d82aa 0x2656179899491ef 0x279a478c2fd11e1) (w 0x193c4a149e7867e 0x24962ce89249287 0x22da505c20d1415 0x141421448b787e2))))) (q (q (q (q (w 0x2aa62ca8aa88853 0x24ea508c5971421 0x2064536493b94f2 0x22c60aa88b094db) (w 0x4235bc6b70021 0x1ad400846af8d5e 0x1ad636e81fc8023 0x7f236ec6df03f9)) (q (w 0x1bbc14a41fd8dc6 0x1b8e37882948dbf 0xf8214ac6f30529 0x1c541f046ef8e26) (w 0x1bce38c83e08de3 0xf82389c71b07c1 0x1c9c23643e18e3a 0x1c5639a852c88db))) (q (q (w 0x14b238cc7390a59 0x1cdc296471b8e66 0x1b063a786c08a5b 0x1ad2368c74f0da1) (w 0x1d3c37746b58e9e 0x1b263a886c88ddf 0x1b72357c7510d5d 0x1d4437846dd8ea2)) (q (w 0x1c6e3a8871a8de3 0x1b2a35ec74d0d79 0x1d3436a46cb8e9a 0x1c163a687048dab) (w 0x1b7a386c74d0e19 0x1d3438a46df8e9a 0x463a380108e2b 0x1bca0fec74703f9)))) (q (q (q (w 0x1cbc38346f38e8e 0x1c3e397870e8e0f 0x1ada38ec72f0e59 0x1cbc38946b78e5e) (w 0x1bf637f86fc8e27 0x1b6a367c6ff0d9d 0x1bfc35f46db8dfe 0x1bb637f86ec8d7f)) (q (w 0x9237fc83b0049 0xdf401243eb87d6 0xde61bc802486fb 0x92393c7a70049) (w 0xdbc012472d9072 0xdee1bd802486df 0x921bfc37f0049 0xfc401243e587ca))) (q (q (w 0x1cbe3ec802487e3 0x92399c82f0049 0x209c01247359046 0x1ce642380248e6f) (w 0x923a3c83f0049 0x202c012474d9056 0x1d4641980248e9f 0x923d3c7f30049)) (q (w 0x8c1fa40258ec2 0x1d863d583f48047 0xfd200cc01907e9 0x1f1c3b0401f803e) (w 0x1bfe3e386fe87eb 0x266a298c1630a61 0x54c393476182c2 0x1cb63e2872c8e4f)))))) (q (q (q (q (q (w 0xdfa1b7c7a906dd 0xbd447b437f82c6 0x1c660ad87188f57 0x1c6a296c15b0a59) (w 0x56c38a471b82b6 0x1cbe3cd872e8e2b 0x1cd2399c7bb0e65 0x1ecc39b47c78f5e)) (q (w 0x1ce63e887388e6f 0x1d323a3c7cb0e8d 0x1e8c3a7474d8f6e 0x1d463df87508e9f) (w 0x923d3c79f0f4d 0x250c17140258eae 0x1f661f388b68eaf 0x29b23f9c3711551))) (q (q (w 0x5bc4e9480b8f46 0x5bc47c82a89047 0xa3c1468920904f 0xabc155816d1057) (w 0x7c0118842905f 0x15ba419c8950032 0x20ee0d988398c9e 0x20fe2e782310d29)) (q (w 0x124c24c84110c76 0xaaa423c4fb117a 0xa6c15f48b78516 0xebc3fe48f7830a) (w 0xec435849438fea 0x266e25284a908d2 0x274e40185d70ff9 0x1a42554c183057d)))) (q (q (q (w 0x5bc154483f907e 0x9c413d8a489563 0xdaa524c36d06ce 0x2a741388ab3869e) (w 0xe0424b4ab59492 0x28bc3138ab0956f 0x2aee2ea86a29573 0x2af631c86670ae6)) (q (w 0xa6455fc0430575 0x9341088a0b9416 0x29641b6836713ce 0x2b0e38083929583) (w 0x2b162328463123d 0x18a416181650a79 0x2b1e244848101a2 0xaec20a822d0b9d))) (q (q (w 0x18c431b86930d2a 0x243e48782aa9593 0x1a6434a822711f5 0x192425f866091f7) (w 0x6640cf89209597 0x2b0619d8ac09243 0xaf4021822d0321 0x1a6434a863d0576)) (q (w 0x5940ca81ca959b 0xa6450582bc959f 0x9ec13882109417 0x2b4607e86b084f7) (w 0x157a569c34306c5 0x2b5629585d7033a 0x29f256bc63b096d 0x165c3014ad9833a))))) (q (q (q (q (w 0x5540e54adb8b2a 0x9ec3b94add82ae 0x9ea44ac7cd112a 0x2b7e3ae88190f46) (w 0xdc4570c0e10909 0x42c00886c295c7 0x1c4c39f85ba8d87 0x2b9e231848295cb)) (q (w 0x3f4574c293059d 0x2bb61a882e695d7 0x194414b82ef022e 0x2bc640e879515df) (w 0x25e2579c0d10909 0x10542e74af585de 0x18b41674af78d26 0x2bee33a869495f3))) (q (q (w 0x1a9257ec3930a7d 0x6742b04aff8a02 0x3bc078836e9603 0x2c162958a209607) (w 0xf62583c6270599 0xb42584c079070e 0x138c2414b0b8336 0x2c3e2d28600961b)) (q (w 0xd8a588c6710691 0xbbc1734b1385de 0x2c4e1a88b12962b 0x2c5e2ca85970c01) (w 0x5540ad853b0f71 0x2b460808ad09633 0x211458dc5a70a71 0x2c761b88377105a)))) (q (q (q (w 0x16542cd8681112d 0x2c863348a2e963f 0xda2591c86910ba 0x166c33f4b258686) (w 0xca43368682964f 0x2cae2d789449653 0x210a596c5a71289 0x1a8a597c10f022a)) (q (w 0x1202598c23b047a 0x1a9a599c37506e2 0x16e259ac23b047a 0x2cde2ca86ef0e76) (w 0x2ce62e2834d06d1 0x2cc259dc3a907ad 0x2c1e11d8239160e 0x2cf613486b50dd1))) (q (q (w 0xb3238fc6ef0e3d 0xaf259fc291068a 0x25aa5a0c29705de 0x14ea5a1c37306e2) (w 0x1b7c3704b458b32 0x44439c4b478616 0x8ec1664b498232 0x2c9e2ca8b269697)) (q (w 0x2d360ab81550399 0x2d3e2d9838d1271 0x27f62d983f913f9 0x14ea5a8c0550ac1) (w 0xe345624b538a56 0x2d5659984830912 0x2d025abc42b0ab9 0x14c5a84b598676)))))))) (q (q (q (q (q (q (q (w 0x2d6e31582ce96a3 0x25e25aec52b0a71 0x7325afc2ef0676 0x2ce434c4b618596) (w 0x2d8e31e86949673 0x2d9e19d8b658582 0x2da62cd85970d41 0x14e25b5c6710d49)) (q (w 0x16943484b6d8806 0x2d162ca8b4496df 0x2dc62da82170d01 0x2c525b9c9890d01) (w 0x11c1bc4b15852e 0x16d44968b7096eb 0x2de60db82ec96ef 0x7325bdc5c50321))) (q (q (w 0x2ec2414b7d805e 0x7c39940bb81ae 0x7425bfc0190046 0xb425c0c17100ea) (w 0x194458a4b83838e 0x2e1e0788738970b 0x280e19d87d11405 0x2ce25c4c5011145)) (q (w 0x214c3b18785050a 0x2ce642c88550f5e 0x2dd25c5c3430d49 0x59429f4b7582ba) (w 0xfe41fe8938971b 0x2e463a285e4971f 0x2e4e2ca85990a71 0x2b25cac6710d45)))) (q (q (q (w 0x16da22ac09908aa 0x17925cbc7130e7e 0x6dc2b54b998e96 0x7c3a64b9b8bd2) (w 0x2e7643880230032 0x12025cfc3231229 0xe2c1ea4ba188c6 0x2e960ce81cc9747)) (q (w 0x2b625d3c291059d 0xda25d4c2d30d3e 0xea42594bab850a 0xc545054bad81f6) (w 0xe925d8c679175f 0x2ece2498495081e 0x1a4a5dac01501de 0x26540c84bb78cea))) (q (q (w 0xe925dcc2f312f2 0x12542078bbb8032 0x12fc2494bbd8926 0x96c4c54bbf88de) (w 0x28f651f8a3d13be 0x2f0613e82730421 0x2f0e0b0815d0575 0x2f1625d863f0add)) (q (w 0x263a5e3c2c90c5d 0x1d8a4c7cac70646 0x1ebc4298785147a 0x1e1c51e8764958f) (w 0x1dc25e4c7b310c6 0x1da25e5c891147a 0x1d1a5e6c87d147a 0x2f3e4488023003e))))) (q (q (q (q (w 0xfd25e8c0ef06f5 0xdfc1bd81611292 0x15a412b81bc97a7 0x16842984bd58ade) (w 0x2afe55f82bc8a63 0x14ec53e81c50c05 0x2f6623b837c97af 0x9d613a80970159)) (q (w 0xb02521c3571485 0x2dec15d448f891e 0x18c431b8693157e 0x14ac2eb8bd696f7) (w 0x2f6e21a85f297af 0x14e25eec3ad16ad 0x20925efc3850b66 0x1b2c0bc4b339666))) (q (q (w 0x2f8e20883a497c3 0xf641e880710779 0x2f9e02b83b897cb 0xb4239fc7070e7d) (w 0x1adc5688be98346 0x15725f5c6e50dc2 0xf425f6c423083e 0xf444104bef8752)) (q (w 0x2b25f8c37306e2 0xb925f9c0af006a 0x8740bc4bf58356 0xe44072848897ef) (w 0x2fee18d867897f3 0x16da5fec0c908f1 0xd40494bff8e76 0xb8a01ac0ad015e)))) (q (q (q (w 0x105c0494c0181f6 0x2a40578225007a 0x8962d38602807b 0x1a42601c4fb0931) (w 0x2f045594c058b7a 0x301e5208335153a 0x29ba4c7c387131d 0x18a42434a6f8c9e)) (q (w 0x30261898132890f 0x295a605c3af12c9 0x10e41e44a5780ba 0xeb42ae4c0d896a) (w 0x2dec5644c0f8bb2 0x11c2a381909593 0x1aac380839496f7 0xafc4cb8190872b))) (q (q (w 0x304e23884969823 0x30562e081890a99 0x153260bc6470cbd 0x160432f4c198a5e) (w 0x15dc297854a9837 0x29de12d8a76983b 0x307e08681130e5d 0x1cba610c46f096d)) (q (w 0x2682611c0f101de 0x2a6614b864b1532 0x6fa612c38712e9 0x1943974c2780ca) (w 0x30a617382e5017e 0x30ae32385770cbd 0x2cda616c5dd0d41 0x40c35c4b37843a)))))) (q (q (q (q (q (w 0x1c5c1f0899b01fe 0x10a6214842e985f 0x306a217c5dd0756 0x1c5a463c5bd118e) (w 0xe1c29e4c318d96 0x30d613d83629867 0x23fa61bc13302a1 0x1a6247fc9790696)) (q (w 0x13bc6124c3989f6 0x30f635d84849877 0x133e26484cf0905 0x30fe0ab81590599) (w 0xdcc620c105094d 0x39c2424c4386ea 0x912622c37106ea 0xdd4570424585f6))) (q (q (w 0x19a44224c4786e2 0x312e29786449893 0x2082626c6690c5d 0x313e1b8837312d6) (w 0x314624880450925 0xf521e9c44707a5 0x20a2629c37106e6 0x31143f84c559886)) (q (w 0xdd46264c57904a 0x3ac46c4c5986ee 0x316e25e8c5491b3 0x14e262ec3230971) (w 0x148a62fc37706e2 0x2840a74c6188b6 0x3196223851e98c7 0x129a4e5c50d1395)))) (q (q (q (w 0x15aa633c37506e6 0x641b741d383a6 0x31ae2288c698046 0x31b62928437029d) (w 0x63a25bc64d096d 0xdcc5804c6f845a 0x115c6354b0186ee 0x61417d82c298d7)) (q (w 0x15262a4849698e3 0x1f5a631c51118c5 0x12144124c73989e 0x31de620882898eb) (w 0xdd425e8ae11049 0x311c4124c7986e2 0x31f6229852498f7 0x234a63fc2fd0579))) (q (q (w 0x191c32e48d38982 0x320e2618a9a9903 0x1252469c64911a5 0x31aa642c493081e) (w 0xd0c1b54c6b906e 0x2c0658087d6990f 0x1972644c28b0c5d 0x3202645c6470af6)) (q (w 0x19c25a4c818aee 0x15fc6394c8d8962 0x2fc62238bf098e7 0x161441683731609) (w 0x20c45808587107a 0x1972580c80918e6 0x3232639c6490982 0x323e324846f097e))))) (q (q (q (q (w 0x12ea580cb0118e5 0x16f42a64c91822a 0x32561d1854e9927 0x2882580cb0118a9) (w 0x1532510c37706e6 0x140428e4c55856a 0x4c00d80f2992f 0x18d42a1865c9933)) (q (w 0xe92601c8bd1806 0xb3a64dc5bd0b86 0x137c0994c9d8c4e 0xdd46444c9f8cea) (w 0xcbc1554ca186ee 0x329614486449947 0x329e09783130d29 0x32a6318863b1919))) (q (q (w 0x328a531ca630d31 0x175c46d4ca38516 0x32b630783689957 0x195462d8c790989) (w 0x7c6354c5b9012 0x316c5f8852698d7 0x31a600f8c6898f3 0x31aa657c5bd176d)) (q (w 0x31ae2048451106e 0x128c4148a2d18d1 0x13e463585250a02 0x20dc1b98b3309e6) (w 0x31e42718c5b06ea 0x31a611985d09667 0x242a635c52f0a9d 0x11bc63b490b8a12)))) (q (q (q (w 0xdcc62388251536 0x31de4048c5b06ea 0x138c48a832318e1 0x1f5c63d846f0926) (w 0x310c5a18b1d1052 0x316c4048c77108a 0x316e599883d1042 0x9fc0f28061015d)) (q (w 0x1d7c0c28bf105f6 0x314c5a1806d0fae 0x2fc6410867b163a 0xcec17d827f06d9) (w 0x21145a187d70ebe 0x31d44108b0317e2 0x2ccc41e8c5b01a2 0x315c3afc37106ea))) (q (q (w 0x31e427d8c489607 0x1fc44048b031942 0x32341bd475f8ebe 0x124431d86909607) (w 0x2fc6203840b1667 0x1742624c4fd0a4d 0x15fc3314c578462 0x316e33489d08cc7)) (q (w 0x20243af8b011081 0x202617e865e8ebf 0x1862580c28b0971 0xf242584c718bd6) (w 0x31de23a84b498eb 0x152a63cc32f1229 0x31be31f854f18de 0xbb263dc4470a45))))))) (q (q (q (q (q (q (w 0x138c5b74ca18ca2 0x190c1734cb18a72 0x32d627d84909967 0x24c265bc2f10579) (w 0x20f265cc2f1030a 0x22ec1684cbb9442 0x640118736997b 0x2f6265fc863003e)) (q (w 0x193425984b5078a 0x330612885f297b3 0x330e0c282990575 0x7b2471c26b11c5) (w 0xb92662c1af04de 0x11842534cc78c9e 0x15b432683c69993 0x71c1ea4ccb8ad6))) (q (q (w 0xf82666ca8f075e 0x24f2667c4030992 0xd1c475493d8c9e 0x130c32e4cd1868a) (w 0x3356023818e99a7 0x153466bc54b0452 0x239c66cc6910c72 0x90c0d24cdb8b7a)) (q (w 0x20ea66ec55d0ac2 0xffc1e84cdf8a5e 0x33862d6844b0cfe 0x242a4ddc0bf1375) (w 0x4ca485c4f508ea 0x22ec16743198632 0x2f3a672c10519c7 0xa825e7c8910032)))) (q (q (q (w 0x333a061c0c30562 0xaac340802f0d72 0x792158c2a90d06 0xaaa667c043006e) (w 0xc640a4482b9056 0x33a62e5855099cf 0x5ea66fc57919bd 0x1adc36581091616)) (q (w 0x1c9a675c6e50dc2 0x118452a4ced8536 0x33c61a8877699df 0x2d32679c1130eed) (w 0x33cc3934b4d80f2 0x33d61a78bf499e7 0x56c0ab83af0ac1 0x1f2450e87bc99ef))) (q (q (w 0x33ee271891499f3 0x1e642bc858319f1 0x56c0ab87ad169a 0x14f41c387ac99f3) (w 0x56c0aa8cf90f72 0x33fe0788aa899fb 0x3bc53c88df0579 0x194417882970222)) (q (w 0x23be08c88ee91bf 0x191467f88df0e4e 0x14c467b87b50ca2 0x1f24178857d0f7a) (w 0x2c6422f85a70f32 0x33e431787b9169a 0x19a467e87b10f5a 0xa5c0ad815302b2))))) (q (q (q (q (w 0x56c0aa8c328f63 0x54c55a875491bf 0x1ec43e782ef0f86 0xbc467882ea8eab) (w 0x60c01b81ea8f63 0xbc43aa82e119e6 0x262c55f42e1817e 0xb9403281ab0e4e)) (q (w 0x54c3d880bf05c2 0xb8617882970f86 0x1ed43d8ccf70f59 0xb8432787bd0ca2) (w 0x292e525849685c3 0x934393818303cd 0x6ac53c82e50222 0x194417888ef0eaa))) (q (q (w 0x262c15e4755852e 0xbc414b87c302a6 0x1ec43de42e185c2 0x6ac3aa8cc70f6a) (w 0xa5c17882e1069e 0x1d560db8a1685c3 0x12923d8c5a50a75 0x2d343d648d591aa)) (q (w 0xafa170c2e10f32 0x55c16848ef8c86 0xbec1b34a1782b2 0x30fc5a683430f32) (w 0x23a2678c2e10f42 0x33c43d648e985f6 0x6244d14cf18676 0x97422185f299e7)))) (q (q (q (w 0x41450b4cf7829e 0x33e620083d0942f 0xe8a236c6f308d9 0x14044f64cfd8822) (w 0x56c0ab8a1c9a03 0x262c6618210943b 0xa042e081e7035e 0x153417d87c302a6)) (q (w 0x340e2bc852f030a 0x295c01d8c350101 0x174449282030672 0x15342a784111a06) (w 0x54c2978579030a 0x30fc1a1864d0f86 0x33c45a6879905f6 0x33b2492c2e10f42))) (q (q (w 0x6bc4c582bb149a 0x54c0f381ef036a 0x202676c2fb0f86 0x15c412f805f012e) (w 0x262c0d785e9198a 0x15f4676818306c6 0x2c642d387c90502 0x1e6417d89250f72)) (q (w 0x1ddc61f8b4d0686 0x33c43e787c302a6 0x249617087a10c9a 0x2c62662c0fb0975) (w 0x33c43e787b90b4e 0x1eb649287ac99db 0x24961708a170f41 0x332a3d6c7ad0f6a)))))) (q (q (q (q (q (w 0x330a3dac56d0862 0x1ef250bc2fb0666 0x1c9a661c7ad143a 0x1c9a486c037121a) (w 0x17447b8a6114b6 0x1f242c181e703de 0x54c50b88e31986 0x23de0c282fb0f86)) (q (w 0x1c9c05f890d0eed 0x94c12a88f7006e 0x7bc0f3805d0382 0x238c66187c90b06) (w 0x54c17d8185142e 0x54e3d682e10f86 0x1c443768a1d04d1 0x157c2b084270772))) (q (q (w 0x56c005815715ba 0x1e6449281f703e6 0x2d343d687bd02a6 0x11b20a9c1530f32) (w 0x19a448a862f0996 0xbec14083630646 0x15841a18799084e 0x30fc5a688df0abe)) (q (w 0x5640ab8b530b66 0x1e940ad8155001e 0x249467887cf0f82 0x1f243d687bd0f72) (w 0x54c17087a119da 0x1bc42318392801f 0x109c1dc870b0e06 0x14f42af85610b66)))) (q (q (q (w 0x55c334862f1632 0x554005800502b2 0x1f3c3e087a502b6 0x54c3dc892519e2) (w 0x1600787ad0f7a 0xf1a005c4630c5d 0x54e2b5800f8876 0x20ea0abc0df0559)) (q (w 0x55c3ce415b82a6 0x160aa8159000a 0x173a0aac323120d 0x125a0acc4190466) (w 0x9b44f541c18c76 0x7de219852683e7 0x17d2134c64f0ea9 0x9b630c8621086a))) (q (q (w 0xe8a170c45b1455 0x115c310446d808e 0x13f453146ed8b86 0x11bc25e8a9a8e07) (w 0x1d5619183668e4f 0x14b23bbc4150ba1 0xddc38a452d86ee 0x1c661bb87188e2b)) (q (w 0x31a238dc3770e35 0xbcc54c47998832 0x1e863278a428f3b 0x312a3d2c40917e1) (w 0x13dc3ec47ad8c8e 0x1ef62758b4e8f73 0x2b923e0c2ef14d5 0x1eec5e647c38b2a))))) (q (q (q (q (w 0x1f3e3e58bca8f93 0x2dda3ecc6311579 0x1414217483b842a 0x2140098086885f) (w 0x3dc00a80f8810b 0x15b43198570810f 0x3e62398bb481ef 0x336a2b6c3fb171d)) (q (w 0xfec4fe45718b02 0x10be224842e91bf 0x2d7a47bc16f11c9 0x18ec2a4490d82fe) (w 0x152634a869916ca 0xb2435c87190c5d 0x228c1d883af020e 0xb143af84a3094a))) (q (q (w 0x11841c38389000a 0xab2164c4610902 0x11844ad492582ee 0x67c03781cc93d7) (w 0xe56002839493fb 0x287632582f90cbd 0x1a62521c5870cbd 0x6745474a5b8822)) (q (w 0x259e2ea896694c7 0xebc535c4611881 0x2af603c81249533 0x103c2364add820a) (w 0x11a407f84a695cb 0x28725a6c3af1633 0x13142904b4f8b0e 0xc1c18482cc96ef)))) (q (q (q (w 0x8ec49a855e971f 0x151c1d24935847a 0xebc2ae4547808e 0x4925e5c52b176b) (w 0x9445ed4bcd820a 0x2dfe43e8b7e84a3 0x2fc62e2833f0d31 0x69261fc6290905)) (q (w 0x3fc2524c4b809e 0x3fc1da891e98d3 0x247e00288a50946 0x18a41c285a90a71) (w 0x2f460788bd09987 0x336e083829305a1 0x33b627589710901 0x32f2678c21502f9))) (q (q (w 0x24b45174d03820a 0x1ddc2a5492d8b4e 0x8742dc4777891a 0x3416314853d0a72) (w 0x7c00c80230049 0x7dc2904d078ede 0x12241c48ac483ef 0x1433e85ad0906)) (q (w 0xd4417a82e29a13 0x8e412186049a17 0x30b63128c2c9a1b 0x208a687c4bd1969) (w 0xa5c65b4d1181ce 0x19403484b2996f 0x16c02f84b29a27 0x143c0878bd89a2b))))))))) (q (q (q (q (q (q (q (q (w 0x1a8268bc021002a 0x1a8a68cc66f0a06 0x1c441dd4d1b993a 0xe3e1c784849a3b) (w 0x14281850511d5 0x348614688ac9a3f 0x348e22c84530031 0x349641f85c90d21)) (q (w 0x2842693c63f092d 0x144174a11800a 0x24860028920905f 0x42355c0050d55) (w 0x143574011800a 0x2b160028ac48d5f 0x1ac235cc0050d71 0x1435b46b1800a))) (q (q (w 0x1b9600286e48d6f 0x1b82373c0050dcd 0x1435a46e1800a 0x1b7600286dc8d6b) (w 0x266a0fec00503f9 0x145aa499b800a 0x1b0e00286c296ab 0x2d1a475c00511d5)) (q (w 0x1459e4b47800a 0x2b460028ad0967b 0x30ba5f5c00517d5 0x146684c2f800a) (w 0x20ae002882a99a3 0x33aa158c0050561 0xe1429c4005800a 0x17844444ceb91d6)))) (q (q (q (w 0x1b640d34d298bba 0x1b640d24d2b8d6e 0x6cc2bc856a9a5b 0x5bc3ef4d2f8a5e) (w 0x1adc3664d3190d6 0x69269ac17b1a67 0xf8269bc6e10daa 0x18ac2af4d398d72)) (q (w 0xd1c49b4d3b85a2 0x44425a4d3d8342 0x296a69fc4770ca2 0x5bc1564a5b881e) (w 0x7b401c81e69a83 0x351631e86909a87 0x12ca4bec15f12f9 0x34d26a3cbd90792))) (q (q (w 0x34d615482ab005e 0x3526118822706d1 0x23ac46d8243126d 0xc9c27584e519a2) (w 0x10843004d4b865a 0x128a6a6c5dd0d42 0x25e26a7c5050756 0xf142b74d5185e2)) (q (w 0x34e26a9c64d036a 0xbc467f4d558706 0x356607884969aaf 0x19fa518c1951461) (w 0x27bc4314d5b89de 0x169c1af8d5b1abb 0x168c34988990cd2 0xfcc6158b7f0b3a))))) (q (q (q (q (w 0x15ec44883ef07d2 0xd7c1ae86471012 0x358626083c69abf 0xa2c6b1c105059d) (w 0xe1c60e887c9acb 0x214c07384850702 0x130443884610b3a 0x2004323835f1aba)) (q (w 0xd7c32386611abe 0x357e0d985729abb 0x15ca6b3c16f12bd 0x168c3494d69837a) (w 0x2e242924d6b8b3a 0x35be236854c9adb 0xfa46834d718a96 0x35c26b9c3f307de))) (q (q (w 0x35c62d0859d07d2 0x167c4ab8a3113b1 0x35d63f388530b42 0x193440c8d6510e1) (w 0x9842238d750c9e 0x35cc13f8d6d0686 0xd741a18d6b1132 0x35d63278d2e9adb)) (q (w 0x35de3b782851121 0x341a6bcc05f078d 0xfcc1f78d7b84fe 0xd746b54d7d87d2) (w 0xfa41428d069aff 0x148a6c0c3f307de 0x236c28085f91382 0xf5c22386691146)))) (q (q (q (w 0x16842cf85730752 0x193426249c18686 0x11ec0e781951382 0x3604448807910a6) (w 0x1f9c4298d6d04c2 0x35fc44c8d5d1afa 0x111c5c485229abb 0x15441c0848d07b2)) (q (w 0x7440b2816f10fa 0xd0c2d0859d00f2 0x35fc44c8d5d10c6 0x35b44298d7d0fce) (w 0x358c40c448d84c2 0x25e615d89790512 0x3dc03c81db0fcd 0x310406883a9024a))) (q (q (w 0xa243168195057a 0x167c08282cf05a6 0x122c3224b8992f2 0x168c14b8b410c9e) (w 0x2e24429448b8b42 0xd7c25e8b8990e2 0x200424588190686 0x74a245c35d091a)) (q (w 0x74e2d0859f03b6 0x35762b580690ad1 0x12545ba81d316f6 0xaf431b86430536) (w 0x16842cf82050586 0x16842cf8d5c9ac7 0xd0c0ca82cc9adb 0xf144bc88709aff)))))) (q (q (q (q (q (w 0x25e46bf857292f3 0x167c31b82890566 0x214a159c3430b42 0x1f9c237887115ba) (w 0x16842d181d30c8a 0x25e43268b8892f3 0x3441a182b30576 0x358c07780f10dfe)) (q (w 0x20041af835d0916 0x28342b942b3891a 0xa5c32789798376 0x3bc37f82b31032) (w 0x167c2458d6301e2 0x20041ae835f0b42 0x167c4bc42b3891a 0x29ac438448b8b42))) (q (q (w 0x25e643183a9078a 0x1f9c0e581650575 0x25e42b9819503ae 0x35b42d0859f04c2) (w 0x122e400848b1032 0xaf432280c50dfd 0x25e62d085a3157e 0x25e2535c0d113a9)) (q (w 0xd7c1ae82b30916 0xeea245c48d1002 0x22624bcc7170e1a 0x1a4c15e887114d6) (w 0x16742d1848b0c9a 0x1234400835d06be 0x642245c2b310c6 0xb0a0e9c20503a6)))) (q (q (q (w 0x1c5429981d314d6 0x140c3178ced0e2e 0x155441b859308c2 0x19a4351842b0026) (w 0xf1464841d39146 0x14040e98b9d14d7 0x83c10588a306b2 0xd0c1f983ef07d2)) (q (w 0xa24159886306be 0x123440082970c86 0x168c1ae86931132 0x74e24586370b3a) (w 0x69c2f280791381 0x236c429842b0486 0x1adc3a286d91146 0x2bac0ca805315a2))) (q (q (w 0xd0c41b82cd059e 0x226414486370aaa 0x16742d1835d0d26 0xa6c0e986ff004e) (w 0x200424582971032 0x18dc55f41d3891a 0xa2c0ce82cc8567 0x1236230894a8917)) (q (w 0xd0c46d85d71aed 0x35ac44c81d3110e 0x175c11241d386ba 0x1d164ec8852844b) (w 0x59450249c1833a 0x16740e883d91713 0x39c0924c918b42 0x67417288189ac7))))) (q (q (q (q (w 0x1c7c2264d7f832a 0x346428283fd1b07 0x175c51188d50c0a 0x31d26c2c8370b26) (w 0x323e3248c8f08de 0x21f42aa858f1ae1 0x163c2a64d719b02 0x1a426c3c5a10b3a)) (q (w 0x36262ce85a309f6 0x1494291858f0eed 0x1a843028501088e 0x19a444885a1040a) (w 0x35c42eb8d891132 0x3604448855504c2 0x16bc475477790fa 0xbdc4e088189ae3))) (q (q (w 0x6744d449c191da 0x20046c6c1051b17 0x363e17b82fd1032 0x65417180fb13b9) (w 0xebc50d8819140e 0x27044388d8f10a6 0x1ddc3f381d304c2 0x1dde6c088910bae)) (q (w 0x73a4e0c19d1a05 0xa5c6bf4a07833a 0x281c40c4a1b8ca2 0x73c0b788011436) (w 0x1e44294a1b83a2 0x286c6c7c7e71aff 0x2e743f381d304c2 0x1ddc1f483ef07e6)))) (q (q (q (w 0x5bc17788009437 0x281c0e888191b23 0x1f9c6c7c2611b1e 0x250250dca1b0eee) (w 0x309c1734d93833a 0x45c3c84d9585ca 0x22645018d6a9b2f 0x169c6bb4d998416)) (q (w 0x214a6bbc77716a6 0xc8c3408537199a 0x33360b286690576 0xa5c58a8c2705c9) (w 0x33345af8898984f 0x642666c29702ca 0x22645018b5f0566 0x8146138ccd1aee))) (q (q (w 0x14cc2aa81d30416 0xace3f387771436 0x2ea2613c69f05a5 0x20640ce89c1020a) (w 0x1ddc50d87e70566 0xa146c288908567 0x1f9c13080790ede 0x65417180fb1436)) (q (w 0x74c13081cb03a2 0x20043f3877702de 0x6740e549c18566 0x20040b789c11032) (w 0x1f9c3bb82610566 0x35ec3f387771b1e 0xace1f983ef07d2 0x1dde33282f703a9))))))) (q (q (q (q (q (q (w 0xbf4400816f03a1 0x2dfc323866104c2 0xfbc1f483f30aee 0x221c2bf87e700f2) (w 0x331a4e0c8530566 0x7440ca816f12f6 0xbdc330497b839e 0x30240a387909437)) (q (w 0x18c1b381d307e6 0x13041e3801b00ce 0x196c0e781950ae6 0x15fc3f380791382) (w 0x191c2d083ef04c2 0x167c0e982b3110e 0x13043bb49c190a6 0x15ac2b48d6d078e))) (q (q (w 0x16841f7859f1382 0x1dde15988870c8e 0x6f413f80a3127d 0x24fe0e983ef0416) (w 0x27060308065029d 0x24fe2808791127e 0x1f9a5d4c3a901ed 0x32f2604c9571afa)) (q (w 0x20644388105127e 0x15a40ca864f0c9a 0x24c054493f81ee 0x332c009805f00c6) (w 0x9fc3f389d9032a 0x214c60484470ede 0xfbc1f4820504c2 0x167c15988870b42)))) (q (q (q (w 0x221c2d0893f0752 0x24fe2cf81d30566 0x6f43c885011381 0x82c0ca81d7197a) (w 0x270640c810503a6 0x18dc1608361057d 0x3541a280049813 0xa2c6b2816f02ce)) (q (w 0x3440178c091002 0x35fc0e88bcd02ca 0x98413f87e7032e 0x297a002c8370b26) (w 0x31c0994a5f80f2 0x1440c4c09829a 0x143a287e6800b 0x27042b98d7304fe))) (q (q (w 0xacc44385a104c2 0x1f9a002c93f0b3e 0x214c0ca81d713b2 0x2e74326857303af) (w 0x221c2d08261000a 0xfcc49f859f0566 0x3472002c3e907de 0x1d5445747458d72)) (q (w 0x7445c483d48eab 0x1f9c4e0c59100f2 0x214c6c0876f04fe 0x167413080050752) (w 0x163bb893f0b42 0x2c825c4c0791921 0x9840eb4c918646 0x27064e0885283af))))) (q (q (q (q (w 0x15cc1d4859d04c2 0x221c32785a103ae 0x1f9c3bb859f0566 0x7446c8897a83af) (w 0xa142ba8b7f1402 0x74c13087e703ae 0xfbc1f982b3110e 0x35ec002893f07d2)) (q (w 0x161f483ef07e6 0x1f9c2d0859d1381 0x75e02283a283a7 0x152a159c1650a99) (w 0x8141f4c54d19aa 0x18ba1f9c5a10b3a 0x41c252477788d2 0xc8c5098a02927f))) (q (q (w 0x2706241886292f7 0x332e02280c106f5 0x41457ccaf91881 0x33562378d0e999b) (w 0x343e27d846f18a1 0x16842cf864f1abd 0xa9e15384889a3b 0x128a0bcc02f02f1)) (q (w 0x87c29d4d5f88ce 0xa3c490453b8436 0x3ec1764d73851a 0x1b2c3704d778686) (w 0x19ac272867e9af7 0x35fe31b82ba9afb 0x30026c0c07903a1 0x176c4754c018686)))) (q (q (q (w 0x15ac6b681bc9b0b 0x5bc1574d6d8c8e 0xfcc3f3887d01be 0xc8c6cc83011002) (w 0x2d4a6c7c8991ad6 0x167c6b64d9182de 0x36426b6c5a10416 0xfcc43e8d9b8b4e)) (q (w 0x20043f38d6d110e 0x22446c782fd0602 0x16742cf80050c32 0x4144ee43f385ee) (w 0x21c41d785d71adb 0x197c443864910a6 0x1430c8891182e 0x363e1f9859d0b3e))) (q (q (w 0x36761d785d713b9 0x20646cfc64b0cbd 0x1b621f9c3f31b1e 0x337666e8d8f8d6e) (w 0x21c26d0c165055d 0x130c26088631182 0x1a44271866101be 0xcec40085a30b3a)) (q (w 0x22b44314da39ad6 0x1674348832309f6 0x192c40c828b0b46 0x35ac19d88011b46) (w 0x2ae61978ab89b47 0x21c26d2c1c50abd 0x27bc43188ed13c2 0x2c126d1cda31132)))))) (q (q (q (q (q (w 0x116c3b74da7875e 0x16742cf88910c3a 0x2f2c4294da9800a 0x221c4388da90bae) (w 0x36ae6d186470c92 0x28224e8c9d11001 0x20644388dad833a 0x1f9c6d1864b0c92)) (q (w 0x221c2c088910b0a 0x36ac43e88530aee 0xc1c4754da387e6 0x16ac2d488ea9b57) (w 0x36c60a1867e9b5f 0x200440c819d135d 0x1e46d182fd05ee 0x16043f3888710fa))) (q (q (w 0x224442985870af6 0xc8c154489187e6 0xbdc40c828b1ad6 0x200418087e702de) (w 0x22626d9cda305fa 0x1f9c4488db31572 0x368c17e88010602 0x13ec45788629123)) (q (w 0x168c6b586910646 0x200417b88190b3a 0xb426d9cda305fa 0x39c4d84db5820a) (w 0x323c290886309c6 0xc8c6da88710a1e 0x122c1a1879106d2 0x221c0ce8db31132)))) (q (q (q (w 0xa2c448887d0aee 0xbdc40087e71032 0x141f782fd0602 0xfce1f98da30cb6) (w 0x1212448c0630791 0x2b443704da3870e 0x36d6021818e9b67 0x2fde29e8bf70a71)) (q (w 0x36de05980950dfd 0x2cf2154c28d0551 0x1c241cb4b3f967e 0xea44ab4db98d72) (w 0x39c1c3890e9b77 0x36fe25e851e9b7b 0x140c69c4dc18a1e 0x37162728ba09b87))) (q (q (w 0x140c2514dc7870e 0x372e1d78dc988ce 0x113a6e6c6b50e75 0x36dc35c471f8e3e) (w 0x1b403a806f015e 0x4926dbc005106e 0xe4429e4dcf81ae 0xedc5464dd182e2)) (q (w 0x14141f04dd3833e 0x375e073890e9bab 0x1a4427184fb1381 0x35ac62e862d01be) (w 0x168c33d8d991002 0x50c51749c18b3a 0x226433485a70cfe 0x214a6b5cda91382))))) (q (q (q (q (w 0x50c3404b899712 0x2e242fc8dd98cfe 0x270444c86690d42 0x35ac43e87e71b52) (w 0x3776149862e9bb7 0x1c4c1f086b90a5a 0x2f34281849d005e 0x193c326881910e2)) (q (w 0x74c1d480570ae6 0x6540e881650a9a 0x214c4ec80790896 0x221c6ed8b890842) (w 0x16842ce85930b3e 0x226433485f7106e 0x1f9c6d483f31382 0x36da0e9cd6b10fa))) (q (q (w 0x11340588725007e 0x74403680790ede 0x10843c88d8702ca 0x27b430285ad088e) (w 0x74c2aa85d71446 0x226433485f7000a 0x1f9c6d483f31382 0x36aa0e9cd6b10fa)) (q (w 0x19fc34084e509d6 0x228c35085dd0bf6 0x1c9633488370b26 0x23ac3b7c0e1099d) (w 0x2e2641b8593060e 0x2e2446d85fb1b61 0x99439286691426 0x36a44e0889904c6)))) (q (q (q (w 0x10944ab88529713 0x16b4275867e9b57 0x1c946d58b891b63 0x98c4e088990cd2) (w 0x2452392cda904ca 0x34424b84e3027a 0x20644388bcd1713 0x15cc31a864f0c9a)) (q (w 0x15440b281cd032a 0x255c1ec83a90702 0x1c94431885300f2 0x16842ce859f110e) (w 0x1c9643e89c11132 0x141c42983af12ad 0x245426486f10e52 0x36de3f388370b26))) (q (q (w 0x158c0e680790771 0x1c4437a8349033a 0xc1c3738d1f0dba 0x27f441b85931b6e) (w 0x361c6d587e702ca 0x27b465586010b5a 0x17dc39285550bae 0xfcc4e088990cd2)) (q (w 0x9941318d6b10fa 0xfce6d487e703a6 0x74c1f985ff1bb1 0x36a44e088990cd2) (w 0x4ee09d848283a7 0x10841f9c5dd0c09 0x1f9e03c83d88e4b 0x1ac24e0c23f039d)))))))) (q (q (q (q (q (q (q (w 0x19fa4fec6e10336 0x1ae26b5c66b0992 0x1a026c3c0ff0206 0x36ae475866d064e) (w 0x146dbc2f506d5 0x253c4574ddb83a6 0x20044318ddb1032 0x141a18d991b12)) (q (w 0x177c370494f9132 0x378619186989bbf 0x242424182ab09c6 0x200443180e71156) (w 0x16744a78d991b12 0x85c475494f9132 0x378e03383c69b13 0xfbc0d98d1d05c6))) (q (q (w 0x347633489ec87df 0x74c17a83ef110e 0xfbe24d8da9129e 0x1bc443e8cc310a5) (w 0x69c07b86d30af2 0x167c4f68c2d110e 0x70c6d488370b26 0x119c312819503a6)) (q (w 0x129411f80570752 0x20640828cbd0952 0x253a1f7c34307de 0xfbe1f78de59146) (w 0x28bc19182f506c5 0x27b44438d2f10fa 0x36a40e980050b3e 0x21c432883430cd2)))) (q (q (q (w 0x253c451894f07de 0x13942d78cd08b3f 0x164c48a868109d6 0xf826f3c669106e) (w 0x19fc37384630b5a 0x39c6a5832d0906 0xc8c1b182fb1002 0x1441b85931bce)) (q (w 0x19a46d4834303a6 0x31426a5c345068e 0x20026f3c91509c6 0xc8c1b182fb065e) (w 0x345c64686ff1bce 0x352c431846f097a 0x143c1a181d3000a 0x1e4444385dd0c9a))) (q (q (w 0x21c433489ed0d42 0x20644a78da907de 0x329416743ef8b3e 0x168c23789bf01f6) (w 0x23742a8459f8b42 0xfbc6f248dd90fa 0x253e10c860087df 0xc8c4aa4d4b8c0a)) (q (w 0x376c1a8879092ab 0x37961d886b09bb7 0x1af638b86bd00f5 0x20041458c5d0d25) (w 0x22642ce85a31b32 0xb3a2d1cddb1032 0x13c4d5489995a2 0x23726ccc10500a2))))) (q (q (q (q (w 0x35ac5d085a70702 0x1674107820b0992 0x168c1f781d30b42 0x27842d1459d9b52) (w 0x59449645a190e2 0x32e415f832310fa 0x74c1788297196e 0x1b4a43ecda90b46)) (q (w 0x25541b148dd8dba 0x20dc2c9834319a2 0x168c3348da9000a 0x177c02b81a6925b) (w 0x333465588db05a6 0x164c1f086db125a 0x168c0e981c3106e 0xfbc28185051b52))) (q (q (w 0x1bfc3d5879092ab 0xa5c43e8d5701de 0x16b46ec46ff83a6 0x36a42d1866912aa) (w 0x20640e982fb020a 0x20042d088630dfe 0xd444ac45a190e2 0x19fc1fd86008dff)) (q (w 0x270c668487d8b5a 0x1414281869f10fa 0xfbc41b85930cd2 0x20646b28da90b46) (w 0xbd437f879092ab 0x74c002820f040a 0x168415185a30cf6 0x81643885a112aa)))) (q (q (q (w 0x25ea107caef0f21 0x36c4378420b8416 0x1a8c2ee85070e52 0x167410583630686) (w 0xfbc00288370b26 0x19a40e982fb1b52 0x10941e8420b8b46 0x214c22383810b27)) (q (w 0x13246e08491125a 0x21f4191891509c6 0xd0c34f83630f22 0x19a46d483ef000a) (w 0x1623784bd0b46 0x32ac2cf864d110d 0x14041058863000a 0x74c17d849b07de))) (q (q (w 0x168c102820f1032 0x10842c940059b52 0x82e46e81a683a7 0x138c107c0d10925) (w 0x164e2d186830556 0x167619182890555 0x168c334800513a1 0x19446cb89be8b3f)) (q (w 0xfbe43183ef0a02 0x2064145832f0b25 0x218c25e846f07de 0x8142d186690b3e) (w 0x36da002c0051002 0x193c176420586a2 0xabc0b3882e87df 0x167e0ca82d28b27)))))) (q (q (q (q (q (w 0x157a2d0c45b0c39 0x175c4f685a38c46 0x8fc123855e8dff 0x20061c388cc8f23) (w 0x181240cc6430975 0x40c0924837884e 0x15c0e7485380de 0x1bc2431c3bb00a2)) (q (w 0x128c431870b09ce 0x20da431cadb08c2 0x11842518863083e 0x1ae41db84a6906f) (w 0x2db424048639b0e 0x1b8c3174871871a 0x2d5a371c59b03f6 0x2342443c91f076a))) (q (q (w 0x141425188cd884e 0x1b8c443871691bb 0x221e23080110d62 0x302a496c4251199) (w 0x1664371495580f2 0x256633586828dc7 0x2b6466d85971a71 0x2d14378497b833a)) (q (w 0xeec66d870b038e 0xe446cc897b0e8a 0x2f3426783ff070e 0x10946218483090a) (w 0x41445284611882 0xa54185890892f7 0xa8c24184cd0c5e 0x118429588a501fe)))) (q (q (q (w 0x21c435b888701c2 0xa8c230852b1ba2 0x2426452810301fe 0x274632783511629) (w 0x138c35086670859 0xe443a284270906 0x3fc0818485070e 0x11842518909114a)) (q (w 0x207c4e8879695b3 0x109c56c88d1111a 0x12141c383910e8a 0x3fc07d84610946) (w 0x242648488a50206 0x7340e882390351 0x2426070890893a3 0x2d645af804301e9))) (q (q (w 0x2d5e23d880d15b3 0x2d5c605c9e910b1 0xa8c26788870166 0x37444aa8dd31212) (w 0x2ce230852b10e2 0x2cc06b8503110d 0x14ac6e98dd110e2 0x2ce48482a308c2)) (q (w 0x1ae4438c06f0249 0x241dd48879b0e 0x361c443870b094e 0x255628283e10de2) (w 0x2d1440b816516bd 0x120c1ff84cf12aa 0x11842428391070e 0x32de1a188da96af))))) (q (q (q (q (w 0x2d5c4aa89d5112d 0x133c1ff83870722 0x25562308483090a 0x1bc25380570399) (w 0x3844aa4b578206 0x25ea059c9090166 0x118457180b301c2 0x242621687ec8167)) (q (w 0x1fb24aac33b1599 0x120c271895513aa 0x1f54177853308c2 0x1af24bdc0e10166) (w 0xffc1c383911b32 0x120c2428bcd099e 0x22942308c41084a 0x25ec07086bd820a))) (q (q (w 0x2ce05987d70fca 0x18bc0be81f50529 0x1b4c36684cd13a2 0x1c6403c83ab185e) (w 0x361c1ca86af0d6e 0xdcc08180ff020a 0x1a8214ac3ff0946 0xa52266c6970cce)) (q (w 0x3fc08280110dc6 0xa5625183730206 0xdb234bc66d0d01 0x27b24bdc33b05de) (w 0x16f4216881b0cce 0x984266897b1026 0xcc0e681d10ab6 0x4141d78395005a)))) (q (q (q (w 0xdcc452810301fe 0xcec24283ff0946 0x1336230848309c6 0x9844bdc97b1019) (w 0xe24016803303a2 0x41415184cd052a 0x11842418485114a 0xa541d78394899b)) (q (w 0x128c1b9810301fe 0xbbc552429587fe 0x2754552c81f0f2e 0xb401981cd032a) (w 0x120c24284cd052a 0x229408280fb0546 0x133605980e108c2 0x1b8c4ab842107c1))) (q (q (w 0xdc46c38011072a 0x4625080ff020a 0x9844f4897b1549 0xcc0e681d1032a) (w 0x4140088389005a 0x133c05982a301f6 0x12141ff8853099a 0x24aa371c4610906)) (q (w 0x109403c807510a2 0xffc37184a7024a 0x120c24284cf06e2 0x38426680b308c2) (w 0x281c67881cc899b 0x33c40e746e3833a 0xf341ca497b839a 0xf344954ae3805a))))))) (q (q (q (q (q (q (w 0x129c0928425005a 0xffc45284cf1257 0x33c62308483090a 0xbac4f486311211) (w 0x1f543bd82ef06a2 0x138c67880fb020a 0x1f943eb84610906 0x2ce07084cd0166)) (q (w 0x34440b7867d055d 0x1ffc46683e085d7 0x50c15742eb85d6 0x1214299896c899b) (w 0x247c41b48cd88c2 0x16e437284e704c6 0xabc2ca821f051a 0x2334688816f1332))) (q (q (w 0x1adc6c38741070e 0x40c251837301fe 0x120c24283ff114a 0xd24354483788c2) (w 0x34842cd81f90b2e 0xeac2738143185e 0x41441b8295072a 0xdcc07f86af0dea)) (q (w 0xffc45281030946 0xa562308483090a 0x13941ff837305d5 0x30bc2cb88d085d7) (w 0x139417583950756 0x120c24283ff052a 0x22946c3810301fe 0x38423084a306e6)))) (q (q (q (w 0xbae26687f4852b 0x23445b4842711d5 0xcc17546a986e6 0x39424184850712) (w 0xa560598461052a 0x165414788871ba9 0xbae688816f1332 0x214c3ff80111255)) (q (w 0xa3c317401186e2 0x33c4571859b0b32 0x319241bc4a7024a 0x12841ca8957098a) (w 0x214c280849b01fe 0x11ec008883706e2 0xdc427184cf10a6 0x1184241848507fe))) (q (q (w 0xbac32a88cd0023 0x12141ff8371099e 0x195400884610906 0x4607082950166) (w 0x39424283890fe9 0xbae00880b308c2 0x10ac369855d13a1 0x74411c88eb0dba)) (q (w 0xfbc4424837839a 0x205c3c7855d06a2 0xa3410b88370b2e 0x266415782890c56) (w 0x7340e8819505d6 0xffc01980fb0942 0x12142678bcd024a 0x407280750906))))) (q (q (q (q (w 0x118414a8011000e 0xe541d583e0800f 0xdcc08180ff1b0e 0x12141c387da8023) (w 0x2cc23087d301ce 0x139c0084295800e 0xbb2008c3ff0fca 0xda431888fb12c2)) (q (w 0x1aa2175c0050d2a 0xcb446888a3048e 0xc8c17587ed09ca 0x26641578289051a) (w 0xd4414a80110066 0x3ec08287d50ef6 0x138c3cd88a50946 0x39c241848507fe))) (q (q (w 0x1c05984610fa6 0x494028807a8023 0xf8435f8d87094e 0x133c24183ff0a0a) (w 0x39c24283870722 0xcc266407b88c2 0x39c3eb83ef9b0e 0x133c14a8cf11baa)) (q (w 0xffc3f287d70022 0x1f4c0738483090a 0x460598461000e 0x34e2059c2910dc9) (w 0xdb214ac3890756 0x2a0c47e44cd8676 0x6ec2b746a98dfe 0xd3c0af82108d7f)))) (q (q (q (w 0x1417382e90696 0x2d942d28b8c85cf 0xa45be48378d32 0xa401781d0910f) (w 0x166c2cc862e8053 0x233636989d0805f 0x242620f84270c01 0x109c48fc66f07c1)) (q (w 0x16e2495c6a70d4a 0x5bc41182af043e 0x2a0e5b182ea8b73 0x22c2571c34516d5) (w 0x15425b1c28b02ce 0x5bc5b14b658b92 0x19c418386a496c7 0x115c00f80a296d7))) (q (q (w 0x148c0a7845108b6 0x1c4c29640a3800a 0x2e36296862e96fb 0x344613282630dc1) (w 0x1c5a6cbc4030b75 0xaa26d4c4eb09ca 0x1b6c0d442a9864e 0x36c61d583af07c2)) (q (w 0x6fa6dbc16d11c9 0x3684556406180c2 0x16f447383231b43 0xe0c1d882949bab) (w 0x3766358873c852b 0x376e0b0815f05c9 0x379e0b3832b055d 0xf526f4c1070179)))))) (q (q (q (q (q (w 0x2e326f5c3b100e6 0x152a34dc69b0bae 0x1a743174b8d8c72 0x37be2ba854a9bdb) (w 0x63a083c10715d1 0x6741dd4ae98b92 0x37be2978dee8777 0x1fec3fe88c51006)) (q (w 0x84600282109be3 0x1d5a1a6c0050699 0x1449d4757800a 0x258e00289629277) (w 0x262a491c0051245 0x144a8498b800a 0x28960028a2492a3 0x29023e0c0050f81))) (q (q (w 0x1451f4a41800a 0x2a560028a94947f 0x249a54ec0051539 0x144ef4927800a) (w 0x66002801893bf 0x2922560c0051581 0x1447d4a49800a 0x9ee002827a91f7)) (q (w 0x8a00fc005003d 0x145de4023800a 0x2eee0028bba977b 0x2f0251ec0051479) (w 0x146034bc1800a 0x30d60028c34980f 0x23fa55ac0051569 0x1447148ff800a)))) (q (q (q (w 0x348e0028d2291c7 0x18ba002c00512f9 0xb1c317497d8522 0x37d610e817c9be7) (w 0xd8a4bec66d12f9 0x643d34df784c2 0x37ee08982e29bf3 0x37f6121823f11b5)) (q (w 0x2b02593c4ef164d 0x1d3a6ffc33b1786 0x206a700c0190046 0x1ce2701c75d18c2) (w 0x7c3a84e058046 0x1a703c0190046 0xa0410240078386 0xa045388a949c13))) (q (q (w 0x8c00f8df89c17 0x5840ae82be9bf3 0x13602683d69c1b 0x1cba707c33511c5) (w 0x2bda708c0190046 0x238c47d8a170cea 0x1334122826b13ce 0xd2c47142458676)) (q (w 0x2aca57bc36d06ce 0x2bdc19a8a9d11c6 0x384e673814e9567 0x3812635c57918d5) (w 0x129a702c019003e 0x14ac29e4e158762 0x38560848e149c2f 0x386601080170f05))))) (q (q (q (q (w 0xba270dc18518d5 0x8424edc15f13b6 0x33c213cc26f04f2 0x1ce235ec6bd020a) (w 0x38763f687970f56 0x84270fc1851aa1 0x8121aac35706aa 0xffc2424e0f9c1e)) (q (w 0xbec17a87ee9c43 0x389608288a49c47 0x1a62713c0950eb5 0x19ac2694e298452) (w 0x38b622383d89c57 0x38be22984591c09 0x3802708c01f1c21 0xd2c1084e01803e))) (q (q (w 0x2bdc5458a9c9c63 0x38d611f81a69c67 0x331a71bccdb020e 0x43470e4e398366) (w 0x1e5c40f829705ce 0x5740bf818314b2 0x3872470c2c311c2 0xa5c552810d1552)) (q (w 0x280c3cb881f0356 0x1af2470c8e10676 0x2384554c2c50ebe 0x91440f48e1800e) (w 0x9fc3ba4e3b8f46 0x9143cb8b131c7b 0x5745af87d09c7f 0x333c05f8e1c9c83)))) (q (q (q (w 0x280c47181ab154a 0x39041228e3f0666 0x38447080071c76 0x1c554801113c2) (w 0x1c35e48e181c2 0x2a967078af68d7b 0x1df407086bd0fde 0x23843f8879f100e)) (q (w 0x1af2470c9e10022 0x388c162875f01c2 0xd3235ec01111c2 0x238c54a48e184ee) (w 0x38c2554c33d066a 0x2f0c1224af7869e 0x7b42c181929c1f 0x9c35c4e1d83ca))) (q (q (w 0x35561c48d549c47 0x38c606b80e50d71 0x1a8a71dc3cd0249 0x283c6974e3f8bbe) (w 0x37e2697c64f19be 0x1af2721c50b0a22 0x1efc55248d991b2 0x182c07b4e45911a)) (q (w 0x392622885229c8f 0x180a725c9d70d79 0xfbc6784e4d8bbe 0x11fc35e800700f6) (w 0x141428183ff07c2 0x230203dc8d906e2 0xd9a1f7c07b01c2 0x16f45c6447f953a)))))))))) (q (q (q (q (q (w 0x30ba5c6cc050b06 0xdc41c48d4f09ce 0x1e5a678c46107fe 0x38626a7c89d1c12) (w 0x38cc00e815f1a16 0x386607d82f51a9e 0x38ce36e86f50691 0x1a9c59a82190ce2)) (q (w 0x109c48486050d42 0xbd43548979083e 0x15467884e71c32 0x118445280fb0946) (w 0xffc1b88e4b07de 0x5ec15646a991b2 0x91c14683489213 0x24ac38c86f70c5e))) (q (q (w 0x361c358866f1a32 0xe241c38295075e 0x40c07f837108c2 0x229446c83ff101a) (w 0x118435e86a90946 0x4435e848d07de 0xa5610d817a8023 0xf421f7c3431bed)) (q (w 0x1ec71243fb87f6 0x1af4230894b0022 0x1ee5e083688023 0x223c1918df715b5) (w 0xbec1228e0b163e 0x1f14351878f0686 0x443f285970b36 0x123600887ff000e)))) (q (q (q (w 0x6540d9855f1109 0x1232354c5990b2e 0xb46c740eb81d6 0x157c1db81251896) (w 0xb8c44280fb0aba 0x166c3518343198e 0x20d42cc859703f2 0x12143f288170d52)) (q (w 0xa2c003828f01d6 0x16642cd862f0512 0xbd40088461091a 0x1184317828b102e) (w 0x123400387e50b32 0x15ba003c0110b36 0x283c2b5401182a6 0xa5c4cb82e681d7))) (q (q (w 0x123667a898a82a7 0x8400b80f51c19 0x1af64f4889e8d53 0x2b6435e46f796b2) (w 0x1c37b847b017e 0x2bdc48046bd88c2 0x210a41ac3391316 0x8440d883210182)) (q (w 0x2bdc318890105c6 0x2afc6a8817f05ce 0x1f3437b86bd106a 0x1af614b800708c2) (w 0x265c4c58af717e9 0x1bde325829718fe 0x3d2246c2970919 0x1bdc05f848d132a))))) (q (q (w 0x1aa435e864b08f6 0x5fc4ce46a988f6 0xba40af848d05ce 0xa5c35e864b0d52) (w 0x1614513448d81c2 0x1c4028461143a 0x1af62bf8a1c8d53 0x1236070848d0d51)) (q (w 0x268a354c57f182d 0xbc440246f78302 0x1236003848d05f2 0x20d623084ef12b5) (w 0x226a46cc5e90ad5 0x13bc3e68e0b137a 0x24ae00386690f2a 0x252e22984591065)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1040433780048076967),(3,8120885333),(5,549493036716564530),(7,131406002446470),(8,74357498236005668575559814),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,80274013601924),(20,26391030702085),(23,7181320242),(26,7674764365755724210318),(30,8154397711225463095432),(38,360328107061862407),(48,1035923583082487951),(61,1085471976418918562),(66,11275468937),(67,14228553877),(81,596754202436091186036826431638),(89,14905446623357811671084),(93,50583239319571),(97,837771247731761301),(103,7748447747163028619411),(117,609139043437913678974176051366),(123,1071984270166769830),(124,1026939476591943827),(131,47832917008403),(157,414377900465692699),(169,9076626847213997441172),(170,139102985756733),(171,3557179428),(172,131957302001805),(173,4990047236500344315675665480597638),(188,10773132750418941878293),(189,10773348923201055662084),(190,10773348927599370608644),(199,810742502202318980),(200,1026915284316102788),(201,1026919682631049348),(210,10846928735012546469894),(211,10847144907794660253702),(212,10847144912193109417990),(222,819750800968704134),(223,1035923583082487942),(224,1130524467044843668),(233,52232104517700),(234,833265998501306502),(235,116561924366485),(249,7674633757517367353480),(251,14765719759),(254,1806001728584532012),(258,100617126486175),(261,262474118076930293647676858374),(263,990910679573217301),(264,102266259734690),(274,563012082741321776),(288,30239925592079),(290,1139511872942579874),(296,131957436063921),(308,8781695141208258961583),(310,8892393620598848618670),(314,8892267488468435869836),(316,1085469776657326242),(317,102266460979345),(330,10773348932546904498180),(336,837769598330101906),(339,3394583752918373408805),(340,68723436593188),(344,170161456337575601869779096912309474443270),(345,1062977070778040357),(356,309521885527245579772184043575),(368,1085486271881797777),(369,855785096552431766),(371,9076626847213796294806),(373,626464157809090749060401610902),(396,119859586490514),(399,1108009767241474203),(416,138551150149807),(422,105014904504479),(426,860288145685758111),(439,80273342496835),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124804368744580),(455,382851053470777349),(457,11953868503918762827780),(458,247610980104290664207699984388),(459,11953940565911115702276),(464,125358554316997),(465,116561924366468),(466,125358017388676),(467,125358554259588),(476,12027664488512367419398),(477,807160482324201356930176049158),(478,12027736550504854511622),(483,117661570228358),(484,126457663250566),(489,941292458993025032),(496,15053020595190753755202),(498,923326993851793540),(500,71335183677961894102401192),(501,932334193106534532),(503,103366441558065),(504,986377388634980484),(505,62127776325680),(506,119860593524899),(509,418877101442646084),(532,4058707082415199346758),(534,139104999932085),(535,62128246087753),(554,8892262985418564313228),(566,116561924366501),(572,981902380739747986),(575,1139515171678830754),(579,445906946349367316),(581,463904850171043881),(582,824251646380515380),(583,66801010733996155004666020),(601,999917878962077846),(603,8523368657784919343254),(604,4026966066),(614,139100570427568),(615,52232909922324),(662,222108194734179),(664,15436906723),(669,55531914371117),(675,128106796458149),(676,76473007690320082902622356),(694,55531042119757),(696,76473745654667421699965096),(713,262463237818372264576912883718),(718,103915861745684),(719,91813382119446),(720,1085498367919128721),(721,67627347927078),(731,13429734148748914294828),(732,901257829432690471489281269780),(733,13429788191944442740780),(743,1080994217999302828),(744,1135039063399170220),(745,1135037413527748780),(754,13503521126143398363182),(759,131957436235982),(760,131957436235950),(761,131957436039342),(762,131407076245678),(817,9187586561223779877033),(828,138555311210682),(834,68726725247036),(843,68726724984891),(845,122105677245192745599516722),(852,136904701313193),(853,1751936540138848260),(854,40134926188580),(855,1769950938648330244),(856,1787965337157812228),(857,103909553528885),(858,1751958533056086060),(859,1823994134176776196),(860,1842008532686258180),(861,59380406575172),(862,136904701305001),(863,74357498236005667501957255),(864,3186967),(865,25994340335139282386731012),(866,3350807),(868,3219749),(869,3252517),(871,3350821),(872,3186983),(874,3252519),(875,3285287),(877,3350823),(878,1769972931565568044),(879,14646976032994075500562),(880,1783483730447679532),(881,722988116472113698553806782468),(882,1819512527466643500),(883,1842030525603495980),(886,1139543212446818480),(887,14352044320389790793794),(888,14499618272979467206722),(889,14794766178158820032578),(891,9335097462319832473769),(894,3350847),(895,62129319952422),(897,139102718107836),(898,3252549),(899,3318085),(902,3252551),(903,3318087),(905,14942340130748496445506),(906,218259904036963),(907,14610298737421724516418),(908,224307217989731),(909,216060880781411),(910,3318111),(911,33853834064321745236099138),(914,62128782958640),(915,139102651064468),(918,80273342496875),(919,756685010740740136),(921,1026900988382969956),(922,729663412976517192),(923,954843394345042004),(924,1134987379439861884),(927,2990405),(930,252563344724350999821138575364),(931,1080944183911415920),(934,963850593599782998),(935,819735405523927094),(936,1035908187637710950),(938,855785089974853685),(939,8523251547150365327510),(943,1491011),(944,100067639189659),(951,6376087637),(955,549493036447842323),(961,86871217586308),(968,56631426015279),(972,138554573168781),(974,1121500773102297223),(976,8523224525002509770911),(978,1139529467276435661),(979,810728206269186100),(981,100616656642183),(982,9224493560170953719986),(984,130298906689572),(986,71939646596776409890603142),(988,1139543211574493397),(990,68726255427661),(992,132503433552034),(993,307042076661112988414421516332),(995,80273342496840),(996,1026921882258235492),(999,1080965077786681456),(1004,1130530513351917630),(1011,43985364615209),(1017,309519165997544756919897989124),(1024,454910297179234340),(1028,136905708339381),(1029,105015575674934),(1036,9076798001593164652694),(1041,486444288650321940),(1043,454900949786730537),(1045,2150098844208105591415719610859524),(1047,2150098844208105591415721020260358),(1049,1117012568181407864),(1050,563005484597682249),(1051,76472675504793973183782980),(1052,8560329705973257527462),(1053,68726255132717),(1055,9335178533160573698252),(1057,1116972980930379896),(1059,9335133490566424862868),(1065,47831507435527),(1073,123616465476733269268643844),(1080,22541464928263),(1086,563017031214809165),(1091,22542538678277),(1096,126457663250575),(1098,136351925543032),(1100,14647012066189342294020),(1104,463922444504809545),(1105,8389378110),(1106,51682885672982),(1107,563009333223923780),(1108,4612194980716322824228),(1109,6308913214),(1110,46733271146546),(1111,46733271162933),(1112,144296340263207871467024375518977994047492),(1113,131401304367238),(1114,1071984270166614182),(1115,32989040254996),(1116,122609238179892),(1117,51682885394454),(1118,9335115471769868869780),(1119,34088551882774),(1120,50583374045204),(1121,119859049816219),(1122,8744567407048492089396),(1123,9335174030110769250488),(1124,60480052568134),(1125,12950091770787864870978),(1126,118478493701241618152095750),(1127,7932955736791659724950),(1128,8389509214),(1129,1121514518809403542),(1130,60479448473622),(1131,139104999931965),(1132,74357830281905344559308966),(1133,8389509182),(1134,68725315878991),(1135,68726255394893),(1136,860284846949548191),(1137,102266461036706),(1138,30240126828564),(1139,1139543212245614780),(1140,1031427680909017257),(1141,262470492037476332793191841836),(1142,16711868600),(1143,950360688592978068),(1144,136903694672053),(1145,959370087072440467),(1146,139104998891581),(1147,454893802491289620),(1148,55529901023268),(1149,9335043396581027332258),(1150,62129319952446),(1151,7047503014054346530993),(1152,7010591510958125162646),(1153,1121531562716209321),(1154,1044936279962443912),(1155,139102986403949),(1156,722987208043732522256977526788),(1157,139102919516314),(1158,1139511323186798761),(1159,382843355748802580),(1160,7932928714643804045462),(1161,968375085894385718),(1162,8389361724),(1163,8389492796),(1164,9076816018191838306482),(1165,45633759518740),(1166,2271904730338006202848682145497134),(1167,15053097165180512075842),(1168,2150190453584585897409895756611588),(1169,76171182117838041390874820),(1170,454892702778163205),(1171,1139514621721690274),(1172,32989040255012),(1173,614073876751733421038140842069),(1174,8389255239),(1175,103912238432364),(1176,828762948898160788),(1177,9335097462319832735908),(1178,463901001477644326),(1179,34088551882790),(1180,486444291267928132),(1181,609122116668432939773768941716),(1182,9224412492627606724791),(1183,423386199232012307),(1184,454892702644117542),(1185,1035926876180766772),(1186,8389492828),(1187,54431530385428),(1188,9335160511064878760114),(1189,1117012568382251128),(1190,486444289657053225),(1191,508967236401504301),(1192,76171219038349435975893196),(1193,136904768676053),(1194,9335079442970702160040),(1195,43985364631593),(1196,68725651497020),(1197,454914145604223049),(1198,103366442475687),(1199,414377898519330836),(1200,12617900199),(1201,76171219038349435975631020),(1202,454910296508121096),(1203,1085495065357181009),(1204,1080989263283986504),(1205,40136872591401),(1206,1026919676791791668),(1207,1026920776303419446),(1208,563017029805252677),(1209,819754093932625941),(1210,6174711876),(1211,81919790981188),(1213,88255274414892394825711620),(1214,563003834994483255),(1215,6936804501124021067825),(1216,46732935602212),(1217,130300517498972),(1218,563009333223923732),(1219,1040423327975784488),(1220,67627213692996),(1221,103915996954786),(1222,68725651431484),(1223,55617265986633109827395657),(1224,454910296977907782),(1225,382843355278901268),(1226,1121499673590669445),(1227,828761849185280148),(1228,46732801359908),(1229,119989355976491107170304004),(1231,92368641007625),(1232,1121500773102297238),(1233,9335097462319832473764),(1234,104465953169457),(1235,1121513967375269942),(1236,30240126844950),(1237,391851654179504150),(1238,8560320698775009263749),(1239,454892702174330888),(1240,563000534983155732),(1241,999903581552361495),(1242,454903698095939622),(1243,83016819294246),(1244,68725181423666),(1245,999886538451083406),(1246,563017031214735452),(1247,1108007568553975958),(1248,283753167957860360),(1249,563017031214342189),(1250,113260906021007),(1251,136904768413877),(1252,1044961022799618212),(1253,990910679707410631),(1254,1044961022799282285),(1255,972895731307806868),(1256,88859811120683203371794438),(1257,1080990366486618164),(1258,68725315903508),(1259,68725315903541),(1260,40135395975206),(1261,74356833941526190629347486),(1262,495452589698629654),(1263,855785096418181265),(1264,8389320789),(1265,626473226339342499452137414834),(1266,116558367203460),(1267,1139511872942645421),(1268,68725181661204),(1269,454914145738465353),(1270,67077793439838),(1271,136905708183736),(1272,136905372786872),(1273,1121523316177813670),(1274,117658348609669),(1275,9076770979996205965510),(1276,118211795779732),(1277,1108005919353659590),(1278,17613609726801645310645872814238875652),(1279,8389304402),(1280,9664012297),(1281,103915996954748),(1282,1062975421308764229),(1283,463901001410486280),(1284,508963388580765734),(1285,8412562077158187901096),(1286,9076694401758298259591),(1287,131957435981998),(1288,33551491928950896100589612),(1289,8389304380),(1290,8389304379),(1291,125906632220841),(1292,495452588557656105),(1293,136905708208311),(1294,136904768413865),(1295,62129320009766),(1296,7584145475),(1297,62129655570480),(1298,1085470876638658719),(1300,132506051084495),(1301,118761685909663),(1302,132505648423119),(1303,563017031214735420),(1304,9076870067985173766183),(1305,563012082606833700),(1306,9076626847213795205143),(1307,1121523316177961144),(1308,1121528813870317752),(1309,1107986675685277871),(1310,828761848111423633),(1311,846777895888347281),(1312,1085470876638830754),(1313,1121531563320213673),(1314,463922444504735766),(1315,1139548157295894663),(1316,846777897297658001),(1317,66498779337617297264885796),(1318,846777897163235461),(1319,1139548160853319868),(1320,1080990368634101844),(1321,1080981565830127687),(1322,463918595878494230),(1323,9076843046387410083975),(1324,1139511872942522516),(1325,139101979844796),(1326,1022420481855627428),(1327,108307264643113),(1328,1022418282630906004),(1329,3800484190580187258921),(1330,130303671771268),(1331,8892371100950437871782),(1332,12617973823),(1333,74357461301979076927676551),(1334,860287595929944118),(1335,8523224525002509566087),(1336,132503500660909),(1337,495452589698654246),(1338,8449437547608159715461),(1339,9076874545743393079471),(1340,9076626847213997645974),(1341,1085498366040080493),(1342,60480052568102),(1343,8523251547150365376687),(1344,8523251547150365401238),(1345,76472675513805023078531222),(1346,9076816013242291151026),(1347,8191210148874717225110),(1348,8191183131675536384150),(1349,101167352111254),(1350,56631627399206),(1351,463926292795432998),(1352,1139531664621674661),(1353,12684599381),(1354,828759100003467423),(1355,14228299911),(1356,463918596079820855),(1357,1139529467276443796),(1358,139100905914530),(1359,1062976521021980836),(1360,68725181661237),(1361,9076870068535266418886),(1362,9334881264245125955743),(1363,9335178529312350109893),(1364,9334903782793018622111),(1365,1130533264211607716),(1366,9335115476717939490980),(1367,1135032458745126981),(1368,454896551270432809),(1369,1139511873076797602),(1370,1139511873076740241),(1371,990909030103941189),(1372,563012082606710825),(1373,16040017982),(1374,40134926057492),(1375,846777897163571333),(1376,9335079423179291426978),(1377,14315051745353585434628),(1378,262468981064678267941168398340),(1379,12349513800),(1380,76473671809121789301661864),(1381,136903627808952),(1382,76472970796818191319736488),(1383,91820294275113),(1384,1787965339640979460),(1385,103366442483775),(1386,508963389520142377),(1387,9261373529272213880982),(1388,1139527266239684754),(1389,7584178224),(1390,391853303446970388),(1391,102266796646454),(1392,5704925252),(1393,6308716599),(1394,121510263562405),(1395,50583642480660),(1396,76473302878739515617616004),(1397,4161200147),(1398,9076626847213796188310),(1399,118209782390943),(1400,1117010917235556406),(1401,81919321194564),(1402,103366375415972),(1403,105015642783906),(1404,391851654649405462),(1405,139102986404027),(1406,802217790180676660166652100612),(1407,14966276158),(1408,4026982453),(1409,4990022473165680938140083596443780),(1410,62129320009798),(1411,3691388975),(1412,454910296977907753),(1413,247725470047715335),(1414,121501739794452),(1415,130299712094288),(1416,1432212305697226798),(1417,846777347407741087),(1418,1107989974220185750),(1419,7584178256),(1420,5839044627),(1421,563012082607079492),(1422,138553766846531),(1423,16912310332),(1424,68727060865084),(1425,9298185950420471021628),(1426,12617908287),(1427,8389484629),(1428,8389361723),(1429,68727060791341),(1430,68727060865116),(1431,9150553421901131186296),(1432,8187682863),(1433,9335115471769868869828),(1434,6308634671),(1435,307042983687519092713074475045),(1436,990895280436936776),(1437,109406776270856),(1438,4132548085960566751276),(1439,33853833906678163944341542),(1440,103366375415956),(1441,4899495977),(1442,7181475876),(1443,262462330902642123870004674578),(1444,9298127387684947132540),(1445,247725470584791078),(1446,56630687899667),(1447,136905372393641),(1448,56631425687559),(1449,59380540940324),(1450,262473817100029646078455365636),(1451,391858250309730311),(1452,139100503318676),(1453,54429986775062),(1454,59380540940356),(1455,139100503318692),(1456,2324537473809313357832),(1457,17613609726801645568886776846857846788),(1458,9335083949869669654692),(1459,1139531664151838868),(1460,876638),(1461,6308732987),(1462,454917444675936324),(1463,139104999932013),(1464,563017030409003053),(1465,563009333827764284),(1466,108312969494662),(1467,1117014768144269524),(1468,74357461157846294518423702),(1469,1049447026616762533),(1470,262474119626695511910847709250),(1471,1026940575633997924),(1472,55528558764037),(1473,2029367050631890780169),(1474,968378385771700374),(1475,76170185763930494244798588),(1476,959382182505193493),(1477,12818792542),(1478,9335137994716076343465),(1479,33539064520742),(1480,14610325770565971460142),(1481,7181475908),(1482,7382483003),(1483,2271899778577775274351287710793772),(1484,15053047628335000698926),(1485,74357830281905344559374511),(1486,981902380337037398),(1487,12684599388),(1488,50583642480708),(1489,454903699236519941),(1490,463901000940683272),(1491,34088820334614),(1492,1071984270166507591),(1493,132503903371409),(1494,999917878961037335),(1495,9261292448533922095272),(1496,76171587928187214358814888),(1497,8412688192243149996164),(1498,495452590436966473),(1499,139104060145851),(1500,75264044833085625088704680),(1501,1026940575633998021),(1502,68916815471344631917691028),(1503,1121517267924459668),(1504,132503634845858),(1505,103366442524835),(1506,609136625549340423124380074134),(1507,4501446951832817950743),(1508,116560582058068),(1509,495452590638293065),(1510,47832446959624),(1511,1080983771162443888),(1512,7859209291242790887558),(1513,5132058759699407531524040141357188),(1514,609136625549358428175966994566),(1515,508966138433806377),(1516,69823657410009289765077124),(1517,131957436063918),(1518,463924644064911433),(1519,563005485335814217),(1520,14646949005897947717636),(1521,130307430326404),(1522,98531217821736868141146180),(1523,12027664488512367419431),(1524,463901001544548359),(1525,17614360195764928077450771906454241284),(1526,56631426162767),(1527,109406776270916),(1528,1139543211641315501),(1529,936845489248256133),(1531,88255311515560969450618884),(1532,55531511914501),(1533,138555311210687),(1534,981902380739747991),(1535,14315177864286972772396),(1536,828762947890700311),(1537,626472923960273126203630182548),(1538,1139548160853319900),(1539,1139543209225412770),(1540,67103426624814251014021262),(1541,1134953840845062164),(1542,609136020532996765652402487430),(1543,508963389319012425),(1544,68915560935102388437680260),(1545,990912328840544404),(1546,8892375604550803300525),(1547,136904768807096),(1548,1062977070912282788),(1549,1121531563320582328),(1550,1121526065091354820),(1551,6752265023136403062824),(1552,9076770979996407218326),(1553,7859128219301800099880),(1554,55531511914569),(1555,499951789131743254),(1556,4989943235330579381132507864924200),(1557,136904701681848),(1558,62128715882575),(1559,2150168177918503742550628840783876),(1560,10810269458237556883522),(1561,454917444139032612),(1562,7010609527006506008721),(1563,549711270910478344306795102350),(1564,139104060350652),(1565,68726255427657),(1566,486444290798026772),(1567,54432000286740),(1568,47834259308599),(1569,5839020087),(1570,5704802357),(1571,696387),(1572,139102718132429),(1574,68726054076466),(1575,548905),(1576,990910679573217413),(1577,4899495944),(1578,71335183677961894706487477),(1579,1135039063399170237),(1580,8389156914),(1581,8389304373),(1582,12684009522),(1583,7248584771),(1584,132506051117201),(1585,932349588215685270),(1586,122060556402769),(1587,5839020054),(1588,51682885648403),(1589,1040457421158686884),(1590,8191327260058758406294),(1591,70126147096801536703266948),(1592,8892393620597305114799),(1593,16712007895),(1594,609136020754362200886062203014),(1595,9076798003793396162710),(1596,8389361717),(1597,14899970129),(1598,122060287893649),(1600,136904701681880),(1601,1139547609218302100),(1602,972894631594926228),(1603,12349472831),(1604,549493036112338997),(1605,136905372786904),(1606,9076798002144061571207),(1607,75264118773202451481403598),(1608,103912238358629),(1609,9335137996365948010660),(1610,70126147164364328817426564),(1611,120960776274015),(1612,12080816263),(1613,1139543212782297220),(1614,67624126308374),(1615,139105066508434),(1616,7932955736241568268438),(1617,68723168157716),(1618,1126035161941164083),(1619,9335178522160759267474),(1620,1130525566757953671),(1621,68727060881470),(1622,1085498915863118012),(1623,1139543212245352635),(1624,9335178456735790374980),(1625,9076748448252428738710),(1626,1139529467276443844),(1627,12818817134),(1628,1031424932129874068),(1629,16106971203),(1630,423386197419933718),(1631,981901280825409620),(1632,131957436039345),(1633,508962288800735305),(1634,9076798001593970114583),(1635,8523251547150365376678),(1636,47834460635158),(1637,7342691439533838475398),(1638,47833453936695),(1639,6789194545579406041221),(1640,262470492037476332793527459884),(1641,136905708339413),(1642,139102651064516),(1643,584377824689863841435209760933),(1644,626468995062080377695128420520),(1645,47832447107091),(1646,2089330846582459044890558647549956),(1647,1040457421293019305),(1648,4612235519709502054470),(1649,423386197889835030),(1650,51682885484599),(1651,67103426629303006630396046),(1652,8449626711987856973988),(1653,147019596829555599771721415410340885545004),(1654,563017029335531597),(1655,463918596079820822),(1657,9335097462319832539309),(1659,8855513637750068994198),(1660,490936345016475718),(1661,14832083004),(1662,130306356584580),(1663,7859141737249454235781),(1664,122603734704231),(1665,51682885427238),(1666,110016824881920224040419396),(1667,119860593524880),(1668,170159961016954809447304334504568998232070),(1669,824251651682721942),(1670,62127776063527),(1671,1139529467410686085),(1672,14610330271413866733609),(1673,999917878961823879),(1674,999917878961578119),(1675,1040450275608092819),(1676,7382720599),(1677,60477300727830),(1678,68727060881502),(1679,262472003526792244406432153644),(1680,46733271195701),(1681,119860794368133),(1682,9335178533160036696237),(1683,1022438075987951764),(1684,131956831281231),(1685,252559716987521837668862312452),(1686,14905212431228647825414),(1687,8855477612800871088297),(1688,8412679160296561352741),(1689,1319590975911280644),(1690,2028404386586195586886435954900998),(1691,262460819745340580137078677510),(1692,262470492037476332790507159556),(1693,495452587550883862),(1694,56628540252207),(1695,999917878961954963),(1696,454892702778335252),(1697,8560118009301034123397),(1698,139104060407987),(1699,549710667369995814319500083332),(1700,15906357421),(1701,62129789599789),(1702,67077793480783),(1703,1135007722753720432),(1705,8560329705974398263431),(1706,2150158272886700121074969509773318),(1707,7859137233649826865285),(1708,8117526774614708363397),(1709,68727664902229),(1710,9076870068535266394247),(1711,51683154124870),(1712,1121515618052923526),(1713,46732801130504),(1714,47832917008437),(1715,3726656680787848798228),(1716,4990062091780815668180820811907206),(1717,68726725271643),(1718,495452589698629687),(1719,71335183677961896250147013),(1720,20771479616327491572077834781940203566),(1721,2150190453584401461496005454520324),(1722,1071983720276615337),(1723,9076622340864583655447),(1724,117661570228361),(1725,1319612968828518444),(1726,68726725238869),(1727,1112492474403037348),(1728,40135395975204),(1729,32039854998555396720361538),(1730,18777597050402363529304283675741339692),(1731,1842020080779714564),(1732,2150158270771006118243477641109550),(1733,463901001746030614),(1734,463918594066391081),(1736,486445391383273513),(1737,3800484172986658979881),(1738,609136019573626447386241253544),(1739,13429788191944442880044),(1740,47832446869511),(1741,4612194981816908029993),(1742,508963388580765718),(1743,136904768422071),(1744,626468994951359367653427159060),(1745,454910297112125460),(1746,4058747620857078947877),(1747,508963389520404553),(1748,119688268305299409180672066),(1749,20771378196846996932004104412875571244),(1750,4169428079253633032233),(1751,2292182188181463838263381710028846),(1752,144294679154188313281223648958407906746374),(1753,262463237744594295481530769412),(1754,810742502202318997),(1755,247727119315140613),(1756,247613398103503846055725809668),(1757,109406776270889),(1758,454910296508039221),(1759,999920077985456336),(1760,990910129817387167),(1761,2150170652891555898194179481714692),(1762,68725584339012),(1763,563005484866117705),(1764,6107619398),(1765,56630956449865),(1766,1643872141999194156),(1767,46730720731144),(1768,454917444138770437),(1769,463926292795170823),(1770,76473450452714097404715028),(1771,46733808074805),(1772,1643850149081956356),(1773,1107989974287311011),(1774,549493036112338963),(1775,14610330274165867102252),(1776,139104060407869),(1777,117661570228375),(1778,119989097659022580941733892),(1779,29140078370836),(1780,26297162090371741957390355),(1781,391853304319385607),(1782,441404995788070962),(1783,1085497268072390852),(1784,59244006547491298290204724),(1785,4501446951832817950759),(1786,10773389486384832880644),(1787,104466222612529),(1788,981897982156111924),(1789,7010591510957521100935),(1790,8388993063),(1791,1139536062399815848),(1792,981897982156128310),(1793,999920075770036278),(1794,1135026966690889852),(1795,1035947774888738918),(1796,132503433453727),(1797,8892159405376585089183),(1798,101167217795220),(1799,1139514072167260329),(1800,981897982156013608),(1801,8191336240867049619598),(1802,391858252457369607),(1803,56631627382820),(1805,1040457421158785193),(1806,4888516330822665503396764843049092),(1807,1031427681043259561),(1808,418881500093194260),(1809,1842045369547112454),(1810,51682885673015),(1811,810735353698770996),(1812,1139540462862180517),(1813,4612109407376003186714),(1814,114903864606728),(1815,1135026966891733116),(1816,1842018981268070406),(1817,3910993502292410744876),(1818,10847144917140509089798),(1819,88859811269309687924940806),(1820,8523251547150365376681),(1821,328801810091524116),(1822,138550344753276),(1823,67077793103919),(1824,100617461981308),(1825,1004414879170551860),(1826,69520023853911953873272934),(1827,72846525433434467273851046),(1828,132506051117263),(1830,62129655119919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696131,get4 s2696131 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696131 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39224bcc5111065 0x102c291499d8a22 0x2fd62f5861c944f 0x24ac44f87cd0489) (w 0x160c2a6492b800e 0x94c1084c4b8b7a 0x1a4c07a85c9199e 0xaec1b2863d0536)) (q (w 0xcec50b88e30586 0x22040c287cd08f6 0xe8a129c007113e 0x27841294c7f881e) (w 0x161c33242539256 0x153c67e854c9257 0x33c64b78484999f 0x2272499c9330745))) (q (q (w 0x31362958b05189a 0x1e1267ac4611b45 0x2a543c68c4d075e 0xa2414c833911c6) (w 0x118470682c3057e 0x35463348d5a989b 0x34467a885912d2 0x94c4818587189a)) (q (w 0x363e1d78c40989b 0x3866426881310f2 0x1aa42468461189a 0x33d46054c4d84a6) (w 0x18dc15f80d108c2 0x27544414c0b989a 0x18dc15f8c0b01a2 0x22a440d49d5989a)))) (q (q (q (w 0x28cc44448a9903e 0x302e1c3810519de 0x302a626cb311c99 0x2232605c2530d52) (w 0x4146778e4b8d52 0x94c24688a91816 0x213a454c9d502ca 0x21644b48b530d52)) (q (w 0x27540b282531152 0x1dc2ef8d2a9153 0x27844414c0b8d46 0x22a61298a431152) (w 0x290e1c3846115c1 0x140c1f08ddd10c5 0x118462088a5076a 0xe341c88669020a))) (q (q (w 0x2164427852b0a7a 0x12343af8a43101a 0x22a432389d502ca 0x22a43238e1904a6) (w 0x22a6129848d08c2 0x198a4eac33b1c1d 0x275445446638c8e 0x15340228cfc9153)) (q (w 0x18dc15f89d58a9e 0x6144818ae18c66 0x94c23d88a90b0a 0xa640bf821084a7) (w 0x157a454c2bd0586 0x35c22edc5db0342 0x4c0c949038b5a 0x6bc2f9856899fb))))) (q (q (q (q (w 0x1aa452a87fc9ae3 0x1c40287f508c2 0x123412987ef020a 0x1236658848084a7) (w 0x180a658c2430d45 0x222a70cc6070846 0x7840574e4f81ee 0xbec12941e183c6)) (q (w 0x248e1d189229ca3 0x1a8c02b855b0e89 0xc044024e539882 0x94e00382531ca2) (w 0x394627a84fd1bf1 0x1a4c1b385c90699 0x1214152853c9cab 0x275c12942a58c5e))) (q (q (w 0x3966003889f1caf 0x40c72dc0710249 0x397e2ea80f69cbb 0x153a730c3b11a71) (w 0x28341bd4e638c66 0x43408987389ccb 0x39a61d789dc9ccf 0x39ae27584e511d5)) (q (w 0x16da29ac5350909 0xd5c1764dcd9b9a 0x39be22b85269cdb 0x2c6a738c5851439) (w 0x57c0f34487890e 0x16143324b1b82ba 0xa2c0b289989ce7 0x197c40f8e631ceb)))) (q (q (q (w 0xe0455785851ce2 0x39641808461090a 0x395e12980e71cae 0x27b272cc3a91cbd) (w 0x5ea72fc5030cde 0x35542424e639af6 0x20ca73bc0ff08c2 0x20ca73cc4f509fa)) (q (w 0xf1c2b94e7b89ea 0x39fe13588fa9cfb 0x190414e88d90421 0x3a06327835505da) (w 0x395c17a8aa50f29 0x2dda72bc0070f9a 0x2c34280849b08f6 0x3a160738e8388c2))) (q (q (w 0x2292743c143115d 0x395c40e81051d0a 0x123272bc00704a6 0xe1c29582a50cce) (w 0x23d415542a588c2 0x57462587ca891b 0x312e1a6836691eb 0x2aa41b688e106cd)) (q (w 0x2aa63d7878511c3 0x22bc1918a691ac9 0x39c43c54a6984a6 0x39c43dd4e858efe) (w 0xa947424e718f46 0x23841528e709d0b 0x94c5348aa91d0a 0x2054722878c854b)))))) (q (q (q (q (q (w 0x29a415286a90cf6 0x5b45b142a58602 0x123624688c094d3 0x148a554c24d11f5) (w 0x20525b1c4390862 0x391632f8c170c96 0x162a738ca8b08fd 0x279c1a64c07980e)) (q (w 0x278a742c4cd06ce 0x279c10886750532 0x9ec1b449e39786 0x3a261a6836893cf) (w 0x3d40df80bf05d1 0x2ee44ca8a9703fe 0xbdc19d829716b2 0x11847128cf09d17))) (q (q (w 0x13f42364e8d81ce 0x16f42b88c1d0a9a 0x5bc4c0446d8a5e 0x3a3c55e884c9d1f) (w 0x118467880e7020a 0x11ec2368e9181ce 0x33d2236c57b0546 0xacc4c04e9381ce)) (q (w 0x3a4c3f0852f0b7a 0x15ec23687d50fb6 0x74436a8d108567 0x2664146846d93a2) (w 0x22940818e250aaa 0xe042424e9580f2 0x206c74a81650a9e 0x3a342978e25101a)))) (q (q (q (w 0xace15980e708c2 0xb444c081c70249 0x389607381050516 0x1e46b181031ced) (w 0x14142818e25101a 0xace3af80e70566 0xace15985771d21 0xd141a3821b1cc5)) (q (w 0x358c6b2898100ee 0x4143ed88af1d26 0x2ad2159c2b30faa 0x39de03c8a010f5e) (w 0xd441b3833d0ead 0x1e146d1878a9d1b 0x39c23080fb1d1a 0x3a360738e77024a))) (q (q (w 0x3a463cd8ab50eb1 0xbdc32f85771d1a 0x228440642b38566 0x3552746c4611c4a) (w 0xf5474685050a06 0x1e452a810301fe 0x2054746c80d075e 0x1d7c15984611c4a)) (q (w 0x19d41a189e69d27 0xc8c34a8d650eb2 0x1f5446088af09c6 0x23060738e930f36) (w 0x1e344f3c3511ce1 0x279c3c24e718f7e 0x376c23f49e78f5e 0x39c445089e688ff))))) (q (q (q (q (w 0x39c623088a501f6 0x3a4e0738e770249 0xf546aac3711aa9 0x40c07f84a113ce) (w 0x14142818e9301f6 0xbdc1598e771ce2 0x2a2c23f42b39182 0x3a424f3c35108ff)) (q (w 0xace46082f70566 0x23063f78add0fe9 0x2f0c40485771581 0x38446082fd0676) (w 0x1fbc6c787f49ce3 0x9c44f14d8f8ffa 0x278a73bc33b099a 0xcec266836706a6))) (q (q (w 0x1dfc6d68792899b 0x39dc3b184cd0f1a 0x2f0c4048ac11836 0x38446082fd0676) (w 0x1dea4f1c2b31ce2 0xbf44048ac1099a 0xacc4f187d30f36 0x1e7c55a875a899b)) (q (w 0xbdc32f85771bfe 0xd4407d847e93c7 0x1ff43fa877d14aa 0x6244f282e688ff) (w 0x2d645af8e8b132a 0x278c23f833b052e 0x133417b846108f6 0x3a32159c2a50566)))) (q (q (q (w 0x20543af8e2508c2 0xacc32586471c4a 0x1f54145848c88ff 0x18c415280e708fe) (w 0x2b2223fc2b30c96 0x363c246c2fd0676 0x1336325864708c2 0xbf419d8e550f19)) (q (w 0x23024f1c7fd0f7e 0x36b43c248c181c2 0x2f0c5278e550f26 0x278c46082fd0676) (w 0x192c3238631099a 0x123472a877e899b 0x1fbc3d182fd0676 0x192c31882a5099a))) (q (q (w 0x1dea266c47f0566 0xbf419d848d1caa 0x11fc26687d30f36 0xa9615282b30c62) (w 0xace172895d1b29 0x11fe17e82f70fdd 0x55615781551045 0xba246c0791ac5)) (q (w 0x133617b88170516 0x21ec2bb8a551109 0x197c42888c19b46 0x13360738461099a) (w 0x205c3c782f713cd 0x23024f1c0fb020a 0x1184404885101c2 0x13343ff48c193c6))))))) (q (q (q (q (q (q (w 0x133615289e31182 0x16642cd84611911 0x8b4625878e9183 0xbf419d8d7f0d26) (w 0x192c40b88c10ffe 0xa943e284cd0c62 0x1336114818e854b 0x23062a58ae90a9d)) (q (w 0xda24f1c0650add 0x238c0f649e5953a 0x395c3f54905920a 0x3ae075856e93cf) (w 0x1fac15288931cad 0x2ba61a687949593 0x53c0a3850b1185 0x2bdc44a83689913))) (q (q (w 0x225634a85c90cea 0x53c6c7c0990ee5 0x2bdc1b34dff8a22 0xbd45524e578312) (w 0x24364868af6954b 0x1ea738c2a510ad 0x16c0404e77869a 0x6400f87c69d17)) (q (w 0x39fc1b44e8d8046 0x260414a88ae9cff 0x3a46552878a852b 0x39c26edc3511bb5) (w 0x2a943be4e71800e 0x3a5611b85929d27 0x2a0a636c51118d9 0x39ee3e687031cf6)))) (q (q (q (w 0x3a561918e951539 0x3a5e3e688411126 0x40c74b8c6d1cf5 0x11ec26288a501f6) (w 0x389440e83510936 0xa9440280e70f2a 0xa9440280e71d06 0x229600382a51592)) (q (w 0x1e4564c0e10249 0x39c60828e711c4b 0x395a657ccaf1781 0xbbc3e68e578676) (w 0x20741778ac116be 0x1f3445281c31ce2 0xa9444989e7054a 0x171410842a5800e))) (q (q (w 0x17ae2f58616914b 0xfa42a682210c41 0xfa4110854c93cf 0x39660ca8e589ce3) (w 0x18e433a8b9b0421 0x3a0e3398e109cf7 0xfa260cc5751831 0x20fa74bc6910c72)) (q (w 0x39b274cc6910816 0x24cc4604e6d836e 0x268a499c01702ba 0x15424d1c5c91c52) (w 0x17646c242298452 0x36163278e6c8bb3 0x33606684dd08f1 0x137614e893d0642))))) (q (q (q (q (w 0x39f2039c073039d 0x24f6050809d04ba 0x343a6abc2971aad 0x58c47a4d0f897a) (w 0x2e6e3278b9a91eb 0x23fa562c3751589 0xdc41ca435d86ba 0x23fe25f8c8e872b)) (q (w 0x37c25e2c64d1789 0xdcc3a24c8f8cf6 0x37a61498de88e8b 0x9124edc16113b5) (w 0xbec707424585f6 0x2ace17a8ab29be3 0x24ea454cbc31151 0xbec705493b9c1a))) (q (q (w 0x240e2ca89029c17 0x3a426d7c5951b5d 0x165c2ec4e0f8f76 0x24f612a893c8bb3) (w 0x24d2164c6690591 0x2471b49358342 0x36c61d88db08013 0x19942a18c510749)) (q (w 0x130c31a84910822 0x27bc31884fb0d22 0xd76177835c9c53 0x37c26f4c4691bd1) (w 0xdcc6d84df18676 0x34262ca8d089b63 0x15a271bc5450d31 0x50c2444e6d8862)))) (q (q (q (w 0x3a466aa84849cfb 0x1a5434c86751149 0x18c431e82ec914b 0x25e628589789d37) (w 0xab274ec21f0c05 0x114c2914e9f82da 0x3a8e20383a29d43 0x3a9627a850b0a41)) (q (w 0x335e2978cd71831 0x2bee4938afb0421 0x1a52753c0230f05 0x14143a24ea98c72) (w 0x3aae12d8d2e8e8b 0x20fa0aac16f02a9 0xbdc60b4ead8ce6 0x305e3238cd3101e))) (q (q (w 0x2ad2757c2f71c51 0x38a43b287871bb6 0x3ab47004eb185ee 0x13ec29381f70f4a) (w 0xa94758880f0986 0x1fdc75787ee9d63 0x305c2bd8eb09d67 0x305a758c647054a)) (q (w 0x305e1528eb10aee 0x23ea758c1551101 0x361275ac36904e2 0x2a7407d893d1912) (w 0x1f3424d8eb5024a 0xa9443384fb0c9e 0x1e541a8885700f2 0x2074758852f0ee6)))))) (q (q (q (q (q (w 0x1fac152886709f6 0xda260bcc17100a 0xa341564eb184e6 0xa24176446d88da) (w 0x2a741558af7036e 0x3ade3278323067a 0x274275cc1b70421 0x1d142534ebb82da)) (q (w 0x1d16316828f1176 0x3af62888099029d 0x3afe27a84fd197d 0x32fc22c84c50a4d) (w 0x3af475f8b770a16 0x1e1c3b283510caa 0x3b06152849b01f6 0x3b0409280791091))) (q (q (w 0x3a6a760c2a50fba 0xda434a88fb036e 0x3b0c0af8e9a9d87 0x57c1764e9b8d2a) (w 0x193c74d8eb702c2 0x1724411878a9d6f 0x2a741088c390b4a 0xd441a7834b0ef2)) (q (w 0x3b0e27d80fb1d6e 0x3b1627d87af1d69 0x1ebc42685c915ed 0xc8c61c8a011d8a) (w 0x1d1415682ab02de 0x3b0c092807900ea 0x32223a2c8530aaa 0x2a746c28641127a)))) (q (q (q (w 0x3ec3be83511d36 0x1e7c27d864f0936 0x49403c87f49913 0x1dea3a2c7451912) (w 0x3a6e07d8eb706a2 0x1e6c27d8eb50eb1 0x87410a86069d87 0x148c41587e9088e)) (q (w 0x14043ac805118c2 0x8dc31688bb094e 0xc8c54e82ab055e 0x3adc60f80271d86) (w 0x1e6c3f287d706a2 0x3ad275bc4fb1d36 0x3adc3bd4ec38686 0x1d143e98e9b024a))) (q (q (w 0x1d1660b8ec109f6 0x205c3d1875f1d29 0xd9c554836c9d2b 0x214c27d8e951553) (w 0x1fbc3d1880f0606 0x195415287450faa 0x8b40c94745982e 0x8420c9c1e71a86)) (q (w 0x175446a424d849a 0x2f6c2188572982f 0x6cc327815a9a87 0x2e2e2808b8a82b7) (w 0x1e5274ac44b0c01 0x1aa274dc7cd11c2 0x183c12846a98602 0xea40f4852301ee))))) (q (q (q (q (w 0x22ec253806d0a02 0x56a128c62d024a 0x3aac6ba415b94ae 0xe1422584048c1f) (w 0x19bc26944058b52 0x3a52269c50308ce 0x3aae68c83e10b52 0x3ade192832b0dc9)) (q (w 0x3adc15781751055 0x361c35b8eab0bbe 0x23e2760c10301fe 0x23e60bb89250716) (w 0x1ae4234828f0179 0x4dc20284d307c2 0x3aaa0a0c1430282 0x5d435c882b0bbe))) (q (q (w 0x50415582af051e 0x101609280710283 0x2acc4edcddb13b5 0x1d1424d864f05ea) (w 0x205c3af84049bb7 0x204c406857d1036 0x1d7c2178ec10af2 0x20342be881b102e)) (q (w 0x204c47c85791026 0x204a202c579101a 0x206c40b875f0282 0x140b282508283) (w 0xc8c19a82ab055e 0x944536836884a3 0x9fc0a0852f0dee 0x1c421780770eba)))) (q (q (q (w 0xa9440784fb080a 0x50640d81250f46 0x116c2808c170c3d 0x5043ae828118c2) (w 0x203c27d8405101a 0x23e47604141854a 0x206c40b875f1026 0x53c1a48afe84a3)) (q (w 0x8dc04b8627051a 0x3ad41918a9d0556 0xa340b986dc94db 0xaac15782370d5e) (w 0x29b41918a9d0dea 0x1bdc1a6875d1d6a 0x1d7c21782510a5e 0x203c27d8405102e))) (q (q (w 0x3fc07d87a3054a 0x206c0a0877f0206 0x38042858e028283 0x17dc140899d0dda) (w 0x13ec3bf880d0282 0x1fbc20282a5101e 0xbb20a0c7451bb6 0xa341554173853a)) (q (w 0x41c6058bcc84a3 0x1d7c66683b105a6 0x10160828c9d058a 0x346c2ea8ba91999) (w 0x167e082859f020a 0x1dc69581371bd1 0x2f3445b823f00e2 0x1d7c1458d6505a2)))))))) (q (q (q (q (q (q (q (w 0x47a3a2c105058a 0x24c0a780150026 0x7cc05384591c86 0x3ad419e8a9d012e) (w 0x200a536c27f0f3e 0x1d14202859f0afa 0x29b2202c5550386 0x11a46954a6d89f6)) (q (w 0x10141a18a6c95ff 0x2f34036877d0eb6 0x1d143fb82c50936 0xa942aa81410386) (w 0x11a401786dc880b 0xc1c0d38d2b0da6 0x8fc0158d990436 0x35941688bcd116e))) (q (q (w 0xb143af828b11ca 0x396446a4745820a 0x70c3a287f494db 0x101620285550282) (w 0xa2c4728b830e89 0x2f343fa8b83820a 0x2e0c3e98add0aaa 0x5042aa8405179a)) (q (w 0x10162298cbe8283 0x32f4252834715fd 0x414162875f19ca 0x29e11980a695ff) (w 0x3a5a5c1c0570951 0x35e407b4ba99346 0x392430a860b03d2 0xf1a605c57d0a46)))) (q (q (q (w 0x391c7248c0b19fa 0xf1a605c57d0a46 0x15bc2b5843b003e 0x19cc24b80050732) (w 0x14bc318863b0cea 0x184445a4c178af2 0x5bc6c04cfd9a8a 0x7c01183789bb7)) (q (w 0x37a61cf839907ea 0x2eec011837d092d 0x2eee1fa801f0032 0xf641eb83851cc1) (w 0x314c0908c669c03 0xdcc1ba84a298a7 0x266c2138b9086e7 0x2742213c4a911aa))) (q (q (w 0x112c52f4b9182de 0x117c2338717092e 0x233252fc4a51336 0x37c0a048cd8d5e) (w 0x391e3cf8e929c07 0x116424b84711bf1 0x1f9c3ad838108a6 0x13ec2808523088e)) (q (w 0x297a72cc2a50fee 0x1fd42178e591912 0x1fc43ff87f709f6 0x391c3e98803054a) (w 0x1fbc0a080d101ba 0x91c4554a5f9c06 0x109e21388d5094a 0x1fd406e8e591912))))) (q (q (q (q (w 0x17dc3f887f701a2 0xa942aa8e470fa6 0x50470187ef14be 0x167c0ec8d4294bf) (w 0x39fc291834306a6 0x296c6fc877d0a22 0x18c431d8673092e 0x13ec3cf8ea90d2a)) (q (w 0x34aa0ecc2a50fee 0xb4c2828e531c2a 0x4146668ce5093a 0x41464e82c50ebe) (w 0x1a4460b87fa9913 0x111c30085a51b5e 0x1404281869f0a46 0xa943fb84fb0936))) (q (q (w 0x32f45c18afe982f 0xd1460b4aff820a 0xcf454e82371912 0x2bfc470850503b2) (w 0x155406980dd0efa 0x1e7c162875f01a2 0x302a0ecc8030386 0x19cc0028691180a)) (q (w 0x39fc6fc833d066a 0x14041a1877d133a 0x155424d8aff0b3e 0x1fdc27d81c30f3e) (w 0x15f414086ed054a 0x1d6a002c1d901ba 0xcf419a8a9504f6 0x1df43cf84fb1552)))) (q (q (q (w 0x380c3fb80050606 0x5041528a5f058a 0x130c6408846800b 0x1fdc0ecc4c31916) (w 0x5040688005054a 0x4143bf40059c06 0x4a609487a68283 0x140c52fc4670949)) (q (w 0x18142d88dde95ff 0x1c5c688844b0c0e 0x24fe234893e8b63 0x2e0e1a38197126d) (w 0xf0c2b9844300d5 0x302e04a80a880d7 0x2c2a60bc6b71d6d 0x1adc34d4b0b8212))) (q (q (w 0x134e26985b08d37 0x55441380d1156d 0x209e3738b988b63 0x1a6433a85c51ced) (w 0xe9465a4b998d2a 0x28162d28a049913 0x12426a1cb990f29 0xb426efc4f708e2)) (q (w 0x15d466b4e03833a 0x18a42514cd78b7a 0x117c3148a4a9c8f 0xa0417d83649497) (w 0xbec0bf82ba9ca7 0x123e24785509cb3 0x2f8a730cbe3092d 0x30c1508497002a)))))) (q (q (q (q (q (w 0x39de07984968187 0x8c00c801f06fa 0x39fe2e38de907ea 0x1a446288be30921) (w 0x3b1e04e81469d83 0x293a159caf70565 0xbdc4ed4ec98c72 0x18d432c8ec09d97)) (q (w 0x19cc6f446598c62 0x3ca5c6cc05171a 0x214c2c94ec18046 0x125c1c0894c9d9b) (w 0x20aa4a6c63b0b4a 0x8dc0ba8e5d9cba 0x2e641918a9d055e 0x1f5c06f877b11f2))) (q (q (w 0x1a42767c7e50f36 0x2ac431d862b0f62 0x16c60b784fb0b62 0xc8c61c894d0d29) (w 0x13ec0aa80d10b62 0x8dc06f8ecc8b63 0x21ec1918a9d0f63 0x1ea4a6c82d0f76)) (q (w 0x1a542e2867515ee 0x16c43dd894d1872 0x647604ecd89f6 0x1ee422b8ec19776) (w 0x3b4627d852703ee 0x250c5e5896712ad 0x1fec3e9858d0ffa 0x18ec24849678fea)))) (q (q (q (w 0x2f0454a877a9da7 0x2aa43cd833d066a 0x1e2a76ac4fb0f36 0xcf45e08a950b62) (w 0x16c43dd4ed7866a 0x3b6476b8aa89db3 0x2a543ca4ed789f6 0x3b5676b8ed49db3)) (q (w 0x1144724843f0c39 0x15446da84969daf 0x2f044ce87789b6b 0x2fd276dc3351dae) (w 0x2fd619a8a9d1782 0x2d7c1778abf0321 0x1dea76ec33b052e 0x19cc7088edf933a))) (q (q (w 0x2e643c14ee1885a 0x7c00c802307ea 0x2d9c5bd84969dc7 0x2ce25bdc42d0c76) (w 0x2adc41b4b3995ba 0x20de216863b0676 0x13ec2fb867b1671 0x1e8c5cc877e956f)) (q (w 0x3b8441b80d1156e 0x3b7419d8c390b86 0x350a55bc4fb17e2 0xe2c29e4d438f9a) (w 0x2a74452417182e2 0x9e46388210914b 0x16f431c86750dee 0x6bc07b42798b06))))) (q (q (q (q (w 0xf1c32286530afa 0x5400985290542 0x125c1c083a50a72 0x169419182ab01a2) (w 0x19cc23886910d2a 0x31c610484fb07ce 0x1872760c4fb1d81 0x31c476085c308ae)) (q (w 0x30c0c94c718502 0x11c434886450c12 0x30e2061c4fb0ce6 0x30c76085c318ba) (w 0x17a412b85310ca6 0xa0424d828b18e2 0xb1427d88a50412 0x7843768e428187))) (q (q (w 0x1d6c22d8c61012e 0x2294140877d11c2 0xc8c580419389f6 0x30c3c58b990a63) (w 0x3972061c4fb0326 0x2034157817511f2 0x37c3bf8b990646 0x229411b875f102e)) (q (w 0x3a2c70e460989f6 0x2bdc0d5890113ea 0xa0417a8aa5156a 0x1824409465383fe) (w 0x229432980c30fde 0x1dfa061c49b09f6 0x31741b44609933a 0xa2c6b28343133b)))) (q (q (q (w 0x1a440798e609733 0xbd44ed86310c6a 0x31c600b802109f6 0x58419d82fb0575) (w 0x170c5dd4e1d82ba 0x32223dcc7b9117a 0x2e3245ec4fb18a2 0x4144d54b8d84f2)) (q (w 0x2eee1a18ce29357 0x32260ce83af1355 0x21fc72ec0df02a9 0x34459c881a9cc3) (w 0xcec4aa883705de 0x1fa443f8e611006 0x200a745c4fb0cf6 0x10b41918a9d0f62))) (q (q (w 0x1fa427d86730d2a 0x1ec63e5888f107a 0xcec31c863b1b69 0x171c61c8691067a) (w 0x13ec3d88bcf1bd2 0x2f3e604814e8f63 0x1e4c288834d0142 0xfb419e8335153a)) (q (w 0x312c3c94c098f96 0x3b063e582c50606 0x37c09280fb05d5 0x200c760881b15ee) (w 0x18f461c85c90f96 0x13ec34a885500f2 0x294c4d542eb8fd2 0x1522529c49b033a))))))) (q (q (q (q (q (q (w 0xf0c2b94ec189f6 0xaca0dcc5ed0372 0x2224529881b05de 0x3c407783eb0372) (w 0x19d410882eb1d82 0x3aa42e486310c7a 0x1f2c6048c390d2a 0x1e4a159c4fb0fd2)) (q (w 0xaea175c81b154a 0xbec21681850c7a 0x2fc0794c098676 0x3b8664488569d83) (w 0xcec72c85cf1871 0x20fe27d883f0c7a 0x3b961b48cc10ad5 0x3152773c2ef12a9))) (q (q (w 0x231c47385710c72 0x15c62c085bd180a 0x22f2463c64b1435 0x3a642934c558c76) (w 0x22f43d285269dd3 0x3b44774cee90c76 0x18ec65a4ed189f6 0x30e434a8be31dd7)) (q (w 0x1d625f1c2b701e2 0x7dc3dc40ab8156 0x13ec5f147b989f6 0x3bb62618ed097c7) (w 0x38a47768be30f71 0x1e9462a4eef8986 0x334a3d2c4fb1d32 0x16046028e998c62)))) (q (q (q (w 0x300c6414ef189f6 0x377a601c4c309f6 0x3baa553c673154e 0x13ec61c86950a86) (w 0x37a473f8b328a87 0xfd41be4b3389f6 0x1a542a18e989907 0x14922a1c4c309f6)) (q (w 0x2bea6efc4510a22 0x11445fa4e9997e2 0x3bce1398a9c9dd7 0x1277ac3450dc9) (w 0x111c1e84ef78546 0x37a43ed8bf5075e 0x335c6da87e30702 0x18ec339833d0676))) (q (q (w 0x16f460288e70c72 0x8bc01a4ef98f36 0xcec1f44efb815a 0x30144738639067a) (w 0xebc4b54efd8b7a 0x35266a485ce9dff 0x2c4647e8b1113d9 0x22825b7c66716dd)) (q (w 0x152a780c9ed0c4a 0x6ec6634f038b4a 0x3b4e76986949e0b 0x1bfa783c2611649) (w 0x2f0c3cf4f09833a 0x3c360ce8d3a9e17 0x3842787c1fd0df1 0x18c43398c230372))))) (q (q (q (q (w 0x1e6c34a854915f6 0x2dbc5114f118a5e 0x67c35c4b6f93da 0x379c0e580d901d2) (w 0xff41f087c302ce 0x175c5118d190c0a 0x3a62eb8f0c81b3 0x1be2786c0d115b9)) (q (w 0x41458881a50dae 0x23f446a83b7047e 0x1b5e2eb8b0514fa 0x3c4e0a1813f055d) (w 0x1bfc47e823f1621 0x1a8412385e49623 0xf4401683969e2b 0x35435c4f1787ae))) (q (q (w 0x12742ae4f1981c6 0x28412f4f1b8c52 0xcec4868e529e3b 0x394e0c28b5e921b) (w 0x3c7e20584070a95 0x22941398ed512cd 0x3b5632a830309f6 0x96c30f84511dc5)) (q (w 0x9cc33986ed06d2 0x3a6427d833b085a 0x1eba376c4fb1daa 0x1eec3d187bf14c6) (w 0x204a376c6ed0f36 0x16343764a63956e 0x37a46da46ed8caa 0x18e461c833d1db6)))) (q (q (q (w 0x16f4348863b0ce6 0xcec27d86ed1dab 0x1bb637685bd1872 0x1f4c77c8ecf0fc1) (w 0x259a767c4fb0fb6 0x25324b3c79f1782 0x253619a89670b62 0x1a5433a8ecd12cd)) (q (w 0x3b3c27d8655129a 0x13ec76a494d8dda 0x2fc476e494d929a 0x1bb6376894d09f6) (w 0x2534376833b11cd 0x8a46da46ed89f6 0x1fa46d387e08453 0x259e2808f00929b))) (q (q (w 0x2c3c5d44ecd8a42 0x2ed42918529088e 0x253478085d70a02 0x163c3f187db0fd2) (w 0x2c3e27d86550dda 0x148a730ce611005 0x111c7308f010a02 0x398627d83af12ae)) (q (w 0x39843fa8e5d1099 0x397443c4e6189f6 0x13ec3768e610ffa 0xacc3d84e61961e) (w 0x388c46042b38caa 0x1664294819f07c2 0xfe42178bb50ac6 0x3bfc5a689570702)))))) (q (q (q (q (q (w 0x175c68c8b43075e 0x19c41328f0e8f63 0x27b45b78b110332 0x336461c48c18dfe) (w 0x148c22386010b4a 0x1fd46c688c10a02 0xacc2eb87b110a2 0x37c56e47b189f6)) (q (w 0x30e41178e969183 0x381c28c85c70836 0x14442858b331bd2 0x37c2c9451989f6) (w 0x3ad41918a9d046e 0x111c4ab83b10ed6 0x1efc44288310a46 0x1ff427d83510a32))) (q (q (w 0x1ff446088150f1a 0x163c73087b1109e 0x146658786550dda 0x204a3d8c94d0fb5) (w 0x3a24a6c81b17ae 0x25345298b0f820a 0x169456682ef0f62 0x1bb427d833b1872)) (q (w 0x1dec1a1814c8f63 0x3c0404f86a30a02 0x38446118afb0bae 0x27e27d879b0fb6) (w 0x153c0ae82b91551 0xcec7548eff0702 0x1d8c1a18ec4929b 0x27c4a685d70d46)))) (q (q (q (w 0x172415980ef0266 0x163c3d885490b8e 0x19cc33a86670caa 0x13ec216833b1872) (w 0x205204fc6ed0a32 0x21e417788371e1a 0x213c3f1833b159a 0x2bdc58a42b389f6)) (q (w 0x2b74092881501f6 0xacc2a485c901a2 0x1f8c3df884f00f2 0x10b461c8631013e) (w 0x27e28c84fb0676 0x112c0cf80331b71 0x3bfc4ab89d903a2 0xace1d78b4d00f2))) (q (q (w 0x189c3118da50559 0x1b7437a83490d46 0x37c4298593064a 0x1bb61408b988a33) (w 0x229406186530c11 0xa8c27d86550936 0x31c43d140c38dda 0xa8c24d86ed0186)) (q (w 0x64e12281928187 0x64c304ce1d0f3d 0x2912061c09f0186 0x41466681938d3e) (w 0x64c5e54653875e 0x1b5c78d8dec8327 0x14ac0c988550bae 0x70c082828b1aca))))) (q (q (q (q (w 0x20346d3881a8327 0x369c3d746d79566 0x64c36b46ed8f96 0x369c40141938dda) (w 0x64c37682450fea 0x383c6b688128327 0x21fc42685d7075e 0x1a746f941938326)) (q (w 0x64c04f42459a36 0x1dc5d140c38186 0x1b5e2348c688327 0x1bb61d78b4d19b9) (w 0xede08183b713b9 0x23d427d8b8d1809 0xb2c2b146f58bee 0x65468547b193ba))) (q (q (w 0x291434f89dc906f 0x25361d781051aca 0xf5a175c7cb05d5 0x1bc4357844b00ee) (w 0x1a8c11f81a50da6 0x2ed42b186230b32 0x175c21783b71a32 0x2d3465d894d05d6)) (q (w 0x69637a81c3075e 0x912175c6f510a9 0x2354122c5591e36 0xb4417585d70f62) (w 0x694082828b1aca 0x1ebc552878485d7 0x6960d282eb101a 0x33344ee869f0951)))) (q (q (q (w 0x3a4c3f742eb820a 0xebc17586091812 0x1fd2304c1a509f6 0x13ec0d286091812) (w 0xf52061c09f0186 0x37c3a241a580ee 0x1e3237ac1c30c13 0x1efc37a8815154a)) (q (w 0x1bd46f887fc8deb 0x53204fc0c3013e 0xd0c2b98443087e 0xb441678133032a) (w 0xa24320829b0532 0x9fc1b140c38c6e 0x2536002809e8deb 0x167c1a1833b1d61))) (q (q (w 0x253427d8e99013e 0x253427d8bf116f6 0x298e76e8a6294a7 0x253427d8bf114a6) (w 0x294c0ae8b6694a7 0x1f82529c94d09f6 0x19ec19d8ab71672 0x2fc453185f709f6)) (q (w 0x294c06884fb129a 0x173c52d849694a7 0x10b434c822d0c76 0x298e27d833b16ce) (w 0x3b9255bca53129a 0x2c464b081b906a6 0x1a7c2b581951979 0x9841f186031982))))))))) (q (q (q (q (q (q (q (q (w 0x167c1a183691a92 0x3aa431885a5020a 0xcec2168e8b0d32 0x19542c884fb013e) (w 0x2bea59cca53129a 0x29c57d4a919522 0x1d7456f8b11012a 0x1e8c3a78a570efe)) (q (w 0x3aa4318867505de 0xcec21689550d32 0x3bc07886550b22 0x13ec04f8b39156e) (w 0x2a42053ca53129a 0x82474c4a53924e 0x37c44a64a91841a 0x106405640a7814e))) (q (q (w 0x13ec19d8548956f 0x3c42588c0a7129a 0x1a642e385c915ba 0x13ec58880d10676) (w 0x2ce604f80a7129a 0xbbc614834f14a5 0x1f54327829716be 0x1d3c1a68ec694a7)) (q (w 0x2aa407d82ef0efe 0x17241088079024a 0x10b434c8675193e 0x3c40688a530676) (w 0x253427d8b1101de 0x294e59c809f014e 0x2ce45298e410f45 0x2bea529c94d0cf6)))) (q (q (q (w 0x17243e38e8d0372 0x19cc07780f10b8e 0x10b42a486990c62 0x253452987af0676) (w 0x13ec04f80a70a5e 0x27c604894c813f 0x1ba204fc0a709f6 0x196432e40a78d6a)) (q (w 0x1faa0dcc4c31c52 0x22022a4c09f1dda 0x1524777809f0b62 0x22046d3889a8a93) (w 0x162c27d81b9013e 0x3bb444541b98a92 0x215a0dcc09f0372 0x6e604f81b91dda))) (q (q (w 0x27c0dc8eed1009 0x3b84773881c8373 0x13ec04f87eb1116 0x1ee442345498372) (w 0x15242618e2917c6 0x2f8c00241b98372 0x6e42618e2903b2 0xbbc56e881c83b3)) (q (w 0x34404f80050fd6 0x173a2a4c09f10ae 0x152453145b194b6 0x25540ec81b9000a) (w 0x152627d81b9000a 0x1524002833b1a85 0x27c0ec84fb0372 0x152617881e683b3))))) (q (q (q (q (w 0x29d22e7c16f1865 0x8c39647b981e2 0x12c24a6c01f0032 0x12d24aac46f097a) (w 0x10f461b4a539966 0x165c2af4a6387da 0x3ec0924b118b32 0x2dbe08b8ebc9673)) (q (w 0x2a8a5bdc3871725 0x194450d4b8d8bce 0x1bf43984a1b8982 0x7ec1ee85070692) (w 0x1a8c5b483df03f2 0x14820fcc5970b36 0x117c25d41fb8982 0x16642cb855c87bb))) (q (q (w 0x166e17b8aec87bf 0x199248dc91b0905 0x38c3584aed85ee 0x27f60cb89fc9733) (w 0x2e8e28584f30a3d 0x157c0b285290a99 0x10042db4be38396 0x2fb42108e4697e3)) (q (w 0x30a60d08a7c9813 0x15ac2b480690379 0x30de1998bc09867 0x31a65388a25152a) (w 0x1482638c3890909 0x8340974c9f89ea 0x336617a89009967 0x1f7c0a780791671)))) (q (q (q (w 0x20443b38aa5012e 0x1e241a982ab0516 0xc8c18982310422 0x1a54348884b09c2) (w 0x216c3fc847101be 0x2a9627a86730f6e 0x13d4552809f16ed 0x13d4339842d0caa)) (q (w 0x12ec6dd87dc954b 0x22da59cc117040a 0x10b43fb880f11ae 0x235c3288b3891af) (w 0x9ec21687f701be 0x1e1c3b284470256 0x12f442487b30a46 0x19cc55284751216))) (q (q (w 0x1a5246bcc9f09ea 0x13d433987b7153a 0x3522552c8d7054a 0x1a6259cc5c506a2) (w 0x2ce659c8cdd867a 0x30f64b68c3d0ff5 0x2ce627a83e71671 0x84459c8c051a49)) (q (w 0x4ac27a867307ce 0x328259ccaa51216 0x2ce40b0815f06a2 0xbb2552caa5022e) (w 0x2ce61ab8a87950e 0x11ec6a1c65516ed 0xa5c5434d6d822e 0x235c5528d6d06ae)))))) (q (q (q (q (q (w 0xaac3fc4a8789ea 0xf2430888d89b1b 0x2746c684bb08ba 0x148c0a782d5012e) (w 0x190432180e11516 0xfb45438b390512 0xc8c3488357054a 0x235c5528d6d0d2a)) (q (w 0x2761f3867309ea 0x13d404e86511a85 0x191204ec8d708f6 0x32ca16ac16102c6) (w 0x19cc6534a878042 0x2bdc5bc82109517 0x2de62e28cdc954b 0x32c25d83c9154a))) (q (q (w 0x2a2c00d80c7025a 0x19441f383ed08ba 0x2a941e440c788ea 0xfb400d812d0196) (w 0x4bc1898a828197 0x12b46928af70196 0x3184339865107ce 0x242c64f8523018e)) (q (w 0x329a063c50909ea 0x19cc06384bb0222 0x13d423a86511216 0x9ec4f240c78a12) (w 0x33f465040cb812e 0x32c22e89c51166 0x53c25d80630792 0xfb40958351022e)))) (q (q (q (w 0x31c23a865107ce 0x142427a85231216 0x1f3404e8a86818f 0x327c260890b018e) (w 0xa943fc409d8a12 0x27c3c340c78fee 0xa9439b412d854a 0x142c5bb412f813e)) (q (w 0x22ce27a847b0f12 0x235c4e2c50b0f11 0x27417b88751166 0x2a1e55a87669167) (w 0x22ce04e87b71166 0xa943d98ab50ec9 0x1f3455a87729517 0x3672650ca8b1c52))) (q (q (w 0x117406589b39366 0x3c0428085230f2a 0x6e442b8c051136 0xd6c3e688671116) (w 0xf9c1f68ca105ee 0x141528695066a 0x22cc33984f5085a 0x2acc3f540cb8386)) (q (w 0x2acc3ee4ca18f9a 0xbdc33084c313b6 0x2740658ca10c96 0x4b204ec8b3054a) (w 0xa9404e88d70a16 0xa943d9409d9166 0x35cc4a040cb8f6e 0xc8c1b482611702))))) (q (q (q (q (w 0xab46f3885f06a2 0x37c002812d055e 0x218441282a302de 0x2b02459c09f0fba) (w 0x20124a0cab305de 0x32863fb8eb3013e 0x192c17b8c070cbd 0x21744598ab310ce)) (q (w 0x25040028ca10372 0x22ce55981b9858a 0x301e52785bd1dd5 0x379c06c82630a31) (w 0xbdc54540d981be 0x294406c451990ce 0x107460388651517 0x22cc299867b1d7e))) (q (q (w 0x2acc3ee8861104a 0x1442f82c51942 0x32fc20e8a8a980f 0x301434888650b8e) (w 0x14650885f180e 0x14cc04e82c50cf6 0x1f7443088251166 0xbbc72b4a8b9566)) (q (w 0x10dc4d94c0796be 0x3c0428085230f2a 0x130c42b888b1136 0xcf473f8af703ee) (w 0x13ec60286950d22 0x301c0028a8b013e 0x163a21bc09d1166 0xbdc1b08de91dae)))) (q (q (q (w 0x1a2c51d8db51752 0x2acc04e833d153a 0x301c31e86390c62 0x2252459c63b09f6) (w 0x13ec45986990a86 0x22566038005013e 0x22ce1b4827b0ec9 0x29444f6850501b1)) (q (w 0x2094299867b10ca 0x2acc3ee885f10c2 0x3661628c071942 0x22cc1c0868d1ba9) (w 0x212406f83511dfe 0x217c28c80d9025a 0x1465088950fba 0x199c55982c5180e))) (q (q (w 0x2acc0dc84370cea 0x27c75787cc81b3 0x1d3206cc0d90f66 0x18c432880bf148e) (w 0xa1c4ae82e505c6 0x62457b8365195e 0x2d7c02182970676 0x39041778ab516b2)) (q (w 0x39044a081b98cf6 0x146606c84378cf6 0x12f468780f31535 0x1edc3d9868d88de) (w 0x12f476848958042 0x1f7c72e886a9167 0x22ce27d88b30ff2 0x7424aec50d1c91))))))) (q (q (q (q (q (q (w 0x5bc03c89af0472 0x16e439d86b51092 0x11b22dcc0df0bee 0xe2c0928d7300a6) (w 0x21944248079135e 0xa3429e84010b72 0x208c6a08de70c56 0x1fdc06f816f104a)) (q (w 0x19ec45987dd10ba 0x36428c82c503f2 0x1e1c1a88ebc88db 0x37c09280fb0eca) (w 0x114c3b2453d9d7e 0x217a2dcc50d0a46 0x164c07d8b51154a 0x37c11b862b024a))) (q (q (w 0xc8c19e8a9d18ba 0x1a446a286990cea 0x14f42dc8cbf0b8e 0x209404e884900f2) (w 0x216c32887f70fba 0x146444a82c503f2 0x2c0a29ec46d01b2 0x2ccc28689551a7e)) (q (w 0x194423784bd1a1e 0x148c22987668b73 0x14443c448b389f6 0x16e4459809d0b72) (w 0x18ec11448b3813a 0x171c3488c390c72 0x16e44598de9173a 0x2254236853d09f6)))) (q (q (q (w 0x11b606c809d0a32 0x394c28cc8951565 0x2aca29ec46d01b2 0x36423685b98f6e) (w 0x243452d883e9167 0x146433d8e410676 0x36429e88b319aa 0x1ecc55940d988da)) (q (w 0x14e206cc46d01b2 0xe1c5ae446d870e 0x244c08b87788a33 0x16e417a82c51566) (w 0x1fe229ec0d9054a 0xa9406880e716b2 0xa9429e84368b73 0x2edc13d443781b2))) (q (q (w 0x3c4c4af483f86c2 0x18b45868aac9167 0xc8c48782ab0702 0x594698883f06d2) (w 0xa943b387b71166 0x1d9c3c48ab506a2 0x1fe42dc853d0f6e 0x20fe06c82a5086e)) (q (w 0x1914511852f10d9 0xb5c01a868904c2 0x2645bb8bfd05ba 0x2ad422985111d7a) (w 0x195423d87670f12 0x21cc3db85c915ee 0x21ac2e38b9d0b7a 0x1fe429e87df1046))))) (q (q (q (q (w 0x20fc2dc85a5086e 0xb5e06c82a5013a 0xb5c43a82f7150d 0xb5e06c82a50f6e) (w 0x2dba16ec50f0f29 0x10de3b4878b06a2 0x3844ba8d6712d9 0x1f8241fc4370b73)) (q (w 0x20fe41f87db184a 0x19ec41f8e411281 0x138c16b853d01b2 0x8c56c85b8907f) (w 0x13f441f8e1116fe 0x36423d809d09c6 0x143c63d45b98a7a 0x5543be87f51612))) (q (q (w 0x3642dc8ee701c2 0x148a0aac53d05ae 0x1e2c22c883f8a1e 0x2740aa8b7f0ed2) (w 0x1aea459c2d70b72 0xc8c34c84850b4a 0x1f6c3f083871bae 0x10dc45946bb8fa6)) (q (w 0xb5c07086bb02aa 0x14f42dc8ee701b2 0x12ec08b875282ab 0x194434a863b086f) (w 0x15cc0af8eb88b73 0x31bc21b46bb8a5e 0xabc1c081650092 0x24435d858f121e)))) (q (q (q (w 0x16e41918335067a 0x114c21a8431010a 0x286c328895d0a46 0x6e4070847b010e) (w 0x364152853d02aa 0x21616b850d07c6 0x2464cf8a010fb5 0xc8c6eb83811b41)) (q (w 0x171c68344378d32 0xaaa2dcc0e1086e 0x3ad4191868b194a 0x6457b837d06fe) (w 0x17241fa801f0046 0x2142dc84370b8e 0x38416b8651013a 0x2a72042c0d902aa))) (q (q (w 0x52c54188c31672 0x1df42878351022e 0x194404e80850f3e 0x14f40aa81b905ae) (w 0x1d6a042c0d9054a 0x1df41a881171d7a 0x6e404282d71ca2 0x364152853d02aa)) (q (w 0x73c02986c28373 0x10de13082c5024a 0x1e47468ebd0f09 0xc8c1b484371402) (w 0x120c31684650556 0x10de4af816d188a 0xaac365832b02f5 0xe0c31684630e2e)))))) (q (q (q (q (q (w 0x257c24484830712 0x38443ed87d7083a 0x49403c87848b73 0x243607d81171167) (w 0x2d442e48a9f0f19 0xb143bc86c315ee 0x2ec1c0862906a2 0x5b462284890906)) (q (w 0xd44459895f02ca 0x2742dc890d086e 0x14cc16b82c503f2 0x21407084fd09c6) (w 0x364152853d02aa 0x143c3c140858372 0x2e741528cbe813b 0x10c400f83c88177))) (q (q (w 0x55619288b081b3 0x8c1fa837919a9 0x11646918cbf003e 0x10de2868c7c8373) (w 0x46a29ec509193d 0x18c456b45b98a1e 0x46a486c6911167 0xb4244490f8026)) (q (w 0x25061978b009227 0x25762d785a71a69 0x191c29785770ad1 0x26be19e834c92eb) (w 0xa1a467c351119d 0x12424d9c2030412 0x26b251dcde909f2 0x1292523c18d14c2)))) (q (q (q (w 0x1b842658715178e 0x2b8c2ee82471206 0x19a446888a313da 0x127c1674a518b5e) (w 0x1c54372829112fa 0x1c5c3898e3f1956 0x294428284c919a2 0x25f62d784030cd2)) (q (w 0x23aa528c21b11d5 0xdf42584a6189e2 0xa944074a8386f6 0x142c46b4a879022) (w 0x1b9c3a085ba91af 0x2a7e2bb854e9517 0x36541b5829d1781 0x19b43358902954b))) (q (q (w 0x2ace05f811c8cdb 0xd9255ac3510f0d 0x262c57a8bb90442 0x2ad417281b715af) (w 0x219455c87f7052e 0xb5c17b886913e2 0x126c42e864b0f66 0x14044684ab58386)) (q (w 0x2c0629185d515b3 0x2c0e06f832f055d 0x1f042c54b5982de 0x1ecc5ac87f71012) (w 0x2ad40e1885d0c96 0xb5e24d82d710d2 0x1e1c3b2827f0409 0x22a2102c2d70fba))))) (q (q (q (q (w 0x368a16bc2fb1316 0x15ba2e7c5cf0c52 0x31a454c15f02c6 0x32a55ac7f9013e) (w 0x2c6a065ce2911da 0x8640e54b1b8b0e 0x1d425b7c16b16a6 0x16f460c4ba98bae)) (q (w 0x2f1e6f483a49773 0x58c0af801d0021 0xfee1ff83fa8023 0x2ff62d385ff1e2d) (w 0x1532465c8cb0a0d 0xf42603c16302ba 0xfd2637cbed075a 0x16f42a84c7d88ea))) (q (q (w 0x163c64fc16302ba 0x23aa650c1631266 0xecc2b14ca5884a 0x11942414ca78346) (w 0x255206dc0db1967 0x10c41e44cfd8792 0x32ac60089dc9a4b 0xd443c14c018bae)) (q (w 0x34c600e80170042 0x3c2a69fc98d0905 0x27226a1c79f0676 0x17444e4c16302ba) (w 0x31f45e94d458a9a 0x5c0108573077e 0x2f4e0b1815f003a 0x58c0ae82011a89)))) (q (q (q (w 0x29e053826698fb 0x23fc16a83ed0cf1 0x23fe237820d0c92 0x173a6a2c3451729) (w 0x16b445345cf81ce 0x1e439748a78706 0x35b600388429acf 0x2f9e2af8be70ab9)) (q (w 0x363632782ef13b5 0x368615182fd1a85 0x1eca0abc28b02ad 0x162c33284c308da) (w 0x1ccc3e385550a56 0x70c00e80170042 0x130441a87b688db 0x27bc3d980cb0fa2))) (q (q (w 0x8400e80170f8e 0x11b43df86470cc2 0x32c3e885a70bee 0x7400b80210e66) (w 0x1edc6d3875088db 0x844f78acb0c8e 0x368a6d2c01d002e 0x11841298db581ce)) (q (w 0x7400b87c70f8a 0x23b43a64db98042 0x1f1c6d287b31b72 0x1e6c010801d002e) (w 0x5c010873308da 0xcbc494446d803a 0x196c76887d102de 0xbdc3a785cf0e6e)))))))) (q (q (q (q (q (q (w 0xbf43d383010e5e 0x5c39987c708da 0x1cdc669801d0042 0x1e9c180872f0b9e) (w 0x1ccc3e3846d05fa 0x369600e8021002e 0x191c3e88d9b0ea1 0x1cdc2618da51da2)) (q (w 0xc043d3872f0b9e 0x1ccc3e3846d05fa 0x11b600e80170042 0x19e26cdc3011ce5) (w 0xb5410688ff0a12 0xbf444a864908de 0x1cbc644874d1596 0x231c3a8874f1b36))) (q (q (w 0x1f1c23d84c31902 0x8400e801708da 0x171c27e8690912b 0x46c1e483f51166) (w 0x74010850f0a1a 0x349451546918a7a 0x23fe25a84b10236 0x23fc22f8b0d0a41)) (q (w 0x1d3432d86570d22 0xa9407083011266 0x58c06580851b42 0x8400e801708da) (w 0x27a232bc8950f66 0x195c3e888ff08be 0x39c50d84c10c92 0x1ecc47682fd0f4e)))) (q (q (q (w 0x7400b8021112a 0x8400e8017013a 0x1d3c3258eca8cb7 0x1cbc32d87b71912) (w 0x1d4432b8c7d0b0a 0x5c2fb846d0f8e 0x358232bc021003a 0x27cc6408011077e)) (q (w 0x11b432b86470aee 0x1482236c15f003a 0x3cc42346578812 0x30e42d88ed28cb7) (w 0x7dc6f445b189f6 0x13ec66a85b10a7a 0x280c16080f5097a 0x5740b082010bee))) (q (q (w 0x4bc3a6867b040e 0x8400b846d1086 0x2a4c3d945b1803a 0x1de2348c5b10fa2) (w 0x1cbc3f384471b82 0x1eec63e85790f8e 0x138c2488381145e 0x12f419187d1122a)) (q (w 0x7401080170b62 0x193416a86670bee 0x148244ac69108de 0x24ce28488ff89e6) (w 0x19e41f6850919f9 0x83600e820d0c62 0x10941c083d10f8d 0x13a448184910842))))) (q (q (q (q (w 0x1a041a3834509c6 0x19a46558d1d0d06 0xc8c3d486510e9e 0x22543a8846f097a) (w 0x5c2d886910fa2 0xb524f9c01d0042 0x11bc44a89f3041a 0x19b2106c5b10d22)) (q (w 0x31041688425032e 0x1a1c4c68627094a 0xb5608287a90d06 0xb543e3813f15b9) (w 0xbec177872f0e9e 0x1f4410687b70646 0x7401080170b62 0x1d441d78c0085ab))) (q (q (w 0x57c4be874f1b1a 0xb5448a87c50f52 0xc8c3408a2f0f8e 0x16c43e8820d0f6e) (w 0x19a4010801d002e 0x1eba16ac5b10fa2 0xbec3a7872f15ba 0x3441518f0b15ea)) (q (w 0x5c0ae81610582 0xb5616a801d0042 0xe0422387e70f8d 0x123c2a8851f0cdb) (w 0x3d425e89450b4a 0x58c0ae81610582 0x743bc850f0fa2 0x2cb43dd80170042)))) (q (q (q (w 0x1f4416a874d041a 0x5c010801d0b62 0x37043368490891f 0x13bc39b84bd08de) (w 0x1d343bc848f09c6 0x5c2d887d105aa 0xbec397801d0042 0xb543a6820d1786)) (q (w 0x83600e8021002e 0x34fa16ac5a51289 0xe1c5b9448f89de 0x8fc6d845b18b4e) (w 0x73c1ea88db1a32 0x1f9c03c85ff0bf2 0x81c2fb8d2f0e5e 0x1f1c1c085ad0f8a))) (q (q (w 0x16940b1815d0aa2 0x210c09787d10e9e 0x74010801708da 0xebc17a8c008cdb) (w 0x1d3c33687510b1e 0x169460387c712fa 0x28bc34186810f76 0x1f143d4815f0bee)) (q (w 0x210c09787d10cd2 0x74010801708da 0x1f4410687a7065e 0x5c2368843025e) (w 0xf1a236c01d0042 0x25043d3466d96c6 0x740108017041a 0x196e25e865a8d0f)))))) (q (q (q (q (q (w 0x18a427189070a71 0xe1c6d183230912 0x196c3d988af01ce 0x5c3e387a70a66) (w 0xe8a32dc021003a 0x1a4634c855109fa 0x334444ac101117d 0x107419288b1120f)) (q (w 0x118c23283830066 0x13d4241848907ea 0xa2c3e287a909c6 0x8400e80170f8e) (w 0x22bc4c0821b01ce 0x18045e98ba88f53 0x1a542238bdb0c62 0x16942e387a90a46))) (q (q (w 0x1ecc45783230d22 0x143c103816302ba 0x1d3432d87bb0ef2 0x8400b87a708da) (w 0x1a342fb820d003a 0x1d3410686870fa2 0x74010801708da 0x45c1a882ec82c7)) (q (w 0x1d3c3c1820d8ca2 0x57c236874d02c6 0x5c010801d02c2 0x192426084b082c7) (w 0x6542b9875088db 0x346c16985d50bae 0x12ec07d81170e9e 0x58c1be837b06fe)))) (q (q (q (w 0x193465587508cb7 0x139434146878962 0x1ea627588a68d23 0x99a3e2cc0f11d5) (w 0x1b7421286eb12ae 0x1814201821919a2 0x175c1a383450c02 0x112446548b18992)) (q (w 0x1324458898d8896 0x286416b872e9163 0x34407383cb0f4e 0x25c46584cf1742) (w 0x1cb42258449004a 0x1e0c0b1849b06de 0x35c07286b693e7 0x30fc60785069597))) (q (q (w 0x1b9438e8acb099e 0x27cc30086050432 0x1cdc0a78ca71162 0x1cb425784bd0f8e) (w 0xd141a1849b06de 0x19343a885d7068e 0x1404328874f0f06 0x4941e6855c93e7)) (q (w 0xf360708489187e 0x3b0419188e916fd 0x1ce448a867f0b4e 0xf3439b8cd5092a) (w 0x1cb407488b10e5e 0x126c1be837906de 0x18dc1f283f107d6 0x1d3c32687510bae))))) (q (q (q (q (w 0x12cc07d869d0ca2 0x14040b1837b13e6 0xf941f883eb1d1a 0x58c39a48e982c6) (w 0x1e9c74383cc8e6b 0xde466a8df10e6e 0xb2c39789f38e72 0x1cd437f8f091a3a)) (q (w 0x1d3c3a885d711d2 0x23a60b186510c9a 0xf344588d1d13e5 0x1cdc07d80e90e5e) (w 0x175c28789550976 0xdf41bd836f0e5a 0x1e0c47481630936 0xda46608572879b))) (q (q (w 0x22bc1688323032a 0xdfc6f887a70516 0x2d8e6b8856e93e7 0x1ef46a68a510a7d) (w 0x169c2d88dc7070e 0x2d8c33485790e66 0xdfc2fb89f30e72 0xfac1bd836f0e5a)) (q (w 0x389439745b182c6 0x12ec39b80fb0b62 0xdf41bd850f12aa 0xd14474834302c6) (w 0x12522d8c783068e 0x38439b49f3897a 0x12ea4f9c0d113e6 0x49404ec0fb013a)))) (q (q (w 0x1f1c397807913e6 0xdf41bd83790af2 0x17ca4f9c8e902c6 0x29462b7856904ae) (w 0x1e0c287846d0b21 0x29444f9837d035e 0x58c1bd83eb11d2 0x1f1a5b1c5f706fe)) (w 0x16422d8c74f0b62 0xfac4748a5113e6 0x17dc1bf816306f6 0x5b9c5b10366)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,139103724535895),(3,8120885333),(4,10847144930335655264275),(5,549493036716564530),(7,131406002446470),(8,1108013067185864867),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,80274013601924),(20,26391030702085),(23,7181320242),(26,7674764365755724210318),(30,8154397711225463095432),(38,360328107061862407),(48,1035923583082487951),(53,609136323133350497794323972231),(57,328789163828887559),(61,1085471976418918562),(66,2072759),(67,14228553877),(72,11275468809),(78,609131486839735685526083108887),(79,139102516093015),(81,596754202436091186036826431638),(83,3910970979345934680104),(85,62870636630557474967060520),(89,14905446623357811671084),(93,9335034403677772824780),(97,4685776422869881184691869354221590),(99,1139528367697461300),(101,139104932528291),(102,117661972979867),(103,7748447747163028619411),(108,1035947775090065607),(109,50583239565331),(116,508963386433019926),(117,74357793388417197140197542),(123,1071984270166769830),(124,1026939476591943827),(131,47832917008403),(148,66195330167925044650475572),(150,139098825105495),(151,9334710100518767632471),(157,414377900465692699),(160,100066162040855),(169,9076626847213997441172),(170,1182075619436259730287581555019915068943941636),(171,3691421732),(172,131957302001805),(173,609136625549358436972127133833),(177,1335409),(184,454917443333464069),(185,9076653871010919268502),(188,10773132750418941878293),(189,10773348923201055662084),(190,10773348927599370608644),(199,810742502202318980),(200,1026915284316102788),(201,55530236723205),(210,40136872591365),(211,10847144907794660253702),(212,10847144912193109417990),(220,76472601839430265340043348),(222,819750800968704134),(223,1035923583082487942),(224,1130524467044843668),(233,52232104517700),(234,833265998501306502),(235,116561924366485),(236,1139536064345866327),(240,8597119588787312271502),(249,7674633757517367353480),(251,14765719759),(252,7181353014),(253,136904097628375),(254,1806001728584532012),(258,9187505485982911357012),(261,262474118076930293647676858374),(262,968374537145335967),(263,990910679573217301),(264,102266259734690),(274,563012082741321776),(276,39216871107069651019518920144669016232),(288,30239925592079),(290,272377941987911963387806146582),(294,860289795288826018),(296,32989308690452),(297,761166616981053492),(308,8781695141208258961583),(310,8892393620598848618670),(314,8892267488468435869836),(316,76473819441643715665666210),(317,102266460979345),(330,88255274563518880117227524),(336,837769598330101906),(338,16979255381),(339,3394583752918373408805),(340,68723436593188),(344,170161456337575601869779096912309474443270),(345,2292167331087087148419728747659305),(356,37782400265222019284017207),(362,15905824860),(363,815247201408401556),(366,136354408882296),(368,1085486271881797777),(369,855785096552431766),(371,9076626847213796294806),(373,56630687875127),(396,119859586490514),(399,1108009767241474203),(416,138551150149807),(422,105014904504479),(426,860288145685758111),(430,105015642857649),(439,80273342496835),(441,6308945987),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124804368744580),(455,382851053470777349),(457,11953868503918762827780),(458,30225949719762040749342724),(459,11953940565911115702276),(464,125358554316997),(465,116561924366468),(466,125358017388676),(467,125358554259588),(475,60480052453383),(476,12027664488512367419398),(477,807160482324201356930176049158),(478,12027736550504854511622),(483,117661570228358),(484,126457663250566),(486,4361079583780465878677853886210103),(489,941292458993025032),(494,9076798001593164415059),(495,7181492294),(496,15053020595190753755202),(498,923326993851793540),(500,71335183677961894102401192),(501,932334193106534532),(503,103366441558065),(504,986377388634980484),(505,62127776325680),(506,119860593524899),(509,51132458672198),(514,8043735294171023548500),(531,277329399876705093782939549700),(532,4058707082415199346758),(534,139104999932085),(535,62128246087753),(539,118761685901457),(554,8892262985418564313228),(566,1121518367436062918),(572,981902380739747986),(575,136901613240372),(579,37783101282031965672341524),(581,463904850171043881),(582,382846104058011670),(583,68725181480980),(601,999917878962077846),(603,8523368657784919343254),(604,4026966066),(614,851279296895164548),(615,52232909922324),(617,539026046698370213314010316848381196312602),(622,5071174397523272421231499501068471),(652,486445391383535689),(662,222108194734179),(664,12684025909),(666,3726688205987186515988),(669,55531914371117),(670,139102919524567),(673,1139547610292068540),(675,128106796458149),(676,70124449861227770748911780),(694,55531042119757),(696,9335174030110769250472),(713,262463237818372264576912883718),(717,9187586534832950468758),(718,103915861745684),(719,1044962112981942327),(720,1085498367919128721),(721,67627347927078),(728,571993284627922415373547085887),(731,13429734148748914294828),(732,8228216230860037439622),(733,13429788191944442740780),(743,454910296507981865),(744,1135039063399170220),(745,1135037413527748780),(748,279808000370424893023302664236),(749,508963389318815791),(754,13503521126143398363182),(757,8892393620597372477615),(759,131957436235982),(760,131957436235950),(761,131957436039342),(762,131407076245678),(772,459414994439020584),(775,8855477612801408032937),(809,499956189326024759),(811,122060287910093),(812,76473745681688469708644537),(813,4990022472861383159634058539835454),(817,1121523315305283753),(822,120960641982598),(828,138555311210682),(834,68726725247036),(835,302206635342917607732869178802747961385022),(838,1139528917520384146),(840,563017029738209340),(843,68726724984891),(845,18777597035544664911038528446848352260),(852,16711999657),(853,1751936540138848260),(854,40134926188580),(855,1769950938648330244),(856,1787965337157812228),(857,103909553528885),(858,1751958533056086060),(859,1823994134176776196),(860,1842008532686258180),(861,609138438938101360918879723692),(862,136904701305001),(863,74357498236005667501957255),(864,3186967),(865,25994340335139282386731012),(866,3350807),(868,3219749),(869,3252517),(871,3350821),(872,3186983),(874,3252519),(875,6308945939),(877,3350823),(878,1769972931565568044),(879,14646976032994075500562),(880,1783483730447679532),(881,722988116472113698553806782468),(882,1819512527466643500),(883,1842030525603495980),(886,2089330851720652086720658160009220),(887,14352044320389790793794),(888,14499618272979467206722),(889,14794766178158820032578),(890,855787295642820753),(891,9335097462319832473769),(894,3350847),(895,62129319952422),(897,139102718107836),(898,3252549),(899,3318085),(902,3252551),(903,3318087),(905,14942340130748496445506),(906,218259904036963),(907,14610298737421724516418),(908,224307217989731),(909,216060880781411),(910,3318111),(911,33853834064321745236099138),(914,62128782958640),(915,139102651064468),(918,80273342496875),(919,756685010740740136),(921,1026900988382969956),(922,657599221734449224),(923,954843394345042004),(924,1134987379439861884),(927,2990405),(930,3763527634444456624148),(931,1080944183911415920),(934,963850593599782998),(935,819735405523927094),(936,1035908187637710950),(938,855785089974853685),(939,8523251547150365327510),(943,1491011),(944,100067639189659),(951,6376087637),(955,549493036447842323),(961,86871217586308),(968,56631426015279),(972,138554573168781),(974,1121500773102297223),(976,8523224525002509770911),(978,9335133490566424862929),(979,810728206269186100),(980,563012081533165641),(981,100616656642183),(982,9224493560170953719986),(984,4058747614811174461495),(986,71939646596776409890603142),(988,8449568153646822473861),(990,68726255427661),(992,132503433552034),(993,307042076661112988414421516332),(994,153825244208539188248218461430575914139692),(995,80273342496840),(996,1026921882258235492),(999,1080965077786681456),(1004,1130530513351917630),(1011,43985364615209),(1017,309519165997544756919897989124),(1024,454910297179234340),(1028,136905708339381),(1029,105015575674934),(1036,9076798001593164652694),(1041,486444288650321940),(1043,277332120402588641210264829996),(1045,2150098844208105591415719610859524),(1047,2150098844208105591415721020260358),(1049,1117012568181407864),(1050,563005484597682249),(1051,824251651212886055),(1052,8560329705973257527462),(1053,68726255132717),(1055,120960709165215),(1057,1116972980930379896),(1059,9335133490566424862868),(1065,47831507435527),(1073,123616465476733269268643844),(1080,22541464928263),(1086,563017031214809165),(1091,22542538678277),(1096,126457663250575),(1098,34088551882759),(1100,14647012066189342294020),(1104,463922444504809545),(1105,8389378110),(1106,1139543211641258146),(1107,4612194975768520532041),(1108,1108013067185733795),(1109,6308913214),(1110,46733271146546),(1111,46733271162933),(1112,18777495630924287294317144621749624887),(1113,1130522268155822230),(1114,1071984270166614182),(1115,32989040254996),(1116,122609238179892),(1117,51682885394454),(1118,9335079440773625299148),(1119,34088551882774),(1120,391853303447068713),(1121,119859049816219),(1122,8744567407048492089396),(1123,16711876791),(1124,60480052568134),(1125,32040039506532928642973762),(1126,2068969203979667413389927084244996),(1127,7932928714643803988118),(1128,8389509214),(1129,1121514518809403542),(1130,60479448473622),(1131,1139531112919277652),(1132,74357830281905344559308966),(1133,8389509182),(1134,68725315878991),(1135,68726255394893),(1136,1139511872137216159),(1137,102266461036706),(1138,30240126828564),(1139,1139543212245614780),(1140,74659102118754268379750463),(1141,262470492037476332793191841836),(1142,16711868600),(1143,950360688592978068),(1144,136903694672053),(1145,959370087072440467),(1146,1139536611148849264),(1147,454893802491289620),(1148,454903698095767557),(1149,9335043396581027332258),(1150,62129319952446),(1151,122060489294037),(1152,7010591510958125162646),(1153,309519165997544756919495245870),(1154,8560127020898335375496),(1155,2150158270771006118240178770640903),(1156,722987208043732522256977526788),(1157,139102919516314),(1158,76473265944738765915865238),(1159,819742003734659205),(1160,7932928714643804045462),(1161,414377896304517125),(1162,8389361724),(1163,8389492796),(1164,9076816018191838306482),(1165,414377898989232148),(1166,2271904730338006202848682145497134),(1167,15053097165180512075842),(1168,2150190453584585897409895756611588),(1169,623994323909329235074583462020),(1170,454892702778163205),(1171,1139514621721690274),(1172,32989040255012),(1173,1121528812863422633),(1174,8389255239),(1175,103912238432364),(1176,828762948898160788),(1177,120411020517589),(1178,56628540219439),(1179,34088551882790),(1180,486444291267928132),(1181,74355727132377067642077332),(1182,74357461319992923332534415),(1183,51682885427219),(1184,8389058613),(1185,1035926876180766772),(1186,8389492828),(1187,54431530385428),(1188,9335160511064878760114),(1189,1117012568382251128),(1190,119860593524843),(1191,508967236401504301),(1192,76171219038349435975893196),(1193,136904768676053),(1194,1108007568553976006),(1195,43985364631593),(1196,68725651497020),(1197,454914145604223049),(1198,20771479616315401206964439781539463174),(1199,414377898519330836),(1200,12617900199),(1201,76171219038349435975631020),(1202,454910296508121096),(1203,1004364846223515721),(1204,1080989263283986504),(1205,40136872591401),(1206,1026919676791791668),(1207,1026920776303419446),(1208,563017029805252677),(1209,819754093932625941),(1210,1121527164602982598),(1211,81919790981188),(1212,1117015316825890936),(1213,88255274414892394825711620),(1214,2535581007852477043588900915265591),(1215,6936804501124021067825),(1216,46732935602212),(1217,130300517498972),(1218,563009333223923732),(1219,1040423327975784488),(1220,67627213692996),(1221,103915996954786),(1222,279806488918002475056046350402),(1223,55617265986633109827395657),(1224,454910296977907782),(1225,382843355278901268),(1226,1121499673590669445),(1227,828761849185280148),(1228,46732801359908),(1229,119989355976491107170304004),(1230,104465416233010),(1231,92368641007625),(1232,1121500773102297238),(1233,9335097462319832858797),(1234,104465953169457),(1235,1121513967375269942),(1236,30240126844950),(1237,47833453879334),(1238,8560320698775009263749),(1239,1139515721770090655),(1240,563000534983155732),(1241,1080966726785761424),(1242,454903698095939622),(1243,83016819294246),(1244,68725181423666),(1245,999886538451083406),(1246,563017031214735452),(1247,1108007568553975958),(1248,283753167957860360),(1249,563017031214342189),(1250,122610245091414),(1251,136904768413877),(1252,127558718431395),(1253,990910679707410631),(1254,1044961022799282285),(1255,972895731307806868),(1256,88859811120683203371794438),(1257,1080990366486618164),(1258,8560320698774942154901),(1259,68725315903541),(1260,40135395975206),(1261,1108003168426844323),(1262,495452589698629654),(1263,855785096418181265),(1264,8389320789),(1265,74357498236005667501695111),(1266,1139515171141959842),(1267,596758434119231254397359390888),(1268,68725181661204),(1269,454914145738465353),(1270,67077793439838),(1271,136905708183736),(1272,136905372786872),(1273,4726373435167924984955150038605887),(1274,117658348609669),(1275,9076770979996205965510),(1276,118211795779732),(1277,1108005919353659590),(1278,2150098843603716459575852614696964),(1279,8389304402),(1280,9664012297),(1281,103915996954748),(1282,1031448570488528965),(1283,463901001410486280),(1284,508963388580765734),(1285,8412562077158187901096),(1286,9076694401758298259591),(1287,131957435981998),(1288,33551491928950896100589612),(1289,8389304380),(1290,8389304379),(1291,125906632220841),(1292,495452588557656105),(1293,16711868599),(1294,136904768413865),(1295,62129320009766),(1296,7584145475),(1297,62129655570480),(1298,1085470876638658719),(1299,130307027861709),(1300,132506051084495),(1301,118761685909663),(1302,132505648423119),(1303,563017031214735420),(1304,9076870067985173766183),(1305,563012082606833700),(1306,9076626847213795205143),(1307,1121523316177961144),(1308,1121528813870317752),(1309,69219046926248289211367629),(1310,828761848111423633),(1311,846777895888347281),(1312,1085470876638830754),(1313,55531176370249),(1314,463922444504735766),(1315,70126147105802138955186309),(1316,846777897297658001),(1317,8117526740523471757348),(1318,846777897163235461),(1319,1139548160853319868),(1320,74357793388417197140459718),(1321,609133602681357525397930434710),(1322,463918595878494230),(1323,9076843046387410083975),(1324,1139511872942522516),(1325,139101979844796),(1326,1022420481855627428),(1327,51683154124822),(1328,2535563671855633374902139767603244),(1329,549707946696533826645857058962),(1330,130303671771268),(1331,8892371100950437871782),(1332,2150098843603716500108249126813702),(1333,74357461301979076927676551),(1334,70126220356796744439488534),(1335,8523224525002509566087),(1336,132503500660909),(1337,495452589698654246),(1338,8449437547608159715461),(1339,9076874545743393079471),(1340,9076626847213997645974),(1341,1085498366040080493),(1342,60480052568102),(1343,8523251547150365376687),(1344,8523251547150365401238),(1345,609133602681357510002217107588),(1346,9076816013242291151026),(1347,1139528367697477686),(1348,8191183131675536384150),(1349,307042076882518952194490089516),(1350,56631627399206),(1351,463926292795432998),(1352,1139543211641364661),(1353,12684599381),(1354,828759100003467423),(1355,14228299911),(1356,463918596079820855),(1357,1139529467276443796),(1358,139100905914530),(1359,9187519006130528878756),(1360,68725181661237),(1361,9076870068535266418886),(1362,4990069519117491696935660797886626),(1363,76473155304808919596728533),(1364,1139531664621764770),(1365,1130533264211607716),(1366,9335115476717939490980),(1367,1135032458745126981),(1368,454896551270432809),(1369,963857191810539654),(1370,1139528365549494324),(1371,8744693552372574724238),(1372,563012082606710825),(1373,16040017982),(1374,40134926057492),(1375,846777897163571333),(1376,9335079423179291426978),(1377,14315051745353585434628),(1378,32039670540121858879045636),(1379,12349513800),(1380,5704433672),(1381,1824004582758588422),(1382,76472970796818191319736488),(1383,91820294275113),(1384,1787965339640979460),(1385,103366442483775),(1386,508963389520142377),(1387,5050884549397945726740479773835426),(1388,14966300782),(1389,7584178224),(1390,391853303446970388),(1391,102266796646454),(1392,74659729681894428019957924),(1393,6308716599),(1394,121510263562405),(1395,50583642480660),(1396,1116997722492387448),(1397,4161200147),(1398,136904768684215),(1399,118209782390943),(1400,1117010917235556406),(1401,81919321194564),(1402,103366375415972),(1403,105015642783906),(1404,391851654649405462),(1405,9335043392732535292066),(1406,802217790180676660166652100612),(1407,6107619350),(1408,131406405173373),(1409,8389042212),(1410,62129320009798),(1411,3691388975),(1412,454910296977907753),(1413,391843407506776071),(1414,121501739794452),(1415,508963388580618281),(1416,7181492262),(1417,846777347407741087),(1418,1107989974220185750),(1419,7584178256),(1420,5839044627),(1421,9187564017384435294371),(1422,138553766846531),(1423,16912310332),(1424,68727060865084),(1425,9298185950420471021628),(1426,12617908287),(1427,8389484629),(1428,8389361723),(1429,68727060791341),(1430,68727060865116),(1431,9150553421901131186296),(1432,8187682863),(1433,76473007681314534593249460),(1434,6308634671),(1435,307042983687519092713074475045),(1436,74357129084925021374374038),(1437,109406776270856),(1438,4132548085960566751276),(1439,33853833906678163944341542),(1440,103366375415956),(1441,4899495977),(1442,7181475876),(1443,262462330902642123870004674578),(1444,9298127387684947132540),(1445,247725470584791078),(1446,56630687899667),(1447,136905372393641),(1448,56631425687559),(1449,59380540940324),(1450,262473817100029646078455365636),(1451,391858250309730311),(1452,68726255165481),(1453,54429986775062),(1454,59380540940356),(1455,139100503318692),(1456,2324537473809313357832),(1457,4685768985557095059709888788570175),(1458,9335083949869669654692),(1459,1139531664151838868),(1460,876638),(1461,6308732987),(1462,454917444675936324),(1463,463926289976598566),(1464,563017030409003053),(1465,5030609574989688785232080579469375),(1466,108312969494662),(1467,1117014768144269524),(1468,139104395952301),(1469,58830650777673),(1470,262474119626695511910847709250),(1471,1026940575633997924),(1472,55528558764037),(1473,30240126918697),(1474,968378385771700374),(1475,76170185763930494244798588),(1476,959382182505193493),(1477,14966841466),(1478,74357830281905344760897734),(1479,33539064520742),(1480,727939574434689301093657149446),(1481,7181475908),(1482,7382483003),(1483,2271899778577775274351287710793772),(1484,14647012061239258005510),(1485,8892375605650314944687),(1486,981902380337037398),(1487,12684599388),(1488,50583642480708),(1489,986407079945830559),(1490,463901000940683272),(1491,34088820334614),(1493,132503903371409),(1494,999917878961037335),(1495,9261292448533922095272),(1496,76171587928187214358814888),(1497,8412688192243149996164),(1498,495452590436966473),(1499,139104060145851),(1500,1139543212379906212),(1501,860239211713191958),(1502,68916815471344631917691028),(1503,1121517267924459668),(1504,132503634845858),(1506,70126220933327874010955926),(1507,8043739796121383903364),(1508,116560582058068),(1509,495452590638293065),(1510,47832446959624),(1511,8191336257911895875726),(1512,7859209291242790887558),(1514,609136625549358428175966994566),(1515,508966138433806377),(1516,69823657410009289765077124),(1518,463924644064911433),(1519,563005485335814217),(1520,14646949005897947717636),(1521,584377824689341376590575378470),(1522,98531217821736868141146180),(1523,98531513046213137300832328),(1524,463901001544548359),(1525,17614360195764928077450771906454241284),(1526,56631426162767),(1527,109406776270916),(1528,13429734148748914237484),(1529,936845489248256133),(1530,76473450484232698465853602),(1531,88255311515560969450618884),(1532,55531511914501),(1533,138555311210687),(1534,6571810230749138735093132105924657),(1535,14315177864286972772396),(1536,455617248938149355001932865606),(1537,1139547610292068500),(1538,1139548160853319900),(1539,129757943210147),(1540,463918595811434566),(1541,7674561686727914750087),(1542,609136020532996765652402487430),(1543,508963389319012425),(1544,68915560935102388437680260),(1545,990912328840544404),(1546,8892375604550803300525),(1547,262463237855265752722788368388),(1548,1085497268072390820),(1549,1121531563320582328),(1550,1121526065091354820),(1551,6752265023136403062824),(1552,9076770979996407218326),(1553,7859128219301800099880),(1554,55531511914569),(1555,499951789131743254),(1556,495452590638030895),(1557,136904701681848),(1558,62128715882575),(1559,2150168177918503742550628840783876),(1560,10810269458237556883522),(1561,609138438975003871658447847592),(1562,7010609527006506008721),(1563,1085471426193268898),(1564,139104060350652),(1565,68726255427657),(1566,8412526004923814805524),(1567,54432000286740),(1568,47834259308599),(1569,5839020087),(1570,5704802357),(1571,696387),(1572,139102718132429),(1573,846777896559460511),(1574,67077793480751),(1575,548905),(1576,990910679573217413),(1577,47833655304213),(1578,9335183030162325938380),(1579,1135039063399170237),(1580,8389156914),(1581,8389304373),(1582,12684009522),(1583,7248584771),(1584,132506051117201),(1585,932349588215685270),(1586,122060556402769),(1587,5839020054),(1588,1085468677414076575),(1589,1040457421158686884),(1590,972891331717488790),(1591,463924642991120452),(1592,382851053202341893),(1593,16712007895),(1594,609136020754362200886062203014),(1595,9076798003793396162710),(1596,8389361717),(1597,14899970129),(1599,121510263562372),(1600,136904701681880),(1601,65894242622850078675615876),(1602,972894631594926228),(1603,12349472831),(1604,463918595274367017),(1605,136905372786904),(1606,9076798002144061571207),(1607,76471790025011701868167220),(1608,103912238358629),(1609,9335137996365948010660),(1610,70126147164364328817426564),(1611,120960776274015),(1612,12080816263),(1613,1139543212782297220),(1614,67624126308374),(1615,1139543212245418147),(1616,5132063717505042357372826284261539),(1617,68723168157716),(1618,2150170653798176453410861072367660),(1619,495452588758982663),(1620,1130525566757953671),(1621,68727060881470),(1622,1085498915863118012),(1623,9335137994713928704162),(1624,67074370428967),(1625,50583239294995),(1626,1139529467276443844),(1627,12818817134),(1628,1031424932129874068),(1629,16106971203),(1630,423386197419933718),(1631,981901280825409620),(1632,131957436039345),(1633,508962288800735305),(1634,9076798001593970114583),(1635,8523251547150365376678),(1636,47834460635158),(1637,7342691439533838475398),(1638,47833453936695),(1639,8560320698774942154884),(1640,262470492037476332793527459884),(1641,136905708339413),(1642,139102651064516),(1643,76473450461726243993059496),(1644,855784546259771542),(1645,47832447107091),(1646,139104060407981),(1647,1040457421293019305),(1648,4612235519709502054470),(1649,423386197889835030),(1650,51682885484599),(1651,67103426629303006630396046),(1652,8449626711987856973988),(1653,147019596829555599771721415410340885545004),(1654,563017029335531597),(1655,463918596079820822),(1656,8412534999478484516884),(1657,9335097462319832539309),(1658,454911396825079828),(1659,8855513637750068994198),(1660,490936345016475718),(1661,14832083004),(1663,7859141737249454235781),(1664,122603734704231),(1665,51682885427238),(1666,110016824881920224040419396),(1667,119860593524880),(1668,20771479616321144268780476713712910342),(1669,824251651682721942),(1670,62127776063527),(1671,139102651064453),(1672,14610330271413866733609),(1673,999917878961823879),(1674,999917878961578119),(1675,1040450275608092819),(1676,7382720599),(1677,60477300727830),(1678,68727060881502),(1679,262472003526792244406432153644),(1680,46733271195701),(1681,119860794368133),(1682,126457864577158),(1683,1022438075987951764),(1684,131956831281231),(1685,252559716987521837668862312452),(1686,14905212431228647825414),(1687,8855477612800871088297),(1688,12819292323),(1689,1319590975911280644),(1690,2028404386586195586886435954900998),(1691,262460819745340580137078677510),(1692,262470492037476332790507159556),(1693,495452587550883862),(1694,56628540252207),(1695,563000536660934676),(1696,454892702778335252),(1697,139100570279988),(1698,7382458423),(1699,549710667369995814319500083332),(1700,1080994217999302846),(1701,62129789599789),(1702,67077793480783),(1703,1135007722753720432),(1704,8389492821),(1705,8560329705974398263431),(1706,262470492295739760873408970758),(1707,959367338091946117),(1708,8117526774614708363397),(1709,68727664902229),(1710,9076870068535266394247),(1711,51683154124870),(1712,1121515618052923526),(1713,46732801130504),(1714,47832917008437),(1715,6198763607988143464457),(1716,4990062091780815668180820811907206),(1717,68726725271643),(1718,9150242659781671837781),(1719,71335183677961896250147013),(1721,2150190453584401461496005454520324),(1722,1071983720276615337),(1723,9076622340864583655447),(1724,117661570228361),(1725,1319612968828518444),(1726,68726725238869),(1727,1112492474403037348),(1728,40135395975204),(1729,32039854998555396720361538),(1730,8523220018653901873302),(1731,1842020080779714564),(1732,2150158270771006118243477641109550),(1733,463901001746030614),(1735,1117006517712838776),(1736,486445391383273513),(1737,3800484172986658979881),(1738,609136019573626447386241253544),(1739,13429788191944442880044),(1740,47832446869511),(1741,136904567357609),(1742,508963388580765718),(1743,136904768422071),(1745,454910297112125460),(1747,508963389520404553),(1748,119688268305299409180672066),(1749,20771378196846996932004104412875571244),(1750,4169428079253633032233),(1751,279807395833728110513388732462),(1753,262463237744594295481530769412),(1754,454910297112125493),(1755,247727119315140613),(1758,454910296508039221),(1759,999920077985456336),(1760,990910129817387167),(1761,2150170652891555898194179481714692),(1762,68725584339012),(1763,563005484866117705),(1764,6107619398),(1765,56630956449865),(1766,277331515939669825596911108140),(1767,46730720731144),(1768,454917444138770437),(1769,463926292795170823),(1770,76473450452714097404715028),(1771,46733808074805),(1772,1643850149081956356),(1773,454903698095996969),(1774,549493036112338963),(1775,132505648357535),(1776,139104060407869),(1777,117661570228375),(1778,119989097659022580941733892),(1779,29140078370836),(1780,1031444175731146949),(1781,391853304319385607),(1783,1085497268072390852),(1784,16980025513),(1786,10773389486384832880644),(1787,104466222612529),(1788,981897982156111924),(1789,7010591510957521100935),(1790,8388993063),(1791,9150517410147079471224),(1792,144296506903556983148246651605430898327556),(1793,463901001544704022),(1794,1135026966690889852),(1796,132503433453727),(1797,1085467027341328543),(1798,101167217795220),(1800,981897982156013608),(1801,8191336240867049619598),(1802,391858252457369607),(1803,56631627382820),(1804,62129655373872),(1805,1040457421158785193),(1807,1031427681043259561),(1808,418881500093194260),(1810,46734143463446),(1811,810735353698770996),(1812,139104932765880),(1813,4612109407376003186714),(1814,114903864606728),(1815,1135026966891733116),(1816,1842018981268070406),(1817,3910993502292410744876),(1818,10847144917140509089798),(1819,9335101965919057313957),(1820,8523251547150365376681),(1821,328801810091524116),(1822,138550344753276),(1823,67077793103919),(1825,1004414879170551860),(1826,1121523862912942134),(1828,132506051117263),(1829,9298280510623241437286),(1830,62129655119919),(1831,74962182511230070920511590),(1832,1139532215585505332),(1834,76473782494089831186186399),(1836,846776247694762153),(1837,40133650972679),(1839,62129319927895),(1841,262473513614020486333089488900),(1842,609126650177158998776142250116),(1843,9297983259302731743356),(1844,495452589698654230),(1845,2535563671855448907461402672087084),(1846,74357719601440902302277839),(1847,132505916866765),(1848,71335183677961894102442152),(1850,90715413995573),(1851,66498779337643690845945988),(1852,1139547059999326328),(1853,5132071149981424160061995609325730),(1854,46733808082964),(1856,4888635188480499354405059534512278),(1857,9335183018066892357672),(1858,9334899279194196557983),(1860,846773498512949407),(1862,119860593524808),(1863,454910295300022313),(1864,2150158272886847717547753259286534),(1866,508967238280781897),(1868,9335137989765656592546),(1869,1139547057515995256),(1870,508967235126427693),(1871,238718270792957957),(1872,122060556329105),(1873,116562259910788),(1874,139102919524511),(1875,8043708269821393158276),(1876,139103456428220),(1877,8275502925988131232969930811449410),(1878,9335133490566693347532),(1882,9335043397681277059217),(1883,1819512527668027438),(1885,727939572700690847966047551493),(1886,932349587141869713),(1887,1139532215988371540),(1888,98966181159044),(1889,9335043396580020461631),(1892,1139543212245672124),(1894,8117540232081034633289),(1896,1139536064547561652),(1897,9335043411976606220476),(1900,9150413819659941068920),(1903,1085488470368256040),(1904,9150125549145909813289),(1908,9335133490566693322965),(1910,1139547610224959668),(1912,1139547611097506005),(1913,1139543209560907938),(1914,14905446627756126617644),(1915,139103723774005),(1917,7674764372902818226318),(1918,9335137996365947961512),(1919,463918595274473513),(1920,508963389050642505),(1921,1044961022799544429),(1922,8523251547150365376647),(1923,12616982577),(1924,508963389050380329),(1926,671084178133409833),(1930,110621214004751794283593791),(1931,97926681115946059326627910),(1932,1842008535035191302),(1933,495452590235639891),(1934,71938724074897649618436255),(1935,1044961022799651021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696131 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e9a56bc2f715ad 0x2dcc3e38ad7136a 0x2d8c2d881b30e5e 0x27cc3998343032a) (w 0xdec1f588e914a2 0x2b5e2fb837f02c6 0xb8c5b1c1170f05 0x164456b834305ee)) (q (w 0xfac4748a5113e6 0x17dc1bf816306f6 0xbd45b1890093e7 0x15cc2f9834313e6) (w 0xdfc474837b15ae 0x16c42fb816307d6 0x240617e88ec8b63 0x27ce3a783cd0f8d))) (q (q (w 0x1d3a56bc70d17cd 0x12ec3e383cd16c6 0xdf41bd88d10a02 0x1d442eb88e902c6) (w 0x2144f943cd8b62 0xf3439c85b10ea2 0x16c618088ec879b 0x1cdc474c4bd0921)) (q (w 0x1ce448a84e309de 0xdf41bc83230676 0x140434349f382c6 0x58c1be837b1146) (w 0x1cba343c739079a 0x15440c281650396 0x26f42d285fb16fe 0xde41f8837f0cfe)))) (q (q (q (w 0x13bc0b183e507d6 0x15cc0ca84bd0e6e 0x32ac2ea87510c9a 0x1ce433486870d46) (w 0xf340b1837b06fe 0x12ec32d811a8d0f 0x18c433386a50a02 0xf340b1837d06f6)) (q (w 0xe0c6a688ca8cb7 0x122431284631156 0x138c2d280e10906 0x1cdc32d842d0d26) (w 0x1cb40428cd50f8e 0x58c24d837906de 0x196e34389f3079a 0x3ec343c4bd0965))) (q (q (w 0x1d3c3518627059e 0x23f4280837b0ca2 0x19343a881630bae 0x39c74849f3879a) (w 0x27cc39b87c715d6 0x24dc2ae81a3084a 0x1e9c31186250cde 0x175c32d88fd0d46)) (q (w 0x1944326874f0ea2 0xb3a4f9c3cd0e5a 0x49204ec28b013a 0x6cc07387c71ace) (w 0x1d4425d857301f6 0x236c65585010baa 0x1d3c04287391146 0xdf41bd837f013a))))) (q (q (q (q (w 0x1e9c4f983cd02c6 0x335439c409d8cb6 0x1cdc1bc85011146 0x25540b183cd013a) (w 0xdec4f9809d0e6e 0x13bc243409d82c6 0x169c41143cd870e 0x196e15180f2890f)) (q (w 0x19824f9cbb10c89 0x15fc5284b6385fa 0xdec1bf85f70c8e 0x1d425b9c16307d6) (w 0x41439a8b731b3a 0xf941f5809d173a 0x23c25b9c16307e2 0x2dcc3a788f18986))) (q (q (w 0x2e7439682530e6e 0xfc41f283eb013a 0x36525b9c2a302c6 0x8265fd86790412) (w 0x192c17982970c8a 0xdfc2aa8c890e9e 0x28dc4f94ba98e5e 0x27ce32382f3052e)) (q (w 0x1d444f98add0e9d 0x32d424a80d11752 0x2dcc397837f0986 0x2e7439a837906fa) (w 0xfc41f283eb013a 0x2dcc10449f382c6 0xfc404e89f30176 0x191417983eb07ca)))) (q (q (q (w 0x58c1be864b052e 0x30745bf420986fe 0x2eba51bc5a50b4e 0x82452886790aee) (w 0x192c17982970c8a 0xdf41bd837f0bee 0x2744f980bb16e6 0x58c1f583e507e2)) (q (w 0x1ce451b8d5a8413 0x27cc39b83790176 0xfc41f283eb013a 0x1ccc1c3898902c6) (w 0x191c51b8bd50aee 0x2dcc1bd837906fe 0x27405d87390e6a 0x58c1f583e507e2))) (q (q (w 0x262610489f30e6e 0x1d3c4c48dad0ea1 0x2e745b9872f0412 0xfc41f283eb013a) (w 0x1e9a104c73502c6 0xa9439c820913ae 0xf941f5809d173a 0x1ce24c4c16307e2)) (q (w 0x124465a84e318f2 0x58c1be83790986 0x262439b82090f4e 0x26262718c788413) (w 0x39da4f9c5d71769 0xdf41bc82a31312 0x4bc39c80070e6e 0xf941f5809d173a)))))) (q (q (q (q (q (w 0x824421816307e2 0x1d3c17882e2946f 0xbac07d81950686 0x3c6c52a85631956) (w 0x1cd41d785d713da 0x210c09787390cd2 0xfac04e8b9d0412 0x2dce0b183f107ca)) (q (w 0xca41988c4d11d5 0x2ea651784f109d2 0x386c39989bd0b4e 0x19a42178b730ea2) (w 0x1ce41bc836f0e5a 0xfac04e8b9d025e 0x210c0b183f107ca 0x28dc3d387350412))) (q (q (w 0x6545044a378e5e 0x3ec54082e30ea2 0x344079812505de 0x28dc03c878306a2) (w 0xf941f5809d173a 0x2dce39a816307e2 0x24543d383231681 0x2dcc24b84e31312)) (q (w 0x1c39b837d06f2 0x824421812f0e72 0xf941f5809d173a 0x2b725b9c16307e2) (w 0x28dc5b9874f1712 0x1c39b837d06f2 0x2745ce812f0e72 0x58c1f883e507d6)))) (q (q (q (w 0x27639a82091086 0x15cc2b481b30b21 0x119c6b584a2825f 0xf962868c8c8413) (w 0x129a1f8c5091919 0x6c40f247358c4a 0x17744684a3785e2 0xcc43404b738e4a)) (q (w 0x149a5c4c6e71206 0x35345d44baf88b6 0x2ea62d38669128a 0x12525d8c0d50d5d) (w 0x211a24acc850a8e 0x12022a3c4c31806 0x13a453048019002 0x1bb2423c3290662))) (q (q (w 0x2e32376c07700e2 0xbdc60d4a61877e 0x16fc2a54b8d8c96 0x13cc27c80d89787) (w 0x12ca5e9c5210a4a 0x2e925edc43b087e 0x3545cc4ba580f2 0x278e4f18bd49733)) (q (w 0x27de32683bf13ed 0x2f9e23784f30925 0x20e25fdc4f91cdd 0xa7471c4c7d8a5e) (w 0x241617a81b3120a 0xe5a609c4f31825 0x142463b4c8587f2 0x2a7e2978a9e98ef))))) (q (q (q (q (w 0x32d617d828103cd 0x33f623980ef0925 0x1424060863109c1 0x2f9e2378be718ee) (w 0xaba6b3c33b18ad 0x351a6b8c217042a 0x2f9c0794d8d8a1e 0x12f42498c511d82)) (q (w 0x37e25f3c47509e6 0x10ce26a84330812 0xdb226ac4f31bf1 0x169c1128261125e) (w 0x114c6fc42258cd2 0x9740524d9588b2 0x368612987f69b3b 0x1fda6d2c9eb0fe9))) (q (q (w 0x96c10849eb93d6 0x2b5e56b86e09b5b 0x2a0a6d8c3010cc1 0x2f665ec8115021e) (w 0x1e7c2e2834d0ef9 0x39447378df89b73 0x37e26ddc53d145a 0x162a6f6c45108ae)) (q (w 0x1924260865d1b76 0x1554403847b018e 0x1fda6ddc1c30a66 0x14cc4038dbb1dda) (w 0x36ec2d887d29b77 0x1e9464b8f009be7 0x196466985871006 0x31c26184fb1c52)))) (q (q (q (w 0x36ec3e98df30ff2 0x196640387f50a66 0x13ec7788ecd1005 0x1fd43fc80c70986) (w 0x31e32c87fb100e 0x148432cc50f0ef9 0x13044038e510f4b 0x10dc3ad4c97818e)) (q (w 0x31c2608c971b77 0x1e946dd8e50818f 0x143fc84c10f4b 0x31e40380c70ffa) (w 0x148429385091b29 0x149c2848dec992f 0x28ac3be4dbb8a42 0x1df4170875a9be7))) (q (q (w 0x3b04469877c9c0f 0x1fdc2378bbf18a2 0x234e27180c709de 0x3842448c8112d9) (w 0x13cc23687f70792 0x14946ca847507e2 0x19243ad8437192e 0x138c27989ea992f)) (q (w 0x27ae29285211b2a 0x325a707c3010cc5 0x234e26088d30cb2 0x369264bc4c11c0d) (w 0x192c4f787f709de 0x1fd464487ef08fe 0x161c2c087d30ff6 0x27843fb4da5818e))))))) (q (q (q (q (q (q (w 0x11fc32589ef1c0f 0x1f4c3fa8c890fde 0x31c3fe88d30ff2 0x161411287fa9c37) (w 0x36944018e1b0602 0x234c3fc80c70ffa 0x19942618da09b4b 0x234c3fc87ff0602)) (q (w 0x11fc6cf4da19b4a 0x32243fa4d9f8fde 0x36946d087d31b3e 0x234e3fe88d30ff2) (w 0x1d6a6cfcbb50fe9 0x16941044da188b6 0x111c35886170e2e 0x255c0b885d50bc2))) (q (q (w 0x250c5a68bdf1796 0x14ac3ff87f10fea 0x1f4c3fd8dd30ffa 0x126c55a88070ffa) (w 0x2f2e2d38bd68413 0x1f4c3fd82091006 0x126c55a88070ffa 0x18042718c7a8413)) (q (w 0x2ff41594da5928a 0x1ff43f887f51286 0x2ff66ca875a8567 0xacc6d24e1b89e6) (w 0x140428287170e0a 0x274c43e8d1d1a32 0x19a43ff87f11006 0x2ad440387fd000e)))) (q (q (q (w 0x17546cf42b38936 0x188430b8e710a52 0x138c45c85229b3f 0x367c2d285bf128a) (w 0x82429982b31b42 0x2ad440387fd0fa6 0x82646988050936 0x236c1a1892f06d1)) (q (w 0x188430f85a50baa 0x126c55a88070cd2 0x82414088d3100a 0x8c46d642b39b42) (w 0x22e618786210c3e 0x126c55a88db100d 0x9161228d3a925f 0x1fbc08282eb11aa))) (q (q (w 0x33ec2914d9f85ea 0xdac13f875a99f7 0x274c49783431b3e 0x234c40287fd0566) (w 0x45c4df42098412 0x28643f782b38ca2 0x24be28084250efa 0x2f8c130830306c5)) (q (w 0xc8c15987ef033a 0x13242d2877d0d06 0x1fc449788cb1ad6 0x19a443e87f90ffe) (w 0x347428088db0686 0x221c5f5492f8fa6 0x132407e85af0906 0x18a446582d11ad6))))) (q (q (q (q (w 0xd142af84250c56 0x1fc40ce8a19068e 0x19a443e88db0ffe 0x22425f1c7d31a3a) (w 0x2ce40304891887a 0x224425d864305da 0x1fbc3288117029e 0xd0c3fc877d17c6)) (q (w 0x347428089d311b6 0x24bc3fb88030ffa 0x200c4e987fd0412 0x22c461f406191a6) (w 0x18ac16687f501c2 0x1ffc3f88f090abe 0x1e92458c7d3033a 0x1fbc45887f7097a))) (q (q (w 0x274c0308807010a 0x8243fc87fd1006 0x28b45fd84d480c3 0x236a26ac4bd1b76) (w 0x1cec50886b50f22 0x18a42318bf10802 0x19fc2448b290662 0x3842778d3f13d2)) (q (w 0x17dc33487ff0fe2 0x18426a87f70a66 0x1e963fe82090ff2 0x11445fa8caf0c41) (w 0x201c4628efd1ca2 0x14cc03085f70f4a 0xa143ad40618f3e 0x96c6dc86188f4b)))) (q (q (q (w 0x1e941b6836b153a 0x22c63cf80850606 0x186422883410be9 0xc8c34085a50c42) (w 0x1fd2462c8070cd2 0x175430c85a50a32 0x18661b4834311b6 0x231430c84d50fed)) (q (w 0x1fe445888070ff6 0x234c3fe80610412 0x2143f744d58f4a 0x200c5e5880715aa) (w 0x1f4c03087fb09aa 0x8545a940618ffa 0xf6226ac5ab1446 0xa444fe461980ee))) (q (q (w 0xd4408b8a528f4b 0x192c08b859a9163 0x24be08783ea918b 0x1fea529c5d511a1) (w 0xb2423f8c2b12b6 0x201446980c70fea 0x1a433642c988c2 0x15dc29789750ad6)) (q (w 0x13bc16440698c8e 0x2ff2164c805018e 0x19b629085270a16 0x19b44adc4e31289) (w 0x1fec64588030b4e 0x1df406384c31902 0x201446982c90fee 0x19b664b88048593)))))) (q (q (q (q (q (w 0x196429084e31379 0x32043fd866d1006 0x234c06386690982 0x35443fb466d900a) (w 0x1fec2d3864713de 0x201406388d31856 0x3946f283d492eb 0x2b741c38da901ae)) (q (w 0x26f603c85a70cfe 0x278c49e8a0f1865 0x52249ec14b029a 0x17cc507844313c6) (w 0x24f649e83531866 0xc7c32284df0cf1 0x24f4066876109bf 0x26f43fd85770a5e))) (q (q (w 0x19ec3ff87f108f6 0x1df428285010cd2 0x31c33687f90592 0xc043e9847f05ee) (w 0x234c323880312ea 0x27ac3ad4679900a 0x1fdc2618c810ff6 0x1fe416485010cf2)) (q (w 0x1fd440288d30cda 0x15ec6698e068593 0x191c33687f90592 0xb2640280c711a6) (w 0x5ce328834b02e5 0xd2e1398a9d195d 0x2982336ca3b1bf1 0x16fc6f746798c9a)))) (q (q (q (w 0x10c24b48d39bd2 0x17044a2818f09c6 0x37bc2a788070b4a 0x14bc2aa8533191e) (w 0x12ca021c5750bee 0x194425d493d81b2 0x110c6ce4975822e 0x1dc03886b08887)) (q (w 0x3944229875a937b 0xb3c3698e3493d7 0x18b423286af05a2 0x494241895700e2) (w 0x13cc3f787f701c2 0x37e41d480fb022e 0x1fc44fb84b1096a 0x2f64013855509c6))) (q (q (w 0x2ff251dc79f0c9a 0x111c28d8a3b08ea 0x10263fa84090866 0x1fe40038e1b0fed) (w 0x2c92204c77d0812 0x98448a8cab0646 0x2ca459585d90c0a 0x131c27987f7114e)) (q (w 0x200c27184470fe2 0x10243fe87f51b42 0xb245fe89eb100e 0x12fc23784b08813) (w 0x17046f744338c92 0x27ae3828f16914f 0x2fa251dc5d90ab9 0x43c3d34a6196a2))))) (q (q (q (q (w 0x9c404b8efa964b 0x190c16f84ba9673 0x12c41d4855c85bf 0x1b925e5c45f0c52) (w 0x15d433c4be38bbe 0x2fa678a86a48cf3 0x354a5fec22f0125 0x1202647c52f0af2)) (q (w 0x12da240c0e5158a 0x44417444b7878a 0x168264bc651053e 0x195416445a1850a) (w 0x32be27c8df88593 0x37ca592c1151649 0x31941e84d3f8812 0x11bc69f849298cb))) (q (q (w 0x91c5b583489a7f 0x1bec33486a511a2 0x36343be46fb8e26 0x1e7c02280f30036) (w 0x13e469f849107c6 0x2fec40140f388de 0x1fec3ff87f11752 0xf8c336868d100e)) (q (w 0x3cc05f83e708de 0x332c27040f39a7e 0x14346fc466d8922 0xf46e0468d8a12) (w 0x1b43ad8d950132 0x384a665c0d1024a 0x3ec259843d1376 0x34fc6fc877d1996)))) (q (q (q (w 0x3ce5f380f30d1a 0xf2221ecbef0965 0x6cc14e829f14c6 0x342c1a887ab119e) (w 0x12f4079468d85ea 0x1eae2798cae81e7 0x1bda531c25b0be5 0xe8a37bc52f0af2)) (q (w 0x2ec2020c0410826 0x16c39b441381c6 0x30225d8c0bf006e 0x88c1264be7883e) (w 0x14bc2c84223861e 0x73c0ca80f70ae6 0x1f9c1ea85fd0752 0x492126c0790386))) (q (q (w 0x37c3fc40918122 0x2fc439f8c848bfb 0x1cfe019821d0a6e 0x106a1c9c02d0725) (w 0x2092044c39b0112 0x33a1cdc845013e 0x33e14b82bd05b6 0xb6e2978189199d)) (q (w 0x6dc134825b05d9 0x3c41c4bef8c9e 0x3e23b801b0a5e 0xa5c18782d90579) (w 0x2a0415a8cce85b3 0x18ec00a852f09ba 0x326064847708e6 0x32416c800f0ad5)))))))) (q (q (q (q (q (q (q (w 0x3e297864f018a 0x10ec062c111078d 0x6c41c856b05da 0xa5c00786450636) (w 0x2752064c64f0a5e 0x3bc05f8a810572 0xc5418d80c9019e 0x193c0078645063e)) (q (w 0xb6a007c2970a5e 0x153411882c101de 0x14bc0db82110312 0x3c0108015052e) (w 0x15342e08a628193 0xbb417482110572 0x8414b80bf17de 0x15ac41c843b001e))) (q (q (w 0x33e327852f0192 0x6242a682310581 0x8440628bee856b 0x15ac21d80cf056a) (w 0x8400780c91072 0xa5c297864f0036 0x6344ea8a74801f 0x84423c8a84818b)) (q (w 0x27542e083ed0582 0x4c0c6854d078e 0x1a5463f854a8193 0x17cc49385bd1cf6) (w 0x15ac03383c317de 0xa5c32781bb1072 0x1d32067c52f19e6 0x3c0678737054a)))) (q (q (q (w 0x58c5dc87ca819f 0xb663e882b982ba 0x9a42f683c71071 0x27541608927036e) (w 0x14bc0678013031a 0xcdc10840cf852e 0xe7415a82c10ba2 0x3242a7854d13aa)) (q (w 0x57c0dd837b031a 0x193c2b5856904d2 0x32600782970a5e 0x14bc0c489d50569) (w 0x182c28e4269852e 0xf9c1d1854b056b 0x191423c84db09ae 0xbcc17684c50636))) (q (q (w 0x20e45068067141e 0xa5c297864f0376 0x35b216dc0c9001e 0xb6c39b874d138e) (w 0xb6e1348211001e 0x6426d84d70a39 0xc542f3860b0c8a 0xe7416084c50ba2)) (q (w 0x153c2a689d505e6 0x84416d818d018a 0x32414b852f0c9e 0x20e2062c269019e) (w 0x6dc2f68bef1bc6 0x32414b852f018a 0x236c6bb8cc8818b 0x1ecc45482d90752))))) (q (q (q (q (w 0x1754062815f0f6e 0x31614b864f0192 0x11c46f48bc3003d 0x19c176831b0c8a) (w 0x84414b8567078e 0x442978b9b182a 0x3262f3864f018a 0x6343e386ad0e5d)) (q (w 0x6ec0ca80cf82ca 0x153c4d6837885b3 0xb6c66f82d885b7 0x3c064856f0376) (w 0x193c06280110a5e 0xdec0c682da8193 0x14bc2b585690376 0x193c0628011001e))) (q (q (w 0xc3e04e874685b3 0x283a18ac2db031a 0x6ec41c806717de 0x3c14b852f062a) (w 0xb6432780c50022 0x1ab2062c2d90192 0xdec3e38a67032a 0x5940c2818d0e5e)) (q (w 0x31400782db062a 0x152439740c98a5e 0x18341d4838112d6 0x22a43d7854f0ad6) (w 0x57c0b187cb180e 0x3c064801702ba 0x1afa064c64f0a5e 0x174216cc64f078a)))) (q (q (q (w 0x153400c83370bce 0x1145ba839d0582 0x153a16dc52f06f2 0x84448c82db019e) (w 0x22a40ca81b704d2 0x193c2b78cdf0ad2 0xb64064800f052e 0x1742067c52f018a)) (q (w 0x19140db88d90d16 0x6448c84750422 0x15344ea839d0582 0x9a41bd818d0a9e) (w 0x32400782970c9e 0x33c1df852f05b2 0x272464a400f818a 0x324007801702ba))) (q (q (w 0x3e29780c505b2 0x3542062c1630f95 0x11d44a440c98b4a 0x6de1778c96819f) (w 0x9a60c6839d0aa1 0x6242e5808d0469 0xd7464b8e651316 0xa5c177834f15ee)) (q (w 0x11462b8550811b 0x39940c68a75157e 0xa5c297864f192e 0x3c2b28575018a) (w 0xb6e6ad87ec808b 0x11218dcc7b12ad 0xbbc5af8cc7011a 0xf140db837b031a)))))) (q (q (q (q (q (w 0x15d406282970c9e 0x472022c00f0aca 0x331c50682e906a2 0x23614b864f05de) (w 0xba457b80bf132d 0x193c177808d198e 0x15942ba80c5052e 0x2742022c045001e)) (q (w 0x1c041cb80010066 0x23637886ef0da6 0x6de0c4833f0581 0x262c19bca770d75) (w 0xbbc5a089970666 0x15d406282970c9e 0x33a219fc045001e 0x62457a439d8312))) (q (q (w 0x29dc1e1caf71316 0x31414b82ef1e0a 0x6ec2b9800f0aea 0x6ee022852f0c9e) (w 0x193c5408a790785 0xbbc0078575018a 0x262c19c83368877 0x2fc1878abf0666)) (q (w 0xbbc19f81bb0876 0x15d406282970c9e 0x29ba007c045001e 0x175465b40458232) (w 0xcce07d8e248377 0xcde3ee82a50fbd 0x152a19fc18916c9 0x1c3fc443b9bd2)))) (q (q (q (w 0x21d226bc7f7100a 0x24e226ec867054a 0x13947154549870e 0x13e4708456588c6) (w 0x2eec1b4460b89e6 0x3a645bb82730a02 0xcec082849b0caa 0x183604f82a50f66)) (q (w 0x131429285110f0d 0x19543068ebf08a2 0x27c15280050936 0x1a2e19d8e848c1b) (w 0x26cc143824f179d 0x17362e68cdc8d5b 0x16f46f78ae51771 0xaf414d809c8d77))) (q (q (w 0x385235fc2c3031a 0x38d416847478c5a 0x17ec4ec47cb859e 0x232c0ca87d31afa) (w 0x33b409785731a5e 0x190c22f863f1b0a 0x1ffc3be811712ea 0x175432885f70fe2)) (q (w 0x118c242412f8a02 0x1c2c38886f11c62 0x120624084889073 0x1fc43ff88cb13d9) (w 0x1c24286250996 0x132e1e5844b075a 0x36a406b80e50d61 0x112c1e584810996))))) (q (q (q (q (w 0xeb41d987f10ffe 0x16dc1c583d08997 0x165c389842f0846 0x25141fe8cf89153) (w 0x13435843fb87f6 0x11a447588a90846 0x234425484a308ce 0x1b9c3708d1f0e82)) (q (w 0x91c468404d8dca 0x13e441944a39146 0x58c47a48a989e6 0x23d664f80c482c7) (w 0x31248cc4fb1d7d 0x143c15949399636 0x25261a78cd88567 0x3962129c2a304a5))) (q (q (w 0x3c452349b38672 0x166e325859a941b 0xfc2467c117119d 0xd3c1e143f188ea) (w 0x283e0428d4e8787 0x2a9a0b1c16304f1 0x114c0dc427989ee 0x291e2ca8a8a8373)) (q (w 0x22e2537c64d17b1 0x165c41348b98446 0x20061c38800904f 0x32821b9c3731335) (w 0x1e437642b98572 0x30e1f680c28ddb 0x29237dcb690df5 0x29605880a9049e)))) (q (q (q (w 0x38e2054c0e7100d 0x79a4cdcaf705ea 0x30ca53bc28105ea 0x186e30d856b0496) (w 0x18ba542c019061d 0x2fa2017c02f16fa 0x247c3a583e10a06 0x245c10e8928923f)) (q (w 0x19a45c44a8b865a 0xcc448b4aa787c2 0x19ac264868295cb 0x115c2288b7e9637) (w 0x21ac152885c9683 0xbbc57b82e496bf 0x72e5a581ca96cb 0xb3a5a5c32f0971))) (q (q (w 0x293a5b4c309060e 0x3a325bbc5bd1556 0x24a25bec45308b2 0x13e4746492982de) (w 0x3a8c30d4b8989e6 0x14bc326818d030a 0x186e2ba8def1832 0x21625cdc58118e5)) (q (w 0x4925e1c2a513c2 0x28aa5e7c07501ca 0x217a32bc50f0cae 0x20525ecc2a5013e) (w 0x291c3004bf18ca2 0x111412d85f09813 0x30ce08a83c1029e 0x31ee229850d0a3d))))))) (q (q (q (q (q (q (w 0x18c41f18ca918e9 0x4fc48a4c758c76 0x10844684c7f827a 0x349c2a744238846) (w 0x327e17d86f4992b 0x32863f6809f0fb9 0x32a611f82470ac5 0x32161eb8c8507a9)) (q (w 0x1e5a47fc50b11fd 0x287440f4caf8a1e 0x287643b87ed020a 0x227442c8da71105) (w 0x15fc2c28587111a 0x15fe43b87ed143a 0x1fb47258cef10b1 0x287643b857f10d2))) (q (q (w 0x22342eb8e6910ed 0x24ac44e88590cc6 0x15fc3f68a1d0986 0x161c639457f91da) (w 0x1fb4180857e8cc7 0x28760708adc8aff 0x31ce27984f91c09 0x24f241cc8390779)) (q (w 0x1e5c2878a2b0cae 0xa2c16880fb18ee 0x19242608901100e 0x6742aa8c8910ee) (w 0x2d8c063493d8afe 0x333e4ef87749997 0x348a49ec93d10b1 0x143c5378a2b11fe)))) (q (q (q (w 0x1dd456e88770f2e 0x220c2e7886901be 0x191c3e88c811996 0x15fc42c893d111a) (w 0x21dc50e8868927b 0x216449e84c10986 0x290c441493d8afe 0x21a4260887710b2)) (q (w 0x2a5c49d4a1d8986 0x29e41748797037e 0x2954007829701f6 0xbcc50e800f111a) (w 0x207c32581c3018e 0x11842bf8859127a 0x130c43484c110ee 0x24ee60d889c85d3))) (q (q (w 0x24ec2248e5f1aa9 0x24f440f864b12ae 0x15fc77f8897075e 0x33bc07f810305ee) (w 0x21dc49e881f111a 0x15fe26188690982 0x15dc40f82f71c89 0x216449e857f0aaa)) (q (w 0x15fc6d188828aff 0x21a423082e901ce 0x216426084c310ee 0xba649e881f118e) (w 0x61450b88e303cd 0x399c3cb457f85f6 0xba4003889e9277 0x183e3078904927b))))) (q (q (q (q (w 0x2f541f180131245 0x2b2482c52f14a2 0x25d44f14923882e 0x11d432685130976) (w 0x144e5018af488eb 0x120c23184651aa9 0xa5c48849e38912 0x1ce402d8a369223)) (q (w 0x100c56249499292 0x28761c384891b46 0x14cc3db8ac110ed 0x30ec0e185cf0ff2) (w 0x13142e787f905fa 0x13ac38f4a3788f6 0x13bc2444a4389ca 0x7dc3818b9c97ab))) (q (q (w 0x1e242448ea509c6 0x173c3fc83870676 0x28de43b80e1146e 0x38451b838717a9) (w 0x2f5607987f6946f 0x174e11984190ba5 0x332e2da853b122d 0x1c5c4de871f07ad)) (q (w 0x1fc43ff83fb0bc2 0x119c24d8ab5100e 0x18a41d7855d08d2 0x3376042880699b3) (w 0x30f629980e11879 0x2764070819b1439 0x112461e85ff1702 0x1fbc3fa87ff1612)))) (q (q (q (w 0x201455a8bd519ba 0x2b0a063c807018e 0x1ffc5d44a1d8dde 0x31e0638ac38fe2) (w 0x2c245eac41f0e3d 0x1ffc4b287bd1b8e 0x30f603c80c70fe2 0x2a3c0c98ccb1241)) (q (w 0x1ff44a1852b169a 0x492547c7f10ffe 0x247c6c38cdf98fe 0x33a63f887ff07f6) (w 0x247c1ed88df1c01 0x237c1ec4cf98d72 0x34c0924385870a 0xe2c46fccf91b0e))) (q (q (w 0x247c4ab87e70762 0x33a267cc079070a 0x247a674c3cb0716 0x1fc43ff838511be) (w 0x2cc45b886e691bf 0x33a46f588df1702 0x2a3c2aa891f19f2 0xe143f887ff0cd2)) (q (w 0x30f43fb80f30ff2 0xf5a46fc079018e 0x1fe446f83ab0846 0x1e461e87f701e6) (w 0x3343b0864491bf 0xf842db8d7c819b 0x255c3fa46458e82 0x22d41764a8f8fa6)))))) (q (q (q (q (q (w 0x3ec547857d0366 0x108c1a185d50952 0x193c45188d1125a 0x22d62828005100e) (w 0x200c547ce090ef9 0x24742638dec96e3 0x24542d284030c3a 0xc1418386971782)) (q (w 0x1d2c2ea86fd0692 0x1e7c5f484a311a2 0x200c33487f10ffe 0x1fec1c08042987b) (w 0x37b467c87e708e2 0x15543f887ff088e 0x201c40180070fee 0x1f4c1648805000a))) (q (q (w 0x140461e88a28087 0x15543fa80430a46 0x22d45b88005100e 0x279a021c2c51006) (w 0x1fec2d2852f0aea 0x1a0c19488df128a 0x1440386690fa6 0x15f46ba8950916b)) (q (w 0x1eac2f387f5116a 0x10c271840909f2 0x1c3fb80051006 0x183a021c2c9100a) (w 0x193c297857902b6 0x183e5d487fa82b7 0x126c3f887ff02b6 0x10c00288070bee)))) (q (q (q (w 0xc2c05b86de82b7 0x128438b802f024a 0x3464351887d093a 0xea42b985d511a2) (w 0x19a42aa87f10ffe 0x1fec2978005100e 0xfec6e4808c816f 0x25ea046c07912d6)) (q (w 0x175412680331a66 0x17dc3f886d711a2 0x201c03c81cd018e 0x337a36fc2c9000a) (w 0x2dc0ca86df0942 0x1e4063808d0762 0x1ffc217815b0fa6 0x193c2aa82c50fe2))) (q (q (w 0x20140038005100e 0x10e3fa80430592 0x2f82046c8cb11a1 0x3946a68da90436) (w 0x169c5968a2f1466 0x1fc43ff8669079a 0x45c68540b7870e 0x6cc02187f90efa)) (q (w 0x45c4538e8082b7 0x1e41ea83810efa 0x1e7c63e87f50752 0x1b7e3fd85750fa6) (w 0x1e9c1f4818b1831 0x25d46fc84770b7e 0x15d416c867908ea 0x2344280877d0a5e))))) (q (q (q (q (w 0x335c35d88e68317 0x62c40344758ff6 0x3cc36f856708ea 0x33da0c5c5d50ff6) (w 0xd0c280877d022e 0x21440388db11a2 0x10c3fc85d50316 0x131c461418b82b6)) (q (w 0xea44ab84491196 0x1fc43ff8573041a 0x1fd43e9852f0c9e 0x232a106c77d0ff2) (w 0x11242ff84759afa 0x1b7e2d285508acf 0x159c3f38a050c01 0x6544ec81cd02ca))) (q (q (w 0x1df408b814b041a 0x236c46883430a02 0x1e429787f10ffe 0x1fec3fa87a90fa6) (w 0x8363fc80f30fee 0x35f41d485f912ad 0x1fc43ff88cb025e 0x1fd43d486690fa6)) (q (w 0xb243fc80f30fee 0x56c0c5820d0bba 0x1bec509412f8086 0x143c0a581270aca) (w 0x228c1a1877d022e 0x17743d487f1025e 0x1fd41628803041a 0x1fe407987f70316)))) (q (q (q (w 0x49e66e815b0086 0x201c36784230c89 0xe0c1c48bb902fa 0x255c1ea8165042a) (w 0x6541d481cd039e 0x17dc2ba856b0ad2 0x62c3fa8079024e 0x1fc43ff87fb0a5e)) (q (w 0x1fe407987f70c9e 0x49e0ad87d30086 0x2c246e38bd512d5 0x1ffc3fa87bd070e) (w 0x3cc3fb80c70fe2 0x1f4c0938cdd0ff2 0x147a021c04302b6 0x10411a412788b6))) (q (q (w 0x56e27182d4825f 0x36020beccd91141 0x19fc1b4873f04c2 0x148c67d84e30646) (w 0x14040be418b8cd2 0xebc77f89570316 0xd446d080070bee 0x1f4c04288070ffa)) (q (w 0xb244028043151e 0x5ca0bec7f50efa 0x9845e081cf032a 0x5cc549836882e7) (w 0x382408b87d300f2 0x201c3cf877d06a2 0x3cc3fb87f5010a 0x163a0b9c17d0ff2))))))))) (q (q (q (q (q (q (q (q (w 0x1df42b180fb106e 0x1fe44a189dd0412 0x1ff40b980f313a6 0x28ea0bec2c90086) (w 0x30fc5958b2908c6 0x1fc407084ef13d2 0x5cc4e9418b8f52 0x62c40342098086)) (q (w 0x1fdc0b98803010a 0x10c3fe87f502fa 0x347427288ca8317 0x1ffc1b18323122a) (w 0xeb43d480070fe2 0x62c265860504c2 0x5f43fb8085100e 0x200c10487fd0fea))) (q (q (w 0xb24402804302e6 0x8240428807196e 0xbd42c7806082fb 0xb24021817302fa) (w 0xb401981d08087 0x186496891c805b 0x334448e819d16dd 0x368c1d483dc82e7)) (q (w 0x8cc532417d9322 0x82632c85228317 0x128c1fb846700c1 0x129425488d1148a) (w 0x1df429185011c86 0x1fe455a8105100e 0x17dc3f887ff0412 0xb2440280430fde)))) (q (q (q (w 0x396a030c7f51b42 0x8364f182098202 0x394420e823381c2 0x138c02187ef0ffe) (w 0xb563fb87f500c2 0xa0430e81bb06d1 0x28944a283030b4a 0x201c33486830646)) (q (w 0x10c3cf877d05aa 0xb24030840909c6 0x2640f086208377 0x1d6c2d283030506) (w 0xc8c3be8945144a 0x1eac40386690d06 0x138c20481bb09f6 0xb24021879f00c2))) (q (q (w 0x181410c85ba80c3 0x1cf422485dd0c02 0xe242738ad11aaa 0x368c242848307fe) (w 0x157a0ddc0fd0202 0x1ff44e986a30596 0x117c31484bb0c9a 0x1df428781bb0c4a)) (q (w 0x200c3f887ff01c2 0x1fbc55a80f30fee 0x201440387f50086 0x6ee07d80610592) (w 0x1b6435c82930f95 0x139c276871307c2 0xa0e2eb85dd13c6 0x181416ac219014d))))) (q (q (q (q (w 0x7cc22383dd8c02 0xd0c1a38369153a 0x9fc1418d1b1a8a 0x1c403c87d30efa) (w 0x4943ad806d00ee 0x1ffc3cf81bb01c2 0x3cc3fb88030fe2 0x1fd402187ef156a)) (q (w 0x1841648805100e 0x15e405b87fa8377 0x7ce03088030386 0x27646aa85fb1af9) (w 0x6540f987d3049a 0x12ec31f85690ae6 0x1ffc07d810101fa 0x1fbc32685dd0baa))) (q (q (w 0x6ec03088030086 0x93607987f70592 0xa0e0798e250fed 0x2dc0f98aa30ff5) (w 0x200c12682830fa6 0x19342ea81bb00c2 0x19643fa80f30fee 0x184561880283e7)) (q (w 0xa0e63f8adc849b 0x3dc2bc87f50fa6 0x7cc3fc81bb0baa 0x340a204c0430fde) (w 0x10240ca84cb984e 0x1fbc0f987f9020a 0x41426541f38086 0x1ffc0f9860e8813)))) (q (q (q (w 0x18440181bb0fe2 0x200c06380b683e7 0x107423a40b780c2 0x61c2a68a510b4a) (w 0x1e466f40c78af2 0x3ec31f80c70fa6 0x1e7c2598a6f0962 0x19a443e87f10ffe)) (q (w 0x2dc3fd864d000e 0x200c46885010fea 0x1df423d84d700c2 0x6ec164880503e6) (w 0x25c2f98d68818f 0x12ac0a7875b0132 0x14bc32680610086 0xccc25d44758386))) (q (q (w 0x19341a1801308ea 0x1fd406380b70ff6 0x2344280847b09ae 0x6ec0f988db0efa) (w 0x389c23a43338592 0xccc59284bb029e 0x2dc3fd864d0686 0x135c46885010fea)) (q (w 0x7cc46d877d08f6 0x31e06381bb0592 0x294420e876f1195 0x14bc06387d30af2) (w 0x19343fa80b70ff6 0x1ffc23d800709ae 0x2344334887d0fe2 0x7cc0dd80611006)))))) (q (q (q (q (q (w 0x2b9205bc2c9100a 0x3cc3fc8d1f0b5e 0x234405b80c78fee 0x236c43e8345068e) (w 0x1fbc3f887ff03e6 0x19a403088030086 0x1ffc06340b78376 0x19a443e80c78fe2)) (q (w 0x234446d8347068a 0x1fbc03089d31006 0x16bc05341f38086 0x24b46a687251432) (w 0x7cc003876f1196 0x21f41a2834711a2 0x2dc3fe89d311b6 0x10c3f787f10ffe))) (q (q (w 0xb2440280611006 0xba05bc1bb0cd2 0x2a9c24f8291049a 0x140c3fa83fb15f2) (w 0xea43f887ff0ff2 0x177c3348555016e 0x200c02187ef0bba 0x1b820ddc8a300c2)) (q (w 0x2bac4de812116d2 0x2c6c2d785f907ae 0x1ffc4658d7d099e 0x1fbc2ee85df0fe2) (w 0x228c03088030086 0x3cc3fb83fb0936 0x6ec3fa80b70752 0x159409d89148377)))) (q (q (q (w 0x16bc4818e6b08c6 0x17742ef87f10ffe 0x4ee6a880611006 0x2a9c0798d5f0ff1) (w 0x1ffc1fd813b0fee 0x177c05b83a90fe2 0x1fd403088030bba 0x1fbc0dd869f068a)) (q (w 0x31c468413b8086 0x2342063c0611006 0xd141a380c70ede 0x1fbc334887d11b6) (w 0x4ec03088030086 0x1bac03c82668377 0x1c941eb85af0dba 0x6ec46584231a9a))) (q (q (w 0x234406380070fea 0x236c43e8345068e 0x1fc43ff86690276 0xb2440280430fde) (w 0x2dc1d480611006 0x61c094890a818f 0x1f4c3ad8c6b1b2a 0xf444ab838112da)) (q (w 0xea42878523088e 0x2dc1df8e51078a 0x1fd455a80f30fee 0x31c40382c9100a) (w 0x343416a40c78efa 0x158c6a286050c02 0x10c3f787ff1432 0x274c3fe83a91006))))) (q (q (q (q (w 0x2dc2238061018e 0x148c0708b0c8253 0x14043fc80f30fee 0x18a435189ed0f62) (w 0x274c094855d0c46 0x2dc1d480c70ffa 0x10c3f780611006 0xd9c61b836a8087)) (q (w 0xd2c5058bc080c3 0x2b3205bc2810676 0x65c0e540c791ce 0x4a65fa869281e7) (w 0x10a09dc2850ecd 0xa8c2fe41bb9316 0x204419188b70397 0x122c43641f3810a))) (q (q (w 0x30e41b486bb0686 0x1edc2de834b11ce 0x9360f980851022 0x93443581cb1a81) (w 0x214408828b0fbe 0x17141a687888397 0xa041b487b70d32 0x2d52126c1cb03e6)) (q (w 0x257c0bb88bf0202 0xb2620e80e710de 0xb244358163149d 0x138c27a84fd0176) (w 0x214408885b049a 0x7cc14083690686 0xd4c3c4424d8396 0x93427d88a50593)))) (q (q (q (w 0x7cc0e5828106d2 0x15cc2c641f38f6e 0x1144724861f0872 0x258403d8b9d04b6) (w 0x170c318867304e6 0x239c7548e991522 0x1edc27d8c39085a 0x2e7203dcdf10676)) (q (w 0x10a126c4f509fa 0xffc4b8425b8676 0x10c2fe88b684e7 0xb5619187b71316) (w 0x2522199ca3710b5 0x32e46ab851301de 0xffe3e88a1711c6 0x223421cc3af05d5))) (q (q (w 0x1f442bf857910b2 0x3bc0d6873888eb 0xaec15f8cff1406 0x11d40ca82d10512) (w 0x61417d809f020a 0xb5c4798b8688eb 0xb5e17d87d11316 0x26cc57b893b05c5)) (q (w 0x207a24fc2971aae 0x27c0c2847507fe 0xbec3e8849e87ff 0xbac40f4475813e) (w 0x223442c83af08ea 0xbec1b54475813e 0x127e04f8e3d0686 0x36bc695838b0a71))))))) (q (q (q (q (q (q (w 0xec431582911c7e 0x333416982cf193a 0x220c24f8da7020e 0x27c422810507fe) (w 0x216428285030386 0x1f443cb8e0b113a 0x26cc4cd4107813e 0x41c5dd438b852e)) (q (w 0x4144c58775193e 0x27c3e8838b103e 0x216403b8bcc87ff 0x24fc02b8d2b01ba) (w 0x70c42284a91a06 0x8dc08381050aaa 0x1f441c5881f07fe 0x102469d4107813e))) (q (q (w 0x4140ca888d0717 0xffe0838475013e 0x207c0d581b105ad 0x27c083847507fe) (w 0x1e5c51e8774820f 0xb5e40f82ef0fa2 0x227a1ffc0ef170d 0x2b7442c447585d2)) (q (w 0x34425e8877093f 0x135e03c88588997 0x2e9442c4513824a 0xd4c4c582bb02ca) (w 0x12dc44687970fa2 0x132c24f887708de 0x1e5a24fc0d107fe 0x12de3e88997069a)))) (q (q (q (w 0x34424f80fb0a25 0x127e3f682d7096e 0x1e5c43b850f137d 0xd0c16780fb020a) (w 0xb5c24f86370512 0xb5c3e88cce85af 0xfc41f2801e85af 0x127e0188a1c87cb)) (q (w 0x12de29785751829 0xc32265c4bd1265 0xc363388291068a 0x2172289c7471615) (w 0x2e5a28fc09f000e 0x1a8c21588eb1c7e 0x30b466845659146 0x12f445e45679156))) (q (q (w 0xa4c3d2457f88de 0x1841a687848b1b 0x21a2030c2fd14e2 0xdb22e2c877127a) (w 0x18205bc33b016e 0x1f3c3c940618f5e 0x10c030804305fa 0x17f606f8d4080c3)) (q (w 0x8645c18b8f1679 0x36446c989290b2a 0x316c42c460f833a 0xd4c2e0826c8c3f) (w 0x24aa136c35f069a 0x2a8442c46458602 0x212442582a508c2 0x213a32cc4c30982))))) (q (q (q (q (w 0xa2c0828c8b1c06 0x215432c86450fb6 0x116c3b1467180c2 0x19c442587851456) (w 0x196603088550cb2 0x28e455283510f09 0xa8c52083410c8a 0xbdc32580850f5e)) (q (w 0x13044eb884a8c8b 0x27bc42c88490c8a 0x203417b864b010a 0x18603088550cb2) (w 0x140828e0310bd 0x2a1c3ee885b0516 0x4840e646458546 0x3f40808a6911ca))) (q (q (w 0x67449b8d8b068a 0x68449a82488cb3 0x6861a382410bc6 0x90604f82a510c9) (w 0x2272124c92d0951 0x11040a346718482 0x100c5ff41478296 0x379c48b816f0d56)) (q (w 0xcbc5818853122a 0x10a220c04301be 0x5b4220473d85de 0x11065a58b03051e) (w 0x2d2a3a3c28f0eed 0x444187475b8c5a 0x39ac24147778232 0x1e7e19789168efb)))) (q (q (q (w 0x10a3d2c0df1045 0x1f0402147a781be 0x1f4e073895e8f57 0x1fbe02e805b05c5) (w 0x245a3f8c285015d 0x11043ed47f58b4a 0x216441087851c12 0x1f04021884b010a)) (q (w 0x3a32220c7af10aa 0x12f45168bfb0996 0x110642a84410f83 0x1eac42480850c3d) (w 0x110622088550f5e 0x15d42de834b0c41 0x1a3608b868c8c3f 0xcb448b821d055d))) (q (q (w 0x171408382d68fef 0x2aec30e410790ee 0x1fe65ec886c85af 0x21aa3fdc10b0249) (w 0x10041c9451f8a3e 0x35821c9cb531c2e 0x1304543401b8036 0x20223fecc810986)) (q (w 0x10a3ffc6470aee 0x204423087ff1542 0x320426184c1101e 0x34d23fec7fd103e) (w 0x30aa3ffc2ab01aa 0x130429e480385ee 0x1ff640187fc900b 0x2044129897319e9)))))) (q (q (q (q (q (w 0x130c260880d101e 0x1af43fe8813102e 0x25cc67842539c1e 0x203a35ec5390c52) (w 0x25bc35e480398b6 0x2ae402146bd9026 0x94c3ea82fd1026 0x296a403c7fd1036)) (q (w 0x151c2bf8cd5056e 0x94c0ec8ed11022 0x15fe403881f0ffa 0x15fc25f81d91021) (w 0x94c3fe8807103e 0x20342e7847e8aff 0x1ff440982530faa 0x2a1a23fc57f101e))) (q (q (w 0x20422bfc47b11da 0x203440988ed106a 0x11fc3fe857f103e 0x201e32389ee8aff) (w 0x11fe23f857f101e 0x29e41ae898b06d9 0x2a5c1798ab31342 0x3d44c5899486bb)) (q (w 0xd743d0859b017e 0xbcc14b80c50c8e 0x1e844c5435d88fe 0x540098153023a) (w 0x286c1ae82bd1822 0xa5c12980c50c8e 0x23c423f82f30ffa 0xbdc403411d88fe)))) (q (q (q (w 0xaf626188c682a7 0x21720a9c15308fd 0x1f6a1aecab918b6 0xd743f087dd079a) (w 0xf3662d87dc86bb 0x10c0a987a706b9 0x47612987fd023a 0x21ac42d85cf1095)) (q (w 0x21423f4153866e 0x215208ec11d05d2 0x1fa443f80430b9e 0x21ca1aec2bd10ca) (w 0x21fc48080e119ea 0xaf4432835d10aa 0x11fc12987fd023a 0x94e1a78a7e823b))) (q (q (w 0xd3e1df85150975 0x37ea1aec5cf1105 0x81442d447f86a2 0x14562e78784840b) (w 0x10c2fb85cf00c1 0x27c418082fd0faa 0x334c40787fd1026 0x15fe323811d0af6)) (q (w 0x4742bf82f713e1 0x1e2c28a877a823b 0x15fe07d87ca8a2b 0x15ee323857b1011) (w 0x166e14d80ef0581 0x12a20e2c1c505a1 0x36aa084c1090762 0x3c1c30347a79386))))) (q (q (q (q (w 0xb3c2c682d28ffb 0x33aa2c6c2c50ebe 0x13ec774453b8a76 0x1f6c1c387dc900f) (w 0x20d608287889013 0x2a1241bc0191905 0xccc43548a1803e 0x228601188a08667)) (q (w 0x2d8a452c66f1195 0x2ea453c0430c8e 0xccc42548ab8ce6 0x130c17e8bc8916b) (w 0xba44f08043114e 0x15ec06286a91582 0x15ee02182fd1856 0x30ac2bd88b50fbd))) (q (q (w 0xbf448084c30d52 0x20da2bdc8a70086 0x17744814837803e 0x130c3548152914f) (w 0x22d62bd82a3000a 0x2944188801b0541 0x136c60286950f5a 0x1a421f80bb0ce6)) (q (w 0x15dc297811d058a 0x191c2bd82a3116a 0x298c0a887888037 0x35840338d5d00c6) (w 0x19cc60280cd14a2 0x14bc08e82c50176 0xa8c00288b50aee 0x6e00d86470af6)))) (q (q (q (w 0x474031c6b30d29 0x15ec151800510b6 0x8442f680688177 0x1edc00d80bb0cea) (w 0x22d42bb852f1346 0x6e2bd82a3000a 0x6c2e386a907d1 0xa8c2bb852f1346)) (q (w 0x307200dc8b50af6 0x1a62bb852f1ade 0x1442d8e750239 0x1e2205dc57b0546) (w 0x1eb41508317028e 0x540098479023e 0x33405d8a9f0746 0x13f412680690d12))) (q (q (w 0xb14323801b09ea 0x15ec1518005023a 0x130426188b50a5e 0x6e448c85268037) (w 0x20143b28069886e 0x15ec151800510b6 0xa8c76840bb8036 0x14cc00d857b019b)) (q (w 0x320476840bb8176 0x51e00d857b0546 0x2ec0a38c8110b9 0x383c0a940bb8036) (w 0x6c2bd82a3000a 0x2420a3c0bb08f6 0x143421b84b301f6 0x14f407388a1077e)))))))) (q (q (q (q (q (q (w 0x54432b851482a3 0x15ec7078c81028e 0x6e05d801b1916 0x314427080c106f1) (w 0x2d2c17440bb8922 0x4742bd828b0036 0x47617f80428037 0x51e3c5850f10d5)) (q (w 0x23b442482a51095 0x2f0c42441519c52 0x130c260884b02a7 0x24ac4b48d5a8373) (w 0xba433485330372 0xa861808849054a 0xa8615085b11095 0x21342c281b90cc9))) (q (q (w 0x2132150c3010542 0x21541748d9b044a 0x213c180892b1c52 0x6e615081b90036) (w 0x1f7a150c64913f5 0xbfe280850f1e02 0x19cc27b866d0925 0x41466487dc8623)) (q (w 0x1fb218bc7df075e 0x138c2d2867d0d32 0x36f424485190646 0xbf402143e981ce) (w 0x18bc23586b0887f 0x13ec2b88ed088d7 0xfa223cc2fd0986 0xc5c5cd87e1070e)))) (q (q (q (w 0x18400d87e308f6 0x10c17b87d50bee 0x377c70842fd85fa 0x130c3bd88ff17f6) (w 0xbf617e87dd062f 0x1f7c19b89d71279 0x1dec634804311da 0xc5c3ee82fd0f36)) (q (w 0xa944f087ec85fb 0x182c2298758862f 0x130c17f85210a4a 0xc5c3ee801b0fc6) (w 0x124217ec2fd0fd2 0x2f4c21942ff9bd2 0x24219bc4c10036 0x12cc70880fb086e))) (q (q (w 0x10c26080e70542 0xfc469243e99202 0xcdc3ee83e901b2 0x1304515850f0cae) (w 0x6c17e87df0c92 0xf9c75642fd8fb6 0xbf617e877a87d3 0x10ce0c483390575)) (q (w 0x1f7a26dcabf0085 0x3bcc1b344f7800e 0x32ac3f1451586d6 0x91417545198fd2) (w 0x91608285d713da 0x21f42828347154d 0x346446888db1a8a 0x14d44cc42eb8cd2))))) (q (q (q (q (w 0x14d6073862b0c52 0x15c62ef8b350c09 0x15de0578bf30105 0x32822bdc4f70fb9) (w 0x22dc02145b1800e 0x38434c83230676 0x2143ea84fd0b86 0x278c2718e488c8f)) (q (w 0x1f9407082090cdb 0x1f543ed850d083a 0xa6c02146a9810a 0x1eb64ca80428537) (w 0x28bc755832717c5 0xf8245ac6691386 0x128c2ef850310fa 0x22d40bd82a90dca))) (q (q (w 0x3fc6c386b70d9a 0x22d633489c30206 0x12841ea80331605 0x347a45ec0770946) (w 0xd2445184a107f6 0x25720fec1fd0df2 0x7f41938697051a 0x10bc4e188b5117a)) (q (w 0x40c07f81050cd2 0x65450487e283fb 0xbbe17782e31502 0xd4417781fd0085) (w 0x3ec08287d50ef6 0x370a0fec7e50fae 0x22d61fd84a91632 0x22f62ef8b310c09)))) (q (q (q (w 0xc9c1468b210ffd 0x2d2a3ffc6691386 0x1ffc37086b1051e 0x270c45a83cf117a) (w 0x10bc63380710cd2 0x225c04f8860916b 0x149421880c29187 0x22840b285110582)) (q (w 0x1c0c13081d101a2 0x1e40828add0c1a 0x235c19d84c506d2 0x1e1c24d8655000a) (w 0x6da061c007013e 0xb3c06885910512 0x41456e860d0b3e 0x30c1a1834d000a))) (q (q (w 0x1ecc32a81c30f0e 0x1a2a061c007013e 0x1ecc002878705f6 0x19ec06185b1013e) (w 0x6741c54005800e 0x6de10e8a228187 0x2a9a0e8c4590809 0x240c4a284f10bbe)) (q (w 0x10bc430882508ce 0xf6210ecb6b0bbe 0x10a19dc2730896 0xaec021417f82fe) (w 0xafe15f80428577 0x10a179c2f30085 0xb0402143398672 0xb0e16180428583)))))) (q (q (q (q (q (w 0x10a077c0ef0085 0x3c402142b7856e 0xbee17d804281e3 0x10a0c1c1830085) (w 0xa5c02142f185e2 0xa6614c8042852f 0x10a0c2c1850085 0x63402141898312)) (q (w 0xc0e1518302831b 0x1d820c7c2a3031d 0x271c021438b8546 0x1d865388042880b) (w 0x10a46fca4d0085 0x29d402148f1924e 0x24a64ef8042924f 0xd02495ca5d0085))) (q (q (w 0x2bc402143418546 0x24d650580429267 0x10a49dca590085 0x2e14021493f962a) (w 0x252657a80429287 0x10a07cc0f90085 0x2c4c021495195de 0x257e5b3804292bb)) (q (w 0x10a4b0cc230085 0x28f402149699792 0x1e763ce804292db 0x10a3e4c7c90085) (w 0x1f3c0214971958e 0x10b621680428f9f 0x10a498c9310085 0x2f440214973931e)))) (q (q (q (w 0x21e15180869317 0x10a4c7cd590085 0x2a0402149919afe 0x265e70f8042932b) (w 0x10a4cccdf10085 0x3834021499b9c16 0x268e56080429343 0x10a4d9cae10085)) (q (w 0xa8c66b49c799e6 0x277657d804293a7 0x2cca114c2a30451 0xa8c15c49df8546) (w 0x279e50680428573 0x3b024f8cc690085 0x33f40214a038546 0x282e6b380429413))) (q (q (w 0x10a266c2a30999 0x32d402149019202 0x23ce4798042941b 0x10a1e1c3c30085) (w 0xa8c054468b8d16 0x9a613480428153 0x10a18ac3150085 0xa8c64c439d873a)) (q (w 0x1afe35f8042942f 0x10a3dcc7b90085 0x3c021433f867e 0x28be5b28042801f) (w 0x10a30dc61b0085 0x23bc02149119222 0x2de05b804291df 0x10a083c1070085))))) (q (q (w 0xffc021459b8b36 0x31e063804287ff 0x10a03dc07b0085 0xa8c35e44b7896e) (w 0x10ce21980428547 0x217a021c2ef0085 0x1a52177c8670036 0x212a35ec1f71156)) (q (w 0x2a1c42d886f0466 0x93420e84e3010a 0x21c60808870849b 0x2b4115829b0581) (w 0x5241af834d0632 0xa4cebd0132 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,9335092899337248251959),(3,8120885333),(4,10847144930335655264275),(5,549493036716564530),(7,127008962437172),(8,1108013067185864867),(12,119860593524869),(13,2040039),(15,119860593524871),(17,119860593524883),(18,80274013601924),(20,26391030702085),(22,37936372719621),(23,2474706541639984282934696663859250),(26,7674764365755724210318),(30,8154397711225463095432),(32,14228693133),(33,3854110961528614785721720575000616),(34,8523364137141049639047),(38,170159296342062643736652451794299115651116),(48,16711024712),(49,9335178522155859501109),(52,9335034404777485279316),(53,609136323133350497794323972231),(57,328789163828887559),(61,76473708761171027473121332),(66,2072759),(67,14228299829),(68,71334740884036637108084869),(70,309518259192499585904208871490),(72,92368640589844),(78,80273342496881),(79,139102516093015),(81,596754202436091186036826431638),(82,62871743390167550533894278),(83,3910970979345934680104),(84,1134975281522974741),(85,62870636630557474967060520),(89,14905446623357811671084),(91,1139543209225240628),(93,41542878107970445643222130849226072198),(97,463918594066292758),(98,1966243),(99,76473450412164107767971892),(100,15905824853),(101,139104932528291),(102,1139536064547561525),(103,9335160511064878801074),(108,1035947775090065607),(109,50583239565331),(116,508963386433019926),(117,74357793388417197140197542),(119,117107988783156),(120,117107988668468),(121,247725470450524196),(123,1071984270166769830),(124,1026939476591665204),(131,9298122884633263546420),(132,423386198628032519),(142,136901614182452),(147,1085489570752692369),(148,76473782548159416604680354),(150,139098825105495),(151,71334445664062866655125668),(157,132505513893974),(160,100066162040855),(163,125359291662422),(164,2475679477824981041767746950119783934702264372),(168,139104932528200),(169,14227791944),(170,1182075619436259730287581555019915068943941636),(171,3691421732),(172,131957302001805),(173,15906611325),(177,9335183037310023884969),(184,454917443333464069),(185,1248992834102947482976666025335576338830311465),(188,10773132750418941878293),(189,10773348923201055662084),(190,4990022472861050915551807011364884),(191,95119098552372),(193,92919806599220),(194,125905424130100),(196,125905692565556),(197,15905955972),(198,125905155432500),(199,774711505958502453),(200,1026915284316102788),(201,55530236723205),(208,56628540227631),(210,40136872591365),(211,10847144907794660253702),(212,10847144912193109417990),(219,508963385963290661),(220,16711491656),(221,103915527094324),(222,819750800968704134),(223,1035923583082487942),(224,1130524467044843668),(226,2029367055030205849622),(229,9335137986466248572981),(232,981901281026252884),(233,52232104517700),(234,833265998501306502),(235,116561924366485),(236,1139536064345866327),(240,8597119588787312271502),(249,1139543211237883957),(251,14765719759),(252,7181353014),(253,136904097628375),(254,50779496618787444273512471),(258,9187505487084369928276),(260,40135865565191),(261,262474118076930293647676858374),(262,32039928803546089866584084),(263,990910679573217301),(264,102266259734690),(270,35227077469308727129123873800675991613),(273,105016045478050),(274,828731058497052773),(276,39216871107069651019518920144668917813),(281,3911124121526622298167),(288,1139542655241158743),(290,549501283859095607),(292,563001636306935830),(294,1139532216122638422),(296,32989308690452),(297,1040432681274720431),(301,16980090932),(308,8707894651364148551732),(310,596757225119624644230349340831),(313,68727664648261),(314,8892267488468435869836),(316,9335101965918990434517),(317,102266460979345),(321,562997787076517929),(330,88255274563518880117227524),(331,12282388532),(332,12550823988),(333,12013690932),(336,1121516718235771078),(337,8412535012123069562933),(338,16979255381),(339,3394583752918373408805),(340,68723436593188),(344,170161456337575601869779096912309474443270),(345,118211795673247),(346,8892407134145973289176),(347,103916265185332),(348,626472621728782182751180972085),(349,846777896962129972),(350,16711852215),(351,828760198978109492),(352,846774597487591476),(353,846777896022474804),(356,117660563398742),(362,963874235783757879),(363,8892393607401084764222),(364,8560329705974398378119),(365,9297915684964470005800),(366,136354408882296),(367,74357129229051205103542439),(368,1085486271881797777),(369,855785096552431766),(371,9076626847213796294806),(372,16913473660),(373,37783101322572059034271799),(375,116556286443604),(376,101717107875892),(377,136901614297140),(381,12416524340),(382,16711483432),(383,69219120722233432773116110),(385,1116994424628641845),(390,32989308706842),(391,131951194325124),(392,5131999341297973902823682334802054),(394,4868352778273971378809521342300212),(395,92364815900712),(397,999920068454826025),(399,1108009767241474203),(409,8412679184485817327657),(411,136904097587413),(412,12684992564),(413,4612235519709502054408),(415,9335083949869669654580),(416,138551150108725),(421,1139543212245262498),(422,105014904504479),(423,74357461270451130555687062),(426,860288145685758111),(430,76170738909512337499529257),(439,80273342496835),(441,14647138180724011745284),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124804368744580),(450,563005483926495240),(453,100067571884085),(455,382851053470777349),(457,97926791872973894003752969),(458,30225949719762040749342724),(459,11953940565911115702276),(461,558512880086581315),(462,8449626711987856973876),(464,125358554316997),(465,116561924366468),(466,125358017388676),(467,125358554259588),(475,60480052453383),(476,12027664488512367419398),(477,807160482324201356930176049158),(478,12027736550504854511622),(481,1031429330310545460),(483,117661570228358),(484,126457663250566),(486,954855488368320552),(489,941292458993025032),(494,34156213165235035145879592),(495,7181492294),(496,15053020595190753755202),(498,9076770979996205940871),(500,1139542662422692059),(501,932334193106534532),(503,103366441558065),(504,1108005919353659527),(505,62127776325680),(506,119860593524899),(509,68724644716614),(511,9298118361792853803060),(514,136904768413748),(516,61028734263334),(521,1769950940997263366),(529,8389271631),(531,277329399876705093782939549700),(532,4058707082415199346758),(534,139104999931956),(535,62128246087753),(537,1031425481684394036),(539,118761685901457),(540,56630687899703),(541,71335183677961896652873934),(542,67103352950408150348537924),(543,16711622708),(544,12281839688),(545,131402243891334),(554,8892262985418564313228),(565,982961267046061886760135213060),(566,1121518367436062918),(570,16912449656),(572,9335174030109695221928),(575,828762947891486855),(576,32039928803546090068017158),(579,4612194980714175078420),(581,463904850171043881),(582,382846104058011670),(583,68725181480980),(586,8597155632980245651604),(591,2150158272584468679683760567369749),(593,8389378095),(601,999917878962077846),(603,1085494519158644788),(604,4026966066),(613,14698602709),(614,851272699623800885),(615,52232909922324),(617,539026046698370213314010316848381196312602),(618,62129320009773),(619,138546786934793),(621,846777896961876020),(622,1139547059529613432),(623,9298267022916855414939),(635,963862687354888232),(649,391853303446970375),(650,1139543209628074146),(652,8855473075662245838888),(655,1139536064412590180),(662,222108194734179),(664,12684025909),(666,55531981676597),(669,147019596829555599771721415410341086969902),(670,139102919524567),(673,1139547610292068540),(675,1139547611030266004),(676,486444291267928137),(690,170161456398450072011575910210939197538348),(691,2292174756914044807241926277783596),(694,55531042119757),(696,62128715857967),(699,7674638260566299361414),(701,963886879765110824),(703,88861619117782906542817286),(710,32038821863774984626946052),(713,262463237818372264576912883718),(717,959370085729984564),(718,103915861745684),(719,1044962112981942327),(720,132507124990097),(721,67627347927078),(728,756672915240050728),(731,13429734148748914294828),(732,8228216230860037439622),(733,13429788191944442740780),(738,138552828133500),(742,139102986543277),(743,454910296507981865),(744,1135039063399170220),(745,138554371768461),(748,279808000370424893023302664236),(749,508963389318815791),(754,13503521126143398363182),(757,8892393620597372477615),(759,131957436235982),(760,131957436235950),(761,131957436039342),(762,131407076245678),(766,55528894382121),(772,459414994439020584),(773,995412629463040040),(774,9335137995808943300663),(775,4132534598801587347497),(780,43985364615173),(781,4888650045273899197649841059971124),(783,9335137995816192049314),(802,76472454251952030823907381),(803,9335137981518446239784),(809,499956189326024759),(811,118761685885087),(812,3911173650675619242025),(813,81923415244853),(817,136905372655785),(822,4888610422423317538662883166158854),(824,1080932088410931287),(828,1085494519158989007),(834,68726725247036),(835,999917329072046230),(837,1139511871667429428),(838,8191322752060614844575),(840,563017029738209340),(843,68726724984891),(845,18777597035544664911038528446848352260),(852,76473450389656553917161512),(853,1751936540138848260),(854,4868328016147311339566398491058320),(855,1769950938648330244),(856,1787965337157812228),(857,103909553528885),(858,1751958533056086060),(859,1823994134176776196),(860,1842008532686258180),(861,9335137995816192155860),(862,76472675630912908987826364),(863,69217939977452939333476404),(864,3186967),(865,25994340335139282386731012),(866,3350807),(868,3219749),(869,3252517),(871,3350821),(872,3186983),(874,3252519),(875,6308945939),(877,3350823),(878,1769972931565568044),(879,1031448572636463213),(880,1783483730447679532),(881,722988116472113698553806782468),(882,1819512527466643500),(883,1842030525603495980),(886,31133455808768452506075145),(887,14352044320389790793794),(888,14499618272979467206722),(889,14794766178158820032578),(890,855787295642820753),(891,1139537714687090857),(893,309513422898871268334912380982),(894,3350847),(895,62129319952422),(897,139102718107836),(898,3252549),(899,3318085),(902,3252551),(903,3318087),(905,14942340130748496445506),(906,218259904036963),(907,14610298737421724516418),(908,224307217989731),(909,216060880781411),(910,3318111),(911,33853834064321745236099138),(914,62128782958640),(915,139102651064468),(918,80273342496875),(919,756685010740740136),(921,1026900988382969956),(922,67625804152854),(923,954843394345042004),(924,1134987379439861884),(926,12416639028),(927,4132561611055247695909),(930,3763527634444456624148),(931,549493036447866899),(934,963850593599782998),(935,819735405523927094),(936,1035908187637710950),(938,855785089974853685),(939,8523251547150365327510),(941,8389287989),(943,1491011),(944,132503500595252),(951,6376087637),(955,1080982120351064196),(958,20771337580031890126993015319470374932),(961,86871217586308),(968,56631426015279),(972,138554573168781),(974,1121500773101920308),(975,8389492789),(976,8523224525002509770911),(978,59380406329385),(979,170161456479584663999728471862468642512942),(980,563012081533165641),(981,132503433396276),(982,1121499673590276148),(984,4058747614811174461495),(986,71939646596776409890603142),(988,8449568153646620778548),(990,68726255427661),(992,132505581297736),(993,307042076661112988414421516332),(994,153825244208539188248218461430575914139692),(995,80273342496840),(996,1026921880781357108),(997,88859811125191751070040070),(999,1080965076309901364),(1001,50583239565348),(1004,1130530513351917630),(1011,43985364615209),(1015,855785096552194183),(1016,1085481869137526920),(1017,309519165997544756919897989124),(1018,15905824828),(1019,68723033874452),(1020,1139537163924217958),(1021,84023517546402781887266822),(1022,846738859601035327),(1023,37783101124387834624802822),(1024,454914145604149284),(1025,954863184949723189),(1026,139104932815063),(1027,1139542662422659285),(1028,954855486757838888),(1029,105015575674934),(1036,9076798001593164652694),(1041,486444288650321940),(1043,33854018585804027250196524),(1045,2150098844208105591415719610859524),(1047,2150098844208105591415721020260358),(1049,1117012568181407864),(1050,117658347823127),(1051,981900731069595794),(1052,17614339962881087095145292428554551302),(1053,68726255132717),(1055,120960709165215),(1057,1116972980930379896),(1059,37782842991578438863134766),(1065,47831507435527),(1073,123616465476733269268643844),(1080,30239321391111),(1086,563017031214809165),(1091,22542538678277),(1096,15436669071),(1098,34088551882759),(1100,14647012066189342294020),(1104,131956026753228),(1105,8389378110),(1106,37178380090782722382463042),(1107,309519166071417308204323258414),(1108,1117014217918627960),(1110,46733271146546),(1111,46733271162933),(1112,74357129233564150646890655),(1113,1130522268155822230),(1114,20771479608894108311420475352994095108),(1115,32989040254996),(1116,8892375593003582464162),(1117,51682885394454),(1118,67077793251375),(1119,34088551882774),(1120,391853303447068713),(1121,558512881428783188),(1122,1121514516997619871),(1123,16711876791),(1124,60480052568134),(1125,32040039506532928642973762),(1126,2068969203979667413389927084244996),(1127,968375087236792479),(1128,8389509214),(1129,72846304058987637320040653),(1130,60479448473622),(1131,1139531112919277652),(1132,74357830281905344559308966),(1133,8389509182),(1134,68725315878991),(1135,846777894210412596),(1136,1139511872137216159),(1137,102266461036706),(1138,30240126828564),(1139,1139543212245614780),(1140,990910129817403588),(1141,262470492037476332793191841836),(1142,16711868600),(1143,950360687451996212),(1144,1139514621251829812),(1145,959370087072161844),(1146,139103590449315),(1147,454893802491289620),(1148,454903698095767557),(1149,9335043396581027332258),(1150,62129319952446),(1151,120411020501151),(1152,16711868468),(1153,309519165997544756919495245870),(1154,41875671934268693385341596796362080424),(1155,2150158270771006118240178770640903),(1156,722987208043732522256977526788),(1157,139102919516314),(1158,76473265944738765915865238),(1159,819742003734659205),(1160,7932928714642998607924),(1161,414377896304517125),(1162,8389361724),(1163,8389492796),(1164,139103053660244),(1165,414377898989232148),(1166,2271904730338006202848682145497134),(1167,1010192925890988672556984795202),(1168,2150190453584585897409895756611588),(1169,8154397742013869072526),(1170,454892702778163205),(1171,8449437545956878884916),(1172,855785095142973492),(1173,1022420481855488052),(1174,8389255239),(1175,64987400486003394837790852),(1176,828762947757178932),(1177,1117010913141375028),(1178,8412562077158187794484),(1179,34088551882790),(1180,1121497474097553571),(1181,1139511871667339316),(1182,138546787311701),(1183,1107989974219931700),(1184,8389058613),(1185,968378385771446324),(1186,8389492828),(1187,54431530385428),(1188,103366375276596),(1189,1117012568382251128),(1190,119860593524843),(1191,508967236401504301),(1192,118209782210612),(1193,136904768676053),(1194,1108007568553976006),(1195,43985364631593),(1196,68725651497020),(1197,14832083052),(1198,846777347072057396),(1199,1139531663010857012),(1200,7859069662060276514856),(1201,76171219038349435975631020),(1202,454910296508121096),(1203,1004364846223515721),(1204,116560581263412),(1205,40136872591401),(1206,828751402549518388),(1207,1026920776303419446),(1208,12348620852),(1209,55615199843205515028537396),(1210,8191322758108935544991),(1211,81919790981188),(1212,1117015316825890936),(1213,88255274414892394825711620),(1214,2535581007852477043588900915265591),(1215,6936804501124021067825),(1216,46732935602212),(1217,130300517498972),(1218,563009333223923732),(1219,1040423327975784488),(1220,14832082997),(1221,7859209280796557885492),(1222,279806488918002475056046350402),(1223,8117526774614707970100),(1224,1112492474402897972),(1225,382843355278901268),(1226,8523251547150365147188),(1227,1031427681043161140),(1228,16979927092),(1229,1085460429801775156),(1230,104465416233010),(1231,92368641007625),(1232,101166009712692),(1233,9335079423178418962484),(1234,104465953169457),(1235,1121513967375269942),(1236,30240126844950),(1237,47833453879334),(1238,8560320698775009263749),(1239,1139515721770090655),(1240,563000534983155732),(1241,74659729681894428019818548),(1242,454903698095939622),(1243,83016819294246),(1244,68725181423666),(1245,999886538451083406),(1246,1787969188669833225),(1247,1108007568553975958),(1248,283753167957860360),(1249,563017031214342189),(1250,122610245091414),(1251,9335097462319832473652),(1252,127558718431395),(1253,990910679707410631),(1254,1044961022799282285),(1255,972895731307806868),(1256,88859811120683203371794438),(1257,76473450461726243992961077),(1258,8560320698774942154901),(1259,68725315903541),(1260,40135395975206),(1261,1108003168426844323),(1262,9335043388884110295092),(1263,76473007681314534593249333),(1264,8389320789),(1265,32039928803546089866297350),(1266,1139515171141959842),(1267,8560320691626237272116),(1268,68725181661204),(1269,119989577323913041765015622),(1270,67077793439838),(1271,136905708183736),(1272,1085468676138983476),(1273,508963389319077961),(1274,117658348609669),(1275,1040450275608510671),(1276,118211795779732),(1277,1108005919353659590),(1278,2150098843603716459575852614696964),(1279,8389304402),(1280,9664012297),(1281,83023128199221),(1282,1031448570488528965),(1283,463901001410486280),(1284,990910679572701236),(1285,1080994216388567092),(1286,8892375571561427796020),(1287,100616656355440),(1288,33551491928950896100589612),(1289,8389304380),(1290,8389304379),(1291,10000326709),(1292,495452588557656105),(1293,16711868599),(1294,2150158272584468679683760567369732),(1295,62129320009766),(1296,7584145475),(1297,62129655570480),(1298,1085470876638658719),(1299,130307027861709),(1300,132506051084495),(1301,118761685909663),(1302,132505648423119),(1303,74355690216365974753656884),(1304,9076870067985173766183),(1306,9076626847213795205143),(1311,846777895888347281),(1313,309518863655422903468123865154),(1315,37480722248663321169739820),(1316,846777897297658001),(1317,8117526740523471757348),(1319,1139548160853319868),(1321,16040042590),(1322,463918595878494230),(1323,9076843046387410083975),(1325,139101979844796),(1327,51683154124822),(1328,463924641380319239),(1331,8892371100950437871782),(1332,2150098843603716500108249126813702),(1333,74357461301979076927676551),(1334,70126220356796744439488534),(1335,69823657410009289765150852),(1337,495452589698654246),(1339,8892375579258210533540),(1341,1085498366040080493),(1342,60480052568102),(1345,609133602681357510002217107588),(1347,1139528367697477686),(1348,8191183131675536384150),(1349,68723168157741),(1350,56631627399206),(1353,12684599381),(1354,828759100003467423),(1356,463918596079820855),(1357,1139529467276443796),(1358,139100905914530),(1363,2535581006945192283979031268245550),(1364,1139531664621764770),(1365,1130533264211607716),(1366,9335115476717939490980),(1367,1135032458745126981),(1368,454896551270432809),(1371,8744693552372574724238),(1372,563012082606710825),(1374,40134926057492),(1378,32039670540121858879045636),(1380,5704433672),(1381,1824004582758588422),(1383,91820294275113),(1384,1787965339640979460),(1385,103366442483775),(1386,508963389520142377),(1387,18279035132505850278052481566780014636),(1388,14966300782),(1389,7584178224),(1390,391853303446970388),(1391,102266796646454),(1393,6308716599),(1394,8389492781),(1395,50583642480660),(1396,1116997722492387448),(1397,4161200147),(1398,136904768684215),(1401,81919321194564),(1403,105015642783906),(1404,391851654649405462),(1406,802217790180676660166652100612),(1407,6107619350),(1408,131406405173373),(1409,8389042212),(1410,62129320009798),(1411,3691388975),(1412,454910296977907753),(1415,508963388580618281),(1416,7181492262),(1419,7584178256),(1420,5839044627),(1421,68725852823612),(1422,138553766846531),(1423,16912310332),(1424,68727060865084),(1425,9298185950420471021628),(1427,8389484629),(1428,8389361723),(1429,68727060791341),(1430,68727060865116),(1431,9150553421901131186296),(1432,8187682863),(1435,307042983687519092713074475045),(1436,7674764372902751232145),(1437,109406776270856),(1438,4132548085960566751276),(1439,33853833906678163944341542),(1440,1085492869153300580),(1441,4899495977),(1442,7181475876),(1443,262462330902642123870004674578),(1444,9298127387684947132540),(1445,8389042226),(1446,56630687899667),(1447,136905372393641),(1448,56631425687559),(1449,59380540940324),(1450,262473817100029646078455365636),(1451,391858250309730311),(1452,68726255165481),(1453,54429986775062),(1454,59380540940356),(1455,1139536064413335652),(1456,2324537473809313357832),(1460,33539064520726),(1461,6308732987),(1462,454917444675936324),(1465,68727060684848),(1466,108312969494662),(1467,9335137994714465665188),(1468,139104395952301),(1469,58830650777673),(1470,119860794368072),(1471,1026940575633997924),(1472,55528558764037),(1473,30240126918697),(1476,121510330744904),(1477,14966841466),(1478,136905372770487),(1479,33539064520742),(1480,727939574434689301093657149446),(1481,7181475908),(1482,7382483003),(1483,2271899778577775274351287710793772),(1484,1787965339506745350),(1485,136905372770519),(1486,981902380337037398),(1487,12684599388),(1488,50583642480708),(1489,986407079945830559),(1490,463910897484898340),(1491,34088820334614),(1492,563012082942648386),(1493,132503903371409),(1494,999917878961037335),(1495,132505916866705),(1496,954846144130785364),(1497,8412688192243149996164),(1498,495452590436966473),(1499,139104060145851),(1500,1139543212379906212),(1502,68916815471344631917691028),(1503,1121517267924459668),(1506,70126220933327874010955926),(1507,8043739796121383903364),(1509,74357129233564145680179283),(1510,47832446959624),(1511,46731995824133),(1513,1035949974583156935),(1515,508966138433806377),(1517,1076479072627450006),(1518,463924644064911433),(1519,563005485335814217),(1522,98531217821736868141146180),(1523,56630687965263),(1524,13503566162689428013134),(1525,17614360195764928077450771906454241284),(1526,56631426162767),(1527,70126220964835477874401430),(1528,1112515566226948150),(1529,936845489248256133),(1531,88255311515560969450618884),(1532,55531511914501),(1533,132505648406733),(1534,112162870763652),(1536,455617248938149355001932865606),(1537,1139547610292068500),(1538,1139548160853319900),(1539,129757943210147),(1540,2515298598550835377058386100469804),(1541,7674561686727914750087),(1542,609136020532996765652402487430),(1543,508963389319012425),(1545,120410819035284),(1547,262463237855265752722788368388),(1549,1121531563320582328),(1551,6752265023136403062824),(1552,9076770979996407218326),(1554,55531511914569),(1556,495452590638030895),(1558,62128715882575),(1559,2150168177918503742550628840783876),(1560,10810269458237556883522),(1561,4868347824397788202099940827185287),(1562,7010609527006506008721),(1564,139104060350652),(1565,68726255427657),(1567,54432000286740),(1568,47834259308599),(1569,5839020087),(1570,5704802357),(1571,696387),(1572,139102718132429),(1573,846777896559460511),(1574,67077793480751),(1575,548905),(1576,990910679573217413),(1577,47833655304213),(1578,9335183030162325938380),(1579,1135039063399170237),(1580,8389156914),(1581,8389304373),(1582,12684009522),(1583,7248584771),(1584,132506051117201),(1585,932349588215685270),(1586,8191345279397217747012),(1587,5839020054),(1590,972891331717488790),(1591,463924642991120452),(1592,382851053202341893),(1593,1135028616428109948),(1594,9261301474976778084557),(1595,1108005919353659542),(1596,8389361717),(1597,990910679707410577),(1598,8560329707622524969126),(1599,1024021),(1602,97926681115942210632744964),(1603,12349472831),(1604,463918595274367017),(1606,9076798002144061571207),(1607,1040457422433755271),(1608,103912238358629),(1609,9335137996365948010660),(1610,70126147137343280272146580),(1611,968375087236694163),(1613,1139543212782297220),(1616,6198664521646495924264),(1617,68723168157716),(1618,2150170653798176453410861072367660),(1619,495452588758982663),(1620,56629546967087),(1621,68727060881470),(1622,1085498915863118012),(1623,138553432137852),(1624,67074370428967),(1625,50583239294995),(1629,16106971203),(1630,423386197419933718),(1631,981901280825409620),(1632,131957436039345),(1633,508962288800735305),(1634,9076798001593970114583),(1635,8523251547150365376678),(1637,68726255534125),(1638,47833453936695),(1640,262470492037476332793527459884),(1641,136905708339413),(1642,139102651064516),(1645,47832447107091),(1648,4612235519709502054470),(1649,423386197889835030),(1650,51682885484599),(1651,67103426629303006630396046),(1654,563017029335531597),(1655,463918596079820822),(1661,122059750350908),(1664,122603734704231),(1666,110016824881920224040419396),(1667,119860593524880),(1668,20771479616321144268780476713712910342),(1669,824251651682721942),(1670,62127776063527),(1671,139102651064453),(1672,14610330271413866733609),(1673,999917878961823879),(1674,999917878961578119),(1675,1040450275608092819),(1676,7382720599),(1677,60477300727830),(1678,68727060881502),(1679,262472003526792244406432153644),(1680,46733271195701),(1681,119860794368133),(1683,1022438075987951764),(1684,131956831281231),(1685,252559716987521837668862312452),(1686,14905212431228647825414),(1688,12819292323),(1691,262460819745340580137078677510),(1692,262470492037476332790507159556),(1693,495452587550883862),(1694,56628540252207),(1696,454892702778335252),(1697,139100570279988),(1698,7382458423),(1699,549710667369995814319500083332),(1700,1080994217999302846),(1701,62129789599789),(1702,67077793480783),(1704,8389492821),(1706,262470492295739760873408970758),(1709,68727664902229),(1710,9076870068535266394247),(1713,46732801130504),(1714,47832917008437),(1717,68726725271643),(1720,29140346839060),(1721,2150190453584401461496005454520324),(1724,117661570228361),(1725,1319612968828518444),(1726,68726725238869),(1728,40135395975204),(1729,32039854998555396720361538),(1731,1842020080779714564),(1732,2150158270771006118243477641109550),(1733,463901001746030614),(1735,1117006517712838776),(1739,13429788191944442880044),(1740,47832446869511),(1745,454910297112125460),(1747,508963389520404553),(1748,119688268305299409180672066),(1751,279807395833728110513388732462),(1752,136905708208297),(1753,262463237744594295481530769412),(1754,454910297112125493),(1755,247727119315140613),(1758,454910296508039221),(1759,999920077985456336),(1760,990910129817387167),(1762,68725584339012),(1763,563005484866117705),(1765,56630956449865),(1766,277331515939669825596911108140),(1767,46730720731144),(1768,454917444138770437),(1769,463926292795170823),(1770,76473450452714097404715028),(1771,46733808074805),(1772,1643850149081956356),(1773,454903698095996969),(1774,549493036112338963),(1776,139104060407869),(1779,29140078370836),(1780,1031444175731146949),(1781,391853304319385607),(1783,1085497268072390852),(1786,10773389486384832880644),(1787,104466222612529),(1789,7010591510957521100935),(1790,8388993063),(1791,9150517410147079471224),(1794,1135026966690889852),(1796,132503433453727),(1800,981897982156013608),(1803,56631627382820),(1804,62129655373872),(1808,418881500093194260),(1810,46734143463446),(1812,139104932765880),(1814,114903864606728),(1815,1135026966891733116),(1816,1842018981268070406),(1817,3910993502292410744876),(1818,10847144917140509089798),(1819,9335101965919057313957),(1820,8523251547150365376681),(1821,328801810091524116),(1823,67077793103919),(1830,62129655119919),(1831,74962182511230070920511590),(1834,76473782494089831186186399),(1839,62129319927895),(1841,262473513614020486333089488900),(1845,2535563671855448907461402672087084),(1846,74357719601440902302277839),(1852,1139547059999326328),(1854,46733808082964),(1857,9335183018066892357672),(1860,846773498512949407),(1862,119860593524808),(1863,454910295300022313),(1866,508967238280781897),(1869,1139547057515995256),(1870,508967235126427693),(1871,238718270792957957),(1872,122060556329105),(1873,116562259910788),(1875,8043708269821393158276),(1876,139103456428220),(1882,9335043397681277059217),(1883,1819512527668027438),(1885,727939572700690847966047551493),(1886,932349587141869713),(1889,9335043396580020461631),(1892,1139543212245672124),(1894,8117540232081034633289),(1897,9335043411976606220476),(1900,9150413819659941068920),(1903,1085488470368256040),(1904,9150125549145909813289),(1914,14905446627756126617644),(1915,139103723774005),(1918,9335137996365947961512),(1919,463918595274473513),(1920,508963389050642505),(1921,1044961022799544429),(1922,8523251547150365376647),(1924,508963389050380329),(1926,671084178133409833),(1932,1842008535035191302),(1934,71938724074897649618436255),(1935,1044961022799651021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696131 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1af218cc6730d29 0x1af612d84c50e06 0x7dc29089c51739 0x18a46da48ab849a) (w 0x147c4e2c3870a72 0x195435e884b10b6 0x28ce12686990b4a 0x22ae32a84c51155)) (q (w 0x1a6445585c71465 0x93435e86b3049a 0x214543885b0caa 0x93462d85c4849b) (w 0x18b44ff46bd90b6 0x216c40882cf1157 0x1d9a519c24d0b8a 0xd0c50983230dea))) (q (q (w 0x9342e2885b1466 0x1542519c6bd05f6 0x16941c081851256 0x2514244832310d6) (w 0x21bc2778a131752 0x10ac4654a379052 0x19a435188a31473 0x38451b88729477)) (q (w 0xbec519883513e2 0x9342e287b70d7a 0x1712519c85b1022 0x28de42d824d09de) (w 0x18b439580e51131 0x9cc67685070912 0x118c4ff489987b6 0x21bc44c8a3b147b)))) (q (q (q (w 0x10ac51b88111052 0x19a442d86a31146 0xda244cc24d0b8a 0x22641a1813b8276) (w 0x28dc341832310e6 0x226612685c50cd2 0x2f3c03a803316c1 0x21c423286b71483)) (q (w 0x20a407089ff0912 0xd143728a330fbe 0x1a0c4a2821f10de 0x9342e28669146e) (w 0x2916408834710b6 0x2936211892d07ad 0x1592528cad10249 0x19a4414886f147a))) (q (q (w 0x2b1434d4a3d843e 0xa62ee8029016a 0x133c684802d0fe5 0x2e3c0cd80290912) (w 0x177451e8b690612 0x291435188a30bf6 0x251444c8b2d0b5a 0x21bc3348a370d06)) (q (w 0x204412685c51052 0xa651987df10b6 0x232a05ac0ed1b6d 0x28c41eb40ed899e) (w 0x35343d34309839e 0xaba34dc6691afa 0x4343a647a782ce 0x98456747f38226))))) (q (q (q (q (w 0xd8c17182bb0fbe 0xa5c3db83c3132e 0x21ac54481bb0e7a 0x175c68e8a7d0a02) (w 0xb8c4ca819510da 0x17143db878906a2 0xa435e873d049a 0xc8c27786849133)) (q (w 0x177446586fa932b 0x27d44ae82610c06 0xa4162882910de 0x26546be87bd1132) (w 0x9342e286bd0b4e 0x1e243f9891710b6 0x226412685c50b4e 0x34424749958052))) (q (q (w 0x123e26d89270646 0x21ac24787f30f11 0xa5c39e8899132a 0x9342e2885b0d7a) (w 0x316c3d5448f8052 0x1714014848f10e6 0x9363db885b049a 0xc8c1b08a7b122d)) (q (w 0x1af622d8766891f 0x16942808a530b41 0x1d9c27186810a46 0x37c5a589b10c4e) (w 0x21443b832f0d7a 0x21cc3db87ab10e6 0xdb416482d48d03 0xa04340881106d6)))) (q (q (q (w 0x2d2c43b42c990e6 0xa2c43981f305ab 0x1a0440882c905f6 0x72c16a41f38fbe) (w 0x1a0440888730516 0x304a0e5c1f30386 0x115c1ec8b9d0702 0x1632164c44708a2)) (q (w 0x2e0c6d942d58426 0x269a2c6c28b05a2 0xc043ef843f1b6e 0x21bc192858c8d03) (w 0x6c436819d1052 0x1f7c21f89a71bce 0x37c15586810602 0x1a064d3843f0516))) (q (q (w 0x163235ec0e31d3d 0x5b40b38937068a 0x674414886f0b1b 0x55e0ab801b10da) (w 0x1edc5a588e110ed 0x55c3ef86810516 0x2cc46c441578f12 0x35343018d6b060e)) (q (w 0x21f446888db122e 0x7dc45048998cd2 0x6475349958e06 0xa943c449a7803e) (w 0xa9443649f58f0e 0x11bc17f4a3185de 0x2ce40dd42ff897a 0x27f403986b69467)))))) (q (q (q (q (q (w 0x16bc6bd8df4946f 0x31445014a3d8b4e 0x1ecc4cd8786948b 0x32f453684a89337) (w 0x1834141886894a7 0x212442d8c8910be 0x167c34f8a528c1b 0x2d6c29d4a59820a)) (q (w 0x14ee5b485030d3e 0x169c29d821d0949 0x15e4424885d1646 0x21842ef85dd14b2) (w 0x876082867b104a 0x8743ee82831091 0x217c430882505d6 0x87642d8669048a))) (q (q (w 0x26f413983b107a5 0x1b84668820b0a4a 0x1d1454580d505a2 0x140428285030516) (w 0x294c4cd8347068a 0x10e442f857d0b3e 0x18343ee8849098a 0x2184082821d10ca)) (q (w 0x19a432a885b104a 0x217c0028848843b 0x91642d800585de 0x103c31e81d70581) (w 0x96c4738a4f16ee 0x343c64d8cd483af 0x21454343d39872 0x207a262c49b013e)))) (q (q (q (w 0x21a43cb88770566 0x7dc52d8bc68a77 0x13ec6878a9d0a7a 0x20443d184bd19aa) (w 0x183629d8085101e 0x12e24cdc9d91941 0x22341918e390512 0x1f0c3ba8da70dea)) (q (w 0x3464301860507fa 0x10bc24d82f5020e 0x131440f839b1336 0x183426288590c1a) (w 0x283c4cd844087fb 0x1834262881f07fa 0x1316152893c87fb 0x342c467868d05bd))) (q (q (w 0x143c08b865105ea 0x1fb426b81ce85bf 0x17143cb881f05be 0x276440642df88f6) (w 0x1d7226bc0850faa 0x1e8c54e836904fe 0xff416f84d7010a 0xd1c11d823f048e)) (q (w 0x8de1a1823703e2 0x112c5628d550349 0x69623184650892 0x289211dc637057d) (w 0xafa16fc515135e 0x11cc5d943fd8512 0x90c123893689af 0x18365628db48a2b))))) (q (q (q (q (w 0x18460d89ef0665 0xcce3ef88730d02 0x1a363db89f10f11 0x116c2d0815b0a45) (w 0x175445185010ece 0xa403d887711b6 0x72c1a1887510e6 0x4ee09d887282b7)) (q (w 0x1e41648b010c39 0x245c27185a51096 0xc8c1b082b70d06 0x1ec43b86690276) (w 0x56c43a802910e6 0x21cc0e583330d1a 0x20d440840298fbe 0x11c441b413b8282))) (q (q (w 0x414061415b88e6 0xb262a082c08187 0xcce0ca819d1c9d 0x248a238c5eb11e1) (w 0x6ec5198271012e 0xf0c39e82e28a83 0x1a363bb89428bd7 0x27c460f80430fd1)) (q (w 0x1cf41e187b90ef6 0x10e3ed879b052e 0x167c2828b1b19a1 0x1f8c3f4857514a6) (w 0x1f54082843912fa 0x19a434184030086 0x1f5c3f287db122e 0x1bd63f0847b1942)))) (q (q (q (w 0x116c1b5848f06d1 0x17541a18759050a 0x123e2d888d11146 0x36fa093c1270121) (w 0x143c3bd483588ae 0x12f421b8758906f 0x182c41a8e10919f 0x49a41ac837119e)) (q (w 0x20d42798509041e 0x49e25e846f01f6 0x83e248838118c9 0x125430b48358fb6) (w 0x169419189610582 0x1fb44a289151282 0x13ec2288bdb0782 0x1f5441a84e30c16))) (q (q (w 0x12d41d486370ca2 0x49c25e846f0966 0x45421e4127906e 0x18c424880bb0702) (w 0x2d2c3f640bb88de 0x32344c583110516 0x116445080bb12aa 0x1e6c0488dc1088e)) (q (w 0x182c3ed84bd08de 0xacc3ea850f01a2 0x12cc1d4820e8177 0x11bc28780bb01f6) (w 0x1dec30587db097a 0x11bc3058493024e 0x30cc49740bb897a 0xd0c3bd8ebd0132))))))) (q (q (q (q (q (q (w 0x114c286879b0a32 0x27e41cf8759041f 0x124c2718b2d0fc2 0x49c3f48a9b0fda) (w 0x11bc25e80bb13ee 0x26401b803c8623 0x31ec229820f007b 0x27dc093877b0eb2)) (q (w 0xc4405d846f097a 0x13ec63d8758824f 0x12f405d81270fda 0x1024198820a8177) (w 0x2da421c82eb0bbe 0x90c4134127820a 0x2eac1a188db05a6 0x123c3ac83310a0a))) (q (q (w 0x1f5c3f281270fd2 0x16c40828b690646 0x2ec3ef87d50872 0x87c57241278fb6) (w 0x3334281850519a2 0x49c1d8810907f6 0x1f6c3eb87e50faa 0x49e05d87df0b62)) (q (w 0x1cf402189351869 0x49c1a88759065e 0x2ec3ef85b10f36 0xd22021c77b0646) (w 0x119c37e84a5020a 0x2a9a093c91d123e 0x234409381fd14be 0xeac3f287d70b62)))) (q (q (q (w 0x31843f44127875e 0x140458d8aa70eb2 0x1a0c20184e3024e 0x16c402189170cd2) (w 0x1f6c1d587e50fae 0x1eaa093c0bb0fbe 0x83e3cd87e90972 0x83c3ff8b210de9)) (q (w 0x7d41a2830b0faa 0xec43eb85b10086 0x7d63ed80bb0fbe 0x1bd41e780df0249) (w 0x12840f88b21117a 0x10c33487db0946 0x7c605d87df0b62 0x1fa4107c45b19f5))) (q (q (w 0x128c280875903e2 0x16c402181f5024e 0x1d62093c0bb0fbe 0x7c6280852308b6) (w 0x1a0c24781f589c6 0x1f7c2d886690086 0x1d6c37a43118176 0x7f459085af094e)) (q (w 0x16c402187db122e 0x1fa20fec0bb0fbe 0x49e09381fd0622 0x1bd437283b10ffd) (w 0x2c842d785df03fa 0x14140fa87130fd2 0x49c45186a31636 0x10c48b86830806))))) (q (q (q (q (w 0x1f7c2d887db0cd2 0x10e3eb87e50176 0x10c05dc2fd0fd5 0x1a5435987d48087) (w 0x10c3ee8085085a 0x27b40fac667024f 0x3a0a0fecd1d0fda 0x1f7460286470d52)) (q (w 0x2e404843118086 0xf846aa862f1c62 0xe0c1d98557158a 0x131c1ec83d70712) (w 0x115c22d8e11133e 0x1f743eb87e5088e 0x148a05cc7db0086 0x3b7c05c83b1906e))) (q (q (w 0x1fb433488d10bc2 0x7f43f4857b0622 0x2e617e87eb0086 0x25620fec5c71c21) (w 0x3484188c8eb1cd6 0x19f457388a68783 0x177434d83c116d6 0x23443d487f70bbe)) (q (w 0x2143f643c181ce 0x1f5c3f2800f0782 0x100e3f180430fba 0xf041918aa90fd9) (w 0x1e6c3f28303115e 0x1f7420187d50fae 0x2e43f1801b0086 0x169422387fc8783)))) (q (q (q (w 0x199c34c85230d4a 0x19f41194409824e 0x1fb446885dd1aa2 0x1dec28787e50812) (w 0xc8c021857b0fba 0x1a940fa87ec887b 0x49c3f641f59146 0x1022247c6670cd2)) (q (w 0x16bc188440984b6 0x1fb43d48311922e 0x123c35085dd0812 0xf0421e81f5068e) (w 0x1f54571877b0a1e 0x15ec3eb87e50806 0x10c3ee87db0fd2 0x2e43f1801b0fd6))) (q (q (w 0x7d42ba8efc83eb 0x1f7a1e0c0b90fc6 0x10c3ee8007106e 0x175459d85688807) (w 0x111c22d899f11a2 0x100c326852f0a46 0xf043f680070fbe 0x1f743ed81f50aea)) (q (w 0x1f8c00d87eb0086 0x19cc09340b98172 0x28e20fac5c71c22 0x1fb41fd88991afa) (w 0x2e43eb87e503ea 0x1f6c3f485a50936 0xefc1d480430fba 0x7d6326852f0ad2)))))) (q (q (q (q (q (w 0x7d42de8d510fd9 0x7d602187dd0b4a 0x9541ea806d0155 0x35743ed81bd0496) (w 0x2ae2b483a90ad6 0x2ac00780e71325 0x1040b280471d46 0x7d42a5854d0702)) (q (w 0x193429780430fba 0x7d662d87ec8157 0x239a1e0c0430799 0x5944c943cd93a6) (w 0x39c2a5854d0702 0x16944c686008807 0x1f9407384cf0806 0x10c3ee87db0fae))) (q (q (w 0xf043f683cd0fd2 0x1754297849b0172 0x17b40fe43c18156 0x49c4ee86990ce6) (w 0x14bc3cd89c704b6 0x24120fec3c10156 0xf363268679077e 0x152c2a6810f16e9)) (q (w 0xf1412e85a5029e 0x1fa448285f31132 0x193429787d70fca 0x175446d877b0686) (w 0xf1602183cd0fda 0x17a40dd8cad0a45 0x1e6c46d8343078a 0x2ac2ea80b90a02)))) (q (q (q (w 0x7f43f683c1001e 0x3c04281f48157 0x257a0fac0430fba 0x2446b180d1031a) (w 0x148c3398d23133e 0x1f6c05c8501024e 0x12220fec0430fba 0x38416d84ef140a)) (q (w 0x1fb402187dd031a 0xd14104820a85b7 0x26a40738a8b068e 0x1fb433482db117e) (w 0x43c08a872f03fa 0x14bc2aa87e50ef6 0x1f5402187dd0fb6 0x1f720fec0fb03ea))) (q (q (w 0x1bc21e0c0431156 0x69c369871b0016 0x2e16682cf00a6 0x236c71f842b0782) (w 0x1f5c3f287a90cd2 0x1fa42aa80b90a66 0x1f743ed80ab0aea 0x69e0fa87d50086)) (q (w 0x3441e0ce370581 0x2e402187dd099e 0x96c1e043c584b6 0x12141048d548783) (w 0x10ac1e283c101a2 0x189c31682930d46 0x2ac05c87e50512 0x1f5402187dd0fb6))))) (q (q (q (q (w 0xf060d387ed03ea 0x1f642e383bf1c21 0x14bc06781270d32 0x69c3f6825b0c9a) (w 0x1f541e082cd032a 0x18f421643c183ea 0xf060d387ed0782 0x10ac70883f70015)) (q (w 0x1f643518e3f077e 0x654093848f0ce6 0x1fb41e0828b126e 0x14cc3eb87e5034e) (w 0x15d43f485550172 0x1f5402187dd0156 0xc0c3aa400b83ea 0x49e3ea80430fba))) (q (q (w 0x118c481826716e5 0xb6c1be41a78b5e 0x18bc14484df08ee 0x14bc3cd804b034e) (w 0x14040a580430fba 0x1a743bd812703fa 0x1b74375864d0686 0x22642d786e10e2a)) (q (w 0x2e434f87d70036 0x2ac2ba87e90fda 0x2c1a283470fca 0x155429981f50faa) (w 0x74c6e28cd0834f 0x1ac42328ddc85b7 0x1c540d382db0712 0x1ea444c85af0dc2)))) (q (q (q (w 0x14cc3eb87e50fda 0x2ac2ba87e90aaa 0x1a7c02187dd0fb6 0xd141a380b90d3a) (w 0x2ae0fa87d50016 0x96c1b4824f11f5 0x1e6c0a781270156 0xd0c0fe801b0a02)) (q (w 0x7d4005877b0172 0x180410c86dc8017 0x141c22587290c0a 0x126c3eb87e51196) (w 0x1dbc05c40ab8bae 0x2ac093c0430fba 0x2ae00587e30172 0xe042948f030c01))) (q (q (w 0x2ac0e98bdd0892 0x175c2fb80b90b1e 0xf22055c00b0fc6 0x192426082a107e2) (w 0x2ae17e80aa834f 0x7d63f185d71729 0x1f543bd88ad12a1 0x7d41a283070616)) (q (w 0x168a0fac0430fba 0x7f62eb88bd1a1a 0x108422581271195 0x126c3eb87e503fa) (w 0x2c0fa80ab0fc6 0x31d406c400b8172 0x2ae31d84b10a3a 0x2c3f481f10171)))))))) (q (q (q (q (q (q (q (w 0x8e42d1400b8fb6 0x253c39240b99662 0x2c27b40d98842 0x2e05d80430fba) (w 0x2ee00d83ed034d 0x37bc6e687910fc5 0x169429987e50bee 0x69e3c887c4824f)) (q (w 0x108c37089bd07ad 0x1f546688347125a 0x1fa40d387e3001e 0xe041c18565024e) (w 0x1224314846508c6 0x1a0c198832913d2 0x1f5c3f289850cd2 0x316c00584e30a66))) (q (q (w 0x38402187dd0fb6 0x1f52093c0430fba 0x1f743f280850466 0x384420e81a78086) (w 0x49c3f684fd09ea 0x2e00584e30fb6 0x5ec23183831861 0x1f4c24184890066)) (q (w 0x25dc160412781ce 0x18946808bca83e3 0xc5c3ee41f58bae 0xea44b242198086) (w 0xa8615388008473 0xa9e1ec841f12c9 0xb6e496842307a1 0x341421689251bb1)))) (q (q (q (w 0x19cc276862d08ca 0x30941048da309ea 0x38435487d51c22 0x1f7c3eb80850c8e) (w 0x1fb440485f70432 0x2c3f087db1876 0xec217ec0430fba 0x111c22481a709c6)) (q (w 0x2ea43f682190fbe 0x1f943eb800b0fc2 0x30b20d3c2fd0fd2 0x368c2768ac503a6) (w 0x1f940708c2500ee 0x1443f480430fba 0x1f840d383d107b2 0x20243ed82fd0016))) (q (q (w 0x2e021800b0fc2 0x13d44f1841d1141 0x3a82021c4e309fa 0x171c35288a10a02) (w 0x10b434c86670ce6 0x39520d3cec304b6 0x1da42e482211556 0x86651f8c4b06da)) (q (w 0xcf445b8adf1529 0xc0c10c8323066a 0x10a10cc655010a 0x13f427a8ebd129a) (w 0x73c4ee828700a6 0xda40a78261049e 0x31407d800b069a 0x2aac349424f84b6))))) (q (q (q (q (w 0x2dfa143c5c90312 0x148c2e683e908a6 0x21ec3b488710086 0x96c127828712de) (w 0x2141c0850f0432 0x2c03c8125070e 0x96c0d3424f818a 0xc8c55441a7818a)) (q (w 0x10c0d38303115e 0x1dfc3c7878b10e2 0x214062824f0ea6 0x69e00583870caa) (w 0x1e3436386590dc5 0x21c407e861f0d56 0x1de43c7878b08b6 0x49404287530efe))) (q (q (w 0x23d4143834c849f 0x1074106428784b6 0xa1c4b7887b16fe 0x2eac27184fd09ea) (w 0xe1c042838118c2 0xa1c1b442fd84b6 0xbf43b488f50696 0xc2e1c3838104b6)) (q (w 0xc2c10c82b90f75 0xe240d3824f0a1e 0xe040058079070e 0x69e32a847b06e2) (w 0x86623d82a50499 0x7da127c015121d 0x252c3b942b989f6 0x25e418bc5230617)))) (q (q (q (w 0x13ec1f683e30f2a 0x3a821a5c2b90986 0x27c3c487670a22 0xae425e84fb0696) (w 0xd2e5d685628573 0x2c1d8c8e113e9 0x54406581571912 0x322442440cb8572)) (q (w 0x1a0418082a50016 0x32e15c84dd0196 0x5461a180fb18d9 0x138c236845f0905) (w 0x143451585210862 0x1d4c1e0c0e70982 0xf1626084370eca 0xf121e6c58d1301))) (q (q (w 0x62c2a943c58572 0x7845f9804103ba 0x26413f80ad015e 0x1e543b9818b88a6) (w 0x78615c82c50606 0x782094c1630251 0x2ce454e4163878a 0x1dcc2298a3f03c3)) (q (w 0x58c47687cd0f2a 0x1e2a065c3e30196 0x2d7c42e88810782 0x1e32065c2b90196) (w 0xa9400d886d0782 0x2a741a68c6282c7 0x12ec31d8e55067a 0x3ec24643c18a1a)))))) (q (q (q (q (q (w 0xb1400583030782 0x17b40ea89e48783 0x1bdc2b4856f069a 0xf044708c8f0af2) (w 0x14bc32683bf0f2a 0x215c3e688811116 0x32c177816309ba 0x1dca065c2b9058a)) (q (w 0x2fcc3b9416384fe 0x3dc5978145086a 0x1220a2c3bf178a 0x1ac4218159010e) (w 0x18ec31f84770d26 0x12ec2be81e303be 0x22fc0ca80fb028a 0x2a741b48343059a))) (q (q (w 0xf8c29983a10516 0x23841df81630c9a 0x173c00587cd0f2a 0x137442b88670a1a) (w 0x3c72024c0cb0572 0x1242f681af06a6 0x173c005879502c6 0x215c06582b910ce)) (q (w 0x53408781328093 0xcd454e80a118c6 0x1ae28683ed06d2 0x1f343ca84dd02c6) (w 0xae443385cf0016 0x1112043c8570196 0x148a050c51b1b1e 0x7a403680a11c5a)))) (q (q (q (w 0x59429985890be2 0x1241c380e7055a 0x2c3e688e106be 0xb340ca83530b9e) (w 0x22fc07d84b30516 0x215c3ca80870686 0x137428680cb10ce 0x107433640a18572)) (q (w 0xea403683d48267 0x4cc2c480a103d2 0xd7c16681950346 0xab40b280870686) (w 0x1e5447080491116 0x224c3e685330516 0xe1c07384dd0a1a 0xae443385cf0016))) (q (q (w 0x55a024c8570196 0x173c005830111da 0x3a3c3ed4087854a 0x542050c8490372) (w 0x19146c5848b0982 0x2382099c2c50016 0xbbc3c381330602 0x12405080870f66)) (q (w 0x305a024c2b90196 0x218406f84b9124a 0x2984162875f01fa 0xa2c15c81a10a56) (w 0x32e13f87648143 0x28445f834300d6 0x932050c2b90f66 0x12415c80a10872))))) (q (q (q (q (w 0x4ce26885068143 0x14540a2c6a30d4e 0x22545688d2b0e56 0xd0c49b88bf15d6) (w 0x1d7c0c980cb00d6 0x70c3d9841d058a 0x1e1c0508245000a 0x249435740cb8572)) (q (w 0x22541de870b0826 0xa2c162875f15d6 0xd846a48bb682a3 0xf8c035828111c6) (w 0x544065415991c2 0x91400281590686 0x14cc3d9841d0142 0x2a002c2b90f0e))) (q (q (w 0x1614580050bfa 0x28651f818b0605 0x195415583230eca 0x21743c380df0f66) (w 0xae414582c5000a 0x1db402140058092 0x238c03540cb81ce 0xc0c2e48675069a)) (q (w 0x32c55486990d2a 0xaac19180a10412 0xae414582c50bee 0x39c02482190caa) (w 0x4a4181406b800a 0x32e22882df0b7a 0x1dc422981e10141 0xf8c162806b0196)))) (q (q (q (w 0x1ae02486550572 0x32e00b83a311e9 0x143429184530ea5 0x4a427182328253) (w 0x32c20e806b0f1e 0x1410c83e30572 0x2db4306406b8092 0x14d40bb82a11726)) (q (w 0x114c3b440cb870e 0x21ec10684e30a46 0xaac47282090196 0x1ac28680e70516) (w 0x1240028219083a 0x2d541c68906800b 0xcc23180a1109a 0x50c24484830ec6))) (q (q (w 0x195420e82c50ebe 0xaac10d83230f5e 0x21443c288e50516 0x12415c884901ce) (w 0xe2c0674005800a 0x322417740499216 0x8a2035c2a51092 0x18e431d86731bd2)) (q (w 0x7642de88e7180a 0x2c152891900d6 0x2860ab887480d7 0xec2035c00500d6) (w 0xa0418089391c52 0x1e541a6899c819f 0xa0414580cf0f9a 0xa9448c8b7900d6))))))) (q (q (q (q (q (q (w 0x1dca035c0a1000a 0x1473c850f18c2 0x32fa067c79500d6 0x4a622b8b410b9e) (w 0x1465f808716fd 0x11e400581291892 0x23b433188051736 0x1ac06780610982)) (q (w 0x1a62035c5f7000a 0x21e27e85c30a62 0x33e65f88d70f0d 0x4a63c289c50f15) (w 0x5464288b7b10f5 0x1a6447385a50251 0x269a0abc8af0646 0x55e002815709ea))) (q (q (w 0xe041c38b770e65 0x3a3400c8023003e 0x56627184f50912 0x740af808103d1) (w 0xda4181834d002e 0x3184308861506da 0x5645bc86990a46 0xc8c0b281570a1e)) (q (w 0xb1445780e71302 0x8640358655000a 0x1ac0028087019e 0x2fec011865a8103) (w 0x11bc25e84cb1536 0x20404f81cb1a1e 0x1ae00285f700d6 0x228452d8323116d)))) (q (q (q (w 0x12f454d853d01a2 0x1ac0028cd508de 0x238c2e68e888103 0x235c33a8303173a) (w 0x31743c486951552 0xb1432a809f0102 0x1ac06280050516 0xc5a040c4fb08f6)) (q (w 0x226c4458f010a02 0x21e77b84fb10ae 0x130c0abc9df100d 0x2040358005010e) (w 0x1a04714408787ce 0x204043815990ea 0x25c22e8522810f 0x97c78087950a02))) (q (q (w 0x65444d835b0bde 0x222c42b83af1356 0x322400588e31d36 0x56477b88571116) (w 0x1a5454e83350102 0x1404388a10ce6 0x58e03580c509f6 0x23fc0058add0f09)) (q (w 0x38a426180d10602 0x21c45081630a8e 0x204035800502b2 0x12f429e81568103) (w 0x20603580050102 0x4c12783c91219 0x149c2038aad099a 0x162c27e87030b8e))))) (q (q (q (q (w 0x20146d8865d1142 0x1e5400d86490982 0x4e0358005058a 0x130440286571141) (w 0x19cc0318866810f 0x228404080871cf2 0x18e0358013000a 0x148c03184590ee5)) (q (w 0x4c28780871cf2 0x22ba009c06b000a 0x21e07380639cfa 0x1445084f50631) (w 0x55e457832300d6 0x171c20581470a45 0x126c0ab84fd0d32 0x1a620a3c8af0646))) (q (q (w 0xfa20abc4fd144e 0x143c0ab88a109ea 0x4a6299812882b3 0x5640948537010d) (w 0x22bc19181470a66 0x21e03580051302 0x1e1c287853102ad 0x140098087019e)) (q (w 0x86405040058102 0x912009c005054a 0x21e42d88490872 0x1604080050026) (w 0x17c4349852f1a91 0x9c40a68675063e 0x11141af828504f6 0x12b425584af0aee)))) (q (q (q (w 0x74404c8149022a 0x55c65f876500d2 0x24ec3c3850f11ae 0x2c03c812501a2) (w 0x240443388490f66 0x14043899904b6 0x5244dd8ce68027 0x1d940e880991d7a)) (q (w 0x143c46b8157197e 0x4c07d87870d16 0x1ecc043890110ce 0x39b2009c00504b6) (w 0x148c3fc8087886a 0x21d4439851117ae 0x7644358591173a 0x169475485c90b9a))) (q (q (w 0x266400586311872 0x96c4ca84c3097a 0x1427d842d0ce6 0x171c0ec87668143) (w 0x3ad435685111142 0x12f4050834d06d2 0x96c61c80c5132a 0x266427d842d0ce6)) (q (w 0x76403d40a1800a 0x31c1e988e7087e 0x1412d89990142 0x764014407b89f6) (w 0x17dc1e988e71332 0x10b4318825b058a 0xa6009800509f6 0x1e22050c0051331)))))) (q (q (q (q (q (w 0x150c3ca40c780f6 0x284063809f03b2 0x4c03d800504b6 0x28241f2837880f7) (w 0x335468784bd14b6 0x18ec01480c500f6 0x4c27d842d0c62 0x2aa009c00504b6)) (q (w 0x18ec318850d13ee 0x1412d89948053 0x2a0c2dc88b280f7 0x6401183f506f6) (w 0xa403d85c307ca 0x10b434c86310c76 0x14f4002825b058a 0x14f428689a68053))) (q (q (w 0x351a03dc02909fa 0x6401183f50236 0x57416040ab803e 0x31e1f580f502c2) (w 0xb1403d8a2d0155 0x1ee01484fd0a7a 0x28ac516845b1a0d 0xa427e853d00f6)) (q (w 0x12cc07d8ac880f7 0x2c2928a010862 0x228421b850d0026 0xa427e853d00f6) (w 0x1dca014c0051332 0x84203dc0051202 0xd61f180350136 0xd40c4812f067d)))) (q (q (q (w 0x1a4c31c867504f6 0x1f34574403584b6 0x3d401e81308137 0x52201ec3ed0182) (w 0xb040c68795165e 0x9ec14c8321007a 0x172404d836906ce 0x114c29180350d12)) (q (w 0x11ec12d83ed0a1a 0x240403d87cd0026 0x171c450409b800a 0x10b434c88e70ce6) (w 0x240412d809b1cf2 0x96455b409b800a 0x143c28683591066 0x19d41af894b0a46))) (q (q (w 0x10b434c8eb50ce6 0x2ae48087cd04b6 0xe1c05584e30911 0x26c44089a301c2) (w 0xb143e6885700f6 0x28400980051202 0x5c00e80c680f7 0x21c45aa409b8042)) (q (w 0x2ae42680e117f2 0xb143af8a370dc9 0x54411980aa818f 0x138c00980a10016) (w 0x38400940ab883a 0x3840d38488819f 0x4c271807b0142 0xf4164831e8253))))) (q (q (q (q (w 0x534257827b063a 0x26401a8ebd06d2 0x117c3c28763050e 0x138c24484830702) (w 0x26c070851b0a2e 0x2ac094825b08f6 0xd60148013000a 0x269c68382fd0911)) (q (w 0xd474688a101c2 0x138c27e84f50a2e 0xd60098029000a 0x14e44af862915e5) (w 0x2dfc00c83870322 0x19cc4738b790b86 0x96c34c85a5085a 0x20e40768f08807b))) (q (q (w 0x21c43f38449034a 0x1214314853910fe 0xa940d382c50ebe 0x171c0a883f70b4a) (w 0x10b4339803d1142 0x1412d80350d32 0x4c03d80a10016 0x24201ec01301c2)) (q (w 0x148c2298431198a 0xd4216863b0c62 0xf428680a1000a 0x2e2c291403d819e) (w 0x96c3b18b7d1d6a 0x1ebc21686730cce 0xd60028035007a 0x137421f868b13e9)))) (q (q (q (w 0xa9401a82190f6e 0x16002801308f6 0x36f44c08c6f0195 0xa2c2958a61070e) (w 0x1a5452d8c548027 0x125a01ac4fb1da6 0x32c449b403d82b6 0x1f4421407b868e)) (q (w 0x27aa048c00b00fe 0x10a204dc7170e3e 0x28621185e10a0a 0x1a42055c9970015) (w 0x40435540cb8cd6 0x13c3e540cf81fa 0x1b4406789a91ac6 0x3bd2027c2950d8e))) (q (q (w 0x2042094c3471516 0x13a097c80f000e 0x214408404f8516 0x9ec1b54131800a) (w 0x5260f7800a828f 0x2a0a6c3c30d19 0xa6c15f4157830a 0x58e0f5800a82b3)) (q (w 0x8d20bbc3071729 0x10ac413418584fa 0x69611b8e3e8317 0x69e2d9827316b9) (w 0x6e6408809f150d 0x4920eac0771169 0x1c5c4f189bd16a2 0x133c60784650706))))))))) (q (q (q (q (q (q (q (q (w 0x78661f84830912 0x78e284850d07e9 0x78c2598a2b0235 0x46e16284bd0732) (w 0x1d3400582830f8d 0x138c5d7802483d7 0x12f460385a50cfe 0xc3c33483790746)) (q (w 0x101c2fa861683df 0x81c0f783e30b7e 0xad20f7c30f06f2 0x2514326856b09c6) (w 0x324c39c815f03de 0xdfc2a685a5061e 0xe8c25e81e316ea 0x1d3a0f7c3791392))) (q (q (w 0x1f9c32884470236 0x78c4b583a912aa 0x160c00583810732 0x1f1c187837903de) (w 0x214002874e8237 0x78c521873883c7 0xf5420f83b30902 0x1cdc1d183f70fce)) (q (w 0x2c3a880790236 0xc3c0f785830aea 0xe041b7872d013a 0x2fec187411b8f8e) (w 0x46c1d383a5097a 0x1f345a787a28237 0x76604f81d9000a 0x294c1a185010145)))) (q (q (q (w 0x47c3df857d0b3e 0x81c18781050872 0x1de40f5874d0e9e 0x1ce420783e70e9e) (w 0x46c3a687c703b2 0x28e1cc830f06f2 0x1cf208fce090ef1 0x247c66386db1722)) (q (w 0x25ac77f83ab0f7e 0x57c0b08d3100f2 0x47c0058deb058a 0xdbc396809d0146) (w 0x1f1c39983f70702 0xde408d874d0732 0x3bfc3a840a3861e 0xc3c2c185750016))) (q (q (w 0x31f43df411f8702 0x1e8c4b583a9075e 0x57c1c0800b03d6 0x78c39c811f06f2) (w 0x1d3a0b0c11b0e9a 0x58453b8a0d1282 0xc3c1bc815f16ea 0x78c39c87c7023e)) (q (w 0xe9408dc11b0e9a 0x46c1d340a38146 0x78c39c40a38146 0x47e262839a8237) (w 0x1fca0afc4c51185 0x27842624161822e 0x78e3fc8a3083b3 0x1fc20f5cd430d15))))) (q (q (q (q (w 0xf8c46941ef88b6 0x8364eb84c4840f 0x373210cc297145d 0x178c61442298b2a) (w 0x31606283148467 0x2e5a122c5971239 0xdc450e424f8b2a 0x97e1b8849e84b3)) (q (w 0x2e2034c53d00d1 0x177c45340b9847a 0x9c62ca8a3c847b 0x282139c68f08e1) (w 0xdd42b340a1876a 0xa962c3800a8543 0x2a13bc2770015 0x9ac005417f82fe))) (q (q (w 0x9fe13f800a84d7 0x2a140c2810015 0x160c00542b58b0a 0xb262bc800a8573) (w 0x2a16fc57d0015 0xc0400542f985f2 0xbd617a800a85fb 0x2a17dc2fb0015)) (q (w 0x76c005426f84de 0x1fe03f800a83b7 0x2a03ec07d0015 0xbc400541838306) (w 0x77e0ef800a85e3 0x2a0d5c1ab0015 0x6bc00541ad835a 0x6d60da800a835f)))) (q (q (q (w 0x2a0d9c1b30015 0x61c00541818302 0x7760ee800a830f 0x2a0d8c1b10015) (w 0x79c005411d823a 0x7960f2800a83cf 0x2a0f6c1ed0015 0x70c0de400b83d2)) (q (w 0x6fe0e181be837b 0x63a0c8c1c30321 0x70c2c8418f8386 0xc060e1858e83d3) (w 0x20a18ac1c30b15 0x70c18140838386 0xc0e2ca85648387 0x148a18bc3c3127d))) (q (q (w 0x15442d2861112b6 0x1d3c5d2850f02ca 0x1e0c15c80a306fe 0x1f1c08d85750ea2) (w 0x143c4ba4319861e 0xdf41bd8319063b 0x196c4fc43198f06 0x2e940b2854e863f)) (q (w 0x1d3a19fc0a306fe 0xdf41bd833f063a 0x25d218ec7830632 0x175412b81bd15b2) (w 0xdfc326856f0ad2 0xc641be837b0236 0x1d4418e87c6837b 0x153a0dec783037a)))))) (q (q (q (q (q (w 0xa2c4dc425782ae 0x25d418f874f0e6e 0xdfc0de82570a1e 0xdf41bd811b0146) (w 0x63a0dec7830632 0x8b62a5854f045a 0x15ba18cc28103d9 0xae412b431d8366)) (q (w 0xc76327831c863f 0xb8a19fcc5b0235 0xd4e1a881b305ea 0x28c32d89890931) (w 0x46c19f8737097a 0xd6617a836a867f 0x5bc1a8835b8502 0xc3c45b82af0e9e))) (q (q (w 0xd446b2874e86bf 0xcfe19f874d0686 0xda41308ddb0501 0xcfc187835f0646) (w 0x63c309855086bf 0x9f6140827d045a 0xabc0b287f50aa1 0x1ccc13e83690646)) (q (w 0xdfc051833f06be 0x1e0c3e3830f0236 0x1fdc719427d81be 0x20ac08188ba867f) (w 0x28d454641038556 0xbcc60d873319de 0x32243a782970c96 0x1f1c1d7830f04fa)))) (q (q (q (w 0x1d3a1afc01b0ea2 0xd7c15284051532 0x1d4413e830f0f8e 0x474332435f8036) (w 0x130c3e38c89054a 0x6c3a8827d061e 0x27ba1b3c35f0e6e 0x1d3c325827d05e6)) (q (w 0x210c1af873706ce 0xd7c480874c86bf 0x26821afc27d1086 0x11ec3c189f101ea) (w 0x24a07ac27d061e 0x31840de84170402 0x143c22d82850162 0x30943c180250e66))) (q (q (w 0x20c187811b09de 0x1f1c07a827d05f6 0x1e0c17080248127 0xc3c0498737097a) (w 0x1d34003835e804b 0x441bd4093804a 0x941bf864f063a 0xdaa008c30f05be)) (q (w 0x167c1a1828105f6 0xc3c16f80110e9e 0x46012874d04fa 0x3d629586531769) (w 0x2fb40decdcb0e3d 0x2f7c07a86ed07ae 0x274396836f075e 0x46c00887510a56))))) (q (q (q (q (w 0x2fda07ac0250e9a 0x11043a7420184b2 0x5e40158259979a 0x943a6827d013a) (w 0xe4c12f825885c3 0x1c0410082e11c2e 0xdbc38986ef0d9a 0x24c13e809d0e5a)) (q (w 0x69c2958ccb01ea 0x443a880a10cd2 0x3d6012874d0236 0x228c36b8105168d) (w 0x140c31785e3094a 0x332c07a84671a32 0x14ac13e872d0cd2 0x1d3408d80110ea2))) (q (q (w 0x2742204011804a 0x276c3d540f58e9e 0x94187864f0e7a 0x34e2100c27d0e9e) (w 0x2840b8cdcb02e2 0x1d442958dd3169a 0x3d403c83850402 0x1d3408d872d06de)) (q (w 0x3d63998011004a 0x1f1a100c5d30c39 0x90c315824517be 0xb4c16785050a06) (w 0x2741b78ce31a36 0x1d3406181050236 0x91212cc011004a 0xeac314846717be)))) (q (q (q (w 0x1a7c25484a50f8e 0x41408d809d06de 0x97e1a380250e9a 0x16cc170c4f11289) (w 0x2e046c08afc86bf 0x16d441d816b0e02 0x14141af8d1f0dde 0xd1412f8d1911a2)) (q (w 0x3d40618259068e 0x46c396836f0022 0x1ccc04980250e9a 0x2f9c6e5809a8023) (w 0xebc77f83d707f2 0x1cb41b7800f0ea2 0x1f1c03c8533013a 0x9f4008831f0126))) (q (q (w 0x1d3418780a306fe 0x256c24b409d804a 0x16942a7815d06fa 0x1d440688def0aea) (w 0x2743a78c8915ba 0x1cdc008831f0f8e 0x9f4012874d0126 0x46c18780a306fe)) (q (w 0x24e10e88688023 0x34c358830d09a5 0x1d7c06e813d026a 0x9945f4409d858a) (w 0x334471a81691b02 0x33941b98625075e 0x12940848cbd0952 0x1bc43a187170daa))))))) (q (q (q (q (q (q (w 0x41457f82c50ebe 0x34e17d81068147 0x38c092802b0559 0x77464b802481eb) (w 0xbd418c41098072 0x1aac0a18cb2826b 0xd441ac413d8412 0x5600a808282bb)) (q (w 0x40c2df81a51139 0x189c4118de71106 0x211444b80df0556 0x140419181bb0b4a) (w 0x227c3e8814b0642 0x98c726410385d2 0x16fc370889d02d3 0x214c44180ff0d62))) (q (q (w 0x37c4118de7024a 0x211444b83130582 0x5ae2d2830510ee 0x3ec09280df0375) (w 0x7040b583210206 0xe401d80370112 0x13e400a811b004e 0x1b404a88770b8a)) (q (w 0x25c108829d06aa 0x19dc27040158fa2 0x3814279850b0256 0x1f44108801502b6) (w 0x5604c80970b8a 0xb040ad82310111 0x233204bc297131e 0xa3c146892116ae)))) (q (q (q (w 0x2ac44da816f0c5a 0x8d42a883231106 0x84c43b8845112e 0x220c2e5803c8207) (w 0x25c08185a50f4a 0xec01b88591a4e 0x171416280270072 0x5404180b100da)) (q (w 0x26404a80b102ba 0x2b404c8c73015a 0x32cc35b40158b8a 0x143c3c3403b9596) (w 0xe642a9403d90b6 0x11bc47440978b7e 0xf1c03387568207 0x19e18e8af705ea))) (q (q (w 0x46e14082b90c41 0x4ae29489f310e9 0x222c1f383e30876 0x215c27c83990206) (w 0x1064206811b1136 0x40c095415b8986 0x226c42b84f90732 0x130c20c840d0236)) (q (w 0x76c0c08ed88257 0x1f34095855103be 0x130c20c83991116 0x259c0a5412b82b6) (w 0x1e540adc7cd069a 0x11cc24b80c1017e 0x16fc2e580111136 0x2c420d807f00fa))))) (q (q (q (q (w 0x40c43a827f08b2 0x130c42b84f90732 0x115c2df811a82bb 0x13e4095841a8237) (w 0x130c1f3830b0732 0x1e640ae87728257 0x222c08d812b0b8e 0x1cf4494411b8986)) (q (w 0x215c644881d0f9a 0x292095c4c31116 0x20c06080bf02b6 0x349c50b88570022) (w 0x20e0818875045a 0xde01c80371929 0xdc05882611445 0x1f3457b812b0106))) (q (q (w 0x222c42b8c89103a 0x1dcc261810310ea 0x1e642e5889b0602 0xf8c2d285bf0816) (w 0x46c644881d010a 0x40c43a888b10ae 0xde26184f90732 0x6fa01cc4c30ee5)) (q (w 0xda450b82ed0682 0x349c14287ab1406 0x154418086330c82 0x20e04284c30aa6) (w 0x2bdc041818f0255 0x1164044841b0116 0x322440e80370072 0x40c43a87cd0236)))) (q (q (q (w 0x222c42b84f90732 0x9ec56940378986 0xe61448299059e 0x35e412e82550ae5) (w 0x125c05880ad0c6a 0x20e15b81bb06c2 0x16605880590159 0xbc617849d1909)) (q (w 0x1c5c38280790d7a 0xea41cb83d4805f 0x6d435c856f0e12 0x18d4239837d0096) (w 0x48c07180d5092e 0x1f34472847b01a2 0x2072044c8571082 0x5940c3808900ce))) (q (q (w 0x10ec12b854f0b96 0x14cc1fb83e30592 0x14bc1f387cd0732 0x106c2d2879e8113) (w 0x21d477b889f0117 0x130c27c83990206 0x8ac0c740a5806e 0x14bc05284190aa2)) (q (w 0x40c26180370112 0x1542052c4f90732 0x2940458419007e 0x21d477b889f0a5e) (w 0x130c27c83990206 0x130c1f3830b006e 0xb040418772807f 0x1f3424b864311de)))))) (q (q (q (q (q (w 0x1dcc60587948107 0x6342a2801114ae 0x125c041863508e6 0xf8c2e387991e1a) (w 0xf9c103885710ea 0x3c40e852f0112 0x40c2618037007e 0x2ba041c4f90732)) (q (w 0x19402d85731982 0x12941d48501029e 0x16e04a81051882 0xdf2032c13f0139) (w 0x18d422f847300b6 0x16c786849680b7 0xf8c0478795069a 0xf9c10388750f9a))) (q (q (w 0x20741ce88570112 0x9a408184c3001e 0x20c27c841b007e 0xc2c1cc80370a5e) (w 0x26a201bc4c307ce 0x18a40828c410ab2 0x16e41f8796807f 0xac2041c0070125)) (q (w 0x21f4026862b064e 0x27cc4e18899076e 0x2842eb8d1d075e 0x1e4c3c28b4d0cd2) (w 0x13665d87970f1e 0x4071882f0ffd 0xa345a54089864e 0x270c25188a31c66)))) (q (q (q (w 0x1e40ea408b8cd2 0x19a41fd833b0942 0x224017817a811f 0x13468f828d0552) (w 0x1c5d486691386 0x1e5c04783e10d9e 0x1e1421785f7025a 0xbe28187810f1e)) (q (w 0x1d4c17a827f06d5 0x1dfc1a1823f13b2 0xbc03d8b311c7e 0x1e1409687970cd2) (w 0x30bc04488ea805f 0x1e7a026c6691386 0x128c217804d0b5a 0xf6c051808a809b))) (q (q (w 0x1e14217802f009a 0x4b43cb878f0f02 0x3bdc04f81e2805f 0x61c0f3404d8936) (w 0x35cc02988cc8113 0x350447c8125051e 0x14e4da807902de 0x14602880550249)) (q (w 0x26b202acc0d1841 0x22e164852f030e 0x23e08084250771 0x18ba049c39f139d) (w 0x22440a7409583ea 0x11bc02a409d8966 0x28e0ab893080ab 0xc6019803111c9))))) (q (q (q (q (w 0x1292052c32704a1 0x3292057c4a7084a 0x1a8c46488d10f22 0x2c6334852b1422) (w 0xce40dd81ab0431 0x8440bf8148817f 0x2362060c1ad00ba 0x9206ac2df035e)) (q (w 0x13d400c801f0046 0x214406402589fa 0x214407411b800a 0xe046eb412b800a) (w 0x39c4738dd50646 0x16946f08dbc825b 0x203409682a31026 0x4fe7648c92825b))) (q (q (w 0x246c612832b024d 0x11e023818e829f 0x207a0adc35d10d1 0x79a0aec88d1912) (w 0x6400840c18182 0x114400cc023003e 0x8e5fd8018803f 0x195c47f8a2d0031)) (q (w 0x132c011416b897a 0x62011c4bd145a 0x2ff20b7c8ff0a22 0x15d42978097135a) (w 0x220c0b2845b002a 0x379c02982af0eea 0x21141b4832301be 0x207c1a88023112e)))) (q (q (q (w 0x3542978962802b 0x1d841b681bb0bd2 0x25e17d828105be 0x1ed407b805f03d9) (w 0x22e431985e9035e 0xdac1b680970376 0x17e17d828105be 0x244204bc4d909fd)) (q (w 0x35617881b10232 0x3de14a813d0d8d 0x2f656882930179 0x3da09ec19514e5) (w 0x3de45782c50ebe 0x15341c0864103e1 0x14a44e641878aa6 0x63e003824c831b))) (q (q (w 0x398a0d6c21b0d09 0x22dc47280a5065a 0x1b4c2bf817c8383 0x330c56286af0892) (w 0x220c242892508ca 0x216444b828b155e 0x3dc019806282fb 0x2164104817d0a66)) (q (w 0x18e05488e5113a 0xb7c13781af03d9 0x104450582c28153 0x55c2a6854f13aa) (w 0x3de17d852f0592 0x2636a80090d61 0x1ca0bec41118ad 0x17646044073833e)))))))) (q (q (q (q (q (q (w 0x7560e388e4835f 0x255c4b584491aa9 0x37145028d7c83b7 0x31c13881ac83bb) (w 0x1b1c4bd40c79b02 0x33e44380cf0242 0x19fa090c4010451 0x1b820d6c683043e)) (q (w 0x1fc18741df94a2 0x43c008407d80fa 0x5c00e801080ff 0x26f41ea40178042) (w 0x98403681e4803b 0x78e56889a88043 0x1a9a0f8cdf70c09 0x7c20fac3470a2a))) (q (q (w 0x34820f8c3430d3e 0x1042a9421d96d6 0x1062e08181030a 0x1565018a1700a9) (w 0x197a0c0c2c90a99 0x11c2a54185856a 0x16f460286391926 0x116400c40478b02)) (q (w 0x314402a421f88a6 0x6c23784bf177e 0x291424940558c92 0x8ae5f780ea8453) (w 0x8b615282fd0cc9 0xe5a11ac32d0f4d 0x22c00840338066 0x8fe237864d14d6)))) (q (q (q (w 0x2072128c64d14d5 0x351a12ac005010a 0x8a450b84b31396 0x11bc2718c510926) (w 0x227c2778867097a 0x1e52114c01704aa 0xbfa12cc81d0566 0x8a212ec5090a1a)) (q (w 0x3304044422985ba 0x325c2b583bf0022 0x14bc0d9831d05b2 0xe2430c40898ca2) (w 0x226164808884bf 0x1dfa134c4ef0f0d 0x1426085210a1e 0x138c0fd426f810a))) (q (q (w 0x143c13441fb8452 0x9bc174805503f6 0x2b5a02ac22909c6 0xe0c12741fb8bb6) (w 0x120c244867f08c6 0x37c45b82588453 0x93e12a889f065e 0x219c12a8c5b113d)) (q (w 0x29a44c0424f849e 0xc9c246820901fa 0x22c212cc0e71362 0x842134c6510a1e) (w 0x5c1a64211802e 0x6ee00b81ba84e3 0x28fa13dc0171449 0x5c54a427d802e))))) (q (q (q (q (w 0xa4e00b8a48851b 0x262a14ac0171869 0x5c57b42a3802e 0xac600b87aa8553) (w 0x29ba16ec0171d69 0x5c1e142ed802e 0x88e00b822285ff 0x2da10cc0170431)) (q (w 0x5c13640b7802e 0xc1600b896c84db 0x1502185c01713e1 0x5c2f5430f802e) (w 0x9ce00b82728627 0x51a18bc017062d 0x5c0334147802e 0x53600b814c80cf))) (q (q (w 0xe202fc01700bd 0x5c0604039802e 0x5e00b80be8183 0x16405684430b41) (w 0xd44154822f0462 0x16622d829306d6 0x93a010c1950041 0x2e40e740ad8982)) (q (w 0x6741e640b98332 0x192417e8660817f 0x620ccc24f015a 0x143412e822f89f2) (w 0x93c12ec3370463 0x1972149c24f0176 0x2b43248293062a 0xa4e127801b0332)))) (q (q (q (w 0x9bc01284370eb9 0x9be1278029118e 0x9ba154ca1b1035 0x96440a426f815a) (w 0x9663af888510be 0x1e1c51581d10ec9 0x2fc2cc809483a3 0x200c334828b03a2)) (q (w 0x6c46382590ebe 0xaa204ac0bb0c92 0x20f44478865017e 0x9bc17480951112) (w 0x6c0cc80ad00aa 0xc5202ac293049e 0x192400d8cd304ba 0x2fc40640958176))) (q (q (w 0x213c4288821118e 0x15404a88490036 0x1561278199015a 0xee204ac41d16a9) (w 0x173c42f40ad8202 0x217205dc01b10f2 0x183c3af887b017e 0x17dc03080bb058a)) (q (w 0xbdc13487868177 0x1e2a05fc4c1101e 0x173c40982f704d2 0x18405d84c1017e) (w 0x7462c080230bee 0x2fc12cc5cf1025 0x2e6c26080bb15da 0x7444a985f700c2)))))) (q (w 0x1560cc8055049e 0x227a05dc259101d 0x66612a80bf9282 0xebc2eb813d1801) (w 0xa3c019801c827b 0x1c5c3828b4b1606 0x1d89e2 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,2072631),(3,8120885333),(4,982955222011022847953982242820),(5,8560081975006121230376),(7,127008962437172),(8,9798992004),(9,3800484189480675631157),(10,343044673535443025860626957553448293670953),(11,1107989424463314984),(12,14631420108),(13,2040039),(14,170158797759884626283407747939736629035061),(15,132505782591692),(16,6789140436404723310601),(17,16174997717),(18,139103053734094),(20,139102718189623),(22,37936372719621),(23,711635269162033205),(24,37936842579973),(25,11953940565911115702309),(26,1139536064547561660),(27,1031443625975324792),(28,56826302729930747909931030),(29,14942277077604128309252),(30,122609774280788),(31,463925193283657781),(32,72846340952472484526268456),(33,626470203581517605723705606150),(34,8523364137141049639047),(35,626472924403035518565576253481),(36,76473634906643487138431029),(38,1139477233024032821),(39,252569994295951702154946084868),(40,4764893191),(41,2150185503940344133162170247880724),(42,14429388853),(44,1085468677548408977),(45,1135028066806530172),(47,1135039612751085608),(48,16711024712),(49,2810228772745251820112732677555939511558905896),(50,2292174754797981856011013369012230),(51,574474002033391397286987530280),(52,1139529467410128980),(53,139104394600501),(57,463910897015136263),(61,67073900716079),(62,1080944184649654312),(63,968361341193601156),(64,139102515552309),(65,9298122900026224730167),(66,2072759),(67,9076843046387410673871),(68,72544072604082328812576808),(69,1040457422299242536),(70,309518259192499585904208871490),(71,98530959567315437691002903),(72,9150242665829321605160),(73,8449581681490282053765),(74,512539216525023902267001061380),(75,1135028616360984731),(77,18611342124022021085139948329297821762),(78,69521425955105634350522518),(79,139102516093015),(80,68726389661775),(81,8449437548705657290792),(82,68723436593172),(83,3910970979345934680104),(84,8892371076208741384232),(85,1031427681042202664),(86,98530627489893313900109847),(87,47834259382294),(88,2535563674878353806357027938058284),(89,14905446623357811671084),(90,382836208453361669),(91,139104395657268),(92,56628003282952),(93,68916593957216383788294185),(94,982949176607111968172145795076),(95,1135043453592723509),(96,574460400068223070638363279400),(97,56630687752233),(98,594281345004146896826260308020),(99,11419241678046407205862738300465335398678227206148),(100,15905824853),(101,68725584339004),(102,1139536064547561525),(103,247607957162475754192420134933),(105,9298122851647712821288),(106,968374534258720808),(108,508967237408383021),(109,50583239565331),(116,508963386433019926),(117,74357793388417197140197542),(118,262472003489939295253937274900),(119,117107988783156),(120,117107988668468),(121,247725470450524196),(122,29140413759493),(123,8855477612802816245800),(124,1026939476591665204),(129,120960709206212),(131,9298122884633263546420),(132,64986515060305552884154408),(141,2072648),(142,136901613223976),(143,68177841807427),(144,33853944789815585354924076),(147,17614299412917160263215494284173475880),(148,14905532219789083598901),(149,16980279380),(150,76473450412160802588377141),(151,963886880704634934),(152,16980295766),(153,1576327495920828494),(154,8892375579258008961064),(157,117659959279639),(158,55617339773616002473582665),(159,9335137996365947699364),(160,100066162040855),(162,1576320348491202622),(163,104466088394897),(164,8560118009300698333224),(166,8855468597905034608692),(167,2150163224646857262594418966593556),(168,15301697621),(169,14227791944),(170,1182075619436259730287581555019915068943941636),(171,125905154768936),(172,828752501322965044),(173,76170739305850545184874537),(174,76170812957718852141654057),(175,68177841971287),(176,824246153117728854),(177,8560118003803140194344),(180,62129655111721),(181,132505581297823),(183,1004421478455279775),(184,1182079708640785791499204431273287379625066502),(185,1248992834102947482976666025335576338830311465),(187,7382474811),(188,10773132750418941878293),(189,10773348923201055662084),(190,1135039063399112893),(191,95118829191208),(192,8707903660214080274472),(193,90718635196456),(194,1121531562514907176),(195,584377824689692690899568074804),(196,125905692565556),(197,33854018585813373099032620),(198,1044961018638082147),(199,117661972242517),(200,1026915284114505769),(201,55530236723205),(204,136347495358517),(208,56628540227631),(210,558513432124334127),(211,563017030543646797),(212,10847144912193109417990),(213,100617059360808),(214,68727664771117),(215,168798831427561744202300463973239615766572),(216,100616522227752),(217,127005875298344),(218,127004801294376),(219,508963385963290661),(220,1139528365683712054),(221,12685000756),(222,2271892350030365541480353340399682),(223,1035923583015108649),(224,2535563673969962174541594146013188),(225,1116994424627699753),(226,2029367055030205849622),(229,117655261069365),(233,52232104517700),(234,2029380561430907093001),(235,9335137994715539210292),(236,712789),(237,2292174755704934475147263520948230),(238,8449626689443103203413),(239,2150098843603716468584699861729284),(240,2292174759634312409352923934900244),(241,14647012062340917280772),(242,6789194543930004275240),(243,8560118009300832780328),(244,1117024664621449257),(245,139100570247220),(246,8560118009300832550952),(247,132500883095688),(248,6936804496175010545727),(249,117655261069352),(250,51680737927215),(251,14765719759),(252,7181353014),(253,153825908883396691335723375040726011666476),(254,62129319837743),(256,76171219038347235610198157),(258,9187505487084369928276),(259,8892371100950639321293),(260,40135865565191),(261,262474118076930293647676858374),(262,5839167541),(263,1085489565718782012),(264,12483674284),(268,1107986125191168052),(270,51682751242293),(271,14631444625),(273,12819341489),(274,828731058497052773),(276,170161456459282443124023399260534530736148),(277,40878629223165041636819706723983212694),(278,136905372663848),(279,121510666346702),(280,1031446924845834453),(281,56631627276335),(282,562979093499682836),(283,68177841610799),(284,896271856888782856),(285,1112490274037334068),(286,37783101327077308130410554),(287,571997517344341384279232757800),(288,1139542655241158743),(290,277332120254960645426268094510),(292,563001636306935830),(294,117661972242518),(296,8523395679382683246727),(297,1040432681274720431),(298,16980574328),(299,8560320698773867495464),(301,16980090932),(303,46734613487621),(309,11879702568),(310,72846340956985430203900063),(312,12819202207),(313,626470506219318860588716105780),(314,8892267488468435869836),(315,11879686184),(316,9335101965918990434517),(317,132503769120927),(318,103366442344593),(319,11879456808),(320,16174686248),(321,562997787076517929),(323,9335083933376659578932),(326,101166882324639),(330,855787295777161361),(331,12282388532),(332,12550823988),(333,12013690932),(336,279806488881108985259024113708),(337,959376132037197876),(338,136905372803112),(339,3726625152293264719880),(344,16174735412),(345,118211795673247),(346,136904835899432),(347,103916265185332),(348,132506789388328),(349,846777896962129972),(350,16711852215),(351,828760198978109492),(352,846774597487591476),(353,846777896022474804),(356,128108608659496),(362,52289952687329754449362948),(363,8892393607401084764222),(364,8560329705974398378119),(365,68724778934340),(366,1139531664756015249),(367,132506789404712),(368,8389492813),(369,855785096552431766),(371,9076626847213796294806),(372,16913473660),(373,37783101322572059034271799),(374,8523395679932774604932),(375,116556286443604),(376,101717106917416),(377,136901614297140),(378,12416639016),(380,136901614297128),(381,12415565864),(382,16711622696),(383,125906900672564),(384,1117024664621465641),(385,20771662158012111048373215666358403116),(386,101165741252660),(388,4990062091780815136696132941717512),(389,132503500480564),(390,32989308706842),(391,8154397733216635199540),(392,20771479608893504033081705863133478958),(393,1031424931123085364),(394,1080992019110461481),(395,1108011414696673332),(397,999920068454826025),(409,614090199131996715687700930599),(412,12684992564),(413,4612235519709502054408),(415,309517048680115848154072858644),(421,67103352950386161659199511),(423,74357461270451130555687062),(425,1040432129908064296),(429,132503903330344),(431,8389435469),(450,563005483926495240),(455,382851053470777349),(458,30225949719762040749342724),(475,60480052453383),(476,12027664488512367419398),(477,807160482324201356930176049158),(494,34156213165235035145879592),(495,7181492294),(496,15053020595190753755202),(503,103366441558065),(505,62127776325680),(509,68724644716614),(510,828752501322186803),(511,9298118361792853803060),(513,8707908163813706997813),(514,136904768413748),(529,8389271631),(531,277329399876705093782939549700),(535,62128246087753),(537,1031425481684394036),(540,56630687899703),(543,16711622708),(544,12281839688),(554,8892262985418564313228),(565,982961267046061886760135213060),(570,16912449656),(575,828762947891486855),(579,4612194980714175078420),(582,382846104058011670),(593,8389378095),(601,999917878962077846),(603,1085494519158644788),(610,8322211925),(615,52232909922324),(617,539026046698370213314010316848381196312602),(618,62129320009773),(619,8412688192238989238404),(621,846777896961876020),(623,9298267022916855414939),(649,391853303446970375),(655,1139536064412590180),(662,222108194734179),(669,1134975281590337590),(673,1139547610292068540),(676,486444291267928137),(694,55531042119757),(696,62128715857967),(710,32038969437732522105815077),(713,262463237818372264576912883718),(717,959370085729984564),(718,103915861745684),(719,1044962112981942327),(721,67627347927078),(731,13429734148748914294828),(733,13429788191944442740780),(738,138552828133500),(744,1135039063399170220),(749,508963389318815791),(754,13503521126143398363182),(772,459414994439020584),(781,4888650045273899197649841059971124),(812,3911173650675619242025),(824,1080932088410931287),(835,999917329072046230),(843,68726724984891),(853,1751936540138848260),(855,1769950938648330244),(856,1787965337157812228),(858,1751958533056086060),(859,1823994134176776196),(860,1842008532686258180),(861,9335137995816192155860),(862,29140413915141),(863,69217939977452939333476404),(864,3186967),(865,25994340335139282386731012),(866,3350807),(868,3219749),(869,3252517),(871,3350821),(874,3252519),(878,1769972931565568044),(879,1031448572636463213),(880,1783483730447679532),(882,1819512527466643500),(883,1842030525603495980),(886,31133455808768452506075145),(887,14352044320389790793794),(888,14499618272979467206722),(889,14794766178158820032578),(893,309513422898871268334912380982),(895,62129319952422),(899,3318085),(902,3252551),(903,3318087),(905,14942340130748496445506),(907,14610298737421724516418),(908,224307217989731),(910,3318111),(911,33853834064321745236099138),(914,62128782958640),(915,139102651064468),(922,67625804152854),(926,12416639028),(927,4132561611055247695909),(930,3763527634444456624148),(931,549493036447866899),(943,1491011),(955,1080982120351064196),(958,20771337580031890126993015319470374932),(968,56631426015279),(974,1121500773101920308),(975,8389492789),(976,8523224525002509770911),(980,563012081533165641),(982,1121499673590276148),(984,4058747614811174461495),(988,8449568153646620778548),(990,68726255427661),(992,132505581297736),(993,307042076661112988414421516332),(996,1026921880781357108),(999,1080965076309901364),(1011,43985364615209),(1015,855785096552194183),(1019,68723033874452),(1020,1139537163924217958),(1021,84023517546402781887266822),(1023,37783101124387834624802822),(1024,454914145604149284),(1029,105015575674934),(1036,9076798001593164652694),(1043,33854018585804027250196524),(1047,2150098844208105591415721020260358),(1059,37782842991578438863134766),(1065,47831507435527),(1073,123616465476733269268643844),(1080,30239321391111),(1086,563017031214809165),(1100,4612194985665668923458),(1105,8389378110),(1106,37178380090782722382463042),(1108,1117014217918627960),(1111,46733271162933),(1115,32989040254996),(1118,67077793251375),(1120,391853303447068713),(1122,1121514516997619871),(1125,32040039506532928642973762),(1128,8389509214),(1130,60479448473622),(1133,8389509182),(1134,68725315878991),(1135,846777894210412596),(1138,30240126828564),(1141,262470492037476332793191841836),(1145,959370087072161844),(1147,454893802491289620),(1150,62129319952446),(1151,120411020501151),(1152,16711868468),(1156,722987208043732522256977526788),(1160,7932928714642998607924),(1161,414377896304517125),(1162,8389361724),(1163,8389492796),(1170,454892702778163205),(1171,8449437545956878884916),(1173,1022420481855488052),(1174,8389255239),(1177,1117010913141375028),(1179,34088551882790),(1184,8389058613),(1186,8389492828),(1187,54431530385428),(1188,103366375276596),(1192,118209782210612),(1194,1108007568553976006),(1195,43985364631593),(1198,846777347072057396),(1204,116560581263412),(1205,40136872591401),(1207,1026920776303419446),(1208,12348620852),(1209,55615199843205515028537396),(1212,1117015316825890936),(1215,6936804501124021067825),(1216,46732935602212),(1217,130300517498972),(1218,563009333223923732),(1219,1040423327975784488),(1224,1112492474402897972),(1234,104465953169457),(1236,30240126844950),(1241,74659729681894428019818548),(1243,83016819294246),(1246,1787969188669833225),(1247,1108007568553975958),(1248,283753167957860360),(1249,563017031214342189),(1256,88859811120683203371794438),(1258,8560320698774942154901),(1260,40135395975206),(1263,76473007681314534593249333),(1265,32039928803546089866297350),(1267,8560320691626237272116),(1270,67077793439838),(1271,136905708183736),(1273,508963389319077961),(1275,1040450275608510671),(1277,1108005919353659590),(1278,2150098843603716459575852614696964),(1279,8389304402),(1280,9664012297),(1283,463901001410486280),(1285,1080994216388567092),(1288,33551491928950896100589612),(1289,8389304380),(1290,8389304379),(1292,495452588557656105),(1293,16711868599),(1295,62129320009766),(1296,7584145475),(1297,62129655570480),(1300,132506051084495),(1309,37782842978072038698663998),(1312,3136257275543219937285),(1315,37480722248663321169739820),(1317,8117526740523471757348),(1318,68724778934280),(1321,8560329633398039961622),(1322,463918595878494230),(1323,9076843046387410083975),(1324,1044962114592759863),(1331,8892371100950437871782),(1333,74357461301979076927676551),(1337,495452589698654246),(1342,60480052568102),(1347,1139528367697477686),(1348,8191183131675536384150),(1349,68723168157741),(1353,12684599381),(1363,2535581006945192283979031268245550),(1367,1135032458745126981),(1372,563012082606710825),(1374,40134926057492),(1378,32039670540121858879045636),(1381,1824004582758588422),(1386,508963389520142377),(1389,7584178224),(1390,391853303446970388),(1393,6308716599),(1395,50583642480660),(1397,4161200147),(1404,391851654649405462),(1407,6107619350),(1409,8389042212),(1410,62129320009798),(1411,3691388975),(1412,454910296977907753),(1415,508963388580618281),(1416,7181492262),(1419,7584178256),(1420,5839044627),(1421,68725852823612),(1422,138553766846531),(1423,16912310332),(1424,68727060865084),(1427,8389484629),(1428,8389361723),(1429,68727060791341),(1430,68727060865116),(1431,9150553421901131186296),(1432,8187682863),(1435,307042983687519092713074475045),(1438,4132548085960566751276),(1439,33853833906678163944341542),(1441,4899495977),(1442,7181475876),(1444,9298127387684947132540),(1445,8389042226),(1446,56630687899667),(1448,56631425687559),(1449,59380540940324),(1452,68726255165481),(1465,68727060684848),(1468,139104395952301),(1472,55528558764037),(1473,30240126918697),(1476,121510330744904),(1478,136905372770487),(1481,7181475908),(1484,1787965339506745350),(1487,12684599388),(1488,50583642480708),(1489,986407079945830559),(1490,463910897484898340),(1491,34088820334614),(1492,563012082942648386),(1493,132503903371409),(1495,132505916866705),(1496,954846144130785364),(1498,495452590436966473),(1500,1139543212379906212),(1502,68916815471344631917691028),(1506,70126220933327874010955926),(1510,47832446959624),(1513,1035949974583156935),(1515,508966138433806377),(1522,98531217821736868141146180),(1523,56630687965263),(1524,13503566162689428013134),(1525,17614360195764928077450771906454241284),(1528,1112515566226948150),(1533,132505648406733),(1537,1139547610292068500),(1538,1139548160853319900),(1543,508963389319012425),(1552,9076770979996407218326),(1554,55531511914569),(1558,62128715882575),(1559,2150168177918503742550628840783876),(1565,68726255427657),(1567,54432000286740),(1568,47834259308599),(1569,5839020087),(1570,5704802357),(1571,696387),(1574,67077793480751),(1575,548905),(1576,990910679573217413),(1577,47833655304213),(1579,1135039063399170237),(1580,8389156914),(1581,8389304373),(1583,7248584771),(1584,132506051117201),(1587,5839020054),(1592,382851053202341893),(1595,1108005919353659542),(1596,8389361717),(1599,1024021),(1603,12349472831),(1604,463918595274367017),(1606,9076798002144061571207),(1608,103912238358629),(1609,9335137996365948010660),(1617,68723168157716),(1619,495452588758982663),(1620,56629546967087),(1621,68727060881470),(1623,138553432137852),(1625,50583239294995),(1629,16106971203),(1635,8523251547150365376678),(1637,68726255534125),(1638,47833453936695),(1640,262470492037476332793527459884),(1641,136905708339413),(1642,139102651064516),(1645,47832447107091),(1648,4612235519709502054470),(1650,51682885484599),(1654,563017029335531597),(1655,463918596079820822),(1661,122059750350908),(1668,20771479616321144268780476713712910342),(1672,14610330271413866733609),(1673,999917878961823879),(1674,999917878961578119),(1675,1040450275608092819),(1677,60477300727830),(1678,68727060881502),(1680,46733271195701),(1684,131956831281231),(1686,14905212431228647825414),(1691,262460819745340580137078677510),(1693,495452587550883862),(1694,56628540252207),(1698,7382458423),(1701,62129789599789),(1702,67077793480783),(1706,262470492295739760873408970758),(1709,68727664902229),(1714,47832917008437),(1717,68726725271643),(1720,29140346839060),(1728,40135395975204),(1729,32039854998555396720361538),(1731,1842020080779714564),(1739,13429788191944442880044),(1740,47832446869511),(1745,454910297112125460),(1747,508963389520404553),(1748,119688268305299409180672066),(1751,279807395833728110513388732462),(1760,990910129817387167),(1763,563005484866117705),(1765,56630956449865),(1767,46730720731144),(1768,454917444138770437),(1769,463926292795170823),(1771,46733808074805),(1779,29140078370836),(1780,1031444175731146949),(1783,1085497268072390852),(1789,7010591510957521100935),(1790,8388993063),(1791,9150517410147079471224),(1803,56631627382820),(1804,62129655373872),(1808,418881500093194260),(1810,46734143463446),(1812,139104932765880),(1815,1135026966891733116),(1816,1842018981268070406),(1817,3910993502292410744876),(1821,328801810091524116),(1823,67077793103919),(1830,62129655119919),(1839,62129319927895),(1841,262473513614020486333089488900),(1854,46733808082964),(1866,508967238280781897),(1870,508967235126427693),(1883,1819512527668027438),(1885,727939572700690847966047551493),(1886,932349587141869713),(1894,8117540232081034633289),(1904,9150125549145909813289),(1919,463918595274473513),(1921,1044961022799544429),(1922,8523251547150365376647),(1924,508963389050380329),(1932,1842008535035191302),(1935,1044961022799651021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696131 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ac0ff85ed00cd 0xb2432781b301d6 0x4f444540678a5e 0x15442b887500ce) (w 0xbd444d8255113e 0xb941448b4a81d7 0xbd412a889f06a2 0x222c0d9864f0f2a)) (q (w 0x207407588811b4e 0x215c43a889b0332 0x37c55e40eb80aa 0x361c0b68b028333) (w 0x13a427883e10332 0x15443a842f02db 0x227c44d88411126 0x3ae42b80eb04aa))) (q (q (w 0xd220ccc255113d 0x30bc07188b7014a 0x1bcc37c84a31146 0x746250812481c7) (w 0x66433480eb0d05 0x98c0cb89d881d7 0x3ac197819883ff 0x228c2518e3281d7)) (q (w 0x14bc0c0424f8a06 0x2faa12cc5a50303 0x2af417a425d8e8e 0x37c3b9828500b2) (w 0x2fc40e885701d6 0x2d6444040bf84aa 0x31845d78979006e 0xd6c6ff88a90ee6)))) (q (q (q (w 0x3ec0758255113e 0x2fc082881d06a2 0x21d201bc05510ea 0xdc43380bf83b2) (w 0x234201bc79500aa 0x177c05340eb848a 0x5d429b86010c0e 0x91613b821082eb)) (q (w 0x1534134c2770ba1 0x1f0c0b4426f8292 0xa4e62d885a82d3 0x154098894110ed) (w 0x204415e82928553 0x15409888770552 0xbf47144293806e 0x203476688148553))) (q (q (w 0x130c27d801b0102 0xba414984c50256 0x1440d4081806e 0x20601b82e90102) (w 0x199415a82251025 0xbf400d88150986 0xc760ec880e8633 0x5ba18cc9410632)) (q (w 0x87c292852709f2 0x76440784c311fe 0x1e4092813b0eba 0x37c02a88b7101a) (w 0x87e19780370526 0xd0c1b5827f0ee1 0xc6440d8d6505fa 0xa4c01b8081043e))))) (q (q (q (q (w 0x9e40fb89de8103 0x130c66982f9062a 0xba409584fb1c52 0x7de325801b098a) (w 0x4f410fc1d910bd 0x54c17b82bd0036 0xdc14981f7057a 0xaf40ec886482a7)) (q (w 0xdc149808102a6 0x54e09888768103 0x44e08681130021 0xa041498c871ac9) (w 0x7de01b82fd0102 0x203a13ccb8d0409 0x8b4261827903ee 0x7de040803700aa))) (q (q (w 0x7de0fb820d0525 0x83660286391925 0x2052023cb79008d 0x20401b801b00d6) (w 0x13ec02380cc85ef 0xbdc6448a870986 0xa4c040803700aa 0x250440a404783ee)) (q (w 0x6c149804702ba 0x62023c1f7006e 0x2fec47f816f1452 0xc74066c77f0986) (w 0x7dc04080471912 0xdc03080370526 0x203a023c0810bee 0x5be26282e91c52)))) (q (q (q (w 0x7de01b82bd008d 0x20401b81d904f1 0x7dc02a8293008e 0x11e26b8010806f) (w 0x1d7c370820b03c5 0x16a44654055858a 0x2c1c26887251c9a 0xc9402a81a503ea)) (q (w 0x86c01b82c50ebe 0xc9c03d80548103 0x249410d80810cd2 0xa2c3a28209055a) (w 0x14ac337846a80ab 0x180c52388eb124a 0xf7413384490896 0x1b8465382c50ebe))) (q (q (w 0xa2c0d086b50dd2 0x2e644a085d71a8a 0x684162875f0dc2 0x175c6a28ca70516) (w 0x20610b8e9c80f7 0x21b4408806710d5 0x1c402883d683c7 0x45e08b835280e3)) (q (w 0x19e03382f50111 0xcd419e8271028d 0x1af40aa408984fa 0x22dc47280fd0202) (w 0x37c6f3828b11ee 0x1b0c0a180da828f 0x1c42b8825f105e 0x37c09281471bce)))))) (q (q (q (q (q (w 0x375a038cc4f00f2 0x270206dc0df1cfa 0x13a41818e3304c6 0x250463c879f014a) (w 0x270c62780df1572 0x55603c86690676 0x7d613189c11c7d 0x255a0fbc7f91119)) (q (w 0x31e210bc3ab0892 0x3384668416d82da 0x1cd460784671386 0x4146b2803f1882) (w 0x19345f8421b875e 0x37045d1822e84f3 0x22344fb822f8f2e 0x9f623784bd0052))) (q (q (w 0x11ec04280690eb9 0x143c1764069897a 0x48c0ba88e48527 0xf4416783d7068a) (w 0x255444180fb0752 0x345c287823f137e 0xa4446864d0f2e 0x14ea091c4bd0516)) (q (w 0x9f20bac47b00d2 0x48e0ba8123088e 0x39c0278055115d 0x1724138404f8256) (w 0x13c01880da80ab 0x32bc03140318256 0xc444688690c9a 0x3c7c04380188063)))) (q (q (q (w 0x13e29782c90092 0x18e042896f01b5 0x143429184e3029d 0x1242e38019083a) (w 0x14bc164804f0806 0x214073881500c6 0x1e5a024c2790256 0x124446881f022e)) (q (w 0x2092018c1230062 0x311442282c500d2 0xc60a980310ebe 0x1260fc8005112d) (w 0xa625e802900d1 0x4ac2468c4f028d 0x1dfc044875c809f 0x13c04281c300c7))) (q (q (w 0x4c401b86550052 0x3082014c0490062 0x4944b580fb0752 0x1c9c66a80d10702) (w 0x13e3268079097a 0x38bc4ab83a913f5 0x9f429d4087888e 0x1dd423d84bd010e)) (q (w 0x22644688770c9a 0x255c038842501d9 0x39c06d8383189e 0x45e0b488ea80e3) (w 0x87408b84e715cd 0xe0c038844901da 0x313c0738de701b6 0x56c434853300e3))))) (q (q (q (q (w 0xa402480310112 0x2cc439288ca8053 0x28ec11e8e3311a2 0x31e405285ad09d2) (w 0xc633480df0f3e 0x2264a086691386 0xb2414487770455 0x6cc62c808b0a5e)) (q (w 0x1d7c4188b1d0ca2 0x78a044c67b0112 0x22441489411752 0x45e62288248113) (w 0x45c091c9410061 0xa404486691386 0x4c605281de8113 0x22601481550111))) (q (q (w 0x2240a3c5950f3d 0x229447e40298052 0x8dc0d284490896 0x6dc157408983fa) (w 0x20406f81699ae2 0x4ae0958868836f 0x77e6908e63055d 0x5dc093844907b9)) (q (w 0xe241c381df0286 0x1ec0ba812b01b6 0x37c01b80890bae 0x32ec0a985d7036e) (w 0x2040b440db8052 0x270c03d80308103 0xa406d8cbb0cd2 0xecc0cf85628063)))) (q (q (q (w 0x14c038812a80f7 0x54c6278de702ea 0x2062eb808080e3 0x1c6627865900e1) (w 0x14ec0a987270255 0x196403880d101ce 0x5540188029189e 0x1e7c02440298062)) (q (w 0x1dd2014c0290b2a 0xa741558323052a 0xbd41a88cc70512 0x7dc3a2881f0366) (w 0xa4026802f0936 0x189c0d24031806e 0x1c601b82ab0b26 0x36e36a8ebb0d61))) (q (q (w 0x50c09b832509a5 0xdc08f815f00e2 0x214c09280ff01b6 0x10bc018807915ba) (w 0xc601b8029023e 0x69435181771c65 0x20431586230556 0xc421c85d713e6)) (q (w 0xc601b802902be 0x38c00e89bd03a1 0xaac2d6828f0e2e 0x1c48a89171642) (w 0x93c1978037085e 0x294418801d8fee 0x9ac12240718e8a 0xd441728363053a))))))) (q (q (q (q (q (q (w 0x29400e408185ea 0x1d7c0338b1c803b 0x1d1433d8071003a 0x1c60178036803b) (w 0x193c0d983230101 0x744428817163e 0x763a2867b00e2 0x51c10b8c4f02d9)) (q (w 0x319c10d401d803a 0x1c61d783df020a 0x32ac3fb8ca91c65 0xebc1ef80e3814a) (w 0xa4018801d00e2 0x21440d401d81be 0xacc3c94029800a 0x316c4a088651036))) (q (q (w 0x228c0c588da8063 0xc444e40719c66 0x49e00e80318052 0xd44040859d198d) (w 0x193c17a81b30f26 0x37c44487451036 0x4de00e812710e6 0x141425083fb0e2d)) (q (w 0x36c370824f0946 0x29411a812501fe 0x22744a0807910a6 0x20f444780370482) (w 0x49c439813701be 0xc443940ff803a 0x32a446d4031803a 0xfec3fb8a1111d6)))) (q (q (q (w 0x2941d780a11b96 0x90444e812781be 0x74447883d0062 0x1e5a00ec03701fe) (w 0x17dc03581f302d6 0x223207fc01d0063 0x1b411c413780d6 0x654441800b178a)) (q (w 0xb3c49b804101f6 0x5941b4834304e2 0x22bc4c0850f0646 0xa04035812b0f2e) (w 0x3fc09b82df0516 0x1d72005c01d02a6 0x10625e84fb175e 0x138c35d896f0911))) (q (q (w 0x10440780e7025a 0x2c408881f102a 0x1904022400b803a 0x4d40f3810905b2) (w 0x6cc16f828105ea 0x3fe042888c808b 0x2c07f80450039 0x81c00c400b82a6)) (q (w 0x426304881e8033 0xbd409ac0590ee9 0x13408481558502 0x2e01b800b003a) (w 0x7407f81371029 0x6541d48a668213 0x5941c081cd12d6 0x1e42de8bb91bde))))) (q (q (q (q (w 0x1ac04280ba826f 0x4240a9804f026e 0x21a2027c00b003a 0x9ec0b58323115e) (w 0x19540e1881f0f2e 0x8c00e40bb806e 0x105404b410990ee 0xd4402d86210296)) (q (w 0x1e5c22d82850a1e 0x21a424680fb0eea 0x21dc05d85750212 0x8c0ad4097803a) (w 0x13c43b888d012e 0x207a027c00b003a 0xa1400a40979182 0x126c2e287750f2e))) (q (q (w 0xdc24d81f7058a 0x2c026801d012e 0x73a005c037009e 0x563348b311bfa) (w 0x13600e85f70395 0x13e3fb80a500e1 0x1404197820f0eb9 0x205c06f804f0946)) (q (w 0x2c00e85f71282 0x13e06f804e80e3 0x6cc0f381651605 0xbd402c876b05be) (w 0x7400580710502 0x1e400a804e80b3 0x2c02c81471282 0x4fa005c01d0bee)))) (q (q (q (w 0x9b41b640158572 0x220c19182b906d2 0x1e5c4348013115e 0xa042aa806b0062) (w 0x9420e814e8027 0x4ac073812d09c6 0x74042875f0082 0x1060aa881e8063)) (q (w 0x12400e80130062 0x7a009c04d0016 0x35ac2d282d708ae 0x1c742f08507098e) (w 0x38cc37288db1146 0x2d2a00fc1f90cd2 0x178c46d87910c56 0xa043fb80a5003e))) (q (q (w 0x2c00e80df1282 0x27c02040138026 0x1c09380370256 0xdc21c83af07be) (w 0xc60dc881e803f 0x29412187f71a6d 0x47c6298bb50ac2 0x7c00683771886)) (q (w 0x7400983af07be 0x1962006c0370016 0x3602009c19d1622 0x51200fc1671ae2) (w 0x38cc38e81cf0ab6 0xeb41928eb7167a 0x2e400f83b3105e 0x313c00981f900f2)))))) (q (q (q (q (q (w 0xaac3158b508083 0xec019404d905e 0x1c1c6c08073005a 0xc9475b8143167a) (w 0x1e4092801f009a 0x25ac4ab83f9189e 0x4c0fc80b900a6 0x1046278079003e)) (q (w 0x34005801d0bee 0x17dc0de401381be 0x2f9c6278eff07f2 0x4c1d783df12ae) (w 0x2e00e800b001a 0x1944088829f05cd 0x401587fa801b 0xabc155817b051e))) (q (q (w 0x214441401381be 0xc08580f4803b 0x7e022880c8007 0x46a00ec01d1025) (w 0x2c42c402b8016 0x7545e6402b8056 0x4aa020c1051352 0x1160a98007013e)) (q (w 0x48a026c0a5067d 0xac00588210fee 0x1b043678012809f 0x4e2db873b0e82) (w 0x2504425801f109d 0x2c015804f10aa 0x24b41dc401f81be 0x3d438782cb0ac6)))) (q (q (q (w 0x6840e081290002 0xc0bd40018516 0x1c4415686c90d8a 0x1e441dc862b0e16) (w 0x38c026892d00a2 0x169c65587f70002 0x651085d71132 0x1d7c08b82b30f01)) (q (w 0x13c405880128007 0x328c48a891709d2 0xc05287f7065e 0x2122000c00103e6) (w 0x37c00040038f82 0x6015800b003e 0x19c0408c911099 0xbc4c3880d0c9e))) (q (q (w 0x1d142fb8037109e 0x7e220880c8027 0x2c06f80130e8a 0x972009c0010056) (w 0x34f4545834501ea 0x310c6b28105007e 0x2422017c6690516 0x1e44250862b01ea)) (q (w 0x1b2c78c86e701c6 0x169c38b83e10ffe 0x32ec44c887d076e 0x397c2eb8d1d1386) (w 0x28433485f71956 0xbc00f4037805e 0x2c0008013006e 0x600588510056))))) (q (q (q (q (w 0x1e1415988b71019 0xac42580df065e 0x71c2c640138016 0x1774283402f8262) (w 0x228c46d871d099e 0x3b201bce330dca 0x177c5b988d110fa 0x19a400f803704c6)) (q (w 0x2943fb882110a2 0x2e0c0178980806f 0xdc07387f7016a 0x2144410884901ce) (w 0xac000800b0026 0x1adc03a80da8027 0x1b8465587190e8e 0x29402686e50dce))) (q (q (w 0xbe33489c310a6 0x22f4282887d1b05 0x93c01784a30bbe 0x121c33489c3014a) (w 0x141461688dc805f 0x37c020801e806f 0xfe00580010026 0x20844288041005d)) (q (w 0x4009803f01be 0x42000c00b0056 0x52402e83ff02b2 0xae414089e703ce) (w 0x2e00082fb02ae 0x45418783ff0d7d 0x111c04e8dc10eea 0x12f41098d4b04e2)))) (q (q (q (w 0x16ea009c0010a1e 0x99c1ee8a230896 0x1b7435a86eb0e76 0x35143cb80890026) (w 0x211429985550bae 0x21dc17d8859112e 0x4e000800b113a 0x9bc4798a570021)) (q (w 0x22c12b841118ae 0x193429782c90302 0xae00082fb02ae 0x207c32880170155) (w 0x2c015888d0026 0x21da005c00110ee 0xea434340138046 0x3c2450c80fb0a02))) (q (q (w 0xbe44e85d701d2 0x12f44fb8087045d 0x223432688590eea 0x21dc2378013005e) (w 0x1ee45a4400b8016 0x194414b83170e7a 0x443b800b103e 0x31841878baa8017)) (q (w 0x14043ba801388b6 0x12dc3cb8a5304e2 0x34c42c815d0aea 0x41c39e881f020a) (w 0xbe000800b0936 0x85c289889700c9 0x1cf440f80d315ba 0x2164000849b020e)))))))) (q (q (q (q (q (q (q (w 0x2e005802f113a 0x3bc008402f800a 0xbc406a80a30f72 0x1a201fc001052e) (w 0x2a017c00b005e 0x11d4005c02f008a 0x1060788092805f 0x832026c64d069d)) (q (w 0x13e00081570572 0x150a005c00b0331 0x46018e29056e 0x612005c02f0016) (w 0x62017c001023a 0xbaa00cc5110a16 0x14e162875f0bae 0xb240c0817d0a9d))) (q (q (w 0x40ab800b0cf6 0x79413581ba80b3 0x323468a8d131322 0x65c05940658002) (w 0xafa033c2d3059e 0xff2034c29b01de 0x6545e682d101a2 0xa040a481e700da)) (q (w 0xbec08281570572 0xfec04d406b8002 0x12cc151823a80e3 0x1ce00084bd137e) (w 0x44020c0010081 0x143c0328073021e 0x11bc01184bd0f26 0x40ab82fb03e6)))) (q (q (q (w 0x21e03588548103 0xe600080390575 0x10e448b82591111 0xc8c00081570016) (w 0x1ac17d87710072 0x55c0408105010e 0xa64108406b8002 0xd8c15d826b04ee)) (q (w 0x2dcc6688b1b0646 0x16bc36e86eb04ce 0xd0c162875f1132 0x19a443e8347068a) (w 0xe2040c00105f6 0x1db42af83230596 0xbec0408599163e 0x19ec65585d71a3a))) (q (q (w 0x21e000800b02ae 0x143c032807f00e5 0x11bc25e80410f1a 0x417d815710da) (w 0x31346a6884680e7 0x21bc2d28945122e 0x21c039802b0302 0xb143af867b0cd2)) (q (w 0x40ab85f70016 0xd0c134836280e7 0x167c02c82570822 0x213c29782c90302) (w 0x19ec42882fb00a6 0x1cc00585f702ae 0xb2452c407f8002 0x1e3c3c682eb010f))))) (q (q (q (q (w 0xc12044c2c50ebe 0x21c000876b05f6 0xbec1918038810f 0x21c1758b1f0eda) (w 0x19ec03f84390112 0x4140ab82c50ebe 0xe6000800b00e6 0x80c11382fb0181)) (q (w 0x10442cd85d1018a 0xb240c0805904ae 0x55c005867b0a5e 0x1aa02cc0010bee) (w 0x403440398072 0x2c6405783ba80d3 0x1c34358846919b6 0x1ae08282c50ebe))) (q (q (w 0x11ec42a80031095 0x2c4410a8b3e80e7 0x6745d28a070172 0x8c436407f80f2) (w 0x33ea043c07300fe 0x64044cbab0646 0x1d9c3c4845b04e2 0x425b800b0046)) (q (w 0x1fc4444087810e 0x10414987928117 0x21c439808b097a 0x18ac4db407380e6) (w 0x21e1a1855f013a 0x1b74168870b0159 0x157c2d7892d0c56 0xd141a388990ac6)))) (q (q (q (w 0x21b40ce8cab0bae 0x22e162875f10de 0x32ac2eb850f010d 0x12f44278785033a) (w 0x21e00580730116 0x12f43c280410525 0x21e01c80871096 0x59444c818d0abd)) (q (w 0x6745d285d71622 0x12ca045c2c50ebe 0x49428780fb17a6 0x1e425e8c7f0f1a) (w 0x21b400580730116 0x2c2fb83010116 0x24e01c8073010e 0x12f44df8c770461))) (q (q (w 0x31fc09280fb012f 0x2c03c864d0137 0x31c01687e6813f 0x132419485f90bf6) (w 0x228c51d8b1b1ad6 0x7d4162875f11b6 0x403c86690676 0x37a436f8944805b)) (q (w 0x73426384e902ca 0xd141658ebd154e 0x3ec07e802d0686 0x1d9c3c48c7f024a) (w 0x24c297809f10de 0x19a452681f50676 0x2c03c82c50ebe 0x1ce01c8073010e)))))) (q (q (q (q (q (w 0x2e22043cc7f1799 0x28040f78c610132 0x1e1400c808700da 0x30c0058855109e) (w 0xb82049c00b0506 0x113458b40998b5a 0x1ac39180990e2e 0x1d7c043806f00ea)) (q (w 0xdc0828aff058a 0xe4141800b0126 0x19a01cc00b00e6 0xb143af871319a2) (w 0x1ce2ff87e680cf 0x24e40880231035 0x444f6850100c9 0xbec0158069102a))) (q (q (w 0x55c33d80930bee 0x12f4020846f0cd2 0x401c800b1022 0x279c02e80108057) (w 0xa04034814903ce 0x40ab82b905f6 0xedc6968a7280bb 0x32ac2eb87131952)) (q (w 0x16440a8dcb075e 0x17440d842f0132 0x203400588170ebe 0x2042015c0390056) (w 0x2ca471940598046 0x226446585af09d2 0x19a465585d713da 0x9e404d405d8132)))) (q (q (q (w 0x16440d81f500ba 0x19a44068079149a 0x205c3af800b1022 0x1c202cc02b0072) (w 0x1e452683af1b96 0x202c009875c80cb 0x19440a84b70032 0x205c3af847b0a66)) (q (w 0x17dc005880d0efe 0x14a478140138002 0x27cc18083811132 0x662aa8eff0bae) (w 0x27444ec803300e5 0x1a5c63f88530352 0x2a9c36c87010652 0x26410b87130dde))) (q (q (w 0x1c603c866903ea 0x1ce59481ad1c65 0x1c428184e91146 0x14cc33481f50032) (w 0x1e440b875f08f6 0xe4009881b101a 0x4e005802b00b2 0x1fba00cc47f0f09)) (q (w 0xbc40f381630446 0x37ea015c0010362 0x21cc65587890686 0xac15c800f10da) (w 0x1a400881b10156 0xfc14b87b902ae 0xfe000800b05e2 0x1e3202cc47f0f25))))) (q (q (q (q (w 0xfc02c813d08fe 0x2c00781b10032 0x1a4008802b0572 0x2ac14b82f10f72) (w 0x53200cc00102ae 0xae42580010082 0xaa01fc5f70881 0xae01f884b097a)) (q (w 0x10408881190021 0x10632884bd012e 0x17202cc0010561 0x21b44398a4d0172) (w 0x1e462780590082 0x3c00581f90056 0x401c80130032 0x6ec0898a888057))) (q (q (w 0x1ee4390844d03e2 0x1cf437885010f0a 0x214472f8cab1a3a 0xdc04c8821109e) (w 0xfc42a8297001e 0x4009802b0016 0x22244478064807f 0x3c23d853300b2)) (q (w 0x1060008b430016 0x13a45948b2b049d 0x1cf409e888500e2 0x11ec00780411686) (w 0x64015803f0a66 0x400580130072 0x47415a86648017 0x2a009c0010016)))) (q (q (q (w 0x1d9a00cc0011202 0x2c21f8789060a 0x4a00cc0190002 0x25c2009c00b0986) (w 0x640058c89087e 0x1daa009c0010026 0x4c21f878d060a 0x4e000800b0036)) (q (w 0x10fc3bf83050eb9 0x4e000800b0026 0x2c179864b13dd 0x61a005c0010026) (w 0x278a009c0011306 0x21c44f140199c62 0xe626281528057 0xafa01fc0010575))) (q (q (w 0x421f40418002 0x196000873c80bb 0xb02034c0010671 0x416140718002) (w 0x25e00080ee8127 0xa6a04dc00101e1 0x414b409f8002 0x2b60008188814b)) (q (w 0x1eb2057c00104b5 0x40dd40b38002 0x2ee0008404816b 0x249a060c00111bd) (w 0x449540c58002 0x3560008932818f 0x3e206dc0011291 0x44ae40df8002))))))) (q (q (q (q (q (q (w 0x39e000896881c7 0x1f22077c0010f39 0x44b840f18002 0x3e600087ce81eb) (w 0x25ca084c00109b5 0x44c8410b8002 0x44600089b2821f 0x2402089c0011415)) (q (w 0x447941178002 0x48e00082fe823b 0x3a093c00103d5 0x410c400f8002) (w 0x4b6000861a8253 0x2da098c0011221 0x408340b78002 0x4de00084b6820f))) (q (q (w 0x254209fc0010865 0x417941458002 0x5260008304828f 0x75a0a7c0010615) (w 0x418741558002 0x56e000831282b3 0x55a0aec00104e5 0x414341578002)) (q (w 0x59e00082fa82c7 0x60a0b4c001062d 0x40bf416d8002 0x34e00080d282eb) (w 0x28a055c0010155 0x40a640a38002 0x17e000805e829b 0x5a0bbc00102f1)))) (q (q (q (w 0x407b40178002 0x600080ce81ef 0x1df2067ce210905 0xb4c31682910002) (w 0x6b41144179859a 0x1e452680e109de 0x94228815c82f7 0xae40ab804f002a)) (q (w 0x19a45cf8012802b 0x13e67680ec8027 0xbe17e8111005d 0x57615c81570016) (w 0x2c0b3814f0f0d 0x59c0a7879682fb 0x236c2cb8a3a82ff 0x60e0b3814e8303))) (q (q (w 0x55c009c4ef0025 0x540bf817d0572 0x5fe002879682fb 0x261424481ad0241) (w 0x2162090c0e109de 0x31820c3c00500fe 0x56622d8bab02b2 0x223409b82710eea)) (q (w 0x61c0bf850f000a 0x1fc424418782fa 0x18b402741898016 0xb4c16685e10002) (w 0x2c4433488db1146 0xd1c090404f833a 0x6240278121868a 0x5f424d875f0a66))))) (q (q (q (q (w 0x222027c1870cd2 0x1e1c138876508b6 0x126c42f8137007a 0xf602781870016) (w 0x22600580c90259 0x6471884eb01d9 0x66c0cb85e50e96 0x2c1c10a81788033)) (q (w 0x228c00c81cf039a 0x6603c8a4d11b6 0x293407084ef0055 0xae427888500f2) (w 0x48446d85d50111 0x13c01e802b0cd2 0xae299817d030e 0x6646d85970031))) (q (q (w 0x2c00280830499 0x59c0a78794807b 0x21d2044c15d009f 0x53c3c440c99dc2) (w 0x32402e80611912 0x226015803d0112 0x48600580bf05dd 0x48400d81d910d9)) (q (w 0xf4005808905de 0x2754038402b8056 0xf600586330c6e 0x30fc4968d290ab9) (w 0x384277820913c6 0x227444780f71112 0x2260058865000a 0x13ac27288cb01d5)))) (q (q (q (w 0x6b4070822881d7 0x293400c834701d6 0x22403c807f0033 0x2154002889d0cd2) (w 0x2194447875f0a66 0x22624d800b0056 0x6140ab82b50221 0x222442a805d1912)) (q (w 0x2194003889b0036 0xac04488730016 0x54009881e8057 0x2c40781570572) (w 0x1d72009c02b1036 0x2b43bf82711756 0x2c40f8155015e 0x7a00ac02b1036))) (q (q (w 0x4c00a866902f6 0x2c407875f0a66 0x53c3bf40138056 0x4c097881d00ba) (w 0x4e015881b0016 0x109431480cf1195 0x3c2450c855f099e 0x67407480010bae)) (q (w 0x138c0b182dc8003 0x2bc24284830702 0x38646a58d96802b 0x1cec68884490bba) (w 0x1aac358830d1aaa 0xe240a1813909ce 0x3422015c4850906 0x384277898510e2)))))) (q (q (q (q (q (w 0x2b61a280898622 0x18b4232838917d5 0x13bc4ff84891656 0x36606c81ae819f) (w 0x1cc43578e31071d 0x109446585070e52 0x188c312866f0aba 0x1a8c57588fd0202)) (q (w 0x1212074c5d71a36 0x157416580e11c76 0x175c31186250b46 0x3b422480d88223) (w 0x133c0f084ed01b3 0x216408889ed01c2 0x3a41a385d71a8a 0x112c1ee41218092))) (q (q (w 0x38426780d8825b 0x46c08889ed025a 0x4ac07483470242 0x35143af85330092) (w 0x126c009800b0bae 0x55c430808081b3 0x2c65585d711a2 0x2b2c06740e98026)) (q (w 0x2dca067c6e5194e 0x3b4191811192fe 0x22640b380e11426 0x175c334887d11a2) (w 0x1d7c06c80e9164e 0x31a06cc0130936 0x31e06581dd0646 0xc42074c8851475)))) (q (q (q (w 0xd142ee8cd10662 0x108c1ee4121868e 0xd1c09088d11196 0x1ea406380e9068a) (w 0x213c0028167111a 0x2c06c885f110a 0x55c24d80130ebe 0x3a613f877281b3)) (q (w 0x17dc00580f701b1 0x1444640d98026 0x14cc09580490002 0x126c009875f0016) (w 0x46c42c412181b2 0x4b622483f28237 0x4de13282630dc9 0x76a0a1c0fd1b9d))) (q (q (w 0x117c23184bb0752 0x21c4092802b01f6 0x5fc287814301c2 0x1d7c299804900f2) (w 0x4ac32680d90936 0x4c090811b0016 0x4861a58d3a8057 0x5560ce8b110001)) (q (w 0x236c45185dd01d9 0x1224520839482bb 0x21c40ae81639966 0x221407084ef0132) (w 0x2c299884902aa 0x364015849b0ebe 0x22c42f41798026 0x17dc32a83010016))))) (q (q (q (q (w 0x1e40a1802c8117 0x7d452680ad005b 0x1ea40aa8079110a 0x1d7c29981790116) (w 0xac00986690936 0x2640ae408b81b2 0x2124428849b01c2 0x4c3af802b0016)) (q (w 0x2644388162815b 0x212405680e109de 0x364015800b0a66 0x17ec18440ad8026) (w 0x6042ea8d6b0bf2 0x19a419d88db1146 0x17fc0198be48287 0x27640e687070e1e))) (q (q (w 0x19fc59582cb0dca 0x2a9c63f84e9024a 0xcec5268143068a 0x14cc430807903ea) (w 0x19a424d875f0016 0x14bc2aa80d90056 0x2b4009808b0c9a 0x7d43d480888067)) (q (w 0x22603c8a4d0cd2 0x1e40a18345164e 0x14bc32680ad0066 0x36424d875f0116) (w 0x219a019c0130056 0x45c445408b822e 0x34ec04785628287 0x2e92047c5d70dfe)))) (q (q (q (w 0xf440c415582ca 0x2754208811300e2 0xea40aa854f0a9a 0x157c2b180fb0a52) (w 0x4c2fb800b1a76 0x1e54180850f033a 0xcc0a185d70bee 0x45c00980d9015a)) (q (w 0x17e412f89fc807b 0x1d7c277867f1656 0x285400d88930026 0x22c3348aeb11b6) (w 0xf4056802b0016 0x19fa038c0d90066 0x14b42d7862f08fa 0x39406b8acb13fa))) (q (q (w 0xb2c163819b157a 0x1d7c2998071068a 0x1554009802b0cd2 0x6c005808b1126) (w 0x2b406c8033007a 0x36a42d7867e80e3 0x35e35b86b10dca 0x35c072c0e518e1)) (q (w 0x1774080862d0522 0x236c71f82d3059a 0x4c334875f15d6 0xf400d88930056) (w 0x2c019808b015a 0x27c008407180e2 0x117c0a58a6b09be 0x9e01380e5165e))))))))) (q (q (q (q (q (q (q (w 0x35a04fc64d0036 0x1d7c71280fd0202 0x27c06bc8930026 0xac334867b0bba) (w 0x2c045852f0026 0x1e5428780ad01b2 0xd0c019803d0036 0x27e0388347068a)) (q (w 0x1934297867b004d 0x143c056800b0116 0xcc01e801b0f2a 0x9e01580710686) (w 0x35c224842507ad 0x1e4005808b004e 0xf400d80ad01b2 0x1c41a383450066))) (q (q (w 0xac334809f0d42 0x2c42440278026 0xae013800b031e 0xcca019c05d0cc9) (w 0xb4c46d83a90baa 0x17407a403d95f2 0x932015c02b10ae 0x20a038c00b004e)) (q (w 0x9c0058071000a 0x3dc52a888a8117 0x21d4433810508c2 0x4c2fb800b0116) (w 0xba045c02b004e 0x2c0ab808b056a 0x9c0388874805f 0x22e0ec886680e3)))) (q (q (q (w 0x2c03880050106 0x5243b34071804e 0x87a041c78900ba 0x1c400d80831912) (w 0xac013800b005e 0x4b40108562804f 0x175c465892d149a 0x205468e87a9018e)) (q (w 0x59c09380f7103e 0x1d7c0ab880d0efe 0x2c40780130bee 0x8624d8027102e) (w 0x10c16e80550d31 0x4c2fb80af01c2 0x2c407880d102e 0xc1c065402b804e))) (q (q (w 0x16bc52688cb1c66 0x32ac68e87a91132 0x2e43ae802b103e 0x126c40b875f00f6) (w 0x203403c800b101e 0x175c013877f0042 0x9418d402b8026 0x117c25d804d0752)) (q (w 0x384092801501f6 0x203413c875d00f2 0xac40a800b101e 0x9c3bf850f0042) (w 0x3b423186fa802b 0x1ea40708a1313fe 0x1e400a881f149a 0x1d7c24d8021101a))))) (q (q (q (q (w 0x205c005880f0026 0x9c3bf4013804e 0x1740a4875c802b 0x4c097881d002a) (w 0x5a009c00b004e 0x5600980ab0ca2 0x6ac0f28bb102b5 0x55c00580b504d6)) (q (w 0x4c17a80a30156 0x2c0c780be8043 0x5a00ac021002a 0x4c05580150c96) (w 0x860058786802b 0x49400880d10189 0x5a403c80fb0232 0x19409f800d0882))) (q (q (w 0x194400a8013014a 0x2143cb400d8026 0x2a4c08440278026 0x17dc0138065029a) (w 0x294005824d001a 0x3601087950026 0x343ca80070041 0x2c0a2885a801b)) (q (w 0x51412640278026 0x3600680130016 0x4c16280d510e9 0x194073400d801a) (w 0x34003800b0026 0x2e006800b0116 0x4c0058a1b0f11 0xe454980b2801b)))) (q (q (q (w 0x34462802702c2 0x294005864b02d2 0x764010400d8026 0x92c09f828d001a) (w 0x192c0a382e5037e 0x3bc00a800f014a 0x2e009800b0246 0x3608e81090021)) (q (w 0x3e04b809b0021 0x4e04d816d0081 0x566e387bd1475 0x59c13b817503c9) (w 0x26c0b680928043 0x209a013c11d0022 0xae45188d1068e 0x1b92017cba900fd))) (q (q (w 0x18b435b853701e6 0x1ae456280bc8073 0x2b8c09b81391702 0x3b41f087170e26) (w 0x10627684e710e2 0x10e1c889471ba1 0x13619883290dcd 0xb8a02ac2210321)) (q (w 0x1c617a81ab06ae 0x1ee17a81b11bf5 0x227a041c6711135 0x1d7c0b94093820e) (w 0x220a04bc247058a 0x26e00588810a3e 0x374c2958b4d02e1 0x3c1405a800c813f)))))) (q (q (q (q (q (w 0x1400e400d8f42 0x1e2a00ec00b1106 0x213403f8167029e 0x1e2a03fc00b10fe) (w 0x62051c00b02d6 0x2174426805f00f2 0x20b403f88790146 0x19a433d887f10f6)) (q (w 0x66005886b003a 0x64409805910fd 0xa0c42640198016 0x643c5814f02ce) (w 0x66005887f003a 0x21fc00c80591025 0x6b401c40198016 0x10c4c28cb30912))) (q (q (w 0x13bc4ff8b2910e2 0x8c095403981c2 0x20045d08b3680bf 0x15b402d84e30a92) (w 0x1e458482a7088e 0xe1c0bf80050306 0xb143af811b00be 0x8c3c3405b8032)) (q (w 0x6041a280b080bf 0x19a40d382c50ebe 0x17a03fc52b1996 0x25c04640a38306) (w 0x13c42748181011b 0x25e00c82c50ebe 0xa140ac834305ad 0x16943b280ab88b6)))) (q (q (q (w 0x143c0b58097128a 0x1e4526866900be 0xe02d80030146 0xc430816b0f1d) (w 0x30ec0c187848007 0xc0a880390032 0x1d7c00c805b0cd2 0x203a001c00b058a)) (q (w 0x8e001802300b2 0x4d201cc0b7103d 0x59c1408039010a 0x3094273871e8073) (w 0x1e458482a70ada 0xe4623801f070e 0x8c00c800303f2 0xe461d801e8073))) (q (q (w 0xe00180230032 0xac28080ab0ecd 0x25140d68b290b4a 0x1e4526802f012e) (w 0x19a442581f30f12 0x21bc414801902a6 0x16440840238006 0x2ef2001c0030046)) (q (w 0x27dc0078c5109e6 0x11bc287825105da 0x7b2011c00b097a 0x9c13f807d1a26) (w 0x13a434183230ee2 0x8c444858900fe 0x223c32a84bd01be 0x1e4c28786690032))))) (q (q (q (q (w 0x59c4398029113a 0x3aa015c00b0006 0x42c1a3807f05b6 0x219400a8dc7070e) (w 0x223c41e81670056 0xa444e801910aa 0xbc444402b8006 0x223c41e80190046)) (q (w 0xbe014889d10aa 0x546e387bd0119 0x1e4526802f10ca 0x20f443987930056) (w 0x227400c8855111e 0x1e4a00ac0030052 0x21cc00a881b028a 0x45c44d40158006))) (q (q (w 0xe0018873002a 0xb4466587b10415 0xd1431686290d3e 0x333462084a9068e) (w 0x5600181050032 0xa624d80450125 0x1e3c4758cd1174d 0x332c3bf80190466)) (q (w 0x19a429581a70142 0xc00c8aff0ebe 0x2a405a83648057 0xb7c2cf806d0686) (w 0x1dfc140878d010e 0x16400181410056 0xc0b38029029e 0xb54138402b809e)))) (q (q (q (w 0x109c28081590686 0x216456e80dd0eea 0xc43cb81050186 0x47c014804500ca) (w 0xc015849b02be 0x14ac66580b0805f 0x1c5c28282488073 0x1bc03a806b10a2)) (q (w 0x2bfc043835f00f2 0x1d7c0018019020a 0xc04f8018809f 0x494250895680b7) (w 0x1c845f48c7f089e 0x19a438986f10e92 0x1e41c28a4d00b6 0x1ca02dc0030032))) (q (q (w 0x140c27488a30946 0x13c40b801f00b6 0x16400186690ebe 0x13e032814e803f) (w 0x7e015801f005d 0x339440e402f8f2a 0x80202cc01f0006 0x318445484550bce)) (q (w 0x14043b9845b050a 0x324445825500b2 0x126c015881d005e 0x166005801f0006) (w 0x2d42f4820104e9 0x2c22d82851756 0x222c02c83430ee6 0x2074015849b0192))))))) (q (q (q (q (q (q (w 0x7c01782550006 0x7e00f80030116 0x7e00f804f005d 0x1843c38cef0f19) (w 0x8b4261801b0282 0xc00f82a50176 0x53c3c6402b8306 0x33400d8c8900ba)) (q (w 0xac00f800300c2 0x32240ec82ee805f 0xbc030802b0caa 0x4ea02cc003003e) (w 0x205402e8cef029e 0xbc0308059101e 0x7c00d80030936 0xe1c77f8002805f))) (q (q (w 0x13c3c640598032 0x27bc102806100b2 0xac017864b028e 0xc24d801f0036) (w 0x3c525401f8016 0x1ae439f84e30096 0xca434b8b2910c6 0xf541eb803907c2)) (q (w 0x2846e58b4d0326 0x11ec29583af0dda 0xae00c800306be 0x54004892d0e2d) (w 0xd7c0438d9900ee 0x10e4041888f107a 0x215400c810515fe 0x2bfc02d8003003e)))) (q (q (q (w 0x20c447883d020a 0x5600f800310aa 0xd44015800d1111 0x5440d80a500ca) (w 0x1c43288550f26 0x20f4001889b0106 0x1e4a001c01f111e 0xc00f805d01f2)) (q (w 0x1a8c21281328007 0x3600185d711fa 0xf3c70b81770249 0x181420f81fb0796) (w 0x1b1c58285d7014e 0x135429585db0d6a 0x34165801d0006 0x176c6a286e50e3a))) (q (q (w 0x2c1402484d50a56 0xc2eb801d14fa 0x207c0b38062801b 0x3b2006c00d002b) (w 0x14e42d582a103a6 0x139c2768da30c52 0x4ac5578c2501c2 0x22340bf811b0046)) (q (w 0x343af8153000a 0x2c00e80030092 0x4ac25e8034801b 0x2c40f80af02a6) (w 0x3600680148033 0x5c09480c10041 0xc2fb81310eee 0xa00ac2f50ca2))))) (q (q (q (q (w 0x6cc07f8017943e 0x740068015032a 0x254012400d82a6 0x374434c80e109c6) (w 0x207c00c85a5015e 0x2b545eb801700ae 0x54c2eb852b0aba 0x74001800d0092)) (q (w 0x3840208c24802b 0xc00e800d0092 0x5fa00bc079054e 0x7e0a9812b0046) (w 0x7c08d8aaf002d 0x343af8005111a 0x560058015003a 0x368c02180511589))) (q (q (w 0x25ac153844b01c2 0x46c4b780791612 0x3402480150032 0x36005801d0006) (w 0x3404281450f2d 0x5b4023400d82a6 0x27408a8081001e 0x32ac1a18555097a)) (q (w 0x1e2c43d88d10a02 0x3e00580030bae 0xb2c01d89130249 0x23c27780e10346) (w 0x1c3c007885d019e 0x35141a385af0dca 0x32ac43d88131132 0x343af80030bae)))) (q (q (q (w 0x2694511400f8016 0x59c00785a71642 0x340018cab0686 0x56011878a801f) (w 0x342200bc00b10f2 0x251410483230222 0xc27780e11426 0x19a400b885d02ce)) (q (w 0x204c426800b001a 0x3e005800f0ebe 0x1d7c0078ba90005 0xe040814017801a) (w 0x138c00b8b9310c2 0x3400785a7128a 0x169c4a284ef0006 0x3e006800f0006))) (q (q (w 0x140442e84bd0241 0x175c7848001033a 0x6005887b0006 0x56005801510b9) (w 0x5404483450059 0x204c0008879109a 0x343af800310f6 0x2ea2000c00b001e)) (q (w 0x4001800d0ebe 0x37040a88860801f 0x3c58b84470f1e 0x340008b2d09c6) (w 0xa000c00b0006 0x5143c5400f95aa 0x2ea200ac00b0002 0x3400a85a718be)))))) (q (q (q (q (q (w 0x416281f90006 0x21bc4148ba88003 0x34001800110d6 0x2c3c06940018016) (w 0x424d8003008a 0x560328028801b 0x424d800d0062 0x7a42cf400d8caa)) (q (w 0x34c00681f70bee 0x126c02286550006 0x71200bc00b0002 0xfe429c853f0c56) (w 0x1804132850500ce 0x2bfc001860311aa 0x7a452940198002 0x340fb85f70d3e))) (q (q (w 0xc022810501a6 0x5c32a80010936 0x14146d7400d8016 0xd1400688d50032) (w 0x41457f8017046e 0x57c08f804501a6 0x1954000849b0136 0x195400a400d8006)) (q (w 0x424d800d0062 0x366403b8008801b 0x213404c80870e2e 0x41457f887b00a6) (w 0x340008003006e 0x2c3af88130016 0xc5d4800c8013 0x1a8c0b383ee802b)))) (q (q (q (w 0x19a4001859715b6 0x245c1918ba9001a 0xc00485a7002f 0x2962004c75f001a) (w 0x14c175887903d2 0x19542fb887b1026 0x400180090ebe 0x21a00cc00b001a)) (q (w 0x545a28adb0392 0x3400180190ebe 0x2ea2004c0010012 0x1d7c00c8009102e) (w 0x1c2004c00d0006 0x9c00880b5021a 0x4c3c5835100f6 0x294000800710ba))) (q (q (w 0x1e005800905ea 0x1c2d38c5f002d 0x38a003c00d0006 0x294084803f00aa) (w 0x2132008c00b00ca 0x2d41298879027a 0x294032878b0022 0x1c00680010012)) (q (w 0x2ea2003c00b0006 0x34003867b163a 0x36a009c00b0006 0xc8c0098b4502ca) (w 0xc00480071642 0xaa40954007801a 0x426284750332 0x288c0014009800e))))) (q (q (q (q (w 0xd8c1a18caa801b 0x59c191800d04c2 0x2400188810b4e 0xc590800b000e) (w 0x2c00480071102 0x840488772801b 0xd8c13881b5000e 0x4e0b38027023a)) (q (w 0x59c00980690519 0x222c3ca800701d2 0x219a006c007001a 0x22042d3800d1ab6) (w 0xc0048669000e 0x2c84001400d8016 0x2c078878a8027 0x43c0b28b52802b))) (q (q (w 0x542d380130646 0xbf4004800313de 0x5243b54013801a 0xbf400d80130f1a) (w 0x89400a4013801a 0x30ec42740178006 0x2400b887910be 0x4c00582fd0036)) (q (w 0x1423a4009801a 0x1345904005800e 0x2bfc34f8e9507c2 0x7fc217803d14a6) (w 0x4142fb885703d2 0x3c44580030b4e 0x220400480011126 0x2c00380050ebe)))) (q (q (w 0x130c18a8032801f 0x6c00480030bee 0x217a009c00b001e 0x542d382251ab6) (w 0x6c00180050cd2 0x16009800f00ba 0x17440a822502dd 0x1440e88130036)) (q (w 0x2c00380010006 0x1600381988003 0x2c843ca83230021 0x1c44080050002) (w 0x160058003001a 0xc2fb83150cbd 0x1432581470036 0x580090002))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2696131 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4045,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1061 85),(R u37 Z1911 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4145,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u96 Z1226 96),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z520 12),(R u96 Z1438 96),Z2382,Z3632⟩,⟨Z922,Z1712,Z2684,(R Z3967 u15 15)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4079 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1103 85),(R u37 Z1960 37),(R Z2911 u128 128)⟩,⟨Z346,Z1282,Z2188,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u12 Z567 12),Z1496,(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3690⟩,⟨Z954,(R Z1759 u100 100),(R u101 (R u85 Z2745 85) 101),Z3985⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4097,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1141 21),(R u101 Z1999 101),(R u121 Z2943 121)⟩,⟨(R u65 Z437 65),(R Z1339 u122 122),(R u112 Z2255 112),Z3422⟩,⟨(R u16 (R u14 Z685 14) 16),(R Z1551 u78 78),Z2574,Z3817⟩,⟨Z988,Z1809,Z2792,Z4005⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4118,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,(R u57 Z2067 57),(R (R Z3101 u122 122) u128 128)⟩,⟨(R u14 (R u12 Z472 12) 14),Z1384,Z2325,Z3521⟩,⟨(R u85 (R u65 Z873 65) 85),(R u96 Z1643 96),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3905 u8 8)⟩,⟨Z1033,(R u37 (R Z1888 u5 5) 37),(R u63 Z2823 63),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4051,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1066 85),(R u101 Z1933 101),Z2886⟩,⟨⟨Z286,Z4150,Z286,Z286⟩,Z1235,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3192⟩,⟨Z532,(R u21 Z1452 21),(R u112 Z2409 112),Z3641⟩,⟨Z927,Z1727,(R Z2694 u100 100),(R Z3971 u15 15)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4083,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1107 85),(R u37 Z1971 37),(R u57 Z2926 57)⟩,⟨(R Z401 u80 80),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨Z657,(R u14 Z1510 14),Z2488,Z3752⟩,⟨Z962,Z1765,Z2765,Z3991⟩⟩,⟨⟨⟨Z87,(R Z4103 u100 100),Z87,Z87⟩,(R Z1154 u151 151),Z2017,(R u121 Z3028 121)⟩,⟨(R u65 Z447 65),Z1353,(R u37 Z2278 37),Z3489⟩,⟨(R Z772 u80 80),(R (R Z1574 u15 15) u32 32),Z2586,Z3824⟩,⟨Z1001,(R Z1814 u100 100),Z2797,Z4009⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4122,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1206 u8 8) u32 32),(R u57 Z2080 57),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u14 Z476 14),Z1391,(R u14 Z2339 14),Z3545⟩,⟨Z895,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2641,(R Z3910 u8 8)⟩,⟨Z1038,(R u101 Z1892 101),Z2839,Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4055,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1937 101),Z2897⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4155,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u57 Z1248 57),(R Z2164 u122 122),(R (R Z3205 u122 122) u128 128)⟩,⟨Z554,(R u85 Z1478 85),(R u112 Z2417 112),Z3651⟩,⟨Z932,Z1732,(R Z2699 u100 100),(R Z3976 u15 15)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4089,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1111 85),(R u101 Z1985 101),(R u121 Z2935 121)⟩,⟨(R Z405 u80 80),Z1317,Z2217,Z3321⟩,⟨(R (R Z666 u69 69) u78 78),(R u14 Z1520 14),Z2537,Z3757⟩,⟨Z970,Z1774,Z2769,Z3995⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4108 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1159 85),(R u112 Z2045 112),(R u121 Z3041 121)⟩,⟨Z459,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2290 37),Z3498⟩,⟨Z776,(R u96 Z1585 96),(R Z2592 u122 122),Z3868⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2803,Z4014⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4128,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u96 Z1216 96),(R u121 Z2096 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z505,Z1422,(R u14 Z2349 14),Z3559⟩,⟨Z899,(R u37 (R u1 Z1666 1) 37),Z2645,(R Z3914 u8 8)⟩,⟨(R u21 Z1044 21),(R u101 Z1898 101),(R Z2854 u127 127),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4060,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1080 21),(R u101 Z1941 101),(R Z2907 u128 128)⟩,⟨⟨Z335,Z4159,Z335,Z335⟩,(R u121 Z1268 121),(R Z2169 u122 122),(R (R Z3210 u122 122) u128 128)⟩,⟨Z558,(R u85 Z1487 85),(R u112 Z2466 112),Z3666⟩,⟨Z943,Z1755,(R u37 (R u21 Z2719 21) 37),Z3981⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4093,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1130 21),(R u101 Z1995 101),(R u121 Z2939 121)⟩,⟨(R u1 Z420 1),Z1328,Z2221,Z3327⟩,⟨(R u16 (R u14 Z675 14) 16),(R u96 Z1537 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3774⟩,⟨Z981,Z1787,Z2777,Z4001⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4112 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1169 85),(R u112 Z2052 112),Z3088⟩,⟨(R u14 Z465 14),Z1372,(R u101 Z2311 101),Z3505⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1605 u127 127),Z2610,(R Z3900 u8 8)⟩,⟨Z1024,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2812,Z4021⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4141,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1221,Z2112,(R Z3155 u127 127)⟩,⟨(R (R Z511 u76 76) u78 78),Z1429,(R u112 Z2366 112),Z3610⟩,⟨Z904,(R u101 (R u65 Z1692 65) 101),Z2677,(R Z3962 u15 15)⟩,⟨(R u21 Z1052 21),(R u37 Z1906 37),Z2862,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4046,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1062 85),(R u37 Z1913 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4146,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1227,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z521 12),(R Z1444 u76 76),(R u63 Z2394 63),Z3633⟩,⟨Z923,Z1723,Z2686,(R Z3968 u15 15)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4080 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1104 85),(R u37 Z1961 37),(R u57 Z2923 57)⟩,⟨(R Z349 u69 69),Z1288,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u16 (R u12 Z576 12) 16),Z1500,(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3691⟩,⟨Z956,(R Z1760 u100 100),(R u101 (R u85 Z2746 85) 101),Z3986⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4098,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1142 21),(R u101 Z2000 101),(R u121 Z2944 121)⟩,⟨(R u65 Z440 65),(R Z1340 u122 122),(R u112 Z2261 112),Z3427⟩,⟨(R u16 (R u14 Z687 14) 16),Z1553,Z2579,Z3820⟩,⟨Z989,Z1810,Z2793,Z4006⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4119,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1189,(R u57 Z2070 57),(R Z3102 u122 122)⟩,⟨(R u12 Z473 12),Z1388,Z2329,Z3522⟩,⟨(R u85 (R u65 Z875 65) 85),(R u96 (R Z1653 u80 80) 96),(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z3906 u8 8) u100 100)⟩,⟨Z1035,(R u101 Z1889 101),(R u63 Z2824 63),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4052,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1068 85),(R u101 Z1934 101),Z2888⟩,⟨⟨Z289,Z4151,Z289,Z289⟩,(R u57 Z1239 57),Z2147,Z3193⟩,⟨(R Z538 u15 15),(R u21 Z1458 21),(R u112 Z2412 112),Z3644⟩,⟨Z928,Z1728,(R Z2696 u100 100),(R Z3973 u15 15)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4084,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1108 85),(R u37 Z1972 37),(R u57 Z2927 57)⟩,⟨Z402,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2200,Z3317⟩,⟨Z660,(R u14 Z1517 14),(R u57 Z2490 57),Z3753⟩,⟨Z967,Z1770,Z2766,Z3992⟩⟩,⟨⟨⟨Z88,(R Z4104 u100 100),Z88,Z88⟩,(R u85 Z1156 85),Z2023,(R u121 Z3029 121)⟩,⟨(R u65 Z449 65),Z1358,(R u37 Z2281 37),Z3491⟩,⟨(R Z773 u80 80),(R u96 Z1580 96),(R Z2588 u122 122),Z3825⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1819,Z2798,Z4010⟩⟩,⟨⟨⟨Z139,Z4125,Z139,Z139⟩,(R u96 Z1213 96),(R u57 Z2083 57),(R u57 Z3111 57)⟩,⟨(R u14 Z478 14),Z1392,Z2346,Z3546⟩,⟨Z896,(R (R u96 (R Z1657 u80 80) 96) u128 128),Z2642,(R Z3911 u8 8)⟩,⟨Z1039,(R u101 Z1894 101),Z2842,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4057,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,(R u101 Z1938 101),Z2898⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4156,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u57 Z1251 57),(R Z2166 u122 122),(R (R Z3206 u122 122) u128 128)⟩,⟨Z555,(R u85 Z1481 85),Z2421,Z3661⟩,⟨Z934,Z1734,Z2700,(R Z3977 u15 15)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4090,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1112 85),(R u101 Z1986 101),(R u121 Z2936 121)⟩,⟨Z406,Z1322,Z2218,Z3322⟩,⟨(R (R Z669 u69 69) u78 78),(R u96 Z1527 96),Z2541,Z3767⟩,⟨Z971,Z1775,Z2770,Z3996⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4109 u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1166 85),(R u112 Z2046 112),(R Z3050 u127 127)⟩,⟨(R u14 (R u12 Z460 12) 14),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3500⟩,⟨Z830,(R u96 Z1587 96),(R Z2593 u122 122),(R (R Z3897 u8 8) u15 15)⟩,⟨Z1016,(R (R Z1840 u44 44) u164 164),Z2804,Z4017⟩⟩,⟨⟨⟨Z151,Z4129,Z151,Z151⟩,(R u96 Z1217 96),(R u121 Z2100 121),(R u121 Z3137 121)⟩,⟨(R (R Z506 u76 76) u78 78),Z1424,(R u112 Z2356 112),Z3560⟩,⟨Z900,(R u37 (R u1 Z1672 1) 37),Z2646,(R Z3915 u8 8)⟩,⟨(R u21 Z1045 21),(R u101 Z1901 101),(R Z2856 u127 127),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4061,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1081 21),Z1957,Z2908⟩,⟨⟨Z336,Z4162,Z336,Z336⟩,(R u121 Z1271 121),Z2170,(R u63 Z3225 63)⟩,⟨(R Z559 u76 76),(R u85 Z1488 85),(R u112 Z2472 112),Z3668⟩,⟨Z944,Z1756,(R u37 (R u21 Z2720 21) 37),Z3982⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4094,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R u121 Z2940 121)⟩,⟨(R u1 Z421 1),(R Z1336 u122 122),Z2222,Z3328⟩,⟨(R u14 Z677 14),(R u96 Z1539 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3810⟩,⟨Z982,Z1788,Z2778,Z4002⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4114,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1170 85),(R u112 Z2057 112),Z3098⟩,⟨Z469,Z1375,(R u101 Z2313 101),Z3506⟩,⟨(R u21 (R u1 Z849 1) 21),(R u96 Z1633 96),Z2613,(R Z3901 u8 8)⟩,⟨Z1028,(R u37 Z1875 37),Z2813,(R Z4022 u100 100)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4142,(R Z164 u8 8),(R Z164 u8 8)⟩,(R u96 Z1222 96),Z2117,Z3158⟩,⟨Z512,(R u96 Z1431 96),(R u112 Z2367 112),Z3611⟩,⟨Z906,(R u101 (R u65 Z1698 65) 101),Z2678,(R Z3963 u15 15)⟩,⟨(R u21 Z1057 21),(R u37 Z1907 37),Z2863,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4047,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1064 85),(R Z1931 u166 166),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4148,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R u96 Z1228 96),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u12 Z522 12),Z1447,(R u63 Z2399 63),Z3635⟩,⟨Z924,Z1724,Z2688,(R (R Z3969 u15 15) u100 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4081,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1105 85),(R u37 Z1969 37),(R u57 Z2924 57)⟩,⟨(R Z352 u69 69),Z1296,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u14 Z1506 14),(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3696⟩,⟨Z957,(R Z1761 u100 100),Z2753,Z3989⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4099,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1143 21),Z2009,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u65 Z441 65),Z1341,(R (R Z2273 u76 76) u100 100),Z3430⟩,⟨Z767,(R u63 Z1566 63),Z2580,Z3821⟩,⟨Z990,Z1811,Z2794,Z4007⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4120,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1195,(R u57 Z2074 57),(R (R Z3104 u122 122) u128 128)⟩,⟨(R u12 Z474 12),Z1389,Z2335,Z3524⟩,⟨Z883,(R (R u96 Z1654 96) u128 128),Z2630,(R Z3907 u8 8)⟩,⟨Z1036,(R u101 Z1890 101),Z2829,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4053 u100 100),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1069 85),(R u101 Z1935 101),Z2889⟩,⟨⟨Z292,Z4152,Z292,Z292⟩,(R u57 Z1242 57),Z2154,Z3194⟩,⟨Z550,(R Z1470 u157 157),(R u112 Z2413 112),Z3645⟩,⟨Z929,Z1729,(R Z2697 u100 100),(R Z3974 u15 15)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4087,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1109 85),(R u37 Z1974 37),(R u57 Z2928 57)⟩,⟨(R Z403 u80 80),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2205,Z3318⟩,⟨Z663,Z1518,Z2511,Z3755⟩,⟨Z968,Z1771,Z2767,(R Z3993 u100 100)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4106 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1157 85),(R (R Z2033 u8 8) u48 48),(R u121 Z3039 121)⟩,⟨(R u65 Z450 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3495⟩,⟨(R Z774 u80 80),(R u96 Z1582 96),(R Z2589 u122 122),Z3854⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1822,Z2799,Z4012⟩⟩,⟨⟨⟨Z141,Z4126,Z141,Z141⟩,Z1214,Z2086,(R u57 Z3112 57)⟩,⟨Z479,Z1393,(R u14 Z2347 14),Z3551⟩,⟨Z897,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2643,(R Z3912 u8 8)⟩,⟨Z1040,(R u101 Z1895 101),Z2851,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4058,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1077 21),(R u101 Z1939 101),Z2901⟩,⟨⟨Z331,Z4157,Z331,Z331⟩,Z1256,(R Z2167 u122 122),(R (R Z3207 u122 122) u128 128)⟩,⟨Z556,(R u85 Z1482 85),Z2426,Z3663⟩,⟨Z936,Z1735,(R u37 (R u21 Z2710 21) 37),(R Z3978 u15 15)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4091,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1128,(R u101 Z1987 101),(R u121 Z2937 121)⟩,⟨(R u1 Z408 1),Z1325,Z2219,Z3323⟩,⟨(R u16 (R u14 Z672 14) 16),(R u96 Z1530 96),Z2551,Z3769⟩,⟨Z972,Z1782,Z2771,Z3997⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4110 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1167 85),Z2047,Z3052⟩,⟨(R u12 Z462 12),Z1369,(R u101 Z2304 101),Z3501⟩,⟨(R u21 (R u1 Z836 1) 21),Z1591,Z2594,(R Z3898 u8 8)⟩,⟨Z1020,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2806,Z4018⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4130,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1218,(R u121 Z2102 121),(R u121 Z3138 121)⟩,⟨(R (R Z507 u76 76) u78 78),(R u96 Z1425 96),(R u112 Z2358 112),Z3608⟩,⟨Z901,(R u37 (R u1 Z1677 1) 37),Z2674,(R Z3916 u8 8)⟩,⟨(R u21 Z1046 21),(R u101 (R Z1904 u69 69) 101),(R Z2858 u127 127),(R Z4038 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4062,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1083 21),Z1958,(R Z2909 u128 128)⟩,⟨⟨Z343,Z4163,Z343,Z343⟩,(R u121 Z1274 121),Z2181,(R u63 Z3227 63)⟩,⟨(R Z560 u76 76),(R u85 Z1490 85),(R (R u112 Z2482 112) u128 128),Z3670⟩,⟨Z945,Z1757,(R u101 (R u85 Z2736 85) 101),Z3983⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4095,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1133 21),(R u101 Z1997 101),(R u121 Z2941 121)⟩,⟨(R Z429 u137 137),(R Z1337 u122 122),(R u112 Z2250 112),Z3353⟩,⟨(R u16 (R u14 Z683 14) 16),(R u96 Z1541 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3813⟩,⟨Z983,Z1791,Z2790,Z4003⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4116,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1171 85),(R Z2060 u100 100),(R (R Z3099 u122 122) u128 128)⟩,⟨(R u14 (R u12 Z470 12) 14),Z1377,(R u101 Z2320 101),Z3517⟩,⟨(R u85 (R u65 Z862 65) 85),(R u96 Z1634 96),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3902 u8 8)⟩,⟨Z1029,(R u37 Z1880 37),(R u63 Z2814 63),Z4023⟩⟩,⟨⟨⟨Z173,Z4143,Z173,Z173⟩,(R u96 Z1223 96),Z2124,Z3178⟩,⟨(R u12 Z515 12),(R u96 Z1433 96),(R u112 Z2369 112),Z3612⟩,⟨Z908,(R u101 (R u65 Z1703 65) 101),Z2680,(R Z3964 u15 15)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),Z2869,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4048,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1065 85),(R u101 Z1932 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4149,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1231,(R (R Z2142 u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z528,(R u21 Z1449 21),(R (R Z2404 u15 15) u48 48),Z3639⟩,⟨Z925,Z1726,Z2691,(R Z3970 u15 15)⟩⟩,⟨⟨⟨Z35,Z4082,Z35,Z35⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R u57 Z2925 57)⟩,⟨(R Z400 u80 80),Z1305,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z618,Z1507,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3703⟩,⟨Z959,(R Z1762 u100 100),Z2764,Z3990⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4100,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1144 21),Z2011,(R u121 Z3027 121)⟩,⟨(R u65 Z443 65),Z1352,Z2276,Z3488⟩,⟨(R Z771 u80 80),(R u63 Z1571 63),Z2583,Z3823⟩,⟨Z992,(R Z1813 u100 100),Z2796,Z4008⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4121,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1203 u8 8) u32 32),(R u57 Z2076 57),Z3105⟩,⟨(R u12 Z475 12),Z1390,(R u14 Z2336 14),Z3525⟩,⟨Z894,(R (R u96 (R Z1655 u80 80) 96) u128 128),Z2639,(R Z3908 u8 8)⟩,⟨Z1037,(R u101 Z1891 101),Z2838,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4054,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1073 85),(R u101 Z1936 101),Z2895⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4154,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,(R u57 Z1245 57),Z2161,Z3204⟩,⟨Z551,(R u85 Z1475 85),(R u112 Z2415 112),Z3649⟩,⟨Z930,Z1730,(R Z2698 u100 100),(R Z3975 u15 15)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4088,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1110 85),(R Z1983 u167 167),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z404 u80 80),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2206,Z3319⟩,⟨(R (R Z665 u69 69) u78 78),(R u14 Z1519 14),(R u121 Z2516 121),Z3756⟩,⟨Z969,Z1773,Z2768,(R Z3994 u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4107 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1158 85),(R (R Z2035 u8 8) u48 48),(R u121 Z3040 121)⟩,⟨Z455,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2287 37),Z3496⟩,⟨(R Z775 u80 80),(R u96 Z1584 96),(R Z2591 u122 122),Z3866⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1825,Z2802,Z4013⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4127,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1215,(R u121 Z2093 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z495,(R u96 Z1421 96),(R u14 Z2348 14),Z3557⟩,⟨Z898,Z1659,Z2644,(R Z3913 u8 8)⟩,⟨Z1041,(R u101 Z1896 101),(R Z2853 u127 127),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4059,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1078 21),(R u101 Z1940 101),(R Z2906 u128 128)⟩,⟨⟨Z334,Z4158,Z334,Z334⟩,(R u121 Z1265 121),(R Z2168 u122 122),(R Z3209 u122 122)⟩,⟨Z557,(R u85 Z1484 85),(R u112 Z2462 112),Z3665⟩,⟨Z941,Z1737,(R u37 (R u21 Z2716 21) 37),(R Z3979 u15 15)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4092,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,(R u101 Z1988 101),(R u121 Z2938 121)⟩,⟨(R u1 Z414 1),Z1326,Z2220,Z3325⟩,⟨(R u16 (R u14 Z674 14) 16),Z1533,Z2560,Z3773⟩,⟨Z980,Z1785,Z2776,Z3998⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4111 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),(R u112 Z2051 112),Z3087⟩,⟨(R u12 Z463 12),Z1370,(R u101 Z2307 101),Z3503⟩,⟨(R u21 (R u1 Z842 1) 21),Z1596,Z2606,(R Z3899 u8 8)⟩,⟨Z1022,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u63 Z2811 63),Z4020⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4131,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u96 Z1219 96),(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨(R (R Z508 u76 76) u78 78),(R u96 Z1427 96),Z2361,Z3609⟩,⟨Z903,(R u37 (R u1 Z1678 1) 37),Z2675,(R Z3961 u15 15)⟩,⟨(R u21 Z1049 21),Z1905,Z2859,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4063,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1085 21),(R u37 Z1959 37),(R Z2910 u128 128)⟩,⟨⟨Z345,Z4165,Z345,Z345⟩,(R u121 Z1277 121),Z2183,(R u63 Z3231 63)⟩,⟨(R Z562 u76 76),(R u85 Z1493 85),(R u112 (R Z2483 u80 80) 112),Z3689⟩,⟨Z946,Z1758,(R u101 (R u85 Z2742 85) 101),Z3984⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4096,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1140 21),(R u101 Z1998 101),(R u121 Z2942 121)⟩,⟨(R u65 Z434 65),(R Z1338 u122 122),Z2252,Z3359⟩,⟨(R u16 (R u14 Z684 14) 16),Z1544,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3816⟩,⟨Z985,Z1808,Z2791,Z4004⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4117,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1180,Z2064,(R (R Z3100 u122 122) u128 128)⟩,⟨(R u14 (R u12 Z471 12) 14),Z1381,(R u101 Z2322 101),Z3519⟩,⟨(R u85 (R u65 Z868 65) 85),(R u96 Z1637 96),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3904 u8 8)⟩,⟨Z1030,(R u37 Z1885 37),(R u63 Z2815 63),Z4024⟩⟩,⟨⟨⟨Z179,Z4144,Z179,Z179⟩,(R u96 Z1225 96),Z2135,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z516 12),Z1435,(R Z2380 u78 78),Z3613⟩,⟨Z920,(R u101 (R u65 Z1704 65) 101),Z2682,(R Z3965 u15 15)⟩,⟨(R u85 Z1060 85),(R u37 Z1910 37),Z2875,Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
