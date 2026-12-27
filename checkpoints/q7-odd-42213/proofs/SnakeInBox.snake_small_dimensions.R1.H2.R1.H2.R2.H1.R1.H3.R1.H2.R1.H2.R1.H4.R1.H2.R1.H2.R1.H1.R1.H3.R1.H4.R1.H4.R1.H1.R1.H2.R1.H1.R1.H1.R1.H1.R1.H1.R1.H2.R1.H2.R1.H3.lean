import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138553766936676) (lf 57349) (lf 57349)) (lf 3288702989) (lf 132506252353743) (lf 17114833147)) (node (lf 92919001325701) (lf 8855301943827497320616) (lf 14832853147) (lf 3293449)) (node (lf 118209782161559) (lf 12953559221) (lf 55531914428452) (lf 3162467)) (node (lf 99517145063557) (lf 118211393151111) (lf 1648386740367253606) (lf 116559507521576))) (node (node (lf 13221568645) (lf 1433647) (lf 14698586323) (lf 141304224768237)) (node (lf 113809185431687) (lf 4094074931) (lf 16980353243) (lf 3178789)) (node (lf 972865490711134344) (lf 8523276335) (lf 60480052543526) (lf 3309947)) (node (lf 56628540137479) (lf 119310502125765) (lf 1144046262788145326) (lf 139650057355316))) (node (node (lf 10134610055) (lf 35737416622121) (lf 1761367) (lf 1153061709118619886)) (node (lf 188435) (lf 135252212596886) (lf 1144037465621479630) (lf 3326251)) (node (lf 35736342700049) (lf 1153027620096835744) (lf 132506789404841) (lf 139647641436176)) (node (lf 1384489) (lf 761937) (lf 9445818464107209818288) (lf 126456722931776))) (node (node (lf 22541666230281) (lf 106114751783081) (lf 9076798001593970114710) (lf 1157564759124213952)) (node (lf 1243039680132431876) (lf 68723570860085) (lf 8302034753247350751392) (lf 3211591)) (node (lf 1008911880453030032) (lf 125358554259588) (lf 68727060930605) (lf 1474612)) (node (lf 1044931881915957412) (lf 14966972559) (lf 2056371) (lf 131955623329876)))) (node (node (node (node (lf 1204357) (lf 139653412798566) (lf 1204357) (lf 1204357)) (lf 4094009357) (lf 123709085524113) (lf 17114816699)) (node (lf 110511187435657) (lf 3959857203) (lf 9224371956933029675162) (lf 3195157)) (node (lf 963853893275631750) (lf 16980123837) (lf 128108474179749) (lf 3342691)) (node (lf 125905692565637) (lf 1035945575462789254) (lf 140203907735783) (lf 126455112319016))) (node (node (lf 882795696314450053) (lf 385063) (lf 14698569875) (lf 1153060609606910172)) (node (lf 26940249612297) (lf 103366241173668) (lf 16980353237) (lf 3309861)) (node (lf 118757994471560) (lf 1432213955031810094) (lf 128108608413863) (lf 92368640737296)) (node (lf 100617059377319) (lf 114912455598217) (lf 62129856946225) (lf 117659958689846))) (node (node (lf 13355901063) (lf 62125695688721) (lf 51682885648454) (lf 1148555360443678942)) (node (lf 14161207443) (lf 499771) (lf 53332690051105) (lf 3309875)) (node (lf 1297071879269580816) (lf 5704851525) (lf 128108474212521) (lf 100065759117336)) (node (lf 26940786647049) (lf 565261) (lf 1007699) (lf 116561655005256))) (node (node (lf 79790579942186610048679940) (lf 132504104607919) (lf 123709622509769) (lf 3187075)) (node (lf 30238247673863) (lf 68723570810925) (lf 9445746396616225063072) (lf 3342663)) (node (lf 29139809902597) (lf 56629748359175) (lf 139104396091621) (lf 1736788)) (node (lf 1044931881915941000) (lf 6510223433) (lf 1126035161941164210) (lf 125358687682646)))) (node (node (node (lf 73733) (lf 12685025453) (lf 1080978823360086160) (lf 68727732019293)) (node (lf 7379454317793297612932) (lf 11289668611578937106450) (lf 8389402717) (lf 3211543)) (node (lf 1677910025) (lf 16980091053) (lf 1044961022799544484) (lf 3260783)) (node (lf 1026919682631049348) (lf 40136939708425) (lf 140203907735727) (lf 100067638165556))) (node (node (lf 4764803079) (lf 11879702695) (lf 50583239802948) (lf 1153060608667254972)) (node (lf 114910844559501) (lf 12617949348) (lf 192422991355990) (lf 3260711)) (node (lf 14832607387) (lf 4362575921) (lf 8781695141208057757862) (lf 109960827043856)) (node (lf 127005875314855) (lf 7969930299079227113608) (lf 508967238280806448) (lf 131953610063926))) (node (node (lf 13745036271623) (lf 62126769446957) (lf 122610110881991) (lf 141304358904033)) (node (lf 5704458259) (lf 12685107355) (lf 53332622934048) (lf 3277117)) (node (lf 12953329817) (lf 55530236715013) (lf 1049465172316979368) (lf 117657945423896)) (node (lf 26391030824968) (lf 14027448519) (lf 679987) (lf 126457259802696))) (node (node (lf 92918464454791) (lf 132503030833321) (lf 123709622493337) (lf 3260675)) (node (lf 47832446984199) (lf 11658900734477227950124) (lf 15504023779) (lf 3342685)) (node (lf 55528894341157) (lf 1468229559387742214) (lf 131957302001836) (lf 1884262)) (node (lf 163831125229612) (lf 6510223377) (lf 16577781975) (lf 139652339056726)))) (node (node (node (lf 565253) (lf 15906218149) (lf 5704933395) (lf 68727664902204)) (node (lf 11611021453) (lf 12550856883) (lf 139103322218715) (lf 3178785)) (node (lf 88520954929289) (lf 4362526767) (lf 61029808365639) (lf 3187075)) (node (lf 30239321546759) (lf 360328107062231048) (lf 131407143362735) (lf 125356405981236))) (node (node (lf 4765048839) (lf 16040452263) (lf 120960776315090) (lf 8523833439)) (node (lf 7674638256168252850316) (lf 30239925518358) (lf 140202833862871) (lf 3195179)) (node (lf 120958896832666) (lf 35738154827808) (lf 132506789404901) (lf 125353990062096)) (node (lf 127005875298439) (lf 8560262142083443753096) (lf 141303419314385) (lf 116561118134336))) (node (node (lf 40134925950983) (lf 62126769446929) (lf 8191327264458147414166) (lf 141304224686273)) (node (lf 5704687641) (lf 1126003273486450842) (lf 141302345474257) (lf 3277119)) (node (lf 15101075617) (lf 125907571875973) (lf 68727060930661) (lf 131951596797976)) (node (lf 128104984289447) (lf 14966972615) (lf 2023635) (lf 117661971955796))) (node (node (lf 110512261111943) (lf 106114751733905) (lf 977398781112287384) (lf 3350935)) (node (lf 100615582834835) (lf 12685107381) (lf 55531981545509) (lf 3277151)) (node (lf 10773348927599370608644) (lf 127008023060679) (lf 69826572574823) (lf 98967321215016)) (node (lf 12483674284) (lf 62128917192721) (lf 8523849851) (lf 138553498501216))))) (node (node (node (node (node (lf 155655) (lf 139653278580836) (lf 155655) (lf 155655)) (lf 7315267629) (lf 123709085573265) (lf 16980599003)) (node (lf 110511187370117) (lf 8855234388183685070992) (lf 14967070931) (lf 3211535)) (node (lf 118209782145171) (lf 139101174472885) (lf 59380406452260) (lf 3195235)) (node (lf 125906229469349) (lf 127008023044231) (lf 1648379043718676526) (lf 117659019165736))) (node (node (lf 11074117765) (lf 3288719399) (lf 14295916691) (lf 139105067180221)) (node (lf 113811198713999) (lf 3557187621) (lf 139103322218709) (lf 3195173)) (node (lf 118757994471574) (lf 1432179869768663086) (lf 56631426072614) (lf 3342715)) (node (lf 10846928735012546469894) (lf 119311039013063) (lf 1144045712428351662) (lf 105565330604086))) (node (node (lf 11208351879) (lf 26941189333009) (lf 52232641470535) (lf 1153061709118619870)) (node (lf 417811) (lf 1107986125593821334) (lf 1144036915530088654) (lf 3178801)) (node (lf 53328528744465) (lf 140750441808032) (lf 128108608430249) (lf 1245208)) (node (lf 26940786663461) (lf 893009) (lf 9445818464106941382832) (lf 131954281152576))) (node (node (lf 40133852274697) (lf 97318524493969) (lf 123709622509781) (lf 1157564758318907584)) (node (lf 1237015) (lf 35738221977645) (lf 9445746397716005191840) (lf 3227975)) (node (lf 1351717) (lf 1630279) (lf 7584194605) (lf 1490998)) (node (lf 8560081976655523119240) (lf 16040714383) (lf 1859795) (lf 138552693194836)))) (node (node (node (node (lf 1204359) (lf 138554572243056) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 132505178546321) (lf 16846119099)) (node (lf 110512261177481) (lf 3557187603) (lf 1810525) (lf 3227925)) (node (lf 963870385950048390) (lf 12685058221) (lf 130307497435301) (lf 3162479)) (node (lf 125906229436549) (lf 1035945575865442438) (lf 132507192058063) (lf 131952670539816))) (node (node (lf 1105927) (lf 7449468967) (lf 1744981) (lf 1153060609606910140)) (node (lf 44533509529617) (lf 12617949362) (lf 1826911) (lf 3326245)) (node (lf 14698111123) (lf 1432213955031777326) (lf 131407143297191) (lf 98965710602256)) (node (lf 96218610196615) (lf 128107668906181) (lf 62129722499121) (lf 123157516910646))) (node (node (lf 13356032135) (lf 35737416605737) (lf 51682885648406) (lf 141304359002353)) (node (lf 12013756563) (lf 8254890043) (lf 53332689952801) (lf 3178813)) (node (lf 1297089473536073752) (lf 6778593349) (lf 132506789159081) (lf 105563317338136)) (node (lf 26391030841380) (lf 893021) (lf 1007667) (lf 117661166649416))) (node (node (lf 79791760533807327459983364) (lf 132503030849681) (lf 123709622509721) (lf 3195139)) (node (lf 47830433718279) (lf 11658630518499585720364) (lf 1859683) (lf 3162451)) (node (lf 55528894308389) (lf 56630687883271) (lf 132507057823917) (lf 1753174)) (node (lf 385069) (lf 7583965257) (lf 17114783975) (lf 126458199326806)))) (node (node (node (lf 2483101701) (lf 15906250925) (lf 1080987069898621072) (lf 68727732019261)) (node (lf 1155085) (lf 12282405043) (lf 8389369941) (lf 3227927)) (node (lf 18143619768329) (lf 9298023808194401697964) (lf 1062975421309026468) (lf 3285391)) (node (lf 1368103) (lf 44535120453641) (lf 132507191861423) (lf 105565196386356))) (node (node (lf 1543626759) (lf 11879702671) (lf 121510599237843) (lf 2089087)) (node (lf 6493974569610265067656) (lf 1499191) (lf 123710025195735) (lf 3309863)) (node (lf 14832607393) (lf 4362575905) (lf 9076843046387410583718) (lf 116557896908816)) (node (lf 127004935774343) (lf 8560226109437932765320) (lf 62129789599792) (lf 138550679928886))) (node (node (lf 40133315338247) (lf 35737416572945) (lf 119311441649815) (lf 141304358904001)) (node (lf 5704687635) (lf 16845873339) (lf 53332622835744) (lf 3326269)) (node (lf 15100813465) (lf 6778691653) (lf 1080992019110232232) (lf 123155503644696)) (node (lf 97318121824421) (lf 14966989007) (lf 67076786634802) (lf 131954818023496))) (node (node (lf 110510650499207) (lf 106114751766673) (lf 119311307448473) (lf 3293443)) (node (lf 10256632912558071889926) (lf 106115557187765) (lf 15436906723) (lf 3162463)) (node (lf 55528894275589) (lf 118211393167559) (lf 138554573168812) (lf 1966192)) (node (lf 1433773) (lf 62128917192777) (lf 16577781943) (lf 125359358771296)))) (node (node (node (lf 4630814725) (lf 15906349229) (lf 5839151123) (lf 68727664771132)) (node (lf 94567664820356) (lf 12282388627) (lf 15101305051) (lf 3211553)) (node (lf 119307280507017) (lf 8523358263) (lf 56631493189671) (lf 3195259)) (node (lf 56628540153895) (lf 40136872591368) (lf 140203773255855) (lf 126455917625396))) (node (node (lf 10134560903) (lf 16040452239) (lf 118761551708356) (lf 8523735135)) (node (lf 7674638256168252850312) (lf 100617327796375) (lf 140202833862863) (lf 3244331)) (node (lf 120958896783500) (lf 106115489988768) (lf 128108608659657) (lf 126453501706256)) (node (lf 819750800968704134) (lf 1794255) (lf 9445818464107210014928) (lf 117660629778496))) (node (node (lf 22541666164741) (lf 91880723694654925561987088) (lf 9076798002144061571222) (lf 141304224555201)) (node (lf 5704687621) (lf 1548349) (lf 123709890896033) (lf 3309887)) (node (lf 106113677861009) (lf 125908377182341) (lf 7584194661) (lf 138548666662936)) (node (lf 97318121808009) (lf 16040714439) (lf 2023603) (lf 123159530176596))) (node (node (lf 84122371432581) (lf 132504104607913) (lf 1008925627905540248) (lf 3178761)) (node (lf 118207768879251) (lf 139100906021045) (lf 59930162274341) (lf 3293535)) (node (lf 99517413531813) (lf 118210990497927) (lf 62129856897071) (lf 100066832859176)) (node (lf 1417261) (lf 123709085573321) (lf 8389615675) (lf 139653010145376))))) (node (node (node (node (node (lf 141838207991812) (lf 131956831289446) (lf 141838207991812) (lf 141838207991812)) (lf 4094009381) (lf 132505178595473) (lf 16980598971)) (node (lf 110512261111941) (lf 1466419) (lf 14967070875) (lf 3244303)) (node (lf 118209782145159) (lf 12953559213) (lf 130307497681061) (lf 3228003)) (node (lf 125905424130181) (lf 963883583378350214) (lf 1648386740367253550) (lf 123156577386536))) (node (node (lf 13221601413) (lf 401455) (lf 14698602707) (lf 141304224653501)) (node (lf 113261375774854) (lf 4094074917) (lf 15101305045) (lf 3227941)) (node (lf 118757524684936) (lf 11732696719620588355630) (lf 60480052314150) (lf 83572547584016)) (node (lf 10847144907794660253702) (lf 119310502125705) (lf 1974385) (lf 109963377180726))) (node (node (lf 13355835527) (lf 62125695688745) (lf 47834326425623) (lf 1153061709118554334)) (node (lf 679955) (lf 135252212498582) (lf 1843297) (lf 3211569)) (node (lf 53330676293657) (lf 1153027620096835744) (lf 132506789388489) (lf 92369177608216)) (node (lf 22542605918217) (lf 761925) (lf 9445818463007429755056) (lf 138551351017536))) (node (node (lf 40134926016521) (lf 132503030849705) (lf 119311441764553) (lf 1157563658807279808)) (node (lf 30238247673875) (lf 68723839311925) (lf 9445746397716005126304) (lf 3260743)) (node (lf 29140078370853) (lf 56630687899719) (lf 8389501029) (lf 1572928)) (node (lf 1044928033423917192) (lf 8781650092566125265038) (lf 1859763) (lf 139652204838996)))) (node (node (node (node (lf 9798992004) (lf 139654083887216) (lf 9798992004) (lf 9798992004)) (lf 3984766962290204639244) (lf 132506252353681) (lf 1144052860663316666)) (node (lf 110512261243017) (lf 3959873587) (lf 6510321749) (lf 3277077)) (node (lf 1253401) (lf 139100905971885) (lf 1062977070778040516) (lf 3211631)) (node (lf 810742502202318980) (lf 1646665) (lf 132507192058031) (lf 138549740404776))) (node (node (lf 1543577607) (lf 385039) (lf 6241820755) (lf 1153060609606779068)) (node (lf 2951623176328392572936) (lf 12148162724) (lf 69825498701911) (lf 3211559)) (node (lf 119859250946194) (lf 1432213954629124142) (lf 9076870068535266394310) (lf 100065222246416)) (node (lf 127005338443943) (lf 119310502109321) (lf 62129789829200) (lf 125356540198966))) (node (node (lf 7305658333200028598407) (lf 26941055115281) (lf 47834259308566) (lf 141304359002337)) (node (lf 945853788618670227) (lf 483379) (lf 53332555735073) (lf 3195197)) (node (lf 1297089473536073744) (lf 4899512325) (lf 1080992019110461640) (lf 109961363914776)) (node (lf 22542538801160) (lf 761869) (lf 811091) (lf 123158724870216))) (node (node (lf 79791760605864921497911300) (lf 106114751766697) (lf 119311441666201) (lf 3227907)) (node (lf 47832447000599) (lf 11658900736126696767540) (lf 6913040483) (lf 3227987)) (node (lf 55528088969221) (lf 1468220762355195910) (lf 139104396091565) (lf 1835104)) (node (lf 483373) (lf 5436416017) (lf 17114783959) (lf 131955757547606)))) (node (node (node (lf 4630585349) (lf 12684992677) (lf 1728595) (lf 68726792364093)) (node (lf 9731940485) (lf 12550840499) (lf 1567320846489067604) (lf 3277079)) (node (lf 2214797321) (lf 4362559543) (lf 1062977070777794724) (lf 3342703)) (node (lf 30239724216359) (lf 44535120437257) (lf 140203773452495) (lf 109963242962996))) (node (node (lf 2617434119) (lf 16040468655) (lf 121510599237829) (lf 69827243663455)) (node (lf 7674566190327676371080) (lf 3691405351) (lf 140202833862875) (lf 3326247)) (node (lf 103364831690892) (lf 4362477601) (lf 9076870068535266164902) (lf 117657408552976)) (node (lf 127005875364007) (lf 8560262138234951729288) (lf 62129655382064) (lf 139650191573046))) (node (node (lf 22541666164743) (lf 62126769446953) (lf 118211661586583) (lf 141304358772929)) (node (lf 3556974597) (lf 12550824091) (lf 53332488618016) (lf 3211583)) (node (lf 12953329809) (lf 125908377215173) (lf 1080992018976014504) (lf 125354526933016)) (node (lf 92919941079177) (lf 16040730831) (lf 2056439) (lf 138551887888456))) (node (node (lf 92919001325703) (lf 132504104607917) (lf 123709622395033) (lf 3318163)) (node (lf 10256777027746147745798) (lf 12953559227) (lf 1876069) (lf 3211615)) (node (lf 10773132750418941878276) (lf 127007486189767) (lf 138554371768492) (lf 2064508)) (node (lf 1532077) (lf 53331750363153) (lf 16577650871) (lf 126458870415456)))) (node (node (node (lf 9463472261) (lf 15906218125) (lf 1522263958689046546) (lf 563017030879117372)) (node (lf 148437156880390) (lf 837769598330101906) (lf 139103053766869) (lf 3244321)) (node (lf 119307817394313) (lf 8523358255) (lf 61029808136231) (lf 3219847)) (node (lf 56627600613383) (lf 43985364631560) (lf 1144046262788341966) (lf 131953475846196))) (node (node (lf 11208302727) (lf 1071953480082833550) (lf 120960574963908) (lf 69827176546398)) (node (lf 7674638256168252833928) (lf 100617260679318) (lf 140202699612375) (lf 3260715)) (node (lf 120958896832652) (lf 140750441906352) (lf 128108608659625) (lf 131951059927056)) (node (lf 1035923583082487942) (lf 1786062) (lf 9445818464107210014896) (lf 123158187999296))) (node (node (lf 40133852209157) (lf 91882494582086001678942224) (lf 9076770979996205891734) (lf 141303419248833)) (node (lf 1243022086067339268) (lf 35738222026805) (lf 141302345441489) (lf 3326271)) (node (lf 123705863905425) (lf 116561655931012) (lf 62129722662957) (lf 139648178307096)) (node (lf 128104984289445) (lf 13893165199) (lf 2056419) (lf 125358553464916))) (node (node (lf 92918464454789) (lf 132503030800529) (lf 1008925627771322520) (lf 3211529)) (node (lf 100615582834823) (lf 16980091067) (lf 59380406698052) (lf 3318163)) (node (lf 95119098552453) (lf 127007083520135) (lf 69826572574767) (lf 105564391079976)) (node (lf 3288703013) (lf 132505178595529) (lf 8523833403) (lf 126459138850916))))) (node (node (node (node (node (lf 1106053) (lf 138553901154406) (lf 1106053) (lf 1106053)) (lf 7315234853) (lf 132506252353737) (lf 17114816731)) (node (lf 92919001391241) (lf 3691421747) (lf 16846119067) (lf 3178773)) (node (lf 819738705199775878) (lf 139101174472877) (lf 130307766132933) (lf 3309923)) (node (lf 125906229502117) (lf 1035941177416278150) (lf 1648386740300070958) (lf 125355600674856))) (node (node (lf 13221798021) (lf 7449485359) (lf 14430134419) (lf 139104127525053)) (node (lf 1187857) (lf 32988906012708) (lf 16980386013) (lf 3260709)) (node (lf 972865490711134344) (lf 1432213955031810102) (lf 131407277777095) (lf 1179664)) (node (lf 10847144912193109417990) (lf 119311039013061) (lf 62129856946257) (lf 116560447045686))) (node (node (lf 11208417415) (lf 62126769446959) (lf 52232641372183) (lf 1153061708850118878)) (node (lf 10403111059) (lf 1107986125593821334) (lf 53332690051153) (lf 3244337)) (node (lf 53330676293649) (lf 1613893) (lf 132506789388457) (lf 98966247473176)) (node (lf 26940786663433) (lf 892997) (lf 1007715) (lf 139650862661696))) (node (node (lf 40134926082057) (lf 106114751783057) (lf 119311441764505) (lf 3162371)) (node (lf 47830433718291) (lf 68723839311917) (lf 9445746397715736690848) (lf 3293511)) (node (lf 55528357437477) (lf 47833655336967) (lf 68726792429613) (lf 1638472)) (node (lf 1044931881915957384) (lf 1712209) (lf 1728691) (lf 123159664394326)))) (node (node (node (node (lf 1089541) (lf 139654889193596) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 1080987069898670280) (lf 2072701)) (node (lf 7379454313395251101828) (lf 3691405331) (lf 68725987057749) (lf 3293461)) (node (lf 2214797335) (lf 16980091061) (lf 1062977070778040484) (lf 3244399)) (node (lf 1026915284316102788) (lf 44535120453701) (lf 140203907735759) (lf 139649252048936))) (node (node (lf 2617319431) (lf 909359) (lf 6241820741) (lf 1139548160517701820)) (node (lf 2951695242168969052172) (lf 103366241173668) (lf 192422991364191) (lf 3227943)) (node (lf 12684894363) (lf 1581121) (lf 9076870068535266394278) (lf 105562780467216)) (node (lf 100616656707719) (lf 8560262142083443769540) (lf 62129789829168) (lf 126456051843126))) (node (node (lf 1122313) (lf 62125695672361) (lf 51682885550102) (lf 141304359002305)) (node (lf 3556974611) (lf 1007675) (lf 53332622934096) (lf 3244349)) (node (lf 10805780625) (lf 55531042054213) (lf 1080992019110461608) (lf 116558433779736)) (node (lf 26391030841352) (lf 486439342660157452) (lf 811059) (lf 125357748158536))) (node (node (lf 84122371432583) (lf 97318390276241) (lf 123709622493385) (lf 3252619)) (node (lf 47832446984211) (lf 11658900736126696767532) (lf 194620404039779) (lf 3277139)) (node (lf 29140078338053) (lf 1468229558448218118) (lf 139104127590573) (lf 1867876)) (node (lf 483375) (lf 7584096337) (lf 17114783927) (lf 138552827412566)))) (node (node (node (lf 303109) (lf 11611185293) (lf 5839167571) (lf 68727664902236)) (node (lf 95117487743109) (lf 12148170899) (lf 123709890978005) (lf 3293463)) (node (lf 17593863946248) (lf 8523358267) (lf 1892455) (lf 3252619)) (node (lf 56628003282983) (lf 43985364631620) (lf 140203773452463) (lf 123157382692916))) (node (node (lf 4764917767) (lf 11745419407) (lf 990910679573217476) (lf 8523833455)) (node (lf 7674638247921714299016) (lf 3691307031) (lf 123710025162959) (lf 3162411)) (node (lf 120957017735308) (lf 35738221944865) (lf 9076870067985174806694) (lf 123154966773776)) (node (lf 127005338427527) (lf 8560262142083443769480) (lf 132507192107185) (lf 109964048269376))) (node (node (lf 40133852209159) (lf 62125695639569) (lf 9076798002144061571270) (lf 141304224686305)) (node (lf 5704458245) (lf 16845856923) (lf 123710025179297) (lf 3244351)) (node (lf 15100813457) (lf 117111478853765) (lf 1941613) (lf 126454038577176)) (node (lf 128104447402149) (lf 14027448463) (lf 2023651) (lf 139651399532616))) (node (node (lf 110511187370119) (lf 132503030833297) (lf 1008925627905638600) (lf 3326211)) (node (lf 10256777044238822162438) (lf 139101174472891) (lf 59930162520101) (lf 3244383)) (node (lf 10773348923201055662084) (lf 113812943986823) (lf 1957999) (lf 2080894)) (node (lf 1532079) (lf 62127843385361) (lf 2056315) (lf 131956428636256)))) (node (node (node (lf 11074084997) (lf 8707709976289488437388) (lf 14430150867) (lf 68726725247036)) (node (lf 96216999387271) (lf 1482805) (lf 14832853205) (lf 3293473)) (node (lf 87971199107208) (lf 8523309111) (lf 60480052543558) (lf 3277179)) (node (lf 56628540203047) (lf 43985364615176) (lf 1080995317645164718) (lf 138550545711156))) (node (node (lf 13355786375) (lf 1450033) (lf 120960776315076) (lf 9445881521099734106334)) (node (lf 1204243) (lf 135252212596902) (lf 140202699579599) (lf 3309867)) (node (lf 1318945) (lf 140750441906336) (lf 132506789404873) (lf 138548129792016)) (node (lf 1035927981531652230) (lf 663621) (lf 8892402629997261095088) (lf 125357211287616))) (node (node (lf 40134925950981) (lf 91882494649641645491191824) (lf 9076798002144061472918) (lf 1157564759124345056)) (node (lf 1243039678253383684) (lf 68723839311931) (lf 9445746397716005191888) (lf 3350935)) (node (lf 123708011454617) (lf 125357748953220) (lf 8389533805) (lf 1376296)) (node (lf 792726454291169416) (lf 16040845519) (lf 2056403) (lf 126458065109076))) (node (node (lf 110510650499205) (lf 132504104607889) (lf 14967087323) (lf 3227913)) (node (lf 118207768879239) (lf 106115557138605) (lf 59380406698020) (lf 3342687)) (node (lf 125905692598437) (lf 127008023109831) (lf 69826438291503) (lf 109962437656616)) (node (lf 4094042157) (lf 114912858284177) (lf 1702429936701104186) (lf 131956697071716))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb12408c3650891 0xef215ec2bd0bb6 0xa4c16042c5897a 0x20560c082b09027) (w 0x4d240bc4170895 0x10c240cc215042e 0x115a40dc6170b92 0xae240ec5ed097e)) (q (w 0x113a40fc5230b9e 0xc840f8482186ca 0x19b433788238d76 0x17942974825800a) (w 0x5ec2b848278bb6 0x20a62f382af0306 0x20ae2ec85df0c7d 0x4b2416c4210871))) (q (q (w 0x20be09b813d05a2 0x10e2418c5d10895 0x18a2419c6290bbe 0x17b422d48358c02) (w 0x20e62fc861a906f 0x116622c85d908bd 0x10ea22fc4b706e6 0x1c4c358483b86ae)) (q (w 0x20f6276851e8d63 0x20fe300864f0c59 0x1efc420c5691069 0x210e3e287c70f86) (w 0x1e3c3c688410f0d 0x57c3b648418f16 0x211e300862c908b 0x138a424c303107d)))) (q (q (q (w 0xc34316484b8caa 0x1f6a426c64d0c02 0x1f22427c7cd08e6 0x213e427847508e2) (w 0x1402026c37b0099 0x11cc3dc48518b9a 0xde429948538f6e 0x1dac2fa82c090ab)) (q (w 0xde422e48578ec6 0x216e2fc863c90b3 0x112442ec5c90c79 0x1edc23a87bc90bf) (w 0x1f5c23a87fa90c3 0x1d9c23a876c90c7 0x219e300862a90cb 0x211a434c37b08b1))) (q (q (w 0x5443b2486b8c9a 0x21be2ed82aa90db 0x7e207ac69101e9 0x9ec1a2469184da) (w 0x21ce20384e890e3 0x21d624585570c5d 0x1a5a43bc5690c61 0x16440fc46758cea)) (q (w 0x21e60d782c28d2f 0x3243dc2970555 0xc0c316487d86f6 0x7c433c86c090ff) (w 0x220620f84388d83 0xaf2441c5ef0581 0x173c2804885835e 0x2226187862c910f))))) (q (q (q (q (w 0x1a4a445c60503f1 0x12a421c46938e2e 0x223e14d800c911b 0x1d52448c30f0555) (w 0x179c21e48938ab2 0x60c1aa8895855e 0x1e5c0af8792912f 0x226e13d81e89133)) (q (w 0x1ef244ec4ed0a01 0x1db244fc15302a2 0x155c31848a182a6 0x21a625988689147) (w 0xd12452c1530241 0x22a613d88a78cb2 0x22ae2ec85e70585 0xb0a456c6030911))) (q (q (w 0xa1416148af8bde 0x1afe35f81f09163 0x79a459c4a310d5 0x222245ac5430366) (w 0xf6c2d148b7894e 0x10a409584888b47 0x22ee2bc851e9173 0x54409448bd89da)) (q (w 0x3fc07d800c917f 0x230e2fa82c29183 0x32448c2931121 0x79a462c0fd01f2) (w 0x1ed2463c54b04f6 0xc241a248c9918a 0x22409048cb82a2 0x233e09f8338919b)))) (q (q (q (w 0x1442468c2590671 0x182c2f448d386aa 0x2356300863e8c17 0x19b246bc0650e49) (w 0x236600286bb0e2e 0x143428882190ae5 0x237618681f891b7 0x237246fc48b0879)) (q (w 0xa1c15348dd85f6 0x238e2e384fe91c3 0x7e2472c4ad0891 0x22e2473c2fd0622) (w 0x5ac28048e98c06 0x19de33c867691d7 0x13f233cc2970199 0x17a2476c4310b9a))) (q (q (w 0x5ac0e548ef8532 0x23ce14c81f891e3 0x17a247ac5f90c2d 0x15643d848f78c06) (w 0xfcc26a48f98f5a 0x23f61e883bc91f7 0x84c2dd48ff8b86 0x16ec2ba89018b86)) (q (w 0x240e30481f88aeb 0x113a482c2e50671 0x158430c490781da 0x242e11f83389213) (w 0x45a486c255039d 0xfe4269490f81c6 0x244e1a784309223 0x1248ac3e709a9)))))) (q (q (q (q (q (w 0x1f4a336c66f0cda 0x182a337c7cf0ab2 0x19c1cd460b884a 0x1e541a78798922f) (w 0x246636087148f33 0x246e3d6834f0f49 0xb0248ec3c70c2d 0xaa2479c1b511e6)) (q (w 0x6b40fc491f8526 0x248e1f9839c9243 0x9e419d492580ce 0x236646c81f0924f) (w 0xe5a494c3f509a9 0x1aec0f8492b87e6 0x24b62e384fc8d77 0x7e2497c2f303f1))) (q (q (w 0x186a498c30b05f2 0x24d621889338b92 0x23c249bc5e1055d 0x854155493984aa) (w 0x32e065829c9277 0xa761f983f90e61 0xaba49ec0950279 0x15bc287493f850a)) (q (w 0x250e24684309283 0x199e33486670009 0x1342334c0e3089d 0x3a408b49458956) (w 0x25263008640928f 0x8bc2c183171231 0xa1c15c494b8c7a 0x253e2458438929b)))) (q (q (q (w 0x254622685d10571 0x185a4a9c35b0a21 0x5ac0e649558ab2 0x25662e5861a92af) (w 0x10fa4adc2770171 0x19c4ab495d86b6 0x1e0c256878e92bf 0x108c14d85e892c3)) (q (w 0x53c20780ba92c7 0x259e03d80b492cb 0x17a24b4c41f08b5 0x18624b5c2d705aa) (w 0x259a4b6c56105d2 0xb441894967812a 0x25be04681288627 0xce24b8c0e30899))) (q (q (w 0x964393497384a6 0x24be17f892e92eb 0x10ea4bbc347087d 0x173c27f4979883e) (w 0x25f611b80a492f7 0x147a4bfc067039d 0xcfa4c0c44d0b9a 0x83c15449838602)) (q (w 0x2616109862b0bc2 0x4224c3c5790c79 0x7e24c4c009000e 0x844141498b8b2e) (w 0x26361a1833f046a 0x7e24c7c4b708ad 0xd0c19f821105ea 0x109425984569323))))) (q (q (q (q (w 0x40c213845c9327 0x12e432149958bea 0x135c22e49978bea 0x184398499988c2) (w 0xc140fc499b80ce 0xd1c289499d85ea 0x26862768520933f 0x268e024804b0585)) (q (w 0x16824d2c1630561 0x173429149a787b6 0x26ae278852e9353 0x26b6094801f0559) (w 0x26be1a182691321 0x139a4d8c5c70a3d 0x12dc27349b38802 0x126c27149b58802))) (q (q (w 0x3f40de49b78966 0x26e615f82c10462 0x18624ddc0830251 0xd8c29b49bd8ab2) (w 0x140a4e0c577137f 0xfdc1cf49c38ab2 0xd0a4e3c065138b 0x178415549c98462)) (q (w 0x14ca4e6c62d1397 0x6d415f49cf86c6 0x13b41b2852293a3 0x27562bb851e93a7) (w 0x18f24ebc9a90899 0x122c41c49d98aee 0x27762f782be93b7 0x14024efc46312d1)))) (q (q (q (w 0x7c15849e1868e 0x265e32a899693c7 0x27961b289a90891 0x1f7a4f3c5690c55) (w 0x11324f4c7e10af2 0xfc29949eb86ca 0x27be2f282a893db 0xe7a4f8c5eb0a65)) (q (w 0x179415649f3868e 0x27de11a864093eb 0x19dc00249f98686 0x27ee25c84588cef) (w 0x14e44fec5f10a65 0x1941cf49ff89e2 0x280e134892e9403 0xafa502c3f70b69))) (q (q (w 0x6e416149c99392 0x203412b8740940f 0x282e1b285249413 0xafa506c18b0559) (w 0x18043208a0f8472 0x17cc4e84a118bde 0x284e2f9881293a3 0xab250ac37d076d)) (q (w 0x12e441b493b9276 0x24003810a942f 0x286e0c982bc9433 0x269250ec5790b5d) (w 0x15dc3244a1f85b6 0x954129873c9443 0x289611882bc9447 0x148a513c0230279))))))) (q (q (q (q (q (q (w 0x17dc3174a2989da 0x17bc4094a2b8aae 0x28be10c8630945b 0x28461498a1111b9) (w 0x63a518c9030c81 0x95c4054a3386aa 0x95c3f04a358e7e 0x14fc1db47338e66)) (q (w 0x95c3984a37880e 0x15643b94a398fa6 0x1ffc12b87389477 0x28fe2518438947b) (w 0x290618382f703f1 0xd0a521c4f10a59 0x8421d4a25944a 0x1cbc12b87c2948b))) (q (q (w 0x28de1be8a36948f 0x191c32185911205 0xd0c501833e9493 0x292e181833e9407) (w 0x191632285d50c8d 0x191e3ea834f1001 0x293614982970215 0x293e0118217031d)) (q (w 0x25f2528c0250135 0x11a422f40438086 0x32e16a80ca88bf 0x22d216ac46712f1) (w 0x53c4b348b580f2 0x25f6186898492cf 0x12479c5f311e5 0x19ac00246738ce6)))) (q (q (q (w 0x1633880048cd7 0x7c2338c6b703e1 0x1af40f846b78d72 0xa46364829083e3) (w 0x107235cc6ed0839 0x1bac20e46bd8dde 0x1b2638284ee883b 0x13ba375c70909dd)) (q (w 0x1c1c27746ed8e06 0x13be38084ee8ddf 0x17fa380c71f0bfd 0x1c6c2ff47038e46) (w 0x17fe39085fe8e0b 0x1c2a379c7190de5 0x1c6433847078e32 0x107638c841c8ce3))) (q (q (w 0x1a22277c71909dd 0x1c7435146898e3a 0x1b3638e86cc8d47 0x1ada335c71d0cd5) (w 0x1c7437646b78e3a 0x1c1638e87048ddb 0x1a2a33fc7170cfd 0x1c5c352468b8e2e)) (q (w 0x1abe38b86ae8d4b 0x1ae2371c7170dc5 0x1c5c36446b98e2e 0x1a9e38986a68d93) (w 0x1b92384c7130e21 0x1c4c00246e58e26 0x7c638981f0800b 0x1a3a340c6fd0d01))))) (q (q (q (q (w 0x1bf434f468f8dfa 0x1b9e37e86e68d3f 0x19ca37dc6fd0df5 0x1b7c36e46738dfa) (w 0x1aae36f86aa8dbb 0x1b4a35ac6df0d69 0x23cc15e46d38dbe 0x187c2ab85128dbf)) (q (w 0x10ec24585e30dfb 0x5ac281470b887e 0x5ac44382a68e23 0x1c5e25d83bc8e27) (w 0x3238cc077146d 0x10e421f842306ae 0xd541dc471b8946 0x63a38ec4070a8a))) (q (q (w 0x1c7e156893b003e 0x6c4390c5f30a65 0x221e25a87168e47 0x15c4479c21b0c59) (w 0x20cc21c85df130b 0x83c0c848338946 0x6cc2a188b503ca 0x60c14b82ac8323)) (q (w 0x9642ac8a04916b 0x101c2a583b6946f 0x1e541b2879a94a7 0x295e300864294ab) (w 0x113c20d83670cd9 0x15e43cd4a598896 0xd3c3eb4a5b8f3a 0x3f40064a5d9006)))) (q (q (q (w 0xa4c0c082ac94bf 0x26164c2862894c3 0x298e25d840109bd 0xa9a532c4230019) (w 0xd1c21e4a6782d6 0x26f42e58a6694d3 0x29b60a288fa94d7 0x29be1588a4f0279)) (q (w 0x29c627f85c70c2d 0x1352539c3f3073d 0x58c2804a7587de 0x29de21885cd0562) (w 0x222a53cc2190ae1 0x222e318862d0426 0x29ee0cb819d11b1 0xafc0b181930395))) (q (q (w 0xaaa53ec293123e 0x99c0fc4a7f852a 0x13c05e4a8184e6 0x7040b18a4f03a2) (w 0x2a16072866c9507 0x16cc27b86370ba5 0x19cc06283ef0b6a 0xabc142831f0d7e)) (q (w 0x59c0b68199032a 0x4540e881cf02c6 0x15c42f0862e8c6f 0x4f45278099055e) (w 0x2a262ad85ac950f 0x2a2e1f784cf0c76 0x3da546c19b1341 0x16d2547c0050d2a)))))) (q (q (q (q (q (w 0xcb243ac4d510ea 0x18b2548c6b70daa 0x18ec2694a938bee 0xce254bc5b3152b) (w 0x18dc3b74a9984aa 0x66406888d88c6f 0x7440e7816702da 0x2a76540872c9537)) (q (w 0x2a7453ec5f514f9 0x50c53f833b0c6e 0xfbc54b4637827e 0x2a7653f8a80952f) (w 0x1dda31bc637152d 0x18de31b8a9f8c9e 0xfbc550c48d09a9 0x2a960ca86ba9547))) (q (q (w 0xcfa31bc6370ed5 0x69c0e54aa7827e 0x18dc5538a969553 0x155c4338776952f) (w 0x295a555c3ef0b6a 0x122c4514aad8bda 0x2abe26a85b51147 0x7be19381ef0655)) (q (w 0x16d2193c3ef155d 0x2a5c555432b87de 0x5143b246378c6e 0x2aae1f78874952f) (w 0x2ac654b8aaf8c02 0x2ac2559c163055d 0x2a5c1934ab18c6e 0x16942628ab10cc6)))) (q (q (q (w 0x181431643278c6e 0x2ac60f886d08c6f 0x8745284ab585e2 0x18bc09e843d150e) (w 0x293c1574ab78952 0x2a1a55cc4a9027a 0x2ada55dc7270952 0xaaa55bcab90bc2)) (q (w 0x107c55b4ab98526 0xd7a55bc5a50382 0x178423282af004e 0x12a43168439087a) (w 0x82c55a4abd883e 0x2b060cd8522957f 0xc9a561c3731039 0x28ac31e4327861e))) (q (q (w 0x2a2a562c5ad1457 0xd3c1cf4a8b891a 0x66415c4ac780ce 0x2a2e545876e9593) (w 0x2b2e04a807f0179 0x1ddc3b2864f0681 0x2b3e3278a56959b 0x4fc12a823f1599)) (q (w 0x2b462ab85ac959b 0x2f2545ca8b1599 0x25403f83bd07fe 0x2b36448876280ff) (w 0xc3c3b48a8b064d 0x2b4e0aa87269517 0x9543b24ad584ae 0x1dda56acad515af))))) (q (q (q (q (w 0x2a8c3b44ad9907e 0x3a45424a8b9516 0x38256dc2b9150b 0x7340b68adb051e) (w 0x19c08b4add8d16 0x2b862bc85ac95bf 0x2a2e5458ab70ed5 0x2a2a55bc4651119)) (q (w 0x2b5a545c32715aa 0xc9e1938a8b0606 0xd02545c55909f9 0x2b5e11f8ad5827e) (w 0xbaa571c5f91379 0xb2c572c6710d96 0x123c573c61f0c2e 0x4fc19d4ae98ab2))) (q (q (w 0x2bb62478a7495d7 0x123c5384aef8f66 0x55451a4af18ab2 0x13542d5861695e7) (w 0x1aec579848f0bf6 0x16c02a80d10cda 0x93c12285a5022e 0x16ac07188568b57)) (q (w 0x2bac19d8aef0526 0xcea2d5c327047e 0x16ac399885782aa 0x16ae180823f0b4a) (w 0x185c2e5810f0571 0x123c57885590386 0x1dd2399c7750ede 0x1aea399c73315da)))) (q (q (q (w 0x13fc0e481c315ba 0x1da2575c5c70bf6 0x16ae19385ab0e66 0x1f143df8ae90f71) (w 0x954122824f0b56 0xcaa2d5c327053e 0x7c436c47338ab2 0xb24577c32915d3)) (q (w 0x2bd6399876e95e7 0x16ac1938af78eea 0xb6c48f87a48b57 0x58c0e489bd073e) (w 0xd1c27e85030b8e 0x107c21c843d08ca 0x941af4af98ab2 0x2bf609e843d15f7))) (q (q (w 0x4fc20f888108ca 0x10ac57589bd05b6 0x2b9c24584cd15f2 0x954122824f0ab2) (w 0x10e2575c775053e 0x107c3db8af988ca 0x29d62488a7495ff 0xc9c3b7877515d6)) (q (w 0xa342e945ab8b56 0x2c062fd861a95d7 0x1922581c6730d51 0x16ac57b4b058bda) (w 0x27c05d45ab864e 0x7e400683a7075a 0xa5c57e8439087a 0x26415785e7052a)))))))) (q (q (q (q (q (q (q (w 0x55409e8a4f012a 0x122c24787d90602 0x93c39a87bb15ce 0x8fc12b8255048a) (w 0x1fa42ac81c1053e 0x16ac3f487ef0e66 0xc7c35b4327864e 0x80c1d3c25f0d8a)) (q (w 0x2bde1a98a768b57 0x2bda583c6590ee5 0x193c4334af7861e 0x2bde57b87749613) (w 0xc3c09f88a70ee5 0x23b2453c1450eca 0x196455e4b0b86a6 0x2aee18187691576))) (q (q (w 0x2bfa55ec143027e 0x2af40a287b90952 0x2aea55ec775071a 0x2bfe0a1813f0382) (w 0x107c254830f15f9 0x51409f8aff0f72 0x2c3e0b181cc961b 0x97c588c6710d85)) (q (w 0x2af458687749627 0x115a55ecaf70382 0xef2586c5f106f2 0x116424e8b1586e6) (w 0x1e9c20f84650872 0x2ade20f8ab6962f 0x2c66333868701c1 0x2c6e20f846508b5)))) (q (q (q (w 0x2c7e2fa8b1d8ed2 0x2c7c58b831b074d 0x724112811701c6 0xefc1e1850303fa) (w 0x235258bc4ab07e2 0x17c42c48b1f8c96 0x2c863d887af0f6a 0x45c2fa80e31639)) (q (w 0x140c27681c91642 0x12ac1df83c309fa 0x45c0e382b8963b 0x19ac37a84b09643) (w 0x5b459080e501d2 0xf0c27e85030b9e 0xc9c58b8b1d077e 0x2af426884d515ee))) (q (q (w 0x2c5e1f4876695ef 0x38249fc163127d 0x19dc3744b1d8d1a 0x2c8e0da88dc9643) (w 0x2022592c64b1559 0x8e446e4b239646 0x2ca62f68642964f 0x19cc595c3150d7d)) (q (w 0x135457b8b16965b 0xbfc5244abd957a 0x3257bc653067a 0x20ec58bc1050206) (w 0x20ee20f84651636 0xcea55ecabd0ee9 0x4fc3b28b1b8602 0x2cc611f8b2f828a))))) (q (q (q (q (w 0x3de07b800101c1 0x2c2a599c1ff0c3d 0xb7c5804b0b8aca 0xefc4968616966b) (w 0x13dc2e94b378aca 0x2cee59b84d49673 0x148a55ecabd1662 0x13b427f4b31806e)) (q (w 0x2cfe49782b0967b 0x2c6a598c0351661 0x19b43634b41827e 0x2aee55d87749687) (w 0x2d161df83c30a05 0x27f629f837913f9 0x170a5a3c2cf0651 0x13b427e4b498b12))) (q (q (w 0x2d3646e82ae9697 0x2cfe1498b3f0f8a 0x2d3e23f84bf0779 0x1ecc3d186590f61) (w 0x1a2424680e096a3 0x884060825f0d8a 0x7240b68b3f022e 0x38614f816303fa)) (q (w 0x2cfe1e283cb0a05 0x2b2070c4c901c2 0x2a3c0198b53879a 0x45c59f80c102da) (w 0x132426380e100c2 0x10b4062841c8067 0x174c276858281c3 0x18f4166870701c2)))) (q (q (q (w 0x97c58986c30bfa 0xafa070c22503fa 0x732383c2930bea 0x3843838193022a) (w 0x134a070c3270286 0x107c57c4b558782 0x2d5e18782b095f3 0x2d525acc193058d)) (q (w 0x2af45a8803301c2 0x3943354b5b864e 0x45c3628b5d81d2 0x7f40e4816d04be) (w 0x1a0c04e8b5296bf 0x45c07480e50cd6 0x2cfc0e4816d16be 0x13f2263c4c9098e))) (q (q (w 0x2b742e7842f0b56 0x1b1c0e181c90572 0x1b145ae81fd04be 0x16ae0fe816d04be) (w 0x2cfa56ec2b70399 0x16ae11281430b56 0x2d525a9c70f0b05 0x2d6c11284c70b56)) (q (w 0x2d6e55e8327053e 0x1ecc3d18303154d 0xc9c14f85ab01c2 0x38655e84c916b6) (w 0x131a019c0330ec5 0x18b2019c033044a 0xc0c263c2af0bc2 0xc9c0198b548b57)))))) (q (q (q (q (q (w 0x2c72019c0e1157a 0x30418b81f1091a 0xa7c0e4816d022e 0x2cfc1258241028a) (w 0x1f0a019c033157a 0x2032070c64b0c9e 0x38607087c70cb2 0x202c3e28653101d)) (q (w 0xc0415840e181c2 0x2d561e584fc963b 0x2b625adc5890c89 0x1d9424587750606) (w 0x14b256ccabd0066 0x162429f8b5d86f2 0x2d86325877296bf 0x1ec25b1c4ed1661))) (q (q (w 0x2c8a5b2c7b50c96 0x17d414982c716c2 0x10f25b2c2b116ca 0x2c9c4a44b67883e) (w 0xa4c26382c71646 0x2d8c3b185f50eea 0x1dd2591c0e3151e 0x38c5478b6316ca)) (q (w 0x122c1938b230182 0x5b40b18033157a 0x5140e481170182 0x102c1d9403395b2) (w 0x2af40198b3e9647 0x2c9e18a86ba8067 0x45c07280e91659 0x92c12081c902da)))) (q (q (q (w 0x51455e8033167e 0x155c314403395b2 0x2cb6033839c95b3 0x2d962b381ff0c31) (w 0x1862308c6111671 0x2be43b44b39925a 0x30458c4b698ece 0x2db6013800c96d7)) (q (w 0xe7a5b7c06716d1 0x238c5b24b7187ea 0x12440194b658ace 0x6d41634033957a) (w 0x2dce02a8946957b 0x732019c0330edd 0x80c5994b75802e 0x19242c486649667))) (q (q (w 0x16c0e84b778c86 0x20ec3ea405b82da 0x216241dc5f50fc6 0x2daa5bcc41f08ca) (w 0x2dee0e78117006a 0x2df614f805b16de 0x17d44094b7f8916 0x2dfe0198b7e9703)) (q (w 0xd025c1c6530681 0x240964b8584fe 0x293c0c78b878276 0x2e2e13481f89713) (w 0x1da25bfc48d16fd 0x2da41cf834716ce 0x2dfc24584cd16de 0x2e2c1808340899b))))) (q (q (q (q (w 0x18c4444856d0c0a 0x4fc3b983010cb2 0x13342478a970eea 0x1336193848b16fe) (w 0x11625b7c03316f9 0x58c2814b7d8956 0xefc1e188ec96ff 0x2df25c7c4d5171b)) (q (w 0x2e3a5bec0e306c6 0x2dbe5b78b91899a 0x19c1a78b8d073d 0x6542b28ae69727) (w 0x7440b381cf028a 0x9fc3964b9580ce 0x1c1e3838b978f62 0x4fc14f8b951636))) (q (q (w 0x19c0e781930286 0x1f8c20f8afc9637 0x2c6c09f830115fe 0x2dbc54b8b69071a) (w 0x2bfe1938033099a 0x1d8a5b4c2c91535 0x2e6e1808b99923e 0x2b9c27d8b691269)) (q (w 0x7440b381cf032a 0x50c3838b2e96d3 0x2cbe27d8a768e0f 0x73c0c98b690e0d) (w 0x51414f8707822a 0x1d0413f880c96d3 0x2e7418f8a9a973b 0x73c0b18b9b032a)))) (q (q (q (w 0x229c41f811503a2 0x50c5b483010eea 0xc9c5b78aff152e 0x2cea54dc4cd0066) (w 0x8a455f4aff899a 0x2afe16481cb0a06 0x1bcc258831d1569 0x2afc0b382f10d96)) (q (w 0xa7c19c83bf0592 0xcc3b284d509a2 0x2dea178caff099a 0xa7c5bd46f380ce) (w 0x71408882b8957f 0xf0c27e85030b9e 0x2ae43b18aff877e 0x20ec57f87b296d3))) (q (q (w 0x20ee2558b690606 0x2cec41d805b157d 0xbc437984d509a2 0x1334019829f00b6) (w 0xbc656183bc80b7 0x2352379c4eb0a01 0x2e4402d483b8b1e 0x2ab65a78aac80b7)) (q (w 0x16a55fc26b03f1 0x29f45cb4aff952e 0x29f60a18b410602 0x107c3b3846505e1) (w 0x2e543b4849f0eee 0xa7c383829f14fa 0x51454d84cd064e 0xbc60198aff00b6))))))) (q (q (q (q (q (q (w 0x3843ba8aad0eed 0x51454d832705e2 0x28405d42f180b6 0x2860068073077a) (w 0x1fc54182af052e 0x1d9c3938a9d0816 0x1c9a03fc65f093e 0x183c03f8773170a)) (q (w 0x7042628abb0c66 0x1fe2158143027e 0x1da408a8b2f03a1 0x1c1e18085f90c2e) (w 0x1dcc393827f114d 0x1fc38381430eea 0x2c6c55d407f8602 0x2bfc178807f1726))) (q (q (w 0x2a6c02d813f0286 0xcc19381c1099a 0x16e32588468067 0x1dba03fc0e316b1) (w 0xf0c40d40338066 0x92c35f42f1877e 0x6d429743278482 0xcc3b544cd8b1a)) (q (w 0x2bdc13a8a488067 0x2da383c6530bde 0x177432440b7814a 0x18043258642914f) (w 0x2a0e20f846094fb 0x292254dc6050c5d 0x9a45184a9d8ca6 0x14da518c65304ea)))) (q (q (q (w 0xc0455c4aad86fe 0x2bde0cd81cc9577 0x2c3257fc4150861 0x7e258dc465083e) (w 0x1814299852d0472 0x18c4316856d0bba 0x2d061bc83b6965f 0x245a7c35f0875)) (q (w 0x2dbe302862a96d3 0x41a5bdc58d0a69 0x2e4622d84570092 0x14b25c9c3470735) (w 0xc3c2634b958bba 0x2e6e2ac85b4972f 0x19225cec48b09a1 0xfc426a4b9f87b6))) (q (q (w 0x2e2e13a8b8a9743 0xab25d1c3f509a5 0xd8c2304ba58bc2 0x123c3d94ba781c6) (w 0x29dc16d89349753 0x123c2ac88ec9757 0x2ebe13580b8975b 0x11625d8c2e70671)) (q (w 0xd841da4bb386f2 0xedc01083ae976b 0x2ee61b083ae976f 0x2eee1bd810508b1) (w 0x15d25dec4270019 0x24c415545758b1e 0x2f063748370977f 0x13f25b8c06316e1))))) (q (q (q (q (w 0xdb25e1c34b0aca 0x68415c4bc58072 0x1aec3398a85178f 0x7405c4bc98d7e) (w 0x6a415f40b98176 0x2f3625e84569797 0x14825afc5ed16bd 0x17dc2e386490aee)) (q (w 0xb9430c4bcf8c36 0x2f4e1ed838697a3 0x4b25eac4970779 0x1a540794bd7818e) (w 0x50c5d14695800a 0x64c07182bc9747 0x2f6e1fd84e697b3 0x325eec3d90715))) (q (q (w 0x196c5254bdf80ee 0x2f8e2f7894897c3 0x11225f2c6570c51 0x128c21f4be78956) (w 0x2fae2b4862897d3 0xcfc17b8b8b0685 0x2eae1a78baa97db 0x2ce2503c5f3140d)) (q (w 0x2fc61a78bef8ab2 0x26425f9c1010245 0x28c2512c655144a 0xe1a518c5eb0b12) (w 0x116c22e84b7007e 0x27b601e89ec97eb 0x116a5f7c2e517dd 0x38c2254bf78202)))) (q (q (q (w 0xcf42db8b0897f3 0x16de4a485911482 0x2fb25fdc64f1291 0xfcc2694bed8cb2) (w 0x2ffe03d812897fb 0x2672600c3f90b69 0xfe426a49f993f2 0x301603d800c9807)) (q (w 0x63a4a2c13f1289 0xe5a284c0270a12 0xec0944c0786ca 0xd5c5194c098246) (w 0x302e4fa85109467 0x10f2606c93b031d 0x9cc19d4c0f8842 0x64c4d488109823))) (q (q (w 0xd9441080e3057a 0x15ac0c3850e9353 0x30561a78a769827 0x143a60bc3f3099d) (w 0x10542254c1989e2 0x28ce519843e9837 0x20fa60ec0470379 0x3260fc3090952)) (q (w 0x3b42254c21808e 0x39c07586769847 0x309e109833c984b 0x30a60aa8a810689) (w 0x240a615c347086d 0x30b63228643141e 0x30be2378355086d 0x2202519c46f1465)))))) (q (q (q (q (q (w 0x18c4e24c3188c6 0x28ce51982ac9867 0x18c261ac2310379 0x2ccc19c4c378946) (w 0x101c2734c3985ce 0x30f6076844c9877 0x29aa61fc4f10bd1 0x2040944c4185ca)) (q (w 0xaac14b8b6c9887 0x311e21e8c458562 0x16443224c498602 0x313623884389897) (w 0x313e203846909bd 0x1c02628c357087d 0x1034272470183e2 0x14b262ac65718a7))) (q (q (w 0x17ac2ca8c5786ea 0x316e0c182b098b3 0x31762f585890c7d 0x191262fc4010779) (w 0x318e2c78c618976 0x632632c5f108b9 0xc243184c678432 0x31ae13d88ca98d3)) (q (w 0x2162636c08d0249 0xc2431648598be2 0x31c61aa843a98df 0x2ee2639c4a90c5d) (w 0x180445b4bb9976e 0x31de27888d298eb 0x7609e801d0241 0x31e622d83d908b9)))) (q (q (q (w 0x207263dc14509a1 0x12422d4c7d86fe 0xe0422c4c7f88ae 0x320e2b4850e9903) (w 0x137a642c04708b9 0x45a643c3e70956 0x1d40f34c8980c6 0x107c233888c9917)) (q (w 0x17542ef8c7e991b 0x196c0af84e2991f 0x324e1808c5a9923 0x10fa64ac27b0b89) (w 0x21a41de4c9786aa 0x108c21c486988be 0x2dbe2b48b6e9933 0x320625b80ff1901))) (q (q (w 0x15ca434c0ff10d1 0x108c6384c9b843a 0x327e2788510993b 0x482456c4b31159) (w 0x181c2444ca1809e 0x20c1d84ca3896a 0x17c41bc8534994b 0x24261738908994f)) (q (w 0x32a612c83f70b65 0x31fa655c21b0ae5 0x9542d94cad884a 0x32c617282a6995f) (w 0x1c7a659c42710b1 0xc3c43b471f811a 0x180418789e6996b 0x32e61fe85c2996f))))) (q (q (q (q (w 0x145265dc68b0d9d 0x164c2de4cbd82c6 0x33060e08550997f 0xec2661c375076d) (w 0x3fc22c807707a6 0x331e03b8120998b 0x325a664c38708ad 0x123c2184ccb88e6)) (q (w 0x333e2338880999b 0x1432668c42508b5 0x319c2864cd38bc6 0x48a633c5e30a22) (w 0x155c2da4cd582a6 0x195c43b4cd78c5e 0x15a4325862899b3 0x64c2914cdb8c02))) (q (q (w 0x337e251843699bb 0x25a2670c1b10585 0x309c43349698bea 0x309e14982ac90cf) (w 0x492340c68100d1 0x12ec41d471f8e3e 0x338e35781a69077 0x10a6214812b0199)) (q (w 0x15d2672c183184d 0xae22bac6510802 0xe0c5de4ce79062 0x2ef62f8845908b6) (w 0xae418a80c111b1 0xa541544ce98632 0x9843484ceb8306 0x163413285bc8d23)))) (q (q (q (w 0xafa676c63111ce 0x105c2264cef8be6 0xf6c01f838a99e3 0x14b21c5c3af0772) (w 0x17c41c24cf38bd6 0x2de267ac52f0a62 0x17cc4774b798be2 0x16242f5853491df)) (q (w 0x33e6013818c99ef 0x147c291822b0345 0x33f6278872299f7 0x33fe1ce811309a5) (w 0x1d0a680c1470e4d 0x239c54d4d03828a 0x36c33b4a9b83f2 0x123c49a4d0581a6))) (q (q (w 0x19e621186789a0f 0x22b624c84251159 0x1f82684c3fb0779 0x1862685c0d90952) (w 0xef2686c61b0796 0x10945e64d0f893e 0x11cc0944bcd8bda 0x48c04484769a23)) (q (w 0x11ac22c4d13823e 0x14f467e4d158202 0x3c4564817699fb 0x1afc35d86730d4a) (w 0x174c68287029a2f 0x187a68cc4170a36 0x1afc2498d1b840e 0xa9c06d80d30ce6))))))))) (q (q (q (q (q (q (q (q (w 0x1c0268cccf11a32 0x174c68c82e305ca 0x1c0667884170a36 0x346611d83e30b3d) (w 0x346e1748d1b054d 0x27e468ec5e11391 0x17bc32a833f133a 0xae401c844c93f3)) (q (w 0x276c21e4d1f81e2 0x21e2690c2ab05b6 0x12e468a4879820a 0x34962ac8a709a47) (w 0x112a4d5c1b51355 0x179c156485d90ba 0x34a62b8862a9a4f 0x31c2695c1871281))) (q (q (w 0x2522696c41f08ca 0x18ba697c5890bd6 0xce4245855705b6 0xfe40a384d50b6a) (w 0x13c45ae4d3184b2 0x34ce1e3839696bb 0x34d62bb84ab0c89 0x18f269bc5df08c1)) (q (w 0x2dea69cc5f9095a 0xf4467a4b7b835a 0xbcc6754d3b8a62 0x34f603a811e99d7) (w 0x15dc2d64d3f81fa 0x350e1aa843c9a83 0xafa65cc58f1971 0x11d44394d458532)))) (q (q (q (w 0x351e184833e90e7 0x25ba6a4c21d0ae1 0x23423b496f88ea 0x10f26a5c123023e) (w 0x12a43164d4d8bbe 0x354604681209a9f 0x31ea6a9c3d309d1 0x17cc4d54c7b895a)) (q (w 0x113c4e0885c9357 0xaf415f80e30bca 0x51419c49c18be6 0x228e16d88a29aab) (w 0xd72659c0fb1965 0x11b442c4d57804e 0x107c2318a3e90b3 0x356e1e3839e9ab3))) (q (q (w 0x34ba6aec4a50871 0x11cc64e4d2f8c96 0x32ce2368cb2993b 0x1c6238ec46f0e39) (w 0x1944531471988ea 0x21e62fa887894c7 0x2dea65bc64b196d 0x12744164b7b8a82)) (q (w 0x1c6e237871a905b 0x21a2585c4931615 0x384421486988da 0x64600381909087) (w 0x280a53ec5ef14f9 0x5444fc4d5f8ca6 0x2d960fe8b6493f3 0x30b2512c1591449))))) (q (q (q (q (w 0x17ac5bb4c2d8bde 0x16de32985b696ef 0x33b2519c93b1465 0x175c29a4ced8a82) (w 0x108c5b445318a62 0x64603c81908a6b 0x2cda5b4c3c11719 0x124c1784b378782)) (q (w 0x2e3627688ea85e3 0xef265ac4a71969 0xc3c4e64d618b26 0x235c3a64d638952) (w 0x228c38848d79336 0x4f24cdc7131226 0x359e3188d659a92 0xb240608b3111b1))) (q (q (w 0xae40e582a7044a 0xa9a6b4c19b050e 0xa1c6b481cb03fe 0x66c0e680110336) (w 0x35ae0b58d6989da 0x1c3c35d855d0b09 0x35be37585d29adb 0x35c60ce80550399)) (q (w 0x314a6b9c64d11a9 0x66c15c4c538ca2 0x180c25088889aeb 0x106c073844c9aef) (w 0x147a6bdc3651af3 0x35fe2768d7d86ca 0xe5c6c0c41514d1 0x17bc2f44d838892)))) (q (q (q (w 0x18c26c3c6011b0b 0xef26c4c56d061a 0x11bc26f4d8b8932 0x39c2254d8d880e) (w 0x12940ac84e89b1f 0x364632e840708de 0x13f26c9c48b09a9 0x36562e6834b0ab6)) (q (w 0x11826cbc3a10871 0xae26ccc5ed084a 0x10c26cdc0ef051e 0x3726cec493123a) (w 0x5e26cfc6670d0e 0x3ec0914da183fa 0x36960768ce69b47 0x4a2606cc0d0559))) (q (q (w 0x2c726d3c47102be 0x12b43bb4da98302 0x1a426d6c76b1b57 0x20e43bb4daf85e6) (w 0x36ce5fe87729b63 0x326dac5970a61 0x98415582971916 0xa5c0d5800c9917)) (q (w 0x165c3244db78556 0x13442558dad1b73 0x36f61af843c9b77 0xcec09f8dbb0916) (w 0x9846db8c8b0a9a 0x316c23384731b52 0xaac2f385e10bb6 0xaac14a81f90602)))))) (q (q (q (q (q (w 0x322e18082b102f6 0x322c0a8827b0675 0x36b42684c8b8602 0x36ee0d581de9b6f) (w 0x1db26dfc8e31379 0x36ec0fc4c8b9916 0xa5c00680750d22 0xac415682ff05e6)) (q (w 0x75445f4dbb9b52 0x29c26e0cc8b1b76 0x58c3ba876f1476 0xd7c46384390916) (w 0x3403a8dc10306 0xa5c64585e70876 0x28ee6dd8da90556 0x3fc51d8b091b6d))) (q (q (w 0x231c09f81250ae2 0xd7c2458c0900ea 0xa5c21d8439001a 0x322c6d482ab0bce) (w 0x36ec0bd81830eda 0x190c6d64a3b9b82 0x322e2ef85d90956 0x14da51dc3011475)) (q (w 0x1f4a4c5c5eb1316 0x138a6d4c3f907ea 0x123c2674d539aa6 0x3bc0788d9e9b6f) (w 0x129c3174dbb81da 0x17b425c84609b83 0xec01f84589b87 0x17c41bc89929b8b)))) (q (q (q (w 0x371e374836e9327 0x10f26e4c4030779 0xf042684dcb8bc6 0x1acc0d24dcd89a6) (w 0x11fc2604dcf8ce6 0x1fa463b87ea9ba3 0x14ec5ae4c778f96 0x19cc35981a296bb)) (q (w 0x37561f987ca9ba7 0x13c40d8853d0a5d 0x3766096813a9baf 0x19ea6edc0090046) (w 0x377e0368ddd8cce 0x68a581cb0302ed 0x16ca6f0c6bb0d5e 0x12841de4de387e6))) (q (q (w 0x379e23f83bc9bcb 0xae46f4c5cf0a41 0x116a6f6c19b1bd7 0x37be21385f50206) (w 0x4f26f8c5e10c51 0x4826f9c21d0436 0xb026fac0ff1b8a 0x37de2f385d90202)) (q (w 0x2c0a4b4c10112d1 0x2ca581c2a7002e 0x37e603d8a81012e 0x37ee10d82130681) (w 0x37f61a782a50a05 0xd941b38d050dd5 0x38060b882a69bff 0x367a701c46d1199))))) (q (q (q (q (w 0x17cc6704e058182 0x381e239843e99c3 0x17cc6eb4e0986ae 0x382e01f83849baf) (w 0x742706c5390a5d 0x12c2964e0f82d6 0x66c4e94e118a5e 0x385608082c29c27)) (q (w 0x300a70bc19b039d 0x58c4cf4c038286 0x386617086be933f 0x307615f8c1d0581) (w 0x190270dc061039d 0x19c4f94e1d8bd6 0x388633b8dc69c3f 0x19a616383630cd1))) (q (q (w 0x30f2711c5f30a6e 0x3b4712c2b90ba2 0x143c67c850c9c4f 0x38a620d85d299f3) (w 0x174a715c0c50ba5 0x3bc2254e2d8c72 0x2fee2f58bfa9c5f 0x49a718c065039d)) (q (w 0xa4c6064e338202 0x22062518880981b 0x378471ac2e31c01 0x27864f0843c9c6f) (w 0x13fa71cc01702e9 0x3d271dc2050416 0x377403540f58cd6 0xdac07889d680d7)))) (q (q (q (w 0x3776102833893af 0x5d471ec6a50d75 0x390608082bc9c7f 0x1a52721c06703a1) (w 0x12c6424e4581a6 0x391e48c8584990b 0x1452724c04b070d 0xce2725c1d903a6)) (q (w 0x5ac59e4e4d854a 0x17e430c4e4f8ab2 0xd9467f844e9ca3 0x12b45fe4cff87e6) (w 0x395625684ce9ca7 0x1141c34e5787e6 0x396e0678bc89cb3 0x12b44834e5d81aa))) (q (q (w 0x397e2478baa920f 0xa9a730c4ad1351 0x645b54e638512 0x399e5b186729ccb) (w 0x39a60ce836b1451 0xfa41cf83c509a9 0xd2c5aa84d49cd7 0x15c5a14e6d87d2)) (q (w 0x386a5a1c25d00ba 0x124c30b4e1b8452 0x39c6033839e9cdf 0x73a739c40909c1) (w 0x6643364e758452 0x3b440b4e778d76 0x39ee1f784d29cf3 0x39f62fd82e10c31))))))) (q (q (q (q (q (q (w 0x2a2a73fc57d0d75 0x16b2740c4ed069e 0xe5a741c5b30406 0xbc7124e858696) (w 0x1ab2743c0ed0062 0xf042da4e898d6e 0x185c1e085ac9d17 0x3a240d24e8d8abe)) (q (w 0xfbc2af85ac9d13 0xc7418b86be9d1f 0x3a4e20b8d9c9d23 0x10fa74ac1651d21) (w 0x129c6344e978042 0x7f41534e998cb6 0x3a762458e569d37 0x148274fc34f0e25))) (q (q (w 0x3a862bc89870b8e 0x2ea751c19b1b35 0x12445d045b98b72 0x3a9611785b29743) (w 0x275a753c0f10cd9 0x8bc2904ea98342 0x6643394eab8452 0x31b62368c6c9d5b)) (q (w 0x48a757c20b0b69 0xd3c4284eb182a2 0x3ace01c81ce90a3 0x381275ac36f0062) (w 0x205c2248eb7806e 0x1be42574eb9882e 0x3af607886769d77 0x1afa75fc64d14ad)))) (q (q (q (w 0x19cc11482c9040a 0x3ac19c81cf03a2 0x5e2760c10f0222 0x73c0e581151bba) (w 0x16cc1e185ae9bbb 0x1aa46ee851d1d87 0x3b04226836b0ce6 0x95406880d7082e)) (q (w 0x19dc1b5844c9d8b 0x157c2da4ec7984a 0xb46784ec985e2 0x6760ce836b039e) (w 0x10c2148c2cd0521 0x1fe25aac35316aa 0x2e5a678c7fb14fa 0x174a5cbc657094e))) (q (q (w 0x19cc35f85fb059a 0xb3606880d7082e 0x1eaa765c2290395 0x13b45aa4cf199e2) (w 0x3aca767c4171d9b 0x309433b844d00aa 0x73c11481a6984b 0xdbc2264eb38222)) (q (w 0x105c75a844c9da3 0x105c61286e91d82 0x2b1a769c0d101ae 0x2da67698ac796d2) (w 0x1db476acb970ee9 0x205c08881cd02c6 0x58c76a8cf09daf 0x3a447688111039a))))) (q (q (q (q (w 0x1ab40d38ed70956 0x19dc33586730dd2 0x92c06880d7082e 0xcd408b4cf18482) (w 0x33c40758ed580aa 0xb7c30c4cf196d2 0x1aec0e685c709ee 0x19ac35681a7059a)) (q (w 0x35c08880eb0cda 0x13de120824b01a2 0x13dc2268ed51c41 0x34406b841719e2) (w 0x1dca27bcac716d2 0x1ab47598b6984aa 0x2692678c0eb0cd6 0xe440581cd061e))) (q (q (w 0x3b4c710825500aa 0x105c678844d158e 0x3b3c27b80d101ae 0x12345c744f79616) (w 0x13de3af84f7028a 0x10c24d2c5670c31 0x33c62468b8f86a6 0x35b435d81671679)) (q (w 0x19b418a83190636 0x38826b6ce69151a 0x2b1e06880d7158e 0x66402a8335039d) (w 0x3446b68ac716e6 0x1d7c20b8c3d01ae 0x89473a44f789ee 0x74411181a69adb)))) (q (q (q (w 0x126c1de4eb3839a 0x3b5601c81cc9da7 0x3b5e0758055089a 0x113435681111d65) (w 0x105c76b8ac70cd6 0x1d9276cc0d101ae 0x3b640b18b1d09ee 0x1b541944b1d9d9e)) (q (w 0x8bc31d828d1db3 0x39a454682b90cd6 0x35c07688170336 0x173c5aa4a8d81a2) (w 0x30f45468ac71a3e 0x1d7c27b8b1d082e 0xc0c32d89cc89ef 0x2a362fb863c939b))) (q (q (w 0x2034563c6571969 0x1db258ec8030ff6 0x1ed25aacb1d10d6 0x32d63d687b1196e) (w 0x69a734c5fb0c31 0x36840bc81cf03d6 0xc9c7604edb9d66 0x39c0758673062e)) (q (w 0x7b40f5832c9d83 0x129c3b6432d82f2 0x1dd25aac30f16aa 0x146c1258b55059a) (w 0xcb40e681d1032e 0x1d946e68ec51d82 0x1ab436a86a91db6 0x43c088866b0ce6)))))) (q (q (q (q (q (w 0x3b427b829f01ae 0x112440b80eb01ce 0x196c3b642cd882e 0x2d560b18b98865b) (w 0xcea5ccc6550f55 0x8fc04e80ad15a6 0x2d540e681d10446 0x10c41df83c90602)) (q (w 0x1a0c56687750926 0x35c08781110cd6 0x3b407380eb059a 0xc9a166c417102e) (w 0x5643b64b55862e 0x3b1611f83409d83 0x10c276ecacd0ee9 0x124c47a8edf878e))) (q (q (w 0x3b8620b84af1dba 0x10c4771c3bf09a9 0x19ac37a8ee1091a 0x34406b82cd082e) (w 0x3b8608780eb01da 0x309433b8da11dad 0x146c71646ab8d56 0xcd40e782918522)) (q (w 0x3ad2612c6731c42 0x30941b58ee5866a 0x1aac374844d022e 0x3b9e28d85d2984b) (w 0x1aa45aa82911bb9 0x309402a86731c42 0x1bfc25787650523 0x34435583c11ce2)))) (q (q (q (w 0x113414f84f701ae 0x10bc16684171dc2 0xc6c3b24c25891a 0xb342578c251bbb) (w 0x35c06886ab0dfe 0x123420b829f09ee 0x3ba62ff85d2984b 0x19cc35686a91db5)) (q (w 0xd2414846a98cd6 0x105c06b80d1089a 0x34435586ff095e 0x12ba148c41701ae) (w 0xb343b282910636 0x34477086ab0dfe 0x10c414f84f701ae 0x1922148c417184a))) (q (q (w 0x7fc0e84edb9a82 0x3bae2fd82eb040a 0xdac76b8da11d69 0x1b2c36886670d4e) (w 0x3b8a368c6ab0dd2 0xa443b28ee3828a 0xa4620b8c250862 0x30961808ab90ec5)) (q (w 0x24fe68f893f1dad 0x66c15c863b1bd1 0x3094180893f1c42 0x1aac37f844d095e) (w 0x39c2355c417053e 0x34421786ab0782 0xd243554de981ae 0x35c0688de90862))))) (q (q (q (q (w 0x36840e746ab882e 0x35043224de9839a 0x1ed43d9864f196a 0xca265ac3011572) (w 0x173c1468521045e 0x388436a819b0572 0xc0465a893f0cd6 0x3baa49fc32f089a)) (q (w 0x135430b861f022a 0x1b441df83c7127e 0xd24197829f089a 0x1aac256848d0862) (w 0x35c0688ee10522 0x13dc20b82cd0956 0x9642da42918ebe 0x13de55882ee859b))) (q (q (w 0x3643b046ab83fe 0x3a4a148c2910da3 0x342423c493f8bf2 0x18b427284e30c06) (w 0x56432d84a70612 0x2ac60a284d488f3 0x31d24d2c2e71349 0x1d743ad8c758c9a)) (q (w 0x1d0a65ac7470ea6 0x54c4394d418522 0x3b5e25a83bc90e7 0x3ca537c30114dd) (w 0x19d635980f38cea 0xd12734c2df1cd1 0x1ed2770c3030cb6 0xc0419f8ab91732)))) (q (q (q (w 0x1e425ccc32f113e 0x2e643cb87a1144a 0x2e6667186ba944b 0x29ba671c8910f69) (w 0x3bae3b08a6f82a2 0x3a82776c1510675 0x6e42994a1b9436 0x3bc62ea82c09ddf)) (q (w 0x18c4263855716fd 0x2dd60088b74898f 0x2dfe008801703a1 0x3045bf80f3064d) (w 0xc5c18d8695006e 0xdc06082910eca 0x3ce40b84170892 0x1eac779c64d116d))) (q (q (w 0xa4c4574ef58c02 0x338e6718ef51def 0x124c3d98ef7101d 0x5c0e6819319c6) (w 0x205c0718eb90022 0xc3c32b84c699c7 0x131e3fd880d163a 0xc3c435805b0fed)) (q (w 0x14fc67b44c7898e 0x3bd62498774963b 0x3ae45bf8255098e 0x1c9a77bc42f0916) (w 0x3bdc3b24ef982ba 0x232a079c29101e6 0x1eac3a48ef78cb6 0x3aca77dc891056e)))))))) (q (q (q (q (q (q (q (w 0x2ae43d94eb38d5a 0x3bec15b84930602 0x5c5bf81cd047e 0x205c1488eb90022) (w 0x1a52079c29f01e6 0x90c35d4efb806e 0x112400c8eb68487 0x3ade20b88170862)) (q (w 0x3ce079829f0522 0x1d8277ec0db1c89 0x80c0e840f381e6 0x1c4c10582ee9dff) (w 0xdc7224f018a06 0x36c40b84170892 0x3c0e1e0839e9c8b 0x218402783490862))) (q (q (w 0x105c44f8123023e 0x3bf440b80e30636 0xdc1488d4101e6 0x218640b84170892) (w 0x1aa600c834f0d51 0x10c438888a30e25 0x3c1606d86949147 0x744783c0af00d5)) (q (w 0x266a104c1ff0412 0x5ac6b48e21069e 0x59410482a69337 0xc8418f86bb013a) (w 0x19b43428349077e 0x3c2614380d301b6 0x174a785c1651049 0x72c0cd86eb1526)))) (q (q (q (w 0xa9c16d82ef03fe 0x10c4245831f1e16 0xa1c0a5899b1e12 0x19b434e86cf1c8a) (w 0x196c06d80d31a0a 0x105c22480370522 0x2184197860f102e 0x3bf2430c76d01e6)) (q (w 0xba4411499b806e 0x3c2c15387751047 0x3bc06d866d063e 0x21840798e45050e) (w 0x105c40b8449006e 0x644a140f38522 0x2b72430c4171d72 0x2182549c011002e))) (q (q (w 0x72a079c0f30522 0xc6c15b82ef03fe 0xc7c78582a71046 0x3bc06d866d0d9e) (w 0xa440798e45050e 0x205c20b8449006e 0x73c11585b081e7 0x13c467945b1848a)) (q (w 0x174a411c5390b12 0xc243d148618dde 0x93c12286ba95bb 0x90e12682429c8b) (w 0x1452126c4a70f99 0x732786c5690a8a 0x1aec121822300d6 0xb847314f0f8cda))))) (q (q (q (q (w 0xd941c886a89cc7 0x3c1e78381ce8d53 0x3c4653d8f0f0395 0x7fc2e9851b0395) (w 0x3c4417482ef0e06 0x3c12788c66d0d9e 0x112401b80c10522 0x3c0a782c817082e)) (q (w 0x10c475c8f138022 0x1a52354c4170d52 0x112401b8f158182 0x233278bc817082e) (w 0x1e54395847502ba 0x94c67187970e8e 0x3c5c00c8b7f0862 0x38c07982910d52))) (q (q (w 0x105c22480370182 0x97a354cf05102e 0x1d0a466c0ad0b5a 0x3cc1488765144a) (w 0x1aa4782881701c6 0x289618a87028d53 0x105c0b58dff0ba6 0x2a940e54ce3850e)) (q (w 0x3c161a48430954b 0x33a2671c67719c5 0x6540e54f178336 0x3c406d8ce29e33) (w 0xc9c5524ce381de 0xa1c15382e305ba 0x3b7e76f861e954b 0xa946718f1b8926)))) (q (q (q (w 0x19cc3368417154a 0x338e07780f101b6 0x73a381c2cf0e05 0x124c7824f1d844a) (w 0xa1c6ff85d30e06 0xb247804dff882e 0xd3c4898e9f0926 0x105c6718dff02d6)) (q (w 0x36c33686cf0cee 0x3c1a671c0ef01e2 0x8b46ffc3cd0782 0x3a7c04e8dfe9d3f) (w 0x38840cd866d0d0a 0xf341e088cc9bff 0x27416785d30a32 0x37fc11281c91a2e))) (q (q (w 0x388436386850796 0x2336336869d0296 0x16b2116c22d0139 0xb3c12f85d30a32) (w 0x8940e48d17015a 0xefc1e383c91e0e 0x3c5c0a588cd0862 0x1b1c34e828702ca)) (q (w 0x105c710822d0336 0x3c3a056c66d0d0a 0x72c15381ff0592 0xa1c710819b015a) (w 0x5ac6b48e20815b 0xc6435d40ad815a 0xf261e3861e8393 0xa4406d8ce30159)))))) (q (q (q (q (q (w 0x174a056c0f101de 0x172c30b46c7859e 0x2b41488eb8919b 0x1aa440b84170892) (w 0x1aa440b8a9301e6 0x3ce38185d2815b 0x10c4354c3bf099d 0x2b4381c417091a)) (q (w 0x338e12b8148815b 0x201a6b4c151135d 0x17bc52b4dff963a 0x18045f587b11d3f) (w 0x193432587f69d73 0x1dbc5b08eb89e03 0x2922782c4ab0916 0x3c3428682150bae))) (q (q (w 0x18044f385690a8a 0x3c3e1a487669e0f 0xd1c255864b1e0e 0x3c14218876f0ee6) (w 0x11d461d4f05882e 0x2b478287749877 0x3c7e30183bc9e0b 0x13945f28f218802)) (q (w 0x3c8e253865702a6 0x15a47918dad0ff5 0x1d744078803101a 0x12ac14884411e0a) (w 0x129c4394f05815a 0x3b560188ed490e7 0x105c32583531145 0xb40e64f238ee6)))) (q (q (q (w 0x3c8e79187749e4b 0x195c451887314b9 0xd4792487389ea 0x1fea451ced5089a) (w 0x203c406887319e2 0x105c7828f230eba 0x3c8427248738522 0x30ec3e7824d17d6)) (q (w 0x1d0c3b681530cae 0x2faa61dc349049b 0x1ce42008cf19e3e 0x195c77c8c5509ca) (w 0x3b54500824c9dab 0x122c05684ab0522 0x1d0c3b684170862 0x12ac61d84310782))) (q (q (w 0xa4443980ad095a 0x9363ba8773082e 0x5ac439cb3f171d 0x1ef2126c417049a) (w 0x16d261dc6570cb2 0xf2c7454f05878e 0x3c862f786429d17 0x3a7e3bb8e9f0ec5)) (q (w 0x1db4791c64d0eed 0x3a7e3ba84ab1d3e 0x954792c3ef1e09 0x32ba793c4171286) (w 0x3a7c21883bf0c76 0x105c12a8f271d16 0x2b3a74fc24d015a 0x196c3fd4f298bde))))) (q (q (q (q (w 0x211a795c7650c9e 0x2b3c2f78add094e 0x1d740af8d469e5b 0x3cb63b2876d1e5a) (w 0x1fe2797c4a709c5 0x1f143ad87b313f2 0x3cac79649f9901e 0x1d924fcc4ab13f2)) (q (w 0x1d8a796cdad0c9e 0x1d945678f318bde 0x12ac79acdad1e67 0xa4422089f90eea) (w 0x232a4fcce9f015a 0x11e43a94f37865a 0x3cde11f8f369e73 0x12b41df83c70b6a))) (q (q (w 0x10c479b8e8a9e77 0x10ac3b28f391e76 0x12ac14884170882 0x27e405684ad1d3e) (w 0x1132126c775049a 0x3a5451249f981de 0x59478b86eb0ba6 0x19b43398d05154a)) (q (w 0x105c1438d1f01a6 0x66c7104a2581b6 0x3ca74fc2b91d2b 0xa1c29280f38dd6) (w 0x3ce637f84ae9e6f 0xc7c4124f3b9a0a 0x18ec292482582ca 0x2741044f3d8336)))) (q (q (q (w 0x174c16582ef03d6 0x3cea04ecf3d0dd6 0x199c34c814b1e12 0x18e46b7420981a6) (w 0x272165c2b90336 0xa9c1658447072e 0xf0479d814b104a 0x341451282090862)) (q (w 0x1a0c33386cb0d32 0x36c05680d30cd6 0x93420b82871a3e 0xadc79b409d8522) (w 0x3c5c1b78581089a 0x19cc7938aa502ca 0xd2425687150dd2 0x19b4682848d0862))) (q (q (w 0xa1c68f80db01a6 0x111c74f4209882e 0x16062c48e1c85df 0x16d2079c28701e5) (w 0x8bc2c28aa319c6 0xbbc079819b0a4a 0xd241df83c70412 0x274256848d0862)) (q (w 0x341433387150d32 0x36c056829101a6 0x93420b82871a3e 0x18b425387f4813b) (w 0x3ce30086430bd6 0x2740b5841710e5 0x10bc1e3861c813b 0x10c2104c2a10b96))))))) (q (q (q (q (q (q (w 0x105c104824d8926 0xa8617283c88413 0x17ac27885891c19 0x1876152861e85df) (w 0xa941708f111c41 0xd2434a8f1b089a 0x36c682893f0542 0x10bc20b820901a6)) (q (w 0x228c15283c88413 0x27420b842f0412 0x1641cd42098522 0x824126468386ce) (w 0x1492104c417013a 0x3c6435f46cb8336 0x52415282e10486 0xf1c26a8d1b0c3e))) (q (q (w 0x1bfc14384af077e 0x65411281ca904b 0x10c4150882490e7 0x19b449f86990926) (w 0x34c68286670ce6 0x36c04e80ad0522 0x82420b82871a3e 0x18d42bc8860813b)) (q (w 0x1dd456687608413 0x165c6b94635813a 0x14e428648258bd6 0x28961478e2c90c3) (w 0x18a43df85690f85 0x540e64aa590fe 0x2b366cd86770036 0x1d643fb8ef70f85)))) (q (q (q (w 0x3882552caa51876 0x292a671c0190692 0x1d743fd87c702be 0xc46f44d6f9e56) (w 0x1132716c1991c1b 0x19ac07881991c1a 0x2743b04e0d8d46 0x3bde12a85b49d3f)) (q (w 0x1912784c19b06dd 0x3c5e3658f118aee 0x66c78cc34906dd 0xc0778d9b089a) (w 0x1bd437c8e0d0dca 0x2740568417095e 0x3a2a78dc6350032 0x10c424584c704aa))) (q (q (w 0x1dd474f8f1b082e 0x1e6a263c6350636 0x295c07985eb061e 0x1e6e6b787a081e7) (w 0x1e6c79584ab01e5 0x35be0028eba81e7 0x3cc0cd836b1b36 0x36ec22640f38032)) (q (w 0x6420b80f31d3f 0x2186278886081e7 0x89412181fd1625 0x38b475a828d0d4a) (w 0x338c1a48d1f1146 0x6420b8e0d0dc2 0x1bbc3738f189e37 0x105c78d8003144a))))) (q (q (q (q (w 0xa343528e449e4f 0x1b8468f8e2d1d6a 0x383467183491e6f 0x16ba79dc019082e) (w 0x1b2435d8e450ac6 0x28940ca863b063e 0x105c7938f3b1b36 0x21243b04f2781e6)) (q (w 0x122c3cd87651e7b 0xa4405680f30862 0x183c26384170c6a 0x36ea079c1c1013a) (w 0x18d404e844d1526 0x1e6e20b81c10c1e 0x1afc37685fd15d5 0x89412786e10dce))) (q (q (w 0x2a4e0008b7f06de 0x2a4c7068f371c41 0x1a0c7898d9e9527 0x3c4e15a85d295d7) (w 0x1b8455286ed0bee 0x2dfc1b781cd047e 0x60008011002e 0x1a9411281fd0d75)) (q (w 0x228c7168eb5051a 0x383471086e11a3e 0x3cc5758a930002 0x1e6c20b84310916) (w 0x2743078635098e 0x832000c1c10522 0xdbc1cf81c7038a 0x1b4c36086e705da)))) (q (q (q (w 0x1bbc1e683cb0782 0x28941658195063e 0x400180c31b36 0x10c4079809d098e) (w 0x111c20b860f0c6a 0x60e080ad0f36 0x71c76a8e8b0f39 0x2bac1cf8a011b36)) (q (w 0x139423a83e70f2a 0x1e4c44c865b1922 0x122c00087970e8e 0x18d425584170862) (w 0x183c2638291013a 0x3a7a000c1c1015a 0x105c00080191e4e 0x131c148809d0c6a))) (q (q (w 0x60e080ad0c1e 0x275c079cb751b3d 0x4106c19b1b36 0x183c31a8291013a) (w 0xa3436340018382 0x16d411385868597 0x646cf42ed8b5a 0x704148809d0d8f)) (q (w 0x113479d8f1a8da7 0x27420b86d301e2 0x1b4e0e0860f0c6a 0x1b74377cb470ba5) (w 0x3c6437086e90dda 0x30c6cd844d032a 0x105c369800301de 0x4256860f0c6a)))))) (q (q (q (q (q (w 0x367a369c1c1015a 0x2741488d9b13ae 0x183c31a80190336 0x105c4a186d30382) (w 0x3b9426a46d38002 0x3c422683bf0692 0x105c70686e10d8e 0x183c31a8291013a)) (q (w 0x10bc00086d30382 0x1c142e946c78032 0x1b8478c47058dda 0x30c22683150e0a) (w 0x105c363800301de 0x4256860f0c6a 0x250c36981c1015a 0x18d41068001082e))) (q (q (w 0x704148809d0c1e 0x65406186ee8003 0x1b7400c8acd0cee 0x8346e3844c841b) (w 0x172c2e38d1f1b76 0x105c1a487751d26 0x2b42568001013a 0x2aa2363c0190382)) (q (w 0xbac0f58b33040a 0x1b8437486cd0d6a 0x1b36702844d06de 0x1b4e34686a702f1) (w 0xc45180dd040a 0x3a4c30f85fb0d9a 0x1b1c31a8349078e 0x70404e8291082e)))) (q (q (q (w 0x1dd2363c019085e 0x420b86c7199a 0xd40168de88d8f 0x228c6d08eb5089a) (w 0x1b3478a8ed08d9b 0x1bd437c86a30dca 0xd241e388f5095e 0x2740568291082e)) (q (w 0x6421781c10c6a 0x16d2377c6c70dbb 0x1c162d68587048a 0x105c31a86ef0499) (w 0x1b34106424d8382 0x1bfc35186ed0dca 0x6425786f50df2 0x1b3647a8774841b))) (q (q (w 0x105c1a483c7041a 0x40e0809d015a 0x836217824d0d8e 0x83421880011de9) (w 0xbbc3ab420d882e 0x6743538da0849b 0x3746cf868d1146 0x704148809d082e)) (q (w 0x1a364228742833b 0xa4c2f789c91839 0x1d8461287648d4f 0x3ca363c1c1013a) (w 0x275c0e0809d0522 0x1b1c106819b1b36 0x83611f833a81e7 0x187a0cecea30339))))) (q (q (q (q (w 0xf1c26a86e58666 0x105c2478ccd077e 0x65c0e546ef81e6 0x187c17386b702f2) (w 0x1bec1e386a3064e 0x2b436e84af0dea 0x6459a86ef013a 0x105c0e080f30862)) (q (w 0x228c36980dc8dbb 0x124c36e46d38006 0x6540f88eba8dbb 0x7c63698d9f1b36) (w 0x1bbc0f882e70791 0x2742188019166a 0x105c07986dd0522 0x24fc24981c1015a))) (q (q (w 0x1b4e18c86be83e3 0x202c29d858919e5 0xd241e38ef70faa 0x201c1b184f1077e) (w 0x646dd819d089a 0x18d404e84170862 0x131c256880f1002 0x40e080ad01e6)) (q (w 0x7c4263848d03e2 0x187a000c1c101e6 0x156453880f3943e 0x7c65858000833b) (w 0x1d4c3cb8a6f0f79 0x1b7601681ce898f 0x722377ca0f0c91 0xc3c43741c98cda)))) (q (q (q (w 0x10c41a980008f37 0x27262468899882e 0x1dd24ebcecf0001 0x2742634a2583e2) (w 0x226424584f50522 0x27340e089c90002 0x131e44c848b144a 0x2bac6cd81c5167d)) (q (w 0xf9c3ca8799073e 0x196c64884e508ea 0x131c3cb87470f3e 0x12ac148809d0d1a) (w 0x226424581f109ea 0x2b44e480010d8e 0x15c2000c7650382 0x27602d862f1be6))) (q (q (w 0x7c60e081f10c69 0x15c2148c417171d 0x213426f8629080e 0x2372263c64d0c02) (w 0x18041558649141e 0x1eac3fd82930bde 0x19344268c2c8c6b 0x180404e468d8526)) (q (w 0x11d4797409d861e 0x1dc42f58a568d8f 0x27243b687770c9a 0x2b42558a2513ae) (w 0x40f8831b0382 0x195432987f68003 0xd0c6d7833e815b 0xc040ac887083e3)))))))))) (q (q (q (q (q (q (w 0x1b4636887428f33 0x2672426c0d90e95 0x19541a1833f04c2 0x2726000875e9133) (w 0xd0a4e6c2871a3d 0x273468249d782a2 0x29be64987fe944b 0x16b4599822715cd)) (q (w 0x2a8c265855f1d92 0x151c6054a93853e 0x29bc3b78aa58306 0x105c66683471526) (w 0x324c4004a6f9a82 0x29be1488d4114de 0x7c2549cc930fe5 0x35047608a930caa))) (q (q (w 0x2a4c64988029527 0x29be5378d410522 0x1b42549c2490d7d 0x14c1ce4a6f94de) (w 0x194c13d89d680a7 0x2aa653789c90ee6 0x4fc3ba820d1d91 0x9240a44acd9546)) (q (w 0x2bae20b8ede8493 0xa9c58181fd1e49 0x420b8287139a 0x2bac3ba4b4781a6) (w 0x2aa65548acd05b6 0x2b3619f86550ed9 0x105c56682db1dbd 0x29bc55481510eea)))) (q (q (q (w 0xb6c37e4a6f8eee 0x1bf60c182b113ea 0x92634e82490d75 0x2922537ca6f0ec9) (w 0x292c3b04a498bde 0xc0c62d876e9497 0x35043a180d90ec2 0xd0a554ca6f0522)) (q (w 0x2b3619f82f70d22 0x2e3e0a88aeb8c9e 0x30965378aa91392 0x1fec0af8f2b1a8d) (w 0x33ac3028d289927 0x3b84438897d0d22 0x36ac64948718606 0x1d945378aa9184a))) (q (q (w 0x29be5088ab892fb 0x1922554c5db14ad 0x1a5e2f082950d2e 0x1afa512c4171449) (w 0x10c2612cb351872 0xc646124c93877e 0x33365988cfa984b 0x1f3c043854b1645)) (q (w 0xd1c1a983490e72 0x341604a80289647 0x1ecc6a3c2e50c3d 0xa843ba47918f22) (w 0x1bf43d64da18ec2 0xf1c37246fd8f66 0x302a372c4170862 0x20043ea81830a92))))) (q (q (q (q (w 0xd2426a86e51817 0x10c41a38353077e 0x36be4e4841712fa 0x1c026e3c5cb054d) (w 0xae46718319062a 0x36bc6d04701889a 0x338e4be84170862 0xa1c06984170e01)) (q (w 0x3c9419b8b468e03 0x105c7718430968f 0x36be18c86709b43 0x12bc37286fb1849) (w 0xd1c37e8c0b0dcb 0x105c218834906a6 0x1e34372877a8dfb 0x338c4be80010dfa))) (q (q (w 0xabc2f285108dfb 0x309629e8c9e9817 0x346c15384fb1605 0x27341438d4705ca) (w 0x327e20b843101a6 0x338c1e386e50f21 0x105c4be86fd0862 0x1e4623a8d508dcb)) (q (w 0xc646a8c51b0349 0x1afa706c4470572 0x3ce2716c2dd05c6 0x1ecc3cf8a25944a) (w 0x1b9637e8ce30dca 0x187c37ec2db0555 0xa4c20b8431078e 0x3643cb46e58dca)))) (q (q (q (w 0x371c30d47978ea6 0x1d82671c4fb0f3f 0x105c21882a10dca 0x294a150c77512fa) (w 0x302a372c475011a 0x1f340c1830f0a92 0xd1c1a48ef30fe6 0xa8430084170862)) (q (w 0x1f5a529c97d1b42 0x152435981a513d6 0xae428886730632 0xabc14285e51a3e) (w 0x200c0768183061e 0x3441a38a530f6a 0xa443a184310032 0xa844be8001082e))) (q (q (w 0x294e15088911a82 0x113470683151dd1 0x3746dd80030186 0x302e19a85b48187) (w 0x1e2c55184cb078e 0x105c21882a1196e 0x43c3878f12fa 0x36861b3844c9a83)) (q (w 0x316a6a0c2911a81 0x3a4e3d68e0d861e 0x2c8a74fce0d0ffd 0xcd42da8e9f154a) (w 0xefc1e384d5028e 0x36ec2268363068e 0x105c2188019053e 0x25f41488d411d26)))))) (q (q (w 0xec2148ca530542 0x131c046896f09b6 0x13d43b688650ece 0x1c7c3b344c786c6) (w 0x1db432688651552 0x105c263844d01c6 0xa84255877709ea 0xd3c4e483470522)) (w 0xa4620b843114a6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5839167529),(2,220453289377796),(14,66498889919009148279898245),(25,8412530502476195242009),(33,13825794191),(38,64987179143083960426365063),(41,360328107061813255),(45,1148557009375428796),(53,21761550277852453192908804),(63,1107986125592780823),(78,9408979013656687059104),(80,539804728687429599709489143940),(86,1157565304919687264),(91,515045322516465967765447049350),(92,7674638256168252850309),(97,302335548848882922480832918508908686159904316894412804),(101,100067639189659),(112,1157494381789184064),(121,815220259279306789),(122,3172948079714691497988),(123,688378080897443154994013593618),(200,8523422693281852891271),(206,815220259614924892),(228,19647184638772444366159876),(247,174830805057590),(248,1153027619627016352),(260,1000293939306824141793743487026),(262,106115489857585),(278,18119516166),(289,1783457341564592145),(292,980482665629869768148489871384),(294,77077913362491722225729560),(328,450664882842250404403585146965),(334,900799097895395409),(336,9297726518935639744597),(350,12282282134),(354,140202699579598),(357,53881573171255),(358,508966136890007569),(362,118211795779737),(374,13503584177638096027728),(375,1148550411634647206),(376,8389304401),(393,9298023808193998979227),(403,1819489987478298665),(405,62129655521328),(406,141304224292960),(453,591805464962424588981524570308),(467,314470622262866765796719558672),(484,68725651316796),(526,1751947539684941842),(532,120408469848211),(556,999917878962077846),(559,1013428127551529110),(572,76472860125375243847475352),(614,74357830281905344559374511),(631,213861857525859),(635,4575080794195117850668),(644,1049447026616762533),(664,1071984270166769830),(666,1026939476592099475),(698,77078319244940828349309135),(704,1153061709118578919),(721,1144045712428294318),(725,9445872497404247711908),(728,4169450593401734242312),(731,1148557009711145153),(732,636374026570292702559656329352),(767,1819523527012737082),(773,9076816018191838306482),(776,37782953708079925550268453),(782,563009333223661605),(794,76472823231868948714356790),(795,1153060607593251003),(802,140754603065566),(803,9298185943824139460677),(819,213856219611140),(820,74356280534697630130487383),(821,216055242866692),(822,218254266122244),(823,8855464086055177527368),(824,213858904293420),(825,222652312633348),(826,10883822211064196644870),(827,224851335888900),(828,959366236768223379),(831,3252489),(832,122405215083602288457072644),(833,391853304319385607),(836,3219733),(837,3252501),(838,77078356066365883635130549),(839,3318037),(840,106115355779241),(841,3252503),(842,1992356458997280194564),(843,77078097884006443122057388),(847,3318049),(849,3219749),(850,3252517),(851,633902377621486702610177392800),(852,53332622934085),(853,4575080794195117875246),(855,3252519),(856,3285287),(858,3350823),(859,216057927548972),(860,1787976336703905810),(861,217707194990636),(862,1801487135586017298),(863,222105241501740),(864,224854020571180),(867,77380587521269539653550233),(868,218259904036963),(869,495452588557656105),(870,138546988810332),(872,12080840789),(873,1819489987478347820),(878,216195324652478471),(879,127005875339414),(881,3252551),(882,8892344063958369771673),(883,3318087),(885,224307217989731),(886,216060880781411),(887,77078245480477031069532335),(889,124801348304932),(893,3318111),(894,12148162621),(896,2555799037319165739842443896078342),(897,53332622893141),(898,110621361583211282659147817),(899,9408924967160811806901),(900,3285359),(901,69218973125751846554542140),(904,486444289657053225),(905,454900949786730537),(907,140202833862874),(908,8892371098750474723463),(909,1139534415078695046),(910,8892362091552025682056),(911,68916741616796748334964886),(912,8560329705973257527462),(913,8560329705973257527465),(921,563012082607071280),(968,8301940149613870915734),(971,1008905282778824789),(972,9445818456957498335401),(973,16980566197),(975,563000534983155748),(1032,463922444504809545),(1033,135252212621462),(1034,103366241099909),(1035,51682885672982),(1036,95118830076058),(1037,563009333223923780),(1038,9408812373322977894598),(1039,463909248217432086),(1040,463922444504735766),(1041,1148550411634647238),(1042,9408979015306290380975),(1043,1071984270166614182),(1044,8855504624503366262953),(1045,1153061708313116883),(1046,139102919524565),(1047,990911775527551116),(1048,51682885394454),(1049,77380587588826834210062549),(1050,1153061709319864540),(1051,9408839395470833500310),(1052,69827377725500),(1053,77380661434359820882550991),(1054,60480052568134),(1055,1148557007965921468),(1056,633891797232867035849656401960),(1057,66498004196050639363276864),(1058,106113677860960),(1059,1153061709319733436),(1060,1148557007965921461),(1061,77077323035185857238147232),(1062,864774697043623989),(1063,977365238222061640),(1064,454910297179234340),(1065,8006751703236677795904),(1066,74357498236005668642955430),(1067,106115489988753),(1068,8523364151435908554902),(1069,69827377872990),(1070,572017632124526614),(1071,572017632124526662),(1072,1085497268072390852),(1073,9371923354684687646792),(1074,119307280056392),(1075,9445881522745444368557),(1076,1013428127148482695),(1077,1148557008301686972),(1078,10805780544),(1079,16577429685),(1080,77380587521253595392843936),(1081,30239724216356),(1082,626473224678613065226743316512),(1083,9445872508951536042172),(1084,968374537145360519),(1085,12617949331),(1086,968384434159108228),(1087,9445872513898734166197),(1088,1139534415280136405),(1089,140200014921878),(1090,100616656568455),(1091,17114603743),(1092,1153060609606779061),(1093,9445872497403912134830),(1094,139102718173394),(1095,100617327526020),(1096,16980041909),(1097,8412399913481976782872),(1098,8117526766917590098084),(1099,69219120699707186621096105),(1100,1148541612990996640),(1101,8892375584755768656008),(1102,56631627382820),(1103,88520954478656),(1104,10805780576),(1105,391858250309730311),(1106,1013428673683046536),(1107,1148553160883462366),(1108,9335137974922719338656),(1109,116010759012502),(1110,1139534415481462938),(1111,1148518522240155798),(1112,1107986124788383795),(1113,1148557008301629628),(1114,125906229469331),(1115,1153060609606820021),(1116,1126021967399051411),(1117,572019281996038214),(1118,572019281996062790),(1119,118760209064072),(1120,118207768879236),(1121,968374537145335958),(1122,100615582834820),(1123,8892235973167320187016),(1124,9371635123209427206198),(1125,1153060605781213337),(1126,68726725247027),(1127,88515048603696),(1128,508942496047562769),(1129,8560320698775009566884),(1130,9445881522749001547998),(1131,900803498021822473),(1132,2140029502323630850052),(1133,9298240004618901536964),(1134,139100905971886),(1135,117112082825309),(1136,32989040255012),(1137,67627213692964),(1138,572010484829143110),(1139,16980091054),(1140,1139532766281162899),(1141,454917442998018089),(1142,486444291267928132),(1143,9224412492627606724791),(1144,454892702644117542),(1145,9445872513899875238061),(1146,69827377856604),(1147,9335160511064878760114),(1148,8855464076159572877366),(1149,508960090381426720),(1150,14631444679),(1151,77380144857964064479436976),(1152,9445818464106941382829),(1153,140204578291884),(1154,562985691106377760),(1155,4685909891719534927897),(1156,563017031214440493),(1157,97311141625888),(1158,508942494772543496),(1159,83015275585544),(1160,508960090515308561),(1161,454914145604223049),(1162,114905475416096),(1163,328801260268757017),(1164,201764276387884),(1165,8412616117598292582454),(1166,68727664771141),(1167,103366375415972),(1168,1040433780048076967),(1169,508960089106333704),(1170,4169401049959085973529),(1171,869298093518225553),(1172,436899746289025041),(1173,508960089106333764),(1174,67627213692996),(1175,106115557138606),(1176,12685058222),(1177,68725651431484),(1178,563000536661000252),(1179,138001327235236),(1180,4169419059958408093734),(1181,12148162733),(1182,990895282853126277),(1183,69827377684565),(1184,9335097462319832473764),(1185,53332018872388),(1186,122606351818844),(1187,247715573369208839),(1188,1153061709319946478),(1189,38387896282777701094793260),(1190,30240126844950),(1191,118761551708253),(1192,391851654179504150),(1193,8560320698775009263749),(1194,563017031214735452),(1195,454892702174330888),(1196,68725651243059),(1197,72845455256526777146785932),(1198,1031445275444158597),(1199,3726571094801937383449),(1200,9371909852130196578344),(1201,9224480046622218576019),(1202,4868332964281059952611038222991496),(1203,936832844864536709),(1204,8191327264458348617881),(1205,1108009767241474203),(1206,563017031214342189),(1207,1013420428419661977),(1208,83018967040070),(1209,292766963879641105),(1210,79172421034033),(1211,120960776314949),(1212,118761685950660),(1213,59380406312996),(1214,4649007399122781249600),(1215,328789163828887577),(1216,495452589698629654),(1217,140750441848992),(1218,9445872513900076630236),(1219,572024230469492830),(1220,117657945956485),(1221,77077544414117043620905126),(1222,77380107968958072855199888),(1223,74357239914028594649227462),(1224,140750441791648),(1225,8523409192380991725769),(1226,972895730301067411),(1227,9408965501208202059959),(1228,74357239909522245437104278),(1229,3136266277794537996311),(1230,12953559214),(1231,1062975421307985957),(1232,60480052568102),(1233,1107994922022486151),(1234,563017030409134125),(1235,1144046262788087982),(1236,824215362966577225),(1237,8781695141208258961583),(1238,7969808689242353901701),(1239,140753663172768),(1240,67627347927110),(1241,77380144799411771631329440),(1242,77380144799408473029337248),(1243,9445746396066469306528),(1244,74357424232830200861491353),(1245,972888031169290373),(1246,563017031214735420),(1247,9076870067985174544455),(1248,8523220012053610348631),(1249,563012082606833700),(1250,508946894630821896),(1251,508946894631018513),(1252,11275001941),(1253,16845865141),(1254,391858251249393671),(1255,9076843046387410321479),(1256,127005875388591),(1257,463926292795432998),(1258,131398552535110),(1259,140750441808025),(1260,131400163344478),(1261,121504558719036),(1262,140200014921894),(1263,9076811516241478590614),(1264,8117526774608332341284),(1265,103366240837765),(1266,463922444504735782),(1267,9445872513900143747260),(1268,8855473099851636269140),(1269,463918595878494230),(1270,9076843046387410083975),(1271,124807187701924),(1272,9408884439714182512806),(1273,108307264643080),(1274,15235195044),(1275,9445881521099733606575),(1276,391858252256043027),(1277,9408852906269715513494),(1278,8892371099301170454694),(1279,8892371100950437871782),(1280,360328106927792145),(1281,1153054008711487648),(1282,508966136420106257),(1283,1040432131183132807),(1284,9372026932528314458153),(1285,495452589698654246),(1286,125906229543045),(1287,1108016912255041711),(1288,9445881522745175892149),(1289,127005875413142),(1290,70126220906302428157116551),(1291,9408852906269715611798),(1292,117659959222405),(1293,6752183940748373975134),(1294,572019282331623472),(1295,12147204133),(1296,1148555360443547759),(1297,1080943079768596521),(1298,38084705520612770297864245),(1299,990895283188793477),(1300,56631627399206),(1301,76472675504764283819761758),(1302,140200014946454),(1303,9445872497403912102053),(1304,1148550411634352305),(1305,68010194880092556976603304),(1306,9298239956233342033961),(1307,4612194980715517452305),(1308,8855337954475728314409),(1309,8265100717857529208985),(1310,8855464055267173736489),(1311,1139534415280120018),(1312,139101174472878),(1313,9076870068535266418886),(1314,972894631594369157),(1315,8855301925678172479529),(1316,9445881516150320717996),(1317,1153060605781082164),(1318,963869838073323654),(1319,125355601207437),(1320,108313439240333),(1321,54709501715266163884875861),(1322,8486403092793753395252),(1323,1153061709319946462),(1324,14647138180724011745284),(1325,8855473082259450224692),(1326,9371972920119111884869),(1327,824242854582960260),(1328,100617462030469),(1329,9408924968811891458255),(1330,117112149426308),(1331,454896551270432809),(1332,120960574963781),(1333,4612194980714644938793),(1334,4169401060404647960601),(1335,1153061709319430325),(1336,563009333827960868),(1337,508960089106317320),(1338,68727060832288),(1339,6936790978778857381956),(1340,131957302001829),(1341,31131979875570177766735876),(1342,1148557009375445175),(1343,12617998517),(1344,106115355779217),(1345,9076798001594171441302),(1346,1787959290313760772),(1347,5132043909859618731993148339519633),(1348,62129789771856),(1349,563012082607079492),(1350,137997233012830),(1351,3173083187703512612868),(1352,567485442510143532),(1353,14905478150204336472081),(1354,572018182081609760),(1355,105559626096665),(1356,508942496047636512),(1357,1139540462862188716),(1358,9408947495606255362220),(1359,141304224292990),(1360,53332018855968),(1361,62128917225504),(1363,140750441906209),(1364,1153061709319749811),(1365,76473782309401008938549280),(1366,74357719596934553157623974),(1367,77078355899672765783212064),(1368,436899746759057433),(1369,103366241173541),(1370,4575067281746565644332),(1371,139102651064521),(1372,12617965749),(1373,12953510069),(1374,9076838516396282732694),(1375,1085469776657350801),(1376,463924642386993193),(1377,9408812373322977894601),(1378,626464157735029014700822872144),(1379,1139543212245655733),(1380,247725470047715335),(1381,7674750854956036792453),(1382,1153060605781156000),(1383,1148557009710989505),(1384,130299712094288),(1385,12953329680),(1386,1153027620096835617),(1387,1153027620095795233),(1388,1153060609606778989),(1389,14646962519995230396420),(1390,1139514621787897910),(1391,328785314934104086),(1392,572019282331623504),(1393,572025879736918076),(1394,2361457992901419450412),(1395,37782916774043436552929324),(1396,175375997321260),(1397,1148557006153785504),(1398,563012082338537504),(1399,567488741313462316),(1400,4612194980717128228900),(1401,567488741514788908),(1402,1026889442101305392),(1403,463901000940683272),(1404,120960709206217),(1405,125357748953229),(1406,68916889244808477935108256),(1407,116004651442244),(1408,68725651243067),(1409,247606143699950350403966746630),(1410,1148555359906676951),(1411,141304224292976),(1412,1148557009039663292),(1413,8389435477),(1414,8523395679932775022793),(1415,90712461066248),(1416,167679415926828),(1417,33852284393686771224117264),(1418,119861197480135),(1419,118209782145156),(1420,378330957209452548),(1421,1040453574143418569),(1422,9408924972109151125670),(1423,9408979023553701462238),(1424,179771359150084),(1426,1148557009375445207),(1427,1783461190257983532),(1428,1153061709118423255),(1429,1819489987276947500),(1430,360328107062009881),(1431,5192923330552536312854939442921660),(1432,56631425687559),(1433,68725651152941),(1434,68725651284027),(1435,8389435473),(1436,563009333827764284),(1437,563005485268828192),(1438,59380540940324),(1439,6778757156),(1440,70126220906306276918108296),(1441,18610672678221916912980718385530798089),(1442,6778658852),(1443,18777373921608966766006337609300090913),(1444,77380661380308928101482672),(1445,59380540940356),(1446,1139510223473852580),(1447,8412688192243150422148),(1448,9482446177196128600118),(1449,1783487032539791406),(1450,1819524072808521769),(1451,16980025508),(1452,1107986125593690151),(1453,1153061708514517214),(1454,9076870067985376272585),(1455,9408924972110828986569),(1456,141304359002224),(1457,56631627014151),(1458,68726255132717),(1459,120960709206212),(1460,131945757810729),(1461,378330957544996868),(1462,108312969494662),(1463,9445872508951535780027),(1464,436889300592959505),(1465,247720521641435143),(1466,2751774725),(1467,77078319285472674971369664),(1468,1040449725718405270),(1469,9076883578782177681577),(1470,972895723387936791),(1471,3221561349),(1472,118209782390934),(1473,9408924951217557602464),(1474,9445818439364976574609),(1475,8117549280517545885829),(1476,564567156877839405092045127845),(1477,132504104681649),(1478,463926291520200745),(1479,1148557006153785497),(1480,609133602681357536392912240786),(1481,108306794856456),(1482,9261373541367982907590),(1483,1139543211976859812),(1484,30829748465705265861550086),(1485,563012082606932016),(1486,121502545199136),(1487,9408965512753544028359),(1488,68725986557969),(1489,436900845800595473),(1490,16845807780),(1491,9076798001593969074199),(1492,9297978721614351212598),(1493,6678284360167790911561),(1494,4612194980717128228932),(1495,72845455265533976401526924),(1496,562985690770808864),(1497,8523395679932774949014),(1498,574473094970082794893887996036),(1499,8560262142083443769477),(1500,70126110225840185393356998),(1501,8191327264457543311495),(1502,8523395679932774531204),(1503,12148162734),(1504,1837524728832122886),(1505,68726255534153),(1506,1468220762355195943),(1507,463901001544548359),(1508,2089231806845254059076751080964100),(1509,1107986125593895081),(1510,1148538315999994054),(1511,631423777164367615204283351078),(1512,563017030878896181),(1513,1076486768202145926),(1514,123709890928846),(1515,119859250946199),(1516,12281241623),(1517,77379554490087314904653984),(1518,1035950524204638342),(1519,905307647540011140),(1520,1139534413736353952),(1521,1153061709319880887),(1522,9335178533710866424028),(1523,122601385640006),(1524,1139534415280120004),(1525,9445872513900143747292),(1526,139104395731104),(1527,4612194980715181908021),(1528,4612194980716322824252),(1529,972895729294246041),(1530,4990042282926429514369593045598345),(1531,74357129233564152391721113),(1532,83019436843090),(1533,1148557009174192321),(1534,508960090515644448),(1535,972865490711093381),(1536,508966138030718993),(1537,508960090381033489),(1538,689131017068421254),(1539,463918595744276548),(1540,118757994471559),(1541,508966136890007585),(1542,1026921332502495364),(1543,120960977641668),(1544,869298093786661009),(1545,8892375604550803300525),(1546,6936790978778857381961),(1547,508960090515800137),(1548,1062977070912282788),(1549,116004785676310),(1550,9076834012796655354024),(1551,140204712829121),(1552,91819355553924),(1553,423386199232012313),(1554,1040457421158686884),(1555,12282405028),(1556,1153027620096917649),(1557,990910679573217349),(1558,9445881505702342967468),(1559,8449622216635707965641),(1560,123709823836373),(1561,508946894630887441),(1562,1035925232349929606),(1563,9445872506202488479932),(1564,563000535318634528),(1565,1157564208629153856),(1566,391858252256043033),(1567,9224480049372071608498),(1568,4612194980714980483113),(1569,972870438983245957),(1570,108314513285254),(1571,8117526774614171492486),(1572,8117526774614507036806),(1573,1153061708514443439),(1574,1013430876733325465),(1575,77380144799411771899830473),(1576,990910679573143685),(1577,77077913344508114605703313),(1578,76473450434700800018350225),(1579,74357719601440902302261449),(1580,9408884439714182586569),(1581,125906699329705),(1582,9445881521099398504670),(1583,132506252427473),(1584,1153061708313141455),(1585,1153061708514468047),(1586,8523368657784919343254),(1587,70126147096801536703266948),(1588,1153060608667254977),(1589,9445872508949119705241),(1590,968384432145899670),(1591,1153060609606779073),(1592,1031443076219551945),(1593,1139548160517644476),(1594,140204712927413),(1595,574468863618817452035002777672),(1596,9076770979996205965462),(1597,4685909894469454929945),(1598,9408879927867479834831),(1599,9076798002144061571207),(1600,8302007728900203028615),(1601,9335137996365948010660),(1602,9076770979996205637767),(1603,9445746396616224137297),(1604,328780366661992465),(1605,1153039166511784031),(1606,139102651064473),(1607,1130525566757953671),(1608,76472860125378542650794137),(1609,50583239802961),(1610,77380144848956864553558185),(1611,1031445275444158665),(1612,120960776315027),(1613,138554573168781),(1614,1031441426146336915),(1615,309512818325312515727407095848),(1616,972865490711134217),(1617,9408852908469007302810),(1618,65289669010057028514816133),(1619,8781695141207319584934),(1620,508967235931873297),(1621,138554573168829),(1622,9076798003793396162695),(1623,508967236401635369),(1624,562985691106394148),(1625,1040449724912705683),(1626,5608377720136916172824),(1627,1148557009375502517),(1628,77380661380308926490812592),(1629,2597141),(1630,1062977070777794597),(1631,77380144848956864486310063),(1632,1049465172316979241),(1633,70126220906302428560302216),(1634,534855084371945943980223701127),(1635,7969898751338826875015),(1636,4990042282019735149658621567631494),(1637,1031445275242733721),(1638,88859848212345678522023959),(1639,120960709206169),(1640,9076798003793396162710),(1641,1062977070777917636),(1642,123709554892950),(1643,76473782453557429774450736),(1644,9335137994716412084412),(1645,1148557009375502556),(1646,91816133935174),(1647,9335065929974743187652),(1648,1040432131183288470),(1649,37782953708079374922121269),(1650,125906363785385),(1651,423386197419933718),(1652,19647073935790005314174980),(1653,1031430430090764457),(1654,77380587593334832286630057),(1655,127005875388582),(1656,9445872508951536042190),(1657,9408911461862038323398),(1658,589329584920792348176835461254),(1659,9408924972660920205478),(1660,71335183677961894102401192),(1661,88859848212345678522023942),(1662,1040457421293019305),(1663,34155954870293305093595161),(1664,79171347292193),(1665,83569393803297),(1666,882795696649994373),(1667,563003285440069692),(1668,123709689569481),(1669,9335133486711153532953),(1670,8389607484),(1671,14832804046),(1672,959377232287178888),(1673,67707742059733873673289873),(1674,8302034750497363517593),(1675,16617114660564635238629881849370001412),(1676,131957436235919),(1677,563000534513369133),(1678,77380513828852892863684768),(1679,391858251249369095),(1680,64383048409795006278131837),(1681,9408852905718818726041),(1682,563012082607030308),(1683,14161453220),(1684,77380587633869427754631340),(1685,9335097462319832539309),(1686,125908511531209),(1687,140204713058535),(1688,9335178463332792803345),(1689,59928753020998),(1690,140754602025055),(1691,9261373532570748764310),(1692,572025879535558743),(1693,589329584920792349826102902918),(1694,761196308224721031),(1695,824251651280019591),(1697,1031445275242807497),(1698,135252481073318),(1699,563009333223759925),(1700,131957302001805),(1701,67707742059738821945401494),(1702,138003474981060),(1703,1153060609606721724),(1704,88859700516782703827542022),(1705,9445746396616225054880),(1706,436884902009765913),(1707,116561655931045),(1708,139103322169557),(1709,59928753020936),(1710,123709555384530),(1711,1148550409084117152),(1712,132507191951535),(1713,140754468642997),(1714,8855504633851362640032),(1715,77380587588826833874288800),(1716,140753663172761),(1717,463926290647785513),(1718,3154452488),(1719,4649011904367044902916),(1720,463893304023654407),(1721,9408979023553500029150),(1722,463901001544704022),(1723,140754468692149),(1724,47833453633555),(1725,463918595274121235),(1726,495452590436966473),(1727,495452590638293065),(1728,120960573923397),(1729,66498778815166203975770182),(1730,9408965501757622247602),(1731,9408979012556504359090),(1732,9445872508950931742893),(1733,139103322218702),(1734,77380144799411771899814089),(1735,423386199231766547),(1736,1085491219550249153),(1737,121502545084448),(1738,62129185644617),(1739,8117526774615044055237),(1740,9408839397120100843670),(1741,47832447107091),(1742,68727664713810),(1743,234200375970807812),(1744,391858252457099271),(1745,972895727750684819),(1746,423386197419933721),(1747,1013427027099984008),(1748,1080973868241920017),(1749,139644487065687),(1750,139652338819167),(1751,1751935993067790380),(1752,139646366089276),(1753,1080917243191697440),(1754,9408884439712303276198),(1755,563003286044188752),(1756,9408965512754148130991),(1757,391843407640846340),(1758,8412706206641659904132),(1759,4612194984565687156772),(1760,1139548160517742780),(1761,9408852905719624155286),(1762,999917878961578119),(1763,67623992074276),(1764,123709689569425),(1765,124809335447748),(1766,6510329888),(1767,30829305680793252013326340),(1768,1144037465621504206),(1769,16322195845417701916852228),(1770,7896107245602079424593),(1771,1071983720276615337),(1772,8117549280517545934988),(1773,8117549280517546090629),(1774,12885942327),(1775,21762140573662811898560516),(1776,17531416839961858464342022),(1777,508967237542551600),(1778,16980353230),(1779,14967087310),(1780,88255274414892394825711620),(1781,495452587550883862),(1782,495452587550908438),(1783,999917878961954963),(1784,1153060608667254963),(1785,130306893258912),(1786,8191327264454791602311),(1787,118211661455513),(1788,477901076598062975933941399685),(1789,1153051809688166560),(1790,3984951630217771196469),(1791,631425591254415637752457429094),(1792,454896551270432813),(1793,7933005263191407771793),(1794,234200376306352132),(1795,990909029500354713),(1796,990909029500002437),(1797,963883583378350217),(1798,139103590326441),(1799,454892702644117512),(1800,9076870068535266394247),(1801,3800484190580187258921),(1802,9076766458802244731033),(1803,463901001410486280),(1804,14905532195049400811564),(1805,216198623388704785),(1806,1153061709118554343),(1807,887253111956381721),(1808,3763460089243790000132),(1809,589329282504676333603024257111),(1810,3210048751038498021398),(1811,391851654179504153),(1812,549493036447842323),(1813,67076786372627),(1814,1819489987679658030),(1815,423386199232012307),(1816,328789163828887569),(1817,7969961814378463568008),(1818,454899300049502253),(1819,16782821947026167265237107175562993670),(1820,1315079681447624741),(1821,55531914371117),(1822,161082346160172),(1823,17531343052985563626119172),(1824,118209782268057),(1825,328789163828871193),(1826,1783487578738401321),(1827,4649083970759860535340),(1828,1035941177416278183),(1829,8707894634869595381927),(1830,292763116058746912),(1831,4612194981816908029993),(1832,69827377856572),(1833,4685981954812271992864),(1834,572010485164728400),(1835,4685981954812607651913),(1836,1035941177416278159),(1837,2089231806845364757556692634509316),(1838,255033179546553315131432206361),(1839,6678284360168126455881),(1840,6752080344761731047497),(1841,68723436593188),(1842,378340305340129286),(1843,14942326625993236824068),(1844,68726725025851),(1845,53331213156360),(1846,454917444944338976),(1847,68727664902229),(1848,360328106927792153),(1849,68010268698602296885641361),(1850,26391433519112),(1851,143617668984422448746939432964),(1852,423386199433338905),(1853,62128917299232),(1854,68726724976693),(1855,14610393325660497461292),(1856,4612194981816908292169),(1857,62129789599789),(1858,55530706509894),(1859,391843405828792327),(1860,30829748429675369062522886),(1861,7584063536),(1862,68727664943214),(1863,68727060938849),(1864,222109872169004),(1866,178284826119719436387782541316),(1867,990910679572619397),(1868,139104060448961),(1869,270245118056210477),(1870,8154032899861215109193),(1872,572019281996005414),(1874,62127776071727),(1875,14647106637931078631428),(1876,56630687752199),(1877,6913015855),(1878,14942110420226847948804),(1879,508950742452011053),(1880,118760209064086),(1881,118478493701241618152095750),(1882,12027736542807803166761),(1883,3468402264857574277144),(1884,633902378470199081030495633462),(1886,15089828495700107870212),(1887,1148557009711014110),(1888,12953329760),(1889,7584202800),(1890,1153027620096704561),(1891,123616465476733266517180420),(1893,26391433519140),(1894,56631627522130),(1897,15101305038),(1899,140202833862862),(1900,1765480327457226798),(1901,77078245480477026371338320),(1902,12147720246),(1903,563000536661114940),(1907,4501469469831491633191),(1909,8412706195643724668980),(1910,106115489988761),(1911,74357498236005667501957255),(1912,138000991666326),(1915,508966136890007593),(1916,123705863905296),(1917,2619680866042317520900),(1918,3136189716049170718726),(1919,490917101146767368),(1920,1157565308946219104),(1921,51132190195720),(1922,62127776243760),(1923,633902378470253128074449723588),(1924,98530110949524704778838022),(1925,2576009637333004807194080471728132),(1926,9335137994714801275044),(1927,13422469189),(1928,140754602934383),(1929,549493036112338983),(1930,243207575561093124),(1931,77380661294669605875671081),(1934,25841275027464),(1935,16980598990),(1936,1153061709118423223),(1937,141304224555134),(1940,1148557008100139191),(1941,1157564200911634496),(1942,9482765982246688776256),(1944,17114783798),(1945,1148557008099082294),(1946,76472749408817675288182838),(1950,1148557007965921332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131e0c18aa90559 0x131c4fa86250a25 0x1ddc3b7818318b6 0x10c41a384ab1392) (w 0xa4615084170522 0x36b430085ef0ddd 0x12ac22082ab11ba 0x24ec61644c78526)) (q (w 0x43c787850c9a 0x193453744db8526 0x1c7a312c2b30c6a 0x10c44898a5d10c6) (w 0xa4c20b8ce51006 0x136c53086251192 0x294c14882b3098e 0x3c1a148c2a10956))) (q (q (w 0xa4436844c78c96 0x18bc04c857089b7 0xffc05d4625827a 0x10c41a9876e8c6b) (w 0x38c38046ef882e 0x1de43948d13139a 0x131420b84410856 0x1e72380c147027e)) (q (w 0xd8c1d9840b1816 0x1cac0468549089a 0x1dca38fc7951b76 0x2d1c394c767098e) (w 0x13540a387010e3e 0x41df8349078e 0x10c400c83470956 0xa4426d8763082e)))) (q (q (q (w 0x1bbc27a897d0542 0x19340a986c689b7 0x1d82363c7850efe 0x3c46d042918522) (w 0x1d8c51282908ddf 0x1dba148c77709b6 0xd1c1a983490e52 0x136e20b84310956)) (q (w 0xfe4380c14f0e4d 0x1ca609f84d50e3f 0x136c1df83c71db5 0x180425584170862) (w 0x239c42344db8bde 0x211e32684a70ef3 0xa82431c5ef1d7d 0xa463bb829109b6))) (q (q (w 0x21243b242a1891a 0x212620b8c3c89b7 0x1dd4464c4930521 0x344763858692fb) (w 0x3a2c384822701ae 0xf0437c86ff0b5a 0x18bc7808557095e 0x105c1878889196a)) (q (w 0x183c15082910916 0x1dd2113c97d0c02 0x25bc3ea44db89b6 0x27237fc78d0ff2) (w 0xe7c37f86c71c1a 0x1ac426d80c30022 0x1bd437c86fb0d12 0x12bc24983c1078a))))) (q (q (q (q (w 0x122c2558001082e 0x22843b1810d0522 0x1db2061c2270542 0x6bc45742278542) (w 0x136e34687748543 0x1a2604684750249 0x122c11388c909b5 0x1d8406184ab0522)) (q (w 0x136e32687788187 0x2212028c051022d 0x9c40fc468d81fa 0xa7c36846c784ca) (w 0x1d9237cc0c30da3 0x1a840bb46ff82b2 0x136c41287ae8e13 0x1e941e2839706ca))) (q (q (w 0x138c272847507ce 0x12ac46487b30c9a 0x89c37c81530916 0x218c3ba42918522) (w 0x89c25582911192 0x136e6a885d28523 0xa4411384c51449 0x60c48f40c38186)) (q (w 0x30e0618776844f 0xac42f081830c49 0x3bf2148c30f0556 0x105c224803701b2) (w 0x39e43a14625902e 0x1de60868eb68df3 0x2096325856d1069 0x2442431c48f0ee9)))) (q (q (q (w 0x30c3814885828e 0x222610a86308e07 0x23263b080e31459 0x205c0718a2d0ec5) (w 0x30c37c87610186 0x28964508d4a92fb 0x294e220842b0f0a 0x27d2150c2930541)) (q (w 0x16246798cf703aa 0x1d9c1b287710a82 0x47c34483630ee6 0x22d400641d581c6) (w 0x1d404380810e72 0x29744e2876694bb 0x381400b81d51386 0x1a2401b810d085e))) (q (q (w 0x2724071811f009e 0x38c0008a531142 0x1de440b84170892 0x297c3d941d58ec2) (w 0x16d411f81de8d13 0x1db463a87748ef3 0x30c381897d03aa 0x1c0c3b641d58ec2)) (q (w 0x27160868efc92fb 0x44e28493193d 0x30c31249c5806e 0x294e06186f903aa) (w 0x1d7c0a988990ec9 0x2976529897d0002 0x21ac29981ad11cd 0x17ac253853d09e2)))))) (q (q (q (q (q (w 0x266e086899a94df 0x8844738d2f1acd 0x29bc3b78e351656 0x129c32682870ee2) (w 0xd8c3ba876706ca 0x34c01b80db0ce6 0x44e2875f0f22 0x11244cd88a101c6)) (q (w 0x297440b897d082e 0x294c38181d50186 0x15ec2d940c38eee 0x8861498ce083ab) (w 0x366c381c2290349 0x266e0878dcc92fb 0x205c3a189c5895a 0x13fa529c0c3095a))) (q (q (w 0x5ec04d4a5d8aae 0x2054158813d0522 0x29be063800c8523 0x21c2552c93f0185) (w 0x1db43ba88718cb6 0x294c5528ec11647 0x11e2529c7651392 0x294c3b044798856)) (q (w 0x18e419084da94a7 0x272c43f44db8572 0x19743cc49cb8606 0x1d9c1a789c30ee6) (w 0x58c3b6896f0ede 0xc0442282b118b6 0x7a23ccc0c3095a 0x60c67585490d22)))) (q (q (q (w 0x21143cc8b229657 0x30c2568a531392 0x294a3ccc7610eca 0x76c19d4b2382a2) (w 0x38c08f83010562 0x294c3cc8b23102e 0x1e663b087651392 0x331a4e4c8dd123d)) (q (w 0xc6c0614a5388ea 0x34406b86769647 0x2a965528edc968f 0x1e665528b230f31) (w 0xe6a552c96f0ecd 0x302e1b3844d005a 0x1d8262dc13f1b99 0x3a2c3b947998f32))) (q (q (w 0x7940ef8541047e 0x33f43b78b3f02c6 0xd8c02787710362 0xf0422689eb073e) (w 0x1e6420b8c0b1dfa 0x1b443cc4c75821a 0x327c63a8762993f 0x2a9263ac4170862)) (q (w 0x30c63a84ad1142 0x31d6450811e954b 0x30c2568aa50ed9 0x338610382a6954b) (w 0x1392552caa5193d 0x339632b8c9f8802 0x2a960008aa50ebd 0x1dc26a0c65d135d))))) (q (q (q (q (w 0x25bc7874d4b99fa 0x2a9406184ad1142 0x25be06184ad0eda 0x1b42552c57d0b5d) (w 0x43af879912de 0x34c06d88d892df 0x25bc31287989aa3 0x25be10385b48c4b)) (q (w 0x1adc6d0c6d50645 0x31ae32c8c6a9b77 0x38163db87d50fa6 0x174c3758dfd1c01) (w 0x18e418f86b70796 0xae435686b50452 0x105c223836509b6 0xf041cb46b5850e))) (q (q (w 0x435a83491bfb 0x1e643128417139a 0x146c1b746b58186 0x1acc31c86e70ba6) (w 0x136e22384db0572 0x1d9a700cb230c49 0x13144508e0d8f22 0x136c22680e31cf3)) (q (w 0x273414380010d6a 0x18943cc80c3082e 0x2bc0ff8e9a9d17 0xc8418f822d0d76) (w 0xf041e6839f00d2 0x1a1434e867b0296 0x406d866d0cce 0x27340618b23050e)))) (q (q (q (w 0x1e6440b80ef082e 0x38c73c83490c4a 0x13140868e8b102e 0x52e23c875a815f) (w 0x2124700874b0926 0x110425586b509b6 0x273414380c30002 0x1be43cc8625082e)) (q (w 0x31d2057c625015e 0x11343a980e3011a 0x1ad43e684db1092 0x27341438001095a) (w 0x18943cc80c3082e 0x28943cb422d815e 0x8b440b80e3091a 0xa7c220842b015e))) (q (q (w 0x8242d640af8f32 0x28943c88e048413 0x52c3a5422d9142 0xc6c104822d0ea6) (w 0xefc1e3844d01c6 0x24fc1a484db06a6 0x110421584ab095a 0x36406182870002)) (q (w 0x273406d86730862 0x189420b80af01a6 0x383451240c38f32 0x1aa421587431142) (w 0x30c40b834901c6 0x110405780d90862 0x43af8799082e 0x2be4d3852e8003))))))) (q (q (q (q (q (q (w 0x30e28a8c9b0051 0x29ca0a5c0eb0ce5 0x205a104c0110032 0x82c572422d938a) (w 0x288223cc22f079b 0x5fc4a044db8956 0x19ee2c6852e8c4b 0x79a342c1471251)) (q (w 0x1702354c2650356 0x195c5f546b58b26 0x1e462b781f88df3 0xac23ccc92d12a9) (w 0x67c29048179262 0x15dc56848498af6 0x24b618487929253 0x35ca49fc1411911))) (q (q (w 0x2a924d3c5950bd6 0x15dc29849c5848e 0x2a961b288bc944b 0x1442568c5950709) (w 0x268c0064b238bae 0x381611881be9c03 0xae2706c1e903ca 0x8fc2d94e798326)) (q (w 0x3a4e1ee83b09d17 0xcea74dcc9b0279 0x8a45794e9f85b6 0x234275bc2b91d47) (w 0x100470548d18282 0xd8c1d94ebb8b86 0x3e41614ec7809e 0x31d60278c749d93)))) (q (q (q (w 0xcfa44cc1591131 0x68446c4ecf9d82 0x28961b18a249da3 0x5da76ac3f90b65) (w 0x19cc7484e3d9c7a 0x3b861f383969dbb 0x30020e4c3150391 0xc543694ee384b2)) (q (w 0x3b9616d813c8da7 0xe72774c2611115 0x239c5974ef387ea 0xdac4c04b2f96f6) (w 0x239c3164b7b81d6 0x3bf60b48f0a9deb 0x286a783c3e9073d 0x280250dc44b01c6))) (q (q (w 0xf7c52b4f0b87ea 0xaf2787c6010c82 0x162c2984f198472 0x3c962c585c29e37) (w 0x3c9e1ac818b0a21 0x2fea797c58b0779 0x165c2974f378b2e 0x2be05785329e73)) (q (w 0x290279dc3750a61 0x3ba41a04f379e6e 0x3cfe07687629dd3 0x379a7a0cec11599) (w 0x2dbc5c54de79e1e 0x3c6e1ba8f1a9e87 0x17ac0fc89211e71 0x3c961fe8f249e73))))) (q (q (q (q (w 0x18b27a2c1b90019 0x15b40fc4f478942 0x181426686311e93 0x13327a5c62d0bba) (w 0x17cc3178a9b0bba 0x315e2c58c569e9b 0x3d3e473859117c5 0x128630184a10c5d)) (q (w 0x3062512c1931449 0x165c4734c198a72 0x2a343164f5197c6 0x3d4e2cb8be2951b) (w 0x24e27aac59f1291 0x18143c84f57832a 0x18a42ee8cf88f23 0x3d6e77e82a69eb3))) (q (q (w 0x18c27aec055022d 0x1e46473862d0f22 0x25027aacf0f1ea9 0x248a444c56f1112) (w 0x129c3c8494180b2 0x26ae2cb89aa9ebf 0x4b27b0c165054d 0x1640e74f63890a)) (q (w 0x264e23489929ecb 0x2d726ccc4bd1b31 0x119c4b44b5d8be2 0x3d9e1498a0c92d3) (w 0x20ea78dc53f1e35 0x17cc266483b8c9a 0x315e29f8c56899b 0x35027b4c5ef0c91)))) (q (q (q (w 0x192c7a74f6b82b2 0x1a5e2ed86969e9f 0xa42778c5e11de1 0xc4be4291861e) (w 0x2cbe2a08b2e92fb 0x15c27b6c30f10f5 0xd7c1d683ab0d52 0x63c14a81f90872)) (q (w 0x142c62380070432 0x178431785e7087a 0xc3c15884a90556 0x311e0ad8df88d53) (w 0x3d226fcc3c30b65 0x3d2631686310c0a 0xddc1d94f6f91ce 0xe2e1c585ba9ee3))) (q (q (w 0x3dce2ea85e1058d 0x16ba7bac5791c41 0xfac6574f778416 0x246648c85869ef3) (w 0x3d5c49c8ead1c59 0x2a1e1878a869273 0x3ab608b804f0765 0x29fa7abc19b1009)) (q (w 0x121409b4a7f85f6 0x8b6256822c9ef7 0x3df62eb85e50581 0x13c460c821519f1) (w 0x14cc2f282c6842b 0x2394225836301c6 0x112a7bfc4ad0be6 0x12b418d88e51df6)))))) (q (q (q (q (q (w 0x3e0666d87769df7 0x195c2b484a719d9 0x8fc48a85c499db 0x18dc0fc49158672) (w 0x1774316463791ba 0x7b416e8b029f07 0x69e01781a69f0b 0x2fa27c3c3631725)) (q (w 0x33627c4c35508de 0x336629c8569042a 0x22327c5c49d0779 0x12a46344f8d8846) (w 0x3e3e79b883e98d3 0x222e1a082671115 0x3d2a7c8c0010ed1 0x20d27a5c5f30a7e))) (q (q (w 0x39ea479c60111e6 0x9a41a04e7b895a 0x21727c9c3091ede 0x3e56256844f1eea) (w 0x1a527cbc1b503f1 0x192c3fd4f999146 0x6d43c84f9b8cae 0xa2c710844c9f3b)) (q (w 0x5a43394f9f8ba2 0x13c429d88d29f43 0x81c0fe85b49f47 0x3e9e1f585ac9f4b) (w 0x3a427d4c6011a9d 0x84c0f14fab84a2 0x209c3344fad8432 0x172431e85770a62)))) (q (q (q (w 0x19a62f984ad1efe 0x3dfe3268f53108d 0xce2729c1451ca5 0x156c7d34fab9f56) (w 0x3ebe6ca844a9f4f 0x3a447d581eb1c59 0x335a7d8c6731f57 0x33ba66bc2db066e)) (q (w 0xd8c2bb85370bca 0x3ece2f9844f10ba 0x21727dac41b1b9d 0x3ede4838ce7144a) (w 0x128c61785df18dd 0xc847da4fb98cb6 0x3ed60768ce70896 0x3ede25680ed1f6d))) (q (q (w 0xae47ddc039089d 0x12a477a4fbd81e2 0xf446e484109deb 0x1dcc31d8fa68823) (w 0x3efe0d68f6e9f4f 0x17743018f2f0a5d 0x3aea7e0c5410baa 0x1b1c0fc81e30b1a)) (q (w 0xbf43b185f3165e 0xb6c10d82a702c6 0x3efc7e0862d0c52 0x128c2208fa70a82) (w 0x177c4f04ebb871a 0x14da7e1c4a31f4f 0x104449083bd07aa 0x10466b384e50622))))) (q (q (q (q (w 0x13d42518fc31309 0x3f0452e86289f87 0x173c1518fc31f7e 0x1042151c4a31d76) (w 0x261417e85dd0c06 0x1d9a208c4a31ace 0x1d9a75dc83308de 0x13d41518ebb1b1a)) (q (w 0x14ca151c4a30956 0x1814301892111fa 0x3f0e29e84f10baa 0x14c469d803f03cd) (w 0x16b42da8577047e 0x155c17e89210ee6 0xf9c7e1862d0c52 0x13c4444838d09ca))) (q (q (w 0xef269dc53d0946 0x2484299852f07b6 0x13c42ea86050c06 0x25d43b94fc38a7a) (w 0x18b416d81570672 0x34ec09f86ff1f86 0x1dbc278853d1112 0x33b43b748898946)) (q (w 0x2226255888912eb 0x1d9c64bc46f192d 0x25d4676c4a31d76 0xa8e3b682a31112) (w 0x17842fb89d91c45 0x30cc39348898bba 0x10f40ab83470ee6 0x128c2ea85df0822)))) (q (q (q (w 0x128c4c2883308de 0x261444487628823 0x359c18882fd1242 0x20cc251841109ae) (w 0x15dc42f441199da 0x1d8c67e8dd706c6 0xf9c6c144118822 0x1b1c2c683630b86)) (q (w 0x1d8c2f988e7165e 0x18b43b382fd0a82 0x130a26bc4a31f82 0x363478d888d0842) (w 0x18cc26b84a308de 0x128c2088fbf0882 0x135e25489848823 0xa8e15184110ed9))) (q (q (w 0x30dc2ab87110ebd 0xb6c389875e8823 0x10f41a3876f0822 0x104625189850bbe) (w 0x139409e8dc90135 0x1d9c4e3872690bf 0x24860ab875f0ee6 0x128c61b856f10bd)) (q (w 0x1d7c738876690bf 0xd1c49084e507ce 0x248625185df087a 0x1d9412a863b0b5d) (w 0x18a42ab875f0ee6 0x3e2425584a31242 0x55c62a44118822 0x25d612981d09243)))))))) (q (q (q (q (q (q (q (w 0x1d94393816b11ae 0x363466c875f0ede 0x12ac20884a31242 0x3ecc08783388823) (w 0x5ac72148d7854a 0x1dbc3b3876504aa 0x20cc237875f0ee6 0x7440da88d69243)) (q (w 0x1d9412a80671ebe 0x1d7c3b987670ec6 0x3eca46bc9211f12 0x7440da83270296) (w 0x5ac03383171ede 0x1dbc3b387630eca 0x336406780d50ebe 0x6d47b7414b8946))) (q (q (w 0x1d8c2668f6e9243 0x11bc29f888d0bc6 0x104446b84a30296 0x45402a8fb08297) (w 0x1db2208c0cf01aa 0x43b482a30296 0x19a429e84d68297 0xa8e25681b11112)) (q (w 0x19a2266c1451b99 0x12b426644d78362 0x52e0a58765099b 0x1c8a26bc54109ad) (w 0xe741a383631b96 0x3ec246bc3eb073e 0x33c06a80eb021e 0x2cbe1a5839e93b3)))) (q (q (q (w 0x2cba62acd810735 0x15c7d84cd987d6 0x3544ec811719fb 0x29645a94d3b819e) (w 0x45466c4b5390ba 0x33663b3876f1a76 0x14f446b811519f9 0x33c06a876719b2)) (q (w 0xdf42f1872291af 0x11bc2a1871b111a 0x336602482bc8e47 0x1dcc3b2872311ad) (w 0x64438d4723894e 0x1c8c3b14191992e 0x1c8e0a586330cc6 0x1dcc3b3863b1ef1))) (q (q (w 0x3eca46bc7650ebe 0x9544ec897f0326 0x1d943af87730ece 0x25c445548d791ae) (w 0x145c01581b91c42 0x11bc51f871b082a 0x33c06a88d7071a 0x16ba38dc6330cc6)) (q (w 0x2964341863b078e 0x3e2435d86730f4a 0x1eb418e83171d22 0x10440e8816b02ca) (w 0x1ec43bd89d904aa 0x33c06a871b0f46 0x1c8c0a586330cc6 0x195c3b644119f22))))) (q (q (q (q (w 0x3882208c14b0822 0x444227871b8062 0x1c8e25680cf01aa 0x131433184d70ec5) (w 0x38c16048d78c66 0x22342f384150896 0x12b4262844108f6 0x15a4388876e92e3)) (q (w 0xf14317875f0aae 0x31ec08b80e31de2 0x239c28b8723028a 0x19a40da84a90eca) (w 0x17cc4b8838d0a7e 0x25c631984c50cc6 0x1e8a4ecc4ad1b99 0x1da446b8971099a))) (q (q (w 0x52e000814b0822 0x105421e83eb1c3d 0xf7c29644118896 0xd6c283885f07b2) (w 0x11ec0ac8d67077a 0x177c301843d111a 0x12a4634862d1f06 0x13362f984410612)) (q (w 0x217e2378f891065 0x350c1a387110fe5 0x18b42ab85df087a 0x1e1418484a918d2) (w 0x56419f48d790be 0x13344b8c7ab15ba 0x52c1978f4111ae 0x235e3358eb2899b)))) (q (q (q (w 0x12ac23d86ff19c9 0x3c7c2ef8889111a 0x12a44908f4b0c5a 0x133419784410612) (w 0x52c19789710296 0x25c61d0852c899b 0x18f423d85770a86 0x177c2fb843d111a)) (q (w 0x12a47c1862d0baa 0x135c1514cfd95ba 0x1314197844119fa 0x122c20842a3895a) (w 0x12b45fe8e57021e 0x33f60878e7a8823 0x11ec2bb83ab12e1 0x17dc21e888d0c7a))) (q (q (w 0x12a47c1862d0bbe 0x131422085f30612 0x4fc08b4d3b895a 0xcfc3918cfd1acf) (w 0x1ec456e877b0822 0xa8c19785171a76 0x25c2151c14b099a 0x18f423d85770a7e)) (q (w 0x177c2fb843d111a 0x12a47c1862d0baa 0x131425682a30612 0x1da40a58441099a) (w 0x222c52842a38002 0x1046184813d1be6 0xcb60a5832d0545 0x112a266c115073d)))))) (q (q (q (q (q (w 0x11ec446841519fa 0x18ba4b8c4ad0882 0x350c6b283ab172a 0x15dc09f843d111a) (w 0x217408b841506c6 0x33f4391844b089e 0x12b428b8971071a 0x196c2f987730952)) (q (w 0xeae3b183090cb2 0xfcc72b83c51ce1 0xcb41d587688e47 0x52e0a582a30002) (w 0x19c539847b12ed 0xefc1cd42a3871a 0xeae0758f5c865b 0x35320a5c14b0ec1))) (q (q (w 0x56474c862d0822 0x104625483090cb6 0x25c65a9822f10b9 0x12a431689211111) (w 0x2b766ee814a94a3 0x2e560b581651a2d 0x33f6262865b1d9d 0x1c8c4b84d178eda)) (q (w 0x241c7de8fb51c42 0x3b41848d17095a 0x1c8e06780d5050e 0x1c8a4b8c30919f9) (w 0x52e0a58add0a2e 0x3b46738fbb1f69 0x52e0a587608e47 0x113256ece4d03a1)))) (q (q (q (w 0x273e20a85e3139e 0x1dda5aacb550671 0x1d8c0a5876d1efe 0x307c20887fa99fb) (w 0x2e561438b949a2f 0x373c4e6836718a9 0x45419982a7172a 0x3b415c80cf01aa)) (q (w 0x315618c8315050e 0x45c03380571b9d 0x1f1c15c831918aa 0xa1c07680cf01aa) (w 0x25242cb88469a77 0x12a469d85eb0c9a 0x19c6e748478a2e 0x1bbc15c81170632))) (q (q (w 0x1ef44468c55082a 0x1104254884708f6 0x33c06a814b0a2e 0x1bbe14380ed071a) (w 0x1bba423c9710ff5 0x1da40a58cfd1a2e 0x3c8c42f46ef8002 0x1e924b8c14b0fae)) (q (w 0x25c4326885f1efe 0x3bd24b8c6ef0eda 0xef262ac6011ea6 0x24e43894cfd9172) (w 0x10fc401878f068e 0x1f5c2378c970322 0x193467641918f8e 0x25c43b684a90322))))) (q (q (q (q (w 0x52c37780cf01aa 0x1f4c780885e8323 0x345c0c8880d0fee 0x43b486ef0296) (w 0x317441d8ed68323 0x1dda377c6010bd6 0x3e6c377885f8296 0x6463b6814b0322)) (q (w 0x23ec38683cb05d9 0x29cc60581150cd6 0x223421f8415068e 0x11041c683f308f6) (w 0x12a426280cf01aa 0x52c0c885170ee6 0xa947658e2c85db 0x95402a83390ce6))) (q (q (w 0x1bbe38d844c80ab 0x239c6398fad0ae1 0x22346a183a11b6a 0x150c2548601087a) (w 0x1d9c2a189cf0743 0x17ac0a28117009e 0xe8238dcc1f0eca 0x12a421e888d075a)) (q (w 0xe842f388ae8743 0x1c6c0d880e30ece 0x1543af49398362 0x33c06a8145022e) (w 0x95456e40558eca 0x44408787650ebe 0x24e43b9805580aa 0x217c0c88c1f05da)))) (q (q (q (w 0x1dec7438dde9273 0xce416d8aaa92e3 0x514698897104aa 0x1e2c47587fe92e3) (w 0xd1c23d8d4312e2 0x10542e6843d111a 0x131422081170dde 0x1d8a475c1450952)) (q (w 0x10541d081930572 0x145c08b86ef0ba2 0xa1c73c43a1828a 0x307c1d087a30e36) (w 0x1543e143a19e7e 0x3cfc3b383a111d6 0x33c06a85171272 0x217c0c88c1f0c02))) (q (q (w 0x156000876905da 0x1540a58d2f0eed 0x8405a40558ec2 0xfdc029414b804a) (w 0x199c34380de80a7 0x16cc2b18e7e8323 0xbb672283eb0b6a 0xe860c88017054d)) (q (w 0x3e5202ac0550e85 0x106c71746ef9e2a 0x217e2e882a68e37 0x16422780351219) (w 0x106c22548eb86ce 0x23ac486c1911e2a 0x23ae12a8b7f095a 0x13a42ab83e71ded))))))) (q (q (q (q (q (q (w 0x34fc00649398c52 0x13824b8c1531886 0x14dc1f383bd07be 0x484027803f073e) (w 0xd1c2f980fd0372 0x20ba4e7c471087e 0x273c5324aab804a 0x10840a98aab0bc6)) (q (w 0x11c421f84390846 0x273e02a876d0946 0x213c51f842312e1 0x166447349718002) (w 0xef46e081b90a6e 0x27b401f85550a0e 0x340a985f314a6 0x177c5f481530242))) (q (q (w 0x28fc21084230bc6 0x294c01088a494a7 0x38243b34a5397d2 0x294c555c0fd001a) (w 0x28fc21184a312e2 0x15400089cf109e 0x32443b249718eda 0x95c71849cf8956)) (q (w 0x1542388cd494a7 0x108c220810a9817 0x42e02a8471147e 0x1382621c3d50779) (w 0x310c22584ab1142 0x42c02480470a6e 0x176420a85e30842 0x11c42518971147e)))) (q (q (q (w 0x42e60580e300aa 0x3bf24b8c0f11591 0x42c3b64ac9863e 0x302e41683bc8217) (w 0x195c23884a31aa6 0x1540858c9182a6 0x25ee4bd8a668217 0x18a43f9855702d6)) (q (w 0x29a43894cd597d6 0x345e1a5871299db 0x3e7a4bbc9770e25 0xa2c00c88a30d2a) (w 0x299c3898d170ba2 0xa1c1d0469582d6 0x1da4085876c9a2f 0x3e744444d3b8002))) (q (q (w 0x222625684a90c5a 0x1bba6c0c28714cd 0xa2c4758b7f005e 0x95415381d10396) (w 0x15146698c708ddf 0x10da669c56906aa 0x35d26dac49d0842 0x35ac3b74d75850e)) (q (w 0x370660f87649ad7 0x8562b485390429 0x375e2ec85e7057d 0x1d9a710ccb90779) (w 0x1c42717c72707ea 0x17344f04a6994d2 0xc0c3b049e1882a 0x3916004835e9c63))))) (q (q (q (q (w 0x18044a485911de9 0x39e61118b128b23 0x3bca73dc4a918dd 0x18044c24e7f80c6) (w 0x33b42ef8cd49d33 0x3ace1a3871099ab 0x3aee2ef855714d1 0xb6c765c62d0c62)) (q (w 0x29745f24cd599aa 0x33b453385df0b9e 0x18b252ec16b0946 0x297416d8c371d76) (w 0x177c21b4a5d8946 0x29045c586b497cb 0x163c5f142f785ee 0x30de25a8c5c8d6b))) (q (q (w 0xab251fc46f147d 0xa4c6068be9004e 0x29047a44c0d88e2 0x1b1c65f81f89d77) (w 0x15a42ee86050c4a 0x11c460546c78a8e 0x7e265fc7431817 0x12d465182d11896)) (q (w 0x21ac47983bd0842 0x1d8a479c4a305a3 0x1ddc251886b1e9e 0x3b3e357870e9897) (w 0x33c2778cc630eed 0x17346be46c78d8e 0xd947134ef39022 0x166c6304ef58336)))) (q (q (q (w 0x11c40a98d529e03 0x21fc0c189369e37 0x56477449378606 0x3b478889809dd3) (w 0x11bc1fd84de9e23 0x137e0c988f087f7 0x269a791c34b1719 0x362431b49a78976)) (q (w 0x3c44255844e9b13 0xc7c35f4f1181da 0x3d261e38b3c9e83 0x1d7c7a5c16b171a) (w 0xb6c6a74f538ede 0x3d763c48d4f94ce 0x1dbc3008d4f0ebd 0x1ad41de4d4f850e))) (q (q (w 0x1ebc1428d870842 0x34bc30084f31eba 0x1eb235acf531a9e 0x353c35a87fd18aa) (w 0x358c3b046b59ea6 0x2fb235ac6b518ab 0x3c8c3b34d4f82b6 0x38bc2694f538ebe)) (q (w 0x1545f68d4f027e 0xa7c2208dad0ee2 0x1fd25f6cf530eca 0x1e143e68d3b1e46) (w 0x1dbc14f86b517da 0xb6c2548eca97db 0xc6c143878f14ce 0x2d8c2e88e369a77)))))) (q (q (q (q (q (w 0x2084408857f1a9f 0xc5c3bf89d31afe 0x15fe3bb84ad1e96 0x1a5416d8a510ec5) (w 0xa7c3b88055021a 0x15fc3bb875f095a 0x15fe5f686b51a76 0x15fc3c284a919a9)) (q (w 0x25d22bfcc550ede 0x108c5ef469580ca 0x1dda35ac4390242 0x155c4bd49759b82) (w 0x5ac316883505b6 0x382435a497b8c02 0x4fc3a186b588e6 0x278422580e3021e))) (q (q (w 0x12b46e684a902d6 0x15fc4ba875f18aa 0x25ea4f0c76d0ede 0x31543af87770952) (w 0x2cf40e189a092f7 0x3e34555812094a3 0x1d8c23980890952 0x373409f8d011a06)) (q (w 0x25ec18d84ad071a 0x1db43b789e10afe 0x25ee29f8f248aff 0x25c438d831f1eb5) (w 0x1fc41049e1850e 0x1e8c3e087b713ca 0x8541aa89e118d2 0x15a46f8829f087a)))) (q (q (q (w 0x21dc16d85df0baa 0x1fe4ba84ad17d6 0x17043ca8a551dc1 0x10f45c58545068e) (w 0xc0c18382151eb2 0x18142ef88770ad2 0x358c3c94aab97d6 0x18f42bb807f1556)) (q (w 0x25d42568beb0bee 0xbde17b8f8a80ff 0x18f42bb8f430b81 0x15a417b89e70bee) (w 0x122c26783e70eca 0x1d7c4ba84ad00fe 0x64c7b9407f8afe 0x20844f2877b01c6))) (q (q (w 0x25843c4877f0636 0x217a17bc4411082 0x36b44f28811038a 0x20243eb83650736) (w 0x8fc2e048418882 0x217e269833907ce 0x1c9a555c4050e4d 0x2aac2e0879104d6)) (q (w 0x18f42bb885f028e 0xef417b8841095a 0x85421e834706aa 0x13d42d2860f053e) (w 0x17dc2ef856919b6 0x21dc16d8beb0c06 0x1fc2548d630ec2 0x1efa03fc76d0afe))))) (q (q (q (q (w 0x33b43d042158612 0x852135c8030f1e 0x294210ac2db19da 0x1d9217bca1d0af2) (w 0x31a43be457f8606 0x85463487929083 0x261431185df1082 0x3e6210ac07f0afe)) (q (w 0xa2c418810f0032 0x1c4c0b58a670ba2 0x12a410a457f93c2 0x188e0ad888a842b) (w 0x1e4e5348d630f41 0x18b440185570bbe 0x1d7c254883f0c62 0x188c02a483f8eca))) (q (q (w 0x261c48887fd0e72 0x18b42fb84ad0ffe 0x154311872a9083 0x29a43ce8a5b1222) (w 0x177c31885571082 0x18b42fb84ad0c7a 0x4fc6fd85708e57 0x1d7c6b186310e56)) (q (w 0x12a403f8215107e 0x86c2b842158eca 0x18a42ef826a8e57 0x358c16d872b106a) (w 0x1dba135c4a900fe 0x15fe2568c550afe 0x9ac16d875f13b2 0x18043c9880284d7)))) (q (q (q (w 0x18c431685570bbe 0x2764314c75f0952 0x1cac199857e8e57 0x854135875f0c52) (w 0x9ae03f8772842b 0x24b22bfc3090ec9 0x1c6c0c84629861e 0x1e4e2bf8fa88e57)) (q (w 0x20345048c010e81 0x1e4e3c98776907f 0xb3e4c382cf0645 0x286a191c5f715b1) (w 0x2fe2420c9870b92 0x1724408485f882a 0x11cc21b488b930e 0x1cf46d4892d86aa))) (q (q (w 0x122c31685df0c46 0x10e24ecc4d109a6 0x18b42ef8d4308f6 0x12b422084d10916) (w 0x1e4c2bf84ad13b2 0x1cc203fc07f042a 0x18b42ef892d0c46 0x1dc46b180548c47)) (q (w 0x18b42fb89870c46 0x2ff426889110916 0x1e4c256821500fe 0x2f94316407f8afe) (w 0x1e4e0cd8ea08c47 0x1d9403f857f154d 0x3ef47d082a680ff 0x15fe369871b050e))))))))) (q (q (q (q (q (q (q (q (w 0xb6c03f8a990ebd 0xa1c7b0491184d6 0x3cc44a4457f8afe 0x155c2d7892d8aee) (w 0x9543bb8835906a 0x15fe3b0857f0952 0x32bc2bb86450eed 0xb6c2bf84ab0996)) (q (w 0x37e450e457f9ac6 0x1d9a4f0c57913b3 0x278447587711f46 0xc6c00086ef02c6) (w 0x1d7c12a82150afe 0xb6c1358911028a 0x15fe6b1876100fe 0x2a42377c47318e1))) (q (q (w 0x18043bb48eb845e 0x24462bf84a90c5a 0xc6c3b188890ee1 0x12a42568a8d0af2) (w 0x1fc2bf826b1222 0x287203fc76d042a 0x369210ac9870646 0x15e46f6426b8c76)) (q (w 0x10f42398afa8647 0x4f463985df111a 0xc2425481511aca 0xce412886d28aff) (w 0x244606a86729113 0x1d9204ec4a90139 0x131403f8a1b8cb2 0x10e442f86b494a3)))) (q (q (q (w 0x110479646b588e6 0x12a46b28c7290bf 0x29442bf876494b7 0x2a3638d8ebc94d3) (w 0x19dc54688311f79 0x2a7c03f4a8d8e36 0x12a45434a9f898a 0x1e747a58804950f)) (q (w 0x50c39e8a8700aa 0x1d643af8dcd027e 0xbda543ca5114d2 0x1543ab85791456) (w 0x28ae25483090d52 0x112c01b80e71ee9 0x39c427e85cd11ca 0x16b459f83c502da))) (q (q (w 0x28ac1f7855b099e 0x1d7c5348a9f150e 0xfbc5624a2b8eca 0x1543fe8a878af2) (w 0x12a418486a91006 0x28ac3ff87bf0c9e 0x131403f8a5114d2 0x28ae262807f10be)) (q (w 0x252a528c64b0eed 0x252e0b385c709da 0xf2c59f83c509fa 0x13f44a5850294d3) (w 0x29a426783c3077e 0x16943af8a2b14a2 0x1e724a5c4c500fe 0x3bdc534c711013a))))) (q (q (q (q (w 0x133c09f83cb078a 0xb6c52d4aa789a6 0xefc09f8a689557 0x2a9c1f78dcd0786) (w 0xcbc4a586630ebe 0x29a6262807f1456 0x2a9e220864b1b59 0x1dcc56cc55b1ded)) (q (w 0x28ac3af8a69154e 0x2aaa5f2c4c500fe 0x1dcc1fc8a990e02 0x1d7c55386630c02) (w 0x131403f8a2b065e 0x29a65348be50996 0x58c0b58b570f41 0x2cfc5a284d49557))) (q (q (w 0x1d740a28aab168b 0x1fc325894b095a 0x29a43af8a2b098a 0x2b661f78ad89297) (w 0x58c0b58b570f39 0x2b643ac8145168a 0x28ac3af8a691296 0x53c52d494b8ede)) (q (w 0x3a8411482ce9457 0x18f41178582859f 0x2aec3d245838b92 0x1f443a6805501da) (w 0x1fc42f8dcc94d3 0x2964387485f898a 0xf2c539870500be 0x1054222843d068e)))) (q (q (q (w 0x133c2458d8306ca 0x1bb434d4a5987e6 0x1bb614381490ba6 0x26437686df0f69) (w 0x38c404810d014e 0x155c4cf81d08ddb 0x1d0441f80651402 0x2a3478a483f9412)) (q (w 0x1c14539871500be 0x17dc3178557078a 0x2964225883f0dda 0xd9c1b2880909e2) (w 0x1aa409e8d830f42 0x43409f84f50612 0x1bb61f984cf0916 0x17c336869d0291))) (q (q (w 0xf143418a73138e 0x93c0e7483f8836 0x267e33586b700be 0x267c34d8a530291) (w 0x267e38d82b7063e 0x144c28a84f10aa5 0xd1c2ab8163138f 0x19450085b503a2)) (q (w 0x3c52500c38d04ae 0x29cc2be805f133e 0xd9c1e583c50b5a 0x133c41f844b0892) (w 0x2c1c376810d07e6 0x193c3af885f1296 0x36b4262807f0cb2 0x131403f84410c9e)))))) (q (q (q (q (q (w 0xd942228b528ddb 0x8bc1cf8d8300be 0x10f41a385c90c7a 0x1bb43b24445882a) (w 0x1054615839a8ddb 0x308a4cfc81106ca 0x22343d88a09882a 0x267c40280551576)) (q (w 0x1d6425680670952 0x11ec307878b01c2 0x19641c684410dda 0x1dea529c4c500fe) (w 0x15455d888d1412 0x1d144b08cff0f12 0xa8c3ae477b8882 0x133c24584c50882))) (q (q (w 0x387c21b478987e6 0x122c1f98415107e 0x14b42838c72907f 0x15dc2ec85df087e) (w 0xc242788ac5111a 0x11241b182a30eae 0x122c3c4888b107e 0x193c3bd83f3099e)) (q (w 0x1314220847b00fe 0x12a41514507871a 0x1dec28384ad0eba 0x252c03f864f14a6) (w 0x1104376847b10be 0x2d42283c38d098a 0x3edc695830f1e9a 0x1f0429c84f100aa)))) (q (q (q (w 0x1f0c2568569133e 0x12a43a5860f01c2 0x1d2c03384a90546 0x1bb423d85070efa) (w 0x131403f8441071a 0xffc1de42a39296 0x1bb6254843e8a0f 0x1d9c3bdc35508e6)) (q (w 0x20fe4a582a30f13 0x2a1a42fc5e30a25 0x10544464961895a 0x12b44b08a690896) (w 0x1f4c23d84a90612 0x196432784410fae 0x1fa4cfc4c500fe 0x1dc2504c4c5160e))) (q (q (w 0x3cfc2254a5380aa 0x294c55d843d082a 0xd5418489610e86 0xa8c4cf8a09153e) (w 0x36b4254883f1296 0x131403f84410c9e 0x333422742a38eca 0x20fe40883650b9a)) (q (w 0x1fa4b0cbdf0761 0x37324cfc4c516c2 0x267e220899f1b5a 0x13541e58ef70ebd) (w 0xa8c4cf876707e6 0x3ab23bdc94b0ef6 0x14324cfc363088e 0x28261aa85451b96))))) (q (q (q (q (w 0x45c2238b93087d 0x110423d87d700ce 0x2824256875d098a 0x1dcc32585690952) (w 0x198c16d8aae9413 0x28242d282551532 0x1fc3bd8dcd0ebe 0xa8c197894b098a)) (q (w 0x192c22287768ef7 0x2db40dc8668888b 0xc6c28680bf0ec6 0x14e42788c191df6) (w 0x17c22287770ee2 0xf141cb839f06ca 0xa8c3bd8145099e 0x192c4a585690ebe))) (q (q (w 0x12a41f484c500fe 0x11cc66944458ece 0x11163b9894b088a 0xfcc26783cb1ded) (w 0x282466587669413 0x252c151875f088a 0xa8c3bd8d030952 0xc3c2a98cf8888b)) (q (w 0x31cc2eb85eb0622 0x3bdc2bb85570c92 0xe343af8773195e 0x2a9c33186010956) (w 0x252c3bd84450996 0x131403f82a3065e 0x1dec681894b0f12 0x10841de407f8546)))) (q (q (q (w 0x111660f87768547 0x15fc3bdcc6b00fd 0x1d8c26b87708aff 0x282609f8acc9297) (w 0x12a431682db0741 0x1c6c08680010c02 0x1ddc32582871f7a 0x37721d0ca5118aa)) (q (w 0x19d21d0c3a10afe 0x20fc41080350836 0x164233ac9e51022 0x192c3bb87630bde) (w 0xe84528c777107f 0x135c4d487c094a7 0x38c41049a98f46 0x21c26b811f0ee2))) (q (q (w 0x135e09f8d010ec6 0x70452986751295 0xe861d0810d00fe 0x1d9a33ac6a90ec1) (w 0x252e25486b58d6a 0xe84529cdcd027e 0x1ad252ccdb30743 0x134c1d087730e3e)) (q (w 0x1ad652c84d10916 0x1cb238fc8c50249 0x8240c84a59829e 0x2a1e148876094d3) (w 0x21c08f80e31f5d 0x1fc09f8d010ede 0xe842bf87730eca 0x1ad409f894b0d6a))))))) (q (q (q (q (q (q (w 0x15fe32c8c948743 0x1dec66d8ddd0eed 0x1dcc268848b0742 0x1dec3b246b597fa) (w 0x252e2548f808ef7 0x1dee1d0877b0636 0x4340008a690ee5 0xa1c7de877b0e36)) (q (w 0x1e74254829094d3 0x2a362458a868523 0x29a414883f3099e 0x1fc35a813f0ef6) (w 0x1ad632c8a088523 0x210a3bdca3b0ec1 0x1ad425485a51352 0xa446e684f50c1e))) (q (q (w 0x252a35ac07f0742 0x1fc6e686b509ae 0x1d8a26bc2910742 0x360c1b183651a96) (w 0x1dcc1f984cf0916 0xe8403f829109ae 0x2342a483b88523 0x294a1d0c35508e6)) (q (w 0x364c67842918522 0x15fc2de83e707aa 0x15a42a3865904f6 0x1ad60778ea689af) (w 0x1112421c4ed1cd9 0x11163b28291095a 0x192c62e88430ee1 0x11046d6876f0c02)))) (q (q (q (w 0x22224a5c2910956 0x365416d89cd0d02 0x2cfc52d81731cd6 0xfcc69884d50e02) (w 0x36b43b787730c02 0x43403f81c10882 0x5ce4a584450522 0xae418c83151d11)) (q (w 0x5ce0b98674888b 0x279c24582db1229 0x15a43008cdb0c96 0x135c3b28dad0d03) (w 0xa4403f84410a8e 0x2e3c3b244d782e6 0x13c429e89f09113 0x22246d649158326))) (q (q (w 0x24543b848898882 0xd8c22383650572 0xfcc26a83c5072e 0xc5435b49158ee6) (w 0x9441b285870e1a 0x16b42da8397048e 0x252e25683cb078a 0x5cc14384d71229)) (q (w 0x13520b9c07f0522 0x5cc40683f31296 0x12b403f84d71112 0x3cd20b9c6750522) (w 0x135e14884ab0882 0x2cfc2ad81630ef1 0x21c42187710362 0xfcc69884d50e4e))))) (q (q (q (q (w 0x29443b1876f0ee6 0x135c14884ad00fe 0x11046d6860102e6 0x151c34047798522) (w 0x210e1e283968d03 0x210c1b183651a95 0x1a043b983f309aa 0x12ac03f87631e66)) (q (w 0x5ce3bc81730522 0x36aa340c84309a9 0x3a120b9c29102e6 0x192c62e877106ca) (w 0x2bac3b247798c02 0x15340c981e29087 0x22261c6851713a6 0x22243b885eb1b71))) (q (q (w 0x239c153826302c6 0x21c2548a5b19ae 0x1de43b988431a02 0x4fc255807f0ede) (w 0x180414881730996 0x27e2444c675050e 0x3aa40c889158836 0x24c09e494b86ca)) (q (w 0x155c79c83cf05fa 0x30942878625068e 0x252c3b884f10a7a 0x335c153801702c6) (w 0x210c2548cdb0ee6 0x4fc086807f0002 0xa440b984c90996 0x24e14388890c02)))) (q (q (q (w 0x1a433e89150cd5 0x3aa41cb839d002a 0x24c33a401586ca 0x24e2ee853680d3) (w 0x1a614880691b55 0x8ec4b242fd89ae 0x239c7b482630b36 0x1de46808a2b010e)) (q (w 0xe3426287630ede 0x135e26584ab0c02 0x341ad81851a09 0x34fc043811f01f2) (w 0x135c09f87631a02 0x5cc148807f05fa 0xa442208dad00d2 0x192c645843880d3))) (q (q (w 0x176451041738882 0x1dcc2ad888d0b5a 0x12ac26a848b02e6 0x1a43b384730c02) (w 0x5ca17ec2910ede 0xa443b384730952 0xfbc3b9417380d2 0x332a17ec2fd02e6)) (q (w 0xe841f384d50916 0x1a403f876705fa 0x10431a83bc85fb 0x239c006842104c6) (w 0x28ac090888d1c12 0x11cc04684a91f1a 0x180409f87671a02 0x1fc17e81730f12)))))) (q (q (q (q (q (w 0x11046d68dc100d2 0xd9478840698522 0xa461e585ac82e7 0xbf606a80cf0ced) (w 0x373c02e80191e0d 0x223226bc03906ca 0xd9434046259052 0x1a0603487428c6b)) (q (w 0x161431ac3f30c69 0x3b9a3bcc3651302 0x34c42c289810886 0x37342ff87791bbe) (w 0x373c33586730e1a 0x33c18c83151d0e 0x3b408b82b901aa 0x1fc0e0860f0d02))) (q (q (w 0x370414386010c66 0x17fe0348dc11a06 0x358a3bcc47b0c49 0x17fc3b087730c96) (w 0xfbc12888748f13 0xe34036867d0d6e 0xc3c639862508f6 0x70426284410ec2)) (q (w 0xa4426a46258b4a 0x8a418a86248cfb 0x1e246988b191b36 0x3b408b8e870022) (w 0x180403f80010d02 0x18962ff80691b82 0x225c66d877918e5 0x1d1c04e84a9061e)))) (q (q (q (w 0x17fc312813f028a 0x131422086011b82 0x69204ec06900fe 0x217428e85831d9e) (w 0x112c03f81c10eee 0x160e076844f0072 0xdbc2ffc6e70d65 0x160c3bb8987034a)) (q (w 0x8a401c85c909ae 0x339c38d844f0896 0x3b404e807f0382 0x2742208dad0d02) (w 0x15241aa83b2813b 0xa4c5e588dc834b 0x110c28f44d78bde 0x2743b144438b9a))) (q (q (w 0x17bc32585908b07 0x18961f7867c8b23 0x12b404e883f0ee5 0x37342208dad1b9a) (w 0x18047b487628cfb 0x19f431285770956 0x37346d5809d1b9a 0x58c1a388948c4b)) (q (w 0x18bc2ab8b3d09fa 0x152446944fd89da 0x18940a28dc08cfb 0x22a43b946b38d02) (w 0x1fc3b2813f0612 0x1d1e3408625028a 0x21043a0c9270e81 0x1ac40d147798612))))) (q (q (q (q (w 0x217411286d9006a 0x15e410a82cf1d42 0x1de43e386630952 0x131435987470b4a) (w 0x4fc04e807f0382 0x1a043128143028a 0xc243a0409d8b06 0x4fc2568dc10f8e)) (q (w 0xb3c04e8770859f 0x514034807f00aa 0x1aa434086250286 0x1fe47e83b480d3) (w 0x11cc04683a11b6a 0x195c6b1409d86aa 0x12ac60d8a3e859f 0x1dba2c1c4a31b1a))) (q (q (w 0x1d7c3b0865714ba 0x195c07685828c4b 0x1a0677a87708b07 0x1db2359c365122d) (w 0x58c7d3474180d2 0x1d1e27682b109fa 0x1d9a3bcc6250e81 0x10f43b883470d66)) (q (w 0x1be42ef875f0e86 0x1d042518c910ef2 0x1de63a086571ac6 0x15a41aa85450715) (w 0xe2c6b186248717 0x195c3bc846f080e 0x1dba1c5c4410e82 0x105466f4625954a)))) (q (q (q (w 0x12ac1cb8811068e 0x11c427484e307ce 0x13a61b284a302be 0x10463a084110ec9) (w 0x1de63ca8f4b0f9d 0x1acc1dfc3bf1659 0x233a3c4c3650d67 0x1804435893905b6)) (q (w 0x3c7c49c479584aa 0x11c40a984a31aa6 0x20a63af87430ee6 0x20a41b286b30ebd) (w 0x1d9c1c587410822 0x1e1c45e878e9053 0x3c8c3ff47878f16 0xd1c5f4479d8f3a))) (q (q (w 0x200c3d08471171a 0x1acc3ce86250eba 0x20a432683650f0e 0x1dfa312c7410716) (w 0x742312c6250ef2 0x30343ae80671556 0x9544018e130f6a 0x1e1c20886250ee6)) (q (w 0x1d04414864d06ca 0xf0c65746258716 0x1894359c579143a 0xd943c3877304aa) (w 0x20a432684110716 0x156c17b46258e82 0x1f4c3e787d705ef 0x19341c586250efe)))))))) (q (q (q (q (q (q (q (w 0x2762312c7411052 0xc7418d8de104a2 0x26042928035062e 0xd943c5878f0af2) (w 0x14342f18cde8ef3 0x3bdc1cb8557068e 0x1e1e1b2847107d6 0x1e2e1b283eb1659)) (q (w 0x20343c587870eb9 0x1ace12a86b28f0f 0x19343bc87870ee6 0x1f4c35987d68ef3) (w 0x193431287790efe 0x1d041c585531052 0x3a62208c7710822 0x20ca312c4a30c9a))) (q (q (w 0xbdc3df477988de 0x1de43a042f79e56 0xee23bcc38b0822 0xd1c0278db51a12) (w 0x11bc0b58b8d03a2 0x1e842ad8a1c8eff 0x321c2d9478784aa 0x1f0a10ac579042a)) (q (w 0x1a43bc865b05ee 0xbde3a0875f0716 0x9543ca82150eed 0x85623784a30ee6) (w 0x1d1a3bcc38b0ee5 0x128c3bf8787061e 0x10442a782150c9a 0x1de412a87410716)))) (q (q (q (w 0x200a2a7c75f05ee 0x19343bc854f0d66 0xe2c20882f7042a 0xef210ac7410ebe) (w 0xd546da871707f6 0x3e2410a42f788de 0x8563b884110e82 0x2902163c03d058d)) (q (w 0x188c2f385d91796 0x128c1848ee88717 0x104652a8f1087f7 0x20821fdc65b07f5) (w 0x1d022a7cd7f0c76 0x18e478943fb87f6 0x1ab4145866a8c47 0x3aac31c81a30ba6))) (q (q (w 0x1d941fd82148c73 0xadc6ca89ea87f7 0x19cc35a8bc68e8f 0x1de618a86d30d76) (w 0x20343eb874713a5 0x2a943b347478636 0x1dda3bfc7730eee 0xfec64886250636)) (q (w 0x3bc465f47878e82 0x1e1c3a1478b8cae 0x36345ee86e48f0f 0x274c5ec854e8dcb) (w 0x1dbc34686e50ece 0x128c10a84410ec6 0x1d043c587430cae 0x18943bb454f8f0e))))) (q (q (q (q (w 0x1dfa312c54f0e82 0x7f450e468d8c66 0x1dfe704871e8dcb 0x11c43b1868d011a) (w 0x2872346c76f0946 0xdac6f0855b04a2 0xc5c2bc88bd1342 0x1a343a1478b863a)) (q (w 0x8543c3854f0c4a 0x172c71b454f8e82 0x268441e863d06d6 0x1122312c31d062e) (w 0x112628e844f1a9e 0x110c1b580d50c71 0x13b431d89a1107a 0x18f61fe83bc8c73))) (q (q (w 0x1a3632b88f30fad 0x1a346bd80d51791 0x195c77882871c6a 0x153c1fd87410b06) (w 0xb3c20887a08d1b 0x195c2c183150d1a 0x153c2768eab0e82 0xb3e3a08c4b07f6)) (q (w 0x3bc416782d11005 0xb3e3a086570946 0x20c420d8e351db9 0x3d2428042d18896) (w 0x39c3398e9102e2 0x1124291836b05a2 0xc5c276831b0c4a 0xc6c31c80d5063a)))) (q (q (q (w 0x104600c839a85a3 0x704168865718a9 0x153c1fd8741059e 0x2442167c76f042a) (w 0xa1c71a86d3019e 0xdac6e942d19d52 0x363a224c9a1107a 0x35422445838836)) (q (w 0x11262768eab019e 0x13f6254830f09f9 0xb461fd82d10a9d 0x1896251864d1309) (w 0x13f631284fd0f41 0x177c3008a3f0e8d 0xfec3a082d109fa 0x24b422442d1859e))) (q (q (w 0x153c10a81c10c9a 0x11263a082d10eee 0x21ac3b084d70ec5 0xb4422487770946) (w 0x39ca168c2150e82 0xb443b7444982ae 0x7043c5877285a3 0xb3c168876f0636)) (q (w 0x1be2167c21507f6 0x272168c4a30d8e 0x3c6c605409d8a92 0x1ddc3a184a30c9a) (w 0xadc29243fb8e82 0x13f62bc84d79302 0xb422a7c5c71af9 0x13f43b946259876)))))) (q (q (q (q (q (w 0x189404e876706ca 0x1d0c0348215059e 0x13a227ec74107f6 0x273c42044e98cb6) (w 0x128c27487c30f46 0x189404e876708e2 0x1d0c0348215059e 0x13a63a083fb09fa)) (q (w 0x16ca168c65705a1 0x13846f083e704a2 0x260429284ab006a 0xc5c3d885791116) (w 0x149227ec365063a 0x1dcc2bc898117b2 0x11c40e0836509fa 0x1a418d88a10ece))) (q (q (w 0x13a41fd809d0946 0x854167874105a2 0x9442b18a1c813b 0x2743a143fb9bc2) (w 0x13a632d8936813b 0x3b4410863b1301 0x1741ce44fd86ca 0x68c356866b07d6)) (q (w 0x15e45bd85250452 0x35ec4ba84fd0ee6 0x1d0416881c106ca 0x1f1c7dc87d68ac7) (w 0xb443b946259b82 0x146c22186228c73 0x18e42bc84d710ba 0x189407682870572)))) (q (q (q (w 0x30ba221c7410ac6 0x1d9c23783550716 0x1d94251865b0ec6 0xe2e3a085630886) (w 0x128c3b284e90ec1 0xb3c04e838b0e82 0x3546b7438b842a 0x35ec0768ea91042)) (q (w 0x19344438eb88887 0x2c0a274c4a3101a 0x35f45bd82510b9e 0x1d8c5f18577106a) (w 0x128c326886b05b6 0x3e122b1cd7b09ea 0x158c3bb46238512 0xb44034844309d2))) (q (q (w 0x1d9a221c1c10e82 0x110c251864d05ee 0x85404e87410716 0xe6a17bc777059e) (w 0x27821a6c34d00ba 0x28721cdcb030662 0xe6c12882e319c2 0x188c1fd85210b9e)) (q (w 0x37e44e2439b8af2 0x13d4067839b048e 0x15e45bd831b0382 0x1d0416882f70ee6) (w 0x2741c58215059e 0x1bd41a6866a813b 0x3b4754844f095e 0x1d8210acd7b06ca))))) (q (q (q (q (w 0x27433a41838306 0x1a4085409d8ee2 0x1a63548741013a 0x27646e8a2f0c6d) (w 0x642085c1f71b11 0xd6c28942cf8182 0xf6c2cf42d18316 0xd361a78bac85ef)) (q (w 0x115a1c5c10110b1 0x14b21cdc4b908d2 0x38742ee860711fe 0xfee32985891462) (w 0x115a221c48f0c35 0x25ca274c41f08c6 0x109c5fa4563828e 0x18de2c58a428c4b))) (q (q (w 0x19b231ccbb70019 0x65473b468d81aa 0x1b1e24981908d53 0x1f8c400871d0fa9) (w 0x15642d746f58ff2 0x3543548ada8e3b 0x6ea3a0c287019e 0x1d1e297852d0096)) (q (w 0x18b23c3c0010ed5 0x180c3c388ad025e 0x1da23c5c49909c6 0x1a43dd4795905a) (w 0x1e2c3ca479d8f72 0x45c5d3839c8f17 0x1a4231876a8f2b 0x20a603487688f43)))) (q (q (q (w 0x1d940a0c1410e4d 0x196c3018c6e905b 0x441444998932 0x255c11181d09053) (w 0x1daa111c16b00ce 0x20a43b488339ab2 0x73a41fc787106b 0x12641de484194f6)) (q (w 0x11845eb81389087 0x210c25b84e507a2 0x56431685df0c0a 0x17d424c865b0612) (w 0x3e5c29b4499907e 0x129c24c462d89e2 0x11a425b8bda8933 0x196c6a983bc907f))) (q (q (w 0x57c23584e30966 0x1e2a42cc4a70cb6 0xe6a3c5c3bd0966 0x196c3c5439b8bda) (w 0x1c083478b88d2 0x117424184c090d7 0x114c1c4445d88b2 0x16541bf8cf28907)) (q (w 0x2226008811690eb 0xdae0d0836b1c4d 0x222e61c8b350d75 0x22562f684b91d7d) (w 0x18c431786010cc5 0x22a60448726912f 0x12e411804b05dd 0x2432456c2e91ec1))))))) (q (q (q (q (w 0x27d44a9472b8e56 0x155c30f48bd8316 0xbc0188522919f 0x332479cb63022e) (w 0x336213829b0206 0x23f63d480010f4d 0x1e7447fc0010f75 0x24461fb8a00921b)) (q (w 0x264248ac3ef1511 0x1a43ed492782b2 0x12fc162492d8002 0x11b46428638858b) (w 0x24de1bc85f11966 0xb2e37082cb0d6d 0x59c59e82030395 0x12e4415839a9273))) (q (q (w 0x255e2b48c189297 0x37f24b9c46b09cd 0x95438e4975878a 0x10fc245861e930b) (w 0x14924c3c34709f6 0x11824c8c1a106d2 0xf441c349a1870e 0x195425c89729353)) (q (w 0x4544f98b6692e7 0x273e588825a938b 0x274e1a4855f1035 0x147a4ecc10708c1) (w 0x10fa4f0c521178a 0x12e44ef49f1894a 0x12cc24b84e293bf 0x27e62528c3093e7)))) (q (q (q (w 0x12e41c383db0c89 0x3b9430c4a018caa 0x361a504c5571936 0x124c4e94a218526) (w 0x34406b867293a7 0x14b411c85a09457 0x17e44aa4a2f8a66 0x28fe37189e09477)) (q (w 0x25b417481711b8d 0x29461498d849487 0x31fa4f8c47113e1 0x57c4254a538966) (w 0x29562e4844c9097 0xa8252ec5c91225 0x33c33542a181fa 0x2a262768eaa94d3))) (q (w 0x10c24acc95914cd 0x124426a485190a2 0xdfc31b4a9f87d2 0x2a9e12a8de2954b) (w 0x2ca013c027087d 0x554555c0bd07ae 0x155f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,712789),(2,220453289377796),(10,255041945181172799619350069264),(14,66498889919009148279898245),(19,990910679572848773),(25,8412530502476195242009),(33,13825794191),(37,1148550411634647175),(38,64987179143083960426365063),(40,144128933447737351),(41,508946894765039623),(42,1139537711398584407),(45,1148557009375428796),(52,16980287575),(53,21761550277852453192908804),(63,70125741290957061465079944),(73,9261373541367915528358),(78,9445872497403442348197),(80,539804728687429599709489143940),(86,1157565304919687264),(87,628947897750361596845895303334),(91,515045322516465967765447049350),(92,7674638256168252850309),(97,623994323909329218578687262853),(101,100067639189659),(102,118209782169747),(112,1157494381789184064),(121,815220259279306789),(122,3172948079714691497988),(123,688378080897443154994013593618),(133,9445872508950931792053),(160,79169199546393),(165,7674732831760427630725),(185,77380660758732454326886425),(193,125905424130100),(200,378315564046663684),(206,815220259614924892),(210,69218862422772157221511304),(211,10847144912193109417993),(228,2398324451752210907140),(234,508963388110798895),(247,174830805057590),(248,1153027619627016352),(260,62128917127173),(262,106115489857585),(266,38084963779533401053650969),(272,1040432131384615062),(273,3726571094802340061209),(275,1031427681043259561),(278,572010484829167641),(289,1783457341564592145),(292,980482665629869768148489871384),(294,77077913362491722225729560),(309,4685972942113311342617),(328,62129789706320),(334,900799097895395409),(336,9408663735840825090183),(337,14295916750),(350,12282282134),(354,17114587351),(355,9076622340863510519943),(357,12064612022053197168684),(358,508966136890007569),(359,378315564382208004),(360,8707894651364685815941),(362,118211795779737),(374,14610393325657947324457),(375,1148550411634647206),(376,8389304401),(379,1080995317645107374),(382,224853684854790),(393,9298023808193998979227),(401,4685981958108659130390),(403,1819489987478298665),(405,62129655521328),(406,44535120445448),(422,4612194980717128228937),(437,463918594066161671),(453,8523364151435908800665),(461,9408852905719624179910),(464,8449568166842304110745),(467,314470622262866765796719558672),(469,391835709717291015),(479,328801260335865881),(484,68725651316796),(486,4021678471983831351342),(509,9408947495606926762177),(520,40136872099845),(526,1751947539684941842),(532,120408469848211),(545,563017030140862524),(546,252559415088153366084869865478),(548,8302034753247350694033),(556,999917878962077846),(558,628947897159993720095716720790),(559,1013428127551529110),(572,4095668111911370047540),(577,8486479664990051819654),(588,139103321989303),(592,139104060399804),(611,77078356138427326098120900),(614,360328106927726617),(619,495452589698629687),(621,1148555360442638431),(623,752156666665238569),(628,9076811516241478590662),(631,213861857525859),(635,4575080794195117850668),(638,4685936913317500477465),(643,119860794826897),(644,1049447026616762533),(664,1071984270166769830),(666,1026939476592099475),(679,554003234219024457),(689,436884902009708561),(698,77078319244940828349309135),(703,76473450484245892672528553),(704,1153061709118578919),(705,51682885181459),(712,1148557009375371447),(721,1144045712428294318),(725,9445872497404247711908),(728,4169450593401734242312),(731,1148557009711145153),(732,636374026570292702559656329352),(767,2679079),(773,9076816018191838306482),(776,37782953708079925550268453),(782,563009333223661605),(785,30225543832836829366861830),(786,4990042282926429514364092131991689),(788,139100905013300),(790,609138438938101360918879723692),(794,4169428084752130842656),(795,74357830281905344760897734),(796,70125667467947571359662214),(798,132505782591689),(802,140754603065566),(803,9298185943824139460677),(819,213856219611140),(820,70126220757660545743331415),(821,216055242866692),(822,218254266122244),(823,8855464086055177527368),(824,213858904293420),(825,222652312633348),(826,16980287540),(827,224851335888900),(828,959366236768223379),(829,74357830281905344559308966),(830,8449626716386238996644),(831,3252489),(832,8485894127209840713753),(833,391853304319385607),(834,436899746289295377),(836,76167972019532010070442038),(837,3252501),(838,1787958190802092038),(839,3318037),(840,106115355779241),(841,3252503),(842,328798509677707281),(843,9408924967160006467756),(847,3318049),(849,3219749),(850,3252517),(851,633902377621486702610177392800),(852,17531453724441157293981700),(853,4575080794195117875246),(855,3252519),(856,3285287),(857,572019281995767849),(858,1787976884513071108),(859,216057927548972),(860,1787976336703905810),(861,217707194990636),(862,1801487135586017298),(863,222105241501740),(864,224854020571180),(867,4612104866388080902148),(868,218259904036963),(869,495452588557656105),(870,138546988810332),(872,10201243701),(873,222105711337516),(878,216195324652478471),(879,127005875339414),(881,3252551),(882,4685981960860659458085),(883,3318087),(885,224307217989731),(886,139102718173380),(887,1031441426750709913),(889,124801348304932),(890,623994622598536329341751165000),(892,9335178533710396661980),(893,3318111),(894,12148162621),(895,15100813376),(896,10805780496),(897,1324114368224616454),(898,110621361583211282659147817),(899,9408924967160811806901),(900,14315123785353289572356),(901,69218973125751846554542140),(904,486444289657053225),(905,454900949786730537),(907,140202833862874),(908,8892371098750474723463),(909,51682885427219),(910,563012083211083824),(911,972878135094739076),(912,8560329705973257527462),(913,314467601055266492132563820548),(916,725163660230271068),(917,3468379745206075965444),(921,563012082607071280),(928,119988027666791615414214681),(931,609138438975003871658447847592),(956,2089303610390031645625504558628868),(957,8265100717856723771444),(959,66498890031621680965820552),(963,1753173),(964,463918595274252313),(965,9335065929424517537985),(968,1153060608197492910),(969,4685981958111276490793),(970,4990022472863264430258459691393032),(971,1008905282778824789),(972,4612194984565687418948),(973,16980566197),(974,1139528366354497600),(975,563000534983155748),(976,139103322185941),(1032,463922444504809545),(1033,135252212621462),(1034,103366241099909),(1035,12148129956),(1036,95118830076058),(1037,563009333223923780),(1038,9408812373322977894598),(1039,463909248217432086),(1040,463922444504735766),(1041,1148550411634647238),(1042,1148557009375428781),(1043,1071984270166614182),(1044,2072663),(1045,1153061708313116883),(1046,105562780213273),(1047,990911775527551116),(1048,51682885394454),(1049,139103322153046),(1050,16980385876),(1051,9408839395470833500310),(1052,69827377725500),(1053,9408979023553701355727),(1054,60480052568134),(1055,9445746393866841956512),(1056,255033179288258360753170481156),(1057,139103322095809),(1058,106113677860960),(1059,1144053406526062688),(1060,508963389318815791),(1061,77077323035185857238147225),(1062,864774697043623989),(1063,977365238222061640),(1064,3726656680789191196708),(1065,8006751703236677795904),(1066,74357498236005668642955430),(1067,106115489988753),(1068,1139534415212847257),(1069,69827377872990),(1070,572017632124526614),(1071,1062975420302393508),(1072,1085497268072390852),(1073,138544975421525),(1074,119307280056392),(1075,9445881522745444368557),(1076,1013428127148482695),(1077,819738705199775877),(1078,10805780544),(1079,16577429685),(1080,9335065917328211648672),(1081,30239724216356),(1082,9408884439714182652111),(1083,9445872508951536042172),(1084,968374537145360519),(1085,12617949331),(1086,968384434159108228),(1087,9445872513898734166197),(1088,1139534415280136405),(1089,140200014921878),(1090,508960090515578897),(1091,17114603743),(1092,17593863946245),(1093,14610384306913283522592),(1094,139102718173394),(1095,100617327526020),(1096,16980041909),(1097,8412399913481976782872),(1098,140204712927447),(1099,76473413590753348012212412),(1100,140202833617065),(1101,8892375584755768656008),(1102,56631627382820),(1103,88520954478656),(1104,10805780576),(1105,391858250309730311),(1106,1013428673683046536),(1107,1148553160883462366),(1108,110511187370000),(1109,116010759012502),(1110,562979093835259945),(1111,1148518522240155798),(1112,1107986124788383795),(1113,1148557008301629628),(1114,125906229469331),(1115,1153060609606820021),(1116,1126021967399051411),(1117,572019281996038214),(1118,1044961021927006341),(1119,118760209064072),(1120,118207768879236),(1121,968374537145335958),(1122,100615582834820),(1123,8892235973167320187016),(1124,140200013889559),(1125,1153060605781213337),(1126,68726725247027),(1127,130300517253180),(1128,508942496047505425),(1129,8560320698775009566884),(1130,9445881522749001547998),(1131,252556090025577527100190015492),(1132,2140029502323630850052),(1133,9298240004618901536964),(1134,139100905971886),(1135,117112082825309),(1136,32989040255012),(1137,67627213692964),(1138,572010484829143110),(1139,16980091054),(1140,1139532766281162899),(1141,567514579836780588),(1142,486444291267928132),(1143,9224412492627606724791),(1144,454892702644117542),(1145,3800484196624749502471),(1146,69827377856604),(1147,9335160511064878760114),(1148,8855464076159572877366),(1149,508960090381426720),(1150,117661972742198),(1151,117660629770304),(1152,9445818464106941382829),(1153,140204578291884),(1154,562985691106377760),(1155,4685909891719534927897),(1156,563017031214440493),(1157,97311141625888),(1158,139102583783488),(1159,83015275585544),(1160,72543998542330374161506321),(1161,454914145604223049),(1162,62129789771873),(1163,328801260268757017),(1164,4649079462212430839852),(1165,8412616117598292582454),(1166,68727664771141),(1167,103366375415972),(1168,77380587593332082769060007),(1169,508960089106333704),(1170,4169401049959085973529),(1171,140752589430958),(1172,131407545245776),(1173,508960089106333764),(1174,139103254085719),(1175,106115557138606),(1176,12685058222),(1177,68725651431484),(1178,563000536661000252),(1179,574474001627545014367587459225),(1180,463926289976598566),(1181,12148162733),(1182,990895282853126277),(1183,328798508603850769),(1184,4169401049959085973511),(1185,53332018872388),(1186,122606351818844),(1187,247715573369208839),(1188,1153061709319946478),(1189,77380661366794279854874822),(1190,30240126844950),(1191,118761551708253),(1192,391851654179504150),(1193,8560320698775009263749),(1194,563017031214735452),(1195,1139543212379906212),(1196,4612140932571314167849),(1197,72845455256526777146785932),(1198,1031445275444158597),(1199,3726571094801937383449),(1200,534852968530387177593373868164),(1201,9224480046622218576019),(1202,4868332964281059952611038222991496),(1203,936832844864536709),(1204,999917329071923353),(1205,1108009767241474203),(1206,563017031214342189),(1207,508950741579571237),(1208,391843407506776071),(1209,77077323003654061233012889),(1210,6241722438),(1211,66498890031566697129222185),(1212,118761685950660),(1213,9445818460256972906672),(1214,10847144930335655264275),(1215,328789163828887577),(1216,495452589698629654),(1217,140750441848992),(1218,4612194985665198825513),(1219,65289853135170859092639781),(1220,117657945956485),(1221,77077544414117043620905126),(1222,77380107968958072855199888),(1223,74357239914028594649227462),(1224,495452588758982663),(1225,1040455223679312073),(1226,972895730301067411),(1227,9408965501208202059959),(1228,74357239909522245437104278),(1229,53332622385175),(1230,12953559214),(1231,4706034071859284243751928628248601),(1232,4990042282019698233650276585357446),(1233,1107994922022486151),(1234,563017030409134125),(1235,1148557008704381135),(1236,1035942826683719814),(1237,9408884439714383716527),(1238,7969808689242353901701),(1239,140753663172768),(1240,67627347927110),(1241,77380144799411771631329440),(1242,77380144799408473029337248),(1243,9445746396066469306528),(1244,74357424232830200861491353),(1245,972888031169290373),(1246,563017031214735420),(1247,9076870067985174544455),(1248,8523220012053610348631),(1249,563012082606833700),(1250,66498853138067005710278681),(1251,72544257071514820376068260),(1252,1139511323186806948),(1253,1153060607593291957),(1254,391858251249393671),(1255,19344953156848290564997136),(1256,127005875388591),(1257,68727060734025),(1258,131398552535110),(1259,140750441808025),(1260,4990022472863264961743147158880390),(1261,121504558719036),(1262,140200014921894),(1263,9408947486809692741782),(1264,12027772588649064611912),(1265,103366240837765),(1266,463922444504735782),(1267,9445872513900143747260),(1268,8855473099851636269140),(1269,463918595878494230),(1270,9076843046387410083975),(1271,124807187701924),(1272,123709353918617),(1273,77379554476576516559511712),(1274,15235195044),(1275,9445881521099733606575),(1276,15101255893),(1277,9408852906269715513494),(1278,8892371099301170454694),(1279,8892371100950437871782),(1280,631418941572174998429800865926),(1281,1153054008711487648),(1282,508966136420106257),(1283,1040432131183132807),(1284,76171182140351087295570042),(1285,495452589698654246),(1286,125906229543045),(1287,1108016912255041711),(1288,9445881522745175892149),(1289,127005875413142),(1290,70126220906302428157116551),(1291,9408852906269715611798),(1292,117659959222405),(1293,141304224686144),(1294,572019282331623472),(1295,12147204133),(1296,9408979012556504359093),(1297,1080943079768596521),(1298,1044962114592628775),(1299,990895283188793477),(1300,56631627399206),(1301,222656809082886),(1302,140200014946454),(1303,628947897750361596845895565510),(1304,1148550411634352305),(1305,68010194880092556976603304),(1306,9298239956233342033961),(1307,4612194980715517452305),(1308,8855337954475728314409),(1309,572025879736918108),(1310,8855464055267173736489),(1311,14647210247115820941384),(1312,139101174472878),(1313,563012082606710829),(1314,972894631594369157),(1315,8855301925678172479529),(1316,9445881516150320717996),(1317,1153060605781082164),(1318,963869838073323654),(1319,125355601207437),(1320,9408965501757622247605),(1321,74357239927539943622721671),(1322,67625804152854),(1323,1153061709319946462),(1324,819743653135564816),(1325,76473782543651419266187424),(1326,553998285678485577),(1327,824242854582960260),(1328,100617462030469),(1329,9408924968811891458255),(1330,117112149426308),(1331,454896551270432809),(1332,1769943792292511748),(1333,4612194980714644938793),(1334,4169401060404647960601),(1335,85222285688964),(1336,563009333827960868),(1337,508960089106317320),(1338,68727060832288),(1339,6936790978778857381956),(1340,131957302001829),(1341,31131979875570177766735876),(1342,1148557009375445175),(1343,16980074677),(1344,106115355779217),(1345,9076798001594171441302),(1346,1787959290313760772),(1347,9335133486165223800884),(1348,6913040431),(1349,563012082607079492),(1350,9335133458127072763956),(1351,3173083187703512612868),(1352,567485442510143532),(1353,14905478150204336472081),(1354,572018182081609760),(1355,105559626096665),(1356,508942496047636512),(1357,1139540462862188716),(1358,9408947495606255362220),(1359,68725986893856),(1360,53332018855968),(1361,62128917225504),(1362,74357830281905344760963279),(1363,4169459609948582846505),(1364,1153061709319749811),(1365,7637744768020833730696),(1366,74357719596934553157623974),(1367,7637821338010592051336),(1368,436899746759057433),(1369,103366241173541),(1370,4575067281746565644332),(1371,139102651064521),(1372,12617965749),(1373,12953510069),(1374,9076838516396282732694),(1375,1085469776657350801),(1376,463924642386993193),(1377,9408812373322977894601),(1379,1139543212245655733),(1380,38385424153325907069779974),(1381,7674750854956036792453),(1383,1148557009710989505),(1384,77077839584549018143350918),(1385,12953329680),(1386,1153027620096835617),(1387,1153027620095795233),(1390,2398315446753523138568),(1391,328785314934104086),(1392,572019282331623504),(1393,572025879736918076),(1394,2361457992901419450412),(1395,37782916774043436552929324),(1396,175375997321260),(1398,563012082338537504),(1399,567488741313462316),(1400,4612194980717128228900),(1401,567488741514788908),(1402,1026889442101305392),(1403,463901000940683272),(1404,120960709206217),(1405,125357748953229),(1406,68916889244808477935108256),(1407,116004651442244),(1408,68725651243067),(1409,247606143699950350403966746630),(1410,1148555359906676951),(1412,1148557009039663292),(1413,8389435477),(1414,8523395679932775022793),(1415,90712461066248),(1417,33852284393686771224117264),(1418,119861197480135),(1419,118209782145156),(1420,378330957209452548),(1421,1040453574143418569),(1422,9408924972109151125670),(1423,9408979023553701462238),(1424,179771359150084),(1425,1112516666678870180),(1426,1148557009375445207),(1427,1783461190257983532),(1428,1153061709118423255),(1429,8449514115399096279176),(1430,360328107062009881),(1431,55530706509832),(1432,56631425687559),(1433,68725651152941),(1434,68725651284027),(1435,8389435473),(1436,563009333827764284),(1437,563005485268828192),(1438,59380540940324),(1439,6778757156),(1440,70126220906306276918108296),(1441,18610672678221916912980718385530798089),(1443,224855832338438),(1444,77380661380308928101482672),(1445,59380540940356),(1446,1139510223473852580),(1447,8412688192243150422148),(1450,14905541204448148529184),(1451,16980025508),(1452,1107986125593690151),(1453,1153061708514517214),(1454,1071983720276877513),(1455,9408924972110828986569),(1458,68726255132717),(1459,120960709206212),(1460,131945757810729),(1461,378330957544996868),(1462,108312969494662),(1463,9445872508951535780027),(1464,436889300592959505),(1465,247720521641435143),(1466,2751774725),(1467,77078319285472674971369664),(1468,1040449725718405270),(1470,972895723387936791),(1471,3221561349),(1472,118209782390934),(1473,9408924951217557602464),(1474,9445818439364976574609),(1475,8117549280517545885829),(1476,564567156877839405092045127845),(1477,132504104681649),(1478,463926291520200745),(1480,609133602681357536392912240786),(1482,1764713253186938012756388855562244),(1483,1139543211976859812),(1484,30829748465705265861550086),(1485,563012082606932016),(1486,121502545199136),(1487,9408965512753544028359),(1488,68725986557969),(1489,436900845800595473),(1490,16845807780),(1491,9076798001593969074199),(1492,9297978721614351212598),(1493,6678284360167790911561),(1494,4612194980717128228932),(1495,72845455265533976401526924),(1496,562985690770808864),(1497,8523395679932774949014),(1498,574473094970082794893887996036),(1499,8560262142083443769477),(1500,70126110225840185393356998),(1501,8191327264457543311495),(1502,8523395679932774531204),(1503,12148162734),(1504,1837524728832122886),(1505,68726255534153),(1507,463901001544548359),(1508,2089231806845254059076751080964100),(1510,1148538315999994054),(1511,631423777164367615204283351078),(1512,563017030878896181),(1513,1076486768202145926),(1514,123709890928846),(1518,1035950524204638342),(1519,905307647540011140),(1520,1139534413736353952),(1523,122601385640006),(1527,4612194980715181908021),(1528,4612194980716322824252),(1529,972895729294246041),(1531,74357129233564152391721113),(1533,1148557009174192321),(1534,508960090515644448),(1535,972865490711093381),(1536,508966138030718993),(1537,508960090381033489),(1538,689131017068421254),(1539,463918595744276548),(1540,118757994471559),(1543,120960977641668),(1544,869298093786661009),(1545,8892375604550803300525),(1546,6936790978778857381961),(1547,508960090515800137),(1548,1085497268072390820),(1549,116004785676310),(1550,9076834012796655354024),(1551,140204712829121),(1552,91819355553924),(1555,12282405028),(1556,1153027620096917649),(1558,9445881505702342967468),(1559,8449622216635707965641),(1560,123709823836373),(1561,508946894630887441),(1562,1035925232349929606),(1563,77380661420846272550281435),(1564,563000535318634528),(1566,391858252256043033),(1567,9224480049372071608498),(1568,4612194980714980483113),(1569,16040804561),(1570,108314513285254),(1571,58337533764408135539343493),(1572,8117526774614507036806),(1574,1013430876733325465),(1575,77380144799411771899830473),(1576,990910679573143685),(1577,77077913344508114605703313),(1578,140754468642868),(1579,9076883578784056991945),(1580,9408884439714182586569),(1581,10805321822),(1582,9445881521099398504670),(1583,132506252427473),(1584,1153061708313141455),(1585,1153061708514468047),(1586,8523368657784919343254),(1587,70126147096801536703266948),(1588,1153060608667197633),(1590,968384432145899670),(1592,1031443076219551945),(1593,1139548160517644476),(1594,84122706640905),(1595,574468863618817452035002777672),(1596,9076770979996205965462),(1597,4685909894469454929945),(1598,9408879927867479834831),(1599,9076798002144061571207),(1600,8302007728900203028615),(1601,9335137996365948010660),(1604,328780366661992465),(1606,139102651064473),(1607,1130525566757953671),(1609,50583239802961),(1611,1031448024491663561),(1612,120960776315027),(1613,138554573168781),(1614,1031441426146336915),(1615,77380144799411771899764896),(1616,972865490711134217),(1617,9408852908469007302810),(1618,65289669010057028514816133),(1619,8781695141207319584934),(1620,508967235931873297),(1621,138554573168829),(1622,9076798003793396162695),(1623,508967236401635369),(1624,562985691106394148),(1625,1040449724912705683),(1626,5608377720136916172824),(1627,1148557009375502517),(1628,77380661380308926490812592),(1629,2597141),(1630,1062977070777794597),(1632,1049465172316979241),(1633,70126220906302428560302216),(1634,534855084371945943980223701127),(1635,7969898751338826875015),(1636,4990042282019735149658621567631494),(1637,1031445275242733721),(1639,120960709206169),(1640,9076798003793396162710),(1643,626473225859204676597299257377),(1644,109413689245831),(1645,1148557009375502556),(1646,91816133935174),(1648,490925348289396781),(1649,37782953708079374922121269),(1650,76473450434700800018735264),(1651,423386197419933718),(1652,19647073935790005314174980),(1653,1031430430090764457),(1655,127005875388582),(1658,589329584920792348176835461254),(1659,9408924972660920205478),(1661,88859848212345678522023942),(1662,1126021967398944915),(1664,79171347292193),(1665,83569393803297),(1667,563003285440069692),(1668,123709689569481),(1669,9335133486711153532953),(1670,8389607484),(1671,14832804046),(1672,959377232287178888),(1673,67707742059733873673289873),(1674,8302034750497363517593),(1675,25389656068923175989297158),(1676,131957436235919),(1677,563000534513369133),(1678,77380513828852892863684768),(1679,391858251249369095),(1680,64383048409795006278131837),(1681,9408852905718818726041),(1682,563012082607030308),(1683,14161453220),(1684,77380587633869427754631340),(1686,125908511531209),(1687,140204713058535),(1688,9335178463332792803345),(1689,59928753020998),(1690,140754602025055),(1691,9261373532570748764310),(1692,572025879535558743),(1694,761196308224721031),(1696,132506252222624),(1697,1031445275242807497),(1698,135252481073318),(1699,563009333223759925),(1700,131957302001805),(1702,138003474981060),(1704,3136207730449156767750),(1705,9445746396616225054880),(1706,436884902009765913),(1707,116561655931045),(1708,139103322169557),(1709,59928753020936),(1710,123709555384530),(1711,1148550409084117152),(1712,132507191951535),(1714,8855504633851362640032),(1715,88512363937800),(1716,140753663172761),(1717,1026877343580725289),(1718,3154452488),(1720,463893304023654407),(1721,9408979023553500029150),(1722,463901001746030614),(1723,140754468692149),(1724,47833453633555),(1725,463918595274121235),(1728,454896551404675113),(1731,9408979012556504359090),(1733,139103322218702),(1734,77380144799411771899814089),(1736,1085491219550249153),(1737,121502545084448),(1739,8117526774615044055237),(1740,1148538315932745878),(1741,47832447107091),(1742,68727664713810),(1743,234200375970807812),(1744,1765446242194079790),(1745,972895727750684819),(1746,423386197419933721),(1747,1013427027099984008),(1748,1080973868241920017),(1750,139652338819167),(1751,1751935993067790380),(1752,139646366089276),(1755,563003286044188752),(1757,288262265613172780),(1758,8412706206641659904132),(1759,4612194984565687156772),(1761,9408852905719624155286),(1762,999917878961578119),(1763,67623992074276),(1764,123709689569425),(1765,124809335447748),(1766,6510329888),(1767,30829305680793252013326340),(1768,1144037465621504206),(1770,7896107245602079424593),(1771,14161469606),(1772,8117549280517545934988),(1773,8117549280517546090629),(1774,12885942327),(1777,508967237542551600),(1778,16980353230),(1779,9445881522749001425117),(1780,88255274414892394825711620),(1781,495452587550883862),(1782,495452587550908438),(1783,999917878961954963),(1784,1153060608667254963),(1785,130306893258912),(1786,8191327264454791602311),(1787,118211661455513),(1791,631425591254415637752457429094),(1792,9076694401208206639236),(1793,7933005263191407771793),(1794,1035927981732978822),(1795,990909029500354713),(1796,990909029500002437),(1797,963883583378350217),(1798,70126183859670450447646854),(1799,454892702644117512),(1800,9076870068535266394247),(1801,3800484190580187258921),(1802,9076766458802244731033),(1803,463901001410486280),(1804,14905532195049400811564),(1805,216198623388704785),(1806,1153061709118554343),(1808,77380661380308927229010096),(1809,589329282504676333603024257111),(1810,3210048751038498021398),(1812,549493036447842323),(1813,67076786372627),(1814,1819489987679658030),(1815,109960827248721),(1816,139101174472756),(1817,7969961814378463568008),(1818,454899300049502253),(1820,1315079681447624741),(1821,55531914371117),(1822,30225285519868054475153412),(1823,17531343052985563626119172),(1824,118209782268057),(1825,328789163828871193),(1826,125357748953235),(1827,4649083970759860535340),(1828,1035941177416278183),(1829,8707894634869595381927),(1830,292763116058746912),(1831,4612194981816908029993),(1832,69827377856572),(1833,38387564173822132165812249),(1834,572010485164728400),(1835,4685981954812607651913),(1836,1035941177416278159),(1837,2089231806845364757556692634509316),(1838,255033179546553315131432206361),(1839,6678284360168126455881),(1840,6752080344761731047497),(1841,68723436593188),(1842,378340305340129286),(1843,14942326625993236824068),(1844,68726725025851),(1845,53331213156360),(1846,454917444944338976),(1847,68727664902229),(1848,360328106927792153),(1850,26391433519112),(1852,33852284393686771089858576),(1853,1153060609606721729),(1854,68726724976693),(1855,436889300727177233),(1856,4612194981816908292169),(1857,62129789599789),(1859,391843405828792327),(1860,30829748429675369062522886),(1861,97314363261008),(1862,68727664943214),(1863,68727060938849),(1864,222109872169004),(1865,65289669037080275546398856),(1866,178284826119719436387782541316),(1867,990910679572619397),(1869,9298240007367076315296),(1870,8154032899861215109193),(1871,106114684551229),(1873,567488741514772519),(1874,62127776071727),(1876,56630687752199),(1877,6913015855),(1879,508950742452011053),(1880,118760209064086),(1881,887268506998317097),(1882,12027736542807803166761),(1883,38083524775852071021019158),(1885,9445872508950931841198),(1887,1148557009711014110),(1888,12953329760),(1889,7584202800),(1890,1153027620096704561),(1891,8560226109437797523465),(1892,9076622340864584392851),(1894,56631627522130),(1896,255033179546521786635035754500),(1897,15101305038),(1898,508967237542346769),(1899,140202833862862),(1900,1765480327457226798),(1901,77078245480477026371338320),(1903,563000536661114940),(1905,508966138030858257),(1909,8412706195643724668980),(1910,106115489988761),(1911,74357498236005667501957255),(1913,495452590168531017),(1914,3800421132487614603289),(1915,508966136890007593),(1916,123705863905296),(1918,314454301432251563378183651334),(1919,490917101146767368),(1920,1153061707440578735),(1921,51132190195720),(1922,62127776243760),(1923,53331213451272),(1924,98530110949524704778838022),(1925,436889300593090577),(1926,9335137994714801275044),(1927,1153061709319946447),(1928,77380660758732454125559833),(1930,243207575561093124),(1931,77380661294669605875671081),(1932,131403921875094),(1934,25841275027464),(1936,1153061709118423223),(1939,8560320698774204096645),(1940,1148557008100139191),(1943,132507192058074),(1945,1148557008099082294),(1947,1148557008704118973),(1949,8781695141206782714022),(1950,1148557007965921332),(1951,100061396803607),(1952,1819524072137408556),(1953,77380587593330981445533873),(1954,1040432130444902532),(1955,1153060609606770876),(1959,1148557009375174839),(1960,9445881522747994513591),(1962,77380661434359820815483054),(1963,8855473044871222468647),(1969,122608030015634),(1970,328789163828887559),(1971,125906363785349),(1972,1148555359906676919),(1973,16175079617),(1974,16980025491),(1975,1153060609002799278),(1976,70125372315538792245166215),(1977,138000991568022),(1979,508967235126427693),(1981,1004423677880828044),(1982,15235211414),(1985,1153060608063275196),(1987,109414628007944),(1989,139103053717710),(1991,1148557008704340161),(1992,1736791),(1993,9445872508950931841184),(2001,1040457422299799716),(2002,62127776047141),(2005,14905541230836763238432),(2007,4169419075903608659990),(2011,70126220505421030774726681),(2014,423386197420032007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72a562c2671339 0xa1c6584acd84aa 0x2b6e4ff880895b3 0x17c429683df08ad) (w 0xf6c1ef845895d7 0x2bde0338af6960f 0x45a258c4b1099d 0x1a3201ac057006a)) (q (w 0x19c3ca468d819e 0x127c55783bc9623 0x17c41bf898e968b 0x2d465ea8026931f) (w 0x391a5a9c45f0779 0x13b4291883d0456 0x26d44f983bc907b 0x82c101833896c3))) (q (q (w 0x251e02b894696c7 0x4d2390c4f10e41 0x12040964b7b818e 0x2e3e211843a8903) (w 0x3545c9c2e10d51 0xae447088ad019e 0x14412e4bc5850e 0x1adc33986c501d6)) (q (w 0x97619c82250d7e 0x13825e5c4a5192d 0xc4c09e4bd788de 0x12cc6684313826e) (w 0x2f6624f84388967 0x32aa5ebc4a517ad 0x845324bdb8606 0x27c460481290872)))) (q (q (q (w 0x2d225f1c153094a 0xbc426a4be58ca2 0x8ec0524be9891e 0x26364c686408477) (w 0x259a5f5c3dd12cd 0x2fb604183ff1d26 0x2e1251fca3f0d75 0x94c0e74b8582aa)) (q (w 0x2d862318b6097eb 0x157450e81fd1679 0x297652e8616943b 0x2fe618f832115c9) (w 0xcfa605c24f0b69 0x1832562c343158a 0x30364b585e9090e 0x9a61348a411e85))) (q (q (w 0xe1a520c5f11549 0x8ea552cbcd195a 0x15c336423b87c6 0x119c22b43e380ba) (w 0x61433e4c23883e 0x2fde2fa8bf68cfb 0x3096411804b0709 0x30ae15c86ad0e05)) (q (w 0x207261dc65318b9 0xc6c5fc481d9056 0xf541e8881c97f3 0x312e2b58860903b) (w 0x2f1a635c4ed1515 0x19641344bc79662 0x31be2f68f0e84d3 0x31ba594c64f1651))))) (q (q (q (q (w 0xaec2304c858c9e 0x8e429942bb8bce 0x17c41bc84f10a76 0x2f7a2cec59d0b42) (w 0x304436f45a18106 0x12fc2f68b1e9823 0xd244a14b1f8b1e 0x290629c8a409287)) (q (w 0xe5c1cf803106e1 0x185c23c885a990f 0x11e62fc88390592 0x3192645c5ed1539) (w 0x40c1614c658706 0x692161c5f50536 0x2f2648c07906ee 0x38fa64ac15b04fe))) (q (q (w 0x17c422d4cbf9c76 0x8161028502999b 0x140e268814508f1 0x190a644c1431911) (w 0xd6c5b34cd38c0e 0x2d6e3298b5a99ab 0x222a66fc15709c1 0x33c65448ced8cda)) (q (w 0x33ce1ab8b1716f1 0x29a267cc02506b9 0x178415f4a6981aa 0x41a67fc5ef0c92) (w 0x172c4564d05884e 0x1bd440549099212 0xe141ec8b9e8deb 0x34ae0648a12973f)))) (q (q (q (w 0x34ac2f482d31571 0x34ae14984f10be6 0x61c287821b055d 0x13c40da81f91a77) (w 0x7e269fcd2b0526 0x34fc2978d3b141e 0xa4c27885f31a56 0x38047a285329a57)) (q (w 0xa4c27885f3141a 0x254c0064d2b9a56 0x3bba69dc00d0316 0x1dca69fc5f30706) (w 0x23da6a5cd2b0a72 0xb0c00648f7884a 0xefe1df89169a9f 0xa4c7b38ec91c01))) (q (q (w 0x1d4472187ca9ac7 0x1d9a6b7c0010f06 0x14ec3a1875f077e 0x14a46b183630a7a) (w 0x230a1dfc5f31a56 0xaba294c1050372 0x7e26b1c187061a 0x2af614985f3157a)) (q (w 0x24bc316ca0f0c59 0x17cc55c893b05e6 0x7e26bec3bf0526 0x21ec49d82d30c5a) (w 0x17cc4b183bf0526 0x6e415f462d89e2 0x281a0dcc2930be6 0x3d9c0064a0781fa)))))) (q (q (q (q (q (w 0x18320dcc62d0372 0x11f44b584871b86 0x109c4ca80cd0bd2 0x1d445ac897e8c1b) (w 0x414985f30c1a 0x40c3b5460d84aa 0x204a306c0010c1a 0x13c42f9860d01f2)) (q (w 0x6e41df8d2b0a76 0x281c006460d9a96 0x35ba316c2931ece 0x28340b1800d020a) (w 0x95429d8293055a 0x18b4695853d1a96 0x2d640e5460d8c1a 0x25ae14985f302c6))) (q (q (w 0xabc17c830b1579 0x954149860d12d6 0x14ec3b3460d9a96 0x14f43af860d1a56) (w 0x6e43b4460d9a56 0x35f43b2460d8c1a 0x6d44e4460d8c1a 0x14dc2cc8b4c92d7)) (q (w 0x340c583bd12d6 0x13c42f988f7020a 0xefe30683bf0526 0x25ae3a780010ea1) (w 0x954721830f1565 0x1da400087ed0f96 0x1e0a4b5c96b0526 0x24344b587810002)))) (q (q (q (w 0x14ec31683bf121b 0x6e4695853d0a72 0x24321dfc60d1afa 0x14ec1df810301f2) (w 0x6e4695853d0a72 0x1da20dcc60d1afa 0x6e450943bf8f0e 0x18365118a468373)) (q (w 0x1da20b0c161105d 0xd3c476462d81b2 0x24361728b3891db 0x187a4b5c3551895) (w 0xb241e649c98786 0x2542503c61b079b 0x1c0a4a8c031005e 0x255a2ffc36f0bfe))) (q (q (w 0x288e2b488611aae 0x1db2523c15718a5 0x17b44ef4ab393f2 0x1c0e38182b893bf) (w 0x17dc2e389d50c91 0x26fe27589be93ab 0x25d447a83c31a65 0x2d36117885a957b)) (q (w 0x120a5acc6551e01 0x7d462344838092 0x312e0a7893c988f 0x18da4b9c15f12e5) (w 0x109452946378a72 0x207625f881c94a7 0x1dd2629c4711149 0x196475d4d2b8932))))) (q (q (q (q (w 0xfee2f783fa9a67 0x17fa575c37f15d5 0xd3c42845ff8072 0x352e32c8f9290a3) (w 0xe226abc46d0245 0x70448843899402 0x2d411980a49223 0x155c65e4233817a)) (q (w 0xd1c2178d470f3e 0x37cc1894a0185ca 0x181c61b4cbd9936 0xa6c2144c378ca2) (w 0x35be710875c8853 0x177448182310a5d 0x81c4704d7d8bd6 0x2a826bfc2e91ca2))) (q (q (w 0x40c4d04aa187d2 0x4f24d0c5f50016 0x1ee26c1c4a7061e 0x3fc00648ff91fe) (w 0x13c429d88549b0b 0x12e463f48558be2 0x10345d74d898bda 0x403487de975f)) (q (w 0x100c25b84e09b1f 0x363e6c787ea9b2b 0x1e063c680690f01 0x1496114822f0a49) (w 0x240a196c32d0739 0x20c090478d8b2e 0x36ce2528c509b57 0x30ba6dac19b103d)))) (q (q (q (w 0x2172617c421092e 0x2e7c4c54db98a3a 0x2ece2368bb29b83 0xa0a3bcc3190ef1) (w 0xcfc108898d1a3a 0x26ec34442838686 0x14c4022823c8d13 0x26b2022c539036e)) (q (w 0x324c6ca450bce 0xb44a849ad9812 0x2d263298b4892a3 0x236a68ec49f1a85) (w 0x2eda6e9c4f106aa 0x37864c98ddf9a12 0x313621084971899 0x331e07f846d198d))) (q (q (w 0x32461c2931185 0x37e66638df39b46 0x11ac07d8427142d 0x37ee2488616942f) (w 0xeda6fec4a916cd 0xc1c4334e0186ee 0x219e5a38bc0860f 0x2f0c24985cd1225)) (q (w 0x2d1e1258bb09227 0x16ca5a6c4ad1699 0x4a226dc4cf09b6 0xf8c1964bb188da) (w 0x36325e0c5850e1e 0xd1c48b4d8d8ca2 0x38864608bbc9c3f 0xe7a713c3471385))))))) (q (q (q (q (q (q (w 0x2afa71bc34b166e 0x7c469427784ee 0x192255fc5e318ce 0x23d22cfc59f1206) (w 0x256a503c5f9140e 0x12dc68a495b8132 0x3a5c6d34d1586fe 0x391e7b986489c7f)) (q (w 0x177c20a8be70c91 0xfee29c83fa97cf 0x23ba739cc370779 0x1922477c1f91206) (w 0x1992295c4610a56 0x272426a4e778c02 0x15dc0c98e469393 0x147e2f7851f0a46))) (q (q (w 0x124426783c30c2d 0x102c04581a49c8f 0x102e1a48e70834b 0x195444c8ac50505) (w 0x102e1f4840a8507 0x374a44cc5611815 0xf40df4dd38a76 0x337e2528cde837f)) (q (w 0x273a381c28f0e05 0x80e2d685b30406 0x1fa4e7c3dd1cb1 0x12ec4d9407f8a92) (w 0x357e6af87609367 0x1d1a64fc4bb193d 0x17ac2c484f10a72 0x125c25a884a8e8f)))) (q (q (q (w 0x24be49787609097 0x1d8272ccd4d1cf5 0xf1448e4ceb99d6 0x3a160348774923b) (w 0x262a749c1110399 0x2dd458c4e978706 0x13c429c8c129d33 0x27ce23189f29827)) (q (w 0x204a750c5eb19a5 0xc645934ea78bb2 0x5c593c1770d4a 0x3ae67de872a9d5b) (w 0x36da169c2d303f1 0x33cc1da4db787e6 0x3aee2ac871099e7 0x2632632c0ff18c9))) (q (q (w 0x334a08cc11b0232 0xfc40a4498d897a 0x3a4a1f8c6710d32 0xc7c07280e91dfa) (w 0x391a749c19b1aea 0x22e443e4ebd8bf2 0x2c0245cc607097a 0x5ac5e24ec985c2)) (q (w 0x3b2e2458958978b 0x123c22185c91dbd 0x1854759843e9d9f 0x24c3244eb38916) (w 0x32cc1bc89608127 0x8a4768496188da 0x482768c2870572 0x33425efcdab17be))))) (q (q (q (q (w 0x37e2668c5ed097a 0xddc1d74df99376 0x3b7e07d8c6c9dbb 0xc0c5848a790561) (w 0x29e61458e288607 0x2c2629f8379176d 0x2ede1b984b707c9 0x26d64db89b50779)) (q (w 0x26de234865d02b2 0x1f926d9c46f1b65 0x3b863f88e298002 0x1dcc4db8db3077d) (w 0x280e5018760936f 0x3b963b98d91077d 0x2c52773c4b30779 0x11a408189950966))) (q (q (w 0x294c5a94ee98bea 0x294e2fa8469020a 0x3b945298ee90019 0x1c1c3b049b7936e) (w 0x26de4db87668e0f 0x294e09a84810279 0x2aec3b04b53860a 0xd7c0128b869577)) (q (w 0x396430286030ad2 0x10f47228dd8970f 0x4ec2ef848705ae 0x376674f883885af) (w 0x1182722c48b1a85 0x1b443b44e59962a 0x3ba6034876a9dcb 0x2d52777c92d0fcd)))) (q (q (q (w 0x2c0a5aac31d1c5a 0xf542074b03819e 0x3a8625a8ea09de3 0x29c277dc55914b9) (w 0x1b02759c16b1d66 0x1947074efd85ce 0xa0e0ac82829e03 0x1d824bbcecb12ed)) (q (w 0x352416b40338066 0xc242548e7b18d2 0x302407c8c0485af 0x36fa602c1230252) (w 0x120409a4d498ab2 0x16242ee8e1c9b7f 0x3b2e498813c9c3b 0x10e2787c03511ad))) (q (q (w 0xdfc2984f139a1e 0xa5c157458b8b16 0x3c6e4c783bc855f 0x113a3ccc5590f31) (w 0x37a78fc0f106ce 0x310c1db4f2392fa 0xc6448c4c438a62 0x16546304f258636)) (q (w 0x2e4e1748b9298c3 0x29dc3b04f2b854e 0x368c4f189ac94ef 0x368e0a888bf0602) (w 0x35225ecc42117b1 0x261e2ac8b39130e 0x2bc250ac9ed1429 0x3ce247855901e6)))))) (q (q (q (q (q (w 0x341a471c8e317a1 0x3b43b54f2d85b6 0xec0238c429e63 0x10e40138d269887) (w 0x2fc450f89c2804f 0x12fc46a4a1f869e 0x36a439e48d58b2a 0x349e7c58f8e97e3)) (q (w 0xae26d4cbcd0779 0x33da795c2871e56 0x1d0435d4cf78326 0x3b415c81950e83) (w 0x354c76b4f35850e 0x338430c4f3989c6 0x22b479a4ce185d2 0x22b43a04f35850e))) (q (q (w 0x10bc30f4741850e 0x54c273442f9672 0x3d162528c989e87 0x1cb2217c559085d) (w 0x38027a4c7b111a2 0x2b32700c3bd1a12 0xc546d74acd8336 0x3d2e2f68cd29b5f)) (q (w 0x1d8224ec49d0871 0x8d405c43018602 0x3d4e68d8ea29e9b 0x1d827acc2251d49) (w 0x177c21d42ab8556 0x2d3416483f08877 0x23d41058e5509a2 0x14fc65343f19072)))) (q (q (q (w 0x3d6e2fc8e8c994f 0x16ca662c3731989 0x2427aec57d044a 0x1e02048c0bb0172) (w 0x12f455247818002 0xa5c3b04aa58776 0xa245718b02852f 0x3d7e2fc896d05c2)) (q (w 0x3d7c35d80cf0cd9 0x25b455e83931eba 0x371a7afc0570bf2 0x2d8c19c8bd103fa) (w 0xfac1cf4dc785c6 0x3a327bac91d1ec3 0x3dfe2fc8f798afa 0x1b0438886eb14f1))) (q (q (w 0x15e46058ef715ca 0x19b448e8e8d07d6 0x3dfc2af8e5105da 0x16602f80590bf2) (w 0xbb64b986551039 0x1d82388c0ff16f1 0x5ec3b0430b8616 0xaa6154876082f7)) (q (w 0x1d82156c2ad0ec1 0xbcc3b048139026 0xbfe17f876085e7 0x1d82158c2b10ec1) (w 0x6043b04815902a 0xa4e14987608303 0x1d8214ac2950ec1 0xbec3b042f985f2))))) (q (q (q (q (w 0x61e0c3876085f7 0x6320c5c18b0ec1 0xc3c3b0418d853e 0xc361868760861f) (w 0x1d8248fc91f0ec1 0x22443b049319262 0x32e14f80ca9123 0x1d824b9c9e30ec1)) (q (w 0x23743b0493b9276 0x278e508876091bb 0x1d82508ca2d0ec1 0x27bc3b04a0d941a) (w 0x27d64fa876093df 0x1d82516ca610ec1 0x22d43b04a4d949a 0x29865c08760916b))) (q (q (w 0x1d8255ccab90ec1 0x2efc3b045ab8b56 0x22de45b87609703 0x1d824c1c9830ec1) (w 0x31143b04a339466 0x21fe43f8760977f 0x1d82605cc490ec1 0x34843b04c45996e)) (q (w 0x19e633c87609893 0x1d82633c29f18cd 0x2b1c3b04c27984e 0x32de6bb8760958f) (w 0x1d825d5cbab0ec1 0x397c3b04d219ece 0x2e5e5cb87609aef 0x1e5a0cec19d0ec1)))) (q (q (q (w 0x1a5c3b04797853e 0x1a9e35387608d2f 0x1d82595cb2b0ec1 0x284c3b042218442) (w 0x89e11387609427 0x1d820f8c1f10ec1 0x2f843b0487190e2 0x272e4e5876097c3)) (q (w 0x1d82437c86f0ec1 0x2d5c3b04817902e 0x21ee43d876096af 0x1d823cdc79b0ec1) (w 0x29fc3b04e5f9eda 0x3c9e793876094ff 0x1d8204ec09d0ec1 0x42c3b042d185a2))) (q (q (w 0x1bf637e87608217 0x15245ec8bd0ec1 0xa7c1894055853e 0x294652887608627) (w 0x1d825edcbdb0ec1 0x28843b042a18542 0x34ee69d87609443 0x1d826b1cd630ec1)) (q (w 0xa7c65e41b98372 0x360e6c18760997b 0x1d82461c8c30ec1 0xa7c55f4ba5974a) (w 0x2afe7538760853f 0x1d82157c2af0ec1 0x304c3b041198232 0xc0e18187609827)))))))) (q (q (q (q (q (q (q (w 0x1d8260acc150ec1 0x3cc3b04da39b46 0x9e013876081e7 0x1d8250fca1f0ec1) (w 0x169448847619d96 0x4b47b18cd29223 0x192473b8644825b 0xa542f44e778bd6)) (q (w 0xd4c3cc4ea78c12 0x31c61043538926 0xa4c40982bf102a 0x11a45a04c218bde) (w 0xa5417c82a89683 0x139c7a58d089d97 0x178c6384f678972 0xebc1dc803f1a76))) (q (q (w 0x27d428843af971e 0x2f8e2388be293eb 0x3bf2541c5ed1505 0x32944b04efd85be) (w 0x1654324496186f2 0xde42f884570bbe 0x1aa47b28672994b 0x12d424d8a469ecb)) (q (w 0x107c2328ac29edb 0x7cc10980b69eff 0x107c23484389f03 0x9ac6f54f85894a) (w 0x12f431f426b8336 0xaa26f5c5ed0c0e 0x38c432c89e70bc2 0x3e26245844893cf)))) (q (q (q (w 0x1db43b184990ec9 0x3e3618e83210eea 0x2d727c9c1b90065 0x20b408b4f958b3a) (w 0x2fdc0808abe9f2f 0x3e662ed82ac957f 0x106415c8bc701e9 0x7d45a94f9b8ba2)) (q (w 0xc1e327830696a7 0x3bfa048c40d0121 0x340426a440d82ca 0x3bfe3b2876d07f2) (w 0x26a7cec9bb1189 0x12a43f74f9f8046 0xf2c5e84fa185ca 0x15240c185149f4f))) (q (q (w 0x99c0ad833a9f53 0x3ec631e83b89f5b 0xa141564fb38a8a 0x2d3e2118b4e9f6b) (w 0x3ee606d8b2711c1 0x20bc1dd840f0465 0x53c0048007012a 0xb945008d069f77)) (q (w 0x3efe19b81ca9403 0x38f27e0c30f0555 0x346c30f85fb0ab2 0x9147524fc38c36) (w 0x3f1614a898a9d4b 0x15ca6eacdd509a9 0xf2c73e46278c4e 0x3f2630383bc9f8f))))) (q (q (q (q (w 0xa250cca190249 0x6260c48513043a 0x3d6a10ecf691431 0xb9441c4a198af2) (w 0x1e0c3be878f0f02 0x201c2e788ba8efb 0x58c3cf82a70dea 0x1a447285730a26)) (q (w 0x1eea37ac42b09ea 0x1bd43f587ed0d66 0x1bd67d087ba8d67 0x1e0617284a50ff1) (w 0x23943c089f10f79 0x122c35986f500d2 0xe34245877d0eee 0x332c1b18545082a))) (q (q (w 0x342f18189043a 0x14ec1ed837707b2 0xe841aa83b10772 0x177c20f8c9d0b42) (w 0x168423988bf08e6 0x189c154421d993a 0x62410e818b05a2 0x179c1bb800d1996)) (q (w 0xee42a283b10bc6 0xd5464e85a108e6 0x36b210ec421077a 0x1dda168c4cf0c92) (w 0x95c2d985790c92 0x1e143fa87f70e6e 0xffc1e98dd305a2 0x122c1de83fd07aa)))) (q (q (q (w 0xf9c20f85df0bb2 0xb46210821d1a12 0x381a0eac24503a9 0x1fa168c35505a2) (w 0x1684210847306aa 0xb4203fc21d193a 0x1fc23983550dda 0xa7c638407f8dde)) (q (w 0x3ec210ec355010a 0x1084633800d00f2 0xd5421b895d1932 0xff4648429f8a8a) (w 0x108c1de8c67001a 0x3b72168c54506aa 0x31c21d0c3bd07fa 0xffe14f849f05a2))) (q (q (w 0x127c1ff821d1f65 0x8762a28355053e 0x178c1d08f270019 0x2e3c2a28c7117b2) (w 0x1ea210ec355043a 0x347214fcf3f1e62 0x372a1d0c3bd0842 0x127c6e543ff8916)) (q (w 0x39143cf4437877a 0xff41d0462785ca 0x874237876c8743 0x1bb603c8f708d67) (w 0x3da470646ef801a 0x163c37683b307b2 0x15ac0c385148e6f 0x340db867a8efb)))))) (q (q (q (q (q (w 0x124447a41b783f2 0x11943c2c7ef0f03 0x15a42ab86b3043a 0x1acc2ab87808f1f) (w 0x217428e88068f03 0x3b47db8da5120e 0x1e3c25687810eb6 0x1acc2a2807f0ad2)) (q (w 0x241c6dc87228f03 0x1e3e25680ed1b4a 0x1bd63f7857f0de9 0x1d6c42ec0d50f1d) (w 0x1bd60e086f500d2 0x1e3c3f583211791 0x391a45dc28701aa 0x22ec3a8895d895a))) (q (q (w 0x35fc73185d3018a 0x350c15386f50bf2 0x1fc0e08fa9050e 0x1acc1d0821d08ca) (w 0x143427585e310c2 0xd543c0851502c6 0xfc43ad46f58a8a 0x1d4403484ad0636)) (q (w 0x1e3c7de8e9487e3 0x22ee2568da5120e 0x22ec3c18e930fd5 0x122c1f880d5019e) (w 0x11941c682871a86 0x178c43086b3043a 0x15141aa87810a1a 0x148a1f8c07f0dea)))) (q (q (q (w 0x22ee0cd81cd1d8e 0x9aa3c1c7830fd6 0x3af4403426b81da 0x1a43af84ad04d6) (w 0xc6c1ff8478920f 0x1a425689070eb6 0x58c37a83f10f06 0x1434430851509d6)) (q (w 0x151403f83550f02 0x1acc1d0821d08ca 0xd5445d877087e3 0xffe3af83a10a8a) (w 0xae428d8dfb100d 0x171c2e780ed187a 0x37ec3ad44798b9a 0x13ac286855708f2))) (q (q (w 0x15141aa83ff0b8e 0xffe034807f0d66 0x1c343a58e690d6d 0x7f42e185850ca6) (w 0x13c0e7823f044a 0x14841b185770766 0x1d5c3ad819b1582 0x11e62d287450eba)) (q (w 0x233461e84c9133d 0x3b46d282b90ba2 0x1d7c0cd87708deb 0x11e43ba85570dea) (w 0x234c28a84eb0aae 0x1fc1aa83ff02c6 0xfc435983a10a8a 0x1a5c2f443ff80d2))))) (q (q (q (q (w 0xef465885f708fe 0x1bd446686170e96 0x64c118848b1692 0x17ac17782a31a86) (w 0x1ddc2ab8c590e8e 0x21844b5877502c6 0xd541ff84f11f46 0xfc435983a10a8a)) (q (w 0xffe034807f0566 0x336c2dd83df1f15 0xd542b484c70c96 0x175c45344798a8a) (w 0x11941ff876a898f 0x2b640c143ff843a 0x11943b546f582c6 0x3b47cb470d843a))) (q (q (w 0xecc0d2804f0e86 0x131c3208bdd0ca6 0x1c3410e846500fe 0x1bb427885dd0bae) (w 0xd542a283a107fe 0x6961aa84370b1e 0x58c15386f51ea5 0x1dda21bc183050e)) (q (w 0xb420d2c1a507e2 0x29a476c42d18842 0x201c5e481a105c6 0xbbc6a1848b086e) (w 0xa9c11482c90326 0x1a406780d5129a 0xa1c1f8877702c6 0x1514469818305a2)))) (q (q (q (w 0x3b40d283ff0cfa 0x127c6b744378e1a 0x1d2c13d86531a86 0xb4421b875b0dea) (w 0x234c33e87770306 0xffc3868069034a 0x6962a2807f07e2 0x58c1f8c8cf0a29)) (q (w 0x15141aa862705ca 0x1a43ad84330916 0x1fc10e84650ea2 0x127c3298d6e87ff) (w 0x9ec2a2807f0c66 0x134409f8dd8886f 0x9ec21b875d095a 0x1a43ad83ff0e96))) (q (q (w 0x874232807f0ea2 0x1daa1ffc48b0d66 0x155c2df85771a72 0x1ddc3ba827b11ea) (w 0xe8410e84650a8a 0x32e468744378d66 0x122c2a284370ca6 0x15a42bf443784f6)) (q (w 0x10de1d08545086e 0x76c13285a30765 0x15fe33085c50b76 0x168e3d986270f45) (w 0xef22e2ce4b057d 0x127c2e285bf0b1e 0x17940b1857f0b46 0x143443085150bae))))))) (q (q (q (q (q (q (w 0x6941d0846f0a8a 0x10dc25483550866 0x185c3ba457f843a 0x189e24585c58bee) (w 0x14144b186ef1a1d 0x10cc0b185a30c4e 0x15fc2ab8185034a 0x8741d084a9086e)) (q (w 0x1f12313c3550a8a 0x23d433ec7ef18f6 0x168c31385ef0eee 0x10cc24581a508ca) (w 0x1acc25483ff043a 0x58c2bf8557086e 0x12ac41684d08b47 0x1cdc2c7808b1ed2))) (q (q (w 0x1774245849f077a 0x36b454b84d08c4f 0x189e24584650c4e 0x189c3d98d470f45) (w 0x155c2d18fa311a6 0xffc21b84a90afe 0xe8410e854506aa 0xffe24581a50d66)) (q (w 0x163c32086530ec9 0x1ddc2ee849f077a 0x1dd424588f51a8e 0x3c3446985150aae) (w 0x10de2a283551646 0x175c2f28c35057d 0x1b322bfc50d0b7e 0xdd41ed857f0aae)))) (q (q (q (w 0x63400f83b3000e 0xffc1d0854506aa 0x343c21b87770916 0x17844c482c086eb) (w 0xef41ed83d90c92 0xecc1ba85ef093e 0x15141aa818d003e 0x87403f83a108ca)) (q (w 0x30720c6c3ff086e 0x15ac28685d70bca 0xd540c681f312d6 0x1d8c25483ff0a8a) (w 0x140c3d9418d834a 0x1d243da8069095a 0x1acc232807f0f52 0x63410e848b034a))) (q (q (w 0x15dc6d6885a86eb 0x122c47a85570b76 0xffc33e875a87ff 0x3ba433087770916) (w 0x119403f83751576 0x87435983a108de 0x29421bac545031a 0x874219848b0b8a)) (q (w 0xe841ba8479031a 0x187c3ba43ff8aae 0xffc28282b105b6 0x6341ba83a108f2) (w 0x131a1ffc5570916 0x340c2c784d10956 0x122c3b2849f077a 0xd542a283ff0a1a))))) (q (q (q (q (w 0x1acc0c68abb00fe 0x6360d2876306ea 0x1e120d2c1a50ec5 0xf6c7b4877711ca) (w 0x7c1d9836317ba 0x155c2b48c57000e 0x177c20a82a305a2 0x350c469850d0bb2)) (q (w 0x11942a283551b96 0x63435983a1043a 0x26c0b042d1834a 0x341bb83b300e6) (w 0x303c79384230546 0x11bc03f8dcb1a86 0x15143be818d0742 0x6941688abb06aa))) (q (q (w 0x2c5c5304073843a 0x186c2d389b082c3 0x101c5eb418d8c3e 0x8763288c62834b) (w 0x20e2168c0310ced 0x16ba1bac2e50922 0xb8c12882a7040e 0xece1f985ac8743)) (q (w 0x47a1ffc46b17ed 0xe5a211c06f01fe 0x367a21bc34907d2 0x4408a86731c32) (w 0x3674550839f0832 0xda4105834907d2 0x123c2218abd11ea 0x40c23044798bf2)))) (q (q (q (w 0x3ee2281c5f5084e 0x141617282871a36 0xb9422185c91285 0xc406d8b208aff) (w 0x10dc5398c870832 0x10661f983491286 0xb946a38ce31a0d 0x16144f04437891e)) (q (w 0x81610582048b47 0x16ee32b830f0c61 0x21aa2e2c8290ed5 0x56441f45d78012) (w 0xefc313c65b0f16 0x19843138ee88cc3 0x128c0ac8d528c4f 0xefa251c7a10cb6))) (q (q (w 0x19863a184a310b2 0x198406c84a30ed1 0x1a441944a39086 0x128c0af8be08cc3) (w 0x128c0ac88708cef 0x1ace2bb83e48cfb 0x1afa366c0a303f1 0xdfc4cc46ed9eca)) (q (w 0x1c2e181070aa2 0x10045c585930012 0x196c2b8818f19ca 0x4f22a8c219096e) (w 0x139420186ef8136 0x8642a8818b02b2 0x189c15985ab013a 0x175471886310cee)))))) (q (q (q (q (q (w 0x129c43f86050bbe 0x12dc33e865b0946 0x27641a87871086 0x11122a8c5df1119) (w 0xe14380030182 0xadc222c41b13d5 0xd9478b45ab8ef2 0x3543398b548bab)) (q (w 0x202c0a289048c0b 0x189e3e187590fee 0x3a3233bc29313b9 0x2c5422c467d8af2) (w 0x1c36172842e8deb 0x112239bc94f0c35 0x89c3af474588d2 0xe5c00882d0844f))) (q (q (w 0x36c3844011873e 0xb461438cb11b5e 0x199a22ac455115d 0x3d02384c0e501d2) (w 0x1e9a3a3c3211afe 0x123c3b447799752 0x2b44299477d8eea 0xde41cd47818a5e)) (q (w 0x1dcc2bb83a08f07 0xb4614382d10c92 0x1e1604e84990f51 0x2efa166c3f70599) (w 0x3ac23c5c2d50602 0x1e2e3c5846701fe 0xec2181c5b70605 0x7a43af45b78c7a)))) (q (q (q (w 0x4a4180897283d3 0x1dac3b6815f08d6 0x11ac0af8df28f43 0x20d632c8a4a905b) (w 0xaaa41fc3010561 0x20b43b648439c62 0xaaa3d0c76b0f42 0x60c3af482d8bca)) (q (w 0x216e70b87708307 0x1db40af846b1811 0xcea3d0c76b0f42 0x21ae11f81510602) (w 0x20fa438c46d1b45 0x13c3af81d102c6 0x32cc006486b90d6 0x229e14b82ac90ff))) (q (q (w 0x22fa45dc8391005 0x2336435876b08da 0x1da2467c0ff14dd 0x155c4e3478b8f16) (w 0xb6c49a861f068e 0x357c3b7818b0562 0x260a469cd77091e 0x239630784c50cbe)) (q (w 0x20e40c9819b15b5 0xac414282db0572 0x23943b7818b141a 0x1d7c6bb800d11a6) (w 0x3fc2298767091e 0x47c09480e301f6 0xa745f844538f16 0x56c71784d4853b))))) (q (q (q (q (w 0x1e2c2478453027e 0x1e941f987b088a7 0xa740ad811f0202 0x1d9c6bb876e8f17) (w 0x23960808a6091a7 0x21ac46684530ec6 0x36fa229c7a10ed6 0x397c5ab8eeb149e)) (q (w 0x1dd47188a7f02a2 0x122c377486b88a6 0xfc23084ab099e 0xa7400680ff023e) (w 0x20d42f3818b030e 0x397c7e08b570f36 0x1dac4358e3102a2 0x1bbe22987750f42))) (q (q (w 0xcea3cdc2971085 0x56c7e082951502 0x114c3ba8e310dde 0x47a229c76b10e2) (w 0xa5430482d9119e 0x205419d869103b6 0x76e1808151107e 0x2ed216cc29d09a9)) (q (w 0x226c595818110fa 0x3b7c236808d0a96 0x114c0ed876a8ddf 0x20d60c0883e83b7) (w 0x47a421cbab0edd 0x20d40a8886b9182 0x1dba41ac76b08a6 0x58c3b3876910a2)))) (q (q (q (w 0x1bbc00688b5107e 0x20403a84c50ef6 0x1dac3d08453106a 0x1df432c89ca8ddf) (w 0x114c3bd86ef0916 0xcfa377c7a1098a 0x197c180877d82a2 0x3fc69e4835898a)) (q (w 0x1e6c7188815001a 0x20d6546883490a3 0x21c640a8d8518d9 0x21c241ac1511069) (w 0xb623cdc79b1c62 0x20d416cc13f02b6 0x27a46f1479b8f36 0x214244dc7e50fc2))) (q (q (w 0x210c44d479b8f36 0x74c0ee80ae9087 0x9842f8883f105a 0x1d9c421869105e6) (w 0x20d411f869119d6 0x13143bd879b0eea 0x77616c834483a7 0x74c0ee82db1b61)) (q (w 0x1dd4262865f106a 0x67445d41d38f36 0x2cac3b9887105b6 0x1dd40e98edf011a) (w 0x76c37788350f36 0x74e3d0876b08a6 0x1dba0edc5e10555 0x27dc19e41dd833a))))))))) (q (q (q (q (q (q (q (q (w 0x389c21e42d983f2 0x1fc3b342f38916 0x20645408f9e88a7 0x19247b1833b026a) (w 0xac40ed886f02a2 0x1a461558297052a 0xa540fc82351dd9 0x3bb2348c6910556)) (q (w 0x197c1588691041e 0x19d43b4420f8efa 0x83e0e9820f0002 0x1a462388f9103a5) (w 0x30240918a4d0555 0x83c0af81d30882 0xcea0e9c20f0d22 0x74c15582951716))) (q (q (w 0x1a9a0e9c30102a2 0x1d7a0f8c65503e2 0xf5c052407580ea 0x7cc1398c47017a) (w 0x1d7a052c07b02b6 0x231c3af41e583ca 0x64402f8f74841f 0xa1c4b885c90836)) (q (w 0x17c00c8f6087af 0x184c1f587048837 0x2cfc4aa46138bf2 0x27ac30985d30dd6) (w 0x1b0438a841b0d6a 0x21cc4708e630d76 0x39f220dc287115a 0xf442e146138abe)))) (q (q (q (w 0x208c2c48c251462 0x30ea348c5390ca6 0x1a9e25f88750bba 0x3892216c42d0c21) (w 0x14b429783630326 0xd8c67b452d81da 0x1624263852c8c23 0x5ac47146ef8bd6)) (q (w 0x1dee0808a108e0b 0x127620f849d1629 0xbb23cdc275043d 0x157c57042ed88d6) (w 0xb3e00b82ce8f43 0xa4c15f81a91261 0x25403d80b29033 0x3f407c8237001a))) (q (q (w 0x284440c89b9057e 0xaac2f782931262 0x51c68187270526 0x13746694835827e) (w 0x221c20183bd17b2 0x121c7b448438176 0x4dc4178887046a 0x129400580b10ec2)) (q (w 0xf947e48f688163 0x221c5238281046a 0x210c05880b50132 0x294a058c5ef094a) (w 0x7d4185809916f6 0x121e2378f44846b 0x17bc0c088190561 0x210e07c88128ec3))))) (q (q (q (q (w 0xa842f78761001a 0x105c3b442a18e86 0x1db4238886513d6 0x1c9c0278bf4882f) (w 0x64c20b8bff0252 0x3e43b5800d057e 0x2844071810101fa 0x1d7c2f782930ee2)) (q (w 0x4fc41a87430542 0x120c5eb8f908543 0x28c2cd84e107ca 0xef449884bb0806) (w 0x31c06481391946 0x31e3b58989001a 0x12401d80b11f21 0x2c63b580c70082))) (q (q (w 0x19da063c4a51f21 0x31c0588b810352 0x2c619782930ed6 0x192426e823b1e99) (w 0xbe40968607154a 0x1d1409b882f1262 0x31e04a84b9127a 0x7c77d85130edd)) (q (w 0x52c05a84c70ece 0x12e4051859b176e 0x2e2051c21d0ee6 0x1924610823b0502) (w 0x28c4988903026a 0x3b4c6e4821d0ae6 0x1dd4063848b0936 0x3404a82351b06)))) (q (q (q (w 0x12e408181050ed2 0x17bc0a080b113f2 0x4340a28a110eda 0x28e197813f0542) (w 0x39a4058c8eb1309 0x2e6681876c816b 0x27445c040c78202 0x1db2051c0a30526)) (q (w 0x11ac1df40c99a02 0x4b609f812308e2 0x4044628119077d 0x4041df412d825a) (w 0x4b40948471023e 0x2db4624412d827e 0x112c3b48415184e 0x36b441487750002))) (q (q (w 0x3e43bb876d0ed6 0xa4c071810101fa 0x1db209bc12d0146 0xcd40e8414b825a) (w 0xa0602780870ebe 0x1cec3988e610e69 0x119c08f81470502 0x1ddc09f812308e6)) (q (w 0x4dc5098c2702c6 0x344a0a5c14b0146 0x4fc0a580c914c2 0x1dd2064c137025a) (w 0x414409412d9122 0x2ebc1a98772826f 0x20e20a5c76f046e 0x1d7c24581631f7e)))))) (q (q (q (q (q (w 0x24c440a893d0562 0x3450680950296 0x204c15f81030326 0xa4c000876b026e) (w 0x1d0c0968141027e 0x4de05187770192 0x28cc50c80910ee5 0x11c11b82310ee2)) (q (w 0x4fc15f89d11032 0x12943bb812d0282 0x204c14982ab1702 0x1d0c09b87690146) (w 0xf2c72840918192 0x21bc16d81379072 0x28c3bb812d0122 0x2d2a048c0c90172))) (q (q (w 0x16ea051c565123a 0x1da2064c4a70ada 0x2c5c110412d9f0a 0x204a0a5c75f145a) (w 0x8862fa8a2d162e 0x8843af86fd1531 0x1dd42e280910526 0x8c66ac87688443)) (q (w 0xaa2140c0730ecd 0x20a4019818b061e 0x2e5c0858dda8543 0x195c18784a7196e) (w 0x40c00682a10eda 0x20a43b58293020a 0x42c5c442a18ebe 0x2b1c0648cb7172e)))) (q (q (q (w 0x32632b830f094e 0x1d9c64984151cb1 0x13543b484ab07d2 0x1dac24584a909a2) (w 0x12ac72c410b9052 0x123456f84d10ece 0x1dac06b80d1151e 0x16fc2c98a9a85f3)) (q (w 0x39c472183e7047e 0xd1c1de85090ece 0xbe43b48dfd00e6 0x35c4085862f0bbe) (w 0xc3c25082b102c6 0x3243b685690ebe 0x358c3b888290ed6 0x3243b680331f26))) (q (q (w 0x24414982b30542 0x1d7c414876b0bea 0x3263ba82210ee6 0x28b400681031025) (w 0x1dac2fa80c910f2 0x32614987751052 0x16c3258de714f9 0x1a447e405b8bde)) (q (w 0x1747af410b8f52 0x1cb40a78a8680bb 0x155c77b8ee30ebe 0x74c18787a3112e) (w 0x1d22110c4c50b4a 0x3e2c21e42a19562 0xd4e2a5875e85f3 0xaea1f2c1d30e85))))) (q (q (q (q (w 0x17b44c642bb8bb6 0x105e3288c9e8807 0x3312225c5eb11a9 0x17b455244a188da) (w 0x138625f8ca489bb 0x2b12284c4691ecd 0x1804594454b82aa 0x166e14982be8b27)) (q (w 0x1122ddc4271341 0x11b46fc40458b1a 0x195e23888808bb7 0x258233bc3591f65) (w 0x17bc320474588da 0x29600380a48c83 0x2d1237ec2e50df9 0x55c79c4761812a))) (q (q (w 0x1e062f58780902b 0x2f9a295c5eb0a55 0x192c4a448198bb2 0x21460b48b94905f) (w 0x2822432c4ed11e5 0x3acc4bb48718c1e 0x24ec16981da90f3 0x9b43af42d38bc2)) (q (w 0x9be137875e84db 0x1d7a138c2710ebd 0x5ec3af417d82fa 0x986130875e82f7) (w 0x1d7a13cc2790ebd 0x151c3af427b84f6 0x14f629e875e8a8f 0x1d7a2a4c5490ebd)))) (q (q (q (w 0x150c3af45418a82 0x9f613e875e8a87 0x1d7a132c2650ebd 0x7643af426384c6) (w 0x21e043875e83b3 0x1d7a045c08b0ebd 0x2043af408d811a 0x1f603e875e8103)) (q (w 0x1d7a038c0710ebd 0x6043af407980f2 0x6a60d4875e8303 0x1d7a0d5c1ab0ebd) (w 0x6cc3af41ad835a 0x6c60d8875e8367 0x1d7a0bfc17f0ebd 0x2143af4185830a))) (q (q (w 0x75e0eb875e810b 0x1d7a0d7c1af0ebd 0x77c3af41e183c2 0x79e0f3875e83bf) (w 0x6ea0f1c1e30ebd 0x7040de41bb8382 0x63e0e0818e837b 0x154a2aac1c10aa9)) (q (w 0x70404745538382 0x7060b182a8811f 0x1036174840d1ca1 0x79a3afc1830a21) (w 0x6c4299488184f6 0x1edc03f87b89123 0x6bc006489b8f7e 0x22ee3298776916b))))))) (q (q (q (q (q (q (w 0x231e329827b13ad 0x1e7a062c0c50321 0x237c30f48cd91be 0x23340b185130aae) (w 0x22462f98890919b 0x39e2467c1b10579 0x23560e881cd16ca 0x17b425c838909d1)) (q (w 0x9ec1a143899f0a 0x8fc707827a91c7 0x18161d5860491e7 0x19b41938fc71115) (w 0xeac06a80cf0ce6 0x241e4328cf0864f 0x373a49ec5f912b9 0x250e01c836501aa))) (q (q (w 0x353a4a4c17f03c5 0x2046a7401f803e 0x258e0428b1692c3 0x235a4b5c5f51c29) (w 0x178429549739146 0x26266fb82bd1106 0x263630183091e8d 0x2666138826503f1)) (q (w 0x30a4cfc48f1a8d 0xeda061c18506b2 0x27724d0c08d06a6 0x12436f49b18362) (w 0x190a1c2c891070a 0x25323c6c6450f1a 0x17340768c3d0a36 0x271e32a87769373)))) (q (q (q (w 0xb240ff805d15c9 0x3dd472885b51ce2 0x17e42af83eb078a 0x23d22becf5b0afa) (w 0x1d9c2be89cb8abe 0xcbc4e387750ee6 0x1b222bec65b0cba 0x10541af85d309ea)) (q (w 0x4f421c86bb004a 0x14f24ebc2db05c2 0x13c4287831f00b2 0x169c3b78163073e) (w 0x275c7288ae311c2 0xc842bc88710ee2 0x12946bf8f5b068e 0x1d9c2fc847113e2))) (q (q (w 0x43ba87730ed2 0x271c3b58059850e 0x19743a1815f03a6 0x15f63b1857d0cb6) (w 0x48a2d3c0811b4d 0x38fc4d6465b81f2 0x21c60af84710cb6 0x3ac409480211189)) (q (w 0x26b6238815f13e2 0x1724e3cdcb0a25 0x1d0c2fc8f7500ce 0x1763b388290eea) (w 0x275e3ad80690e9d 0x15622080551b1d 0x324e0c1b11381 0x169c32d812900ea))))) (q (q (q (q (w 0x211623888450b4f 0x27761728fa71071 0x1db42fc88450eca 0x36b441487750ed2) (w 0x211622086331382 0x27862fc855f17a1 0x27a641487750eca 0x244432f854b0e4d)) (q (w 0x2b8c245876f10e2 0x1dd42d286331072 0x26b45a6876c90e3 0x25b443882e11b76) (w 0x20a43ba87690bf2 0xacc42289e9065e 0x21c649e876c908b 0x1d8c18d886d00b2))) (q (q (w 0x1742d288290eea 0x1d9c000805d108a 0x1a43e440598ee2 0x20a450c877480bb) (w 0x5c0bb405980b2 0x1a8e35186b71cc6 0x77a422c15117e5 0x156443c49e982fa)) (q (w 0x6bc08282bc93ef 0xf5450a86389413 0x2d7429d84f10b3a 0x31421eac3790be2) (w 0x127c45c459d9a1e 0x127e7bf859d179a 0xb6c172889f0271 0x227e17289768c73)))) (q (q (q (w 0x3445cc29b1105 0x404092808300ee 0x28562708da89427 0x1b2c516c5771609) (w 0xdf40d985309467 0x58c11f81de86fb 0x292e0408124948f 0x293607e81af0579)) (q (w 0x14f4278818512a5 0x150c1bc8cf2830b 0x29461ad8978949f 0x33ba529cdd10871) (w 0x9b413081f90532 0x29862a181b103ce 0x4041c581b11155 0xf5665983d49157))) (q (q (w 0x3922537c35b05a9 0x6041584a7f87b2 0x2a36213887c950f 0xab2552c1b112c1) (w 0x2ac629a82970306 0x792562c92d0ff1 0x7e2563c1e91c0a 0x220c14c82bd0352)) (q (w 0x9c613881e895a3 0x23c256dc183184d 0x2b86122871d0456 0x27a204bc0970149) (w 0x23bc006826d0102 0x6c42f285e70536 0x2bba052c9b1149a 0x27a62ac8a431cfa)))))) (q (q (q (q (q (w 0x16b21ebc3d70835 0x2e7a20dc8991232 0x17944c5852f0a86 0x7cc0fb85970bc2) (w 0x2944d88a4d0362 0x25d430b40a58bd6 0x3e445c4ae58abe 0xad615a85aa9173)) (q (w 0x3da22d5c5ef1a89 0x2c3c2884b219206 0xbbc27885390326 0x6c429e8720961f) (w 0xa4c37e8a989647 0x9ec4654b298122 0x24bc0d4859a9197 0x24be25e8a568b37))) (q (q (w 0xe8e66883a31b31 0xe1c541847d08b1 0xd4c0d7888094af 0x5ec0f44b2b80f2) (w 0xf60d5803d03f2 0x170a5a2cdeb0779 0xaa22e1c58f103a 0x322c2f082ff02f6)) (q (w 0x17b42c784bf0c92 0x119c4608836897f 0x265453f8dee903b 0x20408e8961001a) (w 0x12a45c3411d80ea 0x258673d830918d2 0x19ee2a081ad0cf5 0x349a315ce310c55)))) (q (q (q (w 0x94c70b4a7f8896 0x12643d34b5580ca 0x332224cc7b9013a 0x2d962f684b91b12) (w 0xef458a858f1295 0x252e25c8c4f0936 0x35f25bdc4ed1785 0x24062c48be51202)) (q (w 0x12e41768f4b0779 0x2d64169864885db 0x118c2748b6507b6 0xb4e25c85ed083e) (w 0xef25accbd50871 0xa0a5c3cc611d42 0x3f243214b898bd6 0x2e2e2f684b9043a))) (q (q (w 0x782415c82b1b85 0x212c1de403d807a 0x12d4272484b88e2 0x317c5a444b5892e) (w 0x139661b854104f6 0x169e238815f0b4d 0x2e3e13d859b0679 0x30624dac15f1369)) (q (w 0x34225cac17f0ad6 0x11bc27384e3092e 0x3bc405d44e3910e 0x15dc68c85b3047e) (w 0x2ea60808f7c972f 0x2ebe2b7817f0a1d 0x2ed614d84271b0d 0x1d45dbc0810019))))) (q (q (q (q (w 0x84c10c81e89787 0x2ed45e1811e8433 0x1d8c3328ba90202 0x87c0ec82bc97a3) (w 0x5fc2898cf90622 0x2b44332854d0ade 0x22d20bfcba90202 0x364a0ecc2bd02fa)) (q (w 0x844137862f053a 0x18045da81d903d2 0x2ea40808ad10432 0x8fc72641d98cca) (w 0xd3c44e816303d2 0x1f6c3e687bd0fe6 0x2ea40bf8baf03b2 0x4fc0808ad10cca))) (q (q (w 0x1d8c5e88771023a 0x30543d6417f877e 0x2d5c11081830916 0x1e9c3d883f3061e) (w 0x247a0ecc7ab0f4a 0x604156421182f6 0x284407e800d043f 0x76414985ef1086)) (q (w 0x5fe772866502fe 0x4160d781051185 0xaaa0d7c30d0421 0xa4c15f81a911ba) (w 0x1d8c2f7817f03b3 0x7cc7aa417f8cca 0x1d8c0808ad10bda 0x1dd2110c3bf02fe)))) (q (q (q (w 0x1d943b487670afe 0x34a2186c76d0442 0x6be4f181af044e 0x89e186877b0ec5) (w 0x42478dd50fd9 0x23f4048876d0ed2 0x8843ba822711fe 0x6ba110cee5061a)) (q (w 0xb6c10841af8c02 0x134425589c9185a 0xa4c3ba8211891e 0x1d940d787690122) (w 0x3a0456d87f2844f 0x1fd43e687f70ff2 0x8840d782270fb6 0x1d9a0bfc17f0ec6))) (q (q (w 0x123426d41af9542 0x1dcc3b383f3066a 0x1da430085ed035e 0x8860ff8eae835f) (w 0x14120d7c1af0ec9 0x1dd4113c437091e 0x6bc3b28769061b 0x3b420d7c76d02fe)) (q (w 0x38c18a833512de 0xccc470812301a6 0x2a8406d83f3027e 0x43f587ed0f96) (w 0xf2c342431191fe 0x1f641f98015059a 0xc443e487df0fc2 0x11dc3b688ff021a)))))))) (q (q (q (q (q (q (q (w 0x15320bfc17f035e 0x6be0ef81e70306 0x155c245830f112d 0x17b419a85b509b6) (w 0x32166c3f30c02 0xc3c72f8423150e 0x34c4550813f0e4e 0xc463b987750c02)) (q (w 0x2e5c0c18ba50c7d 0x4fc393876f010e 0xfcc6db84d50956 0x123c3428d770bda) (w 0xc4430786650ee6 0x1da43b380010ed6 0x5fe3b6876502fe 0xc460bf80b91541))) (q (q (w 0xccc32185f70885 0xc461888766866b 0x1924148c5770521 0x10de2f684238956) (w 0x18040a28bfd07e6 0x1f641b289748a0b 0x29b424887e30a0a 0x1f243a787df0fc2)) (q (w 0x5fe3b2817f0622 0x177c6478bd308ad 0xc462f686430c8a 0xef20bfc17f0ed9) (w 0x17b458f864b125e 0x9f404381e88a0b 0x1eb439685470306 0x12ac5ce8df084fb)))) (q (q (q (w 0x15b43258b251106 0x1e92289c10115a2 0x1f2a289c5131542 0x144e00085131542) (w 0x15fe172848f1391 0x16a289c5130eea 0x192c282810b13c6 0x35dc3bd827c80b7)) (q (w 0x4a2317c48f0d0a 0x1cd423b8087029e 0x123c3b386850c5e 0x5fc289805b0eea) (w 0x35dc13e405b8002 0x2b446f2882484fb 0x1dac58f87630202 0x267c1e38d0688ef))) (q (q (w 0x18be3ba851385ca 0x1dd441a827d0ecd 0x16c0a384770c5e 0x1d9a02dc17f0002) (w 0x14143b5427d9aee 0x16a23bc00102fe 0x3cb202dc477061a 0x60c4fa82b1068e)) (q (w 0x9f43b7862f8a8e 0x5fc23b805b0eea 0x2c7c26e83bc80b7 0x11f40bf80010ed6) (w 0x2443a4417f80b6 0x2e45f4427d828a 0x16e02d817f0eea 0x99401e8bb703d1))))) (q (q (q (q (w 0x229c2a388171d96 0x16c3b4417f8306 0x399c768405b8eca 0x371c18a86d3164e) (w 0x16c3b6447795b2 0x18fe08088a480b7 0x285c5e1846b0f66 0x1f864438ebe8fbf)) (q (w 0x1dd240bc8950ee9 0x209602d88170b8a 0x11ac0a98e330ec5 0x1eb241aca171786) (w 0xb42217c7b1085e 0x1dcc71a896d0bee 0x48407183151da2 0xa1c2f68477027e))) (q (q (w 0x2f0c41a877101a6 0x36c25c8a1708d6 0xb46412805b0f0e 0x3f0a31fc46b0c7d) (w 0x253411481a10d8e 0x2384069812101c6 0x2f0c235810d01b6 0x11ac0904835850e)) (q (w 0x3542443ca171786 0x38c4a682290342 0x20d417482e1110e 0x2f0c31f87a302a6) (w 0x23fc3e087c3142e 0x1b4402d882505a2 0xc96574832485a3 0x18fe3268601116d)))) (q (q (q (w 0xb46168805b0eea 0x1dca412c1570e4d 0x1854218483593a6 0x16cc2d785cd071e) (w 0x2a442bd8eab0a4a 0xcc616f82e70662 0xb421c7ca2b0da5 0xb02168c767106a)) (q (w 0x10c608083ff0bce 0x1da228ec51d13a9 0x12e421842d185a2 0x19445c544318bda) (w 0x1dac02d82d10c2b 0x1df202dc7690002 0x1dd402d864f0612 0xb4441a876685a3))) (q (q (w 0x193c63783bc85a3 0x16c26e877d8eea 0x58241ac2d108fa 0x166e2f6859b150e) (w 0x454443c34914e5 0x1d0c3b9848f11f6 0xb4441a87670eda 0x20d602d88c705a3)) (q (w 0x12fc1de48a58da2 0x20d423e88a509ba 0x260a168c05b05a2 0x1b4425fc65502b2) (w 0x16c168865505da 0x240c516405b8ed2 0x8fc13682611bc6 0x16c3c342d18676)))))) (q (q (q (q (q (w 0x2474603405b8ed2 0x11b450944dd87e6 0x22963b1805b106b 0x3bfc1fc842309a5) (w 0x4fc2f686010e02 0x1dcc3ba8bb1029e 0x1d945d8813f0afe 0x1db402d808d09a7)) (q (w 0x38c4368122916b 0x34c06d8ed1116f 0x123c7678d1b05c2 0x141418687c50f82) (w 0x229402d828708da 0x3b52186c76d116a 0xc3436848a584b2 0x12f42b68a48861b))) (q (q (w 0x2c7c6f283bd0c62 0x322b6cf4f0c96 0x21a4061c5490186 0xb94218808d085e) (w 0x10be50b88950fbe 0x10bc20386511e85 0xe82217c4690972 0x3b443b9896d0a3a)) (q (w 0x355c071894d062a 0xa1c2f68477027e 0x1ff466380c28863 0x10c4402870d02a6) (w 0x225406980db102e 0x10bc50b808d0972 0x194445084e68187 0x12e426280c3080e)))) (q (q (q (w 0x30e02d830d08d2 0x1b42186c6511295 0x30e3b487650186 0x355418a82511cb5) (w 0x94606a8319050e 0x1e1a217c7150b45 0x23409440c38186 0x346a218c47502a6)) (q (w 0x351a23acdc70992 0x30c3b444778aca 0x3ab423a8eb88187 0x11d656c8017050e) (w 0x1d8c0ecc5ed03b1 0x2962273c7750186 0x1eac3bc84d507f2 0x176c509813f0c1e))) (q (q (w 0x514551451d88da 0x8422d1c7490f56 0x168c3b680910526 0x139c30786650a3a) (w 0x8462d280c300b6 0x76640581d90f61 0xef425e8aa911ed 0x2c7c3258c4509e6)) (q (w 0x7643ba84bd8bda 0x320ecc2110186 0x3fc07d8ac70302 0x234236812509cf) (w 0x13cc17882a089e7 0xa8630787ab0ef2 0x219406b80d119d9 0x18bc3a1876f1512))))) (q (q (q (q (w 0x9c228ec091091e 0x14743b6427182f6 0x1dcc1a982a1106a 0x844061805b03b2) (w 0x176a0ecc7650ee2 0x18043b68d310e02 0x2a8a108c05b0eea 0x1db410882a18172)) (q (w 0x123c39485da8423 0x212465f42a18542 0x14762768a8b0036 0x16c10882a10ed9) (w 0x1dd425e87728423 0x4fc16d890a8543 0x2342ed82b103d2 0x1ffc3ac85490306))) (q (q (w 0x1d0c15984f2897b 0x2fa225ec4bd06a6 0x12f625e84f3828a 0x2a1c22c8a8d106d) (w 0x168e046846d09ce 0x222c36086e3085d 0x168c3ab84ed1512 0x30e425589c905b6)) (q (w 0x2cd4000838d09a2 0x1dcc1a98633091e 0x139c093442f8566 0x4fc05c808d08da) (w 0xacc3b98353085e 0x241c3b84127897a 0x49c0a280d701a2 0x1db4150848f097a)))) (q (q (q (w 0x764061805b0422 0x176a068c7870eca 0x2c5206bc4c51142 0x22c22483b70936) (w 0x1d0a045c4690812 0x12e455f40d781ae 0x34406b805a824f 0x76617885b481af)) (q (w 0x762108c9ef0a1d 0xb6c12c82110aae 0x22c7a4872d03b3 0x60c2a485a515b6) (w 0x24c2108c7750972 0x2e941588f69141e 0x3e2430f42598526 0x102658587ac8543))) (q (q (w 0x37bc006818104b1 0x1dd41088409020a 0x41623484b90bda 0x22c39381d911a1) (w 0xa82045c1830a92 0x23443b787270ab2 0x2cf20ecc4690972 0x1dc43b785590a3a)) (q (w 0x1dd404581d905be 0x16c25c80d7020a 0x1d9406180d1112a 0x22c18687728117) (w 0x4a2045c0d100b6 0x8642b940c382a6 0x15243af850f075a 0x22c3c340d18306))))))) (q (q (q (q (q (q (w 0x24d41a383f08117 0x22e045876881af 0x416236808d117d 0x43b5805b0116) (w 0x84620183bc83b3 0x1b4212cc64f190a 0x157c30f41d983b2 0x9e442b42a1891e)) (q (w 0x21f45618da8861b 0xaa479380d10bce 0x152418089ef10f6 0x16c12c83ad8306) (w 0xc0a02dc08b03b2 0xc3439c43f18bda 0x1dd42478c0301e6 0x7643b983e50602))) (q (q (w 0x16c1f8876d0116 0x76425f808b03b2 0x16e3b487870116 0x5641a18261124d) (w 0x7660ec87688687 0xc04329827b0679 0x16e045805b03b2 0x1dbc2ad848d11d9)) (q (w 0x14f4045c7730ece 0x10c0f141d98eda 0x2384043896502c6 0x37945508cd71a02) (w 0x1dd43b3860107e6 0xe0c11d43f19402 0x10e021852f0a66 0x2a6a11dc3f10ec9)))) (q (q (q (w 0x16d4680855704c6 0x2ebc1f98de51542 0x8fc50087750ece 0x13c443a823b0eca) (w 0x1d0c02d81d90ec6 0x3643b6808b0ee6 0x6c4720408b8f0e 0x22c02d874303b3)) (q (w 0x23bc2f384548117 0x1c844d584f1175e 0x22a11dc1b10a7a 0xef2045c78701b2) (w 0x2f0c061426399a2 0x22c368846b142e 0xfc638687748187 0x100e59c842d1269))) (q (q (w 0x33e418981fb164d 0x54c2458cbd0a2a 0x1d440b180db01ae 0x1dd406c8ad905ca) (w 0x17ac27a853d0fc2 0x23f447f800100b6 0xfc206bc0c30116 0x1fb406b87e90b8a)) (q (w 0x35e00080c311fe 0x14f43908cd90f01 0x16c0fdc1b109e2 0x18c40a98d648627) (w 0x362c06c8f510ea2 0x1c343ba864d134e 0x23fc3f683130fd2 0x22c00080d70186))))) (q (q (q (q (w 0x11b450a408b80b6 0x3643a180c386f2 0x1e1c02d808b01af 0x109c621800c8117) (w 0xde43c189fb1bbe 0x1db2189c4691326 0x288c2a087751402 0x25aa1f8c05b0116)) (q (w 0x1dd2204c1b1104e 0x10b62c485eb105e 0x1de449a442f80b6 0x112630787ab1236) (w 0x1f343f9834f0805 0xb941438ad9044e 0x11242048742844f 0xfc421782e5044e))) (q (q (w 0x16c04585410b12 0x22a113c76501b2 0x18f21f8c05b085a 0x15042368937179a) (w 0x178c1bc8589194e 0x3b3c3cb440396be 0x89c20183f105ca 0x100c426805b0116)) (q (w 0x89e02d808b044e 0x15040d8882719dd 0x3b3c3b643f18b12 0x23fc045842f05ca) (w 0x21d41de4227844e 0x194425c8c5d0bba 0x17743204409986e 0x1e1a216c1b10a5e)))) (q (q (q (w 0x22c2a082270812 0xc1c16c408b80b6 0x1dd42f5864f1e6e 0x1d8c4d885e10532) (w 0x1d52113c08b00b6 0x3643a68759069a 0x5f40f042d98a7a 0x209c2cb88ef04da)) (q (w 0x375c2f2800d05b2 0x26c450482c31c82 0x22c02d87630362 0x3e3a113c76d044e) (w 0xb66327844b1bca 0x12ac6f18ad717f9 0x17ac5fd8acf0aee 0x22c02d8f370c9e))) (q (q (w 0xc1e3b387730eea 0x17dc7e1822509b5 0xb4416d844311c2 0x36dc2558209050e) (w 0x123c1f984d5027e 0x1dcc045805b0bd6 0x1db43b38307044e 0x26c42f28890844f)) (q (w 0x16c06b822685a3 0x1243c040d78f0e 0x17940d882bd05a2 0x1a9c1de42279362) (w 0xb462c486531bd6 0x133c2fb84ab1875 0x155c3ba848f0c2e 0x2d242de8d2f07ce)))))) (q (q (q (q (q (w 0x194c2c485410eda 0x22c02d80d704f6 0xbb632a82ec81af 0xc1e4d885e1132d) (w 0x1d0a189c5430625 0x35c3c380d905da 0x3a5c006408b8116 0x20b414a817b03ae)) (q (w 0x3f0472f8b57150e 0x165c70840d7861e 0xa540bd800d03f2 0x397c5ab8a87105a) (w 0x75e2f5830f1f82 0xa4c1a6c1b119dd 0x155c1a3881a885f 0x13c40c1850f0a22))) (q (q (w 0x2c7c3258b448893 0x19ec76581f88897 0x11562788c130306 0x16c04580d70ee9) (w 0x22c02d877503ae 0x1e4042800c81af 0x112629e844883af 0x1ffa0eec48f03b9)) (q (w 0x12f60ee87d31226 0x30c2798b0b0ea9 0x22c02d8449097a 0x1a9436744bd891e) (w 0x38ec71c84bf85d6 0x255427c861f0bf6 0x1efc5788bad0ab2 0x123c25e87c30892)))) (q (q (q (w 0x1db406b808b00b6 0x16242258774897b 0x123c22488d28897 0x112420187428893) (w 0x22c3b2844b09e6 0x79a201c05b097a 0x9962a08265035a 0x100e3c384030ed9)) (q (w 0x13c40dc852d0f55 0x100c0c1883e8893 0x3cf43ba444b8116 0x1346327898c897b) (w 0x134432344db9002 0x12f424584db14ee 0x100c225877d0602 0x2f6c158444b8116))) (q (q (w 0x13c429e81830a1e 0x2eac07987d289a3 0x112c24784d10ede 0x3ce02d808b0806) (w 0x100c02d82d90759 0x122c25e43ad8116 0x1cfc180830c8897 0xeb42258c030606)) (q (w 0x16c04585eb07ca 0xc0e20180f30ee6 0x13c40688c591b51 0x183c0ee83790a86) (w 0x22c07987730606 0x150416840d180b6 0x3cc068876c81e7 0x3463c3805b0806))))) (w 0x15cc1ae80210431 0x14f40c1850f0a22 0x34444a831309e2 0xeec05b0116))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,712789),(1,30830006724629745713348627),(2,220453289377796),(8,1842016232959148050),(10,255041945181172799619350069264),(14,66498889919009148279898245),(15,7932924201697455186054),(19,990910679572586548),(25,8412152194057900466201),(26,328784215422476295),(30,70124560519167615516966952),(33,74357498236005668642996367),(34,8892371100947820437639),(37,1148550411634647175),(38,64987179143083960426365063),(40,144128933447737351),(41,508946894765039623),(42,1139494275454263349),(44,900789752046477365),(45,140203169316904),(46,1139520662726672456),(52,16980287575),(53,21761550277852453192908804),(56,79723788034088),(57,132506520821961),(58,84121834545192),(60,110510113611816),(62,79723788017704),(63,125908377215129),(64,84121834528808),(66,110510113595432),(67,84122371432488),(69,1148534458916708392),(70,110511187370024),(71,7379346223155702169641),(72,100609676443681),(73,77078097870500594793889958),(75,869289846107152517),(78,139103321989175),(80,539804728687429599709489143940),(81,68727664861285),(82,77077544360071099111907368),(86,1157565304919687264),(87,628947897750361596845895303334),(88,2555893129225812757668107198496809),(90,2555893129226071174218574008254505),(91,515045322516465967765447049350),(92,123155503390753),(97,1148544913002537113),(98,378348000042336260),(99,8265109719557211693089),(100,824226905892225049),(101,100067571884085),(102,118209782169747),(104,1148541064509562920),(107,9408807868068310720552),(112,1157494381789184064),(121,9408924972110090608680),(122,3172948079714691497988),(123,688378080897443154994013593618),(130,968384433756512296),(133,139102583701558),(140,7859002109165579575348),(142,569517405213601089508321861672),(147,77077323008161508479934516),(150,123709488177236),(155,8523849788),(160,79169199546393),(165,1040449723703918632),(176,118209781989428),(185,77380660758732454326886425),(189,95118829191208),(190,95118829854760),(191,1085493414545752104),(192,90718635196456),(193,125905154768936),(194,1040457422299242536),(195,125905692565556),(196,8449626707038510841989),(197,125905155432500),(198,37783101291039164658663484),(199,1026915284114505769),(200,378315564046663684),(206,563012082607030324),(210,8892344075504248758432),(211,10847144912193109417993),(212,100617059360808),(213,96218475716648),(214,127005338427432),(215,594280739471100727415955423272),(216,127005875298344),(217,127004801294376),(219,4990069519723467428909853051076740),(220,127008962437172),(221,819750800901324841),(222,1035923583015108649),(223,1035927981531652233),(224,103366038814757),(228,2398324451752210907140),(233,12953264180),(234,508963388110790697),(235,110510717607976),(236,1040449723704746024),(237,16845865012),(238,77077876469030516867899432),(239,792724804889280552),(240,1044931881714614312),(241,8560081975006121230376),(242,1044926384022028328),(243,1044931881714384936),(244,1044931881580167208),(247,174830805057590),(248,77077507516122547593936948),(253,77077544427636639535652904),(257,279807697290302658488111005712),(258,55529901105197),(260,62128917127173),(262,106115489857585),(263,8892235973167118614568),(264,140754602877134),(266,38084963779533401053650969),(270,140203907621071),(271,97865460777000),(272,62127776178221),(273,3726571094802340061209),(275,77077581330131986209497128),(278,572010484829167641),(280,139103322169428),(281,62871743399174749788635270),(282,779210706599944244),(285,77078356093391329354506280),(289,1783457341564592145),(292,980482665629869768148489871384),(294,77077913362491722225729560),(296,279805582297312136092923109401),(300,140204712845505),(302,152460957053539787164830354272960368492548),(304,106114751782952),(305,1148536666665369750),(306,1085494515534463016),(308,1139543212245393585),(309,4685936913316292403225),(310,106114751766568),(311,97318390079528),(312,8892375573758436868136),(315,132503634845841),(316,106114751537192),(317,132504104607784),(318,5608247083309310836769),(320,132506520821832),(321,9408947495056700874935),(328,131399223582800),(329,12282388532),(330,12550823988),(331,12013690932),(334,1080973871396167761),(335,117659958190103),(336,563012082338537532),(337,14295916750),(340,103366039732276),(341,12617924660),(342,11946721332),(343,103365100068916),(344,12617809972),(346,255041944922882353790665940996),(349,8191322751510859112615),(350,12282282134),(353,118209782268051),(354,17114587351),(355,9076622340863510519943),(357,12064612022053197168684),(358,2843689418449362105941772677610633399900733473),(359,378322711275036678),(361,631418941572175005576693555252),(362,118211795779737),(363,77380587588826833404625089),(364,1148557008704299201),(374,1148541614467588249),(375,1148550411634647206),(376,8389304401),(377,64383048090002044171821092),(379,1080995317645107374),(380,1139527817807642820),(381,139100906020916),(382,224853684854790),(383,106115557072948),(384,12953559092),(387,77077544409622790312222760),(389,12684992564),(390,106115489734696),(391,16980090932),(392,77380661330763833635692744),(393,9408879932815282085928),(401,4685981958108659130390),(402,4648867768840420180012),(403,2535516621670294603472449420132377),(405,62129655521328),(406,4899520520),(408,2555893129225886634724641659658294),(410,5192928282311991996142401607966753),(417,140752589430824),(422,127005875388456),(425,132506789158952),(437,463918594066161671),(442,572025878662881333),(446,8781695141206379520040),(450,4706091024657542326584348436168744),(452,77077507516134644235378822),(453,8523364151435908800665),(455,3136239256745925615622),(461,9408852905719624179910),(464,4169459592355054501933),(465,9408825884121792848022),(467,314470622262866765796719558672),(469,391835709717291015),(471,574473397201542205999301558324),(473,508967238280945737),(479,1753300),(484,68725651316796),(486,490927547849539630),(490,628946084029577262529404018841),(491,20771479561851480124220328282301956120),(497,1787969185918369801),(498,12952436760),(504,1148550411634270248),(509,9408924972111030132919),(511,8302034750498168823961),(516,9408924972660920426711),(517,436895897998401561),(518,4686035973815725793288),(520,40136872099845),(523,9408924968811891384480),(524,34155917976800759493763125),(525,2555893129226071178730420241285161),(526,1751947539684941842),(529,77078245480417101779542096),(532,120408805392531),(534,633902378211985201893505163304),(535,127005874356264),(536,123708548259880),(539,77078245340805513331056720),(541,138003206545604),(545,563017030140862524),(546,463918595274096659),(548,40878588658345834333469803795362250777),(553,125908376821832),(554,9076883578784257048616),(556,999917878962077846),(558,628947897159993720095716720790),(559,1013428127551529110),(570,20771215915286340538450540156099559448),(571,563005484933062709),(572,38388006922706997322784814),(576,121508518387858),(577,1035947224730230935),(579,123709353959571),(588,1139534415010627648),(590,9335025397028340965575),(591,9408825884671951413449),(592,7933032307332046069895),(593,139103321989173),(600,12913288358482223480912),(601,9076811514592278274198),(602,77380661308244186030014624),(607,10810080291108946346028),(611,140203706310878),(614,360328106927726617),(617,347127895643022906399302776759539682943029),(619,495452589698629687),(622,37783433377474536092131401),(623,752156666665238569),(624,9408879927867479810249),(625,9445881507353623863456),(626,9408924972110761697320),(628,9076811516241478590662),(631,213861857525859),(635,4575080794195117850668),(638,4685936913317500477465),(641,999917328065290387),(642,140204713058519),(643,119860794826897),(644,9445881507353758081184),(649,563003285440045109),(655,77077212179042539022336070),(658,6912786479),(660,1040449723704950919),(661,631424986422665533904655802518),(662,609138438975003871652071530521),(664,1071984270166769830),(666,1026939476592099475),(670,128108608659496),(672,132506789404712),(673,128108608430120),(675,132506789388328),(676,128108474212392),(677,17181450385),(679,554003234219024457),(680,139105067008213),(681,1080992019110232105),(682,1080992018976014377),(689,436884902009708561),(694,1148557009375387831),(698,77078319244940828349309135),(702,9482639881464035418294),(703,4612122914324849532960),(704,1153061709118578919),(705,51682885181459),(709,8892375605649576943782),(712,1148557009375371447),(713,1148557008100319425),(717,9408807857626909409320),(718,972894631326457989),(719,631423777828923345247294308524),(720,110511187443849),(723,8301994206005082398760),(725,140200283398310),(728,4169450593401734242312),(731,72845824385085578860331144),(732,636374026570292702559656329352),(733,69521425950597087592112275),(737,633902378027490730761478856880),(738,2072790),(746,633902377325933420680554405929),(747,100065759912069),(767,459406749175447591),(770,314463066513378650913555816466),(773,9076816018191838306482),(774,1080969473349263401),(776,9408924972660919164967),(777,68727060521013),(778,140203907621079),(782,563009333223661605),(785,30225543832836829366861830),(786,4990042282926429514364092131991689),(787,623994323614014656020375576624),(788,139100905013300),(789,9445872513899807907892),(790,14227513369),(794,4169428084752130842656),(795,9076883578784258318534),(796,66496602365098776058110005),(799,140204712927284),(802,140754603065566),(811,1139534415213011097),(813,972878135564640403),(816,16980386005),(819,213856219611140),(820,70126220757660545743331415),(821,216055242866692),(822,218254266122244),(823,8855464086055177527368),(824,213858904293420),(825,222652312633348),(826,16980287540),(827,72846230222470646263251077),(828,959351393092788276),(829,9076883578784056729640),(830,572025880340996199),(831,3252489),(832,8485894127209840713753),(833,391853304319385607),(834,436899746289295377),(836,5111702070971618313985932745736246),(837,3252501),(838,218256615088134),(839,3318037),(840,77077913371533560258298049),(841,3252503),(842,328798509677707281),(843,9408924967159872192564),(847,3318049),(849,118781573913544846685339688),(850,3252517),(852,17531453724441157293981700),(853,4575080794195117875246),(855,3252519),(856,3285287),(857,8191291231262276173935),(858,1787976884513071108),(859,216057927548972),(860,1787976336703905810),(861,217707194990636),(862,1801487135586017298),(863,222105241501740),(864,224854020571180),(867,4612104866388080902148),(868,218259904036963),(869,495452588557656105),(870,932347388990988431),(872,10201243701),(873,222105711337516),(878,216195324652478471),(879,127005875339414),(881,3252551),(882,4685981960860659458085),(883,3318087),(885,224307217989731),(886,1480759518735630159382039777918980),(887,631422266376505425373113540633),(889,124801348304932),(890,8191336272207493537942),(892,9335178533710396661980),(893,3318111),(894,97864924012605),(895,15100813376),(896,10805780496),(897,88859811125186252303917062),(898,4612172462716843630633),(899,9408924967160811806772),(900,1751930493294796804),(901,69218973125751846554542140),(904,8523364153085175996551),(905,454900949786730537),(907,140202833862874),(908,8892371098750474723463),(909,51682885427219),(910,563012083211083824),(911,972878135094739076),(913,314467601055266492132563820548),(917,3468379745206075965444),(921,563012082607071280),(923,7969952822020266737724),(928,37781071932996831668412441),(930,8523364150336397279385),(931,1819524076835102773),(944,66801010715975157009154181),(957,1148536114761637940),(959,66498890031621680965820552),(962,1139534415145738326),(963,1753173),(964,463918595274252313),(965,4868310679546705728334973842890806),(966,9445881518899704086700),(967,38386973832958182785490948),(968,1153060608197492910),(969,4685981958111276490793),(970,4990022472863264430258459691393032),(971,1008889885857849397),(972,563012082607030340),(973,72846488364282292471103628),(974,1139528366354497600),(975,563000534983155748),(976,572025879736934480),(1032,463922444504809545),(1033,135252212367412),(1034,9445881507354093748369),(1035,140202833797244),(1036,1148548761023864902),(1037,563009333223923780),(1038,77077212323192368895565956),(1039,463909248217432086),(1040,463922444504735766),(1041,1148550411634647238),(1042,15100813328),(1044,2072663),(1045,633902377916778744420364763286),(1046,15235252276),(1048,51682885394454),(1049,139103322153046),(1052,69827377725500),(1053,9408979023553701355727),(1054,38085295852459621597265964),(1055,12953354292),(1056,255033179288258360753170481156),(1057,1107986123915943988),(1058,972895729965523097),(1059,1144053406526062688),(1060,508963389318815791),(1061,9408852904619844051097),(1063,977365238222061640),(1064,215419098289421144135301373970),(1065,8006751703236677795904),(1066,1040457422434017446),(1068,1139534415212847257),(1069,1035858154086539272),(1070,38386973832958183658029081),(1071,1062975420302393508),(1072,1085497268072390852),(1073,138544975421525),(1075,3763523147338711506950),(1077,968361891083649156),(1078,10805780544),(1079,16577429556),(1080,123153826160727),(1081,30239724216356),(1083,9445872508951536042172),(1084,65289853135174709530763305),(1085,12617670708),(1087,8523364146484884848772),(1088,8892375584755567099944),(1089,140200014921878),(1090,508960090515578897),(1091,508960089911664648),(1092,17593863946245),(1093,14610384306913283522592),(1094,139102718173394),(1095,100617327526020),(1097,8412399913481976782872),(1098,140204712927447),(1099,76473413590753348012212412),(1100,563012081197359145),(1101,7084238830028674629696),(1102,56631627382820),(1103,65289853135170858824146985),(1104,10805780576),(1105,391858250309730311),(1106,508967237542486033),(1107,11007057972),(1108,110511187370000),(1109,8523364146486898270248),(1110,562979093835259945),(1111,1148518522240155798),(1112,1107986124788383795),(1113,1148557008301629628),(1115,118757523980311),(1116,140200014717075),(1117,141303418986622),(1118,1044961021926613044),(1119,118760209064072),(1120,118207768879236),(1122,100615582834820),(1123,1148550409083887656),(1124,140200013889559),(1125,9445872508949119574056),(1126,567044850160771231534715207733),(1127,127005875159080),(1128,508942496047505425),(1130,2535578529552997117917126090424328),(1131,252556090025577527100190015492),(1132,2140029502323630850052),(1133,9298240004618901536964),(1135,117112082825309),(1136,32989040255012),(1137,1153054008711315496),(1138,118209782161460),(1139,16980091054),(1140,1139532766281162899),(1141,567514579836780588),(1143,77077544414123640489361580),(1144,454892702644117542),(1145,8892199935569643872264),(1146,69827377856604),(1148,8855464076159572877366),(1149,508960090381426720),(1150,117661972742198),(1151,117661972824128),(1152,633902378396466153429483135184),(1153,140204578291884),(1154,562985691106377760),(1156,4612194960922965811241),(1158,4612172462717045055541),(1159,83015275585544),(1160,1031386441974095889),(1162,62129789771873),(1163,328801260268757017),(1164,4649079462212430839852),(1166,8389607493),(1168,77380587593332082769060007),(1169,508960089106333704),(1170,4169401049959085973529),(1172,131407545245776),(1173,508960089106333764),(1174,139103254085719),(1176,12685000756),(1177,68725651431484),(1180,463926289976598566),(1181,11946795060),(1182,69827377766487),(1183,328798508603850769),(1184,4169401049959085973511),(1185,1764750396223819852622602906574866),(1186,122606351818844),(1187,328793011515498503),(1188,70126146939162904421793832),(1190,30240126844950),(1191,118761551708253),(1192,47832446869511),(1193,8560320698775009263749),(1195,1139543212379906212),(1196,4612140932571314167849),(1197,8892267487368991350926),(1198,572025880340865111),(1199,3726571094801937383449),(1200,9445872508950462136513),(1201,7933005275835657166888),(1203,936832844864536709),(1204,999917329071923353),(1206,563017031214342189),(1208,391843407506776071),(1209,2069021205924277774537687931355140),(1210,6241722438),(1211,65289853135170858488602665),(1212,118761685950660),(1213,9445818460256972906672),(1214,10847144930335655264275),(1215,328789163828887577),(1216,495452589698629654),(1218,4612194985665198825513),(1219,7969952775290217078844),(1220,77077544396111990758776982),(1221,77077544414117043620905126),(1222,140754468692161),(1223,8523409190731657134287),(1224,495452588758982663),(1225,1040455223679312073),(1226,972895730301067411),(1228,132503634845736),(1229,53332622385175),(1230,12953559214),(1231,4612172460519162650677),(1232,72845750562080487002808360),(1233,1107994922022486151),(1234,563017030409134125),(1236,1035942826683719814),(1237,9408884439714383716527),(1238,1013427027100229785),(1239,140753663172768),(1240,1148544910854864936),(1241,77380661380305078804144288),(1242,77380144799408473029222553),(1243,1013416031312281672),(1244,3800475183379724541977),(1245,972888031169290373),(1246,563017031214735420),(1247,9076870067981147463751),(1248,8523219990610918957096),(1249,563012082606833700),(1250,66498853138067005710278681),(1251,8707894648066151055524),(1252,563003285909766176),(1253,69827377897564),(1254,391858251249393671),(1255,126457260597391),(1256,127005875388591),(1257,68727060734025),(1259,684615318920396824),(1260,4990022472863264961743147158880390),(1261,121504558719036),(1262,572025880340602933),(1263,1148541614467752086),(1264,572025879736623157),(1265,9445881522745175892020),(1266,463922444504735782),(1267,9335137994714264141876),(1268,38085775512841533916618798),(1269,463918595878494230),(1270,9076843046387410083975),(1272,123709353918617),(1273,9445746396066402181280),(1275,65289853135177458309832745),(1276,15101255893),(1278,8892371099301170454694),(1279,8892371100950437871782),(1280,70126146709437536547643445),(1281,1153054008711315508),(1282,508966136420106257),(1283,4686035995257477693486),(1284,118209782013992),(1285,495452589698654246),(1286,125906027847732),(1289,9408812373322373718169),(1291,1148541614467260563),(1292,69827377897575),(1293,141304224686144),(1294,572019281996062765),(1295,4612194980716322824244),(1296,9408979012556504358964),(1298,1044962114592628775),(1299,990895283188793477),(1300,56631627399206),(1302,1148555358832877679),(1303,628947897750361596845895565510),(1304,1148550411634352305),(1305,631424986090592553798444965929),(1306,9298239956233342033961),(1307,4612194980715517452305),(1308,8855337954475728314409),(1309,572025879736918108),(1310,8855464055267173736489),(1311,272377942098587924780393283628),(1312,1085494519158989007),(1313,563012082606710829),(1314,972894631594369157),(1315,747672308222853157),(1317,972861642218971176),(1318,100615582703656),(1319,571993588077164205907767263272),(1320,1031443076353794181),(1321,76775054691295452928295118),(1322,67625804152854),(1323,42373807874517274248873136167945683078),(1325,76473782543651419266187424),(1326,4612172462718655832137),(1327,824242854582960260),(1328,8523301091694068432936),(1329,9408924968811891458255),(1330,117112149426308),(1331,454896551270432809),(1332,216057591832582),(1333,4612194980714644938793),(1334,4169401060404647960601),(1335,1031442526463271045),(1336,563009333827960868),(1337,508960089106317320),(1338,68727060832288),(1340,549493036447866899),(1341,31131979875570177766735876),(1342,1148557009375445175),(1343,77380661434351572800413889),(1344,106115355779217),(1345,9408839394920943370390),(1346,1787959290313760772),(1347,103363018915880),(1348,6913040431),(1349,563012082607079492),(1351,3173083187703512612868),(1352,567485442510143532),(1353,14905478150204336472081),(1354,572018182081609760),(1355,105559626096665),(1356,508942496047636512),(1358,9408947495606255362220),(1359,68725986893856),(1360,53332018798624),(1361,62128917225504),(1362,69823399006939383589814312),(1363,4169459609948582846505),(1365,7637744768020833730696),(1366,74357719596934553157623974),(1367,7637821338010592051336),(1368,7969952816524184420392),(1369,14430150752),(1370,4575067281746565644332),(1371,139102651064521),(1372,12617965620),(1373,12953509940),(1374,69827377569862),(1376,463924642386993193),(1378,123153624596567),(1380,38385424153325907069779974),(1381,7674750854956036792453),(1382,4169428067157797052452),(1384,1148518521837371432),(1385,12953329680),(1386,1153027620096835617),(1388,562985691240636452),(1389,125906362728488),(1390,2398315446753523138568),(1391,328785314934104086),(1392,4612194980714175127593),(1393,572025879736918076),(1394,563017031214506054),(1395,37782916774043436552929324),(1397,70126220951342823417462991),(1398,563012082338537504),(1399,567488741313462316),(1401,567488741514788908),(1402,1026889442101305392),(1403,3800358072196287201305),(1404,120960709206217),(1405,125357748953229),(1406,68916889244808477935108256),(1407,116004651442244),(1408,68725651243067),(1409,247606143699950350403966803974),(1410,1148555359906676951),(1411,1076479072627450006),(1412,72846304000439192561197189),(1413,8389435477),(1414,8523395679932775022793),(1415,77077913371533559049035784),(1416,4990022472863264430258460295430169),(1417,33852284393686771224117264),(1418,119861197480135),(1419,118209782145156),(1420,378330957209452548),(1421,1040453574143418569),(1422,9408924972109151125670),(1424,9408911456361258533036),(1425,1040457421293019176),(1426,1148557009375445207),(1427,30225543814817483055210500),(1428,6752071343057886674985),(1429,8892235973168259457064),(1430,360328107062009881),(1431,55530706509832),(1432,56631425687559),(1433,68725651152941),(1434,68725651284027),(1435,8389435473),(1436,563009333827764284),(1437,563005485268828192),(1438,59380540940324),(1439,6778757156),(1440,70126220946838673564442760),(1441,18610672678221916912980718385530798089),(1442,1153061708313059534),(1443,562985690569449504),(1445,59380540940356),(1446,572025878663061551),(1447,8412688192242478899332),(1448,8302007727800624390277),(1449,869289846576922764),(1450,3800358077694784905233),(1452,1013428677710069966),(1453,1148550411634589889),(1454,1071983720276877513),(1456,9445818456958974992544),(1457,59927746158624),(1458,631418941572179510276503748808),(1459,120960709206212),(1460,131945757810729),(1461,378330957544996868),(1462,108312969494662),(1463,9445872508951535780027),(1464,436889300592959505),(1465,247720521641435143),(1466,2751774725),(1467,77078319285472674971369664),(1468,1040449725718405270),(1469,68726389776457),(1470,972895723387936791),(1471,3221561349),(1472,11946803252),(1473,9408924951217557602464),(1474,1153054008711544977),(1475,140754603008225),(1476,9408920468511134326967),(1478,463926291520200745),(1479,77380329338894157630308392),(1480,609133602681357536392912240786),(1481,309503447969474753250602401796),(1482,1085494519158644776),(1483,39881687938962874232937166036769054800),(1484,30829748465705265861550086),(1485,563012082606932016),(1487,77078245480472634164043910),(1488,68725986557969),(1489,436900845800595473),(1490,16845668404),(1491,9076798001593969074199),(1497,8523395679382079217814),(1500,70126110225840185393356998),(1501,8191327264457543311495),(1502,8523395679932774531204),(1503,108314512900148),(1504,311994743918371024513783767058),(1505,84122438541352),(1506,37782658352987170354176022),(1507,463924641380319239),(1508,2089231806845254059076751080964100),(1509,125909182619849),(1511,631423777164367615204283351078),(1515,8302034749398523125920),(1516,14698610901),(1519,7969898751338826875026),(1521,15101239449),(1524,68725986992160),(1525,7674777889197714972805),(1526,65289632116567778698338437),(1527,4612194980715181908021),(1531,8191327264458147291289),(1532,571990691472113708),(1534,508960090515644448),(1536,508966138030718993),(1537,508960090381033489),(1538,972878135564640401),(1539,463918595744276548),(1540,118757994471559),(1541,8117526774614506651700),(1542,76776087812551869449257115),(1544,69822587372734632724447377),(1545,1085494519158644788),(1547,508960090515800137),(1549,116004785676310),(1551,140204712829121),(1553,9076798001594171441305),(1554,77077913371533560258347208),(1555,12282265652),(1556,1153027620096917649),(1557,118478493705750165850341382),(1559,1031448024424554697),(1560,123709823836373),(1561,508946894630887441),(1563,1148550411634614491),(1567,9224480049372071608498),(1568,4612194980714980483113),(1573,990895282383364229),(1574,123709756711065),(1577,1013427024415604872),(1578,140754468642868),(1579,9076883578784056991945),(1581,10805321822),(1582,9445881521099398504670),(1583,132506252427473),(1584,1153061707843379407),(1586,8523368657784918974599),(1589,563012082741321796),(1593,1139548160517644476),(1594,84122706640905),(1595,574468863618817452035002777672),(1596,9076770979996205965462),(1598,9408879927867479834831),(1599,9076798002144061571207),(1600,8302007728900203028615),(1601,9335137996365948010660),(1603,12027736550504988745796),(1604,436889297707253777),(1606,139102651064473),(1610,72845455346594921403482248),(1611,1031448024491663561),(1612,120960776315027),(1613,138554573168781),(1616,972865490711134217),(1620,508967235931873297),(1621,138554573168829),(1622,9076798003793396162695),(1623,508967236401635369),(1624,562985691106394148),(1625,1040449724912705683),(1626,5608377720136916172824),(1627,140754468692020),(1629,2597141),(1632,1049465172316979241),(1633,70126220906302428560302216),(1635,968384431541919879),(1638,8523395679932775022742),(1639,120960709206169),(1640,1148538315999994006),(1642,1031445275377049733),(1646,91816133935174),(1647,8302034751048126169233),(1648,563017027187785773),(1651,423386197419933718),(1652,19647073935790005314174980),(1658,589329584920792348176835461254),(1661,88859848212345678522023942),(1662,1126021967398944915),(1663,1148548761762848934),(1664,79171347292193),(1666,7933050311282242281606),(1667,563003285440069692),(1668,123709689569481),(1669,9335133486711153532953),(1670,8389607484),(1671,14832804046),(1672,959377232287178888),(1674,8523409190181364228249),(1675,25389656068923175989297158),(1677,563000534513369133),(1679,391858251249369095),(1680,125906363392052),(1681,9408852905718818726041),(1682,563012082607030308),(1685,123708011634812),(1686,125908511531209),(1688,9335178463332792803345),(1689,1139543211641413806),(1690,140754602025055),(1691,9261373532570748764310),(1693,70126147164364874680680500),(1695,8560329705974398378119),(1696,132506252222624),(1699,563009333223759925),(1700,563012082606768164),(1701,1139543211641413792),(1702,138003474981060),(1706,436884902009765913),(1708,139103322169557),(1709,59928753020936),(1710,123709555384530),(1712,132507191951535),(1715,88512363937800),(1716,140753663172761),(1717,1026877343580725289),(1718,3154452488),(1720,463893304023654407),(1721,9408979023553500029150),(1722,463901001746030614),(1724,47833453633555),(1725,463918595274121235),(1726,77078282337941882249027756),(1727,572025875844210733),(1728,454896551404675113),(1732,9408852906269715611783),(1734,77077913344508114606137545),(1735,139103657705574),(1736,1085491219550249153),(1738,68010194893611054184792209),(1739,8117526774615044055237),(1740,1148538315932745878),(1741,47832447107091),(1744,1765446242194079790),(1746,423386197419933721),(1749,7969898751338826875013),(1751,213859374129196),(1753,123709353959557),(1754,463909248217456662),(1755,4612194978517903646793),(1757,288262265613172780),(1758,8412706206641659904132),(1759,8154307659574887465100),(1760,347129557624270270462336029041352206762118),(1762,999917878961578119),(1763,562985691106353184),(1764,123709689569425),(1765,124809335447748),(1766,6510329888),(1767,30829305680793252013326340),(1768,1144037465621504206),(1769,9298240004069145616585),(1772,7121235933955758202972),(1774,12885942327),(1776,574474001996506921287833665669),(1777,508967237542551600),(1778,16980353230),(1780,88255274414892394825711620),(1782,495452587550908438),(1783,999917878961954963),(1786,8191327264454791602311),(1789,68727664902241),(1791,631425591254415637752457429094),(1792,70125999554385140943749255),(1793,7933005263191407771793),(1796,990909029500002437),(1797,963883583378350217),(1799,454892702644117512),(1801,3800484190580187258921),(1803,463901001410486280),(1805,216198623388704785),(1806,1153061708514517219),(1807,887249263464357913),(1808,8523395679932774555780),(1809,589329282504676333603024257111),(1812,139652204838999),(1813,67076786372627),(1814,1819489987679658030),(1816,139101174472756),(1817,7969961814378463568008),(1819,68726255329288),(1822,30225285519868054475153412),(1824,118209782268057),(1825,328789163828871193),(1828,1035941177416278183),(1831,4612194981816908029993),(1832,69827377856572),(1833,38387564173822132165812249),(1834,572010485164728400),(1835,4685981954812607651913),(1838,255033179546553315131432206361),(1839,16979746868),(1840,6752080344761731047497),(1841,68723436593188),(1842,378340305340129286),(1844,68726725025851),(1845,53331213156360),(1846,454917444944338976),(1847,68727664902229),(1848,360328106927792153),(1849,1148550411634614478),(1850,26391433519112),(1851,77077876509571710413684928),(1853,1153060609606721729),(1854,68726724976693),(1855,436889300727177233),(1856,4612194981816908292169),(1857,62129789599789),(1858,14295203927),(1859,391843405828792327),(1860,30829748429675369062522886),(1861,97314363261008),(1863,68727060938849),(1864,222109872169004),(1865,4685936895723972141081),(1868,3099287214106366590982),(1869,9298240007367076315296),(1870,8154032899861215109193),(1871,106114684551229),(1873,567488741514772519),(1874,62127776063529),(1875,9408947487359112798260),(1876,56630687752199),(1877,6913015855),(1882,12027736542807803166761),(1883,38083524775852071021019158),(1884,28412966872745219692101636),(1885,4612194980715181809705),(1888,12953329760),(1889,7584202800),(1890,1153027620096704561),(1892,68725651234869),(1893,12550701108),(1894,56631627522130),(1895,68725986992188),(1897,15101305038),(1899,140202833862862),(1901,77078245480477026371338320),(1904,139652339761278),(1905,508966138030858257),(1907,9076811512942943649942),(1908,16980295893),(1911,139103255052384),(1913,495452590168531017),(1914,3800421132487614603289),(1915,508966136890007593),(1916,123705863905296),(1918,1842040971433844782),(1920,3726571094802407170065),(1921,51132190195720),(1922,62127776243760),(1923,53331213451272),(1924,98530110949524704778838022),(1925,436889300593090577),(1927,138847336004556071919163742092154506379268),(1928,77380660758732454125559833),(1929,118761551708366),(1930,243207575561093124),(1931,77380661294669605875671081),(1932,131403921875094),(1933,8523409191831235911890),(1934,25841275027464),(1935,423386198628032519),(1936,1153061709118423223),(1937,5963711797206095146526713565085700),(1938,4095636587263532916780),(1940,1148557008100139191),(1941,309501634506904309066553769988),(1943,132507192058074),(1945,1148557008099082294),(1946,37782141857665005685907481),(1949,8781695141206782714022),(1954,123709555384467),(1963,8855473044871222468647),(1964,7583957039),(1965,69827377897582),(1966,69826572320815),(1972,1148555359906676919),(1973,16175079617),(1974,1148550411231912081),(1975,1153060609002799278),(1977,138000991568022),(1978,563017031214505992),(1979,508967235126427693),(1980,572025880340996143),(1981,1004423677880828044),(1982,15235211414),(1983,1148536116775346377),(1984,586846450364727971847129333894),(1985,1153060608063275196),(1986,123709488275657),(1987,109414628007944),(1989,139103053717710),(1990,69827310649391),(1992,1736791),(1993,69822218027972258880102425),(1994,76775645023141755612676297),(1996,16577232948),(1997,2089330851418863430236513182613508),(1998,7969898763983680381079),(2001,1040457422299799716),(2002,62127776047141),(2005,14905541230836763238432),(2006,869298093920821393),(2007,4169419075903608659990),(2010,11006279731),(2013,594278926820349147665411408005),(2014,423386197420032007),(2018,631419243840446817494164095028),(2019,68725718343733),(2020,17114816718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23e43d6849314b9 0x774189842f0f4a 0x35c02d80d10116 0xae4071852a83bb) (w 0xa142f085e70326 0xd7401082a903c6 0x14442b982130436 0x13c429e81830a1e)) (q (w 0x287c3b941e380b6 0x866189876f0ece 0xd3c2ac84931035 0x7740f182188437) (w 0x12e4189889501ae 0x1dac068808b00b6 0x20ec1de40d78002 0x78e2f5845483bb))) (q (q (w 0x7740f185750779 0x17ac06b8541186e 0x1da4068808b00b6 0x39b42bb89be80b7) (w 0x1a1a045c91512ea 0x34600b80df1b5e 0x229418a8b631e49 0x29d206bc1471dc6)) (q (w 0xc06841dd828a 0x3904052400382e2 0xd9c02941e38362 0x1abc4be866c80a7) (w 0x1a2c3578f228433 0xb4678c8f68850b 0x220c58282f70575 0x180432442bb857a)))) (q (q (q (w 0xbde12a8de30aee 0xbdc255848d099d 0xbde3b385ed07e6 0xc0e02d876d0ee6) (w 0x1d8a189ccd10de9 0xc0e181846d1426 0x1b4215dc2d10575 0xc0e000876b0606)) (q (w 0x1dd47278a010edd 0x380c680435d8ee2 0x15fc3a1813f018e 0x154c3ba876301b2) (w 0x2a421aec77306ba 0x17ec00087eb1d56 0x1e7c30d81650b8e 0xd743ba848f05ca))) (q (q (w 0x1db4181805b0c66 0x134c54287428607 0x5940b4804f0d76 0x35d45668e17062a) (w 0xc0c19787710632 0x16c17b805b04aa 0xbde3b68773077e 0x38c1b18d370c85)) (q (w 0xd762f68d751e2e 0xbdc3ba855f133d 0xd9c289880a86cf 0x31d43cb42f785ee) (w 0x35d412a80e31c2e 0xc0c17b87f50fee 0xda44a042f780b6 0xd9e17b87648607))))) (q (q (q (q (w 0xd9c00082590ed5 0x36641d280ba875b 0x1d9a1d1ccd10746 0xe9625587751b6e) (w 0x40444185e10575 0xeb41d286d10ec6 0x11b442287628577 0x1dac1b382bb0da2)) (q (w 0xa9443942bb8002 0x123c4568bcf15e6 0xa1c31983a50eea 0x28ca1b3c19b0bda) (w 0x116c22c85df06c6 0x380c39343a58bda 0xe9425584cf07f2 0x11b43ba848f02a2))) (q (q (w 0x1b446ba80e306ce 0x16c1d682f70eca 0x3d21b3c7710576 0x100e6ba83030412) (w 0xa8401b852515e5 0x22b400080db01ea 0x3640698d75050e 0xaec1b387750fd6)) (q (w 0xbdc02d86330002 0x2cc454742a1875a 0x1db415087728577 0x22bc11c81bc8543) (w 0x177c2f389a30c92 0x1d8c69183ff0202 0x16c15084b90bda 0x11ac36841bd8da2)))) (q (q (q (w 0x6f46ba80e3074a 0x6f602d82a10972 0x35d411cc0e30749 0x1e1c0de87708543) (w 0x2bcc12281ca837b 0x378c3b642f79d46 0x6f412a8e770aee 0xb14080898886cf)) (q (w 0xd9a1d6c1bd0ec6 0x2ecc3b3805b065e 0x312c3934367837a 0x165c4528de511ce) (w 0x230473b85770b2a 0x1dd419781bd06ce 0xcd43b643678eda 0xd9c30789050cca))) (q (q (w 0x95419781bd0bd6 0x321b3c2c500b6 0xef467e8d990706 0x1d921ffc3bd0c0e) (w 0xb661b381bd05b2 0x1dd2217c22115e5 0x17ec22142d985b2 0x1b7222ac2e10897)) (q (w 0x253457780f5048a 0x22b406984550d52 0x434220863305b2 0xeb406d8367050e) (w 0x3b2435d42d980b6 0xeb606983678cda 0x1dcc36882d90ed9 0x3454080826285b3)))))) (q (q (q (q (q (w 0x1bb43b3426388d6 0x26ec06983150632 0x1d9412a89091142 0xbb43ba82630ec6) (w 0x22542358e21001e 0xb6425c84c5037a 0x1dac3b986d100b6 0xb34550400f8002)) (q (w 0x1dd40e98767037b 0xa3c0354263801e 0x28cc07180310572 0x4c162819b074a) (w 0x18043b88acd1c2e 0x98c236838d04aa 0x34c43bd8763021a 0x3c3ba860100b6))) (q (q (w 0xc4165836c84c7 0x28a40b688491f36 0x385c0cd816709da 0x9543b8876f159a) (w 0x98e131876c82db 0x6f63ba81d30379 0x98c0de80c30ecd 0x37b2061c76d001e)) (q (w 0x30c3b241bd945a 0x7e2061c00f03a6 0x3243b142639d4e 0x82c55a83190e86) (w 0xb2458285770b5e 0x30c12a80b91532 0x30e300800f00b6 0x95458285771d85)))) (q (q (q (w 0x1dd416280c28597 0x30c12c87648187 0x45470b40c38eea 0x8a40e081ca859b) (w 0x17b419a41c19522 0xcbc3328aa305b3 0xcd616280c30c1e 0x3c25ec1d30ec9)) (q (w 0x16a457344d1866a 0x43c122824f1bda 0x28340b044d3859a 0xcc3b1829309b7) (w 0x1d0c220800f00b6 0x134a279c4d109cf 0x13cc3a18771091e 0x3c02d84d115da))) (q (q (w 0x30a19ac3350186 0xb6425e44d195da 0x183c00781d30cca 0x139c061c4d10186) (w 0x134e061874285b3 0x109c083802b10cd 0x11f41b1845708b2 0xae220838d124a)) (q (w 0x8fc02383a30779 0x165c02185b30376 0x2d7429d85770b2a 0x1c9c015876710aa) (w 0x13c428b805b0bda 0x30c16c82b3027e 0xcc2688143066a 0x3c02d844109a6))))) (q (q (q (q (w 0xaa2015c2c507de 0xac3b64043944e 0x30e12a82cc8057 0xe3a166c5e116ed) (w 0xb665b98a9905ce 0xa541d88b6d0551 0x126c26c8481162a 0x2c1219ac13d026a)) (q (w 0x3b4c24085950c12 0x25425c813d026a 0x177c3038f1a826b 0x264c27083bc871f) (w 0x11ac09387628747 0xe6a093c00f0056 0x36d40de83630bbe 0x12e41d280e30972))) (q (q (w 0x11664e98766874b 0x11f601588950eea 0xd8c64d885f0735 0xd640c5881f0052) (w 0x11043b8816d0336 0x38c3b283a3071a 0x3423e8bdf0106 0x43425c805b1bea)) (q (w 0x22540938a1703a6 0x54c007802b08d6 0x12e418940298056 0x16541bf882a824f) (w 0x11a41d1416d8972 0x1d9c1988a988627 0x18cc3b180910ee2 0xac44a8775001e)))) (q (q (q (w 0x7c43b2433180b6 0xac00783310ec6 0xcd404a872683e3 0x45c16d804f00c2) (w 0x2446f78b171532 0x38c3b287631776 0x11a428481270caa 0x16c007874303e2)) (q (w 0x49e014802b0972 0x1d9c3ba8a1f0edd 0x49c44a87630372 0x2a620f8c00f0056) (w 0xc4c0f843318122 0x1c92093c02b024e 0xd0448886091502 0x1d3474087550c86))) (q (q (w 0x12e42f687570eb6 0x1d0a0f8c65500b6 0x19c70b43358052 0x216a1cdc8070faa) (w 0x16c093825500ce 0x30c3e84481866a 0x9541cd82d90902 0xac44a805b024e)) (q (w 0x25fa061c765066a 0x1dc43b3819b1d8a 0x30c18081f10caa 0x16c0938029001e) (w 0x1dc2061c02b112a 0x49c0618469074a 0xffa061c05b0056 0x49e25c816d1da6))))))) (q (q (q (q (q (q (w 0x95472181630561 0x165c5d28b0482db 0x390c0b1816d1262 0x30c01584b9001e) (w 0xcd43b3805b04aa 0x7c614a860a82db 0x224a0b6c16d0ec9 0xe6e12b8a051222)) (q (w 0x49a004c0090269 0x1c94004c009046a 0x18cc3a68cb50736 0x49e1808655098a) (w 0x2cb42d985551449 0x95c1fb891112fe 0x4d40048726826b 0x49c3b383010caa))) (q (q (w 0x17b40b686550f1a 0x30c02d80290972 0xac189800f0056 0x3243e240098186) (w 0x386c54840298f66 0x2a6416f82e7104a 0xa437f813f0c66 0x3c0ab863f0c1a)) (q (w 0x16c01583350012 0x1f0416c8806801f 0xe94004813f112a 0xac19a847d08d2) (w 0x11a41d1800f00b6 0x240ac802b08fa 0x6f2004c7730056 0x243c3400f8472)))) (q (q (q (w 0x1bac71540098ed2 0x190c36080df0bee 0xc5418c8b7f0d1e 0xa1c484835d0da6) (w 0xa612a85ed1882 0x37a2015c3470e89 0x2dd438481110d42 0x2a044ce833a8187)) (q (w 0x220c2f0829905a2 0xb7447540df82b6 0x4d62d8841a824f 0x24941b2855f1cfa) (w 0x6420b6c3f300ce 0x3bda0dec28712e2 0x1ac1f98c07078e 0x2b3470b8d9b0026))) (q (q (w 0x4e12a819b1d52 0x4c035c1471741 0x13242af86168027 0x369415c8a750b96) (w 0x39c211ac0ed0336 0x2bba11cc3f31e0a 0x187a12bc2b9051a 0xb9c2b08ef70782)) (q (w 0x1aa4257871a851b 0xa3436986fb062a 0x73c4a8867285a3 0xa3436982d11b36) (w 0xcc2146c25516fe 0x1d8a168c90905ce 0x243b587750ada 0x1db428982d98002))))) (q (q (q (q (w 0x1d8c0488be88627 0xc4e3b682d90626 0x171c0b28eab0649 0x72a192c61b0f3e) (w 0xba453d8331854a 0x34c06d8455064a 0x194c6b44325891e 0x1d2219ac7c10eae)) (q (w 0x280a1d1c7a303a6 0x243298707128a 0x1d941fd876e874b 0x8a40d343c18ec6) (w 0x69e0b588f103a2 0x69c06c83c10669 0x1b643588009064a 0x16c319831303de))) (q (q (w 0xe943b241a785b2 0x123c18981a70ec6 0x1dd20d3c76d05b2 0xb6600481ef8a0a) (w 0xb64767833317d1 0x7bc3b542d98f0e 0x3d20f7c0090002 0x34c06d802d01b2)) (q (w 0x22b4354894d039e 0x36c143845501a6 0x72c25f817881eb 0x5e676782c91d46) (w 0x17ec27d887315dd 0x123c30d8d070c3e 0xa3c06082b88627 0xbac65d80dc851f)))) (q (q (q (w 0xc4c1648ea3051e 0x3d40bc84f50066 0x52426a40dd96fe 0x12c207ac39500ca) (w 0xca436d86fb05e2 0x3740f581ed091e 0x69c02d86330882 0x1db43c381ef05b2)) (q (w 0x16e3c380090c2a 0x400486150ed5 0x5e62c78fc881bb 0x69e32986450c86) (w 0x185a16cc2871159 0x2fa2105c61b0416 0xbae02d8ecf066e 0x8945778af30895))) (q (q (w 0x18cc175848f1666 0x16e0f7876d00b6 0x16a0f7cfc916ed 0x1d0202dc76901ba) (w 0xc9a06ec319062a 0x5146aa82418482 0x16c646866485d7 0x119c16283108627)) (q (w 0x308a189c31300b6 0x119c2f682c5093a 0x8463328210864b 0x16c1898f7f064a) (w 0x51421b8bfc8627 0x1e943a483f314da 0x18043d887ab0f46 0xb8c16e8e5c864b)))))) (q (q (q (q (q (w 0x108c26a43278632 0xe561f9860117fa 0xe962f687590172 0x19cc3578a850e05) (w 0x15dc74186d30d76 0xf0618a83190c92 0xe560a285ed0729 0xd8c1c9890f1505)) (q (w 0xffe0318b4287f7 0x19941d283950ee5 0x1d943b687670626 0x1c403e800c872b) (w 0xc4e189874280fb 0xe8436980cf0ce5 0x12ac14386450aee 0x1dd21d0c14517fa))) (q (q (w 0xa4432243a5953e 0x29b41f98bfd0956 0x1dcc1898145072a 0xa463b2876d0ece) (w 0x17b4162849d08ad 0x3dfc1088465083e 0x1d0a108c05b0522 0xc4e02d829192d2)) (q (w 0x34021caca9f0ecd 0x343ba839512ce 0x31fc4e789a901f6 0x17b42338c2308b6) (w 0x2a7a211c05b083e 0x108c3a6875b0172 0x1d943b68211164a 0x112e5928774886f)))) (q (q (q (w 0x11c23044558422 0xfec208447d9c92 0x10ac08b879516d6 0x104602d841f0bda) (w 0x1154240c1450729 0x1cda21bc76d086e 0x107c1728b050bee 0x17b427483db08c6)) (q (w 0xf6c6b9877500b6 0x11562f6805b09d2 0xd1c1ad8c6b0f7d 0x285c0068b050876) (w 0x1f0c3e087c50e96 0xf6c6b98d8908aa 0x13a4231841f16ca 0x63222ac5ed00b6))) (q (q (w 0x285c157875905b6 0x25e40c1835b001a 0x118c6c484390916 0x81c41e418d883e) (w 0x126e6358b4b113a 0x341cb8a170e99 0x126c3b7835b031a 0x2cd44bc83470c66)) (q (w 0x118c6c484390916 0x1dd43b8805b083e 0x3453787be831b 0x1f0c3a58799142e) (w 0x25e42458347031a 0x35cc22a87750872 0x362427483db06c6 0x17b4108846316ca))))) (q (q (q (q (w 0x22fa0c6c05b083e 0x119c40e84558102 0x12c65e188be8937 0x1d0c02d841f0935) (w 0x6a467f418d831a 0x10ea24dcb97133a 0xd1c2f082c10906 0xd8c1ed892b160a)) (q (w 0x9842cf44838bda 0xfc0d744bf84da 0x6ba01fc3871c92 0xfc230847d0076) (w 0x378c20986b288fb 0xec0d7823f04f2 0xe0423080470082 0xee02d841f0bda))) (q (q (w 0x10602d89f90421 0x104023c5930ee9 0x23847d28b02835f 0x1dc44f4842f0342) (w 0x2534114828707e6 0xcbc79987b28423 0xd8c088839c8703 0x107c2f680e308c2)) (q (w 0x844209c3f300b6 0x1040c6832f0c66 0x1dcc0d787630eda 0x195418841af8ece) (w 0x10402d81af08c6 0x8467948774835f 0x1c9c19d807d0935 0x1db41f98c8915a6)))) (q (q (q (w 0x16ec25f8a5701c6 0x28240c6810d0bda 0x2aba24dc041035e 0x1c9c13c807d012a) (w 0x118400680e31912 0x107c2f684830a06 0x104504818d00b6 0x1dcc3b6849b035e)) (q (w 0x6bc50483890ece 0x1dd203ec04100b6 0x1dba0d7c04104b2 0xb6c0b181831a92) (w 0x96614b887b055a 0x12fc01f847d13b1 0xfe02d841f0bda 0x11845d283db1609))) (q (q (w 0xec00681070302 0x107c2f68259007e 0x1f4169818d021a 0x1db40d7805b0082) (w 0x16c020807d05a6 0x10403e859b0ee6 0x127c1de403b8ece 0xec02d8f7f08ca)) (q (w 0xfe7c584388077 0x10620f846718fa 0xfcc0a289470781 0x17b43b187650412) (w 0x2c6c3b386010a2e 0x1d0c01d877300b6 0x1db401d805b0082 0xd1c21d8b7680fb)))))))) (q (q (q (q (q (q (q (w 0x1d9c3b9805b1256 0x1fcc1728986820f 0x41c3fb87bd0ff2 0x308c7108363030a) (w 0xec58d85ed08ce 0x188a083c07d00b6 0x17dc54880cf137a 0x1e545bb824700ae)) (q (w 0xb940a28d551b8e 0x1e943d987a307e6 0x1d0c20f86330f62 0x17b401d805b1636) (w 0xe820c6c07d020e 0x6be1048145128e 0x96633282478eca 0x202c169c145153d))) (q (q (w 0x26f212cc2590f86 0x371c5bb8b270bee 0x2b64172814501aa 0x9643e987d50f6e) (w 0x16c58d8743031a 0x1db403e81070076 0x6363278a7e820f 0x16c23384551c41)) (q (w 0x24a12cc1070076 0x1184071894d0326 0x107c2f6859506fe 0x6343ba409380b6) (w 0xe2601d818d80b6 0x1b140748c8904b5 0x89421786a31606 0x15842ac85770b66)))) (q (q (q (w 0xcbc3198edb0c92 0x17b47e483f3050e 0x1d9c1c4803b0126 0x1dcc01d805b1636) (w 0x96408387630e86 0x32c61f41078eda 0x17b41de86070912 0x1eb212cc05b083e)) (q (w 0x1ecc3d188f9121a 0x192429381e48713 0xd1c1c4894d0326 0xe3c1de8497087e) (w 0x38845e1818516a2 0x13a41768a170cae 0x107c231898f0bda 0x41c4ef80e30076))) (q (q (w 0x175c1af41e580b6 0x2c6c2528259087e 0x41c231898f13be 0x79401d805b083e) (w 0x79632a8b86820f 0x96602d8291020d 0x11844578383111d 0xbb60d885ed162e)) (q (w 0xe2602d803b083e 0x17b4536808b0edd 0x9bc05b408b828a 0x4bc44b857103e6) (w 0x122404587310466 0x9401083bd081e 0x6c411d8b1b16ce 0x1c3008d310076))))) (q (q (q (q (w 0x107c08382590712 0x1db43b2805b1f16 0x3e042b8408b8eea 0x1224119812f112e) (w 0x2dc41de840f0e7a 0x2d9c1a380250042 0x180411d8f8b000e 0x1fdc3e9880b0712)) (q (w 0xec58d841f0116 0x22e02d810704b2 0x17dc0c289bd0edd 0x107c1728b7705da) (w 0x41c307805b0076 0x39da05bc7730eca 0xec05b808b0b2a 0x846878b668117))) (q (q (w 0x23bc136817d03be 0x33fc2f285950b2e 0x107c04589b105da 0x16c083803b0362) (w 0x2de4c3876e8117 0x61440b877305ca 0x277c58b83070eca 0xec083808b08c6)) (q (w 0x1043a1408b80b6 0x4be02d803b020f 0x1d0c233821f1c41 0x22c02d803b059a) (w 0x4be04583e5025e 0x2e43b683a50ecd 0x4bc01d8b1b021a 0x1f603e876500b6)))) (q (q (q (w 0x20b40d983831f89 0x343c605817b0556 0x4be20f883f0602 0x4bc0ed85951609) (w 0x22c01d805b0602 0x263c5ac407d80fa 0x52c03e841f08c6 0xee02d803b0116)) (q (w 0x2c5203ec4370ec9 0x115c045c465093e 0x17b403e812f88ca 0x191203ec05b083e) (w 0x17b40d3414b82f2 0x33d203ec07d0076 0x38c4a68193098e 0x17b42338c6508b6))) (q (q (w 0x24c02d8b1b083e 0x1d0c240876482f3 0x2c943ba876302f2 0xec07985410b12) (w 0x1f43b6805b1636 0x77e542894c834f 0x4ba10fc44b0075 0x240a119c41f0bda)) (q (w 0x16245bb84c70cf6 0xc2c16682a88477 0x17b411d425982f6 0x96401d80f3164a) (w 0x69c03e8b2501e6 0x8cc02d407d8076 0x304c0d6826281e7 0xe520d3c2ef09e2)))))) (q (q (q (q (q (w 0x87c02d89690172 0xc1419e407d80fa 0x1d9413d8653153a 0x1db401d85ed00fa) (w 0x16c20f85ed025e 0x87e2a0840880fb 0x87c5b284a514c5 0xec03e8f8508c6)) (q (w 0x1dd201dc05b083e 0xc4203ec05b191a 0x183c02d84670cca 0x291445f407d80fa) (w 0x31fc22d80fb001a 0x1f42f6841f08ce 0x17b4611808b00b6 0x2e9c519407d80b6))) (q (q (w 0x1f02045c5ed1aea 0x22c40287d1154e 0x180419286490aee 0xec02d841f0bda) (w 0x19940d7421f80fa 0x1ecc40587d50f8a 0x1f410f823b8eb6 0x1fd4300808a843f)) (q (w 0x2492045c7f90f56 0x202c3ea8d75174e 0x164c3ad87b3100e 0x107c2f6808b043e) (w 0x22e01d807d00b6 0x1d643a480290e95 0xb940a28a988053 0x9663d887a3043f)))) (q (q (q (w 0x20143e881af0f81 0x10ac014825906ba 0x1fd20d7c03b00b6 0x19940d787ab06ba) (w 0x22c307803b00fa 0x33c2458366835f 0x2c440ea80d5138a 0x1ebc18183f31132)) (q (w 0x107c3d887a50e92 0x100c0cd828e84b3 0x98e3ac87570e9a 0xec6ba84130ecd) (w 0xbb62458ec8859b 0x2c447528aef138a 0x18cc16687d107e6 0xcbc02d841f0bda))) (q (q (w 0x3b22166c03b05b2 0x8945e483079f8e 0x35d403381cf01ca 0xb3440287d30336) (w 0xa1c16c826301aa 0x17b402d844104b2 0x22c0d7876d0076 0x107c2f6812f00fa)) (q (w 0x27dc3d6407d80b6 0x71c491408b8f62 0x1dcc4fb87cf1bc6 0x22c4a681790aee) (w 0x308c1b180410eea 0x17b420f845b01c6 0x119c7108a510aaa 0x16c03e8b1b0076))))) (q (q (q (q (w 0x1fdc4fb87f88117 0x3884528808b0fe6 0xec02d84670082 0x514588404180fa) (w 0x1d241c083f30f46 0x107c2f687b10f4a 0x5e602087428117 0xfcc0bc89c51621)) (q (w 0x24c7c5841f0bda 0x1d9c03e803b00b6 0x2c6c020808b0476 0x63403e803b00b6) (w 0x5e63b6877300fa 0xa4123821f0f6d 0x5e4307842b0cca 0x16c58d80410ec6))) (q (q (w 0x3dd2014c07d0076 0x1d0c0338aef0bf6 0xb6431983f31d4a 0xa43b3832f0076) (w 0x2c6c020876302f2 0x1db43b9807d00b6 0xfcc5168cae8053 0x1d6c3a6874b0c02)) (q (w 0x10601d805b12d2 0x1f61f98a971621 0x17b402081798ece 0xec02d8029083e) (w 0x2d9a020c0290422 0x2c4468583fb1c3e 0x1d6479487c3028a 0x107c2f6880b0fa6)))) (q (q (q (w 0x10401d805b12d2 0x19c56e40418052 0x1ef412a80b9031b 0x1f343fc87531e52) (w 0xec07980410fee 0x10602d802912d2 0x107c2f681790e85 0xec02d802912d2)) (q (w 0xb6c0fb8dbe81e7 0x33541ad88cd11de 0x1afa0bcc41f09e2 0x1dbc3398cd505da) (w 0x393c18181d5019e 0x118458b877101aa 0xfcc44c892506c6 0x6be2f68767083e))) (q (q (w 0x5ac4af803911ad 0x33c5a981790ede 0x2c5c39380d5012a 0x4fc0a1850308c2) (w 0x19c4928b1106c6 0xacc20f85ed07e6 0xc4c0d787670a2e 0x16c014804101e6)) (q (w 0x17b409787730076 0xa63b6805b083e 0x3940e440418896 0x63456f8b730496) (w 0x1f02072c0d5028a 0x24c0f740f38846 0x2c943b182a101e6 0x16c233803b0052))))))) (q (q (q (q (q (q (w 0xe1c66085c281e7 0x162463e8b4482f3 0x194c54e827502f2 0x3ec0068a5101e6) (w 0x119c611845b18fe 0xec02d841f0bda 0x66c12640f38052 0x3443aa828f0326)) (q (w 0x10ac1728ad91b02 0x2d12068c2d900b6 0xd743ab85890126 0x1d24068874b0ca6) (w 0x104014803b01e6 0x34616987648127 0x3443d280dd0f6d 0xd743b840f38076))) (q (q (w 0x2d6c329803b0ec6 0xa4020809301e6 0x16c20f85ed025e 0x10406887428127) (w 0x1d9c02d809312d2 0x194c0a58f208083 0x4bc04980290082 0x1db402d841f0bda)) (q (w 0x1ec400788048053 0xb541b183471256 0x17b402d84671846 0x1dd430087430076) (w 0x30c1f98f56801f 0x107c2f68adf1622 0x110401984f500b6 0x19d43e240418076)))) (q (q (q (w 0x22c02081450127 0xa402d800f021a 0x41c3ba400f8076 0x2dcc208404180b6) (w 0xec033814501a3 0x434045809301e7 0xa402d800f0082 0x3e3b3844b0076)) (q (w 0x45c1fd80e30a3d 0x288404884eb1622 0x1f440587c3100a 0x11043a180671f26) (w 0x16c4b4841f0bda 0x1f4a020c44b0076 0x1edc3008a7d0596 0xec00780410faa))) (q (q (w 0x1dd2007c0470052 0x3c2328457093a 0x3e02d841f0bda 0xd8c1a3892b0ee5) (w 0x17b402d8c2305aa 0x1ec2020c7670e86 0x3cc3b2404780fa 0x107c2f6804700fb)) (q (w 0x190a023c03b00b6 0x9546aa82db03b6 0x10402387d30f6e 0x183c01485ed0cca) (w 0x2bba020c03b001e 0xf9402040479eb2 0x2c04577408b8052 0x2d9c2458f5915e6))))) (q (q (q (q (w 0xfcc5398899068e 0xec033805b0c66 0xec03380d08127 0x22c049877281a3) (w 0x1d9c020832f001e 0x3c4c1f38bea801f 0x3ec00683970e5a 0x31fc1b183470d0a)) (q (w 0x308c16a894f08b6 0x107c3a483a308ce 0x1dc41bf8d0e8083 0x116c1b180e31b6a) (w 0x17b42338c23199e 0x1d0c01d805b083e 0xa402d85ed0082 0x2c441fd832c8083))) (q (q (w 0x107c2f687a304fa 0xec033810d00b6 0x264393407d80fa 0x1e6c3b180d10286) (w 0x2a7417f81870ad6 0x1104020803300fa 0x3c014803b0bda 0x8cc148800f8ece)) (q (w 0x136c019404180b6 0xa4c01d84410082 0xa402d8233001e 0x27e402d400f8eda) (w 0x1ddc007c2c5001e 0xe741b185028053 0x232a01dc04f1786 0x1d943ba80418cb2)))) (q (q (q (w 0x22e080811e80fb 0x3254049c09510d5 0x544020873f010e 0x19641848b848083) (w 0x1d9c5508768812b 0x1d8c043808a81a3 0x51c09f831b0e4e 0x34401484c50172)) (q (w 0x1d8c01d808a81e7 0xee09f84ab0996 0xa743e180870f15 0x9ec6ec80408117) (w 0xfd41f9808b0eca 0x4fc01d84cf07ce 0x2a4443403b8052 0xc7c19085b30406))) (q (q (w 0x22e265863b0ee6 0x21c13c80930179 0xf9c1f9829d0f86 0xec09f808b099e) (w 0x1b9c643408b8052 0xc843a384790692 0x1f622084cb00fa 0x1d9434f87470081)) (q (w 0x133c1f383f50292 0xec014808b00fa 0x1d0c07980d1091a 0xee3b480d90ece) (w 0x18ec2d982250405 0x23ac6574041863e 0x221431d88a480fb 0x24e1a483968117)))))) (q (q (q (q (q (w 0x133a054c34915fd 0x2a423040bd87d2 0x12ac1f4809306c6 0x123405e81010bea) (w 0x24e3b386d10ec6 0x1c9a054c31b0051 0x2f63b28095812a 0x34c06c84030831)) (q (w 0x2532068c4410ee6 0x2af41d68b93006e 0x3c2a079c8391afe 0x2f43ba41078692) (w 0x34c06d80f3020e 0x2a406880290642 0x1d9c049803b091a 0xdc453486e08127))) (q (q (w 0x34601a8522817b 0xcf2069c53d0a1d 0x335400640db84c2 0x41e32e8b6081e7) (w 0x47e235865d1369 0x1aea097c849147d 0x2a140a3c2e105d2 0xeec1b985b68297)) (q (w 0x2162ce808506ae 0xe720bccb13039d 0x117c773418d8072 0xde46f041af88d2) (w 0xae1f3802a838f 0x315a0e4cbc30249 0x4041c5845d0bc6 0x7561bc85f108da)))) (q (q (q (w 0x2bba0edc46b1901 0xff45dc41ef9d92 0x3c720fbc53f0c6e 0x3fc63c4197832e) (w 0xfbc3d04211801a 0x7840df81e88467 0x8ee06c87da837f 0x3032123c0d90f4d)) (q (w 0x16641c2424d8196 0x6c4057852f03e6 0x2be278853d0be6 0x7ce07682871d6d) (w 0x26c414d81d714c1 0x34e27880d284b3 0x14f429742638aae 0x2f2213ac4f10362))) (q (q (w 0x50c028429194f2 0x12a406d8f6e80a3 0x12946c640db8612 0x178c6cb8dca853b) (w 0x16240d88b1d0a5e 0x26a150c3530bde 0x88427b409b8ade 0x946a68a5a858b)) (q (w 0xcfa165c13d030a 0x195427142cd8cbe 0xbb62ca8f3a85ab 0x15ca07cc0f91785) (w 0xbfe0f4850f04da 0x19b2181c3f30f41 0x185c52a80d501d6 0x132476486bb0abe))))) (q (q (q (q (w 0x205439340eb94ea 0xc4613c87268617 0x200a189c61d14e1 0x32192c7d700e6) (w 0x23a40794349969e 0xdfc1c18451077a 0x14f427881ad0a66 0x12a43c887710be2)) (q (w 0xb5c40040f38eea 0x11ec1c680f30f7e 0x107c44640f3871a 0x29cc08a88fa85af) (w 0xd1c24582d71016 0xb5e20f89790872 0x1eec3f785511cf5 0x10e425487f886bb))) (q (q (w 0xfa16bc41f05ae 0x1d6c29e84f115d6 0x107c16b87570eaa 0x2ff201fc0f306ba) (w 0x2dc41f98041138a 0x10f41a388051012 0x55404d40f3883e 0x17a4065813b0272)) (q (w 0x14f4278850f0c42 0x12a466a80f30be2 0x197c33182b30612 0x10204dc76d083e) (w 0x10f45fe83471866 0x1fcc1f984a9138a 0x197c04d87ff1006 0x23840b18743083e)))) (q (q (q (w 0x276c07940418ed6 0x32ac09d409b9012 0x144428784351936 0x17c429e84f1049a) (w 0x26c3fa40cb883e 0x23840b182b30196 0x32e1c6847b0c1e 0xc7c6bf83211c79)) (q (w 0x5c06580f39006 0x98c72840cb91c2 0x4ee3ab875d0eaa 0x55629e84f115d5) (w 0x2c0a04dc41f0136 0x1fc45398d7f00ae 0x1c2c1a3809b0fda 0x26e14388e102c6))) (q (q (w 0x1f9c3fa841f02a9 0x32c5ec83bd0136 0xfc47081630276 0x10401f80f30082) (w 0x1fe201fc8e1002e 0x10e4405880f1d3a 0x273452a84150e6e 0xae41148dcf0072)) (q (w 0x110402a80ed08f6 0x5c1c684f5007e 0x10614380cf11c2 0xfc401878f0fe5) (w 0x26e02088e1002e 0xf8c336818d0571 0xfcc19086bb150a 0x1ddc065c287063e))))))))) (q (q (q (q (q (q (q (q (w 0x33c47080170ee6 0x5561658dbc81e7 0x26c470817101e5 0x12a420f815481e7) (w 0x3b043fc8eef0612 0x1ef43fd87f515c6 0x10404d80f30fee 0x4ec4eb4041871a)) (q (w 0x23840b1842b007e 0xc7c744403f8082 0xc41908191051e 0x10f41a38a731256) (w 0x1d6c3a8841f0952 0xfc0b88ae313ae 0x1043ac87530eba 0xc621588e1002e))) (q (q (w 0x3541f982210195 0x1063b9803f819e 0x1dda04dc0390659 0x77a020c76d0082) (w 0x28ea065c6bb1d12 0x1043a140f38922 0x5c3c740318062 0x36447087d90fca)) (q (w 0x217401f87ec8083 0x104770838d0076 0x1db4018838d0076 0x40498750807f) (w 0xc401f87530e9e 0x251c0654031871a 0x23840fe8225062a 0x32a01fc0d50672)))) (q (q (q (w 0xb8c16e89470632 0xfe0a280d5007e 0xfe01f831b0ff5 0xc401f831b0eb9) (w 0x15e47418bc88063 0x5c19083f3063e 0x1dcc14380cf11c2 0xfcc18f82c4807f)) (q (w 0xfc3b983210606 0x10601d876a807f 0x4ee11782251bc5 0x203201fc03f0eed) (w 0x19cc71682510636 0x51406a80cf128e 0x1b9201fc03f0632 0x5c0678bc9040e))) (q (q (w 0x1aea0aac28711c2 0xc7c4c883210d1a 0x7fc7bb41718af2 0xc8418f815502e2) (w 0xfc3fb87fb0af2 0x156c0bb403f8062 0x16b410484f711c2 0xfcc74186bb0d4a)) (q (w 0x4ec119831b063e 0x1d643a9875d0af2 0x16d2018c031007e 0x2a3c27d8c8904b6) (w 0x1b8436283f3190e 0x2704403403f8cd6 0x4ee02a84ad0f66 0xa9c00b803f1605))))) (q (q (q (q (w 0x10742e9403f819e 0x5560bb86a109de 0xfc02b834b14e5 0xa9c00b80cf02aa) (w 0x36ec2fe828901b2 0x395c248813a807f 0x2454581403f807e 0xfcc7ae803e82e3)) (q (w 0x5de3358da0807f 0x1dd40c6c4a91389 0x1ea405787e883bf 0x77c01d42078fd6) (w 0x13fa0efc38d040e 0xdc08b81df0aba 0x4ec0bb8057073a 0x172c2e780d512da))) (q (q (w 0x7ac7d280cf054e 0xfe1f9803f03da 0x8841648f5d1b75 0xc43b983f3007e) (w 0x1b9c1e28c86807f 0xfcc5368e531f56 0x12ac3ca413b828a 0x4ec3b941779746)) (q (w 0xe7201fc777007e 0x5c209dc36900ae 0x3a0c7ae8dbb0512 0x5c61f9813b0af2) (w 0x3a0c0b882c91b75 0x1dcc1f985791eba 0x29b41e583b282e3 0x1ddc0b887730af2)))) (q (q (q (w 0x1d0c3b68031007e 0xfe18f87408063 0x6320b8c0671cd5 0x1da20c6c17107e6) (w 0xe340c681df8126 0xc43ba80550ed6 0x6342fc8f74831b 0x6363bb803100ce)) (q (w 0x1dca05ec0370179 0xf1c1d9418d831a 0x1ddc0338a730af2 0xc63b98031031a) (w 0x2d9c1a380bd122d 0x45c06c87db0952 0x2f6777892d00ce 0x732018c0310ed9))) (q (q (w 0x1afc15286730136 0x39d204dcec90c36 0xc43a1418d848a 0x321c00886e88063) (w 0x240078ee88023 0x39fa0f5c0310eea 0x7aa103cc89088e 0x346c0234221953e)) (q (w 0x3b240a283f3050e 0x8ce2488c16808f 0x8843b180470992 0x11e0f580310c66) (w 0x262a110c00f0ed5 0x33fc293824d860a 0x89c2f28299061a 0x1d9439381b11362)))))) (q (q (q (q (q (w 0x8840ee82070ee2 0xc40078bfd0956 0x81e02381eb071a 0xc3408480490499) (w 0x6c42f282990536 0x1dc439389b1119e 0x81c0a281430eca 0x11e018800f008e)) (q (w 0x13240a28ce103dd 0x250c78f803514aa 0x35406782291b9e 0x12614380ed0572) (w 0x201a023c0470ee5 0x5b43b541099b1e 0xc4007863303d6 0x1daa023c773008e))) (q (q (w 0x11c018800f0c6a 0x1fbc60f87ba82db 0x240b681451d0a 0x202a0b6c031001e) (w 0x240b687ed00d2 0x2bba0b6c031001e 0x7ae1438ec91a36 0x137454f811314a9)) (q (w 0x1dcc1b283f3073a 0xc4007816d0ed6 0x29a46154031808e 0x11e14380ed128e) (w 0x8a44a183eb0739 0x3b40678115129a 0x1d0c018876c8227 0x157c12485b48063)))) (q (q (q (w 0x1cac2648ec91a36 0xa1434e814900a6 0x5b61f982870412 0x14320f7cd590ee9) (w 0x13c429e82751252 0x1e143dd42078be6 0x936419862c8493 0x18b4128c9f90ed5)) (q (w 0x27e43b442638062 0x3cac0cc8ac88533 0x354067810f129a 0xb5e0f7862c8597) (w 0xafa181c4990fc5 0x9243f741a98352 0x3646ac87e48493 0x9246ac830286bb))) (q (q (w 0xa0e2f7828286cf 0x203a02ac0550ee9 0x1643bb437180d2 0x11a1b9c263071a) (w 0x157c09a40478226 0x19c7ba85fb07d6 0x4d61a58bee8227 0x98c1b98e850011)) (q (w 0x32a4171812686ff 0xa0c3b1412791a2 0x30cc1a382068703 0x81e39787bf07ee) (w 0x1084477826f1291 0x26ac2ca8e0b077a 0x13c429e82751646 0xe02137c1b10bd6))))) (q (q (q (q (w 0x11c3b14275808e 0x1e8c093872c8703 0x1cec09387c08707 0x39f45498a04870b) (w 0x14c2ac8a430ce6 0x1c9a029c72f040e 0xe0c1c28053024e 0x11e3198275008e)) (q (w 0x9bc3b281350edd 0x9d402383810ee2 0xc41c680d5019e 0x98c1b980090882) (w 0x18cc089400986fe 0x261b9837f0012 0xc61b28a5515c9 0xc4023c1110659))) (q (q (w 0x241bf826306ca 0xfb41cc40098ee6 0x3cd2029c91d029a 0xa946864111860e) (w 0x44e2fc82251c86 0x19c04d8fc71b75 0x17e406780d50222 0x26e033840d0226)) (q (w 0x1d0a089c3651579 0x157c72840098012 0x49c15283d6824f 0x50c1fa8176824f) (w 0x3dbc7c1867a826b 0x1dac2f884a90612 0x243b887750cb2 0xec3ec414d9bba)))) (q (q (q (w 0xe340a680d90fb6 0x128c3ba414d8ec6 0x81e2e287ee82ef 0x536316814d03de) (w 0x7be404800f0fd5 0x1fc2131c0290ed5 0x16c3f287fb0126 0x1ea400787b484df)) (q (w 0x5360a6826284eb 0x7c69f85e50a51 0x150413d888103c2 0x4200fc7650362) (w 0x33c17c834707d2 0x6c42c5841f0eda 0x243ba87710a82 0xec3b64011829a))) (q (q (w 0xb5c3b5838d0022 0x18c09a40118ed6 0x203c00787ee80c7 0x5360d88668826b) (w 0x27fa008c0550021 0x73448b819306c6 0x255c4308163068e 0x1aaa16bc0670ad2)) (q (w 0x360417cce0f0592 0x39403180950f7e 0x1d8c190841f00ce 0x1f7417c8a66812b) (w 0x24c143832101ca 0x19c1c68095048e 0xb240ff88d88127 0x383c0cc80cf01aa))))))) (q (q (q (q (q (q (w 0x1eac4af82231b02 0x19c00480930fe6 0x163455640938022 0x34cc7c18921077a) (w 0x12a432c898d0612 0x3c3a04ac5f10f7e 0x33c4af806701aa 0x12a46a5419982d6)) (q (w 0x2540cc813f0eca 0x256159800905ae 0x19c04a81451cd5 0x299a0ffc38d03be) (w 0x1ef419b80c71162 0x383c0c984a91a96 0x8ec3f9813f12be 0xb5c04981ff017a))) (q (q (w 0x4403380090be2 0x1dd4126876b0ee2 0x1f1c07089608127 0x2f61c685a501ca) (w 0x1ed40cc81450129 0xb5c3fd8803017a 0x4d40f78009001e 0xe34008809304de)) (q (w 0x3c1ae40118ed6 0x24c09a8011040e 0x17444b9401180aa 0x257c0c98e2280ab) (w 0x24e25585dd0bc2 0x238406a80cf02a9 0x2566bf82870bf2 0xc7c06580391579)))) (q (q (q (w 0x2a7c08780d5129a 0x443b683211afe 0xba42b38e50817b 0x2f605e8762818f) (w 0xdd43b8801f0ed5 0x4400480bd0eda 0x2f61658a9e803f 0x1d8a070ce631b75)) (q (w 0x1db400f8011017a 0x3962488ec8817b 0x35b420683751b76 0x44159876d00ce) (w 0x2d8200fc01f017a 0x13143b2865d1d82 0x3dac3b240bd8c5a 0x2405e876a82ab))) (q (q (w 0x442fc89dd003e 0x1a7c02b8052803f 0x1d1c33980351286 0xc8406a80cf129a) (w 0x1d8c2fc885d01da 0x270201ac01f0022 0x7c3b68771095a 0x3e1c6e54035806a)) (q (w 0xd2029c52f0a62 0x4404d800902aa 0xdd43b6401f803e 0x26e2fc89dc806b) (w 0x1eea00fc011003e 0x98a05ec7c7001e 0x3c3fd4199803e 0x1243b641ef8fce))))) (q (q (q (q (w 0x150411384e50ec6 0xe343b887650eee 0x110400f80110012 0xb4c3b640498332) (w 0x1dda024c0490022 0x387429641ff803e 0x1d8a103c5890bd6 0x16243288207085a)) (q (w 0x1dc42a081ff0bd6 0x1260cc80090092 0x1dba0ffc16b11a9 0x3b240ff87650d22) (w 0x19c54f84910286 0xe343b887770eda 0x169400f81990882 0x7fe00480110092))) (q (q (w 0x2d6c3b780930b01 0x19443b187650d22 0x7fc3b887770b12 0x44004838d0222) (w 0x6640248441003e 0x7fe1208adc8127 0x1560b5805514cd 0x1dbc25284171849)) (q (w 0x15409f877700b6 0x1dc4169876d03fe 0xb9408880d5019e 0x110402480670126) (w 0xe34008801f0332 0x196406d40118012 0x241c680410eea 0x1d940bb876d0eca)))) (q (q (q (w 0x1061438e5c803f 0x12618f8d7f0642 0xfa454f891d0999 0x3dac3b6801f0bf2) (w 0x7e13187650012 0x33c6aa83ff1cd5 0xcb202ac31d028a 0x19cc1f1809386d2)) (q (w 0xb7471680db8d76 0xc7406780d500aa 0x14841c98a9480ab 0x29a435681a319f6) (w 0xaec08b405780ae 0x7f415385cf00ae 0xc6c02a82e31aaa 0xc740a280cf01aa))) (q (q (w 0x15e049867280ab 0xce47c68e9107fe 0x45402b8e908127 0x44606780d50126) (w 0x3e3406dc0db0d7d 0x354088817785ba 0xf3a088c055019e 0x125467d83910726)) (q (w 0x2a3c37886ad022e 0x35406c82fd14d2 0xda40684199819e 0x80415385cf0332) (w 0xc6c19c8b6303fa 0x8c405c40d185c6 0x444068876b0eea 0x4400f805501b2)))))) (q (q (q (q (q (w 0x36a02ac0090b4a 0x33c06a831d062e 0x2e4618876881a3 0x3640688dc70ed6) (w 0x15417288390916 0x7e1318011003e 0xc0c0348f6b0f89 0x266c4104055958a)) (q (w 0x44c02a40d1895a 0x1eca02ac00101a2 0x5dc04940db8216 0x174402389ea8127) (w 0xb8c19c81fd054e 0x44c06a8d7b0126 0xcb2049c36501a2 0x169402a8093022a))) (q (q (w 0x14945e0405586ca 0xd9407680939302 0xd9404940d19af6 0x169402a80471af6) (w 0x44004801f06ca 0x15653d8178803f 0x73c28d86bd0ba5 0x29a400286c504be)) (q (w 0x17f414480d906d2 0x354067819700aa 0x5c40a1832d00ce 0x15c35f400580ce) (w 0x15606780d500ce 0x3643ba83670ed9 0x15418385a5000a 0x3682002c067032e)))) (q (q (q (w 0x7b40b28d7114d2 0x19c0cb8e93000a 0x5941258e42800b 0x65c002831700aa) (w 0x44004826300ce 0x4400f8789003e 0xfd459740058e86 0x40c14d82c08013)) (q (w 0x1b1a00fc5f50023 0x23840778d1b02de 0x15617482871d52 0x2b6400b82b519d1) (w 0x24ca02bc2871d52 0x24e1b289eb12ea 0xfa424883c9072d 0x15452a8ce081df))) (q (q (w 0x2202ac365050e 0x2a7c0a4800980ca 0x398c19086b70d36 0x8a4478410b82d6) (w 0x31846124111844a 0x3d41ce41658ca2 0x1a7c1f48491072e 0x3b2207ac3650d7e)) (q (w 0x153a0b7c36512ea 0x25d438a861b0b0a 0x44c1b2816f0d82 0x5c612487e682df) (w 0x4d40b8800f108d 0x264c6848b40826b 0x3c3f441778a86 0x25ec1de41799006))))) (q (q (q (q (w 0x68e00287668333 0x68c06c8ab70ed1 0x5142c186048347 0x68c3b541ed895a) (w 0xa1c19341a39052 0x7f418a804083ff 0x5140ff833911c2 0x1a418140418632)) (q (w 0x5c677781710002 0x1f2a09ac1350179 0x68c3ba405d80ba 0x28656580a08347) (w 0xd0416d8ae30129 0x131430785a50cbe 0x1eec39a82790c66 0xbc08b813f00a2))) (q (q (w 0x2bd204ac0e9129a 0x14412d80951a5a 0x35fc35b86c501d2 0x1daa028c321063e) (w 0x174c275877113fa 0x64c02887730d72 0x32c35d80e9129a 0xc7c6bf8287019e)) (q (w 0x3543b385f90642 0x1da400281a301b2 0x258c527405181b2 0x1dac3b1846516f2) (w 0x1da400287670ee2 0x17e44ae80d900a2 0x1460d183750346 0x2563e5800f0fad)))) (q (q (q (w 0x7aa065c05104c5 0x3a1c7de81170992 0x33c4a682291b9e 0x3a614380ed01aa) (w 0x1ddc3b282590ec5 0x1dc4074876703d7 0x140d180510196 0x7fe02d87e481d3)) (q (w 0xc5406781dd04b9 0x5146e382e501aa 0x77415087728403 0x1d9c3b887770ec6) (w 0x8045488ec90916 0x5146aa8dc7044a 0x40ff80e905ca 0x68c00280510196))) (q (q (w 0x126024826280a3 0x1eb42768eab1b75 0x40c2148b148197 0x1194042800d132a) (w 0x2163b28b2b0ed6 0x1eb406380e50195 0x28643b98073010a 0x68c02887670092)) (q (w 0x126131862d000a 0xdd4042c0e51521 0x35546e38041044a 0x68c02482e5028a) (w 0x157c195404980a2 0x32e33886c304b6 0x32c2af82e90c3d 0x12447648e8f0af6)))))))) (q (q (q (q (q (q (w 0x1440d18a750286 0x1d9c039876e8197 0x3a42b2831281d3 0x24f40ff84910ee6) (w 0x140d180cb0002 0x89404240cb8092 0x5146aa8dc70082 0x12449e80cb05ca)) (q (w 0x1daa020c1a300a2 0x1d9c3b68049825a 0x14606c8041000a 0x1ef43fd82590f55) (w 0x1e92042c7f50f9a 0x1f443db87d71712 0x3b0416a87768197 0x26dc3b140e98eca))) (q (q (w 0x8063b681038eca 0x81e391863b1eb5 0x10fc25583a917ad 0x1d8c25289c114c2) (w 0x1d942378ec10ee2 0x1db410380590ed2 0x10402880d501b2 0x157c30c42078346)) (q (w 0x347c2e4896d03e6 0x3b44a682291b9e 0x7ac3b84223850e 0x81c11180850196) (w 0x14406780d50b4a 0x21600281a30082 0x4fc3b681a50ecd 0x3a24255802f022e)))) (q (q (q (w 0xc843b48723129a 0x3640768d7f063e 0xc1c577402f81aa 0x373c68f85c919c2) (w 0x3b4017894d0452 0x2143b98201050e 0x68c00280d5019e 0xa42017c0510082)) (q (w 0xc846bf831f01aa 0x2162fc82871372 0x2160428a190401 0x29a436a83070651) (w 0x3b44a681a1033e 0x1f5c14187a48197 0x7fc3b680e90f6e 0x21406585a50002))) (q (q (w 0x3b0405688e281d3 0x1dcc08187bd0ff6 0xbc04280cb01d2 0x1040d1800500a2) (w 0x1460ac82d4805f 0x2fba042c9b70f6a 0x325c21f876f068e 0x40ff846f094a)) (q (w 0x2b64f0876d0ece 0x32e2528c970edd 0x1ddc14e8a631dad 0x3a63b9846f094a) (w 0x1db400081ff0ece 0xbc02080ad0136 0x1d9a017c0050346 0x36401780050092))))) (q (q (q (q (w 0x1267c2876a805f 0xbe020802f0ed9 0x1d9a020c05b0eed 0x12631680050092) (w 0x2b608880c701c1 0x444070410382d6 0x1dba070c76f02d6 0x1dcc03980e1018e)) (q (w 0x155c4e340c7806a 0x398c73e848b02c6 0x3de46dd41119d92 0x3cc3f483550222) (w 0x67e2fc896d0fce 0x25b40cf8d2d01c1 0xd601a85f9018e 0x3545e2814b1b01))) (q (q (w 0x31e03983210ede 0xd401fc321007d 0x1240d1802f0c5a 0x2b201ac0050ece) (w 0x1efa024c16b113e 0x1dcc03987ad136e 0x12623780490136 0x1dbc64b848b1395)) (q (w 0xfc237804913ee 0xbc01a87671f22 0x1fca024c0050346 0x26c3ed80730206) (w 0x1f6c06380d90fee 0x2b606c893d0fee 0x7b401f86131b75 0x17e44b6876d169a)))) (q (q (q (w 0xd40248767015a 0xd601781a3000a 0xf14189403f84c6 0x1260b585591386) (w 0x2b645685cb12d9 0x7fc0f980850ec9 0x227c4bb82e90002 0x21600081ff08de)) (q (w 0x2143b780730ee5 0x2562042c00103fe 0x1d9a063c7050796 0xbc01a803f010a) (w 0x32a042c0050346 0x7fc017846f13ee 0x68c01a803f0002 0x2160028767010a))) (q (q (w 0x1fca063c2e5018d 0x90206cc2e505d6 0x1cc3fb8627028a 0x183c19780c701b2) (w 0x21401f802f0346 0x5ac59f895881b3 0x36606c876481c3 0x7441d5866d0485)) (q (w 0x1c9c030814301aa 0x3643298b850eda 0x398c3bb80e105b6 0xbc0d1816b019e) (w 0x1dcc042803f006a 0x1863b980730ede 0x1d9a06cc05b1c51 0xfc06c800500c2)))))) (q (q (q (w 0x8a45484061806a 0xd5408a8111039e 0x37454c821f0fe6 0x12405682e504aa) (w 0xfc01a808501b2 0x3760d1802f00c2 0x20c2050c5070141 0xa9c3cf810f0992)) (q (w 0x12442d4861e8297 0x5a405688411d1e 0x4443b88a750296 0x3e8c1aa80cf022a) (w 0x1dbc53a814b02c6 0x36403080490eda 0xbc01f8035010a 0x3ac22740498346))) (q (q (w 0x91453d8b990072 0x43c08a81d1039a 0x29d406a80cf054a 0x12405681f305c2) (w 0x21403080dd0eda 0x68c017803f006a 0x163a180050ece 0x1e4c6ba8b7d0d95)) (q (w 0xd65f18004805f 0x41a01cc90118b9 0x3ec258403f82be 0xc6c3b140498246) (w 0x40416181c880c3 0x1d8c002846b0362 0x21618d876b0ee2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,712789),(1,2069055868850246566422063412977688),(2,1245237),(4,454916893577650193),(7,2089175),(8,135254360121491),(9,2535581006038756214211439914983448),(10,255041945181172799619350069264),(14,66498889919009148279898245),(15,14429905043),(19,990910679572586548),(20,1761406),(21,8523364146484884414533),(23,4381532826993217757468535107788841),(24,4612194981815968669718),(25,8412152194057900466201),(26,15101239349),(28,633902378027490739008487276752),(29,7933054824773782511656),(30,70124560519167615516966952),(31,8892344071655957995673),(32,1736830),(33,8117414167029421744180),(34,8892371100947820437639),(35,40136872239127),(36,7969961819876021706792),(37,1148550411634647175),(38,64987179143083960426365063),(40,1148541614333436097),(41,4990062092083231689621448895832072),(42,309516142871262407264416669720),(43,309516142871262412762109091884),(44,900789752046477365),(45,2089172),(46,1139528366891368520),(48,12214853697),(49,74356870952060642312527889),(52,16980287575),(53,68725986828305),(56,79723788034088),(57,132506520821961),(58,84121834545192),(60,110510113611816),(62,311995045006091760207533539369),(63,125908377215129),(64,84121834528808),(66,68006763285732058657628200),(67,84122371432488),(69,572019281593114641),(70,110511187370024),(71,7379346223155702169641),(72,100609676443681),(73,4612149937022662311958),(74,109959619199048),(75,869289846107152517),(77,69827377504309),(78,139103321989175),(80,8043685736430227832977),(81,68727664861285),(82,77077544360071099111907368),(84,14428938295),(86,563012079385419817),(87,628946084029577261428885610536),(88,2555893129225812757668107198496809),(90,2555893129226071174218574008254505),(91,8412688192237445455932),(92,123155503390753),(94,105561572687936),(97,30225174866423560580309015),(98,378348000042336260),(99,563005483121025065),(100,824226905892225049),(101,123709353959524),(102,118209782169747),(104,38085295852451925217173529),(105,1062976521021718568),(107,4169423581151026929681),(109,117659959001142),(111,77077212224096680593768593),(112,563005482785480745),(114,68725986779189),(116,1013427027636633712),(119,563003284634779708),(121,572025879736918113),(122,170158299238524117709856279964988406571032),(123,688378080897443154994013593618),(124,824242854582886440),(129,38388006913681654045646889),(130,968384433756512296),(132,126458199507046),(133,172884213632034431151606138088194719424536),(136,8449568160240133169205),(137,572025879065714761),(140,7859002109165579575348),(142,569517405213601089508321861672),(143,1085491219684401305),(147,21104030014086742055605288196242743320),(150,123709488177236),(151,2292184663154737345830819788677164),(154,567521729212760128),(155,8523849788),(157,463914746983424007),(160,79169199546393),(163,1783494176009527342),(166,70126220757639103253241896),(170,16175079488),(176,118209781989428),(178,77077913371533560996610248),(182,11419241672602720386643201231247073921384814223384),(183,2535578530158308645516272229269548),(184,1139528361791193152),(185,77380660758732454326886425),(187,8523409190180961189928),(188,125352782102614),(189,95118829191208),(190,95118829854760),(191,1085493414545752104),(192,90718635196456),(193,125905154768936),(194,1040457422299242536),(195,125905692565556),(196,8449626707038510841989),(197,125905155432500),(198,62125561421832),(199,1026915284114505769),(200,378315564046663684),(203,56628003282952),(204,9445818460257711104176),(206,563012082607030324),(210,8892344075504248758432),(211,631423777865821340842898915368),(212,1107986125593894952),(213,96218475716648),(214,127005338427432),(215,1108009217821319318),(216,127005875298344),(217,127004801294376),(219,4990069519723467428909853051076740),(220,127008962437172),(221,819750800901324841),(222,215426956307248636475016888324),(223,70126183859674299409661992),(224,3813533750223803018476287043141673),(227,70126220946839223790018693),(233,12953264180),(234,628946386261009647637865357465),(235,110510717607976),(236,1040449723704746024),(237,1013428127551135879),(238,563012082338373657),(239,968390481539768373),(240,1044931881714614312),(241,9408879915220948164648),(242,140203236532417),(243,1044931881714384936),(244,1044931881580167208),(247,123153758814294),(248,9076816018191838306356),(251,609139345632407532793595764934),(253,77077544427636639535652904),(255,14228111444),(257,279807697290302658488111005712),(258,55529901105197),(260,62128917127173),(261,68727664771117),(262,106115489857585),(263,8892235973167118614568),(264,609131789255712106652380577924),(266,38084963779533401053650969),(268,119989651124386389173518340),(269,563012082606973001),(270,140203907621071),(272,2089046),(278,572010484829167641),(281,563012082338611273),(282,309519165776215358179436208153),(284,4169401049957609578521),(296,15101239382),(299,38083524748825525051768854),(304,106114751782952),(305,1032278),(306,1085494515534463016),(308,1139543212245393585),(309,4685936913316292403225),(310,106114751766568),(312,8892375573758436868136),(314,100064014549046),(315,132503634845841),(317,132504104607784),(318,5608247083309310836769),(320,132506520821832),(322,982955222011103912747275059204),(326,311998673001175340491993440297),(327,3691298835),(329,12282388532),(330,12550823988),(331,12013690932),(332,15101255764),(335,117659958190103),(337,14295916750),(340,103366039732276),(341,12617924660),(342,11946721332),(343,103365100068916),(344,12617809972),(350,12282282134),(354,37480869732537321430401070),(355,9076622340863510519943),(358,76776087785529171032637600),(359,378322711275036678),(360,6752071343057886617641),(361,563003284634738713),(364,562980193548214313),(374,9408884439712907468966),(375,1148550411634647206),(376,8389304401),(377,64383048090002044171821092),(379,38085332570285391571394596),(381,139100906020916),(383,5111761501465225093720539676082216),(384,12953559092),(389,9445881507354093748240),(390,106115489734696),(391,16980090932),(392,106114750677008),(401,4685981958108659130390),(402,9372031474061093404744),(406,4899520520),(408,274748717549297702),(410,9408924971552750436376),(417,140752589430824),(420,8412688192242478792836),(422,127005875388456),(425,132506789158952),(437,463918594066161671),(440,1144031411797196887),(446,8781695141206379520040),(453,8523364151435908800665),(461,45943793340321228845678609),(467,314470622262866765796719558672),(469,391835709717291015),(471,574473397201542205999301558324),(479,1753300),(486,490927547849539630),(490,628946084029577262529404018841),(498,12952436760),(504,1148550411634270248),(517,436895897998401561),(523,9408924968811891384480),(525,2555893129226071178730420241285161),(536,123708548259880),(545,563017030140862524),(546,463918595274096659),(548,40878588658345834333469803795362250777),(553,125908376821832),(556,109959552311381),(558,628947897159993720095716720790),(570,20771215915286340538450540156099559448),(571,563005484933062709),(579,123709353959571),(592,7933032307332046069895),(601,9076811514592278274198),(602,77380661308244186030014624),(606,10268180532),(619,495452589698629687),(623,752156666665238569),(635,4575080794195117850668),(638,4685936913317500477465),(658,6912786479),(662,609138438975003871652071530521),(664,1071984270166769830),(666,1026939476592099475),(670,128108608659496),(672,132506789404712),(673,128108608430120),(675,132506789388328),(676,128108474212392),(677,17181450385),(689,436884902009708561),(702,9482639881464035418294),(712,1148557009375371447),(718,972894631326457989),(720,110511187443849),(723,8301994206005082398760),(725,140200283398310),(732,636374026570292702559656329352),(746,633902377325933420680554405929),(767,459406749175447591),(776,9408924972660919164967),(786,4990042282926429514364092131991689),(788,139100905013300),(789,9445872513899807907892),(796,66496602365098776058110005),(813,972878135564640403),(816,16980386005),(819,213856219611140),(821,216055242866692),(822,218254266122244),(823,8855464086055177527368),(824,213858904293420),(826,16980287540),(827,72846230222470646263251077),(828,959351393092788276),(829,9076883578784056729640),(830,572025880340996199),(831,3252489),(832,8485894127209840713753),(833,391853304319385607),(834,436899746289295377),(836,5111702070971618313985932745736246),(837,3252501),(840,77077913371533560258298049),(841,3252503),(842,328798509677707281),(843,9408924967159872192564),(847,3318049),(858,1787976884513071108),(861,217707194990636),(863,222105241501740),(864,224854020571180),(868,218259904036963),(869,495452588557656105),(870,932347388990988431),(873,222105711337516),(879,127005875339414),(881,3252551),(883,3318087),(887,631422266376505425373113540633),(889,124801348304932),(892,9335178533710396661980),(894,97864924012605),(896,10805780496),(904,8523364153085175996551),(905,454900949786730537),(907,140202833862874),(908,8892371098750474723463),(910,563012083211083824),(911,972878135094739076),(917,3468379745206075965444),(921,563012082607071280),(930,8523364150336397279385),(944,66801010715975157009154181),(959,66498890031621680965820552),(974,1139528366354497600),(1032,463922444504809545),(1033,135252212367412),(1036,1148548761023864902),(1040,463922444504735766),(1041,1148550411634647238),(1042,15100813328),(1044,2072663),(1046,15235252276),(1052,69827377725500),(1055,12953354292),(1057,1107986123915943988),(1058,972895729965523097),(1060,508963389318815791),(1061,9408852904619844051097),(1063,977365238222061640),(1064,215419098289421144135301373970),(1065,8006751703236677795904),(1066,1040457422434017446),(1068,1139534415212847257),(1073,138544975421525),(1078,10805780544),(1079,16577429556),(1080,123153826160727),(1081,30239724216356),(1083,9445872508951536042172),(1084,65289853135174709530763305),(1085,12617670708),(1087,8523364146484884848772),(1089,140200014921878),(1092,17593863946245),(1093,14610384306913283522592),(1100,563012081197359145),(1101,7084238830028674629696),(1103,65289853135170858824146985),(1104,10805780576),(1105,391858250309730311),(1107,11007057972),(1108,110511187370000),(1109,8523364146486898270248),(1110,562979093835259945),(1111,1148518522240155798),(1113,1148557008301629628),(1115,118757523980311),(1116,140200014717075),(1117,141303418986622),(1118,1044961021926613044),(1120,118207768879236),(1122,100615582834820),(1123,1148550409083887656),(1124,140200013889559),(1133,9298240004618901536964),(1135,117112082825309),(1136,32989040255012),(1138,118209782161460),(1143,77077544414123640489361580),(1144,454892702644117542),(1145,8892199935569643872264),(1146,69827377856604),(1150,117661972742198),(1151,117661972824128),(1160,1031386441974095889),(1164,4649079462212430839852),(1166,8389607493),(1176,12685000756),(1180,463926289976598566),(1181,11946795060),(1182,69827377766487),(1183,328798508603850769),(1187,328793011515498503),(1190,30240126844950),(1192,47832446869511),(1193,8560320698775009263749),(1197,8892267487368991350926),(1198,572025880340865111),(1203,936832844864536709),(1204,999917329071923353),(1208,391843407506776071),(1211,65289853135170858488602665),(1212,118761685950660),(1216,495452589698629654),(1218,4612194985665198825513),(1219,7969952775290217078844),(1223,8523409190731657134287),(1225,1040455223679312073),(1228,132503634845736),(1230,12953559214),(1232,72845750562080487002808360),(1234,563017030409134125),(1238,1013427027100229785),(1239,140753663172768),(1241,77380661380305078804144288),(1245,972888031169290373),(1248,8523219990610918957096),(1252,563003285909766176),(1256,127005875388591),(1265,9445881522745175892020),(1266,463922444504735782),(1267,9335137994714264141876),(1269,463918595878494230),(1270,9076843046387410083975),(1272,123709353918617),(1273,9445746396066402181280),(1275,65289853135177458309832745),(1276,15101255893),(1282,508966136420106257),(1283,4686035995257477693486),(1284,118209782013992),(1285,495452589698654246),(1286,125906027847732),(1292,69827377897575),(1293,141304224686144),(1294,572019281996062765),(1303,628947897750361596845895565510),(1304,1148550411634352305),(1306,9298239956233342033961),(1307,4612194980715517452305),(1308,8855337954475728314409),(1310,8855464055267173736489),(1312,1085494519158989007),(1315,747672308222853157),(1317,972861642218971176),(1318,100615582703656),(1320,1031443076353794181),(1321,76775054691295452928295118),(1327,824242854582960260),(1328,8523301091694068432936),(1329,9408924968811891458255),(1330,117112149426308),(1331,454896551270432809),(1333,4612194980714644938793),(1335,1031442526463271045),(1337,508960089106317320),(1338,68727060832288),(1340,549493036447866899),(1344,106115355779217),(1347,103363018915880),(1348,6913040431),(1349,563012082607079492),(1352,567485442510143532),(1356,508942496047636512),(1359,68725986893856),(1361,62128917225504),(1362,69823399006939383589814312),(1365,7637744768020833730696),(1368,7969952816524184420392),(1369,14430150752),(1372,12617965620),(1373,12953509940),(1376,463924642386993193),(1378,123153624596567),(1380,38385424153325907069779974),(1384,1148518521837371432),(1385,12953329680),(1386,1153027620096835617),(1388,562985691240636452),(1389,125906362728488),(1391,328785314934104086),(1392,4612194980714175127593),(1393,572025879736918076),(1395,37782916774043436552929324),(1399,567488741313462316),(1401,567488741514788908),(1403,3800358072196287201305),(1404,120960709206217),(1405,125357748953229),(1406,68916889244808477935108256),(1411,1076479072627450006),(1412,72846304000439192561197189),(1413,8389435477),(1414,8523395679932775022793),(1415,77077913371533559049035784),(1417,33852284393686771224117264),(1420,378330957209452548),(1421,1040453574143418569),(1422,9408924972109151125670),(1424,9408911456361258533036),(1428,6752071343057886674985),(1434,68725651284027),(1435,8389435473),(1436,563009333827764284),(1437,563005485268828192),(1438,59380540940324),(1439,6778757156),(1443,562985690569449504),(1445,59380540940356),(1446,572025878663061551),(1450,3800358077694784905233),(1454,1071983720276877513),(1460,131945757810729),(1463,9445872508951535780027),(1464,436889300592959505),(1465,247720521641435143),(1466,2751774725),(1467,77078319285472674971369664),(1469,68726389776457),(1471,3221561349),(1472,11946803252),(1473,9408924951217557602464),(1478,463926291520200745),(1479,77380329338894157630308392),(1480,609133602681357536392912240786),(1482,1085494519158644776),(1484,30829748465705265861550086),(1485,563012082606932016),(1487,77078245480472634164043910),(1501,8191327264457543311495),(1502,8523395679932774531204),(1503,108314512900148),(1504,311994743918371024513783767058),(1505,84122438541352),(1507,463924641380319239),(1509,125909182619849),(1515,8302034749398523125920),(1516,14698610901),(1521,15101239449),(1524,68725986992160),(1526,65289632116567778698338437),(1531,8191327264458147291289),(1532,571990691472113708),(1536,508966138030718993),(1537,508960090381033489),(1538,972878135564640401),(1539,463918595744276548),(1540,118757994471559),(1544,69822587372734632724447377),(1545,1085494519158644788),(1549,116004785676310),(1554,77077913371533560258347208),(1555,12282265652),(1556,1153027620096917649),(1559,1031448024424554697),(1574,123709756711065),(1577,1013427024415604872),(1578,140754468642868),(1579,9076883578784056991945),(1581,10805321822),(1583,132506252427473),(1586,8523368657784918974599),(1593,1139548160517644476),(1595,574468863618817452035002777672),(1596,9076770979996205965462),(1601,9335137996365948010660),(1604,436889297707253777),(1606,139102651064473),(1612,120960776315027),(1616,972865490711134217),(1621,138554573168829),(1622,9076798003793396162695),(1623,508967236401635369),(1624,562985691106394148),(1625,1040449724912705683),(1627,140754468692020),(1633,70126220906302428560302216),(1635,968384431541919879),(1638,8523395679932775022742),(1639,120960709206169),(1646,91816133935174),(1647,8302034751048126169233),(1651,423386197419933718),(1663,1148548761762848934),(1666,7933050311282242281606),(1668,123709689569481),(1671,14832804046),(1672,959377232287178888),(1675,25389656068923175989297158),(1680,125906363392052),(1682,563012082607030308),(1685,123708011634812),(1686,125908511531209),(1690,140754602025055),(1693,70126147164364874680680500),(1696,132506252222624),(1699,563009333223759925),(1700,563012082606768164),(1709,59928753020936),(1710,123709555384530),(1712,132507191951535),(1715,88512363937800),(1717,1026877343580725289),(1722,463901001746030614),(1724,47833453633555),(1725,463918595274121235),(1726,77078282337941882249027756),(1727,572025875844210733),(1728,454896551404675113),(1736,1085491219550249153),(1738,68010194893611054184792209),(1741,47832447107091),(1746,423386197419933721),(1749,7969898751338826875013),(1753,123709353959557),(1760,347129557624270270462336029041352206762118),(1762,999917878961578119),(1764,123709689569425),(1766,6510329888),(1768,1144037465621504206),(1769,9298240004069145616585),(1774,12885942327),(1782,495452587550908438),(1789,68727664902241),(1791,631425591254415637752457429094),(1792,70125999554385140943749255),(1796,990909029500002437),(1797,963883583378350217),(1799,454892702644117512),(1801,3800484190580187258921),(1803,463901001410486280),(1812,139652204838999),(1816,139101174472756),(1817,7969961814378463568008),(1819,68726255329288),(1831,4612194981816908029993),(1832,69827377856572),(1834,572010485164728400),(1839,16979746868),(1840,6752080344761731047497),(1841,68723436593188),(1842,378340305340129286),(1844,68726725025851),(1847,68727664902229),(1848,360328106927792153),(1849,1148550411634614478),(1857,62129789599789),(1858,14295203927),(1860,30829748429675369062522886),(1861,97314363261008),(1868,3099287214106366590982),(1869,9298240007367076315296),(1871,106114684551229),(1876,56630687752199),(1877,6913015855),(1882,12027736542807803166761),(1883,38083524775852071021019158),(1884,28412966872745219692101636),(1885,4612194980715181809705),(1888,12953329760),(1893,12550701108),(1894,56631627522130),(1907,9076811512942943649942),(1913,495452590168531017),(1914,3800421132487614603289),(1915,508966136890007593),(1916,123705863905296),(1918,1842040971433844782),(1920,3726571094802407170065),(1921,51132190195720),(1923,53331213451272),(1924,98530110949524704778838022),(1925,436889300593090577),(1928,77380660758732454125559833),(1930,243207575561093124),(1933,8523409191831235911890),(1938,4095636587263532916780),(1943,132507192058074),(1954,123709555384467),(1966,69826572320815),(1973,16175079617),(1974,1148550411231912081),(1977,138000991568022),(1978,563017031214505992),(1981,1004423677880828044),(1982,15235211414),(1992,1736791),(1994,76775645023141755612676297),(1996,16577232948),(1998,7969898763983680381079),(2002,62127776047141),(2006,869298093920821393),(2007,4169419075903608659990),(2010,11006279731),(2013,594278926820349147665411408005),(2014,423386197420032007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ac0a980490ec9 0xa43b58085000a 0x76400240858ed6 0x216042876c819f) (w 0xe620084bb0071 0x3442024c0490009 0xfc43bb40d5811a 0x1dbc51b876681b3)) (q (w 0x4f206ec7270eea 0x1643d840eb95f6 0xd601a876c80b3 0xe632880391ce5) (w 0x12057c1fb015d 0x17ac3bb41078246 0x401a8768821f 0x2a940924035810a))) (q (q (w 0x107c63287630202 0x216002876b08ce 0x11043b180d9015d 0x5343b140af810a) (w 0xd429e80af022b 0x2e6a057c0850a2e 0xfcc6a48087148e 0x1dbc3b980dd05ca)) (q (w 0x6c400287750ece 0x145c01a876301b2 0x21e057808500d2 0x12b44e0809b01b5) (w 0x145c01a8441010e 0xbb46874087810a 0xaf446287771c12 0x150c00287630362)))) (q (q (q (w 0x21c2a18115010e 0x21628b8035010a 0xc002810d08e9 0xd4002810d15b2) (w 0x10ac28b80690eea 0xa9a001c263010a 0x21e002810d059e 0x2be233841f1999)) (q (w 0xe001831b0109 0x2163b584670091 0x2a7a06cce8504c5 0xd4002810d02da) (w 0xa1c078808681bb 0x140868eb8810f 0x3c614382a7002e 0x253411480e50651))) (q (q (w 0x5c14286d7010e 0xa1c002810d054e 0xc3b24017806a 0x9ec45d8344822b) (w 0x5360a880048297 0x52c3b980dd0ecd 0x98c00b82db02a2 0x36428b842b0006)) (q (w 0x3ada06cc005022a 0x142398287116e 0x5e215801705d2 0x1dd20a5c1511a21) (w 0x98c03480d9002e 0x1dda00bc0030a2e 0x5c08a8763014a 0x1fc2052c441000a))))) (q (q (q (q (w 0x9d405e81e3019e 0xc0028017014a 0xfd42488e54802f 0x140868dcd0292) (w 0x35fc5a686bf0d3e 0x48a052c4ad063e 0x339c07180a510a6 0x2d346bf8e8910da)) (q (w 0x1a421580050f8a 0x12b418f82871f7a 0x9ec32f40a5806a 0x54416d833b067e) (w 0x12b431984c501e2 0x10ac05280cf800a 0x145c01a80170006 0x27043d140a580d2))) (q (q (w 0x145c01a8017095a 0xcea001c003014a 0xc002815104f6 0x382c1ee823c81b3) (w 0x9942c681ad0a62 0x150422080d9133a 0x16206cc00304f6 0x5c25680d91382)) (q (w 0x5e0528517006a 0x5c0468a610ec5 0xe0018005014a 0x1200bc1510091) (w 0x4540018151010a 0x43dc4003800a 0x1dac02d8e290636 0x1266ee80290006)))) (q (q (q (w 0xea02cc003077d 0x140248059020a 0x1260018517006a 0x16401d88ab0ec5) (w 0x145c01a80030092 0x124423b4003800a 0x1d94002810d08ea 0xf1434240498856)) (q (w 0x4341f48015072e 0x1f143ea8365000a 0x1a400180490212 0x43402a8056802b) (w 0xd43b28767000a 0x5600a80690eea 0x1f4406e88c71009 0xc00288071012))) (q (q (w 0x111468b4057865e 0x3aa4002810d010e 0x824463877280b3 0xa1c0028eb70d6a) (w 0x1643bb8147065e 0x4341b2852500aa 0x10ac0348057000a 0x5403487750ece)) (q (w 0x1db42be834280ab 0x1dac159801500aa 0x11cc05b80e8802b 0x1d94172800500fe) (w 0x1dd400a80490eda 0x54046814b00d2 0x41a00ac76b000a 0x126002812901f2)))))) (q (q (q (q (q (w 0xcb202ac0030ee1 0xd94077402d805a 0x154172876700af 0x54c02440598eca) (w 0x142388763010b 0x1dd400a80590eda 0x543b1405980d2 0x2724245877e802b)) (q (w 0x234172800508e6 0x142398049027e 0x296218876c810f 0x5402c8765010e) (w 0x1202cce85000a 0x2de02c8777118e 0x17342bb8cdd19fd 0x20844f589810956))) (q (q (w 0x1d847dd40d986ca 0x38c06c876681bb 0xd6c0c440f180aa 0x9b40be81e90a9a) (w 0x340788ad11efa 0xc52688b91786 0xb6c16640f1800a 0xd9454f80ef027e)) (q (w 0x2dc07888090fae 0x169c3b680690006 0x1dd40028059002a 0x2340a5401580d2) (w 0x1dac0028059002a 0x1eda02cc93d002b 0x16401a809b0226 0x1660348775002a)))) (q (q (q (w 0x33c3d781130f49 0x44c3b3409b8006 0x54215809b006a 0x1a43ba805900d2) (w 0x1d8c6ee8014806b 0x1401a808d0296 0x1667308766806b 0x1db400284710109)) (q (w 0xd400a805500b2 0x124043886c802b 0x54052800508e6 0x1a43ba8005006a) (w 0x20a43ba40158ed6 0x5600a83be806b 0x1843b240498052 0x12024c04900ab))) (q (q (w 0x98a02cc775191a 0x216220806180c2 0x54002846d002d 0x5400b8004810f) (w 0x21c01d8467002f 0x21e0248005002a 0x143ba88590ed9 0x296235876c8137)) (q (w 0x21c00a8005002e 0x23409240178092 0x1400b810108da 0x47438f4049802a) (w 0xec23381071496 0x1400b81010006 0x18945e1403b802a 0x5c08085f50006))))) (q (q (q (q (w 0x1db2001c015000a 0x38ca043c0490076 0x5c04380031142 0x12401d8015000a) (w 0x14024803b014a 0xf4c6e84003802a 0x2c6c1ab8e090762 0x154131401586f2)) (q (w 0x11b40ef40178882 0x158c393403b88ce 0x25a40078a528093 0x14080841f18f2) (w 0xce2043c0170bea 0x64c5b480030662 0xedc1b0804d0a8a 0x11741e984a107c2))) (q (q (w 0x2eec663837b027e 0x3c001800700ee 0x13600281010bea 0x48203bc0a70e01) (w 0x334006808318b6 0x31e425584c1090a 0x4042fa800f17ee 0x5c043804d000a)) (q (w 0x19dc766876e814b 0x1dc4393808b0ee6 0x3409080770ed2 0x105421284270b42) (w 0x14080804d014a 0x14da026c087002e 0x2c1c3b7825509be 0x75422e83d50ee6)))) (q (q (q (w 0x4042fa800f0006 0x141c585e306f2 0x77c3b28017009a 0x5e014876d010e) (w 0x1db400b803b0009 0x11ac6ca83bc802f 0xef201dc00502a6 0x7401d808f03b6)) (q (w 0x4040d7401d894e 0x5c04285f5000a 0x741728774809b 0x17d4259800305b6) (w 0x54c23581010242 0x4dc3ba401d800a 0x5c042804d003a 0x3dcc37c8772803b))) (q (q (w 0x73c3b781931222 0x1de00182531c1e 0x1d9c03b803b0e4d 0x12cc026801d094e) (w 0x404090804f0bea 0x5c0a9846b010a 0x5e3b28029000a 0x331a00ec08310fd)) (q (w 0xa6002801702a2 0x12343ba82f1099d 0x13ac3658c830c76 0x2b243b48bc7006e) (w 0x35d40cd81cd02c6 0x2fc6508003050e 0x35d40718dab001a 0x11b400b81510ec6))))))) (q (q (q (q (q (q (w 0x1514002807f0006 0x1d8c6b580028077 0xbc001403b8076 0x1dcc3b1802f8af2) (w 0x98c002846d0076 0x1db401487710882 0x12845ae83608053 0x1c445de845d07be)) (q (w 0x17c4236800701fe 0x5ac379400786f2 0x25340c9876f0a66 0x11741a3835901c6) (w 0xc29f81f7076a 0x3400a83790be2 0x11b4003801d1966 0x812003c005001e))) (q (q (w 0xc7c27b82c50056 0xcbc3b78d8101e6 0xf5400b87730642 0xc002800f08da) (w 0xa43b180070eda 0x47c003c44104c6 0x1dc200ac005002e 0x543b9846d005e)) (q (w 0x11041318763000a 0x1c64584800c802b 0x34240028cb308da 0x3aec3ba401d9326) (w 0xf543a283470ede 0x3c236801d0ee6 0x5c00288590006 0x1c00a89931a12)))) (q (q (q (w 0x5c2368844800f 0x77c003c007000a 0x13c1a38f06802b 0x35d4071812112f2) (w 0x140a887670ee2 0x760018007002e 0x1400e803f0ed9 0x47c3b6401d802e)) (q (w 0xa600b8005002a 0x1401484670039 0x1dc40178772803b 0x543b6401d803a) (w 0x1400e846708d6 0x763b1844104c6 0x17c463c8a53015d 0x1dba014c467083e))) (q (q (w 0xa44608a510216 0x3c001810d0ece 0x119c0038017065e 0x110413184c5000a) (w 0xc02c82d9003a 0xa404d80168053 0x31e4773876c8057 0x14233801d0be2)) (q (w 0x1dca017c029083e 0xef44fb89f30cba 0x57c4c78a510ede 0xbc07d876d001a) (w 0x107c6328003002e 0xa40028467003a 0x5600a801d8056 0x1dca014c0170136))))) (q (q (q (q (w 0x543b68017023e 0x743b44015800a 0x540038458803b 0x563b18029003a) (w 0x107c4b48c7914a5 0x77c08085f508ce 0x1c0078005098a 0x48a003c76d002a)) (q (w 0x5c003815f08d6 0x1e00280150202 0x560038e850ed5 0x5e003831b0f75) (w 0x351c1e18d5b1d69 0x12440e181c5089a 0x1b9c6ba894d018a 0x32c436982cf02d2))) (q (q (w 0x25c416c8005021a 0x98c3b28003050e 0x7621580151bba 0xa2c1a888a30321) (w 0x5ac53387130ba2 0xa60018005021a 0x98a00ec01d0ec5 0x844f84017802e)) (q (w 0x22846048129001a 0xc544708851017e 0x11c400182e50632 0x5c3b280050eda) (w 0x5e3b1801d002a 0x1200ec0070ed5 0xae3b7802188a6 0x5ac6c0887315e5)))) (q (q (q (w 0x24f400182d90056 0x2bba017c32f003a 0x24f400182d901ca 0x1940a48a9e8077) (w 0x199c1128699039e 0x6544398d9b02d2 0x25c4002810d0076 0x740178003050e)) (q (w 0x1fc3b7402f865e 0x36443b3403b8ece 0xfb4589403f8ee6 0x6402f8b7f073e) (w 0x1aec3648a79037a 0x44c2fc8321063e 0x14086800305b2 0x642b288788033))) (q (q (w 0x11c4197842b007e 0xc002802f0eda 0x49c01d4019803a 0xc4fb842b021a) (w 0x64002876d08e2 0x212a00cc01d005e 0x57c32e87771366 0x1db43b9800508e2)) (q (w 0x5400b8019005e 0x2444252830a807f 0x1423880030ede 0x1401d87770caa) (w 0xc01f89f70032 0x5c017876d08e2 0x5e3b18015000a 0x3942e888ad01e9)))))) (q (q (q (q (q (w 0x7200cc9e50456 0x301200bc0171f22 0x2fb42ce402f82b6 0x22409088c506ae) (w 0x48a01fc4730077 0x1360a884731f3a 0x1db400a82e50091 0xb478a40498006)) (q (w 0x14940b7824b16fe 0x5c15983650126 0x74002810d05ca 0x256c590402d8006) (w 0x10140da83d907ba 0x162461282ef1046 0x1c3bb877100b3 0x1dcc002807f029e))) (q (q (w 0x5449e8021005a 0x12400e80170eda 0x31c01f87ce805b 0x140a780170006) (w 0xfc014876e807f 0x541728001005a 0xa016c049003a 0x1a0c395403f818e)) (q (w 0x4445bf84c9068e 0xac1f9807d166a 0xacc49e8001021a 0x2b412a803f002e) (w 0x143b6802d1532 0x541728003003a 0xb600a803f0ede 0x17642f382c718a5)))) (q (q (q (w 0xd6c21c88c5001a 0x27c4252803f9e8a 0x140168471002e 0x26cc25a83bc8093) (w 0x1243b7405f8ca2 0xc0028471113e 0xfa016c02d002a 0x129400289f108e2)) (q (w 0x12632989ae807f 0xcd203bc93d0039 0xd1c1ce8b0f06ca 0x43478583f500ca) (w 0x1f600e8003000a 0x1ddc03e80490e5d 0x1dc3b9800510da 0x1db400a802d0042))) (q (q (w 0x20e03b877680fb 0x43440880191de5 0x6600e8003000a 0x43404180590669) (w 0x140a78017000e 0x306c47740598032 0x30447d6827301c6 0x5c002801d0676)) (q (w 0x3f42f08dc08107 0xbd436f89d1036a 0x13c40418305133a 0x20343e188050bde) (w 0x1c03b801900b2 0x66002814f002e 0x53c3bb80490ec9 0x642568773000a))))) (q (q (q (q (w 0x7400a807d0042 0x1403f876d005a 0xac48887268033 0x23ba015c00309ea) (w 0x3eec27882670866 0x343b8809701ba 0x38c07e811b01b2 0x1d9401788b901be)) (q (w 0x24f411984ab0eee 0x16940158021002a 0xb400b807f0032 0x66002801d0eda) (w 0x11cc091865b0d11 0xacc3e287d502a2 0x1f3c08187d68043 0x1d944d7804d0ca6))) (q (q (w 0x143b9802110da 0x7403480170566 0x23cc74f402b8006 0x20040a680650052) (w 0x43e2880b0e7e 0x1efa017c003003a 0x26001872f0012 0x243b988bb135d)) (q (w 0xac017807710da 0x740168069000a 0x1edc429803a8057 0x3a7c070402f829e) (w 0xbc13f804d0f9e 0x5c00187730042 0x53c00e80690002 0xb43b2403b800a)))) (q (q (q (w 0x200c74f80288093 0x74000827f0ca6 0x166002854b029e 0x72c032c1930b55) (w 0xb6c19d823f1502 0x1ffc406816b0052 0x12400a807700b2 0x5c015814f0076)) (q (w 0x143b6802d0002 0x56001801d0032 0x1cc451c866f1801 0x16940018765009a) (w 0x5c00e80690042 0x1244692402b800a 0xbc02687cf02d6 0x5c00280210056))) (q (q (w 0xc00e80690002 0x1cfc78088008043 0x3002015c003146a 0x169439c8a3d0abe) (w 0xb6c106402f8006 0xac0178a6b1736 0x16940018009029a 0x23c2004c76d07e6)) (q (w 0xcec11f8a8100ca 0x152c014865f05b6 0x400b87c51002 0x140a7801d0006) (w 0x393c731841a8057 0x5ac079855915c2 0xac3b783f30006 0x542d280210012)))))))) (q (q (q (q (q (q (q (w 0x1db401680690032 0x12142614009803a 0x6942f98c5700be 0x1dcc3e084eb080e) (w 0x27dc5c685010c72 0x226c3db816b12ee 0x13140018001000e 0xd1c252815308e2)) (q (w 0x144d687c513e2 0x1a40168009002e 0xfc00b4003803a 0xb6c07540078012) (w 0xe3400087bf0052 0x26b40018007003a 0x54c00b89f1094a 0x1da401680050012))) (q (q (w 0x842001c01d0002 0x1fc0c18ab11f32 0xc537841f08ce 0x18cc3318c54800b) (w 0x31ca003c003098a 0x1fc43008003061e 0xfcc77b8557000e 0x1e7403487ed00ba)) (q (w 0xc0f840078856 0x19ec1de81f90013 0x17c42788c131482 0x35ec5e040158006) (w 0x5e1b2831909ae 0x17ac0c28a65034d 0x236a00cc0030096 0x45a00ec3550a76)))) (q (q (q (w 0x860338365008e 0x32014c8a70019 0x32ac17f887b13da 0x13c429e80d3030a) (w 0xae00181830be2 0x1d92016c0030ce9 0xb43ba402f813a 0xfe0018ada8077)) (q (w 0x2dba023cd2d0ecd 0x32b2024c00305f6 0x229c1de800d08fe 0x119c6678a6f1f32) (w 0x160018183000a 0xf92026c00302fd 0x34241d740598006 0xd542a48c2f08de))) (q (q (w 0x1646ee405d8006 0x183c65580d280cb 0x1de00181830076 0x1dac22980570ee1) (w 0x145f1876d05b6 0xac401d804d00ee 0x3ba002c0030306 0xc642c287151dfa)) (q (w 0x1360cd83651416 0x35f42df85571bf5 0x16241e88b9f0bee 0x3094411804b0bd6) (w 0x1ddc00185391826 0x110403f804d0ee2 0x15e2d2803b04c6 0x124407783cd0c2d))))) (q (q (q (q (w 0xd9456085250b8e 0x142c154407d8006 0x186430b82db11be 0x17dc6be85bf0aae) (w 0xf445cf88190d2e 0x17ac2c4836307b2 0x14e461288230096 0x1f1c03e87c11826)) (q (w 0x110403f81d300ae 0x12e001803b04c6 0x1dcc1f9855f1ded 0x19400284530096) (w 0xc25e404b8076 0x1dda025c04b00af 0x11c45aa8ef900be 0x5943b8407d8802))) (q (q (w 0x110403f807d0eee 0x1f0203ecc4d077a 0x12ec0b286510baa 0x1fc0e9807d0f8e) (w 0xc62683bd0882 0x1c9c6e48cde80fb 0x1ddc25d87731222 0x1f46268471077a)) (q (w 0x98c025876d08a6 0x254a002c065000a 0x1d0a025c0030316 0x171c48e4005800a) (w 0xfcc1b28c071582 0x22647928cae80cb 0x34b43e9407d862a 0x20e140807f8fda)))) (q (q (q (w 0x1eda042ca190075 0x34b43e8831b0056 0x31da043c03b0c1e 0x21404387cb0a92) (w 0x20c2d2818309ea 0xa2041c2630006 0x22f40f081bf0356 0xacc2a38ddd04f6)) (q (w 0x145c3b980030306 0x21641f87c08053 0xa40c180150636 0xac3e140158006) (w 0x183c00a88050636 0x1eea00ac0290076 0x54014c31b107e 0x5613180030306))) (q (q (w 0xc5b88e651911 0x4ec18d831f0406 0x21e1f98f5d0af2 0x1d92042c0030109) (w 0x21c18d80850056 0xec0c1860f0856 0x20c3b680030b4a 0x1400a81830052)) (q (w 0xc41f40158006 0xa416980bc8053 0x60c041801503de 0x56001803b000a) (w 0x1dca015c8710075 0x3443e040838502 0xb4c3e387c30032 0xae2043c03b0056)))))) (q (q (q (q (q (w 0x9ec0f081931f6a 0xc07681830a8e 0x20c01480868113 0xc00280150306) (w 0x6410a87f4810f 0x1fec3fb80730f9a 0x54002802b010e 0x7740148764802b)) (q (w 0x54002803b0306 0x1f2a00ac76d0006 0x94400a401993f2 0xa0402e87d28057) (w 0x1ddc01c8770810f 0xc6c10a85470117 0x7e2047c4c5010e 0xaa2022c999008a))) (q (q (w 0xabc0068045052a 0x2e542ab8e5105b6 0x13f43e080d3030a 0x11600181830076) (w 0xe432881730f81 0x22404780450f8e 0xac3b980870a8e 0x98a015c015000a)) (q (w 0xa43dd40398636 0xc0c1803913f2 0x34c03b8e9a808b 0xc0c1803b0c1e) (w 0x24fc25288250ee2 0xc6c3b3821501da 0x131402285a500ba 0x22601487b6810f)))) (q (q (q (w 0x34ec0fa82130079 0x34c03b82af0ae6 0xec30784f10a7a 0xf600185a50306) (w 0x22401e80310109 0x17402280ed010e 0x1401d80150056 0x229a00ac0030306)) (q (w 0xadc061402b8006 0xf60338031822e 0x35e200cc0190f99 0x1b8c3368d9b1e12) (w 0x2d1c03386bb008b 0xc6418a88890756 0x17601d80ed022e 0x1dcc03bc31b0519))) (q (q (w 0x1740a2803b0502 0x17ac2c48448810b 0x21e00185390ff6 0x1a0429c831b0116) (w 0x21477a805d028a 0x1740a280770ee6 0x54002803b0072 0xf6001803c80bb)) (q (w 0x385c0cb81fd074d 0x1dc4042c06715ee 0x13d4041803d0286 0x22e48e8e708113) (w 0x19c70b80850156 0x27e43f540858bf2 0xf4044876d010a 0x98c27a803b0106))))) (q (q (q (q (w 0x19c27a8030807b 0x6da018c0030106 0xef409c80090256 0x12c60983011a1e) (w 0x17c452084f10a72 0x1dac09f87650006 0x263b9803d0062 0x281a018c0470ed5)) (q (w 0x634248803d8006 0xec0048ab300ce 0x5402e80310ed6 0x3c0a004c263000a) (w 0xf0c0454031923a 0x19c01885f911ea 0xc601d85f90106 0x1dc4023cdd30ecd))) (q (q (w 0x9ac01885a50c1e 0x19c7ba404b8076 0x542fc80310096 0xc601d80050012) (w 0x66c6f68d351b49 0x1edc34886530fa2 0x13d43b98073064a 0x14b2025c0ed0882)) (q (w 0x13c45ec8f2f021e 0x11ec3b887730a72 0xe34220810d098a 0x174018804b1dea) (w 0x1ce0028009002a 0x110404381650eed 0x3bd43b8838d0ee6 0x17400a80730096)))) (q (q (q (w 0x12e01880050012 0x13c401d860f0039 0x5411a87710ece 0x169401d80050012) (w 0xc74c401d8096 0x66c7548d9b00e7 0x1f0402887f48107 0x20c02387d11012)) (q (w 0x169401d860f0856 0xc4004805d003a 0x2b9a00ec0150096 0x10fc122848b0abe) (w 0x11ec44c8239068e 0x43426283f314e6 0xc033838d0882 0x24025801d0eda))) (q (q (w 0xec002801500ba 0x1d940f28776808f 0x3bd401880470ee2 0x5402e8009003a) (w 0xc4724005800a 0x1d8c00ac7430013 0xc6002876b003b 0x297a023c0050ec5)) (q (w 0x1ddc2f788831086 0xa4c01d8d21127a 0x11c3b687430006 0x2f8c3a140318062) (w 0x9f453a40318062 0x2f2c69687e70f76 0x12e0018abb0076 0x17e4025867d0fa1))))))) (q (q (q (q (q (q (w 0x12e00181b90076 0x12c04a8d2d0ed5 0x12e086828100fe 0x304345869301ed) (w 0xc7418b81170d76 0xc0338091168e 0x2aec01d842b0eca 0x98c001804b007e)) (q (w 0x12e0188005008e 0xec14081dd0ee5 0x28643b940518062 0x2f2c3fb405d8ee2) (w 0xb7c0e0407f8fa6 0x1fc12a8a9905b6 0x2d1c028828100ba 0xfc14981b90122))) (q (q (w 0xc01d8005008e 0xc0238abb0eca 0x2440108770800b 0x2aec3b240218006) (w 0x6e401080518006 0x11c01f804b000a 0x1f92002c0030062 0x143b440218636)) (q (w 0x1d0c03080568063 0x2dd4147866a807f 0x1b2c01b836d0dc2 0xde2bc819b0646) (w 0x1104002831b11f9 0xfc002805b1c52 0x11040e988fe808f 0xfc3a18003000a)))) (q (q (q (w 0x16c010403f808e 0x8b43da40218002 0xe402d80210f4e 0x863b1803f000a) (w 0x218c3148a1b10ed 0xc01080310916 0x11e1058bf88073 0xc43ba85f90886)) (q (w 0x1d92025c0030072 0x35842e0405d8042 0x2b52030c4d507ce 0x18400186591c62) (w 0x12431581f90c06 0x279c1348659030e 0xe4025856900ba 0x1402040398006))) (q (q (w 0x20e201cc7630072 0xc3ba85f9008e 0x16c3bb803110c6 0x18a41584047800a) (w 0x282024c0030306 0x16cc0dd823f0016 0x21542bb85990776 0x1d9c3b88b5d1f2a)) (q (w 0x41f7840b006e 0x1dcc6018727077e 0x16c0238049091a 0x8401c8031000a) (w 0x1dcc551813f007e 0x16c3bb80310072 0xac2005c763000a 0xc15640218006))))) (q (q (q (q (w 0xe600182aa806f 0xa5a01fc0030551 0xc0ba40478006 0x12e00182928093) (w 0x38c202ec0030529 0xc49840618006 0x20e001893a80ff 0x2ae2042c00313c5)) (q (w 0xc58c40878006 0xce00180328113 0x2efa045c0031701 0xc506408f8006) (w 0x25e00186788127 0x67204dc003196d 0xc409409d8006 0x29600188c88143))) (q (q (w 0x21ea053c00310dd 0xc72f40ab8006 0x2be0018bf8815b 0x2aea05bc003184d) (w 0xc08c40bd8006 0x9e0018026817f 0x3b2a060c0030601 0xc0e940c38006)) (q (w 0x31e00180c8818b 0x602064c0031059 0xc04840cd8006 0x33e001817a8123) (w 0x2a1a068c00302c1 0xc59440d38006 0x376001827081b3 0x10a06fc003171d)))) (q (q (q (w 0x2c3b640038006 0x10e0b1803e8017 0x2a4002c005077d 0xbe01787748153) (w 0xf2005c0a90016 0x2c01883210926 0x1422082630152 0x30401c40058ec6)) (q (w 0xf602e81f88017 0x32054c0570e85 0x40184047808e 0x1dac04980d08063) (w 0x1601880050096 0x20e43b3848b15f1 0xe416d80c7153e 0xc6048804b002a))) (q (q (w 0x1da2049c0d30019 0x33401b40318062 0x1dac018805481a3 0x344008800c8063) (w 0x462fa804b1412 0x1d2a018c0310ed9 0x1eec00480110066 0x1402a80310f7a)) (q (w 0x4610580ae8013 0x31a018c0050edd 0x2400a809117d2 0x1dac3b2876d00aa) (w 0x9ec32c833c8013 0x2ac049401580c2 0x1e40d5820e80c3 0x34601d876880f3)))))) (q (q (q (q (q (w 0x1e4245809d0ee5 0x33c0fc876f15f2 0x334006803900ba 0x1406080ab0052) (w 0x197c2dc81e680f3 0x2b4c6148071013e 0x1e43b380630e4e 0x7e400682610356)) (q (w 0x29c06780cd00ba 0xa406080ab0072 0xe620f860f0c66 0x2824066801f0019) (w 0x34401c8768803f 0xe63b6800900b2 0x2402ec03300b1 0xe63b680050072))) (q (q (w 0x6cc2bb8e8b03cd 0x22031c54306fa 0x44221407180b2 0x4ba008c5f9091e) (w 0x1dcc2bc8a1d063e 0x1dbc1c684ed002a 0x26c0cc4015800a 0xc4203cc27b0cb2)) (q (w 0x6cc03181e707f2 0x1e43b980930a86 0x75c06080150ee2 0x240088775015a) (w 0xc3439340118072 0x1d9c060834f16e2 0x1c400880050ede 0x82008c0090072)))) (q (q (q (w 0x440608763003e 0x172008c76d0012 0x44004876d000a 0xddc00640098ed6) (w 0x268421c8c990546 0x22a008c4731c12 0x150413280dd007a 0x17e44ae8008802b)) (q (w 0x1da47428008803f 0x9a004c0090002 0x22013c9bb0266 0x20c0c74009803e) (w 0x1efc06c87ac803f 0x243b64039800a 0x45c033836e8013 0xf61d580e71af2))) (q (q (w 0x3b45b988890089 0x107c6268f1a808b 0xc6c00e405d88d6 0x2e4200ec0570ed6) (w 0x15e002841f0a6a 0x1d8a00ec01d0e85 0x18e00e831b018e 0x1da2038c12d0011)) (q (w 0xc4585800904a2 0x24017806380c6 0x20e2fc80a280f3 0x24e03181550011) (w 0xd3204dcf6b0011 0x24c3b9409f8096 0x2ef46e28d048127 0x159473740a7961a))))) (q (q (q (q (w 0x45f187688157 0x2b63a180930012 0x31c220831b01b5 0x28c3b840cd8126) (w 0x17e41978055013e 0x1dd204fc0cd0062 0x33622084c502e2 0xc204dc09b00a9)) (q (w 0x17cc06f40838106 0x20c3b287710cba 0x33404f809b0012 0x2b40498009013e) (w 0x27e01a80928137 0x20c01e8b9900e5 0xeac00086c10dd2 0x24418e83170126))) (q (q (w 0xc6c01885f9134a 0x27c056832f00aa 0x334004403d8136 0x63a04fc03d0126) (w 0xe001803f042e 0xfe09e8afd0bce 0x3b0425280c11b22 0x1540048005098a)) (q (w 0x27444ce808680ab 0x12c04187650ee2 0xc09e405580aa 0x1543b44003800a) (w 0x24c000803d013e 0x7c01b403d8136 0xf43b9401f800a 0x6600c87c8806f)))) (q (q (q (w 0x1d9201ec0790ec5 0x1a84024405580c6 0x34ac3b240498ce2 0xf60318009007a) (w 0x32451740638106 0x5dc0e380a7096e 0x18cc2f8854306f2 0x2423480370b4a)) (q (w 0x2203cc0c50ee2 0x86c3b340838532 0x394416d80790106 0x15401880370ab2) (w 0x2aa02ac03d00c6 0x742031c03d0bf2 0x19c0578167049e 0x131403180710032))) (q (q (w 0xc400e8ae30012 0x1d8c01b803d00aa 0x6616d80868013 0xf401885591ca2) (w 0x2bf2004c009006e 0x243b5401d88de 0x58c0104009806a 0x23d472882db167e)) (q (w 0x2401b80310ab2 0x179c00e84388013 0x30425281590006 0x241314003800a) (w 0x2401d8040803b 0xd600487768043 0xee40998377011d 0xef41fe80111342))))))))) (q (q (q (q (q (q (q (w 0x11cc06a808d17b2 0x1dcc3a1801186a6 0x1241f78fa4806f 0x2cf44248e690036) (w 0x13b401b85591516 0x298c5458758806f 0x10fc1de875d068e 0x11bc252843117b2)) (q (w 0x8427680370eda 0x74018800103fe 0x845bd87670012 0x222a01bc7630062) (w 0x1ac036867f0922 0x2a2408b8889002e 0xdac076814503ba 0x3a43b640178012))) (q (q (w 0x3e9201ec009002e 0x15647348049166e 0x2a2c59e88490036 0x1d9c276803d0ab2) (w 0x1d8c0048017042a 0x8400081ff006e 0x6004801d0062 0x5e2f7804b0351)) (q (w 0x402580350116 0x5c025808a8003 0x75c700800c802f 0x6e2438bd91b66) (w 0x53c39380d70ee5 0x10c406a80110eda 0x1d8c02d87430002 0x14c3b34011806a)))) (q (q (q (w 0x46c04b81ad0262 0x1841a4800d00fe 0x54027808100ea 0x17ac02d85410b12) (w 0x124404e4015800a 0x54002876f0ee6 0x443ba80010ee2 0xd402d801d00d2)) (q (w 0x445f1876c8023 0x463a1803500b6 0x113c0c983631639 0x3b437784ab1b4a) (w 0x35e42ff8d9a802b 0x45c44489510112 0x6a01bc0ed028a 0x150c01b876d08de))) (q (q (w 0xe3402d842b0ee2 0xd400e80010ec6 0x1844227401b8022 0x150437784ab1b4a) (w 0x161c741403d81da 0x202c38786bb07e6 0x222416983150432 0x51401b89470632)) (q (w 0x12ba01bc00901da 0x222410c8faf0dee 0x10600480ed128e 0x104199834b1671) (w 0x143b787730ab2 0xf401b87750ece 0x16c21580690ee2 0x7400d80350002))))) (q (q (q (q (w 0x2022008c7630022 0x41a68009002e 0x63b280110096 0x9ec32980c10679) (w 0x463b980350002 0x179c0b182f30139 0x1dd4018800b0052 0x7fc000801d00d2)) (q (w 0x1ff2000c0090022 0x2e00287ad02e6 0xd4000842b00b5 0x4600481fe8003) (w 0x240cd8eab04ad 0x22a409040178002 0x28a00dc70108e6 0x6c07182b90b96))) (q (q (w 0x40cd876500d6 0x6e00880310ece 0x330a014c06b0ec9 0xff43b888a90a7e) (w 0x1d9c2398bd9077a 0x1d0c008801b0052 0x1db4008803b0ee6 0x9a00dc76300b2)) (q (w 0x53c059402788e6 0x22c11b80270e62 0x8fc1298001003e 0x21c16d80910672) (w 0x2dc025801f0046 0x9c3db40298002 0x7c05f80870052 0x4415f80c50142)))) (q (q (q (w 0x6c02580350bde 0x2f5a00dc7430002 0x54c6268d090e2e 0x1f4c62f805e804f) (w 0x213c6268153004e 0x6e00d8035098a 0x1d0a014c5e7003d 0x1aea00dc0110036)) (q (w 0xc5418c8045168e 0x140008033028a 0xd8c0c9819b1bfe 0x22240448d79051e) (w 0xcc07681450756 0x5a01bc0050002 0x37b428c876f1272 0x5e3b8819b1e22))) (q (q (w 0x401980ed0a7e 0x5400b403d800a 0xdc3b28653007a 0x4019806901da) (w 0xd400d8763000a 0x22ba00ac7730eda 0x1cc071804b0326 0xcc07381450756)) (q (w 0x2cea00bc0050002 0x514063876f0922 0x1d9400a80050036 0x1d9c3b68015017a) (w 0x357453182a2802b 0xd400a846f094a 0x240ff87670ee6 0x947bd8b76802b)))))) (q (q (q (q (q (w 0xa8c21e860706be 0x6e0028d0f077a 0x2aac05d80990d99 0x9613b801b080a) (w 0x1ec037802b0019 0x259a006c0c3004a 0x2ddc00d83e1080a 0x940fa8609031e)) (q (w 0x7a00dc0050002 0x403d806f008e 0x1c04393800d0036 0x1343a1877100d6) (w 0x1a43ba838d065e 0x24000876d0442 0x3601a80150ec6 0x6e0008005007d))) (q (q (w 0x8dc39387010165 0x8c19c82bf047e 0x22c37e8695017e 0x2dc0b180a1003e) (w 0x404885ef0096 0x342c887750e86 0x2b7a006c035002a 0x4086829f0172)) (q (w 0x3401a8015001e 0x19c00b8116803f 0x1db40008091002a 0x36006801f006a) (w 0x3045c140178152 0x2b7c3b8813f1462 0x1d943b1829f1dea 0x3c3b58001001e)))) (q (q (q (w 0x3401a8015002e 0x240ff800d00a2 0x54c02f400d8ee6 0x1d0c626847118be) (w 0x5e00680350022 0xef200fc21d1ce5 0x5042528f6d082e 0x19c0768117027e)) (q (w 0x8e00e87630002 0x118c25c85ed00ad 0x5401181fe804b 0x240068035002e) (w 0x1dc45bd876e8047 0x5c00f8005018e 0x340118035002a 0x1d8c70987708047))) (q (q (w 0x7c328800b0002 0x4341c680250ed6 0x3400a803503fe 0x359a005c009002e) (w 0x19c3b28d41014a 0x8c00580350002 0x1dcc0068015002e 0xb9c16f8f248017)) (q (w 0x1dbc2398987130a 0x4c00280010e86 0x43b680690eea 0x3439987ce801b) (w 0x74034877504aa 0x1d8c00280010eda 0x7743ba400d8016 0x1dc5624013805a))))) (q (q (q (q (w 0x24000801303de 0x1eac0ee80da8027 0xce2009c00f0026 0x24400582550032) (w 0x240ff800d0002 0x340138742801b 0x360088767006a 0x2401981dd06e1)) (q (w 0x2c3fd80050002 0x7ba008c009001a 0x2400080050066 0x440638012802b) (w 0x1fca00bc00d0016 0xacc0ee82d10162 0x40488a990592 0x4c00b80050012))) (q (q (w 0x36008800d0016 0x74008c0770ec5 0x84000800b098a 0x1c740654013801a) (w 0xce41648a91045e 0x240008255168e 0xacc0058021001a 0x2d2009c0130122)) (q (w 0x25403b87a505a2 0x8400987cf0cde 0x2c2d2800d098a 0x7fc00280010012) (w 0x140bc400d8012 0x3c00340138012 0x16943ba832f0002 0xe34005876d006a)))) (q (q (q (w 0x2e6c0094007801a 0x43b683f304aa 0x1eb4032807c801f 0x2c1f982551736) (w 0x3c0028001001a 0x34005876d000e 0xcbc5cd8038801f 0x3400583f304aa)) (q (w 0x1db400782b30002 0x1e00481ff000e 0x2022007c6610ee9 0x25e402e83471696) (w 0x7fc3ae87f108e2 0x6a00bc0090026 0x88400b4019894a 0x7fc00780130ab2))) (q (q (w 0x5e004800b000e 0x11c44c382e71e49 0x384c2ac89851cd2 0x6e00787430002) (w 0x5744c382db0031 0x6c3a4872d08e2 0x15641c68255140a 0x5c0188001001e)) (q (w 0x7fc003800d0016 0x24644c2400f8012 0x59c0cd81951cd2 0x95413a81d1039e) (w 0x4004855900ce 0x42009c03b0026 0xec0098001098a 0x1c006800b001e))))))) (q (q (q (q (w 0x22ca007c00903fe 0x463ba864d010a 0xb6c39281570031 0x95419c8be30736) (w 0x440008091071a 0x1c006800b006a 0x1e004800f03fe 0xce40e882db0085)) (q (w 0x12c12a800100ce 0x3c00380010122 0x2a4003c00b001a 0x5474281fe801b) (w 0x1d92007c009001a 0x1ccc0054011800e 0x70c17b8d488027 0x4c127824504ae))) (q (q (w 0x400580ed000e 0x543b6800d0012 0x1d8c0078031001a 0x3e05e80108017) (w 0xbc06d400b8016 0x131400381350882 0x3572008c0090016 0x1edc2378db30052)) (q (w 0x7fc00380030002 0x4e00080090016 0x1400080030f7d 0x4c0338e368007) (w 0x7fc0058003001a 0x240008011000e 0xd2000c42b001e 0x100b6)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h31 h38 h44 h52 h58 h59 h60 h64 h79 h92 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4146,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1079 21),Z2045,(R u121 Z3132 121)⟩,⟨Z181,Z1230,(R u101 Z2311 101),Z3357⟩,⟨Z548,(R u78 Z1538 78),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3765⟩,⟨Z923,Z1809,(R (R Z2827 u39 39) u53 53),Z4023⟩⟩,⟨⟨(R u65 Z65 65),Z1129,(R u121 Z2096 121),Z3186⟩,⟨Z333,(R u10 Z1294 10),(R u78 Z2365 78),Z3488⟩,⟨(R Z613 u74 74),(R u31 Z1571 31),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3871⟩,⟨Z956,Z1846,(R Z2856 u117 117),Z4049⟩⟩,⟨⟨(R u65 Z125 65),Z1187,Z2170,(R Z3259 u95 95)⟩,⟨(R u10 (R u1 Z408 1) 10),(R (R Z1390 u92 92) u95 95),(R Z2432 u79 79),Z3525⟩,⟨Z794,(R Z1656 u95 95),Z2680,Z3917⟩,⟨Z989,(R u38 (R u37 Z1907 37) 38),Z2909,Z4072⟩⟩,⟨⟨Z158,Z1213,Z2222,(R Z3313 u124 124)⟩,⟨(R (R u10 Z484 10) u14 14),Z1507,Z2483,Z3644⟩,⟨(R Z828 u79 79),(R (R Z1763 u97 97) u102 102),Z2768,(R (R Z3964 u15 15) u79 79)⟩,⟨(R Z1037 u92 92),(R u101 Z1999 101),(R u121 Z2941 121),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4153,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1084 21),Z2055,(R u121 Z3144 121)⟩,⟨Z185,(R u57 Z1242 57),Z2325,Z3413⟩,⟨(R Z560 u79 79),(R u78 Z1542 78),Z2583,Z3774⟩,⟨Z928,(R Z1815 u97 97),Z2837,Z4027⟩⟩,⟨⟨(R Z87 u74 74),(R u31 (R u21 Z1140 21) 31),(R u121 Z2109 121),(R Z3205 u122 122)⟩,⟨Z370,(R (R Z1336 u92 92) u122 122),(R u78 Z2374 78),Z3495⟩,⟨(R (R Z617 u74 74) u92 92),(R u31 (R Z1577 u15 15) 31),Z2630,Z3900⟩,⟨Z967,Z1857,Z2863,Z4055⟩⟩,⟨⟨(R u65 Z129 65),Z1192,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3263 u95 95)⟩,⟨(R u65 Z447 65),(R u31 (R u21 Z1449 21) 31),Z2439,Z3560⟩,⟨(R (R Z798 u14 14) u15 15),(R u38 Z1723 38),Z2689,Z3924⟩,⟨Z1001,(R u38 (R u37 Z1912 37) 38),(R u57 Z2924 57),Z4103⟩⟩,⟨⟨Z162,Z1217,Z2254,Z3318⟩,⟨Z520,Z1518,Z2487,Z3651⟩,⟨Z897,Z1775,Z2790,(R (R Z3970 u15 15) u79 79)⟩,⟨(R Z1041 u92 92),(R u38 Z2022 38),(R (R u121 Z2945 121) u122 122),Z4125⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u85 Z1104 85),(R Z2060 u102 102),Z3166⟩,⟨Z191,(R Z1256 u17 17),(R u38 Z2343 38),Z3424⟩,⟨(R u10 Z567 10),(R u78 Z1546 78),(R Z2591 u122 122),Z3822⟩,⟨(R Z934 u81 81),Z1822,Z2841,Z4034⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1156 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3210 u122 122)⟩,⟨Z395,(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R (R Z2408 u15 15) u39 39) u45 45),Z3503⟩,⟨(R u78 Z707 78),(R u31 Z1608 31),Z2643,Z3906⟩,⟨Z971,Z1866,(R (R Z2882 u52 52) u184 184),Z4061⟩⟩,⟨⟨Z146,Z1197,Z2201,Z3298⟩,⟨(R u10 Z463 10),(R u85 Z1481 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3602⟩,⟨(R u78 Z815 78),Z1728,(R Z2697 u124 124),Z3930⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1985 101),(R u57 Z2928 57),Z4107⟩⟩,⟨⟨Z173,Z1221,Z2262,Z3323⟩,⟨Z532,(R Z1525 u14 14),(R u121 Z2516 121),Z3749⟩,⟨Z901,(R (R Z1791 u33 33) u39 39),(R (R Z2802 u102 102) u117 117),(R (R Z3974 u15 15) u79 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u38 Z2026 38),(R u121 Z3039 121),Z4132⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u85 Z1109 85),(R u57 Z2074 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z287 78),(R u121 Z1274 121),Z2358,Z3469⟩,⟨Z596,(R u31 Z1558 31),Z2606,Z3866⟩,⟨Z944,(R (R Z1840 u44 44) u164 164),Z2851,Z4042⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1168 85),(R (R Z2166 u74 74) u122 122),(R u31 Z3227 31)⟩,⟨Z403,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2414,Z3519⟩,⟨(R u78 (R Z720 u74 74) 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2674,Z3910⟩,⟨Z982,Z1870,Z2902,Z4068⟩⟩,⟨⟨Z151,Z1202,Z2218,Z3305⟩,⟨(R u10 Z475 10),(R Z1496 u95 95),Z2475,Z3610⟩,⟨(R u78 Z819 78),Z1754,Z2764,Z3936⟩,⟨Z1022,(R u101 Z1995 101),(R u121 Z2937 121),Z4114⟩⟩,⟨⟨Z177,Z1225,(R Z2273 u124 124),Z3328⟩,⟨Z541,(R u78 Z1532 78),Z2551,Z3754⟩,⟨(R Z908 u17 17),Z1799,Z2811,Z4017⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2031,(R u57 Z3106 57),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4147,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1080 21),Z2046,(R u121 Z3137 121)⟩,⟨Z182,Z1231,(R u101 Z2313 101),Z3384⟩,⟨Z554,Z1539,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3767⟩,⟨Z924,Z1811,(R (R Z2829 u39 39) u53 53),Z4024⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1130 21),(R u121 Z2100 121),Z3193⟩,⟨Z336,(R u10 Z1296 10),Z2367,Z3489⟩,⟨(R (R Z614 u74 74) u92 92),(R u31 (R Z1574 u15 15) 31),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3872⟩,⟨(R Z957 u17 17),Z1849,(R Z2858 u117 117),Z4050⟩⟩,⟨⟨(R u65 Z126 65),Z1188,Z2181,(R Z3260 u95 95)⟩,⟨(R u10 (R u1 Z414 1) 10),(R Z1391 u92 92),(R Z2434 u79 79),Z3545⟩,⟨Z795,(R (R Z1657 u92 92) u95 95),Z2683,(R (R Z3919 u15 15) u79 79)⟩,⟨Z990,(R u38 (R u37 Z1908 37) 38),Z2910,Z4075⟩⟩,⟨⟨Z159,Z1214,Z2250,(R Z3315 u124 124)⟩,⟨Z512,Z1511,Z2484,Z3645⟩,⟨Z883,Z1765,(R u38 Z2769 38),(R (R Z3965 u15 15) u79 79)⟩,⟨Z1038,(R u101 Z2000 101),(R u121 Z2942 121),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4163,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1085 21),Z2056,(R u121 Z3150 121)⟩,⟨Z186,(R u57 Z1245 57),Z2329,Z3415⟩,⟨(R Z564 u79 79),(R u78 Z1543 78),Z2586,Z3818⟩,⟨Z929,(R Z1817 u97 97),Z2838,Z4030⟩⟩,⟨⟨Z88,(R u21 Z1142 21),Z2117,(R Z3206 u122 122)⟩,⟨Z373,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2382,Z3496⟩,⟨(R u78 Z651 78),(R u31 (R Z1578 u15 15) 31),Z2639,Z3901⟩,⟨Z968,Z1858,Z2875,Z4056⟩⟩,⟨⟨(R u65 Z130 65),Z1193,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3292⟩,⟨(R u65 Z449 65),(R u21 Z1456 21),Z2444,Z3598⟩,⟨(R (R Z800 u14 14) u15 15),(R u38 Z1724 38),Z2692,Z3925⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u38 (R u37 Z1913 37) 38),(R u57 Z2925 57),Z4104⟩⟩,⟨⟨Z163,Z1218,Z2256,Z3319⟩,⟨Z521,(R Z1521 u14 14),Z2488,Z3697⟩,⟨Z898,Z1785,Z2792,(R (R Z3971 u15 15) u79 79)⟩,⟨(R u21 Z1044 21),(R u38 Z2023 38),(R u121 Z3036 121),Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1106 85),(R Z2063 u102 102),Z3167⟩,⟨Z247,(R u121 Z1265 121),(R u38 Z2346 38),Z3425⟩,⟨Z570,Z1548,(R Z2592 u122 122),Z3823⟩,⟨Z936,Z1825,Z2842,Z4035⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1158 85),Z2144,Z3211⟩,⟨Z400,Z1341,Z2409,Z3505⟩,⟨(R u78 Z713 78),(R u31 Z1609 31),Z2644,Z3907⟩,⟨Z972,Z1867,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4063⟩⟩,⟨⟨Z148,Z1199,Z2205,Z3299⟩,⟨(R u10 Z469 10),(R u85 Z1482 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3604⟩,⟨(R u78 Z816 78),(R u38 Z1729 38),(R Z2698 u124 124),Z3931⟩,⟨Z1016,(R u101 Z1986 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4110⟩⟩,⟨⟨Z174,Z1222,Z2264,Z3325⟩,⟨(R Z533 u15 15),Z1527,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3750⟩,⟨Z903,Z1796,(R (R Z2803 u102 102) u117 117),(R (R Z3977 u15 15) u79 79)⟩,⟨(R u85 Z1060 85),Z2028,(R u121 Z3040 121),Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1111 85),(R u57 Z2080 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z296 u69 69) u102 102),(R u121 Z1277 121),(R u78 Z2359 78),Z3470⟩,⟨Z600,(R u31 Z1560 31),Z2610,Z3867⟩,⟨Z945,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2852,Z4043⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1171 85),(R (R Z2167 u74 74) u122 122),(R u31 Z3231 31)⟩,⟨Z404,Z1381,Z2416,Z3521⟩,⟨(R u78 (R Z722 u74 74) 78),(R (R Z1653 u92 92) u95 95),Z2676,Z3911⟩,⟨(R Z983 u81 81),(R u101 Z1895 101),Z2906,Z4069⟩⟩,⟨⟨Z155,Z1203,Z2219,Z3306⟩,⟨(R u10 Z479 10),Z1500,Z2476,Z3611⟩,⟨Z820,Z1758,(R u38 Z2765 38),Z3938⟩,⟨Z1027,(R u101 Z1996 101),(R u121 Z2938 121),Z4115⟩⟩,⟨⟨Z178,Z1226,(R Z2274 u124 124),Z3351⟩,⟨Z542,Z1533,Z2560,Z3755⟩,⟨Z920,Z1800,Z2813,Z4018⟩,⟨Z1076,Z2042,(R u57 Z3112 57),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4150,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1081 21),Z2047,(R u121 Z3138 121)⟩,⟨Z183,Z1235,(R u101 Z2317 101),Z3385⟩,⟨Z558,(R u78 Z1540 78),Z2574,Z3769⟩,⟨Z925,(R Z1813 u97 97),(R (R Z2830 u39 39) u53 53),Z4025⟩⟩,⟨⟨(R u65 Z68 65),(R u31 (R u21 Z1131 21) 31),(R u121 Z2102 121),Z3199⟩,⟨(R (R Z352 u69 69) u79 79),(R u10 Z1305 10),(R u78 Z2368 78),Z3491⟩,⟨(R (R Z615 u74 74) u92 92),(R u31 Z1575 31),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3895⟩,⟨(R Z959 u17 17),Z1853,Z2859,Z4053⟩⟩,⟨⟨(R u65 Z127 65),Z1189,Z2185,(R Z3261 u95 95)⟩,⟨(R u10 (R u1 Z415 1) 10),(R (R Z1392 u92 92) u95 95),Z2435,Z3546⟩,⟨Z796,(R Z1658 u92 92),Z2685,Z3922⟩,⟨Z992,(R u38 (R u37 Z1910 37) 38),Z2911,Z4077⟩⟩,⟨⟨Z160,Z1215,Z2251,(R Z3316 u124 124)⟩,⟨Z515,Z1513,Z2485,Z3647⟩,⟨Z894,Z1773,(R u38 Z2770 38),(R (R Z3966 u15 15) u79 79)⟩,⟨(R Z1039 u92 92),Z2009,(R u121 Z2943 121),Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4164,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z1102 u150 150),Z2057,(R Z3155 u117 117)⟩,⟨Z187,(R u57 Z1248 57),(R u38 Z2340 38),Z3417⟩,⟨Z565,Z1544,(R Z2588 u122 122),Z3820⟩,⟨(R Z930 u81 81),Z1818,Z2839,Z4032⟩⟩,⟨⟨(R u1 Z90 1),(R u31 (R u21 Z1143 21) 31),(R u10 Z2124 10),(R Z3207 u122 122)⟩,⟨(R Z375 u136 136),(R (R (R Z1338 u74 74) u92 92) u122 122),Z2388,Z3500⟩,⟨(R (R Z670 u69 69) u79 79),(R u31 (R Z1579 u15 15) 31),Z2641,Z3902⟩,⟨Z969,Z1859,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4057⟩⟩,⟨⟨Z139,Z1194,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3293⟩,⟨(R Z455 u74 74),(R u31 (R u21 Z1458 21) 31),Z2450,Z3599⟩,⟨(R (R Z801 u14 14) u15 15),(R u38 Z1725 38),(R Z2694 u124 124),Z3928⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u38 (R u37 Z1914 37) 38),(R u57 Z2926 57),Z4105⟩⟩,⟨⟨Z164,Z1219,Z2258,Z3321⟩,⟨Z522,(R Z1523 u14 14),(R u57 Z2490 57),Z3701⟩,⟨Z899,(R (R Z1787 u33 33) u39 39),Z2794,(R (R Z3972 u15 15) u79 79)⟩,⟨(R u21 Z1046 21),(R u38 Z2024 38),(R u121 Z3037 121),Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1107 85),Z2064,Z3178⟩,⟨(R u78 Z284 78),(R u121 Z1268 121),(R (R Z2352 u14 14) u45 45),Z3427⟩,⟨(R u10 Z576 10),(R u31 Z1554 31),(R Z2593 u122 122),Z3825⟩,⟨Z941,Z1831,Z2849,Z4038⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1159 85),Z2154,Z3225⟩,⟨Z401,(R u31 Z1352 31),Z2411,Z3506⟩,⟨(R u78 (R Z718 u74 74) 78),(R u31 Z1614 31),Z2645,Z3908⟩,⟨Z980,Z1868,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4064⟩⟩,⟨⟨Z149,Z1200,Z2211,Z3300⟩,⟨(R u10 Z473 10),(R u85 Z1490 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3608⟩,⟨(R u78 Z817 78),Z1752,(R Z2699 u124 124),Z3932⟩,⟨Z1018,(R u101 Z1987 101),(R u121 Z2935 121),Z4112⟩⟩,⟨⟨Z175,Z1223,Z2267,Z3326⟩,⟨(R Z534 u15 15),(R u78 Z1529 78),Z2541,Z3752⟩,⟨(R Z904 u17 17),Z1797,(R (R Z2804 u102 102) u117 117),(R (R Z3979 u15 15) u79 79)⟩,⟨(R u85 Z1062 85),Z2029,(R u121 Z3041 121),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1112 85),(R (R Z2086 u33 33) u45 45),(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R (R Z326 u5 5) u15 15) u39 39),(R Z1282 u81 81),Z2361,Z3471⟩,⟨Z609,(R u31 Z1562 31),Z2613,Z3868⟩,⟨Z946,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2853 u117 117),Z4046⟩⟩,⟨⟨(R u65 Z117 65),(R Z1180 u95 95),(R (R Z2168 u74 74) u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z405,(R (R Z1388 u92 92) u95 95),Z2420,Z3522⟩,⟨(R u78 (R Z723 u74 74) 78),(R (R Z1654 u92 92) u95 95),Z2677,Z3914⟩,⟨(R Z985 u81 81),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u117 117),Z2907,Z4070⟩⟩,⟨⟨Z156,Z1205,Z2220,Z3310⟩,⟨(R (R u10 Z480 10) u14 14),Z1501,Z2478,Z3612⟩,⟨Z821,(R (R Z1760 u97 97) u102 102),Z2766,Z3939⟩,⟨Z1028,(R u101 Z1997 101),(R u121 Z2939 121),Z4116⟩⟩,⟨⟨Z179,Z1227,(R Z2275 u124 124),Z3352⟩,⟨Z546,(R u78 Z1536 78),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3756⟩,⟨Z921,Z1801,Z2815,Z4019⟩,⟨(R u21 Z1077 21),Z2043,(R u57 Z3118 57),Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4152,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1083 21),Z2054,(R u121 Z3143 121)⟩,⟨Z184,(R u57 Z1239 57),(R u101 Z2322 101),Z3412⟩,⟨(R Z559 u79 79),Z1541,Z2579,Z3773⟩,⟨Z927,(R Z1814 u97 97),(R (R Z2832 u39 39) u53 53),Z4026⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1133 21),(R u121 Z2106 121),Z3204⟩,⟨Z353,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u78 Z2371 78),Z3493⟩,⟨(R Z616 u92 92),(R u31 (R Z1576 u15 15) 31),Z2626,(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z962 u17 17),Z1855,Z2862,Z4054⟩⟩,⟨⟨(R u65 Z128 65),Z1191,Z2188,(R Z3262 u95 95)⟩,⟨(R u65 Z443 65),(R Z1393 u95 95),Z2437,Z3547⟩,⟨Z797,Z1712,Z2686,Z3923⟩,⟨Z995,(R u38 (R u37 Z1911 37) 38),(R u57 Z2923 57),Z4078⟩⟩,⟨⟨Z161,Z1216,Z2253,Z3317⟩,⟨Z516,Z1515,Z2486,Z3649⟩,⟨Z896,Z1774,Z2771,(R (R Z3969 u15 15) u79 79)⟩,⟨(R Z1040 u92 92),Z2011,(R u121 Z2944 121),Z4124⟩⟩⟩,⟨⟨⟨⟨Z35,Z4167,Z35,Z35⟩,(R u85 Z1103 85),(R Z2058 u102 102),Z3158⟩,⟨Z190,(R u57 Z1251 57),Z2341,Z3418⟩,⟨(R u10 Z566 10),(R u78 Z1545 78),(R Z2589 u122 122),Z3821⟩,⟨(R Z932 u81 81),Z1819,Z2840,Z4033⟩⟩,⟨⟨(R u1 Z91 1),(R u31 (R u21 Z1144 21) 31),(R u10 Z2135 10),(R Z3209 u122 122)⟩,⟨(R Z377 u136 136),(R (R Z1339 u74 74) u122 122),(R (R (R Z2406 u15 15) u39 39) u45 45),Z3501⟩,⟨(R u78 Z700 78),Z1606,Z2642,Z3903⟩,⟨Z970,Z1865,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4058⟩⟩,⟨⟨Z141,Z1195,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3294⟩,⟨(R u10 Z462 10),(R u31 (R u21 Z1462 21) 31),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3601⟩,⟨(R u78 Z814 78),Z1726,(R Z2695 u124 124),Z3929⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R u38 Z1931 38) u166 166),(R u57 Z2927 57),Z4106⟩⟩,⟨⟨Z172,Z1220,Z2260,Z3322⟩,⟨Z528,(R Z1524 u14 14),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3703⟩,⟨Z900,(R (R Z1788 u33 33) u39 39),Z2797,(R (R Z3973 u15 15) u79 79)⟩,⟨(R u21 Z1050 21),(R u38 Z2025 38),(R u121 Z3038 121),Z4131⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u85 Z1108 85),(R u57 Z2067 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z285,(R u121 Z1271 121),Z2356,Z3428⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u31 Z1557 31),Z2594,Z3854⟩,⟨Z943,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2850,Z4041⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1167 85),(R Z2164 u122 122),(R u31 Z3226 31)⟩,⟨Z402,(R u31 Z1358 31),Z2413,Z3517⟩,⟨(R u78 (R Z719 u74 74) 78),Z1620,Z2646,Z3909⟩,⟨Z981,Z1869,Z2889,Z4067⟩⟩,⟨⟨Z150,Z1201,Z2217,Z3304⟩,⟨(R u10 Z474 10),(R u85 Z1493 85),Z2468,Z3609⟩,⟨(R u78 Z818 78),Z1753,Z2753,Z3933⟩,⟨Z1019,(R u101 Z1988 101),(R u121 Z2936 121),Z4113⟩⟩,⟨⟨Z176,Z1224,(R Z2270 u124 124),Z3327⟩,⟨(R Z538 u15 15),Z1530,Z2548,Z3753⟩,⟨(R Z906 u17 17),Z1798,Z2806,(R (R Z3980 u15 15) u79 79)⟩,⟨(R u85 Z1066 85),Z2030,Z3105,Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1128,(R u121 Z2093 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z332,Z1288,(R u78 Z2362 78),Z3473⟩,⟨(R (R Z612 u74 74) u92 92),(R u31 Z1566 31),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3870⟩,⟨Z954,(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2855 u117 117),Z4048⟩⟩,⟨⟨(R u65 Z118 65),Z1182,(R (R Z2169 u74 74) u122 122),Z3258⟩,⟨Z406,(R (R Z1389 u92 92) u95 95),Z2425,Z3524⟩,⟨Z777,(R (R Z1655 u92 92) u95 95),Z2679,Z3916⟩,⟨(R Z988 u81 81),(R u38 (R u37 Z1906 37) 38),Z2908,Z4071⟩⟩,⟨⟨Z157,Z1206,Z2221,(R Z3311 u124 124)⟩,⟨(R (R u10 Z481 10) u14 14),Z1504,Z2482,Z3613⟩,⟨Z822,(R (R Z1761 u97 97) u102 102),(R u38 Z2767 38),(R (R Z3963 u15 15) u79 79)⟩,⟨(R Z1036 u92 92),(R u101 Z1998 101),(R u121 Z2940 121),Z4117⟩⟩,⟨⟨Z180,Z1228,(R u101 Z2304 101),Z3353⟩,⟨Z547,Z1537,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3757⟩,⟨Z922,Z1808,Z2824,Z4022⟩,⟨(R u21 Z1078 21),Z2044,(R (R Z3129 u45 45) u53 53),Z4144⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
