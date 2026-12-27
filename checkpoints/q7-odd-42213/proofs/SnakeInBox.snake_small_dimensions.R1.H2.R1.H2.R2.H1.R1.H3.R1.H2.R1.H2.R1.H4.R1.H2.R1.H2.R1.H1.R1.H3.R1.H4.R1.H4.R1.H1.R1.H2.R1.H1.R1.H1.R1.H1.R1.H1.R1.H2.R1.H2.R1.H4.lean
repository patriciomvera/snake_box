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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449468967) (lf 981902380739747986) (lf 563017030879117372)) (node (lf 110511187370117) (lf 3691405351) (lf 14832853205) (lf 3178785)) (node (lf 819738705199775878) (lf 11732696719620588355630) (lf 56631493189671) (lf 3219847)) (node (lf 56628003282983) (lf 119311039013061) (lf 140203773255855) (lf 139650057355316))) (node (node (lf 11074117765) (lf 35737416605737) (lf 51682885648454) (lf 69827176546398)) (node (lf 1187857) (lf 105565331554456) (lf 140202699579599) (lf 3195179)) (node (lf 103364831690892) (lf 5704851525) (lf 128108608659657) (lf 139647641436176)) (node (lf 819750800968704134) (lf 565261) (lf 9445818464107210014896) (lf 126456722931776))) (node (node (lf 11208351879) (lf 132503030849681) (lf 119311441764505) (lf 141304224555201)) (node (lf 14161207443) (lf 68723570860085) (lf 141302345441489) (lf 3326271)) (node (lf 15100813465) (lf 56629748359175) (lf 7584194661) (lf 1474612)) (node (lf 8560081976655523119240) (lf 6510223433) (lf 2056419) (lf 138552693194836))) (node (node (lf 40133852274697) (lf 11289668611578937106450) (lf 14967070931) (lf 3350935)) (node (lf 47830433718291) (lf 12953559213) (lf 59380406698052) (lf 3293535)) (node (lf 55528894341157) (lf 1035941177416278150) (lf 62129856897071) (lf 116559507521576)) (node (lf 4094009357) (lf 123709085524113) (lf 8523833403) (lf 139653278580836)))) (node (node (node (lf 1204357) (lf 11879702671) (lf 50583239802948) (lf 139105067180221)) (node (lf 110512261177481) (lf 1107986125593821334) (lf 16980386013) (lf 3178789)) (node (lf 2214797335) (lf 1432213954629124142) (lf 56631426072614) (lf 1179664)) (node (lf 56628540203047) (lf 7969930299079227113608) (lf 1144045712428351662) (lf 117659958689846))) (node (node (lf 1105927) (lf 35737416572945) (lf 122610110881991) (lf 1153061709118619870)) (node (lf 114910844559501) (lf 499771) (lf 53332690051153) (lf 3326251)) (node (lf 120958896783500) (lf 55530236715013) (lf 128108608430249) (lf 100065759117336)) (node (lf 22542605918217) (lf 14027448519) (lf 9445818463007429755056) (lf 116561655005256))) (node (node (lf 13356032135) (lf 132504104607917) (lf 123709622493385) (lf 1157564759124213952)) (node (lf 3556974611) (lf 68723570810925) (lf 9445746397716005126304) (lf 3227975)) (node (lf 106113677861009) (lf 1468229559387742214) (lf 7584194605) (lf 1736788)) (node (lf 163831125229612) (lf 6510223377) (lf 1859763) (lf 126458199326806))) (node (node (lf 79791760533807327459983364) (lf 12550856883) (lf 16846119067) (lf 3293449)) (node (lf 47832446984211) (lf 139100905971885) (lf 130307497681061) (lf 3195235)) (node (lf 10773348927599370608644) (lf 44535120453701) (lf 1648379043718676526) (lf 126455112319016)) (node (lf 15906250925) (lf 1080978823360086160) (lf 16980598971) (lf 138554572243056)))) (node (node (node (lf 2483101701) (lf 16040452239) (lf 120960776315090) (lf 1153060609606779068)) (node (lf 9731940485) (lf 12953510057) (lf 192422991364191) (lf 3309861)) (node (lf 17593863946248) (lf 4362477601) (lf 131407143297191) (lf 105562780467216)) (node (lf 10847144912193109417990) (lf 8560262142083443753096) (lf 62129789829200) (lf 131953610063926))) (node (node (lf 1543626759) (lf 91880723694654925561987088) (lf 9076798002144061571270) (lf 141304359002353)) (node (lf 7674638256168252850316) (lf 12685107355) (lf 53332622934096) (lf 3309875)) (node (lf 53328528744465) (lf 125907571875973) (lf 132506789159081) (lf 117657945423896)) (node (lf 22542538801160) (lf 14966972615) (lf 811091) (lf 126457259802696))) (node (node (lf 40133315338247) (lf 132504104607889) (lf 1008925627905638600) (lf 3187075)) (node (lf 5704458245) (lf 11658900734477227950124) (lf 6913040483) (lf 3162451)) (node (lf 1008911880453030032) (lf 127008023060679) (lf 132507057823917) (lf 1884262)) (node (lf 12483674284) (lf 62128917192721) (lf 17114783959) (lf 125359358771296))) (node (node (lf 110510650499207) (lf 1482805) (lf 68725987057749) (lf 3195157)) (node (lf 10256777044238822162438) (lf 4362559543) (lf 130307497435301) (lf 3211631)) (node (lf 125905424130181) (lf 360328107062231048) (lf 132507192058063) (lf 100067638165556)) (node (lf 15906349229) (lf 5839151123) (lf 1144052860663316666) (lf 15906349229)))) (node (node (node (lf 4630814725) (lf 26941189333009) (lf 1761367) (lf 69827243663455)) (node (lf 96216999387271) (lf 12953493657) (lf 123710025162959) (lf 3260711)) (node (lf 12550627475) (lf 17248559281) (lf 9076843046387410583718) (lf 123154966773776)) (node (lf 100617059360903) (lf 761937) (lf 62129655382064) (lf 116561118134336))) (node (node (lf 10134560903) (lf 97318524493969) (lf 9076798002144061472918) (lf 141304358904001)) (node (lf 188435) (lf 1126003273486450842) (lf 123710025212065) (lf 3326269)) (node (lf 1297089473536073752) (lf 125358554259588) (lf 1080992019110232232) (lf 131951596797976)) (node (lf 11879653541) (lf 14966972559) (lf 2056439) (lf 117661971955796))) (node (node (lf 22541666164741) (lf 3959857203) (lf 14967087323) (lf 3260675)) (node (lf 1243039678253383684) (lf 16980091067) (lf 1876069) (lf 3162463)) (node (lf 29139809902597) (lf 118211393151111) (lf 138554573168812) (lf 98967321215016)) (node (lf 3288702989) (lf 132506252353743) (lf 16577650871) (lf 139653010145376))) (node (node (lf 84122371432581) (lf 32988906012708) (lf 123709890978005) (lf 3211543)) (node (lf 118207768879239) (lf 8523358255) (lf 1062975421309026468) (lf 3342703)) (node (lf 810742502202318980) (lf 114912455614661) (lf 132507191861423) (lf 125356405981236)) (node (lf 3288719399) (lf 14295916691) (lf 68726792364093) (lf 3288719399))))) (node (node (node (node (lf 155655) (lf 385039) (lf 1744981) (lf 68726725247036)) (node (lf 110512261111941) (lf 3691307031) (lf 16980353243) (lf 3211553)) (node (lf 963853893275631750) (lf 1432213955031810102) (lf 61029808136231) (lf 3309947)) (node (lf 30239321546759) (lf 128107668906181) (lf 1144046262788341966) (lf 105565330604086))) (node (node (lf 13221601413) (lf 26941055115281) (lf 51682885648406) (lf 141304358985967)) (node (lf 44533509529617) (lf 100067639099544) (lf 1144037465621479630) (lf 3244331)) (node (lf 120957017735308) (lf 6778593349) (lf 128108608659625) (lf 1245208)) (node (lf 1035923583082487942) (lf 893021) (lf 8892402629997261095088) (lf 131954281152576))) (node (node (lf 13355835527) (lf 97318390276241) (lf 123709622509769) (lf 141303419248833)) (node (lf 12013756563) (lf 35738221977645) (lf 9445746397716005191888) (lf 3350935)) (node (lf 12953329809) (lf 56630687883271) (lf 62129722662957) (lf 1490998)) (node (lf 385069) (lf 7583965257) (lf 2056403) (lf 139652204838996))) (node (node (lf 40134926016521) (lf 12282405043) (lf 16846151899) (lf 3178761)) (node (lf 30238247673863) (lf 139101174472877) (lf 59380406698020) (lf 3318163)) (node (lf 55528894275589) (lf 1035945575462789254) (lf 69826572574767) (lf 117659019165736)) (node (lf 7315365933) (lf 132505178546321) (lf 1702429936701104186) (lf 131956831289446)))) (node (node (node (lf 1204359) (lf 16040468655) (lf 121510599237843) (lf 139104127525053)) (node (lf 110512261243017) (lf 12953510069) (lf 16980353237) (lf 3195173)) (node (lf 1677910025) (lf 1581121) (lf 60480052314150) (lf 92368640737296)) (node (lf 56628540137479) (lf 8560226109437932765320) (lf 1974385) (lf 123157516910646))) (node (node (lf 1543577607) (lf 62126769446953) (lf 119311441649815) (lf 1153061709118554334)) (node (lf 6493974569610265067656) (lf 8254890043) (lf 53332690051105) (lf 3178801)) (node (lf 120958896832652) (lf 6778691653) (lf 132506789388489) (lf 105563317338136)) (node (lf 26940786663433) (lf 14966989007) (lf 1007715) (lf 117661166649416))) (node (node (lf 7305658333200028598407) (lf 132503030833297) (lf 123709622493337) (lf 1157564758318907584)) (node (lf 5704458259) (lf 11658630518499585720364) (lf 9445746397715736690848) (lf 3260743)) (node (lf 123705863905425) (lf 118211393167559) (lf 8389501029) (lf 1753174)) (node (lf 1433773) (lf 62128917192777) (lf 1728691) (lf 131955757547606))) (node (node (lf 79791760605864921497911300) (lf 12282388627) (lf 9224371956933029675162) (lf 3211535)) (node (lf 47832446984199) (lf 16980091061) (lf 130307766132933) (lf 3228003)) (node (lf 99517413531813) (lf 40136939708425) (lf 1648386740367253550) (lf 131952670539816)) (node (lf 12684992677) (lf 1728595) (lf 17114816731) (lf 139654083887216)))) (node (node (node (lf 4630585349) (lf 1071953480082833550) (lf 118761551708356) (lf 1139548160517701820)) (node (lf 11611021453) (lf 12953510041) (lf 192422991355990) (lf 3326245)) (node (lf 10805780631) (lf 35738221944865) (lf 9076870068535266394310) (lf 109960827043856)) (node (lf 127005338443943) (lf 1794255) (lf 62129789829168) (lf 138550679928886))) (node (node (lf 2617434119) (lf 91882494582086001678942224) (lf 8191327264458147414166) (lf 141304359002337)) (node (lf 7674638256168252850312) (lf 16845873339) (lf 53332622934048) (lf 3178813)) (node (lf 53330676293657) (lf 125908377182341) (lf 1080992019110461640) (lf 123155503644696)) (node (lf 26391030841352) (lf 16040714439) (lf 811059) (lf 131954818023496))) (node (node (lf 22541666164743) (lf 8855301943827497320616) (lf 977398781112287384) (lf 3195139)) (node (lf 5704687641) (lf 139101174472891) (lf 194620404039779) (lf 3227987)) (node (lf 1351717) (lf 118210990497927) (lf 139104396091565) (lf 1966192)) (node (lf 1417261) (lf 123709085573321) (lf 17114783927) (lf 126458870415456))) (node (node (lf 92919001325703) (lf 4094074931) (lf 8389402717) (lf 3227925)) (node (lf 100615582834835) (lf 8523358267) (lf 1062977070778040516) (lf 3244399)) (node (lf 125906229502117) (lf 40136872591368) (lf 132507192058031) (lf 105565196386356)) (node (lf 15906218125) (lf 1522263958689046546) (lf 2072701) (lf 15906218125)))) (node (node (node (lf 9463472261) (lf 62125695688745) (lf 52232641470535) (lf 8523833455)) (node (lf 113809185431687) (lf 12148088985) (lf 140202833862871) (lf 3309863)) (node (lf 14698111123) (lf 17248559265) (lf 9076870068535266164902) (lf 125353990062096)) (node (lf 127005875364007) (lf 893009) (lf 141303419363565) (lf 117660629778496))) (node (node (lf 11208302727) (lf 132503030849705) (lf 9076798001593970114710) (lf 141304358772929)) (node (lf 417811) (lf 1548349) (lf 123710025179297) (lf 3211583)) (node (lf 1297089473536073744) (lf 1630279) (lf 1080992018976014504) (lf 138548666662936)) (node (lf 97318121808009) (lf 16040714383) (lf 2023651) (lf 123159530176596))) (node (node (lf 40133852209157) (lf 3557187603) (lf 14832853203) (lf 3293443)) (node (lf 1243039680132431876) (lf 106115557138605) (lf 59930162520101) (lf 3211615)) (node (lf 55528894308389) (lf 127007486173319) (lf 138554371768492) (lf 100066832859176)) (node (lf 7315267629) (lf 123709085573265) (lf 2056315) (lf 126459138850916))) (node (node (lf 92918464454789) (lf 12685058213) (lf 139103322218715) (lf 3227927)) (node (lf 118209782161559) (lf 8523309111) (lf 1062977070777794724) (lf 3252619)) (node (lf 1026915284316102788) (lf 119310502125765) (lf 140203773452495) (lf 126455917625396)) (node (lf 401455) (lf 14698602707) (lf 68727664902236) (lf 401455))))) (node (node (node (node (lf 141838207991812) (lf 909359) (lf 6241820755) (lf 141304224768237)) (node (lf 92919001391241) (lf 30239925518358) (lf 139103322218709) (lf 3244321)) (node (lf 963870385950048390) (lf 1432213955031810094) (lf 60480052543558) (lf 3342715)) (node (lf 56628540153895) (lf 119310502109321) (lf 1080995317645164718) (lf 109963377180726))) (node (node (lf 13221798021) (lf 62125695672361) (lf 47834259308566) (lf 9445881521099734106334)) (node (lf 2951623176328392572936) (lf 105565331456152) (lf 1144036915530088654) (lf 3260715)) (node (lf 120958896832666) (lf 4899512325) (lf 132506789404873) (lf 92369177608216)) (node (lf 1384489) (lf 761869) (lf 9445818464107209818288) (lf 138551351017536))) (node (node (lf 11208417415) (lf 132503030833321) (lf 123709622509721) (lf 1157564759124345056)) (node (lf 14161240211) (lf 68723839311925) (lf 8302034753247350751392) (lf 3162439)) (node (lf 15100813457) (lf 1468220762355195910) (lf 8389533805) (lf 1572928)) (node (lf 483373) (lf 5436416017) (lf 2056371) (lf 123159664394326))) (node (node (lf 40134926082057) (lf 12550840499) (lf 14967070875) (lf 3211529)) (node (lf 47830433718279) (lf 16980123837) (lf 55531914428452) (lf 3342687)) (node (lf 10773132750418941878276) (lf 1035945575865442438) (lf 69826438291503) (lf 123156577386536)) (node (lf 3984766962290204639244) (lf 132506252353681) (lf 17114833147) (lf 138553901154406)))) (node (node (node (lf 9798992004) (lf 11745419407) (lf 121510599237829) (lf 1153060609606910172)) (node (lf 7379454313395251101828) (lf 12282405033) (lf 1826911) (lf 3227941)) (node (lf 18143619768329) (lf 4362575921) (lf 131407277777095) (lf 98965710602256)) (node (lf 10846928735012546469894) (lf 8560262138234951729288) (lf 62129856946257) (lf 125356540198966))) (node (node (lf 2617319431) (lf 62125695639569) (lf 118211661586583) (lf 1153061708850118878)) (node (lf 7674566190327676371080) (lf 483379) (lf 53332689952801) (lf 3211569)) (node (lf 1318945) (lf 125908377215173) (lf 132506789388457) (lf 109961363914776)) (node (lf 26940786647049) (lf 16040730831) (lf 1007699) (lf 123158724870216))) (node (node (lf 1122313) (lf 106114751733905) (lf 119311307448473) (lf 1157563658807279808)) (node (lf 5704687635) (lf 11658900736126696767540) (lf 9445746396616225063072) (lf 3293511)) (node (lf 123708011454617) (lf 127007486189767) (lf 68726792429613) (lf 1835104)) (node (lf 1532077) (lf 53331750363153) (lf 1126035161941164210) (lf 138552827412566))) (node (node (lf 84122371432583) (lf 12550824083) (lf 1810525) (lf 3244303)) (node (lf 10256632912558071889926) (lf 16980091053) (lf 130307766132901) (lf 3309923)) (node (lf 125905692598437) (lf 44535120453641) (lf 1648386740300070958) (lf 138549740404776)) (node (lf 11611185293) (lf 5839167571) (lf 17114816699) (lf 139654889193596)))) (node (node (node (lf 303109) (lf 1450033) (lf 120960574963908) (lf 1153060608667254972)) (node (lf 94567664820356) (lf 12282306713) (lf 123710025195735) (lf 3211559)) (node (lf 14563877001) (lf 35738154827808) (lf 9076870068535266394278) (lf 116557896908816)) (node (lf 127005875314855) (lf 1786062) (lf 508967238280806448) (lf 139650191573046))) (node (node (lf 4764917767) (lf 91882494649641645491191824) (lf 9076798002144061571222) (lf 141304359002305)) (node (lf 7674638256168252833928) (lf 12550824091) (lf 53332622835744) (lf 3244349)) (node (lf 53330676293649) (lf 116561655931012) (lf 1080992019110461608) (lf 125354526933016)) (node (lf 26391030824968) (lf 13893165199) (lf 679987) (lf 138551887888456))) (node (node (lf 40133852209159) (lf 1466419) (lf 1008925627905540248) (lf 3227907)) (node (lf 5704687621) (lf 12685107381) (lf 15504023779) (lf 3277139)) (node (lf 29140078370853) (lf 127007083520135) (lf 139104127590573) (lf 2064508)) (node (lf 3288703013) (lf 132505178595529) (lf 16577781975) (lf 131956428636256))) (node (node (lf 110511187370119) (lf 3557187621) (lf 8389369941) (lf 3277077)) (node (lf 118207768879251) (lf 4362526767) (lf 1062977070778040484) (lf 3260783)) (node (lf 125905692565637) (lf 43985364631560) (lf 140203907735759) (lf 109963242962996)) (node (lf 8707709976289488437388) (lf 14430150867) (lf 68727732019293) (lf 8707709976289488437388)))) (node (node (node (lf 11074084997) (lf 62126769446959) (lf 47834326425623) (lf 8523833439)) (node (lf 113811198713999) (lf 12953395353) (lf 140202833862863) (lf 3326247)) (node (lf 119859250946194) (lf 1153027620096835744) (lf 9076870067985174806694) (lf 126453501706256)) (node (lf 127005338427527) (lf 761925) (lf 132507192107217) (lf 123158187999296))) (node (node (lf 13355786375) (lf 106114751783057) (lf 123709622509781) (lf 141304224686305)) (node (lf 679955) (lf 35738222026805) (lf 141302345474265) (lf 3277119)) (node (lf 10805780625) (lf 56630687899719) (lf 1941613) (lf 139648178307096)) (node (lf 15637749925) (lf 8781650092566125265038) (lf 2023635) (lf 126458065109076))) (node (node (lf 40134925950981) (lf 3959873587) (lf 16846135515) (lf 3318163)) (node (lf 1237015) (lf 12953559221) (lf 55531981545509) (lf 3244383)) (node (lf 55528088969221) (lf 127008023044231) (lf 1957999) (lf 105564391079976)) (node (lf 4094009381) (lf 132505178595473) (lf 8523849851) (lf 131956697071716))) (node (node (lf 110510650499205) (lf 103366241173668) (lf 15101305051) (lf 3277079)) (node (lf 118209782145171) (lf 8523276335) (lf 1892455) (lf 3187075)) (node (lf 1368103) (lf 119311039013063) (lf 140203773452463) (lf 131953475846196)) (node (lf 7449485359) (lf 14430134419) (lf 68727664902204) (lf 7449485359))))) (node (node (node (node (lf 1106053) (lf 11879702695) (lf 6241820741) (lf 139105067180253)) (node (lf 110511187435657) (lf 12282290327) (lf 15101305045) (lf 3293473)) (node (lf 1253401) (lf 1432213955031777326) (lf 60480052543526) (lf 83572547584016)) (node (lf 56627600613383) (lf 8560262142083443769540) (lf 1144046262788145326) (lf 116560447045686))) (node (node (lf 882795696314450053) (lf 62126769446957) (lf 51682885550102) (lf 1153061709118619886)) (node (lf 2951695242168969052172) (lf 105565197238424) (lf 1843297) (lf 3309867)) (node (lf 990895282853200012) (lf 55531042054213) (lf 132506789404841) (lf 98966247473176)) (node (lf 26940786663461) (lf 486439342660157452) (lf 9445818464106941382832) (lf 139650862661696))) (node (node (lf 13355901063) (lf 106114751766673) (lf 119311441666201) (lf 1157564759124345024)) (node (lf 945853788618670227) (lf 68723839311917) (lf 9445746397716005191840) (lf 3211591)) (node (lf 15101075617) (lf 1468229558448218118) (lf 68727060930605) (lf 1638472)) (node (lf 483375) (lf 7584096337) (lf 1859795) (lf 125358687682646))) (node (node (lf 79790579942186610048679940) (lf 12148170899) (lf 14698569883) (lf 3227913)) (node (lf 47832447000599) (lf 12685058221) (lf 59380406452260) (lf 3162467)) (node (lf 10773348923201055662084) (lf 1646665) (lf 1648386740367253606) (lf 125355600674856)) (node (lf 11879686309) (lf 1080987069898670280) (lf 16980599003) (lf 139653412798566)))) (node (node (node (lf 73733) (lf 16040452263) (lf 990910679573217476) (lf 1153060609606910140)) (node (lf 1155085) (lf 12282405017) (lf 69825498701911) (lf 3260709)) (node (lf 2214797321) (lf 4362575905) (lf 131407277777063) (lf 100065222246416)) (node (lf 10847144907794660253702) (lf 8560262142083443769480) (lf 62129856946225) (lf 126456051843126))) (node (node (lf 4764803079) (lf 62126769446929) (lf 122609976533143) (lf 1148555360443678942)) (node (lf 7674638247921714299016) (lf 1007675) (lf 53332555735073) (lf 3244337)) (node (lf 35736342700049) (lf 117111478853765) (lf 128108474212521) (lf 116558433779736)) (node (lf 26391030841380) (lf 14027448463) (lf 1007667) (lf 125357748158536))) (node (node (lf 13745036271623) (lf 132504104607913) (lf 123709622395033) (lf 3162371)) (node (lf 3556974597) (lf 11658900736126696767532) (lf 1859683) (lf 3342663)) (node (lf 123708011454609) (lf 113812943986823) (lf 139104396091621) (lf 1867876)) (node (lf 1532079) (lf 62127843385361) (lf 17114783975) (lf 139652339056726))) (node (node (lf 92918464454791) (lf 837769598330101906) (lf 6510321749) (lf 3178773)) (node (lf 10256777027746147745798) (lf 9298023808194401697964) (lf 128108474179749) (lf 3342691)) (node (lf 125906229469349) (lf 43985364631620) (lf 140203907735783) (lf 139649252048936)) (node (lf 15906218149) (lf 5704933395) (lf 16846119099) (lf 15906218149)))) (node (node (node (lf 565253) (lf 35737416622121) (lf 120960776315076) (lf 2089087)) (node (lf 148437156880390) (lf 12953493673) (lf 140202833862875) (lf 3227943)) (node (lf 972865490711134344) (lf 17248559293) (lf 8781695141208057757862) (lf 117657408552976)) (node (lf 127004935774343) (lf 663621) (lf 62129789599792) (lf 109964048269376))) (node (node (lf 4765048839) (lf 106114751783081) (lf 9076770979996205891734) (lf 141304358904033)) (node (lf 1204243) (lf 16845856923) (lf 53332488618016) (lf 3277117)) (node (lf 1297071879269580816) (lf 125357748953220) (lf 1049465172316979368) (lf 126454038577176)) (node (lf 11879653543) (lf 16040845519) (lf 67076786634802) (lf 139651399532616))) (node (node (lf 40134925950983) (lf 3691421747) (lf 1008925627771322520) (lf 3252619)) (node (lf 1243022086067339268) (lf 139100906021045) (lf 15436906723) (lf 3342685)) (node (lf 55528357437477) (lf 127008023109831) (lf 131957302001836) (lf 2080894)) (node (lf 4094042157) (lf 114912858284177) (lf 16577781943) (lf 138553498501216))) (node (node (lf 110512261111943) (lf 4094074917) (lf 1567320846489067604) (lf 3293461)) (node (lf 100615582834823) (lf 8523358263) (lf 1044961022799544484) (lf 3285391)) (node (lf 125906229436549) (lf 43985364615176) (lf 140203907735727) (lf 123157382692916)) (node (lf 1433647) (lf 14698586323) (lf 68727732019261) (lf 1433647)))) (node (node (node (lf 13221568645) (lf 62125695688721) (lf 52232641372183) (lf 8523735135)) (node (lf 113261375774854) (lf 105565331554472) (lf 140202699612375) (lf 3162411)) (node (lf 12684894363) (lf 1613893) (lf 132506789404901) (lf 131951059927056)) (node (lf 127005875298439) (lf 892997) (lf 9445818464107210014928) (lf 125357211287616))) (node (node (lf 10134610055) (lf 132504104607919) (lf 119311441764553) (lf 141304224686273)) (node (lf 10403111059) (lf 68723839311931) (lf 141302345474257) (lf 3309887)) (node (lf 12953329817) (lf 47833655336967) (lf 68727060930661) (lf 1376296)) (node (lf 15637815465) (lf 1712209) (lf 2023603) (lf 131955623329876))) (node (node (lf 22541666230281) (lf 3691405331) (lf 14832853147) (lf 3326211)) (node (lf 30238247673875) (lf 139101174472885) (lf 59930162274341) (lf 3277151)) (node (lf 29140078338053) (lf 963883583378350214) (lf 69826572574823) (lf 109962437656616)) (node (lf 7315234853) (lf 132506252353737) (lf 8389615675) (lf 138553766936676))) (node (node (lf 92919001325701) (lf 1499191) (lf 139103053766869) (lf 3293463)) (node (lf 118209782145159) (lf 1432179869768663086) (lf 61029808365639) (lf 3195259)) (node (lf 30239724216359) (lf 119310502125705) (lf 131407143362735) (lf 138550545711156)) (node (lf 385063) (lf 14698569875) (lf 68727664771132) (lf 385063))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe523f7c33d0841 0xfb421147f1893e 0x17ec2d684088fe7 0x174425084308feb) (w 0x14242d982848fef 0x1fee19e84268ff3 0x1ff635182fd0391 0x1ffe00286550cae)) (q (w 0x20062df85c90a29 0x9f40b7816b0aad 0x170c31248038b96 0xfdc20848058b7a) (w 0x4ac158811c900f 0x16d421148098246 0x18342e184109017 0x203e2f2860c901b))) (q (q (w 0x17fa408c5d10869 0x16f421c48138bba 0x12641a584338866 0x1a6637b86988873) (w 0x184240ac4d10a09 0x203a40bc5e50c6a 0x1dbc3b687670a9e 0x5343a648198ed6)) (q (w 0x20762f286109037 0x131a40fc2df102d 0x11343dd48218c76 0x112c3d448238f5a) (w 0x1d12411c823089e 0xd4c0254825829a 0x1d7414a87828097 0xa4c14e875a904f)))) (q (q (q (w 0xa443954827904e 0x209e41387290e4a 0x10da414c3510a31 0x1774310482b86a2) (w 0x20be2d68620905b 0x179430748318842 0x20d61a984329067 0x1d1241bc6331039)) (q (w 0x19e40774839827e 0x19e614e873e81df 0xf7c266483b8e8a 0x11b429e8612907b) (w 0x21062a78614907f 0x183a32ec65d0cfd 0x15dc0e8467f8b8a 0x21161a9800c9087))) (q (q (w 0x1aa2423c2df0c21 0x1042354c1c90cc2 0x16cc272484987ea 0x213617586109097) (w 0x19ea427c5e903a1 0x122c208467b8df6 0x1d6414a877090a3 0xa6c147875a8eb3)) (q (w 0x9ac00647598eb2 0x215629f873490a7 0x215e13e85cb0829 0x1dca42cc16f065a) (w 0x139242dc777029a 0x4fc3ce485d89a2 0x5043a6485f8282 0x218e29e861490c3))))) (q (q (q (q (w 0x45a41ac4951069 0x179c23548658282 0x1a9e35381c890cf 0x1622434c4891099) (w 0x46c235486b8766 0x157c282486d87fe 0x32438c4d110df 0x1d2c439c0f901ea)) (q (w 0x3dc079800c90eb 0xd5c1a687aa90ef 0x21ee043811690f3 0xc5243ec12d0629) (w 0xcb427b487f845e 0x220e2f785cc9103 0x1c1a442c5e50c49 0x1bec32a488780c6))) (q (q (w 0x1562444c0050d46 0x222e27984f703de 0x1052446c2e903a1 0xb5c446488f88da) (w 0x224612b8278911b 0x1082449c5ab09c5 0x17a42e64895891e 0xbb40e8426d84da)) (q (w 0x179c436489785b2 0x226e0ad84e49133 0x31a32fc6610cbd 0x16c4270466184ce) (w 0x9a42e6489d8812 0x22860ad81ae913f 0x1732451c5dd0bf5 0x14fc3c848a58bce)))) (q (q (q (w 0xf2c25b48a78f1a 0x22ae1d483949153 0x7a42cf48ad8b4e 0x167c2ad88af8b4e) (w 0x22c62f681d08ab7 0x109a459c2c50629 0x151c2fe48b581ce 0x22e611581b2916f)) (q (w 0x12d245dc0dd0221 0xc9c20448bd87a2 0x23061df84b6917f 0x195632b86550009) (w 0x195e3d7853f0f65 0xdca441c3fb1105 0xc9c3bc48c380ca 0x1aa437c47798eea))) (q (q (w 0x1e341938784918b 0x23261cf85fa918f 0x742465c3bf0b45 0xf2c1ba48cd8326) (w 0x722468c065119f 0xf3425b48899112 0x23561e5836e91a7 0x1382351c6a30391)) (q (w 0xb540e848d78b56 0x16b42ff48d985ce 0x9f246ec40911b7 0x30c13748df8b8a) (w 0x9be048812a8187 0x1c2a470c25504f9 0x13d2385c06500c2 0x11bc20448e38aaa)))))) (q (q (q (q (q (w 0x1944327800491cb 0x194606e84268c9f 0x189a473c0e30221 0xbcc46248e98bca) (w 0x23ae31082050ad2 0x1042476c2570509 0x16d414248ef88da 0xccc27b48f1884a)) (q (w 0x23d629f85fa91e7 0x17fa47bc15b0361 0x92c05848f98b5e 0x23f6199841691f7) (w 0x1dba47bc06511ed 0x173247fc763091e 0x2ca480c3f904d6 0x2b2481c13d07ce))) (q (q (w 0xfd421a490580f2 0xadc15a85cc920f 0x151c16485fc9213 0x241604889049217) (w 0xc52177c2b105dd 0x8bc384490d8452 0x244618f8416921f 0x138a489c3f50825)) (q (w 0x83404f49158b66 0x246603281b2922f 0x246e21285b10a09 0x40a48ec55f0c41) (w 0x74248fc009000e 0x126421849218afa 0xfec24a84309247 0x3f41fe8436924b)))) (q (q (q (w 0x12ec21b49278bb2 0x17c38949298876 0xc7c27c492b80ca 0x24be2688506925b) (w 0x1452498c5b10a11 0x16ac282493389aa 0x24de1ec84ca926b 0x24e61ec84990995)) (q (w 0x24ee24a847d098d 0x147249ec53f0bf9 0x14fc273493f8676 0x250e1e783769283) (w 0xcec28c494580c6 0x134419e8508928f 0x252e2ae85049293 0x18824a6c9310849))) (q (q (w 0x11b4409494f8aba 0x254e21e890692a3 0x10824aac31f09c9 0x183a498c33d1262) (w 0xcf421249578a9e 0x256e320886892b3 0x189a4aec03d0a31 0x257e2e7851d0b82)) (q (w 0xdda4b0c5cf0a31 0x197c0024963863e 0x259624d84328cbf 0x147c4b3c5d50a31) (w 0x18c1bb496989aa 0x25b61e7859892d7 0x25be3f5822d0e41 0x142a4b8c3e10165))))) (q (q (q (q (w 0xd541c74973867a 0x204624d881092eb 0x25de00480070209 0x18ba4bcc55f0b25) (w 0x8a438f497b8aba 0xacc2e6497d8456 0x2606010812a92ff 0x184a4c1c4d10a11)) (q (w 0x18524c2c53d0bb6 0x22c4313498783de 0x262e196817a9313 0x26361ef8525071d) (w 0x263e01d80410155 0x7424c8c4850821 0x144a4c9c2e305a6 0x8b43d1499589aa))) (q (q (w 0xd544c649978e22 0x18a42bb88b0931b 0x16e431649998c5a 0x7b40bd462b8c56) (w 0x8c04a462d8042 0x245e02089169337 0x30a21cc4430871 0x110448940c3856a)) (q (w 0x241609e8904856b 0x1232dc65b0009 0x196400246538ca6 0x196634f81c8800b) (w 0x72234fc6a10391 0x1ac413041c98d4a 0x1a8636983f284c3 0xfca352c6d507e5)))) (q (q (q (w 0x1bac26943f38da2 0x1b4637784d28d63 0x134a369c6e909a5 0x1b9c26946d58dda) (w 0x1b9e38285e289a7 0x178a374c6ff0bc5 0x1bf436245e38e06 0x1b6637e86d88d8b)) (q (w 0xfca32cc6fd0cb1 0x1bf426943f38dfa 0x19c6380867089a7 0x194a345c7010d15) (w 0x1c0434f46538e02 0x1b4e38086d28d3f 0x199a374c7010dd1 0x1bec33946678df6))) (q (q (w 0x1a3637d868c8ce7 0x1b2234bc6fb0d2d 0x1bec35046c98df6 0x1ac637d86b08d43) (w 0x1bd2347c6f70d1d 0x1bdc36546eb8dee 0x1637b80048d97 0x19a20e4c6f70391)) (q (w 0x1b8c33b46698dc6 0x1a1e37186868cef 0x1b82366c6e30d99 0x1b8c32d46e18dc6) (w 0x1b0636186c08cb7 0x1a72349c6c30d25 0x1b0c35c469d8d86 0x180c29e84f88d73))))))) (q (q (q (q (q (q (w 0x105c209846d0b8e 0x1b8e0ad84e68d87 0x1bb60ad884b04f1 0x2632377c49d0729) (w 0xcbc00646f580ea 0x1214208841707f2 0x14ac19683908def 0x175c28c46fb87be)) (q (w 0x1bba37fc1950dfb 0x7c43084701892e 0x170c382c5570e07 0x212e242880d0822) (w 0x26363ba833d0ef5 0x19524cec5e50c51 0x108c21383f1067e 0x1df42af877a933f))) (q (q (w 0x1f8419387b69343 0x1c16382860c9347 0x12744d2c3d90985 0x26a61fc800c934f) (w 0x10524d5c15b04f1 0x16bc4d549ad863e 0x4cc45449af927a 0x138c2d585fa9363)) (q (w 0x26d61e583769367 0x155a4dbc3c7096d 0x7a442749b983de 0x2222427c6150c22) (w 0x7424ddc181030e 0x2d2123c247047a 0x54c31681b5009a 0x37c32a49bd834a)))) (q (q (q (w 0x136c30d85b6937f 0x2f41e385990b2e 0x95417d86a70cb6 0x5740c1817f04fa) (w 0x6d40d9815302ae 0x1714309461b821e 0x18b4049827d0aae 0x15042c849c18256)) (q (w 0xf1c258861f1387 0x271e0c2892e938b 0x2726002867d01e1 0x20fe25b883f0b31) (w 0x272e34f86bb0611 0x12d24e6c5db0c21 0x27462cb89cf8c3e 0x1d3a4e9c22b0629))) (q (q (w 0x32c444461b8c36 0x6cc0ab815d0306 0x186c3a149d5836a 0xf1c4e8461b8516) (w 0xa2c3a1461b8c36 0x275e31a875693a3 0x11bc25b49d98c36 0x1a8a4eec3c713b7)) (q (w 0x32c32a49df82fe 0x14f4419875693c3 0x26724f1c3c70b32 0x11b443149e58ba2) (w 0x279e25b859910c7 0x71e18181c7060d 0x1662181c3c713cd 0x186c4f14307878e))))) (q (q (q (q (w 0x4cc3a2461b93b2 0x278e1e3883e93b3 0x27a64ec89e78bca 0x27a24f5c15304f9) (w 0x276418149e98c36 0x162c25389e90c96 0x17a430843038c36 0x27a60e486b68c37)) (q (w 0x7cc4cd49ed85a2 0x184c09584151382 0x18b413e49ef8916 0x27024f8c48b0256) (w 0x27ba4f9c7090916 0x6941fa89f10b8a 0x9419b49ef8b16 0x10542e2843f04fa))) (q (q (w 0xfd424586110822 0x27d6131827c93e3 0x14224fbc1e313d9 0xd2c3fb49f9830a) (w 0xc0e175830293f7 0x16444c2c9850c41 0x271623789c493fb 0x27fe032832706ed)) (q (w 0x1d3a500c1830509 0x1f405a49c5938a 0x18d418e4a038122 0x2672502c7570e8a) (w 0x8545024a078c6a 0x1642502c12d0456 0x27145024a098a7a 0xe541eb80b4938b)))) (q (q (q (w 0xc0a03ec09100fa 0x27161758749138a 0x281611681430e11 0x2814505c22b0e89) (w 0x283640b8756940b 0x27164e289dd0e91 0xa144dfc0e3137d 0x283c12f80da941f)) (q (w 0x284633981b102ba 0x1642509c0650221 0x27bc3a54a158abe 0x10fc42849c5938a) (w 0xc0c50289c493df 0x271416f8a0a938b 0x14fc27043038606 0x2816096831c938b))) (q (q (w 0xb2a505c5dd1279 0xaac50bc6590d66 0x11c450cc6030bf6 0x1e4c3c68a1b8a7e) (w 0x26da50ec2710516 0x11c44d94a1f88e2 0x89450e4a218a7e 0x2876181822b0436)) (q (w 0x287650e828b0f0d 0x17ec2d781090509 0x11c4510853f034e 0x60c06889e09447) (w 0x16bc2ef82850d46 0x17fc1548a1693c3 0x288c3a749e193c2 0x287c3aa4a238eaa)))))) (q (q (q (q (q (w 0x28443514a239446 0x177c27181ad034e 0x288c3a44a258b56 0x1e6250ec303143a) (w 0x28743d2879f1436 0x9c4115821b044a 0x14fc1834a1b8606 0x288e0e486bc943b)) (q (w 0x28a61548a27860a 0x1d54515ca1d0e9d 0x286e50d8303145b 0xddc15d89f50f09) (w 0x16ac0a981ad127a 0x10fc18f84e109ce 0x14fc1fa8411082a 0x28be011833693eb))) (q (q (w 0x10fc518c12b082a 0xaec09683f51092 0x27d42018a25127a 0x14fc50c846d095e) (w 0x9c4115821b044a 0x10fc20849f58eaa 0x28d61fa87971467 0x27d44dbc473136d)) (q (w 0x286c181874f0eaa 0x286e12e85b693eb 0x1a4251bc5df0bfd 0x17443174a398cb6) (w 0xc0c4fa8a2c9477 0xe1404c80b293eb 0x10540e8800d0702 0x9941338a310822)))) (q (q (q (w 0x244049827d0b96 0xb740a1812b0c5a 0x286423684710f72 0x86c11287170f36) (w 0x9c410a822d0456 0x28743e3853f034a 0xc0c4fa87c70f9a 0x1ab417d869e8133)) (q (w 0x27d60ed8303846a 0x4c409981fb13a2 0x28f631f8752945b 0x28b43ab86351065) (w 0x4cc3a282eb0a7a 0x28b61cd84b69067 0x20ce51688330ea9 0x4b43a9863f0639))) (q (q (w 0x28b6099874505d6 0x28fe13e82630549 0x20cc520c32b1139 0x18fc4f848338132) (w 0x27c616f874913e6 0x28d24f9c131025a 0x27cc09987990916 0x27c24f9c75506ce)) (q (w 0x28d6098812d034a 0xfd424582eb1461 0x4cc0968a350f32 0x291632c86aa9487) (w 0x5c2734a47846a 0x27cc52187549493 0x10c24f9c833034a 0xe52521c5d506a2))))) (q (q (q (q (w 0x10cc23f8a4b8696 0x1e1c1fa843f0822 0x27be1fa89ee949b 0x293e327866f01b5) (w 0x1d241fa843f0869 0xc0a529c5d914a3 0x3745298a4d05ee 0x7540d681fb0222)) (q (w 0xf241cb839b09ce 0x18c44424a4d891a 0x1e542ea856f14a7 0x294252ac7910f1e) (w 0x295408885d901ba 0x138427384d1035a 0x294624683970736 0x295608881ab0509))) (q (q (w 0x124a524c15d1491 0x37c07186530db6 0x139c2d9815d14aa 0x29441cb839b09c2) (w 0x12dc4198099149a 0x1d1a419c9f30966 0x54c4704a4d8782 0x294633a80da91c3)) (q (w 0x223252ac65f0d9d 0x18c44f24a578336 0x295e52b87e694b3 0x18a252dc20f1119) (w 0xbc43534a5d8ba2 0x2932530c65b14bf 0x20ce4f984b71066 0x27ce07f80fd0019)))) (q (q (q (w 0x17ea419c8330ea9 0x1d12526c5dd0a96 0x29960998a6393a2 0x76c08481fb13c1) (w 0x75c0fd8a1893c3 0x9c453289e10c06 0x76c51449e18266 0x75c0fd8a2494cf)) (q (w 0x17fa512c6030bf6 0x76c52385df14ce 0x29345328a2503f6 0x9c4099813113c2) (w 0x3c400080da93c3 0x28960eb860281e3 0x28da520c54b1481 0x235c2fd4a4d857e))) (q (q (w 0x16da533c54b072e 0x299c25b4a6989b6 0x20cc04c89e114d7 0x27860a98a3e9067) (w 0x138a536c0350a11 0xcc5364a6f89a2 0x29c632a86ae94db 0x139a4f8c9f10ea9)) (q (w 0x259a539c3970736 0xc124b3c52506a2 0x15bc2d34a75855e 0x29e626884e094ef) (w 0x1e9453dc88d04f9 0xe5253ec2630516 0x2a0622c8a7f8942 0x1e4c3c1863f0f21)))))))) (q (q (q (q (q (q (q (w 0x19c423780da9507 0x7dc05c82350d5a 0x6b40ae8a7d0222 0x36e138815303aa) (w 0x29f61ce83a309cd 0x29206dc4ab01b6 0x27240188a85874a 0x44453e80b902ba)) (q (w 0x12ac25480db00be 0x36e14587448063 0x28ca543c3990969 0xbac51f4a3387ea) (w 0x2a2e0be82889513 0x2a3607180df0ca5 0x57411a81110d5a 0x2a12547c1d5035a))) (q (q (w 0x37c329866b012e 0x574547811101c6 0x12ac2548a7d035a 0x101c4fa84e08953) (w 0x6b41428a110b66 0x75411a86af034e 0x57411a86ad151a 0xa0c0d849f583aa)) (q (w 0x4c44fa8a7c9423 0x1bcc2b449f583f6 0x9c44fa8a62950b 0x1d0a4fac8330132) (w 0x7ec25440318062 0x171430840318062 0x2a3616f84a984fa 0x20cc04c8031150d)))) (q (q (q (w 0x11bc528403193ea 0x44405c82f30392 0x4cc13881ad02ba 0x20cc53e8221042e) (w 0x18d43d140318062 0x18fc3f549f58c62 0x1fb24fac9f50f4e 0x27d43f487a50c72)) (q (w 0x29461d184e093eb 0x2832543c56f0c55 0x1d14236875505be 0x144a506c8330062) (w 0x15bc2928a8f86a2 0x2a4e31887529523 0x1e4254ac4d114d9 0x295a54bc7950c62))) (q (q (w 0x176413182891526 0x2a5e1858a3f152e 0x23a254cc3f50829 0x12a41448a5714b6) (w 0x1d0c2ec875504c6 0x295e06e89c9152a 0x272454a8a970ea9 0x41c52b80b901ba)) (q (w 0x20cc2368099034a 0x2e40ae81530062 0x283409981ad0222 0x1a8a018c83314fa) (w 0x38c5304a5785e2 0x6b40ae811101be 0xc453e8221042e 0xc650681331066))))) (q (q (q (q (w 0xdd2506c53d0c19 0x75c2fe4a5b80ca 0x17d45344a618a9a 0x29a646b85fc8beb) (w 0x28ce3a38a330e91 0x3254bc0b9149d 0x1945194a9b804a 0x2a7e1e68376953b)) (q (w 0x29862a6889314c1 0xc641984730061 0x239a419c19b0511 0xc43a74aa180a6) (w 0x2a8e00a81b08063 0x1932512c1db1449 0x2a96314862f0ade 0x1660ae80590369))) (q (q (w 0x2a9e1fa843f1055 0x6cc0888033152d 0x9c402c8a9d1553 0x6d2556c46d1557) (w 0xc45564aaf82a6 0x2ac631c831c955b 0x472559c2510639 0x18b40bd81290012)) (q (w 0x2ade11f81d0956b 0x1d22556c46f1559 0x28cc1bb831f1532 0x2ab423684af153a) (w 0x2adc16e831c895f 0x185442685530bd2 0x4b43a982dd0c7e 0x12bc23889d90eaa)))) (q (q (q (w 0x12be04c846d155a 0x10ca54ec0311555 0x54c2734aab891a 0xe5c1cd889c955b) (w 0x2aaa55dc4b71573 0x2aea555c0dd0676 0x2a7654e8abd895e 0x1941938ab906ed)) (q (w 0x5fc2a58a18957f 0x6d40ab81b30266 0x9c44e88ac180ca 0x1f041fa8a309587) (w 0x2b0c09682dd146a 0x2a744ec8a3306ce 0x2752519c031095e 0x286426f88dd0552))) (q (q (w 0x6d40ab81b302fe 0x29960878a65146b 0x1faa562c13304e2 0x2752563c72104a2) (w 0x27440bf8ac705f6 0x28b440b810f0366 0x4c456282dd0eaa 0x26454e8a3313b2)) (q (w 0x29aa4eac4af0062 0x7fc4fb4a33895e 0x27de15481af09ce 0x1b6424982f913d9) (w 0x27dc0ab82d10d66 0x9c418a83970552 0xc43a284b70966 0x2aa2168ca33095e)))))) (q (q (q (q (q (w 0x42c14246d984e2 0x138427385b30352 0xa2c3a183970736 0x27dc02c86d893ef) (w 0x12bc01882d1096e 0xb464fd839480b3 0x221236cc4cf09c9 0x2af402c49f78aea)) (q (w 0x279654089e480b3 0x162519c24103a1 0x10fc1684a8193b2 0x12043ab83f50e8e) (w 0x9c44e88ac10e92 0x2754257827114ca 0xc454080590266 0x1d544f2875685a3))) (q (q (w 0x275404c82d113ea 0x2ca168c0590266 0x3403883950136 0x26f413e82670137) (w 0x1c2418c83e300fa 0x26f632284810e8e 0x26f43a98ab30e11 0x129c4f886170be6)) (q (w 0x100c098812d034a 0x43c51a89d0937b 0x279609982710e92 0x1d4c38482511459) (w 0x26f44f281310eaa 0x2b0c4f849bd85ba 0x2a0416889bd157e 0x275402c812d0262)))) (q (q (q (w 0xc404c81a5095e 0x166318881c8063 0x1d3a04cc0dd1515 0xe6c3fa40318062) (w 0x88435342d1872e 0x66c28a44af842e 0xc43a549bd8ae6 0x275604f80ae8063)) (q (w 0x144c4f2c5c10c5d 0x27c61a885d50ade 0x28b62f286310c51 0x184a51ac3f50875) (w 0x18e44cc4a658bd2 0x92411f89889503 0xd5c28e49898c72 0x2aa60c281b0953b))) (q (q (w 0x10224f8c52513e1 0xfd45214ab387d6 0xcec2194a43887e 0x144c10781d0957b) (w 0x154c2e085e90a32 0x104a55fc6150c22 0x2b0e0048ac1866e 0x146a562c5e90c1d)) (q (w 0x11c0804ac78ae6 0xdca564c4350862 0x17042894acb863e 0x2b3e17584a8959b) (w 0x18ba568c53f0b31 0xf2425b4ad38766 0x2ade1248ab695ab 0x10ea56bc3cd0969))))) (q (q (q (q (w 0x1e4a56cc0dd0676 0x14fc44e4adb88e2 0x18b40904add88e2 0xb1c18a4adf84fa) (w 0x2b8e1a8843295c3 0x2b961c7801f070d 0x17c2573c339070d 0x3fc219445d88ba)) (q (w 0xff40064ae986a6 0x156e2ba855a95d7 0x2bb631685cb04f9 0x2a7a577c6cf0691) (w 0x152c2704a9f80c2 0x62c1424af18646 0x1a8c32d89bf15e7 0x6c0584af58d4e))) (q (q (w 0x127c21840b18166 0x2a462e88a9095ef 0x16ac317855d0a0d 0x17f257cc5ff0bb6) (w 0xecc1b04afb858a 0x2bfe23c839495fb 0x3b2580c0bf0239 0x2b5a33ec0050cfa)) (q (w 0xf4c2654ad78262 0x2c161d883649607 0x23a2583c0750019 0x18f43064b098ba6) (w 0x2c3624684209617 0x1832587c485082d 0x14fc5344b118a9e 0x262258ac3271627)))) (q (q (q (w 0x25724c4c5cf0ade 0xb14589495d8076 0x2c5e07d84349627 0x68a58cc0dd0845) (w 0x2c6e024820f0a22 0x12d258ec63511d1 0xf442cc4b1f8796 0x2c8e1e884b69643)) (q (w 0x2c9601284ef02f5 0x262a593c33d06dd 0xfdc20a498b865e 0x15440b984f49653) (w 0x2cb61e584b09657 0x108a597c4d509e9 0x262c20b4b3187d6 0xb9424588169317))) (q (q (w 0x2cd607384229667 0x2cde07080e50cbd 0x103a59cc31f081d 0x262a59dc449065a) (w 0x10f4424498b8892 0x2cfe0308942967b 0x18525a0c2070345 0x289418a4b43890a)) (q (w 0xf7c2654b45858e 0x2d260738424968f 0x26ba5a5c4d50b99 0x15dc31549af858a) (w 0x2d3e2258410969b 0x2d461ef84430985 0x13225a9c32f082d 0x2d5631e83e587ca))))))) (q (q (q (q (q (q (w 0x15ec5abc34d0a25 0x15bc3124b598b9e 0xf4c2624b5b8b9e 0x17545474b5d8932) (w 0x2d861ec839496bf 0x15d45b1c49d0c55 0x2d9e2ea843696cb 0x18525b4c1ef02f1)) (q (w 0x17544154b6b85ca 0x2db617286109057 0x104a5b7c4f10829 0x122c3094b71865a) (w 0x2b9e5728ae696e7 0x45a5bac5e510d1 0x132a00dc12b0036 0xec421b4b7787b6))) (q (q (w 0x4cc2594b79886a 0x2df61ab87f696f7 0x2dfe21880470869 0x13d21acc3590865) (w 0x11421b4b818a9e 0xefc24684c29707 0x2e1e0308110970b 0x2e261fa844110a1)) (q (w 0x18425c5c31b022d 0x170c5bf4b8d8b86 0x5342634b8f8b72 0x93c2d44b918c82) (w 0x2e5619684169727 0x20d621c88350729 0x2b125cbc3f90821 0x3e41ac4ac58a9e)))) (q (q (q (w 0x3e441a43598932 0x2e660f98558906b 0x13da5cdc3f916e1 0x12544334b9d89aa) (w 0x2e7e320884690cf 0x11aa5d0c04d022d 0xe225d1c4970bd6 0xd4428d4ba58102)) (q (w 0xb1c45b4ba78baa 0x8bc1e78596916f 0x2eae0f885589753 0x165a5d6c3fb16fd) (w 0xb1413c4baf8456 0x2ece1fe882a9763 0x255a5dac2eb1081 0x169a5dbc5e505d6))) (q (q (w 0x19cc35a4bb987aa 0x2ef60a984fa9777 0x14da5dfc5790b41 0xd341c74bc1834a) (w 0x1d41d583889787 0x169a5e2c0f90866 0x1d408b4bc78aea 0x2f2e1b084309793)) (q (w 0x10225e6c44d1729 0x11044244bcf88e2 0x2f4e1fd843497a3 0x13ca5eac5c709e5) (w 0x2da62e384f716d2 0x16625ebc3df0721 0x21025ecc6130a7a 0x17641444bdb8c7a))))) (q (q (q (q (w 0x153c318860c97bb 0x12142074bdf8bca 0x241e2ec890697c3 0x27da334c66900cd) (w 0x1a5c0c849f7893a 0x2f960f6817897c7 0x156e31b83d90ab5 0x2baa5f3c80b0509)) (q (w 0x1754219843506ba 0xbc405c888895d7 0x16825f4c2f5050a 0x185444b85730476) (w 0x2fb61f6842497d7 0xe441d9803d06c9 0x173c2894bef870e 0x145c2ea835e97e3))) (q (q (w 0x17545534bf38a2a 0x227e2eb889e954f 0x2fd62b785cf0a35 0x6325fbc02502f1) (w 0x2fe628285090402 0x12d25fdc4d50dfd 0x1c22086c375021a 0x4cc3914bfd826a)) (q (w 0x74444b8a6497ff 0x33406a865e94cb 0x300e23888dc9803 0x219a602c3f90cc1) (w 0xe52433c47b07f6 0x122c3df4c0787a6 0xe8c2fe4c0981a6 0x12041ca4c0b8bfe)))) (q (q (q (w 0x17441fd8af6981b 0x3ec222843295ef 0x2fee2918bfa981f 0x1a340758a0102cd) (w 0x304635386a30cb6 0xb2413c81df0c05 0xa1401b84249827 0x126c6074c1581d6)) (q (w 0x24ce0cd8932982f 0x238a417c82f0845 0x10fc5b84c1982e6 0x173c4744c1b87ea) (w 0xaec3094c1d8ade 0x166418a846d0a7a 0x8bc1e88135096e 0x2a3e26a8a8e983f))) (q (q (w 0x18aa610c39f06dd 0x10ea611c55d091a 0x123c3104c258b86 0x64c5634c278bba) (w 0x30a62ae8590958f 0x2ee2615c32d0829 0x113c41e4bb98aea 0x30b60f98556907b)) (q (w 0x1842617c5c30829 0x22c08b4c318916 0x30d61d584cc9867 0x24ca5bdc48f16f5) (w 0x4cc18a49338bae 0x218e15d8862986f 0xcd25d9c0f51765 0x111c4154c39804a)))))) (q (q (q (q (q (w 0xfd421e89909057 0x30f624384109877 0x2e6a60ec6311839 0x111c5d94b9b889a) (w 0x1bee22486fa9767 0x269a37ac44f0de9 0x110c5ae49a78c6e 0x2ede3188bb696bb)) (q (w 0x201a563c527158d 0x112437b480788fe 0x290623a8a408def 0x28b241ac4471069) (w 0x7545304a2d8ba6 0x2a962e78aa494c3 0x146a5f5c52717d5 0x2b0a28bc5170b76))) (q (q (w 0xe6455c451b87f2 0x299e1cc8a669573 0x226a168c47505a1 0x12245da4ac389a2) (w 0x12a42e18b6e976b 0xbac24586110c2a 0x30fe2bc839496df 0x6f40dc83810b4e)) (q (w 0x940bd8557066e 0x7bc208841503a2 0x18542e185e90bce 0x122c175884d0952) (w 0x24ac443872c837b 0x22fc43186e28703 0x30b409548878dda 0x2222620c6151257)))) (q (q (q (w 0x7ec15480b914da 0x95c14281af04f2 0x75c13c4c43830a 0x61412b8c43035e) (w 0x13440c281b1001e 0x15aa622c15b1887 0x150e37986a30a86 0x6c2623c6d10b6d)) (q (w 0x2212624c18700a6 0x18dc1f24c4b8c66 0x31360c2828487cb 0x313e2f384831099) (w 0x1092628c3e10999 0xcf4629c3f101c2 0x94277833698ab 0x316619e850498af))) (q (q (w 0xfac4d64c5b89a2 0x317e210836f18bb 0x1794630c5d30b99 0x154c174861498c7) (w 0x319e23d839498cb 0x31a61ef84490985 0x1332635c0e10845 0xf7c2248487028e)) (q (w 0x11b425b4c6d8c86 0xc8c2a084e098df 0xdec2084c718b62 0x10ea63ac41518e7) (w 0xa1263bc5d107f6 0x102263cc0e904be 0x35a63dc4751192 0x5a263ec64f0cde))))) (q (q (q (q (w 0x39c5f34c7f83aa 0x320e24787569903 0x2c7c3a94c858e96 0x32262be8516990f) (w 0x1052645c57d0c5d 0x224c49e4c8d866e 0x12343148c84991f 0x1472648c5c30b7a)) (q (w 0x1eca490c5cf1242 0x131a649c3d1079a 0x11c42584c35986a 0x3a40758c7c992b) (w 0x12243094c9781ce 0x174424d843a9933 0x327621e8be09937 0x327e02280490865))) (q (q (w 0x328601c803d0865 0x24962ea83511249 0xe52651c6cf068d 0x171c20a4ca587b6) (w 0x12d41cc84b2994f 0x196c34d818e9953 0x32b622c84a29957 0x632547c521151d)) (q (w 0x1452657c65b0d36 0x32c626a81950a46 0x4a2465c2151195 0x240108cb3823a) (w 0x7bc0f385a2996b 0x32e63278662996f 0x28e40b34cbb80d6 0x1a8c34b818c9473)))) (q (q (q (w 0x32fe1e58596997b 0xc72660c4830729 0x16cc2834cc38286 0x614663c285198b) (w 0x176407e84349993 0x17143064ccb87fa 0x7cc0f8812a999b 0x3e46508116999f)) (q (w 0x241e07d89069943 0x28e613c80151471 0x33460f881e90639 0x139a669c17509f5) (w 0x1b4266ac32704ee 0x335e19e833f1802 0x21ea66cc16104f1 0x2e463e4cdb888e))) (q (q (w 0x337e226841699bb 0x175c6584ce1865e 0x338e01e835e9963 0x6d2672c51f0a29) (w 0x6144a44ce782b6 0x33ae0c281b299d3 0x24b2591c1311645 0x17c0d9492d82a6)) (q (w 0x33be2e7862699db 0x328a678c06512c5 0xcec3284cf38cbe 0x175c28e86518512) (w 0xa142da8b4899eb 0x13ca67cc0e719ef 0x16da5fbc4f517ee 0x2f42db4cfb87e2))))))))) (q (q (q (q (q (q (q (q (w 0x33fe30e85b699fb 0x2c72680c0e90845 0x18c0d94b1d8b9e 0x341624384c89a07) (w 0x212264ec3f51939 0xb0c66c4849890a 0x1052684ccbd1a0f 0x540b2495592aa)) (q (w 0x7740f184e29a17 0x111c043838e9a1b 0x3be32980ee9a1f 0x2532034ccb900d1) (w 0xc524a6c34301d6 0x1a343514cb983ba 0x6d2689c1651a23 0x33433e4d1580ca))) (q (q (w 0x2e0e0248b829a2f 0xc5268cc8c50ad5 0x56c5374d1b84ee 0x17742fe4d1d8a7e) (w 0xcf408684269a3f 0x123c58f410d8796 0x348e24784b09a43 0x10c1b04d258796)) (q (w 0x34a60648af49a4f 0x123c45a4d2b819e 0x34b612c8278916b 0x260a697ca950cb5) (w 0x12da698c1870686 0x34ce1e08377073a 0xf041918a51096d 0x16c02a8a709a6b)))) (q (q (q (w 0x7fc6764a718466 0x34de23a85fa99db 0x131269cc06506ed 0x7fc0d94d3b87c2) (w 0x1a8c0c186549a7b 0x350607387f29a7f 0x17f26a1c3c70969 0x1a8a6a2c5df0582)) (q (w 0xc9c4e24d478ac6 0x76c2c84d4989a2 0xc8c1b74d4b8b2e 0xbc0168cf69a9b) (w 0x1a7c34a4d4f81ce 0x354e1cc85989aa3 0x15142fd83990b21 0x35466a8818e9aab))) (q (q (w 0x355e1e385450b21 0x356617c82f30d4d 0x356263dc3ed18f5 0x12245b54d5b82aa) (w 0x75413c4d5d8c82 0x35862368d249abf 0x141a6b1c3270dd9 0x35962af891d0b56)) (q (w 0x2b526b3c18518f1 0x8142cb4ad588e6 0x35ae07586549ad3 0x141a6b6c18b1299) (w 0x16626b7c1ff040a 0x111c6194d7183c6 0x35d601b81b29ae7 0x33726bbc347005e))))) (q (q (q (q (w 0x1fcc2108cdd806a 0x1b7c2484d7987da 0x35f6075865e9af7 0x1a9a6bfc6331339) (w 0x196c0ff82a903ba 0x39418a81b3036a 0x5a26c0c1090216 0x6cc0d7810f1972)) (q (w 0x165c1cd85929973 0x1a4465c85031b07 0x360421283430cb6 0x8ac06580d107da) (w 0x197c1a184249b0b 0xac5f64d87966e 0x61e0c383430366 0x1022130c2ad04c1))) (q (q (w 0x1f5a528c32b14a2 0x2b3a6c4c7d9145a 0x16da567c63d0912 0x196c35385df055a) (w 0xab606580d107da 0x1e2a6c5c1ff035d 0x13445284d899b12 0x35d26c7c3ed1b1b)) (q (w 0x2cdc32f842500a6 0x6cc0ff81909aeb 0xd1c2124d918216 0xfb46bb84249b27) (w 0xfb46ba86cf1b02 0x27fa6cac0cb01a2 0x365e6ca8ab99572 0x1d346cccacf0ea9)))) (q (q (q (w 0x1fcc08581b102a6 0x54c6cc8d889b37 0x35646c9810b0362 0x1a540c88d9b091a) (w 0x197c329865b0d9e 0x88406580d107da 0xc440884d89842e 0x36240728d9380a6)) (q (w 0xafc2fe4d899b2e 0x1a8c0d885ab09b6 0x194c34a8191055a 0x34408580e50caa) (w 0x136e10b82210196 0x136c2128d9319e5 0x32c06883ed1b12 0x1d4a26dcab91b2e))) (q (q (w 0x1a546c88d898456 0x27826c8c0e50ca6 0xdc3f481b105d6 0x3654679822b00a6) (w 0xfb46c884251572 0x32c068830b020e 0x136e5208d8f09b6 0x136c099846f1575)) (q (w 0x15342fe44db8e7e 0x2aee195840893c3 0x55c5374d9188de 0xbd417b85430d46) (w 0x34c44e3865505e2 0x34455c8cf28a87 0xc440d94ab98196 0x2ae4550818300a6)))))) (q (q (q (q (q (w 0x2d2406880cb0a86 0x136e26d873f07da 0x6422a1c1fb1a79 0x364e0d881b503f2) (w 0x1e2c23788bf068d 0x28fc14585c512b6 0x108408382eb04fa 0x54c1f68b370d9e)) (q (w 0x34432986951b26 0x3946c7810b01c2 0x11f41ca4b378fe6 0x2cdc52087549b2b) (w 0x365e01b81b0966f 0x36660728053084a 0x109434a810b1b25 0xfb46cc8ab90ca6))) (q (q (w 0x1d126cdc0cb01a2 0x18d43144d9d89b6 0x256c3c5848f0f2a 0xbac13e85bf0b8a) (w 0x1e4a4adc48d0516 0x36744ad8a410516 0x2cdc6c78d9b02a6 0x2cde35d830492b7)) (q (w 0x194c102861f04ba 0x61469889c7050a 0x32c06880e70fe6 0x30542d98a50938f) (w 0xfb45a489c71572 0x136e39f84db12b6 0x2ed24adc5db0c41 0x1f643f589c78c7a)))) (q (q (q (w 0x20dc3a64a518fc2 0x2edc3ca4ab994a2 0x17f25dac78d0f22 0x70c0c84d318bbe) (w 0x364c63f81690366 0xbcc2578d809b37 0x384072865b1b03 0x7140e183089b3b)) (q (w 0x12243a6430982d2 0x1d5255cc2eb1572 0x14041108ab9055a 0xc240d881b50302) (w 0x1d146548d851b3a 0x1a5435d86911b36 0x42408586530cb6 0x39c26d827101a2))) (q (q (w 0x10843f980e501c2 0x19043a642ad87da 0x2ae6145878a8613 0x1fcc07389d10559) (w 0x361617984ae855b 0x36062488d810e89 0x196c36d82ad08de 0x39406880cb0ca6)) (q (w 0x196c36d8d809b3b 0xe5c25b80e50ca6 0xab41f68d9d0812 0x360608480cb01a2) (w 0xc726cec1470e99 0xe7c2044d9f842a 0x368e1cb84b69b43 0x360607389d11b01))))) (q (q (q (q (w 0x35d432f8c7f1b31 0x140467f46938d26 0xc440d9826184c2 0x35da6bac65b19e6) (w 0x35d41a18da58622 0x1a4c36784250222 0x369e28085b69aeb 0x1a446c282611971)) (q (w 0x35d4029865b19e6 0x1b94248874504c3 0x32c34983991a72 0x109413884db01a2) (w 0x101c15683ed1b02 0xbdc3a24cb988de 0xab42488cb91aeb 0x34406586930dca))) (q (q (w 0x11bc1f6827109b6 0x36a62f185b69973 0x196c34a86911b35 0xc8413046918ca6) (w 0xfb406880cb084a 0x32c34986e50922 0x1242130c3ed01a2 0x1d141308d9b85ee)) (q (w 0x360434986e5055a 0x9c426d80d10196 0x9861f68cb90812 0x6d26d5cc290c5d) (w 0x177c16581dd03ae 0x366463f8d769b5b 0x1adc327868f0686 0x1ade34986cf0d66)))) (q (q (q (w 0x1d146d1c1331b45 0xfb465c840904c2 0x30544708d9884c3 0xa1430f8cc491c3) (w 0xb744708cf3030a 0x1b94212849113a2 0x1a4e1f682710d26 0x101c34983991a71)) (q (w 0x1a4a4e8c0d10196 0x32c4e884090642 0x6ca349c3ed01a2 0x18aa4e8c1b118fe) (w 0x1e4c31a8bb51852 0xc125dac28b0f2a 0x16cc12e8507040a 0x33cc35d8185050a))) (q (q (w 0xb745da88e10ca6 0x36b2470c30b084a 0x12dc2fd8603021e 0x1adc1cb839f11c2) (w 0xc841858271084a 0x1a4c247846f0812 0x3440658d8104c2 0x136c1f682ad091a)) (q (w 0x1b6c6cd42618e7e 0x8bc2cc42ad8ca6 0x1a4e4f482ce89b7 0x34c3a046b783ae) (w 0x31ea130c26111c3 0x301c22949e98bba 0x2ed626484c70bce 0x190424482e50c22))))))) (q (q (q (q (q (q (w 0x4cc25b4c29828e 0x278616389e09973 0x1cf439d863316e9 0x1c8a5bac7270e66) (w 0x50441e4cc584c2 0x360624b8394907b 0x36663ab82eb106d 0x1a6c076c65d01d9)) (q (w 0x34c615f8d308cbb 0x366e14c82930ee1 0x1e525f1cbe30d45 0x67c28c4dad851e) (w 0x12a429e8aac9b5f 0x3c5514aad8c2a 0x3c00a81b49547 0x36c407684ae9b63))) (q (q (w 0xbdc33e80350172 0x2e4130874505e6 0x1fcc1f68421006a 0x36ce319886881db) (w 0xa3c6dac5e50f16 0x36b62f98b751b5a 0x98c6dbc5d30511 0x1e4a6dcc73d0e52)) (q (w 0x36b46dc8475051e 0x3c00a81b102fa 0x36b63f980dd1af2 0x2944175863d1559) (w 0x1f52528c7d90fd6 0x2944175883700b2 0x2ab62928bf494a3 0x29446dcc4750ea9)))) (q (q (q (w 0x11b46bc8db10456 0x52c3844dbb880e 0x3b46dd87449b7b 0xa6439440ed84c2) (w 0x364a6ddc28b0506 0x36ec0d84d938d2a 0x9846bc800f002a 0x3b613880ed0fe6)) (q (w 0x1a8a6ddc0350cf9 0x5c66e42198432 0xfb43f984090842 0x3b6076827104c2) (w 0x1d0266ec0d51a2d 0x76c0da4dbf81da 0x1bb40f182ce9b83 0xd468b4dc389ce))) (q (q (w 0x3543f983ed0842 0x37161cc83769a2f 0x3374076827f053d 0x108401a82611b7e) (w 0x1a42076c7f307da 0x1bb2348c017064e 0x218e20486e310c6 0x1a26e3c0d50cf9)) (q (w 0x7840da8dc9814e 0xc9c44341e183ae 0x221e0ad8c4319e6 0x25c0aa81e104f1) (w 0xe5c17e82fb0d46 0x35432a866d0642 0x1ffa6e5c257019a 0x27342db4dcd82aa))))) (q (q (q (q (w 0x75c0d781850da2 0x373413c82bb059e 0x372c204846d05f6 0x345c12b8139110e) (w 0x300432a86850d6a 0x98432080d5019a 0x1fcc1f68421006a 0x36fc076830b0be6)) (q (w 0xd466e40ed8e9a 0x1ff616487fc910f 0xbec6e682790eaa 0x95c07480d50caa) (w 0xd40768dbf1a2e 0x9841f687f30842 0x35e400b88e481db 0x5450849cd87da))) (q (q (w 0x9844e64a11801e 0x75c0d740ed81da 0x1ff417b8283059e 0x1ad417d8dcd04f2) (w 0x95c07480d50caa 0xd413080ed1a2e 0x3b63f983ed0842 0x86c0d982010b29)) (q (w 0x15bc26a8bf08b2b 0x1b542db47fd8a3e 0x345e1728782939b 0x36fe112821b0d45) (w 0x1eb210cc2230431 0x14ac27d42238912 0x12243ce4dcf8a9e 0x7e403481b09ba3)))) (q (q (q (w 0x374e32a86a30432 0x1a42696c2c11a59 0x6ca348c33d06d6 0x374c0d74dc99b92) (w 0x14040d74dd59376 0xb3c37381d70b6e 0x195435a8dd50592 0x2e41308dc69bab)) (q (w 0x1fcc1f68421006a 0x375e0078dc49b8f 0xfb434884091af2 0x376605c867c8d23) (w 0x1fcc1f68421006a 0x113c0a5887a9bb7 0x1ddc39387750e1a 0x36c420482291b5a))) (q (q (w 0x9843488ddb002e 0xd405c80dd01da 0x371c3f983ed0842 0x2942c882348d23) (w 0x1d146cd872290f7 0x1a446e38d9b84c2 0x36b617886e68d23 0xfb40ad8cd70b6e)) (q (w 0x277c0d74dc784ae 0x376e190840893bf 0x2fa26e3c65f1b8d 0x5fc0d74ddd830a) (w 0x3ac06a8dc69bbf 0x12bc4ef4dc781d2 0x95c13c82c3057a 0x36866d0860293bf)))))) (q (q (q (q (q (w 0x9dc6e38de188ea 0x196c32a83ed13be 0x371e07480eb01aa 0x6ca373c2af0dcd) (w 0x11d46ed4de383f6 0x95c66b85b70dce 0xaa46e14cd787da 0xc9c45f8d6308ea)) (q (w 0xfb46e38cd702b6 0x35432a86b50cbe 0x372266bc0e901d6 0x80c6b1c3a50732) (w 0x370c04b8d629b87 0x33cc0c286550cda 0xe941cc887a9ac7 0x25c15785b709fe))) (q (q (w 0x358c0fd81ad1822 0x33cc357866d0746 0x21ee32a86850272 0x1642101c203012d) (w 0xabc11a85b709fe 0x7ec0d68c11014a 0xe5c1cf83a11b92 0x377409c887b0812)) (q (w 0x1abc342825702aa 0xfb46798203030a 0x374a052c6550cda 0x6bc13c81d70552) (w 0x95c6798185014a 0x56c6218cf2814b 0xe7c30140a5814a 0x35466b80a4835b)))) (q (q (q (w 0x29607580e904c2 0x16da1d0c2990e81 0x16bc2fd42af855e 0x2941308d788d5f) (w 0x1a443f983ed0842 0x1a443f98a1101da 0x3b637385b6814b 0x1024348c3970961)) (q (w 0x294373c3ed08de 0x21ee1168136814b 0x2672621caad0fc9 0x2c443c88cd78ba6) (w 0x18c43ea4d638bca 0x2a4c6b14d798c66 0x370e246846d0e9e 0x13cc0f585bb1331))) (q (q (w 0x255c2a7852b1b9e 0xc843a34dc78bca 0xc7c24686311b8e 0x370c204874f0ea6) (w 0x113c5a34dc387da 0x2946e18754968f 0x37262f383949b87 0x13245858dd387b2)) (q (w 0x376e244863d0282 0x153c6ed8c850fb1 0x1cf43f687e10fd6 0x123413084191b86) (w 0x122441e4dc3814a 0x365e0178d96907b 0xfb4318832b10c5 0xac0d84ddb8ea6))))) (q (q (q (q (w 0x376e6ed87549bcb 0x18f4431883d1345 0xcc6f2483d89b2 0x1f62431cd97084a) (w 0x1fb43f5883d1b22 0xfb46e18ddb0e7a 0x374c264483d84c2 0x2d1c3d782231622)) (q (w 0x1c8c3a681410c7a 0x2c424d1c3210447 0x1c6c1ec8b479b92 0x18f46de8b550992) (w 0x36444b582229b23 0x11b4052848d04c2 0x1c8c3a683ed0812 0x12344d184090732))) (q (q (w 0x98441e80a5091e 0x88e3aa875307da 0x56c41eca7d1575 0x1e72111c3ed0446) (w 0x16624d1c63d0c7e 0xe8c6a94d97873e 0x370e2e986289aa7 0x335e3ab8cd70e85)) (q (w 0x1d5a010c02117c9 0x335c3a68be58c66 0x365a66bc755091a 0x23941158dd3878e) (w 0x187c5d74ddb87da 0x354c66b8409072e 0x2941f6822b1bb6 0x174c50342238446)))) (q (q (q (w 0x18d432087d899af 0x122440e4de58e8a 0x379e50385d31a2e 0x1cf46f4c2930f29) (w 0x379e3a2874d1bce 0x1e4a6f5c489098d 0x37b63d2873b0526 0x12346f68de51bcd)) (q (w 0x321431a87449bcf 0x37be2e987429bdb 0x3214503c745140e 0x10646f38755091a) (w 0x379e11180a504c2 0x1d0a6f8cc290e65 0x1d146f88df38526 0x123413084190806))) (q (q (w 0x379c052848f0446 0x3a421242238eaa 0x16dc6ad8dac9bcf 0x277c0aa8ddd0da2) (w 0x33432a865b1802 0x3541f68257182a 0x36b60c28cf29ab7 0x1b440764df1850a)) (q (w 0x37d612b850b01db 0x30046fbc6e50921 0x55417d87fe9bf3 0x61430f850a8fff) (w 0x70c04b81e09bf7 0x1b442db82ab059e 0x372c6fc40979bf6 0x33432786810272)))))))) (q (q (q (q (q (q (q (w 0x61430e8c4683c3 0xdbc04b42ab850a 0x1ffc13c82ab083e 0x10241cc8df90272) (w 0x1a046008d5b03c2 0x194c335864f0d66 0x305406a80a5019a 0x98411183ed04ae)) (q (w 0x10941418df4812f 0x5546ee83470ace 0x1b3c32d8ddb13be 0x1024190848f0df2) (w 0x33432a8c0108de 0xfb412b8c1501aa 0xb3e20f8df083c3 0x3b22b3c56f19dd))) (q (q (w 0x21ec2cc40ed84ae 0x142c102856b13ba 0x78416780ed030a 0x10241908397073e) (w 0x1a0404b848f08de 0x334600864f0df2 0x305406a80a504c2 0x25e11183ed04ae)) (q (w 0x173c30884890fa5 0x20f2076c5e50c52 0x25e04b815b07da 0x16bc203839f0c01) (w 0x11d420441e184e6 0x7861f681e10447 0x3392139c2c50359 0xb3e2e784d50ade)))) (q (q (q (w 0x33ca300c2770c05 0x109413b82c11baa 0x9cc190867d1bc2 0x33406a8c0113d2) (w 0x78620383ed03c2 0x78443182770359 0x98404b83ed080e 0xcfc02b837283c3)) (q (w 0x25c0f082228cd7 0x61428541e187da 0x8646ef86a68447 0x180c09b82770582) (w 0xe5c1cf84b71826 0x1ace37282570922 0x1ffe0bf81fb035d 0x11d420482730d65))) (q (q (w 0x196c32a89e90d02 0x9840668c010c9e 0x305406a8097014a 0x25e0f083ed04ae) (w 0x78630c855f1399 0x1d043a1828f0e45 0x312a30cc09704c2 0x13ca359c5cf0afa)) (q (w 0x97c67f483d8a3e 0x1e7c2a787a290f7 0x6c24e6c8470c1a 0x31e432f80190026) (w 0x1ce414c87a293bf 0x33ca4e6c9cd1346 0x1e9a623c0170642 0x2742672c73d0532))))) (q (q (q (q (w 0x356e0c18cff805e 0x3ac0c18cff0849 0x1d0267fc68b0ca6 0x8ac2cc4dcb812e) (w 0x376e0c283469bab 0x88c6eec55d0c55 0x378619083469bbf 0x3a463c8425030a)) (q (w 0x1b7c67f86cb0006 0x2941f684910db6 0x37c630c8017012e 0x11b4528822b1aa5) (w 0x372c6f883ed0812 0x294630c82f70eaa 0x3b42e782eb0ef5 0x33943c040ed933a))) (q (q (w 0x379424680ec8ef7 0x146bd40ed8ef6 0x6141a18c7919cb 0x1092076c01701da) (w 0xfb40768dcb992e 0x135441e40ed802e 0x8640ea8a46907b 0x35dc12e868d03f6)) (q (w 0xc8460a88631ab6 0xfb467f86c7188e 0x1b346f04df1802e 0x37c4001887b0daa) (w 0x1a346df4df587da 0x30546ad8d7704ba 0x311c1908df98d8e 0x311e00b83ed19fe)))) (q (q (q (w 0x1a8c6df85490b25 0x5fc30f82fb0d62 0x37d46238c7910f6 0x1d026fac0ed07da) (w 0x11b43bd8745103e 0x98405280ed0812 0x17cc52883ed0c32 0x325a076c1a5012e)) (q (w 0x186404b84251422 0x286a3bdc3ed034a 0x1b3435386d30bc2 0xd1c0fd82250d8e) (w 0x33ca508c0011b62 0x28465088cff1bf2 0x286e3358dd718f9 0x176c6ebc2810b6d))) (q (q (w 0x6c436389cd0da6 0x40078015068e 0x7ec0ea86a28003 0x356c6bb825d0d1a) (w 0x33cc3638c1510c6 0x286c508800119fe 0xfb4204846d01da 0x17cc30c8a510ef6)) (q (w 0x60d28261012e 0xddc0d581a903c9 0x1aa436682cd068e 0xe941d183990d72) (w 0xaac0bf82fb0daa 0xc05d8c7910f6 0x3b404b8a510002 0xfb42f986190812)))))) (q (q (q (q (q (w 0x694052877b083e 0x36446a9877c8003 0xddc4b58c790356 0x113c1df87751436) (w 0x216c3208b910992 0x43bb87270ee6 0x12341f6840908da 0x294413080970c32)) (q (w 0x60d280a50be6 0x400b8df51b95 0x98404b861907da 0x69405285f314a2) (w 0x3b65518c7c8003 0x7960c28c79129a 0x186413080970002 0x9741574001834a))) (q (q (w 0x16640fe856c8557 0x5c63e42af8b22 0x6941308097059b 0x10946238df08d73) (w 0x25c1f686b901d6 0x16da35cc1a50c32 0x1b4c36086d594ea 0x5fc6f086c70d9e)) (q (w 0x3a405d8c79084a 0x18641f686b90006 0x6940528001091e 0x31e44a68c7c8d73) (w 0x5c0c2809704c2 0x239435c81a50c32 0x12da35cc00107da 0x10941cb83211b4a)))) (q (q (q (w 0x33fc36382cd01d6 0x1864130809707da 0x101c00086b9034a 0x1ba42db42cd802e) (w 0x1b1c6f046e98da6 0x2ec21282f10dd2 0xfb4166800301d2 0x424785f30c32)) (q (w 0x239435c81a5014a 0x18640f2800107da 0x60d28261012e 0x197c0bf80bb0da9) (w 0x796360801713be 0x325c0f28ca30849 0x31ec2d785ab182a 0x25c1f683210eaa))) (q (q (w 0x694052848f0002 0x1a3c0b442cd802e 0xb3430c46b98cea 0x2f3c3aa42cd834a) (w 0xb3600083ed059a 0x1094019802b13a1 0x1b064318c7f1aee 0x166236ac1a50c31)) (q (w 0x1ba62c8856d0436 0x1b4c36586c103c9 0x1b6c36f86e50d16 0x1d520f2c0170922) (w 0xe7c0f286c19146 0x25c05283ed0642 0x1b541668001034a 0x46dc41e5880e))))) (q (q (q (q (w 0x7961f681e50812 0x31fa166c2cf0e6d 0x19d443181870d1e 0x25c1f680d718fa) (w 0x1c8a0c3c1a504c2 0x25c6cd46759036 0x984076468f834a 0x31e44a681a5012e)) (q (w 0x3b634781e5030a 0x61a0f2cdbf0b2d 0xc3c30141879ace 0xe5c1cf84b70d97) (w 0xfb42388bcf0ef7 0x1ae406b481b81da 0x35ea35cc00310c6 0x31f463c817f0392))) (q (q (w 0xb1c0d641c98d72 0x5c526881b0392 0x1b5413080970812 0x69405283ed01da) (w 0x1a9a0e4c9e908ea 0x15bc5f846b985ea 0x37543da87e90a42 0x13541cb8321073e)) (q (w 0x61c21287e50676 0xfb42048017192e 0x1fb43ef8619012e 0x2940768a51091e) (w 0x11bc0e48001034a 0x69407681c914a2 0x1e72076ca410003 0x61e39987770532)))) (q (q (q (w 0x20e4c02b0365 0x18661f684090656 0x363c000481b88de 0x21ee076875490b7) (w 0x206c1308097030d 0xa645da4187834a 0x21ec0c38641173e 0x11b424684190806)) (q (w 0x206c05286750c32 0x29f20c3c1a504c2 0xddc50d8c790352 0x113c1df87750ef2) (w 0x1dfc3208b910992 0x19d40c387770e4e 0x13642468261012e 0x1a3c30c846d01da))) (q (q (w 0x694052881b0002 0x333c2ab40018e8a 0x2aea02cc0590c26 0x179402c409787da) (w 0x113c6f5405985d6 0x1d442e7899c81db 0x206c3a687570c66 0x294246887b10b6)) (q (w 0x436a82f7034a 0x29647087228003 0x1cfa0c3c0d30e55 0x95c60a42618002) (w 0x2f5a33acc010c33 0x3312347c08b0a62 0x87c35346d5852e 0x1b5636a80a4843f))))))) (q (q (q (q (q (q (w 0x982028c05106e9 0x374a36ac6d5053a 0x186413c8a3903aa 0x33400083ed04ae) (w 0x5b42a884fa8ef3 0x1b543a2481b8a5a 0x216e2e989988dab 0x267243dc2970e81)) (q (w 0x210c31748e18b7e 0x19d2421c5c504ca 0x2d14353467587da 0x26661468742929b) (w 0x10224a6ca4d1299 0xbd44a649cd872e 0x277e5368bf8929b 0x1e4c508c2c50c05))) (q (q (w 0x1b2c3bf47718ee2 0x286e1f68409073e 0x286e50d8a110ea9 0x102414d877b0ed9) (w 0x286c25b477b87da 0x1b2a50dc397073e 0x1b2e1f68409073e 0x1cea528c5af04f1)) (q (w 0xe5c65c84b70d96 0xfb420480010ef6 0xc4c3bc477b8daa 0x1dec50d47799ba6) (w 0x1dee36a83ed0812 0x286e147828d1989 0x29d61f68da30811 0x253255dc2f50cb1)))) (q (q (q (w 0x1b2e24886cb0dc2 0x253613e85c909ed 0x1d6c0b7852f0576 0x1b2c3c687850c06) (w 0x41958321073e 0x102418f877b0daa 0x148c5ce4b9187da 0x1f941a182ac973b)) (q (w 0x5bc29784f709aa 0xcac19087df0f6a 0xa6c39d80cb1692 0x5c5c8876d0f26) (w 0x41f68409063e 0x28e2156c77b0daa 0xb14609827909be 0x33430c82571422))) (q (q (w 0x1dc25c8c3ed0812 0x10243bd839f0d96 0x1b2e1f686d5055a 0x63a3b8c44f1865) (w 0xa1417a8bb58a02 0xb0c3534bcf883e 0x19d46fb4bd7857a 0x1b2c3c9877f0ceb)) (q (w 0xab650d82ad0ef6 0x1b2e39980d30eed 0x137c3bbca510bfd 0x9cc15687408ef7) (w 0x1d5436a83ed0812 0xbac297894c84e7 0x36cc3e887ad02de 0xfb4204831f0642))))) (q (q (q (q (w 0x1b5453a82730bca 0x63c4ac87b6855b 0x196c17a852f0d36 0x172460a828509ee) (w 0x5bc175827d04aa 0xab43ca87e101ce 0x102400b80cb063e 0x41f680970e46)) (q (w 0x286c66282730daa 0x2f3c1788da8812f 0x325c00180bb084a 0xc442cc40bb81ae) (w 0x1dfe19f8424855b 0x25c4a6c29b04c1 0x1a3e227868e812f 0x29253ac6311b8d))) (q (q (w 0xf5c0594bcf812e 0x1024195874e9803 0xc2c14f4c3387da 0xf8c156877c988f) (w 0x14bc212833b0716 0x1dd464b870d0116 0x1d1c53a8752855b 0x311c156877918f7)) (q (w 0xc841cf84b7026a 0x5c18f848d072e 0x2f3c3a183ed0812 0x136436a8273012e) (w 0x50407642ad9866 0x3b63b2875f0c66 0x1dfa04bc0970e81 0x19d404b46d581d6)))) (q (q (q (w 0x25e3ab82ad0e86 0xcac1908c7b0e9d 0xfb4204848d063e 0x1de609e8708855b) (w 0xe7c6d5477f87a2 0xfb420482ad072e 0xab62e985e5091a 0x122440ec8971039)) (q (w 0x174c6bf4bcf8c66 0x25c15682729867 0x9ce23780978eae 0x2d22156c81f0e89) (w 0x11d404b481f87da 0x15b263dc755188f 0x7f406880cb1b0e 0x1b942c88d530dd6))) (q (q (w 0x14f424883990dbe 0x21345ba86131af2 0x25c23683ed05d6 0x31ec2f285f304e6) (w 0xab6156875483fb 0x3b2372c29b0ed9 0x3c1bb86e50536 0x19c434c82ad0176)) (q (w 0xe7436d86df0dc2 0xfb424884750732 0x25c236848d0002 0x7f41398743020e) (w 0x3b60b78b9c8177 0x2ea0fec2730e99 0x207205dc7411436 0x13c08842738c66)))))) (q (q (q (q (q (w 0x8ec12281d0809f 0x29613880a4855b 0x51c3a246718176 0x1b9634481668dbf) (w 0xcf413986b30f1d 0xefc3c2839d06de 0x18cc26384c9089e 0x11b42468c470f26)) (q (w 0x25c0fe86710282 0x311c6198754812f 0x25e0fe848d012e 0x19d2139cbb50b6d) (w 0x2ec04b81fd094e 0x34c66e40978eae 0x1fcc1f68421006a 0x7f66a087228177))) (q (q (w 0xd941d883b30c49 0x12d41e8871086cb 0x1d52338c12d027a 0x4d445e467588e2) (w 0x1b9e04b86e68d67 0x1d02375c1eb0c29 0x286c3a1481d81b6 0x25c0fe87411437)) (q (w 0x2ed44a68740976b 0x2ed6373874c929b 0x2e42619c10719b9 0xd40008c3308ea) (w 0x253404b80ba9723 0x1d1205dc09703fa 0x441d4c33853a 0x64c44b4c478176)))) (q (q (q (w 0x148c26a88370a32 0x221a63dc5cf0912 0x30746204887820e 0x341c52f81f7112e) (w 0x95c3a88c7b0e9e 0x1d1c19e84890c66 0x35432d833b0eaa 0x1cfc3b880cd006a)) (q (w 0x218406e80011722 0x2ed41f68421110e 0x253404b8c470fe6 0x1d0a04bc0bb0dce) (w 0x25c3ab40bb852a 0x7de2b08596812f 0x31e4373c1ff031d 0x25360848ca8910f))) (q (q (w 0x14f42714a5f891e 0x2e462018c2889c7 0xa1430e82fd04e5 0x98614b826084e7) (w 0x1d125dac2b903a1 0x2f22130c74104c2 0xbdc04b444f889e 0x32c068865e9793)) (q (w 0x311e46c827c9853 0x98650d8bc904c1 0xcfc212802b06e5 0x31ee0968ca89437) (w 0x9e2130c2610e81 0xf642644c7d83be 0x1e9264bc63d18ff 0x164a651c6430c7a))))) (q (q (q (q (w 0x2ec0524cb98ac6 0x3316000873f04c2 0x337606680d51111 0x1a3e3cb868f0f45) (w 0xbfa67fc1df0b31 0x350634f82ff8d76 0x16dc3688cd519b1 0x187417d869f0746)) (q (w 0xa1434a869d03fe 0xfb420f833d04e6 0xe641b7469d84ae 0x434e832119ab) (w 0x98466283ed0c32 0x14041a3469d812e 0x1a6c30e86cd0b6e 0x9ce20f8273050a))) (q (q (w 0x1d1a66ccbc91989 0x129c43087718ee2 0x9cc21280dd1aa7 0x186412b80010d3a) (w 0x3314130809707da 0x29c0eb8d5e9ab7 0xbf417d82030d46 0xe641d2837700ce)) (q (w 0x19b434286630272 0x406a86550c9e 0x186404b8bc904ae 0x9843f980e907da) (w 0x3746a98321198a 0x129c0838d5b0fe6 0x4e65c8873a814f 0x207c66c872b08ea)))) (q (q (q (w 0x1064246869d04e6 0x186412b80970002 0x7f41308cc507da 0x1e72053ccc5014e) (w 0x11bc36581fd853a 0x98413880a71792 0x7842c840a7998a 0x7f414e868e83c3)) (q (w 0x1ccc09c872a8407 0xe7c17b81e10406 0x27a4190832b072e 0x95c20c848d091e) (w 0x102418f80d3012e 0x33430c80d50cb6 0x98466283ed014e 0x21843b881fc812f))) (q (q (w 0xc8406e86910e46 0x102404b8bc90fe6 0x9841f680a701a6 0x6000873f198a) (w 0x25e27d8b99004d 0x29e00780171369 0x285a09cca5f0fe5 0x7f610281e183c6)) (q (w 0x238a101c48d12f5 0x15cc28a426182da 0xcae09a88d284e7 0x250a1d2c5790b49) (w 0x18f458843ed809a 0x19b62aa81d08cc7 0x32e2347c8d711e9 0x624283469183f6)))))))))) (q (q (q (q (q (q (w 0x1574504469d8ac2 0x1fce17287728ee3 0x2e1a40fc2e704f9 0x87465c48d3825e) (w 0x250e2ae851691af 0xd7a4f4c33d10e1 0x16ec27b4a098af6 0x2e460be828494bf)) (q (w 0xe225e4c2150b2d 0x2e640954cb9876a 0x33660ff8a28998b 0x4bc43f4d53850a) (w 0x169c1ec8ce290ff 0x13419d838a9ab7 0x22260c588889abf 0x165a4a1c33b1285))) (q (q (w 0x34440b34d6787a2 0x35de32d8d589a23 0x1ae26bcc3bf06dd 0xaec09546b985e2) (w 0x8de11b884e9af7 0x2afe5638897157d 0x2b1e07283431235 0x37326c3c8970c21)) (q (w 0xf041bb4d8f82b2 0x366e1e6896a9b23 0x179431383b71339 0x369631688de9b47) (w 0x13da6d4c5710a2d 0xe526d9c33102ee 0x15f458e4db98ae2 0x371e2be8514963b)))) (q (q (q (w 0xc7258ecb1d1325 0x39c3a14237846e 0x37365628ab69b97 0x371a6d4c34d1b51) (w 0x371e2e781d1119a 0x7426e9c4830c21 0x26f430a8de18aa6 0x37ae30885c10bd2)) (q (w 0x184c53285c11379 0x15c45ab4df18bae 0x225c2bb8b0896af 0x179c24186129beb) (w 0x250e0be89428907 0x1842597c51f165d 0x15f4584495b92b6 0x19b62f4866c9bef))) (q (q (w 0x37e630685c117ed 0x4426fdcd8f04f1 0x19b430a4dfd80a6 0x238a336c8970c22) (w 0x233a375c5550dd6 0x15f449948e380ae 0x38060aa82789bff 0x1002701c4650239)) (q (w 0xae4062c0c508ce 0x2492134c269113e 0x127c63b42b98886 0x24962ea8a8e88cf) (w 0x36a2483c441120d 0x18cc4fb4a8f8a4a 0x26f62eb89bc93ef 0x18ba5abc52516ad))))) (q (q (q (q (w 0x18c46fa4c778ba6 0x210e2df88429b53 0x217a443c003110d 0x149c55f46718ce2) (w 0x6f65b781bc90bf 0x165a338c13f0ce1 0x17a46f04abf8736 0x225c5b7c6110c2a)) (q (w 0x37d61a7838a9bc3 0x1c125f7cbef0b3d 0xa22702c5e708f6 0x33ca703c5b90b8a) (w 0x78c2c94e098abe 0x2316462856c9c17 0x2702706c03b0715 0x1341c549c185d6))) (q (q (w 0x1e408b4e0f8222 0x17a40f78ab480f3 0x384662786150952 0x2132709c4650245) (w 0x213617584891c22 0x24ac0958da51931 0x213431e82eb0912 0x4e62478138909b)) (q (w 0xcd26d2cb570729 0x7ac5fb437986f2 0x32708c4d5165e 0xab44564e1586aa) (w 0x14642e482889c2f 0x2254211833b01ba 0x108a70cc48f0bae 0x123c17b88951b76)))) (q (q (q (w 0x153c2448bea9b77 0x23042d44beb8c7a 0x742460c315042a 0x184230dc88d0c36) (w 0xaf451c4e1b8b82 0xb40c84e1d838a 0xcb42248b0e8323 0x388623f83949c3f)) (q (w 0x2daa711c3f910a1 0x2c7440b4b6b8916 0xc7411e884e963b 0x213e0008748847b) (w 0x37ae2eb85251bd5 0x1c0e2f28703101d 0xc726a1c48f1a85 0x38961728de1047e))) (q (q (w 0x123c2138e09105d 0x38a60cd81d09c4f 0x1f62715c8630cf9 0x19b2716c63d0c62) (w 0x11246284e2f8336 0x96c679842498a3 0x56432d4e318b6a 0x135429088809c67)) (q (w 0x77c0ea85989c6b 0x38e61e185909c6f 0x356271dc5e51861 0x7a40e04e3d844e) (w 0x5c44794e3f83de 0x20043284e4189aa 0x16b4310855d0a2e 0x19462eb848f1c32)))))) (q (w 0x38663198df7179d 0xc52690c1331a41 0x150471c4e3d9c7a 0x390e63884229c73) (w 0x356471e81c317ad 0x2f62722c65b1c7b 0x32aa5ecc2bb0626 0xe4787e2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,712789),(2,220453289377796),(13,66498889919009148279898245),(16,98967322140813),(24,8412530502476195242009),(37,64987179143083960426365063),(39,144128933447737351),(40,360328107061813255),(44,9408979013656687059104),(52,21761550277852453192908804),(60,7969714099905612619909),(62,8043685736430227824773),(75,623994323909329218578687262853),(76,1107986125592780823),(77,539804728687429599709489143940),(82,10201243701),(83,62128917127173),(88,7674638256168252850309),(93,11342651446),(97,100067639189659),(98,117661972979867),(109,12282404928),(118,1040457421158785193),(119,3172948079714691497988),(120,688378080897443154994013593618),(134,34155954870293305093595161),(156,572010484829167641),(195,864774697043623989),(200,10847144912193109417993),(214,68725651316796),(222,140754468642997),(227,174830805057590),(228,216195324652478471),(240,4021678471983831351342),(242,14610330273614366457897),(251,508963388110798895),(254,4095668111911370047540),(257,1148555360442638431),(268,1783457341564592145),(271,14905478150204336472081),(273,495452588557656105),(283,77380587498735597725753504),(286,77380587498735597725679761),(291,106115355779217),(304,9335097462319832473769),(308,619039843447665090482226553015),(310,9335160511064274591891),(311,990895282853126277),(313,74357830281905344559308966),(341,53881573171255),(342,132503634845865),(343,13503584177638096027728),(346,118211795779737),(348,1040455223679312073),(358,77077913362491722225729560),(359,1148550411634647206),(360,8389304401),(375,9298023808193998979227),(383,1765446242194079790),(385,314470622262866765796719558672),(387,62129655521328),(388,141304224292960),(405,436899746289295377),(428,8302007728900203028615),(434,633902378359595182179548192902),(444,954878033323925636),(448,900803498021822473),(464,12953264180),(466,77380144848943670346776751),(498,77077913344508114605703313),(502,617055276256231441),(505,1751947539684941842),(537,999917878962077846),(540,1013428127551529110),(551,8301940144665598804103),(558,1144052860663341242),(563,1148538315932745878),(577,139104060399804),(596,9445872497403912167588),(599,1819489987478298665),(617,213861857525859),(621,508966136890007569),(625,130298906689572),(651,1071984270166769830),(653,1026939476592099475),(673,3154452488),(685,77078319244940828349309135),(691,1153061709118578919),(714,4169450593401734242312),(753,1819523527012737082),(762,37782953708079925550268453),(768,563009333223661605),(780,391858251249393671),(781,9445872497403442348204),(789,140754603065566),(790,125355601207437),(807,213856219611140),(808,70126220757660545743331415),(809,216055242866692),(810,218254266122244),(811,8855464086055177527368),(812,213858904293420),(813,222652312633348),(814,10883822211064196644870),(815,224851335888900),(816,945855437886111891),(817,9335178533710396661980),(819,3252489),(820,122405215083602288457072644),(821,391853304319385607),(822,1153060608197492910),(824,725163660230246464),(825,3252501),(826,138544975421525),(827,3318037),(828,12953264168),(829,3252503),(830,1992356458997280194564),(831,1153060608666992819),(835,3318049),(837,3219749),(838,3252517),(839,4612194984565687418948),(840,69826572550191),(841,4575080794195117850668),(843,3252519),(844,3285287),(846,508963389318815791),(847,216057927548972),(848,1787976336703905810),(849,217707194990636),(850,1801487135586017298),(851,222105241501740),(852,224854020571180),(855,68726725247027),(856,218259904036963),(857,508960090515578897),(859,4575080794195117875246),(860,222105711337516),(864,138546988810332),(865,69218973125751846554542140),(866,3187015),(868,3252551),(869,1008905282778824789),(870,3318087),(872,224307217989731),(873,216060880781411),(874,391858252457369607),(876,124801348304932),(879,15100813376),(880,3318111),(881,486444289657053225),(882,14315123785353289572356),(883,1324114368224616454),(884,110621361583211282659147817),(885,77380587552798587014054061),(886,454900949786730537),(887,140202833862874),(890,8892371098750474723463),(891,1139534415078695046),(893,8892362091552025682056),(894,8560329705973257527462),(895,8560329705973257527465),(896,17114603743),(897,1153061709319733421),(898,9445872513900076630236),(901,756683907134595081),(940,84116263829544),(952,131407545245776),(955,563000534983155748),(956,10805780496),(957,37782953708079374922121269),(959,725163660230271057),(1015,463922444504809545),(1016,140202699579598),(1017,1139514621653680180),(1018,563009333223923780),(1019,9408812373322977894598),(1020,463909248217432086),(1021,463922444504735766),(1022,1148550411634647238),(1023,30239724216356),(1024,1071984270166614182),(1025,8855504624503366262953),(1026,1153061708313116883),(1027,139102919524565),(1028,990911775527551116),(1029,51682885394454),(1030,9445872506202152960213),(1031,1153061709319864540),(1032,9408852906269715611798),(1033,69827377725500),(1034,60480052568134),(1035,1148557007965921468),(1036,633891797232867035849656401960),(1037,1085493417432424617),(1038,12281446452),(1039,99517749108900),(1040,77077323035185857238147232),(1041,977365238222061640),(1042,123705863905344),(1043,35187996295192),(1044,74357498236005668642955430),(1045,8523364151435908554902),(1046,69827377872990),(1047,572017632124526614),(1048,572017632124526662),(1049,9076838516396282732694),(1050,1013428127148482695),(1051,1148557008301686972),(1052,10805780544),(1053,10268180520),(1054,1085497268072390852),(1055,626473224678613065226743316512),(1056,9445872508951536042172),(1057,9408924967160006467756),(1058,968384434159108228),(1059,9445872513898734166197),(1060,1139534415280136405),(1061,77380587588826834210062549),(1062,9335079445719279796384),(1063,1736791),(1064,139102718173394),(1065,100617327526020),(1066,8412399913481976782872),(1067,8117526766917590098084),(1068,69219120699707186621096105),(1069,9445881516150320717996),(1070,56631627382820),(1071,633901773749088904827306033321),(1072,10805780576),(1073,391858250309730311),(1074,1013428673683046536),(1075,1139534415481462938),(1076,1153060609606820021),(1077,1144045712428294318),(1078,1126021967399051411),(1079,572019281996038214),(1080,572019281996062790),(1081,118207768879236),(1082,84122774044758),(1083,100615582834820),(1084,1040445326731427912),(1085,12953395252),(1086,88515048603696),(1087,508942496047505425),(1088,8560320698775009566884),(1089,9076816018191838306482),(1090,9445881522749001547998),(1091,10847144930335655264275),(1092,255033179546521786635035754500),(1093,9298240004618901536964),(1094,139100905971886),(1095,117112082825309),(1096,32989040255012),(1097,67627213692964),(1098,572010484829143110),(1099,16980091054),(1100,1139532766281162899),(1101,454917442998018089),(1102,486444291267928132),(1103,9224412492627606724791),(1104,454892702644117542),(1105,69827377856604),(1106,9335160511064878760114),(1107,8855464076159572877366),(1108,508960090381426720),(1109,14631444679),(1110,77380144857964064479436976),(1111,9445818464106941382829),(1112,140204578291884),(1113,562985691106377760),(1114,4685909891719534927897),(1115,563017031214440493),(1116,508942494772543496),(1117,83015275585544),(1118,508960090515308561),(1119,454914145604223049),(1120,5192893616968946265236065999093792),(1121,328801260268757017),(1122,4649079462212430839852),(1123,8412616117598292582454),(1124,68727664771141),(1125,8892402629997260054577),(1126,1040433780048076967),(1127,508960089106333704),(1128,4169401049959085973529),(1129,328798508603850769),(1130,508960089106333764),(1131,572019282331312175),(1132,12685058222),(1133,68725651431484),(1134,563000536661000252),(1135,138001327235236),(1136,1153061709319749811),(1137,4169401049959085973511),(1138,53332018872388),(1139,247715573369208839),(1140,1153061709319946478),(1141,38387896282777701094793260),(1142,30240126844950),(1143,118761551708253),(1144,391851654179504150),(1145,8560320698775009263749),(1146,563017031214735452),(1147,3726571094801937383449),(1148,68725651243059),(1149,72845455256526777146785932),(1150,1031445275444158597),(1151,9371909852130196578344),(1152,9224480046622218576019),(1153,4868332964281059952611038222991496),(1154,936832844864536709),(1155,999917329071923353),(1156,1108009767241474203),(1157,563017031214342189),(1158,292766963879641105),(1159,79172421034033),(1160,120960776314949),(1161,118761685950660),(1162,59380406312996),(1163,13825794191),(1164,328789163828887577),(1165,495452589698629654),(1166,572024230469492830),(1167,117657945956485),(1168,77077544414117043620905126),(1169,74357239914028594649227462),(1170,1071983720276877513),(1171,972895730301067411),(1172,74357239909522245437104278),(1173,8855504633851362640032),(1174,1062975421307985957),(1175,60480052568102),(1176,463922444504735782),(1177,8781695141208258961583),(1178,67627347927110),(1179,77380144799411771631329440),(1180,77380144799408473029337248),(1181,9445746396066469306528),(1182,563017031214735420),(1183,9076870067985174544455),(1184,563012082606833700),(1185,1044962114592628775),(1186,508946894631018513),(1187,9076843046387410321479),(1188,463926292795432998),(1189,131398552535110),(1190,53332622385175),(1191,131400163344478),(1192,121504558719036),(1193,9076811516241478590614),(1194,8117526774608332341284),(1195,9445872513900143747260),(1196,463918595878494230),(1197,77380587498732844852559966),(1198,9076843046387410083975),(1199,9445881514501657378982),(1200,9408884439714182512806),(1201,108307264643080),(1202,9408852906269715513494),(1203,8892371099301170454694),(1204,8892371100950437871782),(1205,360328106927792145),(1206,508966136420106257),(1207,9372026932528314458153),(1208,68009493737162027396350088),(1209,495452589698654246),(1210,70126220906302428157116551),(1211,117659959222405),(1212,572019282331623472),(1213,1148555360443547759),(1214,1080943079768596521),(1215,9076816013242291151026),(1216,990895283188793477),(1217,56631627399206),(1218,76472675504764283819761758),(1219,9445872497403912102053),(1220,1148550411634352305),(1221,68010194880092556372541605),(1222,8486403092793753395252),(1223,6494006103054195196039),(1224,1139534415280120018),(1225,139101174472878),(1226,9076870068535266418886),(1227,8855301925678172479529),(1228,12148088886),(1229,108313439240333),(1230,1153061709319946462),(1231,14647138180724011745284),(1232,8855473082259450224692),(1233,1157564208629153856),(1234,77380144799411771899838671),(1235,9408924968811891458255),(1236,117112149426308),(1237,454896551270432809),(1238,120960574963781),(1239,4612194980714980483113),(1240,4169401060404647960601),(1241,563009333827960868),(1242,508960089106317320),(1243,68727060832288),(1244,131957302001829),(1245,31131979875570177766735876),(1246,8892375605650314944687),(1247,1787959290313760772),(1248,626470203840285485896094187665),(1249,62129789771856),(1250,563012082607079492),(1251,1139543212245655733),(1252,3173083187703512612868),(1253,567485442510143532),(1254,50583239802961),(1255,572018182081609760),(1256,88255274414892394825711620),(1257,508942496047636512),(1258,515045322516465967765447049350),(1259,141304224292990),(1260,105559626096665),(1261,53332018855968),(1262,62128917225504),(1263,88859848212345678522023959),(1264,563017030409134125),(1265,76473782309401008938549280),(1266,1148553160883462366),(1267,77078355899672765783212064),(1268,4685981958111746515017),(1269,103366241173541),(1270,4575067281746565644332),(1271,139102651064521),(1272,9408924972110560551113),(1273,118209782145156),(1274,1157494381789184064),(1275,9408979023553701355727),(1276,463924642386993193),(1277,9408812373322977894601),(1278,626464157735029014700822872144),(1279,3726625152843020312601),(1280,247725470047715335),(1281,7674750854956036792453),(1282,1153027620096835617),(1283,1148557008099082294),(1284,77077839584549018143350918),(1285,572025879736918076),(1286,1153060609606778989),(1287,14646962519995230396420),(1288,563009333223759925),(1289,328785314934104086),(1290,572019282331623504),(1291,2361457992901419450412),(1292,37782916774043436552929324),(1293,391858252457476103),(1294,563012082607071280),(1295,563012082338537504),(1296,4612194980717128228900),(1297,175375997321260),(1298,68725651152941),(1299,567488741313462316),(1300,567488741514788908),(1301,1026889442101305392),(1302,1148557009375445175),(1303,125357748953229),(1304,68916889244808477935108256),(1305,1085469776657350801),(1306,9076798001594171441302),(1307,68725651243067),(1308,247606143699950350403966746630),(1309,1148555359906676951),(1310,141304224292976),(1311,7084396500551491420312),(1312,8389435477),(1313,1040453574143418569),(1314,167679415926828),(1315,33852284393686771224117264),(1316,59380406231045),(1317,119861197480135),(1318,68725651284027),(1319,378330957209452548),(1320,67623992074276),(1321,9408979023553701462238),(1322,179771359150084),(1323,1783461190257983532),(1324,1148557009375445207),(1325,360328107062009881),(1326,1153061709118423255),(1327,1112516666678870180),(1328,68726255132717),(1329,12147228726),(1330,1139540462862188716),(1331,8389435473),(1332,563009333827764284),(1333,563005485268828192),(1334,56631425687559),(1335,59380540940324),(1336,18610672678221916912980718385530798089),(1337,6778658852),(1338,77078356138427326098120900),(1339,77380661380308928101482672),(1340,59380540940356),(1341,1139510223473852580),(1342,6778757156),(1343,140202699604183),(1344,9408947495606255362220),(1345,9482446177196128600118),(1346,1783487032539791406),(1347,1153061708514517214),(1348,9334917291942566199448),(1349,1107986125593690151),(1350,9445872497404247711908),(1351,1085494517682479270),(1352,9408924972110828986569),(1353,141304359002224),(1354,56631627014151),(1355,378330957544996868),(1356,120960709206212),(1357,108312969494662),(1358,74357719596934553157623974),(1359,436889300592959505),(1360,247720521641435143),(1361,2751774725),(1362,77078319285472674971369664),(1363,1040449725718405270),(1364,463901000940683272),(1365,972895723387936791),(1366,9408924972109151125670),(1367,90712930852872),(1368,9408924951217557602464),(1369,116004651442244),(1370,564567156877839405092045127845),(1371,132504104681649),(1372,1008912431550562358),(1373,1751935993067790380),(1374,999917878961684551),(1375,62129789837360),(1376,8412688192243150422148),(1377,463926291520200745),(1378,9445872508951535780027),(1379,495452589698260999),(1380,609133602681357536392912240786),(1381,108306794856456),(1382,9261373541367982907590),(1383,1139543211976859812),(1384,563012082606932016),(1385,9408965512753544028359),(1386,68725986557969),(1387,436900845800595473),(1388,9076798001593969074199),(1389,9297978721614351212598),(1390,4612194980717128228932),(1391,68915708509054978114191514),(1392,562985690770808864),(1393,8523395679932774949014),(1394,8560262142083443769477),(1395,70126110225840185393356998),(1396,8191327264457543311495),(1397,8523395679932774531204),(1398,8412665660499171803277),(1399,1837524728832122886),(1400,68726255534153),(1401,463901001544548359),(1402,2089231806845254059076751080964100),(1403,1148538315999994054),(1404,631423777164367615204283351078),(1405,563017030878896181),(1406,1076486768202145926),(1407,123709890928846),(1408,119859250946199),(1409,77379554490087314904653984),(1410,1035950524204638342),(1411,905307647540011140),(1412,1153061709319880887),(1413,9335178533710866424028),(1414,122601385640006),(1415,1139534415280120004),(1416,9445872513900143747292),(1417,4612194980715181908021),(1418,4612194980716322824252),(1419,74357129233564152391721113),(1420,83019436843090),(1421,131404995559591),(1422,1148557008704340161),(1423,508960090515644448),(1424,508966138030718993),(1425,508960090381033489),(1426,1049447026616762533),(1427,463918595744276548),(1428,120960977641668),(1429,8892375604550803300525),(1430,508960090515800137),(1431,1085497268072390820),(1432,116004785676310),(1433,140204712829121),(1434,423386199232012313),(1435,1765480327457226798),(1436,990910679573217349),(1437,8449622216635707965641),(1438,123709823836373),(1439,508946894630887441),(1440,1035925232349929606),(1441,9445872506202488479932),(1442,563000535318634528),(1443,9445872508951536042190),(1444,391858252256043033),(1445,9224480049372071608498),(1446,1153061708514443439),(1447,1013430876733325465),(1448,77380144799411771899830473),(1449,990910679573143685),(1450,76473450434700800018350225),(1451,9076883578784056991945),(1452,9408884439714182586569),(1453,9445881521099398504670),(1454,8302025743298712903840),(1455,8781695141208057897161),(1456,132506252427473),(1457,1153061708313141455),(1458,1153061708514468047),(1459,8523368657784919343254),(1460,70126147096801536703266948),(1461,1153060608667197633),(1462,1153060609606779073),(1463,9445872508950931800238),(1464,1031443076219551945),(1465,1139548160517644476),(1466,5608377720136916172824),(1467,77379554490087314904318097),(1468,9076770979996205965462),(1469,4685909894469454929945),(1470,9408879927867479834831),(1471,9076798002144061571207),(1472,9335137996365948010660),(1473,9076770979996205637767),(1474,9445746396616224137297),(1475,328780366661992465),(1476,139102651064473),(1477,9482599337519362523272),(1478,1153060607593439420),(1479,1130525566757953671),(1480,91812912316438),(1481,77380144848956864553558185),(1482,1031445275444158665),(1483,120960776315027),(1484,138554573168781),(1485,1031441426146336915),(1486,1040457421158686884),(1487,9335178524913699397813),(1488,972865490711134217),(1489,9408852908469007302810),(1490,65289669010057028514816133),(1491,8781695141207319584934),(1492,508967235931873297),(1493,138554573168829),(1494,9076798003793396162695),(1495,508967236401635369),(1496,562985691106394148),(1497,1040449724912705683),(1498,9224218811452934684826),(1499,1148557009375502517),(1500,77380661380308926490812592),(1501,2597141),(1502,1062977070777794597),(1503,77380144848956864486310063),(1504,1049465172316979241),(1505,70126220906302428560302216),(1506,534855084371945943980223701127),(1507,77380661380308926557970608),(1508,97314363261008),(1509,4990042282019735149658621567631494),(1510,1031445275242733721),(1511,140204712927406),(1512,120960709206169),(1513,9076798003793396162710),(1514,1062977070777917636),(1515,1819489987679658030),(1516,626473225859204676597299257377),(1517,9335137994716412084412),(1518,968374537145335958),(1519,1148557009375502556),(1520,9335065929974743187652),(1521,30829748465705265861550086),(1522,141304224555134),(1523,423386197419933718),(1524,19647073935790005314174980),(1525,9335137995816192188585),(1526,47834460635158),(1527,42540184510209612712206304548660781252),(1528,9408911461862038323398),(1529,589329584920792348176835461254),(1530,9408924972660920205478),(1531,71335183677961894102401192),(1532,88859848212345678522023942),(1533,1040457421293019305),(1534,79171347292193),(1535,83569393803297),(1536,62569327548896196110172296),(1537,563003285440069692),(1538,959366236768223379),(1539,123709689569481),(1540,9335133486711153532953),(1541,8389607484),(1542,14832804046),(1543,8302034750497363517593),(1544,16617114660564635238629881849370001412),(1545,563000534513369133),(1546,391858251249369095),(1547,9408852905718818726041),(1548,9335097462319832539309),(1549,125908511531209),(1550,140204713058535),(1551,9335178463332792803345),(1552,59928753020998),(1553,140754602025055),(1554,9261373532570748764310),(1555,572025879535558743),(1556,224855832338438),(1557,1031445275242807497),(1558,131957302001805),(1559,138003474981060),(1560,1153060609606721724),(1561,11342651456),(1562,9445746396616225054880),(1563,436884902009765913),(1564,116561655931045),(1565,139103322169557),(1566,123709555384530),(1567,132507191951535),(1568,77380587588826833874288800),(1569,631425591254415637752457429094),(1570,463926290647785513),(1571,99517749117092),(1572,463893304023654407),(1573,9408979023553500029150),(1574,463901001544704022),(1575,140754468692149),(1576,77379554481078465979482257),(1577,47833453633555),(1578,463918595274121235),(1579,128106528022693),(1580,495452590436966473),(1581,495452590638293065),(1582,120960573923397),(1583,66498778815166203975770182),(1584,9408965501757622247602),(1585,9408979012556504359090),(1586,9445872508950931742893),(1587,139103322218702),(1588,77380144799411771899814089),(1589,423386199231766547),(1590,1085491219550249153),(1591,121502545084448),(1592,62129185644617),(1593,8117526774615044055237),(1594,990909030104375495),(1595,1148555359906676919),(1596,47832447107091),(1597,10805321822),(1598,490925348289396781),(1599,77380144799411771899764896),(1600,423386197419933721),(1601,139644487065687),(1602,139652338819167),(1603,1080917243191697440),(1604,9408884439712303276198),(1605,9408965512754148130991),(1606,8412706206641659904132),(1607,4612194984565687156772),(1608,1153039166511784031),(1609,1080973868241920017),(1610,563003286044188752),(1611,76473450434700800018735264),(1612,1139548160517742780),(1613,9408852905719624155286),(1614,1139534415213011140),(1615,999917878961823879),(1616,8191327264454791602311),(1617,1157557610485874752),(1618,123709689569425),(1619,124809335447748),(1620,6510329888),(1621,30829305680793252013326340),(1622,1144037465621504206),(1623,16322195845417701916852228),(1624,1071983720276615337),(1625,8117549280517545934988),(1626,8117549280517546090629),(1627,8892402627796626940069),(1628,65289669037080275546398856),(1629,21762140573662811898560516),(1630,17531416839961858464342022),(1631,508967237542551600),(1632,16980353230),(1633,1153027620096835729),(1634,9298240007367076315296),(1635,495452587550883862),(1636,495452587550908438),(1637,999917878961954963),(1638,1153060608667254963),(1639,130306893258912),(1640,1153051809688166560),(1641,8707908163811694452869),(1642,51132190212164),(1643,1148557008100139191),(1644,567488741514772519),(1645,7933005263191407771793),(1646,3136207730449156767750),(1647,990909029500354713),(1648,990909029500002437),(1649,963883583378350217),(1650,4649011904367044902916),(1651,454892702644117512),(1652,3800484190580187258921),(1653,463901001410486280),(1654,216198623388704785),(1655,1153061709118554343),(1656,887253111956381721),(1657,3763460089243790000132),(1658,589329282504676333603024257111),(1659,3210048751038498021398),(1660,391851654179504153),(1661,549493036447842323),(1662,67076786372627),(1663,508950741579571237),(1664,423386199232012307),(1665,328789163828887569),(1666,9445746397715535364256),(1667,454899300049502253),(1668,16782821947026167265237107175562993670),(1669,1315079681447624741),(1670,55531914371117),(1671,70125630574459423940616337),(1672,30225285519868054475153412),(1673,17531343052985563626119172),(1674,328789163828871193),(1675,1139514621787897910),(1676,4649083970759860535340),(1677,292763116058746912),(1678,4612194981816908029993),(1679,69827377856572),(1680,38387564173822132165812249),(1681,572010485164728400),(1682,4685981954812607651913),(1683,1035941177416278159),(1684,2089231806845364757556692634509316),(1685,255033179546553315131432206361),(1686,68723436593188),(1687,14942326625993236824068),(1688,68726725025851),(1689,53331213156360),(1690,454917444944338976),(1691,68727664902229),(1692,360328106927792153),(1693,68010268698602296885641361),(1694,26391433519112),(1695,143617668984422448746939432964),(1696,288262265613172780),(1697,572019281593294880),(1698,68726724976693),(1699,14610393325660497461292),(1700,4612194981816908292169),(1701,62129789599789),(1702,55530706509894),(1703,391843405828792327),(1704,30829748429675369062522886),(1705,38083524775852071021019158),(1706,68727664943214),(1707,68727060938849),(1708,222109872169004),(1709,42540184515161372684871370014721441929),(1710,139104060448961),(1711,8560226109437797523465),(1712,8154032899861215109193),(1713,633902378470199081030495633462),(1714,572019281996005414),(1715,508967237542346769),(1716,62127776071727),(1717,14647106637931078631428),(1718,56630687752199),(1719,6913015855),(1720,508950742452011053),(1721,7933005268139679883414),(1722,12885942327),(1723,4685765752888469012484),(1724,114903864623172),(1725,120957017620541),(1726,15089828495700107870212),(1727,1148557009711014110),(1728,140202833862862),(1729,7584202800),(1730,1819524072808521769),(1731,1153060609606779054),(1732,131945757810729),(1733,26391433519140),(1734,56631627522130),(1735,314454301432251563378183651334),(1736,53331213451272),(1737,118478493701241618152095750),(1738,15101305038),(1739,62127776243760),(1740,1139534415548293246),(1741,436889300593090577),(1742,12953329760),(1743,1153027620096704561),(1744,563000536661114940),(1745,1153061709319946447),(1746,9076883578784057082057),(1747,4501469469831491633191),(1748,1148557009375174839),(1749,77078245480477026371338320),(1750,178284826119719436387782541316),(1751,74357498236005667501957255),(1752,3221561349),(1753,8560320698774204096645),(1754,9408978988365301678134),(1755,1148518522240155798),(1756,132507192058074),(1757,314466089639715044312509202436),(1758,123705863905296),(1759,1783487578738401321),(1760,490917101146767368),(1761,1153061709118423223),(1762,51132190195720),(1763,77077581330138582339649705),(1764,16980598990),(1765,100061396803607),(1766,77380587593330981445533873),(1767,9335137994714801275044),(1768,1139532214645293120),(1769,1153060609606770876),(1770,508966136890007593),(1771,549493036112338983),(1772,243207575561093124),(1773,98530110949524704778838022),(1774,140754602934383),(1775,77380661294669605875671081),(1776,1153060609002799278),(1777,25841275027464),(1778,1157564200911634496),(1779,391858252256043027),(1780,1144020418492874806),(1781,633901773564576422045347709111),(1782,9482765982246688776256),(1783,17114783798),(1784,5132046388157991857516951312457900),(1785,12953264182),(1786,70125372315538792245166215),(1787,9445881522747994464431),(1788,5192923327529889708908190853595304),(1789,2576014589999930154452790685089798),(1790,184665178586136583),(1791,9408884439714383716527),(1792,270245118056177705),(1793,122608030015634),(1794,9445872508401713160411),(1795,138000991568022),(1796,314470926228392185669124931588),(1797,508967235126427693),(1798,70125372288515545213755527),(1799,574467049787519346382024679446),(1800,596758434119240263244606505128),(1801,1004423677880828044),(1802,1040442028197036164),(1803,633898146676441616215547789481),(1804,1148557008704381111),(1805,1153060608063275196),(1806,247607655078599311672366743558),(1807,1139536614907355337),(1808,139103053717710),(1809,139102718173331),(1810,9445872508950931841184),(1811,2576145823432301823178280070594564),(1812,1040433780786299047),(1813,1764772674006149489202814628544516),(1814,1157564208629399648),(1815,77380587548294986983727271),(1816,252566064807364059697420222468),(1817,14942101413027458990086),(1818,1040457422299799716),(1819,62127776047141),(1820,62129789771849),(1821,1153061709319676092),(1822,14905541230836763238432),(1823,8744801621170975981704),(1824,8560329707623531487365),(1825,4169419075903608659990),(1826,314470924531206141054449401860),(1827,252566065213160898075465662468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d45f38943105d 0x2cec2e18b6c9c93 0x391a725c641090a 0x39c5f3842305fa) (w 0x123c0738e489c8f 0x393601b84269c93 0x361a727c0eb050a 0x32941f44d878916)) (q (w 0x187c71c4e518752 0x64c6f04e398ea6 0x179c6dc85149ca7 0x395629385b90b82) (w 0x7440e085731ab5 0x1d0c2eb885f055a 0x7c413c815305b2 0x3954308860d0576))) (q (q (w 0x106471c85271ca6 0x25526adc367090a 0x395e2428e398b86 0x23341ca83ad0a39) (w 0x310426482ed1ca2 0x121472b87049ca3 0x138c3064e5789b2 0x9d472b8e531caa)) (q (w 0x9d62428d5b0b66 0xb642e085e71ca1 0x356e2428c410e0a 0x394642584490e8d) (w 0x9d47288c690e8d 0x9d6242848d09b2 0x179c46688ab0a31 0x148c26a85b90bd2)))) (q (q (q (w 0x157465882a09caf 0x183429e87530b22 0x1bac26483bf1cae 0x395e291848509aa) (w 0x396628a83b30729 0x17a42f388cd0a32 0x396e29184d50b72 0x51418a890f0ea5)) (q (w 0x1b7c72d86110576 0x148c3758e57025a 0x1bae242874f09aa 0x12343758beb0e9d) (w 0x243e2248b948dd7 0x2e562428e510e8e 0x9d63a682750dd5 0x17142ed894f19e9))) (q (q (w 0x2cfc38446eb8b82 0x10540a2831f0ea6 0x12142dc85c31ab6 0x1214382884b0892) (w 0x1c143758742929f 0x310417682d9119a 0x212c242894f0976 0x157441844bb972a)) (q (w 0x1d0c5fd8cb10676 0xefc62f44bb8976 0xab42b9833b0b4e 0x1d0c2eb889710be) (w 0x18443a382d90a4e 0x1292418c4851caa 0x31a4547885107ee 0x185c41884850892))))) (q (q (q (q (w 0x121425d8e530832 0x12ee2458704894b 0x9d613a84a50e99 0x13240958ca50129) (w 0x12962428b430aaa 0xefc39f8d390e8d 0x217e0a28b549063 0xa9a4a7c19b1bc1)) (q (w 0x9d6000874904ea 0x1bac32885230975 0x32a225dc48f032a 0x6543284a8f8266) (w 0x1d142478a8e96ab 0x149c5aa427584ea 0xcec65386fe951f 0xf0c1bb8375063e))) (q (q (w 0x3940848e4496ab 0xdda5cac0c9019e 0x31741b94beb8646 0x31761e18bea97f7) (w 0x444658c0551c89 0x2e5606480cf172a 0x2a16417899f1509 0x1d3c5ca810f18b9)) (q (w 0x43c6584b958e8e 0x1d1c5ca852316aa 0x1bfa5aac0c9019e 0x1bdc42883550b8e) (w 0x1d145aa84490a52 0x192c3a184890ea6 0x213c15382750c2e 0x1bfc31e874c8dff)))) (q (q (q (w 0xbc67946ff84ea 0x33c085842716ab 0x1d0a5cac48f0192 0x185c253864b151e) (w 0x32c62478ca898bb 0x9d437f8c5d054d 0x31042aa8e5a84eb 0x1bfe6ae81470c22)) (q (w 0xa443c58d170916 0xedc2894c5d8616 0xccc27584a50762 0x11540a38c41072a) (w 0x170c2f3841510a2 0x122c5b586111c36 0x12962eb841905ca 0x31062248e1f1095))) (q (q (w 0x30ac18f86e30fa1 0x184429e85c3082a 0x1d94172848b16d6 0x12941514cf39882) (w 0x129613a8c5d19e6 0x122c3088e531ca9 0x317618582911a2e 0x325a679c6531b25)) (q (w 0x214424684550dbe 0x18446e485c30dd6 0xb94245894f1bd6 0x9d4252830b0832) (w 0x9d42528c5d0546 0x31761bd8512894b 0x188422a855d0a52 0x170c2ed841510a2)))))) (q (q (q (q (q (w 0x122c70d86110b72 0x2a3c25d4d179a2e 0x129c18584191a2e 0x4246a144bb891e) (w 0x15741c18c5c9a2f 0x1054428862108aa 0x386c30885c30bb6 0x10642eb82e50916)) (q (w 0x12ec151848f094e 0x43a48275094a 0x333c11e899a894b 0x129225dc2e50256) (w 0xdda184c2750612 0x345c211499b821e 0x106422a885107d6 0x2b343094c5d891e))) (q (q (w 0x2144615892b0706 0xcec2ae812d082a 0x109c417811107d6 0xd9c68b8b950846) (w 0x122c24784fd18ba 0x18fc32085d70ea6 0xc243a4874305ca 0x9d613a84a50002)) (q (w 0x1944da84551221 0xe5c1b9430986ce 0x12960728dfc8707 0x30ba13ac2750e81) (w 0x51c6ae86110976 0x12ee24582e50c82 0x122c308894f0dd5 0x2e566ba8274959b)))) (q (q (q (w 0x122432082e5046d 0x44445a812d0e9a 0x694655802d006e 0xbf412b80e7050a) (w 0x56c0aa8c1098bb 0x9fc62e82a29823 0x1bfa62ec0c9019e 0x1bfe24582e50c82)) (q (w 0x9d45ca84fd18b9 0x2f9c7268e4684eb 0x9d43a04b9581ce 0x317668d81b484eb) (w 0xfac2e389470849 0x345e6c28314928f 0x9d43a68e190ead 0x12ec3ec4d1b8e86))) (q (q (w 0x95c6084d439666 0x186419f8bfa9823 0xc3c13c8c111956 0xa1406480cf021e) (w 0xbd4178825701ce 0x19402a8caa97f7 0xa1417a8bfb0222 0x39c06480cf0f4e)) (q (w 0x15f45e74c1184ae 0x30442e7863311d2 0x32aa5e7c4fd0916 0xa1408882f500ca) (w 0x21445fd83eb0daa 0x122c5e784550f3a 0x33c13a84fd0832 0x95c07383670192))))) (q (q (q (q (w 0x1f6437f82a28dab 0x346c13f86d51666 0x1b56000874904ea 0x9d43db8be51881) (w 0x310470c87848dff 0x1b543a686ff0c66 0x17946fb8d868dab 0x2f3e43683948dff)) (q (w 0x350c36a827f0541 0x1b56000874904ea 0x173c5ad89f71b01 0x9d43ab4be58bca) (w 0x1b547168be517f7 0xaba36ac74d04ea 0x194c45486f10746 0xc7c4da8a1b021e))) (q (q (w 0x1154428841707d6 0x33c20c83670796 0x1d4c24584a70192 0xabe13a86d509fa) (w 0x196c13b8d8b17ad 0x286e1158053062a 0x155a5aacb550849 0x322444b8b731c7e)) (q (w 0x10544288c2b06f6 0x2f96294848b0bca 0x1343a38529128e 0x1d142e781330222) (w 0xe145f249479666 0xe16245841510a2 0x1d1c1c285cb1b6d 0x6544a3819501ba)))) (q (q (q (w 0x44450d873e97cb 0x1d1406480cf0266 0x1cfc1158c5c9437 0x286c08581090e8a) (w 0xabc5f287531437 0x2f965fd86d51666 0x30463ad8d4f1975 0x8ac18a82bb13c5)) (q (w 0x278e0998c1f1822 0x278c3b5889b0fb9 0x214418f84551856 0x2d541f585b1082a) (w 0x122c25384190222 0xa143a1489b8266 0x16d41f5838502fa 0x4cc27e811116aa))) (q (q (w 0x251c12b8b90870b 0x372c59983850f06 0x226c50d87a2870b 0x2f946e58747070a) (w 0x179406480cf09fa 0xabc5fd86d51666 0x1d5a157c0010e92 0x1d041578275183a)) (q (w 0x8c00f80ac84eb 0x1461e78050855f 0xe16327866f01b1 0x16642cb85491a8d) (w 0x9e236acdbf0786 0x1c8a44dc385002a 0x3764713427584ea 0x278e1f88d00928f))))))) (q (q (q (q (q (q (w 0x22e250dc5b504f1 0xcfc02b84270066 0x37641f884229173 0x123c45c8b55870a) (w 0x375245cc22b1b62 0x1834266853d077e 0xe541db84c49723 0xf41bb851d077e)) (q (w 0x3dc0cf8117009a 0x112c20b831f0bae 0x2fee011880897cb 0x2fec2e38be51351) (w 0x10441fc83f70282 0x1d34242844b082e 0x15fc44b4be584ea 0xe5464c819f0a3a))) (q (q (w 0x257401e853b09d6 0x340a085d7089e 0x170c5878141022e 0x26441fb83f90b8e) (w 0x113c00f8864889f 0x33843a3444f961e 0x113c07bc0f7001a 0x26441fc8485052a)) (q (w 0x9d40008be51046 0x8b4681444f8e9a 0x2fee430811697cb 0x2fea608c44b00fe) (w 0xfe4608800d00e6 0xa7c13a844b1322 0x325fdc30b089e 0xfe45878117003e)))) (q (q (q (w 0xa7a608c44b1322 0x14ec275880d0c82 0x3044039807512ba 0x16f45878485022e) (w 0x209422589910b8e 0x2036227827517f6 0x26441fc84190209 0xe525fdc2750896)) (q (w 0x21842624c11875a 0x14746088423091a 0xfdc5fd8047008a 0x26442de83eb0b8e) (w 0x9d42258485089e 0x2802227c80d01ba 0xbec6c7480d81d6 0x113e227874c9403))) (q (q (w 0x30d45fdc8070729 0x50431e844b090a 0x113e13a844f1883 0x56c48ac9151355) (w 0x2c4430687d10a7a 0x32664d686ec9913 0x1bb2680c3230dd9 0x19f471849119222)) (q (w 0x16d412d801710c6 0x56c4d586ed1a02 0x1d24227874c8cfb 0x38bc3754d018002) (w 0x1bae247848b0c22 0x251a681c2571355 0x96c45c8db1005a 0x8ac13c81b5035e))))) (q (q (q (q (w 0x14ac5ea8b70928f 0x103a5eac54f065a 0x313268dc47f07ee 0x31143a74c4d84ae) (w 0x2cce59987449a87 0x351e2a7851f1c21 0x1b8a6adcbb90729 0x16c44aa49ad935a)) (q (w 0xb7c3a0495587d6 0x361600483369abb 0x179447485771b0d 0x7e60fc8a468aef) (w 0x1c126c3c48b16d9 0x170c6444d8b8bca 0xc7c3714c899932 0x170c29e89ac9b27))) (q (q (w 0x37ae30886151b7f 0x2c2a644cc890576 0x26ac2e185b309c6 0x138e0ad84851932) (w 0xaec5a18dbf0c21 0xe92271c48509c6 0xb4e1698993156e 0x2d6a1d2c5751611)) (q (w 0x11244c84b0b892e 0x2dbe4c98b6e9687 0x9841568bbf03a1 0x14b42a785c10bd2) (w 0x2efe2258bfa855b 0x2e8c1588b4d03a1 0x1c0c1ca83f7092e 0x1c0e24282b1906e)))) (q (q (q (w 0x121441b8da90e85 0x1a5c3794b4d8eae 0x36fe5b2875697f7 0x33e2156c2ad168d) (w 0xe526fbc185067a 0x53461a4dfd9c0a 0x50461a4e058896 0xd6c28e4e118896)) (q (w 0x8da70cc57f033a 0x377448d4237828e 0xf4c2614ddd81ce 0x2282713c44907a7) (w 0x38146fe4e2d82fa 0xe040da4dfd890a 0xc8c561438192fa 0x38be632861a9c0b))) (q (q (w 0x39c6ee848d084d 0x38c617d86a69bbb 0x2b0c71fc39f14dd 0x1d3c39f8e4582b6) (w 0x26ac15d8c309c8f 0x1cfa726c7691863 0x95c3a785e51862 0xfdc1d283949863)) (q (w 0x39343c7825518c6 0x30c460e85e509ae 0x1bfc3c643a59c8e 0x391c61883a50fb6) (w 0x1bfe0de8740874b 0xa0c3fd43a5874a 0x10643af88ff1262 0x292260ecc450eca)))))) (q (q (q (q (q (w 0x1d141c28b6b0a7a 0x1d4413a81070e7e 0x106464289e31c9e 0x292612b82710002) (w 0x278c1c286b71b61 0x203424782fd0552 0x34043e946b784ae 0x29261388c1d1492)) (q (w 0x307639f8e050e8d 0x9c43a88df304e9 0xe945248c1d0e8a 0x122c6f54a498e9e) (w 0x95c3b789ab0576 0x16d46844c1d85ee 0x1fbc2b28a95952a 0x1d7c4a48c5b0ff6))) (q (q (w 0x1d5c2478e4505e6 0xaec56687428acb 0x1d4413a81070cfa 0x1d5c39f848f04e2) (w 0x29241d28c1d0aca 0x1d942458c88874b 0xe9637f874f074a 0x104408b83f9160d)) (q (w 0x19f659987568acb 0x203c15d853d1229 0x24562f2815b0c22 0x15962268ce10ac9) (w 0x374084812d0e46 0x122c0ad89550846 0x1cfc37f848f1952 0x1d343a783a50cfa)))) (q (q (q (w 0x1d5c245891492ab 0x24ba48ac6ff0e7e 0x45a524ca6f034e 0x21c2458e2301ee) (w 0x2ff45ff8743089a 0x123c1b38ca9025a 0x25541d2891505ee 0x37ea07bc74d0e9e)) (q (w 0x95c40689e305f6 0x24c404c87fa874b 0x2dac3c187a10f2e 0x10546a3832d074a) (w 0x16e42a78ccd04e2 0x2c4442082bb0b86 0x35e248ac67d091e 0xc7c2d28775131a))) (q (q (w 0x37e420a8ab70a56 0x153c16f82e31a8e 0x2c442f485c31082 0xb8c0de877285c7) (w 0x176c310855d122a 0xb8e33e848f1622 0x1692169c2d31c41 0x176c310855d1b9a)) (q (w 0x1d142a782d312ae 0xb8c23684b1077e 0x3dc39f867d091e 0x3740be8e0685a7) (w 0xbdc3fd89310eb6 0x206447f87690ebe 0x6a450d42e38832 0xdcc64289310fde))))) (q (q (q (q (w 0x10643f387b7067a 0xefc10a85a48353 0x1c2240cc4b5062a 0x904384491587ba) (w 0x4d448a85a50cda 0x123c310855d1032 0xcb41ca82e30352 0x9c46a38415063e)) (q (w 0x2f7c26c858b0be6 0x179c2ed85c30a9e 0x1d0442082bb1622 0x3dc169848b037a) (w 0xb943cf40f78e9a 0x6d40c881ae8353 0x1dbc64c87808483 0x32640d442d38fc2))) (q (q (w 0x157c52441a98576 0xb7c3a242e392f2 0x24565b5875c9033 0x24540d48b6b0ee5) (w 0x206438286090b86 0x5c71541a981ee 0x16d412d880b0212 0xe94376815b1356)) (q (w 0x6a624581a88ee7 0x1e020a4c1490479 0x170c40cc9ad037a 0x185430887e10a7a) (w 0x1d1439f848b102e 0x1c6c0a48274902f 0x1f7448e88bd0fb6 0x1c6e30885db091e)))) (q (q (q (w 0x22f413a81490e19 0x1c6c4d6877d1342 0x18842e186150a7a 0x1c3630885db091e) (w 0x1c340968cd10aad 0x205c39f81bd0c2a 0x1d1424580f70352 0x1c360f885568353)) (q (w 0x203c30685c305a5 0x3dc0de82bb0e1a 0x1dcc3a742d38916 0x32c4306c48f0dfe) (w 0xb4e16982bb0e7e 0x170c2f288190fc1 0x122c30a86110a7a 0x1c6e658870d8e7e))) (q (q (w 0x1c3438d830f0c19 0x6a60d482d30e7e 0x1d12169c0f70ea5 0xbac3f9460d85ca) (w 0x1c6e4f183848e1b 0x1c823b9c60d1c75 0x1fce3f5896f1642 0x28323b9c7730ead)) (q (w 0xfac58c48178bb6 0x24742d687ee9033 0xcb4226840e922b 0x52438f8c9312ab) (w 0x12d423686110b86 0x115420849a18966 0x11b430885c31856 0x268424784190966)))))))) (q (q (q (q (q (q (q (w 0x6a43b9860d091e 0x1adc1d249a181ee 0x52438943a5891e 0x52630885c312aa) (w 0x5243a881bd04e9 0x11b430885db123a 0x268458f84b3117a 0x18343b9848f0352)) (q (w 0x1cfc1d28df28293 0xe8408380010be6 0x4c411e871c874b 0x18442ed891d0e6e) (w 0x123c13a848b025a 0x1ade70c8394847b 0x8f245ec1851ac9 0x3dc3a983a5037a))) (q (q (w 0x1d140a4860d0ee6 0x393c719827881ef 0x52635c89e304ae 0xaec07b89d30e7d) (w 0x95c700423d85a6 0x37bc47441498292 0x14f42c983a58aba 0x8ac3ab8773901e)) (q (w 0x5263a081490916 0x2ebc2ae862b0ead 0xaec0a4848d095a 0x2afc4bc4149837a) (w 0x1d1a4aac55f101f 0x255445c87511c6a 0xbdc000894702a6 0x1cfc11581a90292)))) (q (q (q (w 0xaec169823d0266 0x5260de874101ee 0x272a11ec44d16e1 0x17943ab48b9840a) (w 0x251e0a4848b0c22 0xbdc3a186eb0ea1 0x122c247895b0abe 0x3dc0a482d3128e)) (q (w 0x25e207bc74d0352 0x32020a4c91d102e 0x157c66441a98c3e 0x10542268a2e85a7) (w 0x4ac5b985c310a2 0xb94245813f1256 0x18b446f8b728dd7 0x18b618d812b1256))) (q (q (w 0x205e18a82270d71 0x16246fc0cf0cb5 0x18fc3a240598916 0x256e25380f7128f) (w 0x26865188aed0255 0x113420888190ac9 0x26b620c8dec9033 0x24ae245892b16e5)) (q (w 0x1bae4ad86eb0e89 0x393a506c9e31af9 0x278c32f8a0d1016 0x129c4eb80f6941b) (w 0x270624589c093af 0x9d43be8e450fc5 0x4b4098871f1382 0x1bac39c873f1952))))) (q (q (q (q (w 0x122c31649c192b6 0x2614171462d85ca 0x18b413a87370abe 0x38224c2c48b05ca) (w 0x2254211803501c2 0x57469c84e10b62 0x12c42c88a7d073a 0x27044c283c70a82)) (q (w 0x3dc39f86eb13ae 0x26163a2895b094e 0x27062af83c713f9 0x18b43f082750fb6) (w 0x1e7c31a848b05ca 0x256c37589850fba 0x3dc4d684a701ee 0x18c43ab462d894e))) (q (q (w 0x16ac26888ea8dd7 0xe7427088eb82ae 0x139a4adc3a314fa 0xe6c1cb84e111d6) (w 0x18b4375895b0962 0x129c07b858b0e7e 0x1b8c02c877c91d7 0xe8c1ce8dd512b7)) (q (w 0x261625a84b1025a 0x256a50dc2bb1255 0x32a41cd8397025a 0x192c39f8985078e) (w 0x3dc316830b11d6 0x18c4642495b894e 0x15046ea49858832 0x256c4c287531493)))) (q (q (q (w 0x129c07b862d0e7e 0x274c3bc8a1a959b 0x192c2f2875307a2 0x18b4185873f130a) (w 0x2b3425684a701ee 0x2a243c0495b92b6 0x12da50dc15302b6 0x286c539ca7d14e6)) (q (w 0x23ac247873d0266 0xc2c25380f70c62 0x23ae4ad873f0c5a 0x1df2524c3c71491) (w 0x29cc0a9815b1512 0x292418587390266 0x18b439f895b11d6 0x4f4495462d8e9e))) (q (q (w 0x256e4de888c91d7 0x16b431082050ad1 0x39c14587848ad3 0x26f63d8872d04ea) (w 0x129c07b89ad1951 0x1744cf86f2935b 0xc7c1d189b50dd2 0xcf41f5841d082a)) (q (w 0xf2c258846d18be 0x16dc3698682933f 0x2846f48257026e 0x24b40da46d3820e) (w 0x1fcc031896b0a7a 0x3762390c96f0e42 0x26d437c805d141a 0x184c29e839d0dd2)))))) (q (q (q (q (q (w 0x108c39086d30bb6 0xcf43f384d5133e 0xa6462f8781067e 0x11b408384d905ca) (w 0x4da14cc3cb0962 0x251402e86550d0a 0xfc41ce866b136a 0x17411281b28d0b)) (q (w 0x4da369c6530d3e 0xbec369868317ca 0x14e2369c9e30506 0x54c27c84fb09aa) (w 0x16640da831f0a7a 0xd9c116806312d6 0x1743698dd88e43 0xe742c889b50ac6))) (q (q (w 0x108c210833f0746 0x41c1e584b10d0a 0x26b43168a3d0532 0x3dc31f86350e7e) (w 0x106431a8c85094e 0x2a1214cc4a701ee 0x317c02e833d083a 0x16b4310820506ee)) (q (w 0x10761f58415063e 0xdca14cc2990e89 0x1fbc19e83eb1672 0x1fce1f58b348da7) (w 0x9d414588510f22 0x19424586d30fc6 0x1dac4fa8739091e 0x106414c84550be6)))) (q (q (q (w 0x129c07b863f06ce 0x21443f9875a925b 0x4343b482750516 0x43620c872511fe) (w 0x129c20c83090e79 0x1d6e1e584b108da 0xfac3428cf1081d 0x2dca342c46d0796)) (q (w 0x170c20b851309d6 0x27f4428855d0b7a 0xc2439b82e509aa 0x245434284210676) (w 0xf2c258846d0eb6 0x115407b8635021a 0x13ae1b384a70832 0x123c39e848b0611))) (q (q (w 0x18d4496810d09d6 0x11544d6862d01ee 0xd9c25384190532 0xbac6f88a82821b) (w 0x135413a8e491832 0x153c36987a10a3e 0x17cc4fa87a3091e 0x122c184848b0e56)) (q (w 0x4343ae872b00ca 0x10641b3829908aa 0x43631684a701ee 0x105a14cc3d70729) (w 0xcb422683098916 0x434342c74709d7 0x171c27c46d38c5a 0x1da624789c08eb7))))) (q (q (q (q (w 0x26f421183eb10a1 0x122c172848f0ed2 0x10643db87b308aa 0x129c07b863f0c6a) (w 0x129c51e80f68fe7 0x24b613a875091ff 0x10541f58dcb0845 0x1da4391892d0516)) (q (w 0x23fc4eb832d05ca 0x1b4c316810d0fe6 0x106431a8c850916 0x4363a284a701ee) (w 0xcf42d889df084d 0x2c1c1c446d38fde 0x129c54980f68ed3 0x1b6036800c8fe7))) (q (q (w 0x10643f98c851951 0xe8c6ea873e8fe7 0x1fcc3a383cb096e 0x13ae31684eb021a) (w 0x1fce19d841f1c1d 0xcb42958ca709e5 0x107c565841691ff 0x11543db80650222)) (q (w 0x123c39e84a70832 0x18c42a7848b11fe 0xaec4f348ff8ea6 0x162c11589d30c96) (w 0x13ac654873f11fe 0xc2c31684a701ee 0x10743ab44eb821a 0x67c328441d8c62)))) (q (q (q (w 0x13cc05b87431536 0x13545978dbb05ee 0x10743ab87510a3e 0xdbc1bb833d00ba) (w 0x13ac09984b1073a 0x18b42a7873f021a 0xf0425380f70c62 0x2f5220ec7470916)) (q (w 0x1d4c316841d089a 0x12c41d18dd4883b 0x2f343a346518796 0x43439f841d0ca2) (w 0x13ac5ff848b0c5a 0x14e45fb441d821a 0x16ec2e782ed05d6 0x157429e862f16e6))) (q (q (w 0x1cfc3a98baf1baa 0x192c2f2848d06ce 0x13ac20e84ad130a 0x3dc086830b0c5a) (w 0x2ffc3168685094e 0xe5207bc10d09d6 0xa7407b410d87ee 0x1d0c5478750853b)) (q (w 0x13ae1488742883b 0x122c30882bb1135 0x278c08380010bca 0x1d5c31882571c9e) (w 0x35d2316c6eb0dfe 0x1972316c62d053a 0x1b4c3fd803307e2 0x15da328c9310fde))))))) (q (q (q (q (q (q (w 0x18c43ab87430ba6 0x197631687570aef 0x69432e86510839 0x1076316810701ee) (w 0x122c316c8190e8d 0x1074654812d0ca3 0x18b232ecc87083b 0x12d420e87530efe)) (q (w 0x18b632e84b308da 0x317c19f80a70709 0x11b44f181070002 0x10743a983cb0962) (w 0xa6e14d8740883b 0x107432ec0bb01ed 0x1076316812d0ca2 0x1d12316c63f1725))) (q (q (w 0x14bc1c8429d853a 0x1946196844d0116 0xefc1d68c6f168d 0x18fc127862d0b42) (w 0x1e12369c54f0a5a 0x3a46b546eb851a 0x1d442688d348eff 0x1d3c2f2863116b6)) (q (w 0x10742468419190a 0x186433488168fdf 0x58c6998c710576 0x12dc3bc8a7d1256) (w 0x1d4c2f283cb183e 0x69420c8c850e9e 0xa7420e810701ee 0xbc46a841638fde)))) (q (q (q (w 0xa6a14ec28505ea 0x23020b1c0f702c6 0x18c44ab846d0576 0x32142a785e517be) (w 0x106429686d30e8a 0x19a60b1841d01ee 0x5f426a852312c1 0x107c19e82850ea2)) (q (w 0x12dc1ce836f0676 0x1a7a20fc7530796 0xcf42b686f105e2 0x16641b7821d044e) (w 0x123c1d1839d0b22 0x95c334841e8da7 0x58e07b841d02c6 0x1fac1e586d3096d))) (q (q (w 0x3dc3348c3302c6 0x3dc14d841d091e 0xe741b741638cba 0xcf46a6441f896e) (w 0x17943188b5b0ea2 0x14cc0be81c08cd3 0x14ce1b384fd1292 0x14cc3a885cf1915)) (q (w 0x225c13c823902a6 0x214245892b17b2 0x19a43a98c3317fa 0x4b424680f70e9e) (w 0x179420e8163095a 0x14ce07b829b04ae 0xe14334c3f11bcd 0x4aa369c33d1ada))))) (q (q (q (q (w 0x371c1d382d9011e 0x13d4130831f0a7a 0x1d4426a8523173a 0x9e400a81530da6) (w 0x122c5ef875317b2 0x41c07b80011866 0x58c25584ad025a 0x95c29985e5083a)) (q (w 0x19943348652811f 0xdbc1ba801300ce 0xa6a009c33d1ada 0x1472033c0f7011e) (w 0x19c641408f8b82 0x1042033c65d083a 0x58e20c86311922 0x21442c885bd12f5))) (q (q (w 0x11b40b187530a82 0x11342f2848d096e 0x10743a780670e8e 0x1134245816285b3) (w 0x58e033841d0e8e 0xb640b183c70ea5 0x12dc2368bcc85b3 0x1d1c16c8651077e)) (q (w 0xe5216cc06701ee 0xfdc11c803f1802 0x21446708897001a 0x122c71188eb022e) (w 0x1d1c5fe844d0116 0x58c34285e5025a 0x2ccc03380f705b2 0x19e20e8419190a)))) (q (q (q (w 0x16420b1c33d1bb9 0x32432f42d98746 0x5c6c8441d819e 0xdc19e8cab00b6) (w 0x14ce4018850895b 0x1c8a20fc33d083d 0xf2c20f465d80ce 0x107e19e891b0ad6)) (q (w 0x15ac48d841b1b4d 0x178c20f8cbb183e 0x194c32d86f11952 0xbd41788d4f1956) (w 0x44414280cf0192 0x6942f9865d01ce 0x95c2f2861701ee 0x19c5998bff1666))) (q (q (w 0x178e22a8532883f 0x1d043a986310379 0x89c41f4669883e 0x1ac332869f078e) (w 0x2dcc299845506ce 0x129c20c874105d6 0x12da299c58b034a 0xbc4299466585b2)) (q (w 0x307c5278c7903fe 0x4446a7800f0cd2 0x3dc000865d01ce 0x107c0338b330bca) (w 0x2f7c2f18b728a67 0x16424582eb10b2 0x14cc09681330e4e 0x10642f28b33083e)))))) (q (q (q (q (q (w 0x16603380f7094e 0x140c2b48bfb031d 0x3dc0d28757105e 0x39c21380370846) (w 0x107e366869a80cf 0x1d5c48e818f068e 0xdc2d684ad00ce 0x278c213842303fe)) (q (w 0x16407b81a517ce 0x1064642865d01ce 0xcb41c5405980b2 0x106c28240678a5e) (w 0x1643a1418f8b62 0x12b61e386648837 0x123c02c85770ea5 0x32a420c8c851952))) (q (q (w 0x179463b87428a67 0x14cc256855d091a 0x32a464180591952 0x54c18f885680b3) (w 0x184c29e8a6f09c2 0x14bc44044ad89a2 0x3dc148874489c3 0x106c32e80590266)) (q (w 0xcb470a838c80b3 0x3904226808b1736 0x106e455838c81ef 0x113404586511a36) (w 0x5bc13a4533865a 0x6f207bce3501ee 0x2cc45a145698c7a 0x15de2428c69091a)))) (q (q (q (w 0x1d0431e84e30e9d 0x39c2bb44e38e7e 0x37dc3a845778c7a 0x197619e88c28bc7) (w 0x38e2332c0590e99 0x134451f84ad02a6 0x1a1627186648cd3 0x1d4418f865d0e8d)) (q (w 0x170c39f8723082a 0x121462086850cc6 0x199431e81bd0cca 0xcb42958bee8d0b) (w 0x6f4271469b8a9e 0x1a1422483df0d36 0x6f620c86650c7a 0x1d12271c9e90e9d))) (q (q (w 0x1eba25dc6650976 0x296a342c7751c8a 0x197632e869b872e 0xaec43e46d3867a) (w 0x8ac2f288371722 0x30d46e48b908e4f 0x1d4c2258141090a 0x1cfa3f7c73f0e46)) (q (w 0x12ec3f7833d0cba 0x1fbe3a381bd0cca 0x1dac3b388710edd 0x1df470287dc8ecf) (w 0x2b0c18f8b0e9007 0x1cf43f087810896 0x1d9c32e880309c6 0x6f43f78633067a))))) (q (q (q (q (w 0x1a143af44e38cca 0x286c0da44e389c6 0x1e54147873d00ca 0x8ac18587e119d2) (w 0x1d9c25d84e30ea6 0x19943f78633067a 0xe6c5d744e3837a 0x138c32ec55f12f2)) (q (w 0xcf43b387530456 0x1fbc31984bb037a 0x150417144e38cca 0x1ecc3d787b705c7) (w 0x18cc0de84e30ebe 0x203a271c6650fde 0xbe417b8cbd044e 0x246c285803305e6))) (q (q (w 0xcf43b5876f0abe 0x13cc2e38be08d0b 0x37541b7853d063e 0x1d9e19e844b0786) (w 0x200e19e83c314b5 0x1fac40187670e79 0x1976115865c8ecf 0x18cc34287670ea6)) (q (w 0x1ecc32e87b68d0b 0x18cc27186850ebe 0x19940de85390fde 0x362a271c7510976) (w 0x37f2342c4850c66 0x1d9e3d187390c82 0x1e7a3f7c4491095 0x1904171cde505c6)))) (q (q (q (w 0x1d9e02c87670fde 0x6f427187ef0cc9 0x2b0c18f8cde8fdf 0xbdc3c8828f0efa) (w 0x12143ee87390fd6 0x301c1c8477d8ece 0x6d418f804d1a36 0x200e224815b1586)) (q (w 0x8ac3c0854112f1 0xc7c2a08a78901f 0x19942718449161e 0x1e3443b8564902f) (w 0x1f8467082f70282 0x18cc3be88170e6a 0x121439f87670fde 0x15960de84e30cca))) (q (q (w 0x157c0a48b850b2d 0x190417187a28293 0x1cfc0de80590fde 0x5243ab42e38cca) (w 0x12143a9822b0e4e 0x6f43a941498892 0x41c17586688e4f 0x1214401880f0616)) (q (w 0x14d42b281490c66 0x8ac33281bd09c6 0x14d639f82e30e4e 0x1c9c29a865d0fc1) (w 0x138c17181490c66 0x526332873f037a 0x346c3778e270729 0x5220dec449065a))))))))) (q (q (q (q (q (q (q (q (w 0x1d4427186651c3e 0xb8e01d82888293 0x8de24282e5046d 0x8da271c98d1bb9) (w 0x375a11bc6650c82 0x96c32945358c3a 0x18740c685b70d2a 0x8dc0a445659ade)) (q (w 0x31c44ac42378e8a 0x1dfc579461d8506 0xbc435c86a30cb6 0x1edc30e89488cd3) (w 0x1d5a30ec2f70fd6 0x8dc620868505ee 0x522393c7230cca 0x2ee39387230176))) (q (q (w 0x25e2342c6850ead 0x89c4bc472783aa 0x24bc1a18cbd0a82 0xbe4179855f10e2) (w 0xd0c2d78d088ecf 0xbcc49788150c42 0x2a54210462185f2 0x1592210c503084e)) (q (w 0x20540c78343019e 0x1596268861f125e 0x1eda3bec3d50729 0x2bd2381c63d0e06) (w 0x341c3818c55019e 0x15dc31e8dbf04ae 0x1c0e05d82370cca 0x1c0c2b484e30f01)))) (q (q (q (w 0x199431e857705e2 0x8dc05d84d11ade 0x1f82271c665169a 0x12146df84e30562) (w 0x35da158c6650c7a 0x108c40583f11a0e 0x58471f84e48847 0x108c070865b1ab2)) (q (w 0x188421085090686 0xbe417984d105ee 0x108617b8565019e 0x1bfa211c01706e5) (w 0xac40d284210c7a 0x52405d82370cca 0x32446f42b18e9e 0x35b412b8d070d72))) (q (q (w 0x20541a18cae8843 0xfc463544e3925e 0x32406784e28acb 0x12b2271c4d11ade) (w 0x2ea256c48b05d6 0x1c12210c2370842 0x1e022bbc4850c66 0x1872256c577095a)) (q (w 0x12b42e185e51686 0xac411b86650842 0x18cc1d284e28843 0x1d5c05d8149034a) (w 0x1d0205dc6650842 0x52421080bb1332 0xe960a28d3a8177 0x1d4a05dc0bb0e9d))))) (q (q (q (q (w 0x1d3c17b81a50ece 0x52411b82b10176 0x121415686628177 0xab62978532846f) (w 0x12143198e11177d 0xac633287570e46 0x108648d82830a15 0x16ac62c44ad8abe)) (q (w 0x14ce4d1823689c7 0x1d1c19e84ad0ea5 0x52405d8533055a 0x1994158872300b2) (w 0x12b60a481a5104e 0x165a11bc63d046d 0x131465e83bf044e 0x246c285848d0066))) (q (q (w 0xbcc3c8855f122a 0x69414a833d05f2 0xbdc43087470896 0xac4156848500b2) (w 0x2ec3328237095a 0x15244bc42ad8292 0xcc158ccbd044e 0x157c19e891b0a16)) (q (w 0x1c8a256c2f905e6 0x171c27042ad855a 0x187c48d45339676 0x152619e80e70ff6) (w 0x194c1e1805b06e9 0x142c0ff818d0d2a 0x15243a9855f158e 0x69419e8c550cfa)))) (q (q (q (w 0x1eda2bbc665046e 0x187659987a71c96 0x14d2310c2370ea5 0x10844178501031e) (w 0x95c14286210abe 0x19942bb861d01ce 0x63c2758744831f 0x63c43d8744831f)) (q (w 0x13ae0b78532831f 0x52405d818f0559 0x1fec0678ce4831f 0x14ce62a80e71ada) (w 0x1fac31987011ac5 0x16cc51c4535890a 0x1dcc62c8ac7044e 0xaec3a18b090aba))) (q (q (w 0x13642428633106e 0x96470e457798aa 0x14d42bb87568c3b 0x199411b80590a66) (w 0x6f43a34533834a 0x63c29984850c66 0x2ec0a482ad0cca 0x16c1b941bd8eae)) (q (w 0xc344aa4325864a 0x25e2299ca3906e7 0x14cc11382c318fa 0x187415885070b66) (w 0x2afc46b42b18abe 0x136406482b1043a 0x157c56382f7034a 0x199411b81bd0ea6)))))) (q (q (q (q (q (w 0xab40c781490176 0x1b6c1928652837b 0x39c6b684270922 0x1e52158cc55067a) (w 0xac43a0828d1b6a 0x5bc3a0432580b2 0x243c37587748a67 0x1d0427587468a6b)) (q (w 0xc963328485064a 0xbdc3a984ad0a69 0x12140d281bd064a 0x52405d8665046e) (w 0x2ee3a882ad031e 0x199405d8059089d 0x170c5cf874480b3 0x199402c8485169e))) (q (q (w 0x19942b480588293 0xbdc3328685031f 0x16414787430292 0x184c4dc827c8293) (w 0x1bdc35b888c837b 0x26e430a41bd837a 0x121432082df151a 0x19940a48059054a)) (q (w 0x186a11bc27f031e 0x8dc53142ad930e 0x2234156423780b2 0xe040a2884c855b) (w 0x1cfc1758a3f02a6 0x63c332814900b2 0x6f20c7c2370616 0x170c2e585c707ee)))) (q (q (q (w 0x112424289910b7a 0xa944ad84a8837b 0x11244c8898b0b8e 0x18f42428c650a4a) (w 0x63c0a480590176 0x6f411b830b0cca 0x19940c780590176 0x63e0e78e2e8293)) (q (w 0x52402c82970e89 0x19942428d98837b 0x26640de82f700b2 0x9f20a4c14900b2) (w 0x13e20dec61309e2 0x386444642378666 0xccc1ca81bd001a 0x170c2e583f907ee))) (q (q (w 0x112c5a78b0f0b7a 0x8da14bc48509aa 0xbac02c423782ee 0x1946c481b485bf) (w 0x28fc0a9873f0e46 0xa5c24282df17b6 0x199425d830b00b2 0xa5e3a380bb0292)) (q (w 0x2574400820b0381 0x99400688cd03a2 0x6f216fc5bf04ce 0x19942428e5b05d6) (w 0x1640b780ed05be 0xa5c2918e4104c2 0x16605d814909aa 0x155433284851315))))) (q (q (q (q (w 0xcb429084f301ee 0x52426a80591c6a 0xecc2c240598176 0x381c21d820f0a22) (w 0x174c314862b0b86 0x3b61938adc8177 0x10c207bc0fb1055 0x144a0a4c49b0886)) (q (w 0x33bc2e085eb115a 0x5be31c856f1312 0x10c20dec4710bfd 0x2432130c3f5087a) (w 0x15c44ca4297826a 0xc96572800c85bf 0x34fa1c0c0cf0ca9 0x11d41c2444f82fe))) (q (q (w 0x1f7c37d87b48953 0x164a256c7d70f82 0x113c50744bb8a7e 0x13ae12b80c9019e) (w 0x145428980490341 0x15a6000874a8a6b 0x15a4433811f0c21 0x15de23d84c70bce)) (q (w 0x1e6a2dfc8070e91 0x16fa30dc79900b2 0x2b641ba45778aee 0x10f43a545bf8222) (w 0x1643a4462180b2 0x19f609787088ccb 0x12414446858e8a 0x19042f38b6c8d6f)))) (q (q (q (w 0x4332447b88f6 0xf4e24c83d28ccb 0x1d2436dcc3b0e95 0xc9c53c46eb8cca) (w 0x1bee2b486ea8def 0xe52381c9bb0365 0x2c04092470588f6 0x126426483a90876)) (q (w 0x18442e185e90e0a 0x11ec32082e5028e 0x147223dc6fb0bb2 0x11ea308c4d51c52) (w 0x1264581447b8912 0x30d41ca46fb8886 0x111426384950c82 0x1d9e2448641029a))) (q (q (w 0x2dda3b9c4990729 0x12542bb47758932 0x5223c0c3950aef 0x19043c041498ba2) (w 0x1c08047818886 0x10dc23084a28fdf 0x10ac1b144378866 0x15ec1ab8bf086c7)) (q (w 0x200600781108857 0xd0e0c5834319f1 0x200e5a28a4d0d45 0x201e2e8849b1afd) (w 0x185430985e50c95 0x205e0438708901f 0x1263fe8049059d 0x2d5240cc2c91c01))))))) (q (q (q (q (q (q (w 0x14f4301471b8e36 0x9ac07e80c69057 0x43c340c787fa 0x43cd426b8f12) (w 0x1c8241fc61b106f 0xf1c4e14721879e 0x4be097890c9097 0x215e00080590f75)) (q (w 0xc923f8c4a10fe1 0x17545d984471706 0xaac34f485986a2 0x76c0d742ab8d8e) (w 0x522438c15714de 0x2cba43ec49b100a 0x1114265489b8a9e 0x23061ce8cd49157))) (q (q (w 0x180a466c22b0975 0xc7c26f841708da 0x237e6b9829e91af 0x23ae0c583410a15) (w 0x22aa47fc3a906c1 0x2a62455c63b0936 0x8c2486c10f12c6 0x15143fa4915948a)) (q (w 0x121c20b491d8642 0x24be24d8952925b 0x24c624a8479098d 0x17f24a2c4871679) (w 0x252629e8b991af6 0x24724a9c26318c5 0x34432d491d88ea 0x177447a49558196)))) (q (q (q (w 0xb240b08a5092b7 0x98c63049619216 0x24b6225892c92c7 0x20824b5c49516fd) (w 0x385c5f84821829a 0x149c2e085eb0bda 0x25be31b8b5b0ade 0x2422212c5ad0849)) (q (w 0x22fa4bccc0507f2 0x324329497b8b5a 0x261e2688d6e930b 0x12da47cc8f91355) (w 0xb7a4c5c3c108e6 0x8ac65f498d86ae 0x265662b84129323 0x2aa012c025082d))) (q (q (w 0x6ba1d7c0b5075e 0x95c5d849998456 0x144c1db8430933f 0xedc21949ad8baa) (w 0x19455449b98766 0x124e24984b0937b 0xce02a80330221 0x16fa1c0c0c90701)) (q (w 0xd5c49149c180ca 0x2bfc01249238baa 0x270e21c8394804b 0x142440a82011a31) (w 0x24c41ca420189a2 0x76c18a48159272 0x15447349d783c6 0x277e26a86fc91cf))))) (q (q (q (q (w 0x4724f3c0bf0241 0xfe4209445f88be 0x27d6160844e93d3 0x224440c80c9019e) (w 0x8ca4fec257050a 0x196c35680e5009e 0xc540fd86a70d3e 0x2836243890e8467)) (q (w 0x4aa507c4490989 0x2f4a177c12305de 0x12042084a1b892a 0x283e2438a0e947b) (w 0x12da522c63714ed 0x27a524c47105a2 0xed448242118422 0xf5c65c890494c7))) (q (q (w 0x10f440a4a738102 0x25ee4bd85fa902b 0x2a0e17d82fd142d 0x17c2542c2250b31) (w 0x2a2648485cd08d2 0x8fe11f89931b99 0xd824c6c5d51319 0x8424c9caf7175a)) (q (w 0x15432a42118776 0x110421843bb80b6 0x5c42704a8f87ea 0x2a4e2ec8b1689c3) (w 0x2a563fe804906bd 0x1b9a554c5d31501 0x2d6a55fc2850d2a 0xc5c0904ac38c72)))) (q (q (q (w 0x1fde40287f6862f 0x1fda541c2f71505 0x20f23fbc3ad0752 0x13444e24ac78aa2) (w 0x2b365368af29597 0x368a11fc63f047d 0x18d452e4aed8ba2 0x2bb631a8aec94bb)) (q (w 0x1354290820f0a31 0x160c2c385d506a2 0x2bce0408b068b07 0x330a529c5d114a5) (w 0x1284529425184a2 0xc844724a538aea 0x263628f898c91cb 0xdbc1bb802f0691))) (q (q (w 0x17ec0fe882c9607 0x7f62ee88130552 0x19a584c35d16cd 0x344a587c077069e) (w 0x175421a4b179a1a 0x139e0ee84e69633 0x2c86259813303f9 0x18a2598c131170d)) (q (w 0xccc54c4b338bd6 0x2a1e31c8a86966b 0x2a9a59cc1450989 0xcd25a1c32f13e6) (w 0x33c4c24b458046 0x22dc2d78818930b 0x1c943908738916f 0x12b625687e8968f)))))) (q (q (q (q (q (w 0x2b4e1af83b115a5 0x2d360a2848718a1 0xd562eb83551b5d 0x20ca330c2870cc1) (w 0x36942ac4b558bae 0x9ec27b84f5066a 0x13542eb826905ae 0xfe42e181cd0012)) (q (w 0x1bf2134c3ff07fa 0x9a42e685ef1cb2 0x19842eb84d504c6 0x13542eb82691212) (w 0x13d40f8827c84d3 0x66c0e8827b82e6 0xffe134826309aa 0x321441684270f9d))) (q (q (w 0x2fb43e645ef8e9a 0x130c2f7c5ef0f82 0x31d4445837906f6 0x191c2f8845d08c6) (w 0x3041af85cd1b92 0x2d5414580dd01fa 0x9ec0e88dff04e6 0x145419d83b30aba)) (q (w 0x2c13483ff0dfa 0x98c26a85d70012 0x744200897e84d3 0xd7c2a8839304fa) (w 0x1c0bb8db309ea 0x153c19a84f286f3 0x11c1ad8b550b0e 0xd540cf86fd0a2a)))) (q (q (q (w 0x3426a82630bae 0x2d5453d435b84d2 0x98c1ad8177123e 0x67c144435b851e) (w 0xdee06e82630bae 0xffe0068177188d 0x17bc06e8b5506f6 0xdee1ad826904c6)) (q (w 0x14640cd819f07fd 0x13542eb837b0676 0x7421bdc26904c6 0x9ec13e855905ae) (w 0x340bb837909ea 0x14542898933033e 0x9a413184d50bae 0x3144468bb486f3))) (q (q (w 0xd6c63185e50afa 0xde413184d51832 0x2a6c1aa8334818b 0x156444584f502ee) (w 0x15bc062826909aa 0x135413d435586f2 0x11c144427b84c6 0x175c1adc19f0dfa)) (q (w 0x9a4006826309aa 0x118422d84c287ff 0x166c2ce85cd072a 0x114c2ac82b30ae2) (w 0x36cc27a827d06f6 0xd541ff828f02ee 0x98c26a85d703a2 0x9ec06283790aba))))) (q (q (q (q (w 0x346d9835e818b 0x15fc5aa86fd008e 0x98c26a80c50336 0x32062c37904d2) (w 0x23cc006435582ee 0xd6c1afc00d02ee 0x314134826309aa 0xd746d740c58bae)) (q (w 0x15c42ac435b8bae 0x9f427a839505ae 0x13da1bcc4d51536 0x744441837906aa) (w 0x1464289819b04f6 0xd6c13482630bae 0x15621bcc4d5018a 0x17340cd82730c12))) (q (q (w 0xe5444183fb03a2 0x340bb84f504fa 0x9a413185d704f6 0xde41ab84d506b6) (w 0x147c3a940c5818a 0xfec4524269818a 0x207a1adc39504f7 0x2d1c383437982e6)) (q (w 0x274c3cb437b8e5a 0xffe088870b0ebe 0x1cfc3a3869b1185 0xcec29185210e46) (w 0x203a200c0c5051e 0xbb42aa828b0916 0xedc25086110be2 0x10ec234843d072a)))) (q (q (q (w 0x3f46028979124e 0x173420080c50a3e 0x175c26a826307ea 0x9f43038baa85db) (w 0x114e59a8177046e 0x116e07f819f17b9 0x116c22982ed0019 0x13542eb83f50b9a)) (q (w 0xbb6062851f04c6 0xba60b982e904f9 0x98c2eb883303a1 0x1e8c097871e88a7) (w 0xde4229412f8ed6 0x13542eb826312f2 0x1a141ff812e88b7 0x34e43d9412f8e46))) (q (q (w 0x51468283bf175e 0x10545cb831f08aa 0x17c422e864708c6 0x1d1439f82b307f2) (w 0x24842bf87231b92 0xa1c28e855d03a2 0x3cc145812f0802 0x148c176845b01ba)) (q (w 0xacc06285210a3e 0xb9c26a85d71202 0x1054243845487ff 0x118613e84ef132a) (w 0xfe4176826307fe 0x314290845b01e6 0xffc15d846087ff 0x3cc1fc82ed04c6)))))))) (q (q (q (q (q (q (q (w 0xffe062852108b6 0xde222dc5ed1241 0x20c4682437984c6 0xaec0978723028a) (w 0xc7c277845504fa 0x37423184150822 0x148422985f108ba 0x98c2e682ed0a46)) (q (w 0x147c32385d709aa 0xacc230412f818a 0x314290845b025e 0x98c2e682ed0802) (w 0x9f2097c5d709aa 0x184415982ed86aa 0xde4097850f033e 0x17341ff8401018a))) (q (q (w 0xa3c2eb84d504c6 0x7442bf8394825f 0x179c2f482e90c22 0x98c2e68401025e) (w 0x432097c5d709aa 0x175c30881d10afe 0x311a097c12f0802 0x19411581b502a6)) (q (w 0x1d143a987230e8e 0x73c09742b38e7e 0x148c28f82b30396 0x98c14580c50a42) (w 0x326c2f8412f851e 0x173422b890908d2 0xace1fe8927018e 0xacc3988a8b1231)))) (q (q (q (w 0x8ac00082630bae 0xacc07e874a8567 0x148426a828f0002 0x9a40978401018a) (w 0xd5607f874a8567 0x844157868506f5 0x13e415d89d3025a 0xd54006817704fa)) (q (w 0x2ebc2c983bf0a7a 0x175c143851d0aba 0x1004290826309aa 0x147c11580010516) (w 0xa3c062852304d2 0x2a2c0d742b38566 0xd5613185d702a6 0x9f416a82e708a5))) (q (q (w 0x8ac13182b306aa 0x14843a3426984d2 0x148c39f8269018a 0x4bc3a44269818a) (w 0x29ea06dc0db04d2 0xe54143851d0afe 0x9ec07f800d02ee 0x100413184d50bae)) (q (w 0x4398426981b6 0xbac4f542b38e5e 0x1f2c3d5822b1a2a 0xacc13187490002) (w 0x1d8400087628567 0x9a4159c83f0566 0x148c28f8521051e 0x36c145812f018a))))) (q (q (q (q (w 0x3f407982b284d3 0x148c28f852104d2 0x36c145812f018a 0x9a62b4874881e7) (w 0x249c21d877308ad 0xa3c134827b07fa 0x1484200812f01e6 0x135413180db018a)) (q (w 0xd6c13442b38bae 0x135413180db025e 0x12f430943558bae 0x13b413e435b8c1e) (w 0x98c2bf888d06b6 0x10cc2eb843b0b86 0x3cc13483550932 0x314200812f01b6))) (q (q (w 0xde64be899686b7 0x66c0cf888d05d9 0x10041ad82ed8a3a 0x175c26a826301b6) (w 0x26e4176435b8566 0x9a41aa835b08ae 0x100409780f3051e 0x98c06d80c50a42)) (q (w 0x31615985d709aa 0x1d2206dc1511011 0xc9c44e40f381a6 0x5461628a68825f) (w 0x180a159c32d158d 0xaa40f042ed8736 0x23c21aac5ff03c3 0x1b9a1adc02f005a)))) (q (q (q (w 0x1dd21bdc347083e 0x30e444d43ff829e 0x1d72200c54f107a 0x107e3ce87a312de) (w 0x1d321f2c14507c9 0x17444974453928a 0x1186373828488bb 0x176c2d5894b0c5d)) (q (w 0x12f6267893e88c7 0x2304451839b1841 0x13b6102882c8987 0x9ba1b1c04706c5) (w 0x122442f4587827a 0x16760a688aa8b37 0xb7a1e9c44307a5 0xfec4b542df8a3e))) (q (q (w 0x17c625087f68bdf 0x1d52303c44b10c9 0x18fc5b7460988f6 0x5be2e9816e8c23) (w 0x116a323c3571359 0xdc1bd445b8b82 0x198631f8e2486f7 0x27a34dc1a50e41)) (q (w 0x27e05a80ad0412 0x28443bb853d1779 0x2d6162831f080e 0x8265cc8ccf05dd) (w 0x1b9e31b85eb1615 0x145237ecd5b0e79 0x173c2e088b1040e 0x347c0ef88908e17)))))) (q (q (q (q (q (w 0xf044ed47218592 0x1224175812a8ebf 0x1dd641b87988ed7 0x1fde290833109ed) (w 0x175426a85211051 0x174424d8b7e903f 0x402c87bc9053 0xf6c24c84c49063)) (q (w 0x20c641887c8906f 0x1d863b680590ec1 0x1db60ff82050a15 0x22c21c1c38306e9) (w 0x20408b483f8afa 0x21962438b5290bf 0x2cea446c1850ff1 0x20ba44ec3f708f2))) (q (q (w 0x111c57148a58a06 0x19a617a86689157 0x23c658d8e0d0345 0x67428b80430425) (w 0xac1ad40438a3e 0xd6e31c8a768427 0x222a484c4811855 0x2b92497c4d5065a)) (q (w 0x11e45a74933980e 0xff4408493f87ee 0xe52408c44501ea 0x11cc2fd487990f2) (w 0x25ae2458a989297 0x2bba4b7c34f071d 0x16c445f49799852 0x2b8245fcaf108ea)))) (q (q (q (w 0x123c276497d8442 0x12c4101859689db 0x1bcc1dd83828407 0x18dc634497f8ad6) (w 0x265e18f88c2932b 0x28ca4d6c87315d5 0x7444049db8496 0x228a4f5c5c716d2)) (q (w 0x23ea1aac5dd06aa 0x126460748fb8126 0x381c3174a3386ae 0xfac586862e94ef) (w 0x147c0b74a7b8b86 0x2a2e373839482df 0x227e0e888b1113d 0x144621d85110c5d))) (q (q (w 0x12da563c5e50c99 0x5f453b42ed85da 0x174c28285090aba 0x12c41cd85fa8a0b) (w 0x2240334a7788e6 0xc8469c406787c6 0x151c54243e38782 0x24be290892e95c3)) (q (w 0x1182571c4871671 0x76c48a446184be 0x349a0edc5910b2e 0x14bc20d4915876a) (w 0x24de24e89368837 0x14d2577c49d18fd 0x173c2b784d50a3e 0x11e424b88208a6b))))) (q (q (q (q (w 0x23261ce88c89043 0x6c2585c0590ea9 0x2a8c5274b0d8216 0x135428f8b2a9637) (w 0x24c621e89309657 0xa7a59cc5cf1665 0x295a59dc117010a 0x295e0b3868d05ea)) (q (w 0x393c38d4b47802a 0x2d561e58c94969f 0x1b8a5a1cb430719 0x3e45844b678a7e) (w 0x2db624f8b329613 0x196434083c9026d 0x38c6c78b0c8793 0x61462682fb01be))) (q (q (w 0xf4e1e98394961b 0x21125b7c5dd14ed 0x21162f5849f10da 0x27f25bbc2c1146d) (w 0x11b447c49fd82b6 0x6f42d68da09707 0x364c20b4b8588e2 0x18ba5c3c46d0bf2)) (q (w 0xd443b4408f811e 0x22223b4c4471766 0x222612b828503fe 0x2c1e42f8b07022d) (w 0x2e462e8849f17a5 0x1d025c9c34f070d 0x96c67d428b8516 0x2e7e24d885a973b)))) (q (q (q (w 0x2ed6292835115c9 0x2ef61a584990779 0x24e649d89390729 0x24ee2218643028e) (w 0x1f0a432c44910c9 0x2f563e78bbf8002 0x1d4c49d886504d1 0x1d4c63682689277)) (q (w 0x2f8650d839497b7 0x3f44938a1b1495 0x270a493c5d90886 0x176422180ff0bde) (w 0x17bc493800c8bdf 0x17be3a3893b17b6 0x249e090845f0255 0x361465942e185c2))) (q (q (w 0x170c23482b7082a 0x11b461542b78252 0x270e525843a9277 0x1d2a5edc0a50e91) (w 0x215c3e24be580b2 0xbe45eb8d1697cf 0x28e60648a3897db 0x25ea5f7c4971671)) (q (w 0x2e1c4d94bf18a7e 0xb1c3544b8782b6 0x24465c1891097ef 0xada018c0310e81) (w 0x122c6c38b6b185a 0x14fc64742b785ca 0x2e0e22f812096d7 0x2fee2b785c119dd))))))) (q (q (q (q (w 0x33ca600c8d90255 0x30342084c058066 0x15c41ab8516981f 0x99e133827c9833) (w 0x1b608b807900d9 0x1a3a03cc9230729 0xcfc213468f8a7e 0x30441c740eb81d6)) (q (w 0xbd446245178a2e 0x15ec5b14c1185ee 0x27d616489f496c7 0xfdc51e4c1d84f2) (w 0x29a446b8b6a947b 0x25744ba48d78a7e 0x224e4498afa92bb 0x145a4bac0e70e95))) (q (q (w 0x221228bc039008a 0x2c72442c57b0942 0x319c2664c219c42 0x53e0a783ff194a) (w 0xa121ffcaf70729 0x2fd2266c257183a 0x13ac3514bf582fa 0x39c142817f09d7)) (q (w 0x30d46c04c1d84ae 0x31f42fe4c29898e 0x206460e4c318592 0x20642754c1d84ae) (w 0x101c30144eb84ae 0x504265440794d2 0x30e62438b969867 0x1c3a203c53f080d)))) (q (q (q (w 0x25ba620c79110fe 0x26624b7c395180e 0xbc455d4999830a 0x31162e88b329577) (w 0x1d0223fc47f0821 0x82c05842dd85ba 0x16942a88536988f 0x22b61d48357115a)) (q (w 0x2aa628cc1319b1 0x7ec6b44c578422 0x104e2e1841298b3 0x12cc27682a90791) (w 0x204c45181e31a46 0x2e9e2928ba68793 0x2f1262dc5dd1aa9 0x7ec2cb4bc58696))) (q (q (w 0x43b04c5f8ac6 0xe4c24f89928ec3 0x9645058a389327 0x31862ee890b0582) (w 0x318435180c90ca9 0x242c261836d18be 0x2942630c0550bba 0x275c18a8afb03aa)) (q (w 0xf0c1bb4a518586 0x3552632c8c918c7 0x319e2ee85638ac6 0x1aa437186d11739) (w 0x157c5428dd5142e 0x19544648d550786 0x319c2a28d1f0daa 0x15e02e80570bba))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,712789),(2,220453289377796),(9,255041945181172799619350069264),(13,66498889919009148279898245),(16,98967322140813),(18,8302007727800624390277),(24,8412152194057900466201),(25,328784215422476295),(33,72846562322417913339175047),(36,1148550411634647175),(37,64987179143083960426365063),(39,144128933447737351),(40,508946894765039623),(43,314474553079705560948094083081),(44,16980287575),(51,72846230199944401588134033),(52,21761550277852453192908804),(54,7969714099905612628113),(60,8523409191831235911890),(62,8043685736430227824773),(71,77078097870500594793889958),(75,623994323909329218578687262853),(76,1107986125592780823),(77,539804728687429599709489143940),(79,62871743399174749788635270),(82,10201243701),(83,62128917127173),(88,7674638256168252850309),(90,70126146709430938404134965),(93,77380661375799829842026646),(97,100067639189659),(98,127008962437301),(99,118209782169747),(109,554663636563574358597918916748),(117,423386198628032519),(118,4612194980717128228937),(119,3172948079714691497988),(120,688378080897443154994013593618),(121,14227513369),(123,8523364151435908800665),(134,14295916750),(151,486444291267928137),(156,572010484829167641),(164,9408852905719624179910),(167,633901772974222062693402550417),(168,4612172462717045055541),(177,77380660758732454326886425),(183,9408924972111030132919),(195,864774697043623989),(199,9445872508950931792053),(200,10847144912193109417993),(212,4685972942113311342617),(214,68725651316796),(222,563017030140862524),(227,174830805057590),(228,216195324652478471),(237,279807697290302658488111005712),(240,490927547849539630),(242,14610330273614366457897),(251,508963388110798895),(252,33852284393686771089858576),(254,4686035996358868467764),(256,38085295852459621597265964),(257,631424986975576898877453369392),(260,76171182140351089443504288),(264,16040190086),(265,47832446869511),(268,1783457341564592145),(271,14905478150204336472081),(273,495452588557656105),(281,152460957053539787164830354272960368492548),(283,8707894651364685815941),(286,1031441426750709913),(287,1139543212245393585),(288,88859811120687052333850660),(291,106115355779217),(296,1153054008711544977),(304,9076811516241478590662),(307,103366241058963),(308,1753300),(309,117661972742198),(310,9335160511064274591891),(311,990895282853126277),(313,74357830281905344559308966),(314,1139537711398584407),(317,9335160511064878801074),(325,12953509940),(331,436884902009708561),(332,119860794826897),(333,11342651444),(334,252559415088153366084869865478),(341,12064612022053197168684),(342,9445872497403442348197),(343,7674732831760427630725),(344,38084963779533401053650969),(345,8892371100950303678637),(346,118211795779737),(347,77380587588826833404625089),(348,1040455223679312073),(358,77077913362491722225729560),(359,1148550411634647206),(360,8389304401),(361,4685981958108659130390),(364,62129789706320),(366,12953559092),(367,9076883578784258318534),(368,7121280977101072253068),(369,9076622340863510519943),(372,1139536611954278573),(374,563003285909766176),(375,76170444067904166254870668),(383,1765446242194079790),(385,314470622262866765796719558672),(387,62129655521328),(388,139102718173380),(395,1157531217844977804),(402,70125667467947571359662214),(405,436899746289295377),(417,463918594066161671),(426,4686035995257477693486),(428,8302007728900203028615),(429,77077913376038258994585776),(431,70126147164364877029589126),(433,1035947224730230935),(434,633902378359595182179548192902),(441,572019281995767869),(444,1080969473349263401),(445,459406749175447591),(448,218256615088134),(449,4899520520),(450,378315564046663684),(464,12953264180),(466,8302034753247350694033),(471,7637744768020833730696),(477,1787969185918369801),(484,314474552489441286234086834200),(489,9445746396616359338185),(497,436895897998401561),(498,9408924968812025708689),(502,617055276256231441),(505,1751947539684941842),(511,1148536666665369798),(512,9335137995816192082120),(515,563012082606972988),(521,138003206545604),(525,567042432419807965872540426376),(526,224853684854790),(527,631419243692845806467982819368),(528,495452589698629687),(529,40136872099845),(530,67625804152854),(533,9408884439714182652111),(537,999917878962077846),(539,628947897159993720095716720790),(540,1013428127551529110),(551,17531453724441157293981700),(553,14430150752),(557,9408970008105223291046),(558,1148541614467752086),(559,121508518387858),(560,88859811125186252303917062),(561,9408947485154250383430),(563,1148538315932745878),(573,139103321989303),(575,1139531116745236690),(577,139104060399804),(585,12913288358482223480912),(594,391835709717291015),(596,4612104866388080902148),(598,623962887852995544361357443144),(599,1819489987478298665),(605,563012083211083824),(606,9076870067981147463751),(609,69827377569862),(614,309501634506904309066553769988),(617,213861857525859),(621,508966136890007569),(624,8449626716386238996613),(625,554003234219024457),(627,486444289657118765),(629,37781071932996831668412441),(630,572025878663061551),(642,77077212179042539022336070),(648,5172633493308279950223075567788182),(651,574474001738252496559116836999),(653,1026939476592099475),(665,125905424130100),(666,77077913371533558110601384),(673,3154452488),(676,4685936913317500477465),(685,77078319244940828349309135),(689,572025880340996143),(690,51682885181459),(691,1153061709118578919),(692,1753173),(699,9445872500154771898583),(705,76775645059170552631640265),(707,990895282383364229),(714,4169450593401734242312),(717,1139543211977195665),(718,9408852905719489896601),(735,4990022472863264430258459691393032),(753,8485894127209840713753),(759,1013416031312281672),(760,9445881502405955821775),(762,37782953708079925550268453),(768,563009333223661605),(771,1013427024415604872),(772,123708011634812),(774,16980090944),(776,1139543211641413806),(780,391858251249393671),(781,1139528366354497600),(782,30225543832836829366861830),(784,139103322185941),(789,140754603065566),(790,76473450484245892672528553),(803,70126220951342823417462991),(807,213856219611140),(808,8449568166842304110745),(809,216055242866692),(810,218254266122244),(811,8855464086055177527368),(812,213858904293420),(813,222652312633348),(814,572019281995767849),(815,224851335888900),(816,1139543211641413792),(817,9335178533710396661980),(818,2072663),(819,3252489),(820,255041944627689409866260168708),(821,391853304319385607),(822,1153060608197492910),(824,725163660230246464),(825,3252501),(826,138544975421525),(827,3318037),(828,12953264168),(829,3252503),(830,79169199546393),(831,1153060608666992819),(834,105562780213273),(835,3318049),(837,3219749),(838,3252517),(839,563012082607030340),(840,69826572550191),(841,4575080794195117850668),(843,3252519),(844,3285287),(845,8855468541822558871569),(846,508963389318815791),(847,216057927548972),(848,1787976336703905810),(849,217707194990636),(850,1801487135586017298),(851,222105241501740),(852,224854020571180),(855,68726725247027),(856,218259904036963),(857,508960090515578897),(859,9076694401208206672007),(860,222105711337516),(864,138546988810332),(865,69218973125751846554542140),(866,3187015),(868,3252551),(869,1008905282778824789),(870,3318087),(872,224307217989731),(873,463918595274252313),(876,124801348304932),(877,139103322153046),(879,15100813376),(880,3318111),(882,14315123785353289572356),(883,1148550411634614491),(884,110621361583211282659147817),(885,16980385876),(886,454900949786730537),(887,140202833862874),(890,8892371098750474723463),(891,486445391383535689),(893,9445746393866841956512),(894,5192893615759504405207919530852376),(895,140754468642868),(896,17114603743),(897,255033179288258360753170481156),(898,139103322095809),(901,77078282337941882249027756),(902,139100905013300),(909,3468379745206075965444),(912,572025875844210733),(915,4685981960860659458085),(940,84116263829544),(941,1062975420302393508),(943,53332018798624),(944,92367298945064),(947,1139534415212847257),(948,69823399119555766512722052),(949,1139534412930875532),(950,6912786479),(952,131407545245776),(953,123710025187543),(954,117661972824128),(955,563000534983155748),(956,10805780496),(957,37782953708079374922121269),(958,132505782591689),(959,1787976884513071108),(960,9335065929424517537985),(1015,819738705199775877),(1016,17114587351),(1017,4706034071859284243751928628248601),(1018,563009333223923780),(1019,8523427210626784854149),(1020,463909248217432086),(1021,463922444504735766),(1022,1148550411634647238),(1023,30239724216356),(1024,17593863946245),(1025,14610384306913283522592),(1026,1153061708313116883),(1027,140204712927447),(1028,990911775527551116),(1029,51682885394454),(1030,391843407506776071),(1031,76473413590753348012212412),(1032,1148541614467260563),(1033,69827377725500),(1034,9445818456958974992544),(1035,110511187370000),(1036,562979093835259945),(1037,1085493417432424617),(1038,12281446452),(1039,1040457422434017446),(1040,77077323021672859131453593),(1041,977365238222061640),(1042,123705863905344),(1043,35187996295192),(1044,9408852906269715611783),(1045,130300517253180),(1046,69827377872990),(1047,572017632124526614),(1048,139103657705574),(1049,9076838516396282732694),(1050,1013428127148482695),(1051,68010194893611054184792209),(1052,10805780544),(1053,10268180520),(1054,1085497268072390852),(1055,1148555909729673388),(1056,9445872508951536042172),(1057,9408924967160006467756),(1058,77077138554231571474866308),(1059,9445872513898734166197),(1060,1139534415280136405),(1061,62129789771873),(1062,9335079445719279796384),(1063,1736791),(1064,139102718173394),(1065,100617327526020),(1066,8412399913481976782872),(1067,139103254085719),(1068,574474001627545014367587459225),(1069,9445881516150320717996),(1070,56631627382820),(1071,7969898751338826875013),(1072,10805780576),(1073,391858250309730311),(1074,123709353959557),(1075,1139534415481462938),(1076,1153060609606820021),(1077,1144045712428294318),(1078,1126021967399051411),(1079,572019281996038214),(1080,463926289976598566),(1081,118207768879236),(1082,84122774044758),(1083,100615582834820),(1084,1040451374045380680),(1085,12953395252),(1086,77380661366794279854874822),(1087,508942496047505425),(1088,8560320698775009566884),(1089,9076816018191838306482),(1090,77380661434359820211380431),(1091,10847144930335655264275),(1092,255033179546553311831286497284),(1093,9298240004618901536964),(1094,463909248217456662),(1095,117112082825309),(1096,32989040255012),(1097,4612172462716843630628),(1098,572010484829143110),(1099,16980091054),(1100,1139532766281162899),(1101,1139543212379906212),(1102,1031448024424554697),(1103,77077544414123640489361580),(1104,454892702644117542),(1105,69827377856604),(1106,38387195225429858958237718),(1107,8855464076159572877366),(1108,508960090381426720),(1109,8523395679382079217814),(1110,348489191548167299690793469059296006611112),(1111,9445818464106941382829),(1112,140204578291884),(1113,562985691106377760),(1114,4685909891719534927897),(1115,4612194960922965811241),(1116,567514579836780588),(1117,83015275585544),(1118,4685981958111276490793),(1119,68726255427657),(1120,6241722438),(1121,328801260268757017),(1122,4649079462212430839852),(1123,8412616117598292582454),(1124,8389607493),(1125,8892402629997260054577),(1126,4612194985665198825513),(1127,508960089106333704),(1128,4169401049959085973529),(1129,328798508603850769),(1130,508960089106333764),(1131,7969952775290217078844),(1132,12685058222),(1133,68725651431484),(1134,563000536661000252),(1135,532374972499518631726086824086),(1136,1153061709319749811),(1137,4169401049959085973511),(1138,53332018872393),(1139,328793011515498503),(1140,1153061709319946478),(1141,495452588758982663),(1142,30240126844950),(1143,118761551708253),(1144,4848070368971887026478075889385639),(1145,8560320698775009263749),(1146,563017031214735452),(1147,3726571094801937383449),(1148,4612140932571314167849),(1149,8892267487368991350926),(1150,1031445275444158597),(1151,1035942826683719814),(1152,9224480046622218576019),(1153,4868332964281059952611038222991496),(1154,936832844864536709),(1155,999917329071923353),(1156,1031444725486993609),(1157,563017031214342189),(1158,66498853138067005710278681),(1159,1031448024491663561),(1160,65289853135170858488602665),(1161,118761685950660),(1162,126457260597391),(1163,13825794191),(1164,328789163828887577),(1165,495452589698629654),(1166,68727060734025),(1167,117657945956485),(1168,77077544414117043620905126),(1169,8523409190731657134287),(1170,1071983720276877513),(1171,846778995265650828),(1172,74357239909522245437104278),(1173,76473782543651419266187424),(1174,123709353918617),(1175,9298240004069145616585),(1176,9445746396066402181280),(1177,70125999554385140944257157),(1178,67627347927110),(1179,77380661380305078804144288),(1180,9445818456959042117792),(1181,1031441426750709853),(1182,563017031214735420),(1183,123709756711065),(1184,563012082606833700),(1185,1044962114592628775),(1186,15101255893),(1187,141304224686144),(1188,76171182140351087295570042),(1189,68727664902241),(1190,53332622385175),(1191,77380587593332082769060007),(1192,121504558719036),(1193,9408979012556504359093),(1194,222656809082886),(1195,9445872513900143747260),(1196,463918595878494230),(1197,572025879736918108),(1198,609136625549358438073316745351),(1199,9445881514501657378982),(1200,563012082606710829),(1201,9408965501757622247605),(1202,9408852906269715513494),(1203,8892371099301170454694),(1204,8892371100950437871782),(1205,139102651064516),(1206,508966136420106257),(1207,70125999554385140943749255),(1208,68009493737162027396350088),(1209,495452589698654246),(1210,117651435364375),(1211,117659959222405),(1212,3763523147338711506950),(1213,4612172462718655832137),(1214,562985690569449504),(1215,311994743918371024513783767058),(1216,990895283188793477),(1217,56631627399206),(1218,216057591832582),(1219,6913040431),(1220,1148550411634352305),(1221,68725986893856),(1222,1085494519158989007),(1223,6494006103054195196039),(1224,4169459609948582846505),(1225,77078097834465200302645448),(1226,77077913344508114606137545),(1227,887249263464357913),(1228,4169428067157797052452),(1229,360328106927726617),(1230,1153061709319946462),(1231,562985691240636452),(1232,564567156693426008650593665184),(1233,1157564208629153856),(1234,77380144799411771899838671),(1235,9408924968811891458255),(1236,117112149426308),(1237,454896551270432809),(1238,8523395679932774555780),(1239,4612194980714980483113),(1240,4169401060404647960601),(1241,563009333827960868),(1242,508960089106317320),(1243,68727060832288),(1244,1076479072627450006),(1245,31131979875570177766735876),(1246,3800358072196287201305),(1247,1787959290313760772),(1248,4990022472863264430258460295430169),(1249,74357129242571351646609558),(1250,563012082607079492),(1251,1139543212245655733),(1252,3173083187703512612868),(1253,567485442510143532),(1254,50583239802961),(1255,572018182081609760),(1256,88255274414892394825711620),(1257,508942496047636512),(1258,515045322516465967765447049350),(1259,59927746158624),(1260,105559626096665),(1261,132503634845841),(1262,62128917225504),(1263,8560329707622524969126),(1264,563017030409134125),(1265,51682885427219),(1266,1148553160883462366),(1267,846764701010518156),(1268,118761551593619),(1269,4706086068968265568331064403099785),(1270,4575067281746565644332),(1271,139102651064521),(1272,9408924972110560551113),(1273,118209782145156),(1274,309503447969474753250602401796),(1275,9408979023553701355727),(1276,463924642386993193),(1277,9408812373322977894601),(1278,37782658352987170354176022),(1279,3726625152843020312601),(1280,38385424153325907069779974),(1281,7674750854956036792453),(1282,1153027620096835617),(1283,1148557008099082294),(1284,77077839584549018143350918),(1285,572025879736918076),(1286,125909182619849),(1287,8302034749398523125920),(1288,563009333223759925),(1289,328785314934104086),(1290,572019282331623504),(1291,2361457992901419450412),(1292,37782916774043436552929324),(1293,9076811514592278274198),(1294,563012082607071280),(1295,563012082338537504),(1296,4612194980717128228900),(1297,175375997321260),(1298,68725651152941),(1299,567488741313462316),(1300,567488741514788908),(1301,1026889442101305392),(1302,1148557009375445175),(1303,125357748953229),(1304,68916889244808477935108256),(1305,8523409190181364228249),(1306,9076798001594171441302),(1307,68725651243067),(1308,247606143699950350403966803974),(1309,1148555359906676951),(1310,14698610901),(1311,7084396500551491420312),(1312,8389435477),(1313,1040453574143418569),(1314,77077913376038260135559344),(1315,33852284393686771224117264),(1316,68725986992160),(1317,119861197480135),(1318,68725651284027),(1319,378330957209452548),(1320,562985691106353184),(1321,1148557009375387855),(1322,179771359150084),(1323,30225543814817483055210500),(1324,1148557009375445207),(1325,360328107062009881),(1326,9408979025751449460929),(1327,1112516666678870180),(1328,68726255132717),(1329,7674777889197714972805),(1330,1139540462862188716),(1331,8389435473),(1332,563009333827764284),(1333,563005485268828192),(1334,56631425687559),(1335,59380540940324),(1336,18610672678221916912980718385530798089),(1337,65289632116567778698338437),(1338,77078356138427326098120900),(1339,68727664812126),(1340,59380540940356),(1341,9408947493956248854598),(1342,6778757156),(1343,140202699604183),(1344,9408947495606255362220),(1345,571990691472113708),(1347,1148550411634589889),(1348,76776087812551869449257115),(1349,1148550411634614478),(1350,9445872497404247711908),(1351,9076798001594171441305),(1352,9408924972110828986569),(1353,8191327264458147291289),(1354,77077913371533560258347208),(1355,378330957544996868),(1356,120960709206212),(1357,108312969494662),(1358,74357719596934553157623974),(1359,436889300592959505),(1360,247720521641435143),(1361,2751774725),(1362,77078319285472674971369664),(1363,1040449725718405270),(1364,9408924967160811806892),(1365,972895723387936791),(1366,9408924972109151125670),(1367,90712930852872),(1368,9408924951217557602464),(1369,116004651442244),(1370,564567156877839405092045127845),(1371,132504104681649),(1372,1008912431550562358),(1373,213859374129196),(1374,999917878961684551),(1375,118478493705750165850341382),(1376,8412688192243150422148),(1377,9408965510005369061569),(1378,9445872508951535780027),(1379,9482775009796506255552),(1380,609133602681357536392912240786),(1381,563012082741321796),(1382,463924641380319239),(1383,1139543211976859812),(1384,563012082606932016),(1385,77078245480472634164043910),(1386,68725986557969),(1387,436900845800595473),(1388,9076798001593969074199),(1389,9297978721614351212598),(1390,4612194980717128228932),(1391,68915708509054978114191514),(1392,563012081197359145),(1393,8302034751048126169233),(1394,8560262142083443769477),(1395,70126110225840185393356998),(1396,8191327264457543311495),(1397,8523395679932774531204),(1398,1148557007630491841),(1399,77380661380305079072579744),(1400,68726255534153),(1401,110511187443849),(1402,2089231806845254059076751080964100),(1403,1148538315999994054),(1404,631423777164367615204283351078),(1405,563017030878896181),(1406,1076486768202145926),(1407,123709890928846),(1408,119859250946199),(1409,12027736550504988745796),(1410,1035950524204638342),(1411,7969898751338826875026),(1412,8523368657784918974599),(1413,14295203927),(1414,4685936895723972141081),(1415,69218862422775455957721223),(1416,9445872513900143747292),(1417,4612194980715181908021),(1418,4612194980716322824252),(1419,2048766024654777453000669905854468),(1420,8523395679932775022742),(1421,3099287214106366590982),(1422,1148557008704340161),(1423,508960090515644448),(1424,38388006895683750760710169),(1425,508960090381033489),(1426,1049447026616762533),(1427,463918595744276548),(1428,120960977641668),(1429,1085494519158710445),(1430,508960090515800137),(1431,1085497268072390820),(1432,436889297707253777),(1433,1153061708849987803),(1434,1031445275377049733),(1435,1765480327457226798),(1436,1153061707843354843),(1437,534848132126051359691210145937),(1438,123709823836373),(1439,508946894630887441),(1440,1035925232349929606),(1441,4706091021635264702561671072637064),(1442,116561655931021),(1443,3689641578957212287013),(1444,391858252256043033),(1445,9224480049372071608498),(1446,1153045213960806545),(1447,28412966872745219692101636),(1448,77380144799411771899830473),(1449,990910679573143685),(1450,4612194978517903646793),(1451,9076883578784056991945),(1452,9408884439714182586569),(1453,9445881521099398504670),(1454,8302025743298712903840),(1455,8781695141208057897161),(1456,132506252427473),(1457,1153061707843379407),(1458,1153061708514468047),(1459,4612194980715181809705),(1460,70126147096801536703266948),(1461,563012082606768164),(1462,1153061708849963223),(1463,69827377766494),(1464,1031443076219551945),(1465,1139548160517644476),(1466,5608377720136916172824),(1467,68725651234869),(1468,9076770979996205965462),(1469,4685909894469454929945),(1470,9408879927867479834831),(1471,9076798002144061571207),(1472,9335137996365948010660),(1473,8154307659574887465100),(1474,68725986992188),(1475,534854476883351220476549963817),(1476,139102651064473),(1477,9482599337519362523272),(1478,1153060607593439420),(1479,1130525566757953671),(1480,1148538315999994006),(1481,70125667467950870096281735),(1482,314467601055266492132563820548),(1483,120960776315027),(1484,138554573168781),(1485,1031441426146336915),(1486,549493036447866899),(1487,77380661380305078736838828),(1488,972865490711134217),(1489,9408852908469007302810),(1490,65289669010057028514816133),(1491,8892402627247341117606),(1492,508967235931873297),(1493,138554573168829),(1494,9076798003793396162695),(1495,508967236401635369),(1496,562985691106394148),(1497,1040449724912705683),(1498,72846304000439192561197189),(1499,1148557009375502517),(1500,77380661380308926490812592),(1501,2597141),(1502,71939388270291888180371598),(1503,139652204838999),(1504,1049465172316979241),(1505,70126220906302428560302216),(1506,65289927291497307480203399),(1507,77380661380308926557970608),(1508,97314363261008),(1509,4990042282019735149658621567631494),(1510,1031445275242733721),(1511,1126021967398944915),(1512,120960709206169),(1513,9076798003793396162710),(1514,139652339761278),(1515,1819489987679658030),(1516,626473225859204676597299257377),(1517,14228324405),(1518,968374537145335958),(1519,1148557009375502556),(1520,9076811512942943649942),(1521,30829748465705265861550086),(1522,16980295893),(1523,139103255052384),(1524,19647073935790005314174980),(1525,55530706509832),(1526,14905541204447678767136),(1527,1153061707843379419),(1528,4612194980716792684617),(1529,589329584920792348176835461254),(1530,9408924972660920205351),(1531,15089999637986056552494),(1532,88859848212345678522023942),(1533,1153061708514517219),(1534,79171347292193),(1535,83569393803297),(1536,990891435502076044),(1537,563003285440069692),(1538,138847336004556071919163742092154506379268),(1539,123709689569481),(1540,9335133486711153532953),(1541,8389607484),(1542,14832804046),(1543,118761551708366),(1544,4095636587263532916780),(1545,563000534513369133),(1546,391858251249369095),(1547,9408852905718818726041),(1548,8892375605649576943782),(1549,125908511531209),(1550,37782141857665005685907481),(1551,9335178463332792803345),(1552,9408979015305484943553),(1553,140754602025055),(1554,9261373532570748764310),(1555,572025879535558743),(1556,9445881507354093748384),(1557,1031445275242807497),(1558,131957302001805),(1559,138003474981060),(1560,563017027187785773),(1561,9445746397715736690841),(1562,9445746396616225054880),(1563,436884902009765913),(1564,123709555384467),(1565,139103322169557),(1566,123709555384530),(1567,132507191951535),(1568,72542264440274665255387161),(1569,631425591254415637752457429094),(1570,1153061707239350487),(1571,72240992355726661814173829),(1572,463893304023654407),(1573,9408979023553500029150),(1574,463901001746030614),(1575,140754468692149),(1576,311998672226267959913659908135),(1577,47833453633555),(1578,463918595274121235),(1579,72239811696543703319511174),(1580,7583957039),(1581,69827377897582),(1582,2398315446753523138568),(1583,69826572320815),(1584,2576175538828431356370833635352580),(1585,62127306473480),(1586,563017031214505992),(1590,1085491219550249153),(1593,8117526774615044055237),(1595,1148555359906676919),(1596,47832447107091),(1597,10805321822),(1600,423386197419933721),(1602,139652338819167),(1606,8412706206641659904132),(1611,76473450434700800018735264),(1613,9408852905719624155286),(1614,1139534415213011140),(1615,999917878961823879),(1616,8191327264454791602311),(1617,1157557610485874752),(1618,123709689569425),(1619,124809335447748),(1621,30829305680793252013326340),(1622,1144037465621504206),(1626,8117549280517546090629),(1627,8892402627796626940069),(1631,508967237542551600),(1632,16980353230),(1634,9298240007367076315296),(1635,495452587550883862),(1636,495452587550908438),(1637,999917878961954963),(1641,8707908163811694452869),(1643,1148557008100139191),(1644,567488741514772519),(1645,7933005263191407771793),(1646,3136207730449156767750),(1647,990909029500354713),(1648,990909029500002437),(1649,963883583378350217),(1651,454892702644117512),(1652,3800484190580187258921),(1653,463901001410486280),(1654,216198623388704785),(1657,252556090025577527100190015492),(1658,589329282504676333603024257111),(1659,3210048751038498021398),(1662,67076786372627),(1663,508950741579571237),(1665,454896551404675113),(1666,9445746397715535364256),(1667,454899300049502253),(1669,1315079681447624741),(1670,55531914371117),(1671,70125630574459423940616337),(1672,30225285519868054475153412),(1674,328789163828871193),(1678,4612194981816908029993),(1679,69827377856572),(1680,38387564173822132165812249),(1682,4685981954812607651913),(1684,2089231806845364757556692634509316),(1685,255033179546553315131432206361),(1686,68723436593188),(1687,14942326625993236824068),(1688,68726725025851),(1689,53331213156360),(1690,454917444944338976),(1691,68727664902229),(1692,360328106927792153),(1694,26391433519112),(1696,288262265613172780),(1697,1026877343580725289),(1698,68726724976693),(1700,4612194981816908292169),(1701,62129789599789),(1703,391843405828792327),(1704,30829748429675369062522886),(1705,38083524775852071021019158),(1706,68727664943214),(1707,68727060938849),(1708,222109872169004),(1710,139101174472756),(1711,8560226109437797523465),(1712,8154032899861215109193),(1715,508967237542346769),(1716,62127776071727),(1718,56630687752199),(1719,6913015855),(1720,508950742452011053),(1722,12885942327),(1727,1148557009711014110),(1728,140202833862862),(1729,7584202800),(1731,1153060609606721729),(1732,131945757810729),(1734,56631627522130),(1736,53331213451272),(1738,15101305038),(1739,62127776243760),(1741,436889300593090577),(1742,12953329760),(1743,1153027620096704561),(1748,1148557009375174839),(1749,77078245480477026371338320),(1750,178284826119719436387782541316),(1752,3221561349),(1753,8560320698774204096645),(1755,1148518522240155798),(1756,132507192058074),(1758,123705863905296),(1760,490917101146767368),(1761,1153061709118423223),(1762,51132190195720),(1765,100061396803607),(1767,9335137994714801275044),(1768,1139532214645293120),(1769,1153060609606770876),(1770,508966136890007593),(1772,243207575561093124),(1773,98530110949524704778838022),(1774,77380660758732454125559833),(1775,77380661294669605875671081),(1776,1153060609002799278),(1777,25841275027464),(1785,12953264182),(1786,70125372315538792245166215),(1787,3800421132487614603289),(1791,9408884439714383716527),(1793,122608030015634),(1795,138000991568022),(1797,508967235126427693),(1801,1004423677880828044),(1805,1153060608063275196),(1808,139103053717710),(1814,752156666665238569),(1816,1819524072137408556),(1818,1040457422299799716),(1819,62127776047141),(1822,14905541230836763238432),(1825,4169419075903608659990),(1828,70126220505421030774726681),(1831,423386197420032007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16762ce863b0be1 0x1d0236ac0f9154d 0x5ac3a042e785ce 0xb6e16d874082d7) (w 0x1d0213ec27d0e81 0xa3c3a0428d851a 0x98e1318740851f 0x1d02132c2650e81)) (q (w 0xb5c3a042d585aa 0x5ce0b9874085af 0xa9a0bbc1770e81 0x9c415142a784e2) (w 0xa8613882a08547 0x5e214fc271053d 0xbac3a0417984e2 0x1b8e46c874085d7))) (q (q (w 0x1d02061c2710185 0x2a343a048d9947e 0x21a64348740947f 0x1d02542cadf0e81) (w 0x2edc3a04847908e 0x2b7e1388b68951b 0x1d024e3c9c70e81 0x2b3c3a04b69989e)) (q (w 0x2ae655c8740959f 0x1d02365c2710d95 0x21343a048439086 0x2ede6d98740909b) (w 0x1d02156c2ad0e81 0x8dc3a049a19342 0x63e0c78740846f 0x237a13ac27104e9)))) (q (q (q (w 0x9c417748df84e2 0x258e4b1874085df 0x1d02010c2710041 0xd7c3a0495392a6) (w 0xba6174874086bf 0x822062c0c50e81 0x1dac3a0420984e2 0x27ae13889ea8ed7)) (q (w 0x1d02138c2711675 0x2cac3a0426784ce 0x1d0660087409657 0x1a6a3fbc4d50fed) (w 0x380c599469b8b16 0x2b1c315411d823a 0x1732563c5cf0c5e 0x375259dc5ed04ca))) (q (q (w 0x9f2600c53f14ce 0x301a627c26505aa 0x319e24d84cb188a 0xf41af85c716e1) (w 0xf64f483870722 0x2fda1c3c5d11469 0x2e943b44a35857e 0x15ec317476986a2)) (q (w 0xd442ea84310b86 0x18bc2878ae4974b 0xff42e18c9f001a 0x143e1a885d50862) (w 0x2b9624b847d07c9 0x27ee1fa843f13f5 0x2fde0e581e913a9 0x121c1fa84430821))))) (q (q (q (q (w 0x6140d48cc698d3 0x17ac24f86248353 0x171413e46258ba2 0x31ae6ae863f12ae) (w 0x1d12637c46d0749 0x1d543a6874308f6 0xc2638c2f905fa 0x240804c75818a)) (q (w 0x31fe2c1892498fb 0x3ba641c6850221 0x16d41f78285159a 0xb860e682e0990f) (w 0x12da644c1551b81 0x1d143a683d117fa 0x111c07c81169917 0x122c3e64c8f80ea))) (q (q (w 0xe8c57d4c91858a 0x325602981b49927 0x3266297853309f5 0x14ac654c77d0721) (w 0x35452b8890995f 0xb1405a8c029963 0x177c29f8d10816b 0x32ce2ff8c130c06)) (q (w 0x156265cc21b1ad1 0xe8c6a2460b8c16 0x32f62f583949977 0xe2436483bf03c9) (w 0x23b419d8035068a 0x157c0c282fb0a16 0x21e41c641e586ce 0x2bcc0f287c90a42)))) (q (q (q (w 0xd9c3b1823d07ee 0x7962268b9b065a 0x142e4bb8b8b053d 0x5d427c81f3004d) (w 0xd9463b850a82eb 0xfd4226850a83e7 0x142e2af8c5a86cb 0x1f4a43cc78f0f26)) (q (w 0x4fc68287c9112a 0xfac43c88ed030a 0x4fc08b487987ea 0x21e63ab887901ba) (w 0x1643c481e50f9d 0xcec39f875310f2 0x170c1fa81f306ca 0xec41a7800d0b7a))) (q (q (w 0x14ac29083890766 0x2bcc328844d0722 0x194414f832d1736 0x1d84162881283cb) (w 0xd963b1875d0ede 0x12b43f285b310dd 0x13e40a9877704f2 0x136402c88950ab2)) (q (w 0x19743cd44ad8806 0x12b625687c90f96 0x1f5a32ecc910f35 0x1e723aec2c5090e) (w 0x16444a875d125a 0x1d5c23684ad0cba 0xfac1b3846d06ca 0x7cc5e6833b0a56)))))) (q (q (q (q (q (w 0xec400685c702ea 0xe4429083b3069e 0x2bcc328832d0712 0x16f42e183f51736) (w 0x7960f28293089a 0x5dc11b860b04f9 0x345e6817503ca 0xe242e385cb069e)) (q (w 0x2bcc22683910a56 0xfdc1ca832d1736 0x12c43178c8482eb 0x157c317875683cb) (w 0x1f5438c822d0b2e 0x24bc0f287650fa6 0xf541d683d70756 0x170c2de846d072a))) (q (q (w 0x5d460383bf07ea 0x86c0fb41e587ee 0xcb40f28cde83e7 0x1134196841a83cb) (w 0x5d45cd8af307ee 0xcb418481e482eb 0x5d611e8175089a 0xcb404189eb16e1)) (q (w 0x3403b8ca883cb 0x23f45cb83f715be 0x7de295832d081e 0x2b7c00683d5161d) (w 0x14ac19683f9072a 0xe541ea8b92846f 0x120411b8b70847b 0x794657430983ee)))) (q (q (q (w 0xcb40fb84810612 0x2edc00641e58a56 0x2dc451e85c7047a 0xcb40f289e90a56) (w 0x372c4ba878883cb 0xe541fb890883ef 0xc262368ca6847b 0xd961ca8481194d)) (q (w 0xe46162893b0eed 0x1d3211ec3d50479 0x37d2207c1e50892 0x12b6006841b80ee) (w 0xec45408c770541 0x1ada150c5750716 0x5cc27d460b808e 0x67413946518aa2))) (q (q (w 0x228a0cec1d1001a 0x1c663e686b788e6 0x14f420781e5087e 0x14f435b475d8a9e) (w 0x140c3f246b7881e 0x392464088b5105e 0x123c35b873b01ce 0x14ac0ba854f0eba)) (q (w 0x22945ca46b7881e 0x123c0738c81116a 0x1f34316865c8ebb 0x1d86067875c8cbb) (w 0x69432e80590e76 0x1f2417e8af48cbb 0x1d9612b80cf0eba 0x1cc43b7c48f14ed))))) (q (q (q (q (w 0x34b42db80bd0eca 0x9e432e85dd0e42 0x69464c82571856 0x8f40f2843f02ea) (w 0x133c2e3883d081e 0x1adc27d815309e6 0x1cea05ec52b065a 0x16424782f70792)) (q (w 0x393c6d643c98e62 0x123c64088b50eba 0x1d8c58687c88cbb 0xf2406780c90cba) (w 0xd9c12b8c2b08da 0x20f420781e5087e 0xcb435b84f30b8e 0xf260ba80bd0a56))) (q (q (w 0x6140d88d5f0a11 0x1d8e3b187c90cbb 0x1f920d4c0e70351 0x1cfc24781a916de) (w 0xc240fe476580b2 0x123c3b2873b05ee 0x2f41e4876300b2 0x20f427d84cf02a6)) (q (w 0x5d419686b709e6 0x8f40f2843f0a56 0x19743a840bd881e 0x1cfc11e852b065a) (w 0x14044a587e483fb 0x16cc0738b49050a 0x1cea184c5b10b56 0x13cc29e83091296)))) (q (q (q (w 0xcb40fe85ab099e 0x1640ba840f0a56 0x1cac698869e83fb 0x169c2b586390de2) (w 0x6cc10a81fb03aa 0xcec2ae838b009a 0x1cec0c289f90a0e 0x162c392873d0e6e)) (q (w 0x2d2425587f28613 0x320414285b50d5e 0x6143a843c981ce 0x1d5429e83c90e7e) (w 0x13ec267853d0612 0xcb40fe81531102 0x103c11e852b02ea 0x17320fec059017a))) (q (q (w 0x2ec42ed84591086 0x1abc2fd872b072a 0x81c236835b0792 0xb3c0868c2b02fa) (w 0x14f45ac85350b9e 0xacc3aa81530eae 0x7f426a8e35107a 0x103c11e852b065a)) (q (w 0x1640ba827f017a 0x167c1db8e2083fb 0x153c53a863117be 0x2792103c52b065a) (w 0x7f43a543098b76 0x14ca0fec1e5087e 0x1d2a1e4c153133e 0x320a22cc1e5087e))))))) (q (q (q (q (q (q (w 0x19c026872301ce 0x189c58286390716 0x79421f81750612 0x13542e085bb08b2) (w 0x14ac11e81fd0836 0xcb41b28575065a 0x9e41e48c5080cf 0xd96299825702a6)) (q (w 0x19e03380bd0ead 0x2cda11bc3f7046d 0x2bd40c582c3130a 0x30ac23683650fca) (w 0x7fc154817d059e 0x32406788ed04f2 0x2f43ab815300b2 0x2204299823704ae))) (q (q (w 0x19c0fe84e10a56 0x1bf21b2c45901ce 0x93c31c8c2b0902 0xd9439d83c90e56) (w 0x13843ab8533046e 0x116402c80671102 0x14ac0ba80bd03fa 0x2f641584fa80cf)) (q (w 0xcb41c882c502a6 0x1cec205846d0a56 0x79421f873100b2 0x694033882702ea) (w 0x1574613874a83fb 0x93c451853d0b46 0x10fc29587570eaa 0xd96207823d03ca)))) (q (q (q (w 0xd9431c8bb91819 0xd96127846d0a56 0x14ac1b2854f0c59 0x21ac1c54365847a) (w 0x16a42cf81bb0476 0xe443c141bb8c92 0x15d41ca43918f26 0x6ec24081b90b46)) (q (w 0x1124295883d09f6 0xd94245832d047a 0x17ec3aa41b983ca 0xf2623681bb8bb6) (w 0x13a448084ad1819 0x102c0a983910792 0x6e429e817100ce 0x79411e848b06ca))) (q (q (w 0x1e921e4c32d0a56 0x228c20dc7cd16f6 0xe441e485d30eae 0x102c2368067087e) (w 0x103c24581fd03ca 0x54c0dc853d06ca 0x123434284b28723 0xa842ba808918ee)) (q (w 0x17042368481072a 0x32144ec84b28543 0xa86236843f0542 0xa843c98a110f05) (w 0x14f41c88a5f1102 0x7f41b2848b0372 0x14ac0ba832d1036 0x19c207823d03ca))))) (q (q (q (q (w 0x18e43a241b988da 0x12041ca85750c4e 0x228c50887570b82 0x13ec29e875508da) (w 0xcb452f8dcf1102 0xc6432441fd8a56 0x1b02150c5a30b3e 0xe2c1d982a10a7a)) (q (w 0x14ac1968179003a 0x1d5c23681b9047a 0x30340f2844903fa 0xec455482a68543) (w 0xe2c1508481072a 0x14ac1968179003a 0x6e40fe8175047a 0xa8631c82a682f3))) (q (q (w 0xc6c01c89e70019 0x21ac324838b0512 0x16a42dd85c90542 0x32dc0f588f109e6) (w 0xacc2a88cd303ce 0x14ac19681790396 0x7940ba823d0892 0x122c0dc81fd0042)) (q (w 0x1e4a010c0670e86 0x1e5402c848f1642 0x10fc0ba87890e52 0x7942368067081e) (w 0x321441641798042 0x228c29e859f0aba 0x106c39d41b988da 0x19243ab846d0372)))) (q (q (q (w 0x5d40bc828b17ca 0x103c11e8449087e 0x5e6295802103ca 0x102c23681bb12c5) (w 0x5e4103802103ca 0x1d520dcc53d047a 0x13a446c82bb0c06 0x81c146828b0372)) (q (w 0x11b40108179047a 0xc220dcc53d02ea 0x2ffc2ba84b3091a 0x11b43a28481072a) (w 0xcb429581b909e6 0x103c010828b02ea 0x86033874302f2 0x1c62033c0670e85))) (q (q (w 0xecc63b8757112a 0x741c5833b160a 0x14f42a78b57000e 0x170c1f5810d046e) (w 0x30ac44084f30b7a 0x10fc295832d194e 0x84207823d03ca 0x25406d417980ce)) (q (w 0x341a7838b00e2 0x2ca45db83f9021a 0x11240ba8ca71856 0x14ac3288021047a) (w 0x19c0bc828b065a 0x163449a402183ca 0x283a033c6030bfe 0x18dc5b2407187be)))))) (q (q (q (q (q (w 0x5e6017865e81b7 0x6e616284731025 0x164a057c215015d 0xb0c113827903be) (w 0x79631e84c88377 0x126c2218c070a1d 0xf2c2c841e78572 0x7f62228a9283d7)) (q (w 0xdba103c3570729 0x10ea11bc3210782 0x8f62ec83fd01fa 0xb1412b8c131961) (w 0xbc06a8a548543 0x8dc4da8b0307de 0x8de1e5832111ca 0xb14508877b1805))) (q (q (w 0x78c27342b388e2 0x18f417586148633 0xd3e332874a8637 0x1bea1b2c0090fdd) (w 0xe463208781028e 0xe445f243c984d2 0x51c61a43c98792 0xfbe3108641090a)) (q (w 0x1c8c1f7876704d1 0x34c1f7874887f3 0x1b6a1f7c70507f2 0xfbc1d043f980b2) (w 0x103e1f7887a8817 0x24a220dc09d03a1 0x169c080853706ae 0x2adc2bc8009000e)))) (q (q (q (w 0x155c0bd8c9707b2 0x11660f784990c82 0x13241ed80950255 0x7bc22c8177028e) (w 0xf2413f8a3f055a 0x16e46ae86150816 0x122442385e90b86 0x1264207864107de)) (q (w 0x7be37585690e0a 0xa72156c5c310a1 0xe12b80030172 0x19a414183f112b1) (w 0xf2619e8dde853b 0x102e067865b17d9 0x1f543f481331165 0xfa2207c7a30e72))) (q (q (w 0x157c6aa43e98726 0x12b6525843288b3 0x17fa270c2c5080d 0x110c1d244e791de) (w 0xdbc007817889d3 0x354372400f86ee 0x5e612b8bb11576 0x193a216c42d1b6d)) (q (w 0x38c2287c0df01c6 0x1e1a29ac2fd0e42 0x282428c453795b6 0x126c20f459f8a2a) (w 0xd440a4441f8f3a 0x1d4c2ae81ba8b77 0x5e612b81790c5e 0x17a638a80010e2d))))) (q (q (q (q (w 0x18860f7847b0f11 0x1cfa26dc3cf09b5 0x33ac3a845338a66 0x19265d9800c8c5b) (w 0x1d1a328cafd0c5d 0x1cc39f465d82ea 0xe1402e8c6480e7 0x95c40685ad07e2)) (q (w 0x17400b8c6287e3 0x17dc1e186e88cbf 0x29f447a45f78bba 0x25642fb85b70da2) (w 0x1aa437c865f0efe 0x1ffc4488d2d0d46 0x35122fbc2571032 0xea42d3465f8a8a))) (q (q (w 0x1ff42b78a951312 0x2b0a334c51f0c72 0x1a16250842b0b82 0x33da202c4050be9) (w 0x144c28a833b02fa 0xcec5fa451381ce 0x15bc18485128beb 0x56c44946af8b9e)) (q (w 0xfd423f8a4a8d6f 0x7d612481f488ff 0x28522cec4450b39 0x11a431746c18a8a) (w 0x16141ca8701024e 0x2b412583db1b2a 0x10401d8093131e 0x161606d8394824f)))) (q (q (q (w 0xe5451e84c11665 0x1b96059870107b6 0x1c04105846918ed 0x2a43a081231012) (w 0x31da054c4870016 0x94c10583bd197a 0x2b4049870107ca 0x174c24386e50152)) (q (w 0x24c4f389268153 0x30e2105c1cd05ce 0xa3c39143e58892 0x1d1c026897088d3) (w 0x1d4c11589190366 0x83c380862b0c6e 0x5f40d18b41041a 0x19f40968db70e7e))) (q (q (w 0x2ca106c46904c6 0x18a4260858504a6 0x1d2c24d8c9f08ce 0x1d2409380011162) (w 0x1040cc80a90dc6 0x834144860b0076 0x4b418582630cfa 0x1d3414684690ba6)) (q (w 0x213a01dc4690266 0x13141de8363141e 0x12741ed809d0b02 0x4945d183950dc6) (w 0x247c00680bf0182 0x2a442740418e96 0x10401f80470072 0x121c42740398e96)))))))) (q (q (q (q (q (q (q (w 0xfc1468038807f 0x311a01cc30b0e96 0x264c31784c10422 0x1b8c16a811d0bd6) (w 0x9bc27481231012 0x1d3a01fc0910936 0x1d1c00e8bf109f2 0x2ef415780ad0612)) (q (w 0x1d4c24d809d0b02 0x94c058401d81b6 0x22c4317828d0422 0x329406d8559003a) (w 0xfc236847d1b2a 0x244105876b0eaa 0x3f407f8749001a 0x19f401c89450936))) (q (q (w 0x4cc01d874d0ba6 0xc2c0968469020e 0xe645c88cc803b 0x1c0463b403b9a62) (w 0x82c466845b0aba 0x1d2c3a986650eaa 0x314096867d0e9e 0x11c022873f003a)) (q (w 0xfe14781030e46 0x40c022804712bd 0xfc2b78637051e 0xe5201fc28d003a) (w 0x145431b853b069a 0xc2431585eb08b6 0x1b8c2be87010c5e 0xa341438a8505ce)))) (q (q (q (w 0x4b4131803f017e 0xfe00e80c50ba6 0x117c2bd85ed0c5d 0x24413781211b2a) (w 0x17ac103845a8083 0x104371857d0c5e 0x3433e820b050e 0x126c07e80ff0e46)) (q (w 0x174c096803f01f6 0x2ffc3a6403f803a 0x10204ec0fb0083 0x1d1a01fc28f007e) (w 0x4097874b03ce 0x2a623684870e92 0x74413781190019 0x2a4092812b0126))) (q (q (w 0x1b8c42687550a7e 0x3143a7819f0336 0xa341318db70ea6 0x74096803f0cfa) (w 0x326c45683948153 0x2e7c4f888050496 0x18dc373856f0936 0x268441986e2815b)) (q (w 0x43a48487169a 0x2a431b80ad0e96 0x3142e982630cfa 0x4b400e803f051a) (w 0x1d3200ec0410e46 0xa3c00e403f97fa 0x204c1d18d1e803b 0x152c4648a788153))))) (q (q (q (q (w 0x12242a9831a815b 0x43c55788d88163 0xc3c05440bf8e7e 0x34540a988d88183) (w 0x7406087568207 0x166c24a8772803b 0x1d4c11580be8183 0xbac332874b0182)) (q (w 0x11a433e801d0eaa 0xa3c146873f0082 0x8ac081401d8616 0x2d743a3828d0e7e) (w 0xbac24481070616 0x3205fc1450eaa 0xfec08d843b0c16 0x1764131849510ce))) (q (q (w 0x12240a2826f13e6 0x2fc1ca875505d6 0x44404c81b2817f 0x8bc146873f00be) (w 0x7413180bf0e12 0x31a43a440998bb2 0x306146873e817f 0x1a243b686c50689)) (q (w 0x14c1b981691396 0x6bc0d9801103ba 0xaa401884d91232 0x5dc13e40538456) (w 0x14c0be8bdd13e6 0x31d43a889d30576 0x1d34146873f0062 0x98c13f84190132)))) (q (q (q (w 0x14e3aa834f003a 0x1d1a04ccc3b0e91 0xbac13e41038042 0x466332803102ee) (w 0x2da4567818f1969 0x1d3431e82eb0912 0x3fc07e800d0232 0x1cfc332874b04c6)) (q (w 0x2b3c0c78ab481fb 0x12244e380b116d2 0x270a058c63d05d6 0xf043a389cd07d6) (w 0x12cc25b8749091a 0x19943a5846d0916 0x1d1c24689c281ff 0x27242378a130966))) (q (q (w 0x32e3a580d10196 0x8542d1857914c9 0x1d1c69c8d15077e 0x8418f8395164a) (w 0x170c065874912d6 0x54c62480ff0c26 0x1cfc175848311b2 0x1d2c058874d0a9e)) (q (w 0xba43a881070cca 0x2c43a6803118ea 0xc2c131827f01fa 0x19943a585d9003a) (w 0x1d5402987530e7e 0xa1c28e4053851a 0x12642b883570876 0x16413540b18bb2)))))) (q (q (q (q (q (w 0x16c63040cb8f12 0x3f6710841480b7 0x1c8a07fc5310e7d 0x17445b641198742) (w 0x48e31b8aee823b 0x2f12093c5cf1109 0x17444c9418f888e 0x67e2508ba48333)) (q (w 0xc6a0eec44318cd 0x179452e41e78912 0x10e2b98042840f 0x32ba106c44b1091) (w 0x111c3b4424b8662 0x9be2e9862684a7 0x30a20a7c577029d 0x173c2cf4287828a))) (q (q (w 0xa362e785108513 0x23a216ac5bd14f5 0x17cc4a4431b8c62 0xd8e5c38910869b) (w 0x1cfa121c2430e7d 0x5ac39f4245848a 0x936126873e82d7 0x1cfa127c24f0e7d)) (q (w 0x148c39f43738a5a 0xf6e297873e877b 0x1cfa22dc5270e7d 0xa4439f44698a52) (w 0x125643d873e8523 0x1cfa11dc23b0e7d 0x6fc39f42398472 0x6de0db873e837f)))) (q (q (q (w 0x1cfa042c0850e7d 0x22c39f40898112 0x1fe03f873e8117 0x1cfa03dc07b0e7d) (w 0x1dc39f406f80de 0xa5614a873e80ef 0x1cfa0c9c1930e7d 0x65439f4197832e)) (q (w 0x5b60b6873e832b 0x1cfa0b8c1710e7d 0xa6c39f40838106 0x7060e0873e8537) (w 0x68a0d0c1a50341 0x6940bd41a3834a 0xa960d282a482f7 0x14e2250c1a50a75))) (q (q (w 0x69404644b3834a 0xa9e0d282a6811b 0xa7a151c1a50545 0x54c13e41a5834a) (w 0xb246448d1e853f 0x13a629984f68983 0x180a288c88f0eed 0x54c27c853d111e)) (q (w 0x29840fc45118a22 0x102a0fcc1b50362 0x32ec401440b894a 0x32432d8655095e) (w 0x1dba257c4a5019e 0x33c65545238bba 0x702293c037067a 0x20c4f9452982da))))) (q (q (q (q (w 0x14be4318cf28a5b 0x14c62f382e51ba5 0x8ee122823b03a1 0x22a122c4711421) (w 0x25a29cc117034a 0x18a229dc1710662 0x23b22b8c62b107e 0x16c40738b490a02)) (q (w 0x16162a288a28b03 0xcdc2db84d90d61 0x1044351802307d6 0x166e15d82c10256) (w 0x13d417d80570779 0x1d3c0a9837709aa 0x347c50588910b1a 0x157c1a687510b36))) (q (q (w 0x1c8462d831f05fa 0x1774225892d090e 0x1d543a987490e8e 0x13e202bc2570002) (w 0x19402d434d994e 0x1d5439185dd18ca 0x1cba02dc7470cca 0x20c227cc73b00b2)) (q (w 0x204a13ac41904ea 0x2bea2c6c2c51926 0x1d142cdc5dd0a8a 0x167e14986650eaa) (w 0x15c309c5230e99 0x1d543a182f71072 0x167c02d858b0cca 0x1643d4405780b6)))) (q (q (q (w 0x34b400a816680b7 0xd8a2cfc68b0d3e 0x257419246278a7e 0x148426a8583075a) (w 0xc961a885d5124a 0x21122c1cc0d16a5 0x27ec2c18af70902 0x1a2e16289108903)) (q (w 0x28ea1ffc19f07fd 0x1b8e11186c58aba 0xef426a817111e5 0x11a41a88b428dcb) (w 0x1bae19989128dd3 0xc92378ccad0821 0xccc15a43259766 0x1bf642b87d68df7))) (q (q (w 0x14fc4b08d45144d 0xfc61f885f68e0b 0x17de57088c50b21 0x1c562a288c10bf5) (w 0x31da140c2810539 0xef44ef429d9162 0x127c4ce4719832a 0x2e441be84668e4b)) (q (w 0x1cfe312839486fb 0x169e2ba85f10b4d 0x9ce22d819304e5 0x30822f8cd5d0c1d) (w 0x8a4675460f824e 0x12644d2474180c6 0x7bc23d87868933 0x1ec62b47638f32))))))) (q (q (q (q (q (q (w 0x20a45e54765800e 0x21f23b4c5d10936 0x11f41ca8a4b0aea 0x2bc23b5c49b16a2) (w 0x22bc385477b89a2 0xe523bfc56f148a 0x31141ca47819672 0x10422cec49b0b3a)) (q (w 0x2fbc1ca47ef95fe 0x32f431447f396c6 0x20262e8849b01b6 0xe52402c8051935) (w 0x132240dc44b1042 0xd6a24bc479092e 0x1b9c22d824f16c2 0x13260a6893886b7))) (q (q (w 0x20860b68551165d 0x132c2638479180d 0x13d2263c7010892 0x320b6c55502da) (w 0x1d0a039c07300fe 0x3045ed807f852a 0xa3c3a148278e86 0x20b63af87469057)) (q (w 0xf2c188846f0405 0x174441687530e8e 0x35c2416c7490bca 0x20b43a2482f83ae) (w 0xacc23882a0905b 0x1d24159c7550543 0x1d34413882d0e8a 0xc4467f8888905b)))) (q (q (q (w 0x9c406680dd05e2 0x4d418785e91122 0x1d7c06a83cb025a 0x43e487cb0f56) (w 0xcaa2f4c77504fe 0xf2c00984db0746 0x1ea43de87bf0f72 0x1d343ba81070bd2)) (q (w 0x1146413882d08a2 0x14f423682eb101d 0x174418885990406 0xa6a101c3cb0bca) (w 0x1043af431188a2 0x176c0de44518622 0x1d7a26dc30f0c52 0x209e39c85e98266))) (q (q (w 0xb62228c4510e8d 0x123431782d98aba 0xf2c419c5d1105b 0x20fe2f28133163e) (w 0x20fc3dc833d1181 0x1efc4d884730f82 0x11443d4872f0f7a 0x10c2188c7450622)) (q (w 0x18ac2e18b8f15fa 0x1d32228c5d10c52 0x1c941ca43118622 0x1c962e88a530c62) (w 0xbb6162847105d9 0xb14122839f1805 0xc44392874a848b 0xacc03f47bd8002))))) (q (q (q (q (w 0xe523dec29b0f7a 0x43a58a530332 0xc463de84570622 0x1efe099801d0e51) (w 0xc443aa80411491 0xc463a287490f7a 0x1ae452b8d2f1111 0x1ef64cf8a5105e2)) (q (w 0x1e4a188c3110e99 0x1c046bf483f852a 0x211640387548e03 0xc44422834f0ea9) (w 0x1e44203878c908f 0x242c2ed8178880f 0xbc444487531a0e 0x1ef4096811701ba))) (q (q (w 0x1d4406682570ba2 0x2044222807300fe 0xc442b480d50936 0x12a46594849908e) (w 0x37447681ff0316 0x35444880cd022e 0x95c0398445020e 0x1cc2228116909b)) (q (w 0x62c66e48679022 0x219c06e88ed03fe 0x50442682c90582 0x1e8c40882950f06) (w 0x211c42487750f42 0xc02423c0a50622 0x179443443019446 0xc443aa86338c66)))) (q (q (q (w 0x5143844847908e 0x213648e87529093 0x16c41b485f90811 0x35bc3b685970b26) (w 0xb1c18689cb0ac2 0x255435c4369857e 0xb1c18788e70813 0x1d1c42688468b63)) (q (w 0x118e28184628bf3 0x2022281c5f90e91 0xc4428185f98c6e 0x2f1a188c0010e96) (w 0x18dc1b9839507b2 0xc4618887488a07 0xc4424a80a50cf2 0x20b425a43118e92))) (q (q (w 0x17943848c8b07a2 0x2f243b244b58eaa 0x27c51d83bf0aba 0x343a1a5c34b085e) (w 0xe5403e83d7037e 0x22c048834b15ee 0x1f664785e5088e 0x21d403e803f0969)) (q (w 0x1064150875511be 0xc442e8807f04fe 0x12d201fc7450ea6 0x1f63a9812d05da) (w 0x1e8c338848d0959 0x44c09e8b9100fa 0xc4422385d1007e 0x20e429c403f8e9a)))))) (q (q (q (q (q (w 0x33406a888901ba 0x11c45c28c130582 0x1c9415987a50f42 0xc4412b827f088e) (w 0xfe3a6803f00fe 0x29203ec22f1acd 0x154c42d403f807e 0x33041ca8615093e)) (q (w 0x6fe6d4863114a6 0xace1ed853b0019 0xa540458407106a 0x2044403883f058a) (w 0xf7c31b8c328697 0xd2e221849b0696 0x1d4c48584630375 0x37447682f11112))) (q (q (w 0x17443de812d11be 0xaca203c25704fe 0x13840a087db191e 0x35442284070fc6) (w 0x22c24d8807019a 0x132a045c34b1022 0x22c1ef863710c2 0xfc221849b094e)) (q (w 0x18dc3b5403f8622 0x1d1401f80a48117 0x89c694403f8e92 0xbd412b8c3705e2) (w 0xfc2b44227819e 0x29442558c12807f 0xd2e2a58a108567 0x2d3a01fc03f0e91)))) (q (q (q (w 0x5412b8b470566 0x3043a142b3933e 0x127c470827a87bf 0x18c454684d7072a) (w 0xa6a13dc5d114a6 0x1044ee4407807e 0x2c5a203c74d080e 0x13444e280190d3a)) (q (w 0x1d5413d8752885f 0x118e14d872284f7 0x118c25ac1331491 0xfc203874d04f6) (w 0x292a13dc5690e8a 0x2241d2838f08fa 0x118a1d2c44307c2 0xb442cc43e1807e))) (q (q (w 0x13d42e4827c880f 0x132c29e84068997 0x1c3c117c2bb045e 0x162c06083a51882) (w 0x1d5424d853307b6 0x132e6378602880f 0x101c0608a410f19 0x8bc43f44078eaa)) (q (w 0x14cc1ed83a50e12 0x1c2429f84ca845f 0x110c24d887f0e9e 0x14fc2178a6e874b) (w 0xe9415f87510e9e 0xf842038755045e 0x9ec40383110936 0x1d4a01fc745007e))))) (q (q (q (q (w 0x9ec188803f0116 0xc7c05e403f8ad2 0xfc3a4408b91ba 0xe5205ec679007f) (w 0x18d4576811d823a 0x2f605e80a4845f 0x9ee23885450c05 0x1d2401f80bd0929)) (q (w 0x2f633c8722807f 0x4be2a0846f025d 0xc463a987470e9e 0x7021d2c74d077a) (w 0x2144818153122e 0x1d7c5ec8bfd1122 0x1d1c2f283cb1982 0x842042c0b50eaa))) (q (q (w 0x245c28a851906ba 0x21604287448423 0x2ff429e823914c9 0xf2c660875f0b32) (w 0x2d43aa874702da 0x10ac0428745042a 0xfc1d2874309aa 0x1d3418887530e46)) (q (w 0x1c8a042c56901a6 0x2160428239852a 0x5b444f85cb0859 0xef44ef8dff09aa) (w 0x34c0424311832a 0xe965c88394810b 0xefc29e82af09f5 0x2ea42cb85930e1e)))) (q (q (q (w 0x7042ae8113042a 0x5c41de84d50a2a 0x6dc5a280aa855f 0x131404b839507d2) (w 0x1cc15781411b2a 0x5c41d282111022 0x10ac222849b135a 0x201c2e783bd09aa)) (q (w 0x188c0bc4097807e 0x5f428a87810eaa 0x374403809711da 0x126c2e78445074a) (w 0x13541de842b09b2 0x2140528747007e 0x13843aa40978ea6 0x5e6403874f0157))) (q (q (w 0xabe534840511b9 0xc9c3f4899f058a 0x1e443ee8257100e 0x21404b81790f66) (w 0x74c52b40978e8a 0x13ec5a282ef02f3 0x22c0a0846d0412 0xb14398815301aa)) (q (w 0x1c043aa80d3133e 0xfc2e784d9077a 0x21413587750002 0xd3c0554085812e) (w 0x1dd43e580850f8e 0x8e2042c001012e 0x1fda042c08501a6 0xfec136800d02e2))))))))) (q (q (q (q (q (q (q (q (w 0x11a40b6839503a2 0x207c0c9819709aa 0xd4422383fe8117 0x2140698723012f) (w 0x32042c569007e 0x259449983fd0a2e 0x110c15c83510b76 0x1d5405a874c8157)) (q (w 0xfc042840108b6 0x173c18d875482db 0x74e01f81718ade 0x1e2c463853711b9) (w 0xc9c15742098be6 0x267c15087ad0fa2 0x822136c2c504ae 0x74c162826d0472))) (q (q (w 0x1d14069808502da 0xfc0b8808482db 0x216457b877c82e3 0x15bc5d3845b088e) (w 0x82654885c706a2 0x5c41628b850d95 0xfc042816d0412 0x2140b68209030e)) (q (w 0x2e143a6416d807e 0x1dd404281d3058a 0x10ac1ca416d82da 0x18dc24d8b5b0b82) (w 0x170413741718dce 0x15a20c3c1950a2a 0x21422d816d02e2 0xa443a14085807e)))) (q (q (q (w 0x1ce4076873482db 0x330458e40ed8e5a 0x2f2093c635024e 0xe52042c08501a6) (w 0x15bc31c86250d0a 0x8e631d859c83a7 0x22a055c4690155 0x11a42e784d516b2)) (q (w 0x8441df80ae8117 0x14f461685910b26 0x2d642ae8cc1101e 0xbac23485cf16be) (w 0xf7a057c08b0112 0xc7c3fa426d810a 0x14cc27a84f70a7a 0x18c439f426f89aa))) (q (q (w 0x21414d42a194a6 0x1ebc2f48734855f 0x4be097874685df 0x1eca18dc3bd05de) (w 0x1d1418d83df904e 0x31f45e9431b8e9a 0xe5419a849f175a 0x135429984f70856)) (q (w 0x4bc1ef43e18b9e 0xf843a6874505de 0xabc22b831b04fe 0x4be01f808504da) (w 0x4040b581970381 0xdf4436855703d2 0x33041ca880f093e 0xbac2f2846907ae))))) (q (q (q (q (w 0xa7c27242ef8112 0x133c177838b063e 0x9fc04480af0b92 0xd4423482af04da) (w 0xbac01f812f0116 0x20c0064089810a 0x224384407780ee 0x22c2f28c1f0e9e)) (q (w 0x20e3a9812f007e 0x224388813113b9 0x20c3d187230f3e 0xfc097808b055e) (w 0x9ba041c7550e9a 0x12d40764089877a 0x290439a408b8536 0x2240458097096a))) (q (q (w 0x22e2388085007e 0x2be165868d0d69 0x180c2ef8d0d1a16 0x2b7429f88f509ba) (w 0x1e8c044879f1442 0x21401f84710116 0x1d52041c74d0106 0x1cd2045c56f0542)) (q (w 0x22414d872d117e 0x824391408988e2 0x1d1404584b50112 0x1d3401f8083010a) (w 0x144c3c540838ad2 0x20a044c4d5018a 0x74a041c085092a 0x2114041408b88b6)))) (q (q (q (w 0x1d641b2828c81db 0x7a42f583fb0382 0x156419a801f072a 0x14cc27a84f70856) (w 0x126c26a80c5077a 0x21404188070156 0x11d44bd412f807e 0x3043c288a70f1a)) (q (w 0x20c042812f0156 0xa32097c0ed007e 0x172c0be828501ba 0x9f40e082550b8a) (w 0x7a40f88335003e 0x14cc27a84f70ab2 0x74e01f84d5077a 0xc9c29f84750fe9))) (q (q (w 0x16c458a41f18e6a 0x7c63a981f10e9e 0x129c0f8891d083d 0x74c05587470536) (w 0x2ac40380ed025e 0x20c042803f0936 0xe52055c0010e96 0x6dc28140ed93ee)) (q (w 0xe52097c6e7059e 0x3b409781b78ab6 0x173c055845b0dce 0x21424a8083007e) (w 0x157425e403f8e92 0x20e42588c11a6a 0x5406c8abb0cdd 0x2ae09989b6810b)))))) (q (q (q (q (q (w 0xe0b080030109 0x1952028c33f00a1 0x18ba076c697110e 0x8ac65f855d0bca) (w 0x123423784b0825f 0x1d1c2e883cb025e 0x4be01f874d0ea6 0x111c0e9cb910959)) (q (w 0x3ec5c88a7f01f6 0x29409784470e86 0x1d3a097c0010e96 0x1d443aa8d1d016a) (w 0x27466d8bfc816b 0x34c1768723025a 0x2d425987550e86 0x35bc4e5409d8ea6))) (q (q (w 0x16ac2ef80010f92 0xb143bb85ff02aa 0x185c04e875508e2 0x2763a6812f007e) (w 0x37419d8c250c51 0x2d62e88c4d1bbe 0xc2c04e827f0349 0xd04471409d807e)) (q (w 0x7c604e8744825f 0x7c4000822f0e95 0x119c1bf80b28413 0x1d1a12acb9106fa) (w 0x9b6246875516aa 0x7c60f88df30149 0x2be451482770ffd 0x9b43aa84711032)))) (q (q (q (w 0x6142e882570c2e 0x170c19d86e284db 0x9be2e884350866 0x12c41e88cdb0e11) (w 0x11c409f826f091a 0x37413684470eaa 0x2743a280a5189a 0x1d440f8803f0412)) (q (w 0x4bc05380ee84db 0x1db4514428d989a 0x354077827b006a 0x313412b88190002) (w 0x1d543e480d3019a 0x185c00081f104da 0x276104809d007e 0x1d4a0f8ca6d1391))) (q (q (w 0x68a04ec74d013a 0x182c3178db7041e 0x7f407d85c30b96 0x126c2e88743182e) (w 0x68e052803f013a 0x37413784450149 0x27424d81a3189a 0x374137409d807e)) (q (w 0x1d420fecc4d0347 0x6ba04ec569013a 0x82666c8a290436 0x2b1c2ae8cbf0e99) (w 0x335c107c09d0456 0x1d143a3803f0e86 0x3ec455874319ae 0x1d543f8809d0e86))))) (q (q (q (q (w 0xc2c32680ba84db 0xa4c3a240bb8be6 0x1fc407d80bb04f7 0x83a05dc74304da) (w 0x22ac3a3803f0616 0x161c384420f813a 0x15f403e8cc1112e 0x21cc563855d0af6)) (q (w 0x1d54185809d041e 0x136c3a6420f8e9a 0x83c2f988b30c9a 0x8ac185809d0b9e) (w 0x32107c7f1007e 0xe545e7846706ba 0x1d12136c3950bd6 0x49e107809d024e))) (q (q (w 0x1d52150c82f1451 0x177c0de4127824e 0x722176c2c1055f 0x23b451380ef0436) (w 0x206406682ed089e 0x41c20c8617024e 0x2ec06a820f04ae 0x2ddc35140bb807e)) (q (w 0x72606681278caa 0x1d4c05280bb0e99 0x28cc07d83a48177 0x27411c81a5088a) (w 0x1d2c052803f0176 0x80c3af409d8002 0x1d541d087470177 0x97c0344203813a)))) (q (q (q (w 0x1b8c06e802f050a 0x443f8818504de 0x17943a8899919d6 0x80c22383670456) (w 0x307c1478743020e 0x2743aa85e5007e 0xbc15583448407 0x260c0ae869d190e)) (q (w 0x33ac0c2815709a2 0x8ac3a8874f1332 0x80e101874c82bb 0x2ee3aa83a10175) (w 0x80c05d80970e8d 0x332204bc74d013a 0x25c3a240bb8d8a 0x74204bc09d0742))) (q (q (w 0x14c3a142039676 0x78c4f682f50e46 0xaa451d855d0b26 0x25c115804113a6) (w 0x25e2f2809d007e 0x8ac51d855d1b05 0x1d543f88096841f 0x25c1178744812f)) (q (w 0x43c67540978eaa 0x7fc14f81ae845f 0x174426d429f9396 0xc2c32689dd0557) (w 0xbbe3f880970be6 0x27418dc3a10e89 0x163c50c432785de 0x42410d82251992))))))) (q (q (q (q (q (q (w 0xa2c3a14335845e 0xbbc3a2833f813a 0x1d44238833486fb 0xc9c50f837d0e46) (w 0xbbc04b809d007e 0xc9e50f809685df 0xe8432682ab0635 0xc9c04b85f3013a)) (q (w 0x1cac63a8782812f 0x25c20c87bf067e 0xfc04e82ef064e 0xcd604b87228557) (w 0xff4080802912f1 0x115c19d84310866 0xa620c836711a2 0x85402282550729))) (q (q (w 0x15f410885970342 0x2494290855d0af6 0x1c240148747103e 0x135427e803f0ba2) (w 0x25c155827f025a 0xc4193813105de 0x27401f8419066a 0x9f2014c7f1078e)) (q (w 0xa43a640979302 0x406115822e8053 0x1022108c5c51549 0x8be55089d3058e) (w 0x9941c48a9b04f9 0x11f425f845f1496 0x28ea12ac12b0242 0x365422f857b0bda)))) (q (q (q (w 0x24424d812b0242 0x170c2f580788243 0xae40cf83948557 0xbbe04e882a833f) (w 0x2ec19d85c30291 0x9bc06e849b111a 0x24743a3426f8936 0xa44038755064f)) (q (w 0x2e643ad8148866b 0x5dc3fc80270676 0x1d440ae81850662 0x1d140cf83670832) (w 0xcd4583808101ba 0x126c01f8ca1001a 0xbbc40883a1020e 0x2740148445100e))) (q (q (w 0x74a013c0290282 0xd5c40241498936 0x67a0aec49b0af6 0xda44e941d38886) (w 0x1d0c00e87510e8e 0x201c3aa809d0c2e 0x1d0a177c03f0052 0x274177833f903a)) (q (w 0x954048870885df 0x44415d804d00be 0x7466589f313a6 0x3743a2874315d2) (w 0x110c0ee81490c76 0xfc04e872305de 0x52601380290936 0x1c8c0298c010e9d))))) (q (q (q (q (w 0x1d0c062828b0e8a 0x2740a48027007e 0x77600e89d28293 0x1a6c2f682470e0d) (w 0x352439a8629063a 0x174439b873b0e5a 0x91e31d803f0936 0x33aa12ac0270e45)) (q (w 0xbbe3f287b500ca 0x52411580650c59 0x1ec21b4c255007e 0xbbc11783690202) (w 0x201c01f81490456 0x4063a282550052 0x1d1c0c28d9f1231 0xb74123863b0ea2))) (q (q (w 0x524013809d0202 0x4060148807007e 0x404221826f0ea1 0x40601f80290292) (w 0x126c0ae8d9504d9 0x9fc01382a482bb 0x220a0a4c03f0292 0x1a6c42a424784ca)) (q (w 0x482136c22d12da 0x82c0ae40098012 0x9b438380098012 0x129c30b872d16ea) (w 0x250a090c2dd0c76 0x246452d85970942 0x57611683cf0d36 0x18ec0ae80090e11)))) (q (q (q (w 0x15c4090874705ba 0x126c2e881490c76 0xa4080803f004e 0x40401481d3013a) (w 0x1e4c02987a48013 0x212467689ca804f 0x185c4e982bf058e 0xde401386df025a)) (q (w 0x2404e81450c66 0x9e01f802904aa 0x201c3d0822f0fc9 0x110c1378009025a) (w 0xfc0148255066a 0xcd4221819f004e 0xa400481470052 0x68c05d40098ea6))) (q (q (w 0x1d240048568804f 0x176c3688cfc8013 0x19dc31486a901b2 0x1ae417882f51b62) (w 0x26bc12b88b7016a 0x94a014c22b0ba2 0x1a244e8409d863e 0x2ee551850f0216)) (q (w 0x17da06cc2bd1171 0x15146a281018b2a 0xf2c03288d1067a 0x95c40683848243) (w 0x2c9c1cf8dd48293 0x31e400880690796 0x6146b6899919d6 0x4d456a40118456)))))) (q (q (q (q (q (w 0x17ea008c01100d3 0x26dc2d784ab0a8a 0x39c0c28c81050a 0xf2c6cb8d38826b) (w 0xa1412e8a2682bb 0x37541cc8602833f 0x278a0d1c2c70a8e 0x1b84178844f0922)) (q (w 0x196a0e9c1a30d72 0x74c63c81b30426 0x8ac6d881a30d72 0x22dc16381dc8347) (w 0x1d540df874283a7 0x6fe00080090e96 0x29220eec74d048a 0x6fc0ee8743003a))) (q (q (w 0x35bc18041dd8e9a 0x17fc3bb85ab02aa 0x8be13b81ae845b 0xbb411682c91376) (w 0x8b623880cd01aa 0x9163d082930e6d 0x9563c183a10e51 0x1d0c3a2816f0e9d)) (q (w 0x6d40ff819082df 0x9120c8c15b1142 0x644069874302de 0x1af434c8009045a) (w 0xfc30b81dd038e 0x1d340ee833f037e 0x646392875482df 0xc3c52441bf8012)))) (q (q (q (w 0x6fe2b481bf170a 0x2400081910e95 0xac06980ee8323 0x23b40d980cd01aa) (w 0xbb40668819089e 0x5a2077c0d504ae 0xaa466c81af015e 0x1ffc51340af970a)) (q (w 0x300c30185df09be 0xa120d7c4710bfe 0x35a0e3c25f0172 0x33640e382cb1776) (w 0x136401881af0552 0x2be6d880ef015e 0x1afc37082d10925 0x70c0e28471060a))) (q (q (w 0xfc30b8419015e 0x15a40c881bf02de 0x2be23a85fe807f 0x242fc803f0e99) (w 0x17e43a5403f8ad2 0x32f206bc0010012 0x18ac31480ef8aea 0x95c40c416f8c72)) (q (w 0x17fc0f185fa835f 0x2e141898a48837f 0x28a415741dd807e 0x11c451281fb144e) (w 0x1d3401f861703ba 0x32f4552403f8322 0x1d2406b803e8323 0xbd417884ea807f))))) (q (q (q (q (w 0x77610b84ae81af 0x19320f1c133186e 0x2dfc32842179712 0x11041fa85d1151e) (w 0x85e10b803e845b 0xfc22087f108a1 0x11fc5474217842e 0x91622085d10fe2)) (q (w 0x91408ec64d0239 0x85e01f821713f6 0x26c40998833163d 0x1e0c3c287290796) (w 0x9162f287910f16 0xbd416182bd1a55 0x2c7c41684b684bb 0x10412fc3cb0bca))) (q (q (w 0x1182137c5d10e72 0x1a8c32d8697137e 0x18bc2ae8d4b0d72 0x97a157c2f105ea) (w 0xe1a12fc1330ba2 0xb2e19d836d1176 0x1d4a176c06114e1 0x85c326826f04be)) (q (w 0x97e3a2874d0e8e 0x1be037807b0019 0x196a03dc2170e45 0x15740dd86b90192) (w 0x2c7c24682570c56 0x262c3aa41bb8266 0x123416c862a842f 0x97c4d883cb163e)))) (q (q (q (w 0x1d1c3a9807b0266 0x10c203dc7450e9a 0xfd42e887f108fe 0x1ec4fd811d087e) (w 0x241c391407b807e 0x1d1a12fc03f023b 0x24145fe426f9316 0x3d4006875504de)) (q (w 0x10d45bf891511fe 0xfd42e88441151e 0x1044c542d9807e 0x296416c872d0e76) (w 0xbbe3a2874d00f6 0x1ec180ca590ea9 0x2a5c16584228627 0x174420181110b7e))) (q (q (w 0x9ba19ac03f07ea 0xbbc189833f8266 0x176c27342ef8e9a 0x10f41fa82c51476) (w 0xfc2e882610766 0x9841d98c4b0eaa 0x1e7a189c5d1007e 0x104c18f83331596)) (q (w 0x1cac408800d1476 0xc4c3d187a10f4a 0x1da41d98c4b1052 0xfc130843d07ea) (w 0xaec03343138ba2 0x3440882670e72 0x11b448985330666 0xfd421e88290822)))))))) (q (q (q (q (q (q (w 0x21740ef820080cf 0x1cb2100cacb14f2 0x19c006836f1022 0x185c100874f0666) (w 0x11b45268913063e 0xfd421e88290822 0x19e3aa8751007e 0x204400686fb0f3d)) (q (w 0x19c3d1872b0d1e 0x1044489846d063e 0xcec62583130eaa 0x1da441482610766) (w 0xfd42e8807b087a 0x1ea033c0bd007e 0x1d5203dc03f128a 0x80603d80bd840e))) (q (q (w 0x62c4488e371471 0xf2c3a887050542 0xc4e47681ff04ae 0xda61858a070f25) (w 0x10ec19d810b06e9 0xfc1fa85d101ba 0x185c18983798796 0x1d3403d80670616)) (q (w 0x1d1c3a982010e86 0x10f431d845080cf 0x19e03d803f00ce 0x19a100ccd70ea9) (w 0x1ec24a807b0522 0x10fc240839480cf 0x19e033803f13f6 0x2df403dce210821)))) (q (q (q (w 0xaba189c3f50882 0x29c1e5813311ce 0x13f42e887430e8a 0xfc52187470bca) (w 0xc4c39180670ea6 0xabe3a68067007e 0x235418f84131549 0xdf63a38753007e)) (q (w 0x1f441bfc2c511ad 0xdf43ea879d0fae 0x2a3c4d6833b0dca 0x19c52185d10882) (w 0x18721bec2af007e 0x176c4e580c9127a 0x16fc552821d00aa 0xb140998c3714a2))) (q (q (w 0x1e143c987830796 0x1c8c1fa86170f22 0x1744033803f1486 0x6ea10ec2af06fa) (w 0x6ee053813311ce 0xe2e32683878e8a 0x1fa41ccc1331315 0x24f21c5c38b0f46)) (q (w 0x29445528a570bb6 0x267c1628133019e 0xe2c3d987b50f2e 0xfc5218723043a) (w 0x1d34157837d00ce 0xdf631a860e843b 0x23121c5c6790439 0x5f404743a5840a))))) (q (q (q (q (w 0xd5c21d80dd11da 0xfc1fa85d10af6 0xfc1be8754811f 0x8c21e8c06706fb) (w 0x28e435680e31662 0x165c0fd82a10b3e 0x18bc2a3853f0aba 0x95c18586171b56)) (q (w 0x23c2e88cbd0796 0x290c3a383d100ce 0x1c8c3a98067007e 0x1d341c5821d0e86) (w 0x11ac0618b4a843b 0xfd42e883950bd6 0x5443c642a1807e 0x5463c98783114e))) (q (q (w 0x13141df85970ea5 0x14340e082150226 0x23b40be862f0aba 0x11e420b831f02a2) (w 0x1b9401282ab072a 0x204410689ad00e6 0x248c2e882610472 0x37403383f5087a)) (q (w 0x9601f821d08ba 0xa8420b8365066d 0x248c22e8a43090e 0xfc1fa821d087a) (w 0x1fca012c02500ce 0x47401240738c76 0xd744294113807e 0x17444f9843b1b6e)))) (q (q (q (w 0x19c1fa8151832a 0x20c3a7420d807e 0x20e09985d11362 0x155c0e5824313a9) (w 0x1c4c04f811f101e 0xe541f3846b0106 0x290c54c8023003e 0x307c03381950622)) (q (w 0x44c10680070bca 0xfc71083f5004a 0x20e3aa874d0e8a 0x47c4078bf70aad) (w 0xf9c38f846b013e 0x8c00f8a9f072a 0x38840038a99063e 0x1fa410685e50622))) (q (q (w 0xfd404187d50f66 0x9408980671486 0x24f43a7401f807e 0x2a940a885db0dca) (w 0xfc03383f5058a 0x1d4c3a280250be6 0x7c2bd8ac68107 0x9414880670106)) (q (w 0x20e46b874e803f 0x1b944228753058a 0x11744f982910e8a 0x19c012801f087a) (w 0xc4c391401f807e 0x27e00f8462804b 0x1043a682170e8d 0x27c0338a43020e)))))) (q (q (q (q (q (w 0x27e1578745007e 0x27e04f801f0929 0xfd421e89230fdd 0x19c00f80c1013e) (w 0xbbc3a2401f807e 0x10fc2408a4a80cf 0x44e21f8431013f 0xfc1fa85d100ce)) (q (w 0x3be077862a80cf 0x19c00f85d102dd 0x5f41848bf280cf 0x2c2421a80dd11da) (w 0x290c1fa85d10882 0x1d1208fc08f007e 0x1d0c08f8723067e 0x116c2b78a590eaa))) (q (q (w 0xfc521801f0116 0x23b20a8c0670e9a 0xc0400f416f937e 0xfd42e881128397) (w 0xc2413988b0841b 0x9f210bc56f154a 0x5ae0b582e70422 0x22c52c85d1042d)) (q (w 0x2964045816b003e 0x19e00f815100ce 0x80a045c20d007d 0xb3c26a8b2b0326) (w 0x241c020826e82a3 0x5ae03381cb007e 0x5ac0e5c2910e89 0x1744089874d00ce)))) (q (q (q (w 0x5c2033c03f07ea 0x121c4d3416b88b6 0x31a421e816b0ed2 0xfc1fa801f00ce) (w 0x19e5c48754803f 0x1934228416b807e 0x5ac2f9803f0882 0x8c09f831682d7)) (q (w 0x18ac2f684131602 0x10d407a800d045a 0x2dfc1b083b30332 0x174454783f50882) (w 0x2a3c04f803f02d6 0x1b8a04fc03f0ba2 0x5ae2e88c4d15b2 0x1f8c3d889910f41))) (q (q (w 0x914317855d02d6 0xfc1fa85d10bca 0x6ea0b8c09f003e 0x1fa43da87a50c9a) (w 0x5c40ccc73b0f26 0x17940b54171813e 0x5ae3eb878b0fa6 0x1ed46268ad911a1)) (q (w 0x1cec3c987e50fd2 0x17440b58171040e 0x7c04f803f07ea 0x1ca4014872a82d7) (w 0x4cc4e940298e72 0x1e443c18171858a 0x1ec40dd87a08407 0xa410180b50fc6))))) (q (q (q (q (w 0x6ee00f803f0806 0x6ec3c580b50fa5 0x17cc00f809f0c9a 0x11b409341bb82d6) (w 0x7cc067890d0192 0x4bc1e58ae11382 0x1e443c287290f1e 0x6140e3412787ea)) (q (w 0x1ce439b872d051a 0x31341bc87468407 0x11b45bb4207803e 0x32e4513890d0423) (w 0x81c3d883cb1382 0xfc1fa85d10c2e 0x81e00f81af0616 0x2bd410bccbb16ed))) (q (q (w 0x1940d980df03f6 0x1f8c3d98185189a 0x6bc10180cf040e 0xfc20c812704ae) (w 0x6ec3a6801f0ba2 0x1744089809f02d6 0x1e3204fc03f07ea 0x233a06fc7910c4e)) (q (w 0x189c3d78cbf0356 0x23b408f855d0ea6 0xcec189875501be 0xfd421a80dd151e) (w 0x26b437584a10ba2 0x27c521801f0882 0x189c3eb40df807e 0x1bac06f87d10faa)))) (q (q (w 0xfc2208313135a 0x270206fc09f003e 0xda41e587830266 0x17443c887850e52) (w 0x37c391411f87ea 0x49c48689c0824f 0x38841fa85d10796 0x27c00f803f011e)) (w 0x37c08f81990e8e 0x27c00f803f1486 0x1d343a9809f06fa 0x23f)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,712789),(1,2069055868850246566422063412977688),(2,220453289377796),(4,17114726612),(7,1842016232959148050),(8,2535581006038756214211439914983448),(9,255041945181172799619350069264),(13,66498889919009148279898245),(14,100609676443681),(15,140202632470568),(16,132506520821961),(18,9408979015305619218456),(19,631424986090597118972938084393),(20,23386869869015222027886948239780887595399105552408),(24,8412152194057900466201),(25,328784215422476295),(28,2555893129225812757668107198496809),(29,2555893129226071174218574008254505),(30,574473397201542205999301558324),(31,2089172),(32,123155503390753),(33,8892371100947820437639),(36,1148550411634647175),(37,64987179143083960426365063),(39,144128933447737351),(40,508954591547760647),(41,824226905892225049),(43,900789752046477365),(44,16980287575),(45,1139520662726672456),(51,118211795427452),(52,68725986828305),(54,7969714099905612628113),(55,80274080735272),(56,8892344075504248758432),(57,140203236532417),(59,110510717607976),(60,8523409191831235911890),(61,1139529467276443854),(62,508967237542486033),(63,10268098600),(65,8412688192237445455932),(66,25389840536358966154952722),(68,40878588658345834333469803795362250777),(69,140202632470729),(70,7379346223155702169641),(71,77077544396111992368586805),(75,8117414167029421744180),(76,139103322169428),(77,539804728687429599709489143940),(78,8523364150336396927045),(79,631421964071232020232181039157),(82,10201243701),(83,62128917127173),(84,8523849788),(85,563012082338373657),(86,68727664861285),(87,68727664713788),(88,596756922740577786780687392951),(90,633902377326437832633704947753),(93,30225174866423560580309015),(94,1148539965200146556),(95,123709488177236),(96,12281348136),(97,100067571884085),(98,127008962437172),(99,118209782169747),(101,139102583701558),(107,4611978782643293855769),(108,38085258787812697031745580),(109,140203907621071),(111,631421963849862080297906151477),(117,423386198628032519),(118,119989651124386389173518340),(119,1153061709185687774),(120,688378080897443154994013593618),(121,14227513369),(123,8523364151435908800665),(126,1139527817807642820),(127,132506789158952),(128,2555893129226071178730420241244168),(129,132506520821832),(134,14295916750),(137,77078097798434204059058377),(140,12952436760),(142,999917329071923224),(143,631421963849862080297905913909),(144,2555893129225665282802955594309657),(145,9408924968811891384480),(151,4169428084751191056391),(154,309519165776215358179436208153),(156,572010484829167641),(164,215426956307248636475016888324),(167,77380587521266242058461329),(168,631423777865821340842898915368),(174,4169401049957609578521),(177,77380660758732454326886425),(182,12952453160),(183,14646962521644497838084),(184,37783101264002721608179737),(185,125905692565556),(186,125908377215129),(187,125905155432500),(188,52289731339911668749869060),(189,1026915284114505769),(195,633902378211985201893505163304),(199,7933032307332046069895),(200,77078319199900433626284224),(201,127005338427432),(202,127005875298344),(203,127004801294376),(206,4990069519723467428909853051076740),(207,38083524748825525051768854),(208,819750800901324841),(209,311998673001175340491993440297),(210,105565330513961),(212,4685936913316292403225),(214,68725651316796),(215,562980193548214313),(219,77078319244940828349309146),(220,572025878662881333),(222,563017030140862524),(223,68727664771117),(224,8560081975006121230376),(227,3691298835),(228,309512818251381413798393987076),(229,12281446440),(233,6752071343057886617641),(237,279807697290302658488111005712),(238,309511306356237134212609867801),(240,490927547849539630),(241,309514329482496959272414683161),(242,76473450434700800018743456),(243,1139543212715417652),(245,508967238280945737),(247,139103321989175),(248,31133455804254404632264708),(249,508963388110790697),(250,72846488364282292471103628),(251,117659958190103),(252,2535578529552997117917126090424328),(254,631416523388494322508700753961),(256,1148539963723669628),(260,38085332570285391571394596),(261,779210706599944244),(262,1148539965200310473),(263,77078245372386787023396905),(264,121504423960629),(265,47832446869511),(267,8389091381),(268,1783457341564592145),(271,14905478150204336472081),(273,495452588557656105),(275,279805582297312136092923109401),(279,274748717549297702),(281,152460957053539787164830354272960368492548),(283,34155917976800759493763125),(285,132503634845736),(286,999917328065290387),(287,1139543212245393585),(288,88859811120687052333850660),(289,97318390079528),(291,9076816018191838306356),(293,72846230222470646263251077),(294,106114751537192),(295,132504104607784),(296,1153054008711544977),(297,8523364150336397279385),(298,819690320177823768),(302,31132238206556100886937625),(303,1148539965200064536),(305,12282388532),(306,12550823988),(307,103365100068916),(308,1753300),(309,117661972742198),(310,45943793340321228845678609),(312,534848132125961283850170671157),(313,9076883578784056729640),(314,1139494275454263349),(317,12282175552),(318,103366039732276),(320,255041944922882353790665940996),(323,9445881507354093748369),(324,631419546256495281921452195974),(325,12953509940),(326,18777434768837475046777791031938318354),(327,12282175540),(328,12953509928),(330,12282175528),(331,436884902009708561),(332,119860794826897),(333,10268082216),(334,9408911456361258533036),(335,3813533750223803018476287043141673),(337,100065759109161),(338,105565331324969),(339,105563317248041),(342,139105067008213),(344,38084963779533401053650969),(345,20771215915286340538450540156099559448),(346,118211795779737),(347,77380587588826833404625089),(348,1040455223679312073),(357,5172564159296240149042029454950425),(358,77077913362491722225729560),(359,1148550411634647206),(360,8389304401),(361,4685981958108659130390),(362,1148548761023864902),(363,139100906020916),(364,5172638440232401740358884138950721),(365,106115557072948),(366,12953559092),(367,9076883578784258318534),(368,869289846576922764),(369,9076622340863510519943),(372,1139536611752910900),(373,16980090932),(374,2271810629665761341916591599796233),(383,1765446242194079790),(384,1148550411030552700),(385,314470622262866765796719558672),(387,62129655521328),(396,55529901105197),(397,10268180532),(402,628946084029577262529404018841),(403,109959552311381),(405,436899746289295377),(410,5172564159291074930074458511179782),(417,463918594066161671),(421,563005484933062709),(422,8707894648066151055524),(423,2072790),(426,4686035995257477693486),(428,8302007728900203028615),(429,9408924972110761697320),(431,70126147164364874680680500),(433,65289853135174709530763305),(441,132506789388328),(445,459406749175447591),(447,65289853135177458309931061),(448,218256615088134),(449,4899520520),(450,378315564046663684),(451,5192928265987471915022853347909657),(456,1139534415212912833),(460,563003284634738713),(464,12953264180),(466,567514582789603372),(471,7637744768020833730696),(477,1787969185918369801),(478,128108608659496),(484,633902377325933420680554405929),(489,9445746396616359338185),(493,128108474212392),(497,436895897998401561),(498,123709353959571),(502,617055276256231441),(503,139103321989173),(504,20771479561851480124220328282301956120),(505,1751947539684941842),(508,16980386005),(517,314463066513378650913555816466),(519,623994323614014656020375576624),(525,932347388990988431),(526,224853684854790),(528,495452589698629687),(530,67625804152854),(539,628947897159993720095716720790),(540,1013428127551529110),(553,14430150752),(556,572025880340996199),(557,132506789404712),(561,3489988632),(564,128108608430120),(573,139103321989303),(575,9335025397028340965575),(577,139104060399804),(586,12952436776),(587,77380661308244186030014624),(588,77380144799410672119767247),(594,391835709717291015),(596,4612104866388080902148),(605,563012083211083824),(608,4686035973815725793288),(609,69827377569862),(611,9445881507353623863456),(612,77380144799408473029222553),(614,309501634506904309066553769988),(617,213861857525859),(625,554003234219024457),(627,7969952822020266737724),(628,8560320698773867495464),(629,37781071932996831668412441),(630,572025878663061551),(636,684615318920396824),(642,77077212179042539022336070),(645,69827377897575),(648,567044850160771231534715207733),(649,609138438975003871652071530521),(653,1026939476592099475),(657,69827377766487),(659,1764750396223819852622602906574866),(660,70126146939162904421793832),(662,7933005275835657166888),(663,2069021205924277774537687931355140),(664,140754468692161),(665,125905154768936),(666,1819524076835102773),(673,3154452488),(676,4685936913317500477465),(689,572025880340996143),(690,51682885181459),(691,1153061709118578919),(699,9445872500154771898583),(704,3800475183379724541977),(705,972894631326457989),(706,69827377897564),(710,572025880340602933),(717,572025879736623157),(723,633902378027490730761478856880),(735,4990022472863264430258459691393032),(753,8485894127209840713753),(759,1013416031312281672),(760,9445872513899807907892),(762,9408924972660919164967),(768,563009333223661605),(771,1013427024415604872),(772,123708011634812),(774,16980090944),(776,1139543211641413806),(777,123153826160727),(780,391858251249393671),(781,1139528366354497600),(784,1139534415145738326),(787,65289853135177458309832745),(803,70126220951342823417462991),(804,8523364146484884848772),(807,213856219611140),(809,216055242866692),(810,218254266122244),(811,8855464086055177527368),(812,213858904293420),(813,222652312633348),(814,125908376821832),(815,68727060521013),(816,1139543211641413792),(817,9335178533710396661980),(818,2072663),(819,3252489),(820,77077913371533560258298049),(821,391853304319385607),(822,1153060608197492910),(825,3252501),(826,138544975421525),(828,12953264168),(829,3252503),(830,79169199546393),(831,1153060608666992819),(835,3318049),(837,65289853135170858824146985),(838,3252517),(840,69826572550191),(841,4575080794195117850668),(843,3252519),(845,1031386441974095889),(846,508963389318815791),(847,216057927548972),(848,1787976336703905810),(849,217707194990636),(850,1801487135586017298),(851,222105241501740),(852,224854020571180),(855,631422266376505425373113540633),(856,218259904036963),(857,508960090515578897),(859,4612172462716843630633),(864,572025879736934480),(865,69218973125751846554542140),(866,1148555358832877679),(868,3252551),(870,3318087),(873,463918595274252313),(874,8523364153085175996551),(876,124801348304932),(877,139103322153046),(882,1040457422299242536),(883,1148550411634614491),(884,571993588077164205907767263272),(885,1031443076353794181),(886,454900949786730537),(887,140202833862874),(888,76775054691295452928295118),(890,8892371098750474723463),(891,486445391383535689),(894,123153624596567),(895,140754468642868),(897,255033179288258360753170481156),(901,77078282337941882249027756),(902,139100905013300),(906,563017031214506054),(908,1040457421293019176),(909,3468379745206075965444),(912,572025875844210733),(915,4685981960860659458085),(927,1153061708313059534),(928,3800358077694784905233),(942,38386973832958182785490948),(943,53332018798624),(944,38386973832958183658029081),(945,1139534415010627648),(947,1139534415212847257),(950,6912786479),(951,572025880340865111),(952,131407545245776),(953,123710025187543),(954,117661972824128),(955,563000534983155748),(956,10805780496),(957,68726389776457),(959,633902378396466153429483135184),(991,5608247083309310836769),(1016,17114587351),(1021,463922444504735766),(1022,1148550411634647238),(1023,30239724216356),(1024,17593863946245),(1025,14610384306913283522592),(1029,51682885394454),(1030,391843407506776071),(1033,69827377725500),(1034,9445818456958974992544),(1035,110511187370000),(1036,562979093835259945),(1037,9408852904619844051097),(1038,12281446452),(1039,1040457422434017446),(1040,1085494519158644776),(1041,977365238222061640),(1042,123705863905344),(1047,62127776178221),(1048,139103657705574),(1051,68010194893611054184792209),(1053,10268180520),(1054,1085497268072390852),(1056,9445872508951536042172),(1057,9408924967159872192564),(1060,15100813328),(1061,62129789771873),(1063,1736791),(1064,139102718173394),(1067,139103254085719),(1071,7969898751338826875013),(1073,391858250309730311),(1074,123709353959557),(1080,463926289976598566),(1081,118207768879236),(1083,100615582834820),(1087,508942496047505425),(1093,9298240004618901536964),(1094,463909248217456662),(1095,117112082825309),(1096,32989040255012),(1100,1139532766281162899),(1101,1139543212379906212),(1102,1031448024424554697),(1103,77077544414123640489361580),(1104,454892702644117542),(1105,69827377856604),(1108,508960090381426720),(1116,567514579836780588),(1118,4685981958111276490793),(1120,6241722438),(1121,328801260268757017),(1124,8389607493),(1125,8892402629997260054577),(1126,4612194985665198825513),(1128,4169401049959085973529),(1129,328798508603850769),(1130,508960089106333764),(1131,7969952775290217078844),(1133,68725651431484),(1139,328793011515498503),(1141,495452588758982663),(1142,30240126844950),(1143,118761551708253),(1145,8560320698775009263749),(1147,3726571094801937383449),(1148,4612140932571314167849),(1149,8892267487368991350926),(1154,936832844864536709),(1155,999917329071923353),(1157,563017031214342189),(1158,66498853138067005710278681),(1159,1031448024491663561),(1160,65289853135170858488602665),(1161,118761685950660),(1165,495452589698629654),(1168,77077544414117043620905126),(1169,8523409190731657134287),(1170,1071983720276877513),(1173,76473782543651419266187424),(1174,123709353918617),(1175,9298240004069145616585),(1176,9445746396066402181280),(1179,77380661380305078804144288),(1183,123709756711065),(1184,563012082606833700),(1186,15101255893),(1187,141304224686144),(1189,68727664902241),(1190,53332622385175),(1191,77380587593332082769060007),(1192,121504558719036),(1193,9408979012556504358964),(1194,222656809082886),(1195,9445872513900143747260),(1196,463918595878494230),(1197,572025879736918108),(1200,563012082606710829),(1203,8892371099301170454694),(1204,8892371100950437871782),(1205,139102651064516),(1206,508966136420106257),(1207,70125999554385140943749255),(1209,495452589698654246),(1211,117659959222405),(1214,562985690569449504),(1215,311994743918371024513783767058),(1218,216057591832582),(1219,6913040431),(1220,1148550411634352305),(1221,68725986893856),(1222,1085494519158989007),(1226,77077913344508114606137545),(1227,887249263464357913),(1229,360328106927726617),(1231,562985691240636452),(1233,1157564208629153856),(1235,9408924968811891458255),(1236,117112149426308),(1237,454896551270432809),(1240,4169401060404647960601),(1241,563009333827960868),(1242,508960089106317320),(1243,68727060832288),(1244,1076479072627450006),(1245,31131979875570177766735876),(1246,3800358072196287201305),(1247,1787959290313760772),(1248,4990022472863264430258460295430169),(1250,563012082607079492),(1252,3173083187703512612868),(1253,567485442510143532),(1255,572018182081609760),(1257,508942496047636512),(1259,59927746158624),(1260,105559626096665),(1261,132503634845841),(1262,62128917225504),(1264,563017030409134125),(1271,139102651064521),(1273,118209782145156),(1274,309503447969474753250602401796),(1276,463924642386993193),(1278,37782658352987170354176022),(1279,3726625152843020312601),(1280,38385424153325907069779974),(1281,7674750854956036792453),(1282,1153027620096835617),(1285,572025879736918076),(1286,125909182619849),(1287,8302034749398523125920),(1289,328785314934104086),(1291,2361457992901419450412),(1292,37782916774043436552929324),(1293,9076811514592278274198),(1294,563012082607071280),(1299,567488741313462316),(1300,567488741514788908),(1301,1026889442101305392),(1302,1148557009375445175),(1303,125357748953229),(1304,68916889244808477935108256),(1306,1842040971433844782),(1307,68725651243067),(1308,247606143699950350403966803974),(1310,14698610901),(1312,8389435477),(1313,1040453574143418569),(1315,33852284393686771224117264),(1318,68725651284027),(1319,378330957209452548),(1320,562985691106353184),(1324,1148557009375445207),(1329,7674777889197714972805),(1330,1139540462862188716),(1331,8389435473),(1332,563009333827764284),(1333,563005485268828192),(1335,59380540940324),(1337,65289632116567778698338437),(1340,59380540940356),(1342,6778757156),(1344,9408947495606255362220),(1345,571990691472113708),(1347,1148550411634589889),(1348,76776087812551869449257115),(1349,1148550411634614478),(1351,9076798001594171441305),(1353,8191327264458147291289),(1354,77077913371533560258347208),(1356,120960709206212),(1358,74357719596934553157623974),(1359,436889300592959505),(1360,247720521641435143),(1361,2751774725),(1362,77078319285472674971369664),(1363,1040449725718405270),(1365,972895723387936791),(1366,9408924972109151125670),(1368,9408924951217557602464),(1369,116004651442244),(1372,1008912425845964852),(1374,999917878961684551),(1375,118478493705750165850341382),(1376,8412688192243150422148),(1378,9445872508951535780027),(1380,609133602681357536392912240786),(1381,563012082741321796),(1382,463924641380319239),(1384,563012082606932016),(1385,77078245480472634164043910),(1387,436900845800595473),(1392,563012081197359145),(1393,8302034751048126169233),(1394,1148550411231912081),(1395,70126110225840185393356998),(1396,8191327264457543311495),(1397,8523395679932774531204),(1401,110511187443849),(1402,2089231806845254059076751080964100),(1409,12027736550504988745796),(1412,8523368657784918974599),(1413,14295203927),(1414,4685936895723972141081),(1416,9445872513900143747292),(1417,4612194980715181908021),(1420,8523395679932775022742),(1421,3099287214106366590982),(1423,508960090515644448),(1425,508960090381033489),(1427,463918595744276548),(1429,1085494519158644788),(1430,508960090515800137),(1432,436889297707253777),(1434,1031445275377049733),(1438,123709823836373),(1439,508946894630887441),(1451,9076883578784056991945),(1453,9445881521099398504670),(1456,132506252427473),(1457,1153061707843379407),(1459,4612194980715181809705),(1460,140754468692020),(1461,563012082606768164),(1465,1139548160517644476),(1467,68725651234869),(1468,9076770979996205965462),(1470,9408879927867479834831),(1471,9076798002144061571207),(1472,9335137996365948010660),(1473,8154307659574887465100),(1476,139102651064473),(1478,1153060607593439420),(1482,314467601055266492132563820548),(1484,138554573168781),(1486,549493036447866899),(1488,972865490711134217),(1492,508967235931873297),(1493,138554573168829),(1495,508967236401635369),(1497,1040449724912705683),(1498,72846304000439192561197189),(1503,139652204838999),(1504,1049465172316979241),(1505,70126220906302428560302216),(1512,120960709206169),(1514,139652339761278),(1515,1819489987679658030),(1520,9076811512942943649942),(1521,30829748465705265861550086),(1522,16980295893),(1523,139103255052384),(1524,19647073935790005314174980),(1525,55530706509832),(1532,88859848212345678522023942),(1533,1153061708514517219),(1538,138847336004556071919163742092154506379268),(1539,123709689569481),(1540,9335133486711153532953),(1541,8389607484),(1542,14832804046),(1543,118761551708366),(1544,4095636587263532916780),(1545,563000534513369133),(1546,391858251249369095),(1548,8892375605649576943782),(1549,125908511531209),(1550,37782141857665005685907481),(1553,140754602025055),(1559,138003474981060),(1560,563017027187785773),(1563,436884902009765913),(1564,123709555384467),(1565,139103322169557),(1566,123709555384530),(1567,132507191951535),(1569,631425591254415637752457429094),(1572,463893304023654407),(1574,463901001746030614),(1575,12550701108),(1577,47833453633555),(1578,463918595274121235),(1580,7583957039),(1581,69827377897582),(1582,2398315446753523138568),(1583,69826572320815),(1586,563017031214505992),(1588,123709488275657),(1589,9335137994714264141876),(1590,1085491219550249153),(1592,69827310649391),(1593,8117526774615044055237),(1594,69822218027972258880102425),(1596,47832447107091),(1597,10805321822),(1599,76775645023141755612676297),(1600,423386197419933721),(1606,8412706206641659904132),(1607,968384431541919879),(1610,216195324518277127),(1614,1139534415213011140),(1617,1157557610485874752),(1618,123709689569425),(1619,124809335447748),(1621,30829305680793252013326340),(1622,1144037465621504206),(1628,62127776063529),(1629,68725718343733),(1631,508967237542551600),(1634,9298240007367076315296),(1636,495452587550908438),(1643,1148557008100139191),(1648,990909029500002437),(1649,963883583378350217),(1651,454892702644117512),(1652,3800484190580187258921),(1653,463901001410486280),(1657,252556090025577527100190015492),(1658,589329282504676333603024257111),(1665,454896551404675113),(1670,55531914371117),(1672,30225285519868054475153412),(1674,328789163828871193),(1678,4612194981816908029993),(1679,69827377856572),(1680,38387564173822132165812249),(1682,4685981954812607651913),(1685,255033179546553315131432206361),(1686,68723436593188),(1688,68726725025851),(1689,53331213156360),(1691,68727664902229),(1692,360328106927792153),(1694,26391433519112),(1696,288262265613172780),(1697,1026877343580725289),(1698,68726724976693),(1701,62129789599789),(1703,391843405828792327),(1704,30829748429675369062522886),(1705,38083524775852071021019158),(1707,68727060938849),(1708,222109872169004),(1710,139101174472756),(1712,8154032899861215109193),(1718,56630687752199),(1719,6913015855),(1722,12885942327),(1728,140202833862862),(1731,1153060609606721729),(1732,131945757810729),(1734,56631627522130),(1736,53331213451272),(1741,436889300593090577),(1742,12953329760),(1752,3221561349),(1755,1148518522240155798),(1756,132507192058074),(1758,123705863905296),(1761,1153061709118423223),(1762,51132190195720),(1768,1139532214645293120),(1770,508966136890007593),(1772,243207575561093124),(1773,98530110949524704778838022),(1774,77380660758732454125559833),(1776,1153060609002799278),(1777,25841275027464),(1787,3800421132487614603289),(1791,9408884439714383716527),(1795,138000991568022),(1797,508967235126427693),(1801,1004423677880828044),(1805,1153060608063275196),(1808,139103053717710),(1814,752156666665238569),(1818,1040457422299799716),(1819,62127776047141),(1822,14905541230836763238432),(1825,4169419075903608659990),(1831,423386197420032007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa41c381710f2d 0x47c2f984030c9a 0xfc52180df0e86 0x3192014c09f003e) (w 0x1c8c0328a270bbe 0x6bc30b83cb1972 0xa43a3830b003e 0x290c06f8743023e)) (q (w 0x1d343a9809f007e 0xf2c3628bae8053 0x1cec396872b0bca 0x27e00f803f120e) (w 0x37e1e589d91381 0x174404f811f8e8e 0x7c01f802907ea 0x2a6204fc0290402))) (q (q (w 0x270460482cb132e 0x1ce466b87a30266 0xfd42e887e90f66 0x27c00f803f120e) (w 0x19462e409f8052 0x335c3ce822b0082 0x1f543d687d70e66 0x241c00f808b013e)) (q (w 0x1c8a045c03f0052 0x241c1fa85d1023e 0x27e00f803f0052 0x227c15d81cf1705) (w 0x135459a83330a22 0x844353411f87ea 0x3243a7865b166a 0x33c68e812f03e6)))) (q (q (q (w 0xcec21d89f30ea2 0xfd41e58ae111a2 0x33ca093c5d10e8e 0x1d3c0ad88f7006e) (w 0x24406482e1023e 0x10ec4f98709019e 0xcec0968131047a 0xf2c03288d11382)) (q (w 0x13f413f83f50ba2 0x27c12f81270e8e 0x7c01f80290116 0xfd42e881130ea6) (w 0xc04014c74d007e 0x24616c87a08117 0x7f4048808f0321 0x7c0148a590e86))) (q (q (w 0x169a048c03f0882 0x1cfa04fc3611782 0x92404f856f16fa 0x1bac04886391502) (w 0x10d45bf80f5001a 0xfd42e88441151e 0x246014801f007e 0x71c0be81850599)) (q (w 0x267c68180850e6a 0x6bc01f8403058a 0x15bc047873e810b 0x1cac31c80b50e6e) (w 0x7c0488729010a 0x1d12042c08b0052 0x35c3cb408f8732 0x24600f808f0f0a))))) (q (q (q (q (w 0x7c3a180b50ea1 0x2140488a870c72 0x174408980290116 0x1c8a042c03f07ea) (w 0x214483808b011e 0x370a045c747007e 0xa4045863901de 0xfd42e88113010a)) (q (w 0x1f8a014c74d007e 0xc7c46a8791004e 0x110454782b50676 0x1c8c00f85d1007e) (w 0xa92013c7550bca 0x7c0138085820e 0xfc0128754804f 0x22e5508334804b))) (q (q (w 0x23e00f80650266 0x7c01380850049 0x1412012c7470602 0x270408882cb01ba) (w 0x1f8c4a9801d099e 0x31d406f87e90f46 0x174420c872300ca 0x7c01f890707ea)) (q (w 0x83c3d940278602 0x1ed43cb85e5145a 0xa400f8025004e 0x11fc3aa4025817a) (w 0x1744012843f0862 0x1d4a012c03f07ea 0xad419d831f11aa 0x1c8c2e8803f151e)))) (q (q (q (w 0x23c3a240278e8e 0x7c0428026811f 0x24662c8a26804f 0x27e0148119004d) (w 0x31645148a37144d 0x2b8418f8a9908da 0xfc30b83cb136a 0x22a05ac01f00ca)) (q (w 0x1d4a045c01f00ca 0xc2c012809f016a 0x298a012c747004e 0xdbc3878c0f077e) (w 0xc7c19580f5001a 0x23bc21a8b7f0676 0x9542208a8f056a 0x3032013c3f50e52))) (q (q (w 0x374446875106ae 0x2a3c5e884350676 0xfc1fa85d10882 0x17440138723003e) (w 0xe0a013c029007e 0x1efc04fc9c10596 0xfc1fa85d10f06 0x23c00f8065020e)) (q (w 0x4c40498708811f 0x15440fa87430116 0x23c54082db02e6 0x174420c80270062) (w 0x1d1c0128029003e 0xfc106811d004b 0x174400e809e804f 0x7c032803f07ea)))))) (q (q (q (q (q (w 0x94013828b0e8a 0x1d1c014803f041a 0x7e3a6803f041a 0x1fc400f8945007d) (w 0x942012c757003f 0x1d22013c63f05ca 0x1fa014c7470ebe 0x94253804105ee)) (q (w 0x34c391883b0052 0x7ec0ed40298e92 0x22e17d861f0b2e 0x1f2047c8b9175d) (w 0xdba03ec6b30c3e 0xc84559409f8642 0x2f61e084b0816b 0x27c19d80b50875))) (q (q (w 0x3ec2ec848d0782 0x2943a1846f017a 0xbdc012409f8e8e 0x1d140138708814b) (w 0x34c1468236804f 0x2d620c8753019a 0x7244fa803511d9 0x2f640987210986)) (q (w 0x1d5206fc3211b35 0x35405e80df004e 0x2d401282fd019a 0x27c014846f014a) (w 0x30fc2d040278e8e 0xd244c286c6813f 0x2f60198508816b 0xe52066c3bd09e9)))) (q (q (q (w 0x35631e85770932 0x3204fc54f013d 0x179c04f40df966a 0x3be3218814813f) (w 0x44e22286430991 0x26fc16082c90d45 0x47e52381b2823b 0x2f82093c03706e9)) (q (w 0x352097c4430872 0x27206ac43d090a 0x171c5ab409d877e 0x111c07d80f7086e) (w 0xd620b5c3510baa 0x2ddc5134191888a 0xb7c1ea8ae68333 0x6046f141ab8a4a))) (q (q (w 0x6ee1e386c08303 0x2a220e4c0d30f75 0x95c6a941cf8186 0x135406641db81ce) (w 0x14520f9c53d019b 0x7d626a8195077a 0x13a0fecb9d15e9 0x121c4ca404f8262)) (q (w 0x171c6398ca68403 0x15bc0ca8aad0a2a 0x25207fc0ff0ba6 0x20bc34940958aaa) (w 0x8c617892a8407 0x131a103c12b0dca 0xf2c360420d8c76 0x33c0728654841f))))) (q (q (q (q (w 0x1a8c2a285fb084a 0x3964db84ab16ee 0x26ca108c2870e11 0x27c588421d8c02) (w 0x1edc01087e0813f 0xe5444c80de845b 0x14641ab835d0852 0x17541de84d50326)) (q (w 0x1d54245866d0ea2 0x1e7c15b87de81bf 0xd9c22a836701be 0x64e1fa885081bf) (w 0x1fa44da810f1151 0x104418f846d0326 0x361a0c9c3f51226 0x8de3cd87cd055a))) (q (q (w 0x64c208848b0fad 0x191c03d419387ea 0x1cd439d83bd09aa 0x8dc1fa81930e6e) (w 0x243458f407b81be 0x1f9c54f83cb0116 0xfd420a831f0fc6 0x4940a1809481bf)) (q (w 0x18142e680c30252 0x17541de84d509ea 0xb942458b3501be 0xfd4322864b04fe) (w 0x2cfc04540958e9a 0x243420a8b1f063e 0x1f843e883cb0916 0xfd432280950fba)))) (q (q (q (w 0x1d2c44881530e46 0x1f9c4a880de8117 0x2e645d58128812b 0x73c27b84f5081a) (w 0xfd42ea83bd09aa 0x30c04a87d28187 0x17cc448815304fe 0x3442061c36708aa)) (q (w 0x1f8417d872105fa 0x224400a80c301bf 0x4a60f98d1e8187 0x50e39b873d0e6a) (w 0x64e1de84d50c8d 0x28e204ac3f5012a 0x1f3c4da872100aa 0x1b0c18f80950f96))) (q (q (w 0x25612b889102a6 0x1f143e983f50325 0x30c51e8395012a 0x1ec44881530286) (w 0x22c03d80df0116 0x1f5a03dc891002a 0x10443f487ed1ac2 0x186421283eb09ce)) (q (w 0xa140ff8cab006e 0x106413a80e708aa 0x541b384d900f6 0x22e12b80c91122) (w 0x1ec3f0875d0fa1 0x2560458891002a 0xeec32a81270509 0xf2c17e86a3137e))))))) (q (q (q (q (q (q (w 0x1d5c061c25705f6 0x32444880150ea6 0x49e1038c8c81bf 0x254448816101bd) (w 0x122c1fa812681bf 0x36743eb8be705ca 0x1e743ec87d31416 0x22c04a80df0faa)) (q (w 0x50c27c408b86ce 0x22440a9840300f6 0xbec6a8407b8116 0xbc17e8385038e) (w 0x105418f89b511aa 0x1cec39883f50916 0x1ec0b08a0b09f2 0x22c39c87330e7a))) (q (q (w 0xbe2018891002a 0x33c1e5882f0185 0x22e3a9807b8192 0x1d5a04ac0370705) (w 0x5ba045c74d0116 0x256a061c6a31aa2 0x22c39140df88e6 0x543ae402f805e)) (q (w 0x34c44887b90f86 0x1d8403d87ca8117 0x22c5ea83670052 0x1d3401783670052) (w 0x4013873080f7 0xbc03d87330e5e 0x239c061402f86ce 0x22440ea81fb05e2)))) (q (q (q (w 0x30a03dc0cf062a 0xb0c15e88e705ea 0x1ee09980cf00f6 0x1ee03d82f70fb1) (w 0xbc03d82f70e79 0x157c6a58af4805f 0x5417e83cb05f6 0x1d4c12b80c91122)) (q (w 0xf2c17d820280f7 0x1ec3a982fd041e 0x8140fd8cbe80f7 0x1ee03d87568117) (w 0x2f5c11382f70fd5 0x33c06488e70cb6 0x1ee03d82f50266 0x32457a81df0e4d))) (q (q (w 0x49e12b8891002a 0x23ac17e83810d45 0x382a0a1c55f05f6 0xbec093814303ae) (w 0x1f543ec855f05fa 0x59a03dc02f00f6 0x29c34988910a82 0x352c351868d0b22)) (q (w 0x6ec17b82fb0796 0x1ccc39e855f0116 0xbe017807b0e72 0x137c59882310b31) (w 0x1ab41e58b031392 0x1e9203dc6530d8e 0x9d4045c7930522 0x5403d8a38814f))))) (q (q (q (q (w 0x16da03dc0c904f2 0x59c34484d307e6 0x15419189b4824f 0x54064812700f6) (w 0x178412c80d304f2 0x11cc053407b9a82 0x28e203dc07b1a4a 0x317c03d41439096)) (q (w 0x194c17f407b8796 0x5be245890c82cf 0xa443c441938eaa 0x64c01441bb8f36) (w 0xd408883670376 0x29c0b3805506ea 0x9e42d780cf1216 0x7140e18e370192))) (q (q (w 0x350203dc3cb00f6 0x1ec41782a918be 0x1ee01787530796 0x38f4366839d1605) (w 0x4cc1e589b11a42 0x2b5c24685be814f 0x1ec053875282cf 0x1541ba407b8eae)) (q (w 0x9640a140a78682 0x157c6a58c5f1a82 0x3502053c3cb014e 0x317c6a580a70552) (w 0x29e3a983cb0abe 0x157c4d883a303d5 0x1ec3ab80a70ea6 0xbe391874d005e)))) (q (q (q (w 0x34ca03dc2fb09d5 0xf2c0b740a780ca 0x9c3a44143814e 0x1d2c1b38143004f) (w 0x50e017875504ea 0x1940a185dd18c9 0x2d20a1c757005e 0x50c3a940b5806a)) (q (w 0x157c1cf81ea8287 0x50c3ab8065136a 0x230a017c753005e 0x122c54c831f016a) (w 0x19408880d30f76 0x1d3205acbe710ae 0x2540d8402f805e 0x17fc35382770cb6))) (q (q (w 0x86c69e409596ee 0xbe01787228287 0x3e581800f0d9d 0x1d54004801f17c9) (w 0x64e4c5816f805e 0xf2c12b8c130121 0x2cb2048cb770266 0x1d0c04884ab08e6)) (q (w 0x5bc01786170326 0x64e00f874a8123 0x2440b780ab0395 0x4cc61881988123) (w 0x3ac01984250956 0x3240ff8cab0a4e 0x95c0738285019e 0x246048875281d7)))))) (q (q (q (q (q (w 0x1d2a0ccc8310fc9 0x7c30b816f0242 0xbe3a98091005e 0x95c5bb8c13144d) (w 0x239c4c28abe8123 0xdd2090c25701ce 0x23b40ff85270786 0x5be07380c9021e)) (q (w 0xbe391802f0e99 0x190423d814f0e1d 0x30ec3aa414f887a 0x53c18f8b3e8377) (w 0x1dc4279414f993a 0x175c26a83bd03ea 0x73e310879a8387 0x1d2a0ebc6db01e5))) (q (q (w 0xbc07981df928a 0x13340c18a00805f 0x33c064810911da 0x7ae0dd80f28307) (w 0x1f320f9c7630f81 0x30ec0f941cf839e 0x9d43aa41cf839e 0x83e02c87ec840f)) (q (w 0xbc1b380570ead 0x4860b7812080af 0x177c1e185450201 0x2c4a080c06518ca) (w 0x2c2c004416f8646 0x362113c02f00ae 0x36643f8ba90586 0xf3c59f831f0385)))) (q (q (q (w 0x14a20e1c7110f3e 0xe541fb889f0486 0x1c646ff857b19c6 0x173c26a83bd03ea) (w 0x4840b641f5832a 0x8e60908742846f 0x8f63c180d90e1d 0x90e38e80d90f41)) (q (w 0x196c6a2821f12d9 0x70c028853f12c2 0x36438440518e22 0x48411e824300a2) (w 0x1d3a028c617046e 0x1d440fa874502de 0x32411b80510472 0x2420c8367019e))) (q (q (w 0x26113802f00ae 0x89c00486170201 0x109438a400980ae 0x42c1c14051867a) (w 0xbc19e805100af 0x1e42004c009044e 0x1d4a017c1ef08f6 0xf141b840098012)) (q (w 0x307206cc8c90276 0x9dc6054101842e 0x42e2ee81fb1a2a 0x19404a8cbb1a81) (w 0x177406480cf0202 0x25603284c10216 0x1c8a085c33d0985 0x151468f40098012))))) (q (q (q (q (w 0x48413b83f08243 0x4c41e681668243 0x378470d82728277 0x1d2c2ea848b05ca) (w 0x243a887550c7e 0xa43dc41679aea 0xd9c0b380d30f76 0xfbc3aa41678e86)) (q (w 0x6ec1a787cc82df 0x1d2a0b3c0f302ce 0x59e0b381bb804a 0x3f418f83c1001d) (w 0x30641fa874d0192 0x1d543a8845b032a 0x1d32007c1670012 0x1d2c1b3800f0052))) (q (q (w 0x4ea007c74b03d6 0x81c007406180c2 0x5f419d8968801f 0x54c18f81b11186) (w 0x1942a7889b107a 0x4ee151800e81fb 0x253c1ca85731539 0x14c417286111c36)) (q (w 0x17543cf848b0c7e 0x1940678c0482cf 0x6560ad80c911ee 0x4b43a2848b0cc1) (w 0x2407e8167032a 0x4cc699416784fe 0xd9c013806502ce 0x122c33082a682cf)))) (q (q (q (w 0x59c05a81c9025a 0x1d4400780090276 0x81c3aa81d70e96 0x2d62da852e801f) (w 0x171447b817d19e9 0x49a09dc48d0b82 0x177444880cf0192 0x130a093c72104ae)) (q (w 0x23b417d80c3006e 0x1c844c58109019e 0x59e007874d05fa 0x656164854d1a3d) (w 0x72a0b3c1670e85 0x3c0b3874d0372 0x60e0c1898a82cf 0x1d0a0e1cd2d1a81))) (q (q (w 0x1d340b3800f0306 0x7262398b768307 0x150c26081b91a82 0x3c13f874d00ca) (w 0x20520b3c1670306 0x1d1432181839b3a 0x243a580f3094e 0x3c2ee858d02ce)) (q (w 0x1a1c02a80d882cf 0x14d432d80330a4e 0xbf406780c911da 0x1d0c2ee876101ce) (w 0x2540e58167001e 0x1d32019c167001e 0x17742c640958372 0xce007803301b3)))))))) (q (q (q (q (q (q (q (w 0x7c3ec41678376 0x3ac3a641d78f8a 0x1d5c148835b0e86 0x3c00487510e8a) (w 0x1d32075c1670066 0x3ae075800f0732 0x144a0f5c0330ead 0x7d62b785cf17f6)) (q (w 0x18dc0fa81870e85 0x116c0f585cf0ade 0x59c00480eb0ea2 0x61e0ad81f881d7) (w 0x61c3a286690e9d 0x262c239813116ee 0x1d443ab874d00ca 0xcc0b3841906ce))) (q (q (w 0x2400780eb0b16 0x1d3c09d8566830f 0x1d0c3a28669150e 0x1d443ab856f0c6e) (w 0x241b38101030e 0x3ac20c8033001e 0x77462e413b82ce 0x56c05a89aa830f)) (q (w 0x121c0918a94816b 0x4b43ab803f0e9e 0xe643a68187016a 0x40406780c90ea2) (w 0x3ac032813b058a 0x3c01981670832 0x1622007c00906ce 0x16a41d68e21013e)))) (q (q (q (w 0xce1b9854f0b42 0x2bd40b08d0d1121 0x134406780c905f6 0xcc3a7825705fa) (w 0x1d3431f824f0052 0xd9c3aa87450e96 0x185c00784fd0012 0xce0b687448053)) (q (w 0x6ec3a2816f0052 0x27e12b8d2a8053 0x2d617d872105fa 0xf044c588c91335) (w 0x3ae3a680290bba 0x34c0c182910f0d 0x129c3a58643016a 0xa4007800901d6))) (q (q (w 0x34ca014c1bb0e8a 0x4cc0648c3705da 0xd041c140eb85f2 0x1a8c32d83bb0203) (w 0x3ac15e8bd70277 0x3ae17c80c9019e 0x2fe4283836d139d 0x1544c28695031a)) (q (w 0x1540f8811080ab 0x30dc0ea82790b66 0x33c17b80eb0586 0x15617c81330192) (w 0xbb4075c1010cb5 0x40618a8c711ab2 0x40408780eb1ab1 0x1a9a0b0c0c9019e))))) (q (q (q (q (w 0xaf4638813b8276 0x324067816102cf 0xdb41d3416180aa 0x44423b8bf906d6) (w 0x26144e486d70d2a 0x32406780d3083a 0x5b41a080bc82db 0x7540ec82790b66)) (q (w 0xb0c17b831513ae 0x1d5404c8040817b 0x34c0b080bd0e96 0x162c007802900aa) (w 0xbcc09d40558012 0x26606480cf05f2 0x1d2c0208b3d0e91 0x11b4069809914a2))) (q (q (w 0xa402a82c51026 0x22a014c1bb001e 0x15637e81f300b2 0x22e247894d0ff5) (w 0x4045810b00a9 0x32c3c940558a92 0x2f60b381008133 0x9e42da805712b1)) (q (w 0x2f4161831503aa 0x22c08580cf18aa 0x43c1c1408b867a 0xcf42c580550116) (w 0x246c3b6897e80ab 0x315419e80e70117 0x315419e808a817b 0xcf42c5805500ae)))) (q (q (q (w 0xa600780090052 0x16da02ac9bb023d 0x8d40d985010d4a 0xd044c280050d5a) (w 0x1542f0825901a6 0x19406780c90302 0x19405381310706 0x19407586a6800b)) (q (w 0x1d3202ac0c9019e 0x140698755039e 0x60402a82170b16 0x261417f400580ca) (w 0x140e281551892 0x160328181161a 0x1540aa82211a29 0x1940c0800505e6))) (q (q (w 0xa400780090376 0x1c8c00780290da6 0x261e68bea800b 0x3a4609815f0951) (w 0xb2412b8d6d1122 0x541408be8801f 0xa612b8d6d133e 0xcf44ac88c111b5)) (q (w 0x11cc0d6836e80ab 0x1094618408b8782 0x3e19e8257001e 0x262c09b80630011) (w 0x34b417e869f0d06 0x7fc450400982b6 0x2d8c54a40a783f6 0x23045bb40cb8c6e)))))) (q (q (q (q (q (w 0x15ac27140e9867a 0x1aa446086f90bfe 0x3a6085833d01d2 0x1e4c3c583910f11) (w 0x1f8400f87c681d7 0x47e00287468203 0x47c06989ef0e91 0x4cc2b2840a823f)) (q (w 0x47c3a5413b891e 0x95c12e411f8cca 0x754178809e82ab 0x4cc0aa83151122) (w 0x16c3d5409f85ea 0x47e08f875480b7 0x49a04dca030135 0x191418e82bb1416))) (q (q (w 0x185c25385f30b16 0x13c3cd8717049a 0x23b40168111025a 0x306c515412781c6) (w 0x38c0278231024e 0xbec390869f0d5a 0x259c3a5404f85fa 0x1a842db84cf0ea2)) (q (w 0x23b40be804f0ea6 0x32406186a301c6 0xbf417d872104ae 0x34c06787470bba) (w 0x34c3a48005023e 0x2a9c29686e8809f 0x1d443a58743087e 0x13c3a480050e8e)))) (q (q (q (w 0x47c2ee876f01a6 0x1eda027c11f0372 0x6ea061c7ab003e 0x12ac04840e3809e) (w 0x32ac6a78e4f0222 0x33c06488ed03fe 0x38c019825701ce 0x1f0a048c11f009e)) (q (w 0x2ac1194127807e 0xb1406782f10192 0x1d4a0aac13314a2 0x1d5c3a180ab01fe) (w 0x2ddc23687470ea2 0x29440fd81551396 0x2441628133186e 0x13c0718001024e))) (q (q (w 0x6ea027c11f000a 0x35bc6a04091816a 0x6540e4878d09a2 0x1d4c01081cb0f1a) (w 0x13c3a380910a16 0x6ec0798005023e 0x2d60e489ca8123 0x294404f81fb0372)) (q (w 0x2441628133186e 0xc1a048c04f023e 0x196435582310a8a 0x1514164860281c7) (w 0x2ddc6ab856101c6 0x47c4db813108e6 0x843a740e3809e 0x152c10e40ff8e8e))))) (q (q (q (q (w 0x49c239875301fe 0x47c07180010a46 0x2d2071c091000a 0x30dc528809f03f6) (w 0x148c07182c50266 0x13e08f804f0122 0x1d34048c0bf0e95 0x34c02780050e8e)) (q (w 0x1e5c1488784813f 0x36741068756816b 0x17bc3c240e38e8a 0x17bc3a140ff8f2e) (w 0x316a0aac74d0e8a 0x33c0198b950c3e 0x17f20afc11f013e 0x16b448581db0a8a))) (q (q (w 0x23b40ff8cab182a 0x57c019825701ce 0x47c04f80c9019e 0x1d34038874682bf) (w 0x12340168111025a 0x1d245ca88ed1aa2 0x39c39082fb05fa 0x289a016c0cf01a6)) (q (w 0x30542d68c31042e 0xb447681ff1956 0x1d4c0aa825701ce 0x1406780c902be) (w 0xb604f804f023e 0x1c8417d80cf03f9 0x177412b858105fa 0x1c4285815480e3)))) (q (q (q (w 0x1aec10b830480e3 0x23b40c58189130a 0x38c05a415581ce 0x55400081270e9a) (w 0x1404f802d00e2 0x1e1a016c04f023e 0x1e62038c78918d2 0x1c42f7879b18d2)) (q (w 0x27e0a3820c80e3 0x2c4a05ac5ef0f2a 0x243c20b874f063e 0x40938449090e) (w 0x38e2cd874d0e8e 0x556243890f0e9d 0x1d5c10089a71b01 0x57e3a98449090e))) (q (q (w 0x1d3400081270e8e 0xb402780e301b2 0x1d1a016c005023e 0x34c01680050122) (w 0x246634874a805b 0xb6027802d0e99 0x1d1a027c03f0ead 0x24607980050122)) (q (w 0x38e05381950385 0x29c0e1416182b6 0x1d3a053c74f02b6 0x1d4c01080a7032a) (w 0x14f41a64167812a 0x34b46a2846d02a6 0x158c6a0416d96ee 0x37c3e3832d02da))))))) (q (q (q (q (q (q (w 0x5be2ee890b0f8a 0x242c0b78c1b014d 0x25604a85dd02ce 0x33c4fe811d1a05) (w 0x29e01082fd0e9e 0x25403dc2fd00f5 0x24408f802d01e6 0x38a048c0050e8e)) (q (w 0x1e7a04ac15b0d16 0x1d4c010878d0bde 0x256224809501b2 0x1d3c487846d0b09) (w 0x1ec22480950c4e 0xb40488747109e 0x1f4204ac005023e 0x3643dd802102c2))) (q (q (w 0x1eec05380d30faa 0x29e06985230faa 0x4ec03d865f1a81 0x1774485874d09da) (w 0x24404a8747014e 0x1ee016811f000a 0xe7410e40918376 0x2560ad853f1282)) (q (w 0x29e40c85af1215 0x49c0ed80b50e89 0x1a2c48882c90002 0x2d600081270892) (w 0x2d43a780210ea5 0x23e205ac001024e 0x1d1a069c6b70746 0xb403d8091016a)))) (q (q (q (w 0x55205ac005023e 0x49c01684490c4e 0x47c03d80910002 0x2d60028747016a) (w 0x1f42069c2c501a5 0x77206cc2c503c6 0x843ea840f0266 0x17cc18580d301b2)) (q (w 0x2d4048802d023e 0x56c53e88f881b3 0x36606c874481c7 0x6d425286550431) (w 0x1c2402f8131019e 0x36431c82510e9a 0x34b43ab80e30576 0xb408f815b0192))) (q (q (w 0x1d4c05a809100f6 0x17e3a980210e9e 0x1d1a06cc03f177d 0x24406c800500be) (w 0x7fc4e5405f80f6 0xcb4087816d0366 0x35c4e981710fa2 0x25405382c50456)) (q (w 0x24403d80b501b2 0x35e08f802d00be 0x202a04dc2990135 0x9e43bb81090956) (w 0x11cc2c7860281c7 0x56405387031aae 0x5b43a889b701c6 0x38d419680c9021e))))) (q (q (q (q (w 0x1d3c4db80e302a6 0x36402f80950e9a 0xb4048807b016a 0x3942134095823e) (w 0x86c4dd8be3006e 0x42408781b50362 0x26dc06780c904ee 0x25405381db0582)) (q (w 0x2d402f80d70e9a 0x47c016809100f6 0x1639180050e8e 0x88a016c00109f1) (w 0xde45e8c4d1556 0xb1413c81530251 0x19e4002405f84ae 0x2463bf8b5a80f7))) (q (q (w 0x1d0a04ac14d01dd 0xa5400240b585ee 0xbdc067c7430193 0x36641d800481af) (w 0x1d2c01280e381ae 0xf6424e809081cb 0x3340bc85588123 0xb144488153002a)) (q (w 0x1200ac4d90be6 0x1b9c0db40ef84f6 0x49c02c845b0eae 0x3943a6800101c6) (w 0xdfc3aa40f38ea6 0x112c02c80f30e9e 0x1d3400080e3024e 0x1e9a079c00501ca)))) (q (q (q (w 0xd6c3a2410980f6 0x534106410f8212 0x476002874d0e8a 0x121c4968a2f0255) (w 0x1e9446b82bb0282 0x19e4002844b0f3e 0x43c084811d0ea6 0x38c093805901e6)) (q (w 0x394002874d0002 0x1d0c02f875481c7 0x38c07280590192 0x244545405f81b2) (w 0xef43ab80918c6e 0x38c02f80cf002a 0x39402c87550e9a 0xef40488108802b))) (q (q (w 0x65c023851881b3 0x426412800481e7 0x9c408b83ed0e21 0x5f4144410f800a) (w 0x43c06e80f311da 0x1e8c2e7888b063e 0x13541de87a70f2e 0x5d406c82950896)) (q (w 0x173c3ab40d9800a 0x42433c80d881e7 0x16402f8015019e 0x394002874d0832) (w 0x394000874901c6 0x41c15940158ea2 0x41c4cf8003000a 0x1643aa8015000a)))))) (q (q (q (q (q (w 0x6ec067840309fa 0x11041fa8b188007 0x1d1406b800280bf 0x1e62001c0050cf2) (w 0xfc5df82f70002 0x35d401280030e96 0x1403f80050cf2 0xacc239834a8007)) (q (w 0x100c3a28005020e 0xdbc1ce832a80ff 0x1408383c10026 0x6643d287b5067a) (w 0xe02c800300fe 0x14083800f0051 0x1d5400a87450e8e 0x1d2c03d800300b2))) (q (q (w 0x1134041815e8007 0x1d14162800502ea 0x1d54001807f0e9a 0x1d2c002867900b2) (w 0x3e01583828007 0x1d0c6ba8003019d 0xe06480050cf2 0x9a2009c6650ea9)) (q (w 0x1d12001c0250006 0xe0018015816a 0xa63aa8b890009 0x1064015c0b50375) (w 0xe03d800280ff 0x143aa87670e99 0x1414a800280f7 0xe241d58cac8007)))) (q (q (q (w 0xd44521832f19c2 0x106400a81ba8107 0x110422380268193 0x35e14b8708819f) (w 0x2de4483801f0de1 0x176400280fb07ea 0x8bc18a40d98192 0x14ac0be8d890006)) (q (w 0xee41c783390096 0x4b421b83ab031e 0x1d45748c8f06a6 0x176400f8003000e) (w 0x1de2025c00501f6 0x31ec08b40758142 0x1194063800d0102 0x2a4c5bc848d0946))) (q (q (w 0x1407d85d9003e 0x28606480d90096 0x1d4c1258d8d0e9d 0x1d243a8870900fa) (w 0x2bcc006811700ea 0x2841f583fb07fa 0x32400280fb0096 0x38b428e404b81b2)) (q (w 0x1d4c4dc874f0456 0xc0b58437064a 0xd4407d85d9003e 0x12c00280f70b8e) (w 0x36401387450192 0x12025c0250e9a 0x12e3a6804b019e 0x50422288370729))))) (q (q (q (q (w 0x6441ca4075800a 0x122400d8075011a 0x1407d812e8037 0x1f6025807f0bb2) (w 0xaec00d82c50ea9 0x45c2ec8a1b0006 0x140a0844501f6 0x6c05487548037)) (q (w 0x6e025807f00fa 0x1a6c70386630ea5 0x339c0d9874f02fa 0x1c22046c0030452) (w 0x12243a3808d00ea 0x176450d807d0036 0x1fc07d8117009a 0x140258141088a))) (q (q (w 0x192200dc745004a 0x4fc64740258102 0x12c2025c0050036 0x187c237875505a2) (w 0xd426782231702 0x54c5008749159a 0x95c62681850362 0x3405b8ba10006)) (q (w 0x1d0c62680dd10be 0xc223801b027e 0x1d6295800502ea 0x1d43a18d430005) (w 0x157c01b800280eb 0x1d43a98743006f 0x10640dd8005088e 0x12e3a6804b0ea2)))) (q (q (q (w 0xedc0c789250671 0x3e436a8aeb086e 0xd442ea8447000e 0x14640ad86d8800f) (w 0x374476817d0e9e 0xe3421b831f0662 0x175400185250356 0x2ecc006808306a2)) (q (w 0x7c2238007004a 0x27418c4007800a 0x37c17d86930406 0xbf4185874f1a06) (w 0x111c192801b0ea6 0x1d340018005003e 0x6ec0258743000e 0x6c08980078832))) (q (q (w 0xdc3a84025800a 0x140128753088e 0x9620c81bb0e86 0x111c37a8bb50019) (w 0xae460380051766 0x1d3c5b387548097 0x1d4c1928253063e 0xc00f84470096)) (q (w 0x301c00d80050ece 0x1e00380250572 0x14012c2930035 0x9e0138007800e) (w 0x244c026831f1b21 0x1d4462680dd022e 0x6c002813f0e8e 0x1d32025c003000e))))))))) (q (q (q (q (q (q (q (q (w 0x6c002804b012a 0x9c089874c8097 0x12a026c01b000a 0x12e002804d0882) (w 0x12c3a880370ea5 0x1114013874c806f 0x6ec00280370882 0x17a01bc7430832)) (q (w 0xfd42ea8b790de2 0x243a7404b8882 0x1d1c02588730dd6 0xc2c00f8003020e) (w 0x1422080070036 0xdc20c81bb094e 0x260018029035e 0xa6004807b0035))) (q (q (w 0x17545bc8be10e99 0xfd40028441006e 0x190c3a9404b8012 0x1d3c1ca86271262) (w 0x340a689230dd6 0x6c02580f50e9a 0xdc1fa8b090006 0xa400480050882)) (q (w 0x1ec013c0270013 0x44c3a940298036 0x14013874d0036 0x2600487488037) (w 0x2400d8007064d 0x1401287430052 0x26585874a800f 0x218c1c2401b800e)))) (q (q (q (w 0x1bb42da825b0652 0x14083815b1356 0x69400140258006 0xa6003874a804f) (w 0x1d3c01bc65d0009 0x340c3ff8a288097 0xc0d7804b02b6 0x13618580290a46)) (q (w 0xc0d781c9144d 0x4dc4c5405f8a46 0x7ec34081b300c6 0x1ffc63c81590c9e) (w 0x14083805f02fe 0x1340018257101a 0x1d3a026c30b0052 0x1d1a02fc74702ea))) (q (q (w 0x291a031c75318da 0x1746d88377078a 0x1ac45ce8149002e 0x177417e82fb0d46) (w 0x41c00181af0216 0x152c1b14017800a 0xc2c2018063002e 0x14026874d0896)) (q (w 0x17a00bc0290006 0x189c20181070242 0x143a6844b0006 0x5e014804d002e) (w 0x190c3ab89371035 0x1d4c002844b029a 0x9c00b804d0e9a 0x121c108405d8036))))) (q (q (q (q (w 0x112c001874f0d36 0x17c3ab863b000a 0x1743138017000a 0x1343a6844b0006) (w 0x1d0c00d8005004e 0x5c4278028802f 0xcbc5398582802f 0x1134043811710ee)) (q (w 0x6c16280d6804f 0x3762026c0030e9a 0x3a41108db1001e 0x9fc19e80550eda) (w 0x1408382c5002e 0xa72007c0030052 0x66c1d883b511f6 0x2a5416787fd07ba))) (q (q (w 0x1c3ab87510ade 0x1d4c0028175027a 0x6c2918037001e 0x13401480170e9a) (w 0x34c01387ae800f 0x1409e80170006 0x3c012874e801f 0x6c1628001000e)) (q (w 0xa003c04d0052 0x19ac38d400f81a6 0x5b46d884ab063e 0x12c1e5808f149a) (w 0x9fc2918001020e 0x29c115800f002e 0x143a6800713a6 0x6c16280030052)))) (q (q (q (w 0x1e00d800f0e9e 0x16f42e582e30c0d 0xccc2088877001a 0x5c49684871872) (w 0x3e00280070896 0x18dc49b84970729 0x1a2c007874e804b 0x6c00180050896)) (q (w 0x3bc00b4003800e 0xa400087490006 0x1603380088007 0x185c003c64b0dfd) (w 0x2dca007c003094e 0x179400bc00305d6 0x375429e800f0f9e 0x1643e5805b0796))) (q (q (w 0x91a007c4030c36 0x31544bf401b8006 0x9e19e82f50842 0x173c37289a902a1) (w 0x222a014c0030092 0x44201bc32d0a42 0x12e032833d00ae 0x5a026c0030929)) (q (w 0x153c1b98b810b82 0x1a00bc0030a66 0xc0034055894e 0xc2c003c01f128a) (w 0x15202bc755002e 0xc00f84950006 0x16e0f7874480ab 0x5c02a805d8e9a)))))) (q (q (q (q (q (w 0x30200bc0570eaa 0x5c3a180558006 0x1c8a00bc75517ca 0x306c3a34057800a) (w 0x9fc18582a480bf 0x19e13f82a480c7 0xc033863f0dfd 0xc2c02982a480eb)) (q (w 0xc002801700ae 0x16941ee870e80f7 0x5cc0e885790516 0x16e4710806104fa) (w 0x2b144ab867f0c2a 0xfd431f823f1aba 0x1d12030c0030a9e 0x1403a806100f6))) (q (q (w 0x1d5402f801700ae 0xc7c4da875280c3 0x1d54030806512d6 0x18600b805f00ae) (w 0x268c6ae867f04f9 0x26f40a980630f3a 0x345203ac0030a9e 0x54c2778d391196)) (q (w 0x9f418f83950af2 0xbac4b5848314ca 0xc174854f0916 0x1d43c5800304c6) (w 0x1406a80fd0fa6 0x5c02f805700c2 0x18c02e40758eaa 0x18400b8755000a)))) (q (q (q (w 0x5e0018ab8800b 0x1c00b814f005d 0x17c02b8061000a 0x1600480750eaa) (w 0x1e00182d71589 0x462004c0030535 0x301c01e40178006 0xcb41ed889d0892)) (q (w 0x5c6ba402f8006 0x17cc5d580cc807b 0x15e0018533000a 0x15ac37c8a350115) (w 0x61419e897305ea 0x168c29e894a80bb 0xea456985db0e16 0x1ff402485cf0ade))) (q (q (w 0xc28f8b2b152a 0x5d402e87510eae 0x162c00281bb0832 0x22c0f085fa80c3) (w 0x27e43b685ab08e6 0x9f2031c003067a 0x17ec15d888f09e2 0x1c2c2d1853d0bfa)) (q (w 0x2b4c16a88430bb6 0x15bc19d83b10752 0x2a543fe80490b9e 0x18c3d08b2b0a3e) (w 0x5d41d080610f4e 0xc00281bb0832 0xf2c2a28dd48093 0x2432e80490ea6))))) (q (q (q (q (w 0xc6a024c005007a 0x12602480618006 0x1d046de80250ead 0x1d42031c3d90896) (w 0x5d403187570196 0x18e49f83950832 0x32c31b83c90f41 0xe8403187a7093a)) (q (w 0x24fc1ca841902ea 0x329457140638006 0x12743a9869b0e12 0x24fc22583950eae) (w 0x1243a6865d00c6 0x2601e80090376 0xf6001817711e5 0x2322004c0090e45))) (q (q (w 0xcf459389f90b56 0x30445d740498796 0x1eca031c2f115c2 0x1e5a03ac7cb1836) (w 0x12546ba407b809a 0x12543d0407d8006 0x1f603e81ba80ff 0x1d1203fc00300fd)) (q (w 0x184c0024081809a 0x21e08187528107 0x1e8c01480bd0f41 0x1404183990f4e) (w 0x2403e8087009a 0xa415887d28117 0x1f643ea80210f5a 0x1f400480830116)))) (q (q (q (w 0x1405580808053 0xa63a680290012 0xa203ec9450f55 0xbc3d9408383be) (w 0x2443a8408b8206 0xac41b9808d8eae 0x23e253808b05ee 0x10e11d804303a1)) (q (w 0x34021826504f9 0x14f468f82bb04ce 0x1e8406686e51042 0xc29980050a92) (w 0x18dc0b187a08087 0x23c02187a70122 0x1d4c0458373009a 0x10e01480090106))) (q (q (w 0x1e6a041c2f70375 0x22e0418945009a 0x17cc06680571989 0x1d440018533000a) (w 0x39c46984871092 0xbc17b87470562 0x23e253808b0b16 0x70403784950e21)) (q (w 0xd7c59f81e9032e 0x13a4133831f0ab2 0x13541de80cd00ae 0x162c29980050be6) (w 0x14403f40578006 0x39c047807b00ae 0xa4021802f0116 0x2ea014c009000a))))))) (q (q (q (q (q (q (w 0x194017c1110506 0x14603e87ac8087 0x195463c8ddb18a5 0x19435180578d92) (w 0xbc440084a512fa 0x14073811105ea 0x1ee17b81a280df 0x4cc00281030ea6)) (q (w 0x15bc044407d80de 0xc28f87d90b9e 0x147c17b808d00ff 0x37dc03781330bc6) (w 0x4cc03d875300fa 0x24002808300de 0xc021406f8052 0x6040ea83028087))) (q (q (w 0x1f603289bd19d6 0x21c02181310ea2 0x232469c408989b2 0x33ac03e80a30117) (w 0x1f2203ec5dd00ca 0x2243a6807d128a 0x136400280870086 0x136401740438376)) (q (w 0xbe001808700ca 0x49400d811b0339 0x2cac16e8c0d072a 0x263426a851f007a) (w 0x4b43a280030baa 0x1d4c021802f0e96 0xbe02f874a8037 0x11cc01ec00306a9)))) (q (q (q (w 0x6c22980650286 0x1bc017874b000a 0x6e0dd80090052 0x22a017c8c91b89) (w 0xbc2ee88a30736 0x142ee808700ca 0x10e4978746805f 0xbc2c585f30ea2)) (q (w 0x319202fc0050352 0x1774017805f00ca 0x14004801b0052 0x33246118c80805f) (w 0x19a431c87b1030a 0x1d4c010822d0f2e 0x86073841909b2 0x28f46dc80f30a25))) (q (q (w 0x1d443a9851f09aa 0x106408384a708aa 0xbc0108df706ce 0x2400d802900de) (w 0x1fc065875680bf 0x1d441b387530832 0xa402f80211bee 0xbc004801b00de)) (q (w 0x142f980368043 0x4d43a8874709aa 0x14004801b0052 0x2c6a01bc0210b16) (w 0x35b463c805f8006 0x27c3e9407d830a 0x10c3d887e70f42 0x142f9840300fa))))) (q (q (q (q (w 0x6c03780370b16 0xde0148021005e 0x86c23685451431 0x2b840ae831f082e) (w 0x129c1e589b508aa 0x1941b38419020e 0x8401b874d0006 0x24014806f0036)) (q (w 0x1cc3ab4021800a 0xbc01087510e8a 0x1bc00d80371bee 0xa3a004c0090052) (w 0x86391801b8006 0xbe00480298e86 0x26da01bc0090e85 0x306c3e2879b0f7e))) (q (q (w 0xc1458005141a 0x10c22c87b08087 0xc06280050bba 0x30c60d874a8087) (w 0x41c08180750086 0x19cc33d80f08087 0xbcc08886a30172 0x19400e897d05f2)) (q (w 0x1420187450006 0xc02180550516 0xbc00480370376 0x40c05587528087) (w 0x1d4a037c02f000a 0x1f52039c7510a16 0xa7a03ac7b3141a 0x8ac4e982bb057e)))) (q (q (q (w 0x1bc081807300ea 0x98c062801d12fa 0x14004803700aa 0xdc14587450006) (w 0x12c3a840058006 0x2072004c003003a 0x314004804b8006 0xdc02a8043000a)) (q (w 0x118a002c003005e 0xbdc3e140098006 0xde0028748805f 0xae391802b00c1) (w 0x1b1c55181c70ca5 0xb4c1118035068a 0x9aa01ac55f030a 0x2efc20c800505ee))) (q (q (w 0x10e0158005007e 0x1420c83a10ee9 0x10c01587230006 0x401f802e8057) (w 0x1e1c09c8794805f 0x14041803f005e 0x2102017c7430056 0x11b433a870d128e)) (q (w 0x10e001802f006e 0x17740de81bf1505 0xc02180370eaa 0x1ce017874480df) (w 0x12dc1df8c3f0b49 0x18fc6ae8a0480eb 0x7442f380750006 0x18fc0b980070be2)))))) (q (q (q (q (q (w 0x153c0398c6b047e 0x1e001804300de 0x1c021c005009d 0x2c04d40078e86) (w 0xe4c2cb81a1042a 0x31fc40f855d0afe 0xd43a38751124a 0x9a400083c707c6)) (q (w 0x11bc3a98b230e12 0xdc002803f0102 0x4b4015802f000e 0xdc003875313ba) (w 0x1d0c002803f0eae 0x2e001828a800f 0x592015c00304f9 0xc131402f8006))) (q (q (w 0x1be0018168806b 0xc2039c003149d 0xc5b440318006 0x1f60018a1680eb) (w 0xb7203fc0031505 0xc62740838006 0x14e0018052810f 0x79a044c0030415)) (q (w 0xc00e408b8006 0xe0018096803b 0xaa003c0070e99 0x14134408d82a6) (w 0x1d52047c0a5000b 0x23c003805b80b6 0xbf423a803c800f 0x23c0038037007b)))) (q (q (q (w 0x1d0c00284190376 0x1e0308722800b 0x12047c0550009 0x14c048c7230036) (w 0xc3464a4095800a 0x1a3403786a712aa 0x136405780d10d46 0xbe4179897d0bba)) (q (w 0x1400e80370122 0x1d1404a8043011e 0x152002c0050016 0x5400280210062) (w 0x143a740378e9a 0x1be02680368087 0x1bc01b8031002d 0x1dbc01bc74d000a))) (q (q (w 0x2c2c01b406f8bba 0x1bc01b80010e92 0x1cd400d878c806f 0xdc3a6406f800a) (w 0x4440328346806f 0x23e25280e118a6 0x39c550880100ad 0xfd449f807880af)) (q (w 0xbdc0144079888a 0x2b22030c0610053 0x24600283f50a36 0x1d0a030c0610e45) (w 0x25603082f700a6 0x1d2204bc0bf006d 0x290404dc03703be 0x16c04ac0950086))))) (q (q (q (q (w 0x1774056405b806e 0x16c01e809a813b 0xd9c038403d812a 0x12e455e88c280e3) (w 0x3744898411063e 0x10f440a812d0222 0x190c3a4806507ea 0x1c407f80330e8a)) (q (w 0xf404a8061006e 0x129c6e883d28067 0x1c601b84430aee 0xe5437b80b10f41) (w 0x1d45c68e1b0a7a 0x129c3068dd10116 0x1e943c1807101fe 0x1c601b80431946))) (q (q (w 0x129c1b385ef01d5 0xf40198071006e 0x1dcc0f24075812a 0x1e4c0a384890a62) (w 0x3fc4ff83bf0016 0x328c040807100ea 0x10c01e8095006e 0xcc52080610066)) (q (w 0xce3a9874b0086 0x5201ec54b1a6d 0x10a038c30b00aa 0x1c40404075813a) (w 0x22e00980328103 0x1d40478be300bd 0x129400086a90d9e 0x7417c82f30066)))) (q (q (q (w 0xbdc02185dd13c2 0x22c014830b002a 0x7b40bd40298102 0x172c001c0030056) (w 0x31b4015c12b1462 0x129c6ce84870106 0x12c00a8037000a 0x14001812a802b)) (q (w 0xa400a87488007 0x1d4c04080330002 0xa602887a8802b 0x1d12019c05b0e85) (w 0x1a240174051812a 0x18243a2402f8cb2 0xce04a80370066 0xf2028c04d00a1))) (q (q (w 0x6d201ec0330bba 0x19403f8157044a 0x129c01e80970052 0x10c0308a0b006e) (w 0x1d0c00a803300a2 0xa404a804a8053 0xce2248a308053 0x4e00980290e95)) (q (w 0x1a8c34b808d0481 0xaec15f82f90a16 0x1c411581d3062a 0x2d413f8035003a) (w 0xc62014c013002a 0x1774348807d1192 0xaa400a80130a7e 0x5429f8d1f0052)))))))) (q (q (q (q (q (q (w 0x1042009c0430026 0x51c00185cb0066 0xe0028083090e 0x56398801f0e79) (w 0x164014c0130375 0x4c00a40338eaa 0x4c019804e802b 0xf60098756806f)) (q (w 0x1ac33384731005 0x444400802700d2 0x39c09980ab130e 0x1d32013c0130686) (w 0x13e009802702be 0x34c40178a671c6d 0x29bc34e80190a7e 0x1344027853f138a))) (q (q (w 0x4c01382b10e8e 0x409380090e86 0x4c0148043006e 0x25bc006400180aa) (w 0xf9451e886500ee 0x5f419d8aac801b 0x1abc2468c81084e 0xdec63c401981ce)) (q (w 0x2004109807318a6 0x9e07381330222 0x9c3a684490019 0xfc201875108d2) (w 0xa4000874306ce 0x109a006c009007a 0x1abc2468c810bea 0x352a017c0e708b6)))) (q (q (q (w 0x1bcc35183cb0ada 0xe6417880ed0fd2 0x9c47382f51002 0x9e00980e70266) (w 0x3b472186dd0921 0x4c07388e71002 0xc3c1918a68809f 0x1d3c3a9853f009e)) (q (w 0x9c3aa8747000a 0x100c02c8751005e 0x3401e8001007e 0x1543a180090052) (w 0x1f6a000c04d0e8a 0x26002878d02c6 0x67a006c013024d 0x400981851ade))) (q (q (w 0x113440b8116804f 0x16bc056402f8ef2 0x1a401780dd050a 0x1d1c00081850e8a) (w 0x1d12017c00d0086 0x14945e1404d80d2 0xe541ea8751102e 0x1343a3844d147a)) (q (w 0x1d4c391800d005e 0x5c3a6800d0066 0x5e391801b0e86 0x24fc60386ef141d) (w 0x2d84012402f8282 0x24fc0a0802f0f66 0x5c01e84a71046 0x1a8a00bc00d0e46))))) (q (q (q (q (w 0xbc417a805712fa 0x1400080310266 0xcec0be81851886 0x20040398c53038e) (w 0xc40738133094a 0x9a019c0050002 0x332427f874f10e2 0x9e3a881851bba)) (q (w 0x401880e70a4a 0x64013404d800a 0xcc3a28639009a 0x4018805901ce) (w 0xf400b8743000a 0x36da00cc7530e9a 0x17c06e803502fa 0xc40708133094a))) (q (q (w 0x29aa013c0050002 0x4cc029874f08e6 0x1d1400c8005002e 0x1d1c3a680190016) (w 0x30f44d3810c802f 0xf400b8449090e 0x4c09387470ea6 0x21c2e38920802f)) (q (w 0x5ec5608045008e 0x1b44bb81050112 0x6600080050a36 0xcdc0118e131549) (w 0xe5408684150bd6 0x106a011c005181a 0xf741d780b30126 0x454019c9db0046)))) (q (q (q (w 0xf744824045810e 0x5ec55280230772 0x401981cd0bda 0x640228115000a) (w 0x1d4403487790e12 0x7c185805d0e46 0x64c02c875506ce 0x1d0c00980010e9a)) (q (w 0xaa00cc03d002e 0x62011c001000a 0x10450940198042 0x7c000810703ee) (w 0x8600c803d002e 0x5c03280270221 0xf43a68001003a 0x1c00cc0190042))) (q (q (w 0x26240418ab08043 0x37dc5098751025a 0x7c3a2874303ee 0x8400f874b0002) (w 0x12c00c803d002e 0x1d4c00981270032 0x2d840a080248033 0x34391893f0896)) (q (w 0x2a2a010c019007a 0x48c1ca402581b6 0x4b433e848715ca 0x403280e70222) (w 0x242013c0290e86 0xae21e849b0ba2 0x8400b8027024d 0x9e0098019007a)))))) (q (q (q (w 0x14c3a8877b0e9d 0x5c0108025000a 0x9e00c8027007a 0x43a18ce90ea1) (w 0x1d2c01286370012 0x49c08383670056 0x8400c8017007a 0x1d4c013804b0026)) (q (w 0xb1c15f8c108013 0x1d3c22688d7119a 0x4400280010e46 0x43a680590eaa) (w 0x4450e87ae8023 0xa402c87550456 0x1d0c00280010e9a 0x41c03340118012))) (q (q (w 0x26200bc0010616 0x7c00b878b0156 0x16400d8014802f 0x2b2c1cb8ad0802b) (w 0x543aa801b0e6a 0x400280090456 0x5600a87548033 0x14fc15f83a50b25)) (w 0x5403789d312fa 0x9fc004822b0032 0x40098011003a 0x8c013024e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,40),(1,123709353893929),(2,229),(3,524312),(4,917588),(5,1581239),(6,1736788),(7,626470203323745137081805709353),(8,1008852500851728408),(9,127),(11,9408848383971544277017),(13,1499289),(14,12281454625),(15,2089175),(17,990909029433180320),(20,86),(22,83571205922840),(23,1148541614333436057),(24,1026874047126118425),(26,1499315),(27,124),(28,2555893129225812757668107198496809),(29,2555893129226071174218574008254505),(30,254),(31,2089172),(33,100),(36,309519165776215358180644282409),(41,100613635973145),(49,37783101286528966887661609),(55,6711328792),(60,1040455223410860185),(61,37783101259511217414135849),(66,105565330415641),(70,12617924645),(85,563012082338373657),(97,109959619199048),(128,125352782102614),(147,14228111444),(170,123709353959524),(201,2089046),(207,38083524748825525051768854),(233,6752071343057886617641),(235,123153758814294),(260,38085332570285391571394596),(263,1144031411797196887),(310,45943793340321228845678609),(338,105565331324969),(508,16980386005),(605,563012083211083824),(811,8855464086055177527368),(1126,4612194985665198825513),(1131,7969952775290217078844),(1161,118761685950660),(1206,508966136420106257),(1214,562985690569449504),(1253,567485442510143532),(1257,508942496047636512),(1294,563012082607071280),(1340,59380540940356),(1384,563012082606932016),(1413,14295203927),(1461,563012082606768164),(1544,4095636587263532916780),(1565,139103322169557),(1652,3800484190580187258921),(1688,68726725025851)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0xf4008802f0e45 0x83a006c00d0e8e 0x400980310156 0x24008c7d9000a) (w 0x75a00ac013001a 0x4c00080050062 0x5402980168033 0x1f42010c00d0012)) (q (w 0x9fc05581d30072 0x400e89d30552 0x84012c0050026 0x540068009002e) (w 0xa403d8742801b 0xdc0008009094e 0x12ec0aa4015801a 0xc5415489cb040a))) (q (q (w 0x4c000822b12fa 0x9fc0048037001a 0xea00ac015003a 0x30c03d878503a6) (w 0xdc00a87af0cae 0x242c5800d094e 0x49c00280010026 0x14080400d8026)) (q (w 0x7c00740158026 0x162c3aa830b0002 0xd9c004874d007a 0x4c008400f801a) (w 0x8ac56880148023 0x7e000874d0796 0x2b443c6804900c5 0x3400483cb0456)))) (q (q (q (w 0x3c00f80050002 0x1600680090e9a 0xf2c1158ad100dd 0x9fc000800d0012) (w 0x16007874d000a 0x3c0088025002d 0x4c09380050012 0x3e1fc8754800b)) (q (w 0x1e418f8a790fcd 0x1cf43e7844b1226 0x460098015024e 0x4200bc4870045) (w 0x3c00a853f0326 0x4c0048005024e 0x235c1638c108023 0x14fc4668d310896))) (q (q (w 0x3c391800119d2 0x235c15d8016802b 0x1ca4387844b0296 0xd9c115896d002a) (w 0x10c000800f0a7e 0x1400680090022 0x212007c013024e 0x3e00780010616)) (q (w 0x30ec00d802d0e61 0x51400b40118eaa 0x6c13682bb0e0e 0x741b3822b062a) (w 0x3400480110002 0x4c0078127000a 0x6d415d808c800b 0x8ac0008065062a))))) (q (q (q (w 0x14000801d006a 0x16004800d001e 0x2c2c0934007800e 0x3600980070032) (w 0x22007c0050e89 0x8245b54011943a 0x89410d819f034e 0x2407380050022)) (q (w 0x1d3400380130002 0x3402180070032 0x2c00740058e86 0x2002c0050013) (w 0x41c0938003054a 0x40098007000a 0xf2000c4030012 0x1007e))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1142 21),(R Z2112 u97 97),(R (R Z3183 u58 58) u190 190)⟩,⟨Z182,(R u31 Z1352 31),(R u78 Z2362 78),Z3469⟩,⟨(R Z559 u79 79),(R u31 Z1575 31),Z2610,Z3868⟩,⟨Z943,Z1855,Z2852,Z4049⟩⟩,⟨⟨(R u65 Z67 65),Z1193,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z353,(R (R u92 Z1443 92) u124 124),Z2425,Z3519⟩,⟨(R u78 (R Z718 u74 74) 78),(R u38 Z1723 38),Z2676,Z3917⟩,⟨(R Z983 u81 81),(R u38 (R u37 Z1912 37) 38),Z2907,Z4072⟩⟩,⟨⟨(R u65 Z126 65),Z1218,Z2253,Z3306⟩,⟨(R u65 Z447 65),Z1507,Z2478,Z3612⟩,⟨(R u78 Z816 78),Z1775,(R u38 Z2765 38),(R (R Z3964 u15 15) u79 79)⟩,⟨Z1038,(R u38 Z2022 38),(R u121 Z2939 121),Z4122⟩⟩,⟨⟨Z159,(R Z1256 u17 17),(R u101 Z2313 101),Z3328⟩,⟨Z516,(R u78 Z1540 78),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3755⟩,⟨Z901,(R Z1814 u97 97),Z2813,Z4023⟩,⟨(R u21 Z1084 21),Z2055,(R u57 Z3118 57),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1158 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3193⟩,⟨Z186,(R Z1393 u95 95),(R u78 Z2371 78),Z3488⟩,⟨(R u10 Z566 10),(R u31 (R Z1579 u15 15) 31),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z3897 u15 15) u79 79)⟩,⟨Z954,Z1866,(R Z2858 u117 117),Z4055⟩⟩,⟨⟨Z88,Z1199,Z2201,(R Z3260 u95 95)⟩,⟨Z395,(R u31 (R u21 Z1449 21) 31),Z2437,Z3525⟩,⟨(R u78 (R Z722 u74 74) 78),Z1728,Z2683,Z3924⟩,⟨Z992,(R u101 Z1985 101),Z2911,Z4103⟩⟩,⟨⟨(R u65 Z130 65),Z1223,Z2260,(R Z3313 u124 124)⟩,⟨(R u10 Z462 10),Z1518,Z2485,Z3645⟩,⟨Z820,(R (R Z1791 u33 33) u39 39),(R u38 Z2769 38),(R (R Z3970 u15 15) u79 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u38 Z2026 38),(R u121 Z2943 121),Z4126⟩⟩,⟨⟨Z163,(R u121 Z1274 121),(R u101 Z2322 101),Z3357⟩,⟨Z528,Z1544,Z2574,Z3767⟩,⟨(R Z908 u17 17),Z1819,(R (R Z2829 u39 39) u53 53),Z4027⟩,⟨(R u85 Z1106 85),(R Z2060 u102 102),(R u121 Z3138 121),Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1171 85),(R (R Z2166 u74 74) u122 122),(R Z3207 u122 122)⟩,⟨(R u78 Z284 78),(R u92 Z1425 92),(R (R (R Z2406 u15 15) u39 39) u45 45),Z3495⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u31 Z1614 31),Z2639,Z3903⟩,⟨(R Z962 u17 17),Z1870,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4061⟩⟩,⟨⟨(R u1 Z99 1),Z1203,Z2217,Z3292⟩,⟨Z403,(R u85 Z1481 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3560⟩,⟨Z795,Z1754,Z2692,Z3930⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1995 101),(R u57 Z2926 57),Z4107⟩⟩,⟨⟨Z148,Z1228,(R Z2270 u124 124),Z3318⟩,⟨(R u10 Z474 10),(R Z1525 u14 14),(R u57 Z2490 57),Z3697⟩,⟨(R Z828 u79 79),Z1799,Z2792,(R (R Z3974 u15 15) u79 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2031,(R u121 Z3037 121),Z4133⟩⟩,⟨⟨Z174,Z1288,Z2341,Z3413⟩,⟨(R Z538 u15 15),(R u31 Z1554 31),Z2586,Z3820⟩,⟨Z925,(R (R Z1840 u44 44) u164 164),Z2838,Z4034⟩,⟨(R u85 Z1111 85),(R u57 Z2080 57),(R Z3155 u117 117),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1188,Z2170,Z3225⟩,⟨Z332,(R u92 Z1432 92),Z2413,Z3503⟩,⟨(R u78 Z650 78),(R u92 Z1650 92),Z2644,Z3909⟩,⟨Z979,(R u38 (R u37 Z1907 37) 38),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4068⟩⟩,⟨⟨(R u65 Z116 65),Z1214,Z2221,Z3299⟩,⟨(R u10 (R u1 Z408 1) 10),(R Z1496 u95 95),Z2465,Z3604⟩,⟨(R (R Z800 u14 14) u15 15),(R (R Z1763 u97 97) u102 102),(R Z2698 u124 124),Z3936⟩,⟨(R u92 Z1026 92),(R u101 Z1999 101),(R u121 Z2935 121),Z4114⟩⟩,⟨⟨Z155,(R u57 Z1242 57),(R u101 Z2304 101),Z3323⟩,⟨(R (R u10 Z481 10) u14 14),(R u78 Z1536 78),Z2541,Z3750⟩,⟨Z897,Z1809,(R (R Z2803 u102 102) u117 117),Z4017⟩,⟨(R u21 Z1079 21),Z2045,(R u121 Z3041 121),Z4140⟩⟩,⟨⟨Z178,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2356,Z3424⟩,⟨Z547,(R u31 Z1562 31),(R Z2592 u122 122),Z3825⟩,⟨(R Z930 u81 81),Z1845,Z2842,Z4042⟩,⟨(R u21 Z1130 21),(R u121 Z2100 121),Z3178,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u31 (R u21 Z1143 21) 31),Z2117,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z183,(R u31 Z1358 31),(R u78 Z2365 78),Z3470⟩,⟨(R Z560 u79 79),(R u31 (R Z1576 u15 15) 31),Z2613,Z3871⟩,⟨Z944,Z1858,(R Z2853 u117 117),Z4050⟩⟩,⟨⟨(R u65 Z68 65),Z1194,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3239⟩,⟨Z373,(R (R u92 Z1444 92) u124 124),(R Z2432 u79 79),Z3521⟩,⟨(R u78 (R Z719 u74 74) 78),(R u38 Z1724 38),Z2677,(R (R Z3919 u15 15) u79 79)⟩,⟨(R Z985 u81 81),(R u38 (R u37 Z1913 37) 38),Z2908,Z4075⟩⟩,⟨⟨(R u65 Z127 65),Z1220,Z2254,Z3310⟩,⟨(R u65 Z449 65),Z1511,Z2482,Z3613⟩,⟨(R u78 Z817 78),Z1785,Z2766,(R (R Z3965 u15 15) u79 79)⟩,⟨(R u21 Z1044 21),(R u38 Z2023 38),(R u121 Z2940 121),Z4123⟩⟩,⟨⟨Z160,(R u121 Z1265 121),(R u101 Z2316 101),Z3351⟩,⟨Z520,Z1541,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3756⟩,⟨Z903,(R Z1815 u97 97),Z2815,Z4024⟩,⟨(R u21 Z1085 21),Z2056,(R (R Z3129 u45 45) u53 53),Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1159 85),Z2144,Z3204⟩,⟨Z187,(R u92 Z1421 92),(R u78 Z2374 78),Z3489⟩,⟨(R u10 Z567 10),Z1606,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3900⟩,⟨Z956,Z1867,Z2859,Z4056⟩⟩,⟨⟨(R u1 Z90 1),Z1200,Z2205,(R Z3261 u95 95)⟩,⟨Z400,(R u21 Z1456 21),Z2439,Z3545⟩,⟨(R u78 (R Z723 u74 74) 78),(R u38 Z1729 38),Z2685,Z3925⟩,⟨Z995,(R u101 Z1986 101),(R u57 Z2923 57),Z4104⟩⟩,⟨⟨Z139,Z1224,Z2262,(R Z3315 u124 124)⟩,⟨(R u10 Z463 10),(R Z1521 u14 14),Z2486,Z3647⟩,⟨Z821,Z1796,(R u38 Z2770 38),(R (R Z3971 u15 15) u79 79)⟩,⟨(R u85 Z1060 85),Z2028,(R u121 Z2944 121),Z4129⟩⟩,⟨⟨Z164,(R u121 Z1277 121),Z2325,Z3384⟩,⟨Z532,(R u78 Z1545 78),Z2579,Z3769⟩,⟨Z920,Z1822,(R (R Z2830 u39 39) u53 53),Z4030⟩,⟨(R u85 Z1107 85),Z2064,(R u121 Z3143 121),Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1180 u95 95),(R (R Z2167 u74 74) u122 122),(R Z3209 u122 122)⟩,⟨(R u78 Z287 78),(R u92 Z1426 92),(R (R (R Z2408 u15 15) u39 39) u45 45),Z3496⟩,⟨(R u92 Z597 92),Z1620,Z2641,Z3906⟩,⟨Z969,(R u101 Z1895 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4063⟩⟩,⟨⟨(R u1 Z102 1),Z1205,Z2218,Z3293⟩,⟨Z404,(R u85 Z1482 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3598⟩,⟨Z796,Z1758,(R Z2694 u124 124),Z3931⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1996 101),(R u57 Z2927 57),Z4110⟩⟩,⟨⟨Z149,Z1230,(R Z2273 u124 124),Z3319⟩,⟨(R u10 Z475 10),Z1530,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3701⟩,⟨Z883,Z1800,Z2794,(R (R Z3977 u15 15) u79 79)⟩,⟨Z1076,Z2042,(R u121 Z3038 121),Z4134⟩⟩,⟨⟨Z175,(R u10 Z1294 10),(R u38 Z2343 38),Z3415⟩,⟨Z541,(R u31 Z1557 31),(R Z2588 u122 122),Z3821⟩,⟨Z927,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2839,Z4035⟩,⟨(R u85 Z1112 85),(R (R Z2086 u33 33) u45 45),Z3158,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1189,Z2181,(R u31 Z3226 31)⟩,⟨Z333,(R u92 Z1434 92),Z2414,Z3505⟩,⟨(R u78 Z651 78),(R u92 Z1651 92),Z2645,Z3910⟩,⟨Z980,(R u38 (R u37 Z1908 37) 38),Z2887,Z4069⟩⟩,⟨⟨(R u65 Z117 65),Z1215,Z2222,Z3300⟩,⟨(R u10 (R u1 Z414 1) 10),Z1500,Z2468,Z3608⟩,⟨(R (R Z801 u14 14) u15 15),Z1765,(R Z2699 u124 124),Z3938⟩,⟨Z1027,(R u101 Z2000 101),(R u121 Z2936 121),Z4115⟩⟩,⟨⟨Z156,(R u57 Z1245 57),(R u101 Z2307 101),Z3325⟩,⟨(R (R u10 Z484 10) u14 14),Z1537,Z2548,Z3752⟩,⟨Z898,Z1810,(R (R Z2804 u102 102) u117 117),Z4018⟩,⟨(R u21 Z1080 21),Z2046,Z3105,Z4141⟩⟩,⟨⟨Z179,(R u92 Z1325 92),Z2358,Z3425⟩,⟨Z548,(R u31 Z1566 31),(R Z2593 u122 122),Z3854⟩,⟨(R Z932 u81 81),Z1846,Z2849,Z4043⟩,⟨(R u31 (R u21 Z1131 21) 31),(R u121 Z2102 121),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u31 (R u21 Z1131 21) 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u31 (R u21 Z1144 21) 31),(R u10 Z2124 10),Z3186⟩,⟨Z184,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2367,Z3471⟩,⟨(R Z564 u79 79),(R u31 (R Z1577 u15 15) 31),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3872⟩,⟨Z945,Z1859,(R Z2855 u117 117),Z4053⟩⟩,⟨⟨(R u65 Z71 65),Z1195,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3258⟩,⟨(R Z375 u136 136),(R (R u92 Z1445 92) u124 124),(R Z2434 u79 79),Z3522⟩,⟨(R u78 (R Z720 u74 74) 78),(R u38 Z1725 38),Z2679,Z3922⟩,⟨Z989,(R u38 (R u37 Z1914 37) 38),Z2909,Z4077⟩⟩,⟨⟨(R u65 Z128 65),Z1221,Z2256,(R Z3311 u124 124)⟩,⟨(R u65 Z450 65),Z1513,Z2483,Z3642⟩,⟨(R u78 Z818 78),(R (R Z1787 u33 33) u39 39),(R u38 Z2767 38),(R (R Z3966 u15 15) u79 79)⟩,⟨(R u21 Z1046 21),(R u38 Z2024 38),(R u121 Z2941 121),Z4124⟩⟩,⟨⟨Z161,(R u121 Z1268 121),(R u101 Z2317 101),Z3352⟩,⟨Z521,(R u78 Z1542 78),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3757⟩,⟨(R Z904 u17 17),(R Z1817 u97 97),Z2824,Z4025⟩,⟨(R Z1102 u150 150),Z2057,(R u121 Z3132 121),Z4152⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1167 85),Z2154,(R Z3205 u122 122)⟩,⟨Z190,(R u92 Z1422 92),Z2382,Z3491⟩,⟨Z570,(R u31 Z1608 31),Z2626,Z3901⟩,⟨(R Z957 u17 17),Z1868,Z2862,Z4057⟩⟩,⟨⟨(R u1 Z91 1),Z1201,Z2211,(R Z3262 u95 95)⟩,⟨Z401,(R u31 (R u21 Z1458 21) 31),Z2444,Z3546⟩,⟨Z777,Z1752,Z2686,Z3928⟩,⟨Z1001,(R u101 Z1987 101),(R u57 Z2924 57),Z4105⟩⟩,⟨⟨Z141,Z1225,Z2264,(R Z3316 u124 124)⟩,⟨(R u10 Z469 10),(R Z1523 u14 14),Z2487,Z3649⟩,⟨Z822,Z1797,Z2771,(R (R Z3972 u15 15) u79 79)⟩,⟨(R u85 Z1062 85),Z2029,(R (R u121 Z2945 121) u122 122),Z4131⟩⟩,⟨⟨Z172,(R u121 Z1280 121),Z2329,Z3385⟩,⟨(R Z533 u15 15),(R u78 Z1546 78),Z2580,Z3773⟩,⟨Z922,Z1825,(R (R Z2832 u39 39) u53 53),Z4032⟩,⟨(R u85 Z1108 85),(R u57 Z2067 57),(R u121 Z3144 121),Z4167⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1182,(R (R Z2168 u74 74) u122 122),(R Z3210 u122 122)⟩,⟨(R (R Z296 u69 69) u102 102),(R u92 Z1428 92),Z2409,Z3500⟩,⟨(R u92 Z611 92),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2642,Z3907⟩,⟨Z971,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u117 117),(R (R Z2882 u52 52) u184 184),Z4064⟩⟩,⟨⟨(R u1 Z103 1),Z1206,Z2219,Z3294⟩,⟨Z405,(R u85 Z1490 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3601⟩,⟨Z797,(R (R Z1760 u97 97) u102 102),(R Z2695 u124 124),Z3932⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1997 101),(R u57 Z2928 57),Z4112⟩⟩,⟨⟨Z150,Z1235,(R Z2274 u124 124),Z3321⟩,⟨(R u10 Z479 10),(R u78 Z1532 78),(R u121 Z2516 121),Z3703⟩,⟨Z894,Z1801,Z2797,(R (R Z3979 u15 15) u79 79)⟩,⟨(R u21 Z1077 21),Z2043,(R u121 Z3039 121),Z4137⟩⟩,⟨⟨Z176,(R u10 Z1296 10),(R u38 Z2346 38),Z3417⟩,⟨Z542,(R u31 Z1558 31),(R Z2589 u122 122),Z3822⟩,⟨Z928,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2840,Z4038⟩,⟨Z1128,(R u121 Z2093 121),Z3166,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1191,Z2185,(R u31 Z3227 31)⟩,⟨Z336,(R u92 Z1437 92),Z2416,Z3506⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1656 u95 95),Z2646,Z3911⟩,⟨Z981,(R u38 (R u37 Z1910 37) 38),Z2888,Z4070⟩⟩,⟨⟨(R u65 Z118 65),Z1216,Z2250,Z3304⟩,⟨(R u10 (R u1 Z415 1) 10),Z1501,Z2473,Z3610⟩,⟨(R u78 Z814 78),Z1773,Z2753,Z3939⟩,⟨(R u92 Z1030 92),Z2009,(R u121 Z2937 121),Z4117⟩⟩,⟨⟨Z157,(R u57 Z1248 57),(R u101 Z2310 101),Z3326⟩,⟨Z512,(R u78 Z1538 78),Z2551,Z3753⟩,⟨Z899,Z1811,Z2806,Z4019⟩,⟨(R u21 Z1081 21),Z2047,(R u57 Z3106 57),Z4144⟩⟩,⟨⟨Z180,(R (R Z1339 u74 74) u122 122),(R u78 Z2359 78),Z3427⟩,⟨Z554,(R u31 Z1571 31),Z2594,Z3866⟩,⟨Z936,Z1849,Z2850,Z4046⟩,⟨(R u21 Z1133 21),(R u121 Z2106 121),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1156 85),(R u10 Z2135 10),Z3192⟩,⟨Z185,(R u92 Z1375 92),(R u78 Z2368 78),Z3473⟩,⟨Z565,(R u31 (R Z1578 u15 15) 31),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3895⟩,⟨Z946,Z1865,(R Z2856 u117 117),Z4054⟩⟩,⟨⟨(R Z87 u74 74),Z1197,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3259 u95 95)⟩,⟨(R Z377 u136 136),(R (R u92 Z1446 92) u124 124),Z2435,Z3524⟩,⟨(R u78 Z721 78),Z1726,Z2680,Z3923⟩,⟨Z990,(R (R u38 Z1931 38) u166 166),Z2910,Z4078⟩⟩,⟨⟨(R u65 Z129 65),Z1222,Z2258,(R Z3312 u124 124)⟩,⟨(R Z455 u74 74),Z1515,Z2484,Z3644⟩,⟨(R u78 Z819 78),(R (R Z1788 u33 33) u39 39),Z2768,(R (R Z3969 u15 15) u79 79)⟩,⟨(R u21 Z1050 21),(R u38 Z2025 38),(R u121 Z2942 121),Z4125⟩⟩,⟨⟨Z162,(R u121 Z1271 121),(R u101 Z2320 101),Z3353⟩,⟨Z522,(R u78 Z1543 78),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3765⟩,⟨(R Z906 u17 17),Z1818,(R (R Z2827 u39 39) u53 53),Z4026⟩,⟨(R u85 Z1103 85),(R Z2058 u102 102),(R u121 Z3137 121),Z4153⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u85 Z1168 85),(R Z2164 u122 122),(R Z3206 u122 122)⟩,⟨Z247,(R u92 Z1423 92),Z2388,Z3493⟩,⟨(R u10 Z576 10),(R u31 Z1609 31),Z2627,Z3902⟩,⟨(R Z959 u17 17),Z1869,Z2863,Z4058⟩⟩,⟨⟨(R u1 Z92 1),Z1202,Z2214,(R Z3263 u95 95)⟩,⟨Z402,(R u31 (R u21 Z1462 21) 31),Z2450,Z3547⟩,⟨Z794,Z1753,Z2689,Z3929⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1988 101),(R u57 Z2925 57),Z4106⟩⟩,⟨⟨Z146,Z1226,Z2267,Z3317⟩,⟨(R u10 Z473 10),(R Z1524 u14 14),Z2488,Z3651⟩,⟨Z823,Z1798,Z2790,(R (R Z3973 u15 15) u79 79)⟩,⟨(R u85 Z1066 85),Z2030,(R u121 Z3036 121),Z4132⟩⟩,⟨⟨Z173,(R Z1282 u81 81),(R u38 Z2340 38),Z3412⟩,⟨(R Z534 u15 15),Z1548,Z2583,Z3774⟩,⟨Z924,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2837,Z4033⟩,⟨(R u85 Z1109 85),(R u57 Z2074 57),(R u121 Z3150 121),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z1187,(R (R Z2169 u74 74) u122 122),Z3211⟩,⟨(R (R (R Z326 u5 5) u15 15) u39 39),(R u92 Z1431 92),Z2411,Z3501⟩,⟨(R Z613 u74 74),(R u92 Z1645 92),Z2643,Z3908⟩,⟨Z972,(R u38 (R u37 Z1906 37) 38),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4067⟩⟩,⟨⟨(R u1 Z104 1),Z1213,Z2220,Z3298⟩,⟨Z406,(R u85 Z1493 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3602⟩,⟨(R (R Z798 u14 14) u15 15),(R (R Z1761 u97 97) u102 102),(R Z2697 u124 124),Z3933⟩,⟨(R u92 Z1020 92),(R u101 Z1998 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4113⟩⟩,⟨⟨Z151,(R u57 Z1239 57),(R Z2275 u124 124),Z3322⟩,⟨(R (R u10 Z480 10) u14 14),Z1533,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3749⟩,⟨Z896,Z1808,(R (R Z2802 u102 102) u117 117),(R (R Z3980 u15 15) u79 79)⟩,⟨(R u21 Z1078 21),Z2044,(R u121 Z3040 121),Z4139⟩⟩,⟨⟨Z177,(R u10 Z1305 10),(R (R Z2352 u14 14) u45 45),Z3418⟩,⟨Z546,(R u31 Z1560 31),(R Z2591 u122 122),Z3823⟩,⟨Z929,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2841,Z4041⟩,⟨Z1129,(R u121 Z2096 121),Z3167,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1192,Z2188,(R u31 Z3231 31)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R u92 Z1442 92) u124 124),Z2420,Z3517⟩,⟨(R u78 Z700 78),Z1712,Z2674,Z3914⟩,⟨Z982,(R u38 (R u37 Z1911 37) 38),Z2906,Z4071⟩⟩,⟨⟨(R u65 Z125 65),Z1217,Z2251,Z3305⟩,⟨(R u65 Z443 65),Z1504,Z2475,Z3611⟩,⟨(R u78 Z815 78),Z1774,Z2764,(R (R Z3963 u15 15) u79 79)⟩,⟨(R u92 Z1033 92),Z2011,(R u121 Z2938 121),Z4120⟩⟩,⟨⟨Z158,(R u57 Z1251 57),(R u101 Z2311 101),Z3327⟩,⟨Z515,Z1539,Z2560,Z3754⟩,⟨Z900,(R Z1813 u97 97),Z2811,Z4022⟩,⟨(R u21 Z1083 21),Z2054,(R u57 Z3112 57),Z4146⟩⟩,⟨⟨Z181,Z1341,Z2361,Z3428⟩,⟨Z558,(R u31 (R Z1574 u15 15) 31),Z2606,Z3867⟩,⟨Z941,Z1853,Z2851,Z4048⟩,⟨(R u31 (R u21 Z1140 21) 31),(R u121 Z2109 121),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u31 (R u21 Z1140 21) 31)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
