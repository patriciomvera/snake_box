import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2716604 : Store4 := (node (node (node (node (node (lf 57349) (lf 1581209) (lf 119311441666201) (lf 9445881521099197104318)) (node (lf 1812127763) (lf 35738154827808) (lf 140202699612375) (lf 3293509)) (node (lf 123708011454617) (lf 8560262142083443769540) (lf 68727060930605) (lf 1884262)) (node (lf 12819226767) (lf 123709085573321) (lf 811091) (lf 12819226767))) (node (node (lf 13221666949) (lf 68723839311931) (lf 16846135515) (lf 3162371)) (node (lf 810731505810817156) (lf 11953940565911115702276) (lf 9445746396616225063072) (lf 3211615)) (node (lf 1324087980348203014) (lf 6241787981) (lf 1135039063399170220) (lf 123157516910646)) (node (lf 106114751783057) (lf 6107603027) (lf 17114783959) (lf 106114751783057))) (node (node (lf 13356032135) (lf 139101174472885) (lf 8389402717) (lf 3277079)) (node (lf 819738705199775878) (lf 56630687899719) (lf 1062977070778040484) (lf 3219847)) (node (lf 483375) (lf 6376005711) (lf 132507192058031) (lf 123158724870216)) (node (lf 12282405043) (lf 5704925252) (lf 17114816699) (lf 12282405043))) (node (node (lf 13490069641) (lf 11732696719070832541742) (lf 1826911) (lf 3195179)) (node (lf 6241624097) (lf 127008023044231) (lf 9076870067985174806694) (lf 116558433779736)) (node (lf 15906218149) (lf 16040714383) (lf 62129789829200) (lf 131956428636256)) (node (lf 1499191) (lf 51682885550102) (lf 2089087) (lf 1499191)))) (node (node (node (lf 1106053) (lf 8254890043) (lf 123709622395033) (lf 141304359002337)) (node (lf 10134659219) (lf 1613893) (lf 53332690051105) (lf 3293511)) (node (lf 55528894341157) (lf 8560262142083443769480) (lf 13429788193594314162220) (lf 100067638165556)) (node (lf 1450033) (lf 123709085556937) (lf 2056439) (lf 1450033))) (node (node (lf 2617319431) (lf 35738221977645) (lf 1810525) (lf 3252619)) (node (lf 30238247673863) (lf 125908377215173) (lf 15504023779) (lf 3342687)) (node (lf 15503646887) (lf 5167947789) (lf 62129856897103) (lf 138550679928886)) (node (lf 16174686381) (lf 6107586579) (lf 16577650871) (lf 16174686381))) (node (node (lf 40133852209159) (lf 1135012671898730676) (lf 8389369933) (lf 3178789)) (node (lf 17593863946248) (lf 56630687883271) (lf 1892455) (lf 100065222246416)) (node (lf 1532079) (lf 5302181903) (lf 140203773452495) (lf 139651399532616)) (node (lf 12282388627) (lf 121510330671253) (lf 68726792364093) (lf 12282388627))) (node (node (lf 95117487743109) (lf 140200551866551) (lf 69825498701911) (lf 3326251)) (node (lf 1318945) (lf 1035945575865442438) (lf 132506789404873) (lf 126454038577176)) (node (lf 4228259887) (lf 62127843434569) (lf 141303419363565) (lf 138553766936676)) (node (lf 34088551858198) (lf 135804653068439) (lf 69827176546398) (lf 34088551858198)))) (node (node (node (lf 1089541) (lf 12685107355) (lf 1794139) (lf 141304358772929)) (node (lf 10403111059) (lf 55531042054213) (lf 53332488618016) (lf 3244363)) (node (lf 15369412773) (lf 745551) (lf 132507057823917) (lf 125356405981236)) (node (lf 35737416605713) (lf 132506252353737) (lf 2056419) (lf 35737416605713))) (node (node (lf 4765048839) (lf 68723839311917) (lf 68725718605909) (lf 3326211)) (node (lf 47832446984199) (lf 125907840311429) (lf 55531981545509) (lf 3309933)) (node (lf 1368229) (lf 14832771277) (lf 62129856700463) (lf 117660629778496)) (node (lf 16174686353) (lf 14295916691) (lf 8389615675) (lf 16174686353))) (node (node (lf 9740205138888510980100) (lf 69823350956091) (lf 139103053766869) (lf 3326245)) (node (lf 2147688456) (lf 118211393167559) (lf 60480052543526) (lf 125353990062096)) (node (lf 4094042157) (lf 14027448519) (lf 1144046262788341934) (lf 138552693194836)) (node (lf 32988906012708) (lf 990909030104334484) (lf 68726725247036) (lf 32988906012708))) (node (node (lf 26939175837705) (lf 1144019871287689390) (lf 12913153249393756520526) (lf 3309875)) (node (lf 6509830161) (lf 44535120453641) (lf 16175145189) (lf 1474612)) (node (lf 7449468967) (lf 62127843418185) (lf 9445818464107210014928) (lf 139653412798566)) (node (lf 1499317) (lf 9076770979996205891734) (lf 141304358985967) (lf 1499317)))) (node (node (node (lf 10000343173) (lf 9224227824150620029082) (lf 6376087635) (lf 141303419248833)) (node (lf 117110136283283) (lf 46734412128261) (lf 8302034753247350751392) (lf 3342673)) (node (lf 1368103) (lf 1794255) (lf 139104127590605) (lf 105565330604086)) (node (lf 11216124826914795126800) (lf 8855378520966094717072) (lf 1859763) (lf 11216124826914795126800))) (node (node (lf 10134610055) (lf 8389107765) (lf 68725987057749) (lf 3326217)) (node (lf 118207768879239) (lf 1026937276964839556) (lf 55531914428452) (lf 3285391)) (node (lf 1908901) (lf 15906611405) (lf 13503584177088541343790) (lf 131954281152576)) (node (lf 3557187603) (lf 981902380739747986) (lf 17114833147) (lf 3557187603))) (node (node (lf 84122371432581) (lf 69823216705591) (lf 139103053717709) (lf 3260711)) (node (lf 1270064576834265106) (lf 118210990497927) (lf 9076870068535266394278) (lf 98966247473176)) (node (lf 7315234853) (lf 14966972615) (lf 1974385) (lf 131955757547606)) (node (lf 12685058227) (lf 52232641372183) (lf 1153060609606910140) (lf 12685058227))) (node (node (lf 7674638247921714299016) (lf 35738356260897) (lf 140202833862875) (lf 3326271)) (node (lf 53330676293657) (lf 43985364615176) (lf 68727060930661) (lf 1736788)) (node (lf 11879702695) (lf 62127843385361) (lf 9445818463007429755056) (lf 11879702695)) (node (lf 1499289) (lf 119311441764553) (lf 140203773386943) (lf 1499289))))) (node (node (node (node (lf 155653) (lf 105565331554456) (lf 123709622493385) (lf 9445881518900173848766)) (node (lf 3422740499) (lf 12953575585) (lf 140202699579599) (lf 3342661)) (node (lf 123708011454609) (lf 7969930299079227113608) (lf 62129722466349) (lf 1966192)) (node (lf 16040583343) (lf 132505178595529) (lf 811059) (lf 16040583343))) (node (node (lf 13221798021) (lf 4094124085) (lf 14832853147) (lf 3187075)) (node (lf 1237015) (lf 117111747322053) (lf 1859683) (lf 3277151)) (node (lf 1324114368627269638) (lf 7315529805) (lf 1135037413527748780) (lf 125356540198966)) (node (lf 132504104607919) (lf 5704933395) (lf 17114783927) (lf 132504104607919))) (node (node (lf 7305658333200028598407) (lf 139101174472877) (lf 68725718556749) (lf 3293463)) (node (lf 963853893275631750) (lf 47833655336967) (lf 1044961022799544484) (lf 3342715)) (node (lf 163831125229612) (lf 7449747535) (lf 140203907735759) (lf 126457259802696)) (node (lf 12550840499) (lf 6174711876) (lf 16846119099) (lf 12550840499))) (node (node (lf 13490135177) (lf 140200686117051) (lf 53332690034775) (lf 3244331)) (node (lf 32987496529932) (lf 963883583378350214) (lf 132506789404901) (lf 117657945423896)) (node (lf 15906349229) (lf 8781650092566125265038) (lf 62129789829168) (lf 138553498501216)) (node (lf 34638307680295) (lf 122610110881991) (lf 69827243663423) (lf 34638307680295)))) (node (node (node (lf 1204357) (lf 8254906427) (lf 1008925627905638552) (lf 141304359002305)) (node (lf 10403094675) (lf 46734412161093) (lf 53332622934096) (lf 3342663)) (node (lf 55528894275589) (lf 8560262142083443753096) (lf 13429788191944442740780) (lf 105565196386356)) (node (lf 35737416622097) (lf 132505178579145) (lf 2023651) (lf 35737416622097))) (node (node (lf 4764803079) (lf 4362575925) (lf 53332555817045) (lf 3260675)) (node (lf 47830433718279) (lf 117111478853765) (lf 15436906723) (lf 3195235)) (node (lf 15503515783) (lf 7315628109) (lf 62129856897071) (lf 139650191573046)) (node (lf 106114751766673) (lf 12470404365078758055954) (lf 2056315) (lf 106114751766673))) (node (node (lf 13745036271621) (lf 1135012671898681516) (lf 105181121531399715726983244) (lf 3195173)) (node (lf 2147688470) (lf 12027664488512367419398) (lf 56631493189671) (lf 105562780467216)) (node (lf 12483674284) (lf 7449862223) (lf 140203773452463) (lf 123159530176596)) (node (lf 837769598330101906) (lf 990910679573217476) (lf 68727664902236) (lf 837769598330101906))) (node (node (lf 112161729912964) (lf 140200551833775) (lf 69825498701903) (lf 3178801)) (node (lf 2214797329) (lf 1646665) (lf 16175145191) (lf 131951596797976)) (node (lf 7449485359) (lf 62128917192783) (lf 132507192107217) (lf 139653278580836)) (node (lf 30239925518358) (lf 9076798002144061571270) (lf 69827176546366) (lf 30239925518358)))) (node (node (node (lf 2483101701) (lf 16845873339) (lf 6376104027) (lf 141304224686305)) (node (lf 12013723795) (lf 46734143692805) (lf 123710025212065) (lf 3293515)) (node (lf 15369281669) (lf 181425459019852) (lf 139104396091597) (lf 126455917625396)) (node (lf 62126769446957) (lf 123709085524113) (lf 2056403) (lf 62126769446957))) (node (node (lf 10134560903) (lf 8389140541) (lf 6241869909) (lf 3350935)) (node (lf 10256632912558071889926) (lf 125908377182341) (lf 59930162274341) (lf 3342701)) (node (lf 1368201) (lf 15906513101) (lf 69826438291535) (lf 123158187999296)) (node (lf 1466419) (lf 14698602707) (lf 8523833435) (lf 1466419))) (node (node (lf 9731907719) (lf 35738356211759) (lf 123709890928845) (lf 3162407)) (node (lf 88520954929301) (lf 127007486189767) (lf 56631426072614) (lf 126453501706256)) (node (lf 7315267629) (lf 14966989007) (lf 1080995317645164718) (lf 123159664394326)) (node (lf 4026966066) (lf 990910679573102740) (lf 141304224522429) (lf 4026966066))) (node (node (lf 44531361882121) (lf 1144019871287656622) (lf 12913288357932669026382) (lf 3211583)) (node (lf 6510092321) (lf 43985364631620) (lf 15638241481) (lf 1490998)) (node (lf 4228243471) (lf 62128917192781) (lf 9445818464107210014896) (lf 138554572243056)) (node (lf 12282405017) (lf 9076798002144061472918) (lf 141304358887647) (lf 12282405017)))) (node (node (node (lf 13221568645) (lf 1548349) (lf 8255168603) (lf 1157564759124213952)) (node (lf 117108257235077) (lf 55531042021381) (lf 9445746397716005191840) (lf 3277139)) (node (lf 30239724199943) (lf 14631420108) (lf 139104127590573) (lf 109963377180726)) (node (lf 12953460911) (lf 8855446076609906966672) (lf 1728691) (lf 12953460911))) (node (node (lf 13355835527) (lf 8389107757) (lf 6510321749) (lf 3244301)) (node (lf 118209782161559) (lf 1630279) (lf 130307497681061) (lf 3342703)) (node (lf 1908873) (lf 15906480269) (lf 13503584176538181550126) (lf 138551351017536)) (node (lf 3959873587) (lf 1744981) (lf 16980599003) (lf 3959873587))) (node (node (lf 9731907717) (lf 69823216672815) (lf 1008927827197329612) (lf 3309863)) (node (lf 12483518610) (lf 127007083520135) (lf 8781695141208057757862) (lf 100065759117336)) (node (lf 7315365933) (lf 16040714439) (lf 62129856946257) (lf 138552827412566)) (node (lf 12685058213) (lf 51682885648454) (lf 1153060609606779068) (lf 12685058213))) (node (node (lf 7674638256168252850316) (lf 35738289143856) (lf 123710025162959) (lf 3350935)) (node (lf 53330676293649) (lf 114912455614661) (lf 62129722662989) (lf 1753174)) (node (lf 12819243183) (lf 62128917192721) (lf 1007715) (lf 12819243183)) (node (lf 1581237) (lf 119311441764505) (lf 9445881521099734106334) (lf 1581237))))) (node (node (node (node (lf 155655) (lf 4228358203) (lf 123709622493337) (lf 9408965512754617893054)) (node (lf 5570224147) (lf 12953559201) (lf 1144036915530088654) (lf 3162439)) (node (lf 105563922038928) (lf 8560226109437932765320) (lf 68726792429645) (lf 2064508)) (node (lf 16040452239) (lf 132506252353743) (lf 679987) (lf 16040452239))) (node (node (lf 1105927) (lf 68723570860085) (lf 16846151899) (lf 3195139)) (node (lf 30238247673875) (lf 125907840344261) (lf 6913040483) (lf 3293535)) (node (lf 12282355879) (lf 6241755205) (lf 1957999) (lf 126456051843126)) (node (lf 12953460909) (lf 6107619411) (lf 16577781975) (lf 12953460909))) (node (node (lf 1122313) (lf 139100905971885) (lf 6241820749) (lf 3326231)) (node (lf 1253401) (lf 56629748359175) (lf 1062975421309026468) (lf 83572547584016)) (node (lf 1433773) (lf 6375989319) (lf 140203907735727) (lf 131954818023496)) (node (lf 12148170899) (lf 121510599237843) (lf 2072701) (lf 12148170899))) (node (node (lf 5167521805) (lf 140200686117047) (lf 69825498701915) (lf 3260715)) (node (lf 50579682574348) (lf 1035941177416278150) (lf 128108608659657) (lf 123155503644696)) (node (lf 1433647) (lf 1712209) (lf 62129789599792) (lf 139653010145376)) (node (lf 34638307581975) (lf 122610110881943) (lf 69827243532351) (lf 34638307581975)))) (node (node (node (lf 1204359) (lf 4501284810151336230938) (lf 977398781112287384) (lf 141304358904033)) (node (lf 12013707411) (lf 55530505183301) (lf 53332622934048) (lf 3162443)) (node (lf 1315106069726666756) (lf 647245) (lf 139104396091621) (lf 109963242962996)) (node (lf 62126769446959) (lf 132506252353741) (lf 2023635) (lf 62126769446959))) (node (node (lf 2617434119) (lf 68723839311925) (lf 68725987057755) (lf 3293443)) (node (lf 47832447000599) (lf 125907571875973) (lf 1876069) (lf 3342691)) (node (lf 127005875364007) (lf 3984911095072614285324) (lf 69826572574799) (lf 109964048269376)) (node (lf 132504104607917) (lf 14430150867) (lf 8523849851) (lf 132504104607917))) (node (node (lf 40133852209157) (lf 1564735) (lf 123709890978005) (lf 3227941)) (node (lf 1677901832) (lf 12027736546106405347334) (lf 61029808136231) (lf 117657408552976)) (node (lf 1417261) (lf 7449731087) (lf 140203773255855) (lf 125358553464916)) (node (lf 1482805) (lf 990910679573217428) (lf 68727664902204) (lf 1482805))) (node (node (lf 113809185431687) (lf 864796144299327662) (lf 69825364451415) (lf 3211569)) (node (lf 4362346521) (lf 44535120453701) (lf 15638257865) (lf 138548666662936)) (node (lf 4228243495) (lf 62127843434513) (lf 141303419347153) (lf 131956831289446)) (node (lf 34088551759894) (lf 8191327264458147414166) (lf 69827176415294) (lf 34088551759894)))) (node (node (node (lf 4630585349) (lf 12819325083) (lf 6241869907) (lf 141304224686273)) (node (lf 12013756563) (lf 55530236715013) (lf 123710025113761) (lf 3342667)) (node (lf 125906229502117) (lf 1695949) (lf 139104396091565) (lf 131953475846196)) (node (lf 62126769446929) (lf 132505178546321) (lf 2056371) (lf 62126769446929))) (node (node (lf 11208302727) (lf 4094074925) (lf 8389369947) (lf 3178761)) (node (lf 10256777044238822162438) (lf 954875284611965060) (lf 59380406698052) (lf 3211631)) (node (lf 11879620745) (lf 14832738501) (lf 69826438291503) (lf 125357211287616)) (node (lf 3691421747) (lf 14430134419) (lf 8523833403) (lf 3691421747))) (node (node (lf 110511187370119) (lf 69823350956087) (lf 139103322218709) (lf 3211559)) (node (lf 10805780631) (lf 113812943986823) (lf 60480052314150) (lf 138548129792016)) (node (lf 4094009381) (lf 16040730831) (lf 1144046262788145326) (lf 125358687682646)) (node (lf 3557179428) (lf 1761367) (lf 139104127525053) (lf 3557179428))) (node (node (lf 44533509398537) (lf 1581121) (lf 12913288357382577635406) (lf 3277119)) (node (lf 35736342700049) (lf 40136872591368) (lf 16175145161) (lf 1572928)) (node (lf 7449600047) (lf 53331750395921) (lf 9445818464107209818288) (lf 139654083887216)) (node (lf 1581239) (lf 9076798001593970114710) (lf 141304358756543) (lf 1581239)))) (node (node (node (lf 13221601413) (lf 35738222026805) (lf 6376087579) (lf 1157564758318907584)) (node (lf 117110136316053) (lf 11953868503918762827780) (lf 9445746397716005126304) (lf 3342675)) (node (lf 56628540203047) (lf 1679437) (lf 130307497500845) (lf 116560447045686)) (node (lf 11879702673) (lf 1728595) (lf 1126035161941164210) (lf 11879702673))) (node (node (lf 11208417415) (lf 139101174472891) (lf 68725987057741) (lf 3293453)) (node (lf 118209782145171) (lf 47834058006599) (lf 130307766132933) (lf 3252619)) (node (lf 1044931881714614408) (lf 1695823) (lf 140203907735783) (lf 139650862661696)) (node (lf 3691405331) (lf 50583239802948) (lf 16980598971) (lf 3691405331))) (node (node (lf 110511187370117) (lf 11732417495893935570990) (lf 1135030266232520908) (lf 3326247)) (node (lf 6241624091) (lf 127008023109831) (lf 9076843046387410583718) (lf 105563317338136)) (node (lf 12685025453) (lf 13893165199) (lf 62129856946225) (lf 139652339056726)) (node (lf 12148056213) (lf 51682885648406) (lf 1139548160517701820) (lf 12148056213))) (node (node (lf 7674638256168252833928) (lf 35738289143840) (lf 140202833862871) (lf 3178821)) (node (lf 106113677861009) (lf 119310502125765) (lf 62129722662957) (lf 1835104)) (node (lf 16040468655) (lf 101553310987325458780586000) (lf 1007699) (lf 16040468655)) (node (lf 12953493657) (lf 123709622509769) (lf 9445881521099734106302) (lf 12953493657))))) (node (node (node (node (lf 141838207991812) (lf 4094124083) (lf 119311307448473) (lf 141304359002353)) (node (lf 369322658980085779) (lf 9445602264933595480224) (lf 1843297) (lf 3211591)) (node (lf 1351717) (lf 8560262138234951729288) (lf 13429734148748914294828) (lf 2080894)) (node (lf 8781505959783715618958) (lf 123709085573265) (lf 67076786634802) (lf 8781505959783715618958))) (node (node (lf 1543577607) (lf 8389107771) (lf 9224371956933029675162) (lf 3227907)) (node (lf 47830433718291) (lf 112713432342661) (lf 194620404039779) (lf 3318163)) (node (lf 15503581351) (lf 7315497029) (lf 69826572574823) (lf 131953610063926)) (node (lf 11879686289) (lf 5839151123) (lf 16577781943) (lf 11879686289))) (node (node (lf 13745036271623) (lf 864795044787683500) (lf 8389369941) (lf 3244315)) (node (lf 18143619768329) (lf 56630687948871) (lf 1062977070777794724) (lf 1179664)) (node (lf 1532077) (lf 7449731143) (lf 132507191861423) (lf 138551887888456)) (node (lf 12550856883) (lf 119311307530389) (lf 68727731888189) (lf 12550856883))) (node (node (lf 9887797121270329483268) (lf 140200686117039) (lf 53332690001999) (lf 3309867)) (node (lf 50581561622540) (lf 1035945575462789254) (lf 15638257893) (lf 125354526933016)) (node (lf 3288719399) (lf 53331750412361) (lf 62129655382064) (lf 126459138850916)) (node (lf 34088551858214) (lf 118211661586583) (lf 69826438225983) (lf 34088551858214)))) (node (node (node (lf 9798992004) (lf 12819341499) (lf 1008925627771322520) (lf 141304358904001)) (node (lf 14161191059) (lf 42336097181701) (lf 53332622835744) (lf 3195211)) (node (lf 15369347237) (lf 745549) (lf 132507057823949) (lf 117659824472116)) (node (lf 62125695688721) (lf 123709085556881) (lf 2023603) (lf 62125695688721))) (node (node (lf 4764917767) (lf 4362575917) (lf 6510321755) (lf 3318163)) (node (lf 47832446984211) (lf 125908377247941) (lf 59930162520101) (lf 3178861)) (node (lf 127005875298439) (lf 14027432133) (lf 69826572574767) (lf 116561118134336)) (node (lf 16174817457) (lf 14698586323) (lf 8389615707) (lf 16174817457))) (node (node (lf 40133852274697) (lf 35738356244535) (lf 139103322218715) (lf 3309861)) (node (lf 17593863946248) (lf 12027736550504854511622) (lf 60480052543558) (lf 123154966773776)) (node (lf 3288703013) (lf 4058707078566841466894) (lf 1144046262788341966) (lf 126458065109076)) (node (lf 33538661834789) (lf 972894631594852500) (lf 68727664771132) (lf 33538661834789))) (node (node (lf 113261375774854) (lf 1144019871287689398) (lf 69825364418639) (lf 3244337)) (node (lf 6509830169) (lf 40136939708425) (lf 132506789388489) (lf 139648178307096)) (node (lf 3154436111) (lf 53331750395977) (lf 132507057660081) (lf 138553901154406)) (node (lf 9076653868811560468630) (lf 9076798002144061571222) (lf 69826371108926) (lf 9076653868811560468630)))) (node (node (node (lf 4630814725) (lf 12550824091) (lf 8255152219) (lf 141304224555201)) (node (lf 117108257235091) (lf 55531042086981) (lf 9445746397716005191888) (lf 3211601)) (node (lf 125906229436549) (lf 1794253) (lf 132507057627309) (lf 139650057355316)) (node (lf 11215908654132681342992) (lf 132506252353681) (lf 1859795) (lf 11215908654132681342992))) (node (node (lf 13355786375) (lf 68723570810925) (lf 53332555767885) (lf 3211529)) (node (lf 118207768879251) (lf 1026932878649892996) (lf 59380406698020) (lf 3244399)) (node (lf 1351817) (lf 15906480325) (lf 13503521126143398363182) (lf 126456722931776)) (node (lf 3959857203) (lf 14698569875) (lf 13946306041455445753914) (lf 3959857203))) (node (node (lf 13490004103) (lf 69823350956079) (lf 139103322218701) (lf 3227943)) (node (lf 10805780629) (lf 127008023060679) (lf 9076870068535266394310) (lf 1245208)) (node (lf 3020201997) (lf 14027448463) (lf 1144045712428351662) (lf 126458199326806)) (node (lf 4026966052) (lf 52232641470535) (lf 1153060609606910172) (lf 4026966052))) (node (node (lf 6493974569610265067656) (lf 35738356260913) (lf 123710025195735) (lf 3309887)) (node (lf 53328528744465) (lf 43985364631560) (lf 1941613) (lf 1638472)) (node (lf 4058562945784431820814) (lf 62128917192777) (lf 9445818464106941382832) (lf 139654889193596)) (node (lf 12953510041) (lf 123709622509781) (lf 140204578824383) (lf 12953510041)))) (node (node (node (lf 11074183301) (lf 4362575931) (lf 14967087323) (lf 1157563658807279808)) (node (lf 117110136283269) (lf 11953940561512800755716) (lf 9445746397715736690848) (lf 3342685)) (node (lf 56628540137479) (lf 5436448837) (lf 1080994217999302828) (lf 117659958689846)) (node (lf 16174686383) (lf 5839167571) (lf 17114783975) (lf 16174686383))) (node (node (lf 13355901063) (lf 139100906021045) (lf 6510321741) (lf 3227927)) (node (lf 118209782145159) (lf 56630151028807) (lf 1062977070778040516) (lf 3187075)) (node (lf 385069) (lf 5436465223) (lf 132507192058063) (lf 117661166649416)) (node (lf 11289668611578937106450) (lf 6174711890) (lf 17114816731) (lf 11289668611578937106450))) (node (node (lf 13490004101) (lf 11732696719620923932718) (lf 1135028616763703500) (lf 3162411)) (node (lf 4093911053) (lf 118211393151111) (lf 9076870068535266164902) (lf 109961363914776)) (node (lf 15906250925) (lf 16040845519) (lf 62129856716849) (lf 126458870415456)) (node (lf 846776247694688404) (lf 47834259308566) (lf 1153060608667254972) (lf 846776247694688404))) (node (node (lf 1204243) (lf 35738289045536) (lf 140202833862863) (lf 3227973)) (node (lf 123705863905425) (lf 128107132035271) (lf 68727060930637) (lf 1867876)) (node (lf 16040452263) (lf 101553901283135817486237712) (lf 1007667) (lf 16040452263)) (node (lf 1482905) (lf 123709622509721) (lf 9445881521099733975230) (lf 1482905))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc6a3bcc2c107b5 0x16b42f6477b8902 0x1dfe1cf83dc8efb 0x1e062e5857d0779) (w 0x1e0e13182670295 0x12823c2c57d0bd9 0x6d40e947878c22 0x168424183ea8f13)) (q (w 0x1e3616083e08f17 0x188c3c7c6490219 0x32a3c8c0070c42 0x149c2f54793815a) (w 0x1ac03680788f2b 0x164c2fd406d8636 0x8415b47978b1a 0x175c1e583cd0a1a))) (q (q (w 0x36a3ccc3af0b76 0x15fc0f4479b8116 0x1e7e2c283dc8f3b 0x1e862eb85930799) (w 0x175a3d1c1b503d1 0xe7c1df47a58b72 0x1ea62d083ee8f4f 0x77a3d5c5ad0b9d)) (q (w 0x16341f94137826e 0x11ec16883ed87da 0x1eb615583ce87e7 0x8ac0e947af813e) (w 0x19623d9c5850f63 0x129426746598d72 0x16e430585da8f6b 0x1ee604e83cc8f6f)))) (q (q (q (w 0x1a3a3ddc50d0f49 0x40437e47bd8d82 0x1f062dc85da8f7f 0x126a3e1c2410f6d) (w 0x9142ed47c58c22 0x1d4a3e3c6090b72 0x1cfa3e4c7410802 0x1f263e483ff0812)) (q (w 0x1cd2021c2d90085 0x12fa3e5c72d09e6 0x7e438c47cd89e6 0x7d436e47cf8402) (w 0xfc23e8c7cf0db6 0x16b42f447d385ae 0x1f5e0da81d48fab 0xf6c3ecc57d0bd1))) (q (q (w 0x1f7621d83c28fb7 0x1f7e0ff81fb0db9 0x17aa3f0c2a30795 0x16e42ec47e38b5a) (w 0x1f9e12a85ec8fcb 0x52a3e0c6090f81 0x4c3eb41a5834a 0x5cc0b781e68fd3)) (q (w 0x5ce1c884a082df 0x15fc0db85e904c1 0x1fb628685de8fd7 0x1c2a317c62f0c85) (w 0x1a4a321c1ff0402 0x50c18986670d4e 0x1fc62a2814a8fdf 0xd261a4834d0fb5))))) (q (q (q (q (w 0x176a1a6c2d9001d 0x18cc33447db8482 0xeb41e646698286 0x1fd61cf83c08fe7) (w 0x18fa3fbc5830971 0x7e4384463f8d7a 0xcbc18447f983fe 0x18cc32247fb860e)) (q (w 0x1ff628985de8c8b 0x52a3ffc25504fd 0x404398480184d2 0x129425c48038ea6) (w 0x201e2d985ec900b 0x125a404c5bb084d 0x16141e0480b88ae 0x199e3338142901b))) (q (q (w 0x155a407c5270bdd 0x149c267455786b6 0x2dc0074811894a 0x173a40ac0b91027) (w 0x167240bc4410472 0x11418548198842 0x9540f3481b86ca 0x207e15484c2903b)) (q (w 0x74a2e1c5c30b39 0x1ef435a48218b0a 0x1f9a411c5370626 0x209e40e88258afe) (w 0x189a414c5b90bf5 0x1c331882b8d7a 0x130c0b08520905b 0x9140a54161897e)))) (q (q (q (w 0x20ac348482f847e 0x173a415c313000e 0x6d40e848318466 0x20d635e86909067) (w 0xf6a41bc57b096d 0x146425f483988d2 0x20f60da81e69077 0x12d2318c6330c61)) (q (w 0x20fe1de86338b02 0xf6a420c1c70b39 0x16b42e54843873e 0x211e12a883c908b) (w 0x1672424c5810781 0x10ec1df484b8b76 0x1cd4148872c909b 0x1c8c27c8726909f))) (q (q (w 0x214e1bb849090a3 0x21562bb815f0ae1 0xa0242bc5c10295 0x2b41f04859845a) (w 0x217628085cc90b7 0x123a42fc55d0b99 0xd94248486186f6 0x18a4313800690c7)) (q (w 0x7542c283be8c4f 0x170e1d985c28c53 0x1aea432c22d0b9d 0x28c06548678cd2) (w 0x1c8c148871a90d3 0x21b619385ca90d7 0x50a437c1270295 0x15fc0e9482d905a)))))) (q (q (q (q (q (w 0x2196432822d10e3 0x50a439c37705e5 0x160c0f346638cc6 0x21de2bd84b490eb) (w 0xc4a43cc0e901a1 0x15f42e746918d22 0x21f614882f290f7 0x130243fc04501a1)) (q (w 0x2540e5451d8a3a 0x220628d84c0812b 0x1a441c57f0bd9 0x1232310c6230c42) (w 0x3bc24646238876 0x221e05480ce910b 0x17f2444c1c70431 0x58c123488b8b72))) (q (q (w 0x223e02680d0911b 0x130a448c1b503d5 0x16141ef48938566 0x225e27c85ca912b) (w 0x74c44cc57f0b9d 0x227621d87a69137 0xfba44fc23903a5 0x8dc2e648a1875a)) (q (w 0x1ef435048a38a02 0x11d623a87bd8626 0x92a452c3770e05 0xf3a124c249028e) (w 0x111c3d3424b875a 0x15dc1998572914f 0xf7c2c084ce9153 0x22b61bc82f69157)))) (q (q (q (w 0xefa457c5270bd1 0x51c13848b1888e 0x152c0a54271828a 0x22d623d83ea9167) (w 0x22de1d9847707d5 0x16a405e83b507e1 0x213e42783c09173 0x125a45dc4a509a1)) (q (w 0xd6c2aa48bd88be 0x14cc29a87ee917f 0x230e2c084d29183 0x133a462c4a909b1) (w 0xe2425048c78af6 0x127a465c4571193 0x1732466c38508f6 0xde417c48cf89f2))) (q (q (w 0x129416084d291a3 0x230e46183de91a7 0x228246ac4290f55 0x14342ec48d787ee) (w 0x236e16083de91b3 0xf3a46ec03709b9 0x149c3ea48df813a 0x238e1d688de91c3)) (q (w 0xfb2318c631000d 0x11f41f648e588ee 0x23a61bc856691cf 0xc22400c26b1001) (w 0x11f43d448eb85b6 0x23be293856291db 0x17f2478c4a509a5 0x11541e648f390ae))))) (q (q (q (q (w 0x90c11e814a91eb 0x23e625484d691ef 0x215a47dc2330e51 0x23f630185ff0a8a) (w 0x19fa47fc2330edd 0x20d614f8313106a 0x13162eb85910989 0x180630085890c05)) (q (w 0x180e3a382910ed1 0x2521f9c3fd07e5 0xfec4714095842e 0xd262378348842f) (w 0x1a3f5c1b50fd5 0x1894003462d8c5a 0x1e31580068c4b 0x50a315c65f0285))) (q (q (w 0x19940a1465f8cc2 0x6fe33881be8287 0xc4a330c68d0625 0x1a4c18946658d1e) (w 0xc4e34a83128ce3 0xeaa346c69b0755 0x1ab425343ab8d3a 0x129e35584a68d1f)) (q (w 0x194a2dbc6c30b6d 0x1afc34246538d7e 0x18ae35f862a8d0b 0x192a330c6bf0cc1) (w 0x1b04312464b8d82 0x197e360865e8c4b 0x129a332c6c10cc9 0x1af432644a78d82)))) (q (q (q (w 0x195e35e86568c9b 0x1a33fc6bd0cfd 0x1ae40a140078d72 0x18f6353863c8287) (w 0x1a22340c6a70d01 0x1a9c35246898d4e 0x18b6353862c8d27 0x19e2338c6a70ce1)) (q (w 0x19ec32846798cf6 0x197633d865c8ca3 0x1e6231cc67b0c71 0x24036467b862e) (w 0x1a562c181d480db 0x3a34dc47f0635 0xf341e983b10556 0x6dc416469d88aa))) (q (q (w 0xaa418546a58372 0xa02353c39109de 0x169c26e46ab8456 0x15c235cc1290d5b) (w 0x1a6a35ec50f071a 0x58c2ed469b88f2 0x3a360c51f0d7f 0xc22361c0970136)) (q (w 0x238e1c8879989ea 0x240638682c10e25 0x20a42ff818304d9 0xb0c31349038b72) (w 0x24161ee83e1074e 0x175a483c19504fd 0xe1424b46c18d82 0x1b02485c47f1213))))))) (q (q (q (q (q (q (w 0x1e942dc83cb066e 0x3e4429490d88aa 0x244610d8280921f 0x244e1d183a11055) (w 0x74a48ac37705f1 0x16e42ff4917901a 0x6ac0d0814a9233 0x246e05286268343)) (q (w 0xc4a403c465100d 0x15821b5c36b06e6 0x164c1f8491d89f6 0x1c32080b4923f) (w 0x197c33982609243 0x19c4358850a84c3 0x249605280ca9247 0x294493c1bd03d1))) (q (q (w 0x10ae21583bc9253 0x2462495c4650919 0x994383492d8b42 0xce428f492f8de6) (w 0x24ce2c281e89263 0xefa49ac0f90de9 0x16f42ed49378852 0x24ae217892a9273)) (q (w 0xc0a49dc09f001d 0x176a49ec31b05aa 0xb443c5493f8672 0x250e22c87e09283) (w 0x24624a2c57f03cd 0x13dc2b049478c16 0x19e42da825c9293 0x25362a4831a9297)))) (q (q (q (w 0xfba48dc0a91235 0x13e425a494f90d2 0x254e21c849092a3 0x50c33a49558e0a) (w 0xa1a0a1c20504be 0x16c42e74957849a 0x256e2d0860492b3 0x25760b4816b0bd5)) (q (w 0x257e0b4816b0bdd 0x15d24b0c60b0fc9 0x1a5a4b1c5eb0a4a 0x14543c149658cca) (w 0xdfe4b2837e92cf 0x142633086af0a11 0x5a40b3894512b9 0x2596315866a928b))) (q (q (w 0x25a62d282d707d5 0x1a0a4b5c2d10635 0xfba4b6c29d0c62 0x20a24b7c3ad07f2) (w 0x14f441449718c0e 0x2fc05e800e92e7 0x25de0a885d092eb 0x161a4acc22112b1)) (q (w 0xbc26944af895e 0x5ac0b388ba92f3 0x25f625284b692f7 0x19ba4bcc02d12f1) (w 0x14f42bb466f8c4e 0x260625284b492ff 0x17aa4c1c3670d21 0x16d42f6498584ba))))) (q (q (q (q (w 0x12d24c4c251130f 0xb5c26b498b8656 0x263e2528978931b 0x9f24c8c3950609) (w 0x87c13e49938436 0x123c1a185e8932b 0x21dc2e6499788d6 0x25de0a989769333)) (q (w 0x17fc302853d0c3d 0xeb41fc87d29337 0xaec23083ec8fa7 0x267e2da85ea933b) (w 0xf3c4d0c33508b9 0x26962a188289347 0x269e12285150fc9 0x26a618f83230f01))) (q (q (w 0x1ac633886b10a0d 0x173a4d5c4390919 0x95c13f49ad8b5e 0x26c62c88604935f) (w 0x16a416c80bf07e1 0x269c40085fe817f 0xef24d3c5b90c0e 0x20940f449b38742)) (q (w 0x183c3c188fc904b 0x68c3c188f2936b 0xbd20d1c60f035a 0xeb44b448f3852a) (w 0xb5c184496987f2 0xf3c19a82b6936f 0x110424649b9879a 0x11ac23286709377)))) (q (q (q (w 0x11ac2328690937b 0x10ae1d0842a937f 0xfd21bac3750921 0x13724e0c0a30576) (w 0x20fa4e1c3f50b2e 0x12d24e2c43909f2 0xeb43d749c7863e 0x24ee04c893a9393)) (q (w 0xc02412c2551049 0xf3a00dc3090036 0x60c2a949cb8132 0x24b64968829139b) (w 0x3a4e7c0330605 0x11643d249d1876a 0xcf418d49d38a26 0xbcc1a2848e93ab))) (q (q (w 0x141425a49d786ce 0xc416549d9851a 0x94c08e81e68597 0x277608f81ea93b7) (w 0x199c331862d1236 0xd0c19f84ce93bf 0x278e35a853893c3 0xfaa0c8c1910501)) (q (w 0x8b42e649e58902 0x27a61ad82e493cf 0x114c4f5c44d0635 0x190405949ed8796) (w 0x95413e4007800e 0x19061c0849e8167 0x9be137814904e5 0x3a139c35905d1)))))) (q (q (q (q (q (w 0x168c44549ef80aa 0x27ce28685d693e3 0x26624fac2910785 0x68a4fbc29109f2) (w 0x23720d1c59f0a7a 0x182c44548dd806a 0x27ee1bb848e93f3 0xfbc4fec35905c9)) (q (w 0x14a415f84ce93ff 0x280e23086229403 0x2816310867d053d 0x1302503c51b0bb9) (w 0x122a504c511022a 0x12a42604a0b86ee 0x283e1d683f0941b 0x18c2284c1590a11))) (q (q (w 0xd3a508c0a70156 0x14b415e83498692 0x284e3268690869f 0xf2a50ac3ad0795) (w 0x234250bc4030552 0x11542ef48d1809e 0x286e1c885789433 0xa02456c04f1159)) (q (w 0x127a4bbc23112ee 0xefa50ec3fd0722 0xf7a50fc4130832 0x12a42ce4a21815a) (w 0xf2c01083cc9447 0x289e0778490944b 0x32a514c0ef0195 0x217c2f54a2b81f2)))) (q (q (q (w 0x28b620287b890bf 0x28be1c883fd092d 0x1524518c2d309ad 0x14f42fd4a338b3e) (w 0xe0424c4a358b3e 0x16944c64a3788f6 0x28ee1c2831a9473 0x150c51ec47f0c01)) (q (w 0x29060da87b0947f 0x1762521c2a9079d 0x291628d85b90486 0x131a523c4a9103d) (w 0xe1c24f4a498552 0xfbc1ac83f09497 0x293e07c848c949b 0x29461e68335079d))) (q (q (w 0x1e2a4d1c9a30799 0x16b43f34a5385ba 0xfac01f83ee94ab 0x296619b851e94af) (w 0x1e2216fc2df07d9 0x14342604a5b845a 0x143428982b694bb 0x17ec4e685fe94bf)) (q (w 0xeb41fc8942939b 0x218607b886094c3 0x77a531c11903d9 0xb6c18341398272) (w 0x16242c98a5694cb 0x185c080849a94cf 0x29ae076827c94d3 0x15e2536c5270fc5))))) (q (q (q (q (w 0x5ec2ba4a6f835e 0xb7e05c82de94e3 0x130a539c3b11485 0x11dc4044a758952) (w 0x29de30b87da9013 0x109a53cc25504f5 0x180253dc4790b7e 0x175a53ec35306aa)) (q (w 0xcbc19983cb0b26 0x2a0602e830294ff 0x7a242ec23110b9 0x2a160da8a8384aa) (w 0x295a543c1630a41 0x8b40e84a898766 0x34440d84909517 0x13bc15483009037))) (q (q (w 0x15ca546c2d10706 0x150c2bb4a8f8a8e 0x2a4e17283ea9523 0x1fce04e83fb0fe5) (w 0xfba50ac2a91429 0x165c25f4a958766 0x2a661c8830a952f 0x29ca54dc22b04f9)) (q (w 0x184c3f64a73812e 0x2a7e2d481ee953b 0x16e428686070bad 0x2a8e0b885389543) (w 0x1e92552c4550795 0x2282553c4550c12 0x11fc4d248a18b52 0x2aa6116827c934b)))) (q (q (q (w 0xc0400d83370571 0x2ab63cf81ea9557 0xfb41f782e113a1 0x5f42aa49d18b4a) (w 0x66e0cd81a4955f 0xc2c1ad803705d1 0x167c26b41a58602 0x1f4e2d287d29563)) (q (w 0x1fba420c5a71081 0x482559c25904b6 0x2ad626784d302e2 0x1b5a55bc4a90d71) (w 0xecc4044ab981f2 0xe2418d4809889e 0x20044f84abb8702 0x2b43cf81e893e3))) (q (q (w 0x58c107814a957b 0x74a55fc5db0bae 0xecc4f246a58d4a 0x16b440b49e58b42) (w 0x6e400b8006902f 0x2b060e981d7036a 0x2b0e05d83ff07d9 0x1f8255bc4e7156d)) (q (w 0x5642e84ac588a6 0x6141b08552958f 0x8dc56381d0830b 0x7ac01883de958f) (w 0xfe44e44ac98162 0x2b2e07989ba9393 0x32a561c47d1585 0x4b44624acd81da)))))))) (q (q (q (q (q (q (q (w 0x1f663ec83dc825b 0x290a462c4550fe5 0x222a567c3ad07f2 0x2632568c53d0b3e) (w 0xc9c179498d8952 0x2b5619b82b495a7 0x34256bc0a307e9 0x14942b04ad981d6)) (q (w 0x2b7615483d095b7 0x2b7e09582db09b9 0x23da0b9c40902e5 0xd4c2504ae18a8a) (w 0x2b8e2d9858686a7 0x1282527c469149d 0x4b2572c3910806 0xd94247412d8b4e))) (q (q (w 0x3e41404ae788c2 0x8e01182b495d3 0x2bae289838d0af1 0x2bb61d683f711e9) (w 0x2b42522c60b1489 0xfe450a4ad18c0e 0x29ce2038a72942b 0x242a353c4030d4d)) (q (w 0xcc453f490b8c1a 0x28de1fe8a3694ff 0x19ea546c3f91519 0x100c34e467b88a2) (w 0x2436304890c8d3b 0x24b24d3c5a3134d 0x11bc1a7492d8b42 0x266e2cf899a869f)))) (q (q (q (w 0x136e26d858b09bd 0xd3a26fc4431351 0xcec28f434f86d2 0x26a608581d48677) (w 0x177a577c6091051 0xcd40114af1866e 0xe9c05383de95e7 0x199a57bc2c115eb)) (q (w 0x6dc2f4862d0a5e 0x12cc0ea857f0372 0x19bc0cc4af989fa 0x81410381e695f7) (w 0x5a443a84d0840f 0xb04267487582d6 0x33257fc4a515fb 0x9142ef4b01815a))) (q (q (w 0x115c18d4b038a2a 0x125a583c44f160b 0xefa584c3910806 0xa40904b0b8b02) (w 0x2c3e05383dc961b 0x20aa28fc3330a3d 0xf6c0538b11858e 0x1a842394b138efe)) (q (w 0x13ec25a4b158cca 0xf3258bc581051a 0xbf649d83d105fa 0xf4258cc0ad1559) (w 0x11a43834b1b856e 0x27ec3814b1d8df6 0x20de41b88ce963f 0x1382590c0f10d8d))))) (q (q (q (q (w 0x126a459c59f1166 0x10e4245435386a6 0x59c0b885649647 0x2c9e1fb8aa4964b) (w 0x642346c4190d19 0x1041f6419181ea 0xdc1f64b29807a 0xb5c45b4b2b8066)) (q (w 0x11b42f448b78b4a 0x1e742f54b2d8b66 0x1a2e34582cc8f3b 0x2cbe236846f0fdd) (w 0xc6a598c1b703a5 0x175a1c7c38f070e 0xf42599c6c10a36 0xc842464b358b2e))) (q (q (w 0x196c0914b37891e 0x291c3ab4b398c5a 0x2632523c73f0eaa 0x196c090498d89ca) (w 0x139c26c4b3b8c5a 0x18d259ec4a90252 0x48231ac0510c42 0x159259fc6630cae)) (q (w 0xcd45784b4186ee 0x2b8657089f8866b 0x2e45948b2b0085 0x228605d88a08087) (w 0x1640d0806900ed 0x17a41a085608343 0xa441e04af18a5a 0x5140a482469653)))) (q (q (q (w 0x2d1608481d09687 0x2d1e23384630d21 0x18125a4c4471135 0xa2c4154b4b9002) (w 0x26c20383d2969b 0x2b40f44b4f8556 0x169c59e4b51836a 0x2d56234877c96a7)) (q (w 0x1fba5abc03705c5 0x8943c44b598a02 0x2d7620987ee96b7 0x17f25afc1030941) (w 0xaec26d4b618b3e 0x1a2e318868a96c7 0x2d960f585851441 0x3a4fcc59f13f1))) (q (q (w 0x20aa5b3c0210116 0x9345b04b698682 0x2dae44181e696c3 0x2db605689331441) (w 0x2892593c3ad164d 0x2d125b7c455075a 0x2dc659f8b458452 0x2dce12680a303dd)) (q (w 0x230e16480b11185 0x198a5bac0f904fd 0x10c42e54b778c9a 0x219c29c4b798b5e) (w 0x2df629587ee96f7 0x27ea5bfc5ad0b99 0x9545364b8188d2 0x2ad4316865a9707)))))) (q (q (q (q (q (w 0x2e1e08381d6970b 0x2e2627e84fb0fdd 0xb925c5c39d077d 0x246c3314b8d8076) (w 0x216e234885a971f 0x17a25c8c43913e9 0x245a5c9c46b0a66 0x11b44154b958522)) (q (w 0x2e6621889b2972f 0x6e44904b9b8522 0xa344c58490973b 0x1243374b9f86de) (w 0x267a337c199009a 0x2b43bf4ba184a2 0x16bc20985ca9747 0x2e9e10d85de974b))) (q (q (w 0x25425d4c1510fdd 0x9ea5d5c4a50522 0x54c2b04bad8326 0x2aa25d8c565175f) (w 0x10dc2484aa981f2 0xac0148b64886f 0x197c32a4b65815a 0x6460c880509767)) (q (w 0x13fc2e583210ac1 0x2ece5d98122976b 0x2ede12b82510ccd 0x2ee629388c70f29) (w 0x13425ddc3470625 0x149c4578bbd8af6 0x2f060798490977f 0x230a1bac43d06e9)))) (q (q (q (w 0x5d426848c3823e 0x56c2b34bc382da 0x1ec42c2884c978b 0xd2c1a08564978f) (w 0x2f2e07a89069793 0xf7a5e6c6091231 0x2f3e50886310592 0x1f525e8c4170b0d)) (q (w 0x3d40284bd3868e 0xc141c8840a97ab 0x169c4b9440b860e 0x2f5e07680d092e7) (w 0x1424d6c4311359 0xc4c31c8bd981d6 0xc94148829b16ca 0xf043c98b01143e))) (q (q (w 0xe7c5108345077e 0x17325edc0ad0efe 0x62414345b18b62 0x2b6e56d8600850f) (w 0x2f7600a82ef1409 0xd1400a82ef1069 0x342177c3df019a 0x287c1774835802a)) (q (w 0xefc1e083250efe 0x13340f64bdf873e 0x3840eb4be18f3a 0x6fe31681be97c7) (w 0x284450282bd0625 0x75a5f2c0ab014e 0x2eea5f3c2290212 0x2edc2f685ef082e))))) (q (q (q (q (w 0x2f9c5088bbb8c5a 0x2ac05383250536 0x32c0158bd497d3 0x18e450883df019a) (w 0x32c0158bd897ab 0x18e450883df019a 0xefc192846f0626 0xf04148829b143e)) (q (w 0xe441804bd9873e 0x11e418d4beb89d2 0x16c611085b097db 0x2fbe14982bd1055) (w 0x2eea5f8c1fd0de1 0x3fc3634bbb8c62 0xcfc1a3856097e7 0xd1c2d9831297eb))) (q (q (w 0x261a5fbc5ef0bda 0x8142f6498784b2 0x1eec3934bf98b6a 0x7ba3ddc72b10d6) (w 0xcac2854bfb8b46 0x143427784c697fb 0xf041928a0497ff 0x8242db4a05877e)) (q (w 0x15fc2e54209882e 0x168c4008918882f 0x27cc2eb87270a36 0x2e1c2624c018b72) (w 0x131628687ed0436 0x2e1e14582c317dd 0x1c025f7c5bb0635 0x25ce30386f312e6)))) (q (q (q (w 0x300e30986150e65 0x30162d18265128d 0x1bd430586170ec9 0x21e0578086980f) (w 0x30262d182650bfd 0x3022605c6810c9d 0x1c5c384870b0b72 0x30362c884be9813)) (q (w 0x303e39086130e4d 0x1c5c385860b1811 0x304627184be9813 0x1cf2493c0af124d) (w 0xc6a0fec6ef03fa 0x7f438b4c13889e 0x30462548c1083fb 0x161a60ac7c30de1))) (q (q (w 0x1efc36b41e383c6 0x305e12986668f7f 0x1bf260cc57f0b99 0x6d45644c1b913a) (w 0x18c27a8a989593 0x43c28884c6983b 0x200447e4c1f89e2 0x7ec37848fd8b46)) (q (w 0x163c0e189029843 0x30960f886f29847 0x174255ac9791569 0x15fc0e84c27845a) (w 0xd1451086d69853 0x139c53a4c2b873e 0x30b6265812294eb 0x30be10e82290ccd))))))) (q (q (q (q (q (q (w 0x30c6204806311c5 0x3072619c5190635 0x14943004c1d8812 0x13dc55f8ada986b) (w 0x12742eb8b4306ca 0x2b6e30485b90f82 0x2c524b9c9730e05 0x104c37984451856)) (q (w 0x2d0e0ff889d0f4e 0x2d0a615c22104f9 0x52a5a1c6f103e2 0x2f7a61bc19f0352) (w 0x1bd25edcbdb015a 0x1bcc3828c39980a 0x30f60c586aa9877 0x38c0ab86a500ce))) (q (q (w 0x189c31d864701b2 0x3b459881d7002e 0x2ac0538c3b0456 0xf0458a834507be) (w 0x104c230839f0dae 0x111c5a18c1b090e 0x1cda071c7a7088a 0x9ac55f4157956e)) (q (w 0x18242d185ff04d7 0x118439d87190b72 0x4043d384470852 0x25ca31dc0e31836) (w 0x2464267824d120e 0x168c30483450696 0x1bcc3828b1517e6 0x160c074848708c2)))) (q (q (q (w 0x306c209863b0f62 0x11142238b4301c6 0x1f3c071463b8f4e 0x102456d87ba920f) (w 0x9d439486090936 0x18ec48383c103f2 0x11841cf80e3088e 0x2d0c0e687a70852)) (q (w 0x30b42c340e39836 0x161c258810c8c77 0x18c431085b70c92 0x88c06e8235010e) (w 0x1f5c0e983c1002e 0x38c56481b5088e 0x1e9c209839f1686 0x7ec38c40878e0e))) (q (q (w 0x7d438540dd83e2 0x1cda06ec0dd0e12 0x1f2c276829b1626 0x1b5a071c72d073e) (w 0x8242c345b79746 0x74c4d486310962 0x222a104c3c103aa 0x3094378470b8a96)) (q (w 0x1f2e04385b70f77 0x241e1c884f50aed 0x2e1a3fcc7f90f95 0x30744b9c6f70866) (w 0x13cc28f4adb8512 0x18c20483070606 0xf041448adb12e6 0x16e430487c70bae))))) (q (q (q (q (w 0x2bc1ed82bb0e0a 0xe7c37e87f90efe 0x21c44e87cb114e 0xf0228fc7a70852) (w 0x1f1e219839f170e 0x1bd228fc51f0de1 0x1fe637987cb83ea 0x14244ec0870b6e)) (q (w 0x2f9c31b8667187a 0x5c5ee86250c5a 0x3b40db81d701a2 0x29c3d8822b0f8e) (w 0xefc1e083250dae 0x1dfc1cf83db005e 0x1f1e043851f113a 0x5c0aa82090f21))) (q (q (w 0x1f5c0e983bf0782 0x6d4564877f015e 0x21c1cf88a70f9e 0x2b02104c7c70a3e) (w 0xbc062889d8456 0x1bca453c39f0782 0x229c1ed497383f2 0xe7c3e380870efe)) (q (w 0x21e383851f0412 0x826129818d04fd 0x48a28fc1950d55 0x1e4c37947c782da) (w 0x13d40d28906914f 0x96c31d41a5835e 0x18ee0f481eb0bca 0x1b6256dc1fb0de9)))) (q (q (q (w 0x190c06e8adb17b6 0x190e14983c081bb 0xf02589c2931699 0x195433286250532) (w 0xd1c26681710246 0x2bc2f78b6b0b66 0xf6c01782550fce 0xa66043877f073e)) (q (w 0xbbc1cf829b17a9 0xd1e1488bde85df 0x1e9c19282ef0625 0x21c237846d0782) (w 0x53c14042ef873e 0xf041a382ee8fcf 0xbbe06e839f0dae 0xc4c5ea80ed1069))) (q (q (w 0x1e9c1e08b13064a 0xbbc36b80a70156 0x11bc23680dd073e 0x14bc2f542ef810e) (w 0x20d62bd8794868f 0x1b6a177c1ff05dd 0x1a3c5714b4383e2 0xa445c38a11037e)) (q (w 0x2d0c3fa80a70526 0xf6c01789890582 0x374177877f073e 0x1b5a0dfc1ff010e) (w 0x2f5a571c01517ae 0x1c31b822f0322 0xf6c01786251776 0x7fc5714191873e)))))) (q (q (q (q (q (w 0x6fc3d383250322 0x21c06e82ef0efe 0x29c36b41918fea 0xbbc0ff877f0322) (w 0x1bc406e82ef0532 0x17ac2ae827a81bb 0x8b42e688a3176e 0xe1424e41918b5a)) (q (w 0x184c39d41bf8c26 0x14bc2b142998c32 0x5c5f180d085df 0x2f645ef8a11002a) (w 0x11b4192831301ba 0x1fd436b808708de 0x18de3d389730abb 0x27cc278850d1819))) (q (q (w 0x10cc5f2889c95c7 0xa44149802f064a 0x18dc3bf839f07b6 0x9e40eb4b4381ba) (w 0x2f7450280d1002e 0xc941cf8be9014e 0x1ec444e8883005e 0x3740438b43005e)) (q (w 0x18dc3bf839f07b6 0x7d40ab884e8f63 0xf6c15d82eb0582 0x2fd43454157873e) (w 0x2adc39a829b15f2 0x21c36e80a70e6e 0xf6c01782bb01ba 0x1b2a345c77f073e)))) (q (q (q (w 0x11403080d101d6 0x1ce439680e30816 0xa241ea83bb0dba 0x7d41cf83db0576) (w 0x38e1cf83db005e 0x22bc189816d1295 0x1a2c40782c7177e 0xf6c3fa8325010e)) (q (w 0x972205c637073e 0x102a345c65f0ce6 0x55c21980e303ea 0xc9431b877f0f62) (w 0x1e9c37981f90fea 0x55e0aa810c81c7 0x17942c38b290d1d 0xb0431d81e90cba))) (q (q (w 0x102e0da839f07b2 0xc4c219c32105e5 0x190c05786311626 0xe7c564840b07be) (w 0x11bc23680dd01c6 0x132c166440b810e 0x196c2f286890b0e 0xf6431d81eb03d2)) (q (w 0x5c41542cd88de 0x2bc1e081d5064a 0x11bc20582cd07be 0xe7c56481b508da) (w 0xb3607180dd010e 0x189c331825b17ed 0x2fe400b81550c62 0xf041928ac103aa))))) (q (q (q (q (w 0xb34421877f015e 0xe7c56481b5018a 0x21e07180dd010e 0x38c043855d0b6d) (w 0x1362043c39f077e 0x2ac31640af917e 0x38e087888081bb 0x27ca166c54109b1)) (q (w 0x149c463439f8c26 0x157643b88968817 0xc5c1998485092d 0x121636085d7062a) (w 0x2b522dbc95d05dd 0x8626184c10042 0x252231bc4ff16b1 0x2c9459c463b8a4a))) (q (q (w 0x159c1a185628c87 0x15242cf8aee8eff 0x143c15284c68f4f 0x1fd60c682ee8f63) (w 0x2ac421c0490199 0x21de29284da909f 0xb8a440c2c11021 0x5c48b42e38a92)) (q (w 0x25262c584c2913b 0x252e22184310fdd 0x50a258c4b10781 0x1282502c1eb02da) (w 0xe2c2bc4ac1871a 0x286e5558a1a9593 0x20b256ac2c91621 0xaec43b4af9823e)))) (q (q (q (w 0x2c462bd85ec90ef 0x6760d3819d0295 0x2eda5a1cb770219 0x93c60b4b4d8c5a) (w 0x2dae1c6831a96b3 0x4c0eb4b77870a 0x2ac16488aa970f 0x2eee0c98b3e9747)) (q (w 0x1e0a0cdc5bd0335 0x2f562ff8a45948a 0x16e42fe835f1231 0x2f5e10d81d69233) (w 0x20025eccbef0d81 0x15ca5edcad10a2a 0x68c29e8ad112ce 0xab408b84c28347))) (q (q (w 0x2f762a589f892cf 0x13725efc54b09b1 0x1e0c5ee40af815e 0x22ba5eec8f70486) (w 0x2b43794be38af6 0x2fa607480ca97cb 0x1e224abc0e912ad 0x2f7a0abc7d702ae)) (q (w 0x2f7e2cf814b10de 0x28c241dc2a51075 0x144c18d4a318a7e 0x2fd62a3857097df) (w 0x283243bc11910ed 0x154c4454a0d89c6 0x2fde19189228aa7 0x154a5fcc3330d81))))))))) (q (q (q (q (q (q (q (q (w 0x83c12345539232 0x305e48c8bec981b 0x30ba5fccbf90bad 0x152c0964c1b831a) (w 0x2df62948b7c825b 0x263245bc3fd116d 0xfec450498d8b4a 0x2dbe1fb8b6e9143)) (q (w 0x26923d8c4ef0f61 0x184c57549a58c12 0x10e200804295d7 0x2d2a518c4e91461) (w 0x16944e14b4b8b46 0x68e30781a29387 0x21d20e0c1c11845 0x3f40d04875823a))) (q (q (w 0x2d2611c8b488343 0xf0a60ec35109ad 0x2fdc2b24c2381c2 0x30b612a8b5097ef) (w 0x3d461dc04f01a1 0x16ec2278484987b 0x16242ca81ee890b 0x30fe0ad85628b2b)) (q (w 0x14ea49fc93f0fc9 0x11fc320453b90ce 0x33c022830490cf 0x154c107826c9883) (w 0x310e13c88708aa7 0x3a518ca310635 0x218c2bc4c4585b6 0x52a431c2810312)))) (q (q (q (w 0x1e4a49cc82f1272 0x8740e94c4781da 0x312e0dc81d49893 0x2f9c0eb810b0d49) (w 0x313e2dd86c0989b 0x314622884590635 0x15da3dbcbdd0f6d 0x7c1e94c538a82)) (q (w 0x1be262ac2b31126 0x1afc3d24c57810e 0x181c3b246bf8b72 0x306c13f4c598c26) (w 0x316e5db8c1b84fa 0x207a62ec7c10e0d 0x159a62fc4a909ca 0x52a630c159029e))) (q (q (w 0x2dcc13e4c6382f6 0x74c0d980ed159a 0x64c5db4b738456 0x319e0948b7298cb) (w 0x44c4494c698b4e 0x31a43784c6b8952 0x3e45c04c698dea 0x31b66178c4c9703)) (q (w 0x95c626c2791899 0x32c05380dc98df 0x3760e989a904f2 0x31c610f822f0ccd) (w 0x319613e8c650501 0x13ec14683710659 0x88c11a8666865b 0x26a414a87f698e7))))) (q (q (q (q (w 0x7d463447f78216 0x31d600a84b898d3 0x316c632813f185d 0x62e0c58b7498b7) (w 0x31a636b8c690de5 0x31de40081c703dd 0x1e742928b6316d9 0x298e0568a63015a)) (q (w 0x2d940aa82051765 0x7ac580878902da 0x2b40da87d716a2 0x21de43b87d89603) (w 0x2825b1c85b155a 0x115450b83d30762 0x1bc25b2c2a90806 0x31a663484c91602))) (q (q (w 0x1f9e11487e703ad 0x2d8e23480ad16c5 0xc6a634cc690dad 0x3e413e42af855e) (w 0x31ee191856298f3 0xf7263ec211048d 0x260a63fc46d074a 0x260e59b848f1256)) (q (w 0x2232640c1f918d1 0x7bc2ed85d7038e 0x29a437a45958b2a 0x2904379488d88c2) (w 0x321652087269907 0x3a4381851f17e5 0x2fce6408c828a3f 0x31a4640c2010de9)))) (q (q (q (w 0xc6a5f9c6f117e6 0x2daa641c32f06aa 0x5cc25083530cf6 0x5ce309840508aa) (w 0xaa42778a971485 0xebc1e54a978a1a 0x30d44554c8788a2 0x7845f28a289913)) (q (w 0x1e22646c6d71917 0x86c0e94c8f8436 0x324e12086f09923 0x2b8264ac03700d9) (w 0x1c62121c2430f06 0x51c1364ae18456 0x2340e54c97828a 0x20e21e8c59d07a2))) (q (q (w 0x164446c48398b0a 0x2b8c2dd82ae9933 0x4040b94ae393e6 0x213e42786a49937) (w 0x32a64ec4791469 0x255e0568b5112ae 0x38c61b8a8f0295 0x13c428685910b7a)) (q (w 0x2a3e64885da8b7b 0x213a133c2671479 0x1fde0eb81090fee 0x1e8633d8bef0f41) (w 0x91c1d7821114f5 0x274c3e086bf0636 0x2c6a427c70708aa 0x29ec06d800b0132)))))) (q (q (q (q (q (w 0x5244e9831b075e 0x2c6e22a8b031272 0x1154202809d0f41 0x2fbe0f8872a8f43) (w 0x1e8437780ed0f26 0x1c1a3d0cb1b0e7a 0x67c3d089070a8a 0x1e8622a8b031272)) (q (w 0x1afc23f8c0d0c01 0x1c1c22a87c10a86 0xd8c64a82e69637 0x18040df81050302) (w 0xe1418c831508fe 0x60658189390a8e 0x28445e784191209 0x1ad435d86b70cca))) (q (q (w 0x1ed414a828d0a72 0x129416084b515ee 0x1dac3a486ef0ee2 0x15dc27b84eb0302) (w 0x5940cf85470aea 0xcf42ac83d51272 0x2c6c0ff8b03070a 0x6c4082418188aa)) (q (w 0xd7c1ac89071862 0x11540c08ae51612 0x6fe2de8ae28303 0x1e1a146c4071285) (w 0x29a214ac4050202 0x146422a840517da 0x28b463e42e7954e 0x11543e083af14f6)))) (q (q (q (w 0x121453f831a8a73 0x115420281010942 0x10140808352890b 0x23dc2a682668a8f) (w 0x3032133c4550f82 0xd5453e8797145a 0x153623f8405092e 0x115414a82e717f1)) (q (w 0x1e2438a42958b72 0x28041d2882a85cf 0x232a2dec8db15ee 0x16f4386840317d2) (w 0x25f446184b5002e 0x1c443db8713094a 0x13dc05682e70f12 0xc743e187c10436))) (q (q (w 0x2a9c2dc84550d82 0x1a0c3fb829c85cf 0x6e408584b5179e 0x75c37f85830b0a) (w 0x7d4392808703a6 0x13dc3db88f702ca 0xc743e0821b154e 0xb9c2dc84550d82)) (q (w 0xb9c0fa87090dae 0xb9e36b84550f86 0x1e0c38989011911 0x1afc05687890f6e) (w 0x160c57e431d8f86 0x1c9430081d30a4a 0x302438d87b70f06 0x1afc2f08275063a))))) (q (q (q (q (w 0x285c36b8c050f86 0xb9c61983af08f2 0x2a9c3e0821b052a 0x7ec38b431d88aa) (w 0x22ac1268c348b7b 0x125a35ac0ad16da 0x153418d46b78702 0x22405045398a72)) (q (w 0x11542a384848a9b 0x1c4623f87a6890b 0xf82389cb031271 0x1ad605686b508c2) (w 0x2dc20fbc1f70de5 0x3bc374476b8b0a 0x1e9e21f84908f0f 0x9444ca47c386de))) (q (q (w 0x3c607886c48fef 0x203c457820b04b9 0x22bc2be87788417 0xaa420383ca8d8b) (w 0x48432c86749057 0xb240b680ad0416 0x204445d880f0fb2 0x64c5ac420b8a4e)) (q (w 0x1e9a33ac28104fa 0x27437847a786e6 0x14a416387b4813b 0x118c217848c91ef) (w 0xaec1ec8c409203 0x241e3c28778920b 0x1e224a1c1070fad 0x10bc1b5497d81c2)))) (q (q (q (w 0x1bca217c48f091a 0x7fc378499583ea 0x29ee5208c80945b 0x19c433a820918e1) (w 0x29ee53d8a2c94fb 0x1bc230ac61514dd 0xc2a537c1ff1482 0xaa4203806309e6)) (q (w 0x1c9c0f8871494ff 0x19940b889e295c7 0x19d2469caff11a6 0x86c43149e398e2) (w 0xa82431c8d90852 0x2b9617b82f3002a 0x20ea57fcc390de5 0x1e9c53e483b8b2e))) (q (q (w 0x29ee53d89729613 0x323235ac2c10d69 0x29ec36b4b1b94f6 0x13cc154830497db) (w 0x16041eb84ce9813 0x2fb43e588a687af 0x30c658d86f2914f 0x2b5261ac7b30ef1)) (q (w 0x2404068837f0096 0x42c63a437f858e 0x29c1bf490181a2 0x123c59b8c350196) (w 0x19e43f5437f97da 0x157c0c68c7903a6 0x123c355822b085e 0x2fb43d983db06fe))))))) (q (q (q (q (q (q (w 0x31a438088a70de2 0x1a5455a437f94f6 0x3441ec8a110026 0x2d1c18986570196) (w 0x1e9c231c46308ce 0x118458d8afe88cf 0x157e1bf83d5163a 0xdfc58d843f08c5)) (q (w 0x4c57d446397da 0x5a40dc80ab00ea 0x74c06580d10fce 0x1aac1158c7903ae) (w 0x2fb42af84630922 0x2c6c5f6837f08ce 0x29ec63487010de2 0xdfe279881e80eb))) (q (q (w 0x3bc03a81f11861 0x321c18d407597da 0xaa4622830688c7 0x31ac203806314e6) (w 0x14344318aa088cf 0xcbc25f455f8b72 0x20ec14646798666 0x321c18383510636)) (q (w 0xaa4203806314fe 0x1c4c0cf8c52851b 0x162c09881ee8d2b 0x2f5c2ee46ab8b32) (w 0x22c05047b38b22 0x6e405587908117 0x74c06587e703ae 0x2e1c06847eb8456)))) (q (q (q (w 0x1fae11587eb1077 0x31a2431c1070f65 0x119e62f84670222 0x1bf2453cc9b0de9) (w 0xe745524a1180ea 0x118417987790512 0x1014250849b06ca 0x2ad616084550202)) (q (w 0x1f0435f85190a71 0x1b1256ac455154e 0x2f2c1be488d911a 0x19c43328bb70d2e) (w 0x158c2b284fd09f6 0xc2c01b830089fb 0x2b5656a86dc8d2f 0x229e50888a70dad))) (q (q (w 0x185c2a382950909 0x28441ea86f508aa 0x255a14ac6d7114e 0x2654242c1b51922) (w 0x300c14a8c21035e 0x2a3a453c6f500ea 0x185c22a84850336 0x2204393419b836a)) (q (w 0x66c38381f50e36 0x1c3444087148337 0x185c17385bd03f6 0x185c173819b018a) (w 0x66e37f80c51422 0x78e3ce85e503c5 0x7ee465835317b1 0x31430b82e70e0d))))) (q (q (q (q (w 0x82c1ec881085cf 0x3a417387030196 0x185c201845503f6 0xa5450886ff0336) (w 0x236a0cdc6f5114e 0x7fc38b41fb9266 0xa56537819a8417 0xb9e2bd83d9099d)) (q (w 0x121630981810f41 0x1b5a14ac2950dad 0x23ba14ac29512e6 0xb2459f8b890326) (w 0x204447b88bb165a 0x16f612b82510a4e 0x2b412a8be116d9 0xb242bf8b708bcb))) (q (q (w 0x94445d87b50bd2 0x263c3b5471584ae 0x1c5e26683e107b6 0x1ed41648be7167d) (w 0x95c12885e71176 0x1e860768a9a8ed7 0x9d40c08485109d 0x6060cd8a110c26)) (q (w 0x1e7c1d38b451699 0x18b4636448587ba 0x134c1648485014e 0x12942f287150e2e) (w 0x2402242c25704a2 0x1dac242800118de 0x12163d084a50bca 0x2f9238ac04d11e5)))) (q (q (q (w 0x12143dd471783e2 0xa540cd81810bca 0xb2459d41818dfe 0x2c3a242c8bb0f6a) (w 0x313448043a7874e 0x3760dc80dc8ed7 0x196c06e876b0909 0x22ec3da82c90242)) (q (w 0x2e1206ec4a51786 0xa52242c2c115ee 0x1bca3b5c19b188e 0x1afc06e852513e2) (w 0x66c14a84550c12 0x1eec508876b0e0e 0x61403d40dd8ed6 0x3d437986c713e2))) (q (q (w 0x9ec13e818901d2 0x1afc5fc821b0676 0x16e455386090f82 0x374623870708aa) (w 0x6040cd82951422 0x16f4381407b8dfe 0x25ec5dd40dd8bca 0x22ec4cf82c909fa)) (q (w 0x23dc4088881165a 0x1d406e87030a4e 0x3b43f540dd8bca 0x1ec06e86fe830b) (w 0x1ee0cd82950302 0x37622a81bf073d 0xc720c0cc590dfa 0x66e56a818984ce)))))) (q (q (q (q (q (w 0x1cf40dfc2010ddd 0x301c0c08a110336 0x13cc146418180ea 0x115464787c084cf) (w 0x1f043048538852b 0x2a9c28d851908aa 0x168c60b85fe8593 0x182428c82c90db6)) (q (w 0x1b6a18ec5b9154e 0x146c14a831d1002 0x1c1c13a8aa70592 0x60603d81811422) (w 0x79645581e509a9 0x300c06e42958a4e 0xb0414a8702863b 0x1ec18e82670dee))) (q (q (w 0x28440c086d700ea 0xcee30b8ab4852b 0x1d1214ac2950fa1 0x1bda19dc7390676) (w 0x149c2f5857b15fa 0x1ec18e82670676 0x284414a86d700ea 0x184c06e42958302)) (q (w 0xbcc147862c81bb 0x12641b28c2f165e 0x276c160890708c2 0x95449388c3036a) (w 0xb9c407431d8452 0xc743a285270f2a 0x6d428f81d31892 0x1592173c255150a)))) (q (q (q (w 0x126459f83650326 0x22ac26a8461005a 0x94439385270d8a 0x10140fc82c104ae) (w 0x2b840e9431d8dee 0x9c00381f90106 0x54552839d11b6 0xd9417b82f30512)) (q (w 0xb0448384610932 0xc7437b840508aa 0x115413a82e70a3e 0xa540c08267080a) (w 0x1e03d8a1101ba 0x64c332850311dd 0x20e0908b3f0caa 0xd3c45584d5005a))) (q (q (w 0x9442938b2d0582 0x1c36b418184ae 0xa5641a8afc800f 0x1d4603819b03f9) (w 0x80439c419b81ba 0x2234100872c83fb 0x1154003819b03fa 0x99c508840501ba)) (q (w 0x149c14a419b80f6 0xa5612a870303fb 0x7f2173c1ff0e19 0xb9c14a8ae30302) (w 0x66c13a82c90416 0x284406e800704ce 0x165c1bf400780f6 0x1c36b4181942e))))) (q (q (q (q (w 0x3740c486f4800f 0x1c1c03a8c070313 0x179c455419b9422 0xb040568b510f1a) (w 0xdc402682f683fb 0x48432a86650c4a 0x13542bd85eb02da 0xd3c5d18b2d15fa)) (q (w 0x66c0fe87030a4e 0x284406e82c115ee 0x2d9408981808243 0x1d460381890e92) (w 0x6260e68455018a 0x78a0cdc0dd0e05 0x7943ec84cb07ae 0x2d440f5819b0a4e))) (q (q (w 0x4840c480ad036a 0xf82090c7f91422 0x2b45b688ab0bce 0x48461086f48313) (w 0x60608881808243 0x48603d8121000d 0x182460085190d35 0x66e22a8775154e)) (q (w 0x2c320f1c1b71891 0xdc435182f70cb2 0xe942698b1508e6 0xb043c688db0b02) (w 0xa3c02682f483fb 0x6345fb87f48417 0x12b40c2413f827e 0x99e12b8082830b)))) (q (q (q (w 0x1c090818500f5 0x1a841058624830b 0xe941a58473162a 0x230c51088ab07c2) (w 0x82e57b82c1015a 0x22ac295852903f9 0x66c37887170582 0x284406e80750416)) (q (w 0x66e08886f080eb 0x1d437881810ded 0x20a03aca1108aa 0xf6409f8bbf1312) (w 0x20e2938b2d058e 0x1e54237825104cd 0x1354267857b17c6 0x2e8c5968acd0106))) (q (q (w 0x1d42f287030a4e 0x37425685c5030a 0x1c090807b1422 0x95453140078e02) (w 0x1ee5f9800680eb 0x165c2c684ed15bd 0x376447862c8107 0x1ea090c1490e25)) (q (w 0xe4434a413f95b6 0x4f20a4c4ed0c26 0xe1426d8b5703b6 0x1c4c34a8c370a82) (w 0x48443784eb0bb6 0x60630984551606 0x16242c882cd1271 0x48443784eb0302)))))))) (q (q (q (q (q (q (q (w 0xf5430984551606 0x48603d8a11000e 0x60603d81ff0dad 0x3b42a58b6104f9) (w 0x1c1c2dc8609105e 0x11540038c5d0436 0x60409f807b1422 0x1aec0c98536830b)) (q (w 0x195432e8a790cbe 0x5c409c81230436 0x11bc01881b30376 0x2db40f681e90f3a) (w 0x61403a8255104a 0x1ec00384c9015a 0x1c2a03ac181027e 0x7c4395859f0c12))) (q (q (w 0x9345354139905e 0x4e610d8139030b 0x4e609c87c117dd 0x2ac0fec0a701b9) (w 0x1c9c0768acd18ca 0x1d461241ff8e36 0x7f4638407580f6 0x7fc01280ed159a)) (q (w 0x95c0f8871b001e 0x1c6c06e8666804b 0x29c117818d03e2 0x1fdc13e827f0156) (w 0x9438180ed159a 0x26404f8c470272 0x1c090818100ea 0x4fc03d8a1108aa)))) (q (q (q (w 0x23d4041869c804b 0x77409e40758806 0xe044868aaf014f 0x15c041830909b6) (w 0x3c0a482db0256 0x115403a8099013e 0x1ec012840309da 0x119a03aca11000e)) (q (w 0x1c03a802509ca 0x964b28198800f 0xfaa03ac2911389 0x136a03dc47d07fa) (w 0xfaa041c9c30bf2 0x23e204fc3ad07ee 0x6c00741218a7e 0x4fe1ce83f48273))) (q (q (w 0x279a0a4c821077d 0x1a9c3a3418189ee 0x7763b187510ed2 0x27841a0858107b5) (w 0x7fe2c5816083fb 0x36a128c6091259 0x176c048c0910422 0xc6433d839884cf)) (q (w 0x285c5fc428f862e 0x113c2dd828f0722 0x24442ed428f875e 0x130c0ed8246852b) (w 0x176c5fc8b330422 0xfb42c582fb05fe 0xecc404826707de 0x125c1c885bb062e))))) (q (q (q (q (w 0x65414a41db889e 0x16ec13a81db0eb2 0xe44043849b01d2 0x200a123c44f092e) (w 0x126c2438a6903b6 0x21c37d4295889e 0x1bcc3eb86f08593 0xbfc5fc84c3020e)) (q (w 0xfb42c585a905f6 0x41413387db07de 0x125c1c983910936 0xb241d9880905b7) (w 0x21c2dd8247052a 0xb6c3664247889e 0xa5624b8393010e 0x202414a8a6903b5))) (q (q (w 0xe4c12386cd0766 0x21c22784970b76 0xfb400682e483b7 0x176c108809101b6) (w 0x91e11589168123 0x2442d282671529 0x76c16488090123 0x76e22785bb0632)) (q (w 0x113c2dd83190121 0xa3c37c40919012 0x125c24d80ff04cf 0x1e6a07fc1db089e) (w 0x23d43878427047e 0x113c2dd8007075e 0x113c2dd85db0df2 0x109a048c1db0122)))) (q (q (q (w 0xebc47a8a250116 0x3fc04881cd0df2 0x22e0ed844f0b76 0x22c0ed839304cd) (w 0xbda045c44f092e 0x1bea048c0cf1382 0x2e72067c00707ee 0x74c013804d036a)) (q (w 0x1be207fc0cb01a2 0x9c06841db800e 0x99e07a86c6847f 0x1040f7428f8dea) (w 0xb6e04381da852b 0x1ada173c2d107d5 0x11406442fb88f6 0xd44199831a8193))) (q (q (w 0xc76148898085ff 0xcee2938bbd0bd5 0xb9a1bfc35b0ae9 0x18ca173c47b07fa) (w 0x86c2ef83c109ee 0x2e2a1cfc291122e 0xf6e17383d78852 0x10161fe847b0c81)) (q (w 0x292a233c5a115dd 0x239418d447388f6 0x132e23b808a8933 0x232c20284fd8636) (w 0x1ee2d0807a8a07 0x32c28dc7890db1 0x1c7448b87088a3f 0x86c22a81f50a3e)))))) (q (q (q (q (q (w 0xae425e85d90482 0x28c18183090512 0x11540748a671656 0xbec202847b07e6) (w 0x25ac0078abb0636 0x185c1fe84cb0402 0xc0c14283348483 0x185c46583890066)) (q (w 0x247a17dc2d907fa 0x14ae2eb851f8b12 0x86c068851b0db5 0x3a410081f50bb6) (w 0x11428f8a771196 0x115c29583370606 0xb641c483fd0c2e 0x906120800f05f6))) (q (q (w 0xbee1fe861709f9 0x17ba27ec0090181 0x2ac228dc46b0a5a 0x1e2228fc54905ba) (w 0x11f45e6452b8472 0x16e430e45378b42 0x294229cc5df0bba 0x13dc2e845418b36)) (q (w 0x9c00a89128b1b 0x32c06883c3077e 0x163c2cd83ea8b7b 0x1c7c043871c8b1f) (w 0x17e604387308bcb 0x142e33486b30a15 0x158230ec3731239 0x224061464196fa)))) (q (q (q (w 0xe9423687788187 0x15fc0c084c68cbb 0x8b40eb81d3020e 0x21c003874a8303) (w 0x1a56241877a8cf7 0x127a34ec50d1419 0xc9421946a387fe 0x1ade3de84708867)) (q (w 0x1e72233c47d08cd 0x10a42e846c584aa 0x27f41f846d987a6 0xeb42d480bb1142) (w 0x12cc36c470987f6 0xafc17946d98512 0x3cc059470b93c2 0x16e430388d88e1b))) (q (q (w 0x47c16284d48e1f 0xb161d183be823f 0xb92389c2e5013d 0x114c464471786a2) (w 0x1de643d83be8ed7 0x1a8e308847d0d45 0x267a3bdc965032d 0x13fc3c0479b84b2)) (q (w 0xb2c26747818516 0x171c0e942cb89a2 0x11f446b45c78afe 0x11dc226849a8f3b) (w 0xc6423b87128f7b 0x1f6e22387788e27 0x16b412a885f14f1 0x1fde01480cc8fd7))))) (q (q (q (q (w 0xf3a3c0c4430f01 0x16b444b481187ee 0x8dc0848c289043 0x8e444d48259146) (w 0x8ec2db87ee906b 0x89e2248435044e 0x295a270c12909c1 0x11dc52b45b788f6)) (q (w 0x1f1608087c4909f 0x22a1efc57d07bd 0x8ec2e6408b8c12 0x2d7a42fc6690c6e) (w 0xf3a1cbc619072e 0x89c467486f8136 0x13e42d6884515e2 0x1340248484844f))) (q (q (w 0xdbc21e8490890b 0x48616e812090f7 0x2a2a440c57f119d 0xd7c1f6488d836a) (w 0xb7445a435f86b6 0x5c45bd488f8b4a 0x225e25284d30f6a 0xc6a44dc4531581)) (q (w 0x229e466889b0f7a 0x22ae0ad81530501 0x1e8a443c049110d 0x12a435648b5849a) (w 0x22ee11c81d68d5b 0x1742461c3b11395 0x7a211dc23b0a02 0xc7c1504501940a)))) (q (q (q (w 0x233623b8a949193 0x21ba46cc2d717d5 0x2641e642ab8556 0x53c0eb486f8762) (w 0x23400748e582a2 0x18344bf48f3803e 0x10e426f849091ef 0x145e28b8ac889bf)) (q (w 0x23e618a831908b9 0x282103cb39040d 0x15344dc49018012 0x229e1fb88a6920f) (w 0x2341f784250b39 0x1694090408d8112 0x10962878c108243 0x24364f28a8905c9))) (q (q (w 0x244602680490c4d 0x24761d683fb07d5 0x28d248fc5a31369 0x1e5c3c549278c1e) (w 0x17aa3cbc35506a2 0x12944a8493384aa 0x25461bb8bc09273 0x176a4abc97913b9)) (q (w 0x28e42c985dd0ad2 0x291448c45698b2e 0x16845ea49198b42 0x182c48c49658c16) (w 0x13940bf84dc92f7 0x15542d282d70952 0x11f4128417f8a9e 0x17602e89ee84a3))))))) (q (q (q (q (q (q (w 0x25c2106c1bb0419 0x153e2a184830b42 0xb3a090c4e30241 0xb3e17982f90056) (w 0x2ca4b8c5a11369 0xb5460440b381f2 0x186444d498f80ae 0x240600689009137)) (q (w 0x26e61e58b67084d 0x260a4e0c15104fd 0x16fc4e64983937e 0x272e30389d2938b) (w 0x17fc55f81831051 0x277630389d38b72 0x7f23f8c7f11695 0x57463141fd867e))) (q (q (w 0xed4060415d841e 0x168423e83eb11ce 0x27863f480d0867f 0x77a1dbc3b71031) (w 0x45608a84c102c6 0x3a0b1cc570df5 0x45e00781171126 0x177240cc3b31095)) (q (w 0x8cc3bc484b88b2 0x21c3714779888e 0x8e439d48938dc2 0x17dc0f749f18456) (w 0x31dc0a545f78b3a 0x139c53a812d021e 0x281615789fd8b4e 0x71c260810f17bd)))) (q (q (q (w 0x169c4fe85f7066e 0xee45a984e70952 0x4bc170803f140a 0xf3a097c00f0636) (w 0x1fba1dcc3af1202 0x9f42e881690646 0x17de4bb89590502 0x1a72239c10308e5)) (q (w 0x1a762868c1115e6 0x23c64788aa30f69 0x7aa3cec5a10f39 0x1ada4fec1e90f8e) (w 0x1582502cbc906e2 0x54c2e64a118a16 0x2b4a2e6c23104f6 0x28e621988450646))) (q (q (w 0x29163be81750fa9 0x682045c4790115 0x100c56241a1828e 0x1a8e08086a29497) (w 0x23621d9c3b3109d 0xeb4408484f87fa 0x1e5e24187969023 0x2c22270c5a709c1)) (q (w 0x1fc00748d981e6 0x1096152842494d3 0x29be30685bf1939 0x164442b817909b1) (w 0x16b442f41798b3e 0xa9418d485f8626 0x29d64278121116e 0x29de2d784130b9d))))) (q (q (q (q (w 0x10da3a6c0870e99 0x2494318436f86de 0x10de068804d0092 0x252a2fcc5f90e5d) (w 0x11f452b46318442 0x184c50c4a798b42 0x4460888a0c9433 0x283604380070e9d)) (q (w 0x1d5a544c5a90e49 0xd145e94a0d941a 0xd0c1a087d4951f 0x5b40ba84d48687) (w 0xbdc46482f49547 0x2a963cb849e9193 0x3d607a81950ffd 0x285a0cac2b31021))) (q (q (w 0x1b52408c3af089a 0x183c4bf4a1781ee 0x6e55d801a92ff 0xefc1d083a31625) (w 0xed44764aaf8786 0x236205bc3ff016e 0x34402581990a36 0x31c4315862d0cd6)) (q (w 0x2943ff8807128a 0x28ac10f822f0152 0x2ce12a80f90166 0x2742117c2d50611) (w 0x22540f44815902a 0x23661b3848e912b 0x1acc189850716f1 0x2ac64558b7e93a3)))) (q (q (q (w 0x289a041c2d70105 0x2ad61bb8a278882 0x29bc30686bd0635 0x215c42046bd8a7a) (w 0x17dc24848418296 0x31422fbc4410466 0x135242bc9dd0a9e 0x172a0b5c16702d6)) (q (w 0x277621e848b0646 0x2afe1ca80611811 0x832560c2530c55 0x18da106c5b504b2) (w 0x3cc2fb4ac588ca 0x2ca415d813e8bef 0x2e6c4e8413f90fa 0x210e054884290fb))) (q (q (w 0xc644e249d1955e 0x6f60de89fc938b 0x15842b281530ef5 0xd761ae8b8c82a7) (w 0x13cc3e682ff060d 0x22c433831a85ff 0x22c18d477b9196 0x100c25083530666)) (q (w 0x15d2199c455154e 0x15d628985df02ba 0x6923e6c345099d 0x124c2ba41a58722) (w 0x1c4451a831b092a 0x16e45688a6f0a7a 0x15d6192886c892b 0x277a388c0070e09)))))) (q (q (q (q (q (w 0x16dc18d4867814a 0x138c50443b38766 0xfdc3de45b78952 0x167c2df85fe8f7b) (w 0x202e309880a90db 0x2c8a3a6c0070e99 0x102c4574a0986ee 0x22be512800e8817)) (q (w 0x5da553c4811389 0x5bc29a811d10ea 0x278448d4ac984b6 0x5de4a2817695a7) (w 0x19c433b8b5b04bd 0x15f41d282c713ba 0x4745a883dd07c2 0x97e0da80ad03d6))) (q (q (w 0x1e8c0f5816d15f1 0x120454a43dd836a 0xb5418046778b42 0xc7c0548b6885ab) (w 0x3441d183a1002a 0x1f7431180cb0922 0x188e077843b109a 0x227c11c84411131)) (q (w 0x226623e88fc8fbb 0xd8a291c3390a45 0x2dfa1b1c2d108f6 0x6b428b48fd8472) (w 0x145e08388ba835b 0xb4c5f547b18f62 0x22e4466896a85a7 0x2f62d483fd017a)))) (q (q (q (w 0x75a4eec4f711f9 0x8dc5bf8ad582b2 0x6600c800e95b7 0x1d4a56fc0070df5) (w 0x2d4066467b8cf6 0x1d363a6875495c7 0xc6a579c12d1081 0x15fc4f342b18562)) (q (w 0x11e623c886c95f3 0xf0257dc9bd18b5 0x1c8c435863310d6 0x2bfe11886688c67) (w 0x20da57ccaf903a5 0xb7426d483789f2 0x28c4fe453f8a7e 0x71404c81de9607))) (q (q (w 0x2c3e22085d0961b 0xf822aec4f90ab9 0xc22058c0b10586 0x136e18384db1906) (w 0x28f24e1c1191385 0x1b6441b4a3d8a92 0x23aa36cc4f91332 0x2b437d483791ba)) (q (w 0xcc01e84da91bb 0x136e2d986b6807b 0x23ae2a484831051 0x18da4ccc9290c4d) (w 0x31443db46378a5a 0xe3c58384a09637 0x22f21c7c10308e6 0x27342fd831506aa))))) (q (q (q (q (w 0xc845be4473938a 0x602190c5630ace 0x22040e944a18512 0xc6c55d822e9103) (w 0x22f61278ac0845f 0xf324e6c5a11389 0x2b062dd84511372 0xea62c383a90c4d)) (q (w 0x313a591c2af0795 0x13fc5724317862e 0x114418b4b3389f2 0x1e2c1ad8828862f) (w 0xf3a3c5c5a10906 0x1340664b378b26 0x1f7e3ef86f09673 0x2ed4237825b10bd))) (q (q (w 0x2cb43ea87e30f36 0x12c40ea485f8b5a 0x1592258c5830b02 0x2eda4afc52f12be) (w 0xe344054ab19562 0x17f2596c31b071b 0x24322fec54514e2 0x1bc218cc3190902)) (q (w 0x10b424641c5838a 0xf8457a8b96921b 0x25742b24a719472 0x8945984af58a5e) (w 0x189c0dc889e9677 0xbc457a8b3b0cc6 0x1242d688a314e2 0x3a41434a71869e)))) (q (q (q (w 0x6261608188850f 0x1f9a477c15911dd 0x53c6144b4581da 0x8a4455828113ce) (w 0x15d41b882f89157 0x1a8c30887968aeb 0x72e0e681ca968f 0x2820efc1df0de1)) (q (w 0x26437840a1839a 0x4de09b86f08133 0x1bc20f8c1f10de1 0x76437841f383e6) (w 0x70e0e186f083b3 0x922101c1cd0405 0x9143784249839a 0x1ee63dc86f0848b))) (q (q (w 0x1bc204ac1cd0129 0x85c37848df91be 0x20be41786f0842f 0x1bc24d3c9a70de1) (w 0x24ec37847af8f5e 0x231646286f09277 0x1bc24e4c9c90de1 0xbf437847f38fe6)) (q (w 0x7060e086f085fb 0xf424b3c9670de1 0x7342ca43d1839a 0x2d360e68c0c8b2b) (w 0x15325a8c1cd18d1 0x21bc378454d839a 0x230e46186f090df 0x1bc2483c1cd120d)))))))))) (q (q (q (q (q (q (w 0x4543784117822e 0xee60e683b8822b 0x1bc20e6c1cd1201 0x2c3437841118222) (w 0x16de2db86f09203 0x29aa053c0a70de1 0x9543ff894518e2 0x20344d446f181da)) (q (w 0x16140ea429b8536 0x54009880d8782 0x2d4e1ff8318961b 0x1df45adc34b0d6d) (w 0x75a5afc5ad0bd6 0x13c56c489d913a 0x15e419784c696c3 0x25745d44b658a1e))) (q (q (w 0x2bc42b18ba5040a 0x2ed43ea87e316fe 0x154c3f24b678b5a 0xc0c15c84bd1232) (w 0xcfc0048b2b045e 0xe0418a84cb08fa 0x16841fe825106b6 0x14dc23381830c12)) (q (w 0xcfe1fe89b6845f 0x287455d88b71399 0x2c8a25ec47d093e 0x290a2a9c3f7075a) (w 0xdc49d81170b2e 0x246646183010616 0x28ca4dbc22115fd 0x16941f5859709da)))) (q (q (q (w 0xfe44a049cd85ae 0xeb45254941875a 0xeb405f88ae943b 0x287405e40bf87fa) (w 0xeb43f040bf817e 0x22dc38047e187fa 0xff44478700915f 0x22bc18d4a1d875a)) (q (w 0x22be1d68a4b143a 0x1c124e7c9cf141d 0x26e418d4a1d8a56 0x1624512854d07e6) (w 0x26e63f083ad07fa 0x238a519c86f001d 0x292e1fe82d91656 0xff44e484611466))) (q (q (w 0x2bfe49c87769467 0x1c0c37f89390e09 0x1b125b4c2411647 0x1c1c37a87030a4e) (w 0xb641f680a316d2 0x1bcc23083fd001e 0xa24519800f14f2 0xff44e483cb10de)) (q (w 0x22bc05f8a15075a 0x235c04480c09467 0x118451981cd1372 0x25ac1f848d7817e) (w 0xff41d980c1119a 0xff41f984988767 0x238438243f185b2 0x1c0c37f8aff0933))))) (q (q (q (q (w 0x84452c85dd0512 0x1c1a06dc0db028e 0x41412087030932 0x15440a2817d00da) (w 0xc6c55d8a3706c6 0xe452580db084e 0x3c1f883e90066 0x16242d08a250796)) (q (w 0x28541d683fd0766 0x1f8445784c9017e 0x26e454a403991ae 0x2241f9831b08ee) (w 0x1f841fe800d10de 0x2e41f840398072 0x1f845a78097001e 0xeb41fe83cd0072))) (q (q (w 0x1e2411283dc8073 0x6d40ea81090216 0x1ca2036c6ff0e0a 0x1c12036c06d106a) (w 0x4dc10d87070f56 0x28c036858f11c6 0x1fc4b5894108f6 0x22456783fd0852)) (q (w 0x2f4226831b07e6 0x1c0401c845508a6 0x113418d83fd111e 0x1b61d6803908a6) (w 0x1dc43b388210ed9 0x1574381407f8ede 0x1b438286ff0512 0xfcc0448acf079e)))) (q (q (q (w 0x10a41d683fd0636 0xe4229844d08aa 0xc0c595801880db 0xeb41548a430033) (w 0x661e48018812f 0xf3c14480971645 0x25c00c807f075a 0x25ac4a0847b111e)) (q (w 0xeb41fe831b1576 0x114c22684550852 0x238a03fc06d0072 0x1fc03680c10066) (w 0x16a41fe82d107e6 0x3a04bc3ad05ce 0xb441d680190f5a 0xff423d809705be))) (q (q (w 0x1fc1c8806d0072 0xe422684530636 0x113c22b896a8033 0x2ab443b83e08073) (w 0x1b60568a630bce 0x16842df84810bf5 0x2dbc52f8b2680ff 0x1fe204bc0191432)) (q (w 0xaba05cc25704b6 0xfdc5938a4d119a 0x5fc4c640bd875a 0x30606a83ec817f) (w 0x1f1206dc47d1549 0x42623e86a30662 0xa9428784ef097d 0x279c1958506826f)))))) (q (q (q (q (q (w 0x131a0a3c22d0b9e 0x846279817d8336 0x576445815d0ae5 0x5d60b881751079) (w 0x2ca2112c5bf0635 0x8d45c742419226 0x8ac39842a58446 0xd8e198845c85bf)) (q (w 0x165c20382a905fd 0x29fc539805d075e 0x114c55d893c80bb 0x15441582a91022) (w 0x1741558a73001e 0x139453242ff880e 0x1dc087806a8767 0x9bc10c819d027a))) (q (q (w 0x187c12489c501ae 0x108c21085990402 0xe6c0ff8161083e 0xcc41b180410076) (w 0xa3453f830711f2 0x290c46f84f303f2 0x3c17f80550766 0x20ac20382ab14e6)) (q (w 0xc2a035c2a900ba 0x2c84248407793de 0x35c41a81dc81af 0x12b402a831b08a2) (w 0xd9421483bb05d6 0xe0c1ca882b0662 0x29cc15584ef00ee 0x101c02e88df00d6)))) (q (q (q (w 0x174155800f0552 0x1d6a02aca73080e 0x2b64376405d8fba 0x2b64372406b8daa) (w 0x3c424840778d9e 0x1543ee806a81af 0xc6c2288077008a 0xcc41c883950706)) (q (w 0xaa41838301008a 0x1ca2035c4ef00aa 0x288c2d387d70fba 0xebc2108a4311e6) (w 0x317c212810708ba 0xf5400388f905d2 0x118a03bc48700d6 0x58654682a914c2))) (q (q (w 0x1bb40cec0ef1035 0x15415487dd02c2 0x1b8a0eec42909de 0xaa403b81dd033a) (w 0x1de21484ef00aa 0x317a0cec4550cf5 0x1d8c47c82e90a2e 0x77603b819d00d6)) (q (w 0x18640ffc28f01a1 0x18409a835b0aee 0x13bc15489490636 0x11422988110722) (w 0x18640d242198d4e 0x12a451841a58552 0x11403081fe84df 0x114c10c826f034a))))) (q (q (q (w 0x1ac0ee86a71022 0x6940c086dc80d7 0x1ac18d86ed05a6 0x6740ee881108a6) (w 0x1dc27780550552 0x1d944ee84be80d7 0xaa44b787a90b16 0x11720c0c019075a)) (q (w 0x15340c0841f0f62 0x1d8c56784ef00be 0x1ac00c805502c2 0x2240c0419d80ee) (w 0x23f43b24089959e 0x13dc2b5856d00fe 0x224007801f098e 0x6741858363083e))) (w 0x2b3c00c81610ec6 0x13bc154807700d6 0x3f 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,16980287575),(12,123709488275657),(13,70125999554385140944257157),(15,596756318093160005232241983541),(16,70126147164364328548991125),(17,954875284611965093),(18,4132331908230449299472),(28,9335065932723656401095),(30,574474001738252496559116836999),(33,8191322753158112985223),(42,125908377215129),(46,1135024760351801397),(54,70126220505428727356121113),(58,4612194980717128228937),(61,9408852905719624179910),(63,1153061708313092311),(65,631419546256445735178121560214),(67,712789),(69,1148557008301678808),(70,609134811717862121814629720211),(72,4990022472863264430258459691393032),(74,100067571884085),(75,9335137992516717682876),(76,117107988783156),(78,117108257234996),(79,9076811516241478590662),(80,684629066775560245),(83,8560081975005114597428),(87,628947897750361596845895303334),(88,423386198628032519),(89,572010483352526873),(91,1148541614467260563),(92,8523341871),(94,76473634920157584555679894),(95,76775645023141755612676297),(96,8191327264457341804697),(97,963853893275656326),(100,75318694191126),(103,139103322185941),(107,5608458770086533660696),(109,77380661308242536896782496),(110,14942191480071398768646),(113,1139538264443338925),(120,684626314707345432),(122,4685981937217938071569),(127,3173168776439746789401),(132,77077323008161509956657305),(136,1085497268072390708),(138,70126147164345635039248436),(139,70126147164364874680680500),(143,495452588758982663),(144,1085494519158989007),(150,9408884439714383716527),(151,5172586446448372684998147017162884),(155,1085493419445952713),(156,70125667467947571359662214),(159,609133602644171254339820191817),(161,4648867771589669011500),(163,901258132033129809411611992108),(164,50583239622709),(169,34156213048132648741224464),(171,1315106070464995332),(174,5192928284428498146678623201722557),(177,1753300),(181,56629546852399),(183,30239925592079),(185,9335137992516583030937),(186,61026586763311),(187,38387453335714109019439118),(188,77078282337941882249027756),(190,1062977070777794612),(191,76775645059170552631640265),(194,105007723020313),(196,4685936913317500477465),(197,3578961118363446878225),(200,14905541237437054328885),(202,8449622213886928388229),(205,15369281588),(208,7121222419309793493125),(209,9408979020804318355649),(214,77380144830927622167339181),(222,10847144912741254455302),(223,139650929770520),(224,77380661434346623454306356),(225,12550823988),(226,12013690932),(229,837769598262722613),(230,83572884037685),(236,12685041716),(237,16979255380),(239,846774597487591476),(241,4362559541),(242,4058747614811174461495),(248,1499188),(249,12282175540),(251,12953264182),(253,3800421132488084480022),(254,56630687965263),(257,105565331324981),(259,252558206309930223141543526404),(260,508942495712141344),(261,38084963779533401053650969),(262,571990141984759834),(264,1062975419631304756),(267,968391031027605556),(274,140204578554060),(275,69827377897573),(279,42374274409554657715039705481042378904),(285,68727060791341),(287,17593863954439),(288,30528513243084474560856068),(289,9408979023553701093565),(290,139100905906228),(291,46733808115765),(292,138551351550005),(293,972895731307806868),(296,77078356133924276428005582),(303,20937876489857849469331680205572841497),(304,4648863265240792809516),(307,79169199546393),(309,77380661434362018496241847),(312,139650863194285),(313,1035950524204638342),(323,9445602264933594439713),(327,105562780213273),(330,74356280566225577106915463),(332,1157557610485874752),(333,55531041890309),(338,18438148129687273660932100),(343,1031444175731146949),(344,1031444175261311109),(354,6174711827),(356,1753173),(357,98531513046213137300832328),(358,74357830281905344559308966),(359,98531217821736868141146180),(362,70125667467950870096281735),(365,2072663),(367,963875879145414709),(369,77077839584549018143350918),(371,9076811512392852299977),(375,572019282331172911),(381,76472860093845647872565441),(382,66498779337646440899985460),(393,224306412503116),(395,9445872508401713111253),(396,77078097834465200302645448),(398,486445391383535689),(400,279807093676073700546348187692),(406,4169419074803425943564),(409,77380661434348274131214496),(410,1153060606586691772),(413,572019281995743270),(415,70126220946838673564442760),(417,69827377635407),(419,572024230469156911),(420,38387453479846891496267846),(422,968384434159108228),(423,572019280922140745),(425,9445746396616225054880),(430,126457260597391),(431,1076479072627450006),(433,1135030266232520913),(437,1837530776884428881),(439,436895898267099168),(442,563003284902903825),(447,77380144848943670346965168),(454,9335137992517187469517),(455,633901772974222062693402550417),(459,8892344074404938391697),(463,77380587498685013277876277),(467,51682885181459),(468,119990389043708725337047044),(469,15052948535398095282194),(475,9076816019291618295955),(476,66196658576715272812552245),(488,41543364900656515875497789603230171189),(491,14832787541),(493,74357239936546592584704085),(494,255033179546553311831286497284),(495,67625804152854),(502,999917878962077846),(505,1013428127551529110),(514,9445746393866841956512),(517,572019281996005446),(523,68726725247027),(533,53332421550148),(535,1837530776884461600),(537,51132458672198),(539,1842012383460196377),(563,1148557009174143191),(569,348491517981192895277601423239033053184212),(570,4649007398023202455628),(572,9445881510652964200638),(578,31133455808768451700531209),(586,77380661434357071432392865),(592,8560320643240007573557),(595,216060880781411),(599,4501496501875354517541),(600,55531981676597),(606,77380661308242536896733344),(610,77380587593330983257538613),(613,9445872500154771898583),(621,38387933104204405648506956),(623,563003285440143392),(624,1071983720075411639),(638,819738705199775877),(640,38083524775852071021019158),(641,77380587521266242058526880),(644,37480832969667857997201445),(645,37480722248663321169739820),(653,572019281593229374),(654,8560320698774472466596),(655,9408884439714182652111),(657,1135037413527888044),(661,8389058613),(667,1148557008301646014),(668,76473413590753348012212412),(669,38085258954455229361668140),(671,8892375605649576943782),(672,972894631259168916),(675,77379554481078466382405785),(678,684630166488514613),(679,1148557009375387855),(681,69219305198682468769243342),(683,1144045712428294318),(686,563012082607030340),(687,5192928284428313638700532328046624),(692,5132046386949029094871831582154940),(698,4612235519709502054408),(710,130300517253180),(714,42540427923880029138430493288647802933),(728,68726725025851),(731,1085494519158644788),(734,3394583758416938008601),(737,9076816018191838306482),(739,68727731888181),(742,563017027993190445),(754,117661972742198),(763,563003285775695937),(764,117661972824128),(766,633902378359595188228338614447),(768,1153061708313116862),(769,9298185943824139460677),(778,9335137998565172445377),(782,508967237811183693),(784,213856219611140),(785,53332018651161),(786,216055242866692),(787,218254266122244),(788,50583239565348),(789,213858904293420),(790,222652312633348),(791,3318039),(792,309513120482948917892873568300),(793,8412616117599836217398),(794,2656412220204165152772),(795,314474553079813667132507897902),(796,3350793),(797,131407545245776),(798,3318029),(799,3252503),(800,279807093676060184251115978796),(801,34155917900213722808369156),(802,3350807),(805,3219749),(806,3252517),(808,3350821),(809,3186983),(811,3252519),(812,3285287),(814,572013783632502857),(815,216057927548972),(816,213861052039244),(817,217707194990636),(818,216060075294796),(819,222105241501740),(820,224854020571180),(823,2271810629665761341908344792809481),(824,222657145061452),(826,14905478154053365456928),(827,1148538315999994006),(828,1044961022799651021),(829,139103255052384),(831,3252549),(832,3318085),(834,3187015),(836,3318087),(837,2361467000100808409132),(838,14757823148216879308818),(839,224307217989731),(840,217709342736460),(841,3318111),(842,140202699579596),(843,8560262142083443753095),(845,140202833862860),(846,76473450461726246140805320),(849,9408852905719489896601),(850,2213848004917117108228),(851,8892362091552025682056),(853,1022421581300015254),(854,8560329707622524969126),(856,33853944789827131569438764),(858,77380660758732454326886425),(859,3542202753600629358668),(860,1044962122311188663),(862,77077913376038260404134094),(863,1153061709319733421),(864,77380587633869427754893516),(865,117108257235078),(866,572017630178107414),(876,65289853238766847614820412),(888,1819524072808570905),(900,69521167687169556727668870),(901,463924642991120452),(902,572010483352567863),(903,1148557009375502524),(904,14295203927),(905,609136020865056176127402901638),(906,454903699236659205),(907,1035942826683719814),(934,139103523487844),(949,77379554463064067738771616),(956,8389304385),(957,77380661434348274332541088),(958,69827377741886),(959,62129655373872),(960,563012081533165641),(961,140200686117036),(962,69825297276990),(963,1035911484024823841),(964,4026982453),(965,77380661434343326463181007),(966,463922444504735766),(967,1747451633954234372),(968,3689546993467687747588),(969,47832447057945),(970,572024230469492798),(971,9445881502405955821775),(972,8892303535410215698568),(973,69826370822199),(974,1148541614467752086),(975,51682885394454),(976,35738289086489),(977,34088551882774),(978,1153061709319864540),(979,62128917159968),(983,7969952822025367101492),(985,9335115475618426691620),(986,60480052568134),(987,1148557008704340161),(988,8117540287063797211188),(989,442420),(990,9445746396066402181280),(991,106113677393944),(992,1148557008301686972),(993,53331481927712),(995,1324114369768120326),(996,977365238222078024),(997,1499200),(998,495452590437032015),(999,10268180534),(1000,4295409688),(1001,1040449725718405270),(1002,69827377872990),(1003,3691421732),(1004,572017632124526614),(1005,8389304380),(1006,8389402677),(1007,4295393304),(1009,69827377872958),(1010,1153061709319864508),(1011,35737685041184),(1012,30240126607365),(1013,4686036006802416959543),(1014,9445872508951536042172),(1015,3320765255823988736044),(1016,77078245457959033134047404),(1017,990910129816936500),(1018,572019282331312175),(1019,21442154643463),(1020,524342),(1021,8560262140434176327816),(1022,9445872508950931939516),(1023,571992890495336480),(1024,140200551833772),(1025,7895931627206777421888),(1026,56631627382820),(1027,69825498669118),(1028,1139534415481462938),(1029,76473450434700799750308045),(1030,46733808017444),(1031,572019281996005438),(1032,1031448024424554697),(1033,968358042658717828),(1034,8523395679932774555780),(1035,69827377766453),(1036,9335160511064878801074),(1038,571992890495352870),(1039,8560320698775009566884),(1041,33854018585810625662386222),(1042,563012082606710829),(1043,572008834085085222),(1044,9445881522749001547998),(1046,2140029502323630850052),(1047,139100905914420),(1048,68727664771137),(1049,32989040255012),(1050,8389361717),(1051,609136625549358438073316745351),(1052,572010484829044787),(1053,270245116848054277),(1054,34088551882790),(1055,486444291267928132),(1056,77077544414123640489361580),(1057,40135865606151),(1058,69827377856604),(1059,571992890495377446),(1060,6644473924),(1061,9335178530960543686844),(1062,6510256210),(1063,8892371098751414640836),(1064,8855464076159572877366),(1065,508960090381426720),(1066,9445818464106941382829),(1067,77078356160951921304854741),(1068,562985691106377760),(1069,4685909891719534927897),(1070,563017031214440493),(1071,4686036006805437079607),(1072,508960090515251217),(1073,9335115475618427609141),(1074,68725651284021),(1075,2089231806845254059076751081005060),(1076,10133700633),(1077,8412616117598292582454),(1078,9445881510652762874046),(1080,8254881845),(1081,508960089106333764),(1082,56628540219439),(1084,10804731912),(1085,563003284903239712),(1086,8275532637152983517519089716764716),(1087,9194176537),(1088,563012082606768181),(1089,69825297104947),(1090,53332622934041),(1091,328793011515498503),(1092,9224227824150620070042),(1094,562985691240636452),(1095,8523409190731657134287),(1096,30240126844950),(1097,117661972496408),(1098,391851654649405462),(1099,311994743623349224523654709292),(1100,77380661380305078736838828),(1101,72846082639509208333557920),(1102,46733271146501),(1103,8389042226),(1104,999917329071923353),(1105,563017031214342189),(1106,131947905556553),(1107,9445818456958974992544),(1108,9445818464106941358256),(1109,562985691106353184),(1110,508946894765105169),(1112,8389304402),(1113,77077544414117043620905126),(1114,105007051874326),(1115,1040455223679312073),(1116,972895730301067411),(1117,8389042212),(1118,1751935993403334700),(1119,1144046262788087982),(1120,38387490413869084560539692),(1121,972894630654926900),(1122,9335065929424986906676),(1123,67627347927110),(1124,97926681115942210632744964),(1125,77380587521266241387438240),(1127,563017031214735420),(1128,508946894630887441),(1129,2555860939762476901350322098241609),(1130,121504558719036),(1132,436900846203641888),(1133,463918595878494230),(1134,117651435364375),(1136,572025879736934494),(1138,3557171245),(1139,9408852906269715513494),(1140,508966136420106257),(1141,77380661434359820211380431),(1142,9408852906269715611798),(1143,4685981958108189401125),(1144,110621361578704934185582662),(1145,98417364869254),(1146,9335065929974743187604),(1147,77077913376038260135559344),(1149,1135007166018068534),(1150,69827377856565),(1151,1135033556780195901),(1152,959370085729984564),(1153,633902378470275642222282490038),(1154,4706034071859284243751928628248601),(1155,4624924244112600568732189771989045),(1156,77380144799411771899838671),(1157,9408924968811891458255),(1158,563003286044237856),(1159,4169401060404647960601),(1160,1787969185918369801),(1161,3136320334185749331972),(1162,508960089106317320),(1163,46733808074805),(1164,574473397201542205999301558324),(1165,1787959290313760772),(1166,9076798001594171441305),(1167,9408924967160811806892),(1168,3173083187703512612868),(1169,37480722248671019093557292),(1170,30238717452307),(1171,9408965510005369061569),(1172,34088551653395),(1173,69825498669088),(1174,633902378470248625024578281678),(1175,106115690905654),(1176,1080994217999442092),(1177,572024230267854903),(1178,105559626096665),(1179,14831755346),(1180,563012082741321796),(1181,117107988676660),(1183,9445881522749269713084),(1184,1148536116775346377),(1185,11073413173),(1186,69822679752751),(1187,9408979023552426025150),(1188,1112516666678870180),(1189,37782363340203724858834988),(1190,1148549312122929356),(1191,74357129233564152390483993),(1192,508960090381426753),(1193,563003285440167968),(1194,1134960438116220960),(1195,463924641380319239),(1196,68725651284027),(1197,9408965508355497582782),(1198,69827176046639),(1199,572019281391910959),(1200,1148557009039663292),(1201,633898146602546530435076145214),(1202,77078356178959722744570049),(1203,8560320698774203703348),(1204,1040453574143418569),(1205,981902929958609095),(1206,25390246441303524050518020),(1207,9076798001594171465878),(1208,9408924967162288283820),(1209,1253430),(1210,118209782145156),(1211,563000535318634528),(1212,56631425687559),(1213,9408979014206107541697),(1214,51130982113313),(1215,77077913376038258994585776),(1216,59380540940356),(1217,14610393316862055751712),(1218,787368252881775604444546121774),(1219,69825297080375),(1220,69825297129531),(1221,454917444675936324),(1222,1071983720276877513),(1223,8449568166842707026055),(1224,72846340826363998915141768),(1225,103908211408928),(1226,1581110),(1227,572024229395554336),(1228,14646994047940528488452),(1229,631425591586592153365460287678),(1230,972895727079120967),(1231,69826370846779),(1232,1135030266232520901),(1233,76170591758970140204089492),(1234,9408979023553701355727),(1235,9408979020803646873652),(1236,55528894382085),(1237,563003286044188704),(1238,68725584339004),(1239,571992890025566240),(1240,9408947493957323702462),(1241,50583642480708),(1242,9408947495606255362220),(1243,1842040971433844782),(1245,68725987065888),(1246,1824027674583752780),(1247,1783495277937418316),(1248,292768064733552672),(1249,70126220933327874010824743),(1250,77380661402831324217852123),(1251,486444291670548557),(1252,968391031362986036),(1253,1148557009375371469),(1254,77077544396112542662516937),(1255,4990007617582904262690735348285575),(1256,3394583758416736870425),(1257,9445881522749001416924),(1258,14631403599),(1259,436892599463739424),(1260,563005485335814217),(1261,463906499438460975),(1263,2089231806845254059076751080964100),(1264,247727118711201797),(1265,14905478154053029838880),(1266,1148538315999994054),(1267,563017030878896181),(1268,1076486768202145926),(1269,1013431426489106636),(1270,8302007727800893161668),(1272,138551350501429),(1273,9445872513900143747292),(1274,55531511914569),(1275,4612194980716322824252),(1276,9408979019154983493822),(1277,508960090515644448),(1278,10847144912743133528070),(1279,4990042280206309504225034221305990),(1280,508963389319012425),(1281,122602056753184),(1282,279803466603453438483109584944),(1283,9335178527112722612397),(1284,4612194978517903646793),(1285,508960090515800137),(1286,139103657705574),(1287,9076770979996407218326),(1288,2515298598550835377058386100469804),(1289,161084493905996),(1290,1031445275377049801),(1291,9297807599672186118169),(1293,348489191426497603892315798599155198771376),(1294,16911884341),(1295,6376087637),(1296,391858252256043033),(1298,990910679573217413),(1299,68725986951193),(1300,6509764630),(1301,53330676228118),(1302,1253428),(1303,77380144799411771899830473),(1306,9445881521099398504670),(1308,572025877320769606),(1309,1085491219885859020),(1310,9445881510652964102334),(1311,9445881516150522241214),(1312,4362526773),(1313,8449581680390569533588),(1314,69827377741871),(1315,574468863618817452035002777672),(1316,8707908163812835532964),(1318,9076770979996205965462),(1319,4685909894469454929945),(1320,972894631594926228),(1321,9408879927867479834831),(1322,572025878461554743),(1323,9076798002144061571207),(1325,68723839262773),(1326,9335137996365948010660),(1328,1139528917520589001),(1331,1130525566757953671),(1332,8993669139),(1333,35738289143833),(1334,572025879736934462),(1335,1148550411634614491),(1336,21104030014086741649686830087330144260),(1338,8892371100951109099721),(1339,68725852823612),(1340,9408852906269715611783),(1341,153),(1342,34155475169369098644021280),(1344,65289669010057028514816133),(1345,571992890495352854),(1346,571992890495377430),(1347,1135039063399170237),(1348,1112515566226948150),(1349,562985691106394148),(1351,69827377619015),(1352,77380661380308926557970608),(1353,4990042282019735149658621567631494),(1354,9076798003793396162710),(1355,76473450452711899523522708),(1356,72846340934460285912645768),(1357,35738289086496),(1358,9335137994716412084412),(1359,7932955736241568268438),(1360,1148557009375502556),(1361,56629546967087),(1363,77380661402831324217827543),(1364,4612122903329531928601),(1365,586853704731496090487578239174),(1366,423386197419933718),(1367,414377900197355526),(1368,122106193817057960648998944),(1369,38386715538020300621275180),(1370,563012082338439193),(1371,127008962560183),(1372,83569393803297),(1373,123709689569481),(1374,423386197889835033),(1375,8892362084954150584465),(1376,76472749431401102286930054),(1377,9408852905718818726041),(1378,2576175538829759720132764454305838),(1379,563000534513369133),(1380,572013781216280623),(1381,68725987065921),(1382,4362280982),(1383,1031442526463664276),(1384,1148557009375518910),(1385,14646962521644095184919),(1386,59927410679853),(1387,9076798001593970114583),(1388,1677860872),(1389,69827377405997),(1390,8449599694789079015572),(1391,16980295893),(1392,864791188107345973),(1393,84023517546405530666336262),(1394,97926681115946059326627910),(1395,122609573044256),(1396,436884902009765913),(1397,9335137996365679403184),(1398,1139534415213011092),(1399,9408979023553500029150),(1400,572024230469533775),(1401,631419546256508799318075302060),(1402,572024230469304367),(1403,463918595274121235),(1404,563009331411779637),(1405,314470925711986937148620578848),(1406,495452590436966473),(1408,459414994439020569),(1409,10847365614963733708806),(1410,1139534415615705294),(1411,139103322218702),(1412,34155733477830425617817632),(1413,6644531285),(1414,46732801024005),(1415,68726725287996),(1416,69825632911422),(1417,27203967239142594794635270),(1418,4649011904371877331020),(1419,508962288800735305),(1420,423386197419933721),(1421,9408979015305484943553),(1422,139652338819167),(1423,1080917243191697440),(1424,9664471073),(1426,62127776063527),(1427,1139534415213011140),(1428,55531042127945),(1430,76473450434700799884591310),(1431,38386900045993434027507756),(1432,4027015221),(1433,802222928558244474498941788230),(1434,1022438075987951764),(1435,1130522268021588116),(1436,40133852315653),(1437,8389091381),(1438,1108016365720871095),(1439,2140065532221906542598),(1440,508967237542551600),(1441,3689610048812018343940),(1442,35737685041177),(1443,77077323008161510090875033),(1444,8389304373),(1445,9408965508355497320620),(1446,864796144500572213),(1448,127003794268213),(1449,631423777459965944126303174809),(1450,572025878663061566),(1451,963883583378350217),(1452,1819489987813892140),(1453,4095609582160590848076),(1454,28715419661567709145317420),(1455,38388006891177951707627582),(1456,4899151889),(1457,70126220505421030774726681),(1458,77380144830940816575168676),(1459,572025879736991852),(1461,1085491219885859022),(1463,1139534415213011077),(1465,9076622334260735811609),(1466,436884902143983641),(1467,132506252427473),(1468,68726725238869),(1470,34156250045217882449068076),(1471,69827377856572),(1472,38387564173822132165812249),(1473,4686036006804967137335),(1476,34156176249234388490338350),(1479,17531453733450004876681220),(1480,563005485268770889),(1481,572024229798355023),(1482,454910296508039221),(1484,68725584339012),(1485,563005484866117705),(1487,3726683708984293662752),(1488,69826370871355),(1490,68726725271643),(1491,1153060608667254845),(1493,4612194981816908292169),(1494,508942496182009901),(1495,508967236401504301),(1496,62129789599789),(1497,3763397025106856566790),(1500,572019281995808830),(1502,67627347927078),(1505,56631426015279),(1506,508950742452011053),(1507,53332018733109),(1508,62128782958640),(1511,123616465476733266517180420),(1512,441403896880578610),(1517,9408979020804653899959),(1518,1148557008704118973),(1522,100061396803607),(1524,10804731926),(1526,24),(1528,12953264180),(1530,77380144848956864553672879),(1533,9408695262138332397718),(1534,13429788191944442880044),(1535,9335137994714801275044),(1538,1148557008100139191),(1541,2662693),(1543,9482765964655509372982),(1544,1085497268072390852),(1545,1139534415615606988),(1546,1148557007965921332),(1548,68726724984883),(1549,14905478154053499658272),(1550,74357719601440902302277839),(1551,132506520682669),(1552,1581108),(1553,46733808082977),(1555,563009333223759925),(1557,562985691710447648),(1558,4685864843627626668057),(1561,1139541013222342862),(1563,16174760113),(1565,40134322102289),(1566,40136536694801),(1567,508967235126427693),(1569,553978492522766369),(1571,47833118335001),(1573,3557064723),(1576,139103053717710),(1578,70126147164368727669645445),(1580,1157564208629399648),(1581,14905541230836763238432),(1584,62127776047141),(1587,9076838516388698431513),(1589,1044962122512638085),(1592,222105711386670),(1593,222105442885678),(1596,436884902144081945),(1597,508967236468842544),(1599,69825095983126),(1602,1080963973643771957),(1605,53332152868889),(1607,12684025909),(1609,139101174472756),(1611,105565935550637),(1612,9445872508951536099516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716604,get4 s2716604 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716604 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c09b86a708b9 0xee45218a970b2e 0x154154801f039a 0xec462a80a0803f) (w 0x7c1e583d30b2e 0x7e27780550552 0xc6c0078383131d 0xe0c16a406b8762)) (q (w 0x230c00740778636 0x1a5a044c2a9003e 0x1eba03bc0770716 0x2220b0c9670b2e) (w 0x7c0b082a900ee 0x35c372407789de 0x2f9446e871e8113 0x8442b780a681af))) (q (q (w 0x3c34b80370082 0xebc52188c302c2 0xaa4277801f00ee 0x3ac59086ce806f) (w 0x204402a808901a2 0xf2c1ca83650852 0xc1c02283af0d2e 0x58403b800f006e)) (q (w 0xaa400f88c309de 0x3bc02a80f0803f 0xdc2208490806f 0x1bb201bc39506ca) (w 0x3dc3664041942e 0x10602080070dc6 0x2ffc1088863097d 0x1c1427782a90a1a)))) (q (q (q (w 0x1041b284910852 0x7c1fc8395006e 0x7c20186fd00aa 0x7c20186fc806f) (w 0x26d45a582028083 0x1de2a1830506b2 0x26d2044c22d03ad 0xcc0f740a788c2)) (q (w 0xa52019c305006a 0x7142ce4035807e 0x2a3c2668822807f 0x10b458c885b0fb2) (w 0x2d54422825b087a 0x2112078c0ad08d2 0xfe43ad81618882 0x143427b8041003e))) (q (q (w 0x15407886d68303 0x1040c084f70ab2 0x1f64266876e81e3 0x2b45b18b1910b6) (w 0x60423480f10dda 0x10427780550a1a 0x1d6c30a82de81e3 0x41c3eb82108303)) (q (w 0x13bc15480f1098e 0x2884244890481e3 0x2c640f58585082e 0x162c4d8419d815a) (w 0x41c446819a834b 0x7c1fc86fa83bb 0x7fe46e86d683d7 0x1bd402281af0279))))) (q (q (q (q (w 0x67408c80cd1456 0x13dc0ff86d70e0a 0x1c01b84ef098e 0x7c1fc804103d6) (w 0x97a0cec2a900aa 0x1c040ee86f5014e 0x66c254858b0e0a 0x10402a819d0dae)) (q (w 0x1c1548c1f01e2 0x3c438340a783d6 0xebc03540a7814e 0x207c4a1819a80d7) (w 0x2222053c0a709de 0x108c48f87f10492 0x3c640085bf083e 0x8b4083858d098d))) (q (q (w 0x10a427782a90112 0xfe437180070dda 0x29c3e88055003e 0x7760538994833b) (w 0x1c083818103ad 0xaa42e2850d17fe 0xdc00f83f909de 0x67c2ab83048303)) (q (w 0x186c2bc8571026a 0x1ca40448718826b 0x7ae0518a288113 0x4d404488010d56) (w 0x12fc60884c7020e 0x29c01b840309de 0x6040ce82a9183e 0x4d600f81dd0082)))) (q (q (q (w 0x10a42d585cb0e09 0x16740d981d483ff 0xf1408381ff0976 0x7c0c0813509ee) (w 0x1d6c527873a83ff 0x7fc2d18707108a 0x10a405383f90112 0x1040c0819d003e)) (q (w 0x41c09a84f703ba 0x1184147848c8113 0x1dc2a180611696 0x164421480f10636) (w 0x2c7449a848c80ef 0x1de21483f900ee 0x1dc3948c270e31 0x143c0448949103e))) (q (q (w 0x7740c0813509ee 0x1541548c1f033a 0x10401b801f09de 0x1bcc0f88429014e) (w 0x29c3794077814e 0x9cc2a181a48113 0x3c61548c1e814f 0xc12019c0350065)) (q (w 0x49402b81870076 0x71c0a58545033e 0xdc27782a90066 0x22407888010b46) (w 0x4c447981ee8067 0x22407888010b46 0x7c1fc80330186 0x29c174403580aa)))))) (q (q (q (q (q (w 0xec09983048077 0xd440f859903de 0x15415480330186 0xdc00f83f909de) (w 0x22407888010b46 0xcc2548af28067 0xf1c04484ef01e2 0x26ec3764033803e)) (q (w 0xaec41c81d4806b 0x34401a403b80ba 0xc1455f80451642 0x15402e84690076) (w 0x41c00f83f9006e 0x10401987070a1a 0x13bc40f82a9097e 0x1043d9805c806b))) (q (q (w 0x1dc083801f07f2 0x1aaa00fc0350976 0x17b43cf824d0146 0x7542bf801f08d2) (w 0x1c1c08380350112 0x1c1200fc0410066 0x7c5ff80338fba 0x1aa00fc0410552)) (q (w 0x2b7440f81370226 0x13bc154801f166a 0x7e04481f100ee 0x20ba01ac4f702c1) (w 0x3a01bc5d317ea 0xee56789c90132 0x17442e7855b118d 0x176509810c8083)))) (q (q (q (w 0x1ae2dc85f504d5 0x28fa03bcab104f9 0x119448640898c1a 0x29e0ba85ea8133) (w 0x12442fb83411595 0x1104061c5cf0b5e 0x49655d849681e3 0x64c0e881590ac5)) (q (w 0xc459f41318452 0x158c0ad827a8063 0x111c41841338326 0x8b42508916826b) (w 0x56e27186bc826f 0x15820b0c3770ac1 0x41c406418186d2 0x61e25f84c10512))) (q (q (w 0x64e07680dd0de1 0x2ef20cec687059d 0x67e2938af5164a 0xb2a0d2c9c104f9) (w 0x17ac32f857b0d0e 0x2ebc5e441d1933e 0x14d43f141dd8682 0xe841458a1283ff)) (q (w 0xefc1e18017021a 0x46c41e42118c52 0xb43d1411b84b6 0xc7c2de4219907a) (w 0xab454042498786 0x19940ce425f801e 0x9ae2e483c2833b 0x274c25585c31609))))) (q (q (q (q (w 0x269c0e0853d1206 0x11f42d089a508ce 0x182404581248383 0x2aba092c3fd08fa) (w 0x10a422b844f13aa 0x9ce22b87fc84df 0x119c11784571299 0x140a13dc019024a)) (q (w 0x202c18d428d87fa 0x1c1c23e828f8a9e 0x185c1fe84cb0722 0xa5413d8706852b) (w 0x185c0f083fd0996 0xb6c37d4295818a 0x1dea14ac2950557 0x185c37084090202))) (q (q (w 0x1b8c4018332855b 0x121c16482ad000e 0xa3a156c61704ea 0x11f4265827b0722) (w 0xab430b820107fa 0x5cc18b831a84f7 0x5ce22a80550a8e 0x78414a827b037d)) (q (w 0x4044658172837f 0x4060b186170812 0x40437180071125 0x164c24983ea8203) (w 0x5ce2ec85df0b12 0x121c08087bf0519 0x21fc18141018c2e 0xcdc1c4810105ae)))) (q (q (q (w 0x185c1fe88cb01d2 0xa3e09d830284f7 0xe2419b80191556 0x1c0214ac51907fa) (w 0x144c38181bf0816 0xff422b849708c2 0xaec13d86170712 0xae414741bf852a)) (q (w 0xbec1c082d11556 0x13f213dc01907fa 0x324184400b8016 0x3a4005827b09e6) (w 0xe041f984050146 0x7840df82fb05a2 0xff408080c50c2e 0x86c3c48c928193))) (q (q (w 0xb4420281730203 0x5ce06483fd0c2e 0xbec22b81010bbd 0x32630b80c902e6) (w 0x32456f410182c6 0x35c5f440c98202 0x32a0b9c1e10203 0x3a40f0847b01ae)) (q (w 0x35e30b845506a6 0x2dbc0dfc54d07d9 0x35c24b835102e6 0x185c22a83530a8e) (w 0xf341d6810081af 0x11540f0835301ae 0x6fa067c0cf0c2e 0xfdc24b83cd06a2))))))) (q (q (q (q (q (q (w 0x1b8c23d8b6f075a 0x11542a380cf000e 0x80436b40cf8c2e 0x33e06786f881af) (w 0x3342c4859315ad 0x1b1c10d804f0bb6 0x12741c3835103a6 0x10a44e8410188f6)) (q (w 0x35c19e81b50202 0x33e06782c90c2e 0x3a40818c3b0d8d 0x902067c0d7019e) (w 0x12c408583c31316 0x33c37b41018522 0x25440c40cf8192 0x323c2ef40959012))) (q (q (w 0x40e30b84570a26 0x1bfc14884b10969 0x2a7427b81738dee 0x86c06486170bbe) (w 0x1be40678c130f12 0x226c18d41038206 0xa1430b83f70f7a 0x40c00386fb012e)) (q (w 0x323c19a4103819e 0x2c9c1fb84cb0636 0x1c37d80cf0c2e 0x9062dd85da837f) (w 0xc6a13dc31b089e 0x86c1e184290482 0x146437f42418f12 0x12d40678241050b)))) (q (q (q (w 0xf0c21485df09ee 0x16043c4821b0c2e 0x185c13d42418782 0x33e3c4821b019e) (w 0x33c22b82850bbd 0x33e3c4821b0c2e 0x9020b9c4ad02e5 0x1f5c06781730966)) (q (w 0x3260df86f90192 0x3082067c3551839 0x24a40c940c98192 0x1c2c0804173910e) (w 0x12944ab82910fae 0x13ec4b64101836a 0x64e25c84b7002a 0x6fe2ec89310bb5))) (q (q (w 0x2162053c25b014d 0x1bac3b0877301f2 0x11bc1a442418e72 0x220213dc3430a66) (w 0x22743c74285845a 0x6d41168a8b117a 0xa561f38bfa851f 0xab6499857d0781)) (q (w 0xae605280a90c41 0x2244066802913f9 0x55c32486530572 0x136417184dc8053) (w 0x1ee16b807a8597 0x181438185250261 0x6d40f4824d051e 0xa60da802883d3))))) (q (q (q (q (w 0x1f0c026891b1305 0x1c7a147c0d10196 0xb4e06482d183ea 0xb5605a800300a1) (w 0x1dc4db895d135d 0xdd404c86710626 0x271203bc5ad01f6 0x2662d0897110da)) (q (w 0x324c60a833912c1 0xb8e45286f681f7 0x1232174c9e90c09 0x1ba17dc36f08ea) (w 0x6ac0d0807d06ae 0x16602c80fd028a 0x1be39180550e35 0x1d8a03ec239161d))) (q (q (w 0x164449340fd8a56 0x267a0d0c4830a3e 0x1fec18d41ab840a 0x2984560896a840b) (w 0x2d1a17fc2d9075a 0x2e41a3430187fe 0x2d140b486a48617 0x32c140802704fa)) (q (w 0x2d7a013c22b01a2 0x1b5a18bc4310886 0x2ae437e433381da 0xce60f98332866b) (w 0x9ca1a1c01f0ded 0x16e449f42738c26 0xd4e0268a708693 0x24441abc9790199)))) (q (q (q (w 0xe8c1458691155e 0xefc1e18a1f1402 0xa4450843599616 0x2f244eb834b031a) (w 0x3fc57d8475043a 0xddc07c848f0fce 0x29dc4864375810e 0xe0e2d08aa68703)) (q (w 0x23aa1c3c4030ed5 0x168418c43898b3e 0xe2e24189cc8633 0x4221cac3fd0979) (w 0x64389410987fe 0xec62dc89648737 0x2d4a1d9c60d1131 0x2402c43b98b42))) (q (q (w 0x236047808c80b3 0xe3a047c6090929 0x14bc31b438f8996 0xf161168af8877f) (w 0x262165c59f0595 0x181c0ae40998f06 0xde2ea803682bb 0x9ea0e0c6090381)) (q (w 0x66c261427b858e 0x13d40308990858f 0xf2627882c6878f 0xa4418e826b1729) (w 0x964ae802484d7 0x23c41d28bcf0d75 0xf3e57b82c111a6 0xf8455e82c10f8d)))))) (q (q (q (q (q (w 0x1a4432b80b1155a 0x1c12058c0ad18fe 0x4c0ea43d385b6 0x13ac09e4013819a) (w 0x4f20d8c1b10252 0xe4419f43e1821e 0x32c07082c487cf 0xfa642182b90c42)) (q (w 0x9e115883b004d 0x18c3cc422b81da 0x606294818087db 0x29143be8b3b0d15) (w 0xd4a1f8c5ad1146 0x16b451c857507b2 0x228c59d8b2e86a7 0xb6c38283530b5a))) (q (q (w 0x26521ecc6f70dae 0x64437a83d9014e 0x1b5c23683530ce2 0xd3c16d87050b5a) (w 0x2cec3f741918dee 0x23f21a9c5ad1146 0x29141a7835309fe 0x156c00b82f886a7)) (q (w 0x189c11689e703ae 0x228c331868b1222 0xbe44c483f085f3 0xc3c63f80b10156) (w 0x29143be83a706a6 0x16b41a781910faa 0xb6c36b87050dee 0xf545a88a0c8157)))) (q (q (q (w 0xb6c50e86f28163 0x2eb2055c0ab03f2 0x20dc09c41918452 0x1394254817f06aa) (w 0x4e616b85a5131a 0xae015802f0199 0xbe1c589e50409 0x1b6446788710139)) (q (w 0x5fe4ff8a0e813b 0x1c82102c4e718d5 0x26745dc40fd81fa 0xacc10b42f9901e) (w 0xd4e0b88bb2869f 0x1620bfc3ad02fd 0x5c3eb405980d2 0x13fc21985ca86ab))) (q (q (w 0x7fe12b81fe8717 0xdfa002c0050d49 0x1684121425786a2 0x20bc19885fc8487) (w 0x16e428983490bae 0xc6c2a2807e8663 0x153c2d08331105e 0xdfe0a4872e86a3)) (q (w 0x2a8410d842908a2 0xe9e38783510486 0xe9c18d89cb06fd 0x153c550821b0852) (w 0x90e38783510486 0xc74402870b0a11 0x1e5c2bb431d894a 0x49c16643518a86))))) (q (q (q (q (w 0x30cc3d242cd89d6 0x25ec1d88c510902 0xcdc11e83d086ff 0x305436087a50bb6) (w 0xe2458d423d8b72 0x10a408f8aae874f 0x83c0df43d193a6 0x97a0dfc26d192e)) (q (w 0x8a021c3b50086 0x30dc25f8a5d15d6 0x1fb44f982130b22 0x2422011c4f10a1a) (w 0x7d438d420f88f6 0x1c7212fc0c90427 0xf6639780c903ea 0x16841c48b0713a5))) (q (q (w 0x10c0df438988fa 0x60c2dc83011586 0x2c1c1b0878b0f2e 0xe41fe847d08ce) (w 0x245a01cc537024a 0x1fb4262821b0512 0x13dc5d38b948087 0x1c6c02186330e46)) (q (w 0x8d44fa82108087 0x326452e41498292 0x13c40cd80370307 0x8d62868110837f) (w 0x13c428881a90af1 0x5f6278817c8353 0x168423e8a791525 0x117c06a8a9486c3)))) (q (q (q (w 0x18c1a68a99054e 0x168423e84f507da 0x35605b839107fa 0x5ec159852304ad) (w 0x3c64b826d0496 0x29e405b88a101a6 0x1e74044890b075a 0x17ec2e083f701b6)) (q (w 0x11f42d0809f06b6 0xbdc0fe83ce81a7 0xb0424289d90e2a 0x21540bc417b894a) (w 0x14720bcc53d11ee 0xc6c2a5814b021e 0x17fc43686010b82 0x16404c410f8952))) (q (q (w 0x42440a831b0732 0x11f418083ff0d46 0x18041ad836080b3 0x11f41d683f7013e) (w 0xf3452889ea8133 0x11e418d41099276 0x8942ff41fd947a 0x2262d0847d0112)) (q (w 0x6bc4bf88a91475 0x89629e8a6f09d6 0x7260e480a10a81 0x2aea136cb650635) (w 0x100c24f849b089a 0x222153c3870d36 0x11f44b881ad0506 0xa44123408989ea)))))))) (q (q (q (q (q (q (q (w 0xa0e3168c1a835b 0x1c0c4fd8a1f06e9 0x1be436b86f706de 0xc0637a8ab90b8a) (w 0x25521bac0f9004d 0x2ae437b870306ee 0x1bf418086f50df2 0xc0637981f112e6)) (q (w 0x264a1c3c1511789 0x13dc2858539049e 0xd2c0ee82910ac2 0x104c214847513ae) (w 0xdbc4fd82090922 0x17840798377010e 0x25420eec7030e0a 0x1bdc0ee87030872))) (q (q (w 0x1bf437a83010df2 0xa0e494828283bb 0x55e0ab83e90c91 0x142c3f783450f69) (w 0x14942b08bb10656 0x93412782530c0a 0xfaa180c41308c2 0x18042c98a6713d2)) (q (w 0xc721ccc5a10bfe 0x10e4061431d8856 0x28b2061c705045a 0x13c42af43cf978e) (w 0xa4418e43e98c0e 0x13dc144817c863b 0xc64198831a82fb 0xcc630385a10a9e)))) (q (q (q (w 0xfa41b7831d0e99 0x1b8c3ab873f01f2 0x15642e28bc70662 0xf3c043840f03ba) (w 0x30e19a80c2863b 0x30a1b7c7e710cd 0x1c8a061c31d079e 0x2e6c5cc8b7902fa)) (q (w 0xd0426f808708ea 0x7c421c8491091a 0x1b6a1f4c6f70bc2 0xfa419cc0f90672) (w 0x5f437343e98e0a 0x11d45cd8b9916f2 0x21f417d417d810e 0x21c2ac817d086e))) (q (q (w 0x12341a0897709be 0x1b7a0bec4390922 0x12341a0817d0b7a 0xcd421c84df0922) (w 0x30c2f083e90e0a 0x30e1e781dd063a 0x1be20bec41517a1 0x30e37e86f50186)) (q (w 0x3a413e80bb15c1 0x119c06d824d06be 0xffc30482510a6e 0x7760fc87288177) (w 0x21c37d80bb8176 0xaac38242fb8186 0xbee52082fa8557 0x9444e983d70f15))))) (q (q (q (q (w 0x11f42d083ff0c12 0x30c17d85f90e76 0x9343d042fb9692 0xc7639486db0a6e) (w 0x2a6a1afc22b0dd9 0xd7c29b824d0666 0x1b8a1e7c0c305f6 0xbec04383cf0456)) (q (w 0x1acc500814685f7 0x43432486510cc2 0x75c22181590b06 0x21941e285c703a6) (w 0x9ac11689ad113a 0x6342988564828f 0x1924330862b06d2 0xf140eb8159021a))) (q (q (w 0x1db44fb878103c6 0x22740a3822d135a 0x274a0a3c2fb045a 0x94419e81490852) (w 0x9ae2d0847d0c12 0x160c4518a0100b9 0x26b40e981d70afe 0x2c2a02ec781113a)) (q (w 0xbee50081810b92 0x5ac176884909a1 0x2df4190856102ce 0x84421885c91296) (w 0x2cec02e823705f6 0x9ac39d8bab0f02 0x51c2fc87370e72 0x290405d405d8186)))) (q (q (q (w 0x2ee043873f0e5a 0x1cb405d87a10dbd 0x1cfc3a38537049a 0x30c02e8b49010e) (w 0x36c1ad80c080bb 0x1c14304825108ce 0x1b6a05dc47d07fe 0x7c419e852507a2)) (q (w 0x1bb4304825108ce 0x14da060c5a108fa 0x36e0608705030a 0x13dc07682490ac1) (w 0xcf429285d90852 0x16e412884670f82 0x7c439441478c12 0x47c1374147828e))) (q (q (w 0x59e23387c10a4a 0x86c06081470e0a 0x1c9a060c0bb01b6 0x3043b981f102ce) (w 0x1c0405d80db0436 0x1de402e80c30556 0x17637c86f70dea 0x26941ff83b91659)) (q (w 0x168423e8729063a 0x188402483568177 0x160c0dc810d0c92 0x1b5c5ca81d303ae) (w 0xecc0a6889d03f2 0x290405d40c18e02 0x1bdc061805d0182 0x177a05dc0870df6)))))) (q (q (q (q (q (w 0x18342a78515160e 0x52c10a88088183 0x9cc06085450636 0x1c1429b84670a9e) (w 0x30c02e80bb0436 0x8a05dcb490556 0x18340e0854f160e 0x2ec02e80c30e0a)) (q (w 0xc6c1c28a9080bb 0x1834278819b16ca 0x8cc3ed805c8177 0x17637c82c900ba) (w 0x1bd2060c171167d 0x30e0fb805d80ba 0xf0c4ab8a011625 0x10ec2c083a30742))) (q (q (w 0x6d437e8703109a 0x17406186f717e2 0x3bc50140c38e02 0x1bf436b8705180a) (w 0x36e061805d0de6 0x36c36b86230df9 0xd6450440db8186 0x1bf437b87030872)) (q (w 0x36c06187010dae 0x36e100805c8187 0x40438282430dfd 0x1c12080c60f04ea) (w 0x265438081010662 0x7c436d41018dee 0x9940d48722828f 0x11841b283990f06)))) (q (q (q (w 0x3bc30789ab12a6 0x59e5a48b91028e 0x41c19e84f104d9 0x2e443eb82110dfe) (w 0xc640d781b5158e 0x4040b384390c1e 0x17406180db081e 0x1bf437b805d1842)) (q (w 0x24bc29b87048187 0x36e6108b490bc2 0xf0a080c1570f11 0x324382415792fa) (w 0x59c2958c2082cf 0x17602e80c301b6 0x1be2061c1f50e51 0x1fa448a405d80ba))) (q (q (w 0x172432040db86aa 0xb220b5c42d087a 0x1bd202ec6f900ba 0x2f1c37a41719482) (w 0x2b4c06541858dfa 0xe630480388383 0xe40fbcb4903b9 0x2a641448246842b)) (q (w 0x18c1fe821509ea 0x85602e81851482 0x168412883db0249 0xa7c605810c824b) (w 0x245c22181590966 0x21941e2889d03ae 0xbac3828243845a 0x296c3824125824a))))) (q (q (q (q (w 0x9262a78b06848f 0xd7a128cb490dd9 0x28bc12482eb0486 0x854092847d0c1a) (w 0x49637a805d030a 0xff41c880d5093d 0x11f43068a2f0492 0xb2409286f881ab)) (q (w 0x6163dd81258df2 0x1b5a10ac1251459 0x61410a82438c46 0x28b436b41858dfa) (w 0xe40f8822e842b 0xa241e1403980ba 0x1de43824249898e 0x92627b824884d7))) (q (q (w 0x6142ac803904d5 0x1b5a01cc6f5024a 0x35602e870301aa 0x3a449b839d129d) (w 0x1c0c3068a2f072a 0x11f41fe803901aa 0xb240c2805d0b42 0x35610080398df2)) (q (w 0x49637986fd0486 0x23b405180cb04a1 0xe5407484730b26 0x1684117847d07fa) (w 0x49430880870df6 0x35601c805d01aa 0x308406a81f50071 0x1e9a06ac6f90072)))) (q (q (q (w 0x7d4092418581de 0x2241ca41258072 0x183c02e81250592 0xe637c803901aa) (w 0x1bf202ec1710de5 0x1f3c36e4089978e 0x22602e81e10112 0x35601c859f18cd)) (q (w 0x2004420859b0529 0x1ab409684a901c6 0x1bfa071c12909ce 0x167c5b941259652) (w 0x22406a86f482e3 0xac4261408980ba 0x18241c440d58cee 0x7de01c81f7045f))) (q (q (w 0x43c38285f103d1 0x1e8c08c824d09b2 0x28c11781f71122 0xffc40a811301aa) (w 0x147c256847d0b3e 0x35601c84a909ce 0x22406a8a410db5 0x1bfc142870481ab)) (q (w 0x296c3b9410f845e 0x3540878727045e 0xc7206ac0890072 0x139c52080c5026e) (w 0x1c8c142831c821f 0x321408780c51482 0x1bd4044803901aa 0x179452085f881ab))))))) (q (q (q (q (q (q (w 0x4dc38240d581aa 0xe407184e7021f 0x8bc0ee40e381aa 0x44c0d686e68227) (w 0x7e436f8b4903c2 0xe409480e302e2 0x38e37a808901aa 0x7e4206808b021d)) (q (w 0x15240068009025e 0x139c35684d90596 0xe4094859f0952 0x240d687548013) (w 0x35407185f90e7e 0xba004c089010e 0xb5c27680630802 0x22e0e08662805f))) (q (q (w 0x7ba06ac02f0405 0x1b5c434859f0106 0x4a435c8599066a 0xbc16b84ed01aa) (w 0xb2401c80090dea 0xed401e800e8107 0xb5c03d88e70036 0x1bec00dc3fd116e)) (q (w 0x21c01c800909da 0x5743f240098106 0x14f42cf860717b6 0x5e428f8b6a807b) (w 0x183423e8a350b22 0x224164807b94de 0x2601c800909d6 0xe8c0924083932a)))) (q (q (q (w 0x36c1bb86428113 0x20f410c808901ab 0x120422d4089849a 0x2f741d887b70692) (w 0xa1c4fd40e38c16 0x251c29284611682 0x224305859f13f2 0xe42648bdd01c6)) (q (w 0x1c0c04187050012 0xa406b40898dee 0xe4264807501b6 0x22404187030012) (w 0x20a03ac6fd0dee 0xe403a802f0486 0xc6a03ac2c90dfa 0x14f4307807f0342))) (q (q (w 0x16ac230892680ff 0x1c1421c85cb0916 0x15cc0d1836509ee 0x14f427586fd12fe) (w 0xe403a81af0c1e 0xbc02c40758012 0x4fa017c611044a 0x18941b486551606)) (q (w 0x26a41d18b171226 0x6d430187690782 0x55c4f040598e8e 0x1642568101002e) (w 0x1f5c3b987471086 0x6e276801a80b3 0x3245a480590dd9 0x1844112847d0106))))) (q (q (q (q (w 0xbc00d84c90b3e 0xe400480750592 0x28b200dc7bb0013 0x17c007402f8012) (w 0x90c00d405980ae 0x1fa00dc6fd005e 0x183c29e84eb1152 0x8bc382402f835e)) (q (w 0x1bd200dc0390036 0x21c37d801b0ef2 0x2637c80091842 0x50a00dc337150d) (w 0xcd44fd4039870e 0x1d63bf837c80bf 0x1b6a03fc1c30b85 0x1bca041c71917e2))) (q (q (w 0x289440940899002 0x118421483ef14ae 0x3cc1bb89fb0922 0x1c9c39087190e36) (w 0xba2071c3fb075a 0xeb42d0891d14ae 0x86c425410187f6 0x11641e583370f12)) (q (w 0x44e05188b4821f 0x43c34a83ef0202 0x241fd83ad0b42 0x187c0718a2d0b72) (w 0xfba071c0090b42 0xeb42d083990226 0x3cc4fd41018012 0xfec08084610e06)))) (q (q (q (w 0x1bd437b86fd0012 0x38e51686f301c6 0x298434a82ff1239 0x272089c3fb0b42) (w 0x1c640378729045a 0x1e2410b406f8e4e 0x85c03789f10546 0x187c1c1831b0546)) (q (w 0x38c17589410226 0x1b6a037c00907f6 0x38e390871906ea 0x243c44383010505) (w 0x1c0406d837713f6 0x171455c87030dae 0x28aa089c5a10b72 0x3e40da89db06de))) (q (q (w 0x44e08986fc824b 0x3e410e89e10249 0x1d0c36f81258f12 0x38c37a81130e82) (w 0x7642ce40e380de 0x14e423a8a010946 0x14942b084f70656 0x44e209842906ee)) (q (w 0x12940c08b9f08e9 0x281c29c872309ee 0x44c4ad8089048a 0x27ec214841308c2) (w 0x1c6c36d8339121e 0x1c9c39087250e32 0xeb42d083d50bc2 0x38c00485b900de)))))) (q (q (q (q (q (w 0x13dc0c08b088113 0xc0413e821b0a72 0x27ec24884290826 0x38e1bb85b90b8a) (w 0x168437586e9066a 0x195c48d81bc8227 0x2ec45ac86630c5a 0x93c12986050a4a)) (q (w 0x81c3334137849a 0x2dd40d2862d031a 0x13409b892918f2 0xddc07180910092) (w 0x16e400483ad0b42 0x13c33740e381f2 0x44c0718702809f 0x1bdc037861f0112))) (q (q (w 0xcd4171848e8113 0x1bf4037808908c2 0x16c00740898dea 0x1bc36b405380a6) (w 0x2d64002862c80df 0x14945a0813104ee 0xa0c104824d0c02 0x3e44fd8461036a)) (q (w 0x4c622087048227 0x280415f84a515c9 0xcac5ac84750d02 0x180429285611762) (w 0x118420985e1049a 0x18b40c689e2827f 0x12407c892916ea 0x1a045724143809a)))) (q (q (q (w 0x11d45ac84f9068a 0x149443d885d0ac2 0x17fc300876f0b56 0x38c0a1824d027e) (w 0x104c23080910de6 0x1784487837713f6 0xeb42d083d50776 0x1bc07c80890012)) (q (w 0x22643a8c7080df 0x1bf437b806f0e05 0xbfc1f5406f8dea 0xeb42d08a610d2a) (w 0x15c181413f87f2 0x230c1b1834d001e 0xfe41d689c90796 0x1bca0a1c31b0546))) (q (q (w 0x1bd4004813f048e 0x4fc30f83830286 0x1be004806f1282 0x240abc8a10dad) (w 0x1bac02f86de82bb 0x5760ae806e80bf 0x57423081f900bd 0x1bc0fc86e500de)) (q (w 0x1bc1ba81f080bf 0x17e37a86fd00be 0x1bd40fc87dd06bd 0x250430f83830286) (w 0x24037805f027e 0x168442b405f8dfa 0x1fbc12786f280df 0xe0437b816910f6))))) (q (q (q (q (w 0x8b442c88ab04fa 0xb9419e870501e6 0x16841fd891d14ae 0x1bb20aec009075a) (w 0x1bc0ae86db14b6 0x26820aec00900be 0xfec10b87f30632 0x3c611980f082e3)) (q (w 0x1bc0ae81710dad 0x1bd437e800900be 0x54002804e82bb 0x161b389d70122) (w 0x17c382806f0011 0x5407c80f0802b 0x1c8a00ac6fd02ba 0x2dc361800f032a))) (q (q (w 0x29e439386db013a 0x8b43c483f7075a 0xd6c57787050012 0x55c2d08009013e) (w 0x24e439a404f8012 0x256c59b82890566 0x3c38c87a3049a 0x1b7438480b70d86)) (q (w 0x13c39c87370e76 0x2bbc3ce80a314f2 0xfdc1d6836106b6 0x13e2d08009013e) (w 0x2404375821b0081 0x66c159800f016e 0x24ec1e684290496 0x1061d683f714f2)))) (q (q (q (w 0x26044028159112d 0x2dc36f40919272 0xacc020800f05e6 0xa242f080910dfe) (w 0xf3421489590496 0xeb41fb8a791276 0xd8419e87010012 0x1c1400483f7075a)) (q (w 0x3c1a787348083 0x1ce436e855d016e 0x92c21482890082 0x13c382893b079a) (w 0x27c1ad82bb15de 0x17c1fb836114f2 0x3e00483ad0b42 0x5aa020c60b1259))) (q (q (w 0x3a027c7891676 0x2b3437a400f81ae 0x243ce800f0146 0x104382409180be) (w 0x14ac37940418122 0xddc01c81d2813b 0x2de448816d036a 0x72a020c09d0081)) (q (w 0xd6c2ce83f50126 0x251c41484ab04c6 0x16842dc897b0c16 0x2440208705075a) (w 0x13c42940418012 0xbdc2b380c711ca 0xfd433e82bb1666 0xeec2d080a30572))))))))) (q (q (q (q (q (q (q (q (w 0x36c1bb8009075a 0x13c05b87a2809f 0x3c13a85e10e02 0x10437986fd0122) (w 0x24ba007c6f70e06 0xfdc30883990202 0x24400485e1001e 0x244610809103ea)) (q (w 0x3c09f8704801f 0x214403e40418012 0x14ac00486db00aa 0x25bc05180411452) (w 0x3f400780090b42 0x3c0048019027e 0x1f7451486ec8083 0x228437e80a3027e))) (q (q (w 0x16844b780410032 0xfa020c009001e 0xec1a685bf0956 0xfac02089c90286) (w 0xfe44a0813f14ae 0xeb42d0800f0032 0x3144512400f8012 0xeb41fd881514a6)) (q (w 0x221c09b8282807f 0x10606d837701f2 0x1bd2027c0f71875 0x13242d086f30082) (w 0x244b486f70b72 0x1c62020c00f0e06 0x10436b4055804e 0x1bf40078009007e)))) (q (q (q (w 0xa2459b899a807f 0x1bcc3d18873049a 0x10637b87030012 0x1ccc3908a5b0ec5) (w 0xaec04d80a30082 0xfec48e881507de 0x3c4b483ad0b42 0x3c2020c03f0012)) (q (w 0x78c130407d81e6 0x3e457488ab031a 0x1ca438c8aa9045a 0x10436b85e10e4e) (w 0x221c0894091807e 0x352049c0db01f2 0x26e494883d0432 0x24e30f80930de9))) (q (q (w 0x21ec12780050fdd 0x8b40b4814f0702 0x90407c888d1552 0x168404987390ee6) (w 0x1cb2002c009075a 0x244002874714b6 0x3c00489690dae 0x1637e803f0082)) (q (w 0x1c1401fc60b074d 0x143ee800f0012 0x3b402a40058dfa 0x27b419784968083) (w 0x17430881fd08a6 0x223c37987a3049a 0x28c00783ad07ee 0x1600480050f3a))))) (q (q (q (q (w 0x2dca02ac00902ae 0x1402a81290b42 0xbd202ac6f5001e 0x7d402a40919222) (w 0x15610a8005800a 0x1bdc02a80e30de5 0x2400789690dfa 0x243a049c6f50e06)) (q (w 0x1bf437b87030262 0x2402a800f12d2 0x1c12049c0930dea 0x3c01f8377144e) (w 0x3c4b486f70012 0x24c02a86fd0012 0x223c08440558e06 0x1541d683f714f2))) (q (q (w 0x24007800503e2 0x3e00a86f4800b 0x14004806f0065 0x246c44840158dfa) (w 0x7141db89a280ab 0x12ac1a6893b05fa 0x7c4e48a5707d6 0x1bc1d685a107f2)) (q (w 0x240028015001e 0x1bd2007c0151842 0x1bc017870500fa 0x1bf40048005001e) (w 0x7e49280dc801f 0x540f8402f910e 0x2c483400f801e 0x13c42918c970402)))) (q (q (q (w 0x170461b835104ae 0x2642a1890b0bf6 0x6403783ad06c2 0x168404f83f70f3a) (w 0x13ac03d400b8c1a 0x1a402d8078802b 0x30dc0d48105120e 0x9a440082651142)) (q (w 0x264453879d0016 0x29e438b835d0c1a 0xeb400a85a1013e 0x1e2005c3f70032) (w 0xd4409d82b7003a 0x30dc12581050176 0x30842e0893b01a6 0xc542a185fb0016))) (q (q (w 0xd841cd835d0e2e 0x29e404f88a7002a 0x3c306801907ee 0xeb42d0800500de) (w 0xfec36b40058012 0x16e4087400b8012 0xeb437987050012 0x120c240831b0012)) (q (w 0x2c7a005c00b000a 0x314007c6fd066a 0x1423e84610dea 0x544e58704802b) (w 0x2c24184810636 0x8f2005c009000a 0x182c01f837f0956 0xeb42d089cb08b2)))))) (q (q (q (q (q (w 0xc6c004800b0e0a 0x2e00284830902 0x138445985f30d7d 0xf9454f8599038e) (w 0xc6c22c806b07c6 0x2a7a00ac4830902 0x5451289750392 0x1ac0fc805f0252)) (q (w 0xeb44e5845903ea 0x120418d847d0012 0x2c38280050906 0x11f4230800e8017) (w 0x120c240831b1396 0x1fcc37a8009000a 0x120418d80fb08b2 0x1c1400480050906))) (q (q (w 0x1f437e400b8016 0x2c37a800508fa 0x1423e86fc801f 0x3a005c00b0fba) (w 0x1bdc005c00b1842 0xd341b189ce801f 0x294446183cb1276 0xfe44e48a610546)) (q (w 0x3c5308032802b 0x1424184810636 0x54007401d8012 0x241d685a1003a) (w 0x120c240831b08fa 0x1423e86fd000a 0x3e4de89fa800b 0x12d200ac0050e0d)))) (q (q (q (w 0x5d42f7401d9622 0x6445d9403384b6 0x1e5404080d4807f 0x9542da821d041a) (w 0x6d45418847005a 0x964293809a80b7 0x310c2f7405f8f36 0x12ac04640698bd2)) (q (w 0x29345308a150636 0x15340e680a102fe 0x139c260406b875a 0x1e6274856880df) (w 0xc6a03dc2711699 0x184c1c684cb041e 0x2360c7856480fb 0x154a049c0170541))) (q (q (w 0x11c204cc47708f6 0x111c37c409d857e 0x28622386e0813f 0x96c0b78b2502ed) (w 0x2a140548282816f 0x26403e40bb84aa 0x24203ec3f708aa 0x227c45d81b90126)) (q (w 0x24622486910cfe 0x2972037c4a900dd 0x2d0a049c9f30b22 0x26c06d805f04b6) (w 0x3bc14740c78e06 0x7540aa80c681a7 0x31e37e8707036a 0x2d0202acbb300a9))))) (q (q (q (q (w 0x26c01c817502d2 0xe6069877506ee 0x1ada02ac0550cc5 0x106c5e482ef09f6) (w 0x1541858033128a 0x26a404dc1550446 0x6d4580884303aa 0xe43b0876501ab)) (q (w 0x1f0c0074039818e 0x282c19689bc801f 0x31e00780e101be 0x2de0da8175016d) (w 0x1b5a063c0c718e5 0x15201cc7890072 0x53c0b4824f110e 0x2784140883304fa))) (q (q (w 0x37610c8bb281af 0x95442387ff128a 0x82402a40df81f2 0x87406f8775110e) (w 0x3e44f080d70452 0x2c9420d8a0480ab 0x2ecc18589450066 0x8640c881d3043a)) (q (w 0x1d9412a8c2d108e 0x1560da80550ec2 0x211c05b8219007d 0x1bbc1bb825500b6) (w 0xe402a86eb0dca 0x149c5b081528073 0x6d4564837700be 0x21d45a0403f8e06)))) (q (q (q (w 0xfc383405582ea 0x16cc1d4403f824a 0x142c3f789a9094a 0x65c1b483710ac6) (w 0x198c08f8b6102a6 0x6d4564862b0cd6 0x16e29585270f36 0x16a02fc151187d)) (q (w 0x149c3c4805f1482 0xe401f87610eca 0x754063810c807f 0x198c32680db036a) (w 0x1e6c1bb8bb10f12 0x1b94377852700aa 0xe601c803f0dd6 0x33417b802b0169))) (q (q (w 0x6e4441891108d2 0x1a2c31f837703a6 0x7d439d402b8cc6 0xaa01fc0b10e52) (w 0x11ac2f4402b9662 0x21c457a40558a5a 0x75a063c3770056 0x31e1bb80c718c2)) (q (w 0x3e33380ef001d 0x33602680171229 0x31c1c38223001d 0xb3a06bc52f06ee) (w 0x43419386490d0a 0x12cc0ce40db9246 0x75406680db0c3a 0x2bd4232846b0afe))))))) (q (q (q (q (q (q (w 0xe1c01f800f12be 0xfe0d5816106ee 0x16b43f18af50d15 0xe1c06b81ab007e) (w 0xe43818377018e 0x1a2419282ce807f 0x27ec62d8afb08d6 0x3e41bb890f1702)) (q (w 0xfe383803f0e06 0x149c5d8819f0055 0x6ac007402b86ee 0x149c0cf8bb10056) (w 0x2bea007c70306ee 0x243c4fd81610656 0x3c38180f90a4e 0x1bf401c803f0e0e))) (q (q (w 0x308c48b400f8dae 0x240028ade8057 0x1bea007c00f0e0a 0x1f740074039800a) (w 0x10d4048400f8dfa 0x1694544403f906a 0xfdc4348a0e8123 0xa2459380c2818f)) (q (w 0x24406382bb05e6 0xe3c36440cd82ce 0x35e1fb861703ea 0x3341bc81670186) (w 0x278405d8706819b 0xb8453440bb8dea 0x12402687011242 0x1c145b780d10196)))) (q (q (q (w 0x33405d8091018e 0x31e0b386f48177 0x2c9c06b828911a1 0xccc37a80c70e0a) (w 0x2ee00780bb001e 0xa601480d50f11 0x33624380c90e7a 0x278406680290eed)) (q (w 0x9c00787f9090e 0x3341aa802a8053 0x336007870507b2 0x25433c80cf0635) (w 0xaa067c4a909ce 0x52206ac1f510d6 0xcf423d849d0852 0x61c04a85190636))) (q (q (w 0x35425484e7019e 0xf6430b81f50e4a 0x1c1404880e905d6 0x3b400780cd0dea) (w 0x12fa014c0bb0052 0x12a42738b3d0c76 0xa437d40958b4e 0x2ee16987308053)) (q (w 0x1ada066c23901fd 0x1a2c3ea895d1792 0x13fc21a8b5f077e 0x16b447e88351676) (w 0x14ac2d688a3019f 0x3340768707090e 0x203a014c029001e 0xc2c1b4837109b6))))) (q (q (q (q (w 0x1352066c19f0172 0x7c0a98b3f05e2 0x149c1118c73004e 0x34402480ff1876) (w 0x121c06680ff00be 0x23bc0eb401f8a4e 0x9e293805f11ca 0x7e014801f001d)) (q (w 0x2dbc38c85a900d5 0x1c1447a80d708aa 0x1d4202fc3f7075a 0x2d0c0eb406b87b2) (w 0xda40a940d59662 0x35407081ab0422 0x1ac01582930522 0x2d84076805b00be))) (q (q (w 0x121c06685270992 0x2ee42d9809c80bf 0x27629382551266 0xc6267803109a1) (w 0x15ec0e982790f29 0xc604e80310b06 0x1a2013c02700bd 0x2e8433386930062)) (q (w 0x9c37d40318a4e 0x7e00f8029001e 0x1caa013c0bb0eb5 0x1c1a02fc0c903ea) (w 0xbc4551401f803e 0x8b402d868b033e 0x29b459d80d101fe 0x33a034c5ad1146)))) (q (q (q (w 0x16e2d688a300b6 0x16b445181ff0061 0x121c383805b00d2 0xe4014800f003e) (w 0x7e0588704801f 0x3c17580ab0e0d 0xa438880088053 0x2d843644031801e)) (q (w 0x3c58089948073 0x1c94037872280b7 0x1b4c61e873680d3 0x1c6461e86c8813b) (w 0x234414480948157 0x256365873506f2 0x13dc368810700dd 0x8b41e28c3d03ae))) (q (q (w 0x63c29d4095812a 0x22b44748561057a 0x20941e286cb06f2 0x274055809509f2) (w 0x1a204acb011676 0x75c27b84f9020e 0x1a638c822d078a 0xebc42081a707c1)) (q (w 0x15245ab800d025e 0x2cf455b82cb025a 0x167c254820509ce 0x30640e9400d8252) (w 0x13e41e286f4813b 0x1c04034800d0dfe 0xbac580805b012a 0x242f0800f07aa)))))) (q (q (q (q (q (w 0x1c62006c0310052 0x280401f40298082 0x227c04e858309f2 0x3c11c82c1010e) (w 0x36381800d0062 0x23043f78aa30fc5 0x9ec32e8a3915b6 0x1b5a007cb3b0582)) (q (w 0x25d405e400d801a 0x1bf2018c5a916de 0x106379803f81a6 0x80c02dc1030e09) (w 0xa2034c041001a 0xfdc22a8039072e 0x1a7443583c28053 0xa438e80430852))) (q (q (w 0x1c7c3948725181e 0xbac020848700d2 0x1d5a01cc00d0ab2 0x1bea005c7710016) (w 0x143954041802a 0xe402040698e3e 0x41c0d886c68073 0x12402689211896)) (q (w 0x13c06880cb008a 0x1f2c37e80f903c2 0x13e01c800d0e02 0x2dbc483807b0b29) (w 0x184c018809708aa 0xeb41fb800d05d6 0x24409485e10e0a 0xc638081f503c2)))) (q (q (q (w 0x184c37c839f0dfd 0x2c1c17586130046 0x3427581290a7e 0x13c38080310e0a) (w 0x1d72011c6fb0072 0x13ac00a875b007a 0x143ab400b8016 0x8c00540318ee2)) (q (w 0x1d6a005c00d0072 0x2a011c777000a 0x1f2c379852b003e 0x14398400b8456) (w 0x13c40c140398e7a 0xfe01f87f8807b 0x10a4583833d0291 0x7d4014806b0086))) (q (q (w 0x30c006829905d6 0xfc37d800d00b6 0x205c014c0410dea 0x2ddc4b1403f8dfa) (w 0x11c42088ba509ee 0x1f8c3be86930a66 0x121c2d6868b0cce 0x2f0c2c1889e8087)) (q (w 0x186402185350fc6 0x14ac0d78adb1676 0xa4005800d007e 0xa611580410dea) (w 0x3c01fc1db0e09 0x124464400f810e 0x192432786210d02 0x236c01680c08087))))) (q (q (q (q (w 0x160c2c28afd09a6 0xb6160810d03aa 0x1e2459c815507b9 0x2cec57b80ad0fae) (w 0x2bf406084d28093 0x75c0ea82370b06 0x402682f5002e 0x27200bcb3b0582)) (q (w 0x10c016823715aa 0x2cec024817b002e 0xfc57b80870582 0xa400780870ab2) (w 0x19c2005c00b001a 0x1f0c49589bd11b2 0x2e00586d6801b 0x3e3c481550fad))) (q (q (w 0x1c8a006c0f30019 0x1c6c392871f131a 0x6d40be8884802f 0x159c1b588070d16) (w 0x142c4de8861032e 0x19b4334868f0cce 0x2cf437f40298cbe 0xa2016c0170b4e)) (q (w 0x88c5984029830a 0x159a014c029007f 0x54a021c50b00ea 0xeac2c385e318f6) (w 0x2ecc41e8043061e 0x41aa81970786 0x434075897d0006 0x1a640da87d70382)))) (q (q (q (w 0x197c33686690d1e 0x2612021c6630c9a 0x65c1b687ef0b66 0x19b428585610ac6) (w 0x17ba024c65f0ce6 0x5a026c25d08e2 0xc3c026401783ea 0x5c2928049061a)) (q (w 0x197c35486730086 0x1a32021c0290cd2 0x1a4c2c384710742 0x195432d8659094e) (w 0x24a441e82190246 0x261c12c879b0696 0x74a024c5b5036e 0x12400b85250356))) (q (q (w 0xa60148043036e 0x11ac2b183731245 0xcc4a280b70b66 0x1bfa021c52f014e) (w 0xb445f86f3156e 0x17842ac80430e02 0x1ada016c02902ca 0x2dc2b18bc90646)) (q (w 0x4a021c52f128a 0x4340018001016a 0x1a84354864b0c8a 0x155419e81d508e2) (w 0x16cc2f78043002e 0xb418580b90afe 0x156401481650a5e 0xa943c440138bc2)))))))) (q (q (q (q (q (q (w 0x5e0da8a291352 0x19a433389bd085d 0xa60778185007e 0x26c05487f71121) (w 0x6d44d487d70f12 0x160c0c98ae2805b 0x44d4810b0536 0x20431340018006)) (q (w 0x3ac02380cb01ca 0xc7c2b3819715b2 0x11c400e83250652 0x19a435487ef1712) (w 0xfc331865f0cda 0x7611f80ca8007 0x12e2021c4af03a9 0x39c0218583039e))) (q (q (w 0xdf40cb80670ace 0x6e402185668093 0x394313807100e6 0x12456c80eb008e) (w 0x1064209841d053a 0xc3c2d985ed143e 0x1a0c33180010006 0x18bc31e86690d32)) (q (w 0xfc32f866d0cce 0x14b4000c03f0d16 0x9e01387528007 0x2c009802d0005) (w 0x20407240038052 0x32c1e086270896 0x3ac259804700e2 0x7540cb856115b2)))) (q (q (q (w 0x15f45e483411352 0xc342f585ef0afe 0x1a7c336868b0622 0xfc334865f0cc6) (w 0x1ac3a540018002 0xb400180008087 0x600580130052 0x46c4d48999137d)) (q (w 0xe0da803304b6 0x142014c37b0119 0xc4c2bf86391352 0xb52016c51b068e) (w 0x15941b586390c8a 0x34400e802d02d2 0xa40778a291256 0xe297861d0006))) (q (q (w 0x10c38089690ded 0xd042b084b30782 0x1582016c461004e 0x1ada023c4fb138e) (w 0x11c00981d5005a 0x15ec2be85b30bde 0xc18580b90afe 0x2c00980010a5e)) (q (w 0x14ec1a5842e8003 0xe077803f0cd2 0x158c336837b032d 0xfc285865f0ac2) (w 0x1a2001c003030a 0xe00181f5002e 0x9c002805f0ec9 0x278431a40138046))))) (q (q (q (q (w 0x294077802d81a2 0x1e2401485010152 0x7d403481b502ea 0x2c00080130006) (w 0x2aec19f40018dea 0xa60f1808a8007 0xa413c80dd1079 0x2014c1e30f12)) (q (w 0x24943c840018456 0x3bc00b801d13c2 0x19407240178fae 0x191c4df80d9087e) (w 0x24a407781c1005a 0xcc12d811b0b66 0x2c00b8141014e 0xb6109872c802f))) (q (q (w 0xb4439840478fa6 0x1240f580468093 0x1be4380800b002e 0x11844e1883c802f) (w 0x5c31187f8808f 0x12604b86fc802f 0x13639681030e81 0xa2442783c70d9d)) (q (w 0x13e16b80eb0056 0x28c05c80470065 0x13c0e080cb0cc6 0x1e2410d80490086) (w 0x13416b84eb007e 0x1c92019c7050e02 0x1c82023c73703ea 0x286a024c73303ea)))) (q (q (q (w 0x1bd453a81af0532 0x1241fe80190722 0x11c275802d05ae 0x1c0c00b80270066) (w 0x5e02080010016 0xfd2016c8690fa5 0xa2403c830515ce 0x74c1e084290436)) (q (w 0x24840dc8085058a 0x740228b0d0146 0xb437c80d10196 0x1bdc38282d709d6) (w 0x1c0c38086fb0122 0x342016c0f90166 0xcfc022806104ce 0x1d8427688b71576))) (q (q (w 0x80a019c7450eb2 0x1bf2023c27503c2 0x22e402c40198032 0x1bcc37e83fd07ce) (w 0xcc37b82d709d6 0xb438080470df6 0xb600b80010016 0xce3ac80050ee9)) (q (w 0x2494129818b0c69 0x27840688029003a 0x319c034401d81f2 0x7601885a5003a) (w 0x2b4412682df18f1 0xc413a801d0eba 0xa340228878803b 0x1bf4002874907ce)))))) (q (q (q (q (w 0xa9a014c02318b2 0x1cfc3ae8009011e 0x7437e8c590052 0xc4011803309d6) (w 0x40058017005a 0x1fe2000c00f003e 0x20b2000c0010456 0x3c05480a513c2)) (q (w 0x2b2451480ef007e 0x43fc8041036a 0x1d0200bc22b05b6 0x6600c872d04be) (w 0x3841aa82c513bd 0x1e240da81c10056 0x3c564803f0cc6 0x1fe400c8043036a))) (q (q (w 0x21c003806a801f 0x3c00cc67b004e 0x3c0098038801f 0x1f32007c01907aa) (w 0x24cc0e885ef0af6 0x8ac007401384aa 0x1c14000800b002e 0x2e2798a488003)) (q (w 0x8ac000852b0ff1 0x3e00487068003 0xb9a000c0010dad 0x169405f8139076a) (w 0x5e451a401787fa 0x18c27680028033 0x11fc00c4003916e 0x66306815b070a)))) (q (q (q (w 0x7e4000820100b9 0x52c03f80018002 0x48416683c9055e 0x42d284a90b6e) (w 0x9540768172803b 0x9e0008c20803f 0x13cc16c8057060d 0x4154803b07f2)) (q (w 0x1c34044827e8053 0x3612a8335001a 0x1ba40068c210db9 0x1bbc03e801d0dca) (w 0x1b8c01486df000a 0xbe2006c001000e 0x149c12a86c50146 0xcd43e18a7c8057))) (q (q (w 0x1bac372851b100e 0x1437786dd04aa 0x1ba2016c0070dc6 0x2640158a570b4a) (w 0x2bb422a83f71276 0x1bbc1d686dd005a 0x1bac00386e3000a 0x1b7c0068c210002)) (w 0x1c1400386e30052 0x29ec0a3800114f6 0x58002 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53),(1,1040455223410761881),(2,125908376584216),(3,16980287575),(4,2089172),(5,1062975420436652196),(7,1736830),(9,2576138397605417946854069002158124),(10,1761406),(11,76775645023141756283838665),(12,9408924972660920459489),(13,1135039063399112893),(14,1085494519158989013),(15,571997289212993561),(16,70126147164364328548991125),(17,138546921832534),(18,38387896282753508818911248),(19,193),(20,125908511531209),(21,65289926931160952537096247),(23,1823997984950714393),(26,130300651741281),(27,626470506219318860588716105780),(28,105561572687936),(30,9445872508951535780004),(32,1032278),(41,9799082121),(42,572024230469443663),(52,100064014549046),(54,70126220505428727356121113),(55,129757876101284),(59,4686035998007196393489),(65,819690320177823768),(73,77380587593332633129156772),(79,14228103261),(80,954846692275626008),(87,628947897750361596845895303334),(89,572010483352526873),(99,123703380148279),(100,139103321989175),(105,572010483889397785),(122,4685981937217938071569),(136,1085497268072390708),(138,70126147164345635039248436),(139,70126147164364874680680500),(153,508967235394977837),(154,68727664713793),(177,1753300),(196,4685936913317500477465),(205,15369281588),(223,633901773564567415396318699572),(239,846774597487591476),(242,4058747614811174461495),(248,1499188),(249,12282175540),(253,3800421132488084480022),(261,38084963779533401053650969),(275,69827377897573),(282,1139543212379906100),(285,68727060791341),(292,8560320664683168890965),(342,4685968437415044980791),(355,1044961022799544372),(395,38388006891179600975142974),(413,572019281995743270),(417,132506520821832),(419,572024230469156911),(425,4095636583414302564358),(453,4612235519709502054470),(489,1015895),(495,67625804152854),(728,68726725025851),(742,563017027993190445),(785,53332018651161),(789,213858904293420),(792,309513120482948917892873568300),(817,217707194990636),(826,14905478154053365456928),(856,33853944789827131569438764),(858,77380660758732454326886425),(859,3542202753600629358668),(866,572017630178107414),(958,69827377741886),(962,69825297276990),(963,1035911484024823841),(966,463922444504735766),(969,47832447057945),(970,572024230469492798),(973,69826370822199),(988,8117540287063797211188),(996,977365238222078024),(997,1499200),(1007,4295393304),(1009,69827377872958),(1013,4686036006802416959543),(1015,3320765255823988736044),(1018,572019282331312175),(1023,571992890495336480),(1032,1031448024424554697),(1038,571992890495352870),(1043,572008834085085222),(1047,139100905914420),(1055,486444291267928132),(1058,69827377856604),(1064,8855464076159572877366),(1071,4686036006805437079607),(1098,391851654649405462),(1112,8389304402),(1122,9335065929424986906676),(1128,508946894630887441),(1130,121504558719036),(1133,463918595878494230),(1136,572025879736934494),(1149,1135007166018068534),(1151,1135033556780195901),(1152,959370085729984564),(1164,574473397201542205999301558324),(1165,1787959290313760772),(1177,572024230267854903),(1186,69822679752751),(1189,37782363340203724858834988),(1227,572024229395554336),(1241,50583642480708),(1243,1842040971433844782),(1263,2089231806845254059076751080964100),(1302,1253428),(1315,574468863618817452035002777672),(1322,572025878461554743),(1333,35738289143833),(1334,572025879736934462),(1341,153),(1345,571992890495352854),(1369,38386715538020300621275180),(1370,563012082338439193),(1373,123709689569481),(1378,2576175538829759720132764454305838),(1391,16980295893),(1400,572024230469533775),(1411,139103322218702),(1418,4649011904371877331020),(1428,55531042127945),(1453,4095609582160590848076),(1454,28715419661567709145317420),(1459,572025879736991852),(1466,436884902143983641),(1471,69827377856572),(1473,4686036006804967137335),(1479,17531453733450004876681220),(1481,572024229798355023),(1490,68726725271643),(1500,572019281995808830),(1526,24),(1528,12953264180),(1534,13429788191944442880044),(1552,1581108),(1557,562985691710447648),(1571,47833118335001),(1605,53332152868889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2716604 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x102006c0290ded 0x343828007003e 0x32437a402d800a 0x3438280d30dfa) (w 0xe2002c02d000a 0x1c01680051842 0x7c2002c0010e0a 0x104435b40078002)) (q (w 0x1c379400d86e2 0x1c1456f8005005b 0x184c2788092800b 0x2462018c0010336) (w 0x13cc40884031576 0x130a019c0010552 0x1714273806f0036 0x6e000819b000a))) (q (q (w 0x173403b8c2b0049 0x16b412a8b7501f2 0x1d640148744804b 0x154562403b8686) (w 0xfe2d6874116ce 0xfc00584f716cd 0x149c470825904b6 0x40cd800514da)) (q (w 0xfe013872c8017 0xa601487410166 0xa439f84f3148d 0xec0cd84ad0016) (w 0x1bd2005c0410002 0x30845f68005004a 0x16b45c980258002 0x265a014c6fd000a)))) (q (q (q (w 0x31400e80250f0e 0xa400285ad17da 0x2cc0138738804b 0x1d82012cbed004a) (w 0xa4012875f003a 0x1d5c01a806e803b 0x66c014801d0ea6 0x760208001000a)) (q (w 0x2c37e8ab50009 0x2fb46458bed003a 0x954020400b8dfa 0x1bd4002823314d6) (w 0x1d1200ec02717da 0xd4a012c3430066 0x17340f681bb0586 0x9544998a83112a))) (q (q (w 0xa605685ad0312 0x13c438380190e01 0x1401280290416 0x3843c94029890e) (w 0x1bc27b884516fe 0x66c00281890e6e 0x1ad439b40358002 0xd439e80190c1a)) (q (w 0x9427880270052 0x2c5f6801d0e06 0x9601986f6803b 0x2e9427b806f11fd) (w 0x26dc29686a908e2 0x29544998a6d068e 0x17142d682550fd6 0xa600080050336))))) (q (q (q (q (w 0x102017c02f0ce9 0x1bd2014c4870052 0xa60148035804e 0x1bdc11980ed005d) (w 0x217a017c0050066 0x62438084e700da 0x960028029004a 0x4f40298c210d95)) (q (w 0x45c468815f0256 0xcdc48082890a42 0x139c037801b058e 0x66c00285c50952) (w 0x2c5200dc0010ab2 0xf7c1c583a50a52 0x1e340fd88db03ca 0x1cda01dc0ad0582))) (q (q (w 0xfc00d803b1842 0xcc014802f004a 0x140058487003a 0x2112002c00117da) (w 0x23ec46a400b8892 0x1b6c04180690f72 0x7ca00dc0010b8a 0x14379401d8002)) (q (w 0x9244224005800e 0xa600286f8804b 0xa2007c005001d 0xbe3798bed0c46) (w 0x40028a2d0dc1 0x411a87048067 0x2c1c1c281be8077 0x29ec37286130062)))) (q (q (q (w 0x77a01fc001005e 0x43ef40438002 0x11e000882e808b 0x442024c0010229) (w 0x4462404d8002 0xde0008036809f 0x66a028c001058d 0x45f840538002)) (q (w 0x600081be80ab 0xfc02bca7b0dd5 0x1ac42d8403f8e0a 0x9422184311296) (w 0x1f8c29a85330b9a 0x2437785ad095a 0x1bbc0298255000a 0x29ec00284f10012))) (q (q (w 0x260228033007e 0x15a01fc02f0df9 0xec38040098012 0x211427b804c8077) (w 0x138c00c86ef0142 0x1401d8a7b0dd2 0x26381803f0012 0xc458383850001)) (q (w 0xdc58340018c26 0x1c143098031007a 0x6627880530722 0xc62d984130bd9) (w 0x184c01e821b14d5 0x6400f80530e8e 0x241ea802304aa 0x92004c03f0002)))))) (q (q (q (q (q (w 0xbc00286f9062e 0x14c1ea801984aa 0x2600a800909e2 0x2400ac00502c5) (w 0x94002809e8013 0xa427880530047 0x601f80010e0a 0x2400080270071)) (q (w 0x31c01f400187aa 0x1c0c00080148013 0xa4c4ef40018de6 0xf0c11d85850746) (w 0x1d3a012c4471162 0x401f83ff0056 0xac3744029800a 0x40228a7b07fa))) (q (q (w 0x1f240154037807e 0xe61ea86df0e5a 0x1abc2b08bfd0779 0x1fbc31583710516) (w 0x15f42d982bf023a 0x4cc3ca8bb90676 0xee293879b04aa 0x3242568039018e)) (q (w 0x43828037007e 0xde380802f0066 0x207402381b30085 0x149426c8119024e) (w 0x29ec14486dd055a 0x5c27380510042 0x1401b84a90b4a 0x14c2f080010ab2)))) (q (q (q (w 0xcc01f87050192 0x16b409a80288067 0x112014c0550dea 0xcc01486e91706) (w 0x14bc31840298002 0x21145bf8af1029a 0x13dc19b852116ce 0x29ec26086e1008a)) (q (w 0xa425484e700a2 0x1401985c50b5a 0xa602980010ab2 0xce1fe802b0e01) (w 0xde000803f018e 0x9c00280230e5d 0x14c27980370032 0xec009402387aa))) (q (q (w 0xcec09986f9023a 0x1425682551706 0x24009c0010a4e 0x9c397400987aa) (w 0x9437b4037800a 0x29b412d85270f36 0xf540098009006e 0x1c0401480230002)) (q (w 0xc6c00688268013 0xaec16e811905e6 0x149429684d709b2 0x2e3a006c5a507aa) (w 0x3409986c50f36 0x1bdc06382550fea 0xa2427b8029005e 0x130419b82b50022))))) (q (q (q (q (w 0x178400b800500a6 0x1440008559007e 0x3600484a909ce 0x10c45788ab303cd) (w 0x64422872f0886 0x46400085ad000a 0x53402480af0366 0x342e28521028a)) (q (w 0x130402884f7066e 0x5c2738021004e 0x14c00484a90b4a 0x17840008559000a) (w 0x3c00a83d5007e 0x1bca000c0070de6 0x1bf45f686f50166 0x66402580d0800b))) (q (q (w 0x198c315891b0cd6 0x25140a8821f0196 0x2612a87ff04fa 0x24ca002c0070009) (w 0x2ca42be878516b6 0x3612a84450062 0x12007c0010dfd 0x13ec41f4005804e)) (q (w 0x3b40044011852e 0xeb41fb801a8013 0x141400540138e3e 0xb40048bec8017) (w 0xc0024009806a 0x14b435b87848007 0xab400889b3077a 0xc37b8291001a)))) (q (q (q (w 0x95437c802b0e02 0x1bcc36b804f07fe 0x1424386ff0df6 0xe00087050012) (w 0x884118894b0e39 0x2dfc009852f0a5a 0x14428884516ce 0x400180090ab2)) (q (w 0x8841188b5c801b 0x2c3be852f0a5a 0x13e44228b6716fe 0x3412a8a7b0dce) (w 0x7400080090006 0x13b418440018dae 0xcc1c9806105ae 0x1b1c004800507fa))) (q (q (w 0x1bda001c00901ea 0x1bcc0008003003e 0x31c000c6fb000e 0x43e586f3000a) (w 0x3c11380088003 0xc1e980010007 0x311c37940018082 0x1bd4003800117da)) (w 0x4e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h20 h28 h44 h52 h58 h59 h60 h64 h79 h92 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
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
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2716604 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u92 (R u84 Z1437 84) 92),Z2258,Z3261⟩,⟨(R u1 Z417 1),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2420,Z3639⟩,⟨Z822,Z1865,Z2768,(R (R Z3974 u15 15) u79 79)⟩,⟨(R u85 Z1169 85),Z2042,(R u57 Z2926 57),(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1504,(R u101 Z2310 101),Z3317⟩,⟨(R Z506 u78 78),(R Z1737 u33 33),Z2487,Z3752⟩,⟨(R (R Z957 u17 17) u20 20),(R u37 Z1907 37),(R Z2803 u117 117),Z4056⟩,⟨Z1216,(R u57 Z2070 57),(R u121 Z3037 121),Z1216⟩⟩,⟨⟨(R u65 Z130 65),Z1539,(R u14 Z2345 14),Z3427⟩,⟨(R Z559 u79 79),Z1773,(R Z2589 u122 122),Z3868⟩,⟨(R u21 Z1050 21),(R u37 Z1960 37),Z2839,Z4105⟩,⟨(R u121 Z1265 121),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z3144 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u84 Z186 84),(R Z1579 u15 15),Z2382,Z3519⟩,⟨(R u14 Z687 14),Z1811,Z2646,Z3929⟩,⟨(R u85 Z1109 85),(R u101 Z2000 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4137⟩,⟨Z1341,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3211,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1456 21),Z2267,Z3293⟩,⟨(R u65 Z434 65),Z1712,Z2439,Z3649⟩,⟨Z901,Z1869,(R Z2777 u53 53),Z4034⟩,⟨Z1182,Z2048,(R u121 Z2935 121),Z1182⟩⟩,⟨⟨(R u1 Z91 1),Z1511,Z2329,Z3322⟩,⟨Z520,Z1752,(R u121 Z2516 121),Z3757⟩,⟨(R u84 Z971 84),(R u37 Z1912 37),Z2812,Z4063⟩,⟨(R u84 Z1221 84),(R u57 Z2083 57),(R u121 Z3041 121),(R u84 Z1221 84)⟩⟩,⟨⟨Z150,(R Z1549 u78 78),(R u14 Z2349 14),Z3488⟩,⟨(R (R (R Z587 u10 10) u44 44) u140 140),Z1785,Z2594,Z3902⟩,⟨(R u85 Z1066 85),(R u37 Z1971 37),Z2849,Z4113⟩,⟨(R u121 Z1277 121),Z2161,Z3178,(R u121 Z1277 121)⟩⟩,⟨⟨Z285,Z1592,Z2388,Z3525⟩,⟨Z777,(R Z1817 u97 97),Z2679,Z3933⟩,⟨(R u21 Z1131 21),Z2017,Z2887,Z4146⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2215,(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1481 85),Z2276,Z3300⟩,⟨(R u65 Z443 65),Z1726,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u84 Z924 84),(R u37 Z1879 37),Z2792,Z4042⟩,⟨Z1196,Z2054,(R u121 Z2939 121),Z1196⟩⟩,⟨⟨(R u1 Z104 1),Z1515,Z2335,Z3327⟩,⟨Z532,Z1757,Z2551,Z3816⟩,⟨(R u92 (R u84 Z1017 84) 92),(R u101 Z1933 101),Z2816,Z4069⟩,⟨(R u84 Z1227 84),(R u121 Z2100 121),(R u57 Z3112 57),(R u84 Z1227 84)⟩⟩,⟨⟨(R Z164 u20 20),Z1557,Z2361,Z3496⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1796,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3910⟩,⟨(R u21 Z1078 21),(R u101 Z1985 101),(R Z2854 u117 117),Z4122⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2168 u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z365,(R Z1603 u79 79),(R Z2404 u15 15),Z3560⟩,⟨(R u14 Z792 14),Z1825,(R u84 Z2686 84),(R (R Z3964 u15 15) u79 79)⟩,⟨(R u21 Z1142 21),Z2023,Z2906,Z4153⟩,⟨(R u92 (R u84 Z1422 84) 92),Z2220,Z3239,(R u92 (R u84 Z1422 84) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1496,(R u37 Z2287 37),Z3310⟩,⟨Z495,Z1730,Z2483,Z3696⟩,⟨Z936,(R u101 Z1895 101),Z2796,Z4050⟩,⟨(R Z1205 u20 20),Z2060,(R u121 Z2943 121),(R Z1205 u20 20)⟩⟩,⟨⟨(R u65 Z125 65),(R u14 Z1519 14),Z2341,Z3359⟩,⟨Z547,(R Z1763 u97 97),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3823⟩,⟨(R u92 (R u84 Z1030 84) 92),(R u101 Z1939 101),(R Z2830 u53 53),Z4075⟩,⟨(R u57 Z1245 57),(R Z2112 u97 97),(R u121 Z3132 121),(R u57 Z1245 57)⟩⟩,⟨⟨Z178,Z1566,Z2372,Z3503⟩,⟨(R (R Z644 u5 5) u15 15),Z1800,Z2642,Z3923⟩,⟨(R u21 Z1083 21),(R u101 Z1995 101),Z2859,Z4129⟩,⟨(R u92 Z1315 92),Z2188,(R Z3206 u122 122),(R u92 Z1315 92)⟩⟩,⟨⟨Z402,Z1609,Z2411,Z3612⟩,⟨Z796,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2764,(R (R Z3970 u15 15) u79 79)⟩,⟨(R u85 Z1156 85),Z2030,Z2911,(R u85 Z1156 85)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z2251,Z3257,(R u92 (R u84 Z1428 84) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R u92 Z1443 92) u124 124),Z2260,Z3262⟩,⟨(R u1 Z420 1),(R u92 Z1638 92),Z2425,Z3641⟩,⟨Z823,Z1866,Z2769,(R (R Z3977 u15 15) u79 79)⟩,⟨(R u85 Z1170 85),Z2043,(R u57 Z2927 57),(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u14 Z1506 14),(R u101 Z2311 101),Z3318⟩,⟨Z512,Z1749,Z2488,Z3754⟩,⟨(R (R Z959 u17 17) u20 20),(R u37 Z1908 37),(R Z2804 u117 117),Z4057⟩,⟨Z1217,(R u57 Z2074 57),(R u121 Z3038 121),Z1217⟩⟩,⟨⟨Z139,Z1541,Z2346,Z3428⟩,⟨(R Z560 u79 79),Z1774,(R Z2591 u122 122),Z3872⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1961 37),Z2840,Z4107⟩,⟨(R u121 Z1268 121),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u121 Z3150 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u84 Z187 84),Z1583,Z2383,Z3521⟩,⟨(R (R u14 (R Z692 u10 10) 14) u142 142),(R Z1813 u97 97),Z2674,Z3930⟩,⟨(R u85 Z1111 85),Z2009,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4139⟩,⟨Z1352,Z2201,Z3226,Z1352⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1462 21),(R Z2272 u124 124),Z3294⟩,⟨(R u65 Z437 65),Z1723,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3651⟩,⟨Z903,Z1870,(R Z2778 u53 53),Z4035⟩,⟨Z1190,Z2049,(R u121 Z2936 121),Z1190⟩⟩,⟨⟨(R u1 Z92 1),(R u14 Z1512 14),Z2330,Z3323⟩,⟨Z521,Z1753,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3767⟩,⟨(R u84 Z972 84),(R u37 Z1913 37),Z2813,Z4064⟩,⟨Z1222,(R Z2086 u33 33),Z3105,Z1222⟩⟩,⟨⟨Z152,(R Z1552 u78 78),Z2350,Z3489⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R Z1787 u33 33),Z2610,Z3903⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1972 37),Z2850,Z4115⟩,⟨(R Z1282 u81 81),(R Z2164 u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z1282 u81 81)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1597,Z2390,Z3545⟩,⟨(R u14 Z788 14),Z1818,(R u84 Z2680 84),Z3936⟩,⟨(R u21 Z1133 21),Z2019,Z2888,Z4147⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2217,(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1482 85),(R u37 Z2278 37),Z3304⟩,⟨(R u65 Z446 65),Z1727,Z2465,Z3668⟩,⟨(R u84 Z925 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2793,Z4043⟩,⟨Z1197,Z2055,(R u121 Z2940 121),Z1197⟩⟩,⟨⟨(R u65 Z116 65),(R u14 Z1516 14),(R u14 Z2336 14),Z3328⟩,⟨(R Z533 u15 15),Z1758,Z2560,Z3817⟩,⟨(R u92 (R u84 Z1023 84) 92),(R u101 Z1934 101),Z2823,Z4070⟩,⟨Z1235,(R u121 Z2102 121),(R u57 Z3117 57),Z1235⟩⟩,⟨⟨(R u84 Z173 84),Z1558,Z2366,Z3498⟩,⟨Z592,Z1797,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3911⟩,⟨(R u21 Z1080 21),(R u101 Z1986 101),(R Z2855 u117 117),Z4124⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R Z2169 u122 122),Z3200,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z366,(R Z1604 u79 79),(R Z2406 u15 15),Z3608⟩,⟨(R u14 Z793 14),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u84 Z2689 84),(R (R Z3965 u15 15) u79 79)⟩,⟨(R u21 Z1143 21),Z2025,Z2907,Z4163⟩,⟨(R u92 Z1423 92),Z2221,Z3245,(R u92 Z1423 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1500,(R u37 Z2290 37),(R Z3313 u124 124)⟩,⟨Z500,Z1732,Z2484,Z3703⟩,⟨Z953,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2797,Z4053⟩,⟨(R u84 Z1213 84),Z2061,(R u121 Z2944 121),(R u84 Z1213 84)⟩⟩,⟨⟨(R u65 Z127 65),(R u14 Z1520 14),(R u14 Z2342 14),Z3375⟩,⟨Z548,Z1765,Z2574,Z3825⟩,⟨(R u92 (R u84 Z1035 84) 92),(R u101 Z1941 101),(R Z2832 u53 53),Z4077⟩,⟨(R u57 Z1248 57),Z2117,(R u121 Z3137 121),(R u57 Z1248 57)⟩⟩,⟨⟨(R u84 Z179 84),Z1571,(R Z2377 u78 78),Z3505⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1801,Z2643,Z3924⟩,⟨(R u21 Z1085 21),(R u101 Z1996 101),Z2862,Z4131⟩,⟨(R u92 Z1325 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3207 u122 122),(R u92 Z1325 92)⟩⟩,⟨⟨Z403,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2413,Z3613⟩,⟨Z797,Z1845,Z2765,(R (R Z3971 u15 15) u79 79)⟩,⟨(R u85 Z1157 85),Z2031,(R u57 Z2923 57),(R u85 Z1157 85)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z2253,Z3258,(R u92 (R u84 Z1431 84) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1449 21),Z2262,Z3263⟩,⟨(R u1 Z421 1),(R u92 Z1644 92),(R Z2434 u79 79),Z3642⟩,⟨(R (R Z824 u78 78) u79 79),Z1867,Z2770,(R (R Z3979 u15 15) u79 79)⟩,⟨(R u85 Z1171 85),Z2045,(R u57 Z2928 57),(R u85 Z1171 85)⟩⟩,⟨⟨Z88,Z1507,(R u101 Z2316 101),Z3319⟩,⟨Z515,Z1750,(R u57 Z2490 57),Z3755⟩,⟨(R u84 Z967 84),(R u37 Z1910 37),Z2806,Z4058⟩,⟨(R u84 Z1219 84),(R u57 Z2076 57),(R u121 Z3039 121),(R u84 Z1219 84)⟩⟩,⟨⟨Z141,Z1544,(R u14 Z2347 14),Z3430⟩,⟨Z565,Z1775,(R Z2592 u122 122),Z3895⟩,⟨(R u85 Z1060 85),(R u37 Z1969 37),Z2841,Z4110⟩,⟨(R u121 Z1271 121),Z2144,Z3158,(R u121 Z1271 121)⟩⟩,⟨⟨(R u14 Z262 14),Z1586,Z2385,Z3522⟩,⟨(R (R u14 (R Z693 u10 10) 14) u142 142),(R Z1814 u97 97),Z2676,Z3931⟩,⟨Z1129,Z2011,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4140⟩,⟨Z1358,Z2203,Z3227,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1470 u157 157),(R Z2273 u124 124),Z3298⟩,⟨(R u65 Z440 65),Z1724,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3661⟩,⟨(R (R Z906 u17 17) u20 20),(R u37 Z1873 37),Z2790,Z4038⟩,⟨Z1191,Z2051,(R u121 Z2937 121),Z1191⟩⟩,⟨⟨(R u1 Z102 1),Z1513,Z2332,Z3325⟩,⟨Z522,Z1754,Z2541,Z3774⟩,⟨Z980,(R Z1931 u166 166),Z2814,Z4067⟩,⟨Z1223,(R u121 Z2093 121),(R u57 Z3106 57),Z1223⟩⟩,⟨⟨Z156,Z1553,Z2356,Z3491⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R Z1788 u33 33),Z2613,Z3908⟩,⟨Z1076,(R u37 Z1974 37),Z2852,Z4116⟩,⟨Z1288,(R Z2166 u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190),Z1288⟩⟩,⟨⟨Z333,(R Z1600 u79 79),Z2394,Z3546⟩,⟨(R u14 Z789 14),Z1819,(R u84 Z2683 84),Z3938⟩,⟨(R u21 Z1140 21),Z2021,Z2899,Z4150⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2218,(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1487 85),(R u37 Z2281 37),Z3305⟩,⟨(R u65 Z449 65),Z1728,Z2470,Z3670⟩,⟨Z927,(R u101 Z1889 101),Z2794,Z4046⟩,⟨Z1202,Z2056,(R u121 Z2941 121),Z1202⟩⟩,⟨⟨(R u65 Z117 65),(R u14 Z1517 14),(R u14 Z2339 14),Z3351⟩,⟨(R Z538 u15 15),(R Z1760 u97 97),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3820⟩,⟨(R u84 Z1027 84),(R u101 Z1936 101),Z2824,Z4071⟩,⟨(R u57 Z1239 57),(R u121 Z2106 121),(R u57 Z3118 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z176,Z1560,Z2367,Z3500⟩,⟨(R u92 Z597 92),Z1798,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3916⟩,⟨(R u21 Z1081 21),(R u101 Z1987 101),(R Z2856 u117 117),Z4125⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2170,Z3204,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z372,Z1606,(R Z2408 u15 15),Z3610⟩,⟨Z794,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u84 Z2692 84),(R (R Z3966 u15 15) u79 79)⟩,⟨(R u21 Z1144 21),Z2026,Z2909,Z4164⟩,⟨(R u92 (R u84 Z1425 84) 92),Z2222,Z3247,(R u92 (R u84 Z1425 84) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1501,(R u37 Z2291 37),(R Z3315 u124 124)⟩,⟨Z501,(R Z1734 u33 33),Z2485,Z3706⟩,⟨Z954,Z1905,Z2798,Z4054⟩,⟨(R u84 Z1214 84),Z2064,(R (R u121 Z2945 121) u122 122),(R u84 Z1214 84)⟩⟩,⟨⟨(R u65 Z128 65),Z1530,Z2343,Z3378⟩,⟨Z554,Z1770,Z2579,Z3854⟩,⟨(R u84 Z1038 84),Z1958,Z2837,Z4078⟩,⟨(R u57 Z1251 57),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3138 121),(R u57 Z1251 57)⟩⟩,⟨⟨Z182,(R Z1574 u15 15),(R Z2379 u78 78),Z3506⟩,⟨(R u14 Z681 14),Z1808,Z2644,Z3925⟩,⟨(R u85 Z1104 85),(R u101 Z1997 101),Z2863,Z4132⟩,⟨(R u92 Z1328 92),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3209 u122 122),(R u92 Z1328 92)⟩⟩,⟨⟨Z405,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2414,Z3632⟩,⟨Z820,Z1846,Z2766,(R (R Z3972 u15 15) u79 79)⟩,⟨(R u85 Z1159 85),Z2033,(R u57 Z2924 57),(R u85 Z1159 85)⟩,⟨(R u92 Z1432 92),Z2254,Z3259,(R u92 Z1432 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1452 21),Z2264,Z3292⟩,⟨(R (R Z429 u10 10) u137 137),Z1656,Z2435,Z3644⟩,⟨Z883,Z1868,(R Z2776 u53 53),(R (R Z3980 u15 15) u79 79)⟩,⟨Z1180,Z2046,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1180⟩⟩,⟨⟨(R u1 Z90 1),(R u14 Z1510 14),Z2325,Z3321⟩,⟨Z516,Z1751,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3756⟩,⟨(R u84 Z969 84),(R u37 Z1911 37),Z2811,Z4061⟩,⟨(R u84 Z1220 84),(R u57 Z2080 57),(R u121 Z3040 121),(R u84 Z1220 84)⟩⟩,⟨⟨Z146,(R Z1547 u78 78),(R u14 Z2348 14),Z3445⟩,⟨Z570,Z1782,(R Z2593 u122 122),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u85 Z1062 85),(R u37 Z1970 37),Z2842,Z4112⟩,⟨(R u121 Z1274 121),Z2147,Z3168,(R u121 Z1274 121)⟩⟩,⟨⟨(R Z270 u5 5),Z1588,Z2387,Z3524⟩,⟨(R (R u14 (R Z696 u10 10) 14) u142 142),(R Z1815 u97 97),(R u84 Z2677 84),Z3932⟩,⟨(R u21 Z1130 21),Z2016,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4141⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2211,Z3231,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1475 85),(R Z2275 u124 124),Z3299⟩,⟨(R u65 Z441 65),Z1725,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663⟩,⟨(R u84 Z922 84),(R u37 Z1875 37),Z2791,Z4040⟩,⟨Z1192,Z2052,(R u121 Z2938 121),Z1192⟩⟩,⟨⟨(R u1 Z103 1),(R u14 Z1514 14),(R u14 Z2333 14),Z3326⟩,⟨Z528,Z1755,Z2548,Z3810⟩,⟨Z982,(R u101 Z1932 101),Z2815,Z4068⟩,⟨(R u84 Z1226 84),(R u121 Z2096 121),(R u57 Z3111 57),(R u84 Z1226 84)⟩⟩,⟨⟨Z159,Z1554,Z2358,Z3495⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1791 u33 33),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3909⟩,⟨(R u21 Z1077 21),(R Z1983 u167 167),(R Z2853 u117 117),Z4117⟩,⟨Z1293,(R Z2167 u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190),Z1293⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z1602 u79 79),Z2399,Z3547⟩,⟨(R u14 Z790 14),Z1822,Z2685,Z3939⟩,⟨(R u21 Z1141 21),Z2022,Z2901,Z4152⟩,⟨Z1393,Z2219,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1393⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1490 85),(R u37 Z2284 37),Z3306⟩,⟨Z489,Z1729,Z2482,Z3690⟩,⟨Z929,(R u101 Z1891 101),Z2795,Z4049⟩,⟨(R Z1203 u20 20),Z2057,(R u121 Z2942 121),(R Z1203 u20 20)⟩⟩,⟨⟨(R u65 Z118 65),Z1518,Z2340,Z3352⟩,⟨Z542,(R Z1761 u97 97),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3821⟩,⟨(R u92 (R u84 Z1029 84) 92),(R u101 Z1937 101),(R Z2829 u53 53),Z4072⟩,⟨(R u57 Z1242 57),(R u121 Z2109 121),(R Z3129 u53 53),(R u57 Z1242 57)⟩⟩,⟨⟨(R u84 Z177 84),Z1562,Z2369,Z3501⟩,⟨(R u92 Z603 92),Z1799,Z2641,(R (R Z3919 u15 15) u79 79)⟩,⟨(R u21 Z1082 21),(R u101 Z1988 101),(R Z2858 u117 117),Z4126⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2181,(R Z3205 u122 122),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z400,Z1608,Z2409,Z3611⟩,⟨Z795,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2753,(R (R Z3969 u15 15) u79 79)⟩,⟨(R Z1154 u151 151),Z2028,Z2910,Z4167⟩,⟨(R u92 Z1426 92),Z2250,Z3252,(R u92 Z1426 92)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u14 Z1503 14),(R u101 Z2304 101),(R Z3316 u124 124)⟩,⟨Z505,(R Z1735 u33 33),Z2486,Z3749⟩,⟨Z956,(R u37 Z1906 37),(R Z2802 u117 117),Z4055⟩,⟨(R u84 Z1215 84),(R u57 Z2067 57),(R u121 Z3036 121),(R u84 Z1215 84)⟩⟩,⟨⟨(R u65 Z129 65),Z1533,(R u14 Z2344 14),Z3425⟩,⟨Z558,Z1771,(R Z2588 u122 122),Z3866⟩,⟨(R u21 Z1044 21),(R u37 Z1959 37),Z2838,Z4104⟩,⟨(R Z1256 u17 17),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u121 Z3143 121),(R Z1256 u17 17)⟩⟩,⟨⟨(R u84 Z183 84),(R Z1577 u15 15),(R Z2380 u78 78),Z3517⟩,⟨(R u14 Z685 14),Z1809,Z2645,Z3928⟩,⟨(R u85 Z1106 85),(R u101 Z1998 101),Z2869,Z4134⟩,⟨(R Z1339 u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3210 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨Z406,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2416,Z3635⟩,⟨Z821,Z1850,Z2767,(R (R Z3973 u15 15) u79 79)⟩,⟨(R u85 Z1168 85),Z2034,(R u57 Z2925 57),(R u85 Z1168 85)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z2256,Z3260,(R u92 (R u84 Z1434 84) 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
