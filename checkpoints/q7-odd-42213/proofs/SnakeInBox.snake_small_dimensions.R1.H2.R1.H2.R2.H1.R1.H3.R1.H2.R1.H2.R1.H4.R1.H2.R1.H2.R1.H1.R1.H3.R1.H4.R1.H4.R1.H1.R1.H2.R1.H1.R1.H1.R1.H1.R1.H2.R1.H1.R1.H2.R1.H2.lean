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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (lf 16040452263) (lf 5436465223) (lf 68727060930661)) (node (node (lf 900803498022609028) (lf 116561118134336) (lf 900803498022609028) (lf 900803498022609028)) (lf 12282405017) (lf 14698569875) (lf 9445818464107210014928)) (node (lf 118209782145159) (lf 11732696719070832541742) (lf 14832853147) (lf 69827176546398)) (node (lf 1368103) (lf 12027736550504854511622) (lf 53332622934048) (lf 3309863))) (node (node (node (lf 11074084997) (lf 139647641436176) (lf 11074084997) (lf 11074084997)) (lf 106114751783057) (lf 16040845519) (lf 132507057627309)) (node (node (lf 97317584773257) (lf 117661971955796) (lf 97317584773257) (lf 97317584773257)) (lf 16845873339) (lf 972894631594852500) (lf 2023603)) (node (lf 6107127827) (lf 35738289143856) (lf 6510321749) (lf 141304359002353)) (node (lf 126455515504774) (lf 40136939708425) (lf 1859683) (lf 3211583))) (node (node (node (lf 9597689991) (lf 1572928) (lf 9597689991) (lf 9597689991)) (lf 12282405043) (lf 101553310987325458780586000) (lf 13503584177088541343790)) (node (node (lf 10403111059) (lf 138553498501216) (lf 10403111059) (lf 10403111059)) (lf 4362575917) (lf 122609976533143) (lf 8389615707)) (node (lf 6509830169) (lf 55530505183301) (lf 1008927827197329612) (lf 3195139)) (node (lf 1532079) (lf 8560226109437932765320) (lf 128108474179749) (lf 3195211))) (node (node (node (lf 40133852209157) (lf 125356405981236) (lf 40133852209157) (lf 40133852209157)) (lf 846776247694688404) (lf 123709085524113) (lf 1144045712428351662)) (node (lf 30238247673875) (lf 1135012671898730668) (lf 119311307448473) (lf 68727664902204)) (node (lf 1351717) (lf 117111747289221) (lf 123710025162959) (lf 3211543)) (node (lf 15906349229) (lf 5436448781) (lf 131407143297191) (lf 3309923)))) (node (node (node (node (lf 1106053) (lf 1179664) (lf 1106053) (lf 1106053)) (lf 1450033) (lf 7449731143) (lf 68727060930605)) (node (node (lf 112161729937549) (lf 126456722931776) (lf 112161729937549) (lf 112161729937549)) (lf 12215287960) (lf 6174711890) (lf 9445818464106941382832)) (node (lf 1253401) (lf 140200686117047) (lf 14698569883) (lf 141304358985919)) (node (lf 3691307015) (lf 127008023060679) (lf 123710025212065) (lf 3244331))) (node (node (node (lf 13221601413) (lf 105563317338136) (lf 13221601413) (lf 13221601413)) (lf 132504104607917) (lf 1712209) (lf 1080994217999302828)) (node (node (lf 7674638256168252850316) (lf 131955623329876) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16845856923) (lf 52232641470535) (lf 1859795)) (node (lf 14631002258) (lf 12953575613) (lf 68725718556749) (lf 141304358904001)) (node (lf 3288653833) (lf 360328107062231048) (lf 15436906723) (lf 3350935))) (node (node (node (lf 10134610055) (lf 1835104) (lf 10134610055) (lf 10134610055)) (lf 12282388627) (lf 132505178595529) (lf 132507192058031)) (node (node (lf 14161240211) (lf 138553766936676) (lf 14161240211) (lf 14161240211)) (lf 68723570810925) (lf 9076798002144061571222) (lf 13946306041455445753914)) (node (lf 35736342700049) (lf 55531042086981) (lf 53332690034775) (lf 3293443)) (node (lf 4094042157) (lf 647245) (lf 1044961022799544484) (lf 3342667))) (node (node (node (lf 4899086345) (lf 139650057355316) (lf 4899086345) (lf 4899086345)) (lf 34088551858214) (lf 8855446076609906966672) (lf 62129856716849)) (node (lf 47832447000599) (lf 35738356244535) (lf 1008925627771322520) (lf 139105067180221)) (node (lf 3557072901) (lf 1026932878649892996) (lf 140202699579599) (lf 3326231)) (node (lf 3288719399) (lf 14027432133) (lf 9076843046387410583718) (lf 3244397)))) (node (node (node (node (lf 1089541) (lf 109960827043856) (lf 1089541) (lf 1089541)) (lf 4362477613) (lf 4058707078566841466894) (lf 13429734148748914294828)) (node (node (lf 113809185431687) (lf 116561655005256) (lf 113809185431687) (lf 113809185431687)) (lf 4094124083) (lf 121510599237843) (lf 1007667)) (node (lf 17593863946248) (lf 864796144299327662) (lf 53332555817045) (lf 140204578693311)) (node (lf 56628540137479) (lf 118211393151111) (lf 141302345474209) (lf 3178801))) (node (node (node (lf 7231862348606289805445) (lf 123155503644696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1080969475564880044) (lf 53331750395977) (lf 69826572574823)) (node (node (lf 1812127763) (lf 125358687682646) (lf 1812127763) (lf 1812127763)) (lf 4362575931) (lf 51682885648406) (lf 17114783975)) (node (lf 6241624097) (lf 12953559201) (lf 105181121531399715726983244) (lf 141304224555201)) (node (lf 3221536776) (lf 114912455614661) (lf 59930162274341) (lf 3293509))) (node (node (node (lf 13356032135) (lf 2064508) (lf 13356032135) (lf 13356032135)) (lf 32988906012708) (lf 132505178595473) (lf 140203773452495)) (node (node (lf 117108257235077) (lf 139653412798566) (lf 117108257235077) (lf 117108257235077)) (lf 139101174472891) (lf 123709622509781) (lf 17114816731)) (node (lf 10625756967207516176400) (lf 11953940565911115702276) (lf 69825498701903) (lf 3178761)) (node (lf 7315365933) (lf 1695949) (lf 61029808365639) (lf 3293521))) (node (node (node (lf 110510650499207) (lf 117659958689846) (lf 110510650499207) (lf 110510650499207)) (lf 12282388647) (lf 5704933395) (lf 508967238280806448)) (node (lf 10256777027746147745798) (lf 69823350956079) (lf 8255152219) (lf 1153060609606910140)) (node (lf 55528894275589) (lf 56630151028807) (lf 1144037465621446862) (lf 3178789)) (node (lf 7449468967) (lf 14832738501) (lf 128108608659657) (lf 3211631)))) (node (node (node (node (lf 4630814725) (lf 125353990062096) (lf 4630814725) (lf 4630814725)) (lf 7583834161) (lf 14027448463) (lf 132507057823949)) (node (node (lf 113261375774854) (lf 126457259802696) (lf 113261375774854) (lf 113261375774854)) (lf 8254906427) (lf 121510599237781) (lf 67076786634802)) (node (lf 10268876937) (lf 35738356260897) (lf 6241869909) (lf 9445881521099733975230)) (node (lf 127005338427527) (lf 1035941177416278150) (lf 9445746397716005191840) (lf 3227955))) (node (node (node (lf 4764803079) (lf 138548666662936) (lf 4764803079) (lf 4764803079)) (lf 3557187603) (lf 62128917192777) (lf 69826572574767)) (node (node (lf 10134659219) (lf 139652339056726) (lf 10134659219) (lf 10134659219)) (lf 8389107771) (lf 119311441748167) (lf 16577781943)) (node (lf 50581561622540) (lf 17248559265) (lf 123709890928845) (lf 1157564758318907584)) (node (lf 483375) (lf 128106595147913) (lf 59380406452260) (lf 3227975))) (node (node (node (lf 40133852209159) (lf 109963242962996) (lf 40133852209159) (lf 40133852209159)) (lf 12685058213) (lf 132506252353741) (lf 1144046262788341966)) (node (lf 954846693886673028) (lf 139101174472877) (lf 123709622509721) (lf 2072701)) (node (lf 123708011454609) (lf 125908377215173) (lf 12913288357932669026382) (lf 3293453)) (node (lf 15906250925) (lf 1679437) (lf 60480052543526) (lf 3293535))) (node (node (node (lf 110511187370117) (lf 131953610063926) (lf 110511187370117) (lf 110511187370117)) (lf 12282290327) (lf 14698586323) (lf 132507192107217)) (node (lf 100615582834823) (lf 96114251527134608856891438) (lf 6376087579) (lf 2089087)) (node (lf 125906229436549) (lf 56630687948871) (lf 53332690051105) (lf 3162407)) (node (lf 11879702671) (lf 14832738445) (lf 128108541542600) (lf 3342703))))) (node (node (node (node (node (lf 155653) (lf 3277179) (lf 155653) (lf 155653)) (lf 16040583343) (lf 6376005711) (lf 62129722662989)) (node (node (lf 1155085) (lf 117660629778496) (lf 1155085) (lf 1155085)) (lf 12953510041) (lf 981902380739747986) (lf 9445818464107210014896)) (node (lf 819738705199775878) (lf 106115691405495) (lf 14967070931) (lf 69827176546366)) (node (lf 3691372583) (lf 118211393167559) (lf 53332622835744) (lf 3326247))) (node (node (node (lf 13221568645) (lf 1245208) (lf 13221568645) (lf 13221568645)) (lf 132504104607919) (lf 14966972559) (lf 139104127590605)) (node (node (lf 6493974569610265067656) (lf 123159530176596) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819325083) (lf 990909030104334484) (lf 2056419)) (node (lf 1270064576834265106) (lf 35738289143840) (lf 68725987057741) (lf 141304359002337)) (node (lf 126456052375686) (lf 44535120453641) (lf 6913040483) (lf 3277119))) (node (node (node (lf 10134560903) (lf 1638472) (lf 10134560903) (lf 10134560903)) (lf 12550840499) (lf 101553901283135817486237712) (lf 13503584176538181550126)) (node (node (lf 12013723795) (lf 139653010145376) (lf 12013723795) (lf 12013723795)) (lf 68723839311917) (lf 135804653068439) (lf 8389615675)) (node (lf 4362346513) (lf 55531042054213) (lf 1135030266232520908) (lf 3227907)) (node (lf 12483674284) (lf 8560262138234951729288) (lf 130307497435301) (lf 3244363))) (node (node (node (lf 4899020805) (lf 126455917625396) (lf 4899020805) (lf 4899020805)) (lf 1499191) (lf 132505178546321) (lf 1974385)) (node (lf 47830433718291) (lf 1135011022429913260) (lf 123709622395033) (lf 68727664771132)) (node (lf 3557138469) (lf 125907840311429) (lf 140202833862871) (lf 3227927)) (node (lf 15906218125) (lf 6241755205) (lf 9076870068535266394310) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 98965710602256) (lf 1204357) (lf 1204357)) (lf 4362477615) (lf 5302181903) (lf 62129722466349)) (node (node (lf 112161729912964) (lf 131954281152576) (lf 112161729912964) (lf 112161729912964)) (lf 12886392984) (lf 5704925252) (lf 9445818463007429755056)) (node (lf 18143619768329) (lf 140200686117039) (lf 16846119067) (lf 141304358756543)) (node (lf 6912663591) (lf 118210990497927) (lf 141302345490649) (lf 3260715))) (node (node (node (lf 11074183301) (lf 109961363914776) (lf 11074183301) (lf 11074183301)) (lf 132503030833297) (lf 53331750412361) (lf 1135039063399170220)) (node (node (lf 7674638256168252850312) (lf 138552693194836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 9224227824150620029082) (lf 52232641470487) (lf 1859763)) (node (lf 14631256219) (lf 12953575601) (lf 6241820749) (lf 141304358772929)) (node (lf 3288637449) (lf 40136872591368) (lf 1876069) (lf 3178821))) (node (node (node (lf 13355835527) (lf 1867876) (lf 13355835527) (lf 13355835527)) (lf 837769598330101906) (lf 114912858284177) (lf 140203907735759)) (node (node (lf 7748434236364146507923) (lf 139653278580836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8389107765) (lf 9076770979996205891734) (lf 17114833147)) (node (lf 53328528744465) (lf 55531042021381) (lf 69825498701915) (lf 3318163)) (node (lf 7315267629) (lf 745549) (lf 1062975421309026468) (lf 3178833))) (node (node (node (lf 4899151881) (lf 105565330604086) (lf 4899151881) (lf 4899151881)) (lf 34088551858198) (lf 1728595) (lf 62129722499121)) (node (lf 47832446984211) (lf 69823350956091) (lf 1794139) (lf 141304224653533)) (node (lf 6778429477) (lf 1026937276964839556) (lf 1008928926708973774) (lf 3277083)) (node (lf 4228259887) (lf 14832771277) (lf 9076870068535266164902) (lf 3309933)))) (node (node (node (node (lf 2483101701) (lf 116557896908816) (lf 2483101701) (lf 2483101701)) (lf 7583703085) (lf 14027448519) (lf 13429788193594314162220)) (node (node (lf 113811198713999) (lf 117661166649416) (lf 113811198713999) (lf 113811198713999)) (lf 8254890043) (lf 119311307530389) (lf 811091)) (node (lf 2147688456) (lf 1144019871287689390) (lf 68725987057755) (lf 140203773386943)) (node (lf 10847144912193109417990) (lf 127007486173319) (lf 123709622460577) (lf 3211569))) (node (node (node (lf 1105927) (lf 125354526933016) (lf 1105927) (lf 1105927)) (lf 1466419) (lf 62127843418185) (lf 62129856897103)) (node (node (lf 3422740499) (lf 126458199326806) (lf 3422740499) (lf 3422740499)) (lf 68723839311931) (lf 47834259308566) (lf 17114783959)) (node (lf 6241624077) (lf 17248559293) (lf 123709890978005) (lf 141303419248833)) (node (lf 3221520392) (lf 119310502125765) (lf 59380406698052) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 2080894) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4026966066) (lf 123709085556937) (lf 140203773452463)) (node (node (lf 117110136316053) (lf 138554572243056) (lf 117110136316053) (lf 117110136316053)) (lf 139100906021045) (lf 119311441764553) (lf 17114816699)) (node (lf 106113677861009) (lf 117111747322053) (lf 69825364451415) (lf 3326217)) (node (lf 7315234829) (lf 1794253) (lf 56631493189671) (lf 3342673))) (node (node (node (lf 110511187370119) (lf 123157516910646) (lf 110511187370119) (lf 110511187370119)) (lf 12282388631) (lf 6107619411) (lf 62129789599792)) (node (lf 10256777044238822162438) (lf 69823216705591) (lf 6241869851) (lf 1153060609606779068)) (node (lf 10773348927599370608644) (lf 56630687899719) (lf 1144036915530088654) (lf 3227941)) (node (lf 7449600047) (lf 15906480325) (lf 132506789404873) (lf 3244399)))) (node (node (node (node (lf 306264566675865605) (lf 126453501706256) (lf 306264566675865605) (lf 306264566675865605)) (lf 7583703057) (lf 14966972615) (lf 132507057823917)) (node (node (lf 44532435656713) (lf 131954818023496) (lf 44532435656713) (lf 44532435656713)) (lf 12819341499) (lf 121510330671253) (lf 2056439)) (node (lf 14563877013) (lf 35738356162593) (lf 8389369947) (lf 9445881521099197104318)) (node (lf 127005875298439) (lf 1035945575865442438) (lf 9445746397716005126304) (lf 3309875))) (node (node (node (lf 2617434119) (lf 139648178307096) (lf 2617434119) (lf 2617434119)) (lf 3959873587) (lf 53331750363153) (lf 69826438291535)) (node (node (lf 10403094675) (lf 125359358771296) (lf 10403094675) (lf 10403094675)) (lf 35738221977645) (lf 122609976631495) (lf 16577650871)) (node (lf 1318945) (lf 9445602264933595480224) (lf 139103322218709) (lf 1157563658807279808)) (node (lf 163831125229612) (lf 128107668906121) (lf 130307497681061) (lf 3293511))) (node (node (node (lf 4899020807) (lf 116560312827956) (lf 4899020807) (lf 4899020807)) (lf 12685058197) (lf 123709085556881) (lf 1144046262788341934)) (node (lf 954862087250813074) (lf 139100905971885) (lf 119311441666201) (lf 68727731888189)) (node (lf 105563922038928) (lf 117111478853765) (lf 12913288357382577635406) (lf 3326221)) (node (lf 12684992677) (lf 5436448837) (lf 56631426072614) (lf 3318163))) (node (node (node (lf 110511187435657) (lf 138550679928886) (lf 110511187435657) (lf 110511187435657)) (lf 105015642742935) (lf 14295916691) (lf 132507057856721)) (node (lf 118207768879239) (lf 11732696719620923932726) (lf 4501428942933745877018) (lf 69827243663455)) (node (lf 98967590576260) (lf 56630687883271) (lf 53332689952801) (lf 3211559)) (node (lf 16040468655) (lf 15906480269) (lf 131957033582792) (lf 3252619))))) (node (node (node (node (node (lf 155655) (lf 3309947) (lf 155655) (lf 155655)) (lf 16040452239) (lf 7449747535) (lf 62129722662957)) (node (node (lf 9887797121270329483268) (lf 123158187999296) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12953493657) (lf 1744981) (lf 8892402629997261095088)) (node (lf 963853893275631750) (lf 140200686117051) (lf 16846151899) (lf 69827176415294)) (node (lf 3154436103) (lf 127007486189767) (lf 53332488618016) (lf 3162411))) (node (node (node (lf 10000375941) (lf 98966247473176) (lf 10000375941) (lf 10000375941)) (lf 132503030849681) (lf 16040714383) (lf 139104127590573)) (node (node (lf 7674566190327676371080) (lf 125358553464916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16845889723) (lf 990910679573102740) (lf 2056403)) (node (lf 120409073868947) (lf 35738289045536) (lf 6510321741) (lf 141304359002305)) (node (lf 3288653861) (lf 44535120437257) (lf 194620404039779) (lf 3309887))) (node (node (node (lf 11208302727) (lf 1736788) (lf 11208302727) (lf 11208302727)) (lf 12148170899) (lf 101553901350691461298487312) (lf 140203907735783)) (node (node (lf 14161207443) (lf 126459138850916) (lf 14161207443) (lf 14161207443)) (lf 8389140541) (lf 9076798002144061571270) (lf 8523833435)) (node (lf 6509830161) (lf 46734143692805) (lf 1135028616763703500) (lf 3252619)) (node (lf 1417261) (lf 8560262142083443769480) (lf 1062977070778040516) (lf 3260747))) (node (node (node (lf 1677860873) (lf 131953475846196) (lf 1677860873) (lf 1677860873)) (lf 30239992635415) (lf 132506252353681) (lf 62129856946257)) (node (lf 30238247673863) (lf 1135012671898681516) (lf 1008925627905638552) (lf 68726725247036)) (node (lf 3020201989) (lf 125908377182341) (lf 140202833862863) (lf 3277079)) (node (lf 8707709976289488437388) (lf 7315497029) (lf 9076870068535266394278) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 100065222246416) (lf 1204359) (lf 1204359)) (lf 7583703087) (lf 7449862223) (lf 68726792429645)) (node (node (lf 1216014783430647814) (lf 138551351017536) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12886376600) (lf 50583239802948) (lf 1007715)) (node (lf 2147688470) (lf 140200551866551) (lf 9224371956933029675162) (lf 140204578824415)) (node (lf 6912532487) (lf 127007083520135) (lf 141302345474265) (lf 3309867))) (node (node (node (lf 13221666949) (lf 116558433779736) (lf 13221666949) (lf 13221666949)) (lf 132504104607889) (lf 62127843434569) (lf 1135037413527748780)) (node (node (lf 7674638256168252833928) (lf 139652204838996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1548349) (lf 52232641372183) (lf 1728691)) (node (lf 4093911067) (lf 12953575585) (lf 8389369941) (lf 141304224686305)) (node (lf 3221536804) (lf 43985364631560) (lf 59930162520133) (lf 3195205))) (node (node (node (lf 11208417415) (lf 1884262) (lf 11208417415) (lf 11208417415)) (lf 1482805) (lf 132506252353743) (lf 140203907735727)) (node (node (lf 117108257235091) (lf 131956831289446) (lf 117108257235091) (lf 117108257235091)) (lf 8389107757) (lf 9076798002144061472918) (lf 16980599003)) (node (lf 53330676293657) (lf 11953868503918762827780) (lf 53332690001999) (lf 3326211)) (node (lf 4094009381) (lf 745551) (lf 1062977070777794724) (lf 3211601))) (node (node (node (lf 79791760533807327459983364) (lf 109963377180726) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 30239925518358) (lf 5839167571) (lf 62129789829200)) (node (lf 47832446984199) (lf 35738356211759) (lf 6376104027) (lf 139104127525053)) (node (lf 6778298373) (lf 1630279) (lf 1144037465621479638) (lf 3326235)) (node (lf 7449485359) (lf 15906513101) (lf 9076870067985174806694) (lf 3342701)))) (node (node (node (node (lf 4630585349) (lf 117657408552976) (lf 4630585349) (lf 4630585349)) (lf 62126769446957) (lf 14966989007) (lf 13429788191944442740780)) (node (node (lf 95667176464518) (lf 123158724870216) (lf 95667176464518) (lf 95667176464518)) (lf 4228341811) (lf 121510330785941) (lf 811059)) (node (lf 10268893333) (lf 1581121) (lf 6510321755) (lf 9445881521099734106334)) (node (lf 100617059360903) (lf 127008023044231) (lf 9445746397716005191888) (lf 3309873))) (node (node (node (lf 1543577607) (lf 126454038577176) (lf 1543577607) (lf 1543577607)) (lf 3691421747) (lf 62128917192781) (lf 62129856897071)) (node (node (lf 5570224147) (lf 131955757547606) (lf 5570224147) (lf 5570224147)) (lf 4094124085) (lf 51682885550102) (lf 17114783927)) (node (lf 32987496529932) (lf 12953460897) (lf 139103322218715) (lf 1157564759124345024)) (node (lf 385069) (lf 128106595147973) (lf 59380406698020) (lf 3162439))) (node (node (node (lf 1122313) (lf 100067638165556) (lf 1122313) (lf 1122313)) (lf 3557179428) (lf 132505178579145) (lf 131407143362735)) (node (node (lf 117110136283269) (lf 139654083887216) (lf 117110136283269) (lf 117110136283269)) (lf 106115557138605) (lf 119311441764505) (lf 16846119099)) (node (lf 123705863905425) (lf 125907840344261) (lf 69825364418639) (lf 3178765)) (node (lf 11879686309) (lf 1794255) (lf 61029808136231) (lf 3277149))) (node (node (node (lf 84122371432581) (lf 125356540198966) (lf 84122371432581) (lf 84122371432581)) (lf 12819292327) (lf 5839151123) (lf 62129655382064)) (node (lf 100615582834835) (lf 69823216672815) (lf 6376087635) (lf 1139548160517701820)) (node (lf 125906229502117) (lf 47833655336967) (lf 1843297) (lf 3309861)) (node (lf 11879702695) (lf 13758931085) (lf 132506789388489) (lf 3285391)))) (node (node (node (node (lf 9463472261) (lf 131951059927056) (lf 9463472261) (lf 9463472261)) (lf 62126769446929) (lf 16040714439) (lf 139104396091597)) (node (node (lf 44533509529617) (lf 138551887888456) (lf 44533509529617) (lf 44533509529617)) (lf 12685107379) (lf 990910679573217476) (lf 2023651)) (node (lf 14563877001) (lf 35738221944865) (lf 53332555767885) (lf 9445881518900173848766)) (node (lf 100067236438150) (lf 1646665) (lf 9445746397715736690848) (lf 3326269))) (node (node (node (lf 4764917767) (lf 1474612) (lf 4764917767) (lf 4764917767)) (lf 3691405331) (lf 62127843385361) (lf 69826438291503)) (node (node (lf 12013707411) (lf 126458870415456) (lf 12013707411) (lf 12013707411)) (lf 4362575925) (lf 122609976631447) (lf 2056315)) (node (lf 2214797329) (lf 1613893) (lf 139103322218701) (lf 3162371)) (node (lf 1433773) (lf 8560262142083443769540) (lf 130307766132933) (lf 3342663))) (node (node (node (lf 13745036271621) (lf 117659824472116) (lf 13745036271621) (lf 13745036271621)) (lf 12148056213) (lf 132505178579089) (lf 1080995317645164718)) (node (lf 954862087250813060) (lf 864795044787683500) (lf 123709622493385) (lf 68726792364093)) (node (lf 123156108083344) (lf 125907571875973) (lf 123710025195735) (lf 3211535)) (node (lf 11611185293) (lf 6241787981) (lf 60480052314150) (lf 3162467))) (node (node (node (lf 684626317392527492) (lf 139650191573046) (lf 684626317392527492) (lf 684626317392527492)) (lf 9076653868811560468630) (lf 14698602707) (lf 141303419347153)) (node (lf 118209782161559) (lf 11732696719620923932718) (lf 14967087323) (lf 69827243532351)) (node (lf 125356406571173) (lf 12027664488512367419398) (lf 53332555735073) (lf 3227943)) (node (lf 12819226791) (lf 8707854109071898083468) (lf 131957033566408) (lf 3162491))))) (node (node (node (node (node (lf 141838207991812) (lf 83572547584016) (lf 141838207991812) (lf 141838207991812)) (lf 8781505959783715618958) (lf 6375989319) (lf 68727060930637)) (node (node (lf 95117487743109) (lf 125357211287616) (lf 95117487743109) (lf 95117487743109)) (lf 12886393012) (lf 50583239802948) (lf 9445818464107209818288)) (node (lf 963870385950048390) (lf 106115691372719) (lf 14967070875) (lf 69826371108926)) (node (lf 6912598055) (lf 113812943986823) (lf 123710025212121) (lf 3195179))) (node (node (node (lf 11074117765) (lf 100065759117336) (lf 11074117765) (lf 11074117765)) (lf 106114751766673) (lf 8781650092566125265038) (lf 130307497500845)) (node (node (lf 7674638247921714299016) (lf 126458065109076) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550824091) (lf 1761367) (lf 2056371)) (node (lf 12483518610) (lf 35738154827808) (lf 8389402717) (lf 141304358904033)) (node (lf 2617548809) (lf 43985364631620) (lf 15504023779) (lf 3326271))) (node (node (node (lf 13355786375) (lf 1753174) (lf 13355786375) (lf 13355786375)) (lf 12550856883) (lf 123709085573321) (lf 132507192058063)) (node (node (lf 12013756563) (lf 131956697071716) (lf 12013756563) (lf 12013756563)) (lf 4094074925) (lf 8191327264458147414166) (lf 8523833403)) (node (lf 6510092321) (lf 55530236715013) (lf 1826911) (lf 3260675)) (node (lf 3288703013) (lf 8560262142083443753096) (lf 1062977070778040484) (lf 3293515))) (node (node (node (lf 40133852274697) (lf 138550545711156) (lf 40133852274697) (lf 40133852274697)) (lf 34638307581975) (lf 8855378520966094717072) (lf 62129856946225)) (node (lf 47830433718279) (lf 1564735) (lf 1008925627905540248) (lf 139105067180253)) (node (lf 6778363941) (lf 954875284611965060) (lf 140202699612375) (lf 3293463)) (node (lf 1433647) (lf 7315628109) (lf 8781695141208057757862) (lf 3195245)))) (node (node (node (node (lf 9798992004) (lf 105562780467216) (lf 9798992004) (lf 9798992004)) (lf 62126769446959) (lf 7449731087) (lf 68726792429613)) (node (node (lf 96216999387271) (lf 139650862661696) (lf 96216999387271) (lf 96216999387271)) (lf 4228358203) (lf 6174711876) (lf 1007699)) (node (lf 1677901832) (lf 140200551833775) (lf 1810525) (lf 140204578824383)) (node (lf 56628540203047) (lf 127008023109831) (lf 123709890961569) (lf 3326251))) (node (node (node (lf 13221798021) (lf 117657945423896) (lf 13221798021) (lf 13221798021)) (lf 864788446912544912) (lf 62128917192783) (lf 1957999)) (node (node (lf 1204243) (lf 123159664394326) (lf 1204243) (lf 1204243)) (lf 35738222026805) (lf 51682885648454) (lf 1126035161941164210)) (node (lf 6241624091) (lf 12953559217) (lf 8389369933) (lf 141304224686273)) (node (lf 2550431752) (lf 43985364615176) (lf 55531981545509) (lf 3227973))) (node (node (node (lf 13355901063) (lf 1966192) (lf 13355901063) (lf 13355901063)) (lf 33538661834789) (lf 123709085573265) (lf 132507191861423)) (node (node (lf 117110136283283) (lf 138553901154406) (lf 117110136283283) (lf 117110136283283)) (lf 95509714830349899919687724) (lf 9076798001593970114710) (lf 16980598971)) (node (lf 53330676293649) (lf 11953940561512800755716) (lf 69825498701911) (lf 3350935)) (node (lf 7315234853) (lf 181425459019852) (lf 1892455) (lf 3244369))) (node (node (node (lf 84122371432583) (lf 116560447045686) (lf 84122371432583) (lf 84122371432583)) (lf 34088551759894) (lf 6107603027) (lf 62129789829168)) (node (lf 10256632912558071889926) (lf 69823350956087) (lf 6241869907) (lf 1153060609606910172)) (node (lf 55528894341157) (lf 47834058006599) (lf 1144037465621479630) (lf 3211553)) (node (lf 4228243495) (lf 14027432077) (lf 132506789404901) (lf 3162479)))) (node (node (node (node (lf 4630618117) (lf 123154966773776) (lf 4630618117) (lf 4630618117)) (lf 4362477585) (lf 16040730831) (lf 139104396091621)) (node (node (lf 113259362508934) (lf 125357748158536) (lf 113259362508934) (lf 113259362508934)) (lf 4228341787) (lf 117112149942421) (lf 679987)) (node (lf 10805780629) (lf 35738356260913) (lf 68725718605909) (lf 9445881521099734106302)) (node (lf 127005875364007) (lf 963883583378350214) (lf 8302034753247350751392) (lf 3326257))) (node (node (node (lf 2617319431) (lf 131951596797976) (lf 2617319431) (lf 2617319431)) (lf 3959857203) (lf 53331750395921) (lf 69826572574799)) (node (node (lf 369322658980085779) (lf 138552827412566) (lf 369322658980085779) (lf 369322658980085779)) (lf 68723570860085) (lf 423386199232135190) (lf 16577781975)) (node (lf 50579682574348) (lf 17248559281) (lf 139103053766869) (lf 1157564759124213952)) (node (lf 483373) (lf 128107132035271) (lf 55531914428452) (lf 3211591))) (node (node (node (lf 1677795335) (lf 105565196386356) (lf 1677795335) (lf 1677795335)) (lf 4026966052) (lf 114912724066449) (lf 140203773255855)) (node (node (lf 810731505810817156) (lf 139654889193596) (lf 810731505810817156) (lf 810731505810817156)) (lf 139101174472885) (lf 123709622509769) (lf 1144052860663316666)) (node (lf 123708011454617) (lf 112713432342661) (lf 12913153249393756520526) (lf 3195149)) (node (lf 12685025453) (lf 14631420108) (lf 60480052543558) (lf 3211615))) (node (node (node (lf 110510650499205) (lf 126456051843126) (lf 110510650499205) (lf 110510650499205)) (lf 12819292311) (lf 14430150867) (lf 132507192107241)) (node (lf 118207768879251) (lf 11732417495893935570990) (lf 8255168603) (lf 1153060608667254972)) (node (lf 125905692565637) (lf 56629748359175) (lf 53332690051153) (lf 3326245)) (node (lf 12819243183) (lf 15906611405) (lf 131957033582820) (lf 3309935)))) (node (node (node (node (lf 10000343173) (lf 138548129792016) (lf 10000343173) (lf 10000343173)) (lf 91882494649641645491191824) (lf 13893165199) (lf 139104396091565)) (node (node (lf 2951623176328392572936) (lf 139651399532616) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12685107355) (lf 990910679573217428) (lf 2023635)) (node (lf 7969714099905612644488) (lf 292768064666468384) (lf 68725987057749) (lf 9408965512754617893054)) (node (lf 126456052433063) (lf 44535120453701) (lf 9445746396616225063072) (lf 3162431))) (node (node (node (lf 4765048839) (lf 1490998) (lf 4765048839) (lf 4765048839)) (lf 11289668611578937106450) (lf 62128917192721) (lf 13503521126143398363182)) (node (node (lf 14161191059) (lf 131956428636256) (lf 14161191059) (lf 14161191059)) (lf 68723839311925) (lf 118211661586583) (lf 8523849851)) (node (lf 4362346521) (lf 46734412161093) (lf 139103053717709) (lf 3187075)) (node (lf 1532077) (lf 7969930299079227113608) (lf 130307766132901) (lf 3162443))) (node (node (node (lf 1677795333) (lf 123157382692916) (lf 1677795333) (lf 1677795333)) (lf 103915996881045) (lf 132506252353737) (lf 1144046262788145326)) (node (lf 1237015) (lf 1135012671898730676) (lf 123709622493337) (lf 68727664902236)) (node (lf 123158188531864) (lf 125908377247941) (lf 140202833862875) (lf 3162391)) (node (lf 15906218149) (lf 7315529805) (lf 128108608413863) (lf 3228003))) (node (node (node (lf 900803498022609030) (lf 109964048269376) (lf 900803498022609030) (lf 900803498022609030)) (lf 12953510069) (lf 14430134419) (lf 141303419347121)) (node (lf 118209782145171) (lf 11732696719620923899950) (lf 16846135515) (lf 69826438225983)) (node (lf 125355869642884) (lf 12027736546106405347334) (lf 53332622934096) (lf 3260711)) (node (lf 11745419407) (lf 1695823) (lf 1941613) (lf 3187075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ba46cc373095d 0xf5a46dc3790a9a 0x12f42b548dd8ace 0x237e356850304fa) (w 0x12c2470c6bf0e09 0x1a3c24348e388da 0xc2c0e148e58dbe 0x1a3c38248e7860a)) (q (w 0x23ae11a825291d3 0x23b635985690989 0x23be2ed869504d9 0x1a478c3730969) (w 0x9a2479c05700be 0x1e240dd82f50306 0x23d600387430e8a 0x23de35086ab0bc9))) (q (q (w 0x1c0a47cc0e90219 0x24405348fb8c62 0x1c52048c3d70116 0xda247ec69f0d4a) (w 0x127424f8617005a 0x23fe23c86cd0dde 0x9aa480c0bb024d 0x1a5c25849038d22)) (q (w 0x1bbc352849e920b 0x242611a826a920f 0x1222485c6cb0ddd 0x1acc264490d88da) (w 0x244635f86e2921f 0x131e263869f0999 0x1282266c5610706 0x245606a891386b6)))) (q (q (q (w 0x1dfa48bc2bd04a5 0x185c430477f8fea 0x1bba48cc86510ce 0x168c2eb491b8d36) (w 0x2164270885a923b 0x1b2c39286f2923f 0x248e069849e9243 0x222c44386171215)) (q (w 0x1f02492c88d111e 0xf3c3ae89279002 0x2122046c001011a 0x1b2c379475d82ae) (w 0x24ae16b89209253 0x24b641488391076 0x1bca497c72b0b31 0x24c639186cb05b6))) (q (q (w 0x24ce44a84e11145 0x24cc27184df1121 0x24d60ab88409267 0x1b2c18486450e2d) (w 0x2144429884f0d72 0x16da49bc83f109a 0x138444049398d26 0xe242f4493b90fe)) (q (w 0x24fe1c484ca927b 0x9524a0c6bf0e01 0x1a3c3804943846a 0x123a4a3c4af128b) (w 0xd4c24e49498a42 0x227c27188c29297 0x210c2718848929b 0x254635f8702929f))))) (q (q (q (q (w 0x131a4a9c6cb0de1 0xbbc38249558716 0x25662b1895492af 0xaaa4adc7231251) (w 0x1d84078495d8d9e 0x2586009894292bf 0x167a4b1c3530949 0xb9c192496588be)) (q (w 0x143c2ff86f492cf 0x25ae30b86f692d3 0x1bc23a5c74b0ecd 0x34c45647678d4e) (w 0x34c454496d90d2 0x1f6c3e3496f90ca 0x25c60dd83cf0f1a 0x251a4b9c64d0385))) (q (q (w 0x3a205c40b081e 0xb5c379440f8716 0x143c15686f2928f 0x1e3a4bac137026a) (w 0x127a3c7c1bb0e9e 0x11b4245497788ee 0x25ee34a85b692f3 0x1d8a4bec6cf0385)) (q (w 0x1d3c3b447638ff6 0x25fe30e86f68ed3 0x70a4c0c2ef0649 0x55c42b430d861a) (w 0x55c441498390be 0x168c2db4985915e 0x26262ff86f6930f 0x1c124c5c55d12a9)))) (q (q (q (w 0x1b34286498d8d8a 0x264629e8594931f 0x6ea4c9c6970915 0x18c4383478d8f1a) (w 0x265e20e8660932b 0x175a4ccc3f107ad 0x26762d1899b8c62 0x267e07d80f7001d)) (q (w 0x26861c783851125 0x149c4d1c2cb0dc5 0x269e0b58256934b 0xc9a4d4c4ff0d5d) (w 0x26b610489ab8276 0x26be2148055078d 0x9a24d8c2171011 0xd642e449b385de))) (q (q (w 0x26de36a86ae936b 0x1fc24dcc69704a5 0x18fc4ddc3cf124e 0x26cc3488956937b) (w 0x1b2c38a49bf8a9e 0x270e03488069383 0x1e244e2c7fb0e85 0x77c31549c7800e)) (q (w 0x70a4e4c5c50b92 0x1f0a4e5c2d305b6 0x27161e78007138a 0x1f0a4e6c2c50dc5) (w 0x1a342da49cf8ff6 0x274e2a784ae93a3 0x9a24eac6230b89 0x5ac2db49d7846a)))))) (q (q (q (q (q (w 0x1d363a7874c93b3 0x16ca3a7c2450195 0x70a4edc4870d26 0x91c35749dd83b6) (w 0x27860b581ac93bf 0x1aba4f1c6bf0dbd 0x148424449e58d9a 0x221c1a1887e93cf)) (q (w 0x21d4300887893d3 0x27b621c858493d7 0x1a0c209862107ad 0x76434049ef8d12) (w 0x86419249f18d12 0x1a044f8862c93e7 0x27de36981c293eb 0x1b824fcc0e90969))) (q (q (w 0x82419349fb8c12 0x199c37049fd8d12 0x280606f811093ff 0x121a501c43f0b05) (w 0x1a3c2444a058686 0x1d143a18006940f 0x95434b84889413 0x7f40fa833a9417)) (q (w 0x283e2148688941b 0x226a508c2ad0dc5 0x442509c8970c02 0x11f44db4a1580ca) (w 0x285e03583aa936f 0x286642c834310c1 0x1fe250dc2bf0dc5 0x37c0864a1d8f1e)))) (q (q (q (w 0x28861f286de943f 0x1ac511c4390759 0x271e4e381ba944b 0xafc513c69104a5) (w 0x10e41d34a1b9436 0x1e263c481ba9453 0x1b7a515c69504d1 0x16ca516c4890d1e)) (q (w 0x4ec0894a2f8d1a 0x1f0e3e183ce9463 0x121c519c68f0dc5 0x28de02a8112946b) (w 0x23ca51cc21913c1 0x171a3a1c7450e86 0x1a4438247458c4a 0x1cfc39e800691e7))) (q (q (w 0x1cfe29085808e7b 0x12d251dc1410b01 0x151c2c04a3d81be 0x29060728110947f) (w 0x1c5a521c2470555 0xbac50e4a458d96 0x1c0438281f30c7e 0x29260308112948f)) (q (w 0x9b2525c23504d9 0x1722526c4b30d2e 0x1a5c2594a4f86ca 0x78415082e094a3) (w 0x294e30086de8543 0x132252ac16b035d 0x1a443714a578a8e 0x210a52dc25314b3))))) (q (q (q (q (w 0x1ac52a4a5d80d6 0x11ec12486ae94bf 0x298e290890c94c3 0x1322532c2cb04a5) (w 0xa9c3574a6788ee 0xb2437042a78552 0x249c3eb42a98c12 0x29a62ad8927879e)) (q (w 0x212a535c217064d 0x6fc1724a6d8c02 0x18e438042df85be 0x143c09d859a85cb) (w 0x29c62ff866e94df 0x1282539c5ff0b8d 0x4fc1934a7588ee 0xc8a53cc2c514ef))) (q (q (w 0x1a542da4a7b8276 0x243253fc25514fb 0xfb43414a818a5a 0x1ac0d84a838d12) (w 0x12cc34985d6950b 0x2a263188700950f 0x17da545c52d0911 0x135c1df83c308be)) (q (w 0x8a433b81e4951b 0x6f40df8312951f 0xc0c18381c28627 0x2a4e14d82e09523) (w 0x19ca54ac5610989 0x15742624a978c62 0x11fc2654a9988fa 0x2a7635d80ff1537)))) (q (q (q (w 0x1aec18485630e31 0x1ac0328810953f 0x2a8e2d185d89543 0x1f343d6c8010f59) (w 0x2a9e29686e2954b 0x25c2554c41d0cbd 0x176a555c63b0c7a 0x169c2f24aad8d26)) (q (w 0x2ac634685d6955f 0x14f4559c4530b3d 0x2ade12f85ca956b 0x167255cc44d0b39) (w 0x1b8255dc44d0ac2 0xdb42f64abd8c02 0x2b0621e83ae957f 0xdb42f44ac380d2))) (q (q (w 0x176a563c181158b 0x1c02564c5a306e6 0x143c4884acb8c5e 0x2b3e2688a66959b) (w 0x12ba54fc72b153d 0x672568c373155a 0x9ee0fe827b009a 0x226a569c6170de1)) (q (w 0x12ca56ac8b506e6 0x11c2f44ad786e6 0x2b6e06984a095b3 0x2b6a56ec6311281) (w 0xfb42cf4adf88ee 0x17d422f868895c3 0x2b961fd808a95c7 0x131a3a6c74d000d))))))) (q (q (q (q (q (q (w 0x158c2634ae78aba 0x2bae35b85e895d3 0xeba576c5a70bde 0xdcc2ee4aef80d2) (w 0xc36187830c95e3 0xf12187c36d095d 0x158c4874af3871a 0x2c004810695eb)) (q (w 0x2bde318866e820f 0x207257cc155101d 0x176a57dc219042e 0x1af437a4afd8b46) (w 0x201c10d883695ff 0x2c0e4fb87169603 0xf12582c35902fd 0x2042583c45f0be6))) (q (q (w 0x201a584c89b0436 0x14ec24f4b0b887a 0x18641aa85c4961b 0xb6416881c2961f) (w 0x2c4e2d385ca9623 0xb8e0de81c105c5 0x2c1a58ac5a70bc5 0xb145354b07871a)) (q (w 0x21ea535c8511012 0x19344fb4b17858a 0x233a58cc71d0e32 0xb1444e4b1b858a) (w 0xf3c4e787ae963b 0x172a58fc34f139f 0x2c8e3778b218d46 0x1c6e38d869b0e39)))) (q (q (q (w 0xa82266c4d70999 0x135456f42a18dd2 0x256626b89588e3b 0x102a46fc69f11bd) (w 0x1d24003440b8aaa 0x1d063a080068e93 0x6ea003c747000d 0x1e1c0dd47478f0a)) (q (w 0x6ee3c581ba8f0b 0x8fa3c3c799047d 0x1efc1e7423f8f36 0x1e663e083ce8f17) (w 0xf3a3cdc7c5079d 0x1f241e747bf8f8e 0x1f063ef85a4879f 0x16923e2c7e30b49))) (q (q (w 0x1f742d247c78fc2 0x1f2640186c88b4b 0x1b223eec8050d91 0x1ffc3cf46c98ffa) (w 0x1d7e3ff875e8f3f 0x1ed23bcc7ff0ef1 0x1ffc3f747b58ffe 0x1d1e3ff87468fbf)) (q (w 0x16923c5c7ff0f15 0x1ffc36445a58ffe 0x1d5e40087568d93 0x1d023f0c8010fcd) (w 0x20043c247419002 0x1e6640087988f0b 0x1df23b9c7fb0ee5 0x1fec3d7477d8ff6))))) (q (q (q (q (w 0x1ee63fd87b88f5f 0x1f023c3c7fb0f0d 0x1fd400347c18ff6 0x6ee3fa81ba800f) (w 0x1d623cdc7f50f35 0x1f6c3d847598fb6 0x1eee3ed87ba8f63 0x1f623e8c7db0fa1)) (q (w 0x1f6c3a447d98fb6 0x1efe3ed87be8e93 0x1dda3d3c7a90f4d 0x1ea43b647778f52) (w 0x1e0e3d487828edb 0x1e723a9c7a90ea5 0x1ea43ad479d8f52 0x1e5e3d487968eb7))) (q (q (w 0x2423d4c3d311fd 0x1a5412a40918012 0x1f8e0b58a7e8fb7 0x1f9e47e864b07ad) (w 0xf5a3f7c16b0b71 0x18743f387f58aca 0x14ec24f890708f2 0x1fee0398b068fcf)) (q (w 0x129423d835b001d 0x271a3fec53b093e 0x5a43ffc239046e 0xf1a400c25704a6) (w 0x200e22f85f506b2 0x17d422f835d078d 0x23fe15e8326900b 0x1a0253fc6b90bd1)))) (q (q (q (w 0x1fd256fc61908b2 0x78437947f58abe 0x1a94592c629160f 0x241c24f84a507e6) (w 0x3440074b278a76 0xf944b84b29819a 0x16d42db81cb1657 0x21641b98862965b)) (q (w 0x1c641018310965f 0x2822598c6cb1382 0x12c425a847506ea 0x219431888629667) (w 0x2cde07c800e966b 0x1652592cb250ddd 0x2cee2b28b39889a 0x248c59ec47b001d))) (q (q (w 0x12741f98b24967f 0x14ec48586cb1683 0x86c03281b29687 0x2d1e0b58250968b) (w 0x2d1a5a4c33d0945 0x1c0a5a5cabd0d22 0x1a8c35e85ed0c5e 0x2d3e1568326969b)) (q (w 0x2d46238846f1389 0x16125a9c439075d 0x77c3144b55886a 0x2d6602b8b5096af) (w 0x25f24c9c99304a5 0x25f637b86f303b2 0x2d6e0c3818d138d 0x19ba5aec6cb0e31)))))) (q (q (q (q (q (w 0x29142ff8b5f8c5e 0x8840e14b6192a6 0x3845044b63844e 0x18c40c585d896cb) (w 0x59c3c64b678b46 0xbd413382f3035a 0x2dae2a5898c96d3 0x2db62178435079d)) (q (w 0x19d42a88603079d 0x2da45b58b6d0b06 0x15c070874d0e92 0x2dbe089810d00be) (w 0x43a5b8c6c509f5 0x2db25b9c1b104ce 0x8f405b4b758e9a 0xf3c3a484ef09e6))) (q (q (w 0x17c02b810b0afe 0x2dcc37f878f0f1a 0x1b1438044ef85e6 0x2dde301866c89e7) (w 0x13ca5bcc6a50995 0x13ce3348b6d0a96 0x152c37f8b77079d 0x1e3c27985830aa2)) (q (w 0x1b1c3c74b7785e6 0x2dac3348b6d0e06 0x2df60c58aa296f7 0x2dfe003876501e5) (w 0x25a62c289690ce9 0x2e063c287a10601 0x12f43574b83851e 0x6042d0871f04fa)))) (q (q (q (w 0x19bc0d685b50c5e 0x12f635d860502ce 0x2e1608882670361 0x1c525c3c0e11389) (w 0x19bc2c0862f0a8e 0x254c37985ff0a1e 0x2d825c4c6b30d96 0x1af43794b618d66)) (q (w 0x19cc37f85829717 0x2e3e10c8326971b 0x10bc21a8b510911 0x18dc2774b918afa) (w 0x19d433986050c06 0x2dcc02f80571722 0x9fc41f884b05ea 0x2dce5b1880c89df))) (q (q (w 0x15c070874916d1 0x2da65c2810d00be 0x2d625c8c03b16fd 0x2d66089848900be) (w 0x9fc41f4b938a42 0x10bc21a8b92972b 0x13be2778b8d172f 0x1c944294b8d908a)) (q (w 0x18525c6cb8d1733 0x123a5cdc7bf0fd6 0x11bc2444b9d87ca 0x2e86070810c973f) (w 0x2e8e02f80570e99 0xf3a5d2cba10226 0x16142c1851d0aa2 0x3841354ba796da))))) (q (q (q (q (w 0x60c3c7874d0476 0x6c40b681670312 0x8f41354ba98366 0x2ea25d6c0e11757) (w 0x1a625d1cbad1746 0x19d433986fb0b5a 0x2d4245884b0b06 0x1d3408680b3172e)) (q (w 0x2e9c089805f00ae 0x2e345d4c14116d6 0x2e363928853108a 0x121a5d7c13b143d) (w 0x152c2c04bb18a22 0x6b25dac5111767 0x2ee62d78bb78326 0x19bc17286990c62))) (q (q (w 0x1bdc37985ff0d7a 0x2cc2878577069e 0x282408684890916 0x1ebc02f805716a2) (w 0x2e9c3e187830226 0x2ed421a842f0872 0x21142778ba8974f 0x2ea64a9885289df)) (q (w 0x26225ddc6b316b9 0x2ef62c286750a1e 0xbee17d81b905fd 0x2e7a17fcb6110a5) (w 0x2d865d28b6d0a22 0x214a5dfc141177a 0xbfc5e0c83f0612 0x9fc43842ff977e)))) (q (q (q (w 0x211427782ff177e 0xfdc31442ff971a 0x1a5c13544ef8de2 0x2efe0a68840971b) (w 0x1bd45e1c50f0911 0x2e0a5e2c66f0bfe 0x20fc1938241097a 0x2d445e281f31082)) (q (w 0x1be4089805f00ae 0x1b2c4b48435085e 0x12f65df884b05ce 0x12f45e2c3251081) (w 0x25a45b08847177e 0x211417f86cb177e 0x2db45da8852897b 0x2e9c5de4b61974a))) (q (q (w 0x2efc5de8b6110a6 0x198c2ba84bd0e72 0x1bca17fc2ff108a 0x14745aa44bd8d9e) (w 0x2e9628a8bb296c3 0x212a5d3c3f50115 0x3a5d9c85316de 0xd325e3c38b019e)) (q (w 0x2f262d985b502da 0x2ecc41f4bcb8d1a 0x2e225d9c14104fe 0x2e260a08bb30e4a) (w 0x2dbe1778b6f110d 0x2dbc1928ba3110d 0x4da5b7cba516da 0x1d2428a80850242)))))))) (q (q (q (q (q (q (q (w 0x17c02b8b6d0eb2 0x2e14160878f0f1a 0xc9419382e905da 0x10d421f8b6f111e) (w 0xb3c178878e8243 0x1e740428135051e 0xb0419342cf8eb6 0x6dc0da82f70eb3)) (q (w 0x1d3408680b1059e 0x1e9c089805f00ae 0x2e945b68435087e 0x2ef436c824d178a) (w 0x2ef409088530282 0x151c38241218282 0x15d439c8120859f 0x3a090cb890cc6))) (q (q (w 0x1d0c3c4479d81aa 0xc9417482ed170a 0x2dbe5d083270582 0x287c2654ba39082) (w 0x1abc2d48bb38712 0x21fc43584d30482 0xefa5dec6b308ee 0x1abc24d85a90712)) (q (w 0x90426982610dea 0x210c0b080550bfe 0x6b40d8866f107e 0x11dc5c181ef03e6) (w 0xc944b484390852 0x2e8c5de83270582 0x10e435986f91712 0x50409086cb12d2)))) (q (q (q (w 0x62c2ed412185fe 0x486090884685ff 0xf5c5c1c387077d 0x1bca5d1c00f1713) (w 0xe0c4764bbd87ee 0x2f3629f894a978b 0xebc0d985b10ce9 0x21025e7c06b0872)) (q (w 0xb5c0a082ad064e 0x1a4413441218242 0x9bc0c4874c97a3 0x1ac1a183ae97a7) (w 0x2f5e0c4826c97ab 0x19b25ecc72516b9 0x1b1c17b4bdb8bfe 0x2e5c2c247a78f4e))) (q (q (w 0x8644204b978a42 0x2f7e490885297bb 0x21125f0c65107ad 0x2d925cbc141172e) (w 0x1ac0884b6581ca 0x2f96035811297c7 0x8ec13481a90225 0x2ddc29283cf0f1e)) (q (w 0x16142768213041a 0x103a5bbc5830aa2 0x127c26280cf01aa 0x2f945bb889709a6) (w 0x151c2c2850f08ee 0x6ac2dc4b778b06 0x127419e8be78226 0x18c4462889909a6))))) (q (q (q (q (w 0x1adc37a85ff0cda 0x143c5bb84770d36 0x1e3a5bbcbe50b0a 0x2ddc2798b7b05e6) (w 0x2552279c213041a 0x354086800f01be 0x227c269849f019e 0x160c28785471242)) (q (w 0x1aba4aac4770b0a 0x40c36585a9048a 0x13241c4838b11a2 0x2dde23b84d3098a) (w 0x98c0848b7d1086 0x2f141c4865c96f7 0x2d74269830b098a 0x232c44b87251382))) (q (q (w 0x23425bdc47716f6 0x227c5be84d31766 0x160428789211196 0x2dee23b8b7b0a8e) (w 0x1adc4658b7d11a1 0x25543348b7b0d66 0x2f943318b9509e6 0x2e5c090884717ba)) (q (w 0x9fc43e44f38282 0xb5c5ee49559242 0x16ca090c12109e6 0x147c2c244f38c02) (w 0xa4c3c78b6c96f7 0x1b9436f85850d82 0x147c3008a2c972f 0x48442288511096)))) (q (q (q (w 0x2f760dd87a29767 0x2fa614782fd85fa 0x1a3436089cf1791 0x273c29386de939f) (w 0x2f3c33a842f086a 0x134c24f49cf8c02 0x5042938b96979f 0x2144109820d0c02)) (q (w 0xd325cbc1211096 0x2fae0d985b900be 0xae45f6c6c30dc5 0x273e4e7884a97df) (w 0x21425f8c6b30e3d 0x2ecc2428b97139e 0x147c51641218242 0x18d40c385d8939f))) (q (q (w 0x7ac0f68702972f 0x2fce397884e9767 0x2fd60f581ed0e0d 0x1e2a5fbc72512a5) (w 0x100c30987e5173e 0x5042c2858107be 0x239c5dd4b9f8396 0x2fe63978bf70c3e)) (q (w 0xa2a5fdc7990f99 0x6ba5fec2610482 0x2ffe02b81110076 0x110a600c61f11cd) (w 0x1940894c0397f6 0x16042018b92980b 0x276c1a481410b0a 0x1e4a5c9c121173e)))))) (q (q (q (q (q (w 0xf7c10f86130fc2 0xd0c4214b9f8396 0x1e2c3f28612980f 0x302e0e583df1813) (w 0x2eca606c1cb1811 0x2f460f581e917a2 0x1a342d1863f0e01 0x87c0db81c7165a)) (q (w 0x303e3cc87930fe2 0x1e4610f87470f21 0x1312608c2f304d1 0x2134609c6b70712) (w 0x300c1ed85b30b46 0x211423b84d31816 0xe7420185470a96 0x30560e586129817))) (q (q (w 0x211442986b316ed 0x1f8460a8bc90b46 0x151c22187cd0f5a 0x42413f839d0806) (w 0x305e0d5811296ef 0x2f9e1ed83df17cd 0xf5a5bbcc0b16ee 0x8ec6084c0b8706)) (q (w 0x30663a687b29823 0x30145bb4c1b869a 0x13225bbc5850b02 0x211460ec47709a6) (w 0xe745f38c02983f 0x2f9e201854b180a 0x1914610c7211381 0x21dc43e86b71847)))) (q (q (q (w 0x308c4264c2590f2 0x309435d8853109e 0x1f8460a8bc90b46 0x151c22187cd0f5a) (w 0x307a611c39d0806 0x309408886bb01be 0x16cc2dc85a30356 0x151c61183db07be)) (q (w 0x4440d4826c983f 0x309e02f81129847 0x308c07080e50e82 0x1f8460a8bc90d2a) (w 0x2f2622187cd0f5a 0x156e3a087d70ab5 0x5b461180e101ca 0xf7c2d985b90d2a))) (q (q (w 0x307c5e483cb07b6 0x30725e4c39d0806 0x220444780df0d66 0x2f2403282170222) (w 0x2e4c0908b7717ce 0x5042c085470b0a 0x2e4e52e811296ef 0x2f2643e8bf910f1)) (q (w 0x272a5f3c74d0f79 0x10ec43f4bf9832e 0x30a63908bba983f 0x272a5fccbf911a1) (w 0x2ddc5c94c2b8402 0x18fc3814b778282 0x30be34a85da985b 0x30c608080ff001d))))) (q (q (q (q (w 0x9ba5bbcb7710a1 0x9a2619c1eb03d2 0xae44b84c3583d6 0x2ecc2a585850806) (w 0x1b7c30689110392 0x7243724c378d7e 0x276a61dc60f1873 0x2fb261ec60d0692)) (q (w 0x30744374c3f8566 0x21409b4c4190da 0x17c22187cd0eae 0x29a427c811300d6) (w 0x1b7a3abc5850806 0x310e30683db145e 0x16146218c3b0ead 0x2a9422147578282))) (q (q (w 0x30dc60287569877 0x28ec5bb81210282 0x2dde612887a8eaf 0x2a8a612c03d0bb5) (w 0x233a61bc1ed03d2 0x168c2da4c458c8a 0x123c1a48b50988f 0x10342eb4c498912)) (q (w 0x3092626c4071897 0x2e7c2da4c258076 0x308c61981ab0d2a 0xf6c1a64c338222) (w 0x31461738268989f 0x23442f9838915d5 0x1a22575c8d5113e 0x168c2d94c538c8a)))) (q (q (q (w 0x64c03581ae98ab 0xfdc2b483d698af 0x24844a98bc909fa 0x21ec435887d05ae) (w 0x21ac39788789793 0xf9c2dc4c5990f6 0xbdc3814c5b87c6 0x2ecc10f863f036e)) (q (w 0x1a343d187970fee 0x16d43cd83cf0f7e 0x305c62d8c0d188e 0x30142a884ed0af2) (w 0x315c62747978af2 0x1fe428887ad0f06 0x101431f8c0f0fe2 0x16e43468c270e02))) (q (q (w 0x305c5ff8c470b6a 0x160c1ee8bf5173e 0x2f3e23b8bce97eb 0x1e5c0a08c0517e9) (w 0x1d023cbc1210eae 0x4443c980e501c2 0x71c0d5816d043e 0x309c5c38c228f27)) (q (w 0x316c60685b50d2a 0x13b42a88c1717fe 0x101431f4b878af2 0x309c50487010fe6) (w 0x16d45ff80e10d1a 0x2e7c3c98c33188e 0x5042c18c0517a2 0x1d5c0908797170e))))))) (q (q (q (q (q (q (w 0x98435386f28f27 0x30323f9c2d70f2f 0x53460b4b8787ce 0xbac3f88c2c973f) (w 0x311c34689710f32 0x2e1c5cf8c5b0b6a 0x1d5c09084ed0aa2 0x2fd63c982110416)) (q (w 0x303e60a878f0fd9 0x2daa611c68d0e01 0x2e1e6078b8705d6 0x16d4623868d148d) (w 0x303c2da4a47970e 0x1c1c38082eb0d1a 0x2e7c1ee8a47080a 0x1d5c0908bf50b06))) (q (q (w 0x1e4c108820b029a 0x291e36387048f27 0x1c944454b8785d6 0x1cbc46a4bf58e42) (w 0x29a25facbf5111e 0x1ca446b4c2d89da 0x30ce5fa88d3111a 0x1c6a62bc3e70b65)) (q (w 0xb5c5ef4c5d8c8a 0x1e4c420850f10a2 0x118c3424bdf8eae 0x233c44e86450be6) (w 0x317e46988d7103e 0x17cc630c3890bc5 0x1c844274c638c8a 0x319e2d18c2498cb)))) (q (q (q (w 0x2f7a634c4770945 0x316c6164b9f973e 0x313c2888798985b 0x1eb43f08c150b72) (w 0x1eb662d84430f9a 0x160a3f0cc470325 0xf023d6cc2d0f5a 0x20842f9838908c6)) (q (w 0x30b646a889f11a2 0x1d6c04282b10269 0x303e60a8c0f0fda 0x16e419e8c651859) (w 0x305662d8c0f981e 0x17fc2f185a10b69 0x317c32285f30712 0x234c46b88cf113a))) (q (q (w 0x8245bb86bb182a 0x1b2c5fc8aea982b 0x2bae37b86ef0d46 0xb9c5fcc2ad0645) (w 0x30b43658bbb0de6 0x2bac2ff85b9067a 0x2bf45bb8c1510a2 0x151c2038b7f0162)) (q (w 0x303c4284b778a1e 0x30ac13e4c0f98b6 0xab419182e7148a 0xcf461686cb0de6) (w 0x214457585ff0b72 0x20fc35d8241181e 0x100457e8b7f0162 0x6a43d68b770b06))))) (q (q (q (q (w 0x143c089805500d6 0x43406f8bff0422 0x309c0a682170416 0x1e4c3ab8121173e) (w 0xc8a3c9cbdf029a 0x1d243c682e90562 0x38461382110416 0x1e4c60b8bff021a)) (q (w 0x1bba3c9cbdf029a 0x1ac1d647ad8bfe 0x160c202870095d7 0x7243704b778aa2) (w 0xbac1914b9f8c1e 0x303e51786e097bf 0x3a60ac42b0759 0x2f3c4364c17805e))) (q (q (w 0x27445cf4c2d90de 0x149c3c94b9f8c1e 0x65c13e47578eae 0x24545e3849e8f27) (w 0x187c0bf4bc78996 0x31ae02b8a4098bf 0x212a636c6bd16ed 0x17c3a447578eae)) (q (w 0x31c605a848898df 0x1cea61cc1cb1871 0x31ce38c871f0c8a 0x7440d68bff0fc1) (w 0x1e8c3c2877f02ce 0x2f2c5bb47e18f42 0x44c3df861300d6 0x1eac3f285150a4a)))) (q (q (q (w 0x1f8418087470f1a 0x1f861928327051e 0x2fac0c987830f65 0x316c5ff8be5188e) (w 0x1f840b381d1035a 0x17c0d947e1864e 0x1c844ba4bcb82da 0x134c49f49758d96)) (q (w 0x234444f8beb88ee 0x1aec4288975115a 0x213c0978a1f107e 0x6c403581331546) (w 0xc940f982f103de 0x1f8629387e1064e 0x1f824bac1a704d9 0x1d5c090852116de))) (q (q (w 0x134c35d8bc68fc3 0x2204435887f08ee 0x187c366809096df 0x2f3437b86f3001e) (w 0x134c16b80d5019e 0x30b4116846308ee 0x2034437887b10da 0x2dbc13f887918b2)) (q (w 0x1540358065143e 0x2ff40b081b296df 0x143c5b78112978f 0x2dbe3f081210a4e) (w 0x1cbc3e18b8b16ed 0x2274490889b113e 0x307420d83d69717 0x11dc34d86cd0996)))))) (q (q (q (q (q (w 0x1a345bb4bff89a6 0x2fd42ff85b30f86 0xd4c5ff86f30dea 0x214423b84d3093a) (w 0x2e2e08680df1716 0xd345c582d710a1 0x2e2e504873d0f56 0x24843798c6d1159)) (q (w 0x22ac3e1872f05ae 0x1ac5c54bf59152 0x21046358a0917ea 0x14542928ba10226) (w 0x4845b78bcb0a4e 0x1f863f0850f0eae 0x1f825b7c2230385 0x131a3f0c1410a42))) (q (q (w 0x2fd606f8b8b8a8e 0x38443e86b31881 0x151c3cc87410a96 0x5842dc4bff81be) (w 0xf6c1ef89da985b 0x28243e784429883 0x44c238805700ca 0x16042018c410912)) (q (w 0x1f3e0908c270b0a 0x37c5c5c36d1715 0x4441d5858118db 0xe74035834309d2) (w 0x1f842ba81090f9e 0x8b446a47cf890a 0xf6c61d4c759042 0x1d6c3e94c3b989e)))) (q (q (q (w 0xf861f080850886 0x13e409180070ed5 0x4341f081370162 0x44c02b80650582) (w 0x2f2c1938325051e 0x21042c285810806 0x2f943f087570242 0x1f345ff810c87c3)) (q (w 0x156a27cc4030886 0x9b413480e116d2 0x16cc2dc8695034e 0x15c27c83cb07be) (w 0x2f2c20180651876 0x1c0a27cc27f107e 0x13e4089455b8d8e 0xf845f285850b02))) (q (q (w 0x4863f087570242 0x150a1f0c5a10b6d 0x270227cc4a107e2 0x187c4a947578c96) (w 0x4823e9c2db0ed7 0xfdc1eb41218f9e 0x1f8611281c28f9f 0x24a2090c1410241)) (q (w 0x60413e4b698e42 0x4844254bff81be 0xf6c1ef88e48243 0x1efc3f586109877) (w 0x31e63fc863e98ef 0x1b8a63dc51f0b01 0x19142f24c7d8d82 0xacc5ef4c7f8be6))))) (q (q (q (q (w 0x82c108878c97bf 0x320e17883249903 0x321632481970bc9 0x1f4a090c121108d) (w 0x1aa42f14c878e42 0x17cc1c48645099e 0x322e27484c89913 0x132a646c6a30e3d)) (q (w 0x323e35d838b0202 0x1f4c648c30d0e31 0x133a649c6cb0e42 0x11bc2434c9588ee) (w 0x1ca44738b18992f 0x88c4738b029933 0xeaa581c7290452 0x62c0d74c9b868e))) (q (q (w 0x327e11d826a993b 0x168c5be84090bb5 0x19145414ca18316 0x1ca43228b030be6) (w 0x134c23b8c129507 0x17cc1c483c49827 0x12841f883689947 0x329600580cf093e)) (q (w 0x1602653c6cf0de1 0x13c0814ca98806 0xeaa655c4c9098a 0x149c2c04cad867a) (w 0x127c4cc84a0995f 0x273629389cc9333 0x32c62a8854b0f7d 0x32ce2a8854b0f85)))) (q (q (q (w 0x1c1a5d8c46f1761 0x143c2c04cb58c5e 0x32e620e871e996f 0x2dba21bc4370b09) (w 0x1f4c4734b6f8452 0x32ee1b684ce8fa7 0x11dc48a4cbd81be 0x33061618326997f)) (q (w 0x1e72661c389098d 0x8040ce479d819e 0xef2662c5e90bc6 0xef2663c3c50046) (w 0x33c2504cc986d6 0x3336101865c9997 0xefa667cbbb1382 0x37c1374cd18086))) (q (q (w 0x115c1df4cd3898e 0x1b5a03bc07706ae 0x404263445789fe 0x11fc0074cd58716) (w 0x336632589f499af 0x242a66dc64d0e2d 0x98266ec61d0a7e 0x101c2c14cdf8936)) (q (w 0x2842670c42b074e 0x18342d94a118d7a 0xfcc1b44ce38682 0x3136626858299cb) (w 0x1faa673c03f06f9 0x33a6308834f0f62 0x9b2654cca90b09 0x1d245b28ceb8322))))))))) (q (q (q (q (q (q (q (q (w 0x175a676c78d0f12 0x3134677c4050802 0x33c63f88640989b 0x33ce055801d0151) (w 0x318a67ac5670989 0xd2c2474c638d66 0x33e615f86e099ef 0x1b5a67dc41d0731)) (q (w 0x1842384c709054a 0x3ba67ec7470fca 0x22a67fc0070eca 0x340605480ab003a) (w 0xc8a681c1470e7d 0x22c0564d0585de 0x111c2ce408b80f6 0x342620d839a9a0f))) (q (q (w 0x2912685c073001d 0x1cb43774d0d8d6a 0x34462a384ae9a1f 0x1bba689c53b0949) (w 0xd0c2474d158c2e 0x1ac43228b029a2f 0x346e1a183aa9a33 0x2b6268ec0470731)) (q (w 0x18643454ad9808a 0x348607e84c89a3f 0x160a691c7251489 0x106c1cc4d258872) (w 0xdc42eb4d278992 0x151c39f4d298c66 0x34b60c78aa29a57 0x170601785c102fd)))) (q (q (q (w 0xd3a582c35b1609 0xdfa697c73d0f56 0x17fc57b4d318812 0x18e436389709a67) (w 0x12bc38387050812 0x186c0ba85c69a6b 0x34e621c857e9a6f 0x132a69dc5a70b8d)) (q (w 0x2c142524d3d88ee 0x18bc104866e960b 0x350631b87009a7f 0x350e07180e70e99) (w 0x35163e183cf1666 0xdbc205c40b0821 0xcf424e44118c6e 0x352623b849c9a8f))) (q (q (w 0x352e26e83590939 0x2b02582c4dd1609 0x7d40d04ac180ce 0x353e29d86f69a9b) (w 0x34f26a8c45f0d15 0x30e41934d538202 0xce42cb4d558586 0x355e2b084470b2a)) (q (w 0x356626b845f0b39 0x356e27684f50911 0x1aba6aec0e90965 0xb424f4d5f8b4e) (w 0x5042c24d61893a 0x35960a0810c9ac7 0x1c0a6b3c14d0219 0x193438d49ff93fe))))) (q (q (q (q (w 0x35ae26f89229ad3 0x35b622f84d70b29 0x35be39684650b35 0x19446b8c3850bc5) (w 0x191438a4d738d62 0x111c2cb4d758d62 0x1adc6304d778ac2 0x35ee22683d69af3)) (q (w 0x192c6bec5650e35 0x360611a89169aff 0x5ea6c1c6b70995 0x1adc49f4d8583be) (w 0x361e2e184a2927f 0x33226c4c3590941 0xb643784cc9998e 0x16726c5c6250d96))) (q (q (w 0x106c2654d8d889e 0x5342c04d8f8992 0x127c1f884a09b23 0x13e627c849e9b27) (w 0xc926cac38f11d9 0x1afc4ab4d97842e 0x366e29c84a49b33 0x3676262804f0991)) (q (w 0x131a6cfc3f30c51 0xafc4754da18722 0x369602684ca9b47 0x369e21485470b29) (w 0x36a630b861d06d1 0x333638a8ccd0e31 0x2f326d5c54f1b31 0x9ba6d6c47709a6)))) (q (q (q (w 0xce408f4daf8302 0x36c60a183248673 0x1bca6d9c38d0785 0x1a946ce4db58d4a) (w 0x2b8437b4db78d36 0x1cc40ab859895c3 0x36ee09f83229b73 0xd541df4dbd858a)) (q (w 0x18c44a84dbf88a6 0x370e1ac84a49b83 0x262c1eb4dc581a6 0x50c193498b899a) (w 0x329e30b8ca69b8f 0x36826e4c1f70d0d 0x1e44024da181f6 0xe2c6df898a900b))) (q (q (w 0x18aa4c5c07301f6 0x11ec6c44dbf83c6 0x263e2ae898e9b97 0xc826e6c731128d) (w 0x1b442864dcf85de 0x105c38d4dd18abe 0x36740074dd3882a 0x375e35286ee9bab)) (q (w 0x37661f483ed093a 0x17aa6edc079077d 0x27ea6eec6b70712 0xbbc1354ddf8586) (w 0x10f43394de1846a 0x7843154de3843a 0x379e23e8d9c9bcb 0x9426f4c2190ce5)))))) (q (q (q (q (q (w 0x11fc49f4deb857e 0x44c4d785849bdb 0x17d41ac83bc935f 0x17326f7c3830892) (w 0x51c1914df182c2 0x1cc20a83be9be7 0x13126fac0fb098e 0x374c3434df78732)) (q (w 0x37162708dc49bf3 0x25de06984d512ed 0x9f26a4c3591a91 0x11f42644dfb85ce) (w 0x37fe35485c49bfb 0x1712700c6cb153d 0x361635485c91b0a 0x372a701c45f078d))) (q (q (w 0x1cb44b54dcb819a 0x381e35d827c9c0b 0x1b2c30b87210ddd 0x382e0f886409c13) (w 0x242a706c53b0939 0x23fa707c53b0e46 0xf4c2b74e11842e 0x299e35d8a669c27)) (q (w 0x1d5a70ac5470b2d 0x1df40c947578aca 0x7760ee817a9c2f 0xef466383f306d5) (w 0xf442268cd89c33 0x24141364cd98e4e 0x13241ca8cd69c37 0x197a66bc6b7098e)))) (q (q (q (w 0x11b42594e1d83f6 0x1074023839a9c3f 0x178a710c3bd078e 0x1adc1cb4e238d62) (w 0xf3a712c5e50bce 0x2faa713c3e709da 0x1ae44ef4beb8d6e 0x191435885ea93bf)) (q (w 0xbcc17a89709c53 0x38b6017817a9c57 0x28d2717c14d1045 0x33c3a74a358a3e) (w 0x11f44c74e3188f6 0x114c1eb498f8a6a 0x2adc37a4e33888e 0x343255bc6a90d4a))) (q (q (w 0x24141354d0d861a 0xa6c0e14e3581d2 0x38de37986ef03c2 0x33d23ffc7ff04a5) (w 0x269267ac6b308fa 0xb2437149a58d7e 0x8e400c8cfe9c73 0x38ee1298257046a)) (q (w 0x38f607e84d9098d 0x252a71fc6270b95 0x3b45eb4e418a72 0x390e3c6874917af) (w 0x1972722c1cf0dc9 0x942102c205084a 0x12ca722c2c91c8a 0x391e076826d007e))))) (q (q (q (q (w 0x1f72724c40106fd 0xfa43424e4b8f7e 0x32fe2698cbe9c9b 0x38f2657c147195d) (w 0x4fc0864e3d8ac6 0x2abe0cb8aae9c9f 0x12c2728c1550155 0x1940d74945928a)) (q (w 0x395629d89769ca7 0x362272bc1750e89 0x291272cc47709a6 0x2db272dc6450d62) (w 0xab437a4e5d8ed2 0x19d4193850f0bfe 0x10fc0a78e5f8b0a 0x169c6304e61843a))) (q (q (w 0x398e1f283a698c3 0x1c6a732c2ef11f5 0xd9a733c62f0a8e 0x1a942674e6987e6) (w 0x2a22736c71f1cd7 0x37c2674e6f8a8e 0x39ce09e81129ce3 0x128a73ac62f0cd9)) (q (w 0xfb42e24e7786b2 0x259627189649cf3 0x2c4273dc2ad1311 0x36d45864e7d8c9a) (w 0x167a6dac4df0a76 0x153c6c84e7f882a 0x117c26e859e9b23 0x100434789d29d03)))) (q (q (q (w 0x1ae45574e8396ee 0x3a1628f8a5a955f 0xd9a6f6c0f71bd9 0x11643454e87805e) (w 0x14f45704e898c3a 0x554232859c95c3 0x11dc2688b0c9d17 0x3a3e35e87189d1b)) (q (w 0x362a6dfc3fb1b7d 0x1c8472d4d8b8e4a 0x35262698d489cb7 0x37b26e5c4e11b95) (w 0x13744014ded89b6 0x1fee27187fa9007 0x376259dc7271675 0x135c6bb4dd987d6))) (q (q (w 0x354e35d8d529aef 0x37ba402c4e31009 0x14dc3d44def89a6 0x1ff626e87fc8f53) (w 0x30f2644c6b31911 0x136c4c54c3d8a52 0x355e26b8d569317 0x1f9a492cc331249)) (q (w 0x1c8c5a147e78e4e 0x2f2662c8bc89687 0x2a0a62cc6b51925 0x1acc6674a838d62) (w 0x1f4e39487d29927 0x2e7a5a6c69b1699 0x15542084b9f838e 0x31ce3588c728823))))))) (q (q (q (q (q (q (w 0x1fe03f80090101 0x20606d800b01b9 0x36e2b683d50ae1 0x3762f3869d0bd5) (w 0x31022b6c47b1949 0xf74621457187ba 0x17ae2948c3a8bcf 0x2a6a208c42d0821)) (q (w 0x5ac4a14a9b8172 0x144428e83ce9877 0x310e2d189d89883 0x1bdc3cb86a51b0d) (w 0x270c4154ca58de6 0x1f1434c49c39542 0x361e0b88254999f 0x3a460c68057035d))) (q (q (w 0x9b2749c7231381 0xfcc37b4e958316 0x283e3178a0e9d2f 0x3a1a74cc4610b3d) (w 0x38c2594e8787e2 0x3a761b98e9b88ea 0x3a7e147829104d1 0x7ac515ca2b0bb1)) (q (w 0xdcc2eb4ea183da 0x2d22752c5a31d47 0x3a9e25783a708d6 0x1aba754c0e9021d) (w 0x3ab63658eab8d6a 0x3abe30f82db0ded 0x3ac629a853d07ad 0x19340f08e371631)))) (q (q (q (w 0x18741eb855f1382 0x1d5c758895b0dde 0x13742ca4eb38d96 0x13647454eb588be) (w 0x1a4c2444eb78ac6 0x3aee07184b09d73 0x38c75ec3791389 0x156275fc8e3095e)) (q (w 0x127a760c7990fae 0x3b0e3ce84a30766 0x3b16075823d04d9 0x3b1e2948a21090d) (w 0x5ca764c1f10c85 0x3a470d4ecb838e 0x3b3e0a285849d9b 0x3b46423854f10a5))) (q (q (w 0x2af2769cd25109d 0x1c6476849d193a2 0x3b56352869f0a8e 0x226a76bc1451011) (w 0x184a76cc43f0876 0x1a4c2db85b3039e 0x39fe73f85989db7 0x2d4276ec51f0afd)) (q (w 0x181c244848f068a 0x158c2674edf8dba 0x1a3c6a04ee18d66 0x3b962688e0c9dc7) (w 0x19b433981cb1735 0x9a401d80f09dcf 0x11c2634ee984d6 0x18144b84eeb8086))))) (q (q (q (q (w 0x3bb62db85b507ca 0x2a6635b83891531 0x3bbe36285530e01 0xdfa481c9030e05) (w 0x15544b84ef18f7a 0x8dc1294ef38aa6 0x116c22783d69deb 0x2c9431286ee9def)) (q (w 0x3bee35484a29df3 0x3bf62c183dd0b01 0x233277fc4fd0ad5 0x15ba780c6370c76) (w 0x132c20d8f0389fa 0x31862f88c609e0b 0x1a12783c16b1161 0x1d42784c1df03aa))) (q (q (w 0x155438347518e7a 0x3c3621c86729e17 0x1a6462484f11c95 0xc9c1748c809c97) (w 0xdbc1d34f0f8646 0x1a542ec4f118856 0x3c560c58f1384da 0x11fc35d80ff0991)) (q (w 0x3a5e1f88e969e2f 0x1bc437b86cd0a81 0x3c6e0b582549e33 0x1bba73ece7d1a45) (w 0x2c2c4154f1d8d4e 0x13642cf4b0b906e 0x3f45334f1f82ae 0x2d8c04380a294cf)))) (q (q (q (w 0x76419d4f2180ea 0x100c3364f2383c2 0x122a792c6370e02 0x70416e4f278686) (w 0x15243e14f29837a 0x7b431f4f2b8a9a 0x3cbe2968a5a9e5b 0x2712798c30d0e3d)) (q (w 0x13842524f33867e 0x3cde1ad80d11e6b 0xd6c252801f077d 0x2afe0c08abe9e73) (w 0x122279dc1810bd9 0x153c4704f3d8a3e 0x3d062f785e49e7f 0x178a7a1c16b0365))) (q (q (w 0x3aa27a2c5e500a2 0x1ee41bf4f4780d6 0x62c5644f498f86 0x3d360c582689e97) (w 0x3d327a7c18b0361 0x3b44e24f4d846a 0x3d4e5fd84409ea3 0x3b327aac60912e1)) (q (w 0x1bfc1374f578316 0x3d6e35887169eb3 0x3bc27aec36d01b9 0xdb451e4ef18e9a) (w 0x1ae42f68a3d84fa 0x9b434b8d5c9ebf 0x17127b1c0e91ec3 0x1a627b2c5c71c5a)))))) (q (q (q (q (q (w 0x1bf434c4f6788ea 0x3dae07584b09ed3 0x6c27b6c6b11a45 0x3340074f6f80d2) (w 0xb405d800e9ee3 0x3dd667f84b29ee7 0x9a27bbc4031389 0x2e346ae4f7991e6)) (q (w 0x11dc7724b8d81d2 0x14ec23b8d609dcb 0x3df6256826e9ef7 0x7442da4f7f95fa) (w 0x1ec1e24f81839a 0x8dc11c8b5a9f07 0x62c61789b29f0b 0x2f9e5f3837c985f))) (q (q (w 0x257a7c1c4db1f05 0x3e1e11e895f8e82 0x9f27c4c1690365 0x1b27c5c2e701be) (w 0x53419247518ea2 0x1b0428b86de9f1b 0x26fe0c589be9f1f 0x9ba7c8c5471ef1)) (q (w 0x1ac0d94f938316 0x30bc7be8f789f2b 0x36927bec18b05de 0x12a434c4da580a2) (w 0x3e5e31a89708953 0x311a7ccc51f1435 0x3e763008f9b82d6 0x1e027cfc6bf0dc1)))) (q (q (q (w 0x144c5554fa18e92 0x3e960b082569f47 0x3e9e262836d1449 0x3ea621c854f0afd) (w 0x172a7d5c46b0911 0x2d943c44fad82c2 0x3ec6015817a9f5f 0x345a4fcc54f13f1)) (q (w 0x38447a4fb38a3e 0x3ede11b82509f6b 0x1c02608cc110f21 0xd427dcc5510c76) (w 0x27127ddc74d0f66 0x145c64b4fbd8aa6 0x3f0611c8b7e9f7f 0x3f0e0b382110365))) (q (q (w 0x43a222cbfb0889 0xd2c2db4bfb81c6 0xdec57e4fc582da 0xf8c2c24fc7831a) (w 0x156a7e4c431075e 0x3b8c2574fcb85d6 0x19944a84fcd8802 0x3f46035810e9f9f)) (q (w 0x44a7e9c0650881 0x1ac1d74c6f98de 0x3f5e0f781b09fab 0x3f663c481891411) (w 0xb9c7edc2190641 0x1b0427686de9fbb 0x160c2898b6c9fbf 0xadc3704fe18b02))))) (q (q (q (q (w 0xb9c38d4fe38d86 0x3f9e31c87889fcb 0xc827f4c1c912e1 0x19b27f5c2c3042a) (w 0x149c51d4fed8396 0x3fc6107878c9fdf 0x3d827f9c51d0b09 0x3fd60748039006e)) (q (w 0x19b27fbc2e70645 0x3fe630386df07ba 0x3fee2018407074d 0x3ff617882eb0f19) (w 0x23ee3188ab111f5 0xf3a7ffc6b904f9 0x1a342ec50018812 0x40163188a892007))) (q (q (w 0x10da803c1470b09 0x3b450444378a46 0x7bc0f985d8a013 0x275c0d28250a017) (w 0x2762806c2350642 0x1f6e0b583430fb6 0xefa4ecc345091d 0x74433a500f8852)) (q (w 0x24e61a18938a023 0x279a809c14f1b2d 0x19ca80ac9170d2e 0x39241bf90178812) (w 0x39c80cc7410f6e 0x11b447184af01c6 0x15c073810ea037 0xe401f81b0a03b)))) (q (q (q (w 0x14643cc501f86fe 0x11b4257901f0f6e 0x20ec37f8db0a043 0x110480f8e1f1a86) (w 0x1e641e787cb0f6e 0x10148108d5b0f16 0xf8c10c866f0cea 0x1f2e23684890916)) (q (w 0x1edc6a1901f0965 0x405a6d8c799079e 0x11b425790210802 0x10342018672a02f) (w 0x36c66ad8db12043 0xc9c811c2c11ff9 0x15c43028ef2a04b 0xbc437f86730cde))) (q (q (w 0x36c480d502785d6 0x11b4244848b07c6 0x1a6431c8bb89b63 0x1e0c05986c51dde) (w 0x1edc3de87410f32 0x6ca5dcc03d203e 0xf480c501b8032 0x406623688e3095e)) (q (w 0x1d32814c8e301d6 0x1c8c5ae502b81da 0x1d341bd84b2a05b 0xa44190502f9a86) (w 0x121a818c23f052a 0x2e1a62bc34918ae 0x1a62819c3cf0aa6 0xde4625503589e2)))))))) (q (q (q (q (q (q (q (w 0x4346a183cf1d7e 0x168c7e3813f0a32 0x122c1a5848907c6 0x10244a04c4b88da) (w 0x40e62aa84af206f 0x1392625cc4b1099 0x13961e183c108be 0x21447fe8e5b10a5)) (q (w 0xc9419382e70582 0x38c073813f0e92 0x1214272836d0966 0x122c19e8109094e) (w 0x44a81dc5f308da 0x40ec81ec055027e 0x7bc36d8320a077 0x1dec81881930d32))) (q (q (w 0x39c2d787410e92 0x2fec08781b10366 0x6b25fdc34b08da 0x1a642d7878d03de) (w 0x40c414786db0586 0x42c3a48325064e 0x13941b684b301c6 0x40ec5fd805500ae)) (q (w 0x42425384850be6 0x122c1a5833d0912 0x213a36dc5cf08da 0xd0c12686db1b62) (w 0x173c236848b0696 0xdb481e84e48db7 0x4d2272c109094e 0x1e341588323052e)))) (q (q (q (w 0x1d2439e8755010a 0x12cc07180e7027e 0xf8c19e848509ca 0x11b4245834b0912) (w 0x17cc1058211042e 0x312c36d8219109e 0x11b4603848a852f 0x39242574297852e)) (q (w 0x1554796855a89cb 0x86442746db9ffa 0x301e30786e097f7 0x312e0c58ec51389) (w 0xd0c1a58ff51e92 0x122c7548d5b07c6 0x11b46ae84070912 0xa5c6d8c0e911c6))) (q (q (w 0x210416b8954852f 0x392614a823e92ab 0xa5c5cacb951081 0x6cc0f48192852f) (w 0x11842cd4ff5835e 0x21b440688730e62 0x15c087503184fe 0x40f66a1874d2077)) (q (w 0x6ba4aac55512a9 0x36c414b503f807e 0x5cc0db823e852f 0x13c47fa86991b63) (w 0xdbc6a2877b0eea 0x1d043a487c500d6 0x38c0748d431a5e 0x41061f184af01ce))))) (q (q (q (q (w 0x410e37a86bd0e01 0x34bc822c13f184d 0x4114820504786e6 0x11b4257824d208e) (w 0x41161f180e701c6 0x2102823c6c30dc1 0x11b4244848b208a 0x6d40c9504591c6)) (q (w 0x3fd476581730362 0x734180831ea093 0x3b2c0b981b7036a 0xc7e14b90448603) (w 0x2a22822c7311091 0x185c6e688790d7a 0x148413f887510e6 0x6bc2ea88532086))) (q (q (w 0xdcc69780150032 0x238c07380e301d2 0xb5c24583e3095e 0x11b4244850f1256) (w 0x169c34d85e8a097 0x21cc43b85f11b9a 0x148413f887510da 0x5400c81af0302)) (q (w 0x9348259041068a 0x12bc1b688e301d2 0x11b4244848b0a1e 0x412e3c18ff4a083) (w 0x4104826ca8110a1 0xf3a18fc297063e 0x350c6978aeb0806 0x2102820c4ad01c6)))) (q (q (q (w 0xf8c8208c27027e 0xa5c2458d5b203a 0x413e18f846d0912 0x2a2c09e903110a1) (w 0x309c09d8579209e 0xa5c0749041068a 0x407418f8d5b0a8e 0x122424583e30a1e)) (q (w 0x17c58f503188da 0x12cc087840700d6 0x356c1f19031209f 0xa5c23684890916) (w 0x17543814297863e 0x1f7434c431f8d8e 0x1dec3ba90488fbb 0x3bc2818c7410e92))) (q (q (w 0x9bc0c483cf067e 0x101c2a982ef1efa 0x6c2828c46d0966 0x1c6a765c1af1d96) (w 0xe846974e759cea 0x356c8275053802a 0x122424583e311c6 0x1754137504f88da)) (q (w 0x5ac36e8256a0ab 0xc9282bc83d0fc6 0x41666409025a04a 0xaf412b505b970e) (w 0x351282fc16b20bb 0x95a830c36f0a32 0x3afc80b50638262 0x184c3c68519041a)))))) (q (q (q (q (q (w 0x95412b81d1046e 0xd0c41e87e302d6 0x38c3a48d430fda 0x122c1f188e301ce) (w 0x34ba75fc46d0912 0x12bc0718ebf20c2 0x122c1f188e301ce 0x351275fc46d0912)) (q (w 0x145c82b8d2f06de 0x122424583e31d7e 0x12bc47180e701c6 0x418c41e4ebf88da) (w 0x41862ea8ff4a02f 0x41964a0840912e1 0x405a833c37912e1 0x309c244848b0032))) (q (q (w 0x3afe14b846d1d7e 0xf8c6ad901d2081 0x413c23684890916 0x41061069020a02f) (w 0x1e343f683cf0c26 0x8dc7c0903d0e92 0x16b412a82570472 0x407441e87e302d6)) (q (w 0x122424583e31ab6 0x405c82b901708da 0x3afc14b846d0912 0xa5e14b883c8b5b) (w 0x10343bd85d71fe9 0x6cc0f489710f0a 0x1a5411b81c9035e 0x6cc14b825504ae)))) (q (q (q (w 0x43c1f18019095a 0x12242458d5b1d52 0x3afc2d6800100be 0x1e0c830429788da) (w 0x16b60d783cf1dce 0x400275fc3db1a5d 0x3ff4382870709e2 0x283413e50018e92)) (q (w 0x1bcc19d869b12fa 0x7cc8324a0d8e62 0x3ff280bc94111c2 0x4c403683211f86) (w 0x1d4c640905b0286 0x40f65c383cf0f7e 0x17fc39687cb106d 0x122428790430de6))) (q (q (w 0x11b424583430696 0x1c0435e88310df2 0x65c1208ffe8f97 0x1f2c17789cb104e) (w 0xde4785883505ce 0x37c41c903d0812 0x12bc01e848907c6 0x122c1a1834b11c6)) (q (w 0xb0c60347cb88da 0x1f2c35f9017180f 0x12bc4128829170e 0x11b4244848b07c6) (w 0x3ffe39689648f97 0xbbc827c281107d 0x210481e84091e16 0x12bc01e83e3052e))))) (q (q (q (q (w 0xd0c1a588e308da 0xa5c28c87cb107a 0x1f2e236848b0912 0xf5a785c95b113d) (w 0xa5c411503d956a 0x41860d28aa2a0af 0x30343209065988e 0xac414c83210432)) (q (w 0x210434c8e4b0372 0x1fc4059837f0b46 0x1f0c3cc874d0f72 0xf424483e3079e) (w 0x11b424583430696 0x41a6140887c9c97 0x41ae2f9845f0779 0x2132836c72d11a9))) (q (q (w 0x138c22f83bd0be6 0x19b4837c843109e 0x1c8c36586ef0bfe 0x21441a1833d10a6) (w 0x1024200836d0a1e 0x146482b8e4b06f2 0x238c3e584890916 0x1f2e424846d095e)) (q (w 0x2192725c5f30779 0x2a043e550719bd2 0x18c48148bb88f97 0x12bc47186730812) (w 0x2ee61a1834b08da 0x21a4814c55f07ad 0x1184405821b1772 0x21942cf8e7f0852)))) (q (q (q (w 0x3ffc3988db9156a 0x2864433898309c6 0xa5c411828510be 0x1f2c54083150b56) (w 0x122c24483e30a1e 0x174434c47cb88da 0xf342788eef06fe 0x41240a1806c9773)) (q (w 0x2ee458f837920b6 0x1de43da87770ea6 0x2cc3d587b30f62 0xf41f18d2f069e) (w 0x1df4824505b895e 0x41ce3c587c30ee2 0x1e0c3a680eb2091 0xe841b983cf0eee))) (q (q (w 0x994765507586de 0x1e0c82450778d32 0x16962d287c50ee2 0x2cc1d083730d32) (w 0xf44ab8cff20b6 0x3ac82d4783895e 0x12bc01e83e31a5e 0xf8c3c184f120ea)) (q (w 0x238c42084af007a 0x32d406e478388da 0x99c0c588890be2 0x221c43f828110d6) (w 0x11b4257836d10ae 0x2ee48334cb58302 0x1dec3c487870326 0x34c43834bb98f0a))))))) (q (q (q (q (q (q (w 0x1eec5dc82ef1efa 0x32d45c382111902 0x640d981af03d2 0x1e0c0018345002a) (w 0x11b4257803d07c6 0x146458f478391c6 0x2eda5dcc3e306f2 0x50c36483010372)) (q (w 0xf340368699042e 0x2ee41bf90490f8e 0x3ac3d880b308da 0x1de43cf803d1a5e) (w 0x1d4c3bb87ab0f6a 0xc061f1834f0f66 0x169434c84f120e5 0x41da1e6d0310166))) (q (q (w 0xf3c3e2877509e2 0xf34075874d0e92 0xc041b783a106e6 0xf41f1846d1082) (w 0x1f0c3b180ee8603 0x1e043a580ee879b 0x14641e683791fea 0x86483743cd807a)) (q (w 0x22fc2f88e2889e3 0x22ec44a88c3117a 0x8641e6818b09e2 0x6cc0d781811082) (w 0xc1a280150032 0xf8c19e88e30602 0x1e0c23684af06da 0xf3615990468603)))) (q (q (q (w 0x13c61a2836f1389 0x12242458a810601 0xa5c3e5882308da 0x16b410d84408603) (w 0xa1441e45a58366 0xa1414188548b5b 0x208c2d683008e97 0x1d348004301852e)) (q (w 0xde40c389708ef3 0x1f2e70b87888f07 0x3ba149c2930d31 0x310458f87690006) (w 0x406a5dbc51107c6 0x10247a44bb9802a 0x12242908300996b 0x66c2f4430188da))) (q (q (w 0x1e5c2ff8c2c9a63 0x5544044c2d8dee 0x38a63bd8ff49c2f 0x400620084090cd9) (w 0x11b4257803d19fd 0xaec12b501b91c6 0xc5c479503182c6 0x6412a82570366)) (q (w 0x40c41f18779002a 0x72412b47798916 0x72c0d9505b82c6 0x18c47778b1ea0cf) (w 0x2102837c37306f2 0x41ce80d8239122e 0x23d427882f31319 0x250c0b581631a5e))))) (q (q (q (q (w 0x12bc01e823501d6 0x122424583e311c6 0x41ce839898d88da 0x222c3be8a891fe9) (w 0x7240f48e050f12 0x221c3488237055a 0x95c0d981af110a 0x543bc894304aa)) (q (w 0x41cc00181690696 0xf4244848b0a1e 0xc04471846d095e 0x17d41de4779852e) (w 0x184a839c4e308be 0x5ac3f1825703a2 0x250c0b4898ca0eb 0x41de1418874931b))) (q (q (w 0x41dc702828310f1 0x1f041478788a0f3 0x1af434c82e50e0a 0xab483c906f0de6) (w 0x954129816b02c6 0x1cc4257901b0472 0x122424583e30a1e 0x2a240c942e588da)) (q (w 0x7a43c290790ef6 0x1a4411b82ad0392 0x95412b81b3035e 0xb940b4834b002a) (w 0x122c47184af007a 0x263423684890a1e 0xe841b98ff485cb 0x8d40b188f4a0df)))) (q (q (q (w 0xa5c1729056a0f3 0xb9642483010ef2 0x214428b82b7202d 0xf8c257823904a6) (w 0x1de623684890916 0x1df47fa85190f05 0x405e0f4905b0f12 0x9540d781b3046e)) (q (w 0x12bc01e8169002a 0x122424583e311c6 0x58c3bc507b88da 0x41ec80d823904aa) (w 0xa5c1728301131a 0x1b1c147870485cb 0xb9653182e48ef3 0x8340d881f10ce1))) (q (q (w 0x19142d38e228ce3 0x1464278498d8bde 0xf8c0b4816b1a5e 0x6b43c19018a037) (w 0x184c3c4820d0a32 0x34bc3f18f810dba 0x1d043f6877b20de 0x122c1f1874d1412)) (q (w 0x11b4257803d0912 0x8dc34a825711c6 0x405c0d9501984aa 0x8dc80c8015035e) (w 0x122c1f1901b04aa 0x11b4257803d0912 0x1efc3e3501791c6 0x406e1b783732033)))))) (q (q (q (q (q (w 0xdbc80d87bf0fb9 0x41be3e386988fbb 0x1eac3d883790d92 0xad43ee834f163e) (w 0x94c0b58a8b0a32 0x405c001823904aa 0x12bc244848b07c6 0xb96172830108da)) (q (w 0x1e22364c6b504f9 0x185280bc213041a 0x17d42e6507b87ce 0xadc7db507d8c2e) (w 0x221c839887e9f6f 0x41ce44288291116 0x40d23acc2110eb1 0x5ac1f184f10f8e))) (q (q (w 0x8d44a184890916 0x34ba81ac37308da 0x41fe244848b07c6 0x41fa840c1691285) (w 0x1d242368c3b206a 0xf943725083a102 0x3b40759082a10b 0x9a414c8698a107)) (q (w 0x422634886dea10f 0x238c25790830601 0x94a172c46d05ca 0x13c411c87dd0526) (w 0x3e22149c46d2036 0x20ca180cd2f20a6 0x21923eec88720ee 0x21a443088671c12)))) (q (q (q (w 0x1ad41868b5c90cf 0x345437788790c4a 0x1c8445f48e38d96 0x8dc6404d2f8e46) (w 0xa4e1ba82929f13 0x406e4258c6511c5 0x414e287854710a2 0x5a41808f8904a9)) (q (w 0xa4c58f80030002 0x11b482984888527 0xab47d28b228603 0x185c702872d20a7) (w 0x185c829896aa107 0x9543518faca0a7 0x3bc15682390dea 0x38ee19e850f1c76))) (q (q (w 0x401a83ad069d 0x38ee1f184ad1c76 0x1ebc71d82930965 0x15dc79587bf0ec6) (w 0x185c84188c30a9a 0xc0446b88cb11aa 0x356c28783e3067a 0xa4e23684890916)) (q (w 0xc0619f837509e1 0x2c644e0829b12e5 0x41f42e281db0d3a 0x1b2c56986170bea) (w 0x38ee36683d689e3 0xa4e17282970525 0x6ba7d6c039207d 0x3eb4259803b006a))))) (q (q (q (q (w 0xa4e82f82929f5b 0xaf448b8f890641 0xf8c7c4c7bf1ffa 0x1554244848b2062) (w 0x11b414982e50aa6 0x1f7682987dc8527 0x234c46388e311a9 0x414c80d88caa07f)) (q (w 0x143c19e903f10a2 0x151c23684890916 0x1cbc442501b9866 0x213c3ee903f8e5a) (w 0x122c287833d10a2 0x11b480d854f0912 0x41d450487e88fbb 0x95462d834b0472))) (q (q (w 0x3eb40b584890916 0xb9414987dd02d6 0x1562149c46d052e 0x19d43eb85771f12) (w 0x40c41f18b9b0f32 0x4084244848b1ab6 0x9c0ee47dd8432 0x1c8c42941dd8b96)) (q (w 0x3e2615d832098b7 0xa4c172846d0fb9 0x1ad41848bd88fbb 0x420e5ad85d8a037) (w 0x58c34a8239046e 0x95c129887702d2 0xab435a86b10c5e 0x214c4948bd90e36)))) (q (q (q (w 0x21442a388411782 0x1cc446149298a1e 0x2302845c8410e4a 0x422c46b888d0e56) (w 0x24a623684891252 0x423639287231109 0x3b44847c7251081 0x424e35a883ea123)) (q (w 0x3b444208bc117b2 0x129c49488510a8e 0xeb2494c7dd05ca 0x1d34180909580b6) (w 0x18c43e086990472 0x10a41a28ee70df6 0x21246dc859b129e 0x1f0c1e7854708da))) (q (q (w 0x153c3ae85550aa6 0x95a180c8411046 0x210284bc163058e 0x143c1f18301208a) (w 0xa5c23684890916 0x24a4172854f0fba 0x1d32149c8510526 0xd2c71383018472)) (q (w 0x122424587e304aa 0x101c7ba47dd82d6 0x9543ee834b0472 0x3eb40b5846d0916) (w 0xa5c236829302d6 0x3ac05b429385ca 0x10342ee87c6816f 0x40d41e781830d32)))))))))) (q (q (q (q (q (w 0x1d3483c8e430f92 0x2dc003874920fe 0x391c84082b5025e 0xf8c11a82531ab6) (w 0x58c23684890916 0x1bfc2ee40079286 0x333a05bc18b1e9a 0x9b4135818b0dfa)) (q (w 0x1bf63228f5a825f 0x30ec149800705c9 0x61c2ee40078526 0x169c3228f408527) (w 0xc2438c47c98d62 0x2a2c00347dd8d6a 0x62c2ee400788da 0x2b5c1d090489253))) (q (q (w 0xd3c3a680b30966 0x156418f84b295af 0x1e643eb876101de 0x6bc3df87811fea) (w 0x1754773821e863f 0x2342598323013e 0xc7c5db85770af2 0x3fd40db81b90522)) (q (w 0x8fc72481af0366 0x641a28015002e 0x1e543d58ad70006 0x1e2c1e787750f02) (w 0x122c1f18d5b0f7e 0x3fd200bc46d0912 0x1d9400c80150efe 0x175c05980ef19fe)))) (q (q (q (w 0x5c203840d0966 0x5e236848b0d2a 0x4252046c7751b61 0x1efc1a784070806) (w 0x47d6808d0f62 0x356c1f18017000a 0xa5c23684890916 0x3b0200bc00705ca)) (q (w 0x41a441d408d87c6 0x41b4461409f91c6 0x212c6f4809f1a5e 0x100c206883d10a2) (w 0x2362878547011a 0x2c8c79486cf13b9 0x218448c86f70dde 0x185c12c8b22813f))) (q (q (w 0x143c14088371c0a 0x21ca0dcc83f067a 0x212c0dc88310502 0xc5419e850f013e) (w 0x6e68118324813f 0x213a10fc1432049 0x85c10f423f8e5a 0x17547fe855a843f)) (q (w 0x6bc25982111902 0x540778ff50366 0xc7e3c080030032 0x1c04f823f1091) (w 0x18c4837409f852e 0x73c0d9423f8df6 0x37a433783a51736 0x1bee3df8219047e))))) (q (q (q (w 0x2c7c37d809f10a1 0x1efc3cc8761063e 0x1c14b808d0aaa 0xf8c1728d5b002e) (w 0x23623684890916 0xd3c04fc7b10ee9 0xd401d83ad1d96 0x420384030966)) (q (w 0x3b2c01d84b2863f 0x2c7c3ba837500b6 0xc7e000831f0f7e 0x1bee13f82811051) (w 0x21e443582d71c09 0x1bec3b2c87510e6 0x21409a46fb907a 0x1c0c17b81b7051e))) (q (q (w 0x5440c380b10d1a 0x412476584b30bae 0x3b9c1d2839f087a 0x1d3458f86fb047e) (w 0x1efc3d287810eea 0x15643c587550ede 0xc7c1e787990fae 0x356c244850f07c6)) (w 0xa8c46d0916 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,5839167541),(11,4575242938077166354483),(59,7969916788280344584325),(63,109961364504713),(64,116560313385109),(69,4219246337850592347589356008120452),(70,307039356430431395957772304390),(72,539804728798110070748749037703),(79,2662693),(91,4685936917715345662005),(109,139653010940118),(110,1071984270166769830),(131,117659959222405),(144,1026920227353051161),(151,1010197459141419770584160944150),(168,189328403846153099051824624549722617392413744463806468),(220,14905541204448215695392),(221,220455974060076),(238,8707894651363544957069),(258,131957436235919),(271,222109872168977),(287,1000293939306824141793743487026),(317,12819161239),(329,60480052314159),(331,5839167513),(336,138004615659709),(339,1108009767241474203),(340,563017031214342189),(359,122604070322238),(367,138551351550132),(369,138551150149807),(370,6308946005),(381,1432213955031851062),(382,4648867771589467684908),(383,56631426072631),(384,1842001388075270148),(390,140200551833772),(391,109407715909714),(393,139650863194285),(399,2028476196176672308781893372248071),(412,77681453772958617790742664),(486,68726725025851),(487,224306412503116),(496,124801348304932),(517,38387453479846891496267846),(519,968384434159108228),(520,572019280922140745),(539,563003284902903825),(546,33853465129440271045066768),(555,1144052860663341242),(596,4501446958981254275122),(606,1153060607593251003),(611,999917878962077846),(614,1013428127551529110),(626,807167736690847856388574085126),(631,633901773896658352168154661036),(632,633902378470253128074449723588),(633,563012082607079492),(636,76170591758970140204089492),(685,69826370846779),(694,8412688192242479177875),(696,55531042119757),(722,251436377571127437938342530006392084805229544594276358),(726,12953264180),(736,128106326491301),(755,68726255394893),(757,68725181653069),(824,508966136889860104),(868,9408695262138332397718),(877,549957119701187065921674457201578011402284),(894,9445881521099398504638),(900,1157563659545428159),(909,1153061708313116862),(910,968391031027835033),(926,213856219611140),(927,53332622876704),(928,216055242866692),(929,218254735982601),(930,9335097462319832473764),(931,213858904293420),(932,222652312633348),(933,106113140178996),(934,224851335888900),(935,7748447747163028619411),(936,21761550277852453192908804),(937,3350793),(939,77380661434359820882550991),(940,4362444832),(941,3350797),(942,106113677860960),(943,3186967),(945,3252503),(946,5131994378353961202858060786696246),(947,1153060608666992819),(948,3350807),(949,9445881522748665594029),(950,3350811),(953,3252517),(955,3350821),(956,69825297096763),(958,3252519),(961,255042852133805447219348078631),(962,216057927548972),(963,14646976032994075500562),(964,217707194990636),(965,213861052039244),(966,222105241501740),(967,224854020571180),(968,33852284393686771224117264),(969,74357461157846294518423702),(971,77380587498732848476881044),(972,216060075294796),(973,220458121805900),(974,117110136283270),(975,3187007),(979,123617351082568498106777646),(980,77380587593325485431103688),(982,1153060609606778989),(983,3252549),(984,3318085),(986,3187015),(988,3252551),(989,3318087),(991,222657145061452),(992,218259904036963),(993,217709342736460),(994,224307217989731),(995,222108194734179),(996,1148550411634647206),(997,30829748465705265861550086),(999,130306960736462),(1000,3318097),(1001,9408979020801700782261),(1004,3318111),(1005,55531042054197),(1006,9445881521098123124919),(1007,3187055),(1008,1085469776657350801),(1009,7248584757),(1011,77078356138425126672310420),(1015,59380406452277),(1017,77380587498735597255950484),(1018,140202833862860),(1021,8892371098750474723463),(1022,9335065928324669931654),(1023,2213848004917117108228),(1024,270245117787734022),(1025,8892362091552025682056),(1026,8892362091551219982469),(1075,66497561474192870334038068),(1132,463922444504809545),(1133,463924093772251215),(1134,1148540514956067020),(1135,67708074096648892068585638),(1136,69827377741886),(1138,563009333223923780),(1139,140200686117036),(1140,69825297276990),(1141,4026982453),(1142,9408812373322977894598),(1143,463909248217432086),(1144,463922444504735766),(1145,69825297104947),(1146,314454301432238054227293814788),(1147,1071984270166614182),(1148,47832447057945),(1149,572019281995808830),(1150,1153061708313116883),(1151,35737685065760),(1152,12483518613),(1153,572017629976780822),(1154,51682885394454),(1155,77380587570808037050065044),(1156,34088551882774),(1157,1153061709319864540),(1158,6174728277),(1159,9408839395470833500310),(1160,69827377725500),(1161,7969952822025367224453),(1162,7969952822025367494789),(1163,4362510386),(1165,1153060609405583580),(1166,60480052568134),(1167,8006697660041149349940),(1168,1148557007965921468),(1169,8117540287063797440665),(1170,66498004196050639363276864),(1171,192970331111500),(1172,60480052314167),(1173,1148557007965921461),(1174,66497598484775708381413400),(1175,77077323035185857238147232),(1176,9408979012007419617453),(1177,977365238222061640),(1178,123705863905344),(1179,77378373466070449354752054),(1180,454910297179234340),(1181,8006751703236677795904),(1182,74357498236005668642955430),(1183,8523368657784919367830),(1184,69827377872990),(1185,3691421732),(1186,572017632124526614),(1187,9445872513898734166197),(1188,6510256196),(1189,8117540287063797637321),(1190,9371923354684687646792),(1191,119307280056392),(1192,69827377872958),(1193,1153061709319864508),(1194,626464157476630468185081511990),(1195,572024229194113079),(1196,9408852905719019782279),(1197,1148557008301686972),(1198,9334908288592877338778),(1199,3172948079714691497988),(1200,30240126607365),(1201,8117540287063462060180),(1202,77380144799410671112683673),(1203,105007722922016),(1204,626473224678613065226743316512),(1205,9445872508951536042172),(1206,9371635122109512581172),(1207,8855126288044705611828),(1208,3320765255823988736044),(1209,1148550412171165868),(1210,247725469779279881),(1211,990910129817165977),(1212,5839167556),(1213,55529901023268),(1214,9445872497403912134830),(1215,9445872508950931939516),(1216,571992890495336480),(1217,6641553030194527731764),(1218,7895931627206777421888),(1219,56631627382820),(1220,1153060607593250925),(1221,8449622213886123122823),(1222,1148550411634647238),(1223,1139534415481462938),(1224,77380587521269540660576461),(1225,46733808074805),(1226,572019281996005438),(1227,1144045712428294318),(1228,8043753310768959438996),(1229,572019281996038214),(1230,572019281996062790),(1231,118207768879236),(1232,1040445326731427912),(1233,68727664771125),(1234,69827377766453),(1235,6778486837),(1236,9076816019291618558130),(1237,88515048603696),(1238,97317584117820),(1239,574469467639149514019320365081),(1240,9664208945),(1241,571992890495352870),(1242,8560320698775009566884),(1243,9076816018191838306482),(1244,5570527285),(1245,201766424133708),(1246,33854018585810625662386222),(1247,4685936918815998222391),(1248,9445881522749001547998),(1249,109961364504585),(1250,3320765255821304053764),(1251,2140029502323630850052),(1252,76171182117838041390874820),(1253,139100905971886),(1254,68727664812097),(1255,68726725288021),(1256,4612194984565687156772),(1257,572010484829143110),(1258,9335097462319832735940),(1259,34088551882790),(1260,50583239729157),(1261,486444291267928132),(1263,9224412492627606724791),(1264,55528894365734),(1265,69827377856604),(1266,9335160511064878760114),(1267,6510256210),(1268,8412616123095850721344),(1269,8855464076159572877366),(1270,508960090381426720),(1271,633898146676441616215547707565),(1272,9445818464106941382829),(1273,62126769553440),(1274,633901471333153050184327495884),(1275,140204578291884),(1276,4685909891719534927897),(1277,563017031214399533),(1278,633898146676441610708996030496),(1279,38388007008284184792236081),(1280,83015275585544),(1281,508960090515308561),(1282,454914145604223049),(1283,8255144021),(1284,218254266122244),(1285,50583239565348),(1286,42041399453610741073401538583035379862),(1287,9445818460804647608401),(1288,138001393885276),(1289,8855464086055177527368),(1290,17593863946257),(1291,40136872591385),(1292,8412616116498780954676),(1293,68725651284021),(1294,201764276387884),(1295,10133700633),(1296,563017029805252677),(1297,508960089106333704),(1298,508960089106333721),(1299,8254881845),(1300,508960089106333764),(1301,495452588020785190),(1302,68726725247061),(1303,67627213692996),(1304,10804731912),(1305,68725651431484),(1306,563003285440069692),(1307,9194176537),(1308,508962287592579110),(1309,53332622934041),(1310,609126650398519927660924878935),(1311,122602056810528),(1312,247715573369208839),(1313,9224227824150620070042),(1314,9445881522749001547966),(1315,69825297104955),(1316,40134322102277),(1317,30240126844950),(1318,391851654179504150),(1319,8560320698775009263749),(1320,47833453846550),(1321,563017031214735452),(1322,55528894283784),(1323,9076770979996205498463),(1324,68725651243059),(1325,68725651243061),(1326,13421977609),(1327,454903698095915033),(1328,9224480046622218576019),(1329,6510272597),(1330,8389042226),(1331,8191327264458348617881),(1332,4649007398023202455628),(1333,138548129308704),(1334,125352715100269),(1335,9445746397715198877729),(1336,130299712094256),(1337,1044961022799282285),(1338,972895731307806868),(1339,35738154827801),(1340,68723839205401),(1341,88515048620092),(1342,59380406312996),(1343,8560329705973257527462),(1344,8389320789),(1345,9408924972109419585729),(1346,40135395950617),(1347,495452589698629654),(1348,572024230469492830),(1349,8389304402),(1350,569521335144996177919946031240),(1351,596759340850327303037004316812),(1352,106115691372716),(1353,1135012672032972972),(1354,74357239914028594649227462),(1355,572019281995890736),(1356,8523409192380991725769),(1357,9076770979995400183955),(1358,972895730301067411),(1359,9408965501208202059959),(1360,109960826658825),(1361,60480052568102),(1362,2761029),(1363,68727664713788),(1364,1144046262788087982),(1365,38387490413869084560539692),(1366,56630419439654),(1367,8781695141208258961583),(1368,67627347927110),(1369,77379554481080115515695264),(1370,77380587521266241387438240),(1371,626468994951359375908892221589),(1372,77380144799411771631329440),(1373,77380144799408473029337248),(1374,563017031214735420),(1375,9076870067985173766183),(1376,508946894630887441),(1377,62127306473489),(1378,9076843046387410321479),(1379,9076843046387409543207),(1380,463926292795432998),(1381,131400163344478),(1382,121504558719036),(1383,9076811516241478590614),(1384,463922444504735782),(1385,9445872513900143747260),(1386,8855401035659521876039),(1388,9076843046387410083975),(1389,7969952822025031950489),(1390,572025879736934494),(1391,77380144857964065217847501),(1392,77380587521266241387331744),(1393,77380144857962415681773744),(1394,130303671771268),(1395,8302021240249378193558),(1396,9408852906269715513494),(1397,43985364631577),(1398,8892371100950437871782),(1399,43985364615185),(1400,495452589698654246),(1401,70126220906302428157116551),(1402,9408852906269715611798),(1403,572019282331623472),(1404,8301899612818707578896),(1405,131951059542065),(1406,56631627399206),(1407,1139540462862303355),(1408,1080947483116707864),(1409,9408947495607329104049),(1410,68010194880092556372517012),(1411,9445872513899875238061),(1412,1080973871395962929),(1413,8855337958878606925848),(1414,9335065929974743187604),(1415,8892375604550803497161),(1416,139101174472878),(1417,1062976521021980836),(1418,9076870068535266418886),(1419,1135007166018068534),(1420,77380661402831873436532908),(1421,1135033556780195901),(1422,1135017062092513341),(1423,30226466255621554296102916),(1424,1130533264211607716),(1425,77380587570812985120686244),(1426,77380587633869427754893516),(1427,633901773527669425848832401556),(1428,117108257235078),(1429,32946549349750620708782124),(1430,250093509938992619872183500836),(1431,8486403092793753395252),(1432,633902378470275642222282490038),(1433,14647138180724011745284),(1434,8855473082259450224692),(1435,824242854582960260),(1436,77380144799411771899838671),(1437,9408924968811891458255),(1438,117112149426308),(1439,66498890031610683836121220),(1440,42540427933789595742189732397735125202),(1441,631425893449098665299034153170),(1442,62124823093265),(1443,55529364168754),(1444,990909030103941189),(1445,563012082606768181),(1446,9261305965378909757502),(1447,103908211294240),(1448,3136320334185749331972),(1449,508960089106317320),(1450,508960090381459488),(1451,1080994217999302821),(1452,3394583758416938008601),(1453,3800290512154428325892),(1454,9445881522749001416894),(1455,131399223705648),(1456,508960089911697440),(1457,106115355779217),(1458,1787959290313760772),(1459,572019281996062775),(1460,1148557009375428796),(1461,69825498669118),(1462,1837530776884428881),(1463,132504104681649),(1464,4685896383670841393178),(1465,7121280982050014674960),(1466,34155733477832071730741252),(1467,572024229395554336),(1468,9261373529272213880982),(1469,563003285440167968),(1470,60480052568119),(1471,3173083187703512612868),(1472,4648863265240792809516),(1473,65289669037080275546341511),(1474,2324537477657335635976),(1475,69825297129531),(1476,539807146797449369332682391687),(1477,972895727079120967),(1478,391851654649405465),(1479,62126769537056),(1480,3173083196499941277700),(1481,13422034969),(1482,12147228726),(1483,62129319985199),(1484,141304224292990),(1485,37480722248671019093557292),(1486,59929558425677),(1487,68726255132717),(1488,30238717452307),(1489,4422100146564705233573334823796868),(1490,69825498669088),(1491,108313439215748),(1492,1153060608666992766),(1493,34088551628819),(1494,34088551653395),(1495,10805764121),(1496,53332421550148),(1497,69827176046639),(1498,572010485097603104),(1500,4630904837),(1501,9445881522747390746814),(1502,9445872513899875115196),(1503,105559626096665),(1504,106115690905654),(1505,14831755346),(1506,9408812373322977894601),(1507,58035376132509020547579912),(1508,532369229695794860247216554038),(1509,55528558632965),(1510,9335025395928628043977),(1511,990910129817329812),(1512,69822679752751),(1513,15089715905709356498948),(1514,454910296977907737),(1515,47832447205383),(1516,9408979023552426025150),(1517,130299712094288),(1518,175375997321260),(1519,572025876515348512),(1520,1148549312122929356),(1521,40134322102294),(1522,4899209241),(1523,25994783138088232987705348),(1524,4648867771589669011500),(1525,1040449725718405270),(1526,68725651243067),(1527,8389361723),(1528,9408965508355497582782),(1529,141304224292976),(1530,972895730300346391),(1531,1148557009039663292),(1532,103908211408928),(1533,16106659889),(1534,7084396500551222886548),(1535,9076653868811559428119),(1536,9408979020804653588671),(1537,33853243727977340482420752),(1538,2147688465),(1539,563017030409134125),(1540,37480832969667857997201452),(1541,981902929958609095),(1542,37480832969667857997201457),(1543,563009333827764284),(1544,2576143337577404545406726624821264),(1545,1040453574143418569),(1546,436892599463755784),(1547,108312969494662),(1548,178671847522308),(1549,25390246441303524050518020),(1550,9076798001594171465878),(1551,7379562373944026071057),(1552,9408979023553701462238),(1553,69826371149918),(1554,56631425687559),(1555,2147688453),(1556,9408979020803647135934),(1557,1139542110049312935),(1558,633901772789619494721535385668),(1559,572013782223036471),(1560,118209782145156),(1561,1157494381789184064),(1562,247725470584791078),(1563,56631627227183),(1564,68725651152941),(1565,6778445877),(1566,68726255427661),(1567,68725651284027),(1568,1837521980522930254),(1569,56631627382837),(1570,9408974517205159870566),(1571,59380540940324),(1572,3726656680789526233092),(1573,255042852133814457167180251140),(1574,463924644199129120),(1575,11953868506667541897220),(1576,105007051849766),(1577,77380661380308928101482672),(1578,59380540940356),(1579,454917444139106381),(1580,9408979020803646873781),(1581,141304224555134),(1582,9445881516150925017278),(1583,9335137999114659471492),(1584,9076870067985376272585),(1585,9408924972110828986569),(1586,141304359002224),(1587,56631627014151),(1588,990910129817288852),(1589,30238717452295),(1590,972895723387936791),(1591,1823975442948964358),(1592,50583239319571),(1593,631425591586592153365460287678),(1594,9371815281487770419216),(1595,33853944789827131569438764),(1596,15053047628335000698926),(1597,563003286044188704),(1598,68725651497020),(1599,77078097884011393944461478),(1600,222105711362097),(1601,571992890025566240),(1602,74357830281905344559374511),(1603,1148557009375109293),(1604,77077913371529712034717846),(1605,4990027426739226818096376073879702),(1606,9408947493957323702462),(1607,7969961829224622252167),(1608,77380661420849020725026988),(1609,633902378470248625024578281678),(1610,9076798001594171441302),(1611,50583642480708),(1612,9408947495606255362220),(1613,454903699236519941),(1614,56628540112904),(1615,34088820334614),(1616,56631627472951),(1617,72846304000439192561197192),(1618,633901773121805020831254225044),(1619,9445872508951535780027),(1620,53332488609824),(1621,609133602681357536392912240786),(1622,108306794856456),(1623,68725987065921),(1624,1824027674583752780),(1625,1783495277937418316),(1626,33551455035462749084246022),(1627,121502545199136),(1628,77078245480477032680317118),(1629,9076798001593969721415),(1630,9076798001593969074199),(1631,968391031363379333),(1632,562985690770808864),(1633,8523395679932774949014),(1634,74357498236005667501949062),(1635,8560262142083443769477),(1636,574473094970082798742581878982),(1637,7969952822025031950483),(1638,633902378359595187678180262094),(1640,65289669010057028514799751),(1641,67103352950434537419497510),(1642,8191327264457543311495),(1643,8523395679932774531204),(1644,77078319244940828349309135),(1645,77380661420849022000152751),(1646,9445881522748665798861),(1647,66801010733996155004666020),(1648,436892599463739424),(1649,563005485335814217),(1650,1067478469435760772),(1651,12027664488512367419431),(1652,277331515718200808123054522372),(1653,463901001544548359),(1654,2089231806845254059076751080964100),(1655,56631426162767),(1656,14462814868921438027822),(1657,7674638256168252850309),(1658,1148538315999994054),(1659,55531511914501),(1660,563017030878896181),(1661,1076486768202145926),(1662,33853944789819433645621292),(1663,1992356458997280194564),(1664,62871669684270893737582734),(1665,53332622876737),(1666,571992890830938144),(1667,77379554490087314904653984),(1668,1035950524204638342),(1669,905307647540011140),(1670,9445881522748464226476),(1671,9335178533710866424028),(1672,122601385640006),(1673,9335065929974743072916),(1674,9445872513900143747292),(1675,55531511914569),(1676,1148550411634352305),(1677,454910296508121096),(1678,1035941177416278153),(1679,77380144830940816776732848),(1680,74357129233564152391721113),(1681,9408979023553499766974),(1682,508960090515644448),(1683,4990042280206309504225034221305990),(1684,508963389319012425),(1685,122602056753184),(1686,495452590638030895),(1687,1157565308946219104),(1688,74357498236005667501957255),(1689,1067422938259316784),(1690,2576145822525718206518734099038252),(1691,8892375604550803300525),(1692,508960090515800137),(1693,1062977070912282788),(1694,9076770979996407218326),(1695,131403518713964),(1696,572024230469419087),(1697,1842020078028251140),(1698,232759931426677612220204130308),(1699,990910679573217349),(1700,1031445275377049801),(1701,8449622216635707965641),(1702,126455716831366),(1703,9445872506202488479932),(1704,77380144848956865694474416),(1705,7969961830873688367239),(1706,563000535318634528),(1707,8302025743298712903873),(1708,77380144799411771564171424),(1709,6376087637),(1710,391858252256043033),(1711,9224480049372071608498),(1712,990910679573217413),(1713,53332488618009),(1714,6509764630),(1715,53330676228118),(1716,9445881516150320775343),(1717,8302025742199402438809),(1718,77380144799411771899830473),(1719,76473450434700800018350225),(1720,74357719601440902302261449),(1721,9408884439714182586569),(1722,9445881521099398504670),(1723,8302025743298712903840),(1724,8781695141208057897161),(1725,1085491219885859020),(1726,9445881514501254799550),(1727,9445881516150522241214),(1728,4362526773),(1729,8523368657784919343254),(1730,8560320690527531335812),(1731,55528894382085),(1732,8449581680390569533588),(1733,1148557008569901229),(1734,77379554490087314904318097),(1735,9076770979996205965462),(1736,4685909894469454929945),(1737,972894631594926228),(1738,9408879927867479834831),(1739,35738288914449),(1740,572025878461554743),(1741,8302007727800557535380),(1742,9076798002144061571207),(1743,1080994217999245484),(1744,8191327264457945718919),(1745,68723839262773),(1746,9076770979996205637767),(1747,9445746396616224137297),(1748,9335137999112780685444),(1749,4686035998007800373303),(1750,1139528917520589001),(1751,91813382119446),(1753,70126220906298579530875015),(1754,77380587521264590978752660),(1755,1130525566757953671),(1756,76472860125378542650794137),(1757,35738289143833),(1758,68723839320089),(1759,138554573168781),(1760,572025879736934462),(1761,8449599696438547783828),(1762,8449599694788474871961),(1763,35738154827793),(1764,77380144857966262831538351),(1765,1031441426146336915),(1766,9335178524913699397813),(1767,571992890830938160),(1768,9408852908469007302810),(1769,1153061706366836926),(1770,74357129233564152391417988),(1771,1153060608667254995),(1772,9445872495206566863053),(1773,65289669010057028514816133),(1774,8781695141207319584934),(1775,563017031214440493),(1776,571992890495377430),(1777,508967235931873297),(1778,1135039063399170237),(1779,9076798003793396162695),(1780,62129789599809),(1781,562985691106394148),(1782,1040449724912705683),(1783,8892362086054467592393),(1784,1062977070777794597),(1785,53330676531260),(1786,534855084371945943980223701127),(1787,4990042282019735149658621567631494),(1788,633902378027517763353822347440),(1789,9076622340864584368191),(1790,9076798003793396162710),(1791,1062977070777917636),(1792,9408979012007084171447),(1793,72846340934460285912645768),(1794,9335137994716412084412),(1795,7932955736241568268438),(1796,1148557009375502556),(1797,13503584177088541343783),(1798,9335065929974743187652),(1799,1148557009039925461),(1800,35737684934673),(1801,1144037465621381325),(1802,8302025743848535490655),(1803,123705863905296),(1804,586853704731496090487578239174),(1805,423386197419933718),(1806,1144046262788145329),(1807,47834460635158),(1808,591805464962424588981524570308),(1809,9408911461862038323398),(1810,589329584920792348176835461254),(1812,14462706750639510192134),(1813,38386715538020300621275180),(1814,108313976340645),(1815,83569393803297),(1816,959366236768223379),(1817,123709689569481),(1818,423386197889835033),(1819,9445872513898734149806),(1820,563017029805056045),(1821,139105066926284),(1822,9408852905718818726041),(1823,8449626711987856973988),(1824,8302007727800893153481),(1825,215419098289407633336620433412),(1826,563000534513369133),(1827,391858251249369095),(1829,72846304000435343800713412),(1830,72846562344937562689806512),(1831,4362280982),(1832,68009751991575211039375496),(1833,20893137051665),(1834,9335065929424987136153),(1835,9335097462319832539309),(1836,1031442526463664276),(1837,1148557009375518910),(1838,1256566424953634897),(1839,626473221911529387229417177120),(1840,9335178463332792803345),(1841,490936345016475718),(1842,4686022496006085025847),(1843,1153061705090981983),(1844,1067469673342738564),(1845,9261373532570748764310),(1846,631423777755100336306609701014),(1847,1004372544080191591),(1848,9076798001593970114583),(1849,1677860872),(1850,77380661294717437517594704),(1851,8449599694789079015572),(1852,8560320698774741164228),(1853,1153060607592603709),(1854,77078356160951919358492861),(1855,9445746396616225054880),(1856,77380144799410671918325920),(1857,4685909891720273322016),(1858,563003285440004149),(1859,995412079304810661),(1860,77380587593332632860598448),(1861,77380144799411771630887057),(1862,1139534415213011092),(1863,9445881518899099844731),(1864,56627264954375),(1865,9408979023553500029150),(1866,56628540227606),(1867,1153060606586691772),(1868,77379554481080115246923921),(1869,47833453633555),(1870,463918595274121235),(1871,33539064520742),(1872,463901001477644326),(1873,495452590436966473),(1874,495452590638293065),(1875,544757998046121431976292982854),(1876,47832447000584),(1877,9408965501757622247602),(1878,9408979012556504359090),(1879,9445872508950931742893),(1880,139103322218702),(1881,9445881522749001572577),(1882,77380144799411771899814089),(1883,77380661380305078736593041),(1884,6644531285),(1885,423386199231766547),(1886,255042852133805447216663412740),(1887,30226134187202777844858884),(1888,4649011904371877331020),(1889,66498779337646440900370566),(1890,47832447107091),(1891,563017029335531597),(1892,13503584176538181550119),(1893,10773348927598967717892),(1894,423386197419933721),(1895,53332488618001),(1896,139652338819167),(1897,1080917243191697440),(1898,9445696852070775922783),(1899,9664471073),(1900,1080973868241920017),(1901,110016824881920224040419396),(1902,563003286044188752),(1903,309519165997522238921828179974),(1904,9408852905719624155286),(1905,572019281391935567),(1906,1139534415213011140),(1907,307043285955912527111399260236),(1908,84023517582450822507331602),(1909,999917878961578119),(1910,279804977871408416812245041188),(1911,69826371084375),(1912,30830486416546749686530052),(1913,38386900045993434027507756),(1914,4027015221),(1915,123709689569425),(1916,77380587633869427217891501),(1917,1022438075987951764),(1918,53332622811168),(1919,1008928926910300366),(1920,1080990362929848399),(1921,1144037465621504206),(1922,5152341173534926836468239774138518),(1923,1026938368556441637),(1924,8892402627796626940069),(1925,76472860116360346400178248),(1926,508967237542551600),(1927,1819489987612565536),(1928,436896997912944708),(1929,495452587550883862),(1930,60480052191254),(1931,999917878961954963),(1932,77380587570810235804811452),(1933,6778429490),(1934,1153060608667254963),(1935,77379554481079565961142425),(1936,477901076598062975933941399685),(1937,9445800424966601416864),(1938,572024230469533775),(1939,55531042127945),(1940,105565801316527),(1941,1783478785128718412),(1942,13503521126143398363185),(1943,68725181481013),(1944,77078245480485829779841196),(1945,222854899623056136557652131844),(1946,8117526769666905809044),(1947,990909029500002437),(1948,66498890031625530464845957),(1949,9076870067985174806567),(1950,68725986992210),(1951,572025878663061566),(1953,55528894365704),(1954,9076870068535266394247),(1955,47833655205913),(1956,30830929165428868883472390),(1957,463926292795433015),(1958,56629010030645),(1959,56628540211208),(1960,222855504085979446974875844612),(1961,29017540449518823783596048),(1962,309519165997544756920166334510),(1963,463922444504588313),(1964,4685972946511357853718),(1965,9445881521099197178046),(1966,1071984270166507591),(1967,4827785482278566801817606686490711),(1968,3210048751038498021398),(1969,391851654179504153),(1970,8707908163813707776172),(1971,549493036447842323),(1972,4685914399718014181426),(1973,423386199232012307),(1974,9408979019154983493822),(1975,40135395950609),(1976,959350843269759108),(1977,108312298430598),(1979,28715308994614063085436932),(1980,572008833883758630),(1981,9335065929974877429893),(1982,572013783363887159),(1983,31133566525269388095316006),(1984,55531914371117),(1985,70125630574459423940616337),(1986,3800267998004917886980),(1987,25993934493259411985842180),(1988,292768064196706349),(1989,9076622340864583655447),(1990,436884902143983641),(1991,68726725238869),(1992,1004372540053184550),(1993,56629010030614),(1994,40135395934233),(1995,279808000370424894123485380652),(1996,563003285440045109),(1997,59380540940341),(1998,563012082741321781),(1999,69827377856572),(2000,162179173105668),(2001,2576175538225075449395465706487852),(2002,11073454133),(2003,4990022473165680938092800233775129),(2004,4685981954812607651913),(2005,14160724053),(2007,17531453733450004876681220),(2008,98967590576277),(2009,563005485268770889),(2010,2576009637332894140233840362307588),(2011,68723436593188),(2012,572024229798355023),(2013,30226244885681618611650564),(2014,314465485176787228646323568644),(2015,68725584339012),(2016,25993897608793307228454916),(2017,55529699647496),(2018,55531914567685),(2019,56631627538439),(2020,436891499951816712),(2021,69826370871355),(2022,4685981953163004616783),(2023,4686036006805369921598),(2024,4899151894),(2025,831924723608170158330560585737),(2026,43985364615193),(2027,34637837885448),(2028,17531453733450005816164356),(2029,62126769553468),(2030,105010944286780),(2031,68726725271643),(2032,15053106176229332729888),(2033,68726724976693),(2034,1153061708313116735),(2035,14610393325660497461292),(2036,27203708975711765798461486),(2037,563012080190865453),(2038,508967236401504301),(2039,68725987065881),(2040,14905478154053231190060),(2041,436895898468458528),(2042,10847144912192438075398),(2043,105007723020320),(2044,563017031214809165),(2045,52232104517700),(2046,1819524072808636460),(2047,76473450434699699231654041),(2048,62129655373895),(2049,67627347927078),(2050,572019281996005414),(2051,53332488618049),(2052,14647106637931078631428),(2053,56631426015279),(2054,292768064666525749),(2055,7969898772232433369169),(2056,508950742452011053),(2057,53330676531217),(2058,53332018733109),(2059,217710886076465),(2060,3763586205431351590988),(2061,1148557008100139191),(2062,5838675975),(2063,12027736546106405347376),(2064,62128782958640),(2067,2576145824641522858286720779542576),(2068,1148541615004565708),(2069,15089828495700107870212),(2070,9408979023552627589310),(2071,123616465476733266517180420),(2072,4362510381),(2073,123315119465542951681663035),(2075,572025878461669447),(2076,572025877991931983),(2077,1677901831),(2078,633901772974222062692798636192),(2079,1157564208629153856),(2080,62128782958639),(2081,76473265944723366846775390),(2083,68726724984891),(2085,15089896049145634947078),(2086,16912146517),(2087,12147957814),(2088,555361926236448997517673663965804697370628),(2089,77380587593330983257538613),(2090,4095641094161963606038),(2091,10201260117),(2092,1819524072808595488),(2093,3557171245),(2094,4362510372),(2095,6778527797),(2096,495452590637981733),(2097,51130847756321),(2098,495455339551694897),(2099,59926403907592),(2100,1144013821423108150),(2101,72846304040972138493558980),(2104,8855247863792020234292),(2105,4016402432051002475596771664330776),(2106,13429788193593777291317),(2107,1026926828181028918),(2108,314454301432251561177885229060),(2109,13429788191944442880044),(2110,9335137994714801275044),(2111,30226281806193013062418436),(2112,3691421701),(2113,33249260510066138744504324),(2114,563000536124137532),(2115,3615931166055800913958),(2116,68726725247027),(2117,1157564200911634496),(2118,1157565308946088000),(2119,141304359002176),(2120,9482765982246688776256),(2121,17114783798),(2123,434221)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41cc41e827f0ec9 0x3bc259836d0b4a 0xc00c8345002a 0x1f343b0833d02a2) (w 0x143c1f1831f0f32 0x11b42458d5b0912 0xf8c18f808d10a2 0x5c2458d5b0912)) (q (w 0x11b414b82e5000e 0x5463a58822802f 0x2554428439f9082 0xc7c0468017107a) (w 0x122c6ad850f07c6 0x1c172846d0912 0x23610c8e5e802f 0x1f7200bca63002d))) (q (q (w 0x21a442a88570d96 0x169643488570e4a 0x373c37dc1310649 0x1ac43298e928e97) (w 0x345446687559396 0x1d9636586f31096 0x1d9445d8d15117d 0x17123b2c6cb1a5e)) (q (w 0x169c30b876f8bde 0x1d9446588d111aa 0x1d9410c90208ecb 0x151c203840d1252) (w 0x3ac5d547659d82 0x86436d8c808eeb 0x6400a81b30422 0x1efc1e787f70e9a)))) (q (q (q (w 0x3df43ba8555063e 0x1b6e19e876505de 0x24ac4ad87551111 0x24ac442475590a6) (w 0x103449487551186 0x1d562a38ec1080e 0x1d9611e8f690ee9 0x1bbc44386171115)) (q (w 0x994259477f928e 0xd1400a81af06fe 0x1d9434c874d0032 0x9962aa846d0f8e) (w 0x1d3400c8015035d 0xa1444547819d8a 0x84c3bf903f106e 0x3bcc00c80150366))) (q (q (w 0x1d9435e86c70e9a 0x60c0c587c704ca 0x1e641e787b70f02 0x1554236831f0f7e) (w 0x356c41e86db0eaa 0x122424583e30a1e 0x5ea132c85108da 0x86433a431f8c4a)) (q (w 0x1a54628871a8db7 0x62c49485db0c5e 0x1d9629a83d68eab 0xb940038265002d) (w 0x2f4c8284017852e 0x3a4a132c2ef0eea 0x1dba3bfc6b117c2 0x24ac41e476f8b4e))))) (q (q (q (q (w 0x5e36c80168f03 0x5a3cac23b210d 0xa14413401794c6 0x83433a47a584fe) (w 0x21423e3c66d0c86 0x1d7441147d793c6 0x246680b867291c7 0x1e3200bc0172099)) (q (w 0xd40d8495585da 0x7c40f7895093bb 0x2eae34886e095af 0xa5c5dbc2851045) (w 0x312a5e9c007107a 0x32847e38c571f8a 0x312e00b846d0b46 0x18a25e9cbd31081))) (q (q (w 0x1654377845f08a6 0x315e39186cb1262 0x333e214845f20e1 0x3242697c6311bd1) (w 0x1b2c4988c918d6a 0x20ec41c88270e46 0x143c82788251062 0x151c5408a63121a)) (q (w 0xa5e14b800705ca 0x2a062718ccf0b29 0xa5e00382971079 0x86481386fb0641) (w 0x204237dc01705ca 0xd0c4278d6f1ffe 0x87c70b86fb0916 0x415c424852b0f7e)))) (q (q (q (w 0x298c00b854708da 0x155448684ed0a1e 0x41345e9829705ca 0xa5e5318848843f) (w 0x3ac44a78c571085 0x281482685ab0a8e 0x3b041ff829720ae 0x5c23684870692)) (q (w 0x216237dc2e514c6 0x1c8c75886fb1502 0x3b041ff840d10a6 0x298c1728547000e) (w 0x121c1a48a05209a 0x415c00b846d17a6 0x3f947bf46fb852e 0x24365be818b0c5e))) (q (q (w 0x14f43bf4a818a8e 0x253c421884d18ae 0x16ac2a387231502 0x1bec2758853107a) (w 0x87c53182e5000e 0x415c00b8a05209a 0x2cc214bc46d052e 0x256c169884d0d62)) (q (w 0x298c42488530e46 0xa5c28784ed1896 0xc5410f8263209a 0x20f4172854717a6) (w 0x3d441324007800e 0x154c00b834b0692 0xbbc3ba82e50aaa 0x122c10f8bd3000e)))))) (q (q (q (q (q (w 0xd41d6400788da 0x1ad41868b18802f 0x1a841218b30843f 0x90c4b9871e84cb) (w 0xafc37242978d4e 0xd2e348825085cb 0x11b615782bb0f19 0x16c41a5c34b0dc5)) (q (w 0x1dfe31183d68df7 0x2102278c72109e1 0x154807494f84fe 0x1602531c1130b06) (w 0x107438a4a81828e 0x15aa598c39b0836 0x2f4e5ae8a450842 0xc32625c1db0ded))) (q (q (w 0x253c41e4c5793e2 0x36c64e586f2999f 0xc92713c6350ce5 0x20fa724c2ed041e) (w 0x9fc4394e5f91f2 0x3d46008874c9e83 0xc9a799c3451e65 0x18e43814f69838e)) (q (w 0x3dfe0e782509eeb 0x3cb63818f2d0641 0x3eb6396844d0b35 0x3f96399872d1119) (w 0x24427ffcbb30641 0x18e4337500f8596 0x1e9e0f787a6a047 0x40963c287a105ed)))) (q (q (q (w 0xcea813c3dd074d 0xd5c1df503596de 0x19242f2504588a6 0x1cb4232859ea093) (w 0x413e3278686a09b 0x2ac2828c72d1a29 0x28bc52950578c62 0x172473485c6945f)) (q (w 0xfb42b98594a0db 0x2c9437783d107a6 0x1c0c31785e4a0df 0x41ce5d99022a0e3) (w 0x17242e3802d1cd1 0x3d563038f549cd3 0x421e33a84050cdd 0x425632886b11d25))) (q (q (w 0x426630c83550b99 0x426e1fb84fd0a81 0x3ffa84ec38707ad 0x1640874fff85e2) (w 0x428631780dca13f 0x264a851c3731339 0x1a742e450a58032 0x14a428b8970a14f)) (q (w 0x16be2d7848aa153 0x9b4855c1ef17d1 0x1396272857ea15b 0x1a2a857c4590b3d) (w 0xdb41e050b188aa 0xdec75e50b380aa 0x6460c889c686f7 0xe9a75ec36d2141))))) (q (q (q (q (w 0xba44aa50a18852 0x42d61868bd292ab 0x113485bc45907ad 0x42ee0098256a173) (w 0x12ba83cc16920f1 0x10ec57740b7816e 0x362e6c588e68877 0x10845ae50bd8e32)) (q (w 0x285285fc6cb0e2e 0x13bc4be50c18296 0x2d8c11082270d9e 0x52c60244ef8676) (w 0x6cc3be9016a187 0xab412b50c59fea 0x432684b8800a18f 0x39ee12b8e7b0fc5))) (q (q (w 0x254a865c1db02f5 0x1a22866ce5b1802 0xb6474b50cf8c8e 0x171c0178e2d06ce) (w 0x169c30b85ef0b8a 0x171418f85c89c5b 0x396c6008682863f 0x1722600cd190c8a)) (q (w 0x1a2a868c35d02f2 0x2dbc1aa83d70892 0x329c35185c50d9a 0x3db2869c61715a6) (w 0x13f45e94f6d8ca6 0x1ac46c5892116ba 0x426e84d895296bb 0x3db286ac1fb155d)))) (q (q (q (w 0x3db658882d911ce 0x434a86bc0651ce5 0x1a3454450d38bea 0x436e07390c8a1b3) (w 0x43286ec0e9107d 0x14ac24450df8276 0x438e6538b6ea1c3 0x433a4eac35513a9)) (q (w 0x187c0e150cf8892 0x1b3c64286f721cb 0x35c2873c6f30d46 0x7d43414d718c8e) (w 0x43a630e83d68d07 0x1a0a875c64d1a19 0x60475e46838402 0x1b3c64281c29d7b))) (q (q (w 0x17bc69d50ed8d46 0x43be0a383269a77 0x8c2878c65d1489 0x43ce05680a503f2) (w 0x43d603281490225 0x3d9287bc74908d9 0x200287cc6ef0d46 0x41e412850fb85e2)) (q (w 0x43fe1ef8b9aa1fb 0x2c92880c0e30e91 0x42fc878510387da 0x441614d82dca1e3) (w 0x1d12881d1030ddd 0x33ca3a2c6251896 0x76c2e54c4b9dee 0x441e37f867299e7))))))) (q (q (q (q (q (q (w 0x11b2884c05b1445 0x194c557510b841e 0x3e5e3198f96a21b 0x120a887c16304a1) (w 0x277c15580c90a12 0x16c0d840c9848e 0x14260148ba68907 0x318254cc4d71531)) (q (w 0x13545334ba78d6e 0x31862688f7a94cf 0x1d5a7bdc5f52131 0x1c9c75b47578e46) (w 0x3a263968e889d6f 0x35c2642c6b91909 0x1ad47984d718be6 0x30063948c009e63))) (q (q (w 0x992759c7211d65 0x1a8414b42658482 0x63e0c78ea0852f 0x3c82750c4031f99) (w 0xb2c7974f2182a6 0x271603189c49e5f 0x4c42474fcd8866 0x1bdc36790e4a133)) (q (w 0x193c34450e58de6 0x19c08951118892 0x44567108680a227 0x41be366853520dd) (w 0x445e34d86a704f9 0xf1288cc6a30de9 0x18c4778511b80e6 0x744337511d8c6e)))) (q (q (q (w 0x44860c48f48a23f 0x3a5c34086491395 0x17140bc836708b2 0x1cb42f785a71a76) (w 0x3f341d551238c2e 0x2ef44a94fcd874e 0x287650e8642977b 0x341a892c16904a9)) (q (w 0x1541e051278aca 0x18bc5be51298222 0x28247958580a257 0x44be3188928a25b) (w 0x7de71b81f70d11 0x44c6878829b0621 0x44ce643830d1cb5 0x1c1a89ac319144d))) (q (q (w 0x274c7bccf791d7a 0x35c41eb51378a9e 0xec41f48366a273 0x34ec0ed8f64a277) (w 0xb9c383513d8b4e 0x374355862f04fa 0x12c41b680df0bd2 0x44fe2a786b913a6)) (q (w 0x14d429e875707ad 0x272c25e81c2a283 0x450e09f88f8897b 0x94a8a2c6a30de5) (w 0x5ac73d42af855e 0x451e11c82549cf7 0x4328a4c0e30219 0x11d488e514b81ce))))) (q (q (q (q (w 0x453e3488f74a29b 0x1dec0c9c0370325 0x2c923bdc1b30f0a 0x1b3437751518d9a) (w 0xc7c0158d12a2a7 0x17c41ac89b509ba 0x44f470251558b4e 0xf5a8abc5ef0c2e)) (q (w 0x24828acc5370a7e 0x1924344515b9eda 0xac252515d9622 0x25f28afc365149e) (w 0x2112110c33b0442 0x6ac12b5161800e 0x242a0d5c2bd064e 0xa32583c6cb160e))) (q (q (w 0x153c49b5163862a 0x45962e786d90b02 0x38c896c4352259 0x44c086858500be) (w 0x45964209165203a 0x24de2e786d9126d 0x17cc116915d21cd 0x210c35c884f1012)) (q (w 0x24dc2a785830852 0x2dd2116cbe52186 0x3bc4257893788e6 0x274a5bac583085e) (w 0x160c2178ef1126e 0x456c42949378a9e 0x43402f80e3126e 0x173c116901d0226)))) (q (q (q (w 0x4594287884117ca 0x11cc4e9422da2c6 0x18421583a31a8a 0x504116883e926f) (w 0x21943f188c6845b 0x21040d5883ca2bb 0x44b461941ab8226 0x44b62c085850a9e)) (q (w 0x2dd65048f2b16e9 0x153c1e78e830b05 0x30cc28a85250e9a 0x458c2928b74a2c7) (w 0x43402f80e3225a 0x1b645f2901d0226 0x8b40d583150b9e 0x95c3bc90c48357))) (q (q (w 0x2d4c1f1835096eb 0x8dc12a4fa99f52 0x11cc5b650c5a18a 0x2002272c57f09ca) (w 0x19d433890170ef2 0x1f94272857d20f6 0x1cf43a68a090f6e 0x9f2272c54f0e82)) (q (w 0x102477846718466 0x13943d98fa8a25b 0x58c0b4816b1a86 0x1b64071810b16ea) (w 0x4532272c54f000e 0x12d44a2806b00be 0x3b44272810f0962 0x407441e884f10a6)))))) (q (q (q (q (q (w 0x129c5df872f0e4a 0x6ae0d5822d0b9e 0xc342a38cb7160d 0x8b63658e5b1aea) (w 0x94c54881970ce1 0x1ae415682d91622 0x19c60cb81c289cb 0x2dd62ff86652085)) (q (w 0x320a0d5c1ab1045 0x1c844614cb78416 0x442c1924fa98e5a 0x17fc3f150438646) (w 0x45361738f74a217 0x3a627fac1691fe9 0x101c7784e9989ba 0x1a5c11c89050966))) (q (q (w 0x169c2f889b49de3 0x188c1af85caa2c7 0x25f40cb9116a2cb 0x21224bec33b0de6) (w 0x13944be41ab8356 0x18943f1884a89cb 0x2c440e18d4f0bfe 0x37c27283070606)) (q (w 0x882272c7310a76 0x20624bec7310a76 0x2a428b3c9c322aa 0x3a644be88970c4a) (w 0x5ac1568d4f22ce 0x17c778825504a6 0x1394087806b00ca 0x4074398853b0b9e)))) (q (q (q (w 0x19440444e5907a 0x4ec0ac8e998226 0x45840d584e51de3 0x6ae4118289051a) (w 0xc8a272c42b1a89 0x3e2e09f8e4f1f16 0x28f28b3c2151ff9 0xb9c31780dd11ee)) (q (w 0x44fc34788e90e02 0x3bca47bc6b90a9e 0x3dd42db85b507ca 0x1a4434a824f11e6) (w 0x28f612b8255046e 0xc9289fc39307ad 0xb9c15882c11fe2 0x37c09f827d1f16))) (q (q (w 0xb043c64ff19c9e 0x459c19351698562 0x11cc5b851678646 0xb1c3c64b718aa6) (w 0xd1c4bd516b856a 0x44a4bdc1711b0e 0x50c4034aa19542 0x91c13e4d6f9ade)) (q (w 0x18bc7ae8b8c9b0f 0x3a46d780e91206 0x3af675e89449b5f 0x250a7aec9f91c36) (w 0x20f4074823512ea 0x95a0d5c1ab1d52 0x3d724bac2bb1ed2 0x208a7aec54f01d2))))) (q (q (q (q (w 0x23a489b41ab8356 0xfc25a4f698a9e 0x43e2076c0ed04da 0x3bdc23347458e8a) (w 0x41c289bc3e90826 0x41c634d86a30d7a 0x370a8b6c41307ad 0x2bec1934dc389ba)) (q (w 0x45c61af83d6a2df 0xd42714c7411c51 0x15c89651738f56 0x44425a894500d6) (w 0x10242398c02a25b 0x12d486084b1128a 0x58c72151758a9e 0x2b1656284b29c87))) (q (q (w 0x6e24fec2ad13f9 0x32020dcd1670432 0x45de193832305d6 0x29c2721c2351c85) (w 0xa7c16e4a7183e6 0xa401180a4a2f3 0x45ee23984b0814b 0x4ec6b7517d8aa6)) (q (w 0x19cc3058fe69adf 0x1f0c80b84330cea 0x3dae23a8f6a8c17 0x275a7f3c69704a1) (w 0x1b6a80bc2f50306 0x1bbc2cf85ff0852 0x40c487d8320a2ff 0x8cc6fd8a3ca1f7)))) (q (q (q (w 0xb9c5fd8320947b 0x3c07c819b04fa 0xaf435c82530466 0x6ac06680d11bf7) (w 0x45c42108596a303 0xebc2fe85ed0852 0x47c02a8ad9008e 0xe7435c80f90336)) (q (w 0x460e26f84a5067a 0x47c06f82791589 0x2bec47f4ac58d72 0x2b128c2c13b02aa) (w 0x3c1b280230bfa 0x11ac25291852306 0x137c354847b08f2 0x14ec26f849f073a))) (q (q (w 0x2b168c081ab1092 0x3e40078f371085 0x37ee23d8dfa81f3 0x37ec0119185023d) (w 0x344c29d81ab01f2 0x14a07ccb0d08f6 0x460407c4053884a 0x6ac0038ac51266)) (q (w 0xe4c8b840f99092 0x1b348388b4d0bfa 0x1bd42d38ce4958b 0x9f41738ac50d5e) (w 0x28a562c19b0d72 0x2b64407808f21aa 0x16f456185090386 0x1bd43988ce50c4a)))))))) (q (q (q (q (q (q (q (w 0x1a9c35582470de6 0xe7429d86b9158a 0x453413e4247867a 0x94c11986912192) (w 0xcc35c8247055a 0xa0c44742478336 0x91e1238e0c958b 0x14e1c980530bd9)) (q (w 0x17fc31187e3110d 0x94c8a790c8969b 0xf5c5a686f5055a 0xa0c08c82e700a6) (w 0x1ab4354847904fa 0xcc56282470d4a 0x334068800f0336 0x45c35c853b09be))) (q (q (w 0x91c141888a848f 0x3c6c51e888a848f 0x455484b888702d6 0x6ac562828310fe) (w 0x344007819b0d72 0x2cdc12381ab019a 0x6ac07c80cd01a2 0x2b0c57c9182848f)) (q (w 0x203a51ec2831116 0xa0c0aa888b1586 0x28f40078023023e 0x11e423d86a90a76) (w 0x137c689833d161a 0xd4c02983d6947b 0x66c141887f00e6 0xa0c43f40538d72)))) (q (q (q (w 0x28f4029800f1e6e 0x11ec3548d130a76 0x14e26f8b0d08f2 0x12c42a38db91081) (w 0x11ac02980df147b 0x14ec26f8247161a 0x3dba029c0f90356 0x14c42440f98436)) (q (w 0x360441f4053907a 0x28a561c053048f 0xcbc2848467011e 0x3be470691551622) (w 0x1b3423c906f0de6 0x167c73f8dd907ae 0x45c00782870e62 0x137c29d84a70232))) (q (q (w 0x14c0d580d1019a 0x47c011800e811f 0x137c586847b1a26 0x241c39882868147) (w 0x1cc56c85fd0b7a 0x344c29d811f0146 0x137c58686a90d3e 0x6ac561808f126a)) (q (w 0x28f2029c83d00a6 0x2b0c08a8b0d08d6 0x37c0d584df0a76 0x1e3a029c83d00a6) (w 0x1dd47b5812f03de 0x41e423a80eb1d8a 0x23ac0e682351876 0x23e11a8bd71286))))) (q (q (q (q (w 0x6242558749047d 0x156c3bc826b0eea 0x5a404782f31d3e 0x23e11a89431876) (w 0x42da029c0531091 0x28e2cf8e7f0f52 0x1cb426f853b12ca 0xaf44d88326822b)) (q (w 0x4be08a81550276 0x221a11fc0530356 0x1cb429d91571cf6 0x14c0d5823f0506) (w 0x214c15e8d04847f 0x4ec11f883f126a 0x14e0d58053022a 0x5ac11fca7d168d))) (q (q (w 0x12ae3c78c78865f 0x142641e80531091 0x21123bac3691c19 0xf5a3bcc0070a12) (w 0x37fc6c449359cfe 0x26c630b83590bea 0x12720bfc17f04c1 0x2fa251ec53708f2)) (q (w 0x3db48664a7d858e 0x2b1620a86869587 0x98c57cd0dd1ac9 0x2d3611a8e94966f) (w 0x23aa63cc5371241 0x30ec4254dfb855a 0x23ac1568ad31bff 0x39f463c4e958d96)))) (q (q (q (w 0x2f0441f86b517a6 0x31e637c8575094e 0x3dbe2ff833d18a9 0x14dc3768df90ad5) (w 0x3a5463c4df98e36 0x17bc89e4c799082 0x11443434e958c2e 0x436c08650719042)) (q (w 0x43560c58ad0a19b 0x433289ec0e91699 0xab458881e70282 0x453e16b883ca29b) (w 0x129c1ce85ad09cd 0x247e142891ea303 0xeec10380910345 0x15ac23191110846))) (q (q (w 0x193419d871b02ba 0x187c0bf41a38446 0x4a4005883d17ee 0x139c0d181c30556) (w 0x239c5e986a1123e 0x2b4c2538ac3000e 0x98c5fb861f0d96 0xaaa0bfc5752302)) (q (w 0x58462341a38252 0x215443b887504c2 0x2f4c35a817f0d42 0x12642ff861f11ce) (w 0x24845fb8ad30a6e 0x33743658575229e 0x12720bfc4a71586 0x1a7c433890b1ede)))))) (q (q (q (q (q (w 0x239c3268e7d1bf2 0xb444318b6f0386 0x2b0c36c82d705b2 0xa147ab88228557) (w 0xeee561884d107a 0x212c3e9912b0e35 0xeec2a3883d109a 0x15d41558ad31586)) (q (w 0x1e921ddc6cb094e 0x239c5e944239cbe 0x14dc30f83bb2126 0x5fc155892117ee) (w 0x43020bfc575094e 0x337c2e542ab81d2 0x15ae27089228777 0x1e9616c88e71cf9))) (q (q (w 0x1aba3e9c4790d5d 0x2c1c2d482dd053a 0x2f4c29b84791c12 0x1a1a14ec6cb1cb6) (w 0x21aa433c61f03ae 0xa74379491f857a 0xa763658bd30a6e 0x206266fc41510cd)) (q (w 0x6fc1884df9887e 0x7a43c84311837a 0x39f60a08be49cbf 0x12927abc53707ad) (w 0x1b2c4858b2507e6 0x22ec7cd88bc9edf 0x4322860c85f2127 0x55c08a512ba03a)))) (q (q (q (w 0x28e74080a2a303 0x44aa8c1c53b1cf5 0xab4588912b83ce 0x14ec19880a2a30f) (w 0x3a945078aea8147 0x21842fc8863165e 0x1a9424e4a0f90b2 0x462e8c1884aa313)) (q (w 0x11347d684210d0d 0x172c7d884a2a31b 0x1a1c3278b10a31f 0x46461688b6f089a) (w 0xb445888b6f209d 0x463c8c89170a09f 0x1ad4186829ca323 0x343466f89c0853b))) (q (q (w 0x20ca66fc64b0d6a 0x23143d484df227a 0x1ad43588eb510ea 0x460c4658eb30abe) (w 0x157c6ba4eb38a76 0x1c6c2fc81f6a327 0x159432584dd0d62 0x113429d8b3b0eae)) (q (w 0x1d5e8c188ca83ef 0x187475983d703ee 0x242c3ab41f78dd2 0x4520fbc1f70a76) (w 0x1a441d882102aa 0x414c19e83ab00d6 0x21a4468889f06e6 0x1a946a591571c12))))) (q (q (q (q (w 0x3a0259dc53b1a2a 0x128a759c53b21be 0x251c35287f30b82 0x46567a388428b83) (w 0x1a9416b8b491859 0x3acc8ca4b49928e 0x9fc5db883f01d2 0x137c3f38852985b)) (q (w 0x4656131828b01a6 0x34c26f87e720d1 0x43ae87584bca32f 0x3abc8cb883b104e) (w 0x42414551978a76 0x43aa8cdc2632333 0x214c8cc853b1d5e 0x46660d28b2ca1d7))) (q (q (w 0x46760b683470b6d 0x227c8cfc13f17c9 0x198c36c89251076 0x381416b8e090b56) (w 0x34543528d4b1ad6 0x2c4487249258a76 0x46861858d7ca1cb 0x468e41a8ea51055)) (q (w 0x46963d490e9120d 0xb7423c829f1ba1 0x33744ad8b0707ae 0x46928d3c53b10d2) (w 0x469629d84df01a6 0x1dd629d8d610ee9 0x212a5e6c4e11799 0xab412b91a982d6)))) (q (q (q (w 0x24ac41e853b12b6 0x34c7b751ab8a76 0x36e27b7c53b09be 0x188c29d84df2052) (w 0x23ac41f50299c1e 0x14ec4ad91ad855a 0x62c7b151afa036 0x16948ad8863165e)) (q (w 0xc5437c91af1046 0x1dfc23c8d4b0abe 0x14ec4958e0f2052 0x37446b591788b4b) (w 0x374629d895b08f2 0x40a60c583731ec5 0x167c8378dd907ad 0x45e629d84df02ae))) (q (q (w 0x21a28d7ce7b118d 0x37341568b112256 0x39fa895c53b0de6 0x46828d8c4df02ae) (w 0x14ec4ad8b110cae 0x23f46b59104a343 0x137c2ca84171ba6 0x37c5064dd38aca)) (q (w 0x2836089810f0276 0x129c0c58ad51ec5 0x6641c985ec95ab 0x436c08743938caa) (w 0xb5c588886903ce 0x98c1444f63855a 0x21f45488a0ca1b7 0x353c31286a721b6))))))) (q (q (q (q (q (q (w 0x352c44f806b1ec6 0x20ec29d912b0d4a 0x3d8e2238594941b 0x374c1eb50db89ba) (w 0x2e406b4dd19ba2 0x14ec8d891789ba7 0x13742298594a2f3 0x20d48c08888a367)) (q (w 0x46de3528774a36b 0x28c6a786f30c3a 0xcc42cf40a38a76 0x46ee37991032373) (w 0x12746ec91b91d2d 0x28c8dd86a50eea 0x198434340a38a76 0x440c6ec91b6a373))) (q (q (w 0x15943bf51b78a76 0x375c70651bb9c1e 0x375e29d91710efe 0x2c1c8828f2921e1) (w 0x3022794c53b12b6 0x2d1c62383411f02 0x43c62d1816b1886 0x12f284ac5652129)) (q (w 0x2ab405b44bd9d5e 0x38b205bc18b06e6 0x31e445e4aada246 0x2fda561cac3062a) (w 0x5ac2da85ff218e 0x31e445d4e2d8b46 0x2b0e18a8ac31c5a 0x198c561817f1091)))) (q (q (q (w 0x38b64208ac38df2 0x254a882c2e71ccd 0x5ac62385ff218e 0x2d1a8dec84b2247) (w 0x8d442591bf857a 0xf5c66f8952a383 0x3ab42da84790bfe 0x21dc0b582330d2a)) (q (w 0x337e66e85a9237e 0x254c30f8d0d123d 0x337c32289a7055a 0x38b48de91c11586) (w 0x21d40a3822c9587 0x470456188bb118a 0x210a116ce2d237a 0xab45b44ac39e96))) (q (q (w 0x51c2c083230a1e 0x35d472d854705ce 0x2b0c66fc6cb109a 0x18bc6864ac39096) (w 0x20f44218c871d4a 0x8b44248ac3107e 0x38b44248cdf1c5a 0x1ea485f83d699bf)) (q (w 0xa0464384e7061a 0x337c43a88610d6a 0x8b44248e2d1586 0x43c2116c4a719ba) (w 0x3a9434b84730c76 0x1b6442184e791b2 0x198c2538ed110a6 0x337e141883e9587))))) (q (q (q (q (w 0x2104126884d0356 0xc048784ac39586 0xf941a38553079e 0x43046218fc709ce) (w 0x230c3bc83ff117a 0x2b0c44a8e7b22b2 0x8b433186d91876 0x212c82f884b049a)) (q (w 0xd1c031801a8603 0x50441a401b82da 0x2b0e14288408ef3 0x20f45618e7d1045) (w 0xc0642488430602 0x1612561d1691e1d 0x43062188e2d8a4a 0x2b0c176820b0649))) (q (q (w 0x2e943df90589587 0x3bf42c1842b20b3 0x153c5c381470a9e 0x43c6116830110a6) (w 0x41662c18e8320b1 0x46f65c381471dfa 0x43c444f91bf8a9e 0x8b64248301045a)) (q (w 0x1d32180d169064d 0x452c1e78c0300ba 0x3bf45d281132292 0x8fa02ec54f0b06) (w 0x1bcc48582ad0bfe 0x39ea11fc6cb02d6 0x47062c090f18a1e 0x52c5e08c750675)))) (q (q (q (w 0x4ec141883b229a 0x31e4447887d2382 0x406c43b4c758cc6 0x1b2c8918d751082) (w 0x30ec63a85471da2 0x5fc42b4c75894e 0x31d63318c7510a6 0x21040bfc66302fd)) (q (w 0x31d4891c853049a 0x470e0a0882298eb 0x21042a791c119be 0x3a48ba51c19876) (w 0x47165db883ca2eb 0x198c77e858322ea 0x47128bac54f073a 0x21048ba91c78282))) (q (q (w 0x9fc2115175a382 0x45d48e091c7107a 0x212c1168c751082 0x108e82f822d9092) (w 0x1fc45be8ca10c81 0x84472d8785109a 0xc8c19382e705d2 0x2da425e82ad03ce)) (q (w 0x213263ac8530cc6 0x16042a38d75121a 0x1b2c0a38c750a1e 0x446a486c83d10a6) (w 0x1f4c5e94c7589c2 0xa7614e88548fa7 0x1b2c35a82410fa5 0x20fc899830d0b52)))))) (q (q (q (q (q (w 0xc542538b07053a 0x1ad464390b4853b 0xa7429b883f107a 0x108c4868853094e) (w 0x402c8b4429d845a 0x300c10b9013064e 0x16ca211c1470f7e 0x168c21183db07be)) (q (w 0x8b48df829c8fa7 0x31ba116c8491096 0x3204180429da292 0x3f1c073912c8603) (w 0xc0414e80050002 0x4184596429d970e 0xc9c19182eb0dfe 0x69c57e490d8b46))) (q (q (w 0x4340898c47095a 0x243415686f70bfe 0x2f4e14e85530aaa 0x214a637c5f3219d) (w 0x5fc4344c7998f2 0x5fe8918c7910ae 0x2f5c7b582f321f9 0x3b5c2c14c79846a)) (q (w 0x413c214845120c3 0x2b445ff88f0a16b 0x42d4435888910fe 0x3a541ac917118f2) (w 0x185c78e824d20a6 0x25ac15686cd0d36 0x345435e870505ce 0x42825ffc17f0a9e)))) (q (q (q (w 0xcf43438859165e 0x43e48c78b6f0bea 0x185c16b82d91d2a 0x1b3c35286a312d6) (w 0x11448b84b2f9a2a 0x34c11284a30d0e 0x5040a28829101e 0x17d460f880e9e3b)) (q (w 0x10a43438681044a 0x215c25e8f1d0b06 0x1c043178bff165e 0x345435286bd0d9a) (w 0x2cbe0bf854f0c2e 0x9445eb8a4720f1 0x291e11a8f6b18f2 0x1a1a5ebd04f22b1))) (q (q (w 0x1af4380862f21c6 0x210430b8bd715a6 0x2cbc287857f0852 0x5fe116817f0a9e) (w 0x2b4446c81a71fcd 0x227c1b983ab1da2 0x1a1a568c4a711a2 0x160c19384290412)) (q (w 0x11462288808965f 0x53c228886705b9 0x153c380862f165e 0xcf41ac917115a2) (w 0xc541268e9520a6 0x1b3c35e86171c12 0x25ac1568d150d9a 0x2c8c12f84a288a3))))) (q (q (q (q (w 0x82410b907090cf 0x219c8b8864f064e 0x185c43484bd028e 0x345436686a51c12) (w 0x2cba568c96b055a 0x153c380862f028e 0x1af4156845115a2 0x114630b8d1512d6)) (q (w 0x1a1c1eb864b10a5 0xc9c2c282090852 0x14dc30b8147055a 0x2ea4228850f0a7e) (w 0x153c540496b8c2e 0x5fc228850f12d6 0x20ca0bfc849045a 0x221c43a91870506))) (q (q (w 0xab41978a47045b 0x64c0d644518a9e 0xcbc42541938366 0xcbe2ff883d055a) (w 0x25ae4658e7b10d1 0x17942f18199072d 0x6660d58bcd0bfa 0x114473d8665118d)) (q (w 0x8b2228c54f0b06 0x8b61568a471cf6 0xf5c59a81991621 0x1c04317822d10ae) (w 0x1af4366896b0a9e 0x1bbc34d86a30d4a 0x666253832f1216 0xcbe57b863120c9)))) (q (q (q (w 0x664540c2d71081 0x54c680419982fe 0x178a568cb630126 0x3404209844b0bfa) (w 0x202a597cb630126 0xb6458881ab15a2 0x215c59a8429087e 0x1c04228858310ca)) (q (w 0x1b3c365896b0a9e 0x11461e88b250d7a 0x2c440a28b2f1015 0x8b442b8b3505b2) (w 0x1c0431784510276 0x1a8c34d896b0a9e 0x2c9436586cf0d7a 0x5fc0cc8a8107a2))) (q (q (w 0x2d8c0498d008333 0x239c32b871a8127 0x3bb2116c2d91622 0x2c4434a823703ce) (w 0x21a446a816b168e 0xab41eb822d1196 0x153c2a685491082 0x269c42b44518a8e)) (q (w 0x2c424b5c8870caf 0x24e16c82d10126 0x10a4432843f1016 0x231c0498df895a3) (w 0x25ac1eb8ad1134e 0x16042bf813b0852 0x14fc54082ad08a2 0x5fc0cc850f0a6e))))))))) (q (q (q (q (q (q (q (q (w 0x8860a982208333 0x9fc43e8b37176d 0x24844658e7b10d2 0xda459e84a088a3) (w 0x1ec037811d0232 0xa2476b80ad00ea 0x7640f18f230612 0x214c09d89530c52)) (q (w 0x1be2c0857f0852 0x17fc42587e31079 0x1bc2538ed112a6 0x1be228853f0a1e) (w 0x4662c082852385 0x2cdc5e0411d8a1e 0x3884074886c9243 0x126424d810d17ca))) (q (q (w 0x1a8435882610bee 0x406c253871b17b2 0x14fc4a9862903be 0x143c2c284291242) (w 0xa1441181410a8e 0x3b44228806f023a 0x1144037811d094e 0x8840d5406f9082)) (q (w 0x2a2450188c51032 0x1bcc35e854f118e 0x6ac110880a823b 0x39ec4328b351406) (w 0x1c141738701023a 0x47637986bd0a9e 0x39ec8ae8a891189 0x127408d81ab166a)))) (q (q (q (w 0x3c8c3148e970946 0x1c04173811d0276 0x1bdc2ff854f0e0a 0x46e37986bd0d4a) (w 0x47613f8af91045 0x664037811b050a 0x3c8c314411b82fe 0x26c4a18b7288a3)) (q (w 0x2486104816b0366 0x219421f84ef1015 0x231c2778df892d7 0x1bc4367896b1242) (w 0x4ec19d828308a2 0xf6c69a886489df 0x23a42da85b302d6 0x231c21a8d349243))) (q (q (w 0x17fc31481c51242 0x23a435e868d0de2 0x24862a7870516d6 0x1de43188141106d) (w 0x1c0427787798356 0xb9c22886f10d7a 0x16042bf813b1242 0x51440344ef8a9e)) (q (w 0x14fc08c84ee9243 0x1bc2a7811b0a1e 0x313a037c17f0332 0x1a4c2da85b302da) (w 0x1ebc3dc901f13a6 0x34945d286690f86 0xcbc2a785831dfa 0x1be03788408233))))) (q (q (q (q (w 0x11ac08dc30f077d 0x6665e684e100f6 0xab4187cbfb064d 0x2352277c17f00de) (w 0x16d64638865047e 0x13be037814709dd 0x7cc28a87bf22d1 0x10bc37b85ff0cde)) (q (w 0x16042c18efd0a1e 0x25ae10c8325064e 0x10d40f987bf0601 0x1bdc2ff86db0cde) (w 0x254c7684ad18432 0x25c40f9866f0bfe 0x152421a8219094e 0x7cc3374af98a9a))) (q (q (w 0xa3c1608af8964b 0x1524568850f0b0a 0xc94147896b0a9a 0x51c4278219064e) (w 0x6e45d287be92d7 0x13bc4b541b99dfa 0x213a037c17f00de 0x138441344ef82fe)) (q (w 0x79c34f90cd093a 0x239c5888359148a 0x3434475886b10da 0x3494156866f0c5e) (w 0x25ae48585ff160e 0x21b40a98f370115 0x25c2045c86b101a 0x83410982ad1dea)))) (q (q (q (w 0x160c2178efd12d6 0x25ae41e85810a2a 0x291635a830d217d 0x96c61588df1ced) (w 0x32441868d0d148a 0x371449688f910d6 0x2c1c4b582d710fe 0x237e69286d90d96)) (q (w 0x20ec4b5c28310f9 0xb5c434914d11d6 0x237e15688df111e 0x151c3658c912359) (w 0x24a42568f12948b 0x2b460c5871b0c5e 0x2c1c5408a451079 0x13bc46f84a71da2))) (q (q (w 0x8b41eb48df80de 0x16042a38a459082 0x14fc25385811da2 0x237e46f850f0a6e) (w 0x2414400803d095d 0x94c84b81ed0d2e 0x2be62be866d0cea 0x22e5b9808b104d)) (q (w 0x10e404582832385 0x51457c857f0852 0x242c2ff8b070282 0x39d2045c2d1055a) (w 0x22c2a3857b1782 0x37ec420890b0bfe 0x2102045c90b0c46 0x22e429808b229e)))))) (q (q (q (q (q (w 0x8b477f80931011 0x15fc8ac853f0852 0x129c0a28a450a8e 0x14fc29b850f0276) (w 0x1bc04588531082 0xefa045c4ef11be 0xd64270809380f6 0x202442191c30836)) (q (w 0x10a40a284a71dfe 0x10e428785470afe 0x8b628785470afe 0x362c19d8d3f0e35) (w 0x1bcc4a985ff045a 0x2132116c13b0d96 0x20fc5ae8d8b15a2 0x151c6488547094e))) (q (q (w 0x143c4a986250b02 0x1bc04586cb0de6 0x8b427748df9082 0x210446f806f0116) (w 0xa0c411408b90a6 0xa6417b422d907e 0x8b214cc9951512 0x79c2a78a47219a)) (q (w 0x1e9c544422d855a 0x1e9e1e78995200a 0xb5c41e822d1621 0x2e6c3488d40845b) (w 0x2be428a909704a6 0x1c0246fc54f0a4a 0x153c66f8779144e 0x153c52382d7055a)))) (q (q (q (w 0x1af43d64779855a 0xb5c3bc883c948b 0x8b60bf808b045a 0x66479b8a3d1745) (w 0x24ec03dc07b1b96 0x66643f8359000e 0x2362116c22d1081 0x12723bcca890d1e)) (q (w 0x3b6449dc35909c2 0x1c141738221103a 0x143c37986a50d7a 0x226a40ec5810b06) (w 0x172568c83717ca 0x160c7418ad1073a 0x300a02ec8370a9e 0x207402e4ad1a186))) (q (q (w 0x1bc045822d0a9e 0x23c523405d82fe 0x884408408f8a9e 0x88637986a51276) (w 0x884426811d0355 0x1af4544870505ce 0x1604501850f0de6 0x153c037805d1a4a)) (q (w 0x19d202ec22d0116 0x4624379406f8436 0x16b40478cde823b 0x8b61c983d68443) (w 0x62c8024811801e 0x213c11091c2903b 0x210402e808b02fe 0xd64270807a80bb))))) (q (q (q (q (w 0xab45c7805c80f7 0x22e02e814709de 0x143c3378e670b01 0x1b2c4a986f30bfe) (w 0x280e0f98b808443 0xc94173822110a5 0x22c02e81470432 0x10bc0dc408b89de)) (q (w 0x22c0a3854f0b06 0x176424805d09de 0x22e5448a4515ed 0x1a942fd8359231d) (w 0x17fc37790f90d46 0x2e6a0dcc5cf15ee 0x3bbc33983df212e 0x1554110c63115ee))) (q (q (w 0x3bb2277c6d90116 0x18c42d181871dde 0x291e7ac8ecc948b 0x255257cc6311e29) (w 0x2cbe1938323042a 0x1bd249bc9370225 0x2cf6156916914e2 0x21025a3c4351c59)) (q (w 0x2d762ba805d0e5e 0x160c741893715a1 0x153c0a08ba51dfa 0x2b461428868926f) (w 0x25ae5688c3b12d5 0x269c1568b750fc5 0x1c94287896b0b5a 0x16b4047907692d7)))) (q (q (q (w 0x1c94427896b1196 0x160c2c0857500ba 0x213a4b5c84116ba 0x13ec72e4ad196ba) (w 0x1a5c11c890501de 0x4b478d8c3b0d22 0x27840d98037134e 0x418c2bf87e30cd6)) (q (w 0x34c41e44fb82d6 0x2b4427d85ac96e7 0x13ee420810912d6 0x212a4b5c5ad1081) (w 0x1c9476844fb89f6 0x2ea625390909747 0x13ea5dbc4a71745 0x13ee2ba805d1752))) (q (q (w 0x24de6198937106d 0x44c5b6805f1a85 0x84c4b84bcd821a 0x1c0433786c7041a) (w 0x143c7418b750232 0x3bf42c08583174a 0x3dac8154119800e 0x2dd448280ec96eb)) (q (w 0x15fa076cf6b0e9a 0x462482c4350a4a 0x214c41181410666 0x46636c89370e4a) (w 0x309c199cd430219 0x160c28a8bcc96eb 0x46441481410b02 0x46642586d9126e))))))) (q (q (q (q (q (q (w 0x2d1c5e6cb75079d 0x2fee41d8bd78282 0x2fec3928bd71051 0x15245ebc6d91866) (w 0x4645fdc54f0a9a 0x18cc1bc891c8233 0x2d7427d811897ff 0x2b2208cc57500ba)) (q (w 0x13ee3e98ea51c16 0x3c3c07681330035 0x21a483481470b02 0xe3463a401ba0be) (w 0x138479b85f3167e 0x13ec468801b113e 0x1e643df83cf0fe2 0x160428a850f1dfa))) (q (q (w 0x21a40a385830852 0x11ac2b5401ba0be 0x100421584af113e 0x160c82f88690036) (w 0x6e0a385810a1e 0x6a076cb8720b1 0x46f42ba805d0e42 0x25c200dc84f0232)) (q (w 0xc9436586f514e2 0x1ce415682c10562 0x198c5c78219085e 0x160c28785150036) (w 0x1740a38efd0b02 0x6e08c83150aea 0x17425387211da1 0x213a099c01b0aea)))) (q (q (q (w 0x2363658147011a 0x2140028123026d 0x6b40d8816d00da 0xb04158916903de) (w 0x1efc3b687530eb6 0x10d45b68b8f064a 0x213c10c8439087e 0x4cc39c808d0aee)) (q (w 0xc542ba805d028e 0x15242a681090232 0xccc1e7401b8036 0x1fb46278eda80db) (w 0x12bc25a8d430f66 0x309c03684010856 0x160c41d851500db 0x51c8de8efd0b02))) (q (q (w 0x1b6433187211da2 0x15d402e8007094e 0x20da042c1190036 0x2cf2036cefd00da) (w 0x10bc5c783250f7e 0x143c28a806d0432 0x1b6477e85810b06 0x20da036c147000e)) (q (w 0x11d4259408d979a 0x208c02b8d430e9a 0x6c4551816d203e 0x1ee40f781f3035a) (w 0x153479583cf12e2 0xac416083250a92 0x2e3c15689690872 0x23436581470432))))) (q (q (q (q (w 0x1b42a4854d028e 0x2d1c427406d8d96 0x51c042873900da 0x46418a857500ba) (w 0x153c076401b8036 0x6c425406d828e 0x26540f782988037 0x3cdc18f4085a00a)) (q (w 0x18fa046c3591b8a 0x46a076c70103e6 0x466007846b00e6 0x1ee44f807b1041) (w 0x21208dc199101d 0x10bc3cd87a3103a 0x48e2c085150b06 0x12bc258803d1e91))) (q (q (w 0x23c141886c8267 0x24ec1428d2510b2 0x1ec091813308d6 0x10fc217811b0e4a) (w 0x1454214884f1a4a 0x1ee2c085830a1e 0x23e1d3806306a1 0x2e6a08dc4391446)) (q (w 0xdcc3e38643036a 0x1e643d587f10236 0x46e21c8ee70f16 0x15d45db908f0e71) (w 0x17c41e3407b80f6 0x160428a8bd6826f 0x458c12e81aa8333 0x2f3441588351cee)))) (q (q (q (w 0x664091813308d6 0x143c28a8439085e 0x1b642c08583126e 0x2d7403d8bfb00f6) (w 0x1ee2ba805d0036 0x17403d8ba91df9 0x94c4b6407b8aea 0xdbc2578ea70d2e)) (q (w 0x241428a81310236 0x1b6421c857f0a1e 0x237a091c5ab000e 0x15fc36c85ad0262) (w 0x169c2fd41338872 0x17fc0b085cb0b9a 0x2bbc33a81b3067a 0x6661ce821b00d2))) (q (q (w 0x16ac5f981330245 0x174392807b0036 0x129c3928ed10aea 0x48e420857500ba) (w 0xdcc2358d470755 0x470c03d413391b2 0x45ac12941238246 0x2b6c3df81f3107a)) (q (w 0x11cc77188e90e02 0x241434b868f08d6 0x1e9a14cc4e106b2 0x18c440e88db1dde) (w 0x36142f8884c8667 0xd6479b893b1b8a 0x10a4049880889f7 0xccc27d850f0afe)))))) (q (q (q (q (q (w 0x138414c84af06da 0x24145cc884306b2 0x17400d812315a2 0x2e8c03d81450aea) (w 0x24e2ba805d094e 0x2102091c6a90b95 0x1ee03d91c30126 0x213a049c1870c81)) (q (w 0xa66692801b1c12 0x1ec14c806d10a5 0x46c4274299a182 0x16ac00386d91c12) (w 0x15342a790c10036 0xa6476882990a92 0x3194768411b894e 0x143c2c285810872))) (q (q (w 0x15d402e84a70236 0x152428a85808237 0xcce5cd8b248533 0xc9416082b10f1e) (w 0x8645c78b6d085e 0x227a27dcefd0b06 0x13ec44d806d0e42 0x15ae14c86d91dfa)) (q (w 0xefa08dc11b1085 0x46449d463f9a16 0x160c28784291e6e 0x372c27083590b02) (w 0x25d410588008233 0x219401982bd11fe 0x372c79b8dc5001e 0x15d4632805c8ea7)))) (q (q (q (w 0x58482e896c8eb7 0xc5439c907d1362 0x45a23b6c4e106b2 0x1efc19282c10666) (w 0x2d1c199c219171e 0x153c2a6876d0eb6 0x1b6414c811b0232 0x16ac2ba805d000e)) (q (w 0x351208cc07b0036 0x226c41b842b184e 0x309c272856a8237 0x46c390806d1076) (w 0x46e77e85830532 0x169c4688c4d0845 0x17d42e2806d0b42 0xd6442787210c2e))) (q (q (w 0x160c77e811b073a 0x6c2d5857500ba 0x1b603d82990232 0x309c1e78d430221) (w 0x20ec08dd0c100d6 0x153c14c8721113e 0x46c41b44238a9a 0x153414c84231136)) (q (w 0x108e2a68bcc8237 0x13961b684ad2251 0x13942eb80930bb5 0x16142148b750ff2) (w 0x169c46884230a4a 0x17d441d85c50b42 0x153c14c87210c2e 0xd64427811b0a9a))))) (q (q (q (q (w 0x15d402e806d0236 0x13ea036c1190036 0xcca049c2990db2 0x1b45a380930a9a) (w 0x6c2d586d90532 0xd6479a401b80f6 0x6c0a3807a80db 0x1ee23c83d68037)) (q (w 0x160c2c0851516d9 0x4660a388408127 0x1efc5978e4922d1 0x3ae07590088237) (w 0x2b243cc81f119e1 0x45a459742999d4a 0x23e04783ac8667 0x1e62211c6a30bd9))) (q (q (w 0x21431887a11dde 0x145651e83d689f7 0x149635190c70de9 0x44a05dc0bb01ad) (w 0x460c443456ba176 0x40fc08a91811306 0x20cc8c188248eb7 0x21023add03f0eb6)) (q (w 0x30b4414476da302 0x5fc3ad876d0f43 0x283a3d3c01b207e 0x14ec87282232316) (w 0x1e9c00d903f02fe 0x221c8c188568fa7 0x6c81f817f0fa6 0x1a243278e3a8fa7)))) (q (q (q (w 0x3a2435287750b26 0x35ec34447758446 0x3a243ba833b0406 0xb5c4a382230d9a) (w 0x40a443f48df8a76 0x12f446f886b1112 0x5fc29d87a70fa6 0x217a3d3c01b207e)) (q (w 0x217e43988bb1876 0x218c4308f4b10b1 0x460c41948df90aa 0x44f443a49058e5a) (w 0x4bc4829183118a 0x6c42f872d11be 0xdcc6178fa8825f 0x22f402e8873112a))) (q (q (w 0x4ec4fe48df8036 0x454226864f1b6a 0x193e39691a501a6 0x209c41a8f4b1065) (w 0x193c14549059056 0x12f409788df062a 0x4bc46f853b0e5a 0x4374759412f8f4e)) (q (w 0x6c81f817f0eb6 0x1b3488885728c9f 0x21044a3892b0446 0x14ec75a864f097a) (w 0x6c253903f02fe 0x1cb48c5417f825e 0x3a475947a7907a 0x1e9c42f48df8e5a)))))))) (q (q (q (q (q (q (w 0x3df47d4485f8036 0x6c45e805d10e6 0x31d41c38572926f 0x35ac3fe87e708f2) (w 0x3ad422f84dd01a6 0x24dc145872d0a76 0x4bc0bf831510be 0x24dc81f412f894e)) (q (w 0x1db40bfc01b00ba 0x1e8639687a08edb 0x24de3968c2d10d5 0x193c3b687a111be) (w 0x193e0bf812f0bf2 0x20fc18a8d052329 0x4ec0698db5055a 0x3a04145876d8e5a))) (q (q (w 0x193c42f83150a76 0x5fc396812f0bf2 0x46d405b887e825f 0x4248c081151306) (w 0x343c3528d4b0036 0x4bc59d853b0c2e 0x46d2327c17f0e5a 0x2cec412882b016e)) (q (w 0x1a946a5864f0e5a 0x14ec09786171a1e 0x40a442640b782fe 0x352c05b88430c9f) (w 0x14ec30b8d0f0d4a 0x464205bc17f025e 0x2dc435885f85b2 0x1b34351872d1a9e)))) (q (q (q (w 0x4bc30b8d0f0d4a 0x20a205bc17f0a76 0x21ac444887f2052 0x353c05b82d71ad6) (w 0x343c3528d4b0e5a 0x5fc29d812f0c2e 0x463485b859a816f 0x373c4ab82090a8e)) (q (w 0xab417783230276 0x1b3435e872d1a9e 0x20fc29d86171a1e 0x5fc097872d1676) (w 0x4ec8c648df816e 0xbbc6e783230412 0xdcc50b49578e5a 0x21dc43688271307))) (q (q (w 0x219c19e917112ae 0x2dc46f89251ad6 0xab435286cd1a96 0x14ec3968d4f1a1e) (w 0x2de097861702fe 0x2364478847519fd 0x5fe00d8848825f 0xbac64091490e91)) (q (w 0x237e09f8323064e 0x241e30b8117120d 0x42426f81150eb6 0x4642492c72d0a76) (w 0xb6435186a50d9a 0x20a430b8e0520a2 0x1cb429d801b0eb6 0x185c396885e92af))))) (q (q (q (q (w 0x1b3435286a31c0a 0x414a42fc53b20a2 0x215c1b9806b195a 0x255c3e9885f10fe) (w 0x1cb429d801b124a 0x249605b894f02fe 0x2494444885f0fa5 0x2494444827f02fe)) (q (w 0x460c40c47d3816e 0xda242fc72d1016 0x36d408e861d01a2 0x85c19382ad1a9e) (w 0x137c396853b10be 0x241c08a81550276 0x1cb429d84df022a 0x241e3d3817e90bf))) (q (q (w 0x249619e89831085 0x21324abccf3231d 0x1a944118957124a 0x185c70290510d46) (w 0x5fc29d885f120e 0x35bc486485f8fa6 0x4662486c5470aa6 0x24346b783250562)) (q (w 0x4bc2a385530dfe 0x2b240f3863b233a 0x12f42d18fc72346 0x20ac41a8833232e) (w 0x1cb43e9853b04c6 0x5fc05b885f0502 0x2d6c3a69032825f 0x2b247e1834719de)))) (q (q (q (w 0x24361ed85a31f8e 0x4441a880e71831 0xf6c486813f184e 0x1ac74e898315d6) (w 0x79c5e9495786e6 0x255c44b84bd027e 0x467c44c49b1800e 0x4bc87589b113fb)) (q (w 0x1cb43e983150a76 0x27f2097c17f10be 0x1a944338823124a 0x4bc30b8e0520a2) (w 0x2dc3e9885f0502 0x4be0bf872d0a76 0x185c1ac85f52229 0x2dc4a789068fa7))) (q (q (w 0x4bc26e845f0fa6 0x217e253817f0e5a 0x32dc4268bd31095 0x1e9c140882321d6) (w 0x4ec3e9885f062a 0x4bc26e845f1d02 0x2dc0bf853b0e5a 0x2f6c3a240b7894e)) (q (w 0x4be2cd85a10852 0x215c851823f111d 0x21923a2c88b110e 0x1d5c43447a7a35e) (w 0x1f4e851884a8eaf 0x1d148d587a70eae 0x39ec44b47458a76 0x14ec3a2875790b2)))))) (q (q (q (q (q (w 0x218c73d88c48e8b 0x5fc29d80b70e8a 0xcf42358e0c8e8b 0x10a42a383a711b2) (w 0x55c26f859f0b32 0x16923d3c3730a76 0x238c09745a5a342 0x1de431885471d46)) (q (w 0x6c3d38837141a 0x454a097c5a50a76 0x376433683d70bfe 0x46c426f859f0852) (w 0x226c415863102ae 0x169429d812f113e 0xf3c7a8831e825f 0x3a8c2ee85a1031a))) (q (q (w 0x2bac19e83db0822 0x3bbc1b989831d3a 0x84c5ee47a78c62 0x22c04281870d8e) (w 0x210a042d0051512 0x424506884f0f4e 0x3742097c5a5025e 0x383c4ad8b070c46)) (q (w 0x4bc42047a78a76 0x2dc2fd8745109a 0x1cc4420412f82fe 0x4be0bf812f0e8b) (w 0x21f443c832f10e9 0x3a457c889e90bf 0x241442f8ad52052 0x353c2ff892b04fe)))) (q (q (q (w 0x37343528d6b05ae 0x217e05b817f0a76 0x2c0417381590675 0x18c457b87030412) (w 0x9742e44867925a 0xb5c8a28983067a 0xb9c0ac897c920f 0x18c457b87031612)) (q (w 0x213c4338907113e 0x17ec36c885f194a 0x353c2ff86bd1256 0x37343528d6b05ae) (w 0x2dc0bf812f0a76 0x9fc7a3887690bf 0x1a946b588351132 0x217c0bf853b1b9a))) (q (q (w 0x24c4686485f825e 0x217e42f884090cf 0xcf42e4825d0945 0xa0434f88291306) (w 0x60438182e704fa 0x37c443868d0b42 0x2a1c8518ea30bba 0xdcc494886b0482)) (q (w 0x2224445887f0c62 0x4bc42f87312116 0x14ec05b85fb0036 0x1d24180412f82fe) (w 0x3094031828f2016 0xc9c192869308ea 0x2bec46c88f10266 0x165409d81550a8e))))) (q (q (q (q (w 0x14ec26f91b70b3e 0x428c11f883a8603 0xc044198837104a 0xc0629d87570a76) (w 0x16d6463890d0b69 0x1ecc1a8816b1079 0x6cc0c680190e9a 0xf6c2da82190362)) (q (w 0x1ac74e898315d6 0xc043ab800706e6 0x4bc0bf853b016e 0x34c26f8b268603) (w 0x18bc433883a8b6b 0x20ac48291a32146 0x19023a6c833106e 0xac43fb83270432))) (q (q (w 0x33bc0c38b5b0e92 0x3a945648fc3068e 0x212c09f85a31f8e 0x1ac74e898315d6) (w 0x1d5e003837312ae 0x402c1568bd31e15 0x168c09f8325064e 0x1d5c44d88970432)) (q (w 0x2dc18085b50e9a 0xc06097817f0a76 0x256c8bf82ad1355 0x38ea3a6c2190d96) (w 0x39fc2cf917f1bb2 0x21a48c2885f8a76 0x71487f486789be 0x2bdc6f48eef120b)))) (q (q (q (w 0x219c31884110372 0x137c42782190e9a 0x208c2d5853b0db2 0x3bbc2aa890490cf) (w 0x22c0dc8af71bd2 0x137c3a6889f0c62 0x219c44d882b0432 0x6e62d5853b0db2)) (q (w 0x20f40c681691f75 0x213c10c8a850366 0x1ac4c18aeb07b6 0x16ac00383731d3a) (w 0x5fc09783010372 0x21e20dcc843016e 0x1e9c46a8f7d0502 0x217a433c315106e))) (q (q (w 0x137c6da82ad1356 0x219c411821901a6 0xd446a187b290bf 0xf6c09f8c270222) (w 0x217c035898315d6 0x210c2d5800706e6 0x5fc05b83010372 0x3e2460441b9825e)) (w 0x3c042a986ff181a 0x3a942738c470682 0x231c46a816b1886 0x30190ca))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,712789),(11,360328107061862407),(13,139102515896407),(41,5152358506811170767045388040593461),(46,1153060607861891159),(54,8449599694788474642580),(55,62129655382033),(59,7969916788280344584325),(61,117112150016204),(63,109961364504713),(64,116560313385109),(66,5192923322690312091712311171481654),(69,633901772789344737757850484784),(70,626467786025566787826425077913),(71,97926681115946059326627910),(72,539804728798110070748749037703),(73,1837530776884461600),(79,2662693),(81,633901773084934052332917293249),(82,7674732831760427630725),(91,1139543212312666199),(93,810733155279609988),(100,5071174397523272421231499501068471),(109,139653010940118),(110,1071984270166769830),(117,1787976884513071108),(118,906210496653181138927253831743),(124,62127306227729),(131,117659959222405),(138,9335137992516583030937),(140,12885696545),(141,34155475169369098644021280),(142,77380587498748243787415740),(144,1026920227353051161),(145,1062975420302393508),(151,9335088446322739175488),(153,544758907138603408775822516232),(155,69823915664422476025725064),(168,106106496385048),(191,139103255044183),(199,56628540219439),(200,255033179546521786635035754500),(201,10847144912193243693092),(204,8855468541823028895761),(209,75565907362117756627861650),(213,1139537711398584407),(220,77380587543782589920501847),(221,220455974060076),(238,8707894651363544957069),(251,42540427911503047814804614750115913781),(258,131957436235919),(271,9445881516150320717996),(272,2576173062949459801949730976997424),(278,74357461319995124302078087),(287,9445881522747255595061),(291,12214345781),(306,77380661434346623454322867),(317,12819161239),(329,60480052314159),(331,77077913330979720920457388),(332,2555860939762476901350322098241609),(334,314467298823811593973230993433),(336,138004615659709),(339,1108009767241474203),(340,563017031214342189),(341,436896996301938705),(343,35738087759922),(359,122604070322238),(367,138551351550132),(369,138551150149807),(370,563009333223759925),(381,1432213955031851062),(382,4648867771589467684908),(383,56631426072631),(384,345766766297065790259011225924088493580353),(390,140200551833772),(391,131945757900832),(392,105565935550637),(393,139650863194285),(399,76473118411324069168709764),(407,572019282331623525),(409,14905478154053029838880),(412,77681453772958617790742664),(421,563000534983155748),(445,31133160660864922755940356),(457,9076838540037728886919),(463,35187996393496),(477,4787215711312250152694669966196900),(486,68726725025851),(487,224306412503116),(496,124801348304932),(517,38387453479846891496267846),(519,968384434159108228),(520,572019280922140745),(529,9261373541367915528358),(539,563003284902903825),(541,53331213451281),(546,33853465129440271045066768),(552,633897844408075202315341512864),(555,1144052860663341242),(566,1819489987679658030),(577,40135395950599),(596,4501446958981254275122),(597,33854018585804027250196524),(606,9445872508950931742894),(611,999917878962077846),(614,1013428127551529110),(626,4706034071859284243751928628248601),(631,42540427859479036655307256416856088624),(632,77078356138427326098120900),(633,563012082607079492),(636,76170591758970140204089492),(637,2576145825245948874602040395300918),(644,76776124638478873618284631),(650,9335025395928359600324),(658,9335115475618426691620),(685,69826370846779),(693,270245116848054277),(694,8412688192242479177875),(696,55531042119757),(722,633902378470199082679293976663),(726,12953264180),(727,454917993894920229),(730,633901773527669425848630812825),(736,5192923326622752550267012565532820),(755,68726255394893),(757,68725181653069),(773,119688342123799251673227322),(799,534852968530387177593373868164),(807,1035875747950419993),(811,864790091280154684),(824,1040433780786299047),(833,9445818463007429484711),(868,9408695262138332397718),(877,62129655382081),(893,37782953708079374922121269),(894,9445881521099398504638),(900,1157563659545428159),(909,1153061708313116862),(910,968391031027835033),(926,213856219611140),(927,53332622876704),(928,216055242866692),(929,218254735982601),(930,141304224555072),(931,213858904293420),(932,222652312633348),(933,4685891865225860669488),(934,633902378470181065532206096449),(935,7748447747163028619411),(936,21761550277852453192908804),(937,4868345347913172903000894243086368),(938,9445881505696973373495),(939,8412179216206829985817),(940,4362444832),(941,5132046385739881882783871329107992),(942,106113677860960),(943,3186967),(945,3252503),(946,1139534415615606988),(947,1153060608666992819),(948,3350807),(949,9445881522748665594029),(950,5132046384832744656604096088973377),(951,1085497268072390852),(953,3252517),(954,2854839792876660754780907741059520296247484577),(955,3350821),(956,4685981958111276752969),(957,252557299431066546236920487972),(958,3252519),(959,1139541013222342862),(960,1148557007965921332),(961,255042852133805447219348078631),(962,216057927548972),(963,14646976032994075500562),(964,217707194990636),(965,213861052039244),(966,222105241501740),(967,224854020571180),(968,33852284393686771224117264),(969,74357461157846294518423702),(970,441397847418920998),(971,77380587498732848476881044),(972,216060075294796),(973,220458121805900),(974,117110136283270),(975,3187007),(976,5132046384832744652084548576215064),(978,9408979023553701093565),(979,633902378470199082679293968537),(980,77380587593325485431103688),(982,1153060609606778989),(983,3252549),(984,3318085),(986,3187015),(988,3252551),(989,3318087),(991,222657145061452),(992,218259904036963),(993,217709342736460),(994,224307217989731),(995,110621361583211282659147854),(996,1148550411634647206),(997,30829748465705265861550086),(999,130306960736462),(1000,3318097),(1001,8412287316893551485001),(1003,138546988810332),(1004,3318111),(1005,55531042054197),(1006,9445881521098123124919),(1007,3187055),(1008,1085469776657350801),(1009,7248584757),(1011,77078356138425126672310420),(1015,59380406452277),(1017,77380587498735597255950484),(1018,140202833862860),(1021,8892371098750474723463),(1022,9335065928324669931654),(1023,2213848004917117108228),(1024,270245117787734022),(1025,8892362091552025682056),(1026,8892362091551219982469),(1032,609136323133400058282623778948),(1038,572019281996005431),(1132,463922444504809545),(1133,463924093772251215),(1134,1148540514956067020),(1135,38386604799000264564588548),(1136,69827377741886),(1137,106113677393944),(1138,563009333223923780),(1139,140200686117036),(1140,69825297276990),(1141,4026982453),(1142,9408812373322977894598),(1143,463909248217432086),(1144,463922444504735766),(1145,69825297104947),(1146,314454301432238054227293814788),(1147,70126220757660545743331415),(1148,47832447057945),(1149,572019281995808830),(1150,1153061708313116883),(1151,35737685065760),(1152,12483518613),(1153,572017629976780822),(1156,34088551882774),(1157,1153061709319864540),(1159,9408839395470833500310),(1160,69827377725500),(1161,7969952822025367224453),(1162,7969952822025367494789),(1163,4362510386),(1164,1783487582228316218),(1165,1153060609405583580),(1166,60480052568134),(1167,864791188107345973),(1168,684626314707345432),(1169,8117540287063797440665),(1171,192970331111500),(1172,60480052314167),(1173,1148557007965921461),(1175,77077323035185857238147232),(1177,977365238222061640),(1178,77379554481081215765545120),(1179,5132046384832744656604091122188342),(1180,454910297179234340),(1181,8449599694789079015577),(1182,74357498236005668642955430),(1183,8523368657784919367830),(1184,69827377872990),(1185,3691421732),(1186,572017632124526614),(1187,9445872513898734166197),(1188,6510256196),(1189,8117540287063797637321),(1190,9371923354684687646792),(1191,12282404928),(1192,69827377872958),(1193,1153061709319864508),(1194,1819489987813892140),(1196,9408852905719019782279),(1197,1148557008301686972),(1198,9334908288592877338778),(1199,3172948079714691497988),(1200,30240126607365),(1201,8117540287063462060180),(1202,77380144799410671112683673),(1203,105007722922016),(1204,626473224678613065226743316512),(1205,10268180532),(1206,9371635122109512581172),(1207,8855126288044705611828),(1208,3320765255823988736044),(1209,1148550412171165868),(1210,35737685041184),(1211,990910129817165977),(1212,5839167556),(1213,55530236583941),(1215,9445872508950931939516),(1216,571992890495336480),(1217,463918595274473497),(1218,7895931627206777421888),(1219,56631627382820),(1220,1153060607593250925),(1221,8449622213886123122823),(1222,1148550411634647238),(1223,1139534415481462938),(1224,77380587521269540660576461),(1225,46733808074805),(1226,572019281996005438),(1227,1144045712428294318),(1228,8043753310768959438996),(1229,572019281996038214),(1230,572019281996062790),(1231,118207768879236),(1232,1040445326731427912),(1233,68727664771125),(1234,69827377766453),(1235,6778486837),(1236,9076816019291618558130),(1237,88515048603696),(1238,97317584117820),(1239,574469467639149514019320365081),(1241,571992890495352870),(1242,8560320698775009566884),(1243,9076816018191838306482),(1244,5570527285),(1245,201766424133708),(1246,33854018585810625662386222),(1247,4685936918815998222391),(1248,9445881522749001547998),(1249,109961364504585),(1250,27203708975718360183545862),(1251,2140029502323630850052),(1252,76171182117838041390874820),(1253,139100905971886),(1254,68727664812097),(1255,68726725288021),(1256,4612194984565687156772),(1257,572010484829143110),(1258,9335097462319832735945),(1259,34088551882790),(1260,50583239729157),(1261,486444291267928132),(1262,26390829391879),(1263,9224412492627606724791),(1264,55528894365734),(1265,69827377856604),(1266,9335160511064878760114),(1267,6510256210),(1268,8412616123095850721344),(1269,8855464076159572877366),(1270,508960090381426720),(1271,633898146676441616215547707565),(1272,9445818464106941382829),(1273,62126769553440),(1274,633901471333153050184327495884),(1275,140204578291884),(1276,4685909891719534927897),(1277,563017031214399533),(1279,38388007008284184792236081),(1280,83015275585544),(1281,4649079440771954163756),(1282,454914145604223049),(1283,8255144021),(1284,218254266122244),(1285,50583239565348),(1288,138001393885276),(1289,8855464086055177527368),(1290,17593863946257),(1291,40136872591385),(1292,8412616116498780954676),(1293,68725651284021),(1294,38085258954455229361668140),(1295,10133700633),(1296,563017029805252677),(1297,508960089106333704),(1298,508960089106333721),(1299,8254881845),(1300,508960089106333764),(1301,495452588020785190),(1302,68726725247061),(1303,4612194984565687418948),(1304,10804731912),(1305,68725651431484),(1306,563003285440069692),(1307,9194176537),(1308,508962287592579110),(1309,53332622934041),(1310,1139531116745236676),(1311,122602056810528),(1312,247715573369208839),(1313,9224227824150620070042),(1314,2576145825246207129019071120859172),(1315,38387490341792246518718486),(1316,40134322102277),(1317,30240126844950),(1318,391851654179504150),(1319,8560320698775009263749),(1320,47833453846550),(1321,563017031214735452),(1322,55528894283784),(1323,9076770979996205498463),(1324,68725651243059),(1325,68725651243061),(1326,13421977609),(1327,454903698095915033),(1328,9224480046622218576019),(1329,534850852799513325921020149785),(1330,8389042226),(1331,999917329071923353),(1332,4649007398023202455628),(1333,138548129308704),(1334,125352715100269),(1335,9445746397715198877729),(1337,1044961022799282285),(1338,972895731307806868),(1339,35738154827801),(1340,68723839205401),(1341,88515048620092),(1342,4648867771589669068846),(1343,8560329705973257527462),(1344,139100905971776),(1345,9408924972109419585729),(1346,40135395950617),(1347,495452589698629654),(1348,572024230469492830),(1349,8389304402),(1350,569521335144996177919946031240),(1351,596759340850327303037004316812),(1352,106115691372716),(1353,1135012672032972972),(1354,74357239914028594649227462),(1355,572019281995890736),(1356,1040455223679312073),(1357,9076770979995400183955),(1358,972895730301067411),(1359,9408965501208202059959),(1360,109960826716185),(1361,60480052568102),(1362,2761029),(1363,68727664713788),(1364,1144046262788087982),(1365,38387490413869084560539692),(1366,5192923329041010089941080829657281),(1367,8781695141208258961583),(1368,67627347927110),(1369,77379554481080115515695264),(1370,77380587521266241387438240),(1371,626468994951359375908892221589),(1372,77380144799411771631329440),(1373,77380144799408473029337248),(1374,563017031214735420),(1375,9076870067985173766183),(1376,508946894630887441),(1377,222105711337504),(1378,77380144857966263838302384),(1379,9076843046387409543207),(1381,131400163344478),(1382,121504558719036),(1383,9076811516241478590614),(1385,9445872513900143747260),(1387,69827377356839),(1388,9076843046387410083975),(1389,7969952822025031950489),(1390,572025879736934494),(1391,77380144857964065217847501),(1392,77380587521266241387331744),(1393,77380144857962415681773744),(1394,130303671771268),(1395,8302021240249378193558),(1396,9408852906269715513494),(1397,43985364631577),(1398,8892371100950437871782),(1400,495452589698654246),(1401,70126220906302428157116551),(1402,9408852906269715611798),(1403,572019282331623472),(1404,572019281995685910),(1406,56631627399206),(1407,1139540462862303355),(1408,1080947483116707864),(1409,9408947495607329104049),(1410,68010194880092556372517012),(1413,8855337958878606925848),(1414,9335065929974743187604),(1415,8892375604550803497161),(1416,139101174472878),(1417,1062976521021980836),(1418,9076870068535266418886),(1419,1135007166018068534),(1420,77380661402831873436532908),(1421,1135033556780195901),(1422,1135017062092513341),(1423,30226466255621554296102916),(1424,1130533264211607716),(1425,77380587570812985120686244),(1427,633901773527669425848832401556),(1428,117108257235078),(1429,32946549349750620708782124),(1430,250093509938992619872183500836),(1432,633902378359595182179548192902),(1433,14647138180724011745284),(1434,8855473082259450224692),(1435,53332152868889),(1436,77380144799411771899838671),(1439,66498890031610683836121220),(1440,42540427933789595742189732397735125202),(1441,631425893449098665299034153170),(1442,62124823093265),(1443,62128917159968),(1444,633901772789732091311504392293),(1445,563012082606768181),(1446,56628540252182),(1447,103908211294240),(1448,3136320334185749331972),(1449,508960089106317320),(1450,508960090381459488),(1451,1080994217999302821),(1452,3394583758416938008601),(1453,3800290512154428325892),(1455,131399223705648),(1456,508960089911697440),(1457,106115355779217),(1458,1787959290313760772),(1459,572019281996062775),(1460,1148557009375428796),(1461,69825498669118),(1462,1837530776884428881),(1463,132504104681649),(1464,572007736318550042),(1465,117108257234996),(1466,224855966613529),(1467,572024229395554336),(1468,9261373529272213880982),(1469,563003285440167968),(1470,60480052568119),(1471,3173083187703512612868),(1472,4648863265240792809516),(1473,65289669037080275546341511),(1474,2324537477657335635976),(1475,69825297129531),(1476,539807146797449369332682391687),(1477,972895727079120967),(1478,391851654649405465),(1479,62126769537056),(1480,3173083196499941277700),(1481,13422034969),(1482,12147228726),(1483,62129319985199),(1485,37480722248671019093557292),(1486,59929558425677),(1487,68726255132717),(1488,30238717452307),(1490,69825498669088),(1491,1071983720276877513),(1493,68726724984883),(1494,34088551653395),(1495,10805764121),(1496,53332421550148),(1497,69827176046639),(1498,572010485097603104),(1500,4630904837),(1501,9445881522747390746814),(1502,9445881522749269713084),(1503,105559626096665),(1504,106115690905654),(1505,14831755346),(1506,9408812373322977894601),(1507,58035376132509020547579912),(1508,532369229695794860247216554038),(1509,55528558632965),(1510,3320805789321354543129),(1511,990910129817329812),(1512,69822679752751),(1514,454910296977907737),(1516,9408979023552426025150),(1518,175375997321260),(1519,572025876515348512),(1520,1148549312122929356),(1521,40134322102294),(1522,4899209241),(1523,25994783138088232987705348),(1524,4648867771589669011500),(1525,1040449725718405270),(1526,68725651243067),(1527,8389361723),(1528,9408965508355497582782),(1530,972895730300346391),(1531,1148557009039663292),(1532,103908211408928),(1534,7084396500551222886548),(1535,508963389520404559),(1536,9408979020804318355649),(1537,33853243727977340482420752),(1538,2147688465),(1539,563017030409134125),(1541,981902929958609095),(1543,563009333827764284),(1544,2576143337577404545406726624821264),(1545,1040453574143418569),(1546,436892599463755784),(1547,108312969494662),(1549,25390246441303524050518020),(1550,9076798001594171465878),(1552,9408979023553701462238),(1553,69826371149918),(1554,56631425687559),(1555,2147688453),(1556,9408979020803647135934),(1558,633901773564549396598755860567),(1559,572013782223036471),(1560,118209782145156),(1561,1157494381789184064),(1562,247725470584791078),(1563,56631627227183),(1564,68725651152941),(1565,6778445877),(1566,68726255427661),(1567,68725651284027),(1568,1837521980522930254),(1569,56631627382837),(1570,9408974517205159870566),(1571,59380540940324),(1572,3726656680789526233092),(1573,68010120926460533521105029),(1574,463924644199129120),(1575,11953868506667541897220),(1576,105007051849766),(1577,77380661380308928101482672),(1578,59380540940356),(1579,633902378027517761154866208951),(1580,9408979020803646873781),(1581,141304224555134),(1582,9445881516150925017278),(1583,9335137999114659471492),(1584,1139534415213011077),(1585,9408924972110828986569),(1587,56631627014151),(1588,990910129817288852),(1589,30238717452295),(1590,972895723387936791),(1591,9445818460256972906672),(1592,50583239319571),(1593,631425591586592153365460287678),(1594,70125556787483129102409863),(1595,33853944789827131569438764),(1597,563003286044188704),(1598,68725651497020),(1599,77078097884011393944461478),(1600,222105711362097),(1601,571992890025566240),(1602,8892375605650314944687),(1603,1148557009375109293),(1604,77077913371529712034717846),(1605,4990027426739226818096376073879702),(1606,9408947493957323702462),(1607,7969961829224622252167),(1609,633902378470248625024578281678),(1610,9076798001594171441302),(1611,50583642480708),(1612,9408947495606255362220),(1613,454903699236519941),(1614,56628540112904),(1615,34088820334614),(1616,56631627472951),(1617,72846304000439192561197192),(1618,633901773121805020831254225044),(1619,9445872508951535780027),(1620,53332488609824),(1621,609133602681357536392912240786),(1623,68725987065921),(1624,1824027674583752780),(1625,1783495277937418316),(1626,33551455035462749084246022),(1627,69823350824992),(1628,77078245480477032680317118),(1629,9076798001593969721415),(1630,9076798001593969074199),(1631,968391031363379333),(1632,562985690770808864),(1633,8523395679932774949014),(1634,74357498236005667501949062),(1635,8560262142083443769477),(1636,574473094970082798742581878982),(1637,7969952822025031950483),(1638,633902378359595187678180262094),(1639,12281446452),(1640,65289669010057028514799751),(1641,67103352950434537419497510),(1642,8191327264457543311495),(1643,8523395679932774531204),(1644,77078319244940828349309135),(1645,77380661420849022000152751),(1646,9445881522748665798861),(1648,436892599463739424),(1649,563005485335814217),(1650,1067478469435760772),(1651,12027664488512367419431),(1652,277331515718200808123054522372),(1653,463901001544548359),(1654,2089231806845254059076751080964100),(1655,56631426162767),(1658,1148538315999994054),(1659,55531511914501),(1660,563017030878896181),(1661,1076486768202145926),(1662,33853944789819433645621292),(1665,53332622876737),(1667,77379554490087314904653984),(1668,1035950524204638342),(1669,905307647540011140),(1671,9335178533710866424028),(1672,122601385640006),(1673,9335065929974743072916),(1675,55531511914569),(1676,1148550411634352305),(1677,454910296508121096),(1678,1035941177416278153),(1679,77380144830940816776732848),(1680,74357129233564152391721113),(1681,9408979023553499766974),(1682,508960090515644448),(1683,4990042280206309504225034221305990),(1684,508963389319012425),(1685,122602056753184),(1686,495452590638030895),(1687,572019281995890753),(1688,74357498236005667501957255),(1689,1067422938259316784),(1691,8892375604550803300525),(1692,508960090515800137),(1693,1085497268072390820),(1694,9076770979996407218326),(1697,1842020078028251140),(1698,232759931426677612220204130308),(1700,1031445275377049801),(1701,8449622216635707965641),(1702,126455716831366),(1703,9445872506202488479932),(1704,77380144848956865694474416),(1705,7969961830873688367239),(1706,563000535318634528),(1707,8302025743298712903873),(1708,77380144799411771564171424),(1709,6376087637),(1710,391858252256043033),(1711,9224480049372071608498),(1712,990910679573217413),(1713,53332488618009),(1714,6509764630),(1715,53330676228118),(1716,9445881516150320775343),(1717,8302025742199402438809),(1718,77380144799411771899830473),(1720,9076883578784056991945),(1721,9408884439714182586569),(1722,9445881521099398504670),(1723,8302025743298712903840),(1724,8781695141208057897161),(1726,9445881514501254799550),(1727,9445881516150522241214),(1728,4362526773),(1729,8523368657784919343254),(1730,8560320690527531335812),(1731,9076653871010919268502),(1732,8449581680390569533588),(1733,1148557008569901247),(1734,77379554490087314904318097),(1735,9076770979996205965462),(1736,4685909894469454929945),(1737,972894631594926228),(1738,9408879927867479834831),(1739,35738288914449),(1740,572025878461554743),(1741,8302007727800557535380),(1742,9076798002144061571207),(1743,1080994217999245484),(1744,8191327264457945718919),(1745,68723839262773),(1746,9076770979996205637767),(1747,9445746396616224137297),(1748,9335137999112780685444),(1749,4686035998007800373303),(1750,1139528917520589001),(1751,70126220505415531538866201),(1752,9445872513898734067886),(1753,70126220906298579530875015),(1755,1130525566757953671),(1756,76472860125378542650794137),(1757,35738289143833),(1758,68723839320089),(1759,138554573168781),(1760,572025879736934462),(1761,8449622216635707891860),(1762,8449599694788474871961),(1763,35738154827793),(1764,77380144857966262831538351),(1765,1031441426146336915),(1766,9335178524913699397813),(1767,571992890830938160),(1768,348491518001413400020274755862430928437401),(1769,810731505945059460),(1770,74357129233564152391417988),(1771,633901773121827541580049457358),(1773,65289669010057028514816133),(1774,8781695141207319584934),(1775,563017031214440493),(1776,571992890495377430),(1777,508967235931873297),(1778,1135039063399170237),(1779,9076798003793396162695),(1780,62129789599809),(1781,562985691106394148),(1782,1040449724912705683),(1783,8892362086054467592393),(1784,1062977070777794597),(1785,53330676531260),(1786,534855084371945943980223701127),(1787,4990042282019735149658621567631494),(1789,12684025909),(1790,9076798003793396162710),(1791,15301271605),(1792,9408979012007084171447),(1793,72846340934460285912645768),(1794,9335137994716412084412),(1795,7932955736241568268438),(1796,1148557009375502556),(1797,13503584177088541343783),(1798,9335065929974743187652),(1799,1148557009039925461),(1800,35737684934673),(1801,1144037465621381325),(1802,8302025743848535490655),(1803,123705863905296),(1804,586853704731496090487578239174),(1805,423386197419933718),(1806,1144046262788145329),(1807,47834460635158),(1808,591805464962424588981524570308),(1809,9408911461862038323398),(1810,589329584920792348176835461254),(1811,508963388110798895),(1812,30829600810672487313489924),(1813,38386715538020300621275180),(1815,83569393803297),(1816,959366236768223379),(1817,123709689569481),(1818,423386197889835033),(1819,9445872513898734149806),(1820,563017029805056045),(1821,139105066926284),(1822,9408852905718818726041),(1823,8449626711987856973988),(1824,8302007727800893153481),(1825,215419098289421144135032782852),(1826,563000534513369133),(1827,391858251249369095),(1828,508942495712141344),(1829,72846304000435343800713412),(1830,72846562344937562689806512),(1831,4362280982),(1832,68009751991575211039375496),(1833,20893137051665),(1834,9335065929424987136153),(1835,9335097462319832539309),(1836,1031442526463664276),(1837,1148557009375518910),(1839,33852284393686771089858576),(1840,9335178463332792803345),(1841,490936345016475718),(1842,4686022496006085025847),(1844,70126147164364328548991125),(1845,9261373532570748764310),(1846,631423777755100336306609701014),(1847,1004372544080191591),(1848,9076798001593970114583),(1849,1677860872),(1851,8449599694789079015572),(1852,8560320698774741164228),(1853,1153060607592538165),(1854,6510157849),(1855,9445746396616225054880),(1856,77380144799410671918325920),(1858,563003285440004149),(1859,995412079304810661),(1860,9335137996365679403184),(1861,77380144799411771630887057),(1862,1139534415213011092),(1863,9445881518899099844731),(1864,56627264954375),(1865,9408979023553500029150),(1867,1153060606586691772),(1868,9663938585),(1869,47833453633555),(1870,463918595274121235),(1871,33539064520742),(1872,572019280922157135),(1873,495452590436966473),(1875,544757998046121431976292982854),(1876,47832447000584),(1877,9408965501757622247602),(1878,9408979012556504359090),(1879,9445872508950931742893),(1880,139103322218702),(1882,77380144799411771899814089),(1883,9408924968811555397777),(1884,6644531285),(1885,423386199231766547),(1886,574473998380395573308752715798),(1887,30226134187202777844858884),(1888,4649011904371877331020),(1889,66498779337646440900370566),(1890,47832447107091),(1891,563017029335531597),(1892,13503584176538181550119),(1893,10773348927598967717892),(1894,423386197419933721),(1895,53332488618001),(1896,139652338819167),(1897,1080917243191697440),(1898,9445696852070775922783),(1899,9664471073),(1902,563003286044188752),(1903,309519165997522238921828179974),(1904,9408852905719624155286),(1905,572019281391935567),(1906,1139534415213011140),(1908,84023517582450822507331602),(1909,999917878961578119),(1911,69826371084375),(1912,123708011454489),(1913,38386900045993434027507756),(1914,4027015221),(1915,123709689569425),(1916,77380587633869427217891501),(1917,1022438075987951764),(1919,1008928926910300366),(1921,1144037465621504206),(1922,5152341173534926836468239774138518),(1923,1026938368556441637),(1924,8892402627796626940069),(1926,508967237542551600),(1928,436896997912944708),(1929,495452587550883862),(1930,60480052191254),(1931,999917878961954963),(1932,77380587570810235804811452),(1933,6778429490),(1935,77379554481079565961142425),(1936,58337533764408135539343493),(1937,9445800424966601416864),(1938,572024230469533775),(1939,55531042127945),(1940,42540468506038256780661758275484123316),(1941,1783478785128718412),(1942,7423676388582859890083266424193084),(1943,8389304373),(1944,9408965508355497320620),(1945,27203967239142594794635270),(1947,990909029500002437),(1948,66498890031625530464845957),(1949,9076870067985174806567),(1950,68725986992210),(1951,572025878663061566),(1952,1008912431550562358),(1953,55528894365704),(1954,9076870068535266394247),(1955,47833655205913),(1956,30830929165428868883472390),(1957,463926292795433015),(1958,56629010030645),(1959,56628540211208),(1961,29017540449518823783596048),(1962,37783101318059662709833774),(1963,1139532216055480524),(1965,9445881521099197178046),(1966,70126220505421030774726681),(1967,4827785482278566801817606686490711),(1968,3210048751038498021398),(1969,77379554490089514531938505),(1970,8707908163813707776172),(1971,549493036447842323),(1972,70126220505421030774784055),(1973,51682885427219),(1974,1148557008704118973),(1975,5192928284428276727195795161784473),(1976,959350843269759108),(1977,108312298430598),(1978,572024230469156911),(1979,28715308994614063085436932),(1980,70126220505419380433600567),(1981,1085493418036633764),(1982,572013783363887159),(1983,490925348289396781),(1984,55531914371117),(1985,70125630574459423940616337),(1986,3800267998004917886980),(1987,25993934493259411985842180),(1989,74355690216362669439942681),(1990,436884902143983641),(1991,68726725238869),(1992,1004372540053184550),(1993,56629010030614),(1994,40135395934233),(1995,34156250045217882449068076),(1996,563003285440045109),(1997,59380540940341),(1998,563012082741321781),(1999,69827377856572),(2000,162179173105668),(2001,2576175538225075449395465706487852),(2002,11073454133),(2003,4990022473165680938092800233775129),(2005,14160724053),(2006,76473450434700800018735264),(2007,17531453733450004876681220),(2008,98967590576277),(2009,563005485268770889),(2010,2576009637332894140233840362307588),(2011,68723436593188),(2012,572024229798355023),(2013,30226244885681618611650564),(2014,314465485176787228646323568644),(2015,68725584339012),(2016,25993897608793307228454916),(2018,55531914567685),(2019,56631627538439),(2020,436891499951816712),(2021,69826370871355),(2022,279801652587458148042591584262),(2023,4686036006805369921598),(2024,4899151894),(2025,831924723608170158330560585737),(2026,43985364615193),(2027,34637837885448),(2028,17531453733450005816164356),(2029,62126769553468),(2030,105010944286780),(2031,68726725271643),(2032,15053106176229332729888),(2033,68726724976693),(2034,1157557610485874752),(2036,27203708975711765798461486),(2037,563012080190865453),(2038,508967236401504301),(2039,68725987065881),(2040,1000329907432803624791153582105),(2041,436895898468458528),(2042,88859811120689798562496517),(2043,105007723020320),(2044,563017031214809165),(2045,52232104517700),(2046,1819524072808636460),(2047,572024227247915055),(2048,62129655373895),(2049,67627347927078),(2051,53332488618049),(2053,56631426015279),(2054,292768064666525749),(2055,69827377725493),(2056,508950742452011053),(2057,53330676531217),(2058,53332018733109),(2059,69822679785519),(2060,3763586205431351590988),(2061,1148557008100139191),(2062,5838675975),(2064,62128782958640),(2065,572019282331172911),(2066,2361467000100808409132),(2067,418877101442646084),(2068,463918595274367001),(2070,9408979023552627589310),(2071,123616465476733266517180420),(2072,4362510381),(2074,77380144655278989490208928),(2075,572025878461669447),(2076,572025877991931983),(2077,1677901831),(2078,633901772974222062692798636192),(2079,1157564208629153856),(2080,62128782958639),(2081,14905478154053499658272),(2082,68010047270111171421732997),(2083,68726724984891),(2084,74357830281905344559308966),(2085,15089896049145634947078),(2086,76473450434699700238286993),(2087,633901773564598933446817489085),(2090,4095641094161963606038),(2091,572024780225306694),(2093,3557171245),(2094,4362510372),(2095,6778527797),(2096,79171347529808),(2097,51130847756321),(2099,59926403907592),(2101,72846304040972138493558980),(2102,70126147164364328548991108),(2103,5192925808548198156435245766475990),(2105,572024230469533743),(2106,13429788193593777291317),(2108,38385534842804145651597318),(2109,13429788191944442880044),(2110,9335137994714801275044),(2111,30226281806193013062418436),(2112,3691421701),(2113,33249260510066138744504324),(2114,563000536124137532),(2115,62129655373872),(2116,68726725247027),(2117,1157564200911634496),(2118,1157565308946088000),(2121,8486529217773985071157),(2122,1148557008704381135),(2123,434221),(2124,46733808082977),(2125,633902378470176563582182523068),(2126,981896882443313287),(2127,40133852315655),(2129,4685981958111746515017),(2130,382838957232398341),(2131,1112516666678870180),(2132,37782363340203724858834988),(2133,4648867771589668995111),(2134,311980235037594166445973274646),(2135,77380144799410672119685280),(2136,77380144848956864352297136),(2137,8560226109437797523465),(2139,1085491219885859022),(2140,132506252427473),(2142,633902378470293669817414828225),(2143,9445881522749001294014),(2144,53331481927712),(2145,6509764625),(2146,34155917783127830286106630),(2148,32988905979910),(2149,103915929772164),(2152,8560320698774204096645),(2153,77380587593330981982445756),(2154,463922444504735799),(2155,204817),(2156,572019281996046430),(2157,77379554490089514330611913),(2158,100061396803607),(2159,10804731926),(2160,5704925261),(2161,77380587593330981445533873),(2162,9445872508950931841198),(2163,5192923330552536312854939442839735),(2164,1139543212782469326),(2165,5192923329040788656936458254270489),(2166,626473529050466816413817823404),(2167,53330676514864),(2168,1153060599606517813),(2169,594274090083926924079702048904),(2170,4362280977),(2171,19647295310230786880356356),(2172,633901773380113489856956891308),(2173,4685765761686911188998),(2176,14942254526617756942340),(2177,77380587633869427754893521),(2178,1153061699789250623),(2179,4685981953712290521136),(2180,508960089106333703),(2181,15905628213),(2182,9408884439714383716527),(2183,32988906012717),(2185,40134322102289),(2187,1130507972356915350),(2188,1139540463332327612),(2190,314470926228392185669124931588),(2191,508967235126427693),(2192,252566971723193293893406220327),(2194,3557179397),(2195,77380661308242536359862432),(2197,42540448223629861501332047954430320665),(2199,572019281995808823),(2200,42540468506038256780661740131931570350),(2202,553978492522766369),(2203,72543851193610550935871685),(2204,74357830277398995616235721),(2205,954878033323925636),(2207,1040451374381850759),(2208,9408979023553701355741),(2209,47833118335001),(2210,1153060608063275196),(2211,3557064723),(2213,47830903496711),(2215,139101174472756),(2216,77380587588826833874542796),(2218,76473081517835373134815412),(2219,76473450461726246409306292),(2220,139103053717710),(2221,1148557008704340161),(2223,70126147164368727669645445),(2224,1736791),(2225,1040457422299799716),(2226,9335083949870810767524),(2227,14905541230836763295776),(2228,222105711386670),(2229,222105442885678),(2230,119860794851527),(2231,1080943079768686624),(2232,1031444175731146949),(2233,14315123807345938309124),(2235,1819524072808611872),(2236,42540448223626839297517530569990742169),(2237,51683154124822),(2238,69825095983126),(2239,5192923331760871782607764019093569),(2242,8855450553817697361973),(2249,77380661420846272550281435),(2251,5192923329040788656930407248740376),(2253,12885352473),(2254,55531914469381),(2255,4899479577),(2259,42540427911502140677686522464705691700),(2260,15301255205),(2261,9408979013657022865601),(2264,77379554481078466382405785),(2265,77379554490089514330595529),(2268,5192925804921273132636621099106478),(2269,77078356084381931613667541),(2273,10201341985),(2274,12952436760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x311c3028f851e35 0x28e42d1816b233a 0xc043e988cb10d2 0x6e4391812f0db2) (w 0x3f2a180c17f016e 0x5ac5ff8a450c62 0x225c44f821913c2 0x2dc180889b10b2)) (q (w 0x5fc0dc8723025e 0xa043ab883a8603 0xc044658f4b10fa 0x5fc0dc8723025e) (w 0x73c7ca883289cf 0x21d41ef8b9b0502 0x104457b8de91dde 0x139c7be86312146))) (q (q (w 0x2dc36c884f0432 0x1e0a180c301025e 0x176477784e79f96 0xcbc3028603133a) (w 0x225c44f85a30c62 0x4bc05b83011136 0xc060bf81b90e46 0x10a40aa8e1511b1)) (q (w 0x3a8c6f488210d26 0x1aa470647579bc6 0xe9c2ff833d0b8a 0x30944e247d38db6) (w 0x4cc349847308ea 0x165c2a388d911e2 0x10cc21e882102aa 0x1d5c31987d30852)))) (q (q (q (w 0x4ce1b9853b09be 0x10cc0c680191f75 0x260c5758a850366 0x1d5e1b98e9d00d6) (w 0x20ea3e9c1550b2d 0x235410c87570266 0x3612099c5ab000e 0x2c409c482181a2)) (q (w 0x7440e980ef0a62 0x1e6c5cd87690faa 0x37a41ef818d079e 0x1d5c54385dd1dde) (w 0x864208863115ee 0xdcc0998f7d109e 0x1c8c00d80070db2 0x26c0d940ef8b56))) (q (q (w 0x7440e78441064e 0x3a843cc8b9b0f9a 0x3bbc57b8de907be 0x227c04dc6310432) (w 0xc042d580ef1136 0x6c36c81b90e46 0x4bc0bf80b70bf6 0x9c0bd40ef909a)) (q (w 0x4be19e8b22804f 0x2d0c7b7869f1e51 0x436467741338e46 0x18c411086730aaa) (w 0x6e634a900a8273 0x1b1c2ad82950951 0x1814301878309f6 0x26745b38aa31dde))))) (q (q (q (q (w 0x168c8458631065e 0x3f4c0d941d397fe 0x2e6c3cc81cf0f9a 0x2bdc33983df1d42) (w 0x45e2110c6311dde 0x12a63988301a356 0x13ee253888b106e 0x129c44383011065)) (q (w 0x46ac8bc88228603 0x16d442b4531894e 0xc0473d85311052 0xa3c32b43018a76) (w 0x21ac3c182810ab6 0x26745b38aa31dde 0x18c419786050c06 0x1cc48458829110e))) (q (q (w 0xc0600d84fb0602 0x231c41b8e7b12dd 0x38cc63a432f800e 0x41bc4ce800f06da) (w 0x129c79b896d019a 0x1374593853b000e 0x22c6d38de889f7 0x1d3427d883b0c62)) (q (w 0x2c9c19782191cf6 0x232a27dc53b09ba 0x16d4099886109de 0xcbc10c84fb1066) (w 0x17dc26e853b164e 0x3bc0bf8301062a 0x417c4324133816e 0x23547be88790502)))) (q (q (q (w 0xcbe18088c7106e 0x15451e8e33078d 0x5ac62181b3067a 0x180c27344ef89ba) (w 0x26745518eef0c0a 0x21a459a84e795ee 0x3bbc3c144fb8432 0x18c44ce82eb1546)) (q (w 0x1bd4156832110a6 0x31542ff86050c06 0x35ac68986a5067a 0x1c8c26e853b01a6) (w 0x18c427345318432 0x13bc27d85311076 0x5fc39180b701de 0x86409c44e78432))) (q (q (w 0xd4c84e8c7489df 0x2cfc68984791c66 0x13bc43080d31ad6 0x139c41988cb1e6e) (w 0xc040998723065e 0x5fc26e853b0db2 0x4ce05b85f701de 0x19ca180d1ab1081)) (q (w 0x22e318808b1b4e 0x6a408784ad0109 0x26745b38aa30116 0x14ec18088530c62) (w 0x4cc42780ef09ba 0xc0642580b702fe 0x1cc444581d3110d 0x5fc05b801b0602)))))) (q (q (q (q (q (w 0xf1c02383bc83a7 0x1d3404588528603 0x137429d884f0432 0xa7609f829c8117) (w 0x29da197c0b7109d 0x402c4e344e7855a 0xc9407182b10582 0x168c09f8e4f064e)) (q (w 0x8640998fc71796 0x232a099c1d3065e 0x1c8c19781330136 0x6c36c81d30116) (w 0x5fc05b80ef073a 0x16943d388288117 0x20ec8d883d68137 0x20740424133911e))) (q (q (w 0x19b421485950a8e 0x26c09980858c62 0x28f437785ff0c46 0x352c35284dd06b2) (w 0x203a099c84f0a76 0x82410d804b1ca2 0x1cc7198139077e 0x3cdc6e2800f10ae)) (q (w 0x4cc398908b1052 0x16ac00d86d9109e 0x11ec26e8359147a 0xf5a025c53b1a96) (w 0xd6451e91bb21b6 0x1a94377862309ba 0x223a099c53b1a96 0x213c09980852256)))) (q (q (q (w 0x1a9426e86ef0bfe 0x1d14025853b1a96 0x8644d5917e8097 0xd6408e82ad109e) (w 0x14ec6a586a509ba 0x3bc0bf808b0096 0xc6c4794085816e 0x151c3a9825321f6)) (q (w 0x38cc15e91850b2e 0x235479b800f0066 0x11ec26e883712de 0x200208ecdc31a96) (w 0xcc19082530372 0x20ec79b800f057a 0x76c7d84133a062 0x2bdc2ff85cb0dea))) (q (q (w 0x8641ac824d0266 0x4e64b6883a8267 0x188c8b290cb0de9 0x38cc1df838707ae) (w 0x3cdc6e2800f00e6 0x1a9426e8359147a 0x14ec6a5847b0d52 0x20946998ab683a7)) (q (w 0x864099813903a6 0x28f46e18007023a 0x1aa435284dd06b2 0x12c29d8d4b08f6) (w 0x8641108852823b 0x214391811d109e 0x5fc04585ab0096 0xe7405b801b0db2))))) (q (q (q (q (w 0xf5a025c84d01de 0x326a042c44908aa 0x11d475d408b80c2 0x256c3918dd0816f) (w 0x383c31286230a76 0x47611b82ae81df 0x2bda099c0610755 0x74e10a82bb1efe)) (q (w 0x290a0edc2091b9d 0xbbc6d742218606 0x14c846823e855f 0x1d6c254888710ae) (w 0x42429d801b094e 0x14e0bf804b0356 0x1c8c37c81f7234d 0x5fc84a853b12b6))) (q (q (w 0x5548b741f78096 0x7dc881859f0276 0x1b2c391895b055a 0x137c29d801b0a12) (w 0xc540bf804b0356 0x8fe178832083ef 0x2102029c1f700a5 0x14ec6b586a51b9a)) (q (w 0x4520fbc17f00a6 0x5fc02982810eda 0x316c2da432f83ee 0x12a60bf8053065e) (w 0x106c1568a7b0b2d 0x33141eb8261226e 0x137c0048361005e 0x1aa4356869f01a6)))) (q (q (q (w 0xbbc2fe8d6b08f2 0x151c7bc84ae89df 0xbbc191813b0b2e 0xda437a83e9055a) (w 0x12c25484ef19ca 0x137c0698d130502 0x14ec6b5846b0d4a 0x17f40fb817f00a6)) (q (w 0x14c140883f065e 0x35c43f3857283ef 0x137c29d872d1d6a 0x1bd45ab8260865f) (w 0x1ff411689ca86d3 0x7dc1a9832f06d2 0x1a9435686a908f2 0x34c6b58d130d3e))) (q (q (w 0x14ec02584a709be 0x232a0fbc17f00a6 0x12c8cd8c011692 0x5fc39680530a76) (w 0x88c3ba833a845b 0x1cb429d82d71b9a 0xda67a3887e865f 0x8b46d782e7065e)) (q (w 0x14ec39684bd0096 0x14c0bf81f70f42 0x8b42e08368845b 0x1e8429d872d1d5e) (w 0x8b6029817f03ee 0x8b4197c94f126d 0xa2a116c05302fe 0xc540fb83e984c6))))))) (q (q (q (q (q (q (w 0x465a277c22d0953 0x13ee0bf872d21d6 0x14c6413919f10d9 0x166a2d2c1f71045) (w 0x113420d8689135a 0xab46728009072e 0x439c06e8d0f1df6 0x14ec25390ed190a)) (q (w 0x65c32486b90e5a 0x79c2a3829c81bb 0x37c52e8110853b 0x4ec19182e704fa) (w 0xa748cf88968b6b 0x19ec15685b50b36 0x1ae43968d0f0de6 0x285c421429d832e))) (q (q (w 0x17b4251836d067a 0x37414e86a30d4a 0x12f432481970b4a 0x90402586b91d5e) (w 0x13bc18a84fb0a62 0x14ec0fb872d045a 0x30b206ec05302fe 0xcbc1b4817f0e5a)) (q (w 0x5fc02981f70f42 0x3e2a14ec4a9045b 0x65c12086b9055a 0x17b489f800e865f) (w 0x1bdc8a286cd0c3a 0x19240cb832f0de6 0x14c441186b9097a 0x33c06a822d053a)))) (q (q (q (w 0x14ec025872d01ba 0x3760bf81f700a6 0x1a943148e970945 0x1fcc6e686f703be) (w 0x8b629d873105ae 0x8b414ec3691051 0x3740bf81f700a6 0x4e47a3889e845b)) (q (w 0x60470d4369800e 0x19bc70e86ff0bca 0xcec228820907a2 0x36bc47c82e70276) (w 0x17fc1b4882301d2 0x213c37b91450d36 0x1cc416b892b1b9a 0x7dc126853b0096))) (q (q (w 0xa7402985fd02fe 0x2e5406e81f7045a 0x8647ca422d80a6 0x12a4116429d82c2) (w 0x114618a828a86d3 0xc3e156813f061d 0x1e5c46a829d113d 0x8b406e830f12b6)) (q (w 0x5fc29d80530b4a 0x1ac2738bc6853b 0x1c8c46a889f0432 0x5fc0fb8053053a) (w 0x1694116831501ba 0xc3e5248748853b 0x226c254c13f171d 0x13be156919f09cf))))) (q (q (q (q (w 0xac465b877b0359 0x139c09f82190582 0x2ff40b0919f1136 0xda42d2829d09de) (w 0x7dc029804b0b9e 0xa76116831501ba 0x393c7f88c272201 0x1ae4120819b027e)) (q (w 0x467c436889b001e 0x354411901d2286 0x374116829d019e 0x3760fb80530096) (w 0x37342cf86cd1c65 0x210426e853b0e62 0x2e540bf88f90276 0x3740fb80531046))) (q (q (w 0x256c19789ca81bb 0x12c228853b10a6 0x45a446f422d82fe 0x43402f80e30e92) (w 0x4fc80e8cb70226 0x7dc0298823045a 0xab453d405381ba 0x1bd42e1826081bb)) (q (w 0x424846809a83ef 0x12c00d81ab0a12 0x2a04652409b80a6 0x14c0bf809b0a76) (w 0x172a116c17f0e8a 0x20440e1429d86ca 0x1b3c36686230c4a 0xb5c6e686f70d36)))) (q (q (q (w 0x3543a288410b4e 0x26c29d822d019e 0x26e025805302fe 0x6c0d580ef0a11) (w 0x272a00dc0530096 0x45c40fb800f0726 0x1ab423d847906ca 0x35ac689869f0d4a)) (q (w 0x14ec2d384df01a6 0x5fc18a801b1046 0x6e04d804b00a6 0x6a077c1790539) (w 0x6e421809b233e 0x455404686eb00b9 0x169c1ac85c50356 0x6c029804b0be2))) (q (q (w 0x38cc1c683bc80bb 0x2c1451e80cf001e 0x5e40bf853b09ba 0x17c42e2862500ba) (w 0x169c00d916306b2 0x197200dc04b00a6 0x133c10085e1083a 0x1c6438d86a5222e)) (q (w 0x135c262404b8d6a 0x27bc0e140538ac6 0x1b443698c850bc6 0x191468c8f5b0d46) (w 0x1b8a02ec3090e52 0x1344262408d8a3e 0x37c087409b88ee 0x191c58a417f899e)))))) (q (q (q (q (q (w 0x8b6663800e83ef 0x6b214ec9b90911 0x60c7ec432f8026 0x1294410849c86d3) (w 0x2324401889c8727 0x1842273c8c11156 0x1a4c25744ef87ca 0x19ba27dccef0806)) (q (w 0x1440ce45098c02 0x324a298c5e50bc6 0xa7c09345a58e46 0x170637985b58182) (w 0xf4c1ea87a908cd 0x117c6a591028c0b 0x11e429a86cd0c0a 0x18a65a786f28c0b))) (q (q (w 0xa7c2e4825905b9 0xedc37991031df2 0x1324263869d0762 0xf4c23e898f0b82) (w 0x14d42ca845f0d9a 0x22d410e862885bb 0x4ec366831505ba 0x165422f80070b32)) (q (w 0xb744c2421d8a6a 0x14d42cc85751b72 0x195e00388468c53 0x58441f89431079) (w 0xec41db91030b92 0x1324263869d0d76 0x16640ad85c1128e 0xec62ca846108be)))) (q (q (q (w 0x18a432b847d131e 0x14d400386cd043a 0x1c1d88814843b 0xb721d8c59508c2) (w 0x11f44c783b11b72 0x1b34230821d102a 0x87600385350b2a 0x49c263800d0731)) (q (w 0xb76379829f0b6a 0xb7435b85c11bf9 0x87432b898f05bb 0x87629a86cd07aa) (w 0x14d436683d505b9 0x181442242dd931e 0x16542cc81550763 0x220a1dbc21d0a6a))) (q (q (w 0x24022dac8810036 0x2c3442e850d05a6 0x14d4366801b08f2 0x14d436686f3108a) (w 0x143216ec21d05ba 0x11e45868d610176 0xedc16e824d108a 0x2ee10e85350d9a)) (q (w 0x2ec10e84610761 0xeb205dc5350b2a 0x211a10ec111197a 0x3f0216ec01b09a2) (w 0x94c01a8061046a 0x21121d8c10d0226 0x170642383b78036 0x44a302c1431c21))))) (q (q (q (q (w 0x18c43364629806a 0x19ee41d8835106e 0x1b1e42081491011 0x1bca375c05104f9) (w 0x1d163668127053e 0x1d3654887930385 0xe643a682d90de5 0x30409280c7099e)) (q (w 0x14d41ea8745001a 0x11f436686bb131e 0x1cc42ae80bb09ae 0x49600383b6818f) (w 0x211a1dbc55f0fb9 0x1312063c125018e 0x39ec45847458706 0x2a74007474d90ba))) (q (q (w 0x28c6d68c8f1816 0x1cc423b84d118c2 0x1cc429d874d018e 0x1d362b08fac8147) (w 0x1d4e45287311cf5 0x1ac52a81e90365 0x4ec613475782d6 0x1d5c448834d1ab2)) (q (w 0x1f943f587470f62 0x43123abc66320ea 0xd1c0878f850076 0x135c448806b14aa) (w 0x204c22781590b3a 0xf943ab88a9168a 0x425c34a82370b6e 0x15840b587e31e36)))) (q (q (q (w 0x229442d87531d62 0x1b6405188a1105a 0x49413f82630e62 0x2c8c16c80268147) (w 0xd5431183fd0dee 0x3d8a013c73108a6 0x3c5c6ea45b78ac2 0x13446308dd70ac2)) (q (w 0x31c42386bb08ee 0x49405188450e62 0x1d4e1a18c548147 0x1d5e31890030e05) (w 0x20d23adc41d0d0d 0x1d4e41588330ea6 0x1d123b6c6570145 0x8b23a2c56109ae))) (q (q (w 0x111c1c18cd51e2e 0x282a3bac56109ae 0x123c50c877b82d6 0x143c051827f1096) (w 0x9fc73d883c8f07 0x1e0e42587310f06 0x1e4e086813d1011 0x9e42f6467b8cf6)) (q (w 0x1a9426780df0cf6 0x1bdc8a286f30bfe 0x19c42f647978d76 0x37c33d46718b4e) (w 0x5840188d85099e 0x17fc4c98257067a 0x22433885fb21f2 0x1e5c15682d105b2)))))))) (q (q (q (q (q (q (q (w 0x113c20b841300fe 0x1cc43a6859b0852 0x12140408e010d76 0xf44051878304fe) (w 0x19ea03fc76d0ac2 0x131406f86a50f5a 0x164c2268413098e 0x2a5a044c5610852)) (q (w 0x20ec41b8b011616 0x185c8278e048b27 0x164e39888350b26 0x164c33dc9c30225) (w 0x56409d87310112 0x20dc58581988113 0x19ec2c9c82b100e 0x4ec0ac808922ae))) (q (q (w 0x1db470086bb00fe 0x4ba03fc78304fe 0xab412b899302c2 0x1fc1eb86230dee) (w 0x28c3c180c70e62 0x20f203fc27f107a 0x2e440d8408984fe 0x29741048263021e)) (q (w 0x11c412982ad0676 0x282c0b484890d2e 0x1d3652e810e825f 0x2c4c426479781be) (w 0x2dfc5488c250c4a 0x31c419e869304c6 0x5840b4848f0912 0x1cc4097874d1416)))) (q (q (q (w 0x1c3c1807f0a1e 0x20d2097c0890146 0x7b441b85d9155a 0x45ac0c281b1041a) (w 0x2d4412987bf00b6 0xcfc34b869308de 0x282c0b4848f0912 0x1cc441583d707fe)) (q (w 0x56433d474d890a 0x2243a6812f0276 0x1e0c03f850f0a7a 0x9a03fc0a3018e) (w 0x143c7d540278a7a 0xf5c26b85b70e8a 0x1cc413f8027025f 0x1fc3b686bb018e))) (q (q (w 0x39ec40540278146 0x14f413f8c051032 0x4ec0ac8027025e 0x1fc35d80c70e62) (w 0x341a013c0a30eda 0xf5c051c4d70ac2 0x31c3988027156a 0x208c3b6807f09ae)) (q (w 0x1aa42f640278506 0x131203fc6b7098a 0x1acc74940c78d52 0x1d365a6884c825f) (w 0x1db6318821b0ce5 0x21f443b880d10f2 0x2be4431474d8e9a 0x1d3442a886910ca))))) (q (q (q (q (w 0x10a40138eb11576 0x16748b684c701be 0x14f429a81570e62 0x1dac32e474d89b2) (w 0x239c1858329082e 0x1d343988bbb025e 0x13640ab87310b3a 0xca42b08eb08653)) (q (w 0x203407c88788653 0x292c41e40f990da 0x37c03f818101f2 0xe3c2ce84c7082e) (w 0xca47588abb0ac2 0x13640ab80270e62 0x37ec57083d681f3 0x16642ae87311cfe))) (q (q (w 0xca6398815709b2 0x21e473d819910e9 0xf5c436880d08b2 0x10a473f80270652) (w 0x13642cc855d1e3e 0x3e441e873102ae 0x3c7c1eb845b01f3 0x13642cc855d1cfe)) (q (w 0x3ac2194c73102ae 0xad447a474d889e 0x1e0e2b083d68ed7 0x1cc426c81570b3a) (w 0x3e23cdc5350a7a 0xca43cd83290e9a 0xca62b08d8c81f3 0xf5a07cc28501f1)))) (q (q (q (w 0x157405d428595ce 0x28c26c903d0e9b 0x3e6398815701f2 0x28c3cdc74d07ad) (w 0x1acc02947a1956a 0x1e9e475882480a7 0x264c42a47ad821a 0x14ec01387ad10de)) (q (w 0x16f437882d7055a 0xefc1e2833d06d6 0x4ec6db8eeb01be 0x28c2b084cd0a76) (w 0x3c71983d70b6e 0x135c3a680f91816 0xcc474b42d78e62 0x2ad42298043077e))) (q (q (w 0x1eb61c584d70e62 0x1bbc3e6c69b16f1 0x44c3d388268fab 0x3e401386f3055a) (w 0x1f346e68ab50276 0x1f541f983bf00aa 0x114c26b87310a7a 0xb5c00787ad0716)) (q (w 0x28c5d784cc85af 0x135c398879a8f4f 0x1eb600481028f37 0x1f5616282cd17d1) (w 0x131c26585030add 0x19441c78e228a07 0x1f9e16588ea8fbb 0x40b23f9c5670625)))))) (q (q (q (q (q (w 0x3122405c6b30ac6 0x33dc0868113006a 0x1bd436587389023 0x56405548198dee) (w 0x263402887c88157 0x2096164910e9043 0x176a42ac513079d 0x319c08880370072)) (q (w 0x92407f80ca90af 0x1ab4262485b88fe 0x1c437485d8d42 0x220a430c87110bf) (w 0x10f40cc4863800e 0x1e3c3f686148333 0x1b0c3608f54887b 0x21967cb866c8c2b))) (q (q (w 0x2362082c0b90209 0x228a433c4730aa6 0x2372434c0070036 0x369411648c98ad2) (w 0xe2435b8ded09b6 0x1edc3ca878491bf 0x6b23cac37d16a2 0x23c60b38c470396)) (q (w 0x1fc4136823b0f09 0x1c3ca8641184a 0xe40598be68f2b 0x402c7a7826f04d2) (w 0xc8247ac18b031e 0x185c69d4901857e 0x241e26c859c920b 0x155a486c3e3204d)))) (q (q (q (w 0x158c0974925924e 0x240e1778902825f 0x1b92493c2190a11 0xcf42d884a50a1e) (w 0x24b631185ca9257 0x24c6365872115a5 0x25c249bc63b1249 0x11c47744957880e)) (q (w 0x25b6238848892b7 0x2aca4b7c399099d 0x28cc244497d8a72 0x17642038c22933b) (w 0x1cac2b189069357 0x26b61658b4a920f 0x23924d8c2f30ab5 0x175a4dcc33f0c0e))) (q (q (w 0x2b3a4e2c5d919ce 0x14cc2cc49ef8ac6 0x17fc4f149fd8aba 0x283e296899c941b) (w 0x1afc17789ff1b9d 0x143c4c485b293ff 0x28661208eac9313 0x294a4dcc5291371)) (q (w 0x1e742514a398d7e 0x9047554a458a1e 0x294e1658a5a9493 0x37047fc81ef1de5) (w 0x41cc4b84a558bba 0x14bc28d82b9059a 0x11cc7ef84ae94b7 0x10e42a4857e94bb))))) (q (q (q (q (w 0x29de2b08d9c94e3 0x24ba53dc55d1b39 0x142c1eb492f82ae 0x2a062d3838f0d5e) (w 0xa8612c82a10b95 0x2a1e718847b054d 0x272205dc7230175 0x18dc4a04a979cf2)) (q (w 0xb343704aada042 0x1282559c78f1eaa 0x296c55e4ab781a2 0x180435f89e31e4a) (w 0x2b262968d1694b7 0x25c249cc939090d 0xcca568c51b0a5e 0x1612199c0e1061e))) (q (q (w 0xe3c0fb4ad58a46 0x2bbe10c8f0c95cf 0x171257cc3591b09 0x2be46c44afb8c32) (w 0x2c0610c81ac95f3 0x37aa480c2191201 0x2fd40864b05846a 0x45c2531c14114c6)) (q (w 0x335c26584fd0836 0x131a583c6b708ee 0x3272584c41d0842 0xec0884b1380d6) (w 0x1ac10e4b1580b2 0x2a52591c547043b 0xf5a54ac6b7071e 0x14e48574b25899a)))) (q (q (q (w 0x2cbc4fe83d6965f 0x72c1934b359576 0x1645204b3b83a2 0x2cf617389089483) (w 0x332a59fc2cb04ad 0x1c41e04b4388f6 0x101c7a44b49871a 0xb3430486e49697)) (q (w 0x16042018442969f 0x42b413544438b0a 0x2d761ed835096af 0x37f25bcc2c51b8d) (w 0xe248354b918aba 0x2ade1ad8ab6972b 0x2e6623d80cf093d 0x2e8e01580bd001d))) (q (q (w 0x2403c81370735 0x2ea63938c52826f 0x2ebe28f85eb0b09 0x132a5dbc6212161) (w 0xf542a14bbb81ee 0x2b1c25a4bc787a2 0x366a563c0e91d9a 0x2406b4bd386be)) (q (w 0x2f6e1b6891c97af 0x2cd25f3cacd0b35 0x88c3304b3589a2 0xe546a94bf38d02) (w 0x1f1e4dd87c697eb 0x1a2a5fdc23b06d1 0x84c33a4bf397e6 0x23d647a879497ff))))))) (q (q (q (q (q (q (w 0x361a600c4551a3d 0x438a604c6bb0606 0x1aba606c2231622 0x2e405e84c90a0a) (w 0x2c1c06186ae817b 0x2f424f84a109fe 0x2c1e2d386b708ee 0x1dba573c6b715cd)) (q (w 0x2c5834c198c32 0x33d46f38398960f 0x308e0a38bf8983f 0x30ae03080591411) (w 0x30b623b84d50989 0xe5a624c6bb1a41 0x326262dc98d1042 0x1adc6164c658d6a))) (q (q (w 0x31d63948d7498cf 0x105c20988fd11d9 0x3246177870298f3 0x13ca64dc61b0edd) (w 0x10e48034c9d8b46 0x32b66128cea994b 0x42fa606c72f1819 0x42f2662c6b31b16)) (q (w 0x3312665c7250d66 0x143c51f4cd58e4a 0x13141b685d699bf 0x17a2672c46b0d26) (w 0xe242d385f10402 0x196632c865f0d6e 0x1692673c2191f19 0x1e468545a58ac6)))) (q (q (q (w 0x33be1e88e1299d7 0x15a4610c6b31841 0x17bc5734cf18c96 0x3b6076870495cf) (w 0xe9c1d780390701 0x1544215857e99e7 0x1a2c394866099ef 0x1acc64c4cff8d0a)) (q (w 0x34061ca8d829933 0xf5a682c6b70991 0x7342dc4d078a72 0x34363998b2e8b73) (w 0x14325ebc00d17ad 0x3332689c49d1ee6 0xd946344ccd8da2 0x31763948c5c98d3))) (q (q (w 0x270266ec72119b9 0x1b2c38c8e370406 0x3cc268fc7211a2b 0xbbc3ab497392e6) (w 0x197e101865e9a43 0x34ce1ad8c3117d5 0x168c61b8857138d 0xa41fa8366938f)) (q (w 0x13ee20084fa8053 0x1314574847f0205 0x347261bc6b30ac6 0x34766c784cb0772) (w 0x34d623984751f99 0x34fe6ef86911049 0x3cea6a0c9610225 0x8646f481b10c5e))))) (q (q (q (q (w 0x7760ee83fc9a8f 0xd326a9c9c3021d 0x139c4694d6f802a 0xe5c20d8cb89af7) (w 0x1ae41c68d309973 0x18ac27f9138871b 0x17140ba84a307ee 0x458c23d80cf14c2)) (q (w 0x434400786b906b2 0x26a2251c5a7071a 0x2d7c6bc49a98902 0x223410c8979116e) (w 0x17fc30d827f11a6 0x5d42e485c7067a 0x17c425188ab0b4e 0xc3432f85e48947))) (q (q (w 0x25e635c80c904ea 0x41b2530c2790e9d 0x128e2d381750946 0x2abc5afc20304f9) (w 0x25e2557c6b9032e 0xa6c1eb8397161e 0x1ae453f827d083a 0x6fc00682410b4e)) (q (w 0x31423f847b0d4a 0x44e4315429b8902 0x171c1f9836712f3 0x32416982590b92) (w 0x6fc00585a70d72 0x120423f847b0d4a 0x9d414d85e48193 0x3262d386b90192)))) (q (q (q (w 0x3fc1eb8b0f072d 0x179413e841d1552 0xa9436a800d14fe 0x90406486af13ee) (w 0x6fc0e086b90b4e 0x171c1f989788537 0x33c12e8e690b92 0x1b3c36a829b14c2)) (q (w 0x6fc06486af054e 0x32612085a70d72 0x14b414dc2c51101 0x1abc35e86e10dbe) (w 0x9fc06780bf0946 0x171c2ff81e104c2 0x65c0e181751cae 0x2c12085a70d72))) (q (q (w 0x186c32f42a78192 0x70c12e870f0b8e 0x2fc557827d0d5e 0x107406482410172) (w 0x169c15385e514fe 0x78413044818d72 0x38ea0f0c1750b8e 0x12d445c44a393aa)) (q (w 0x1b564248ed11282 0x1b544558e1f116d 0x272489d83b30b2a 0x115c1e985051d86) (w 0x1abc25187350dae 0x37c07f80c5072e 0x44348248aaf04fe 0x18bc24081e10386)))))) (q (q (q (q (q (w 0x29fc2f2836d083a 0x2c00680c9054e 0x31612085a70d72 0x3a064d161108d) (w 0x17240168e69071a 0x9042d3817503c2 0x2bec1eb42a7818a 0xa94357847922e2)) (q (w 0x17841cb804f04fa 0x321469b81c30482 0x191c35c80c90b4e 0xece0bc800e872f) (w 0x293c00744818336 0x12060cd84810947 0x169c06283970bd2 0x128a1cbc6b90192))) (q (q (w 0x1792251c00f02f2 0x32406285a70902 0x125c2e444818d72 0xc34357817503c2) (w 0x2abc13e8aa90e1e 0x128c0cd8a7f009e 0x32406282410b4e 0x3a0f0c4810d72)) (q (w 0x7841cb838d21a2 0x78606285a70902 0xe362d380c50945 0xe5e35c83951a61) (w 0xf5c16986470c55 0x305c1b182610b8e 0x12062d3800f005a 0x26dc24083b30b91)))) (q (q (q (w 0x178c0cb82a70386 0x31412086b90bd2 0x169c0f08397071a 0x4124374862a8767) (w 0x11f40e186af032e 0xd8c13083d7136e 0x5e42e485c71cd2 0x90435c82a7001e)) (q (w 0x169c1cb838d018a 0x7841d9838f0712 0x188c18686d6818b 0x7861e982a50c4e) (w 0x213a153c25d10b5 0x27921c6c0c50bde 0xd8c49643b388fa 0x208a240c17907ae))) (q (q (w 0x4fc1924497942e 0x20ac43f82190bc3 0x201a36ac33d092e 0x4ac3a746e98332) (w 0xa9436a85cb04ba 0x381c357862305ce 0x11fc1eb827f0502 0xecc240800f01fe)) (q (w 0x17c412085a70d72 0xe5406285df06da 0x20e212ec38d071e 0x17fc09d810d0dc2) (w 0x20e416288288dab 0x1b5609d86d5021a 0x43cc6a986e91055 0xfb4130801f0daa))))) (q (q (q (q (w 0x172c1508dbf0c4e 0x1abc0bc83630d7a 0x37c07f84bf001e 0x169c35c827d04fe) (w 0x177c2f785f10482 0xe3412e8395018a 0x164c363867a8543 0x19ee00f90f3097f)) (q (w 0x57c33d8a9304c1 0x12e400784bb0b2a 0xc34357873508fe 0x189c1fb83ed03c2) (w 0x169c35c85bf1b7e 0x3142f785f10482 0x57e150825d072a 0x7860bc83630b95))) (q (q (w 0xc944148a1710fd 0x7942cd82090276 0x335c42d84e904b6 0xc3417382770256) (w 0xcf4014913b07e2 0xc3438881750b96 0x1abc15287090dae 0x57c0f0800f08fe)) (q (w 0x17c412085a70d72 0xf4c1ca80c506da 0x57e13f82a104ba 0xe9c4158f8b10fd) (w 0x9fc18982e083c3 0x1ac5c7887e8543 0x29c2c986c70222 0x75c04c81e10852)))) (q (q (q (w 0x9f406f82e1037a 0x98436882ad0542 0xa4011802d0d5e 0x172c4db847d067a) (w 0x169c35c817907ae 0xdb42f785f10482 0xe3c1ca80c50bbe 0x9740af827f071a)) (q (w 0x2a0415385ca8047 0x8c007836708fe 0x17c412085a70d72 0x8e0af8395018a) (w 0x10a41d28a310b35 0x78629686de83af 0xa8624b81d715d5 0x227443f8b1d0dc1))) (q (q (w 0x7860f08838854b 0x1b4439a82a50542 0x26a43f984e90d7a 0xf5c05e8e070d5e) (w 0xa8612080ff08fe 0x10a40eb80ad102d 0x2bac5128a170276 0xa940cc81e117ca)) (q (w 0x1b4427f85050e6a 0x7c23e86af0d7a 0x984150800f07ae 0x36fc3158de503b2) (w 0x9fc01185ff0b7e 0x9042d386b902be 0x177c1b685ef0be2 0xe341c78395018a))))))))) (q (q (q (q (q (q (q (q (w 0x27c5ae402384ba 0x2bac00c81cd02e6 0x86450b83211f2a 0x9fc703888105ce) (w 0x57e120824d01fe 0x12040e68f9f1155 0x1ddc76484eb02e6 0x1eac3d987df0f16)) (q (w 0x19bc5ae8433085a 0x17fc5428f9515d6 0x86450b833d0b96 0x9342d385cf0b56) (w 0x22020ebc1790022 0x3c0eb81d984fe 0x8c448882d02be 0xe541c7838d0502))) (q (q (w 0x177c1b685f10b56 0x11cc2594023818a 0x1eac3d9878b1a86 0x645ae8433085a) (w 0x86450b8f9515d6 0xdb441681d902bf 0x16ac44882811142 0x195c01180c50be2)) (q (w 0x285c44941d78046 0x1c45a41d9905e 0x17bc01181d71152 0x57c4214023818a) (w 0xdb42f885ab1046 0xe341408023090a 0x4fc8b3415f818a 0x5cc0f88643039a)))) (q (q (q (w 0x17fc3ef87770cde 0x172c3d587b30f62 0x58400c842d16ba 0xcf45428f9515d6) (w 0x20bc44981d90432 0x169c2e785ab02be 0x12141b685f1049a 0xe3406282810046)) (q (w 0x1f3a0afc27f1082 0x75e63480ef09fe 0x38c4543850b0255 0x75c00781d981fe) (w 0xe3c23b879d0d5e 0x1ae4011815f072a 0x1aba011c2410b4e 0x169c120847703b2))) (q (q (w 0xfdc6f2415f8d72 0x5e407782610dce 0x1c3432f41d798d2 0x133c2f68e070842) (w 0x76635c81010336 0x3a0ebc0d503ad 0x1abc0ec81d702be 0x9042d386b908ee)) (q (w 0x57e01180c50bde 0x75e0ba82db04c1 0x70c338819716bd 0x76601182410d72) (w 0x21420f0c53f0de9 0x208c00d821914f2 0x17bc4238841109e 0x38fa0afc15f018a))))) (q (q (q (q (w 0xa040af425d82ea 0x3b7c428415f84fe 0x18bc173866f0642 0x60421685ed04fa) (w 0x43c5428d470076 0x86412086b900d6 0x14b4162899c8543 0xa84153c839054b)) (q (w 0x17c42d388451086 0x3141c6815f0046 0x1e5c15342a18502 0x22447e8882c854f) (w 0xa0415080df054e 0x253c0af80c50be2 0x18944ae81c28543 0xb413b81290b96))) (q (q (w 0x17b432a89cb04c2 0x3c0bc848104f2 0x169c35c83b30202 0x9e615080230482) (w 0xa9e4168007105d 0xa0413c82e18f2e 0x9e60af80c50be2 0x9e407f80f505c1)) (q (w 0x3d60af80c50be2 0xf5c16d8e9704b9 0x1b3c2c5856103b2 0x2a7435784cf09d2) (w 0xa0406483b308fe 0x17c4011815f01ea 0x169c12082a1018a 0x197c13e42798d72)))) (q (q (q (w 0x1204007819b0bda 0x57c07a80c90766 0xa8406285ef0046 0x9e435c85a70482) (w 0x1bc42c686f485b7 0x12fc01280a685c3 0x98411880d9003e 0x272c17085bf0c4a)) (q (w 0x90432a8425082e 0x1ae426786a504f2 0x32416d8561098e 0x9fc15080f50502) (w 0x8c2f885ef02be 0x68c0ec4025818a 0x272c170862504ea 0x1a9401285ed032e))) (q (q (w 0xecc2b084cf098e 0x8c0af80f50192 0x1ae42d382410542 0x36c2012c2db04f2) (w 0x2c242f681970a82 0x9439c84e90f9a 0x3241d982db07a2 0x57c13f80f50502)) (q (w 0x3142f885ef0046 0x1ae42d382410542 0x17b4389827c804b 0x15a4240800f0336) (w 0x57c07a80c90766 0x169c12082a10046 0x29e01282790d72 0xc3424080d903ad)))))) (q (q (q (q (q (w 0x131c274880b212a 0xecc13c8025014e 0xa8407a82810192 0x3142f8802302be) (w 0x8e2d386b90482 0x13ba012c2c5171d 0x299444e40a78fda 0xfd41f781dc818b)) (q (w 0x26f207ac3f907f6 0x7b4333840d09da 0xf9c19087050e06 0xafc48886bf19f2) (w 0x66e10b8b7882bf 0x25c20d1c3591935 0xc8c37281eb07be 0x75e6aa8c3f064e))) (q (q (w 0xde01c80371499 0x28220ecc1590651 0x2412118cc272296 0x9d630b876f1d0e) (w 0x26ea13cc6911365 0x24443708f2d07ce 0x1afc37184ed0d7e 0xa864a888e1081a)) (q (w 0xb6e57e8e0b1239 0x122a170c6b313dd 0xc4e3db879908de 0xb0c19081cb0dc1) (w 0x18441a383a68653 0xd1e3df8411080a 0x24344f183df1cc5 0x101400b8a08871b)))) (q (q (q (w 0x11cc23a8971068e 0x1fb44a084b5095e 0x1e343c787891de6 0x23840f98940802f) (w 0x2ee2af80ba868f 0x46ca1cac1bf1e41 0x137472043ef8a72 0x10960ab890687eb)) (q (w 0x16da1dbc6d1076d 0x17bc0fb448189ae 0x125e23e8a7a83ef 0x2eea25cc5f51801) (w 0x135c5ca44bb88fe 0x14162b48c78897f 0x434a285c02710a1 0x1cbc872458b8e5e))) (q (q (w 0x17635a805c8b1b 0x29f22c9c69b21d9 0xd0c49c45b7857a 0x177e0848d528b7f) (w 0x3062312c45f1751 0x7d4298465586aa 0x464a32fc6850bca 0x1792338c7270da2)) (q (w 0x1ac435189f703ea 0x1b1e22684268cf7 0x216236ad0190d31 0x2aca374c86d0046) (w 0xf5a384c3cf0d7e 0x12fc5738a9906aa 0x1b0427686e2897f 0x1c3e00388a48e1b))))) (q (q (q (q (w 0x25ba388c4311fe5 0x1ce635d800d01fe 0x6b23a7c8631101 0x10142554797986a) (w 0x15fc55581f30cca 0x17223d9c8e11282 0x9aa3e6c5f106ba 0x24f2148c291051e)) (q (w 0x1f3e35b85a70be2 0x1cbc30b8b2115a5 0x1acc2b18d9c8fbf 0x21663968d4e8fe7) (w 0x178c0bc913b0cbd 0x1dbc69d85a70d6e 0x50c6cb465f8bde 0x35745a584b08287))) (q (q (w 0x6c453486381d2 0x1aec43b4907800e 0x24b66ad8924921b 0x40da49cc9071165) (w 0x100c4a0493d880e 0x404703494f880a 0x7bc0f985dc92bb 0xeb45ae83aa92df)) (q (w 0x2676282859c92f3 0x27962cc83eb0b39 0x3482329c65313ed 0xc4c1c049ef8316) (w 0x23be0c588ee8627 0x28c623c85331a95 0xda526c4db1985 0x1ca46294037806a)))) (q (q (q (w 0x29861c48f82949f 0x29ee73b8ec31f61 0x29f654c8e33198d 0x35aa53fcf2b0125) (w 0x334a540c4790a66 0x3cca543cc2f06da 0x123c244846f08e2 0x3dc23f8af49527)) (q (w 0x2e843a44aa989b2 0x39409f8c271586 0x26841eb4aaf9ace 0x2ace29186de9343) (w 0x3ba257dc3870789 0x11c41e78e2b0ed2 0x3302587c69708de 0x2db456a4b1d8422))) (q (q (w 0x3f842a68549079e 0x78c1fd862c95ab 0x183c7c08f9e87f7 0x160409689109697) (w 0x4b62a7851316e2 0x31da5aec54f068d 0x1fde3df87f705b6 0x2dea4cfc99f19ad)) (q (w 0x179c1d74b5f829a 0xdbc60a43418682 0x2946528826a96db 0x1f821b0c3610949) (w 0x844da422b8456 0x29a3f0c6a91b0a 0x10ac2c140a78f1e 0xf3c3088f8e96e3))))))) (q (q (q (q (q (q (w 0x2cec7cf4b798fda 0x11ac688871e9677 0x1cac1db4b7b8d4a 0x2e862938d62972b) (w 0x19c43938adf07ad 0x27dc4ef4adf8c8a 0x1b2c39d49df8386 0xb140eb85849777)) (q (w 0x33c48ac41d78a4e 0x100c7604c019a3e 0x15fc1ef86de982b 0x1cbc81a4c178a46) (w 0x9b465e85da986b 0x314e34b846b0d26 0x256a634c2ed0e8d 0x18245ff495b8d2e))) (q (q (w 0x31e630c868497ff 0x326e217854d0afd 0x2b920ebc14703ad 0x62c5434ae583c6) (w 0x31c6bc4a8785de 0x3306072909e818f 0xf546664cc39526 0x291e0748a46999b)) (q (w 0x1c0416384051c55 0x11bc1ed88eb11d2 0x15fc4f3848f0d1e 0x3b4447042c78a42) (w 0x1e5e0c1879699a7 0xf5a55cc5651571 0x344655a80bb224e 0x39fc1f680bb07ad)))) (q (q (q (w 0x14ec70784dd0b3e 0x169c2f785309a3f 0x2882298c6b10c8a 0x9e438143e387c6) (w 0x214213cc2ef0316 0x29dc1eb4a218036 0x28243054a77892e 0x285650a881e9a43)) (q (w 0x34c62d385ef1a6d 0xcea4fec4d113f9 0x1c6269dc2d5044e 0x31a6a3c6b10da2) (w 0x31e35b838909ae 0x1c3a4c8c72d1321 0x3dd463b470f8036 0x2384381840d12e2))) (q (q (w 0x353e21c8edc98ef 0x2a226a9c61d07f9 0x31847b84a89a0ae 0x1fba6b1c477161a) (w 0x14e41b047ef8c02 0x340607d8d0086c3 0x3a5fdc23d17f5 0x159c6664d679ac2)) (q (w 0x35e6277848e9ad7 0x38407290791285 0x62c4eb8b4d05e6 0x35066a08b649b07) (w 0x361e00d80071151 0x33a25f6c2b717d9 0x36362d88d8b87ca 0x33a2211c4230e3d))))) (q (q (q (q (w 0x28b424780190b62 0xe2431f4ce99286 0x64231fc4db1bda 0x8d4484826d03de) (w 0x258e29c89628323 0xef2069c4e301a6 0x3947bb4d97870e 0x11c4237801507b6)) (q (w 0x1cfc08685850226 0x50429089e71292 0x366e20185848e7f 0x2962408cca91021) (w 0x296653282cb0a4e 0xefa654c2391ecd 0x87a028c051008a 0x3e7c41d421f8ac6))) (q (q (w 0x18b26d2c1111072 0xe246634da787ee 0x19843444cc78be6 0x15123bac45f0eea) (w 0x12062b084810136 0x19844cb83d107aa 0xe0c2b084268a8b 0x15162a28686932f)) (q (w 0x19841eb83f70d0d 0xcb42668b910b3e 0x1ccc13b83070656 0x117c26b8cc70d76) (w 0x2e4413986ae8657 0x2544cb83d708fa 0x6fc791845702b2 0x240138da707ee)))) (q (q (q (w 0x20e222bc4d70d76 0x11f66d281110596 0x11f26d2c2cb1f3d 0x37c260904500aa) (w 0xf5c31081c31812 0x355c2cf855d0276 0x17fc33b84571ada 0x20f414180270e66)) (q (w 0x240d0832b04fe 0x135c66385f50b52 0x9c3ba854508be 0x135c66386bb0e66) (w 0x3cbc416445788be 0x37c088847d9072 0xc402a83b9098e 0xfe40be80811aa2))) (q (q (w 0x12e41ab83ef07ee 0x20ea040c4d7107a 0x20f408682cb1222 0x5f4086883882fb) (w 0xf5c5c880df004e 0x1ccc28785890102 0x4ec26b80270d76 0x23445ed88ca8103)) (q (w 0x18bc00e8941151a 0x35b42a3868707fa 0x135c66384b906ae 0x1f8c465401d88be) (w 0x742ff8da502fb 0x435c40f401d8972 0x15741eb801d1072 0x20f414180811ada)))))) (q (q (q (q (q (w 0xb8c19d8159037a 0x1ccc13f802708ae 0xe0c240401d8656 0x20e2040c3d107aa) (w 0x43c41d42e3821e 0x411402a82e3201e 0x143c06f84c107ae 0x16742cf8c090aba)) (q (w 0x7419a8b6f1a9a 0x20f41418cc70012 0x117c26b808104fe 0x7601387330d76) (w 0x20f2171c0651025 0x285441c432b967e 0x2a3c06f81610656 0xcc45db83f915ea))) (q (q (w 0x1a94114813b02b2 0x87c6ac859507ae 0x158c1db8a9f0e36 0xa0c040801d0612) (w 0x9c26b86bb04fe 0x2eda00ec45f0e66 0x58459f40818452 0xd5e16589a68657)) (q (w 0x22821fcc007114a 0xcac7bd43fd9e5e 0x21441fe83f908af 0xfe60448027003a) (w 0x3ce42b98a830735 0xfe426e83ef0a72 0x117c39983d107a6 0xf5a1f7c01d0012)))) (q (q (q (w 0x1ccc18483b71afe 0x7c2f98e02876f 0x14cc79c84a50736 0x1374004845f07ae) (w 0xe1483543f986b6 0x20f43eb817c870b 0x18b40ef803101aa 0x2b8c1dc85ff07f6)) (q (w 0x143c19a86890d0e 0x342420e859d1d6a 0xedc004845f0e66 0xd6c1fc8385004e) (w 0xb2c04440d589ba 0x214c42883859222 0x3ce41dcc50f004e 0xedc22f84dd01aa))) (q (q (w 0x167427e859e81ab 0x22847838a0a87f3 0xff600388ac87f7 0x35406444819172) (w 0x76427801d07de 0x283206ac33d1be1 0xee474043ef8a5a 0x3241db8ef10e66)) (q (w 0x13062ba88e28773 0x143c1c282831071 0x9c42984c11d02 0x3241db83b90e66) (w 0x2e441eb4385909e 0x2a745c88c0a876f 0xee635d84d701fe 0x135c08084971649))))) (q (q (q (q (w 0xee400744978d76 0xe1600e8385092e 0xfcc2cf83350d0d 0x654028866107e2) (w 0xf4422f87331c0e 0x323c356810112b2 0x18848dc419589ae 0xc0c548830716de)) (q (w 0x4044ac819507e3 0x6561e8845f0e66 0x1aba1f8c3d107e1 0x70425c86d70b52) (w 0xf4c01381a11a9a 0x135c57a83f11c0e 0x3fc399845f08fe 0x173c0ca800f0492))) (q (q (w 0x394c40d44978d76 0x6846a681ff0156 0x34741f88e070302 0x3c124847f15ea) (w 0x23140ca883502d6 0x117c39985f50be6 0x20f414186bb09ae 0x17fc6d240ab84fe)) (q (w 0x233c4688bf3032b 0x20f41e8845f004e 0x1ccc0558081043e 0x114703424984fe) (w 0x328c54e86ad001e 0x2a441248389127e 0x117c39980ab0102 0x2ae24b8c3109ae)))) (q (q (q (w 0xfd2124c4dd12c5 0x55c13f80d708f6 0x32426e897d0492 0x1ccc00e83850156) (w 0xdea00ec843109e 0x3f8c4b840ab88ea 0x9fe0e782568493 0x1eca1bdc2c91f3e)) (q (w 0xae409689e3182e 0x149c35f8911059a 0x18bc3818bc0825b 0x1af436680850d0e) (w 0x2dbc17382630de2 0x1cbc548861f0606 0xe168b083fa8607 0x210a1f8d1a91415))) (q (q (w 0xc1c588884f0606 0x17fc7cd884a8607 0x213c397850f0dee 0x28f46058a62860f) (w 0x310c6d684d3067a 0xfee1f8884b108a 0x208a24bc01f001d 0x162c044830707f6)) (q (w 0x1a1a1fdc84f1086 0x108436786e716de 0xe0c13984c50d5e 0x16348ac84491b1e) (w 0x1aec397847709a6 0x12e68788a0a84e7 0x22ec0b582731146 0xfec42642738e5e)))))))) (q (q (q (q (q (q (q (w 0x2242c585a904e6 0x9ce427801d1086 0xe141fdc01b108d 0x22ba183c939060e) (w 0x9cc183438590d2 0x213c421858b0112 0xc079810e84e7 0x1d7c3d8834d1ade)) (q (w 0x3e0430987e50fd6 0x3a4462383e5134e 0x3ce2d1816b1886 0x9ca183c16b0971) (w 0x14042a042738506 0x304094434d8c3a 0x204a060c50117d6 0x1bc2094c82d1ce6))) (q (q (w 0x30639780c1069a 0x304458910b0de1 0x1cbc2c582210b1a 0x30612682830356) (w 0x187c345846302b9 0x3045b78c350386 0x3062f9872f0506 0x164c6b8808107ad)) (q (w 0x1ae406086a30d9a 0x22400e82730be6 0x213c421872f0606 0x12423180968103) (w 0x1aac103868904fa 0x3214324819718de 0x22c204bc5f30d72 0x3cc42640c18fc6)))) (q (q (q (w 0x208c079c3f11096 0x22436c8263024a 0x210c11180970506 0x143c427872f0606) (w 0x20cc7cd883482bb 0x162c0ae8080840f 0x3ca0aec84f1086 0x1b6413185810a9e)) (q (w 0x1bdc2ff817d0276 0x70461a809702ba 0x20411188430b16 0x224427872f0606) (w 0x302c54d800e81e7 0x134c5e78d61191e 0x229434d86a50d9a 0x1c3c06085210de6))) (q (q (w 0x162c04480f31cf6 0x1bdc30e85ff1086 0x424c427872f02ba 0x88c04b8089003a) (w 0x210c2c583030102 0x1cbc0ae86f70bfe 0x1bdc2ff8207109e 0x88c141809702ba)) (q (w 0x224421858b0102 0x206181884f0e5e 0x43408980352191 0xab44d388bb0282) (w 0x20ca04bcb1103ce 0x7404b8283134e 0x25e0448081055a 0x1c09482e3054d))))) (q (q (q (q (w 0x435c40a40c18036 0x41f2060c0c1105e 0x3fc007835d1f4a 0x9f414180c112ba) (w 0x1a2c34e86ab08c6 0x17d430b8f650d06 0x2241268843012e 0xb6415683030e5e)) (q (w 0x213c0408b110446 0x25e2918fa28103 0x30665b846d22ed 0x33e2079d10d13bd) (w 0x157c6a340ff8d22 0x576161878e8253 0x21fa07fc0ff04a5 0x5f644388810fb6))) (q (q (w 0x20f20e0cb7515a9 0x18044e841218242 0x88658a8e28840f 0x25c2111cc31127d) (w 0x33c13042738bd6 0x15248bd42d9848a 0xc0e54a899885c7 0x9221a6c601145d)) (q (w 0xbb450e42498552 0x2fec13744b985de 0x19446be44c184d6 0xe061c083a88a8b) (w 0x1804607892b040d 0xea656c8af2840f 0x25c22c5c1470649 0x3a4423458d8562)))) (q (q (q (w 0x17ae16288828b27 0x184e32885691381 0x204233bc6371ea9 0x167a341c1410a42) (w 0x5640ec8ef71d62 0x1b5e3c591728d9f 0x1c3e1eb8e3315f5 0x31a23afc18b1601)) (q (w 0x1acc666477585d2 0x14dc689849e8f17 0x45c424e47b38d9a 0xf4e1e991508fd7) (w 0x23e3008607011d 0x27021e9c53707a5 0x1acc2b488ed083a 0x204e522883c9023))) (q (q (w 0x123a450c5f31bb9 0xbd438448a58b62 0x25444d88ff90aaa 0x23b635f8eef1282) (w 0x952495c3831be9 0x16be34a86930b5e 0x156249fcb3b1ff9 0xd641c945598e1a)) (q (w 0x17cc312439389c2 0x256622c89908c4b 0x257630b91710edd 0x258e3268dc90e2d) (w 0x26661ea8567183d 0x1602122c2451079 0x3441b049d18a26 0x3a6c7de436189be)))))) (q (q (q (q (q (w 0x19ca4efc38d096a 0x3bd2506c6391766 0x8e45324a15856e 0x283450a87891412) (w 0x1afc15489df0746 0xc9202cc41100b2 0x4fc4ba49dfa20e 0xf8c21983ae92eb)) (q (w 0x1b5405984b2945f 0xe94504896f1a6a 0x182c7fc85090746 0x18e45d98f75141a) (w 0x18c02d84110d7e 0x278c29787088a13 0x142620885091eaa 0x1a6436d86010f81))) (q (q (w 0x3ac3d180b305ee 0x1e343c481bb0e92 0xd1c25883a317fe 0x154c25788e10ef2) (w 0x16c35f850908e6 0x1cac28241bb80c6 0x3ec5f542f7884a 0x2fc05c8af4895f)) (q (w 0x92e126824a8a0b 0x20f216ac2d51079 0x93406b426184c2 0x33e067883c81af) (w 0x20f212dc25b1079 0x90441e42818502 0x90e121883c8483 0x20f2169c2d31079)))) (q (q (q (w 0x5e441e417582ea 0xa36126828c82f3 0xa1a144c24d0511 0x9340bd4287849a) (w 0xb7e12682de82f7 0x20f212cc2591079 0x248c41e425f84be 0x182e56d883c8a13)) (q (w 0x20f238ec71d1079 0x2f2441e47799396 0x1f0662c883c8f47 0x20f2491cc871079) (w 0x15b441e49cb97fa 0x245648a883c8adb 0x20f23cec79d1079 0x251c41e4a459b8a))) (q (q (w 0x298e72a883c928f 0x20f2532c24d1b09 0x25dc41e4a8d997e 0x2a3e761883c92ef) (w 0x20f2548cf411079 0xa5c41e426584ca 0xc7e126831e852f 0x20f254dd0d11079)) (q (w 0x3bc41e43bb8776 0x12f625e883c81df 0x374a0d5c24d0355 0x2e6441e4ad5849a) (w 0x2926524883c95b3 0x20f256dc24d2195 0x286441e4ae39686 0x128e251883c9433))))) (q (q (q (q (w 0x20f207ac24d01e9 0x34dc41e425d84ba 0x77612681dc95e7 0x20f257dc24d17ad) (w 0x2a0441e40238046 0x197e32f883c9503 0x20f23f0c24d0fc1 0xb6441e4b019a76)) (q (w 0x2be61268af885b3 0x20f2069c0d31079 0x9341c9483d9a62 0x2f448b48dba849b) (w 0xe4e09f82ef1302 0x2c46245869704a9 0x40ea00ac0150026 0x169c3e64b1581ca))) (q (q (w 0xc7e2d385f1063e 0x3c947c790730491 0x92661e86bf0c02 0x23843e6c40d1249) (w 0xeb2592c6bf0e06 0x43a59dc94f127a 0x429412b4b4396ca 0x2dd6331819896df)) (q (w 0x2afe0d88abf0759 0x3eba5ccc0671ce5 0xbcc11a826d202e 0x2ede0b4816313ae) (w 0x3f7c1478bb31fd1 0x25447cf8f250cde 0x2f2635f8ff91282 0x24d63988ae11269)))) (q (q (q (w 0x1ac438f8bbb0e35 0x169413b84cc95c3 0x44c44a942779016 0xefc1b585bd198a) (w 0x30dc0048eeb0e1e 0x111c1e8874d0ac6 0x1acc26b85a5083a 0x202c09782030e46)) (q (w 0x38cc54c878a8407 0x1c3e2b1859d1ab2 0x1e2e26884770fd5 0x1e7425186a91b11) (w 0x2b8c1de83c7008e 0x1fae3598c94808f 0x318458680b91ba9 0xb842b186b308ee))) (q (q (w 0xacc0ae4b0d89a2 0xe246ed863e82bb 0x1fc13d871e8c7f 0x131435284c70ca2) (w 0x1d2213dc3890d6e 0x2f125ddc3690906 0x172a5e2c47709a6 0x129435480d115b6)) (q (w 0x1d647fe4adb893a 0x2f460a387bf1be6 0x359a5ebc47707e9 0x2f6e26b8477191e) (w 0x2f5e5ed8bd70771 0x252e26b84771295 0x21325edca991099 0x2fee23b84d7152a))))))) (q (q (q (w 0xfd45fd8bdb07ad 0x334469e4bdb88ee 0x30263f3885097fb 0x2b542668d1307ad) (w 0x11dc26b869b1ac2 0x1ccc1454c1f9296 0x151c61acbd71d6a 0x316664e88d6986f)) (q (w 0x213c4258c9d10a1 0x240a637c2d718d3 0x214c420884f0c62 0xe2c26380df18de) (w 0x20fc2a384d7001e 0xcf461b800f0fe6 0x135c546849d15b2 0x2f6c5eb8d4908ee))) (q (w 0x2b3c05c8102986f 0x151c61b8afb183e 0x302c2654c3797ae 0x135c53b81031722) (w 0x135c26682848997 0x2858716 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,712789),(10,46732801024005),(11,21104030004183221446174349064369717292),(13,16980287575),(14,1013416031312281672),(17,127008962437172),(18,68727060570144),(19,139103321989303),(20,116561655931021),(27,47832446869511),(35,574473397201542205999301558324),(37,633902377990552206066352316566),(40,7969930299079092658311),(41,9408852905719624179910),(44,21104030014086741649686830087330144260),(46,9408924972660920164535),(54,8449599694788474642580),(55,62129655382033),(59,7969916788280344584325),(61,117112150016204),(63,71939609662750368669941926),(64,9372085506265330876488),(66,132505782591689),(68,12953509940),(69,454903699236659205),(70,563017030140862524),(71,802222928558244474498941788230),(72,539804728798110070748749037703),(73,1837530776884461600),(75,314474553005990655443782287404),(77,9076811516241478590662),(79,2662693),(81,9445746393866841956512),(82,7674732831760427630725),(83,33853944789815585354924076),(85,31133160660868771382616068),(91,51682885181459),(93,1148557008301678808),(94,609134811717862121814629720211),(96,1819524072808554528),(98,1135017062092415026),(99,71939646596775861007605961),(100,1753300),(103,117107988783156),(105,8301994212603360124980),(106,1062977070776754213),(107,684629066775560245),(109,139653010940118),(110,103914653884478),(117,1787976884513071108),(118,110621398517234025747955790),(119,8707894651364685422644),(121,631419546256508799318075302060),(122,1031448573240254517),(124,1139534415212847257),(127,563009331411779637),(130,963853893275656326),(131,117659959222405),(138,9335137992516583030937),(140,12885696545),(141,34155475169369098644021280),(142,4362559541),(144,1026874047126208537),(145,1062975420302393508),(146,2072663),(148,9445881510652964200638),(150,572025878663118935),(151,1148557009174143191),(153,328801260268625925),(155,38053532909718814180409659388710822021),(156,9371617095063800545304),(161,4362584081),(168,106106496385048),(174,1842040971433844782),(175,4686036000755103023157),(186,125905692565556),(188,125905155432500),(189,94569074032693),(190,8412670170696606285877),(191,74357129229057803178680328),(199,56628540219439),(200,255033179546553311831286497284),(201,10847144912193243693092),(202,130300651741237),(204,1080989812234199057),(205,8389140497),(209,8892371100950303678637),(213,1139537709519003701),(220,56629077106735),(221,38388006967737495232921609),(224,4612194978517433450521),(233,38387564200831633959829549),(235,563003285775695937),(236,77379554463065167384551569),(237,797206957395509303),(238,584376917884791654870345613365),(240,9335178530960543686844),(251,9076883578784258318534),(257,42374274409554657715039705481042378904),(258,131957436235919),(259,65289853238766847614820412),(270,609133602644441458771784630297),(271,77380661380305078736838828),(272,16949137695868056549336502731744018436),(273,69823436044574059461533828),(277,132503634845841),(278,70125667467947571359662214),(280,1787976882969583634),(287,571992890830880815),(288,12282388532),(289,12550823988),(290,12013690932),(291,12214345781),(292,4686036006804833083445),(293,837769598262722613),(294,70126147137343280607600693),(300,12684927028),(301,12684795956),(302,8449626711987856973876),(303,103914923008052),(304,846774597487591476),(306,77380661434346623454306356),(313,309512213788597724866498904108),(314,76473450461726246140805320),(315,631425893449107672498221686967),(316,572017632728326199),(317,77077544396112542662516937),(319,59927410679853),(320,12282175540),(322,8302003219252859027591),(323,12886392885),(324,12215058485),(326,12886147125),(328,33539064520726),(329,60480052314159),(331,77077913330979720786182196),(332,2555860939762476901350322098241609),(333,954868682508107837),(334,50583239622709),(336,38388006963242141405921340),(338,8389304385),(339,117661972496408),(340,563017031214342189),(341,436896996301938705),(343,70126220505415531740192793),(355,4685909895568832258101),(359,122604070322238),(361,139100906020916),(362,106115557072948),(363,76472860093842898354847876),(364,959370085729984564),(365,110621361578704934185582662),(366,139103322185941),(367,138551351550005),(368,1148541614467752086),(369,53332421566486),(370,563009333223759925),(379,77077323008161510090875033),(381,1432213955031851062),(382,4648867771589467684908),(383,56631426072631),(384,8560262142083443753095),(385,571996308270952321763145040020),(387,1153060599606452277),(390,140200551833772),(391,14942191480071398768646),(392,105565935550637),(393,252565763055637105694443339782),(399,76473081517822177854128181),(404,563017027993190445),(405,11073986613),(407,26390829277189),(409,2292093044105448341195183530106886),(412,77681453772958617790742664),(416,563005483926495240),(419,69827377741871),(421,563000534983155748),(422,563012082607030340),(427,8389435445),(432,1013427027905290373),(436,2140070034721686568964),(445,69827377405997),(448,6612318096553315727870111797805062),(450,139103255052384),(454,572025877320769606),(457,1819524072808570905),(458,7121222419309793493125),(459,8560329705974398378119),(463,35187996393496),(468,609136625549358438073316745351),(472,3173168776439746789401),(473,9335160511064878801074),(475,74357239914028594380767382),(476,8302003219252859297939),(477,4787215711312250152694669764755508),(486,68726725025851),(487,224306412503116),(489,9445872508401713111253),(496,124801348304932),(497,68727664648261),(500,12886147127),(503,130300651741269),(504,125350500278325),(506,1013427028241260745),(508,9445746396066469249184),(509,16980295893),(510,139652204838999),(517,38387453479846891496267846),(519,968384434159108228),(520,572019280922140745),(529,631423777755140872551546732710),(530,9408852905719489896601),(539,563003284902903825),(541,53331213451281),(542,37480722248663321169739820),(545,831929559901807477600748306448),(546,33853465129440271045066768),(552,12215058497),(555,8892362080556103475253),(566,1819489987679658030),(574,1135023664530890776),(576,139652339761278),(577,40135395950599),(587,81923415285894),(593,70126147164364874680680500),(596,62126769537049),(597,33854018585804027250196524),(599,8523364153085175996551),(604,274853519207739438184538759212),(605,9076770979995400216723),(606,9445872508950931685428),(607,8892371100951109099721),(608,279253416419704836),(611,999917878962077846),(613,4990029900503500701056841691627666),(614,1013428127551529110),(626,4706034071859284243751928628248601),(627,623994622598536329341751165000),(631,13429734148748914237484),(632,77078356138427326098120900),(633,563012082607079492),(636,76170591758970140204089492),(637,56630687965263),(641,628947897159993720095716720790),(642,9408852906269715112083),(644,8117540287063797211188),(645,123708011634812),(650,9335025395928359600324),(658,9335115475618426691620),(664,9408924972111030042798),(674,9445881510652964102334),(684,105785658358789363949223996),(685,69826370846779),(693,270245116848054277),(694,8412688192242478899252),(696,55531042119757),(709,53330676531248),(710,27203708975713965023019052),(713,117651435364375),(722,77078356133924276428005582),(726,12953264180),(727,55531981676597),(730,1139528366354497600),(731,567488191759032366),(732,486444289657118765),(735,454914145604149284),(736,16980295764),(751,109960826658838),(752,35738289045529),(755,68726255394893),(757,963875881762865213),(770,4362510353),(773,7969952822025031721012),(777,77380661434359820211380431),(778,4612240023311276949550),(786,9408924972110761762992),(788,17593863954439),(799,69823436044572959950012569),(807,1035875747950419993),(809,1148555909729673388),(810,1085494519158907081),(811,1753173),(812,76775645059170552631640265),(815,4888650045273899197649841059971124),(824,1148550411634614491),(827,314474553079813667132507897902),(829,77078282337941882249027756),(833,55531847458841),(867,72846562295392469364818062),(868,9408695262138332397718),(871,633901772974222062693402550417),(874,302088200883787143912926838834),(875,30226466282644251840389124),(877,62129655382081),(884,8523427196324475748404),(885,74356280566225577106915463),(893,37782953708079374922121269),(894,9445881521099398504638),(900,314474553079719074496963362862),(902,68725852823612),(903,77380661308242536896733344),(904,436895898267099168),(909,1153061708313116862),(910,968391031027605556),(924,569519521387309359252769267859),(926,213856219611140),(927,53332018651161),(928,216055242866692),(929,218254735982601),(930,9076811512392852299977),(931,213858904293420),(932,222652312633348),(933,4685891865225860669488),(934,9445872500154771898583),(935,117661972824128),(936,21761550277852453192908804),(937,69521647243942284707405848),(938,9445881505696973373495),(939,572019281995743270),(940,4362444832),(941,77380144848943670346965168),(942,106113677860960),(943,508963387104223268),(945,3252503),(946,1139534415615606988),(947,1153060608666992819),(948,3350807),(949,2576017064973240560011974803505156),(950,572019281995890705),(951,1085497268072390852),(953,3252517),(954,1751935993403334700),(955,3350821),(956,139100905914420),(957,55531511914549),(958,3252519),(959,1139541013222342862),(960,1148557007965921332),(961,1013432526336352460),(962,216057927548972),(963,14646976032994075500562),(964,217707194990636),(965,69219305198682468769243342),(966,222105241501740),(967,224854020571180),(968,33852284393686771224117264),(969,9663881238),(970,772461571086615318675224158595885870416136884858881622020),(971,30239925592100),(972,216060075294796),(973,76472860093845647872565441),(974,117107988676660),(975,3187007),(976,77380587521266242058526880),(977,532369227666643998339620061236),(978,9408979023553701093565),(979,9445746393866841956377),(980,77380587593325485431103688),(982,819738705199775877),(983,3252549),(984,3318085),(985,76472749431401102286930054),(986,3187015),(988,3252551),(989,3318087),(991,222657145061452),(992,9408979020803646873652),(993,217709342736460),(994,224307217989731),(995,311995046039276079115412291660),(996,1148550411634647206),(997,30829748465705265861550086),(998,4095609582160590848076),(999,1040457422434017446),(1000,3318097),(1001,68010268698602297355346065),(1002,567522276753776686),(1003,138546988810332),(1004,3318111),(1005,55531042054197),(1006,9408884439714182652111),(1007,76473450452700903064961188),(1008,574473397090852730509162782773),(1009,7248584757),(1011,8389058613),(1013,9408839394920943370390),(1015,563012082606833717),(1017,9408852906269715611783),(1018,140202833862860),(1019,2555860941575939417743612761915436),(1021,8892371098750474723463),(1022,9335065928324669931654),(1023,2213848004917117108228),(1024,270245117787734022),(1025,8892362091552025682056),(1026,8892362091551219982469),(1029,1148557008301646014),(1032,77380661434343326463181007),(1033,7859258839083149664308),(1036,76473413590753348012212412),(1038,572019281996005431),(1040,1148550411634647175),(1042,68723033915437),(1054,1085494519158644788),(1066,15053106167432971141196),(1067,3800484196624749502471),(1068,9335137998564702724284),(1069,968374535534575763),(1070,999917878962077875),(1071,116560447070262),(1072,117661972742198),(1073,2069028635076703936651532179808262),(1074,279807093676060184251115978796),(1075,572013783632502857),(1076,139103254085719),(1104,8892402627247341117606),(1106,490947890895298597),(1124,140202699579596),(1132,463922444504809545),(1133,463924093772251215),(1134,1148540514956067020),(1135,574474001627545014367587459225),(1136,69827377741886),(1137,106113677393944),(1138,563009333223923780),(1139,140200686117036),(1140,69825297276990),(1141,4026982453),(1142,4686036006805437079607),(1143,56629546901526),(1144,56631627194406),(1145,69825297104947),(1146,772461571086615318675390454077179179581869514790206226436),(1147,70126220757660545743331415),(1148,47832447057945),(1149,572019281995808830),(1150,1153061708313116883),(1151,35737685065760),(1152,563012080190865461),(1153,572017630178107414),(1154,1139543212379906212),(1155,139103656788055),(1156,34088551882774),(1157,1153061709319864540),(1158,1112515566226948150),(1159,9408839395470833500310),(1160,69827377725500),(1161,7969952822025367224453),(1162,7969952822025367101492),(1163,4362510386),(1164,1783487582228316218),(1165,1153060609405583580),(1166,60480052568134),(1167,864791188107345973),(1168,684626314707345432),(1169,1148557009375043636),(1170,3542202753600629358668),(1171,563012083211083841),(1172,60480052314167),(1173,65289927291497307480203399),(1174,3542202751401538994252),(1175,77077323035185857238147225),(1176,1148557009375502524),(1177,977365238222061640),(1178,626465670073305037901212909728),(1179,314470321470442572765213671500),(1180,139103657705574),(1181,8449599694789079015577),(1182,69827377619015),(1183,122106193817057960648998944),(1184,69827377872990),(1185,3691421732),(1186,572017632124526614),(1187,9445872513898734166068),(1188,6510256196),(1189,8302025743299115589833),(1190,9371923354684687646792),(1191,69827377635407),(1192,69827377872958),(1193,1153061709319864508),(1194,1819489987813892140),(1195,28715308972093318854197292),(1196,9335137992517187469517),(1197,84023517686049007905202200),(1198,76473450461726245939486926),(1199,3172948079714691497988),(1200,30240126607365),(1201,633902378359595188228338614447),(1202,77380144799410671112683673),(1203,105007722922016),(1204,626473224678613065226743316512),(1205,10268180532),(1206,6174711827),(1207,56629546967087),(1208,3320765255823988736044),(1209,77078245457959033134047404),(1210,35737685041177),(1211,990910129816936500),(1212,97926681115942210632744964),(1213,55530236583941),(1214,77379554463064067738771616),(1215,9445872508950931939516),(1216,571992890495336480),(1217,463918595274473497),(1218,7895931627206777421888),(1219,56631627382820),(1220,77380587354569826074599492),(1221,8449622213886123122823),(1222,1148550411634647238),(1223,1139534415481462938),(1224,76473450434700799750308045),(1225,46733808074805),(1226,572019281996005438),(1227,71939388270291888180371598),(1228,77078097834465200302645448),(1229,572019281996038214),(1230,633902377437149884406499500192),(1231,8523395679932774555780),(1232,8523377658936121016392),(1233,68727664771125),(1234,69827377766453),(1235,6778486837),(1236,9076816019291618295955),(1237,4685968447311387877414),(1238,68727060865077),(1239,574469467639149514019320365081),(1240,69826370822199),(1241,571992890495352870),(1242,8560320698775009566884),(1243,9076816018191838306482),(1244,563012081533165641),(1245,201766424133708),(1246,33854018585810625662386222),(1247,4685936918815998222391),(1248,9445881522749001547998),(1249,109961364504585),(1250,98531513046213137300832328),(1251,2089338270595290063989420543066116),(1252,76171182117838041390874820),(1253,7084396491204568711220),(1254,68727664812097),(1255,68726725288021),(1256,563003286044237856),(1257,572010484829143110),(1258,9335097462319832735945),(1259,34088551882790),(1260,50583239729157),(1261,486444291267928132),(1262,26390829391879),(1263,38387564164811084083363872),(1264,55528894365734),(1265,69827377856604),(1266,9445746397715736666272),(1267,6510256210),(1268,8412616123095850721344),(1269,8855464076159572877366),(1270,508960090381426720),(1271,572019281995767863),(1272,9445818464106941382829),(1273,62126769553440),(1274,633901471333153050184327495884),(1275,140204578291884),(1276,4685909891719534927897),(1277,563017031214399533),(1278,9445746396066402181280),(1279,4686036006802416959543),(1280,83015275585544),(1281,4649079440771954163756),(1282,454914145604223049),(1283,8255144021),(1284,218254266122244),(1285,50583239565348),(1286,572024230469304367),(1287,8389304380),(1288,138001393885276),(1289,8855464086055177527368),(1290,8389091381),(1291,40136872591385),(1292,9408979012556504358964),(1293,68725651284021),(1294,38085258954455229361668140),(1295,10133700633),(1296,14295203927),(1297,508960089106333704),(1298,508960089106333721),(1299,8254881845),(1300,508960089106333764),(1301,495452588020785190),(1302,68726725247061),(1303,4612235519709502054408),(1304,1031448024424554697),(1305,68725651431484),(1306,563003285440069692),(1307,9194176537),(1308,572025879736918108),(1309,53332622934041),(1310,1139531116745236676),(1311,122602056810528),(1312,328793011515498503),(1313,9224227824150620070042),(1314,8449599694788474642484),(1315,4685972942113311342617),(1316,9408965501757622247476),(1317,30240126844950),(1318,8523395679382079217814),(1319,77077913376038258994585776),(1320,391851654649405462),(1321,8389361717),(1322,172884214058004658093551206795631516925996),(1323,9076770979996205498463),(1324,8389402677),(1325,69827377897573),(1326,563009333156831302),(1327,454903698095915033),(1328,70126220901798828529885329),(1329,9335065929424986906676),(1330,8560320690527530942517),(1331,999917329071923353),(1332,4649007398023202455628),(1333,138548129308704),(1334,125352715100269),(1335,9445746397715198877729),(1336,4169401060405856100425),(1337,1044961022799282285),(1338,972895731307806868),(1339,74357239914028594649202823),(1340,68723839205401),(1341,4645216557236566526727775776448646),(1342,574474001996506921287833665669),(1343,123325043930958643830816800),(1344,1013430326977044532),(1345,9408924972109419585729),(1346,40135395950617),(1347,67103352950395507508256823),(1348,572019281996005446),(1349,8389304402),(1350,968391031362986036),(1351,66498779337646440899985460),(1352,1008912425845964852),(1353,414377900197355526),(1354,8523409190731657134287),(1355,76171182117838041390915780),(1356,1040455223679312073),(1357,8560320698774203703348),(1358,972895730301067411),(1359,9408965501208202059959),(1360,109960826716185),(1361,60480052568102),(1362,2761029),(1363,68727664713788),(1364,1148541614467260563),(1365,38387490413869084560539692),(1366,572025879736737840),(1367,53330676473881),(1368,67627347927110),(1369,563017030879158349),(1370,77380587521266241387438240),(1371,7969952822025367265413),(1372,77380661380305078804144288),(1373,77380144799408473029337248),(1374,563017031214735420),(1375,609138438938087785241227165704),(1376,508946894630887441),(1377,222105711337504),(1378,77380144857966263838302384),(1379,609136625549358370994986082329),(1380,68726255427657),(1381,131400163344478),(1382,121504558719036),(1383,9076811516241478590614),(1384,4612104896077579534380),(1385,9445872513900143747260),(1386,684630166488514613),(1387,69827377356839),(1388,990910679572701236),(1389,4787215709498676955836387691798581),(1390,572025879736934494),(1391,77077913376038260404134094),(1392,631421964366411451708906930366),(1393,972894630654926900),(1394,15905955972),(1395,1085494519158989007),(1396,9408852906269715513494),(1397,43985364631577),(1398,8892371100950437871782),(1399,508967237542551617),(1400,495452589698654246),(1401,8892375604550803234868),(1402,9408852906269715611798),(1403,572019282331623472),(1404,574473397201542202147453567029),(1405,83572884037685),(1406,56631627399206),(1407,1139540462862303355),(1408,77378373754327766762922036),(1409,9408947495607329104049),(1410,562985691240636452),(1411,69823915677937673894011027),(1412,1076479072627450006),(1413,8855337958878606925848),(1414,1148557008301646037),(1415,2576078971043255406898245378867224),(1416,46733808017444),(1417,463910897484857369),(1418,3691192327),(1419,1135007166018068534),(1420,77380661402831873436532908),(1421,1135033556780195901),(1422,68723839180832),(1423,30226466255621554296102916),(1424,1130533264211607716),(1425,609131486839271778476485771289),(1426,38388006891177951707627582),(1427,633901773527669425848832401556),(1428,117108257235078),(1429,32946549349750620708782124),(1430,250093509938992619872183500836),(1431,77380144799408472895103136),(1432,633902378359595182179548192902),(1433,14647138180724011745284),(1434,9445818456958974992544),(1435,53332152868889),(1436,77380144799411771899838671),(1437,572025877454987272),(1438,105007051874326),(1439,8389042212),(1440,42540427933789595742189732397735125202),(1441,1787959290313637892),(1442,62124823093265),(1443,62128917159968),(1444,70126220870269782511984775),(1445,572025878931587117),(1446,56628540252182),(1447,68727060791341),(1448,3136320334185749331972),(1449,508960089106317320),(1450,508960090381459488),(1451,38083524775852071021019158),(1452,3394583758416938008601),(1453,3800290512154428325892),(1454,572025878663061551),(1455,4612122914325856264217),(1456,508960089911697440),(1457,106115355779217),(1458,1787959290313760772),(1459,572019281996062775),(1460,1148557009375428796),(1461,69825498669118),(1462,436896997912944648),(1463,46733271146501),(1464,436900846203641888),(1465,117108257234996),(1466,125901665280017),(1467,572024229395554336),(1468,1010196855121254340687550840876),(1469,77078097870489597529219142),(1470,60480052568119),(1471,3173083187703512612868),(1472,4648863265240792809516),(1473,65289669037080275546341511),(1474,2324537477657335635976),(1475,69825297129531),(1476,539807146797449369332682391687),(1477,972895727079120967),(1478,391851654649405465),(1479,62126769537056),(1480,9076811514592278274198),(1481,13422034969),(1482,1148541614736023735),(1483,62129319985199),(1484,4899151889),(1485,37480722248671019093557292),(1486,59929558425677),(1487,68726255132717),(1488,68725986951193),(1489,98417364869254),(1490,69825498669088),(1491,1071983720276877513),(1492,77077913376038260135559344),(1493,68726724984883),(1494,34088551653395),(1495,563003285440143392),(1496,53332421550148),(1497,69827176046639),(1498,572010485097603104),(1499,4685720721841340063769),(1500,4630904837),(1501,1002753496857436026571774377988),(1502,9445881522749269713084),(1503,105559626096665),(1504,106115690905654),(1505,14831755346),(1506,1148536116775346377),(1507,138553499295951),(1508,572025879736991852),(1509,55528558632965),(1510,3320805789321354543129),(1511,990910129817329812),(1512,38386973846481628467568700),(1513,8449622214436684669076),(1514,454910296977907737),(1515,8302025743299115557047),(1516,9408979023552426025150),(1517,1013428127954182246),(1518,175375997321260),(1519,572025876515348512),(1520,1148549312122929356),(1521,40134322102294),(1522,4899209241),(1523,633893310382759229058416877628),(1524,4648867771589669011500),(1525,1040449725718405270),(1526,68725651234869),(1527,8389361723),(1528,9408965508355497582782),(1529,5192925804921273141655915116216513),(1530,8523368657785120546951),(1531,1148557009039663292),(1532,103908211408928),(1533,8302003224201064423526),(1534,4990007617582904262690735348285575),(1535,68727060693037),(1536,77078356160951921304854741),(1537,33853243727977340482420752),(1538,2147688465),(1539,563017030409134125),(1540,16911884341),(1541,981902929958609095),(1542,1139543212245393585),(1543,563009333827764284),(1544,2576143337577404545406726624821264),(1545,1040453574143418569),(1546,4649011904371877355596),(1547,563017030140936269),(1548,1085494519158907076),(1549,25390246441303524050518020),(1550,9076798001594171465878),(1551,336236367558508343276317955722219172708405),(1552,9408979020804720935127),(1553,103910358917182),(1554,56631425687559),(1555,2147688453),(1556,9408979020803647135934),(1557,1787969185918369801),(1558,9076798001594171441305),(1559,572013782223036471),(1560,118209782145156),(1561,1157494381789184064),(1562,596755109204251894249313345688),(1563,557139516531559257236072210527),(1564,68725651152941),(1565,6778445877),(1566,68726255427661),(1567,68725651284027),(1568,1837521980522930254),(1569,56631627382837),(1570,9408974517205159870566),(1571,59380540940324),(1572,8191327264458147291289),(1573,68010120926460533521105029),(1574,463924644199129120),(1575,11953868506667541897220),(1576,105007051849766),(1577,74357129228998971589320742),(1578,59380540940356),(1579,633902378027517761154866208951),(1580,76776087272057784576548932),(1581,77077913371533560258347208),(1582,9408924972110560370878),(1583,9335137999114659471492),(1584,1139534415213011077),(1585,9408924972110828986569),(1586,9408924967160811806892),(1587,8523395679382884892825),(1588,1135039062794362948),(1589,30238717452295),(1590,972895723387936791),(1592,50583239319571),(1593,631425591586592153365460287678),(1594,9408965510005369061569),(1595,21104030036376312445122396702735024172),(1596,72846562326921515114274992),(1597,563003286044188704),(1598,68725651497020),(1599,77078097884011393944461478),(1600,222105711362097),(1601,571992890025566240),(1604,77077913371529712034717846),(1605,4990027426739226818096376073879702),(1606,9408947493957323702462),(1607,7969961829224622252167),(1608,572024230267854903),(1609,633902378470248625024578281678),(1611,50583642480708),(1612,9408924967162288283820),(1613,508960090381541455),(1615,34088820334614),(1616,56631627472951),(1618,508960090381426753),(1619,9445872508951535780027),(1620,549493036447866899),(1621,609133602681357536392912240786),(1622,463924641380319239),(1623,68725987065921),(1624,1824027674583752780),(1625,1783495277937418316),(1626,33551455035462749084246022),(1627,69823350824992),(1628,631424986976031819071848169606),(1629,9076798001593969721415),(1630,9076798001593969074199),(1632,40135865606151),(1633,3394583758416736870425),(1635,72846304000439192561197189),(1636,574473094970082798742581878982),(1637,77078356178959722744570049),(1638,77380661402831324217852123),(1639,12281446452),(1641,9371909829592087273534),(1642,9408979014206107541697),(1643,8523395679932774531204),(1644,77078319244940828349309135),(1645,77380661420849022000152751),(1646,1148557009375371469),(1647,122610378350624),(1648,436892599463739424),(1649,563005485335814217),(1650,74357129233564145680179283),(1651,508960088569397273),(1652,2535578526833688868117143246774316),(1653,110511187443849),(1654,2089231806845254059076751080964100),(1655,139653010940109),(1656,1148557009375387855),(1657,98531217821736868141146180),(1658,1148538315999994054),(1659,572010485164662857),(1660,563017030878896181),(1661,1076486768202145926),(1662,33853944789819433645621292),(1663,4888645092304779248445423617441966),(1664,8523368657784918974599),(1665,53332622876737),(1666,8523395679932775022742),(1667,1013431426824708302),(1668,1035950524204638342),(1669,905307647540011140),(1670,72846082639509208333557920),(1671,9335178533710866424028),(1672,77380661434348274332541088),(1674,9445881522749001416924),(1675,55531511914569),(1676,1148550411634352305),(1677,454910296508121096),(1679,77380661434348274131214496),(1680,2576145821316349601982743079600132),(1681,9408979023553499766974),(1682,508960090515644448),(1683,4990042280206309504225034221305990),(1684,508963389319012425),(1685,122602056753184),(1686,495452590638030895),(1687,572019281995890753),(1689,8523364153085176357047),(1692,508960090515800137),(1694,9076770979996407218326),(1695,563012080190791725),(1696,14646962521644095184919),(1697,1842020078028251140),(1698,232759931426677612220204130308),(1699,9445881510652762874046),(1700,1031445275377049801),(1701,8449622216635707965641),(1703,4612194978517903646793),(1705,76473450412175104293765260),(1706,563000535318634528),(1709,6376087637),(1710,391858252256043033),(1711,9224480049372071608498),(1712,990910679573217413),(1713,76472860098354195905847430),(1714,6509764630),(1716,9445881516150320775343),(1717,77380661402831324217827543),(1718,77380144799411771899830473),(1720,9076883578784056991945),(1721,9408884439714182586569),(1722,9445881521099398504670),(1723,8302025743298712903840),(1724,110016382146551106977308716),(1725,623962887852995544361357443144),(1727,9445881516150522241214),(1728,4362526773),(1729,572013781216305177),(1731,139104327958615),(1732,8449581680390569533588),(1733,33853944789817235360546820),(1734,33853944663714794848952324),(1735,9076770979996205965462),(1736,4685909894469454929945),(1737,972894631594926228),(1738,9408879927867479834831),(1739,70125667467950870096281735),(1740,572025878461554743),(1741,436901396831920160),(1742,9076798002144061571207),(1743,1080994217999245484),(1744,8191327264457945718919),(1745,68723839262773),(1746,69827377856565),(1748,9335137999112780685444),(1749,4686035998007800373303),(1750,1139528917520589001),(1751,70126220505415531538866201),(1753,70126220906298579530875015),(1755,1130525566757953671),(1757,35738289143833),(1758,68723839320089),(1760,572025879736934462),(1765,1031441426146336915),(1767,571992890830938160),(1775,563017031214440493),(1776,571992890495377430),(1780,62129789599809),(1781,562985691106394148),(1782,1040449724912705683),(1783,8892362086054467592393),(1787,4990042282019735149658621567631494),(1789,12684025909),(1790,9076798003793396162710),(1791,15301271605),(1794,9335137994716412084412),(1795,7932955736241568268438),(1796,1148557009375502556),(1803,123705863905296),(1804,586853704731496090487578239174),(1805,423386197419933718),(1808,591805464962424588981524570308),(1810,589329584920792348176835461254),(1811,508963388110798895),(1812,30829600810672487313489924),(1813,38386715538020300621275180),(1815,83569393803297),(1817,123709689569481),(1818,423386197889835033),(1820,563017029805056045),(1822,9408852905718818726041),(1825,215419098289421144135032782852),(1826,563000534513369133),(1827,391858251249369095),(1828,508942495712141344),(1829,72846304000435343800713412),(1830,72846562344937562689806512),(1831,4362280982),(1836,1031442526463664276),(1837,1148557009375518910),(1839,33852284393686771089858576),(1840,9335178463332792803345),(1842,4686022496006085025847),(1845,9261373532570748764310),(1846,631423777755100336306609701014),(1847,1004372544080191591),(1848,9076798001593970114583),(1849,1677860872),(1851,8449599694789079015572),(1853,1153060607592538165),(1854,6510157849),(1855,9445746396616225054880),(1858,563003285440004149),(1860,9335137996365679403184),(1861,77380144799411771630887057),(1862,1139534415213011092),(1863,9445881518899099844731),(1864,56627264954375),(1865,9408979023553500029150),(1867,1153060606586691772),(1868,9663938585),(1869,47833453633555),(1870,463918595274121235),(1871,33539064520742),(1875,544757998046121431976292982854),(1876,47832447000584),(1880,139103322218702),(1883,9408924968811555397777),(1884,6644531285),(1886,574473998380395573308752715798),(1887,30226134187202777844858884),(1888,4649011904371877331020),(1890,47832447107091),(1891,563017029335531597),(1893,10773348927598967717892),(1894,423386197419933721),(1895,53332488618001),(1896,139652338819167),(1897,1080917243191697440),(1898,9445696852070775922783),(1899,9664471073),(1903,309519165997522238921828179974),(1904,9408852905719624155286),(1905,572019281391935567),(1906,1139534415213011140),(1908,84023517582450822507331602),(1909,999917878961578119),(1913,38386900045993434027507756),(1914,4027015221),(1915,123709689569425),(1917,1022438075987951764),(1919,1008928926910300366),(1921,1144037465621504206),(1922,5152341173534926836468239774138518),(1924,8892402627796626940069),(1926,508967237542551600),(1928,436896997912944708),(1929,495452587550883862),(1930,60480052191254),(1932,77380587570810235804811452),(1933,6778429490),(1938,572024230469533775),(1939,55531042127945),(1943,8389304373),(1944,9408965508355497320620),(1945,27203967239142594794635270),(1947,990909029500002437),(1950,68725986992210),(1951,572025878663061566),(1953,55528894365704),(1954,9076870068535266394247),(1955,47833655205913),(1957,463926292795433015),(1958,56629010030645),(1959,56628540211208),(1961,29017540449518823783596048),(1962,37783101318059662709833774),(1963,1139532216055480524),(1966,70126220505421030774726681),(1967,4827785482278566801817606686490711),(1968,3210048751038498021398),(1972,70126220505421030774784055),(1973,51682885427219),(1974,1148557008704118973),(1978,572024230469156911),(1981,1085493418036633764),(1982,572013783363887159),(1984,55531914371117),(1986,3800267998004917886980),(1987,25993934493259411985842180),(1990,436884902143983641),(1991,68726725238869),(1992,1004372540053184550),(1993,56629010030614),(1994,40135395934233),(1995,34156250045217882449068076),(1996,563003285440045109),(1998,563012082741321781),(1999,69827377856572),(2000,162179173105668),(2003,4990022473165680938092800233775129),(2006,76473450434700800018735264),(2009,563005485268770889),(2010,2576009637332894140233840362307588),(2011,68723436593188),(2012,572024229798355023),(2013,30226244885681618611650564),(2015,68725584339012),(2018,55531914567685),(2020,436891499951816712),(2021,69826370871355),(2023,4686036006805369921598),(2024,4899151894),(2026,43985364615193),(2027,34637837885448),(2029,62126769553468),(2030,105010944286780),(2031,68726725271643),(2033,68726724976693),(2034,1157557610485874752),(2036,27203708975711765798461486),(2037,563012080190865453),(2038,508967236401504301),(2039,68725987065881),(2042,88859811120689798562496517),(2043,105007723020320),(2044,563017031214809165),(2045,52232104517700),(2046,1819524072808636460),(2047,572024227247915055),(2048,62129655373895),(2049,67627347927078),(2053,56631426015279),(2054,292768064666525749),(2056,508950742452011053),(2057,53330676531217),(2058,53332018733109),(2059,69822679785519),(2061,1148557008100139191),(2062,5838675975),(2064,62128782958640),(2065,572019282331172911),(2066,2361467000100808409132),(2068,463918595274367001),(2071,123616465476733266517180420),(2072,4362510381),(2076,572025877991931983),(2079,1157564208629153856),(2080,62128782958639),(2081,14905478154053499658272),(2083,68726724984891),(2085,15089896049145634947078),(2086,76473450434699700238286993),(2090,4095641094161963606038),(2093,3557171245),(2094,4362510372),(2095,6778527797),(2096,79171347529808),(2097,51130847756321),(2099,59926403907592),(2109,13429788191944442880044),(2110,9335137994714801275044),(2111,30226281806193013062418436),(2112,3691421701),(2113,33249260510066138744504324),(2114,563000536124137532),(2115,62129655373872),(2116,68726725247027),(2123,434221),(2124,46733808082977),(2125,633902378470176563582182523068),(2131,1112516666678870180),(2132,37782363340203724858834988),(2133,4648867771589668995111),(2137,8560226109437797523465),(2139,1085491219885859022),(2140,132506252427473),(2144,53331481927712),(2145,6509764625),(2148,32988905979910),(2154,463922444504735799),(2155,204817),(2158,100061396803607),(2159,10804731926),(2160,5704925261),(2164,1139543212782469326),(2167,53330676514864),(2169,594274090083926924079702048904),(2170,4362280977),(2171,19647295310230786880356356),(2178,1153061699789250623),(2180,508960089106333703),(2182,9408884439714383716527),(2185,40134322102289),(2188,1139540463332327612),(2190,314470926228392185669124931588),(2191,508967235126427693),(2192,252566971723193293893406220327),(2194,3557179397),(2199,572019281995808823),(2202,553978492522766369),(2204,74357830277398995616235721),(2208,9408979023553701355741),(2211,3557064723),(2213,47830903496711),(2215,139101174472756),(2220,139103053717710),(2221,1148557008704340161),(2223,70126147164368727669645445),(2224,1736791),(2225,1040457422299799716),(2227,14905541230836763295776),(2228,222105711386670),(2229,222105442885678),(2230,119860794851527),(2232,1031444175731146949),(2238,69825095983126),(2255,4899479577),(2264,77379554481078466382405785),(2273,10201341985),(2274,12952436760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3164637cadd10a1 0x1bd419e884f1096 0x49c0df829f1b3e 0x213c6378852824f) (w 0x7ec048815b05ae 0x35dc4cb865b037a 0x49c28683d71c66 0x130c0218049186a)) (q (w 0x358424e800f050a 0x135c265869b0d66 0x173c5eb8d4908ee 0x24661b894b17b6) (w 0xf5c2ae8c1f1bf9 0x3456c80b9099a 0x246048894b09ae 0xa12093ca77001d))) (q (q (w 0x3cdc066800f01f6 0x135c24f80911296 0xadc0c8409188ee 0x9540b7817111d6) (w 0x3364258851046a 0x3360668a5310f5 0xb640b089871095 0xa2c399859d0662)) (q (w 0x3dc250833d019a 0x111c2b0847701be 0x135c28780af0772 0xf5c26680b91cb2) (w 0x24429d85390a66 0xf5c26b8a95109a 0x11dc04885390a66 0x231451c88cc819b)))) (q (q (q (w 0x213a0adc8cf11a2 0x2144425833d069a 0x2e472c84a1019a 0x11dc26b83d7099a) (w 0x14e4299853b0a1e 0x3bac24b40cd8122 0xd646c4816f877e 0x126c0b7417188ee)) (q (w 0xcf40b88c6882df 0x5bc0ad84770942 0x2f142b08a9502e2 0x135c1eb8e331816) (w 0x14cc29d850f08ee 0x56e06680910a72 0x37bc41f8b7d1095 0x11dc3a286bb02b6))) (q (q (w 0x244c007417197f6 0x5be1c1847702de 0x18bc36380490205 0x158426680cd02e2) (w 0x1d1435d815b0706 0x36840b7404988ee 0x24426b85610092 0xf5c0ad845f019a)) (q (w 0x12604885330a72 0x24629a853d1815 0x24da066c2171301 0x24444a888e10a36) (w 0x56c297891082b7 0x3af425a415b858a 0x291c789416f9c36 0x1bfc0b741718316))))) (q (q (q (q (w 0xbfa0b7c0e91b5e 0xd2a0c8c2690d2a 0x159c38a41bf8596 0x3b920fdc6b30da2) (w 0x12442c8c611b52 0x20fc0138840850b 0xbd44288849053f 0x2e448b842d985e2)) (q (w 0x11dc2688ee51b1e 0xee60118120869b 0x3a24bc659174d 0x3ccc0994397872e) (w 0x11c4216843316a2 0x158c4ce413388de 0x28b45ce8ce88937 0x9b4656895e8943))) (q (q (w 0x642261c69708e2 0x58c83341918316 0x10941f5892e8997 0x17d42e2450d8ac6) (w 0x2c3a30cc3550c32 0x196e244848f07ca 0x25c238ac3e70c21 0x15c0d9485996ee)) (q (w 0x24be34984c29227 0x24de0f881f313ad 0x18aa4a5c20d0ce6 0x5d42e546ed8dda) (w 0xf411e80f09303 0x62c0c889b304de 0xbbc3c484ab0ec6 0x3f8c0b587148ec7)))) (q (q (q (w 0x44ba0dbc1b71f6e 0x1eec1ff88b306fa 0x5848b5915922c6 0x95447588b70066) (w 0x24ec55b87e7001e 0x13846e5839d046a 0x1ee421489188e2b 0xdb401e837d077e)) (q (w 0x26c42ee8a4b0aa2 0xe74318818b103a 0xf1c1f589a0807b 0x22cc2f8824d0786) (w 0x1c5423c8ceb007a 0x372c1ac839d202e 0xce4143403d89c2 0xc2083c1070673))) (q (q (w 0xc60bb85cb03c6 0x41e5988f31020d 0x1afc7db8e3914a9 0x21dc43d84b70c62) (w 0x11dc235894310e2 0x47c0ab854283c7 0x58442981e301be 0x143c23c862b0b96)) (q (w 0x22e20f1c6a90062 0x6c1c28871007a 0xdb442781e30ffa 0x1a7c3528477020e) (w 0x3c03686a90062 0x107420d83871652 0x17d42f883d1077e 0x372c67584e1078e)))))) (q (q (q (q (q (w 0x266a01ec28706b2 0x9446bd88cf0d2a 0x18ac2e581610696 0x12142d5801b13a6) (w 0xf7c0e9843c83c7 0x3f2c34a8af705e2 0x8647ed89111bd2 0x22d444186310bae)) (q (w 0x74e2d581e31166 0x22320f1c2bd1105 0x58415e84b7837e 0x78c00d862b0b96) (w 0xe74429850f03a6 0xf441b685f508d6 0x1aa4018810700da 0xe1c20d8b29001e))) (q (q (w 0xefc1e385f1083a 0x11dc6e58ceb06b2 0xa0c270869f0d4a 0x1bb4130403d807a) (w 0xc401e817901de 0xe1c594800f00da 0xefc35486ad07a2 0x33ac27083c70bea)) (q (w 0x2e3a018c3591b96 0x1efa01ec75f162e 0x2b0c162854d0e1a 0x22d443c88bf0b02) (w 0xf458d8b8e81df 0x19a40d6403d81de 0x21ac0c589290b0a 0xf444488851116)))) (q (q (q (w 0x172c09d85ad02c2 0x14fc1fb811f10a2 0x29145b980d30a1e 0xdb42fa86a90502) (w 0x13c23c83d707b2 0x17c423b80310736 0x13841ac83bf078e 0x21ca01ecdcb19d6)) (q (w 0x18c454489291daa 0xcb477f871b10a6 0x47c23b8339050e 0x12da077c4e1092a) (w 0x6fc46741078506 0x143c427810701de 0x3fdc13e40ef82c2 0x3bc18a82bd050e))) (q (q (w 0x4ec0bd81bd0cba 0x14e41fb811f0b96 0x1ab434f84950a7e 0x14409b836d0bea) (w 0x17c423b839b009e 0x13841ac83bf078e 0xc41eb803d19d6 0x3be3548dcb08f2)) (q (w 0xc8c76b80ff1181 0x15cc39a89e5057a 0x45c173830d21e6 0xc541cd804f04fa) (w 0x21ea083c315050e 0x45e47582531756 0x390a08fc2cb10f5 0x64415a8ec512de))))) (q (q (q (q (w 0x5a445b88cf0316 0x11dc08f89430fce 0x6fe1418840826f 0x41c0df8137022d) (w 0x7742ff86270c46 0xf407a80ef00da 0xc41eb839b00a2 0xefc2fa85f106da)) (q (w 0x1a7c2708359078e 0x11dc23c86a90d5a 0x150a018cdcb19d6 0xc4719803d87d6) (w 0x1a545cb405188f2 0x1b684b82531002 0x3be45e88bf0596 0x3ba07ac20d1c4d))) (q (q (w 0xcc083c85114b2 0x93400785f50be2 0xc471980511e6e 0x45b2028cdcb08f2) (w 0x45e35483c313aa 0x45641f68adb03c1 0x4de23c86a507ae 0x19cc392863110a5)) (q (w 0x51410d88ff1106 0x24e41c288b5102a 0x20520a2c4770036 0x6c49c88b50eda) (w 0x1a7c0a289c110a6 0x1bc40a414588ee 0x512037c01b116a 0x4dc20b844b082a)))) (q (q (q (w 0x14408b85f50be2 0x10a467584e106b2 0x372c23c80311c66 0x211c00d803c80a3) (w 0xc47198051148a 0x22e2018c47908ee 0x78c3398bf70c62 0x17fc036821b055a)) (q (w 0x24e403788b5102a 0xfac2348bc70036 0x10fc76740518852 0x1b652c88d3103e) (w 0x456403680ef1181 0x143c02883bf070e 0x38cc5c440518066 0x24ec1ac8a310a72))) (q (q (w 0x2adc6e5800f00e6 0x2e0a036c4e10062 0x4564083406f8896 0xcc270805100de) (w 0x17c46d9405180e6 0x456427e803c81df 0xe2c49584c7077e 0x14403984e101f6)) (q (w 0x1b403980ef0c16 0x138455b8dcb001e 0x1461ac80311276 0x1612036cd0b078d) (w 0x294c27340ef9dae 0x1cc1eb853701de 0x143c242839d0b56 0x118c49d83eb0852))))))) (q (q (q (q (q (q (w 0x2adc2fa806d0892 0xc430580511b96 0x2adc007835909c2 0xc66e584e10062) (w 0x20e2028ca59116d 0x20c2036c81f1ce6 0x1612039c8171ce6 0x296403641079242)) (q (w 0x14dc03980550062 0x117c231844907ae 0xf0c1de805507d6 0x1b62fa803106b2) (w 0x1ae44a18a5910f5 0x13fc6c48ba31abe 0x19540b0854308f2 0x6c5e3839b22c6))) (q (q (w 0x1ce2ba806d094e 0x37bc1ac8dad0a29 0x4de0a089ae822f 0xd6452c81171072) (w 0x51628785f50062 0x1cc0a28137105d 0x143c2fa803106b2 0x4de29d838480e7)) (q (w 0x2f1c1cd832b22c5 0x1cc09b806d1182 0x840ef817a826f 0xd6434e90a70b8a) (w 0x44e20a2c8030bea 0x3c240bd41d38b4e 0x1674050868883bb 0x19fc2c880a88143)))) (q (q (q (w 0x1734572807d0142 0x3884684803103ba 0x107c1ac85f508be 0x14e40a281d30736) (w 0x1b409b88031462 0x7c3f08d8880db 0x200c03680a186b2 0x1712036c5f5026e)) (q (w 0x243c34e88c3032a 0x12423b8359183a 0x13f422b85428153 0x17d40508ad50152) (w 0xc408b88c11cb2 0x286039806d0092 0x2a672c80b90151 0x19f40fd8da51185))) (q (q (w 0xac2e685ff0cf2 0xf427e80a9001e 0x45c46080a1078e 0x1cc0368e590092) (w 0xe6a036c5f506b2 0x2be2039c3d10caa 0xc4036800915f6 0x457c06b406d8bea)) (q (w 0x127425286a908f6 0x17d4018835900da 0x17d41ac8a6480db 0xf5c2248d968143) (w 0x1b4571800e8153 0x1154180411786b2 0x1aa448a40a98152 0x2a408b41379536))))) (q (q (q (q (w 0x17d4036813706b2 0x41e08388308153 0x3bc08bd0d7102d 0x28c40188429020e) (w 0x3c18084630a1e 0x127457185f5026e 0x2a423c835900da 0x43742c9887080db)) (q (w 0x50401889208153 0x3a6441140ef88c6 0x2124018846301de 0x2122077c06d09ba) (w 0x9f2083c06d09ba 0x10e1e080450086 0x1732022c04f0dd5 0x26f2027c61b02ea))) (q (q (w 0x27e44a2893d0baa 0xbd429185131d9a 0x3a42a78f3f13c6 0x51629389e2826f) (w 0x41c03684d3116e 0x208a0cac6170bfe 0x17fc3318031026e 0x233a09bc107032a)) (q (w 0x3b344fc89450baa 0x4dc41c80e91eba 0xc430b81950a9e 0x20e209bc1070bea) (w 0x42cc2ed4195825a 0x22cc0e9c18b035e 0x5c6074817083bf 0xb8c4a281891969)))) (q (q (q (w 0x1afc70d8c1713f2 0x3a42a78171119e 0x153c0ca801b073a 0x16840b081df0036) (w 0x4dc2e2876f0b9a 0x134c2fa803106b2 0x4de08380ef00da 0x17d41ac81d31099)) (q (w 0x2acc467419581de 0x9b417185d310c6 0x1a3434a80e91aba 0x3a7c7f441d38d26) (w 0x1b840d685230a26 0x62c46d87970dbe 0x17fc0e988351072 0x1a4c2d08e470b8a))) (q (q (w 0xe740ca86950d1a 0xc408385f506b2 0xf343c241958036 0x190439487f11052) (w 0x8240c781c70d12 0x18bc1e080550362 0xbfc2ec836d06f2 0x20ec41a88390316)) (q (w 0x15e427241d38cc6 0x9b434b90891aba 0x21320efc0e91d9a 0x21442ff81df0316) (w 0x17342d085ff03a6 0xd640ca8161136a 0x41c07785f50062 0x1aba0cac01b026e)))))) (q (q (q (q (q (w 0x37ac35e84fd052e 0x422436f882907ae 0x7f42878a4f03be 0x1ec53d818103ea) (w 0x263429886b10f92 0x214c2ff8d731042 0x1dbc0d1885102c2 0x6542d391630caa)) (q (w 0x41c07785f506b2 0x6c0188263026e 0x1a042108f56826f 0x337427887211c12) (w 0x6562fa83590c2e 0x211a0e9c69d1919 0x4de03684d3026e 0x31944b982df1485))) (q (q (w 0xc3436884fd0a02 0x78e06f8d6483bf 0x7d635e86df10a1 0x93645b8d911119) (w 0x1c5c16fc7291081 0xc340ef83d70c96 0x278c17288530d46 0x186c41f88510a1e)) (q (w 0x41f44da85cd0bfe 0x17d41ac90a71ef6 0xcdc39b4301826e 0x1f5a195c6850d02) (w 0xf0420e832b0bfe 0x17d41ac817b0042 0xc04429850f01de 0x357a195c06d09ba)))) (q (q (q (w 0x14447b86b904e2 0xcac1eb839b09fe 0x1cc248810710a6 0x17d41ac80210782) (w 0x2403684d301de 0xa32138c30102f6 0x77c1eb841b18ca 0x841e0807304e2)) (q (w 0x17d41ac817b0012 0x1b401880ef09a6 0x1ca414640738602 0x77c5e3866083bf) (w 0x186c0ea8f090d16 0x17d403981bd0346 0x1b401880ef09ba 0x41742da40738602))) (q (q (w 0xe7403981950102 0x1b42698663090a 0x20fc180816101de 0x153c51d4073826e) (w 0xc4438882710fa 0x143c09b810709a6 0x3b444a041a380da 0x278c2ff86810c5e)) (q (w 0x93441c42718a1e 0x1cdc429850f04e2 0xc40d1808907f6 0x41c07784dd09a6) (w 0x68e2fa807300da 0x124428781f51491 0x68c0ca807300da 0x21420fac5ff01de))))) (q (q (q (q (w 0x16ec4e582ad0dca 0x65424c808903ea 0x143c03981a301de 0x7d62ff803100da) (w 0x143c37282c51081 0x152427287f6849b 0x16046aa8c4d07be 0x208c4268e2f0b0a)) (q (w 0x210428785a10df2 0x17144288663049a 0xd642fa884703ea 0x22401884d30046) (w 0x68c0ca810700e6 0x4dc41f806d01de 0x4de09b883e80e7 0x656684864b03a5))) (q (q (w 0x17340ea81df0d15 0x17d401883590c36 0x11402141a381de 0x1aac0bd89b48087) (w 0x3bc2fa83590086 0x4dc0d1830d0d6a 0x77e0d1817a83ab 0x336a0cac1950735)) (q (w 0x9f414681a10e52 0x77c4da86a30d56 0x17d401881d5020a 0xc3435a806d09a6) (w 0xf02082c1370346 0xac00f89b5032a 0x17d41ac81050012 0xc34077806d09a6)))) (q (q (q (w 0x3ca00fc1370346 0x17d40d1801f0b4e 0x7e0368493026e 0xd642e2861b02f5) (w 0x3ce2fa89b50056 0x134c083852500a1 0x16ec039816100da 0x18bc0ee405181e6)) (q (w 0x1a44028854f0e02 0x58407785f504aa 0x41c00f88530056 0xae52c8850803f) (w 0x41c1ac801f20fa 0x25c149878e803f 0x144c29182c9079e 0x22cc7f189e31f3e))) (q (q (w 0x3cc442989d3116e 0xf041b68d09083a 0xffc6b880090042 0x2842ff86170c36) (w 0x1a7c352846b00f6 0x39dc4da85c50c32 0x17d41ac801f1df6 0x41c077806d09a6)) (q (w 0x207a00fc13700e6 0x254441c888d21ea 0x1c402084270c5e 0xc341e0885301b6) (w 0x3c021838705ce 0x1a7c23d807b0c2e 0x39dc2e286191536 0x3bc26e80311df6)))))))) (q (q (q (q (q (q (q (w 0xd642fa804f00e6 0x4dc00f82410112 0x4462010c06d09a6 0x185c83e85c504be) (w 0x7c03985f506b2 0x334c42940418042 0x512028c2e7061a 0x1ad42e288530bfe)) (q (w 0x10c3ce40738d3a 0x13c077805100e6 0x134c12083590bea 0x4dc00f81070042) (w 0x7e020885100da 0x3a010c07100dd 0x10672c8a8d019e 0x1b9437186651561))) (q (q (w 0x13e2a789448087 0x1460d38f8504a9 0xc8a036c54f0259 0x1c9c6bf406f927e) (w 0x72c5ef885880e3 0x3ffc19385230a26 0xafc4888cf9029a 0x152c4e840738d7e)) (q (w 0x25e49b870280f7 0x16140eb8403195d 0x28629386e30d82 0x19ba06dce330b29) (w 0xaec10a8251039e 0x25c48548c7c81df 0x2b7a079cf9f0c12 0x10b433641058bde)))) (q (q (q (w 0x4b626c8c48820f 0x171c19e81611621 0xc3c1c941378b8a 0x13643e94145827e) (w 0x1a343db89c482f7 0x6562ad87030f0a 0x68e5d981e92005 0x72e2018fed2041)) (q (w 0x24220e7c72d1ad9 0x256a0eac9d70076 0x1e643b0873f1c56 0x1bec51a41d788de) (w 0x77628f82bf05ca 0x346a0efc1d10b71 0x36a0f4c3af0802 0x135c2b187230176))) (q (q (w 0x36e22d817a8177 0x1b341f6916d099d 0x1bdc2cd869b0d4a 0x1a5c244850f128e) (w 0x1cc4137826901be 0x5ee8a78027104e 0x2f820fac53d12fd 0x2ec09782030a7a)) (q (w 0x135c3d040bb8092 0x33c44c883d6842b 0x117c4298563049b 0x94639884d70e9a) (w 0x1d3412880bb10a5 0x424398826309ae 0x97e092884684a3 0x55c688425184a2))))) (q (q (q (q (w 0x9c6398882d09c6 0x6c41789851a3d 0xc542ba865704e2 0x117c12642718e62) (w 0x135c2b1874d0176 0x2ee138873101f2 0x46c408a83d307ad 0x22b408ac53b0062)) (q (w 0x55c45c8ab5000e 0x2ec41d894d01f2 0x1cc42ba826304a2 0x2ad408a40bb873a) (w 0x32439884e302ae 0x20bc00d82a6822b 0x2444bf4115822a 0x24626b874d1816))) (q (q (w 0x1a6c35285890989 0x852126c6f10dee 0x1cc42ba811511c6 0xe2451b83be822b) (w 0x4ec1f98453022a 0x85639884d7156a 0x32e06582d10255 0x114c02485f71c31)) (q (w 0x188c10a861d09ae 0x2ec544884c8257 0x16542a3861d109e 0x1cc422984d70a7a) (w 0x2ee095836d042a 0xdac006807d077d 0xe0c39881d905ae 0x12426b879b088e)))) (q (q (q (w 0x2e00587ac8257 0x1f41df85bd0789 0x2c16b812b001a 0xe0c22384cd03b2) (w 0x1cc413180bb0f36 0x3626b81150212 0x1f615688eb229d 0x1cc41c180a3049a)) (q (w 0x1bda051c00d09ae 0x28c3cd853d00fa 0x324006c731001a 0x1f400683fa80fb) (w 0x1f605490de801b 0x2a408640a384c6 0x39fc09d82630ac2 0x131a05dc7310a76))) (q (q (w 0x28c630811595aa 0x46c405d85950826 0x28e398853b1cfe 0x28c24f847700f9) (w 0x1cc429d82631cfe 0x104c08a407d85ba 0x11dc2688595093e 0x6c417856118c2)) (q (w 0x1cc429d91b100fa 0x1f407c80c880fb 0x13dc2ab40a39046 0x211205dc7030e0e) (w 0x1a94738407d80fa 0x19c379810f0d36 0x104c1298809055a 0x19e2b0859b089e)))))) (q (q (q (q (q (w 0x8d4033850f1985 0x195c39880a307fe 0x444c404406780fa 0x19c03ec13b02b2) (w 0x19e00688430146 0x14f430e8dfb0ded 0x16bc2d940a38e62 0x456421884b0686)) (q (w 0x1cc437b8e050bfe 0x1d9447582ad001a 0x28e051884500ce 0x13444fe8d0d07ad) (w 0x211c14283310e62 0x28e03380a30036 0x1d341eb8dfb1d2d 0x19c3988ee509a2))) (q (q (w 0x1bca095c01b108e 0xf5c29a82158d9a 0x143c10a83d6849b 0x85647582ad091e) (w 0x854128c6231095 0x1bdc2ff85b300ce 0xab4398848f0a1e 0x856245869311d6)) (q (w 0xab403387310499 0x94437b406791d6 0xab439880670a7a 0x16ac08a406791d6) (w 0x4542d88214822b 0x2114006894300ce 0x4562d680678256 0x134474b8ad9024d)))) (q (q (q (w 0x1a942e08ee518c2 0x211429d89470d36 0x49e033914f0e62 0x4ec0ac8aa11045) (w 0x3408a89350257 0x1cc43a68067229e 0x1cc43a68782842b 0x1bc2126c2150a7a)) (q (w 0x1312128cad318be 0x94434d86e70eb6 0x11fc8a78261066a 0x2a843a94271848a) (w 0x1a6c56986f10bfe 0x2a5413880b90992 0x49c033914f08fe 0x2aec09d81d9089a))) (q (q (w 0x85429e824d07ae 0x1cc400681150e9a 0x217412882608173 0x3640078db70722) (w 0x1214033914f0172 0x14f412683d7024e 0x454398874d042a 0x1a1c30b85f88173)) (q (w 0x2c241c783350d12 0x2aec05c800b098e 0x98c12683d7089a 0x1cc43a68115001a) (w 0x20ca005c2150a7a 0x2e61d781990686 0x43c4158837100e 0x10a420984c701be))))) (q (q (q (q (w 0x2c2c05c41999386 0x270c4158837100e 0x9364e181130173 0x340cc859d0276) (w 0x7642b08127022a 0x14f43a6800b07ae 0x1e32005c731042a 0x62424141999776)) (q (w 0x49c1ff850f1526 0x2a4c0c4817a83b3 0x143c08a80671986 0x49c00585870b1e) (w 0x764104833b05ce 0x1cc48a7800b0b1e 0x34421806707fe 0x2e29e853507ae))) (q (q (w 0x1bdc4a386cd21d1 0x20720bdd14f0e62 0x10b40998313125a 0x232c4638b151faa) (w 0x122c34985b31066 0x4cc1a1884a8267 0x17fc3c080070aea 0x5ec1eb862307b2)) (q (w 0x1bdc4a386cd022a 0x19c8a787310016 0x5641264133824e 0x49c08a800d0276) (w 0x2e473885de82f7 0x5ec2cd844f0826 0x1a9434d800d022a 0x1cc4033800b128e)))) (q (q (q (w 0x19e0998561024e 0x1584033812b1f59 0x2c00681150266 0x49c32b800d1086) (w 0x29045d681448017 0x19e1b98754801b 0x30204bc2f5012d 0x3bca05ccc270e92)) (q (w 0x2b747fc8fcb05e2 0x1afc6ef86311b82 0x18ec2aa840a8183 0x17cc0634115929e) (w 0x3244347848a818f 0x384072873c824f 0x4ce28789a28257 0x5161e883d50a81))) (q (q (w 0x5ee005802710e1 0x1bc0ae8bb31905 0x10dc03d87bf079e 0x3332037c6bf029e) (w 0x1ee3598c991a8e 0x453c3c083f717ed 0x7666f6800e829f 0x1c7a10ac5211121)) (q (w 0xc4421424d99f6 0x2b420c809884a3 0x54c0de8227072a 0x2d04377407580ea) (w 0x21d4018886c8133 0x34642098688815b 0x1ca44c6864518b6 0x1a8c63a41538bde))))))) (q (q (q (q (q (q (w 0x3d82113c5690fba 0x178c2f2836d0302 0x1ecc605427181d2 0xa361c584771b5a) (w 0xbda0f2c22903c9 0x1034255429389b2 0x1a444798c910577 0xb5e16c8f7485a3)) (q (w 0x2bdc33983df0879 0x1d5c55182f1062e 0x7ac3ff42d98c62 0xc9c01a832312ea) (w 0xb7615e8113021a 0x208a178ca03124d 0x38bc42442f7827e 0xc3e14082f68603))) (q (q (w 0xc4e30683e318a9 0x143c18c8fcf13c5 0x4ec214859b17ce 0xcb66ad85568657) (w 0x9f2198c0491089 0x1940d881811402 0xc3c19282e70482 0xb41df43358432)) (q (w 0x9841c480af01b2 0x1d2423084d70092 0x17c4218161109a 0x6b416c805500ae) (w 0x9f40c081b1150a 0x3ff440482ad143e 0xb9c19a832705d6 0xc3c12083250eb2)))) (q (q (q (w 0x2be10c86bb0212 0x2bc42989671015 0x2be428830f0432 0xdf206cc4a70771) (w 0x3d44b787b5085e 0xb640b98b810ee2 0x6c400981cd00ae 0x4842d58a85035a)) (q (w 0x3d610c8f8d051e 0x3d40c08a1f1c0d 0x21345c78f8d05ce 0x2bc42482190772) (w 0xc3c1208263094e 0x279a057c85104be 0x7c5bf884508e2 0x434421805700be))) (q (q (w 0x210a07acbe50226 0x3d4090427d803e 0xb413040f5824a 0x17d474b836b005e) (w 0x135c04883c5077e 0x154035884308be 0x20c6a9402d8e5a 0x4d428783d7067a)) (q (w 0x2c4638874d0916 0xab422f84d7016a 0xb442184cd16fe 0x2f9406f805700be) (w 0x211c422810d0226 0x3a32016c72d024a 0x2124016828504b6 0xc3c120826301ea))))) (q (q (q (q (w 0x2bc4278125108e 0x318444a402d90a2 0x3674262800f051a 0x159c874402f88ee) (w 0xc343908c2912a6 0x7d202ac92319e2 0x1b2c5de40838e5a 0x21c400d88608123)) (q (w 0x1660308058815f 0x35aa030c51f091d 0x13744be40b18d66 0x4d6358861281eb) (w 0x26620fac4db1255 0x15a413d425b8d66 0xa162708ab684f7 0x143216cc4d70e1d))) (q (q (w 0x1b2c665433589b2 0xce623f8738866f 0x358a10fc727043d 0x136c31f438389be) (w 0x1d60048074870f 0x2f21c5c63d1a59 0x1d3436740bd817e 0x68e0f681a2817f)) (q (w 0x3fa1c9c6390ced 0x239c03d40ff857e 0xe5634f8b7a80f7 0x4521cdc6bf1ffd) (w 0x168c42b411586f2 0xee611d876286f3 0xef616484cb1f3d 0x28d20fec1fd0339)))) (q (q (q (w 0x397a1e0c343058a 0xf160d981af173e 0x2e21e3c37b2049 0x7c416840b9a296) (w 0x7c6135826f0476 0xb6c239902f0ff1 0xa6674e83730532 0xbbc6488c0703e1)) (q (w 0x84c07641f18d7e 0xdcc71581651f2a 0x12d471a8b330d1e 0x1e643f887c30962) (w 0x2142076c0e922fa 0x15ac16e4165824a 0xb6e09f82d1857a 0x1914351819d0bd9))) (q (q (w 0x25b43a442dd9aea 0xf56506897087a7 0x1afc29185510aee 0xb9628f82e487db) (w 0x1c62083c633020d 0x3d52200c71b0ca6 0x2854812440b8a36 0x1afc154834711c2)) (q (w 0x28bc25680588833 0x3bca02cc6bf071a 0x16435f82a9142a 0x210c411812510a2) (w 0x3dd40f78a8480b3 0x1afc41180591766 0x166421812510a2 0x1afc1548a1512e1)))))) (q (q (q (q (q (w 0xe343038da4871b 0xeba1c6c3470822 0x33e412b86650032 0x40946158a09057e) (w 0x10621d7c2a90f12 0x3b407383af170e 0x2dc1c683cb22fa 0x1644a0834711c2)) (q (w 0x214442186bf0822 0x20b202cc1251046 0x24e2076c8390036 0x1f2a1c6c4a70356) (w 0x5c0dd81b106ea 0x34fc17582190c0e 0xafc0af8cf90736 0x49442888410d7e))) (q (q (w 0x20fa00bc2630506 0x16400b81251812 0x3040df40179086 0x5c02c812510a2) (w 0x2144476883e80b3 0x16400b8631024a 0x1660138826802f 0x196420b83a90459)) (q (w 0x1adc5d385f10b4e 0xec71440c18712 0x25ec08782391f0a 0x297c035816b1e36) (w 0x3e545e58c1a8077 0x6ee15f89a6824b 0x18bc34a8c5117e1 0x8b60c5892905fe)))) (q (q (q (w 0x81c55e8a2716e5 0xea66938d3c85ff 0x29d21d7c2c50951 0x456448d43cb86ca) (w 0x104623b8d9d1b42 0x10442b784211589 0x23ea208c617181a 0x30220bc9951716)) (q (w 0xd9438e44199bda 0x62c7c88a8686cb 0xea623b83a8886f 0x3b0221fc8691181) (w 0x27fc15043dd87ba 0x21c03a444785de 0x21e00c894280eb 0x112e25984070961))) (q (q (w 0x1ffa227c30f0049 0x402c4ab4005800a 0x2aac381891d1282 0x1e92229c6bf0b46) (w 0xfac4b144558d66 0x187404886ef0ef2 0x19340fd43eb8d96 0x1acc1f5877907ae)) (q (w 0xa74440445799e2 0xab4287853708b7 0x24c422b84551c12 0xf5c66e845a88c3) (w 0x3824156850f08c2 0x24c422b845519e2 0x5ac2908a0a88b7 0x2202234c84b08c3))))) (q (q (q (q (w 0xfac66e888708c2 0x7ec1eb44798d66 0x3c6474b87de8923 0xa7450582ad02c2) (w 0x118429088cb0c2e 0x1dfc4854493890a 0x335419b91590ace 0x12660c58a2a892b)) (q (w 0x129603482171e9d 0x252254c5611671 0x3a2c6d0807f03fe 0x15841c786c709b2) (w 0x256013887680ff 0x7fe005802710d9 0x2204005802710dd 0x4d47588d14895b))) (q (q (w 0x197a09ac5630d66 0x37da259c6170046 0x12d635985630fe6 0x12de402898b001d) (w 0x22c1d684fb0531 0x168c1b9806b19c6 0x7e60fc822e8117 0x19145d489f10cf5)) (q (w 0x2c419a83d6845f 0x119c03a807a8533 0x109419a899f07ae 0x1d62b1829309b2) (w 0x2c8203dc1591601 0x5de313817706c6 0x26c38d841d0969 0xd8e2b1847709a2)))) (q (q (q (w 0x3b82212c7e7119d 0xdb431780df11fa 0x62c3aa849904de 0x157c2cd44678ac6) (w 0x13477044b58a66 0x23f435882dd0bda 0x158c6ba86a30c8a 0xb763108686809b)) (q (w 0xe3c1eb84cb88b2 0x114770404d809a 0x17e40bb800f0202 0x1a9c10f862119fe) (w 0x2a7c6b483390d4a 0xf5c22c86b50ac6 0x4065ca830900e2 0x1a5c23991251a89))) (q (q (w 0x14cc719417791b2 0x1fd426e859d0b32 0x301440640f581ea 0x1a9438b421f904e) (w 0x157c1eb83f50d3e 0x15ca19cc0710e36 0x16741fc89f50842 0x1d2482143f59a1a)) (q (w 0xb460a682d087f3 0x2fe2270c1c92021 0x17fc21e881905d2 0x10340e583430cda) (w 0x13b42878a6919c2 0x1c446928e490b0a 0x72e0a38439000e 0x2eb41fc44e38df2))))))))) (q (q (q (q (q (q (q (q (w 0x36dc67d84c487f3 0x1acc38c871b0d4a 0x534187882689cb 0x13c612f885089cf) (w 0x3ae217ccbdd05f1 0x2a4c69481070dba 0x3452083c52d1982 0x3ac437b44f7a282)) (q (w 0x13fe3938cf10c3e 0xf5c0e182a3131d 0x33c404184ff0c9a 0x2144097c80b025e) (w 0x1c9c27b42a3855a 0x34aa27bc6b30ac6 0x208c428901b0282 0x140639f884889ff))) (q (q (w 0x212a083c107141d 0x20e2286c85108b6 0x202c428405980b2 0x149637c8bc10a2b) (w 0x3a3a298c00b10a1 0xab416a86e311ce 0x115622a812e8a6b 0x2d4a29cc62f17e1)) (q (w 0x219229ec08712c2 0x150e28985230dba 0x128225dc4bb001d 0x2102250c2351c8a) (w 0x4322adc849202a 0x368c428455f9a82 0x15ce6788eb08ad7 0x3fe50a8cfd01fd)))) (q (q (q (w 0x285412981b91701 0x99613283b28373 0x100c1d9cd5b14d1 0x9cc33a45778b0a) (w 0x3e5a139cf8f210e 0x33945f78b4f07c6 0x14b4247868f08de 0x28cc79e45879516)) (q (w 0x168453945898a3e 0x2c404883d68b1f 0x16468a7872519aa 0x2d1a2c9c52316a9) (w 0x140441f45998282 0x166e80a88488a03 0x1e2209ac7230269 0x11e4248455f8abe))) (q (q (w 0x1be44468c3319e2 0x21223cc6450cc6 0x42da042c8df19ea 0x35d4351822f0fba) (w 0x167633887270ac6 0x456c04885670a81 0x15063928f6d066e 0x1ca40fd822707ad)) (q (w 0xcf447241fb8c8a 0x89e2e385c90bfe 0x33c439083eb0921 0x16ce1738dbc8923) (w 0x210a2dcc9bb0c85 0x46a0e5c6f90396 0x2d842908d031b36 0x16ee24888508237))))) (q (q (q (q (w 0x9c443945bd8c8a 0x2102011c5a70046 0x2d9472745c1854a 0x63424145c78f12) (w 0xdb47358718831b 0x2d343aa82e701be 0x123a2e4c6b31e9a 0x442206ac25501aa)) (q (w 0xa0c27f425586ee 0x1b642cd8841107e 0x176434989e689ff 0x3d341738d230c5e) (w 0x1c42386b30316 0x13fe27f855b109a 0x151c4288d4f1085 0x13fc79788508ab7))) (q (q (w 0x1a941b6822c89ff 0x172e35984c9098e 0x2f0a27fc4ff1091 0x3a4c3178d1519ca) (w 0x13642b186b30e46 0x6822e6c4ff10a2 0x11438f86c90402 0x21041738900808b)) (q (w 0x3f435286ad008a 0x1acc41f8e3d025a 0x6862e684ff0ac6 0x684149872b0531) (w 0xbdc19241a189fe 0x864428880b05ce 0x8060d084ff1082 0xafc69f81b91201)))) (q (q (q (w 0x6e610088410df2 0x201a100c52509fd 0x43c419882b16ea 0x2d8c62542939386) (w 0x2f0c2ca429982b2 0xa4c26b8e3319ca 0x30c431782050532 0x1b4c025871b01be)) (q (w 0x158c3598a9f0612 0x3e7427f872b0162 0x20fc0d081b90402 0x21446d188408097) (w 0x12c2e487230e56 0x172a025c4ff0ac6 0x6865a680b181be 0x195c426804b109d))) (q (q (w 0x1c8c24d85a48097 0x18bc78688488373 0x8647ed82e715c2 0x20fc80d804b057a) (w 0x20fc80d88411086 0x12c41f80fd149a 0x3db439280908403 0x159c1eb859b1082)) (q (w 0x214402582010ad2 0x8066c080919e5e 0x275a102c1a71285 0x10e41b4894b0b6e) (w 0x15044254293856a 0x12c23082999082 0x13845f4449b8402 0x126e24d885089c3)))))) (q (q (q (q (q (w 0xadc046c6c30119 0x257c10689dc89ff 0xda44eb8a4b05fa 0x209428f896d09fe) (w 0x42425386f90936 0x2448408201046a 0x1c9418340919092 0x405442888410532)) (q (w 0x3e9c42142018096 0x3542f884e90ab6 0x17fc425824f08d6 0x273c4d68a0b1e7a) (w 0x147c36c88231d0a 0x24402586b10402 0x10b479940919092 0x213a06acaeb142e))) (q (q (w 0xb6403a40918122 0x12a03ac72b02ae 0x3cbc4288091026a 0x169c2f889d48097) (w 0x1c02588468123 0x20fc2d681ca8097 0x72e02588510502 0xe4136823d0ea1)) (q (w 0x62c2e5822d01be 0x8062a38d028073 0x1d7c7a780130072 0xe7410c86cb109a) (w 0x20fc08481cb09b6 0x21443658e610502 0x20fa01cc8490096 0x138a0e5c04b0502)))) (q (q (q (w 0x267a127c8510b5a 0x33d41eb80770402 0x210c1c484db04f6 0x1b2c7308809049e) (w 0x12c01c81cb10a2 0xd141b482688073 0x1224247896d0d2e 0x3f6c15882c10262)) (q (w 0xe601c884880ef 0x9bc78a82e70a71 0xe442041cb8316 0x25c201cc04b0b5a) (w 0x51432e81e71ab6 0x18bc33785ff0dea 0xab415882e717e2 0x2e3c3ac83250806))) (q (q (w 0x51c6818b470b0a 0x51636582190a42 0x12245ad8c5316fd 0x17fc37a850f12da) (w 0x15c5f8862f0cde 0x44c15682b105ce 0x309c5c78759064a 0x22f4418813f1c9e)) (q (w 0xe435984a7028a 0x21220a2c6cb0432 0x21440a285471a06 0x4842c88840828b) (w 0x12c01c8823094e 0x5164288849028a 0x1bd428783b30b01 0x10bc317866f0bfe))))) (q (q (q (q (w 0xab4173896915c2 0x1be45c78b61064a 0x86418a8145094e 0x80601c83010d96) (w 0x208c09085411081 0xe4253804b0402 0x7cc2dc4201828a 0x144440c85ff0cde)) (q (w 0xc942c0842f0a1e 0xc045c782ad12d2 0x53c42083d90432 0x1be410085471192) (w 0x5142e780390096 0xe642888490d96 0x1be45d785770b01 0xe40a3851f094e))) (q (q (w 0x514025896a828b 0x10bc5ac8822828b 0x470c28f8585086a 0x20fa01cc039028a) (w 0xe44244145861e 0x9cc36e83d28073 0xc9416182b312aa 0x31ac10c8e49171e)) (q (w 0x4d40dc414f984e 0xdb435280528373 0x37c2b188ef0396 0x2142029c5630b96) (w 0x13642d681b90b82 0x202a0dcc04b0072 0x21040a18a6b05ce 0x6e409d81551c2e)))) (q (q (q (w 0x50e01c804b0b5a 0x22220dcc8e70801 0xa9401642018b0e 0x12c04488411046) (w 0x2e3a127c83f0286 0x50c4114273861e 0x22740358f4e84f7 0xb9c2334299919e)) (q (w 0xa9442887231016 0x27ca183c8351052 0x119c44c888900ee 0x1de391880b05ce) (w 0xa6610c82a50531 0x2234444810710fd 0x1de18380770532 0x41e0c58c531515))) (q (q (w 0x214442685630d66 0x93c0a180770016 0xa9444440778072 0x80c3958053119e) (w 0x50c03b84d705b2 0x1de01c824f04c6 0x2232121c243136d 0x208c09a85c1233e)) (q (w 0xa660a1803900ee 0xa6444e82a510fd 0xa6601c8077026a 0x11bc06f8cbb01a9) (w 0x2c54087896d08d6 0x1ac428852d1516 0x260206ac5630d66 0x17fc509833d0b4e))))))) (q (q (q (q (q (q (w 0x22742968a2d091e 0xa6439581b901aa 0x50c2b186b31046 0xe403b8135049e) (w 0x1cac14540778096 0x93c131807705b2 0x2e4a03bc1430072 0x50c03b88230276)) (q (w 0x2ba4352804481ab 0x37c2b186b315ea 0x202c43d82411c9e 0x11610c832505ce) (w 0x114446827710d5 0x35413d84d70276 0x116025803900ee 0x1acc02282a50401))) (q (q (w 0xe406a84d70ac6 0xe2450f84c6808b 0x4ec2b180450097 0x9ec06a84d700ee) (w 0x53c46740458072 0x4ec0a182031112 0x35426b805300ee 0x114131803904f6)) (q (w 0x4ec2b1827b0096 0xe406a84d700ee 0x56474c827a808b 0xe403b813b008a) (w 0x2c40e54039909e 0x12e26b8052808b 0x37a201cc0390cad 0x1ac21683ad0812)))) (q (q (q (w 0xe601c884480a7 0x1de15f8147171d 0xbf2058c14d0381 0x356137826d0476) (w 0x421c37283dd0961 0x182434786c10db6 0x4d610c82c31bbe 0x15620a1c32f0361)) (q (w 0x17c754414fa042 0xc640358b848373 0x3a6c810814f06fe 0x62c0c483691ed6) (w 0x1f643dd82e90432 0x53e074813512aa 0x3b140d880370e91 0x3a409a8955029e))) (q (q (w 0x6e426082190372 0x9ca01bc0e9026a 0x110209acd3f0586 0x14741a7414f8bce) (w 0x25b411c848b1e36 0x122a001c00308e2 0x30a405741cb869e 0x2122100c0390f82)) (q (w 0x2da2101c2bd21de 0x80419382ad2136 0x212442881470e42 0x80617382030072) (w 0x2142101c2811045 0x30cc127c12108b6 0x198c42382030df2 0x152101c039000e))))) (q (q (q (q (w 0x1e8c10188c108ae 0x1be46198007108e 0x11a202ac0390cc6 0x2124428803908b6) (w 0x8044238c3300aa 0xe433186f9000e 0x80e4248f990403 0x3e3c00983a51b19)) (q (w 0x29a40d681b11762 0x16045c0840303de 0xc3c2c28d55175e 0x198c37c8c3f107e) (w 0x80c253851f0072 0x80e42486570402 0x346437e8a110675 0x21ac2d6882684e7))) (q (q (w 0x806797820084ef 0x80413dcccf107d 0x103449442018406 0x31041d283a10b06) (w 0x25b418c80030916 0x257c3ff87ab08e2 0x6b40b187750f1e 0x3d3c5a6818b006a)) (q (w 0xe84082ed05d2 0x2134101ce5b10a1 0x80417380390006 0x40c42af4003894e) (w 0xbb41748003029a 0xfac46e40038402 0x1acc3908c2919e2 0xc16cc8510533)))) (q (q (q (w 0x29a001c2e70072 0x7741728a35104a 0x1b92172c2bf046a 0xba628f8a3509de) (w 0x2bf44788fc50f29 0x62c5be8ca10b46 0xc16290ee860f 0x30cc28640038cae)) (q (w 0x198c00388470df2 0xc197cc3b0072 0x1c42382d90402 0x12821a2c2e70072) (w 0x420401a895f00d6 0xda452581b112da 0x8d427f896d104a 0x273a1d0c51f2102))) (q (q (w 0x1ddc3f6851f1af2 0x162485581ad02e6 0xece5dc848e874b 0x1b0c2d8879705f9) (w 0x1b8c51a86e50d22 0x22944e743dd8a3e 0xf7485581ad0a3e 0x147c1d983a1074a)) (q (w 0xe8416685888743 0xe433186f9094e 0x195c1a280030402 0x1b842948cfc8007) (w 0xc42442018dc6 0xd1617385148007 0xe8600388470006 0xb141938a6f0dc5)))))) (q (q (q (q (q (w 0x116435e83a1064f 0x1acc38c86d107ae 0xb9c03887270ac6 0xe8632b80390006) (w 0x74114839d0201 0x1c9c331887b111a 0x1e7c17d41018072 0x198c37086110fca)) (q (w 0xa40f242fb87b2 0x21ac30c8b210053 0x79631086a310ea 0x546414847d02a1) (w 0x74443861910fd 0x794096815100d6 0x7bc0d681b102c2 0xbec156828f05f2))) (q (q (w 0x1af435286a30df2 0x1c438c86d107ae 0x2c6438d86450202 0x202c39386b30ac6) (w 0xe4331884705ce 0x4b600183a1000e 0x2a8c43b80891111 0xa3c17c81ef13c2)) (q (w 0x1be4096852d0dc6 0x40438c86bd0c5e 0x158c58c871b0c8a 0xb9c40587270d66) (w 0xe840038039108e 0x1164193412d8006 0x1af436883d710a2 0x1acc40585630e32)))) (q (q (q (w 0x211c01c80710e4e 0x12dc272415185ce 0xcd455484d9110e 0x1b441eb871b0c8a) (w 0x1c9c2b186b30e32 0x5d401441e580e2 0xa631085f904ba 0xa402586191189)) (q (w 0xfa4114868b0512 0x98c55382ad03ca 0x1c6c32286bd0d46 0x1b441eb862108b2) (w 0x1acc58c80710e32 0x1c9c00388470ac6 0x4ec74c404b8072 0x20d4212833b00f6))) (q (q (w 0x1b8c19a8229055a 0x202c5be852d1112 0x191431786bd1632 0x1c6436883d70e36) (w 0x1c42385630d66 0x12c01c80710e4e 0x211c40588510097 0xc003812d02a2)) (q (w 0x158c58c412d85ce 0x211c0a8c7270d66 0xc003812d038a 0x2122001c03905ce) (w 0xfc2096c0030b16 0x1e9449886f70a1e 0x159c1eb861d1082 0x1544288c2919e2))))) (q (q (q (q (w 0xe433186f91866 0x4b442040558d66 0x3cbc044883e82eb 0x5d6096805502ea) (w 0xa640f2cf4d1099 0x97601c88511cb6 0x37c73642898006 0x644137862f06da)) (q (w 0xbe6359818b0932 0xc19082c50511 0x311438d428982ea 0xda217dcc2905f2) (w 0x147c4eb84ff12da 0x18640148af2864f 0x1a8c368812107ae 0x1c6c38c88350c96))) (q (q (w 0x1ca464c85350b5a 0xa635980391112 0x17fc32f89e900c1 0x31cc64486bd0dbe) (w 0xc9c014864518ba 0x147c1d984c101be 0x1c01c82f91092 0xa2412e86d904c6)) (q (w 0x2122030c00302ea 0x23d217cd081064e 0x64420285d10746 0x1c7a7818b0932) (w 0x21043948272866b 0x15fc09d8335109a 0x1be428f83b30b02 0x151c00180390cc6)))) (q (q (q (w 0x159c2b483d707b2 0xa2412e80611092 0x2232030c00302ea 0x21020bac87b0612) (w 0x4b4139c6f91782 0x20840fe428980c2 0x270442841fd8f92 0x30cc35981e50c8a)) (q (w 0x79601c86630df2 0x2224610862f0931 0x30cc12791c510a2 0x16f401c86630df2) (w 0x1acc003803903ca 0x10a422e906083cb 0x239c58186210d0e 0x3d3442681fd08f2))) (q (q (w 0x1be461982630d66 0xf5c2dd80390cc6 0x151c2b485670e26 0x796359803903ca) (w 0x1ca42d688fd1915 0x27a4247424f8d66 0x19140fe8c89049e 0x1acc01c8107109a)) (q (w 0xc0f2851f04c6 0x10a416e410781be 0x15fc1eb88e71606 0x15a42b387131082) (w 0x130408385470e16 0x79428f82f90766 0x18435980030072 0x211c424812d0512)))))))) (q (q (q (q (q (q (w 0x9cc02a4061800e 0x41e003884700ab 0x41c28f82c90695 0x4b4424827b02c6) (w 0x239c420424f80c2 0x211c0f2825c84e7 0x8d441241e5800e 0x1b8c0e886de84bb)) (q (w 0x326463980288513 0xa636c8039108e 0xe442682df0df9 0x1af4134818b04e6) (w 0x79428f82890d22 0x4b403081c50006 0xc82030c849049e 0x18400180390546))) (q (q (w 0x195c0018321058a 0x1c6c3228100825b 0xe43938c2902a2 0x5f422b41018ac6) (w 0x15cc0978e091ada 0x4be2b1872708aa 0xe409781750201 0x9da0bacf2f0203)) (q (w 0x420a0bec1090502 0x2fbc1d9896d0d26 0x404444852d1516 0x19143178151038a) (w 0x211c2b187270e36 0x1840968039000e 0xcec09d821e8203 0x22411482d500f6)))) (q (q (q (w 0x5440ba817d0202 0x1c09688470e4e 0x210203dc03900c2 0x1be45e08101825a) (w 0x12c17d407b80f6 0x1c9c00388470ac6 0x2b2444641518072 0x1914063887f025e)) (q (w 0x132063c0390ac6 0x4044738d190616 0x54442686450ce2 0x211c03d826308ce) (w 0x1c0308727025a 0x2102001c0030072 0x3b1c67e406180ba 0x16b4419407ba112))) (q (q (w 0x30a466f8e088203 0xe42cd82d8825b 0x21ec6118930825f 0xc34491885082a3) (w 0x212409782e702a2 0x2de2097c59b0072 0x2ebc2c284430856 0x1f443f282e9063a)) (q (w 0x30fc3c687470f1e 0x84442481518a3e 0xe433185ab0416 0x4be0978003042e) (w 0x4bc02a8f2f04f5 0xf5c3898264825f 0x33c414c83eb0922 0x40540bec8510e42))))) (q (q (q (q (w 0x16a435980391092 0x110a0e2c315025e 0xf0464087d1028a 0x54461f81dd187a) (w 0x84410582170a3e 0x198c0e28849028b 0xe7a0e2c0030072 0x1c79781dd8242)) (q (w 0x4bc0e280551092 0x340c2a387c080ab 0x211a097c039202a 0x214202ac00700aa) (w 0x3d34173831b025a 0x4b642680030072 0x24c4248864d0ef1 0xe409688510d66))) (q (q (w 0x16a46ff817c825b 0xc5401c86b3025a 0x4b602a88490cae 0xb9c16c832f00a9) (w 0x4b4423805503ca 0x4b642480070072 0xc9c0f582e505f9 0x147c61c908109fe)) (q (w 0xf04183884c82fb 0x85c1058151187a 0x198c001851f1872 0x1ea0e2c6f90072) (w 0x1ee34886970476 0x9a417e8be90119 0x30e40c5818f00f6 0x130c502407b8a3e)))) (q (q (q (w 0x168c09083071f8a 0x63c03d85ab187a 0x5f40e2884d0316 0xe433186f90a3e) (w 0x4b442480070006 0x82c0a8405580aa 0x1ee28f8c39042e 0x191435890150b75)) (q (w 0x2142046c03900aa 0x21240468861025e 0x2344234107820e 0xb9c101408d800e) (w 0xe402a808d03ca 0xf5a046c849020e 0x31e2083c6d11832 0x159c2bf83d70852))) (q (q (w 0x186c726412d8a8e 0x1b444fb810707ae 0x20fc02e910d18e6 0x17bc573812d0db2) (w 0x82402a86450a3e 0x7f202ec0390006 0x514423805d00c2 0x1c3318003011a)) (q (w 0x17601c80550bde 0x1740ee8f2f0119 0xc01c8663028a 0x110a02ec08d000e) (w 0x30f43e883c1028e 0x82c03d8c3f0f1a 0x18628f8c39042e 0x17fc01486bd0dbd)))))) (q (q (q (w 0x7f441e865f025a 0x173c10485ef15ce 0x98c28f80550c8a 0x1be40be8061108e) (w 0x198c001808d00ba 0x221a014c0070072 0x7ac3c8407b8202 0x69434b8e9f04d2)) (q (w 0x16fc5028a350876 0x212080c51f0686 0x318c1c484db0d52 0x20a443f85f31142) (w 0x17cc0fd40858c8a 0x2142d6882b1506 0xa4090807b0202 0x5f461c8061108e))) (w 0x198c37c851f00ba 0x1c02a80030072 0x14c849011a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,140201960316976),(2,2213848004917117214724),(3,712789),(5,139103321989175),(6,38386088290167302222250009),(10,46732801024005),(11,900789752046477365),(13,16980287575),(14,1013416031312281672),(15,132506520821961),(16,7969925795479465107591),(17,40878588658345834333469803795362250777),(18,68727060570144),(19,139103321989303),(20,140202766663765),(21,16912228405),(22,824226905892225049),(23,5132058763326553974796694338666568),(24,125908377215129),(27,311998673001175340491993440281),(28,17114726612),(29,3726571095352498552857),(30,1135030266232520913),(32,8449577176790337634356),(33,37783101291039164658663484),(34,77078245372387343624626231),(35,574473397201542205999301558324),(36,123709488275657),(37,631417429935172502996862369847),(38,2854842513474000277851872620734457832185118893),(39,572017632325853206),(40,3800267994156291399684),(41,508950193501642777),(44,8301904111468586385432),(51,77380661294669607016669239),(54,69827377766487),(55,4686035998007196393489),(56,1148550411231813822),(57,4686035998006323879961),(58,77077876478043213882990745),(59,563012082338373685),(62,1013416029835567129),(63,633898146676437116465285030041),(64,9372085506265330876488),(65,1139543211977056444),(67,37936842579973),(68,12953509940),(69,311998672964313385240023867417),(71,802222928558244474498941788230),(72,1139537714687353033),(73,1837530776884461600),(74,9335088452919339302966),(75,572024226576769071),(76,5192923331761425220960975106777298),(77,9076811516241478590662),(79,2662693),(80,563003284097826848),(81,9335137992515239993397),(82,7674732831760427630725),(83,33853944789815585354924076),(84,117659958190103),(85,31133160660868771382616068),(86,7859132714651801419830),(87,139102583701558),(88,4612194978517433720857),(91,51682885181459),(92,38386604798996416743809042),(93,105785695184723516353790014),(94,74357276821028091041325203),(95,77380587521266242058461329),(96,628946084029577262529404018834),(98,1135017062092415026),(99,5172586445239336211936819555246144),(100,1753300),(101,5131989435056727867317190327959699),(102,571992890495205393),(103,117107988783156),(105,8301994212603360124980),(106,38083524748825525051768854),(107,684629066775560245),(108,8523364136585521430553),(109,68010268698601747398205585),(110,103914653884478),(117,1787976884513071108),(118,684615318920396824),(119,4169459592355054501933),(121,2576175538828874190838386907365422),(122,9445881507353623863456),(124,1139534415212847257),(127,309518863433985402392948359212),(130,9408924972111030395086),(138,572025879065714767),(139,123154966773785),(140,12885696545),(141,34155733477834273908514848),(142,4362559541),(143,1135007165749575733),(144,1026874047126208537),(145,1062975420302393508),(146,2048731366867555096257556671250438),(147,4685968437415044980791),(148,9445881510652964200638),(149,1751930493294796804),(153,121504424476725),(154,824227458869370925),(155,8707908163813706997813),(156,9371617095063800545304),(161,3221536773),(167,831933489058313194882934046736),(169,77077913371533560258298049),(173,38388006922706447634014270),(174,1842040971433844782),(175,4686036000755103023157),(178,1015895),(183,70126220505428727356121113),(184,572013783363805209),(186,631417430045952024639279906869),(187,255044061059634071797563301913),(188,125905155432500),(189,1139534415145738326),(191,74357129229057803178680328),(198,56629748170759),(199,56628540219439),(200,56629546958903),(201,10847144912193243693092),(202,2576138397605417973879515526840364),(204,180756777189407978440190214148),(205,8389140497),(208,77077212327697060853112885),(209,69825900978223),(213,1139537709519003701),(219,13429792697192867651637),(220,47832447000581),(221,68726255263797),(223,12282175552),(224,4612194978517433450521),(229,97926681120450758465617924),(231,76473450434700800018800841),(233,1148548762098712766),(234,34088551882759),(235,2576106206026424949663344349339692),(236,8523364146484884848772),(237,797206957395509303),(239,55529901105197),(240,9335178530960543686844),(241,10134233113),(244,3726625152293264719880),(248,314474553042879642188718202902),(250,7933032307332046069895),(251,9076883578784258318534),(252,864788446778097807),(254,9408924972111030116534),(255,1139534414206214216),(256,2535603291679657116643798167175212),(258,30240126853129),(259,65289853238766847614820412),(266,954873078675644488),(270,609133602644441458771784630297),(272,16949137695868056549336502731744018436),(273,69823436044574059461533828),(275,70126147164337935236169813),(277,132503634845841),(278,77078245372386786352349239),(279,633902378396466153429483135184),(280,1787976882969583634),(287,571992890830880815),(288,12282388532),(289,9076816018191838306356),(290,12013690932),(291,12214345781),(292,4686036006804833083445),(293,837769598262722613),(294,5172633493308243056726681073467526),(296,125908376821832),(298,508963389251854343),(300,12684927028),(301,9408875425917187055816),(302,68723168157741),(303,2072790),(304,846774597487591476),(312,609138438975003871652071530521),(314,76473450461726246140805320),(315,819690320177823768),(316,572017632728326199),(317,4295409716),(318,132506520821832),(319,59927410679853),(320,12282175540),(322,959382182840967301),(323,12886392885),(324,68727664771117),(326,76472749417889753648931015),(328,33539064520726),(329,20937633086080070405315111663760982020),(331,77077913330979720786182196),(333,954868682508107837),(334,50583239622709),(335,139103320932406),(336,38388006963242141405921340),(338,8389304385),(339,117661972496408),(340,563017031214342189),(341,436896996301938705),(343,70126220505415531740192793),(349,33854018585813373099032620),(355,4685909895568832258101),(359,122604070322238),(360,53330676457497),(361,139100906020916),(363,4686031508153813434415),(365,4362510361),(368,1148541614467752086),(369,53332421566486),(376,2555893129225812757670856246083628),(379,10201079841),(382,4648867771589467684908),(383,65289853261284845751672892),(384,123155503390753),(385,571996308270952321763145040020),(391,100609676443681),(392,105565935550637),(393,563017030543646797),(399,76473081517822177854128181),(404,563017027993190445),(405,5192853998652575074272923622055969),(406,12913153249393488076878),(408,123709488177236),(409,2292093044105448341195183530106886),(411,9408979014206577369281),(412,633902378027517757306911137982),(416,563005483926495240),(418,1148541614467022911),(419,69827377741871),(422,76473634920157584555679894),(427,8389435445),(432,1013427027905290373),(433,5192928282312287594472423474921662),(434,8449577176787116400692),(444,463926289104052231),(445,69827377405997),(448,6612318096553315727870111797805062),(449,9335065929424986906758),(450,139103255052384),(451,8523364150336397279385),(453,572013784303329327),(454,1139494275454263349),(457,38388006967750691788636218),(458,9408911450314413629510),(459,70126220951342271513641092),(461,572025876515356719),(468,609136020532996767301737037958),(471,68727060570137),(472,3173168776439746789401),(475,74357239914028594380767382),(476,172882053839338143530159263280481006092312),(477,4787215711312250152694669764755508),(478,572025875709927432),(482,309518863470824843495407222792),(483,314474551271816547086895587374),(485,8449581681490282053765),(486,68726725025851),(487,224306412503116),(489,1824008432324231172),(490,2576168111188822955005774448246828),(496,124801348304932),(497,68727664648261),(502,2576175538829316989266697464004652),(503,130300651741269),(506,23386858734979333636160520836582968546601591120032),(508,2292073236158125441925010654543876),(509,16980295893),(510,139652204838999),(517,37783101318061311977275438),(519,968384434159108228),(520,23386858736340463042987140243546992840285281788039),(523,65289927034751441219412030),(524,628946084029577262529404018841),(529,631423777755140872551546732710),(530,1135033556780113973),(539,65289926931155452428795959),(542,37480722248663321169739820),(543,123153624596567),(546,33853465129440271045066768),(547,4686036000755103006775),(549,47834259382294),(551,824227458869370932),(552,12215058497),(553,314474552710833739215743172652),(560,55531847458869),(563,77380661308241979623587895),(566,1819489987679658030),(576,139652339761278),(577,40135395950599),(585,42540448223627141381254318063235014709),(586,77380661434350473288786113),(587,76775645023141755612676297),(593,70126147164364874680680500),(594,463910898156101649),(596,77380144799410672119767247),(597,33854018585804027250196524),(598,1139534415010627648),(599,8523364153085175996551),(601,626470506440724837014913581108),(602,77380661308244186030014624),(604,274853519207739438184538759212),(605,74356907868122318575288452),(606,9445872508950931685428),(607,8892371100951109099721),(608,279253416419704836),(611,999917878962077846),(613,77380144857960215316136109),(614,1013428127551529110),(624,38085332642344636151996462),(627,5608247083309310836769),(631,13429734148748914237484),(632,1753212),(633,563012082607079492),(635,1148557009375469783),(636,76170591758970140204089492),(637,56630687965263),(640,123157516820505),(641,628947897159993720095716720790),(642,9408852906269715112083),(644,8117540287063797211188),(645,123708011634812),(664,123708011151415),(670,4169401049958079438853),(673,2535581006038756241241284419207212),(674,9445881510652964102334),(693,138542827626549),(694,8412688192242478899252),(696,55531042119757),(709,53330676531248),(710,27203708975713965023019052),(711,1044961018638082147),(713,563012082338471968),(716,62128917159961),(718,9408924972660920426711),(726,12953264180),(727,55531981676597),(729,105011749593113),(730,1139528366354497600),(739,19647184638773545622773764),(740,77380661294731180741419061),(752,35738289045529),(755,68726255394893),(757,963875881762865213),(770,4362510353),(773,7969952822025031721012),(778,4612240023311276949550),(786,9408924972110761762992),(788,17593863954439),(807,1035875747950419993),(813,2576135918400793430707230954848280),(815,4888650045273899197649841059971124),(824,1148550411634614491),(829,77078282337941882249027756),(833,55531847458841),(874,302088200883787143912926838834),(875,30226466282644251840389124),(877,62129655382081),(884,8523427196324475748404),(894,9445881521099398504638),(900,314474553079719074496963362862),(909,1153061708313116862),(910,968391031027605556),(927,53332018651161),(928,216055242866692),(929,218254735982601),(930,9076811512392852299977),(931,213858904293420),(932,222652312633348),(933,4685891865225860669488),(934,9445872500154771898583),(935,117661972824128),(940,4362444832),(942,106113677860960),(945,172882053839338143530159276793478911459352),(947,1153060608666992819),(948,3350807),(949,2576017064973240560011974803505156),(951,1085497268072390852),(953,3252517),(954,1751935993403334700),(957,55531511914549),(958,3252519),(962,216057927548972),(963,14646976032994075500562),(964,217707194990636),(965,69219305198682468769243342),(966,222105241501740),(967,224854020571180),(968,33852284393686771224117264),(969,9663881238),(972,216060075294796),(973,76472860093845647872565441),(974,117107988676660),(979,9445746393866841956377),(980,77380587593325485431103688),(983,3252549),(984,3318085),(988,3252551),(989,3318087),(991,222657145061452),(992,9408979020803646873652),(993,217709342736460),(994,224307217989731),(995,311995046039276079115412291660),(996,1148550411634647206),(998,4095609582160590848076),(999,1040457422434017446),(1000,3318097),(1002,567522276753776686),(1004,3318111),(1005,55531042054197),(1007,76473450452700903064961188),(1009,7248584757),(1011,8389058613),(1013,9408839394920943370390),(1015,563012082606833717),(1017,9408852906269715611783),(1018,140202833862860),(1021,8892371098750474723463),(1024,270245117787734022),(1032,77380661434343326463181007),(1033,7859258839083149664308),(1038,572019281996005431),(1040,1148550411634647175),(1042,68723033915437),(1054,1085494519158644788),(1066,15053106167432971141196),(1069,968374535534575763),(1071,116560447070262),(1072,117661972742198),(1075,572013783632502857),(1124,140202699579596),(1136,69827377741886),(1140,69825297276990),(1141,4026982453),(1142,4686036006805437079607),(1143,56629546901526),(1148,47832447057945),(1150,1153061708313116883),(1152,563012080190865461),(1153,572017630178107414),(1154,1139543212379906212),(1155,139103656788055),(1156,34088551882774),(1158,1112515566226948150),(1160,69827377725500),(1161,26390695190535),(1163,4362510386),(1167,864791188107345973),(1170,3542202753600629358668),(1171,563012083211083841),(1172,60480052314167),(1174,3542202751401538994252),(1175,255041643134230372695291396100),(1177,977365238222061640),(1180,139103657705574),(1182,69827377619015),(1184,69827377872990),(1185,3691421732),(1188,6510256196),(1189,508950742049398831),(1191,69827377635407),(1192,69827377872958),(1194,1819489987813892140),(1196,9335137992517187469517),(1198,76473450461726245939486926),(1202,77380144799410671112683673),(1205,10268180532),(1206,6174711827),(1207,56629546967087),(1208,3320765255823988736044),(1211,990910129816936500),(1212,97926681115942210632744964),(1217,463918595274473497),(1220,77380587354569826074599492),(1222,1148550411634647238),(1225,46733808074805),(1231,8523395679932774555780),(1234,69827377766453),(1235,6778486837),(1236,9076816019291618295955),(1237,4685968447311387877414),(1238,68727060865077),(1241,571992890495352870),(1244,563012081533165641),(1247,4685936918815998222391),(1248,9445881522749001547998),(1249,109961364504585),(1251,2089338270595290063989420543066116),(1252,76171182117838041390874820),(1254,68727664812097),(1260,50583239729157),(1261,486444291267928132),(1263,38387564164811084083363872),(1264,55528894365734),(1265,69827377856604),(1267,6510256210),(1268,8412616123095850721344),(1269,8855464076159572877366),(1270,508960090381426720),(1271,572019281995767863),(1276,4685909891719534927897),(1277,563017031214399533),(1278,9445746396066402181280),(1280,83015275585544),(1281,4649079440771954163756),(1283,8255144021),(1284,218254266122244),(1285,50583239565348),(1286,572024230469304367),(1290,8389091381),(1291,40136872591385),(1292,9408979012556504358964),(1293,68725651284021),(1294,38085258954455229361668140),(1296,14295203927),(1297,508960089106333704),(1298,508960089106333721),(1300,508960089106333764),(1302,68726725247061),(1303,4612235519709502054408),(1308,572025879736918108),(1310,1139531116745236676),(1311,122602056810528),(1312,328793011515498503),(1315,4685972942113311342617),(1317,30240126844950),(1320,391851654649405462),(1321,8389361717),(1323,9076770979996205498463),(1324,8389402677),(1325,69827377897573),(1326,563009333156831302),(1327,454903698095915033),(1328,70126220901798828529885329),(1329,9335065929424986906676),(1331,999917329071923353),(1334,125352715100269),(1336,4169401060405856100425),(1338,972895731307806868),(1339,74357239914028594649202823),(1340,68723839205401),(1342,574474001996506921287833665669),(1343,123325043930958643830816800),(1344,1013430326977044532),(1346,40135395950617),(1347,67103352950395507508256823),(1348,572019281996005446),(1349,8389304402),(1350,968391031362986036),(1351,66498779337646440899985460),(1352,1008912425845964852),(1353,414377900197355526),(1354,8523409190731657134287),(1355,76171182117838041390915780),(1356,1040455223679312073),(1357,8560320698774203703348),(1358,972895730301067411),(1362,2761029),(1364,1148541614467260563),(1365,38387490413869084560539692),(1366,572025879736737840),(1367,53330676473881),(1372,77380661380305078804144288),(1375,609138438938087785241227165704),(1376,508946894630887441),(1377,222105711337504),(1379,609136625549358370994986082329),(1380,68726255427657),(1381,131400163344478),(1382,121504558719036),(1383,9076811516241478590614),(1384,4612104896077579534380),(1385,9445872513900143747260),(1386,684630166488514613),(1387,69827377356839),(1390,572025879736934494),(1393,972894630654926900),(1395,1085494519158989007),(1397,43985364631577),(1398,8892371100950437871782),(1399,508967237542551617),(1400,495452589698654246),(1403,572019282331623472),(1405,83572884037685),(1407,1139540462862303355),(1410,562985691240636452),(1411,69823915677937673894011027),(1414,1148557008301646037),(1417,463910897484857369),(1418,3691192327),(1419,1135007166018068534),(1421,1135033556780195901),(1422,68723839180832),(1423,30226466255621554296102916),(1425,609131486839271778476485771289),(1426,38388006891177951707627582),(1427,633901773527669425848832401556),(1428,117108257235078),(1429,32946549349750620708782124),(1430,250093509938992619872183500836),(1431,77380144799408472895103136),(1434,9445818456958974992544),(1435,53332152868889),(1437,572025877454987272),(1438,105007051874326),(1439,8389042212),(1441,1787959290313637892),(1442,62124823093265),(1443,62128917159968),(1444,70126220870269782511984775),(1445,572025878931587117),(1446,56628540252182),(1447,68727060791341),(1449,508960089106317320),(1451,38083524775852071021019158),(1454,572025878663061551),(1455,4612122914325856264217),(1458,1787959290313760772),(1459,572019281996062775),(1461,69825498669118),(1462,436896997912944648),(1463,46733271146501),(1464,436900846203641888),(1465,117108257234996),(1466,125901665280017),(1467,572024229395554336),(1470,60480052568119),(1471,3173083187703512612868),(1472,4648863265240792809516),(1478,391851654649405465),(1479,62126769537056),(1480,9076811514592278274198),(1481,13422034969),(1483,62129319985199),(1484,4899151889),(1485,37480722248671019093557292),(1488,68725986951193),(1490,69825498669088),(1491,1071983720276877513),(1493,68726724984883),(1494,34088551653395),(1495,563003285440143392),(1497,69827176046639),(1498,572010485097603104),(1499,4685720721841340063769),(1500,4630904837),(1503,105559626096665),(1504,106115690905654),(1508,572025879736991852),(1509,55528558632965),(1510,3320805789321354543129),(1511,990910129817329812),(1512,38386973846481628467568700),(1513,8449622214436684669076),(1514,454910296977907737),(1516,9408979023552426025150),(1519,572025876515348512),(1521,40134322102294),(1522,4899209241),(1525,1040449725718405270),(1526,68725651234869),(1527,8389361723),(1528,9408965508355497582782),(1529,5192925804921273141655915116216513),(1530,8523368657785120546951),(1534,4990007617582904262690735348285575),(1535,68727060693037),(1536,77078356160951921304854741),(1537,33853243727977340482420752),(1539,563017030409134125),(1543,563009333827764284),(1544,2576143337577404545406726624821264),(1545,1040453574143418569),(1546,4649011904371877355596),(1547,563017030140936269),(1548,1085494519158907076),(1550,9076798001594171465878),(1554,56631425687559),(1555,2147688453),(1558,9076798001594171441305),(1559,572013782223036471),(1560,118209782145156),(1561,1157494381789184064),(1565,6778445877),(1566,68726255427661),(1569,56631627382837),(1571,59380540940324),(1575,11953868506667541897220),(1578,59380540940356),(1579,633902378027517761154866208951),(1581,77077913371533560258347208),(1582,9408924972110560370878),(1584,1139534415213011077),(1587,8523395679382884892825),(1589,30238717452295),(1590,972895723387936791),(1595,21104030036376312445122396702735024172),(1597,563003286044188704),(1599,77078097884011393944461478),(1607,7969961829224622252167),(1608,572024230267854903),(1609,633902378470248625024578281678),(1611,50583642480708),(1612,9408924967162288283820),(1613,508960090381541455),(1615,34088820334614),(1618,508960090381426753),(1619,9445872508951535780027),(1620,549493036447866899),(1621,609133602681357536392912240786),(1624,1824027674583752780),(1625,1783495277937418316),(1627,69823350824992),(1628,631424986976031819071848169606),(1630,9076798001593969074199),(1633,3394583758416736870425),(1635,72846304000439192561197189),(1636,574473094970082798742581878982),(1642,9408979014206107541697),(1643,8523395679932774531204),(1644,77078319244940828349309135),(1646,1148557009375371469),(1651,508960088569397273),(1654,2089231806845254059076751080964100),(1655,139653010940109),(1657,98531217821736868141146180),(1659,572010485164662857),(1660,563017030878896181),(1662,33853944789819433645621292),(1664,8523368657784918974599),(1665,53332622876737),(1666,8523395679932775022742),(1667,1013431426824708302),(1670,72846082639509208333557920),(1671,9335178533710866424028),(1675,55531511914569),(1680,2576145821316349601982743079600132),(1682,508960090515644448),(1687,572019281995890753),(1689,8523364153085176357047),(1692,508960090515800137),(1694,9076770979996407218326),(1697,1842020078028251140),(1698,232759931426677612220204130308),(1700,1031445275377049801),(1701,8449622216635707965641),(1709,6376087637),(1712,990910679573217413),(1714,6509764630),(1722,9445881521099398504670),(1728,4362526773),(1729,572013781216305177),(1731,139104327958615),(1733,33853944789817235360546820),(1735,9076770979996205965462),(1737,972894631594926228),(1738,9408879927867479834831),(1740,572025878461554743),(1742,9076798002144061571207),(1746,69827377856565),(1749,4686035998007800373303),(1750,1139528917520589001),(1757,35738289143833),(1758,68723839320089),(1760,572025879736934462),(1767,571992890830938160),(1776,571992890495377430),(1780,62129789599809),(1782,1040449724912705683),(1791,15301271605),(1803,123705863905296),(1810,589329584920792348176835461254),(1813,38386715538020300621275180),(1817,123709689569481),(1828,508942495712141344),(1829,72846304000435343800713412),(1831,4362280982),(1842,4686022496006085025847),(1847,1004372544080191591),(1849,1677860872),(1851,8449599694789079015572),(1853,1153060607592538165),(1854,6510157849),(1860,9335137996365679403184),(1861,77380144799411771630887057),(1862,1139534415213011092),(1864,56627264954375),(1869,47833453633555),(1875,544757998046121431976292982854),(1876,47832447000584),(1880,139103322218702),(1883,9408924968811555397777),(1887,30226134187202777844858884),(1888,4649011904371877331020),(1891,563017029335531597),(1893,10773348927598967717892),(1894,423386197419933721),(1897,1080917243191697440),(1903,309519165997522238921828179974),(1905,572019281391935567),(1906,1139534415213011140),(1908,84023517582450822507331602),(1913,38386900045993434027507756),(1914,4027015221),(1915,123709689569425),(1921,1144037465621504206),(1922,5152341173534926836468239774138518),(1926,508967237542551600),(1928,436896997912944708),(1930,60480052191254),(1933,6778429490),(1938,572024230469533775),(1939,55531042127945),(1943,8389304373),(1947,990909029500002437),(1951,572025878663061566),(1953,55528894365704),(1954,9076870068535266394247),(1955,47833655205913),(1957,463926292795433015),(1958,56629010030645),(1959,56628540211208),(1961,29017540449518823783596048),(1962,37783101318059662709833774),(1967,4827785482278566801817606686490711),(1972,70126220505421030774784055),(1978,572024230469156911),(1981,1085493418036633764),(1982,572013783363887159),(1984,55531914371117),(1986,3800267998004917886980),(1987,25993934493259411985842180),(1990,436884902143983641),(1993,56629010030614),(1994,40135395934233),(1999,69827377856572),(2000,162179173105668),(2009,563005485268770889),(2010,2576009637332894140233840362307588),(2011,68723436593188),(2012,572024229798355023),(2013,30226244885681618611650564),(2015,68725584339012),(2018,55531914567685),(2020,436891499951816712),(2021,69826370871355),(2024,4899151894),(2026,43985364615193),(2027,34637837885448),(2029,62126769553468),(2030,105010944286780),(2031,68726725271643),(2034,1157557610485874752),(2037,563012080190865453),(2039,68725987065881),(2042,88859811120689798562496517),(2044,563017031214809165),(2045,52232104517700),(2048,62129655373895),(2049,67627347927078),(2054,292768064666525749),(2057,53330676531217),(2058,53332018733109),(2059,69822679785519),(2061,1148557008100139191),(2062,5838675975),(2064,62128782958640),(2065,572019282331172911),(2066,2361467000100808409132),(2068,463918595274367001),(2072,4362510381),(2076,572025877991931983),(2079,1157564208629153856),(2080,62128782958639),(2083,68726724984891),(2085,15089896049145634947078),(2086,76473450434699700238286993),(2090,4095641094161963606038),(2093,3557171245),(2095,6778527797),(2097,51130847756321),(2109,13429788191944442880044),(2111,30226281806193013062418436),(2112,3691421701),(2114,563000536124137532),(2115,62129655373872),(2116,68726725247027),(2123,434221),(2124,46733808082977),(2132,37782363340203724858834988),(2140,132506252427473),(2144,53331481927712),(2145,6509764625),(2148,32988905979910),(2154,463922444504735799),(2155,204817),(2158,100061396803607),(2160,5704925261),(2171,19647295310230786880356356),(2178,1153061699789250623),(2190,314470926228392185669124931588),(2191,508967235126427693),(2192,252566971723193293893406220327),(2194,3557179397),(2202,553978492522766369),(2211,3557064723),(2213,47830903496711),(2215,139101174472756),(2220,139103053717710),(2224,1736791),(2225,1040457422299799716),(2227,14905541230836763295776),(2228,222105711386670),(2229,222105442885678),(2232,1031444175731146949),(2238,69825095983126),(2255,4899479577),(2274,12952436760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x298202acb430f11 0x13dc01c405d88c6 0x18627888510052 0x1c9c32286710099) (w 0xa94030404d837a 0x203475b882680f7 0x211c0ba827a810b 0x236014807b000e)) (q (w 0x1c9c23382e70095 0xe403d884700c2 0x2344268029000e 0xc240268c988097) (w 0x1c9c2b186450e36 0x1340638886809b 0xc104859d0bde 0x1c01c807b108e))) (q (q (w 0xe422804b0052 0x1acc6168d9d0499 0x782014c4d508ee 0x12741f988eb055a) (w 0x37c59e404b8a7e 0x12c46484c90052 0xc26a84770d66 0xb44413404b8d96)) (q (w 0x1faa026c87310d6 0x1861b683a31402 0xc5c4aa80050e91 0x1c6c3178f0d01de) (w 0x8d41fc8e4905ce 0x160a68d250a8e 0x36b4464828d0989 0x1ee26984770d66)))) (q (q (q (w 0x208a046c56b107d 0x3002063c00314ce 0xb1405040ef8d66 0x2c5c02183a68143) (w 0x10e43c887710da 0x2042080c7251925 0x209c43d84d50e4a 0x28542a1410788ee)) (q (w 0x2964439412d91d6 0x133c061824a825f 0x16a4182841d0d5e 0x33543928bd91382) (w 0x30e23b86b30d96 0x42c82d812d13d9 0xdb404783ad0cea 0x37c09584cf0f56))) (q (q (w 0xc23b84850d66 0x2142047c53d0872 0x2964424410ba036 0x4b66b288388257) (w 0x267c6ca91591ac1 0x2820a2c47709aa 0x290400240a1828e 0x108a002c53d029a)) (q (w 0x242452582e70302 0x19441c784cf01be 0x54600184770d66 0x393a0bac1451045) (w 0x74c712417d8666 0x9ac52582e70302 0x135468084c901be 0xc60984770d66))))) (q (q (q (q (w 0x21420a8c151046a 0x26a427c40ef81de 0x6f60508840834b 0x21aa096c12d1181) (w 0xa448f88791fba 0xc42886cb0096 0x41c5a688ce8053 0x37c08480290186)) (q (w 0x367461683990992 0xc23b86b309aa 0x3c06884f88053 0x367412d84c901ee) (w 0xc359847709aa 0x3c14280290db2 0x13542648d9d01ee 0xa600184770d66))) (q (q (w 0x1acc5a68cbd0459 0x226457788888097 0x1c7c317804b119a 0x11dc35986cb009a) (w 0x12083c0290006 0x234c44e888d0e76 0x20d20e2c83910f6 0xb9c466888919ce)) (q (w 0x1b2c02681070096 0xa40018477038a 0x22f4365804a809b 0x402025c8c110e6) (w 0x32f451240c38186 0x233c469889d169a 0x134061883910f6 0xc23b86b30096)))) (q (q (q (w 0x1dc414404b8052 0x5345c7404d906e 0x1de43c886b057e 0x233444c80051111) (w 0x1602680770b92 0x1443985c91179 0x12c36c80290e76 0x1ac1b6817e800b)) (q (w 0x21b4413804d944a 0x200203bc47710f2 0x95421c894b09c2 0x20dc41a882b1e9a) (w 0x23c42140c384ba 0x13444c408f969a 0xc23b86b3011e 0x1fa40db8bec811f))) (q (q (w 0x3845b2818f19da 0x62c5a6806b0362 0x449404788cd1136 0x1dc11a825d0186) (w 0xc5435980030df2 0xa402580051092 0x4bc0d08424800b 0x1ec60e80df025a)) (q (w 0x1acc014800509a6 0x26b443a40058006 0x6a4511402990f2 0x213c4d688971e1a) (w 0xa452581510c5e 0x30b41b6814510a2 0x1acc23b84c901be 0x267c06883cb0bfa)))))) (q (q (q (q (q (w 0xc0028c1309aa 0x22fc4d688c08053 0x3441e580291176 0xc26a8145133e) (w 0x1acc0268823000a 0x304c421800308ee 0x212442780050006 0xb9c1808324800b)) (q (w 0x8646f4862f17e2 0x20ac41486cb0872 0xa60018a671072 0x12e21c8bbf0439) (w 0x11dc35980291086 0x140858003000a 0x1de0a68be48053 0x226c41b901b1116))) (q (q (w 0xa40018a6711a6 0x37c0964029800a 0x299c359807b183a 0x2f9203dc003000a) (w 0x20c480d88850602 0x1ec01488951182 0x2964001800514ce 0x1eac4bc40059092)) (q (w 0xc07780048053 0x2332002c84914b2 0xcf45148879008a 0x1354616871d06da) (w 0x1b2c41186b30006 0x11673e800510a2 0x1ee001817510a1 0x1ec03b804d1115)))) (q (q (q (w 0xc23b86b3008a 0x116421800301de 0x222c026c30f17c9 0x11dc35988230096) (w 0xc077800314ce 0xa3c3ac8b808097 0x2e3c10c8f8d172e 0xc3c44d85a11132)) (q (w 0x20ac3e08a1901b2 0x299c025889d10fe 0x11dc37c804504c6 0x2142022c0050006) (w 0x129c8e28121066e 0x2142022c005008a 0x11426984c5051a 0x11600184770d66))) (q (q (w 0x38450b8c271f75 0x2f8c7e48c6b00c2 0x11dc24286b3043a 0x4842d5806b0006) (w 0x6f4022404b894e 0x12a030c005238a 0x14030883f0282 0x16a40d2404b9086)) (q (w 0x1043ce8a8f048a 0x2a346ce84c5081e 0x11dc35984d31826 0x12c04481bc80c3) (w 0xc02286d900c2 0x209a002c849000a 0x11dc3f9887b0706 0xd14484404589a2))))) (q (q (q (q (w 0x1417080df008a 0x47c4d340458006 0x3c06883cb10ea 0x11dc3f988271552) (w 0xa2025c6d909a2 0x2c143ba8169034e 0xdb442084850376 0x292c12e86b30136)) (q (w 0x37c022804b1212 0xa6002800305c2 0x1d46c985050205 0x4a42a28c5d07ae) (w 0xb9c014872b06c6 0x1acc022804b1212 0x134423b87f30092 0xc00282e101be))) (q (q (w 0x1417080df1fa2 0x21402140298006 0x3a021c85104ee 0x206c5548155014a) (w 0x1a402188ef106a 0xb8406f80490756 0x285c209841f0a1e 0x3a341b68a75067a)) (q (w 0x14cc6c983d7152a 0x1fcc014879d093e 0x11dc26886b30136 0x12442180050006) (w 0x3f440638003000a 0x1400182e101be 0xc00280491086 0x1c9424a8098800b)))) (q (q (q (w 0x11dc3658cdd0a7e 0x3374428402990a2 0x13545b98d928087 0x3b4a022c82308ee) (w 0x12e00285470232 0x159c1eb84d50051 0x1400188230ad2 0x34e442740298096)) (q (w 0x142a380290a4e 0x159c1eb80431cfa 0x296400180050ad2 0x159c1eb8003008a) (w 0x212473e80050ad2 0xa642180050ac6 0x2ff2021c3891c95 0x12743ce840f007a))) (q (q (w 0x36b41a98d9315c6 0xaa01ec4d3151a 0x159c1eb80291b5a 0xae00180050ad2) (w 0x1acc015803d0051 0xf5c2b1800308ee 0x212400285690ace 0x214c002c0050ac6)) (q (w 0x223c80a88ac8053 0x123c04387408057 0x8d40ea8ee90ec2 0x44d4383403d92da) (w 0xcfc0eb40458e02 0x18621c8d2e8097 0x11bc15a833f07a9 0xa742478cf70d1e))))))) (q (q (q (q (q (q (w 0x10e4290909713ce 0x37a4501890080d3 0x14034885280eb 0x6c2034c843109e) (w 0x30cc24940779766 0xac797901511ae 0x1f7a015c6630aea 0x1ee19e8161055a)) (q (w 0x16c4b8818500ed 0x2a4c347833f056a 0x425c4f3848f053a 0x7cc812405b8a96) (w 0x1a3c47482b50e02 0x16c84b89e7053a 0xac290901519ee 0x21fa02dc00500d2))) (q (q (w 0xa7444b889d00f6 0x3cbc80a848f1416 0x1a402d821508c2 0x40340ea90f680b7) (w 0x2352034d01705de 0xac84b88eb0526 0x12c247402ba102 0xac67b909713ce)) (q (w 0x14253852112da 0x19b444d402b80b6 0xcf432d83db0fbe 0x154437f8cb102c2) (w 0x225c43f803d055a 0xb1c8b58943091e 0x425c6c0873f11d6 0x854062901708c2)))) (q (q (q (w 0x16c11a802b113e 0xf1a015c005094e 0x7b4255403d942a 0xf5c2d480bc8097) (w 0xea46c78dad1a92 0x11dc56a8afb01ae 0x17bc30b813680b7 0x12a41eb40778b4e)) (q (w 0x1ee39689590e9a 0x16a042c18b11a1 0x2f3c24e8d611a66 0x16e35d847709a6) (w 0x1e2a043c01906a1 0x20b2047c55d0ac2 0x1ccc59a40998a5a 0xadc16487888137))) (q (q (w 0x1a5c8928d8a814b 0x281c244848f0dbe 0x135c26683b6817b 0x14ec047807a8187) (w 0xe2453e407b89a2 0x31e06883ca818b 0x332203fc64700fd 0x17cc1e881f70892)) (q (w 0x61c0d181b081a3 0x1584683808e81af 0xdf2077ca6701b3 0x1f6c43a410181ca) (w 0x1f6c465410390de 0x2cfa083c89f115a 0x42e7e88d4302d2 0x47e28d852f079e))))) (q (q (q (q (w 0x154c47083472049 0x3ae07584c08253 0x29fa096c72b01e9 0x39c0718d431412) (w 0x841eb40e7968e 0x2b44134021947a 0x227c00f88ca815b 0x4de1cd8800825f)) (q (w 0x516038864b18ad 0x1c020a8c1c9223d 0x34920bac6370aa2 0x21120bfc4391646) (w 0x44943b5402b8056 0x8d447580e101ca 0x42644c940e5a12e 0x63e73e8848830b))) (q (q (w 0x6861068fd71ee9 0xfea0d2c18f1045 0x1442341a9800a 0x71649c88ce836f) (w 0xf3c1ba81692095 0x148c28983ad1a8a 0x1ac5b685790afa 0x10b457541c997ca)) (q (w 0x47c52941d386de 0x7562898a70823f 0x20320ebc6b71219 0x13443988027017e) (w 0x2fc19e8ac0817f 0x39444740bf9dca 0x69414f8fd10016 0x5ee0bd888281cb)))) (q (q (q (w 0x285c06f836d1a79 0x1344772833d021e 0x1a20eec6b700d6 0x392034cde101c2) (w 0xec2070c851233e 0x408449240e58596 0xe4c81289411766 0x2854303851b164a)) (q (w 0xaa435f8da514a6 0x214c2ba87e70d7e 0x3840d280e5027e 0x15650a805481c3) (w 0x22da072c4ad1155 0x9c43e417b82f6 0x6dc07041a58016 0x1df47fa8a0881c3))) (q (q (w 0x7961c6885083c3 0x214a0f5c01b11ad 0x47a00bc39d002e 0x25bc812411f83a6) (w 0x7b650a8dc106f6 0xe200bc01701c1 0x5e07080171442 0x5a01ccbab04a5)) (q (w 0x21e200bc0e1023e 0x213a070c00b004e 0xaec4a84017802e 0x20e208fd02511c2) (w 0x208a02cc0590016 0x30c41a64017802e 0x22da0f9c6bb18c2 0x16bc4c441f784be)))))) (q (q (q (q (q (w 0x3944f48887091e 0x80e014884683f7 0x856438800510f9 0x27a44c982ad03f5) (w 0x1445941fb81ca 0x1445b421791a2 0xdb4576421d91ae 0xcf40d78a170302)) (q (w 0x185c482876f02c2 0x30ec439421f80d6 0x882114ce7d1176 0x451c52f806b184e) (w 0x425c01d422182d6 0x8a41318e7d1176 0x211c4268017043e 0x449403481fa8453))) (q (q (w 0x28e39682350146 0x40c01382db03f5 0xe740ee821f0146 0x213411488470e5a) (w 0x230a051c851002e 0x211c05180051cfa 0x87c0ee81068207 0x40c0fb839d000a)) (q (w 0x5c0518217043a 0x6047af40a383ca 0x151c35186a714be 0xb243078f9e8207) (w 0x2ecc56b81b0820f 0x1f9c05141e58d7e 0x285408f41f7907e 0x198c03581e5077a)))) (q (q (q (w 0x7dc13180a3002e 0x3d0c18d822083f7 0x24441f382eb19fa 0x7ec15f8cf902be) (w 0xef40f281f704c6 0x1afc00b866300d6 0x1cc424415f8146 0x223c002888283ef)) (q (w 0x8860af820283f7 0x8a645780051185 0x212a116c16b0789 0x2fb4116884102a6) (w 0x1ac5f281c90296 0xe7442688531092 0x57c1108f47094e 0x28e00b80a30cc6))) (q (q (w 0x317442581030df9 0x20fc42081531782 0x213442986450e4e 0x5c1ce8f470146) (w 0xb6c11084a702be 0x1f6431d832c8147 0x40943c6895111c2 0x2be057887a8207)) (q (w 0x52e164827f0071 0x57e0b1905b1f29 0x2ea0e4c6c50aad 0x40943ec81b10baa) (w 0x2e6415a916b0f22 0xddc40083711cfa 0x360c03580d702be 0x1140e487028177))))) (q (q (q (q (w 0xc743ec8a850baa 0x200405d846d0632 0x57c5f2837706e2 0x11673e806b01ae) (w 0x200412986951849 0x2ee41e980868177 0x1e443d88f95031a 0x2e6415a916b0262)) (q (w 0x43c0af80bb17ca 0x285c57583db00d6 0x57c6c180d70076 0x80c16d804500d6) (w 0x11605180170cc6 0x219c2a78e730889 0xf6c0bb806b0cc6 0xdcc57584fb1306))) (q (q (w 0x10fc51080e48177 0x13bc08587ec831b 0x1c331818d14ba 0xec76082db02be) (w 0x40a45f2815f0af6 0x13ec4c183db02ee 0x11405d837315d6 0x1efa00bc0170146)) (q (w 0x43045d28cb116e2 0x5e00b88228077 0x11647581cd1285 0xe9a01dc1470075) (w 0x28e2188523210a 0x278205dcae712b9 0x42e35f8bb315ae 0x57e49e894f074d)))) (q (q (q (w 0x11342a2814503f9 0x5163938c5b0bde 0x24a0bbc2b51de9 0x5dc3c7878d1962) (w 0x432049c1410b32 0x9c424418d8c52 0x5ee0bd88ae804f 0x230a0e4c0e51145)) (q (w 0x8740bd8005034a 0x232c00288b0834b 0x71402488a6839b 0x12442142219132) (w 0x25b400c8ebe845b 0x25240c68a0b0b0a 0x9160a086830a42 0x92e41f80811081))) (q (q (w 0x2352126c0491091 0x252127c8b5000a 0x20443740958016 0x25b45bf42539102) (w 0x44c01a8521002a 0x30200ac1411aca 0x5c4214255953a 0x7140d5884684b7)) (q (w 0x44c0a088bc8357 0x2edc44481a7012a 0x85c4a1816900d2 0x44940344095894e) (w 0x78c1264069846a 0x3ed46b241c597d6 0x2c5411a912502ee 0x1f3c0c08bb683c7)))))))) (q (q (q (q (q (q (q (w 0x221c00588ba842f 0x78c4a18c3b042e 0x80c034825b012a 0x2e6a022c045094e) (w 0x2dfc21782391e36 0x83431c90230ce6 0x2d1c0c68ba5184e 0x1a66b281410126)) (q (w 0x14253801504a6 0x58419e831e802b 0x1dec505848f10ea 0x5600b80148127) (w 0x1e6c0488e7b10e9 0x24c398850f0f4e 0x2102048c86b10e6 0x540e48091004e))) (q (q (w 0x213412d82db038a 0x3e8200ac029008a 0x6cc0c9891300be 0x9e0b181b50426) (w 0x24643a8081110d 0x1dc12b81d10fc6 0x714013884f04a6 0xb6c0b19147000a)) (q (w 0x11400b884d04b6 0x21440d58851002a 0x292c1028ea8802b 0x2dc05c402781d2) (w 0x39a022c54f029a 0x1de6b28141184e 0x16c06f8d8f22b1 0x1aec26984771aca)))) (q (q (q (w 0x360c101405b842a 0x425c03440938036 0x6c00a809300d3 0x21fc040886c812b) (w 0x68c11b87908173 0x4947c090c31e36 0x451c62383e5134e 0x5ac62185a31d22)) (q (w 0x213c05c801f0122 0x6a40498485012a 0x227a048c017002a 0x24c00d809100b6) (w 0x211c00b80150352 0x914456405b8036 0x1a2048c0031b06 0x5402d8091094e))) (q (q (w 0x9141294093802e 0x16c04880030126 0x1a2049c017002a 0x80a034c0770122) (w 0x20203bc4a70126 0x1d3c057848100d2 0x16c001809100ee 0x16e16d8015002e)) (q (w 0x2252034c0030901 0x93403bc87f03fe 0x640988a0a8103 0x6c072409196de) (w 0x24e1c2817b000e 0x2aac58f89ab0bb9 0x25b424585190a56 0x18f42ec4095816a))))) (q (q (q (q (w 0x41fc3a486930f1a 0x6346138051012a 0x5dc84b810d0226 0x6541e4834e80a3) (w 0x2563c690250f62 0x2540c3900305ad 0x61412580910c62 0x360c37c84a700a2)) (q (w 0x2040e48177212e 0x271c4f040518126 0x3c6c8a390631f0a 0x5ac2d18fc50ef6) (w 0x72484b817700a2 0x7ea028c0930102 0x129c0288081834a 0x5c02d82db0126))) (q (q (w 0x7cc44b4015802a 0x22b2028c89110da 0x1444f88c30092 0x246003820280b7) (w 0x278a00ac01510a1 0x23845b5839307da 0x1444f409392a2 0xc45640959126)) (q (w 0x39e291885481cb 0x44e43f801d10d9 0x2104092c01d107d 0x58e08988948263) (w 0x5de438804910dd 0x7444180491101 0x124423417782ee 0x616001885282f7)))) (q (q (q (w 0x61e00b817b1085 0x3fc85482191559 0x47412b839b02d6 0xafc50d85290296) (w 0x9520c9c845031b 0x7442041958712 0x4c600b81308347 0x40c7fc90411259)) (q (w 0x52c35f863115ba 0x6544264103942a 0x198c26b86f91096 0x4c41248103107e) (w 0x21140c988470aea 0x2eda081c015030e 0x1564a18055034e 0x52c0819081012e))) (q (q (w 0x155a04bc0150d7e 0x25443ec8d5b0c6e 0x40e812878d11c2 0x2ab44a08ff91259) (w 0x58c081820d0c72 0x40e50a814b0d7e 0x52c840901700a9 0x22440c6810300ab)) (q (w 0x5c2ba8187012e 0x1d0c0524097802a 0x42c4d39147078a 0x2124861884b02d6) (w 0x28540fb884f003e 0x2d40f686d4814b 0x2824086837d0472 0x152c659857b0f72)))))) (q (q (q (q (q (w 0x17c02b89411ff2 0x40940f28639141a 0x26b450a814b0126 0x212402bc6bf02ea) (w 0x24e02a81f7014a 0x310c6238b6b1655 0x3edc08f90251f72 0x1afc0b5810b020e)) (q (w 0x147c0a580bc814b 0x15c03980a5108a 0x5c049884900e6 0x5402a8097002a) (w 0x114a02bc0171086 0x3edc08f81290c1a 0x6ec08581070fc6 0xafc09b407382d6))) (q (q (w 0x21d400e88868127 0x3fa04bc84f003e 0xb6c04b40a58296 0x17c0f0407380e6) (w 0x37043e28ca90e92 0xf43c6878f0f12 0xaa480e8093142a 0x3fe47a9405f8d7e)) (q (w 0x18e4506855500ca 0x4a402f83470342 0xaa480e8a150126 0x15d403989ad0d7e) (w 0x3b8c81c4027804e 0x9c8b0405f8aaa 0x5c00a80571086 0x15401e8f3e804f)))) (q (q (q (w 0x9c4248b5d008a 0x80c013c01500ae 0x209434882a8807b 0x212c00f884e808b) (w 0x210c00380e506ae 0x5c00a8027007a 0x17fc0918d4a80ab 0x294c01c81610a1e)) (q (w 0x26b44258359167e 0x54165800701ca 0x210c02a8027007a 0x208c00a812b002e) (w 0x5e00380ec802b 0x125c060847f0e89 0x24a2013c4d70d6e 0xe640e8b4d18da))) (q (q (w 0x26a01ec22f1ae9 0xab40ed405582ae 0xb5a02bc0831d12 0x159401e40738d1e) (w 0xf63938105089a 0x24e26a84771a09 0x5442880f91091 0xefc20a8f02812f)) (q (w 0xe24609835b1e6e 0x32dc15e90c8816b 0x135426d802a817b 0x3cdc42d840e8183) (w 0x299c2b78f030a0e 0x34f40028c8f1652 0x5407e84771b1e 0x51c05e40ed8d76))))) (q (q (q (q (w 0x1aec07e83a90066 0x127a019c0ed002a 0x2fd459480bd9e06 0x363c53380050066) (w 0x1aec00a80fd08ee 0x2112019c841050e 0x21244208033202a 0x3b6105823e8067)) (q (w 0x52019c0330051 0xce42480330182 0x212c07e8b9101dd 0x21447978845134e) (w 0x136415e808d0d76 0x213a046c0150066 0x3ac406d884d1cde 0x30c1aa831f1ef6))) (q (q (w 0x213a060c015099a 0x41ec82689711e4a 0xa7419f850f0a32 0x211406088431326) (w 0x1a440b081f30fca 0x245c12b884b0e8e 0x202482f811d2062 0xaf407686051c2e)) (q (w 0x1b6412386bb01fa 0x5401984d9011a 0xce42084a70406 0x279a03cc07903b1) (w 0x62c4229081125e 0xc441f80150212 0x20fa046c4a7002a 0xe2046c08d1bfe)))) (q (q (q (w 0x23442640398c62 0x2e9c1b5408d9092 0x140c677842103ea 0x2407d84af19ae) (w 0x261c486b709b6 0x212c2f4816b07c1 0xd7406f8a4b0302 0x3441e18503067a)) (q (w 0x2d41c486b70be6 0x2403c8ded001e 0x30600a800509b6 0x106442584611089) (w 0x212400a800509b6 0x37b400780b50182 0x1426d800900f2 0x1e6046883f002a))) (q (q (w 0x55c399813312c9 0x23600a803300f2 0x213c26d80391099 0x3e442886bf011a) (w 0x20fc019801500f2 0x3a046c4a70406 0x37b426d87fb198e 0x2d654c8e33002a)) (q (w 0xcf442587ef10a1 0x2d44278419070e 0x5407c800509b6 0x23454c8e330066) (w 0xcc00a828300f2 0x1a840658ad280f3 0x2ca41d4800f0d36 0x37fc06f8411018e))))))) (q (q (q (q (q (q (w 0x11dc07c8005169a 0xcc39787a9002a 0xaa046c84d00f2 0x1354046402b80f2) (w 0x214407c88490056 0x212203cc033002a 0xcc00a89a500aa 0x3cbc422405580f2)) (q (w 0x80c02a8079011b 0xe44274055894e 0x212201cc055109a 0xe426a84d90056) (w 0x20fc2538203002a 0x363c05e80928073 0x340459486b7000a 0x5426a803908ee))) (q (q (w 0x3c0638dfe80ab 0x11dc680805501ee 0x15d400a84d50072 0x15404b803280ab) (w 0x34344d6884e80f3 0x2e4406c83d71096 0x363c049875d1092 0x135401c86b70066)) (q (w 0x1e402a8477002a 0x27f4399884e816b 0xd8442583d7135a 0x3c0ab8a95018e) (w 0xcc05a80f71092 0x135401c84771a02 0xe603c8055002a 0x23401980970056)))) (q (q (q (w 0xca015c83f0072 0xae00a802b0506 0xac019ca21108d 0xae01588468073) (w 0x210c42686b118fd 0xc4425405590a6 0x1f9c01c40799086 0x227c01888ca811b)) (q (w 0x236046883e812f 0x23604691610055 0x3a2c3fa8155165d 0x12d41eb40b58e4e) (w 0x2f63938ab9165e 0x3064248a590071 0x24441cd852f0149 0x269c03c40a58596))) (q (q (w 0x30e00a80390596 0xe6c55682eb0815 0x24041658da51222 0x29442940c78432) (w 0x29601c82cb134e 0x2d2065c6051011 0x29406580b589be 0x232052c0150182)) (q (w 0x213c0528015037e 0x3065298038814b 0x7bc3e184831411 0x1d45c08239085a) (w 0x418c0b4811d122e 0x31c060851b0a5e 0x98c4808219171e 0x29402280c3011a))))) (q (q (q (q (w 0x540df80390596 0xac0038845011a 0xae2a38a86802b 0x2f4201cc2ef086d) (w 0x32dc5d2803b22d2 0x51c03c85850862 0x25dc8ac83ff0a1e 0x214c022c01510a2)) (q (w 0x16b42d58841000a 0xe445e4075802a 0x1d444288731186 0x14dc53184d50176) (w 0x16b44288977000a 0xe3c25d4075802a 0x2352046c6b71a02 0x143c0228097194a))) (q (q (w 0x11600a800512ee 0x222c21c81190b09 0x25dc287804510fe 0x22f2022c0150b5a) (w 0x21cc46188bf13de 0x16ac03a8045110a 0x23453180310b5a 0xd94428897722b2)) (q (w 0x5400284d508ee 0x1d02022c0150502 0x1d8c3b082110286 0xddc11d80b301e2) (w 0x30bc31e89b304de 0xbbc13c863b0316 0x116022803280eb 0x3204bc0150485)))) (q (q (q (w 0x4472006c2ef027e 0x18dc148803f1a42 0x45f45c68bad04de 0x3a417789031b9e) (w 0x11a01fc2190372 0xd6426e85f1152e 0x105a023c0150b4e 0x18c4177890301be)) (q (w 0x2e0058840814b 0x45a48b340b39092 0x160c4ef820f0076 0x5443c843909ce) (w 0x10cc27589248177 0x2a241d391711ff6 0x131c0eb836d0722 0x393c00780df14ee))) (q (q (w 0x33c047833d06be 0x318429d84d11dca 0x11dc05d88731d1a 0x5443c801b042a) (w 0x30602288228177 0x134c01090c31011 0x546d683590082 0x8408b40c39086)) (q (w 0x36b41ac804109a6 0xba063c0150092 0x33c04782210d6e 0x3a3429d84d1014a) (w 0x31c44d889500ee 0x30413e80c300b6 0xbe00a8851090a 0x2b402084d3191d)))))) (q (q (q (q (q (w 0x5423b85ab1056 0x31c861880c80b7 0x1042698c8f0042 0x5423b8dad06b2) (w 0x198c01680b88043 0x16c010886d000a 0x54428802f008a 0x10d40a8843c8083)) (q (w 0x37a465b8b8f15ee 0x18c418782191f96 0x22443f4077802a 0x2264020889b00ee) (w 0x144374886d112a 0xbc02d8021012a 0x6c02284850b56 0x302010c01510a2))) (q (q (w 0x5fa017c0211cfa 0x1a8c1dd40418282 0x453c56987670dee 0x5840068885207e) (w 0x14600a86171626 0x221202dc0150099 0x144439805b0112 0x1ec10f88c3117a)) (q (w 0x1401080c1005e 0x2ca028c01510a2 0x840608851001a 0x13405d4077805e) (w 0x7cc442404d802a 0x2a42026c04d10d6 0x2fc070407b802a 0x11403b804d00f6)))) (q (q (q (w 0x214401080c1005e 0x21410a404580a2 0x8640f981dd150a 0x11412780810452) (w 0x84060802f00a2 0xcc428801b000a 0xbb461385c68043 0x2e3c7c6828f0582)) (q (w 0x12142da814d0432 0x329a017c01b105e 0x4712019c01505a6 0x1afc4e64045802a) (w 0x2c6a026c8410042 0x23844888547150e 0x45c2028c2ef0db2 0x34040078b07011a))) (q (q (w 0xd9438e84d508ee 0x25dc2878051002a 0x14600a802109aa 0x5542cb85eb1599) (w 0x129445a8815089a 0x23842a384df1b82 0x17ac223407785de 0x2a045e983d700ee)) (q (w 0x144457889309be 0x1340188b730042 0x82026c841002a 0x584130405180da) (w 0x60c4d981ad0466 0xab4159804b0956 0x25447be82a10652 0x12e00a82ef0d7e))))) (q (q (q (q (w 0x2a041eb83ff0cc6 0x8426f8b7317a6 0x3d5433a4077802a 0xc946e7832b0566) (w 0x151c2a986390432 0x1cd447089510096 0xffc37c86d900ee 0x2dcc5e98a8107ae)) (q (w 0x84028884909be 0x134420801505de 0x1852026c0451046 0x28a028c6e505da) (w 0x1fc43fc879902ba 0x15240c882ed0c82 0x43541b98af10a9a 0x57407340778316))) (q (q (w 0x1a142ff86e10dbe 0x67435e867b03ce 0x19141ff84131972 0x1f2441081fd0d62) (w 0x17bc41e8c5b131a 0x1dc4268853002a 0x80c253803104c6 0x28a03bc6630042)) (q (w 0x19043f887990faa 0x15342a4819112de 0x62c86a837315e2 0x204c2e1826080f7) (w 0x17fc37086df055a 0xa5c35e867b0d0a 0x106c2098cb9072a 0x7f4358864506da)))) (q (q (q (w 0x17bc62d898d1042 0x223c03d8889107a 0x2dcc131866300ee 0x80c25380310b5a) (w 0x3aa03bc0150042 0x1f0c3df806312aa 0x3a9a03dcf1116a6 0x153464d836f0a1e)) (q (w 0x181c03d8bb90dae 0x10e40ea8bff0db6 0x12142d5884f0432 0x80c128807716e6) (w 0x1de00a8021009a 0x1dc03dc01512d5 0x385c05e885280ef 0x21622684df094a))) (q (q (w 0x21442981451099 0x2f4c1eb84a70062 0x545408b7309be 0x1c9c0338888810b) (w 0x2144478565028a 0xf5c25380310b5a 0x2a045b984df17a6 0x1443714031802a)) (q (w 0x165c28782c51fb6 0x3f6a028c8091dee 0x385c0284067858a 0x214c2b2884f16ea) (w 0x137c5e983d707fe 0xc40108a8116e6 0x80c03b884904a2 0x16b44208015009a))))))))) (q (q (q (q (q (q (q (q (w 0x213a018c823002a 0xbbc101404d84fa 0x14601082c51b76 0x1de429803d1099) (w 0xc2042c16f11d9 0xfc01b405180a2 0x8413e884f006f 0x8a01fc8f9029a)) (q (w 0x17bc46186b10c8a 0xabc03b8023802a 0x23e40a6864f0bde 0xdc427803f2052) (w 0x8402888f9029a 0x71c608403f8062 0x62c5898f4f01ae 0x27c1a8405180d6))) (q (q (w 0x3f5400c83e31d96 0x2c4c7a78051013a 0x5435f806b0316 0x1465f2804c8033) (w 0x211c420809b1091 0x146028813b0282 0x213a00cc01917c9 0x38ac63b405180a2)) (q (w 0x2e944f1828917de 0x16ac5bb85930a4e 0x1de02880210d7e 0x1dc046c22d1091) (w 0x9b43db810080ef 0x182449e86950f0a 0xbd45e485dd0bb2 0x62c6e0863105e6)))) (q (q (q (w 0x504046408f9166 0x144047807780ee 0x211a046c2030042 0x1de018803f00ee) (w 0x128c23d80cf1ced 0x141fb88151692 0x27242e28a97168a 0x458c2f8816110a6)) (q (w 0x169c03b809506b2 0x14433186d9011a 0x540108031007e 0x2f242c785d880ef) (w 0x62c589863102c2 0x17ec0108051109a 0x14403b839d0cc6 0x362046c031007e))) (q (q (w 0x21242688acf1722 0x1adc020810f01be 0x211c028806b08ee 0xc401f8077011a) (w 0x3d1c02640418406 0x291c60b912080a3 0x3a402789f90a9e 0x17c4042404f8d7e)) (q (w 0x11c4214077912a 0x1b644268077008f 0x14402f804f0cc6 0x840b880e922fa) (w 0x13e01880411e8e 0x3e4c78a91051d99 0x54c39488990316 0x213c00f812f10fe))))) (q (q (q (q (w 0x7e07484a70b56 0x1460188b370081 0x129c011814510a5 0x40a4426839d109e) (w 0x10401f8051003e 0x35200fc04f0062 0x18d434887d513f6 0x62c78a826f04da)) (q (w 0x3054336402381d2 0xf642ff862f1fbe 0x2b1c4e485c504e2 0x230c1ac85f10d62) (w 0x198c01086d9112a 0x8c42680470b4e 0x10401f86d900a2 0x198c02780210062))) (q (q (w 0xc40208f47003e 0x142458b8acc803f 0x1b644138277042a 0x541404031802a) (w 0x20fc020c823007f 0x20fa027c01f008f 0x5040e0401f803e 0x841d7804c80a3)) (q (w 0x13600a80888043 0x7c010805f9082 0x16c02f4021809e 0x7e027801f0042) (w 0x8644d81470235 0xae177802b11c1 0x37b454d8009001d 0x2600a85f50b4e)))) (q (q (q (w 0x2132027c0a110a1 0x80c26d80778072 0x2641f85750012 0x18bc12c8aff1921) (w 0x21613a84b3120a 0xdf407887690f79 0x18ec2e8823d184a 0x1d461789b304de)) (q (w 0x226177818b04f2 0xee0a3803b1585 0x21433180891099 0x80c00a801f0c2e) (w 0xc0278009107e 0x264118847003e 0xc26d841900ed 0x244118203003e))) (q (q (w 0x7c4224077908e 0x21401d8020810b 0x2403b82ef16d6 0x208c03d883f0406) (w 0x3df47b489068013 0x26fc48385ef05de 0x7c4308dab10a2 0x7c2538069094e)) (q (w 0x8642c540218012 0xbbc4288d8700d3 0x8442f83fd1b56 0x8600f80030012) (w 0x7c25385ad0e9d 0x840048823002a 0x8600f81848013 0x20fc004873f0109)))))) (q (q (q (q (q (w 0x1de19e8fbe8013 0x2361778f7d02b5 0x97c047c4d90071 0x228c072808d10a2) (w 0x20b42d688810012 0x97a046c015003e 0xcc0e186490966 0x20f400f88510e5a)) (q (w 0xa6c1504033802a 0x23417788a70066 0x228c2d6888101ca 0x2400f882d1152) (w 0x54120408d802a 0x26e00a8172812b 0x453a04ec01502f1 0x54305409f802a))) (q (q (w 0x2b600a871c8147 0x15b2059c0150f0d 0x5409040b9802a 0x2fe00a8a8c8177) (w 0x4e2060c01512ed 0x5425e40c3802a 0x32e00a865e818f 0x20f2067c01501a5)) (q (w 0x5453140d1802a 0x35600a8a8081a7 0x16b206bc01516e5 0x5401640d9802a) (w 0x36e00a830e805b 0x1d2a00ac015089d 0x136c01c40e185de 0x23c03a889481cf)))) (q (q (q (w 0x234003884701ce 0x23e06c88410012 0xe426b80751055 0x20c415380591052) (w 0x1c004801f011e 0x2440464059811a 0x24424405980b2 0x136401c802880eb)) (q (w 0xca41dc402980f6 0x9e431e863b1366 0x12043a786bf05de 0x3640c58003000e) (w 0x16403a8029003e 0x2132014c823011a 0xb0c15d40338066 0xa8447089510566))) (q (q (w 0x1b6458d82a080b3 0x79c0ce408f85de 0x18bc2f28f4500b2 0x169c2f786b712a2) (w 0x1d401982ef011e 0x23400382030052 0x1c42380d91082 0xbd467e408f811a)) (q (w 0xd9c31783d912a2 0x17fc04e876f0196 0x2fbc4f182270512 0x20bc35f84bf0132) (w 0x17bc01e80071076 0xcc04788350b4e 0xa4046801f0b56 0x1c12014c84f00ea))))) (q (q (q (q (w 0x2272019c6c509da 0x424228400d801a 0x7c064403d8052 0x23e763892c811b) (w 0xa2a005c00b10a1 0x2fca048c1090a62 0x14b44f185ff0f4e 0x29a04cc45f0e66)) (q (w 0x210204ec48f0512 0x7c00188450132 0x24410185f5097e 0xa4253803d00ea) (w 0x26600580748123 0x6444840a7807a 0x23a00cc01f0b56 0x2384134863b0d2e))) (q (q (w 0x23e0c586bf12a2 0xbd4296809d13c5 0x16ac00c808f05e6 0x244253803d0012) (w 0x6605386bf0052 0xf600f83ef0195 0xf6460c80771249 0x25040e1809707ae)) (q (w 0xf601e862f0c92 0x1ac59d852d1985 0x24442140779132 0x129c004803c811f) (w 0x1adc57380d10b4e 0x1dc047806b1676 0x2440538019010a 0x23425382030052)))) (q (q (q (w 0x249200cc83f109e 0x356c203869321c2 0x18c440e89290bb2 0x295c47440298316) (w 0x2c5476f403d88d6 0x66203bc52d145a 0x27644b6848900e6 0x644f7884c80e7)) (q (w 0x210a047c0750016 0x1d437c8027804e 0x1ca048c0190cc6 0x3f6c07082b10582) (w 0xbbc004801f108a 0x23c04880190432 0x86417785e080e7 0x1ce0398098811f))) (q (q (w 0x246109820d0f19 0x6433180271635 0x18c5dc8380812f 0x8f404b81990002) (w 0x1b6c1c984f50d32 0x57419587bd0f8a 0x3f6c7f583250566 0x238455686390a8e)) (q (w 0x198c2d589510e6a 0x1b6403a84a70df2 0x399410c82ef062a 0x600c80730d7e) (w 0x7c42280291099 0xa600c84a70012 0xa2031c07701e5 0x198c03a86f9004e))))))) (q (q (q (q (q (q (w 0x199c55f40278032 0x2c943178fdf0cca 0x1afc517895111c2 0x19ac0438cf280eb) (w 0x2a140d787b10f76 0x1b7c5a782670f1a 0xbcc384851b021e 0x6845178b3b00ea)) (q (w 0x220406c882d00d6 0x129c004801f0b56 0x173c03980010d7e 0x6401486b70b4e) (w 0x1ec411401f804e 0x6844dc806280ef 0xbcc0358b3b0d7e 0x7c03b806b00ea))) (q (q (w 0xa42d386b7004e 0x6403984a70012 0x20fc010808d0002 0x26411803f0003) (w 0x80200cc001005a 0x2c7435f85ab058a 0x36c0428cb717be 0x14a40e5401f8002)) (q (w 0x1d241e98be508e2 0x7c10c89130b56 0x1e343b987af0136 0x2f7c65b8c270f12) (w 0x36c2d58009163a 0x640108001010a 0x6000804d1082 0x20fa004c039107d)))) (q (q (q (w 0x6642688410056 0x2626a80091081 0x1adc1c78a3f1859 0x456408c850f109a) (w 0x20fa004c0090182 0x2104000884b03e2 0x13f42e7809301be 0x2442884f90032)) (q (w 0x11dc06b80c109aa 0x2642488471046 0x211200cc5f300b9 0x2abc41f40098012) (w 0x21240048841003f 0x405d80408013 0x2642480090043 0x3dc00780bf1085))) (q (q (w 0x2d9c426400f81f6 0x3c14049402780f2 0x135406084770d6e 0xa4013883e8053) (w 0x3c00488230df2 0x319c426400f9046 0x34e4030836d0a8e 0x143c19e800f1452)) (q (w 0x2441180c1015a 0x21244238845003e 0x8442440099082 0xec42140098012) (w 0x224404884d0032 0x213c41f82ef2026 0x16345e8400f9046 0x1f3464840198ae2))))) (q (q (q (q (w 0xcc793868f11d2 0x212200fc2ef0a56 0xbbc034400f801e 0x1404424883f001e) (w 0x212a007c8410012 0x642c240218002 0xfc41985210eb2 0x2ed465b8d030aa2)) (q (w 0xb200cc00101b6 0x300a013c0db18f6 0x2ebc0378a391f66 0xb4425851f16be) (w 0x36c5da80270aa2 0x3c00480190002 0x2642388411092 0x400480bb0089))) (q (q (w 0x180c4ed40099092 0x1b4004400f8692 0x211451080088033 0x2600c8009000e) (w 0x240c528905503e1 0x212200cc0e905de 0x11cc59640098012 0x2cc0b68bcb0d32)) (q (w 0x1ac1bf40278e92 0x11d474d81110896 0x20a014d14b01c6 0xf5c85c859f01ba) (w 0x354181403b9d62 0x17626c847701ae 0x21c423b84d10061 0x213403f803a8063)))) (q (q (q (w 0xee26c872d0e9a 0x3f144cf868d059d 0x4600484d90022 0x136401c803b109d) (w 0x214441182ef0012 0xfc41f403b908e 0xee01d804680c3 0x3e1a023cac91085)) (q (w 0x6b44d98013006a 0x7c410581830362 0xec177802b00b2 0x2426c80610042) (w 0x4e03d8823108e 0x423b80b91955 0x4e00988228057 0x17cc1c480571991))) (q (q (w 0x2422f84d70092 0xe4428884d0002 0x210a01ac00909ae 0xe4426800d03ba) (w 0x332006c00909a2 0xcc64b40398292 0xd0c0f48571088a 0xe4421806b17aa)) (q (w 0x15d401a800d108a 0xbbc01080130012 0xbbc6de8012801b 0xb441f400d801a) (w 0x22019c013001a 0x145c1e940358662 0xe661e837908a6 0x88c54e86a9072d)))))) (q (q (q (q (q (w 0x135c2f980c50712 0xec01c884c8077 0x2f7c65b8c270f1a 0x2401a883f01b6) (w 0x2b4201cc6bf180e 0x4fc488839b17be 0x21b40358b3b162e 0x36c5c9403b8db2)) (q (w 0x8435f8c070076 0x8400980390026 0x2c006c033001a 0x10c42640338012) (w 0x123c237833d08a6 0x14b41448a8b17de 0x1afc004845f09ae 0x840198035187a))) (q (q (w 0x1ccc03e8b34806b 0x2401cc841108a 0x4c00680351086 0xec02380208077) (w 0x5da019c0350066 0xe40894035873a 0x340098009006a 0x151c56540358066)) (q (w 0x89468786870d7a 0xf5c0e780c70c3a 0x435c3d3880f1d62 0x2426b845f0e9a) (w 0x345c28c84448073 0x7a42b8803ba1ae 0x27a4021c06b17aa 0x15d444680390226)))) (q (q (q (w 0x400480211fca 0x20c3d3879a8073 0xe7400e887b013e 0xd401c80091fca) (w 0x76009800d0066 0x7408983430085 0xcc00680090aea 0x7600980350042)) (q (w 0x49201cc00d1081 0xea021c009073a 0x44c1a18bd502be 0x7461e80390086) (w 0x4c0048575006a 0x211c019800d0042 0x17545c6400d909e 0x240c1778a4703e2))) (q (q (w 0x3486e8021107e 0x4e006884102ca 0x6601080190019 0xe2c4b88e2b193d) (w 0x4545a5883f0042 0x45f435f85a30626 0x3200ec00d0042 0x1554025403382ca)) (q (w 0x35c41f800d1b32 0xcc02083150516 0xd60068007108a 0x45477980b7004d) (w 0x1afc01085a30626 0x9e3c68789001a 0x1ef401380290461 0x348a5878f0f12))))) (q (q (q (q (w 0x301c06d8cb717be 0x4c00c80210d7e 0x660198035062a 0x17cc1fa402780ee) (w 0x210c232815909ba 0x3aa4032806b1012 0x1b6425386f9109a 0x20fc00080090e66)) (q (w 0x3400990dd003a 0xcc013884500be 0x213c00680070032 0x37c01e848c800f) (w 0xb041c384c1067a 0x3f6c0088e3301c2 0x2426c8a990432 0x3635b800705de))) (q (q (w 0x121c31b892511d1 0x7c093800f192e 0x213400688430686 0x13641778845014a) (w 0x211c41f882301a6 0x1c00485751096 0x1b6a006c00110a2 0x864192832b14da)) (q (w 0xbbc00388e10a8e 0x1b6439a80010012 0x1be418a80070cc6 0x42a4437400f801a) (w 0x18e431b82b30586 0x278c5e48f9f0062 0x1c331800913d6 0xfc0078001001a)))) (q (q (q (w 0x23c003400d9046 0x32007c83f001a 0x1a006c00f005a 0x3400780db004a) (w 0x20fc004800b001b 0x3c2858840801f 0x1a004c00d0012 0x24003c02114b6)) (q (w 0x20ea003c00702ca 0x80a004c82f000a 0x214400d800d800e 0x260038008801f) (w 0x46003800f0309 0x432009c00710a5 0x1a545ab4019827a 0x180460784f303be))) (q (q (w 0xae4823401d800e 0x9e00380e4803f 0x9c00781bd1091 0x7e4213400f808a) (w 0x28c31683b50d0e 0x192c66c88fd0622 0x36439380b500e2 0x33c1eb85651c66)) (q (w 0x6c427800101aa 0x3c2ba8933036e 0x208c01f88430026 0xb345ab400f804e) (w 0x300c1ef86e52112 0x149c5d08fef0806 0xaac1718aaf10a2 0x3c05d801b01d2)))))))) (q (q (q (q (q (q (w 0x2f32014c001000e 0x3fbc2f384030a92 0x21d405781411742 0x1400780bb0052) (w 0xa642480010026 0x284014802d001d 0x2124014804d1082 0xc647c887a8053)) (q (w 0x20fc4258b7d00a9 0x19340cf8001000e 0x189419c85a90c5e 0x29e4191820905ce) (w 0x5ec00d8031058a 0x439380f50276 0x213c0148013001e 0x21040ac88088063))) (q (q (w 0x4ec054811100ca 0x213c024872701ea 0xa4009800f0062 0x146c05585d68063) (w 0x18bc2d183130d32 0x2134361829517de 0xb9c3128b810672 0x309c19182090416)) (q (w 0x2c7442582c514f2 0x1240078847005a 0xc439380db04c6 0x400380130052) (w 0xa401881a3109e 0x3e00380e51086 0x21240db801b009d 0x63c03b80298026)))) (q (q (q (w 0xc600380e5001e 0x42e405e819b1c2d 0x214441180d509be 0x4c013800d0036) (w 0x270c0d840338062 0x70c26582090456 0x151c7af8181032e 0x1c6c1eb86a30da6)) (q (w 0x25432286710dfa 0x1da01ac0710e4e 0x42417b40338066 0x20fc03580e90222) (w 0x1acc0154039801a 0x3a015c4d10ac6 0x212a01cc0330072 0x1c016884d0116))) (q (q (w 0x16cc016403b8002 0xe74006803b006a 0x4c00780330212 0x43a01ac0310072) (w 0x424015806b0152 0x3c00980e5073a 0x17c00380330062 0x2142007c84f006a)) (q (w 0x1405d802f0162 0xae00083150212 0xac1148037087d 0x2c410a402b800e) (w 0x140158873015e 0xa4072402b800e 0x35c0044029800e 0x4391801b164e))))) (q (q (q (q (w 0x8416282fe8013 0x24428882309ba 0xa4007866309ba 0x2601388430026) (w 0x1c05d80b103d5 0x2400788c30002 0x2ec114401b800e 0xbe0038001004f)) (q (w 0x3c00d802d0055 0xbc445d402d8012 0xa3c13180b1026a 0x36c5c78219064a) (w 0xb40008007005e 0x6c004800f0056 0xae01b883e8037 0x240078575001a))) (q (q (w 0x42004c01b0022 0x2406d800f004a 0x732004c00701ca 0x22e2008c0070002) (w 0x2c34003883b01a6 0x6e428825f094e 0x17419e8c5511a1 0x30c45c84df14ea)) (q (w 0x1c00880e51076 0x6c0088601036e 0x1c007802901ca 0xb0c25c8066804b) (w 0xf3406b84df040e 0x8643009087124e 0xb600d88231e96 0x209c26f8b1705fd)))) (q (q (q (w 0x8400d86d9005a 0xa4004800f004a 0x5f200dc00701ca 0x6c40c48183027e) (w 0x1c035821910fa 0x1412f821c804b 0x160b28025000e 0xf340298a1d124d)) (q (w 0x6c40b3818b0306 0x1ac10c82150366 0x1400880070c02 0x442ba802a8023) (w 0x24007801b000a 0x5c41740058052 0x544288b0d007e 0x394014800f0026))) (q (q (w 0x1402d8007000a 0x2603b80058012 0x28743e8814f0cd9 0x1804106821b0122) (w 0x28840724011800e 0x560038009005e 0x400380270011 0x6e0028840802f)) (q (w 0x4417e90011719 0x18040028213041a 0x313a008c007001e 0x6e42f38441154a) (w 0x7400890870cea 0x8c00f80118032 0x140108601166e 0xbc0748015001e)))))) (q (q (w 0x6641f80070012 0x7600780510011 0x74012c04d1109 0x5c00c8015000a) (w 0x2459b8874802f 0xd043e340018002 0x28941b980010c02 0x74c03581d50872)) (w 0x6003800f0012 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,6715177846115851206729),(1,2089172),(2,688193),(3,127),(4,688152),(5,123703380148279),(6,86),(7,917588),(8,93546427848870528976703808887465405828396682662060054),(9,254),(10,15033401428),(11,15033073736),(13,1572948),(15,8389492795),(16,100),(17,311998673001206865689317924889),(18,123157584019520),(23,15033090073),(38,1581239),(64,567521729212760128),(87,117659959001142),(114,14228111444),(150,9408852904619508506784),(969,9663881238),(1854,6510157849),(1876,47832447000584),(1955,47833655205913),(2158,100061396803607)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2749055 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x540008ea910e5 0x2400b802f00d6 0x2473e80168003 0x60008005004a) (w 0x204253800b015d 0x1c0008575000a 0x3a401180108017 0x42ba800510fa)) (q (w 0x18040068009003e 0x1c005800f0042 0x56486e8792800b 0x6c0028843025a) (w 0x34004800101ca 0x3d1c41f4001800e 0x6004800d0002 0x1214000804d0035))) (w 0x400180128003 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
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
  intro h10 h14 h15 h20 h28 h44 h52 h58 h59 h60 h64 h79 h92 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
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
  have u84 := (R u20 Z989 20)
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
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1168 85),(R u37 Z1959 37),Z2764⟩,⟨⟨(R Z193 u84 84),Z4068,(R Z193 u84 84),(R Z193 u84 84)⟩,(R u92 Z1423 92),(R u121 Z2109 121),Z2906⟩,⟨Z558,(R Z1579 u15 15),(R u101 Z2311 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z936,(R Z1791 u33 33),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3917,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1216,(R u101 Z1998 101),Z2795⟩,⟨⟨Z396,Z4114,Z396,Z396⟩,(R u85 Z1482 85),(R Z2167 u122 122),(R u121 Z2938 121)⟩,⟨(R u14 Z625 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u14 Z2342 14),Z3292⟩,⟨(R (R Z985 u81 81) u84 84),Z1822,Z2488,Z3608⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3966 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u121 Z1265 121),Z2033,(R Z2830 u53 53)⟩,⟨⟨(R u65 Z443 65),Z4139,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u14 Z1514 14),Z2214,(R u57 Z3111 57)⟩,⟨(R u14 Z790 14),Z1724,(R Z2377 u78 78),Z3319⟩,⟨(R u85 Z1066 85),Z1867,Z2583,Z3663⟩⟩,⟨⟨⟨Z156,Z4042,Z156,Z156⟩,(R Z1339 u122 122),Z2055,(R Z2858 u117 117)⟩,⟨Z515,(R Z1550 u78 78),Z2264,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z883,Z1756,Z2413,Z3424⟩,⟨(R u85 Z1111 85),(R u37 Z1909 37),Z2639,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3897 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1182,(R u37 Z1970 37),Z2768⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4072,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R (R u92 (R Z1444 u84 84) 92) u124 124),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z2910⟩,⟨Z565,Z1586,(R u101 Z2320 101),Z3241⟩,⟨(R u20 Z944 20),Z1799,Z2465,Z3521⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3925,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1223,Z2011,(R Z2802 u117 117)⟩,⟨⟨Z403,Z4120,Z403,Z403⟩,(R u85 Z1493 85),Z2181,(R u121 Z2942 121)⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R u92 Z1633 92),Z2346,Z3299⟩,⟨(R u20 Z995 20),(R (R Z1841 u52 52) u164 164),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3613⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3972 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 Z1277 121),Z2043,Z2839⟩,⟨⟨(R u65 Z450 65),Z4146,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1518,Z2219,(R Z3129 u53 53)⟩,⟨Z794,Z1729,Z2383,Z3325⟩,⟨(R u21 Z1078 21),(R u37 Z1873 37),(R Z2591 u122 122),Z3670⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4049,(R u20 Z160 20),(R u20 Z160 20)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2061,Z2869⟩,⟨Z522,Z1554,(R Z2275 u124 124),Z3193⟩,⟨(R u20 Z897 20),(R Z1761 u97 97),Z2425,Z3430⟩,⟨(R u21 Z1130 21),(R u101 Z1932 101),Z2644,Z3813⟩⟩⟩,⟨⟨⟨⟨Z35,Z3906,Z35,Z35⟩,(R u20 Z1193 20),(R Z1983 u167 167),(R Z2776 u53 53)⟩,⟨⟨Z333,Z4103,Z333,Z333⟩,(R u21 Z1452 21),Z2144,(R u57 Z2925 57)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1600 u79 79),Z2330,Z3253⟩,⟨Z956,Z1809,Z2477,Z3545⟩⟩,⟨⟨⟨Z87,Z3931,Z87,Z87⟩,(R Z1230 u84 84),Z2022,Z2811⟩,⟨⟨(R u1 Z417 1),Z4125,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u14 Z1503 14),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3036 121)⟩,⟨(R u14 Z687 14),(R u92 Z1644 92),Z2350,Z3306⟩,⟨(R (R (R (R u20 Z1014 20) u28 28) u52 52) u148 148),Z1845,Z2560,Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3979 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2047,Z2849⟩,⟨⟨Z500,Z4153,Z500,Z500⟩,Z1530,Z2250,(R u121 Z3143 121)⟩,⟨(R Z802 u15 15),(R Z1737 u33 33),Z2390,Z3351⟩,⟨(R u21 Z1085 21),(R u101 Z1889 101),Z2606,Z3694⟩⟩,⟨⟨⟨Z174,Z4055,Z174,Z174⟩,(R u92 Z1369 92),(R u57 Z2074 57),(R (R Z2882 u52 52) u184 184)⟩,⟨(R Z534 u15 15),Z1562,(R u37 Z2284 37),(R Z3206 u122 122)⟩,⟨Z903,Z1771,(R Z2433 u79 79),Z3488⟩,⟨(R u21 Z1142 21),(R u101 Z1936 101),Z2676,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3910,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u20 Z1200 20),(R u101 Z1988 101),Z2791⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4107,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1462 21),Z2156,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u92 Z605 92),Z1609,(R u14 Z2336 14),Z3260⟩,⟨Z981,(R Z1814 u97 97),Z2484,Z3557⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3938,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1245 57),Z2028,Z2815⟩,⟨⟨(R u65 Z434 65),Z4132,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u14 Z1510 14),Z2198,(R u121 Z3040 121)⟩,⟨(R (R u14 (R Z696 u10 10) 14) u142 142),(R u92 Z1651 92),Z2366,(R Z3315 u124 124)⟩,⟨(R u21 Z1050 21),Z1854,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3645⟩⟩,⟨⟨⟨Z150,Z4038,Z150,Z150⟩,(R u92 Z1325 92),Z2051,(R Z2853 u117 117)⟩,⟨(R Z507 u78 78),Z1541,Z2256,Z3158⟩,⟨Z823,Z1752,(R Z2406 u15 15),Z3378⟩,⟨(R u85 Z1106 85),Z1905,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3755⟩⟩,⟨⟨⟨Z182,Z4061,Z182,Z182⟩,(R u92 Z1375 92),(R u121 Z2096 121),Z2888⟩,⟨Z546,Z1575,(R u37 Z2291 37),Z3211⟩,⟨Z929,Z1782,Z2439,Z3498⟩,⟨(R u85 Z1158 85),(R u101 Z1940 101),(R (R Z2697 u84 84) u124 124),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3870,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1170 85),(R u37 Z1960 37),Z2765⟩,⟨⟨Z247,Z4069,Z247,Z247⟩,(R u92 Z1426 92),(R Z2112 u97 97),Z2907⟩,⟨(R Z559 u79 79),Z1580,(R u101 Z2313 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u20 Z941 20),Z1796,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3919 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1217,(R u101 Z1999 101),Z2796⟩,⟨⟨Z400,Z4115,Z400,Z400⟩,(R u85 Z1487 85),(R Z2168 u122 122),(R u121 Z2939 121)⟩,⟨(R (R Z644 u5 5) u15 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2343,Z3293⟩,⟨(R (R Z986 u81 81) u84 84),Z1825,(R u57 Z2490 57),Z3610⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3969 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1268 121),Z2034,(R Z2832 u53 53)⟩,⟨⟨(R u65 Z446 65),Z4140,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1515,Z2215,(R u57 Z3112 57)⟩,⟨(R u14 Z791 14),Z1726,(R Z2379 u78 78),Z3321⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1868,Z2586,Z3665⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4043,(R u20 Z157 20),(R u20 Z157 20)⟩,Z1341,Z2056,Z2859⟩,⟨Z516,(R Z1551 u78 78),Z2267,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u20 Z894 20),Z1757,Z2414,Z3425⟩,⟨(R u85 Z1112 85),(R u37 Z1910 37),Z2641,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3901,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u20 Z1187 20),(R u37 Z1971 37),Z2769⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4075,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R u92 (R Z1445 u84 84) 92) u124 124),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z2911⟩,⟨Z570,Z1588,(R u101 Z2322 101),Z3247⟩,⟨(R u20 Z945 20),Z1800,Z2467,Z3522⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3928,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1224,Z2016,(R Z2803 u117 117)⟩,⟨⟨Z404,Z4122,Z404,Z404⟩,Z1496,Z2183,(R u121 Z2943 121)⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R u92 Z1637 92),(R u14 Z2347 14),Z3300⟩,⟨(R u20 Z1001 20),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2541,Z3632⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3973 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1282 u81 81),Z2044,Z2840⟩,⟨⟨Z455,Z4147,Z455,Z455⟩,(R u14 Z1519 14),Z2220,(R u121 Z3132 121)⟩,⟨Z795,Z1732,Z2385,Z3326⟩,⟨(R u21 Z1080 21),(R u37 Z1875 37),(R Z2592 u122 122),Z3689⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4050,(R u20 Z161 20),(R u20 Z161 20)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2064,Z2875⟩,⟨Z528,Z1557,Z2276,Z3198⟩,⟨(R u20 Z898 20),(R Z1763 u97 97),(R Z2430 u79 79),Z3446⟩,⟨(R u21 Z1131 21),(R u101 Z1933 101),Z2645,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3907,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u20 Z1195 20),(R u101 Z1985 101),(R Z2777 u53 53)⟩,⟨⟨Z336,Z4104,Z336,Z336⟩,(R u21 Z1456 21),Z2147,(R u57 Z2926 57)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R Z1603 u79 79),Z2332,Z3257⟩,⟨(R Z962 u17 17),Z1810,Z2479,Z3546⟩⟩,⟨⟨⟨Z88,Z3932,Z88,Z88⟩,Z1235,Z2023,Z2812⟩,⟨⟨(R u1 Z420 1),Z4126,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1504,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3037 121)⟩,⟨(R u14 Z691 14),(R u92 Z1645 92),Z2356,Z3310⟩,⟨(R (R (R (R u20 Z1015 20) u28 28) u52 52) u148 148),Z1846,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3641⟩⟩,⟨⟨⟨Z139,(R (R Z3980 u15 15) u79 79),Z139,Z139⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2048,Z2850⟩,⟨⟨Z501,Z4163,Z501,Z501⟩,Z1533,Z2251,(R u121 Z3144 121)⟩,⟨Z820,Z1749,Z2394,Z3359⟩,⟨(R u21 Z1086 21),(R u101 Z1891 101),Z2610,Z3696⟩⟩,⟨⟨⟨Z176,Z4056,Z176,Z176⟩,(R u92 Z1370 92),(R u57 Z2076 57),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R Z538 u15 15),Z1566,(R u37 Z2285 37),(R Z3207 u122 122)⟩,⟨(R Z908 u17 17),Z1773,(R Z2434 u79 79),Z3491⟩,⟨(R u21 Z1144 21),(R u101 Z1937 101),Z2679,Z3821⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u130 130),Z3911,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R u20 Z1201 20),(R u101 Z1995 101),Z2792⟩,⟨⟨Z371,Z4110,Z371,Z371⟩,(R u85 Z1475 85),Z2161,(R u121 Z2935 121)⟩,⟨(R u92 Z607 92),Z1614,(R u14 Z2339 14),Z3261⟩,⟨Z982,(R Z1817 u97 97),Z2485,Z3560⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3939,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1248 57),Z2029,Z2823⟩,⟨⟨(R u65 Z437 65),Z4133,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1511,Z2207,(R u121 Z3041 121)⟩,⟨Z777,Z1656,Z2367,(R Z3316 u124 124)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1864,Z2574,Z3649⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4039,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u92 Z1326 92),Z2052,(R Z2854 u117 117)⟩,⟨(R Z508 u78 78),Z1544,Z2258,Z3168⟩,⟨(R (R Z824 u78 78) u79 79),Z1753,(R Z2408 u15 15),Z3380⟩,⟨(R u85 Z1107 85),(R u37 Z1906 37),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3756⟩⟩,⟨⟨⟨Z185,Z4063,Z185,Z185⟩,Z1384,(R u121 Z2100 121),Z2897⟩,⟨Z547,(R Z1576 u15 15),(R Z2299 u173 173),Z3225⟩,⟨(R (R Z930 u81 81) u84 84),Z1785,Z2444,Z3500⟩,⟨(R u85 Z1159 85),(R u101 Z1941 101),(R (R Z2698 u84 84) u124 124),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3871,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1171 85),(R u37 Z1961 37),Z2766⟩,⟨⟨(R Z270 u5 5),Z4070,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 Z1432 92),Z2117,Z2908⟩,⟨(R Z560 u79 79),Z1583,(R u101 Z2316 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u20 Z942 20),Z1797,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3517⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3923,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1218,(R u101 Z2000 101),Z2797⟩,⟨⟨Z401,Z4116,Z401,Z401⟩,(R u85 Z1488 85),(R Z2169 u122 122),(R u121 Z2940 121)⟩,⟨Z663,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u14 Z2344 14),Z3294⟩,⟨(R u20 Z990 20),Z1831,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3611⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3970 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1271 121),Z2035,Z2837⟩,⟨⟨(R u65 Z447 65),Z4141,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u14 Z1516 14),Z2217,(R u57 Z3117 57)⟩,⟨(R u14 Z792 14),Z1727,(R Z2380 u78 78),Z3322⟩,⟨Z1076,Z1869,(R Z2588 u122 122),Z3666⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4046,(R u20 Z158 20),(R u20 Z158 20)⟩,Z1355,Z2057,Z2862⟩,⟨Z520,(R Z1552 u78 78),(R Z2272 u124 124),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u20 Z895 20),Z1758,Z2416,Z3427⟩,⟨Z1128,(R u37 Z1911 37),Z2642,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u20 Z1189 20),(R u37 Z1972 37),Z2770⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4077,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R u92 (R Z1446 u84 84) 92) u124 124),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u57 Z2923 57)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1592,Z2325,Z3251⟩,⟨(R u20 Z946 20),Z1801,Z2473,Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3929,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1228,Z2017,(R Z2804 u117 117)⟩,⟨⟨Z405,Z4123,Z405,Z405⟩,Z1500,Z2188,(R u121 Z2944 121)⟩,⟨(R u14 Z674 14),(R u92 Z1638 92),(R u14 Z2348 14),Z3304⟩,⟨(R (R (R (R u20 Z1011 20) u28 28) u52 52) u148 148),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2547,Z3633⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3974 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1288,Z2045,Z2841⟩,⟨⟨Z489,Z4150,Z489,Z489⟩,(R u14 Z1520 14),Z2221,(R u121 Z3137 121)⟩,⟨Z796,(R Z1734 u33 33),Z2387,Z3327⟩,⟨(R u21 Z1081 21),(R u37 Z1879 37),(R Z2593 u122 122),Z3690⟩⟩,⟨⟨⟨Z163,Z4053,Z163,Z163⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u57 Z2067 57),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z532,Z1558,(R u37 Z2278 37),Z3204⟩,⟨(R u20 Z899 20),Z1765,(R Z2431 u79 79),Z3449⟩,⟨(R u21 Z1133 21),(R u101 Z1934 101),Z2646,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3908,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1197,(R u101 Z1986 101),(R Z2778 u53 53)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4105,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u21 Z1458 21),Z2150,(R u57 Z2927 57)⟩,⟨(R u92 Z594 92),Z1606,(R u14 Z2333 14),Z3258⟩,⟨Z979,Z1811,Z2482,Z3550⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3933,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1239 57),Z2025,Z2813⟩,⟨⟨(R u1 Z421 1),Z4129,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u14 Z1506 14),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3038 121)⟩,⟨(R (R u14 (R Z692 u10 10) 14) u142 142),(R u92 Z1649 92),Z2358,(R Z3312 u124 124)⟩,⟨(R u21 Z1044 21),Z1847,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3642⟩⟩,⟨⟨⟨Z141,Z4034,Z141,Z141⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2049,Z2851⟩,⟨⟨Z505,Z4164,Z505,Z505⟩,Z1537,Z2253,(R u121 Z3150 121)⟩,⟨Z821,Z1750,Z2399,Z3372⟩,⟨(R u85 Z1103 85),(R u101 Z1895 101),Z2613,Z3746⟩⟩,⟨⟨⟨Z178,Z4057,Z178,Z178⟩,(R u92 Z1372 92),(R u57 Z2080 57),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z541,Z1571,(R u37 Z2287 37),(R Z3209 u122 122)⟩,⟨Z927,Z1774,Z2435,Z3495⟩,⟨(R u85 Z1156 85),(R u101 Z1938 101),Z2685,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3914,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1202,(R u101 Z1996 101),Z2793⟩,⟨⟨Z373,Z4112,Z373,Z373⟩,(R u85 Z1478 85),(R Z2164 u122 122),(R u121 Z2936 121)⟩,⟨(R u92 Z611 92),Z1620,Z2340,Z3262⟩,⟨(R (R Z983 u81 81) u84 84),Z1818,Z2486,Z3604⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3964 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1251 57),Z2030,Z2824⟩,⟨⟨(R u65 Z440 65),Z4134,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u14 Z1512 14),Z2209,Z3105⟩,⟨(R u14 Z788 14),Z1712,Z2369,Z3317⟩,⟨(R u85 Z1060 85),Z1865,Z2579,Z3651⟩⟩,⟨⟨⟨Z152,Z4040,Z152,Z152⟩,(R u92 Z1328 92),Z2053,(R Z2855 u117 117)⟩,⟨(R Z511 u78 78),(R Z1547 u78 78),Z2260,Z3178⟩,⟨(R (R Z825 u78 78) u79 79),Z1754,Z2409,Z3384⟩,⟨(R u85 Z1108 85),(R u37 Z1907 37),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3765⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4064,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1393,(R u121 Z2102 121),Z2899⟩,⟨Z548,(R Z1577 u15 15),(R u101 Z2304 101),Z3227⟩,⟨(R (R Z931 u81 81) u84 84),(R Z1787 u33 33),Z2450,Z3501⟩,⟨(R u85 Z1166 85),Z1957,(R (R Z2699 u84 84) u124 124),Z3865⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3895,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1180,(R u37 Z1969 37),Z2767⟩,⟨⟨Z285,Z4071,Z285,Z285⟩,(R (R u92 (R Z1442 u84 84) 92) u124 124),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2909⟩,⟨(R Z564 u79 79),Z1584,(R u101 Z2317 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u20 Z943 20),Z1798,Z2462,Z3519⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3924,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1222,Z2009,Z2798⟩,⟨⟨Z402,Z4117,Z402,Z402⟩,(R u85 Z1490 85),Z2170,(R u121 Z2941 121)⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u14 Z2345 14),Z3298⟩,⟨(R u20 Z992 20),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u121 Z2516 121),Z3612⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3971 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1274 121),Z2042,Z2838⟩,⟨⟨(R u65 Z449 65),Z4144,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u14 Z1517 14),Z2218,(R u57 Z3118 57)⟩,⟨(R u14 Z793 14),Z1728,Z2382,Z3323⟩,⟨(R u21 Z1077 21),Z1870,(R Z2589 u122 122),Z3668⟩⟩,⟨⟨⟨Z159,Z4048,Z159,Z159⟩,Z1358,Z2060,Z2863⟩,⟨Z521,Z1553,(R Z2274 u124 124),Z3192⟩,⟨(R u20 Z896 20),(R Z1760 u97 97),Z2420,Z3428⟩,⟨Z1129,(R u37 Z1913 37),Z2643,Z3811⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3903,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1191,(R u37 Z1974 37),Z2771⟩,⟨⟨Z332,Z4078,Z332,Z332⟩,(R u21 Z1449 21),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u57 Z2924 57)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1597,Z2329,Z3252⟩,⟨Z954,Z1808,Z2474,Z3525⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3930,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1229 u84 84),Z2019,Z2806⟩,⟨⟨Z406,Z4124,Z406,Z406⟩,Z1501,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u14 Z681 14),(R u92 Z1643 92),(R u14 Z2349 14),Z3305⟩,⟨(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2551,Z3635⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3977 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1293,Z2046,Z2842⟩,⟨⟨Z495,Z4152,Z495,Z495⟩,Z1522,Z2222,(R u121 Z3138 121)⟩,⟨Z797,(R Z1735 u33 33),Z2388,Z3328⟩,⟨(R u21 Z1083 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2594,Z3691⟩⟩,⟨⟨⟨Z172,Z4054,Z172,Z172⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u57 Z2070 57),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R Z533 u15 15),Z1560,(R u37 Z2281 37),(R Z3205 u122 122)⟩,⟨Z901,Z1770,(R Z2432 u79 79),Z3470⟩,⟨(R u21 Z1140 21),(R u101 Z1935 101),Z2674,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3909,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u20 Z1199 20),(R u101 Z1987 101),Z2790⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4106,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u21 Z1461 21),Z2152,(R u57 Z2928 57)⟩,⟨(R u92 Z603 92),Z1608,Z2335,Z3259⟩,⟨Z980,(R Z1813 u97 97),Z2483,Z3551⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3936,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 Z1242 57),Z2026,Z2814⟩,⟨⟨(R (R Z429 u10 10) u137 137),Z4131,(R (R Z429 u10 10) u137 137),(R (R Z429 u10 10) u137 137)⟩,Z1507,(R (R Z2196 u59 59) u171 171),(R u121 Z3039 121)⟩,⟨(R (R u14 (R Z693 u10 10) 14) u142 142),(R u92 Z1650 92),Z2361,(R Z3313 u124 124)⟩,⟨(R u21 Z1046 21),Z1850,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3644⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4035,(R u20 Z149 20),(R u20 Z149 20)⟩,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2050,Z2852⟩,⟨⟨(R Z506 u78 78),Z4167,(R Z506 u78 78),(R Z506 u78 78)⟩,Z1539,Z2254,(R Z3155 u117 117)⟩,⟨Z822,Z1751,(R Z2404 u15 15),Z3373⟩,⟨(R u85 Z1104 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3752⟩⟩,⟨⟨⟨Z180,Z4058,Z180,Z180⟩,(R u92 Z1373 92),(R u121 Z2093 121),Z2886⟩,⟨Z542,(R Z1574 u15 15),(R u37 Z2290 37),(R Z3210 u122 122)⟩,⟨Z928,Z1775,Z2437,Z3496⟩,⟨(R u85 Z1157 85),(R u101 Z1939 101),(R (R Z2695 u84 84) u124 124),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3916,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1206,(R u101 Z1997 101),Z2794⟩,⟨⟨(R Z375 u136 136),Z4113,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1481 85),(R Z2166 u122 122),(R u121 Z2937 121)⟩,⟨Z613,(R (R Z1627 u28 28) u160 160),Z2341,Z3263⟩,⟨(R (R Z984 u81 81) u84 84),Z1819,Z2487,Z3606⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3965 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1256 u17 17),Z2031,(R Z2829 u53 53)⟩,⟨⟨(R u65 Z441 65),Z4137,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1513,Z2211,(R u57 Z3106 57)⟩,⟨(R u14 Z789 14),Z1723,Z2372,Z3318⟩,⟨(R u85 Z1062 85),Z1866,Z2580,Z3661⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4041,(R u20 Z155 20),(R u20 Z155 20)⟩,Z1331,Z2054,(R Z2856 u117 117)⟩,⟨Z512,(R Z1549 u78 78),Z2262,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z826 u78 78) u79 79),Z1755,Z2411,Z3422⟩,⟨(R u85 Z1109 85),(R u37 Z1908 37),Z2630,Z3769⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4067,(R Z192 u84 84),(R Z192 u84 84)⟩,(R u92 Z1421 92),(R u121 Z2106 121),Z2900⟩,⟨Z554,(R Z1578 u15 15),(R u101 Z2310 101),Z3231⟩,⟨(R (R Z932 u81 81) u84 84),(R Z1788 u33 33),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3503⟩,⟨(R u85 Z1167 85),Z1958,Z2753,Z3866⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
