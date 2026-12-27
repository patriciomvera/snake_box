import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2755309 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14363033684) (lf 286725) (lf 286725)) (lf 12148170899) (lf 132505178579089) (lf 8523833403)) (node (lf 117108525670547) (lf 139100906021045) (lf 12839352759550854397980) (lf 3244315)) (node (lf 125906229436549) (lf 55530505183301) (lf 9076870068535266394278) (lf 105562780467216)) (node (lf 15906250925) (lf 1695939) (lf 9372026984762366017742) (lf 116559507521576))) (node (node (node (lf 4630814725) (lf 126458870415456) (lf 4630814725) (lf 4630814725)) (lf 846777897163571364) (lf 1744981) (lf 2089087)) (node (lf 119857237680274) (lf 69823350956091) (lf 1144037465621479630) (lf 3211569)) (node (lf 127005875298439) (lf 125907840311429) (lf 1080992019110461608) (lf 12215091228)) (node (lf 12819243183) (lf 15906480325) (lf 9445818464107210014928) (lf 125356405981236))) (node (node (node (lf 598033) (lf 17047576702) (lf 598033) (lf 598033)) (lf 105565532897448) (lf 122609976631495) (lf 9445881521099734106302)) (node (lf 123708011454609) (lf 35738356260913) (lf 1859683) (lf 3162443)) (node (lf 128105521160357) (lf 127007083520135) (lf 139104396091597) (lf 12080930868)) (node (lf 62125695672361) (lf 14966972615) (lf 811091) (lf 2064566))) (node (node (lf 113261375783055) (lf 16845856923) (lf 6241869907) (lf 1157564759124213952)) (node (lf 29139809902597) (lf 141300197728433) (lf 130307497435301) (lf 3309933)) (node (lf 1532077) (lf 128107132035271) (lf 69826438291535) (lf 15302156388)) (node (lf 106114751766697) (lf 53331750363153) (lf 958549) (lf 15033983072)))) (node (node (node (node (lf 1335429) (lf 15772319828) (lf 1335429) (lf 1335429)) (lf 6863008549520194945170) (lf 132506252353681) (lf 17114816731)) (node (lf 117110136348821) (lf 139101174472885) (lf 69825498701903) (lf 3326245)) (node (lf 8412526040113556504708) (lf 55531042086981) (lf 9076870067985174806694) (lf 14362476560)) (node (lf 12684992653) (lf 1053962173398220994) (lf 1974385) (lf 126455112319016))) (node (node (node (lf 11074183301) (lf 139653010145376) (lf 11074183301) (lf 11074183301)) (lf 846777897163456660) (lf 63777379336260) (lf 572024230804963390)) (node (lf 50581561647116) (lf 8523341883) (lf 6510329948) (lf 3309885)) (node (lf 1384489) (lf 8412634141899923931268) (lf 1941739) (lf 116558702215196)) (node (lf 11745419407) (lf 1695823) (lf 9445818464106941382832) (lf 16912908340))) (node (node (lf 9887797112474236461060) (lf 4094124083) (lf 1108007568621101266) (lf 9408965512754617893054)) (node (lf 1335331) (lf 4362584112) (lf 1876069) (lf 3293515)) (node (lf 1044936279962468516) (lf 127008023044231) (lf 139104127590573) (lf 12886237248)) (node (lf 62126769446953) (lf 14966972559) (lf 2056439) (lf 116561118134336))) (node (node (lf 792721505079378060) (lf 35738222026781) (lf 16846151899) (lf 3187075)) (node (lf 55528894275589) (lf 7121298999747529801888) (lf 1062975421309026468) (lf 3285391)) (node (lf 1532067) (lf 8560262142083443769540) (lf 13503584177088541343790) (lf 1925283)) (node (lf 132504104607917) (lf 101553901283135817486237712) (lf 7852433461) (lf 16107724912)))) (node (node (node (node (lf 1597575) (lf 15034138720) (lf 1597575) (lf 1597575)) (lf 63775701377074) (lf 6107603027) (lf 141304224768189)) (node (lf 954862087519248530) (lf 103915996946589) (lf 8523604047) (lf 3326247)) (node (lf 1324114368627269666) (lf 117111747322053) (lf 132506789404873) (lf 15771762704)) (node (lf 1433647) (lf 7315529805) (lf 62129722499121) (lf 139649252048936))) (node (node (node (lf 11208351879) (lf 16913301604) (lf 11208351879) (lf 11208351879)) (lf 1107989974287311026) (lf 118761551708356) (lf 141304358953199)) (node (lf 103914654638229) (lf 106115691372719) (lf 123710025179297) (lf 3195205)) (node (lf 3288670245) (lf 56630151028807) (lf 1941613) (lf 126454307012636)) (node (lf 16040452239) (lf 5436465167) (lf 958547) (lf 13423263816))) (node (node (lf 112710479126669) (lf 8254906427) (lf 123709622509781) (lf 141304358904033)) (node (lf 811043) (lf 106115691389089) (lf 522476937181675556) (lf 3244369)) (node (lf 368675) (lf 1646665) (lf 9298240007368015970476) (lf 13423108168)) (node (lf 91882494582086001678942224) (lf 53331750412361) (lf 2056419) (lf 126456722931776))) (node (node (lf 936845490254913676) (lf 35738221912093) (lf 53332555817045) (lf 3293443)) (node (lf 95119098552453) (lf 9445602264933327044768) (lf 531485236082262054) (lf 3187075)) (node (lf 4094042157) (lf 1044953874766045382) (lf 132507192058031) (lf 2064547)) (node (lf 132503030800529) (lf 132506252353743) (lf 17114783975) (lf 14362935368)))) (node (node (node (node (lf 1089541) (lf 16107880560) (lf 1089541) (lf 1089541)) (lf 103916265447589) (lf 14698602707) (lf 1153060609606910140)) (node (lf 120407060603027) (lf 7084401006900703232156) (lf 140202833862871) (lf 3260715)) (node (lf 127005875314855) (lf 117111478853765) (lf 132506789388457) (lf 10469269532)) (node (lf 4228243495) (lf 5167947789) (lf 62129655382064) (lf 109963242962996))) (node (node (node (lf 139269) (lf 16913317990) (lf 139269) (lf 139269)) (lf 106115288719541) (lf 118761551593620) (lf 140204578824415)) (node (lf 51681207468046) (lf 140200551833775) (lf 1153045214564909216) (lf 3211591)) (node (lf 101716705222823) (lf 127007486189767) (lf 1639370194458083372) (lf 139648446742556)) (node (lf 35737416622097) (lf 14027448519) (lf 974899) (lf 15302312036))) (node (node (lf 918828892453707908) (lf 16845873339) (lf 119311374647496) (lf 141304224686273)) (node (lf 1859747) (lf 106115557171377) (lf 125909316706469) (lf 3178861)) (node (lf 483363) (lf 43985364631620) (lf 62129856897103) (lf 1753251)) (node (lf 132503030849705) (lf 53331750395977) (lf 1859763) (lf 139650862661696))) (node (node (lf 12013756563) (lf 11658617006051033448476) (lf 53332555767837) (lf 3211529)) (node (lf 125905424130181) (lf 1728707) (lf 131407277777063) (lf 10939924496)) (node (lf 7315365933) (lf 1695949) (lf 140203773452495) (lf 12215189544)) (node (lf 1466419) (lf 132505178579145) (lf 16577781943) (lf 15772221512))))) (node (node (node (node (node (lf 17314365444) (lf 123159530176596) (lf 17314365444) (lf 17314365444)) (lf 12550856883) (lf 132506252353737) (lf 17114833147)) (node (lf 117110136283283) (lf 139100906021021) (lf 1826911) (lf 3293467)) (node (lf 6641602578041397330052) (lf 55531042054213) (lf 8781695141208057757862) (lf 13087408144)) (node (lf 12684992677) (lf 1794255) (lf 8855513644349823500462) (lf 14362673192))) (node (node (node (lf 10000375941) (lf 15772418144) (lf 10000375941) (lf 10000375941)) (lf 846777897163571348) (lf 51132995625029) (lf 69826438225983)) (node (lf 119859250954395) (lf 4362592303) (lf 1843297) (lf 3244337)) (node (lf 6715398561535624495238) (lf 125908377182341) (lf 1049465172316979368) (lf 105563585773596)) (node (lf 11879702671) (lf 13758931085) (lf 9445818464107210014896) (lf 126455917625396))) (node (node (node (lf 4899282961) (lf 16913399920) (lf 4899282961) (lf 4899282961)) (lf 105565532881064) (lf 135804653068487) (lf 9445881521099733975230)) (node (lf 105563922071696) (lf 35738289143856) (lf 6913040483) (lf 3195211)) (node (lf 828759099802173604) (lf 127008023109831) (lf 139104396091565) (lf 1490979)) (node (lf 35737416605713) (lf 16040714439) (lf 811059) (lf 17047142526))) (node (node (lf 113261375774854) (lf 9224227824150620029082) (lf 8255152219) (lf 1157564758318907584)) (node (lf 55528894308389) (lf 106115288670369) (lf 1062977070778040516) (lf 3342701)) (node (lf 1433763) (lf 128107668906183) (lf 69826438291503) (lf 15435874339)) (node (lf 97318390276241) (lf 62127843385361) (lf 958517) (lf 15302418532)))) (node (node (node (node (lf 1597573) (lf 131955623329876) (lf 1597573) (lf 1597573)) (lf 1482805) (lf 8855446076609906966728) (lf 17114816699)) (node (lf 117110136283269) (lf 106115557073053) (lf 6510338127) (lf 3211559)) (node (lf 1368103) (lf 55531042021381) (lf 132506789404901) (lf 123154966773776)) (node (lf 15906349229) (lf 1679437) (lf 62129856946257) (lf 15771959336))) (node (node (node (lf 13221666949) (lf 126459138850916) (lf 13221666949) (lf 13221666949)) (lf 105015777091751) (lf 63777849122884) (lf 572024230268092478)) (node (lf 88521223397517) (lf 8523341871) (lf 6510329936) (lf 3326269)) (node (lf 26940786663461) (lf 8412670170696942895236) (lf 1958123) (lf 14362574876)) (node (lf 16040452263) (lf 5436465223) (lf 9445818463007429755056) (lf 139650057355316))) (node (node (lf 86321394720901) (lf 4094124059) (lf 1108004270019068102) (lf 141304359002353)) (node (lf 303139) (lf 4362567728) (lf 59930162520101) (lf 3342667)) (node (lf 1044936280432255142) (lf 7896134315035445444742) (lf 130307497500845) (lf 1597475)) (node (lf 62125695639569) (lf 16040714383) (lf 2023651) (lf 14362869824))) (node (node (lf 936836693155233932) (lf 33539064504349) (lf 14698569883) (lf 3195139)) (node (lf 88253503491431971867082756) (lf 9445602264933595545776) (lf 1062977070777794724) (lf 3309935)) (node (lf 1053944579064430754) (lf 972891882211819716) (lf 13503584176538181550126) (lf 16107044899)) (node (lf 132503030833297) (lf 123709085573321) (lf 1040503) (lf 2064579)))) (node (node (node (node (lf 1335443) (lf 15302574180) (lf 1335443) (lf 1335443)) (lf 63775231590436) (lf 14430150867) (lf 139105067180221)) (node (lf 954862087049461892) (lf 139100905971885) (lf 123710025195735) (lf 3162411)) (node (lf 100617059377319) (lf 125907840344261) (lf 132506789404841) (lf 131951059927056)) (node (lf 3288719399) (lf 5436448781) (lf 62129789829200) (lf 12215287860))) (node (node (node (lf 13355835527) (lf 139653278580836) (lf 13355835527) (lf 13355835527)) (lf 1107986675685277862) (lf 118761551708308) (lf 141304358887647)) (node (lf 846764701413179532) (lf 140200686117047) (lf 141302345490593) (lf 3227973)) (node (lf 26391030841380) (lf 179225630408775) (lf 62129722662989) (lf 15771861020)) (node (lf 1450033) (lf 6375989319) (lf 958515) (lf 14228570196))) (node (node (lf 95118293049477) (lf 12819341499) (lf 119311441764553) (lf 141304358904001)) (node (lf 1351843) (lf 106115691323553) (lf 522473088689405988) (lf 3244381)) (node (lf 483373) (lf 4899528773) (lf 9298226494919463764140) (lf 14227767331)) (node (lf 91882494649641645491191824) (lf 62127843434569) (lf 2056403) (lf 15772155968))) (node (node (lf 10403094675) (lf 33538661785629) (lf 53332555816989) (lf 3326211)) (node (lf 125905692598437) (lf 9445602263833815416992) (lf 531481387455791142) (lf 3219847)) (node (lf 7315267629) (lf 1044953874766045380) (lf 140203907735759) (lf 17046683683)) (node (lf 132504104607889) (lf 123709085573265) (lf 17114783959) (lf 123158724870216)))) (node (node (node (node (lf 106501) (lf 2064598) (lf 106501) (lf 106501)) (lf 103916265447573) (lf 14430134419) (lf 140754468946108)) (node (lf 120409073885339) (lf 9298010295745849426076) (lf 140202833862863) (lf 3309867)) (node (lf 127004935774343) (lf 125907571875973) (lf 128108474212521) (lf 10940022812)) (node (lf 7449468967) (lf 7315628109) (lf 141303419363565) (lf 116560312827956))) (node (node (node (lf 335877) (lf 139653412798566) (lf 335877) (lf 335877)) (lf 101717107974313) (lf 119311441748167) (lf 140204578824383)) (node (lf 106113677893777) (lf 864796144299327662) (lf 1153045214564843680) (lf 3227975)) (node (lf 128105521160359) (lf 113812943986823) (lf 139104396091621) (lf 11274616867)) (node (lf 62126769446959) (lf 14966989007) (lf 1007715) (lf 15436529766))) (node (node (lf 113809185431687) (lf 12819325083) (lf 123159866671304) (lf 141304224555201)) (node (lf 1351717) (lf 106115557171361) (lf 130307766132933) (lf 3195245)) (node (lf 1342104577880981538) (lf 114912455614661) (lf 62129856897071) (lf 15033172003)) (node (lf 106114751783057) (lf 62127843418185) (lf 1728691) (lf 13423370312))) (node (node (lf 14161240211) (lf 106115557187765) (lf 53332555702301) (lf 3227913)) (node (lf 99517413499013) (lf 1859779) (lf 128108608413863) (lf 92368640737296)) (node (lf 3984766962290204639244) (lf 1679555) (lf 140203773452463) (lf 105564391079976)) (node (lf 3959857203) (lf 114912724066449) (lf 16577650871) (lf 131954818023496))))) (node (node (node (node (node (lf 1106053) (lf 125358553464916) (lf 1106053) (lf 1106053)) (lf 12282388627) (lf 123709085524113) (lf 16980599003)) (node (lf 99516339626117) (lf 106115557138605) (lf 69825498701915) (lf 3178789)) (node (lf 8412490009117514285188) (lf 46734143692805) (lf 9076843046387410583718) (lf 109960827043856)) (node (lf 11611185293) (lf 1925327) (lf 9372026984762365821102) (lf 123156577386536))) (node (node (node (lf 11074117765) (lf 131956428636256) (lf 11074117765) (lf 11074117765)) (lf 828761849185206420) (lf 522468140014780484) (lf 572024230805094494)) (node (lf 1286173) (lf 69823350956079) (lf 53332690051153) (lf 3178813)) (node (lf 8486285992611741450374) (lf 8412670172896167502018) (lf 1080992019110232232) (lf 13087506460)) (node (lf 16040468655) (lf 15906480269) (lf 8892402629997261095088) (lf 15772057652))) (node (node (node (lf 598057) (lf 139654083887216) (lf 598057) (lf 598057)) (lf 1531963) (lf 9076798002144061571270) (lf 9445881521099197104318)) (node (lf 123156108116112) (lf 4362584124) (lf 15504023779) (lf 3244363)) (node (lf 8560118009301034123428) (lf 118211393151111) (lf 132507057627309) (lf 1491107)) (node (lf 62126769446957) (lf 13893165199) (lf 679987) (lf 13087801408))) (node (node (lf 1187857) (lf 1548349) (lf 6376087635) (lf 1157563658807279808)) (node (lf 55528088969221) (lf 141300197695665) (lf 1062977070778040484) (lf 3211631)) (node (lf 1532079) (lf 119311039013061) (lf 69826438094895) (lf 15436374118)) (node (lf 132503030833321) (lf 62128917192721) (lf 7852564565) (lf 15436636262)))) (node (node (node (node (lf 1204359) (lf 16913170516) (lf 1204359) (lf 1204359)) (lf 32988906012708) (lf 8855378520966094717072) (lf 16846119099)) (node (lf 810733704834072708) (lf 139101174472877) (lf 8523620447) (lf 3227943)) (node (lf 56628003282983) (lf 11953868503918762827780) (lf 128108608659657) (lf 125353990062096)) (node (lf 15906218125) (lf 5436448837) (lf 62129856946225) (lf 131952670539816))) (node (node (node (lf 13221798021) (lf 15772450916) (lf 13221798021) (lf 13221798021)) (lf 855785096552530086) (lf 117112149942421) (lf 572022031244836926)) (node (lf 103914654638235) (lf 106115691405495) (lf 6510313552) (lf 3350935)) (node (lf 2751782949) (lf 8412670172895966150788) (lf 1925347) (lf 123155772080156)) (node (lf 12819226767) (lf 6376005711) (lf 1007733) (lf 12886392896))) (node (node (lf 112709673787525) (lf 8254890043) (lf 1108007568621101254) (lf 141304359002337)) (node (lf 319523) (lf 106115691421873) (lf 55531981545509) (lf 3178833)) (node (lf 1044936280432255140) (lf 8486430125394151096454) (lf 139104127393965) (lf 1597603)) (node (lf 62126769446929) (lf 8781650092566125265038) (lf 2023635) (lf 123158187999296))) (node (node (lf 936845489248256140) (lf 35738221977645) (lf 16846119067) (lf 3227907)) (node (lf 88255274378863047984037892) (lf 9445602264933595545760) (lf 1892455) (lf 3342703)) (node (lf 1417261) (lf 1044949476249747652) (lf 140203907735783) (lf 16107462768)) (node (lf 106114751733905) (lf 132505178595529) (lf 974951) (lf 17047249022)))) (node (node (node (node (lf 1597587) (lf 15436791910) (lf 1597587) (lf 1597587)) (lf 63775701377060) (lf 14698586323) (lf 141304224653501)) (node (lf 954862087519248516) (lf 139100905971869) (lf 140202833862875) (lf 3195179)) (node (lf 127005338443943) (lf 112713432342661) (lf 128108608430249) (lf 16912613392)) (node (lf 4228259887) (lf 6241755205) (lf 62129789829168) (lf 105565196386356))) (node (node (node (lf 13356032135) (lf 15772467302) (lf 13356032135) (lf 13356032135)) (lf 1107989974287311014) (lf 972894631594852500) (lf 141304358887615)) (node (lf 778267) (lf 140200686117039) (lf 1153045214564909264) (lf 3293509)) (node (lf 101716168335525) (lf 179227241070663) (lf 62129722662957) (lf 131951865233436)) (node (lf 35737416622121) (lf 7449731143) (lf 1007735) (lf 1753270))) (node (node (lf 918828891648401540) (lf 12685107379) (lf 123709622509769) (lf 141304358772929)) (node (lf 1368227) (lf 141300197744817) (lf 522476937181429796) (lf 3277149)) (node (lf 385059) (lf 5436416071) (lf 1957999) (lf 14228414548)) (node (lf 106114751783081) (lf 62128917192783) (lf 2056371) (lf 131954281152576))) (node (node (lf 12013707411) (lf 11658630518499585720348) (lf 51133398294557) (lf 3350935)) (node (lf 99517145063557) (lf 1614019) (lf 531485236082032678) (lf 85771570872336)) (node (lf 4094009381) (lf 647245) (lf 140203907735727) (lf 17046986878)) (node (lf 8855301943827497320616) (lf 132505178595473) (lf 17114783927) (lf 125357748158536)))) (node (node (node (node (lf 303109) (lf 17047404670) (lf 303109) (lf 303109)) (lf 101716973625493) (lf 14698569875) (lf 139105000063164)) (node (lf 120409073868947) (lf 1564735) (lf 140202699612375) (lf 3326251)) (node (lf 100617059360903) (lf 125908377247941) (lf 132506789159081) (lf 92369446043676)) (node (lf 7449600047) (lf 14027432133) (lf 132507192107185) (lf 14362771508))) (node (node (node (lf 598021) (lf 16108052592) (lf 598021) (lf 598021)) (lf 106115288719529) (lf 122610110881991) (lf 140203773386943)) (node (lf 123705863938193) (lf 1144019871287689390) (lf 9445746397715736690848) (lf 3293511)) (node (lf 101716705222821) (lf 127008023060679) (lf 132507057823949) (lf 11275624488)) (node (lf 35737416605737) (lf 16040730831) (lf 1007699) (lf 1925302))) (node (node (lf 113811198713999) (lf 16845889723) (lf 1794139) (lf 141303419248833)) (node (lf 29140078370853) (lf 141300197728441) (lf 130307766132901) (lf 3244397)) (node (lf 1433773) (lf 119310502125765) (lf 69826572574799) (lf 15033720928)) (node (lf 132504104607919) (lf 62128917192781) (lf 1126035161941164210) (lf 14228676692))) (node (node (lf 945853788618653843) (lf 106115557187741) (lf 51132995575837) (lf 3326217)) (node (lf 125906229502117) (lf 1613893) (lf 131407143297191) (lf 98965710602256)) (node (lf 11879686309) (lf 1794253) (lf 131407143362735) (lf 13087604776)) (node (lf 12282405043) (lf 132506252353741) (lf 2056315) (lf 16913072200))))) (node (node (node (node (node (lf 1204357) (lf 126458065109076) (lf 1204357) (lf 1204357)) (lf 12550824083) (lf 132505178546321) (lf 16980598971)) (node (lf 117108525670533) (lf 106115557138589) (lf 6510338139) (lf 3309861)) (node (lf 8412526037914533249156) (lf 55530236715013) (lf 9076870068535266164902) (lf 116557896908816)) (node (lf 15906218149) (lf 1794243) (lf 9372022478413690945710) (lf 125355600674856))) (node (node (node (lf 13221601413) (lf 16913268832) (lf 13221601413) (lf 13221601413)) (lf 846776247694688404) (lf 63777849122898) (lf 572024230805094462)) (node (lf 50579481247756) (lf 8523358271) (lf 53332622934096) (lf 3277117)) (node (lf 8486322024707295297670) (lf 7822338331541218279556) (lf 1080992018976014504) (lf 109961632350236)) (node (lf 12819226791) (lf 1062963875027648652) (lf 9445818464107209818288) (lf 131953475846196))) (node (node (node (lf 1188989886728896516) (lf 17047715966) (lf 1188989886728896516) (lf 1188989886728896516)) (lf 4228358203) (lf 999917878962176198) (lf 9445881518900173848766)) (node (lf 123158188531868) (lf 35738289143856) (lf 8634112179769926238370) (lf 3260747)) (node (lf 1044931881915957412) (lf 127007486173319) (lf 139104127590605) (lf 12885426211)) (node (lf 35737416572945) (lf 16040845519) (lf 4501537042519412064306) (lf 109964048269376))) (node (node (lf 5436219409) (lf 35738222026805) (lf 14967070931) (lf 3162371)) (node (lf 55528894341157) (lf 141300197695649) (lf 1044961022799544484) (lf 3244399)) (node (lf 1925295) (lf 128107668906181) (lf 13503521126143398363182) (lf 1925155)) (node (lf 106114751766673) (lf 101553310987325458780586000) (lf 7852564533) (lf 1925315)))) (node (node (node (node (lf 1335431) (lf 139652204838996) (lf 1335431) (lf 1335431)) (lf 522450545680990244) (lf 1728595) (lf 9372081034554964132026)) (node (lf 954848892909928580) (lf 139101174472861) (lf 8523604059) (lf 3309863)) (node (lf 1324083581899038754) (lf 11953940561512800755716) (lf 128108608659625) (lf 126453501706256)) (node (lf 8707709976289488437388) (lf 6241787981) (lf 62129856716849) (lf 16912810024))) (node (node (node (lf 882795696851353733) (lf 131956697071716) (lf 882795696851353733) (lf 882795696851353733)) (lf 9076653869361651925158) (lf 119311307415701) (lf 141304358985967)) (node (lf 103914386186389) (lf 140200686117051) (lf 141302345490649) (lf 3178821)) (node (lf 3288670247) (lf 1630279) (lf 2056427) (lf 125354795368476)) (node (lf 16040583343) (lf 7449747535) (lf 958563) (lf 1597622))) (node (node (lf 95118293082253) (lf 4228341811) (lf 1108007568553951430) (lf 141304359002305)) (node (lf 417827) (lf 106115691421857) (lf 522476937181675588) (lf 3211601)) (node (lf 385069) (lf 8486466154191170060422) (lf 8855504637150434525356) (lf 13422362659)) (node (lf 91880723694654925561987088) (lf 1712209) (lf 2023603) (lf 125357211287616))) (node (node (lf 936845490254913678) (lf 35738221977629) (lf 1126021967331868826) (lf 3252619)) (node (lf 99517413531813) (lf 9445602264933595480224) (lf 531485236082262086) (lf 3252619)) (node (lf 3288703013) (lf 1044953874296258756) (lf 132507192058063) (lf 2064419)) (node (lf 132504104607913) (lf 114912858284177) (lf 8523800679) (lf 116561655005256)))) (node (node (node (node (lf 873787397950718084) (lf 1925334) (lf 873787397950718084) (lf 873787397950718084)) (lf 103915996995749) (lf 14295916691) (lf 140754468946156)) (node (lf 1270064576834273307) (lf 139100905906333) (lf 123710025162959) (lf 3244331)) (node (lf 100616656707719) (lf 125908377215173) (lf 132506789388489) (lf 139647641436176)) (node (lf 7449485359) (lf 7315497029) (lf 62129789599792) (lf 13087703092))) (node (node (node (lf 108862792384647) (lf 131956831289446) (lf 108862792384647) (lf 108862792384647)) (lf 1107989974220161190) (lf 117112082825364) (lf 141304358756543)) (node (lf 778303) (lf 140200551866551) (lf 1013431976446263456) (lf 3342661)) (node (lf 128104447402149) (lf 118211393167559) (lf 1639371844329504812) (lf 16912711708)) (node (lf 62125695688745) (lf 7449862223) (lf 974931) (lf 15033876576))) (node (node (lf 918828892453732493) (lf 12685107355) (lf 123709622493385) (lf 141304224686305)) (node (lf 1466531) (lf 141300197744801) (lf 130307497681061) (lf 3318163)) (node (lf 483375) (lf 5436416069) (lf 69826572574823) (lf 1753123)) (node (lf 97318524493969) (lf 53331750412305) (lf 1859795) (lf 16913006656))) (node (node (lf 14161191059) (lf 11658630518499585654812) (lf 53332555767885) (lf 3178761)) (node (lf 125906229469349) (lf 1630403) (lf 131407277777095) (lf 9663963152)) (node (lf 7315234853) (lf 181425459019852) (lf 132507191861423) (lf 98967321215016)) (node (lf 8855234388183685070992) (lf 123709085556937) (lf 16577781975) (lf 126457259802696)))) (node (node (node (node (lf 565253) (lf 125359358771296) (lf 565253) (lf 565253)) (lf 103915996881045) (lf 8043744303020015894674) (lf 140754468831420)) (node (lf 102265051635858) (lf 4362592315) (lf 140202699579599) (lf 3178801)) (node (lf 127005875364007) (lf 117111747289221) (lf 1080992019110461640) (lf 98966515908636)) (node (lf 11879702695) (lf 15906513101) (lf 141303419314385) (lf 123157382692916))) (node (node (node (lf 335889) (lf 2064619) (lf 335889) (lf 335889)) (lf 106115288703145) (lf 135804653084887) (lf 9445881521099734106334)) (node (lf 123708011454621) (lf 1581121) (lf 1153045214162190496) (lf 3342663)) (node (lf 128104984289445) (lf 118210990497927) (lf 132507057823917) (lf 12080021539)) (node (lf 26941055115281) (lf 14027448463) (lf 1007667) (lf 16107618416))) (node (node (lf 95667176464518) (lf 12550824091) (lf 6376104027) (lf 1157564759124345056)) (node (lf 55528357437477) (lf 106115557105825) (lf 128108474179749) (lf 3260781)) (node (lf 1417379) (lf 128106595147973) (lf 69826572574767) (lf 15301640227)) (node (lf 132503030849681) (lf 62128917192777) (lf 958565) (lf 1753283))) (node (node (lf 99516339626131) (lf 139101174472891) (lf 12839366271999406604316) (lf 3326221)) (node (lf 125905692565637) (lf 46734412161093) (lf 9076870068535266394310) (lf 12214992912)) (node (lf 12685025453) (lf 1925325) (lf 140203773255855) (lf 109962437656616)) (node (lf 12550840499) (lf 123709085556881) (lf 8523833435) (lf 139651399532616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8b611685cf0469 0x8a211ac5db046d 0x3ee04280fb0522 0x8a2424c1fd0461) (w 0x5aa425c08501ea 0x18a2157c2af056a 0xdb2426c5b70b7a 0xe8c02a484f8a2a)) (q (w 0x17cc24f844480ab 0x214e0d5823690a3 0x21562e785d90a01 0x1b242bc5570c4d) (w 0x21661c4805900b6 0x216e2e685d30c7d 0x10cc29d802b0651 0x105430286170862))) (q (q (w 0x217e301861690bb 0x1132430c5f30891 0xcdc223c4470b9a 0xc6421a444d892e) (w 0x1e82432c08b10c7 0x219e3d387a90a76 0x186a434c4c309dd 0x217a435c6030c9e)) (q (w 0x1bcc361486d8a76 0x1b7e37486de90df 0x180c30d48718daa 0x21d6144886a90e7) (w 0x193430182930c35 0x21e62e084d290ef 0x141243dc53b09c5 0x21f619e85f70232)))) (q (q (q (w 0x1dec3e387d10f5a 0xcf4282487f8f96 0x21fc28a87d09103 0x112a43fc77b0f8e) (w 0x17842154883867a 0x10c2442c4790857 0x180c30c48878622 0x222e19f84469113)) (q (w 0x1934439488d8932 0x22460f0816a911f 0xb22449c3110871 0x14c430e4895853a) (w 0x8542d9820c912f 0x85629d861e841b 0x1b222d9c5eb0c51 0x56c1bb869b0dae))) (q (q (w 0x226e2ba816a9133 0x45c119489d8a56 0x22861008222913f 0x7bc17548a38106) (w 0x229e19f8016914b 0x186a454c29d0461 0x19d434e48ab8512 0x104c219469d82b6)) (q (w 0x22be2fa8230915b 0x186a458c5c309a5 0x150c0b548b3852a 0x5aa45ac2b70572) (w 0xe741b848b78c0e 0x5f40b548b986de 0x22f62a0861e9177 0x22ca45fc33f0895))))) (q (q (q (q (w 0x81400b48c18c06 0x4642fc85069187 0x231e14a8222918b 0x44c11648c98112) (w 0x233615b816a9197 0x134a453c2f7114d 0x3540a448cf8986 0x14c430f48d181a6)) (q (w 0x23562ff862891a7 0x8ca46bc53b0b41 0x11ba46cc5cd0bb6 0x17d411948db8c0a) (w 0x237e2e2842891bb 0x18b234dc69b02b5 0xf0c2c348e18aae 0xd04461823291c7))) (q (q (w 0x11ba461c1190bf2 0x84a472c41d0132 0x155c27748e78b7e 0x17ec11948e98986) (w 0x35406b874511d7 0x231e0fe88c691db 0x23be1a183390fe1 0xb2a478c0e30419)) (q (w 0xc5c27348f3839a 0x23de30685dc91eb 0x1b9247cc5c50421 0x21be2b3837710de) (w 0x18fa47dc2a70591 0x1bbc33648fd8c06 0x2406001869711ff 0x138c27381870aa1)))) (q (q (q (w 0x24160c3814c9207 0x5aa483c5510302 0x1b12484c2810526 0x23fe1bb800311fe) (w 0x1342485c6ef0d89 0x151c271490d8b76 0x24462a384e4921f 0x244e10386070bb9)) (q (w 0xa0e141829702d5 0x12aa48ac0e309a5 0x19d43394917891a 0x19d6100807c8ce7) (w 0x109448cc5c1099d 0x247610185dc9237 0x228248fc4190c1a 0x1fc46348a180fe))) (q (q (w 0x248e07181329243 0x231a492c20302d5 0x170421448c7810a 0x24a630285dc924f) (w 0x17a4495c479084d 0x24be06d8212925b 0x1f1a498c2ad05d9 0x12b2499c7cf0606)) (q (w 0x6042d0493587be 0x72416449378b52 0x168449b85529273 0x24f6305816a9277) (w 0x109249fc3e50955 0xf3c25649418606 0x19bc33680029287 0x69c0cf82ea8cdb)))))) (q (q (q (q (q (w 0x84c2e284268cdf 0x69c0cf82ee928b 0x16a41cf8552928f 0x106447b49498b46) (w 0x1e6418187a09297 0x253e34e86ec929b 0x1ec24a8c5310b49 0x16924a9c7b90606)) (q (w 0x24941184955879e 0x8824abc0d5023e 0x9742ee495983fa 0x257608a816a92b7) (w 0x1c24afc29d0c4d 0x24040ad496183da 0x258e07e89589203 0x259630582070bb9))) (q (q (w 0x56a4b3c3df06b1 0x16ec26746978d2e 0x1b16362837692d3 0xd6213dc27b02d5) (w 0x724491496b8606 0x25be46f821292db 0x60c11149718bd2 0x25d62f4821292e7)) (q (w 0x63a4bbc0790411 0xf943824979809e 0x10437d497b87be 0x1524272497d808a) (w 0x26062df862892ff 0x199e33486670005 0x1902334c4790951 0x14bc49e49838566)))) (q (q (q (w 0x261624184a8927b 0x1c824c3c6030c81 0x62c14c498988f2 0x159c150894e9317) (w 0x253e3128629033a 0x2ca4c6c32309cd 0x7e4118498f8176 0x264e19184389323)) (q (w 0x265620b82050bb9 0x265e3d681190ef5 0x17724ccc4130891 0x19224cdc26104be) (w 0x5943058123056e 0x71c165460b81aa 0x9ee142827a933b 0x13924cfc55f0c49))) (q (q (w 0x18a24d0c4e70742 0x170c26849a3854e 0x168a4d3c213134b 0x18a4d4c5a9073e) (w 0x5f411049ab8352 0x26b60c086190baa 0x14824d7c5570c49 0x11541b5836f0806)) (q (w 0x5740b082bc9363 0x26d62bd816a9367 0x5aa4dbc4970889 0xbc4176817f04fa) (w 0x106424984449373 0x26f620d844a9377 0x21e421449bf8bf6 0x190a4e0c5e50606))))) (q (q (q (q (w 0x270e2fd82b30932 0x12c622784b10895 0x2716022803f0e09 0x271e144883f04f5) (w 0x9f613e828b02d5 0x24cc145c5e50851 0x130c27849c98f9e 0x1ac637986b09397)) (q (w 0x41411049cd8d9e 0x8ca4e7c16103fe 0xf0c2c249d1806a 0x15842b1889893a7) (w 0x275e262850093ab 0x13c24ecc5571395 0x77417849db8aae 0xbcc158827c93bb))) (q (q (w 0x9f449849df85e2 0x277c0f481dd02d6 0x278606084ba9263 0x12fa4f1c5bb09dd) (w 0x14c430c49e587ee 0x27a610f84e893cf 0x27ae1f884970979 0x14224f6c4930971)) (q (w 0x7a40b549ef865e 0xbb417982ad0562 0x27ce08f822e93e3 0x18924fac55509dd) (w 0x196c30d49f78aaa 0x27ee156816a93f3 0x27f62fa82b3045d 0x270a4ccc4511331)))) (q (q (q (w 0x14ec30c49c38caa 0x23862f588e093ff 0x7fc45dc1a11175 0x280617982230452) (w 0x1422501c5d90441 0xe7c25f4a058bee 0x145c20185a8940f 0x1661d280589413)) (q (w 0x1402339c6730005 0x124c2234a0b8be2 0x283e24c8446941b 0x131428585f70a09) (w 0x21140e587169423 0x285612982bc9427 0x892466c2b91199 0x6ac1174a178202))) (q (q (w 0x180c15c86411433 0x69c1194a1b8bea 0x5ac50ec1fd1092 0x27ca50fc5c90c0e) (w 0x17e442449f38bf2 0x212450e8a149443 0x288e1a08370942b 0x21824b9c9730449)) (q (w 0xa741164a258932 0x1652514c10b144f 0x15543244a2b8aae 0x1c4a517c29d145b) (w 0x1772518c1c9038e 0xa741174a3384b2 0x28de0cf822c946b 0x13ca51cc8cd1091))))))) (q (q (q (q (q (q (w 0x17f430c4a3b8986 0x28fe2fe861c947b 0x28541114a418a62 0x17d451c4a1583fa) (w 0xacc2fa88489473 0x7f450d89089487 0x291e49e8640948b 0x292638381cb1015)) (q (w 0x138a525c03100d1 0x5aa526c53d0626 0xa6a527c28d04fe 0x1902528c15d02ca) (w 0x131427f4a538baa 0xac451b82f094ab 0x295e0c084e4946f 0x191c32185751279))) (q (q (w 0xddc48586b294b3 0xbca52dc30f1217 0x13a252ec28503d2 0x298630b8a5f8ba2) (w 0x28042ea85290c31 0x280614482ed0446 0x191632285c90c8d 0x191e3fe83031061)) (q (w 0x298e01281850209 0x26aa02ac02700a9 0x34c53140318062 0x82606b82089357) (w 0x161a307c52f0c1d 0x14ac2c045878a56 0x160e29585828b03 0x131a1a6c2f70699)))) (q (q (q (w 0xbdc1a544c785f6 0xc9617a83248697 0xcb220fc2f9083d 0xbd4193432d85ea) (w 0xca617a8328864f 0x1132195c2f50655 0x354091444d88aa 0x49e06a81268247)) (q (w 0xd3a092c0d50249 0x14ac2c2434f85ee 0x153e294854e8b0b 0x154a2a8c5290aa1) (w 0x34c08245538a52 0x40e0698102820b 0x422083c0d3020d 0x14ac471410981a6))) (q (q (w 0x97e12f897691c7 0x22ea4bbc2391485 0x14ac4e948bb81a6 0x43e066810e93a7) (w 0x3aa088c0cd0221 0x32c07640eb8196 0x223622a888c81db 0x2452521c5ef10ad)) (q (w 0xa4c4d649158bce 0x8d62e68234935b 0x241a4abc5f912ad 0x5a44e749078a52) (w 0x21761c3885c939f 0x2162461c2f71185 0x19c400148598022 0xe33580028ce3))))) (q (q (q (q (w 0x56a335c69302b5 0x1a640ad46938d2a 0x1a56360837682b7 0xdda34cc6c306ed) (w 0x1b241bb46c18d8e 0xdde36583768d87 0x1a52335c6f10cd5 0x1bcc36d46958de2)) (q (w 0xe37980028d8f 0x1a62349c6f30d25 0x1bbc33d46998de6 0x1a36377868c8cf7) (w 0x1aea359c6ef0d65 0x1ba40ad46bb8dde 0x1b0637486c082b7 0x1ad2341c6d70d05))) (q (q (w 0x1b5c35e46b58dae 0x19c636b86708d7b 0x1a22361c6d70d85 0x1ab434846898d5a) (w 0x19f6356867c8d23 0x19fa355c6ad0d55 0x1f9c00b467f8d5a 0xe061c080168d5b)) (q (w 0x5a17cc2f9002d 0x1d2c00b42f585ea 0xbde17b80168d93 0x5a17dc2fb002d) (w 0xe1c00b437b86f6 0x1b2e3be8016870f 0x5a36bc7e3002d 0x1f7400b46db8fb6)))) (q (q (q (w 0x1bbe3e280168dd3 0x5a378c7eb002d 0x1fa400b46f38fda 0x1df63ef80168e97) (w 0x5a3d7c7af002d 0x1f8400b47c58fca 0x1e5e3cb80168fb7 0x5a381c703002d)) (q (w 0x541c440178e4a 0x1c963a68388802b 0xe22005c00b0711 0x1da439240118022) (w 0x1ab63b486ac8713 0x97a263c0d9098d 0x324364425f81ae 0xbee06c82fa8d93))) (q (q (w 0x1b5a365c73d0d95 0x1d4436d46d78ec2 0x1ba63aa86e88db7 0x1bc2377c7490ddd) (w 0x1dd437946f18ee2 0x1c963b6874a8de7 0x1eba3a5c7590ef9 0x1d943e2474d8e8a)) (q (w 0x1df63ae87da8ed3 0x1c0a3cbc7410f2d 0x1c6c00b46f98df2 0x1c0e4ab822c802f) (w 0x21723d7c5ef13b1 0x1442c47c586fa 0x1f762e182128fb7 0x13523efc0e3134d)))))) (q (q (q (q (q (w 0x22c410747e181c6 0xc6417c47e381c6 0x1f962198439082e 0x3843f3c1fb1201) (w 0x1f8a3f4c20d0422 0x17e428247e38bce 0x186a3f6c1190fd7 0x21762a788598316)) (q (w 0xb124abc8cd115d 0x276613789a7854e 0x298e2f085df1009 0x134c0b983971131) (w 0x15b42d14a6589a2 0x6bc15d4a678a26 0xaee30188fd0c86 0x29a63d385570f45))) (q (q (w 0x29ae41983030ffd 0xb22536c2a70f85 0x3d41124a6f839a 0xbe2539c1fd14e3) (w 0x185a53ac8d9022e 0x177c418485d90ba 0x29e61f884b494ef 0x29ee2ef85e30f41)) (q (w 0x15b453ec1190a01 0x38c2f3820e94ff 0x76c0f389fa9503 0xbc2541c2f305da) (w 0x293c0ed8a858562 0x292c1194a879506 0x114c21a4a4b8bf6 0x2a2e01482209513)))) (q (q (q (w 0x5ac4e7c9cf03fe 0xbcc17689ad0342 0x1abc1864a019402 0x2a3e20888fe951b) (w 0x134a548c3dd0959 0x172430d4a9381b6 0x2a5e241844e952b 0x22da54cc8df0421)) (q (w 0x22de30f861b0302 0x190a54dc10d1201 0x15542ca4a9d8c06 0x22244c38531153f) (w 0x99454a88fb101e 0x72416482cb053a 0x28061448a00952b 0x88c01481870209))) (q (q (w 0x187c30d85d50442 0x2a543e482891543 0x42c0994a958252 0x7f44ac822f01b6) (w 0x994552c7b31547 0x198c165829d0be6 0x128c15f81c90592 0x273c1114aa78b12)) (q (w 0x76c0b549cf83fe 0x26ac03841e783ce 0x12342544aa98252 0x5ac027808e9557) (w 0x8840d680230402 0x1c4554806f0452 0x113a556c129139e 0x187440385d3067a))))) (q (q (q (q (w 0x165c29884830aae 0x2ab41e785990956 0x1fbc38381e705d2 0x20243aa8045007e) (w 0x2ab60948289139e 0x1644557c90d0c4d 0xa7409889170b1e 0x201455681b305d2)) (q (w 0x193c40785eb0512 0x298c54a8aa70f92 0x18b4154869c955b 0x11cc1ea858f06ee) (w 0x123425484ab08f6 0x70452480bb0e52 0x2ab416b8aa5036e 0x203c2f582890ea6))) (q (q (w 0x162455387c90c9e 0x17ec3d94a49952a 0x121446a4a499492 0xf541ee8376952b) (w 0x2a9e2ff8624954b 0x89c2a785d50c39 0x2cc4d5804f00a2 0x2ac62998592955b)) (q (w 0x2a9a559c5d30895 0x2a9e2c78aa5090a 0x2a9431386010d39 0x1eca55aca950b1e) (w 0x2ade52487c90472 0x37c33882a30d35 0xec11b810b0266 0xa740e48753100a)))) (q (q (q (w 0x2ae60fe88010bf6 0x12a255dc8970b31 0x9e42398abd890e 0x1a743358aa50d4a) (w 0x91c55c4abf848e 0x72416482410596 0x29240948ab7057e 0x42c11b4a499002)) (q (w 0x17ec06f8ab78266 0x2b061518abe9573 0x17f430d4ab99572 0x4c42684ac38c52) (w 0x165c31184aa958b 0x2b260e488fa958f 0x4ca565c1c90595 0x79a566c0cd0196))) (q (q (w 0x2b3e37f87bd0e8a 0x2b3c568c5fb1545 0xb944e781e6959f 0xec024817a95a7) (w 0x1a7413a853501be 0x11c455286ab0cfe 0xaac24682a90952 0xf94566820b014a)) (q (w 0x2a3a024cac707ba 0x5ee23c84270076 0x8e43dc80490e41 0x12614e82bf05d2) (w 0x4a417289cf159d 0x2b340bd804884eb 0x12656383dd07aa 0x19fe37f80bb0e41)))))))) (q (q (q (q (q (q (q (w 0xb9c5688acf82f6 0xf541ee82750092 0x298c5668ac707ca 0x2a8a024ca49053a) (w 0x1f0c13ac5fb0472 0x126327829d0092 0x2a8e36186e10a71 0x12ac23b848906ed)) (q (w 0x19ca563caa5095a 0x2a545638ad18076 0x292402485eb15ab 0x11c455e4049959a) (w 0x8ca56bcaa5157b 0x256406d81330216 0x17ec0fe8ad98472 0x193c02487c315b7))) (q (q (w 0x4cc085822c8093 0x1ed411c895901b6 0x20742f58ad5053a 0x193c5248acd0092) (w 0x2b5623884248093 0x11c456ec4850951 0x2b862f98a9c95bf 0x2b5a571c8d30b31)) (q (w 0x2b5e5718ad195a2 0x2b9639c80bb0e2d 0x2b5a573c23912b1 0x1260248a49159a) (w 0x2aea574c5ed09dd 0x2924566860315a2 0x2bac3318ad695d7 0x29242c484a3159a)))) (q (q (q (w 0x181c30d40498092 0x2b1e56f8ac695af 0x2bae13c815b0d4d 0x152548c4771521) (w 0x2cc21b8aad031a 0x89a02ac0890c3a 0x2bb604480b31356 0x1cbc577c0891559)) (q (w 0x2bbc38b4af18e1a 0x2bbc3904af38e72 0x175402a4aef8dfe 0x11cc56e405595da) (w 0xcfc04182f495bb 0x25640f38aa895db 0x1c6c57ac239139e 0x4a437a87210e66))) (q (q (w 0x10c417e84d48deb 0xaa434e853501be 0x1c6e56e8aa50556 0x1ec42ef84530f86) (w 0x104c14e82750f72 0xb545544af787be 0x8e413a8a0112b2 0x1344072830c9403)) (q (w 0x256257cc5df099e 0x1ee456982391552 0x186c2948af90ec2 0x162c2fe85bb0c3a) (w 0x4a4246862d0c52 0x2aa61ee83df079e 0x18a406d858b1219 0x177c24689590c5a))))) (q (q (q (q (w 0x2aa437f870d0472 0xf9456e86c50d66 0x1f0a486c3dd07aa 0x1dd442087171402) (w 0x1bd42108af7121a 0x104c02a83cf07ca 0x1bd602481290b12 0x210438b8af50f85)) (q (w 0xf9437a85eb0eea 0x1f0a37ac129079e 0x17242ea848d15b2 0x2be2486cabb0956) (w 0x18b4314858b0b76 0x114c362871b0d66 0x177c2f58add091a 0x1ee43e187b10cfe))) (q (q (w 0xf941ea83dd0dea 0x2b34210890d07be 0x21ac0248adb0826 0x2bcc47d87228deb) (w 0x2436094841300aa 0x1c6a500c2710595 0x1f3c3e385df08a6 0xf7c2098acd054e)) (q (w 0x2aa62468ac28e37 0x2b0e57185eb0e36 0xb2416582711581 0x82c4868ac30fb2) (w 0x2b8c1f28acd0b12 0x89c0168328921b 0x10dc2ea84530742 0x22430d861f0866)))) (q (q (q (w 0x24340638ac38826 0x1242c484a30cc6 0x7f455c490d8dea 0xb24165829d15de) (w 0x2b341058af10e46 0x1543018abb07ca 0x15609485890826 0x7f42ee8883098d)) (q (w 0x1f4c3e387ad08a6 0x2b0255cc5f30826 0x2b0655d8acd0416 0x2ae416582710592) (w 0x2aec1ef86f500aa 0x156024890d0c06 0x2b041d0816d0a9d 0xb24165861d086e))) (q (q (w 0x128c0638ab90112 0x2aec1ef84130b12 0x1bd448680550c06 0x172430e40498092) (w 0x4cc0c3810b0466 0x88c06d8029020a 0x1ed40fe812912b2 0x23ec40e40558092)) (q (w 0x1ed402a82390f96 0xcec1b540c78092 0x67444b85948deb 0x2afc0ba8ab6912f) (w 0x180c2fa8abb112e 0xb24165829d018e 0x7f402a82390f96 0x82c56680490f6a)))))) (q (q (q (q (q (w 0x15619b88508093 0x11e40bd83d50959 0x5437740c79522 0x217244bc00b0022) (w 0x1c6c24686290bfa 0x1f1c22988870b12 0x17ac3e58413008a 0x128c3108663122e)) (q (w 0x177c0638a490b12 0xb2c3918acd0f9e 0x124144829504ca 0x1f643018ab88e37) (w 0x2924022871b121b 0x1f2c39185df018e 0x9941658acd0f9e 0x1260248289052a))) (q (q (w 0x189238dc5e5018d 0x1bca520c5931482 0x2ade420800b0022 0x2a7255cc04b00e1) (w 0x14c42c94abf8c9e 0x2b4e11c82309583 0x1d0a56cc0450f61 0x2b1c174869d0472)) (q (w 0x18943168601053a 0x12340d984ab0b1e 0x17ac0e081b715c7 0x2bc6154862895df) (w 0x1a74579c601091a 0x17ac5778747158e 0x2bbe0e081b70392 0x256437989ab1495)))) (q (q (q (w 0x7f411c808500fe 0x1ce450987c3155a 0x6cc094847910d6 0xabc02780709497) (w 0x5ec327872105de 0x1bfc3de87450f86 0x1c4509417b8e86 0x256417989ab0c9e)) (q (w 0xf541ee817b0472 0x4a452584ad079e 0x2bbc0e581b30b12 0x15ac2618ac482f7) (w 0x1b0c29886eb0b26 0x11dc375c48b0c3a 0x1f3c0db84ad0956 0x2af40e487d90c06))) (q (q (w 0x2bbc0bd874715a2 0x2b3a0bdca630392 0x28f43134a4b8e86 0x61c118829d05ae) (w 0x25641118029020a 0x292c2fd81fd0472 0x245c1ea83dd0b1e 0xb5e0e581290bd6)) (q (w 0x21ac39c80bb1425 0x13444194a1388f2 0x36c21385c112ee 0x1644525823912b2) (w 0x284c25683d507ba 0xb5e0e5858905ae 0x245c509c2a91569 0x6dc2f58ac70d3a))))) (q (q (q (q (w 0x28f60e487470382 0x12ac23b84710dd5 0x1f6430181b7095a 0x1d1c56881c9147a) (w 0x7240bd82d70f9e 0x13443af417b94c6 0x12216bc0cb01a2 0x2b8a0bdca4902f6)) (q (w 0x2a0c327881d0bd6 0x1d6440b87b50472 0x7243e581c1036e 0x1caa375c1cb0e12) (w 0x1c2437580bb018e 0x72c0bd87570f96 0x298c52480490392 0xe641ea8a8e818f))) (q (q (w 0x12b4213842b0036 0x1d1c39184790152 0x31c1328289052a 0x1240e48a4914c6) (w 0xb5c509869c8037 0x1a72063c591154e 0x2a9c55a862504a2 0x17ac24684ab0b1e)) (q (w 0x1d1c0e081b702f7 0x222c17a41cb8392 0x10cc21880830116 0x21ac3ba87ff08a6) (w 0x94620984ab0906 0x1140e481cb1219 0x1bae435881c8397 0x16b4486c48d0c49)))) (q (q (q (w 0x6dc48b858f018e 0x1352063c5eb0382 0x10c406d82fd0bbe 0x7f411c84530442) (w 0x21ac41987c30ffe 0x1140e582510b22 0x1baa063c0c70826 0x31c3ab87cb02f6)) (q (w 0x1240e081b70392 0x72c3e540c78036 0x72400d80c70512 0xb5c0bd401b8092) (w 0x6dc53b89170b22 0xacc32f40498382 0x211a063c2f305d2 0x6de3e0817b92ee))) (q (q (w 0x12600d80490036 0x2a940e5c48b0955 0x72402487d684a3 0x2b6c3e040498036) (w 0x165c1db84aa8b23 0x1642375caa506ee 0x20c438d8737050e 0x2b345684591959a)) (q (w 0x6c2c84a13895a 0x164600d880d0092 0x4cc26884c30221 0x9e40a7853501be) (w 0x11c437586910d56 0x1c6c548820b1426 0xb2c1648247159a 0x203453b88310fae))))))) (q (q (q (q (q (q (w 0x12600d80490b22 0x1f022c8c5ed10d1 0x114c21946eb8bf6 0x1c8c3e380890e37) (w 0x91c3134a138826 0x22c45f86f0947b 0x1ff422984330106 0x1bae20980450dd6)) (q (w 0x292626a803b0619 0x1922525c2a30591 0x1bac0244a638be6 0x6e00d881b0036) (w 0x1260ca81970c4d 0x1bae0ca81970c59 0x109a53bc64f1111 0x14dc36c86950822))) (q (q (w 0x12b42548391075a 0x2ab62ef8aa782e6 0x2ad631385550b4d 0xfa43668abd0d29) (w 0xeb4184803f0d9b 0x2b3e34c86ce958f 0x8a411381fd0481 0x246c1a88ac695a3)) (q (w 0x177c25684a9155a 0x2b3c1f44aad8036 0x1b360e386cc959f 0x74c29b86c70d41) (w 0x14da571c1730722 0xe44577c6950db2 0xc0c5634af582e6 0x12a425685df1236)))) (q (q (q (w 0x2b7c5358424958f 0x14c457a8a770822 0x2b1c25684a9075a 0x24ca535c5df0512) (w 0xeb41848a6b0d9a 0x246c18184ad0952 0x246c32385df154e 0x177c00d8aad154e)) (q (w 0x29ae0b98aee8d9b 0x16ec26185670c49 0x54c0b78a65154f 0x1a6435086e503a6) (w 0x17dc19e844482a7 0x29960b9853683a7 0xd441d68487159d 0xe4409884d4955b))) (q (q (w 0x2ab62ef8aad071a 0x88a38dc4130e35 0x2ab2563c1fd0472 0x114c2244aad807e) (w 0x23f257bc41315eb 0x17dc2b68af98c96 0x2bee3df87bb0f86 0x12a4256801b1559)) (q (w 0x2bf608f8908955b 0x7f42ee856d098d 0x180c2f9864b11fa 0x1ffc3d88aff8826) (w 0x2c063fd87ef0ff2 0x1f62581c64b15c1 0x1f543e987ad15fe 0x2bf441d4aff8f92))))) (q (q (q (q (w 0x242257ec0d51082 0x2c1606a852b0356 0x120c00d80451601 0x12a43668aad091a) (w 0x2c062b38626955b 0xacc175828514b1 0x1ff2583c6530472 0x17cc57b8b09808a)) (q (w 0x20342468483108e 0x1b3636684a9155a 0xfa2556c2490b8d 0x2bec3e049cd939a) (w 0x65c0c989ca95f7 0x2c3626184d09617 0xc245474b0f8bbe 0x8a2588c4270856))) (q (q (w 0x2c4e11c88ed138e 0x2c561d983b709dd 0x1cda57fcaff0fad 0x2b1a58bc289050e) (w 0x19b43514b198512 0x2c6e1c6830c8d47 0x2c760aa8ae305ad 0x133a58fc56d0b51)) (q (w 0x24241134b218986 0x2c4c3eb87490fa6 0xf443624b1383fa 0x8e414489589647) (w 0x261a593c17b164b 0x1f543ec85750572 0x2c4e5898b270fae 0x1f043d688750f85)))) (q (q (q (w 0x1f6445a88889653 0x8643eb87d50fa6 0x7f411b82330472 0xacc1754b2b81a6) (w 0x1eb432c87be965b 0xe6c5774b2f8f82 0xe541cd84d49663 0x1ac40228b1a9667)) (q (w 0x159c0a986e508e2 0x16ec01d8625075e 0x4c458784d109aa 0x1bac2ef8ae3163a) (w 0xfc255838f0bd6 0x54e00d86cd091a 0x89c571c5d50c35 0x2cd61cd8a6a963b))) (q (q (w 0x1a6415086e51601 0x134458785bb1132 0x2c062f585df1666 0x2cde532869d0dc5) (w 0x2cdc59a82a11529 0x2c3c2dd894e9673 0x17ac2ef8b3909a2 0x16ec59b84d0929f)) (q (w 0xebc31686250542 0xe3c2f585df129e 0x11e413c89a6929f 0x1b8435586b5061a) (w 0x134c0228a650dc6 0x4068815905ae 0x12ac1c78131129e 0x177c00d820b091a)))))) (q (q (q (q (q (w 0x54c0de81b50d9a 0xa8430085b282a7 0x12ac098894e82b3 0x192c32787d4929f) (w 0x1f6432c88449673 0x117c47f4b399672 0x1f5c329884691ff 0x1f2259ccb391086)) (q (w 0x2c5c1144a139426 0x86c5224b3b8472 0x1f4c3ec86030c36 0x2c4c59387d70e92) (w 0x2c4e59c8b290bf6 0x2b1a593c39b099d 0x11c42398a13162e 0x2cfe3698480967b))) (q (q (w 0x2b964bb8ae505e5 0x2cf45098b17043a 0x2b9259ec47108e6 0x11ec5098b170472) (w 0x19cc59e837708ee 0x2b96022803b007e 0x1f1c59ec40700d9 0x1c5a5a0c7d50e02)) (q (w 0x25dc42287ff167a 0xc4022803f1682 0x2cac0d98ae50752 0x2ce459485fb1626) (w 0x54c0948b131356 0x1d1a4d5c01b0d9a 0x26ac3b7877310ea 0x101c2d249ab82a6)))) (q (q (q (w 0x2c4e19e84fe95cb 0x10da595c56d0a22 0x92c05c4b3d8826 0x19b434b829f058a) (w 0x23fe59988fe9683 0x135458d84710d31 0x1b3c35886c714ca 0x23fc2558b3307d2)) (q (w 0xcf4203836c87d3 0x1ffc41d87170a22 0x17b451d46b1908a 0x23fe13282c48d8f) (w 0xec45a04a3b853a 0xfa45a0c48b0956 0x6d42ef81bd008a 0x6c098803b038e))) (q (q (w 0x185a1f4c9ab0d9a 0xb5c32586030a62 0xfa43b787730ed6 0x54e2ef801b02a6) (w 0x122425583af0c49 0x1b360fe8ad287d3 0xdda1d8c3b10955 0xbd24d5c6731682)) (q (w 0x1c6c3d84ad3805a 0x1143fa4b418f66 0x2d1608f82369687 0x10cc19f80830dad) (w 0x104c229844b10ca 0x2d1e3dc85fb1686 0x2d2630f85430209 0x6f401d875f1355))))) (q (q (q (q (w 0x26ae2388477036a 0x2c9432c88c71691 0x1ee44d587cf0472 0x11e439782950252) (w 0x20bc5a388051062 0x18624d5c01b02a6 0x192c1328ae1116a 0x2dc41982c50c06)) (q (w 0x120c4168761091a 0x12a441787b91062 0x25dc2468832916b 0x22d43e787b90952) (w 0x54e0a9801b1356 0x292408886910d6d 0x4cc5998b0f008a 0x177c48080df02f2))) (q (q (w 0xb2c1648247159a 0x2bdc3fe48b58076 0x220a480c5fb101a 0x272a4d5c41308a6) (w 0x292c45a4a498bda 0x444001868a968f 0x37c0bc8133161e 0xec1238acd15d6)) (q (w 0xa8c5a4c20b08f2 0x54c5a382cb0592 0x1ecc0448b40968f 0x2c5c13a4b4b8e42) (w 0xa740228a131696 0x10c4576844a84eb 0x114c2fd88650866 0x1f243d687c70826)))) (q (q (q (w 0x17ec3664aed8e92 0x150c30287da9697 0x221c30f861b0e9a 0x114c144808b0106) (w 0x2d040f984070826 0x1bfc3d987c10f62 0x2d2c3de87bf165e 0x22c3784b4195da)) (q (w 0x11401f8b40969b 0xa7413a80a51683 0x284c58b8ada84eb 0x2c5c5614a13808a) (w 0x2cbc39087b30f82 0x2bb2509ca130f5a 0x1dc44e34ac3808a 0xac456d8aed8512))) (q (q (w 0x2aa2561cac31682 0x1f0459482890bd6 0x29456187ad165e 0x54c00d82751426) (w 0x23043ec4275968e 0x442460c7d71672 0x16ec31684ef0556 0x1a2c1f483af0756)) (q (w 0x129433680030d8a 0x2b4406d8133122e 0x1d1c23884770252 0x1f5c23c8723052a) (w 0x48411b4a138076 0x18b4277829d0fa2 0xfa41d783ab0b76 0x19b424686c50956))))))))) (q (q (q (q (q (q (q (q (w 0x284c042807f0dde 0x1d1c23884770076 0x23043d681fd0bf6 0x17ac00d84790e46) (w 0x54c00d87231182 0x6b40b548c188f2 0x181c2a1806f05de 0x22cc30f840703e6)) (q (w 0x1c843d886ff0cfe 0x1d143df8b2f0f82 0xfc56d8b170f7a 0x6c4608b17008a) (w 0x9d423c8b4702a6 0x104c044843684eb 0x230614e86288cff 0x225a509c0d315a5))) (q (q (w 0x123440748978fa6 0xe341c8891a9553 0xec2ef8b109587 0x2b3425684a9075a) (w 0x2c6c1c689cc95a7 0x2bfc05b82c8939b 0x120c0a9801b091a 0x2b3a57fc2750952)) (q (w 0x18043134b41807e 0x2bec5928900968f 0x133c26a84c301b6 0xfc4e68b410722) (w 0xec24684870bbe 0x12b425483ad0906 0x9d400d8aff008a 0x27362b988fc9203)))) (q (q (q (w 0xa4c57dc5431111 0x9d40a98ad295ff 0x273c0b542759202 0x2d0632588729203) (w 0x2d3e16582651062 0x20ba5a8c01505ed 0x1f3c0a9801b169e 0xa9c4194b4f84ea)) (q (w 0x54c3e782c9169e 0x2b6c3dc4b4f84ea 0x150c0c74adb8512 0x2b6c4184b53809e) (w 0x2d5635d86c495b7 0x54c13a8adb169d 0x9d61e7837082a7 0x1fc256dc5310b55))) (q (q (w 0x2d5e0a98b4f808a 0x15d4162829d130d 0x2d04325890904ca 0x1f2c3ac88171036) (w 0x2d6e2fa87b496b3 0x192c47e85751211 0x12a4241881b1682 0x20645ad8b5896bb)) (q (w 0x6d40de869a96b3 0x6f40da894e96bf 0x29ac0988b00929f 0x2b42535c1bd036a) (w 0x1cac06d8089052a 0x29aa580c47b1666 0x253e4a7845f0912 0x253c16482a51169))))) (q (q (q (q (w 0x1d5c094881b1602 0x22d621087cb0bbe 0x1402535c2a50591 0x2aaa580c571023e) (w 0x6c5ac881d116a 0x2d0245ac1531026 0x11e440d872b052a 0x6c40c8b5b16ba)) (q (w 0x22d44008759102e 0xa945a44b5982a6 0x11dc4a782cb0592 0xeb4567494f8eae) (w 0x12a42568ac3038e 0x207456f894f15a6 0xd4445a880116b2 0x1f2c2ef801b16ae))) (q (q (w 0x2bfa45ac1531026 0x7a452c494f8c96 0x194c2fa82b3160e 0x2c008874a95a7) (w 0xbaa583c817002a 0x2d5e11c8b498562 0x181c0b581dd0f6a 0x205c30f861b0a86)) (q (w 0x206c32c82890eb2 0x54c00d8819116a 0x54e031806c8037 0x22fa45ac5d10c91) (w 0x233432148bf8bf6 0x2d66301864b15fe 0x10925adc413089d 0x24244804b5d8822)))) (q (q (q (w 0x29e1c980a69203 0xe4e31685b50c55 0x2962315c6070c39 0x291a316c653055e) (w 0x194c0f481dd055e 0xa1c0448ac6948f 0x14442b689a8958f 0x194c2b68a4716c3)) (q (w 0x114c20981d296c7 0x2d96197844683a7 0x14445b3c33d06e1 0x2dae041843296d3) (w 0x12a25b6c6070c31 0x12344234b6f875a 0x2dce01d866c96e3 0xca25bac0111425))) (q (q (w 0x12143614b778016 0x12143624b798912 0x23bc2834b7b8912 0x104456a48ef8ade) (w 0x210400a8ab695ab 0x7a40ee816a956f 0x2dfe1f084aa96fb 0x2e0606b80d30441)) (q (w 0x2e0e22785d70a09 0x2d4619b833f16a1 0x20f400a80110e49 0x2e1e1c684ce970b) (w 0x21925c4c08305ed 0xc541b94b8b8826 0x35c4948388971b 0x48a5c7c2fb05ee)))))) (q (q (q (q (q (w 0x2e4628284ff0356 0x10d2263c52d098d 0x2a2c1114b938106 0x2e560d785829517) (w 0xbe25cbcae111fa 0x15cc49d4b998836 0x2e6e2a0885e9277 0x2e761ac83b30955)) (q (w 0x2e7e3c3823b0f71 0x292a5cec3d11739 0x2c2c1644ba18372 0x2e961d083289747) (w 0xd625d3c3d10395 0x2c542554335866a 0xc3c35a86e0962b 0x2dbe5b784ac9753))) (q (q (w 0x2eae1d783ab09dd 0xcbc1ac4b15962a 0x2e8e1518ba2975b 0x11125d7c113045d) (w 0x5dc0754bb1893a 0x2cae2f98b2a9767 0x10aa53fc51314fd 0x15542784bb58616)) (q (w 0x2ee61f584bc976f 0x16ca5ddc5f5130d 0x195c30b4bbd8906 0x2f0629d8616977f) (w 0x9fc5278b7d1509 0x28dc4dc4bc393e2 0x291a4dcc6550566 0x16aa51bc5f10ada)))) (q (q (q (w 0x14c42674a478a7a 0x29da5e3c4c3178b 0x15d452782eb0b3a 0x193c4c34a77930e) (w 0x2f0e32c8bc29793 0xd325e5c3df0955 0x13ba5e6c4490782 0xbb25e7c5590662)) (q (w 0x19a25e8ca5d055e 0x1abc1874bd3891a 0xa3c38e4bd58cce 0x2f662a4861c97af) (w 0x13925edc48d1795 0x1e325eec53f01fa 0x17944a04bdf9796 0x2f8626284e49283))) (q (q (w 0x112a50cc1af1431 0x1fc3654be38826 0x22c04186ca97cb 0x13e41e3858297cf) (w 0x2f2453b8a9d1436 0x29de4fe85f50566 0x27f25f4c0bb0df5 0x2fae08f857b14a6)) (q (w 0x18925f6c28f10d5 0x5dc5774bef8aba 0xbaa5f9c4d317e3 0x17bc4d74bf58302) (w 0x2fde2098430935f 0x1e425fcc30309a5 0xc5c2184bfb891a 0x22b25ffc45717fb))))) (q (q (q (q (w 0x67c0924c0188a2 0x301620185aa9807 0x258a543c0c1150d 0x2145f242918522) (w 0x12d417384b692c7 0x12f25f2c49707d6 0x109a603c4550806 0x27ea232c45f08ca)) (q (w 0x10ca4fdc2eb16ae 0x19125abc4310056 0x115425a4c098aea 0xc6421c4c0b8806) (w 0x102425d4c0d810e 0x13fa608c657181f 0x17c42bc83398672 0x17c42b6863e9827))) (q (q (w 0x305e2fb8b12982b 0x30662b9849b0c89 0x112a60dc26f0421 0x61c0814c1d8bee) (w 0x3086147861e983f 0x186a441c5f71105 0x138421b4c23851e 0x10d618b8434984b)) (q (w 0x100c613c45506e1 0x30ae14686189853 0x185a616c5490c06 0xf042254c2f8a82) (w 0x71c16443c18892 0x30ce1d0854e9863 0x139a61ac53b09c9 0xe8430b4c37864e)))) (q (q (q (w 0x14ec2a083289873 0x18fc5ca86429877 0x2a262098a88987b 0x104c61fc453110d) (w 0x310e1f683729883 0x187a622c1f90bb9 0xfdc25b4a07940e 0x312618b8438988f)) (q (w 0x10ca625c4990969 0x14ec5b64c4d882e 0x31460d085a6989f 0x236a629c4c509cd) (w 0x196c4554c558926 0x10c42e9861698af 0x316e1ce839f18b3 0x31762fb833d0a0d))) (q (q (w 0x165a62fc4190891 0xfb42d44c618392 0x3196094852298c7 0xb12633c5730b51) (w 0xc5c5fb4c69853a 0x31b614e823698d7 0x138a637c6031385 0x307e2eb84e7183e)) (q (w 0x522638c40306e5 0x195c10a4c738232 0x31de2fd823698eb 0x180c29d864b0c2d) (w 0x31ee08584f298f3 0x8ca63ec64d10bd 0x7e41084c7f8232 0x320e1be84a09903))))))) (q (q (q (q (q (q (w 0x8925facbf51111 0x126431f4c8583fa 0x273624d89cc990f 0x40a644c68d0221) (w 0x8ec1114c8b830a 0x323e28a8148991b 0x19441bc83f11275 0x2c00a86e89277)) (q (w 0x2e62648c8090022 0x17dc22384490692 0x324e0d285849733 0x8ba448c1d51121) (w 0x17c427f4c958bf2 0xe6c22f8376992f 0x26ae2fb89aa9933 0x141a48ec5f91239))) (q (q (w 0x40a64dc56d0be2 0xa543914c9d805a 0x13cc0cd810e993f 0x13143f64ca189de) (w 0xa3c32c861e9947 0x5ac141862a994b 0x105c04186748c57 0x315620c8c54994f)) (q (w 0x32a61f583f70021 0x175c2e989e90c39 0x2eee4668bba93d3 0x185c0c5825302d5) (w 0x2c5c24cab8c36 0x940a14b85907a 0x32be0148142995b 0x2ec23f3c7e70421)))) (q (q (q (w 0x13a25d8c5f30832 0x143c6514cb18a96 0x6c41e585829947 0x32d61588bae9967) (w 0x1dac4edc9db0ec5 0x33428b850d196f 0x146465b4cb981a2 0x1d3c022873b0a1e)) (q (w 0x17ac06880cd1972 0x32e62fd8be2996f 0x28e2538c08b14e1 0x227c364808312e6) (w 0x17d40fe87670192 0x23341174cbb8476 0x3241128973026e 0x8ec2fa81fd0ece))) (q (q (w 0x20c44f86c8997b 0x114c5c54cbd997a 0x32fe0e48acc9717 0x2fe606880cb17f1) (w 0x276e3a7851513b5 0x177c06880cd17f2 0x242c58d4cc18bd6 0x2b74255853307aa)) (q (w 0x12345e582d709a6 0x33043a988c90e32 0x177c06880cb0002 0x27f43b980f70ebe) (w 0x8ec3b78b25026e 0x19644fd400183fa 0x3bc09f80010ed6 0x1d9c0648289164a))))) (q (q (q (q (w 0x1dca000c23b0ede 0x32ec577871915ba 0xe5c19888c914e2 0xb5c26984f30ea6) (w 0x1d8c2ef85ed17f2 0x1474289875f0e9e 0x32c06685890a32 0x1dbc0fe815101a2)) (q (w 0x2f6c3b541378476 0x34406685eb13b6 0x17d465e41518ed6 0x23260fe823b14e2) (w 0x4dc46481510ee5 0xa5423c87189193 0x3dc3a78221126a 0x225445747198a36))) (q (q (w 0x1d8c2f684f10b1a 0x2fe43b9874f0a2a 0x1c643af815105ae 0x1dbc0fe80d1019a) (w 0x1dac00087470476 0x23243a985e1026e 0x4de13289a68003 0x286c57f89ff1201)) (q (w 0x1d9c064864b148a 0x29da0a8c60303fa 0x2b340e487470c9e 0x1d9c06481510ed6) (w 0x439d876f03fa 0x1dac28b801a82a3 0x114566874f0392 0x1cec0a882390e8e)))) (q (q (q (w 0x28fc31241518002 0x1dcc65b801a8e33 0x6000873b02a2 0x324077813f13f5) (w 0x196c14482390ece 0x1dbc59280010eb6 0x2a1c01f86f6827f 0x1cec3b380c90cb6)) (q (w 0x1d6c3b78239027e 0x2edc2d3413f8002 0x134428885310ec6 0x1143af874f0bbe) (w 0x34406580cd196e 0x15545dd41518bd6 0x1dcc2f684f115fe 0x144432b81510ec6))) (q (q (w 0x7243a7876b0806 0x33456680450366 0x1dbc06887670192 0x4fc3a380010eb6) (w 0x5462288cb8827f 0x13cc3a98757065e 0x1d8c2ef8bf90bda 0x1474289875f0e9e)) (q (w 0x1d6c06880cd0a32 0x193452247538002 0x3dc65b82210ee6 0x1dbc0fe87670192) (w 0x232611d80010eb6 0x147c480c5f918fd 0x1d4c11d81fd06a2 0x242e09f873b1192)))))) (q (q (q (q (q (w 0x3243268a451111 0x43ad876f0ece 0x13c42ab87728003 0x14543b180010bda) (w 0x1344298890b0e9e 0x1dac464875f0bbe 0x34406580cd0ea6 0x609f873b0476)) (q (w 0x3dc0b584c712b5 0x4fe3b380c901de 0x8ec0fe82530441 0x8840bf814c8ea7) (w 0x1dc09f875302d6 0x287400087670192 0x7f411981191092 0x5fc545413f8476))) (q (q (w 0x3d40a6875302d6 0x212408b813f0d92 0x1d9c0648233143a 0x4fe11d800103fa) (w 0x4fc3a9c5fb0ead 0x17ec11d8a1c827f 0x8ec09f8a728ee7 0x96c4b9816a9193)) (q (w 0x2324364841b00fa 0x17ec44f87731092 0x7f43b380c90eae 0x287209fc13f0476) (w 0x47c4eb46c98ea6 0x1bdc572874e8ea7 0x14c42ef84d08ee7 0x101c3a985a50ebe)))) (q (q (q (w 0x1d3c3b586f70ae2 0x1140d981c9038e 0x17e406880cb159a 0x1d1c09f873b0002) (w 0x1d1a464c6c90472 0x4fc39d8239197e 0xccc35d86e69217 0x13cc27883b50ad2)) (q (w 0x3440668621008a 0x4fc39d85ed02aa 0x1b2446487631216 0xdc422a866082ab) (w 0x155437b84070b52 0x13c40d981c7065e 0x1143a78acd09e6 0x1d1c2f680d1019a))) (q (q (w 0x6cc0e3877292b7 0x6c29d8acd008a 0x1d1c09f873b0002 0x2c3c3af47738472) (w 0x32c2d085310a76 0x256c3b9875b0cae 0x1d8c485876b02aa 0x1b2411c87571192)) (q (w 0x101c000813f0e76 0x13c40e385550dee 0x17b406880cd159a 0x1143a7890b0ed6) (w 0x23243b182390e8e 0x55609f873b0d92 0x1d7c364c53b0edd 0x106c49480148edf))))) (q (q (q (q (w 0x13942718a130626 0x1b2416b47738a76 0xb5c2ef876e85af 0xb5e3a381c90ed6) (w 0x1b32364c4c51655 0x61c3b7c16b055a 0x1d9c13d85fb15ce 0x14c416b80c902aa)) (q (w 0x1d5c09f873b159a 0x4843b9866085af 0x2cac2b78a1108aa 0x17ec19e84c516d2) (w 0x1d8c2f684f08cc3 0x16ac2d285550cc2 0x1d1c0e4876b080e 0x6cc0688767019a))) (q (q (w 0x2b9c07e876e819b 0x1d9c06480cd04f6 0x4fc39d800103fa 0xdca064c5fb02aa) (w 0x1d6c17e840508aa 0x1d7c00d85df09a6 0x1bdc3ab82d70192 0x2b34022803f0e9e)) (q (w 0x1cec00080d10196 0x25fa000c743027e 0x114c21a40c981fa 0x17c44c340cd8826) (w 0x99430e40d18ada 0x16641658531027f 0x2c4a0aac1cd07ca 0xe8419342d7898a)))) (q (q (q (w 0x19862e9844e886b 0x120c4d746f78c92 0x9ec15789dc8e77 0xd2a13dcbd114ba) (w 0x10da3a1c5010786 0x15cc6314747862e 0x46c1a085048e9f 0x1d6e078814c8eaf)) (q (w 0x1d7e08c81ed0295 0x153a3b1c26511a5 0x84a1d2c3a5031a 0x10da065c0cb019e) (w 0x15d452740cf8ba6 0x1dae1dd84be8ecf 0x12fa3b7c38f0901 0x1d4a3b9c40308ae))) (q (q (w 0xf3c25547538bf2 0xacc5e448c98906 0x131443e490b8bea 0x1cfc2f180ca90fb) (w 0xb419340018002 0x1cfe2a1861e8197 0x256e2a083fd0b55 0x261a4ebc28f1179)) (q (w 0x15544aa49db8aea 0x27762418bca92ab 0x27ee05e84051571 0x342508c64f1859) (w 0x114c63540d18c96 0x275e32c89d6947f 0x227a52ec5f114fd 0x143c43e489f8bf6)))))))) (q (q (q (q (q (q (q (w 0x1f9622b87e490fb 0x2f923f0c5e70fc1 0xe1449d4a7188aa 0x24ee2f48a98870b) (w 0x2d8a539c5f516b1 0x179448d4a778be2 0x29fe2f28ac29237 0x9ea54cc5f3172d)) (q (w 0x17e45f5427b8ca6 0x2a1e32d8a869587 0x113a3efc5e70fbd 0x2fc4dc4acd8be6) (w 0x24400380949373 0x140c2e585068123 0x140e2f788e8812b 0x29da283c41716d5))) (q (q (w 0xe3c53f437f86fe 0x29de15c8ac291d3 0xdda53fc0ef1649 0x2452561c47108ee) (w 0x174c6124ae58986 0xa5430d861f163a 0x545ba4aff8112 0xd942d485771627)) (q (w 0x153c1948141027a 0x5ac01683a1020a 0x61c21984370446 0x1754303860501a6) (w 0x2c7430f852f0ba6 0x41604482951166 0x4f63f187630fc1 0x50630f83a50165)))) (q (q (q (w 0x84a1b2c5e30421 0x45ea47e181d2 0x2c7632688fc9637 0x22ca595c651181d) (w 0x131c2ee4b598c0a 0x2dae1d0861e96c7 0x84a5bac405097d 0x1a8c0e84b978bce)) (q (w 0x17d42ee46a38002 0x187a5e8c603176f 0x12d25eac5430526 0x30825f2c40308ae) (w 0x16bc3ee4beb8c9e 0x2fe605f84be8fbb 0xc04607c533099d 0x2e22612c5c10b62))) (q (q (w 0x10642274b898116 0x15aa631c5f3185b 0x123440e4c6b8336 0x32de2f587c298ff) (w 0x18be318862f0bb9 0x17c4284852b1369 0xf941f087fa8c63 0x133c0bb8536936b)) (q (w 0x16c62e085b109a6 0x4400580150df1 0x1dac25c4cbb8e22 0x17cc24c844e8ed7) (w 0x64c0cd8596997b 0x16f42db8bee997f 0x3306228843097df 0x164c2cb81731545))))) (q (q (q (q (w 0x32360fe8c8c9987 0x13441cb85351131 0x26ea662c00109a6 0x8424ddc5f7067a) (w 0xfcc0054cc783f6 0x152430b4cc987fe 0x175c21b4ccb90ba 0x12ac1c784a8999b)) (q (w 0x275600089d4999f 0x2a6a3f4c0010fd1 0x43334a9b8002 0xe00080028ccf) (w 0x19ca547c001151d 0x433646738002 0x19c600086708cdb 0x1a7234dc0010d35))) (q (q (w 0x434b469d8002 0x19ae000866a8d2f 0x56a349c0010d25 0x4588415b8002) (w 0x226600088989623 0x2baa5afc00116bd 0x45b94aeb8002 0x2cde0008b3696e7)) (q (w 0x1b2a000c0010fcd 0x16e44c047e78102 0x334618084ce9303 0x334e2ae8561106d) (w 0x1dbc66ac6c10da9 0xb5e28682d68edf 0x226266bc6710d35 0x8ca0e1cacf0386)))) (q (q (q (w 0x143c280485590aa 0x1c5266cc4c50232 0x11ba66dc7fd07c2 0x14ec3314cdd80e6) (w 0x61c0be85a499bf 0x11c333867699c3 0x338e33886868cef 0x339e00e8ce581da)) (q (w 0x33a634b868d021d 0x1df2675c3df0b2d 0x208c00a800b0022 0x15041fc85a099db) (w 0x33c6339837699df 0x1122679c0bb05dd 0x33de20d8cf58bf6 0x2f2267cc0e30425))) (q (q (w 0x17b441d47678ece 0x14542804cfb8bd6 0x257267ec5d90b9e 0xd34223495d81aa) (w 0x59414c4cff9732 0x8ec4ac4d0182ba 0x46c1a485049a07 0x44c4924d058bee)) (q (w 0x1922492c22d12ae 0x17a460d4d07919a 0x342617f8cf09837 0x1422685c31906d5) (w 0x32c2724d0d8232 0x17e466c4d0f89c6 0x29f62fc8a7c9a23 0x13fa689c50b0a01)))))) (q (q (q (q (q (w 0x12b268ac501006a 0x196441f4d1788f2 0x346e24684a69a33 0x20fa5b2cb6509e9) (w 0x3476294852f0c2e 0x347e294852f0c2d 0x1872690c0c1097d 0x348e41f85290a5e)) (q (w 0x348a692c61d107d 0x205a170cd1d05c2 0x3476295852d182e 0x32762728c9d09c5) (w 0xbda691c5f11791 0x23ea693c02b00e6 0x14ac53e4d298366 0x104c6604a7d8a5a))) (q (q (w 0x34ae2098b569983 0x1ef2696c8d90891 0x9946924d2f8bea 0x1922692c5290a5e) (w 0x34c6295852f0932 0x34c4699c2a71081 0x6cc69282ca9a63 0x8ba170c2e10fa6)) (q (w 0x5e42684d3583fa 0x17cc6434d3782ea 0x1a72643c52b0a5e 0x2a6a69cc26704da) (w 0xc0c5724a9b83f6 0x34f60d988949a77 0x14bc14e8d2f0c81 0x173c1104d3f8a56)))) (q (q (q (w 0x350e01a844a9a83 0x187a6a2c0350699 0x156c44c4d478cae 0x352e0718b0c9a93) (w 0x8326a6c6710d1d 0x14cc44c4d4f81b6 0xcc1a64d518a6a 0x355613283649aa7)) (q (w 0x14ac29785f51305 0x1fe402087109307 0x355e4c187bc8e23 0x10243884d598ca6) (w 0x245c41147118806 0x169c6ac8841079e 0x1f4c17085290a56 0x14ac2d38711107a))) (q (q (w 0xb8641e82e10a52 0x133a388c3cf122d 0x109a5d9c4d31766 0x356617f8305151e) (w 0x356e24485610c49 0x20f43e98d1905c1 0x3466181893a85c3 0x396072830b09a5)) (q (w 0x14bc6aec1370c39 0xb8432588410a52 0x14bc30b883d107e 0x12b2170c83f0a52) (w 0x20f61ec8301164e 0x74401e80030d41 0x35861508b469abf 0x358e1708ac90f15))))) (q (q (q (q (w 0x14a4297865b0c2d 0x29240958b0c9acb 0x35a65b986969acf 0x20fa6b5c405096d) (w 0x208c6b187d31aca 0x35b634e8aa49ac7 0x1a726b7c39b0959 0x2a94106899f01ba)) (q (w 0x355456e85bf03f6 0x2bb414787a50e66 0x347c30e866304ca 0x14a40b3852f0956) (w 0x128c2f586210b12 0x358c246883f05c2 0x4fc16541678f16 0x1e96294852f0e67))) (q (q (w 0x1e943e98d2f1791 0xa740b388410a56 0x193c6ab47a5907e 0x1f4c0b38841107e) (w 0x1e963d282c902cf 0x1e2c3d281c902cd 0x193469f416785c2 0x1e966b287d28f17)) (q (w 0xa743de85fb1a61 0x187a4cfc83f0f4a 0xb243d24aed84ca 0x20fc4118817133e) (w 0x1e2e3c58d329a3f 0x14544168cd10ff1 0x20d444c8a7d19b2 0x17fc2ab855d0b1a)))) (q (q (q (w 0x18a41c981590b76 0x7140b3852b0bd6 0x321a416c2e10376 0x20b43de4a7d8c9a) (w 0x16b42ab88350bee 0xb842f586290726 0x1e9453e88410f16 0x20fc4118d1f102e)) (q (w 0x20b628a8d1c8f17 0x59c4168bcb0ff1 0x164a416c2e10f16 0x1a44552859702e6) (w 0x13c40cc8ce9021e 0x155c2dd85ff0c02 0x17ac4168835135e 0xb843c581670252))) (q (q (w 0x14bc0e2873282cf 0x2d5c3564a7d8a52 0x104c2298995117e 0x29f444c8abd1012) (w 0x1fe440b82a3053e 0x12ac66783df07aa 0x21042fa8bc90fa6 0x14b4295852f02ce)) (q (w 0x20fc14e878b05c2 0x193c4c141678f7a 0x238441688348a5b 0xb12356c16705c2) (w 0x14a4297878b827e 0x21020b3c167107e 0x1f4c41f852d0d5a 0x164a0b3c7bd02ce))))))) (q (q (q (q (q (q (w 0x267c3c546ad8736 0x1e9441f85290a5e 0x1e96411883f102e 0x21023fcc4770959) (w 0x185a296c52d091a 0xb1414e86490cc6 0x14ac29782bf1a4a 0x120c17085890a52)) (q (w 0x14b43e942e182ce 0x128c0b385fb05c2 0x20fc3d288170f7a 0xeb41d9835882cf) (w 0x9940fc836485c3 0xa94150869a8a53 0x155c4f18a428a57 0x14be3008a428a5b))) (q (q (w 0x264a3d2c65b1841 0x16ec27847bd810e 0x20262ab89af0fa7 0x13c240bc3af1131) (w 0x2452411c199033a 0x20b607183030fba 0x21e241ac1790b31 0x1714496483f8606)) (q (w 0xeb42cb48419836 0x193454e4879876e 0x260e22f8b5c922b 0x264e1848b270849) (w 0x11fa231c4630b8d 0x11a4cfc6c10daa 0x23a42564a7d8cfa 0xa2464f4b279586)))) (q (q (q (w 0x2cee59d87c0990f 0x327e144865b1541 0x832668c38d0959 0x347e0718d1d84de) (w 0x56e13b815b0d4d 0x349613680e70419 0x172445b8947046d 0x59c32d861b05de)) (q (w 0x14442018368928f 0x14ec28b85aa9a5f 0x21b6326886c9a63 0x2b0a699cc890d2d) (w 0x59c50f4d3f8ce6 0x35560908504943f 0x17242fe88c10461 0xac406a816a9183))) (q (q (w 0x59c1188233055a 0xeac1da85929aaf 0x374136820c8757 0x2bc63008af09ac7) (w 0xe4a4a3cae3128d 0xc0c09e4ae38abe 0x18041238628827b 0x15b42628c969acb)) (q (w 0x17d411b4d718a16 0x1c8414787ac9ae7 0x2eec15987489aeb 0x35de0b385f5130e) (w 0x59c15987491199 0x35ee1cd85389af3 0x13aa6becd791ae5 0x1a5a6bfc53b0a2e))))) (q (q (q (q (w 0x28026c0c29f0546 0xe5458d4a01837a 0x209a6c1c4270852 0x3616414879f10ea) (w 0x361e326864b1049 0x9946a7cd4f14c1 0x226a6c4c53b042a 0x172c52c88fd04a6)) (q (w 0x35fc27180d30306 0x180c4ff853b0a2e 0x19643e6489b82ce 0x19b436e4d8b8cae) (w 0x13a40128c8a9b1b 0x17d41598abe9917 0x36463dc87cf1b1f 0x364e06b80d5045d))) (q (q (w 0x365606e82730419 0x17c4262856d1a25 0x17d415986429a27 0x1e7c32b87a69b2f) (w 0x1e543018d969b33 0x138a6cdc7ab0f26 0x195c3df4d9d8ba2 0x193c6cd4d9f8f6e)) (q (w 0x2c726cdc7ab0f2a 0x138a6d0c5f10af6 0x15240814da38a16 0x368e2628da29b4b) (w 0x5aa157c167055d 0x59c3ed416b82ce 0x1c0e0b387028fb7 0xa0a4a4c1671291)))) (q (q (q (w 0x59c481428382ce 0x9f60b3827c9207 0x22ea4efc16713bd 0x59c46648bb82ce) (w 0x27c60b389f0919b 0x2422527c167149d 0x59c522490982ce 0x28e60b38a38948b)) (q (w 0x2a4abc16712ad 0x59c541400b82ce 0x22de0b388b69507 0x420f3c16703cd) (w 0x59c00a401182ce 0x29ce0b38a72802b 0x2dda316c1670c59 0x59c5be4b7782ce))) (q (q (w 0x26e60b389b896fb 0x28da13dc16704f5 0x59c5e14a3782ce 0x24c60b389309787) (w 0x2a1a5a8c16716a1 0x59c6554a8782ce 0x2eee0b38bba9957 0x32a2448c1671121)) (q (w 0x59c3154ca982ce 0x33260b38cc88c57 0x341a589c1671625 0x59c4ae4d0782ce) (w 0x1d9e0b3876692bb 0x8c20b3c1671249 0x1e5a492c5f50566 0x4340994da78016)))))) (q (q (q (q (q (w 0x36166c287cc9b53 0x1bc26d5cd9b0f51 0x32a40058dad802a 0x1da2654c3f707d6) (w 0x36be00580150022 0x369e00a80111b4d 0x36c6079853f09c9 0x543654db38a32)) (q (w 0x75445b4db58016 0xbb415688909b6f 0x22445424db985e6 0x2a166dc827f149e) (w 0xaee2e781ff0575 0x36b2629c50f18a5 0x1a6a6d6c00b0022 0x20e26ddc26704da))) (q (q (w 0x16626dec10b0d8e 0x34c1124dbf87ce 0x192c44d4dc181ae 0x13c028854e9137) (w 0x187a6e1c0b30c3a 0x14746024dc58506 0x2334141873e9b8f 0x361c3ae88250e5a)) (q (w 0x45c1174d878572 0x3dc2a788cd06f6 0x340c30e8b8101de 0xa5449088c71682) (w 0x248630185f503fa 0x37260f8851d0295 0x22626e5c8cd175d 0x7940b54dcd853e)))) (q (q (q (w 0x3dc6814dcf83b2 0x374e2618ca09ba3 0xacc17581e102cd 0x6de0db87a89bab) (w 0x217a0b3c8cd02cd 0x5a6ebc64b0a86 0x376600580150022 0x186a6edc0db09a1)) (q (w 0x23743a24ddd9212 0x210a46ec0d701aa 0x168a6efc64d0ca2 0x3786289856d03ca) (w 0x5aa6dac0111b69 0x11e439c4de3855a 0x379e0fe89009bcb 0x37a648085d90fd9))) (q (q (w 0x14c42684deb8a2a 0x2c943b84ded81b6 0x98c0b54def81a6 0x378e1588de29be3) (w 0x50c0a585190211 0xc161828d089be7 0x189a684c16f0595 0x34dc1634df58abe)) (q (w 0x264e2618992858f 0x17e465189d319b1 0x15546888a6899b3 0x195c1f884ba9bef) (w 0x24c632e89309bf3 0x37ee32e86570fad 0x37a26fec55f0b29 0x230c6f54de98a26))))) (q (q (q (q (w 0x37fe34686c49187 0x3b2700c3ed0b0d 0xd62701c21102ea 0x75413e4e05871e) (w 0x14126dccdb913be 0x274c28047438e86 0x382615c8caa9c0f 0x33f411681af13a5)) (q (w 0x33f608c8deb1202 0x37ae1fb831506d5 0x7f44b98d571429 0x383665a89c69c17) (w 0x3832707c395133d 0x3cc4bf4e0d83fa 0x38462b8850092ff 0x384e32b8409097d))) (q (q (w 0x13924f1c55713c5 0x5aa70ac53b0a32 0x2ec1744e178a92 0x139c21a84e49c33) (w 0x189c2aa85009c37 0x387e0b785949c3b 0x139c272802b0869 0x7fc077816a886b)) (q (w 0x1c82710c2230452 0x3312711c74d00fe 0xa3c3ca4cc58b76 0xebc2ca4e258e3e) (w 0x6bc1414e278b32 0x36e605f8db89c53 0x38ae2bc85f11639 0xd2a6fec1bb1bf9)))) (q (q (q (w 0x295c0a34e2d8af2 0x1a346504a5781e6 0x38c6010893a9c5f 0x2262717c5bb1c5d) (w 0x13342144e338aba 0x38d63368d80899b 0x16aa71bc3fd097d 0x8f46dc4e3987f2)) (q (w 0x34c06a81449b73 0x360c01084289c77 0x3b271ec5e90426 0x3b6108821304da) (w 0x75e0f181d702d5 0x383e2148e0f084d 0x2382639c51518e5 0x367430b4e3f854e))) (q (q (w 0x8326cec5470626 0x5d40ad4e41803a 0xbaa722c2471c87 0x8f40f785431bc6) (w 0x375611e8dd49c8f 0x22da724c477084d 0x28441574e4b8342 0x2a72726c6431423)) (q (w 0x2a763018641078e 0x8b2727c2650419 0x36543f44e518356 0x8343b187de9ca7) (w 0x3956196836c8ec7 0x260272bc543055d 0x233272cc1f9146a 0x40a72dc0d10a86)))))))))) (q (q (q (q (q (q (w 0x15bc2d44e5d8306 0x157c2ae8cc49cbf 0x331657883930c52 0x36962718da509cd) (w 0x15b40688e570b45 0x4042734e57946e 0xfb42d54e618636 0x18145be83131626)) (q (w 0x52a731c4e509c6 0x398a468c8d11122 0x14ec4ff8c4f0ba2 0x348e2bd8d229cc7) (w 0x160a732c57b0a01 0x381c2824e67834a 0xa341578d229c0f 0x145c7314d23949e))) (q (q (w 0x39a653f8de29cc7 0x1b6a735c4031a61 0x39b600a800b0022 0x394a737c0bb0e3d) (w 0x313c5be4e718322 0x37862a18de09ce7 0x17c40b5895d1cc9 0x243e189890e92bb)) (q (w 0x16aa72fc3ed1cbd 0x150c0b54e658a82 0x21562fc88549ceb 0x2eea19cc56f0671) (w 0xa0c14b8e778aea 0x39ee2388aee9cf3 0x39f664e818309c9 0x5f664e817d09c9)))) (q (q (q (w 0x5aa73fc6050c39 0x3a062e886071602 0xa0a5f0c50b17c1 0x3a0e14b8bbb0af6) (w 0x385a742c583130d 0x151c30b4e178c0e 0x3a261c88aa29d0f 0x2172745c1fb1131)) (q (w 0x2f40374e8d873e 0x186c70b861e9d1f 0x2a747424e178506 0xa6612982989d0b) (w 0x187a746ce8d0c2d 0xa0c0b58e918a9a 0x3a561938da49d27 0x36ea74bc6230b2d))) (q (q (w 0x15ec3a94e998376 0xa8c6448d809d37 0x35262ac8d489913 0xc4c1fd8051074d) (w 0x9b46444e9d8a8e 0x1ec235841e9913 0x80c48e826300f7 0x26ee22a89ba88d7)) (q (w 0xb5a631c49d18c5 0x114469542d78bee 0x379e11d8de69a57 0x256a4e6c64d1399) (w 0x195c735495b8cae 0x2c062fc8b009cd7 0x2cda19cc5110671 0x179c3f04b3782e6))))) (q (q (q (q (w 0x331e2f48cc68fc3 0x2e0a683c5f51a0d 0x17ec6964b838bee 0x3962f280e49a5b) (w 0x24826adc5ef1ab5 0x8fc70649218476 0x24c605f89309c1b 0x395a542c23d1509)) (q (w 0x123449f4e578ca6 0x38865c08e209d3f 0x251273cc64b1cf1 0x7f415d49458bd2) (w 0x391e32c8e468577 0x134a404c5ef1011 0x17544604ea18bca 0x37563278dd49183))) (q (q (w 0x2282588c5e51621 0x2bfc0824ea3852a 0x2bfe2f38d4a820b 0x39d2145c3030515) (w 0x39d630d861f0c0e 0x15dc2d44ea58506 0x3dc70a4ea787da 0x17242ea82369d53)) (q (w 0x3ab62e8861c9d57 0x1652757c51710f5 0xfac0054eb182f2 0x35442674eb387ee) (w 0x3ade2a6800a9d6b 0x3ae60e281bb0d39 0x3aee4a788cd01a1 0x3af61ad839d064d)))) (q (q (q (w 0x2c6a75fc2a70725 0x17641184ec1871a 0x60c64e4ec38b96 0x23320c1c4c517c2) (w 0x378632580d11bc2 0x29766f080d914b9 0x5aa6f0c29d0725 0x282a56bc90915ae)) (q (w 0x35406c87750ada 0x3b162e8861a9417 0x3b1e2ec820312b9 0x1d8a66cc1af19b1) (w 0x3a4000476381c6 0x179c6928ec9841a 0x23c464482c89d97 0x181430b4c898392))) (q (q (w 0x3b3e01484389d9b 0x2a72626c0811899 0x348c4354ed18566 0xc8c767898c9da7) (w 0xbbc0ed88b69d9f 0x180c42c885e916f 0x3b563398aa490b3 0xbba76bce71149d)) (q (w 0x3b661478ea503ba 0x8ca76dc26716bd 0x20ba76ec0d701aa 0x8da76fc7a70fbe) (w 0x47c0b54ee183f2 0x3b960da8a6a9dc7 0x3b9e32b864b1051 0x3a661628e990591)))))) (q (q (q (q (w 0x2dd2774c5310fbd 0x21c0594b7588ae 0x23421940b38096 0x10544ca8b571dd7) (w 0x5bc2cc4eed8c0a 0x392c1794eef82ee 0x6840b542ed85da 0x392e63682c48343)) (q (w 0x1342778c1c50a55 0x32047254b37966e 0x3e44c64e4b84de 0xbdc3f64ef3898a) (w 0x33646884ef585f6 0x9a4138869a99b3 0xb1477882ca9def 0x9ac139869a9de3))) (q (q (w 0x83407380009df3 0x1f8418388b09df7 0xe7419448b181d2 0x3bfe5e587989dfb) (w 0x2efa780c01f09a5 0x3c0e2a088870ba6 0x2334782c203046d 0x3c2604087969e0f)) (q (w 0x34261368d090419 0x387267cc5e719f1 0x38762e485d10bfa 0x3042624c4571891) (w 0x5417a4f0b817a 0xc8c18e83890022 0x5417c84369e1b 0xe24008800b16ee)))) (q (q (q (w 0x3c3e1c8859496ef 0xa3c32d80bf05d9 0xb141508b5e85db 0x8143794f118596) (w 0x3c5673c88bc9e27 0x2c8a78bc02700d5 0x2c8e66784ab15ba 0x3c660e481cd0df5)) (q (w 0x186c30b82031315 0x1c0a4c5ceab046e 0xca42184f1b9bc6 0x3b462fa8ed09e3b) (w 0x60a78fc4150861 0x8ba0c1c53b0a16 0x1fda790c5cd0bb6 0x98a791c70f07c2))) (q (q (w 0x8fc17540a18142 0x3bc110426383de 0xabc3b34f25847e 0x10542ee4f27851a) (w 0x3ca606b80d90712 0x10da795c20317a1 0x2c00882f9011a 0x151c7868389002a)) (w 0x1e5b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4279914870218403708932),(1,3219460),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,125356473065513),(24,13825794191),(36,572024230804594735),(42,9408812373322977894601),(44,1067447680156934276),(61,117661972979867),(72,116560313417877),(74,1071984270166769830),(80,619035913110468662295442718866),(83,414375701106630682),(89,7859159740101682143365),(99,5111761499046045117776241871945888),(100,9335097462319832539309),(101,954875284611965093),(102,1031442526463664276),(103,138003005079700),(104,1148557009375518910),(114,454917444138770437),(117,10773132750418941878276),(118,722992045481072482645258338308),(125,828761848849604741),(129,810742502202318980),(130,1153060607123431581),(131,1026919682362613892),(132,1026919682631049348),(135,161631296618535),(136,161635054764071),(145,819750800968704134),(146,1035923583082487942),(147,1035927981531652230),(155,12684615745),(158,77380586962747860722294825),(159,139105000063037),(160,633901773527669405504108732564),(168,1013428127954157751),(169,62871743471248287080743046),(170,9335178463332792803345),(172,69825297129531),(173,2361457992901016780828),(179,9408668240540165546146),(181,102266259734690),(189,1135013221251850366),(190,71335183677961894102442152),(193,76473450461726243993059496),(208,860289795288826018),(219,138551418142772),(225,18611017558423014092934938014148599854),(229,6510215247),(233,1040453574143418569),(235,837766848812695697),(243,869296994543485073),(260,837769598330101906),(262,4026966052),(266,1153060609002873020),(278,104465954168998),(282,116011228913830),(296,1837530776884428879),(303,100067639189659),(305,77380144655278989490167977),(314,1044953874296258641),(317,77077913200372033191690400),(318,869298643609600157),(321,1139514621251829917),(325,55531042127945),(328,8449437548707872874653),(332,7084410015749225414812),(343,1148524020670759074),(349,77380661434346623454322867),(355,35062575452515637167259693),(363,1071983720276877513),(368,52232104517700),(374,9335065917328412917917),(378,887298196832829572),(379,896305396087570564),(380,950348591616016516),(381,124804368744580),(386,405370700942614597),(402,1026937276964864197),(403,954875284611965060),(404,1026932878649892996),(405,1026937276696404100),(406,1026937276964839556),(410,12027736547206319644740),(412,9076883578784056991945),(421,963883583378350214),(422,1035941177416278150),(423,1035945575462789254),(434,4026966066),(443,224306412503116),(445,923326993851793540),(447,77077913371520365246292130),(448,932334193106534532),(450,77078319244940828349309135),(451,986377388634980484),(452,119860593524899),(457,69826371108926),(466,131957302001805),(469,62129655373895),(472,53332622827535),(480,1108004270019068111),(500,572024230804987983),(527,981902380739747986),(533,6174711876),(538,70126147164364328548991125),(547,122060287959238),(550,123709488226505),(561,35667591764660558150385714),(562,63778050498645),(565,5071174397523272421231499501068471),(600,9076811512392852226209),(611,15436906723),(614,4280099543094510895141),(641,572019281996062790),(643,118761551470739),(660,12685041717),(661,1819524072808636460),(662,4686004481607575584830),(663,572019281995743291),(679,1080994217999302828),(680,1135039063399170220),(681,1135037413527748780),(704,1144046262788341966),(705,1080995317645164718),(706,1144046262788145326),(707,1144045712428351662),(712,60480052568134),(728,13429734144349726933060),(729,69827176415294),(773,631423777755100320911433457798),(775,1144052860663316666),(789,9335115446478148223133),(790,77078097884006443927306402),(791,9482775003198496850098),(792,631419243840446821342454792354),(802,1153061708313116862),(803,1135032463845400645),(816,1130538761300140230),(819,3186692),(820,53332622876701),(821,213858904293420),(822,3252228),(823,9445602263833815408807),(824,3317764),(825,3350532),(826,945855437886095507),(827,39585103085572),(829,3252489),(830,3350793),(831,968391031027835037),(833,3318043),(836,3350821),(838,3252519),(840,3350823),(841,216057927548972),(842,213861052039244),(843,217707194990636),(844,216060075294796),(845,222105241501740),(846,224854020571180),(849,33851730937318615227170820),(853,3350845),(854,508967237274173517),(856,628938526951468657993585328144),(857,3252549),(858,3318085),(861,3252551),(862,3318087),(864,220458121805900),(865,222657145061452),(866,217709342736460),(867,56631627399206),(868,9408924972111030313161),(869,756685010740740136),(870,1107991623957405877),(875,1026900988382969956),(877,900800198816596040),(879,3285357),(884,954843394345042004),(885,572022030170726447),(887,864771401797632064),(888,138548264091780),(889,1143994578694602878),(890,7969930302377963323527),(891,77078097870495646521802942),(892,657604719426961424),(897,1040435979876753580),(904,14026793057),(908,76473265800574643062292574),(909,118211795820692),(914,1080944183911415920),(921,1139548160516431920),(925,1004372544080191591),(927,1153060609002537133),(929,609136625549358436973267959942),(931,1031441426750709908),(933,117657543164036),(934,100065357119620),(935,77380661380308926490812592),(937,8781695141208258961583),(939,74357498236005667703169159),(941,8560118009301302583429),(943,70126220802706441380372625),(945,1153060599606190121),(947,631425893670518123384773517474),(948,1035908187637710950),(949,1153045214162182304),(951,28110846098320300186370076),(953,9445818456958840676512),(958,1008886589873487968),(965,1139548160516431934),(971,810728206269186100),(978,1139540463197888669),(983,572019281996062758),(990,1031443076219117701),(994,77380587593325485431103688),(1001,554007632735428646),(1005,539804728798110070749487308935),(1006,6644211748),(1007,59380406329385),(1008,55528894382085),(1009,454900949786730537),(1010,8301994210401719582854),(1011,64381498707634834069553192),(1012,4279914870218403708969),(1013,8560329705973257527462),(1014,8560329705973257527465),(1020,53332018856013),(1028,572019281996005414),(1035,33551012273072582468943916),(1041,531481387455733807),(1046,454910296507981865),(1050,508950742452011053),(1054,4280099542545560346697),(1055,4280099535397795209252),(1056,436895897461628957),(1060,1107989974287311029),(1061,6936804533563372576901),(1062,69825297276990),(1063,8523332621290513662121),(1064,9408812373322977894598),(1065,9076874549041927962799),(1066,8781695141205239062694),(1067,4686022498755535495230),(1068,140754603188397),(1069,1153061708313116883),(1070,9445872513900076630220),(1071,140754603188460),(1072,1148539965267435730),(1073,7969952822025367224453),(1074,7969952822025367494789),(1075,1067452075250319412),(1076,531485236082286662),(1077,140204712665276),(1078,1148557009375502561),(1079,33854018585810625662386222),(1080,2990429),(1081,140754603188412),(1082,140204712665269),(1083,1148557008301367469),(1084,62128782958640),(1085,9335137996365948010692),(1086,8523427204579471057065),(1087,8338793068525097844776),(1088,74357498236005668642955430),(1089,1040450275608510665),(1090,53332018757661),(1091,972894631594926281),(1092,1153061709319864508),(1093,999917878962102407),(1094,1148541614467653767),(1095,140204712927420),(1096,869296994543542434),(1097,972894631259349140),(1098,12818325552),(1099,981897982156210240),(1100,3320765255823988736044),(1101,77078356138427326098120900),(1102,9408924976506190790818),(1103,7932928714643804070023),(1104,846777897163399315),(1105,959370087072440467),(1106,77380144655278989490192553),(1107,7933005284632488460420),(1108,1107986675685277759),(1109,1153060609606557877),(1110,118761685950612),(1111,1148522370933645490),(1112,522473087011561477),(1113,1153060609606459549),(1114,9408947493957323702462),(1115,633901771793504325789705044113),(1116,1044953874564718790),(1117,105015844151461),(1118,1153060609002676412),(1119,7969961829224622252167),(1120,9261094287947468816478),(1121,69822882502625414171869316),(1122,8781695141206178586793),(1123,9334881264245931221125),(1124,14966988897),(1125,855785096552505513),(1126,1148522920622260386),(1127,522474188402360356),(1128,8560158547196245254310),(1129,140754468438125),(1130,572022030171070526),(1131,77380587593335931865440464),(1132,116010826260646),(1133,1139532766213980314),(1134,17114267811),(1135,63777379221555),(1136,572019281996005438),(1137,1144045712428294318),(1138,1126021967331434643),(1139,67627750170660),(1140,55531042119757),(1141,968375087236792486),(1142,14429913251),(1143,74357830281905343284166728),(1144,55529364168745),(1145,62126769537041),(1146,8560320698775009566884),(1147,9076816018191502762162),(1148,63777244938293),(1149,8523358256),(1150,9445881522749001547998),(1151,12684107838),(1152,1040432681274720425),(1153,76171182117838041390874820),(1154,8744801627218759753897),(1155,76171182140357687318610089),(1156,1139514621721690274),(1157,1148557009173881015),(1158,572024230805094497),(1159,9335097462319832735945),(1160,9335097462319832735908),(1161,9335160511064274591891),(1162,9408979023552627589310),(1163,8523620432),(1164,522476937181552708),(1165,486444291267928132),(1166,9224412492627606724791),(1167,9076816018191838306487),(1168,9408978988915058090141),(1169,454892702644117542),(1170,1148524020201087154),(1171,63778318884932),(1172,9335160511064878760114),(1173,522470888793849885),(1174,436895898602479645),(1175,90717494353970),(1176,72846082535910472508784797),(1177,8412616123095850721344),(1178,62128917282889),(1179,9445818464106941382829),(1180,62126769553449),(1181,46733808074805),(1182,1148555905367113890),(1183,62128917299217),(1184,454914145604223049),(1185,14026547292),(1186,50583239565348),(1187,5192923324203904683272233825878176),(1188,633901471333153050184327233708),(1189,9076816018191838306482),(1190,8412616116498780954676),(1191,1148557009375109293),(1192,8892402627796626964589),(1193,1026930678417760325),(1194,8892393620595224207441),(1195,9408668240540568223906),(1196,846777897297813668),(1197,9335137996365679403184),(1198,631419546256495266526410383522),(1199,860257356004376686),(1200,7674714822310727131276),(1201,6678478045741919027240),(1202,9408947487359112798355),(1203,508960089106333764),(1204,554006533089566788),(1205,454910296977907782),(1206,4169419059958408093734),(1207,522464290582994980),(1208,46733808017444),(1209,828761849185280148),(1210,46732801359908),(1211,140200686051509),(1212,71333560125763489279221905),(1213,900799097895395409),(1214,11275468873),(1215,9335097462319832473769),(1216,69825297104947),(1217,522469789684899908),(1218,14966071388),(1219,9445881522749001547966),(1220,819740900598718549),(1221,5192923330550728342758140593619100),(1222,8560320698775009263749),(1223,7121289975503428657292),(1224,1107989974287310899),(1225,4280108551393277263949),(1226,9224480046622218576019),(1227,1040437078246555688),(1228,1108009218291196117),(1229,1108009767241474203),(1230,35738154770449),(1231,3542193746400837730332),(1232,1044961022799618212),(1233,572024230804963393),(1234,522476937181290532),(1235,8523358268),(1236,9445818464106941358256),(1237,127008023158985),(1238,9445872477612233072813),(1239,572024230469492830),(1240,569521335144996177919946031272),(1241,139650863194285),(1242,1080973868241920017),(1243,74357239914028594649227462),(1244,77077322904561674620256413),(1245,1040455223679312073),(1246,1108004270018969747),(1247,972895730301067411),(1248,55531042054180),(1249,9408965501208202059959),(1250,13422952489),(1251,869298644079460514),(1252,8412616123095850827840),(1253,531485236082286630),(1254,9408979023553701355727),(1255,8412562077158187901096),(1256,9076694401758298259591),(1257,1144046262788087982),(1258,38387490413869084560539692),(1259,1139543210634780829),(1260,69823350874141),(1261,77380661434359820882264239),(1262,122603130593353),(1263,633883637574137181230851162269),(1264,9445746397715199697041),(1265,4686027002355162865734),(1266,9445746394416463552672),(1267,1153060609606516845),(1268,76473265985268412507922581),(1269,77380144799408473029337248),(1270,9445746396066469306528),(1271,9076870067985174544455),(1272,633898145016036472505312231584),(1273,8523251547150365376687),(1274,1076425189040603206),(1275,1076430138118160478),(1276,1139548159779283132),(1277,8301940153461960220805),(1278,9408708773487305965734),(1279,9445872513900143747260),(1280,35737148137501),(1281,1022420481855627428),(1282,8781690634858913120422),(1283,77380587521266241387331744),(1284,77380144857962415681773744),(1285,1085495069048594558),(1286,1013430327178879174),(1287,1148541614534877382),(1288,9408979014204631015586),(1289,108312969494662),(1290,76775866208405513500532884),(1291,8449437547608159715461),(1292,9076874545743393079471),(1293,77380661434325732129390767),(1294,1107986675685302447),(1295,76473819184913246393303202),(1296,1040435979876753589),(1297,8560329700476370624647),(1298,1148541614534877394),(1299,101167352037439),(1300,101167351193639),(1301,572019282331623472),(1302,9408965512753543889007),(1303,9408965512753543241791),(1304,1080943079768596521),(1305,9076816013242291151026),(1306,9076626847213796245567),(1307,9408924972108614082722),(1308,9408668240540769550498),(1309,12819341377),(1310,4686022498755333824571),(1311,125908511531209),(1312,626454484077928788278213591120),(1313,572024230469492798),(1314,633902378470018916152197423266),(1315,77380144830940816776732848),(1316,60480052568102),(1317,4362469423),(1318,8892375604550803497161),(1319,1139516821281816738),(1320,1135011022027219100),(1321,9445881518900173586611),(1322,9076870068535266418886),(1323,8560320698772324950182),(1324,633902378211998707192077582498),(1325,30226466255621554296102916),(1326,9408979020804250853545),(1327,1130533264211607716),(1328,9445872506202756776100),(1329,9408965508355497582782),(1330,1639371844329504817),(1331,77380661380311127124476073),(1332,8855473082259450224692),(1333,69823350833199),(1334,139650191073343),(1335,62126769553425),(1336,8302003220902126821561),(1337,77078356138423475190014114),(1338,63777626210742465494925444),(1339,77380661335251488196714671),(1340,9445818456959444779215),(1341,15302295669),(1342,1842011832697618436),(1343,9334921796642577686697),(1344,454896551270432809),(1345,633883637721715641268445642897),(1346,77380587377132908953485472),(1347,76472859994754360032903313),(1348,968391031363502228),(1349,846777897163571333),(1350,14315051745353585434628),(1351,382851603294158852),(1352,62128917225549),(1353,743157716969340996),(1354,572022030372397118),(1355,1108003719927611487),(1356,633902378470248625024578281678),(1357,31131795439656287464644612),(1358,9445881522749001294014),(1359,131399223705648),(1360,77380587534761645697310888),(1361,4021840617514677665836),(1362,1837530776884428881),(1363,7423676387373934065976584440496174),(1364,1144030860094988372),(1365,8523620444),(1366,36876591452319023630884923),(1367,314472437570305301825064517668),(1368,508967237811044429),(1369,1130538760897487046),(1370,5192893616968061177324143782051902),(1371,1144034165945630846),(1372,7674638256169058181253),(1373,9335178504565552709680),(1374,6510305365),(1375,9408979023552426025150),(1376,130299712094288),(1377,1837521980522930254),(1378,4280131069392286261289),(1379,959372835784401053),(1380,69826572197929),(1381,62126769537065),(1382,1148539965200285894),(1383,33853243727977340482420752),(1384,7084396500551491420308),(1385,77077913330981370322133154),(1386,522470889196527684),(1387,9445872475962495828130),(1388,13423263785),(1389,9445818460806795624557),(1390,69825498669085),(1391,69825498669141),(1392,9445881522747390746814),(1393,572019281391763503),(1394,463926291520200745),(1395,869298094457921700),(1396,60480052543558),(1397,2250764014361342476316),(1398,140754468831293),(1399,4132561614353581309996),(1400,69826907979835),(1401,69826908004411),(1402,9076798001594171539657),(1403,1108007568553976009),(1404,9408979023553701462238),(1405,9445881522748665594029),(1406,628950011488757323055085109350),(1407,486445391383273513),(1408,8892375605650314944687),(1409,9408979020803647135934),(1410,1139542110049312935),(1411,119861130412236),(1412,16913072169),(1413,531481387656945711),(1414,522476937315917860),(1415,59380540940324),(1416,454914145604190212),(1417,981897982156251301),(1418,531481387456012367),(1419,106115557138460),(1420,1139516820879220884),(1421,450401749011308548),(1422,9408979023553500029150),(1423,77380661380308928101482672),(1424,522476937315917892),(1425,14610393316863263711261),(1426,1139516820879220900),(1427,15052998081041377378381),(1428,100067705864256),(1429,9408924968812025217169),(1430,77380661164111953577566384),(1431,141299458900032),(1432,4132561616003654074412),(1433,522473088353935396),(1434,4132561616003654074417),(1435,2353036843121386543772753092526116),(1436,141295700803648),(1437,9298028307394505900060),(1438,118211795779732),(1439,14610240190626971353116),(1440,140204713058492),(1441,125357748158505),(1442,9076838520244908998831),(1443,572022031244574779),(1444,77378373745326616365891759),(1445,968380035508920501),(1446,9298118379386046660742),(1447,14362935337),(1448,65894390187793823386845316),(1449,626470504595802700874704461969),(1450,179776191578188),(1451,118761551708293),(1452,1153060607526084765),(1453,1108007568553976006),(1454,522468140417458244),(1455,1819489987478298665),(1456,77380661380308376600780976),(1457,9224480048822248685746),(1458,67103352950390560176005158),(1459,8560329700476840444105),(1460,8892371093803612373193),(1461,1153060606586691772),(1462,1153060608666992827),(1463,6510313551),(1464,139654888955999),(1465,3252265),(1466,9445746392766927339665),(1467,68916815457829984342179988),(1468,1824027674583752780),(1469,1783495277937418316),(1470,1085473625552068770),(1471,53332622778385),(1472,103366442524835),(1473,8560329703775375245478),(1474,1080983771162443888),(1475,4280131069392286523469),(1476,7859209291242790887558),(1477,968391031363379333),(1478,8560262142083712229509),(1479,5132058759699407531524040141357188),(1480,609136625549358428175966994566),(1481,7969952822025031950483),(1482,1080995317645164735),(1483,55528894382116),(1484,8523395679932774629508),(1485,1153061709319905485),(1486,53331616145476),(1487,1026922432013565992),(1488,4362461201),(1489,531481387657076783),(1490,1067478469435760772),(1491,6510207049),(1492,13466573575556983988228),(1493,531481387455881295),(1494,109406776270916),(1495,74355948497810652570968233),(1496,1148538315999994054),(1497,722992045518114597826852093956),(1498,55531511914501),(1499,9408965501757622247602),(1500,77379554490087314904653984),(1501,77380661434355418943291554),(1502,122604070322238),(1503,1139548160853377249),(1504,1153060609606951141),(1505,76473450290564718738555040),(1506,1067416890140016708),(1507,1067416890274259012),(1508,9408979023553499766974),(1509,62128917299273),(1510,609136020532996765652469997702),(1511,4353940564784773193801),(1512,9408979012556504359090),(1513,69825498619933),(1514,1153060609002479789),(1515,9334921799940239065116),(1516,1139548160047677613),(1517,69826572460105),(1518,8892375604550803300525),(1519,8855193813450605797416),(1520,1085497268072390820),(1521,1108004270019092678),(1522,9445818456959444754633),(1523,7859128219301800099880),(1524,7121199905710507622416),(1525,1148557009039663261),(1526,140204712665245),(1527,572019281391935567),(1528,4132561614353581309989),(1529,2353036845539348962563239633846340),(1530,633902378470036933849577357485),(1531,118761685950660),(1532,9445746394416664813725),(1533,1144006670839177256),(1534,1031443076219551945),(1535,1031448024021876937),(1536,123709488275604),(1537,1035925232349929606),(1538,77380144848956865694474416),(1539,77380144799411771564171424),(1540,9445881516150320775343),(1541,9445818456959444771017),(1542,972894630990553221),(1543,4280153587390423343172),(1544,9335137992517187010705),(1545,9408884439714182586569),(1546,9445881521099398504670),(1547,8781695141208057897161),(1548,9445881516150522241214),(1549,382841706011574301),(1550,1040450275608510662),(1551,70126147096801536703266948),(1552,1153060608667033757),(1553,1153060609606557853),(1554,508962288800735305),(1555,8560302678328850587846),(1556,8892375602351042011334),(1557,9445872513899807908013),(1558,1108007568822427846),(1559,1153060609606951117),(1560,35738288988177),(1561,1080994217999245484),(1562,9335137996365948010660),(1563,574473397570472581674774593668),(1564,1153060609606656197),(1565,9335137999112780685444),(1566,633902378359595187678180262094),(1567,968391031967555785),(1568,118211795853513),(1569,8892375597402702815428),(1570,1126035161941164083),(1571,8302034751047589240992),(1572,1031448024021803156),(1573,9445881507353825304784),(1574,118761551274131),(1575,9445872508951535780027),(1576,77380144857966262831538351),(1577,1040457421158686884),(1578,1139534415481462938),(1579,1139548159779283125),(1580,9445872506201884500164),(1581,9445872495206566863053),(1582,8781695141207319584934),(1583,1108007568822436055),(1584,508967236401635369),(1585,140202431144134),(1586,1049465172316979241),(1587,77380661380308926557970608),(1588,12818325564),(1589,13503584176538181550119),(1590,1107986125593821247),(1591,9408979012007084171447),(1592,8892375602351109120196),(1593,8523301086746266378404),(1594,1139543212245655740),(1595,968378385771675814),(1596,140204713058533),(1597,752166015869927494),(1598,140204713017569),(1599,139652338819167),(1600,98414075805749),(1601,1144037465621381325),(1602,828762948898160788),(1603,1139514621720789020),(1604,34155917994803610983407655),(1605,71335072983970160288530573),(1606,846777347407683732),(1607,8523301086745326829732),(1608,981901280825409620),(1609,1144046262788145329),(1610,8523251547150365376678),(1611,9408911461862038323398),(1612,1837528577726980174),(1613,9408924972660920205478),(1614,71335183677961894102401192),(1615,76472970819338938235658408),(1616,10847216996728672141352),(1617,1040457421293019305),(1618,1139543212715155613),(1619,117110136324243),(1620,1135030815786934473),(1621,9445872513896787853474),(1622,6789194545579405975685),(1623,6789194545579406041221),(1624,8449626711987856973988),(1625,131957436235919),(1626,74356059178275094828277929),(1627,17047142519),(1628,972895731307823287),(1629,981897982155816976),(1630,1148541614467727558),(1631,62127776063527),(1632,123709488275652),(1633,34156213138218936416452684),(1634,2576158208576051681486326983016484),(1635,46733271195701),(1636,1013429776952729733),(1637,9445872513900076433581),(1638,124808865546388),(1639,6510329933),(1640,53332488593477),(1641,1080990362929848399),(1642,191870819483724),(1643,31888924573700),(1644,76775645023141754001875113),(1645,1135017066924613713),(1646,9224371956382669381779),(1647,77682855995770382149484736),(1648,8892402627796626940069),(1649,2400260),(1650,450384154677518340),(1651,54978534506533),(1652,261234070108045351),(1653,508967237542551600),(1654,1008926177124515936),(1655,77380587593335931865243849),(1656,49483258363908),(1657,77378373754336014173970577),(1658,999917878962176183),(1659,999917878961954963),(1660,55528894382121),(1661,17047535735),(1662,76775645023126360369324201),(1663,549710667369995835211026317444),(1664,864795044384989340),(1665,846777347407683748),(1666,8560329705974398263431),(1667,77078245444448234050519202),(1668,4362510381),(1669,7969952820925856006277),(1670,74357719596934552016576681),(1671,71335183677961896250147016),(1672,1071983720276615337),(1673,1148550411634647206),(1674,9076870068535266394247),(1675,53332018855965),(1676,454910296508039221),(1677,69825498677328),(1678,35737684967453),(1679,454899300049428509),(1680,9445746394416664813713),(1681,9408979015304142626978),(1682,55529699713069),(1683,7342691439533838475398),(1684,11879309377),(1685,123709488275589),(1686,8191327264456402460838),(1687,72846304040972138493558980),(1688,77380587593330982452273328),(1689,459399050916364327),(1690,9076653869361651949734),(1691,522473088689348653),(1692,1842007985816510510),(1693,3800484189480675614761),(1694,12819243073),(1695,436900296850522116),(1696,1112492474403037348),(1697,9076770979996205637767),(1698,1035941177416278183),(1699,1139543212715417788),(1700,34156250045217882449068076),(1701,4280131070491999248425),(1702,2416644),(1703,77380587570812983508959285),(1704,34156176249234388490338350),(1705,1035941177416278159),(1706,74357498236005667501957255),(1707,9076667380160534036652),(1708,4280059003000813330501),(1709,572024229798355023),(1710,1139548160516939841),(1711,33852616394546051948019728),(1712,572022031244599355),(1713,35737685041193),(1714,572022030170824763),(1715,35062907538965853551075369),(1716,31888924573737),(1717,8302034751047320469649),(1718,34155733477832074415423532),(1719,59929893929037),(1720,1148550411634647238),(1721,1148522370866495654),(1722,1139514621787897884),(1723,77380661434355418943291456),(1724,1148522920622260288),(1725,1639370194458222636),(1726,9408663734191759081536),(1727,9335137994714801275044),(1728,217707664891948),(1729,4280095031798100721668),(1730,1008875592206516276),(1731,631425892858636198657391329308),(1732,9445872508951535845429),(1733,1157564208629153856),(1734,2990084),(1735,1148557008100139191),(1736,9408979013656820613184),(1737,1107989974287311011),(1738,29140078370845),(1739,9445881521098123124919),(1740,9482765963555997745204),(1741,9335052399378812108852),(1742,9445872504003733594313),(1743,1157564204669861984),(1744,9408979015306290380975),(1745,1085497268072390852),(1746,626467786025566774630070681732),(1747,981897982156111924),(1748,463897153052680228),(1749,999898081778991156),(1750,138553096519884),(1751,1035947774888738918),(1752,8892375604550803234985),(1753,1085493419445690537),(1754,981897982156013608),(1755,77380587377135658269483170),(1756,77379554359464781218594973),(1757,1819489987679658030),(1758,1135033561142566982),(1759,6815169433920379014168100794138640),(1760,101167217795220),(1761,5132068672287477046336167588561041),(1762,9445872506199065510045),(1763,77380144848953015792959657),(1764,8892235968219517862033),(1765,5172623571047844377542671662915746),(1766,27203708975713965157236780),(1767,1085469776657326242),(1768,1031427681043259561),(1769,10847216996728873467944),(1770,77078355922232001378459810),(1771,140204713058477),(1772,981897982155915292),(1773,743157717439127650),(1774,9445872513896116764834),(1775,141304358772848),(1776,105011884179550),(1777,869299743725289634),(1778,9371648620262064889941),(1779,127005875413161),(1780,8892371083905927143593),(1781,8302007723402242605189),(1782,1067443829181554786),(1783,106115154485411),(1784,619027450555899340452879679642),(1785,596742716164876160082612895876),(1786,4686022498755535159343),(1787,594280436612474541299710418996),(1788,9335137992517187395744),(1789,141303419248704),(1790,572019282331312175),(1791,162184005533772),(1792,76775681952659249403863214),(1793,722992045481018437799791337476),(1794,418877101442646084),(1795,628947897750361596845895303334),(1796,77380661434362016550019234),(1797,9372053976120137523348),(1798,74356059200793093166407842),(1799,35062390949057099511480348),(1800,74357830281905344559308966),(1801,9335137992516784357521),(1802,9335137994716478775460),(1803,9445872502350774812829),(1804,58337681405931764137042065),(1805,70126147164364328548991108),(1806,75868655510490963856244798),(1807,508967238280519717),(1808,6936804533563708219540),(1809,6715430076285440786460),(1810,9334903780586948034588),(1811,62129655373872),(1812,9335128966624020021405),(1813,9408979015306290381007),(1814,77077839584549018143350918),(1815,14647268802157649379368),(1816,382838957232398341),(1817,314470926228473253213881352236),(1818,35738356121604),(1819,9445818456959042035872),(1820,77380144848956864352297136),(1821,1044936280432255139),(1822,3689731665795045826610),(1823,572019281996005441),(1824,4026966021),(1825,2361457992901016723484),(1826,2361467001749538906140),(1827,626470506403660189539518193826),(1828,522470888793849933),(1829,74355690162291986120744989),(1830,5192928284428645743144262272819362),(1831,12684009508),(1832,1076464776895717551),(1833,4279914870218403684381),(1834,574473094822490829555171377284),(1835,77078356138428975969476770),(1836,74355727132368819156926515),(1837,77078356138431724748464290),(1838,851279296895164548),(1839,77380144830941916221218992),(1840,8560320698774204096645),(1841,633901773564567404400195633314),(1842,77380587593332631719747760),(1843,1080995317645164721),(1844,76471679394125893476884642),(1845,9335137994716411928752),(1846,981897982156275784),(1847,7121253948905230860316),(1848,6456882876344023982109),(1849,633901773564567400001813487778),(1850,9445872508948784201890),(1851,633902378470253102782527930530),(1852,77078356138405333248000157),(1853,277331515607596912021892333612),(1854,71335183677961894706446504),(1855,139104060399804),(1856,5132071149981424160061995609325730),(1857,633902378470208070085325897885),(1858,633902378470275652120437309614),(1859,1153060609606852813),(1860,4021840617514879008812),(1861,27203708975707367282163756),(1862,9445872513900076630225),(1863,8301971678659351814286),(1864,1153060606586618029),(1865,77380587431177754084917405),(1866,42041541452770861791971978035911262340),(1867,4685981953712290521136),(1868,1819516376227233845),(1869,9408884439714383716527),(1870,9335083938325132976273),(1871,69826572460049),(1872,454917444138991652),(1873,1139511872942481555),(1874,9445872508947844579485),(1875,77380144830928721678827695),(1876,9335137994716478873769),(1877,138001461469350),(1878,139104060465340),(1879,9335137994716479037636),(1880,508967235126427693),(1881,1013429776953188485),(1882,2353039319001465177594694065405998),(1883,9335119974269313196165),(1884,1842034374364053553),(1885,77078356138428422992339106),(1886,954878033323925636),(1887,69826371108929),(1888,450404497790377988),(1889,124807321944247),(1890,140754468757692),(1891,631419546256301607894142754978),(1892,4280099521651886374956),(1893,454899300519288878),(1894,140754468831451),(1895,8560320698775210991749),(1896,9445881522746383933623),(1897,1148557008704118946),(1898,508960090247274500),(1899,5131927531706759018366421717819421),(1900,633901773564405268764215738525),(1901,14905261979071758606377),(1902,135252279746723),(1903,8855464075059188826153),(1904,1107989974220062771),(1905,8523233532201361793186),(1906,69823350825001),(1907,1157564208629399648),(1908,130298906320937),(1909,65289853518020263967604868),(1910,5132058764535590479379367881769116),(1911,62127776047141),(1912,1819524076029878332),(1913,8560329707623531487365),(1914,574474000446768720772995268740),(1915,1819489987679600669),(1916,1819487788119474205),(1917,4280099521651886374916),(1918,1026935627428962436),(1919,7379508339545664634932),(1920,522473088689143813),(1921,76473450434697501014073545),(1922,1107989974488637606),(1923,77078097640790622163222690),(1924,64381941429492603098791988),(1925,9335137992517186986129),(1926,1031444175731146949),(1927,508967236468842544),(1928,1819524072808611881),(1929,9371770246591545376894),(1930,633902378470253114877692625053),(1931,7674732831760427630725),(1932,756683909819277361),(1933,8523265057949247439010),(1934,68916741670855888527229060),(1935,120411020501188),(1936,950363987329343654),(1937,8486403073003550941265),(1938,7121289988699581685929),(1939,77078356160951919358484642),(1940,9224480039474923405475),(1941,9408979012556504391863),(1942,626469297182805273467113865372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755309,get4 s2755309 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755309 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177421b80750411 0x2bfe57f88209e5f 0x232798c785103e 0xff45bb800b002a) (w 0x1dcc25f876b0f8a 0x10c23b9c28f05b6 0x125460a47c58ba6 0x3ca473b8ad696ef)) (q (w 0x180c5ea85f5139a 0x293c73a4e779736 0x8f46f188ca9ceb 0x8fc1104f2982ba) (w 0x3cce06980d70512 0xd3e1e687db069d 0xd3a78ecb571e39 0xd3e1c1837900ba))) (q (q (w 0x187a79ac3eb0969 0x17541448f250a9e 0x8e464f4f2590ba 0x3ce62e98f1c9e6f) (w 0x1dcc30f861b0a82 0x3cee16d84be8ee7 0x2daa79ec61b1d1a 0x3c742188c5b1e76)) (q (w 0x1dce3b98f3d0ba6 0x169a62dc06d0df5 0x3cb462c4f1d8b0e 0xe2417c4c599e1a) (w 0x174c74380111e5b 0x31642188c4d0f7a 0x8f45964c599e1a 0x38ae24d8e2a965b)))) (q (q (q (w 0x12b256bcbd515ad 0x3cee1ec8bd588f6 0x2c5279ec1b50591 0x177c6b34f3f8986) (w 0x397e2888e5e9acf 0x174414682891939 0x3d0629d8bc1042a 0x16527a1c1df02d5)) (q (w 0x4440994d679ace 0x79c02e806e8223 0x389202ec27f149e 0x5fc0fa4c87990e) (w 0x3d160908c949c4b 0x1d023e2c7c50c35 0x7e44574b819702 0x2f561ee8bd49e8f))) (q (q (w 0x333c66accd50901 0x28b651685949e93 0x3d2e312819d0acd 0x3d363bd86590f19) (w 0x3d3e1fd83ef1b69 0x12ac25484731549 0x3d4e15583929ea3 0x1eaa7aacbcb0fa9)) (q (w 0xe6c66a4f5798f2 0x24227acc4ad0b26 0x7f411d82931b96 0x3a47804dcb8bea) (w 0x39a432c82629e03 0x3dc59242638512 0x7400f84d49eb7 0x138a7afc6771ebb))))) (q (q (q (q (w 0x1eaa7b0c39f073a 0x393c30e4d1d9a3a 0x3d9606d8f638ba2 0x40a781c4571e05) (w 0xf140374103804a 0x2dd60608b749ecf 0x173452782cf175d 0x9bc1624baf8bb6)) (q (w 0x3dae0e28a2a9ed3 0x3db61f683f90015 0xa6b5c0bd1ad5 0x2baa7b7c68b007a) (w 0x14543ab4f719a6e 0x19c23abc5d70b9a 0xe8430e4f73807a 0x5a40b28ad69eeb))) (q (q (w 0x3de679987489eef 0x46411d85f91a69 0x185630a8e7c9a6b 0x1a7a73ec0450ef5) (w 0x3dee0e8869f8cd6 0x160a46ac8d51989 0x6ac27e8cc58786 0x19142e98eab089e)) (q (w 0x11127bec5f50c86 0x174c7bfc49908aa 0x5127c0c5fb1386 0x18f404a4f838476) (w 0xc0c7504b839706 0x285e0458a169d43 0x3e1620984510889 0x34b414e84830725)))) (q (q (q (w 0x15bc52a4d2d845a 0x3e1e207844e94ab 0x48a47cc8f9084d 0x3e2628084ff006a) (w 0x20627c5c64d1531 0xdf442e4f8d91e6 0x31547c64f8f8c0a 0x181430d8265015a)) (q (w 0x12d420280c30806 0x27a7c6c4b9057e 0x3be40004f9182d2 0x3e4e302861a9df3) (w 0x232c7cac03f0f05 0x293c16782db0f6a 0x12e43ac87cb1f26 0x36c10687929f2f))) (q (q (w 0x186c74684e704ca 0x172c2fd835b06c2 0x30c4558449088e 0x12d420284030972) (w 0x3e6e056861a9f33 0x3e5c20c8c551f32 0x3e3625c86051f1a 0x3e640568ac10c3d)) (q (w 0x155c38483cf0972 0x1014389870f0e2e 0x26ec54c84b50806 0x3e34384841918aa) (w 0x18141c18403080a 0x341a64f8d896a 0x186c12b809f088e 0x1c2402087f09f2f)))))) (q (q (q (q (q (w 0x12e47cd8c549f33 0x12e40618f990c0a 0x3e6e25a84091f1a 0x31547cb85f718bd) (w 0x2fc30283831f2f 0x10247cd8f990972 0x36027cccf8d096a 0x20727cdcf691a12)) (q (w 0x28e41328f9d934e 0x1e7411d861b1996 0x1e0c01e866d1f36 0x1fc439580450f6a) (w 0x2f47cb87590f96 0x3e347cc840d0182 0x12d4302837d0706 0x8f44654a398972))) (q (q (w 0x3e5e01f87089f1b 0x3e6606b80d90bb9 0x232e16788cb149d 0x1ddc37e80c11509) (w 0x1e643a080450082 0x232c30d4f9b8cb6 0x3e427d0c23d1f3f 0xd411b4f918026)) (q (w 0x27c12b861a9f47 0x2d140b54fa58c0a 0xfc3bf4b459bc6 0x3e847d3c97d0e0a) (w 0x315406080bf1f22 0x124c51c84550c0a 0xa3430f4fa98cb6 0xd345a28fab8a86)))) (q (q (q (w 0x3404e8079089e 0xdf41c1840d1f4a 0xd32206c4190bf6 0x3404e8079168a) (w 0x95c4a3409d8706 0x332c6f1809d013e 0x304430285fb06fa 0x28e422a84bb081a)) (q (w 0x113c249865b18aa 0x308c24984190bf6 0x18147cc865b0c0a 0x2767d484190bf6) (w 0x1c2204fcbaf0c35 0x3e7c06082579f2a 0x1036302865b013a 0x1fba5a2c4951b2d))) (q (q (w 0x10325d7c7070082 0x186a206c09d0eb2 0x196c302840d05b6 0x30461328ed6881b) (w 0x1e742f187590c36 0x1e0c3028ccb9156 0x27432d8759150a 0x308c206809d0e56)) (q (w 0x39d204ec65b0c0a 0xbaa206c65b1e52 0x17244fc4d979122 0x39cc0fb866f045e) (w 0x196c07e8de305d6 0x2a1c59281fd0512 0x327c0fbcdef0472 0xfc3c049f98472))))) (q (q (q (q (w 0x26ac5d24c9f8e0e 0x49464f8cc10c3e 0x355c119815d051a 0x34003865b0bf6) (w 0x1d8c4094ed7840a 0x3e563ce87831e53 0x2a1c4fc865b1dae 0x3e7e19b84449daf)) (q (w 0x3baa64fca87193d 0x3bae20984511a56 0x3b5c64f82ed1f2a 0xe22176c9f90cb6) (w 0xa3c05f8b6b0ed6 0x1d542288cc11dd6 0x327e32d80130eb2 0x22fc5a889bf05e9))) (q (q (w 0x330469587731882 0x27432d841308a2 0x207476988148ee7 0x3e5276bc5eb0bda) (w 0x37e23b9c65b0ee6 0x196c3b14df9892e 0x1dcc3c0879b100a 0x2744fc8c9f05da)) (q (w 0x2984146810285db 0xc4c2a383a70c3e 0x3cd2081c65b07ee 0x40c6488773892e) (w 0x298604e84550cb6 0x298479ac0450fdd 0xbb44fc88010f02 0x3e5624b844894c3)))) (q (q (q (w 0x17ec209845118b2 0x1c245ba87f098b3 0x31643c1803f008a 0xbb4530865b013a) (w 0x8f446542ed93f2 0x298632d8a8513f3 0x15243038de31b2d 0x327c530861f0c36)) (q (w 0x8f404e865b1eb6 0x240440a4a6185da 0xbac14e86270aae 0x17542fe86071122) (w 0x8f46ea861b103a 0x103440c865b1dae 0x232c176840d8eb2 0x1d6432d8a85047a))) (q (q (w 0x2dac79248cb85da 0x196c6f7828904c6 0xb3c5b5801496eb 0x81467b8231092e) (w 0x327c6dc8a851dd6 0x17ec2288cc116ea 0x27432d8a611196 0x1862465c2ed047a)) (q (w 0x111440385d3178e 0x115419b802d18e6 0x3244192832d092e 0x27432d82fd16d6) (w 0xc96402823d0bf6 0x29861f5833706d5 0x15346f18db705d5 0x11545308c910c3e))))))) (q (q (q (q (q (q (w 0x196c04e8325175e 0x1e6c2f18755150e 0x151c30f4325847a 0x1ba25e3cc9116eb) (w 0x298418d888b19ee 0x2f1c24b8baf08aa 0x8f4543809d064a 0x8ba192c65b0eaa)) (q (w 0xb3c52781131902 0x1e6c2f1832504ca 0x196c3aa8a850bf6 0x29fc6ab4325847a) (w 0x17ec1928a6183fa 0xbb411e88cb1002 0x17ec11e8a6085db 0x1f415680a2864b))) (q (q (w 0x17ec102841b0462 0xbdc75b861e9197 0x298622a844d0896 0x1524723851f1209) (w 0x17ec04e8a610c3e 0x27a28fc65b047a 0xb3c169851f0ba6 0x227c48082311aae)) (q (w 0x36e44658a850bf6 0x27e04e823d0cb6 0x2a1404f85d51f41 0xc0c590409f8cb6) (w 0xc94048809e859f 0xbb4210865b1b72 0x189a04fc23d11da 0x27c20643258fa6)))) (q (q (q (w 0x27c3ac8a8513f2 0x2a1c7cb409f8cb6 0x27c3c187590472 0x147e0f98d30881b) (w 0x61627281851939 0x1e0c0c285d11995 0xb645b681e6830b 0x17f414e885683cf)) (q (w 0x222430c82ef103a 0x143440a8c110bda 0x1cac0f38071030a 0x3043ce87590f4a) (w 0x101428f88190f06 0x17445b41858cb6 0x15242a38de3160e 0x1e742f4809d030a))) (q (q (w 0x10143ac8a870182 0xfc38480450fe2 0xbb404f8783081a 0x17ac40e405d8cb6) (w 0x196c02e8f28830b 0x10343ce809f0f06 0x125c22a8f9e80bb 0xfac19b837083cf)) (q (w 0x38c4a242d988aa 0x3cdc3b18f9a881b 0x147e5a1865b013e 0x187c21485311231) (w 0xc0c42bc93b04ca 0x17843bb877f0f0e 0x3cdc176865b0a3e 0x378c4a3451f813e))))) (q (q (q (q (w 0x151c05f809d0712 0x196c14787a50a92 0x12ec1dc844e9197 0x186c2e988cb092e) (w 0x17ec32d828f017e 0x198430d48cb80ba 0x35477146618bf6 0x113a482c4c50a12)) (q (w 0xbf406d802f183e 0x2414292893b041a 0x99413f828d00ae 0xfcc1de83b90cc2) (w 0x17ec32d8df90976 0x7dc46584210122 0xde4176809f0a3e 0x3e9a017c05d092e))) (q (q (w 0xbe04f802f0182 0x99449d82fd1a9d 0x31141b240578c3e 0xbec45b82650c26) (w 0x540058de305f2 0x151c2a483890022 0xbc7d380c100ae 0x1742fd809d0cb6)) (q (w 0x3e6c176809f0a3e 0xbe04f851f03ee 0x32ea02bc2ab1be9 0x11543b94091807e) (w 0xbb40488db485db 0x196c0fb81030123 0xbc02e809f013a 0x1d8c37e41038182)))) (q (q (q (w 0x1e220fbc03f0e1a 0x147e197833d1ba6 0x12c41b585d31871 0xe4338868f0a3e) (w 0x1e443c386fb0bd6 0x2441fb8f3703ee 0x27432d80c10206 0x115463785fb013e)) (q (w 0x2ee2048c05d005e 0x112a04fc455092e 0x540058b5105f2 0x279404f83890022) (w 0x17ec04e865b0122 0xbe02e802f08aa 0x36bc17a8b511a5d 0x4400a800b170a))) (q (q (w 0x175c284405d88aa 0x2c72048c5f7088a 0xbd4660409d8be6 0x324400880150712) (w 0x28e2081c3ff1992 0x17cc7bf41f78926 0x147e017874c8963 0x14962f085e30f35)) (q (w 0x7dc28f87730021 0x2aca330c65b08aa 0x232e30b88b78b92 0xcfc46583a106d5) (w 0x1d3422a865b07ee 0x54005802f0cc2 0x198622a865b03ee 0x198422a865b0ee5)))))) (q (q (q (q (q (w 0x112c23384a0928f 0x15741c94467888e 0xd0c64b4a618912 0x3d543e64a7f8af2) (w 0xf240304a878f8e 0x2ace31e858480c3 0x24562f984991229 0x198a58ecbb51621)) (q (w 0x2d0e30f861d0c06 0x10c25b6c0f9028d 0x2ef42244baf9e1a 0x2ee62e485d30bfa) (w 0x2a3a5dec5db0865 0x2f1e2158427003e 0x307e20d820500f9 0x30e634e86e30a71))) (q (q (w 0x2152558c3dd1561 0x57408f8703035e 0x31661018b7c988b 0x3882639c23105e2) (w 0x1dda648c23f138e 0x327e3cc8c97808a 0x32ee06a80d90a09 0x33263ac85f7067a)) (q (w 0x332e24f849d1b4d 0x1a5a698c1ef1c75 0xeac0b783330d76 0x1da26a7cb0d1456) (w 0x3545024d978aae 0x14ec5f04a0581b2 0x36de2098f9897c3 0x31840d981470e79)))) (q (q (q (w 0x35406983df19d6 0x35400787429b73 0xe54702474381b2 0x37563018db69ba7) (w 0x1d8204ec4990139 0xcf45024def8a1e 0x36406984e49bf3 0x2eac19883589c0b)) (q (w 0x37562f98dd49757 0x13a2495c5e11255 0x34c1898e218a8e 0x192c4ff4e3b81b2) (w 0x14ec2744eb78c06 0x1bda76bc0d901a6 0x1bde2f983c50796 0x3b8e56186ab04ed))) (q (q (w 0x364069851711e9 0x3c961a6844e91eb 0x190c32285d30ae6 0x34c4d04f298be6) (w 0x14c427449a181b2 0x1d2a79bc0d901a6 0x1914332860314c6 0x242aa86230eea)) (q (w 0xa74241800f0026 0x36e44b58dee8c47 0x37341d483b30b06 0x17cc6ea86490eaa) (w 0x58c2c487750c06 0xa745e5845f0906 0x6ec0e28c610e7a 0xf7c2c9839b19d6))))) (q (q (q (q (w 0x4c004874b126a 0x2de42954db9801e 0x14ac6dc87708a57 0x33ac2c981c50736) (w 0xf7c25185890c46 0x14ae15f89351796 0x1d041138d031c45 0x35c3618dbb1dee)) (q (w 0x994069800f0012 0x1b5c4b587548c47 0x1dd417e8f371baa 0xecc24482e10b26) (w 0x3c0048013076e 0x365c3ba4d0387be 0xcbc6ea8555140a 0x11dc6e986e91eb2))) (q (q (w 0x1d2c681862308f6 0x7240dd873d0ee2 0x2f2c49a845f0592 0x3c0048013058a) (w 0x31da295c52b07be 0x188e3ac80d501ae 0x57c6bc8bdb0ee9 0x4c3a6852b0c46)) (q (w 0x73a295c00f0012 0xf1c0e9469f8d3e 0x17fc6a84a059bf2 0x18944708af10332) (w 0x177c2618809099e 0x28fc21886d705fa 0x17ac20984530906 0x28143b485570752)))) (q (q (q (w 0x24009852b0ea2 0x114c19b8447001e 0x37543ba852b0ea2 0x3c00980090e96) (w 0x340e2fd874c940b 0x28141c486051b6e 0x1d2c29587511882 0x281600780130012)) (q (w 0x35e625683ad178d 0x18143a685fb1f31 0x4c004874b0832 0x2c546a84d97801e) (w 0x18042ff852b1a9e 0x16ec27788e11046 0x208e2f685570c4a 0xccc35d8e490d89))) (q (q (w 0x1d8471d83890752 0x16f42ff84ef1046 0x14ac3a886250b76 0x365c2ab85e10bda) (w 0x1a62411c775091a 0xecc19986b908ca 0x353e29588691562 0x119425284771985)) (q (w 0x10641c483a9084e 0x1d8471d8f99081e 0x1d2c29587511a9e 0x353e00780130012) (w 0x11dc1d4801f14b5 0x106421384290712 0x132471d8f99081e 0x17cc2f0852b0ea2)))))))) (q (q (q (q (q (q (q (w 0x3c00980090e96 0x13ba6cbc8230c06 0x365c3b04db98666 0x1b1435d8db90986) (w 0x12ac1ea8a910a56 0x208c2f986031a9e 0x3c2f085ed0e96 0x12a423880090026)) (q (w 0x17cc2f085ed1a9e 0x243a588230c06 0x6a6a7c00f0026 0x7c52d80470992) (w 0x1bbc20781550852 0x17cc29588751f32 0x2b0c33e84710c06 0x1d2c4118a91178e))) (q (q (w 0x178400780130012 0x35226cbcd4f0ab2 0x156c6848dbb198e 0x1d322adc5590d86) (w 0x365c3cb855b1afa 0x353c2ac8bc708e2 0x35c0af88231522 0x3c009800901aa)) (q (w 0x2de4312455b8bc2 0x9dc32786a90eea 0x32244b648238e92 0x16fc0fd87631046) (w 0x83429a84790b72 0x1f7c4a28b3312ea 0x178400d879701c6 0x1b2c3a58df90aaa)))) (q (q (q (w 0x332428686d70a2a 0x14ac3a8855b0eca 0x1d5400780090026 0x1f82295c771140a) (w 0x156e07485e7134a 0x1dd23b2c4991331 0x11436d4823934e 0x1d3414e8d7292db)) (q (w 0x2406a80d7058a 0x1d324d2c00f0026 0x1d743a5877118de 0x4c004800f0a56) (w 0x9944478770940b 0x2450286ef134a 0x14ac3ae800f0026 0x234e46984ce934b))) (q (q (w 0x11439e823d11d9 0x4c00780090e9a 0x2816017877091db 0x24295875d0e9a) (w 0x1d32295c00f0026 0x35c15e8c6f98ee 0x1d2c0b4816301aa 0x4c004852b134a)) (q (w 0x2454378452b801e 0x223c37849a5853a 0x26964d282c504ca 0x232622288c906d5) (w 0x1d3413389210f2d 0xf542388dd91132 0x120c25584a90cd2 0xbe417b8a91089e))))) (q (q (q (q (w 0x6ec0e282c50be6 0x33b416481c90d96 0xe1c1bd8381134a 0x2a5c5e549218a56) (w 0xbd421884530db6 0x322629582f905ee 0x26946a4cced0be6 0x14ac1c3837b0702)) (q (w 0x248637889210dd2 0x1bc46a7c1fd17a1 0x14ac17c82fb0e9a 0x12ac55e8d6c9b2f) (w 0x33b464486e91a12 0xe1c1bd8381134a 0xa7c2418d970f2e 0xbe417b844f0546))) (q (q (w 0x248649085f30a56 0xe4c3b485551a19 0x14ac17b82fb11c2 0x269616481c90d96) (w 0x14ac17c82f7152d 0x2692644c74d0bf6 0x24843798c89054e 0x1b2a490c74d0bf6)) (q (w 0x16124d2c6db008a 0x322628284ff0356 0x1b14686c6bb1b71 0x248428f88969adb) (w 0x14ac1bd83870702 0xbdc2274d978de2 0x340e68182f91bdf 0xe1c6cb84a10a56)))) (q (q (q (w 0x365e310852b0702 0x365c37984991a91 0x14ac1bd8381070e 0x1bc45f68dd89a93) (w 0x33b46a486e90cd2 0x248444b84830932 0x14ac1bd83870702 0xbdc2278d970de6)) (q (w 0x1bcc2f9852b05f2 0xe0458389219b2e 0x3526295838706f6 0x149a5dbc1fd176d) (w 0x149e28484ff0232 0xd0c2ee846d0029 0x105c4cd4d97898a 0x193451c4dd9994e))) (q (q (w 0x19742048d209473 0x37e62e88f749a43 0x1092711c8df1835 0x226241fc5e5107e) (w 0xd0c52a4e3b9746 0x1c41df806894ab 0x392629e84e2877f 0x5aa0edc1db04f9)) (q (w 0x31da79bcd570406 0x265408c816b04ba 0x3d562fb8b01040a 0x1ffa7adca3f101d) (w 0x1e447ad8f75808a 0x11a455b4f7f81ee 0x136418e83450bba 0x104c21884491972)))))) (q (q (q (q (q (w 0x1143c84f978bf6 0x3e6c11e889e9f37 0x337c3154f9b8f86 0x19b434b81911c2e) (w 0x1143c8803d01e6 0x11447cd87d91a12 0x1dd4379808d1f2e 0xa43e1884703f6)) (q (w 0x1eac2f1821303f2 0x8f46ab4cdf81b6 0x1f64022879101e6 0x337c040873904de) (w 0x17ec109820d03f2 0x3dfc3d585e30f86 0x3d6c3ff80db101e 0x13fc1e3844499bf))) (q (q (w 0x2f2c4224f7f8bee 0x3e6e1e884ac9f2f 0x3e7e1e183c7088d 0x3e864078cdf1159) (w 0xf647d2c45d19e1 0xd64589803d07a2 0x17dc227832f0686 0x11746ff4fa985fa)) (q (w 0x13d45898191021e 0x16942aa83c311c6 0xf7c1ec884503e2 0xcbc1ac83cf07a2) (w 0xbf43e185fb089e 0x138402287911076 0x3ea467d80410e2e 0x3e842288829063a)))) (q (q (q (w 0x203c2098f5b0ffe 0xa2410687aa91c7 0x178c1074dff84ca 0x17740fc82170f56) (w 0x6cc1e785ab0c22 0x1f641658f970956 0x85e06d82651bfe 0x3e5c2d28ce11e85)) (q (w 0x181478683c70776 0x1dd410b861d0c0e 0x20a47ad87ff0826 0x203c27084d908a2) (w 0x211c7d0843f0906 0x1ffc020871711c6 0x203c66f8b3d1eb6 0x85c26f8b3c842f))) (q (q (w 0x26da10bccdf101e 0x41a21fc5f70686 0x233c41d41078036 0x85c083879089b3) (w 0xb40148b3c820f 0x1362014c80f020e 0x3dd2083c7751732 0x125c2498b13110e)) (q (w 0x177c20980db020e 0xbf422887911066 0xa44148cc1005a 0x1122014c80f042e) (w 0x41e1bc837d0942 0xaf226cc5df09b1 0x137e4808c77047a 0x5841a486f3040a))))) (q (q (q (q (w 0x1284084844f02ba 0x17ec26c81191bce 0xca41bc837d0f86 0x36c456845308a2) (w 0xb417e88330826 0x1f0c08c84de89c3 0x1d4084815d02c2 0x112c1a486f31712)) (q (w 0xb420987750bee 0x36c26c84e1085e 0x85c01482fd1066 0x1364419442f901e) (w 0x203c2178bf689b3 0x24041a48f12885f 0xd2454b44df9bd2 0x137e26f86f31f2e))) (q (q (w 0x379c270c2130f55 0x32dc67d85b901b6 0x81407884de8b73 0x104c3ba89011e36) (w 0x114441484530ffe 0x138226fc23d0bf6 0x13862ef81f903fa 0x1b842418bcb0a6d)) (q (w 0x13cc1978671089e 0x8cc6ab810b02da 0x8f42fd841309c2 0xc1c1808b0f0986) (w 0x20ec26c883301b6 0x114c3ff80db09be 0x177c2dc84511052 0x1a4464c44df9066)))) (q (q (q (w 0xd4c25684ab1942 0x130c5878b1506ae 0x1366419883b09b2 0x379c68e866d167d) (w 0xc0406d812909b2 0x12ac256845f060e 0x1f6422987ff06ae 0x137c41985df0b72)) (q (w 0x114441482170052 0x170c269880f085e 0x13646f387ab0426 0x114c3ff812901b6) (w 0x10bc2dc84511052 0x85c01488330bbe 0x5cc1654029901e 0xa43e1421782f2))) (q (q (w 0xc0626287ea8053 0x1aba183c4171725 0x2072217c30d0cce 0x17a442b40298052) (w 0x137e2498c5e89b3 0x2c6a270c33d1a5d 0x2a421580450732 0x5bc10640a98076)) (q (w 0x194458f439982e2 0x18466c082c88b73 0x2a357c5451c71 0x18a42bcb51066e) (w 0x7243bb41b18362 0x24062ff89ae91c7 0x1ae435d869916f6 0x2a4458a8d6c936f))))))) (q (q (q (q (q (q (w 0x2cfe68686969637 0x2325a8c4011cc9 0x23fc30c4b7b800a 0x2e6605e84be9727) (w 0x1e4a5fbc7731b4d 0x5bc5864cdf805e 0x34362ef85351456 0x139427383a1120d)) (q (w 0xd2465c490781f2 0xcf428187a29a3b 0x399c1754de9865e 0x31641754dff8c82) (w 0x277c0ed8a8298b3 0x1ea43b388bc83b7 0x1e742f987411996 0xafc6d587ab0566))) (q (q (w 0x1143cc47678f26 0x291e1fc8a4693bf 0x36ae2fd82ad1e09 0x38e60ee8a4f1ce5) (w 0x1124732c4690bb9 0x104c219807580ea 0x2952733c4c50bee 0x14f46d14a558bee)) (q (w 0x25964b2895c9ce7 0x104c21f84df175d 0x5941044f058bee 0x142465c85dd0b0a) (w 0x11241a484691996 0xdf42fb84131a86 0x8245ab87968413 0x2ebc26284131cce)))) (q (q (q (w 0x143477f42098826 0xd0c2228f7f0906 0x104c782879f0412 0x8263d384c50bee) (w 0x327e1048453193d 0x11ba733c9dd0f4d 0x18242ee899504be 0x259407984e71e1a)) (q (w 0x1eaa12fc50f098a 0x97a4b2c7a717b6 0x13142fb841314fe 0x1d0473389650a1e) (w 0x114c3cc84510f3e 0x8246828ef30f2e 0x82664f850f098a 0x3bcc3cb8f550f25))) (q (q (w 0x8242858db11a0a 0x327212fc741098a 0x162426284c910ce 0x259612f82090a16) (w 0x277a64ec6eb1131 0x259429f84e3062e 0x1ddc104850b098a 0x332c430420984be)) (q (w 0x9944d3879484bf 0x327e0d985a492cb 0x19da0d8c3cb0361 0x36c600c81c9039a) (w 0x369a733c03d0cd9 0x305277fc3eb1376 0x216c4284f058ca6 0x1dda428c3bd0772))))) (q (q (q (q (w 0x73447d4f1396e6 0x31540398eea9eab 0x28fc74640738f3a 0xdf41c1840b0cc6) (w 0x2b0430e4eeb8c0a 0x31542198073015e 0x1eac2ab8eeb08a2 0x162420a82bf079e)) (q (w 0x2ec2039c79d0c0a 0x102c2298f1f06b6 0x1e740398ccb1f16 0xe0c3cd84ed0f52) (w 0x102a039c58906fa 0x332c42e81d30c9a 0xe0c3cd879d0412 0x16243d4860906fa))) (q (q (w 0x1e7a039c0730f46 0xc24253879b1982 0xbf43ce8395071a 0x19645278e62815f) (w 0x18742cd861a8413 0x2b062468ebe86b7 0x1e7c6cc845503ed 0x23ec7ab4eeb8f3a)) (q (w 0x38e632c8e389eaf 0x1cca7adca3f0f39 0x145c29d817d0ba2 0x1d0471c87950366) (w 0x181c29d873282fb 0x38e43ca817d1b9e 0x1e7a0bec7410366 0xebc5604733891a)))) (q (q (q (w 0x12ac37581c31b9f 0x16241a88159199e 0x1eac2f58adf1eae 0x5f4735879f18f2) (w 0x1eac2468f5b0f36 0x5f4735879f18f2 0x3a9c7668da69eaf 0x1e5432c8209148e)) (q (w 0x14ec28b817d1eae 0x345c3cf417d8e82 0x187430b8c870cb6 0x8261e787950c0a) (w 0x3a9e6618a690f55 0x11c423c871f17d6 0xb5c3cf84ad08ee 0x369c1d483bd07d6))) (q (q (w 0xf3c0be87a70992 0x3b363ce8a3f0f36 0x1e7c30e8d17190d 0x3b3448783f70ba2) (w 0x1e6c1e787950412 0x3a9a104c79d147e 0x11c423c871f17da 0xb5c3cf84ad08ee)) (q (w 0x369c1d483bd07d6 0xf3c0be87a70992 0x3a9e3ce8a3f0f36 0x3b362aa82d714d1) (w 0x1eac2f5848d1482 0x1e5438f8c8717da 0x29060be87a70f3a 0x17b43d58ed30f45)))))) (q (q (q (q (q (w 0x29027abc7410bd6 0x1e7451f879b1a2e 0x115432d81f69483 0xe7c7538a410f3e) (w 0x1e543ce83cf0412 0x7dc6ce8bf68413 0x345e3ce84550cb6 0x2a762f98a111539)) (q (w 0x3d5c30d85fd1219 0x3a9c5e98c869d4f 0x2a743d58ecd0f2a 0x345c3cf817d0e82) (w 0x1e543ce8a3f0f36 0x21f40e087769d4f 0x226429887a30b2a 0xaac643861d1636))) (q (q (w 0x19a43c985fd0b76 0x123457886250726 0x3b341a88a9115be 0xea4753864f0f56) (w 0x1e7c7ab817d0f4e 0x28fc3cd87951a2e 0x2342753cda70f3a 0x9fc2ab84f10216)) (q (w 0x1e8c72e87ab05ba 0x13ac32780250c3a 0xe9c2e884c1098a 0x151c48783131b3a) (w 0x967ab817d0f4e 0xb763278aab0f55 0x12343d58ed31531 0x11e416e86690906)))) (q (q (q (w 0x1e6c0be8741190e 0xb763ca879d147e 0x7043d1887d0eed 0x1e4c2dd88991b72) (w 0x12343128af10dd6 0xf5434c86b906a2 0x3b34520859507ba 0x21ac30e87ab0a62)) (q (w 0x3d5c0be87a705ba 0x1e7422e83830f2a 0x1e7c0128ea70c0a 0x9610487951a2e) (w 0x82632785f31c99 0x2c6a16eccdf0f29 0x21f63128adf0b76 0x332a468c64f1539))) (q (q (w 0x193c30182091d0e 0x29063ca879d0e82 0x17b41a8887d0f35 0x14343d18f5b091a) (w 0x1e9c16e879f004a 0x5f452087ab1d9a 0x1e7c56080258f3a 0x369a43ec79d08aa)) (q (w 0x15e44878a4198c6 0xcf416b84c50a1a 0x29043ce4a9d8f3a 0x345e2ed844e9483) (w 0x1b4273802705f1 0x90c09c8135022e 0x4d66598635115e 0x5744bf805b0249))))) (q (q (q (q (w 0x16e3018d07079a 0x6ac09a8cab1d09 0x345c2ee841b00b6 0x2f1a02dc6030be6) (w 0x1e4a09ac71f08f2 0xcbc52083ef00b6 0xafc3a0810b09ea 0x1e7c30181550dfa)) (q (w 0x5f43d3802508aa 0x332c54e87a30bda 0x21f43d5879d121e 0x90c4bf88cc80b7) (w 0x113c2ed88d918ee 0x9415f87410f26 0x1e744878ccb0be6 0x18d602d887d0f56))) (q (q (w 0x7245c78b6d0eed 0x11bc2ca80790366 0x215c27185dd0a62 0xcdc19f835d0876) (w 0x243c665805b0c6a 0x5f43d380250e82 0x1eac301879d0be6 0x2af458d405b90fa)) (q (w 0x114c3cd83510982 0x1e9c3ce84550f3e 0x2a743d185ed02fa 0x36a203cc87d0f56) (w 0x85c2748c3901b6 0x165416482470a62 0xd9c3bb81c91596 0x1e8c03c805b0a36)))) (q (q (q (w 0x132443e87ab153a 0x5f43d380251522 0x11543cf84530f36 0x341c3c9405b8f3a) (w 0x99430e854900f3 0x332c324829d058a 0x55409a86fd1d3a 0x1e8c2f986030ab2)) (q (w 0x155476682d70f56 0x1e6c2928a9100b6 0x1d0422a84530f3e 0x5f43d380250f3a) (w 0x1524665807880b7 0x1eac30187410a8e 0x5f43ce85551d9a 0x192451d861c80f3))) (q (q (w 0xd9e30184ab0906 0x163c16582651685 0x17cc15f807906ce 0x3b343d5809d0f3e) (w 0x1e9c012879d0aaa 0xa64324407982fa 0xe9c33481890906 0x3a741fd861d0e3e)) (q (w 0x17cc15f85470626 0x3d6c3cd86030f3a 0x1e7402d825f004a 0x9430181550dfa) (w 0x1dda1b3c17d0f4e 0xdc414e851b1272 0x369c42b864907de 0x17cc02d87411996))))))))) (q (q (q (q (q (q (q (q (w 0x9430181550dfa 0xd9c20c817d0f4e 0x24ac38f443b8f3a 0x103c21d8e9d0c6b) (w 0x55437e879b06ce 0x1e9c0128f5b0c06 0x85c551436782fa 0x31842ca83dd07aa)) (q (w 0x146c22e87770392 0x1d041b5837310ae 0x9403c805b0992 0x10ee3ce817d0f4e) (w 0x1e6c21282fd1286 0x13ba43ecf5b0a4a 0x1704222892b865e 0x36c42cb4939881e))) (q (q (w 0x1e5c18d843b079e 0x1d0419f885711ca 0x11e438f860306a2 0x94665893910fa) (w 0x1e8c2f6817d0f4e 0x16c03c85f3153a 0x250e7ad879b0f3a 0xdc414184db1685)) (q (w 0x369c1f7857f0876 0x11e438f89431762 0x1d04665893910fa 0x17cc03c805b057e) (w 0x1bf4251879b0f3a 0x947ad860302aa 0x1e8c2f6817d0f4e 0x187221dc367153a)))) (q (q (q (w 0x151c74e85831a02 0x1bf41b3843b06f2 0x9430182bf02aa 0xd9e54e817d0f4e) (w 0x245432687731729 0x16c1b3879f013a 0xd9e54e817d0f3a 0x131428681ab0a09)) (q (w 0x16042c285f7067a 0x1e8c153852c8877 0x120c223832f067a 0xd9c3d585eb1d7e) (w 0x1e9c012805b00f2 0x1e72012c79d02fa 0x1154399405b888e 0x37a4241879d00b6))) (q (q (w 0x16e01287a10f3a 0x3afa03cc13b0485 0x464048405b80b6 0x1e7c0e484550eee) (w 0xcf42aa848d11f6 0x1e742c4805b14d2 0x238a048c4830f26 0x1e4284413b8a2a)) (q (w 0xa747628703182e 0x3bc40b682c904ca 0x2b7c36188990b1e 0x1e7c3318a910956) (w 0x15742af8555057e 0x1e4c04881590bee 0x26ac3cd8621067a 0x1e742c4805b14d2))))) (q (q (q (q (w 0x305c09d88fa80f3 0x1e422a844b0bae 0x29a419e85f70aaa 0x16e3ce858900b6) (w 0x15ac28a8f130dcd 0x15541d787a3182e 0x16542cc84c10986 0x1e60a785351a6e)) (q (w 0x2947a888790269 0x246548869d15d6 0x91c4d5879b0546 0xa7448a879f00f2) (w 0x16c3d582cb0592 0x1e7401287a114f6 0x1e6c2418af68277 0x1a7457580911ea2))) (q (q (w 0x4ec3d185ed1746 0x91c48a879f00f2 0x1e8416482cb053a 0x1eac3ce85f314f6) (w 0x97a03cc02500b6 0x1e7420984531882 0x16346ed81468123 0x130c27988690216)) (q (w 0xcbc19e87a30bda 0x332c12f844f06c6 0x17cc0128a7b0f42 0x6cc3ce805b0f56) (w 0x2c8209dc1c90eee 0x2a3c58d830b0b1a 0x93412485c70822 0x2c5409a80a515d6)))) (q (q (q (w 0x1e841a885ed0986 0x1eac048879b14f6 0x6ec0e2802500b6 0x18cc60b417d80f2) (w 0x213c2278df916d6 0x97e2f9833d0a2a 0x1e7c1b3c4991f15 0x97c3d184db82fa)) (q (w 0x4ec1bc838b07f6 0x162402d87ab0f3a 0x73437e81c90eee 0x136a12fc26500f2) (w 0x1eac2c4879d09da 0x136e1c5837900b6 0x1d5c427831505f1 0xfec26d87a3067a))) (q (q (w 0x1bf40e487770e82 0x97c20d8079039a 0x15e460b43158f3a 0x2a440be87a30a2a) (w 0xc546d3844d0f3e 0x1e7412f85d70832 0x16c3d580910f36 0x5f603c81c90eee)) (q (w 0xa0c02780ab1be1 0x15fc09a806d00de 0x369c1d483ef0dee 0x4ec32485db0832) (w 0x9453d87411996 0x2443cd86030be6 0x1e7c0e686fd0366 0x16c3d5879d122a)))))) (q (q (q (q (q (w 0xc411a8792826b 0x103c31a805100da 0xfec1bc879f053a 0xf542388dcc8277) (w 0x2a4424184ab0952 0x15542c887a284bf 0x113c324832f067a 0x2a4409a813b04be)) (q (w 0xb1414e89150f3e 0x6ec0e686fd02fa 0x1e8403c81b3038a 0x180c3ce85f3004a) (w 0x16c3d580910f36 0x1e6c207863480b7 0x1eaa03cc79d0826 0x1e43ca8bed091a))) (q (q (w 0xb54118413580b6 0x370c0498ab905ca 0x12ac37e83cf0176 0x186c3c98135127e) (w 0x16240128079051e 0x174c2e6805b0f2a 0x1e74209841b0bb6 0x1e466f879e80f3)) (q (w 0xb7203cc05b0f2a 0x2b7c58d413580b6 0x19a47378f168277 0x1bf4685879b06d6) (w 0x35241dd83c9127e 0x22fc4df848d088a 0x16c3ca87930bf6 0x1d0442b81350f3e)))) (q (q (q (w 0x1e746d380550f56 0x181442e417d80f2 0xb5654c87aa84bf 0x942c4825f02f9) (w 0x97e1468e9082fb 0x15542f98987055e 0x17b46f488690f56 0x1d04197833d0f46)) (q (w 0x16c3ca80250f42 0x123416a42dd8f3a 0xdaa16ac79d0906 0x321c5b5861f073e) (w 0x16c2c482d50cd2 0x31043cd82dd06f2 0x4d43cf879d02fa 0x6cc67986fc85ab))) (q (q (w 0x15542c9859507ca 0x14c42a682af1792 0x19a4691871f0c3e 0x17dc22284830942) (w 0x16c3ca874105aa 0x1e6c1be837900f2 0x4d43cf879d1882 0x263a0bec17d05ba)) (q (w 0x1e6c334871f190e 0x232418c80270056 0x17ec45f89bf1a92 0x37a474f87930dfa) (w 0x1e401287a10f3a 0x5f432787ab091a 0x4d43cf805b0f2a 0xabc12f8cca80f3))))) (q (q (q (q (w 0x193c2f98bc911fa 0x2c6c2aa8a690f56 0x1e8c2f684c3157a 0x943d083510e82) (w 0x1e7c02d87950b12 0x1e4229879b026a 0x2dcc7af417d8f3a 0xf545f586c50a62)) (q (w 0x19a4255871f07ca 0x16c3ca8a7b06a2 0x943d08abd1522 0x114c3cd81350f3e) (w 0x366a12fc79d00f2 0x1eac02d825f0906 0xb561bc8c8284bf 0x1d7a16ec23d1e25))) (q (q (w 0x1b1416e8f130a2a 0x12ac74f83d50dfa 0x12343c98a91157a 0x1e7c02d879504be) (w 0x1e4229879b026a 0x2be202dc17d0f3a 0x366460540798be6 0x16c3d3879d0f3e)) (q (w 0x215c69388da826b 0x1e6c2098c410862 0x1c6c3ce833f0e82 0x5f6334879b08a6) (w 0x1c7c3348eed0f35 0x43c279425f898e 0x3294165879485bb 0x37c0df84d10a62)))) (q (q (q (w 0x34dc346825f05ba 0x158c3c989d50d8a 0x21a458a8af1199e 0x29ec25184a108ba) (w 0xcdc197805b0f4e 0xcf43d184c30bda 0x120c37e80250f42 0x18843ce843d0886)) (q (w 0x97e4b2861e837f 0x215c16ec54119be 0x6fc3cf8d991dd6 0x1e7402d87a70e82) (w 0x22f473c8792837f 0x1e7c3cd86690e3e 0x192c24c8ccb0122 0x1d0424181bf0f56))) (q (q (w 0x24602d87a70f3a 0x2a544ea81c3058d 0xa9c5788ccf0956 0x66c03c87ab091a) (w 0x21a458a84f30aaa 0x16c3d38a7b06a2 0x1e8c26185ed065e 0x4d401287a1067a)) (q (w 0x215a0dfc79d0122 0x29464389d71f26 0x1e5432c879d0e82 0x6fe02d87a7037e) (w 0x1e43d5848d02f9 0x943d088690aaa 0x17b4197805b0f4e 0x24409a833d0f46))))))) (q (q (q (q (q (q (w 0x2460df871f0f3a 0xc240becf130d89 0x215c78f845d0f36 0x14741b1835f1642) (w 0x169c2d485310a82 0x101c3a0865903e6 0x1e43d585610122 0x21a402d87a70aaa)) (q (w 0xcbc01287a114f6 0x1e7419e87a30bda 0x134409588fa837f 0x1eac26184f30a62) (w 0x29ec434855500f2 0x17b419780250f42 0x16c3d3833d0f46 0x6fc3ca87770f3a))) (q (q (w 0x1e742fd8c5e858f 0x215c02683a685cb 0xd7c67b879705ca 0x34a416385a506c6) (w 0x101c19f87410f26 0x155403c87ab0122 0x1e84434805b0f4e 0x1e8c2f6832f004a)) (q (w 0x6fc3ca879d067a 0x16946f68146837f 0x42c0df851d03e2 0x29ec43484f30aaa) (w 0x1e8c26185ed065e 0x943d0879d067a 0x16c3d38091080e 0x14745498146837f)))) (q (q (q (w 0x42c36342c783e2 0xdcc17e84c3058e 0x9453d87a10a3a 0x101c19e87a3065e) (w 0x10f402d87a70122 0x2eea163c79d037e 0x1e4c69487ab0c96 0x7ac3ca84ef0aaa)) (q (w 0x16c3d3874103e6 0x1e8c26185ed065e 0x943d0879d067a 0x70c48b42e58122) (w 0x215c22e88fb199e 0x120c0ac83510e82 0x13bc2b08563037e 0x130c19786590f2a))) (q (q (w 0x1e8c2f680250f42 0x192c3d5879d067a 0x192c16a805b0f4e 0x128c0df805b0f4e) (w 0xc5657889d485ab 0x215c05780df08ba 0x14c42a08b2109a2 0x1d0443485550b4e)) (q (w 0x130c2f6832f14f6 0x1e843ce833d0f46 0x1e9c0488407004a 0x1ddc0df848300b6) (w 0x2be16a82e5058e 0x332c2a089f50b4d 0xb9416a80af0f56 0x1e8c26185ed065e))))) (q (q (q (q (w 0x101c01287a1067a 0x6fc02d87a70122 0x150412f40af8f3a 0x289442b8d210f56) (w 0x2bc3cf8d991dd6 0x2440df8441087a 0x16c3d3879d0e82 0x1e9c6cc82dc8123)) (q (w 0x3bac5fb879f00b6 0x1e7c22a805b1b32 0x126409a40af8f3a 0x1e743cf80af0f56) (w 0x6bc3a08caa815f 0x180c3ce80791606 0x1eac02d87a70c96 0x1eac3258766826b))) (q (q (w 0x1c7a0dfc05b0f4e 0x33bc0d286691b8a 0xfe432587410b56 0x1e6c02d87a70a82) (w 0x97e057879d1882 0x12ac5678aed1339 0x1e8c2f68f3f157a 0x97c28e85110eee)) (q (w 0x31043cd81bf0f2a 0x120c665838b0a82 0x1e743d5864b026a 0x1e9c01287a106a2) (w 0x2ba09ac0af00b6 0x2f4c3cd41bf891a 0x97e057879d1882 0xbf4163c5b10851)))) (q (q (q (w 0x2a9c69b42d586da 0x70a16ec279029e 0x1b9416e82cb0372 0x1a5434c8acf0d4a) (w 0x373c2f584ab02b2 0xd4456f84ab0373 0x1e6c12f81bf0716 0x29ec3d0879d1882)) (q (w 0x4d4057805b004a 0x97e3028d5c8387 0x1e8423b88e91a35 0x6e216ec025015e) (w 0xd4448b81bf0cd2 0x2bc22e805b0f42 0x6e616e802514f6 0xa9c0dfc9690b65))) (q (q (w 0x114c21882fd091a 0x97c29881b90f36 0x1e740e18da70832 0x4d40128a7b0f42) (w 0x17ec23341b9815e 0x128c048879d0f26 0x70e09a80af0c42 0x1bf412fc1f319e5)) (q (w 0x378c78986c507ae 0x32942a187931c8e 0x19a456f871f190e 0x114c3cd84ab199e) (w 0x19643ce87410386 0x16c3d381b90f2a 0x4d42468135015e 0x15cc03c4135815e)))))) (q (q (q (q (q (w 0x70e2fd844e8373 0xb76048879d0f26 0x1b64789851d05a9 0x1e6c56f86950d8a) (w 0xea404887a108a6 0x333c02d87a707da 0x127c3d5802514f6 0x2bc24181350f3a)) (q (w 0x3c4c56f86c485ab 0xdc4685851d0f36 0xb544df88bf0f2e 0xfb41d48091199e) (w 0x1eac241805b0f4e 0x4d43ce82dd093e 0x2c8216ec793015e 0x130c1b682fd17e6))) (q (q (w 0x6e43d5899315be 0x24453d837105aa 0x1e6c20783ed0752 0x1e8c057879d0826) (w 0x16c3d385d70672 0x1e8416e85cd026a 0xea40be4091804a 0x14743d0840f1326)) (q (w 0x1e74209879b0122 0xce43d1802514f6 0x4d402d87a70bae 0x1e2012c2dd0b9a) (w 0x92048c573093e 0x1e9c04887ab15be 0x104c3cd813500b6 0x96057879d05ba)))) (q (q (q (w 0x18a202dc50b14a9 0xed41ac41359e96 0x5f624483d10c4a 0x6e6262850f1a09) (w 0x16942d586530b0d 0xb762f9862c85ab 0x17cc16e8f2715f5 0xd2460e42e58cb2)) (q (w 0xed63368b2286c7 0x5c45788a951939 0x17ac15382c9058a 0xd5c26743bb891a) (w 0x19642d3853110ce 0x1ea42d685bb0aaa 0xf3c2f586290726 0x8f46f943c98f4e))) (q (q (w 0x5b40228777022e 0xf2415588990f26 0x17ac57880050f4e 0x2ec32c8ed88793) (w 0x2a5438f87a9053a 0x17ac3a083c908e6 0xeec3ca81f3091a 0x12a41ef87a707a2)) (q (w 0x12345bf86fd199e 0x81411943c9922e 0x2cf43cd43d78bf6 0x284c05d871f08f2) (w 0x32bc656814300e2 0x39d21fdc3d70f2e 0x1d043d484438cb2 0x105c040843688cf))))) (q (q (q (q (w 0x943d444db862e 0x3c222b5c7990a5b 0x5d426a4573810e 0x1e4c2fd810689ab) (w 0x2582083c6210826 0x6ec53245818182 0xa9c4d381bf1dee 0x29ec3d0879511f6)) (q (w 0x160437e41bf8dc2 0x1ddc33881bf0082 0x33fc2418045007a 0xe741d1808d001a) (w 0xde43a082fd0056 0x33041a880a50716 0xde40838baf115a 0x14b43cc837d0826))) (q (q (w 0x9945dc861c837f 0x1e943ca82a7134e 0x1c7c0838cc10742 0x15aa083c7a9037e) (w 0x6fe45685730792 0x1e4a2c0c00d16f5 0x104c22485918bf6 0x10c4693846e8c5b)) (q (w 0xed601e83b48c6b 0x120c3d480250f32 0x6fe0df871f0c5a 0x18b624984971b4d) (w 0x18b42c8c5911331 0x41e08381bf0f3e 0x1e7a0dfcbad088d 0x1b860838451122e)))) (q (q (q (w 0x4646a280bb1ecd 0x2c8c22783fb0e3e 0x1e4c33685fb047a 0x1e543bb803d03da) (w 0xf241dd8aab008a 0xf841e886fd091a 0x104c37083cf07b2 0x11443cf84530f32)) (q (w 0x27e417543c9820e 0xfee0b882c887c3 0x202232fc28f0cbd 0x119a370c8e11452) (w 0x3e3464b44678562 0x119c3a086591cea 0x2f2c3d383bb0f2a 0x1ea448b8ccf07a2))) (q (q (w 0x1e7c1e484830f26 0x41c229879908a2 0xabc4ee8ae0820f 0x1e64793828d0f4e) (w 0x1ea4012886b0c9e 0x41c3d585f30e82 0x1bf402087988777 0x119e3048c3c8793)) (q (w 0xfdc77f84031b4e 0x12d41dc80c10792 0x126432a8f850972 0x41c3d585f308a2) (w 0xc8e1918b3c8793 0xeee1e483bb0f3d 0x1e9c1e4c64b1735 0x1e7c2b587a91796)))))))) (q (q (q (q (q (w 0x1eac24184991996 0x6bc47e46f7820e 0x1cce30186431956 0x18742a688cd0f25) (w 0x1d0414e82c504ca 0xb123abc7a90c06 0x14c45a18265016e 0x1d5c32485550b26)) (q (w 0x17cc25183df1796 0x1e9c30186f70f2a 0xeec08387ab0792 0x1e7c3d480250f32) (w 0x1d043d487330c9a 0x1bdc08387ab0be6 0x1d7e05e84b68eaf 0x1d9e3368ba70d89))) (q (q (w 0x341a3b9c64b0e65 0x1dcc3d44809913a 0x1eac2f986f7109f 0x1642433c741020e) (w 0x6b403145918dee 0x1554013864900da 0x15cc4908f59167a 0x1cc22e8383014a)) (q (w 0x2f2c24588e50842 0x1bf4022877703ae 0x16443cf83df0082 0x1e543a088670f4e) (w 0x41c3d585f30776 0x11bc04d852d0f32 0x1ba2b9c4130dee 0x113c019806d0156)))) (q (q (q (w 0x1bf43bb81d70ae6 0x1cc04d8041008a 0x17cc209842108de 0x14b43cc81070f56) (w 0xeec3ca88670f4e 0x3352039c7410dee 0x75e19780ab9ba6 0x2f2c2b9c45f089e)) (q (w 0x17cc20984210f3e 0x1e6405281070f56 0x1bdc43387a70a5a 0x1d5c0398da70752) (w 0x16462288a2480e7 0x41c3d5841300e6 0x1cc30187a880e7 0x1b12039c1070f56))) (q (q (w 0x2f2c24586fd9cce 0x943b987990f4e 0x1e7c239847b0f52 0x1bdc08387ab0be6) (w 0x1ce039871f0e82 0x1cc2288a390f51 0x1c7e08387ab0dee 0x369c1e1809d0f51)) (q (w 0x1bdc7c287570e3e 0x1cc08387ab0be6 0x1bde0d7858480e7 0x1c7e2f68b0b19ad) (w 0x1d5e262850f12fd 0x219e01383a3064d 0x686129817f0341 0xc3243ecc8b074d))))) (q (q (q (q (w 0x17145cb489d803e 0xd046aa48ad8852 0x20c21b48c98bf2 0x39843788317082e) (w 0x305a471c4c51192 0x1e3c0e4881b153e 0x2b9c6e888430fae 0x1394298818b0a7e)) (q (w 0x23a628684c501fa 0x5ac47bc41d11ed 0x154419c8b011b5a 0x14024a1c5f90ee2) (w 0x88c11588cd0dee 0x25860fe85f908d6 0x258410c82530e05 0x17e42ee841b00ee))) (q (q (w 0x874381496583fa 0x174c12e82610cea 0x8da130c16b12ca 0x47c3a98965835e) (w 0x14f4273826112d3 0x1dc44a183790626 0x1bc447181fd0bf2 0x143426288c91cc2)) (q (w 0x23a470d426191d2 0x25a2471c4c501fa 0x29344b048e98bf2 0xf0c12980150696) (w 0x13142fc87eb046e 0x584009800d03fa 0x1dc20d84170ba6 0x8ac1114943883a)))) (q (q (w 0x52129c1fd04a6 0xc9c19cc5510672 0x86427384e50742 0x17e42358a210502) (w 0x174c0b08007098a 0x107620e841b082e 0x107412989430a01 0x94e26285f900ee)) (q (w 0x10762ee825d046d 0x139c27283a10671 0x20c510821d086a 0x181c306825d0cea) (w 0x58412985dd1336 0x5860fe84c50bf2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4279914870218403708932),(1,3219460),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,125356473065513),(18,139101711269940),(20,139649050722388),(23,139103321989303),(24,13825794191),(36,572024230804594735),(42,9408812373322977894601),(43,572024230805119023),(44,1067447680156934276),(45,1085494519158989007),(46,4564081967666118052877509807964262),(48,122607224619151),(57,968391029953372212),(58,609134811717862121814629720211),(60,9408979020804720935127),(61,117661972979867),(72,1148557009375387855),(74,1071984270166769830),(78,1148557009174143191),(79,9445746393866841956512),(80,619035913110468662295442718866),(83,414375701106630682),(84,3689763192640899457053),(85,28110846098318650583334940),(87,1139521218723708980),(89,7859159740101682143365),(99,5111761499046045117776241871945888),(100,9335097462319832539309),(101,954875284611965093),(102,1031442526463664276),(103,138003005079700),(104,1148557009375518910),(114,454917444138770437),(117,10773132750418941878276),(118,722992045481072482645258338308),(125,828761848849604741),(129,68010121102127861117100116),(130,1153060607123431581),(131,968391029953650740),(132,1026919682631049348),(135,161631296618535),(136,10847144908894574551076),(145,819750800968704134),(146,1035923583082487942),(147,1035927981531652230),(154,906210496653208166023113195598),(155,12684615745),(157,2576158207669246645320311592624200),(158,77380586962747860722294825),(159,139105000063037),(160,633901773527669405504108732564),(168,1013428127954157751),(169,62871743471248287080743046),(170,9335178463332792803345),(172,69825297129531),(173,2361457992901016780828),(176,70126220964837677233250451),(179,9408668240540165546146),(181,102266259734690),(189,1135013221251850366),(190,38387896309796549073379396),(193,76473450461726243993059496),(194,17047404663),(208,105016045478050),(216,16040190086),(219,138551418142772),(220,1040457422433755271),(223,8191327264449422237764),(225,999917328870719671),(229,6510215247),(233,1040453574143418569),(235,60147491025595662605033500),(237,633883637574137173534135525521),(243,9076811512392852299977),(251,9445872500154771898583),(260,631425893818038048723517841570),(262,4026966052),(266,1153060609002873020),(267,7315398701),(278,104465954168998),(282,116011228913830),(296,1837530776884428879),(299,14362673296),(303,77380144655278989489971345),(304,76171071432869997828300981),(305,76473450290564168848580770),(314,1044953874296258641),(317,77077913200372033191690400),(318,869298643609600157),(321,1139514621251829917),(325,55531042127945),(328,8449437548707872874653),(332,7084410015749225414812),(343,1148524020670759074),(349,77380661434346623454322867),(355,110016529734015044821811268),(359,4280131070491999510601),(362,4888645092304779248445423617441966),(363,1071983720276877513),(364,1044958823038181577),(366,77077913330993465621053602),(368,52232104517700),(370,77078356138423477337596066),(374,1153045214095073481),(378,887298196832829572),(379,896305396087570564),(380,950348591616016516),(381,124804368744580),(384,8560329707622524969126),(386,405370700942614597),(387,972894630655205523),(394,314472437385806328193257930796),(401,1031442526463230085),(402,4686004479958308077606),(403,954875284611965060),(404,1026932878649892996),(405,1026937276696404100),(406,1026937276964839556),(410,12027736547206319644740),(421,963883583378350214),(422,1035941177416278150),(423,2654101775293129250961359343008973535396987025),(429,1139548160853401788),(433,1040450275608510599),(434,4026966066),(435,77078356133924276428005582),(443,224306412503116),(445,923326993851793540),(447,77077913371520365246292130),(448,932334193106534532),(450,77078319244940828349309135),(451,986377388634980484),(452,119860593524899),(457,69826371108926),(460,3557171245),(466,131957302001805),(469,62129655373895),(472,53332622827535),(474,572010485298831389),(477,968391030826500148),(479,932341890627543180),(480,1108004270019068111),(484,140204713058509),(491,968375087236694163),(496,42540427792649317735353640205696647329),(500,572024230804987983),(509,35738289152045),(518,454914145603985449),(526,74357276780479749329141926),(527,981902380739747986),(533,6174711876),(535,378344154973380612),(538,70126147164364328548991125),(541,76775645059170552631640265),(543,8523409190731657134287),(545,1139543209829318818),(547,122060287959238),(550,123709488226505),(561,35667591764660558150385714),(562,63778050498645),(563,633902378211994207992644591822),(600,9408852905719624179910),(611,15436906723),(614,4280099543094510895141),(618,4280131069390273093677),(620,9445872431976057176117),(621,1031441426146369683),(623,1108009218089877719),(624,72846304040972139433107652),(641,572019281996062790),(643,118761551470739),(655,9335065917325862551684),(658,14228553845),(659,4990067045656777596600438381658295),(660,12685041717),(661,1335409),(662,13490356276),(663,572019281995743291),(679,1080994217999302828),(680,1135039063399170220),(681,1135037413527748780),(685,59380406329349),(693,12080185396),(697,40878264097695862766169724586585301020),(704,98966516703367),(705,1080995317645164718),(706,1144046262788145326),(707,1144045712428351662),(712,1148541614467752146),(728,13429734144349726933060),(729,69827176415294),(732,77077913376038260135559344),(773,631423777755100320911433457798),(775,1144052860663316666),(776,217707664769068),(778,636377653311096785366848798888),(785,12752183459),(789,9335115446478148223133),(790,8302039254097393516596),(791,9482775003198496850098),(792,631419243840446821342454792354),(794,41542878105493658759592678039093420166),(802,1153061708313116862),(803,1135032463845400645),(815,77682855937216437751881885),(816,76472860093845647872565441),(819,3186692),(820,53332622876701),(821,213858904293420),(822,3252228),(823,9445602263833815408807),(824,3317764),(825,3350532),(826,945855437886095507),(827,39585103085572),(829,3252489),(830,3350793),(831,968391031027835037),(833,3318043),(836,3350821),(838,3252519),(840,3350823),(841,216057927548972),(842,213861052039244),(843,217707194990636),(844,216060075294796),(845,222105241501740),(846,224854020571180),(847,19344953156848290564997136),(849,33851730937318615227170820),(853,3350845),(854,508967237274173517),(855,77380144830927622167199917),(856,628938526951468657993585328144),(857,3252549),(858,3318085),(861,3252551),(862,3318087),(864,220458121805900),(865,222657145061452),(866,217709342736460),(867,56631627399206),(868,9408924972111030313161),(869,756685010740740136),(870,1107991623957405877),(875,1026900988382969956),(877,900800198816596040),(879,3285357),(880,6789226047683496304734),(884,954843394345042004),(885,572022030170726447),(887,864771401797632064),(888,138548264091780),(889,1143994578694602878),(890,7969930302377963323527),(891,1144046262788145343),(892,657604719426961424),(894,49483258363977),(897,1040435979876753580),(904,14026793057),(908,76473265800574643062292574),(909,118211795820692),(911,3800484174635657953284),(914,1080944183911415920),(921,9445881522749001416866),(925,1004372544080191591),(927,1153060609002537133),(929,9076843046386605293731),(931,1031441426750709908),(933,117657543164036),(934,100065357119620),(935,77380661380308926490812592),(937,8781695141208258961583),(939,1139537714687090857),(941,8560118009301302583429),(943,8302034751047790207121),(945,1153060599606190121),(946,1148553160010948821),(947,436898646979059716),(948,1035908187637710950),(949,1153045214162182304),(951,28110846098320300186370076),(953,9408979023553701331106),(958,1008886589873487968),(965,1139548160516431934),(971,810728206269186100),(978,1139540463197888669),(983,572019281996062758),(990,1031443076219117701),(994,9445872495206566756540),(1001,554007632735428646),(1005,539804728798110070749487308935),(1006,6644211748),(1007,59380406329385),(1008,55528894382085),(1009,454900949786730537),(1010,8301994210401719582854),(1011,64381498707634834069553192),(1012,4279914870218403708969),(1013,8560329705973257527462),(1014,8560329705973257527465),(1020,53332018856013),(1028,631424986791600399434116333730),(1035,33551012273072582468943916),(1041,139648916004924),(1046,454910296507981865),(1050,508950742452011053),(1054,4280099542545560346697),(1055,3726656680789191196708),(1056,436895897461628957),(1060,1107989974287311029),(1061,6936804533563372576901),(1062,69825297276990),(1063,77078097884006443054809140),(1064,77380661294731738014687439),(1065,9076874549041927962799),(1066,8781695141205239062694),(1067,8043748802220925706402),(1068,140754603188397),(1069,1153061708313116883),(1070,9445872513900076630220),(1071,140754603188460),(1072,1148539965267435730),(1073,7969952822025367224453),(1074,7969952822025367494789),(1075,116561655931021),(1076,531485236082286662),(1077,140204712665276),(1078,1148557009375502561),(1079,33854018585810625662386222),(1080,2990429),(1081,140754603188412),(1082,140204712665269),(1083,1148557008301367469),(1084,62128782958640),(1085,9335137996365948010692),(1086,584376917884737610024945615016),(1087,8338793068525097844776),(1088,74357498236005668642955430),(1089,1040450275608510665),(1090,53332018757661),(1091,972894631594926281),(1092,1153061709319864508),(1093,999917878962102407),(1094,1148541614467653767),(1095,140204712927420),(1096,869296994543542434),(1097,972894631259349140),(1098,12818325552),(1099,981897982156210240),(1100,3320765255823988736044),(1101,77078356138427326098120900),(1102,1459212463857270853),(1103,7932928714643804070023),(1104,846777897163399315),(1105,959370087072440467),(1106,77380144655278989490192553),(1107,7933005284632488460420),(1108,1107986675685277759),(1109,1153060609606557877),(1110,4280099535396788412452),(1111,1148522370933645490),(1112,522473087011561477),(1113,1153060609606459549),(1114,9408947493957323702462),(1115,138003206561990),(1116,1044953874564718790),(1117,105015844151461),(1118,1153060609002676412),(1119,7969961829224622252167),(1120,9261094287947468816478),(1121,69822882502625414171869316),(1122,8781695141206178586793),(1123,9334881264245931221125),(1124,8560329705973458854023),(1125,9445872506201884516550),(1126,1148522920622260386),(1127,522474188402360356),(1128,77078356084376432981581986),(1129,77380587354578072613175364),(1130,314472437570318808775186169892),(1131,77380587593335931865440464),(1132,116010826260646),(1133,1139532766213980314),(1134,17114267811),(1135,63777379221555),(1136,572019281996005438),(1137,5111741694122365009676592796246148),(1138,1126021967331434643),(1139,67627750170660),(1140,8560329707621518295215),(1141,968375087236792486),(1142,118210453332041),(1143,74357830281905343284166728),(1144,55529364168745),(1145,62126769537041),(1146,1085493418573504675),(1147,9076816018189959184531),(1148,522468140014600245),(1149,8523358256),(1150,9445881522749001547998),(1151,12684107838),(1152,572019281996005467),(1153,76171182117838041390874820),(1154,609138438938101360918879723692),(1155,623994323909329235072704127109),(1156,1139514621721690274),(1157,1148557009173881015),(1158,572024230805094497),(1159,9335097462319832735945),(1160,9335097462319832735908),(1161,9335160511064274591891),(1162,1148557008301646014),(1163,8523620432),(1164,522476937181552708),(1165,486444291267928132),(1166,9224412492627606724791),(1167,9076816018191838306487),(1168,968354193227153521),(1169,454892702644117542),(1170,1148524020201087154),(1171,63778318884932),(1172,9335160511064878760114),(1173,896281204415586402),(1174,436895898602479645),(1175,90717494353970),(1176,72846082535910472508784797),(1177,8412616123095850721344),(1178,62128917282889),(1179,9445818464106941382829),(1180,609133602681357485810545123411),(1181,46733808074805),(1182,1148555905367113890),(1183,62128917299217),(1184,454914145604223049),(1186,50583239565348),(1187,9335065929424383320257),(1188,633901471333153050184327233708),(1189,9076816018191838306482),(1190,8412616116498780954676),(1191,1148557009375109293),(1192,8892402627796626964589),(1193,1026930678417760325),(1194,8892393620595224207441),(1195,9408668240540568223906),(1196,846777897297813668),(1197,9335137996365679403184),(1198,631419546256495266526410383522),(1199,860257356004376686),(1201,6678478045741919027240),(1202,9076874545193301696678),(1203,508960089106333764),(1205,454910296977907782),(1206,900800198816596009),(1207,522464290582994980),(1208,46733808017444),(1209,828761849185280148),(1210,46732801359908),(1211,140200686051509),(1212,71333560125763489279221905),(1213,900799097895395409),(1214,11275468873),(1215,9335097462319832473769),(1216,69825297104947),(1217,522469789684899908),(1218,14966071388),(1219,9445881522749001547966),(1220,819740900598718549),(1221,5192923330550728342758140593619100),(1222,8560320698775009263749),(1224,1107989974287310899),(1225,4280108551393277263949),(1226,9224480046622218576019),(1227,1040437078246555688),(1228,1108009218291196117),(1231,3542193746400837730332),(1232,127558718431395),(1233,572024230804963393),(1234,900812294249824388),(1235,8523358268),(1236,9445818464106941358256),(1237,127008023158985),(1238,9445872477612233072813),(1239,572024230469492830),(1240,569521335144996177919946031272),(1241,139650863194285),(1242,1080973868241920017),(1243,98834371735454046510235724),(1244,77077322904561674620256413),(1245,1040455223679312073),(1246,1108004270018969747),(1247,972895730301067411),(1248,55531042054180),(1249,9408965501208202059959),(1250,13422952489),(1251,869298644079460514),(1252,8412616123095850827840),(1253,531485236082286630),(1254,9408979023553701355727),(1255,8412562077158187901096),(1256,9076694401758298259591),(1257,1144046262788087982),(1258,38387490413869084560539692),(1259,1139543210634780829),(1260,69823350874141),(1261,77380661434359820882264239),(1263,109963242799145),(1264,9445746397715199697041),(1265,4686027002355162865734),(1266,9445746394416463552672),(1267,1153060609606516845),(1268,76473265985268412507922581),(1269,77380144799408473029337248),(1270,9445746396066469306528),(1271,9076870067985174544455),(1272,633898145016036472505312231584),(1273,8523251547150365376687),(1275,1076430138118160478),(1277,8301940153461960220805),(1278,9408708773487305965734),(1279,9445872513900143747260),(1280,35737148137501),(1281,1022420481855627428),(1282,123708011634851),(1283,77380587521266241387331744),(1284,77380144857962415681773744),(1285,1085495069048594558),(1286,1013430327178879174),(1287,1148541614534877382),(1288,9408979014204631015586),(1289,108312969494662),(1290,76775866208405513500532884),(1291,8449568153646822473861),(1292,9076874545743393079471),(1293,77380661434325732129390767),(1294,1107986675685302447),(1295,76473819184913246393303202),(1296,1040435979876753589),(1297,8560329700476370624647),(1298,1148541614534877394),(1299,101167352037439),(1301,572019282331623472),(1302,631424986976067842365536960560),(1303,9408965512753543241791),(1304,1080943079768596521),(1305,9076816013242291151026),(1306,9076626847213796245567),(1307,9408924972108614082722),(1308,9408979012007554146520),(1310,4686022498755333824571),(1311,125908511531209),(1313,572024230469492798),(1314,633902378470018916152197423266),(1315,77380144830940816575373488),(1316,60480052568102),(1317,4362469423),(1319,1139516821281816738),(1320,1135011022027219100),(1321,9445881518900173586611),(1323,8560320698772324950182),(1324,633902378211998707192077582498),(1325,30226466255621554296102916),(1326,9408979020804250853545),(1327,1130533264211607716),(1328,572019281593229374),(1329,9408965508355497582782),(1331,77380661380311127124476073),(1332,8855473082259450224692),(1333,69823350833199),(1334,139650191073343),(1335,62126769553425),(1336,8302003220902126821561),(1337,77078356138423475190014114),(1338,63777626210742465494925444),(1339,77380661335251488196714671),(1340,9445818456959444779215),(1341,15302295669),(1342,1842011832697618436),(1343,9408884439714182652111),(1344,454896551270432809),(1345,633883637721715641268445642897),(1346,77380587377132908953485472),(1347,8855446071661164216384),(1348,968391031363502228),(1349,846777897163571333),(1350,14315051745353585434628),(1351,382851603294158852),(1352,62128917225549),(1354,572022030372397118),(1355,1108003719927611487),(1356,633902378470248625024578281678),(1357,31131795439656287464644612),(1360,77380587534761645697310888),(1361,4021840617514677665836),(1362,1837530776884428881),(1364,1144030860094988372),(1365,8523620444),(1366,36876591452319023630884923),(1367,314472437570305301825064517668),(1368,508967237811183693),(1369,8855513638300898812078),(1370,5192893616968061177324143782051902),(1371,1144034165945630846),(1373,9335178504565552709680),(1374,6510305365),(1375,9408979023552426025150),(1376,69826371133505),(1377,1837521980522930254),(1378,4280131069392286261289),(1379,959372835784401053),(1380,69826572197929),(1381,62126769537065),(1382,1148539965200285894),(1383,33853243727977340482420752),(1384,7084396500551491420308),(1385,77077913330981370322133154),(1386,522470889196527684),(1387,9445872508948314439842),(1388,13423263785),(1389,9445818460806795624557),(1390,69825498669085),(1391,69825498669141),(1392,9445881522747390746814),(1393,572019281391763503),(1394,463926291520200745),(1395,869298094457921700),(1396,60480052543558),(1397,2250764014361342476316),(1398,140754468831293),(1399,4132561614353581309996),(1400,69826907979835),(1401,69826908004411),(1402,9076798001594171539657),(1403,1108007568553976009),(1406,628950011488757323055085109350),(1407,69521499255630490960830505),(1408,8892375605650314944687),(1409,9408979020803647135934),(1410,1139542110049312935),(1411,119861130412236),(1412,16913072169),(1414,522476937315917860),(1415,59380540940324),(1416,454914145604190212),(1417,981897982156251301),(1418,531481387456012367),(1419,106115557138460),(1420,1139516820879220884),(1422,55531511914574),(1423,77380661380308928101482672),(1424,522476937315917892),(1425,14610393316863263711261),(1426,1139516820879220900),(1427,15052998081041377378381),(1428,100067705864256),(1429,9408924968812025217169),(1430,77380661164111953510400169),(1431,141299458900032),(1432,4132561616003654074412),(1433,522473088353935396),(1434,4132561616003654074417),(1435,2353036843121386543772753092526116),(1436,141295700803648),(1437,9298028307394505900060),(1438,118211795779732),(1439,2393596711172995661921759026069548),(1440,140204713058492),(1441,9335133494965008072892),(1442,77380661420837475651690679),(1443,572022031244574779),(1444,77378373745326616365891759),(1445,968380035508920501),(1446,9298118379386046660742),(1447,14362935337),(1448,77380587593332631518183569),(1449,626470504595802700874704461969),(1450,179776191578188),(1451,118761551708293),(1452,1153060607526084765),(1453,1108007568553976006),(1454,522468140417458244),(1455,1819489987478298665),(1456,77380661380308376600780976),(1457,9224480048822248685746),(1458,67103352950390560176005158),(1459,8560329700476840444105),(1460,8892371093803612373193),(1461,1153060606586691772),(1462,8560320671284265795717),(1463,6510313551),(1464,139654888955999),(1465,3252265),(1466,1153060608197370044),(1467,77380661420846272550281435),(1468,1824027674583752780),(1470,1085473625552068770),(1471,53332622778385),(1472,103366442377268),(1473,77077581330132535831158950),(1474,1080983771162443888),(1475,4280131069392286523469),(1476,7859209291242790887558),(1477,968391031363379333),(1478,8560262142083712229509),(1480,609136625549358428175966994566),(1481,9445872513899806859326),(1484,9445746394416664518801),(1485,1153061709319905485),(1486,53331616145476),(1487,1026922432013565992),(1488,4362461201),(1489,531481387657076783),(1490,1067478469435760772),(1491,6510207049),(1492,13466573575556983988228),(1493,4353895526038445301828),(1495,8449590689239293116622),(1497,722992045518114597826852093956),(1498,55531511914501),(1499,9408965501757622247605),(1501,77380661434355418943291554),(1502,118761551454356),(1503,1139548160853377249),(1504,1153060609606951141),(1505,76473450290564718738555040),(1506,1067416890140016708),(1507,522468140014747724),(1508,9408979023553499766974),(1509,62128917299273),(1510,609136020532996765652469997702),(1511,4353940564784773193801),(1512,9408979012556504359090),(1513,69825498619933),(1514,62128917159965),(1515,9334921799940239065116),(1516,1139548160047677613),(1517,69826572460105),(1518,8892375604550803300525),(1519,8855193813450605797416),(1520,1139543212379906212),(1521,1108004270019092678),(1522,9445818456959444754633),(1523,7859128219301800099880),(1524,7121199905710507622416),(1526,140204712665245),(1527,572019281391935567),(1528,4132561614353581309989),(1530,633902378470036933849577357485),(1532,9445746394416664813725),(1533,1144006670839177256),(1534,1031443076219551945),(1535,1031448024021876937),(1536,123709488275604),(1537,1035925232349929606),(1538,77380144848956865694474416),(1539,77380144799411771564171424),(1540,9445881516150320775343),(1541,9445818456959444771017),(1542,972894630990553221),(1543,4280153587390423343172),(1544,626455997522797731733712478237),(1545,9408884439714182586569),(1546,9445881521099398504670),(1547,8781695141208057897161),(1548,9445881516150522241214),(1549,382841706011574301),(1551,968374535534575763),(1552,1153060608667033757),(1553,1153060609606557853),(1554,508962288800735305),(1555,8560302678328850587846),(1556,8892375602351042011334),(1557,9445872513899807908013),(1558,1108007568822427846),(1559,1153060609606951117),(1560,35738288988177),(1561,1080994217999245484),(1562,9335137996365948010660),(1563,574473397570472581674774593668),(1564,4021840609816753848364),(1565,9335137999112780685444),(1566,633902378359595187678180262094),(1567,968391031967555785),(1568,118211795853513),(1569,8892375597402702815428),(1570,1044962119492493487),(1571,8302034751047589240992),(1572,1031448024021803156),(1573,9445881507353825304784),(1574,118761551274131),(1575,9445872508951535780027),(1576,77380144857966262831538351),(1577,1040457421158686884),(1578,1139534415481462938),(1579,1139548159779283125),(1580,5192893603971444587754762314080418),(1581,62870636630557474966274064),(1582,8781695141207319584934),(1583,1108007568822436055),(1584,508967236401635369),(1585,140202431144134),(1586,1049465172316979241),(1587,77380661380308926557970608),(1588,12818325564),(1589,13503584176538181550119),(1590,1107986125593821247),(1591,64986773368766330706116740),(1592,8892375602351109120196),(1593,5192905997879057966404702913708192),(1594,1139543212245655740),(1595,968378385771675814),(1596,140204713058533),(1597,752166015869927494),(1598,140204713017569),(1599,139652338819167),(1600,98414075805749),(1602,828762948898160788),(1604,628947897750361596845895565510),(1606,846777347407683732),(1607,8523301086745326829732),(1608,7121258459653295325332),(1609,1144046262788145329),(1610,8523251547150365376678),(1612,1837528577726980174),(1613,9408924972660920205478),(1615,8892402629997261094961),(1616,10847216996728672141352),(1617,1040457421293019305),(1618,1139543212715155613),(1619,117110136324243),(1620,1135030815786934473),(1624,8449626711987856973988),(1626,74356059178275094828277929),(1627,17047142519),(1628,972895731307823287),(1629,1108013067185733795),(1630,1148541614467727558),(1631,62127776063527),(1632,123709488275652),(1633,34156213138218936416452684),(1634,1080995317645107374),(1635,46733271195701),(1636,127558852616355),(1638,124808865546388),(1639,6510329933),(1640,53332488593477),(1641,1080990362929848399),(1642,3431499767861163425820),(1643,31888924573700),(1644,76775645023141754001875113),(1645,1135017066924613713),(1646,9224371956382669381779),(1648,8892402627796626940069),(1649,2400260),(1650,450384154677518340),(1651,54978534506533),(1652,261234070108045351),(1653,508967237542551600),(1654,1008926177124515936),(1655,77380587593335931865243849),(1656,49483258363908),(1658,999917878962176183),(1659,999917878961954963),(1660,55528894382121),(1661,17047535735),(1662,76775645023126360369324201),(1664,864795044384989340),(1665,8191322731717166416004),(1667,77078245444448234050519202),(1668,4362510381),(1670,572019281996062765),(1671,71335183677961896250147016),(1672,1071983720276615337),(1673,1148550411634647206),(1674,9076870068535266394247),(1675,1108007568553853107),(1676,454910296508039221),(1678,8523368657785120546951),(1679,454899300049428509),(1680,1085491219751510161),(1681,9408979015304142626978),(1682,55529699713069),(1684,11879309377),(1685,123709488275589),(1686,65289927187904618432553070),(1687,72846304040972138493558980),(1688,8892375584756775329955),(1689,459399050916364327),(1690,1040435979809628329),(1691,522473088689348653),(1692,1842007985816510510),(1693,3800484189480675614761),(1694,12819243073),(1695,436900296850522116),(1696,1112492474403037348),(1697,9076770979996205637767),(1698,1035941177416278183),(1699,1139543212715417788),(1700,80273342496881),(1701,4280131070491999248425),(1702,2416644),(1703,9408979012556504359093),(1704,34156176249234388490338350),(1705,1035941177416278159),(1706,74357498236005667501957255),(1707,9076667380160534036652),(1708,4280059003000813330501),(1709,572024229798355023),(1711,33852616394546051948019728),(1712,572022031244599355),(1713,35737685041193),(1714,572022030170824763),(1715,4169459615997910360105),(1716,31888924573737),(1717,8302034751047320445073),(1718,292187098531859828609406042184),(1719,59929893929037),(1720,1148550411634647238),(1721,1148522370866495654),(1722,1139514621787897884),(1723,77380661434355418943291456),(1724,4280081526497447944268),(1725,1639370194458222636),(1726,9408663734191759081536),(1727,9335137994714801275044),(1728,217707664891948),(1729,4280095031798100721668),(1730,1008875592206516276),(1731,631425892858636198657391329308),(1732,9445872508951535845429),(1733,1157564208629153856),(1734,2990084),(1735,1148557008100139191),(1736,9408979013656820613184),(1737,1107989974287311011),(1738,29140078370845),(1739,40878446674046132131719805835955888275),(1740,9482765963555997745204),(1743,1157564204669861984),(1744,9408979015306290380975),(1745,1085497268072390852),(1746,626467786025566774630070681732),(1749,968380035307593894),(1750,138553096519884),(1751,1035947774888738918),(1753,1085493419445690537),(1754,981897982156013608),(1755,1126035161202991267),(1756,98531808225646263629627464),(1757,1819489987679658030),(1758,1135033561142566982),(1759,6815169433920379014168100794138640),(1760,101167217795220),(1763,77380144848953015792959657),(1764,8892235968219517862033),(1765,77078355904214853955690658),(1768,1031427681043259561),(1769,51132458672198),(1770,1148557007630540963),(1771,140204713058477),(1772,9076816014891424325779),(1774,9445872513896116764834),(1775,141304358772848),(1776,105011884179550),(1777,869299743725289634),(1778,9371648620262064889941),(1779,127005875413161),(1781,8302007723402242605189),(1783,609133602644441503856661151876),(1784,619027450555899340452879679642),(1786,4686022498755535159343),(1787,594280436612474541299710418996),(1789,141303419248704),(1790,572019282331312175),(1791,348491517940618170736226026941536013877432),(1792,76775681952659249403863214),(1793,722992045481018437799791337476),(1794,129757943210147),(1795,628947897750361596845895303334),(1796,77380661434362016550019234),(1797,9372053976120137523348),(1798,74356059200793093166407842),(1799,35062390949057099511480348),(1800,74357830281905344559308966),(1801,9335137992516784357521),(1802,9335137994716478775460),(1803,9445872502350774812829),(1804,58337681405931764137042065),(1806,75868655510490963856244798),(1807,508967238280519717),(1808,9335083949870273822884),(1809,4280027468456700321821),(1810,8855301950424768430248),(1811,62129655373872),(1812,9335128966624020021405),(1813,1148557008704381135),(1814,77077839584549018143350918),(1815,14647268802157649379368),(1816,382838957232398341),(1817,314470926228473253213881352236),(1818,35738356121604),(1819,9445818456959042035872),(1820,9335137994714264248482),(1821,2393579379407687608887615991267372),(1822,3689731665795045826610),(1823,572019281996005441),(1824,4026966021),(1825,2361457992901016723484),(1826,2361467001749538906140),(1828,8892375604550803497156),(1829,74355690162291986120744989),(1831,12684009508),(1832,1076464776895717551),(1833,4279914870218403684381),(1834,574473094822490829555171377284),(1835,77078356138428975969476770),(1836,74355727132368819156926515),(1837,77078356138431724748464290),(1839,9445818460256972906672),(1840,8560320698774204096645),(1841,633901773564567404400195633314),(1842,9076816020391130185906),(1843,3252297),(1844,76471679394125893476884642),(1845,9335137994716411928752),(1846,981897982156275784),(1848,6456882876344023982109),(1849,1085494519158907076),(1851,633902378470253125874822340789),(1852,77078356138405333248000157),(1853,277331515607596912021892333612),(1854,105564391153728),(1855,139104060399804),(1856,5132071149981424160061995609325730),(1857,633902378470208070085325897885),(1858,633902378470275652120437309614),(1859,1153060609606852813),(1860,4021840617514879008812),(1861,27203708975707367282163756),(1862,9445872513900076630225),(1863,8301971678659351814286),(1865,77380587431177754084917405),(1866,42041541452770861791971978035911262340),(1867,4685981953712290521136),(1868,1819516376227233845),(1869,9408884439714383716527),(1870,9335083938325132976273),(1871,69826572460049),(1872,454917444139032612),(1873,1139511872942481555),(1874,9445872508947844579485),(1876,9335137994716478873769),(1877,138001461469350),(1878,139104060465340),(1879,9335137994716479037636),(1880,508967235126427693),(1881,1013429776953188485),(1882,2353039319001465177594694065405998),(1883,1148557009375502524),(1884,1842034374364053553),(1885,77078356138428422992339106),(1886,954878033323925636),(1888,450404497790377988),(1889,124807321944247),(1890,140754468757692),(1891,631419546256301607894142754978),(1892,4280099521651886374956),(1893,454899300519288878),(1895,8560320698775210991749),(1896,9445881522746383933623),(1897,1148557008704118946),(1898,508960090247274500),(1899,1139543212245418147),(1901,14905261979071758606377),(1902,135252279746723),(1903,8855464075059188826153),(1904,1107989974220062771),(1905,1967624014094070759004298413441052),(1906,69823350825001),(1907,1157564208629399648),(1908,130298906320937),(1911,62127776047141),(1912,1819524076029878332),(1913,8560329707623531487365),(1914,574474000446768720772995268740),(1915,1819489987679600669),(1916,122105787664418719232401412),(1917,4280099521651886374916),(1918,1026935627428962436),(1920,522473088689283077),(1921,9335137992516583399625),(1922,9408965510005369061569),(1923,77078097640790622163222690),(1925,9335137992517186986129),(1926,1031444175731146949),(1927,508967236468842544),(1928,1819524072808611881),(1930,633902378470253114877692625053),(1932,756683909819277361),(1933,8523265057949247439010),(1934,5192925804921273132636621099106478),(1935,120411020501188),(1936,950363987329343654),(1937,8486403073003550941265),(1938,609136020754357694537387278470),(1939,77078356160951919358484642),(1940,5192928280801130306443337251930246),(1941,9408979012556504391863),(1942,65894242622850078675615876),(1943,5071211535724414080147698201575604),(1944,69521647352037471857410101),(1945,1139516820744904867),(1946,116561655005225),(1947,74356059178275094559817890),(1948,9261292464478787043528),(1949,53331481927709),(1950,35738289037353),(1951,531481387657338959),(1952,77380587593332633128935592),(1953,8892168410377017901201),(1954,8523251547150365376647),(1955,1148522370933645363),(1956,29319919532424863888818204),(1958,9482765956958927716392),(1959,8043721778971679006760),(1960,1837530776884461597),(1961,69826371108911),(1962,69826572197905),(1966,63778922995717),(1968,1044961022799651021),(1969,1139540463330959396),(1970,1139540463331876917),(1972,35738289086493),(1973,4685981960860659621933),(1974,1085487370991116421),(1975,2416713),(1976,287232618106990083076927111196),(1977,3317833),(1978,139651399532585),(1979,1153060609002528949),(1980,1139510222869782592),(1981,33852062992223840661471248),(1982,77380661375799829842084023),(1984,77077323003650213278130359),(1985,70124449861227770748911780),(1987,1108007568553853011),(1988,609138438975003871658447847592),(1990,869299193969500329),(1991,1153060608935755995),(1992,10940022939),(1994,9076811512942943682767),(1996,137455463973027),(1997,53332488609865),(1998,139652338556988),(1999,131406136795343),(2001,9076694405056833142919),(2002,120401758355460),(2003,13423149200),(2005,1153060609002578093)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755309 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62c113808311c5 0x5ac07e80c909ca 0x1c0fe84c5023e 0x1bda129c1610026) (w 0x87431d84e50a7e 0x8dc11985dd02d6 0x4c0fe807711d2 0x14043f583c302c2)) (q (w 0x94e2fc84c504a6 0x3f4272818b044d 0xce4474816a8673 0x1314009816104a6) (w 0x27143c1416183fa 0x5ac20f8a3284a7 0x10d429f8383044e 0x40473084e50696))) (q (q (w 0x3a041ad446b800a 0xd1c47485851212 0x17e409087eb0a02 0x1d2c26280c903fa) (w 0x2424113434782c2 0x404730843511d2 0xd1e0fe84c5068e 0x34c2958be10ed9)) (q (w 0x206c1a3c3470b0b 0x16162c287708c1b 0x89c2a8828102d5 0x139421a83210672) (w 0x404730846b09ce 0x1d4c06a812105ee 0x13142fc850109fe 0x37c2235c16103fa)))) (q (q (q (w 0x15ec466807b1212 0x3241a38bd10c06 0x1ee23581fd098a 0x40450988c9064d) (w 0xdf42a8890309ca 0x17e449e85dd083e 0x1ec0b081fd098a 0xbd203dc46b0ada)) (q (w 0x139c01584351192 0x7f426280fd0672 0x1ec306434782c2 0x16140fe88e9068e) (w 0x1db447a874280f7 0x3924008446b8a56 0x9742ee84151e1a 0x7f427e834b046e))) (q (q (w 0x13145808bdd02d6 0x15bc2fc807b08d6 0x13f608089a48697 0x263417a45858242) (w 0x328c2c2460d89ce 0xd2c28281210c1a 0x1ec23584c502c2 0x404306434b8bf2)) (q (w 0x140427f812105ee 0x1ec2358161098a 0x352439245858bf2 0x238e30681010e87) (w 0x3f419c842d09cd 0x274c31d88cd0bba 0x4843f588e9046e 0x5840fe84c511c6))))) (q (q (q (q (w 0x16142fc807b08d6 0x138c29d82608673 0x161419c834b062e 0x128203dc4c500f6) (w 0xe1c1c08d711a5e 0x332422981d311c6 0x2324730833d062e 0x98603d8161098a)) (q (w 0x58430680f709f9 0x1b2a19cc261098a 0x14042ce80451f06 0x14ac3b68e050ea2) (w 0xce400480d301aa 0x9842fc84c502c2 0x17e41a48d5484c3 0xa042b785508673))) (q (q (w 0xc8411384e50016 0x131417a802b1426 0x1c9429d86f08697 0x139c27181011242) (w 0xd1c0b5894b0696 0x141427f8cbb023e 0x9840b081fd0bf2 0xd2e262807b0672)) (q (w 0x47c70886130aa1 0x252c20c816b0bba 0x10d419082270016 0xbdc08084e709ca) (w 0x5840fe85f9068e 0xcf4262833904c2 0x58603d834b0686 0x2406989a1186d)))) (q (q (q (w 0x9841a5833d02c2 0x1ee262807b0672 0x1e320b0c52b0ed9 0x142c3fd850f008a) (w 0x24a2130c07b0a1a 0xc8471043478832 0x1b121a5c1010016 0x1e4473385b31306)) (q (w 0x17841ac83d3008a 0x1f1c56487fe885b 0x10b617e842d0efe 0x1f1a235c3ff1d1d) (w 0x25f4382877f1862 0x6b40518b4308d6 0x87445d816b0cea 0x10b427480fd0432))) (q (q (w 0x151c14e85fd04ba 0x31dc2ee8bd10716 0xf5c20d80150472 0x17e41a3834b1242) (w 0x143c28681fd098a 0x13ec197850b02c2 0x9841a1834900f6 0x87602287c68433)) (q (w 0x2c243c742618ef6 0x10b603d850f0a1a 0x3cd43c042198432 0x1ec287850d0432) (w 0x11ae5a787828433 0x11aa274c50f0a1a 0x1ec286850f0432 0x13f6274807a8433)))))) (q (q (q (q (q (w 0x365c2a8c31d086d 0x2e2419182f7194e 0x86427e83490826 0x142c0b081fd0bf2) (w 0x104c2a8421980f6 0x152458c8b428aa3 0x241430780a3052e 0x154400a83c7093e)) (q (w 0x26fc227846d08a2 0x1ec2858ca71bb2 0x7f420985dd0432 0x1c92236c5f9098a) (w 0x18e437b45519242 0x113c2848c77078e 0xc8a2c2c5f90242 0x20c236459d8116))) (q (q (w 0x17742c2859d0aa2 0x7f426285f90826 0x11b610c807b0a16 0x154607e8293044d) (w 0x5ac482811f12c9 0x142c0b081fd0bf2 0x13f22c2c21900f6 0x3f4658446d88da)) (q (w 0x16760e4859489fb 0x378c4e380fd15cd 0x17e45108a1d0c1b 0x8e403d850b02c2) (w 0x25cc4ab8a148c27 0x2143a1463983fa 0x2dac27e467580fe 0x125c2c280150526)))) (q (q (q (w 0x113c22d8607095e 0xd1c20d89bf0bba 0x143c10c846d08d6 0x7f4216807b0a1a) (w 0x8da257c5f9098a 0x48427ec5090dee 0x11ac1a3834b0e86 0x1434285850f0432)) (q (w 0x13140fe842d00f6 0x2112392c4af0bf2 0x1f223f5c7d90b3a 0x17fc707880b0b3a) (w 0x1fac2f586270b5a 0x10a41ab85928b3b 0x1e043c6877f0bc2 0x3e9c011806c8b5b))) (q (q (w 0x16b42ce80a5011e 0x13742a4822703ea 0x242414e861d0a62 0x15f41e583bd046e) (w 0x5840fe855509f2 0x174c25183a9095e 0x125c2fc844f081e 0x184c216846b0e4a)) (q (w 0x864286850b08da 0x282011c07b0a1e 0x89c11585850cea 0x18740808a8b0a92) (w 0x47c09089090e86 0x113c2e980230a12 0x11ac1a38161092e 0x1434285850f0432))))) (q (q (q (q (w 0x13140fe842d00f6 0x8e39284af0bf2 0x3e7c284811f1bb9 0x8c331845b116e) (w 0x184c23581610e4a 0x142c287821908da 0x1314216807b0a1a 0x18f411b40238bf2)) (q (w 0xd2c3a181210a12 0x8642358347093e 0x1ec286850b0a1e 0x17e426281fd085a) (w 0x1542050c023095e 0x22cc466834b011e 0x116c48a8e2b0c9a 0x8c30180a1088e))) (q (q (w 0x10b42358347095e 0x143c0b0821908da 0x7f403d850d0a16 0x1872011c4c50bf2) (w 0x18ec11b407b8c06 0x3c1c0b540a18bba 0x143c6298e9b01e6 0x13a427141f58bf2)) (q (w 0x131411688cd0a96 0x90c1a4812102c2 0x8c12142198046 0x389430e881a8457) (w 0x175415c825300da 0xe8c11589d1045a 0x17e410c839d0742 0xd041a480110242)))) (q (q (q (w 0x206a019c7430066 0x1d0c0b08ed30692 0x3c340fa40338066 0x1394079895c8433) (w 0x7d405083a10406 0x344428784c50bf2 0xd240198219083e 0x1d0c008812102c2)) (q (w 0x286181891a8067 0xaba0fac2031175 0x139210cc2b30e8a 0x364069853b0a2e) (w 0xe22115c52b0eda 0x36406b8347185e 0x3c3a5852b0eda 0x17cc04880130012))) (q (q (w 0x366301864b0e96 0x3c00480130ee2 0x362129c52b0eda 0x1db400780090026) (w 0x2f459540d98a56 0x107e2f987648797 0x32d2216c03d19c5 0x1934399446b847a)) (q (w 0x12be5b9861088db 0x41c3cd85bd0515 0x13e626089ee89d3 0x1ddc267896b0232) (w 0xc0c0e4858d0b1e 0x189c53488fb0aaa 0x17ac292858909d2 0x2bc3cc81070f36))))))) (q (q (q (q (q (q (w 0x1ea43ce85fb0946 0x30e42c940af854e 0xdd61ba83d309d3 0xbfc1ed86ad0849) (w 0x1ddc6fb83751132 0x23ec0e481c50376 0x16242de86010bfe 0x1e84083879b0a4a)) (q (w 0x1426505816086eb 0x582030c1ad00c1 0x23d40b041ad9dae 0x15463278ed08a57) (w 0x5822bec50f1de5 0x6bc55945859a62 0x163e24a8a388b1b 0x39a22cec2b11f19))) (q (q (w 0x3ccc13145ad9e66 0x184622b888684c7 0x291a309c6091689 0x1154270463b8a2e) (w 0x18f624f885089c3 0x398a306c2b10c19 0x192c73b46ad8cb2 0xb3e2f282ce8e4b)) (q (w 0x264a081c3f30205 0x172474047658bca 0x1fae32c8f408edb 0x20fa02ec38900b9) (w 0x370431c483f8606 0x21462f388b08c73 0x149a1c7c38f0edd 0x16dc49c45278bf2)))) (q (q (q (w 0xd3e0ae834e8b6f 0x18a3b7c5e71e01 0x18e038806b0346 0x512035c4030b71) (w 0x39ca0d1c1ef047a 0x67c7c448878626 0x2dda458c5a50a02 0x2962459c6510c12)) (q (w 0x233245dc5f5119a 0x28dc2dc48e384a6 0x24f40cf850091d3 0x1d0a47ac5f10ba2) (w 0x8c3cc49038016 0xc4c02e49058f62 0x13b4270805b1376 0xf643fc405d8b12))) (q (q (w 0x5be0b784d089c3 0x1fe62fd800d1e49 0x248611c8de3045d 0x139e286831b09cd) (w 0x17dc262850d1101 0x126432684b89103 0x24e61ff8dae9253 0x2f425f89ed0205)) (q (w 0x23ec0d980709287 0x20ec6d7810300a2 0x196c3e880bd1252 0x1fda4a1c8151286) (w 0x12dc1e78405037e 0x330417e89430926 0x6fe05e8815100e 0x137c202c5fb0f75))))) (q (q (q (q (w 0xfcc49c4943902a 0xbf42a383a69273 0x267c4a084251056 0xe4c42685ff19a6) (w 0xa9c2f0838b0b66 0x7146df44258fee 0x1a6444c8d510d9e 0xe4c2ff855f19a6)) (q (w 0x19425181590b66 0xd4441d82a7106e 0x1f442128e9d1056 0x36bc1c580510cb6) (w 0x12dc25f8483092e 0x24a441d89431272 0x2f405284a31c26 0x29421246cf902a))) (q (q (w 0x3584274405180a2 0x334c18181bb038a 0x109617083d310f2 0x1094232899f178d) (w 0xd9c41d8cfb00a2 0x1fdc05284a3106e 0xe2c1bc85e108aa 0x20ea028c8150d9e)) (q (w 0x22f424c8265134e 0x205402886571e16 0x109601787ba80a3 0x14602884e98fa2) (w 0x99c43cce670d2d 0x323444f86749253 0x1e8c3dd823b03fa 0x71413287891252)))) (q (q (q (w 0x23ec4d381c90376 0x1f44494c837102a 0x12ec326865b1076 0x1446d784971e16) (w 0x11543fb80bd1272 0x13a2028c8150d9e 0x3c2c1b3883b1252 0x1fdc02883830926)) (q (w 0x14640a86cf08aa 0x6fc1f98497096d 0x14440380bd08a2 0x3d543e84051902a) (w 0x281c45e80bf106e 0x1f420dfc0510e1e 0x6fc132828f134e 0x6fe40a84991076))) (q (q (w 0xd9c0e688fb1075 0x2fc1fe87d1106e 0xde40df84b9096a 0x6fe40a80510e1e) (w 0xbb40e6c0410fed 0x1c3c0fb81bf1b5e 0x20da0dfc81500a2 0x14438786571eaa)) (q (w 0x193441d865b0fa2 0x11540e641bf837e 0x1443878815037e 0x80c6d9816a80a3) (w 0x67427a41bf8bb2 0x18f425e419d8332 0xfce6238856839b 0x19ba274c0f90299)))))) (q (q (q (q (q (w 0x194c58f463d94a2 0x26ec65483708cdf 0x10aa367c82708aa 0x7f447549299ab2) (w 0x24e66b08b3e91d7 0x2fd24a1c5df1641 0xe6c547428d851a 0x252e181842b0516)) (q (w 0x25763d4802513bd 0x36024b0c6951519 0xc7c21c496596e6 0x7ae0f58f4292d3) (w 0x1e5a4b9c3d10955 0x3c46474907920e 0xbc05787949307 0x2be5ed879f0f52))) (q (q (w 0x17ac15383750c4d 0xbc1eb8906931b 0x15544c68795047a 0x1314688850f0372) (w 0x2f6c3cf80af0f42 0x14b43cc87a70232 0x133a057c7ab0f3a 0xd640d983cf12a2)) (q (w 0x8f442a490791f6 0x1e644a689070f2a 0x2314260832f067a 0x1e6c29285f90a02) (w 0x13242898119020e 0x8f40f7814a918b 0x234a483c5130232 0x25341328d990b76)))) (q (q (q (w 0x944d38ac10c4e 0x17ac26482a70f52 0x1e6c29288c50aaa 0x241c3ca8589020e) (w 0x106c102841c8a4b 0x3e4079879702d6 0x2f843d4441d8e82 0x13140dc8e11083a)) (q (w 0x2bc28985250f42 0x1eac3ce85f90232 0x10764ae8776815f 0xbc3d440af815e) (w 0x4644c188c28a4b 0x1e5e19e8b828eef 0x2452462c9350f3d 0x107c4624907912a))) (q (q (w 0x17045d948c580e6 0x2546145803d085a 0x1e6c4a68a7b0f42 0x4a43cc87a7118a) (w 0x1ea2462c52d015e 0x231605788c514ba 0x25fc4668ec7046d 0x2314262850f0f52)) (q (w 0x46405785f90e82 0x195430940af8f3a 0x5ac49e891c8c27 0x2be057841c918b) (w 0x187a20ec6030cc9 0x24542a1829d11fe 0x194445d86510f52 0x25344a1491d8e82))))) (q (q (q (q (w 0x31d430f87a10a62 0x128c2c480251b32 0x1eac4d382650f52 0x1e8605787a3123a) (w 0xe4c0b885ff13a9 0x23ec4d3862915e2 0x1eac1c582a70bda 0x1e8424184990c5a)) (q (w 0x1bf2316c0af0f46 0x1e865d384e1157a 0x1e7c296c52d0f32 0x11b2316c79d0c5a) (w 0x1e843cf891d8932 0x1d043d480250f32 0x25024a6c79d0bf6 0x2264575837508fa))) (q (q (w 0x1e6424784910b7a 0x944708a43168e 0x269c0e281bb0f52 0x1e9c3d185ed11f6) (w 0x1eac53482a70f3a 0x96057862d129a 0x943cd81070f39 0x12a4039879c815f)) (q (w 0x24d442787a6820f 0x17d43a0879d00e6 0x41c24180af0f56 0x943cd879f0ad6) (w 0x64c0cb84f4804b 0x17b40ce82c900e7 0x126423687a8820f 0x2bc3d585f50e82)))) (q (q (q (w 0x1e6a012c79d004a 0x1e543ce83bb0a5a 0x14943cf40af804a 0x960128795015e) (w 0x3e1a057c1070cd5 0xdd64b5828b065e 0x19ba02cc18d00b1 0x8520c6c1ef0a26)) (q (w 0x10b407543bb8306 0x119e1c1846681d7 0x1a7a1f9c45507e5 0x13d62c9859702e6) (w 0x10a2012c0250f25 0xf146a94525951e 0x14b61c48856878b 0x15ae40886690e55))) (q (q (w 0xa2471c89cf16f9 0x854550462d83de 0x1d0632b88d68d3f 0x333c2558171102d) (w 0x2b043758a9515e2 0x1e4e15382c9134e 0x923cace391cd5 0x27fc00d4799938e)) (q (w 0xbc3da479b8512 0x33e0678c228f3b 0x923cfc0d11029 0x1444474479b8f36) (w 0xa2401247a38806 0x125424d8b068f4f 0x32444518b4c8937 0x1ea611f8771138e)))))))) (q (q (q (q (q (q (q (w 0x209a3d5c0831699 0x1eac00d8d4308a2 0x25dc1198e0b0c1a 0x206c20985fb1696) (w 0x1dc43e0823903fa 0x3e5400848178f1e 0x142c5ee484f89be 0x11444f648d7898a)) (q (w 0x23a623c880c91c3 0x1bda4a0c6570969 0x26545e88c770eda 0x6e42098ef5040a) (w 0x17e43a487570f96 0x15f4688850f098a 0x81411b457d8f92 0x143c2fc81b91dea))) (q (q (w 0xf0c2be87d68373 0x1d0a2bec4211a22 0x278c4d7476d86c6 0x141c5ab86ee929b) (w 0xa2431682f292bb 0x18b624e846685e7 0x25ae04380810e85 0x168a431c08710c5)) (q (w 0x1c4a4bfc5ab1c02 0x11341b34983807e 0x263e24e8b84931b 0x264e2f9849d18bd) (w 0x266e41b8869105d 0x2c724cec3ad0959 0x18345a549a196de 0x273e40c8161138f)))) (q (q (q (w 0x17ec36685ad1085 0x27463df80251032 0x273c4e8801b0f19 0x274641287bf004a) (w 0x274e3c680bb1305 0xb6c10881f91249 0x3b7a16dc86b04ca 0x333c4058537147e)) (q (w 0xb6c422848d0cd2 0xec3338d950db2 0x210c40c89d30e6a 0x178c10587bf0ff6) (w 0xb6e41289d10f1a 0x266a492c2050e85 0x11cc5678a3f075e 0x17b42548ccf0956))) (q (q (w 0x112c41b8483065e 0x1efc2fd89ab15ee 0x19420987fb08a6 0x266e41280a5018a) (w 0x215a4e9c8630e85 0x307c4df88930132 0x266c39a89d30102 0x5842298413117e)) (q (w 0xe4a04cc7bf0ff6 0x2a542548477062a 0xacc2f68845091a 0x8c441b816d053a) (w 0x1c10288c31aae 0x1e2fd823d02c2 0xdc1168061089d 0x1d0c53a8117067e))))) (q (q (q (q (w 0x1b1201bc5fb02c2 0x19b42618477162a 0x123454a882f0952 0x211467d88370a36) (w 0xacc16987770eb6 0x8f40b0829d1bc6 0x2af41bb40618032 0x130c1848673162a)) (q (w 0x146c298882f1286 0x3c43ad85ed031e 0x22440b5883700a6 0x8c411682030232) (w 0x9f401b801900c2 0x17ec11e81610b3a 0x19da003c0bb000e 0x11e40328945003a))) (q (q (w 0x202c0038735018a 0x274416d81290132 0x206441287fb0f7e 0x16f467c8e3c800f) (w 0x2dcc36283e90b7e 0xde55e848d199e 0x7844ea8de105d1 0x33f441b8f3702da)) (q (w 0xdc3c6823d0b3a 0x12345788ccf157a 0xa3c5f688450bd6 0x20643df85fb02c2) (w 0x2f4c59c40378ff6 0x584527886a80a7 0x35f429482ee80c3 0x1840ae81a50356)))) (q (q (q (w 0x20642fd8bc9057e 0x2f4c42287bf0566 0xafc01b873500a6 0x15444c78d8e806f) (w 0x131c03a874280a7 0x28fc38d8b570942 0x14c4d58af70782 0x114c2098c41117e)) (q (w 0x20642fd80371016 0x20943df87fb1086 0x22440634037800e 0x1e3470682ad0b5a) (w 0x206400d85fb1696 0x273c11c882502c2 0x1efc0038037004a 0xde11c8024800f))) (q (q (w 0x23aa01ac03506d5 0xbc42140538472 0x1e00380618f7e 0x13a45c6875b0aa5) (w 0x8f40f7851d180a 0x196201865d005e 0x3cda04cc4991175 0x17ec5a5822d0c7a)) (q (w 0x95411840c79bc6 0x316411842558536 0x2449880c68537 0x952063c02f0cba) (w 0x956017823103fa 0xf3216dc2ed0b0d 0x2a174c337092e 0x169c2a282e909be)))))) (q (q (q (q (q (w 0xacc158805f05b6 0xa6c06082d31bc6 0x19742fd800513e2 0x11542018b690012) (w 0xb4e16d85a680bf 0x378c15882cd0316 0x31ca166c4030cba 0x57416d42df85be)) (q (w 0x17ec20185a704aa 0x62c06342558cba 0xb3416f8254818f 0x95649885fb0cba) (w 0xacc4e185d50461 0x31c12a42db8bf6 0xb6c00485fb0536 0x197422a840316d2))) (q (q (w 0x31c166805e818f 0x11545b4800905b6 0xb4425f405f8806 0x31e20184550cba) (w 0x2c2a28dab02d5 0x246058a710926 0x14092805f0cba 0x100c22a8b6900ca)) (q (w 0x11545b4865d05a6 0x19745fc42558806 0x1e443ef88328537 0x1e3c01f8714859b) (w 0x294417780c100ca 0x95420184550536 0x31c32e8239005e 0xb8c25f406580be)))) (q (q (q (w 0x100c22a805f00ca 0x174c512405f8cba 0x115402f89c300cb 0x31e2f6881480bf) (w 0x206a12ac1e90d5d 0x206a02fc02f00be 0x17c003429b805e 0x5417a836880bf)) (q (w 0xb6426f88570022 0xe22169c5fb08aa 0x309c16dc33709be 0x17ec22a840305a6) (w 0x17ec16d89b085bf 0x26c216dc32d08aa 0x137c42b42e985ee 0xbb62fd8455137e))) (q (q (w 0x115426f844d0021 0x144417443158bf6 0xbb417a851d0a2e 0xba618a840305a6) (w 0x79c1c484931815 0x144416d43cd8826 0xf3416f85170a3a 0x197414d85fb05d2)) (q (w 0x332216dc05f000e 0x14742c242df8a22 0xb8c2d342e9847a 0xd42c383a1097e) (w 0x197463b8231023a 0x22342fd83790806 0xd622a88bf0bb6 0xac45be85451e39))))) (q (q (q (q (w 0xd4156c2ad1bc6 0xde4201865d111a 0xab61bc82ac806b 0x59431d860f16c5) (w 0xdf401781251806 0x115451282ad18ee 0x81432e84030836 0x2814276803506f6)) (q (w 0xab4118823d0bf6 0xdec102841b144a 0x100c32e84ed006a 0xd650285fb08aa) (w 0x2da4156c02f1071 0xd601a84550806 0x92171c4571125 0xd414d437d95a6))) (q (q (w 0x1ff4003805f05b6 0xbc3fe4035805e 0xa6e5e987fe80bf 0x3eaa16dcac70049) (w 0x378c3fe83e98cb2 0x3ba43fa44e98ea2 0x154e3bf82150c3e 0xa3c5278e710e4d)) (q (w 0x1d443bf855304ca 0x2a122a9c5e30cb2 0x154c11e81ef07c2 0xf8627486590ea2) (w 0x8e413182890d3d 0xf8401242638cb2 0x8f4452428984c6 0x1c14487fc87c3)))) (q (q (q (w 0x13a615588988513 0x1ea42a9c6691019 0x17ec0fe889f08d6 0x154a2c2c2391036) (w 0x271a2a9c585102e 0x3bc59d45858ee2 0x212c378807f1e6e 0x6c3c7889f08d6)) (q (w 0x154c39b8b170b0a 0x1dc440d85fb16e2 0x188401281fd0472 0x940bd8035104e) (w 0x5ee003802504c6 0x113a2a9c4070189 0x1cfc6f1458590ae 0x2684419459d8cb2))) (q (q (w 0x167400345ad9556 0x12344c08cf88b3b 0xba439e87610eea 0xba614e822b0eba) (w 0xac41748a4f0b39 0x5ec1448035000e 0x1676221800685d3 0x183e01f87630e19)) (q (w 0x2c0408f85d9046d 0x204a31ec5110bf2 0x208234fc7830fbe 0x2aac3c2881f1a96) (w 0x14c401a85e3059a 0xa24356863d0c3e 0x196417483e10b3a 0x2582166c17b000e))))))) (q (q (q (q (q (q (w 0x11ec2398021162a 0x2c3c2618b2108f2 0x1abe3c487870e3a 0x22fc42b89bd0dad) (w 0x174c302845316ae 0x11e430d88050b92 0x1abc3b1872f0d3e 0x33ec0bd85e3059a)) (q (w 0xba41f0859d0c7a 0x150429882890d5a 0x3cc400386590c3e 0x18f40bd83e1006a) (w 0xa2435682e90b3a 0x1c32c861f0a62 0x1acc561830c859b 0xe5457886970d3a))) (q (q (w 0x1e44555848d162a 0x2c843b780e301ce 0x178c67d84c3161e 0xc343b18788861b) (w 0xc3457f8784861b 0xc343078786861b 0x187c29882cd04be 0x1ab42ce81910c7a)) (q (w 0x5ec144803507c2 0xb3617480070cb2 0x178c3c38e530e5d 0x130c3b78efa861b) (w 0xc342f188f10f12 0x293c0c8828f04ca 0x14c419e869e861b 0x15c408f85a3012a)))) (q (q (q (w 0x77432c830d0a22 0x1c1668289149e 0x145c3f5430d82f6 0xc360038289061a) (w 0x2a140898dc90189 0xa3c527830d047a 0x19641448035059a 0x3161748623000e)) (q (w 0x3c42144c267198d 0x52166cee51b76 0x254c21442e991ee 0xc363dc80250bce) (w 0x942f389531232 0x31346a443e18f72 0xffc25f459d981a 0x1f2441687c68bcf))) (q (q (w 0xac44f9460f8f9e 0x352409088d88c47 0xacc146463d8eda 0x1a7e00d8024851b) (w 0x2a357c1151c21 0xc0c3c046b392d2 0x117c66a475b8efe 0x3acc1b847618956)) (q (w 0x1ea60058f2c8eef 0x1e1a40bc0111205 0x205a00dc81f0036 0x2f42f34817802a) (w 0xffe1ff875e8bcf 0x1ea2425c9b50e25 0x11e44d047a98022 0x30408184be911b))))) (q (q (q (q (w 0x81e10382e88207 0x205a174c3f7102d 0x179c25c876b092a 0x18fc1de84b48bcf) (w 0x124c6da476b987a 0x115425f84b907ee 0x17cc23343f7813e 0x181431a843288cf)) (q (w 0xa1e14380248973 0x187a448c49d1b69 0x92449c47917ae 0x2fa4177487590ea) (w 0x16542c981b307ca 0x1a60d8806885df 0x1e3a44fc48b19e1 0x22963bc84831b1e))) (q (q (w 0x180c461cf270c35 0x2f2c3c686530f1e 0x1cf43bc88a50bea 0x1cf446148a58efe) (w 0xbba461c6030c9e 0x224c38e8531051e 0x36d4620878108f2 0x1e0c3c6864f093a)) (q (w 0x363c5e485551186 0x1e3c15985f50aa2 0x363a177c779114a 0xbbc3bc878f130a) (w 0x2296545802485df 0x1e3a177c2ef0f21 0xbbc3c288c3805e 0xacc7be42ef8ef2)))) (q (q (q (w 0x12fe22a84be91b3 0x221423c8cd1178d 0x3143bc48f18e3a 0x16241a886210f1e) (w 0x144462e48f785de 0x131c2fd89949207 0x28fc36589ab0ef2 0x1814229841316ae)) (q (w 0x1e3c3c18c411b6a 0x258645f87789233 0x1e0c22984131232 0x114c20989609233) (w 0x26fc3bc49618f06 0x246419b89610d96 0x1e0c229841316ae 0x258655582ee9233))) (q (q (w 0x1cf42c2841b0d95 0x16f451e827692d3 0x24ec21488ad02ea 0x1b0458c86a7004a) (w 0x22143c38ab10f1e 0xbf4015831b15aa 0xef44b4878506da 0xea416c8555078e)) (q (w 0x13fc19c83790706 0x17ac31082bf1912 0x1e3448c87810bc2 0xcf42fd82ef11ee) (w 0x11c41ea8cf08057 0x18842d6891708ee 0x1e0417788f70f1a 0x16b600c83839232)))))) (q (q (q (q (q (w 0x1154360c9bb0eed 0x131419e85ad0f0a 0x1dbc1c145ad8056 0x112c22a87850982) (w 0x13143c3833d0bf6 0x2c5c45043838bae 0xe0c38e80250472 0x112c22a8785111a)) (q (w 0x1e042fd85ad0d96 0x175c26287871232 0x163211cc33d0056 0x48463b8095078e) (w 0x17642eb81c30472 0xae19e88f70056 0x170c2e084cd12e9 0x14d470f84d08387))) (q (q (w 0x2c9410880248473 0x3594314824f0f1e 0xbbc2f585df0c02 0x7ec3bc820f01b6) (w 0x129c2388d511aca 0x18942af855d0b16 0x83e17785eb0bbe 0x83c2df85df0421)) (q (w 0x157c3758596849f 0xafc127815b0707 0x16f449686010a6a 0x93e17785eb041e) (w 0xf542c58f531aa1 0x83c2ff8601049e 0xbc3bc420f85de 0x83c253c785049f)))) (q (q (q (w 0x245c177420f8f1e 0x1e1448c877f07be 0x1e3c1078781049e 0xb240398ef6841f) (w 0x14ec2914073858a 0x1e3c32c85a70b52 0x7cc47b83c30772 0xb9c02c86168773)) (q (w 0x8b43c7806f00da 0x245c3bc83cf1d56 0xee46a2834d000a 0x1dfc1e2897d03e6) (w 0x38bc314405991ee 0xa7424685eb1646 0x1dfc3c4871d00b2 0x16619782ef11ee))) (q (q (w 0x16405d871100dd 0x1dfc1e2897d03e6 0x253202cc2ef11ee 0x1e2402c878d091a) (w 0x16617785eb065e 0x1dfa037c33d0f05 0x3e946da42e78f42 0xf3c2d38541007a)) (q (w 0x110c2b88917174e 0x1cf43c68f4d03e6 0xbbc6e9897d057e 0x1e0c1a18bdb0f1e) (w 0xbbc02c806f0efe 0x4d202cc961065e 0xf4425286990dca 0x4d6246879280df))))) (q (q (q (q (w 0xf243c7434d8bd6 0x2aa1dcc45d1b6a 0x2f7a055c0a50842 0x1e44055845f0772) (w 0x1643bd8ba7069a 0x1a721dcc343065e 0x3da468482a3053e 0x177c01e8bb2878b)) (q (w 0x2cf43c384c105fa 0x945f38023176e 0x1a243018779078a 0x2e9c1a683770f22) (w 0xee438e84730f1e 0x1dec1978dd30826 0x1e021dcc34900b2 0xee63c183b90f42))) (q (q (w 0x23c21e2c0870fcd 0x1e43c744cd8bc2 0x2aac3c187910ada 0x24d4254878d0906) (w 0x1dcc3c640798772 0x2e9c39e80ab126a 0x1e442f987a10f02 0x1dec1978783069a)) (q (w 0x7143c640ab80b2 0xa7c1658b031132 0x1b0c0398ef7053a 0x1e3c055871d1e76) (w 0x41c2f68483090e 0x1e0c5d380790f12 0x1dec1a68791065e 0xf24448407380b2)))) (q (q (q (w 0x17cc39e80910ee6 0x2f2c3c6878f00f3 0x1dec1a687910f06 0x29f202cc07300b2) (w 0x1aa039caa507ca 0x224012406b8a22 0x2ae1fe89408113 0xee624c80911b6a)) (q (w 0x148e2ba8c510c81 0x842100c2010049 0xb2c0ca8d091d16 0x1242cb458d858a) (w 0x3a5c16445ad8abe 0x1c460bb8a2a8c2f 0x92077c0ef0049 0x89401242218442))) (q (q (w 0x3ee07d8024844b 0x923c9c8490049 0xa1401242238446 0x89e1138024850b) (w 0x232114c2290049 0x82c049408d8416 0x21604280248127 0x9203fc07f0049)) (q (w 0x86c01240838106 0x22e04580248437 0x9211fc23f0049 0x8ec01240f581ea) (w 0x7f60fe80248477 0x920ffc1ff0049 0x3dc01242818502 0x3f607e802481ef))))))))) (q (q (q (q (q (q (q (q (w 0x90a080c1010049 0x82c08442438416 0x87e10f80248213 0x9214ac2950049) (w 0x21dc01242938526 0x21264ac80248fcf 0x9243bc8c70049 0x26b4012489192ee)) (q (w 0x231e48480249143 0x92478ca450049 0x280c0124909943a 0x2586594802492b3) (w 0x92366c6cd0049 0x2c9401249699696 0x2616539802492ef 0x924a7c94f0049))) (q (q (w 0x2b9c012467f8cfe 0x266e5688024931f 0x92283c5070049 0x2bf4012486590ca) (w 0x26c65828024935b 0x924decb9f0049 0x258c012427b84f6 0xa46148802492c7)) (q (w 0x92455c8ab0049 0x27a401249c798ae 0x27465c58024939f 0x924e9cc850049) (w 0x41401249d596b2 0x27765c48024820b 0x34024efcd410049 0x287c01249e38416)))) (q (q (q (w 0xaee15d802493d3 0x924f6cde70049 0x82c6d249ef9ba2 0x326064802493e3) (w 0x924facea30049 0x3aa401249f99cc2 0x1c96392802493ff 0x3cba501cebb0049)) (q (w 0x82c0c14a058416 0x262e105898a8307 0x9214cc20b0531 0x372c0124a0b9a6a) (w 0x18561058614942b 0x9250ecf790049 0x2b5c0124a1f9eee 0xc1e18380249443))) (q (q (w 0x92451c8a30049 0x18340124a299a9e 0x18e631c80248c1b 0x21f21a5c34b0049) (w 0x19d4012487d8416 0x160610585808ceb 0x9250bca170049 0x248401240238046)) (q (w 0xeee10583ba9243 0x92475c8eb0049 0x257401242f385e6 0xc36105830c92bb) (w 0x3a523d5c7ab0049 0x98c0124a338416 0x235e46b802484c7 0x92105c20b07c1))))) (q (q (q (q (w 0x6c012405380a6 0xc2c46f87e08037 0x7c00e896e804b 0x139e26284e687c3) (w 0x314c262850d13e2 0x27c63ce881a91bf 0x13aa51cce310419 0xe7629e85ab073a)) (q (w 0x28ee30c8531059d 0x17c4324841d0c89 0x29fc2eb8acc883b 0xba251ec343093e) (w 0x28642c142e987d6 0x286622a8b6687d7 0x301c17489bb08cd 0x2eba233c499097a))) (q (q (w 0x1f4a520c4510826 0x17cc5ad45b58b6a 0x291619e84468fa7 0x156209845300a9) (w 0xbb4523c4130c21 0x6040a94a4d8026 0x11545ab4a5182ba 0xf3417a4a558826)) (q (w 0x1d0c37886571982 0x104c45f85fb14aa 0xf365238a4d08aa 0x111c00986350029) (w 0x17245ab808d089a 0x18d6523841308aa 0x79c26f852d0895 0x124c23741e788aa)))) (q (q (q (w 0xbd42268f910712 0x420f3c1e70b92 0xcfc22a844d141a 0x2d5c21881e70a5b) (w 0x79e523841308aa 0x54249863518bd 0x11540068507089a 0x14b20f3c1e7148e)) (q (w 0x30341e6874d148e 0x10cc0f3808108aa 0x1f520f3c41308aa 0x5cc0b743cd800e) (w 0x182424e863e82df 0x30ec66045078be6 0x14b60f38d471a56 0x175409fc13f06c9))) (q (q (w 0x137c786463583f2 0x104c2288cc10782 0x4846f582f8941b 0x137c44b844b137e) (w 0x48622687490bf6 0x3302523c0230d3d 0x79c1304a4d85fa 0xa6430f87d684c3)) (q (w 0x18c4d984b3017a 0x1041028701046e 0x2e9477e83a305ee 0x4642be8cc1063e) (w 0x112c1b187ad04c2 0x79c3e385f70e92 0x114421f8493112e 0x2572130c4990826)))))) (q (q (q (q (q (w 0x104c228826106c6 0x2f02130c5f71332 0xaf412e87d71bf6 0x131435781bf046e) (w 0x144c24c85f70e92 0x6fe09489970f5a 0x1b7449985b11391 0x1784012866d1432)) (q (w 0x125c24988970716 0x6fc3e782610f92 0x225c1fe85130b12 0x1eb20dfc4970926) (w 0x288212ec29d1416 0x1f5c6fd895b03b2 0x225c28981bf0e92 0xb5a0dfc4970926))) (q (q (w 0x2fbc6a843a38876 0x24cc4e484cf0822 0x115445c443f8f9e 0x124c44b833d0a2a) (w 0x70c21f44b3892e 0x3e4488443f8f9e 0x10fc262850f0372 0x9743d689970966)) (q (w 0x4a43a4829d0556 0x1f5c2f585e115e2 0x124c44b81bf0faa 0x120c24c87d9092e) (w 0x3ad212ec2610f92 0x12cc68887cf1266 0x157c2ae87ad0bc2 0xe4c2dd85ff0aaa)))) (q (q (q (w 0x1f54578825d0c52 0x120c13087c9037e 0x6fe24c87d90bd6 0xff410e845516d1) (w 0x125c24988970ef6 0x175c27e425d837e 0x115444181210bb6 0x97410e85f7067a)) (q (w 0x125c0df877b0f5a 0x2db40dc41218932 0x143c6888cd91926 0x162c4af41b98232) (w 0x14c431a8375046e 0x272426787d70b7a 0x17ac2f085f70386 0x27b41a889330f9e))) (q (q (w 0x1d2473e81190372 0x9843e486210242 0x328c73e41b98faa 0x17dc227840f1392) (w 0x1f240dc834306a2 0x111a0dcc12104c2 0x6e43e3833d08aa 0x115450741b98242)) (q (w 0x1f643e381bf867a 0x10fe022825d8372 0x12ce2628a571d8d 0x1f5a27ec3d30df9) (w 0x1d242598d7d0eae 0x104461284fc8967 0x12cc3e789c906ea 0x1f241a881210bee))))) (q (q (q (q (w 0x13dc04e437584c2 0x272420787d7089e 0x1dec4cb83750a1e 0x1f6412e8351087e) (w 0x9843e485f70372 0x732090c7d50242 0x17ac6fa41cd8932 0xdd62f5805684bb)) (q (w 0x23e2146c64f0519 0x145c271443f8bd2 0x2042259c3130a7a 0xafc4f88277125a) (w 0x13dc16487ca89ef 0x171465f8357113a 0x1adc3ef84d3072e 0x66433386a50ce6))) (q (q (w 0x34dc0fd8a9b1a66 0x33e42e185e3041a 0x14dc3c1892301c6 0x34dc00f86730dc6) (w 0x170c2698397041a 0x1f7c2f180e319f2 0x194c59641998f06 0x1aac37144f783de)) (q (w 0x13aa27ec53704ee 0xbaa29ec51b01ee 0x206a0eec65303ba 0x168a2bec2650c3e) (w 0x15aa2d1c9870342 0xd34408456b98fe 0x199e547828a8c6b 0x206a352ceb71035)))) (q (q (q (w 0x1a94355c759149e 0x272c09781988d4b 0x31c36686a51026 0xacc2aa856d102a) (w 0x206a0ccc7830bea 0x17d415981991792 0x15d46bb881a8333 0x2064329819902ba)) (q (w 0x11aa0ccc7b50f96 0x13dc355857514a6 0x1ed415985f50332 0x66640c87cb0ca6) (w 0x2321f7c3ef0de9 0x10e42eb84171d9e 0x10e628b83170862 0x12cc235cc430021))) (q (q (w 0x31342eb841505f2 0xc5c29584310f7a 0x10c221cc4390a2e 0xc1c29584f785f2) (w 0xdca352c3170872 0x2192235c46b07f2 0x1a92355c9f90bae 0x10e4355831708d6)) (q (w 0x10545fe44398a2e 0x114c12b44398872 0x138a12bc4070872 0x14ec6bf853d1eca) (w 0x95c40d8517062e 0x1ea212bc43908a6 0x22d220ac417082a 0x155464f446b8b96))))))) (q (q (q (q (q (q (w 0x1a967d1836c8a7b 0x1aae21c84531035 0x145c18b84e30a76 0x114c7b1881a8d5f) (w 0x1abc26b80db0872 0x1abc6bf881a8d5f 0x10e621c8453062e 0x105417c833b06d9)) (q (w 0x1d1c25989f9082e 0x145c12b852b199a 0x3ab212bc439062e 0x14ec6bf84e3043e) (w 0x95c21c8517062e 0x2334320421f8d56 0xcee2bb85a484af 0x3344e880830e85))) (q (q (w 0x18dc7044417843e 0x2a6c10944398c06 0x17ec3bc412d825a 0x12ce22884130892) (w 0x269c37581710d45 0x25f4690877b11f6 0x120c2c4803d0082 0x107c3c885eb0966)) (q (w 0x14ae0f3877f08a2 0x1c744ec88c30371 0x1e241a489dd078a 0x1de465c832f129a) (w 0x14ac3c684510e7a 0x120c25941b98bd6 0x107c3c841b98372 0x114420984330372)))) (q (q (q (w 0x12ce3288c188373 0x1e120dcc1b90f05 0x1e42295c1b917b6 0x16454b4637869a) (w 0x17cc03c878d1796 0x6e43c2877f0826 0x2ca03cc7830f1e 0x1dea351c28f0176)) (q (w 0x10437d86a3069a 0x1e3c0dc87850efe 0x18da355c0790f22 0x6e43c2863780f2) (w 0x1e429587908d5f 0x47463b452b8efe 0x18a43bc83c5053a 0x17542fe848d019e))) (q (q (w 0x329410a8c23174a 0x14ac3c68f4d0886 0x1aac357877b051e 0x1cf403c87910bd6) (w 0x1e3c3c181b90f0a 0x33e428866c80f3 0xf479d8add0ecd 0x1c743bf82ef023b)) (q (w 0x1e60dc878500f2 0x1e1403c86370ef5 0xd343c240798372 0x1e648c80788373) (w 0x12d2036c1b300d9 0x3c6447d43c585d2 0x26dc199452b817a 0xeac1ef83dd0c6f))))) (q (q (q (q (w 0x1c721d5c5570b26 0x18743d3828f125a 0x93c3c283ab0a62 0x26bc4a685fd0b7a) (w 0xeae2f780790f02 0x7142ca81790585 0xeac71f877a8587 0x84414a43ab8f1e)) (q (w 0x189438c85bf04ca 0x1abe09b8c748d57 0x1e343c7834d0f0a 0x93c3c746b78756) (w 0x1adc371c77b0dbb 0x3d344498aaa8dd7 0x1dec3c6878f0a76 0x1bac3c280790f02))) (q (q (w 0x1e3a1d5c3ab0d6e 0xeac3c886b798f2 0x90c4b1899a8dd7 0x8145e888af09ae) (w 0x1524177879111c6 0x19b226bc41b0ef2 0x135c36546f58032 0x1614207842889af)) (q (w 0x36d4023849f003e 0x178439e833f18c6 0x1dfc2f980790f02 0x163414a45858cfa) (w 0x1bd426b458d84ca 0x3a742c2858d1686 0xf543c78aa50d8a 0x12ac37d877f08e2)))) (q (q (q (w 0x24fc5e58a910952 0x1c74375878d0f06 0x1e43c085e10cd2 0xeac177877b0f22) (w 0x1264399467d8946 0x1e0c375c64d0be6 0x1e1437ac78f0e7a 0xeac3c8867d0e33)) (q (w 0x56413688788757 0xa961528ae28cfb 0xbc3bd89a70cfa 0x1de43c480230f1e) (w 0x1dfc3c686f50f22 0x1e843c2467d8756 0x1e043bf867d0e8f 0x694510467d80f2))) (q (q (w 0x195c4ad87410776 0x1d1c262850b1ec2 0x2f846d1802d064e 0x1e043bf873d0a76) (w 0xeac3c4867d00f2 0xac3bc43278f1e 0x236a015c50d0f06 0x36d40b584190136)) (q (w 0x2d0c60986330a92 0x385c262890f0cc6 0xb5c0d5873d0506 0x143401587831102) (w 0xae19383ab0f12 0x16c2cd8e7f1b69 0x1c7470b82830056 0x1e0439e87850cd2)))))) (q (q (q (q (q (w 0x220416b81ab00f2 0xc9c286890f0f06 0xae1d58789098a 0x1b2c5c8831305d9) (w 0xba43bb8a2306d2 0x1cf44dd845500ba 0xcf42fb850d098a 0x174015878e80bb)) (q (w 0xeac3c483270f06 0x17dc2418c2c8057 0x29fc5fd4313867a 0x1434262890f1b6a) (w 0xac189805d0f0a 0xe2c687405d8f1e 0xf7c2c98cc30a62 0x1fac24284890f1a))) (q (q (w 0x1dfc01584c905de 0x1234015431380f2 0x2d0c30a88c6864f 0x1e341ef85930a62) (w 0x1e442b6857b0e66 0x1cf42aa8313064e 0x17dc262802b0906 0x1e3c251805d0efe)) (q (w 0x152430a8b428627 0x69c7c4816b0046 0x31e4399860b083a 0x120c39e879105de) (w 0x13142808d150056 0x128c3c78313091a 0x36d2189c5f70056 0x15242a3816b123e)))) (q (q (q (w 0xda62fb84c50e7a 0x1e3a1d5c3d30b25 0xd0c3bc875306d2 0xeee2fb84c509fe) (w 0x1e341ac83e318b5 0x48c458819f0352 0xcbc2808d150efe 0x25bc011412389fe)) (q (w 0x36c0168ebd0246 0x138c27282fd10ce 0x1e0402e85e10776 0x17dc26284ff00f2) (w 0x48e0c18c74805b 0x139417e80db12dd 0x64678418389c6 0x164c51983ad07b6))) (q (q (w 0x11940c185310a8e 0x1e042f0877f0f1e 0x1e3c091878d00f2 0x1e1402e84c50056) (w 0xb601685550626 0x1de2091c24f0ef5 0x111a016c02d0046 0x1bd43c2845b00b2)) (q (w 0x1dfc015848300f2 0xda202cc79100ba 0x1a1430e866b0322 0x1e3c132826d04ce) (w 0x175400c821101da 0xf5c11986cb03f2 0x13241a4834309f6 0x1e43c085e10bee))))) (q (q (q (q (w 0x12444cf419f8046 0x109c14e82ff1ed2 0x176c20782310852 0x128c2fb819f089e) (w 0x8c241805908ca 0x1dfc01685e10056 0x90c03c878100ba 0x1e12016c77b0046)) (q (w 0xac016805d891a 0x230c02e402d80b2 0x1de402c802b005a 0x16635c8334805b) (w 0x121424484e11985 0x155c03c878107be 0x196c4f0405d8f12 0x1bec4d3819f8ef6))) (q (q (w 0x5cc2cb83cf07c6 0x10aa0b9c55702f2 0x1a7461c8c9905fe 0x1e04241878f02e6) (w 0x3dac0cf417380f2 0xf6c1f188990df6 0x5cc2c9878f079e 0x123c3c285570906)) (q (w 0x1e24264802b00ba 0x1760158491005a 0x5ce154852f0f11 0x67e2d68cbf0b69) (w 0x1e242ab85ef07be 0x155c2f7819e8353 0x2a8c6fe86e2833f 0x6a43c2814f07b6)))) (q (q (q (w 0x5cc02e8491091e 0x67c264802b005a 0xb43c4817300ba 0x5ce1fd82c480bb) (w 0x93c13289a70ef5 0x1e34193878518ea 0x36e202ec78f00ba 0x189c34985bb0d72)) (q (w 0x16d20d4c5ef168e 0x93e2f780490326 0x37f217fc6571815 0xb0c0d4819f1d12) (w 0x1e340918557054e 0x123c248878505fe 0x120c264878f091a 0x1dfc01687890056))) (q (q (w 0x14f4313402d80ba 0x3d8442b405d8592 0x10642eb836f06e6 0xe9c42b41238636) (w 0x28bc16442c386c2 0xf3c7a78f190b2e 0x21f41a543138f1a 0xcdc42b878f0a8e)) (q (w 0x145c189831b0bae 0x174c20c873d0246 0x1e442f982ef0ef6 0x111c0158483005a) (w 0xbe2091c02b0906 0x1cf420d81231116 0x120c430802b0906 0x48e01687910056)))))))) (q (q (q (q (q (q (w 0x1c7426684791339 0x227a189c0790f02 0x1e04256847108ee 0x48c22a878500f2) (w 0x2f1a193c0190056 0xd2e03c87811522 0xd2c3c6889b0f1d 0x1e042f087910906)) (q (w 0x12941d6831b00f2 0x11543c2802d064e 0x1e32193c02b0246 0x135a1a5c3dd0d6e) (w 0x18740aa85470b0a 0x31e4301858d0f1a 0x12b423b8ac30f1e 0x178418983510f22))) (q (q (w 0xbbc3bd80790f02 0xac1938487005a 0xc9e09184550f0a 0xd2c1b0c5e1178d) (w 0x1e440158327094a 0x1e0401684550f0a 0x1e12193c12300f2 0xac09184550916)) (q (w 0x1e43c082e7064e 0x1e0c01687910e32 0x17ec20d844e8057 0x10ac1c68bc6805b) (w 0x16f439d85b68247 0x2dc31342e78aae 0x22f42918282864f 0x36d41a5c3f90a82)))) (q (q (q (w 0x1b942b48db886d3 0x180c1b4438d8d72 0x17cc39e80910c96 0x15d46eb816a86d3) (w 0x127428388db0136 0x1e3c32583690832 0x1dec39e834d0f22 0x4dc45e409b91ee)) (q (w 0x125c3c883699b6a 0xbfc32b84930932 0x26c3c288f70ef6 0x19343c7409b8f1e) (w 0xe9e24c8455096a 0xe9c174858f0f1d 0xeee04d8455074f 0x38d21fcc3331941))) (q (q (w 0xa541628a391a12 0x65476543fb84ca 0x1a6220ec2c50596 0x19e42558593076e) (w 0x3d74238804700e6 0x1ce54885e51342 0xfec0aa861d0a62 0x1e041a887870c06)) (q (w 0xeec3c2802b00f2 0x1e3431082ef0ef6 0x4ea177c78f0136 0x13a209dc5ef0aae) (w 0x18941c983d50c02 0x2a4456f85eb0956 0xac3c385e50472 0x1e4424680790f02))))) (q (q (q (q (w 0xede04d878d05de 0x1ca1ddc2ef17f5 0xfee49f84ab0b16 0xac3c383b70776) (w 0x1e0404d878d06a2 0xfec3c643b780f2 0xac3c383510136 0xbbc5fd80790f02)) (q (w 0x17ac1db85bb121a 0x1e3a1dbc2ef0f22 0x1e1405f83f70cb6 0xf3c30b43bb876e) (w 0x120c6b584b71e32 0x17fc70743f78a56 0xe4c2d9884d0aba 0xeec3bd83f7054e))) (q (q (w 0x1e441db878508aa 0x179404d878d05de 0x1e43c0802b0f0e 0x2134145409b814a) (w 0x1e1c03c8781054e 0xbbe04d877f0056 0x133c1dbc5c10515 0xbba1fbc5e50777)) (q (w 0x1d6c2f28b5d08be 0x1e0401587870136 0x6ec47d43fb80f2 0x162232c3f71aa2) (w 0x14cc2c580598d32 0x35841508a4307ee 0x1e43c084650c02 0xa862f5802b0f0e)))) (q (q (q (w 0xfec15082e105dd 0x1e1c04d877f0eb6 0xfda150c0790056 0x1dfc03c87810eb6) (w 0xbbe04d802b0f0e 0x7410784891295 0xac3c380790f02 0x1e1c3ad85e5115a)) (q (w 0x1e43c0877f0056 0x17941db84d2841f 0x1dfc01587870eb6 0xede03c87810136) (w 0x132c00e842d1765 0x1e943c2820f076e 0x1dec17785310f1e 0x1e043ad85e50542))) (q (q (w 0x1e1c04d877f00f2 0xa5430e420f8056 0xbbe5ce894a8543 0x27448a8e290c3d) (w 0x9417743b78c9a 0x180c15083b70f0a 0x179439e85310f1e 0x1dfc03c87810eb6)) (q (w 0x1e4401587870136 0x70c267420f841e 0x179410783ba85df 0x1dfc03c875b0f02) (w 0x83e01587870136 0x1cf45a08e790ef1 0xeee3c7820f0f1a 0x17f42dd8bc50c39)))))) (q (q (q (q (q (w 0xfee0bc84d487ef 0x5f434a86d9058d 0x99456a847707ee 0xcd2163c42b0bca) (w 0x133c35c85bb00de 0x17945778699059e 0x24ec3c0446588ee 0xfdc0be44cb80f2)) (q (w 0x179456a842b08ca 0x5f4037805887ef 0x2842dd847700b3 0x2b542f582cf099e) (w 0x5dc1fb406f8bca 0x2ccc2dd80588143 0x28426988cf107e 0xb1c265829500de))) (q (q (w 0x1d6c2f285eb15aa 0x1dfc107802b0f0e 0x1e443c780790f02 0x254202cc09b0776) (w 0x1e043bf806f8bca 0x1e1c03c809b0eb6 0xa5430f40a18056 0x195c26c43bb8cae)) (q (w 0x1d6c3c080a10f1e 0x1e34015878700f2 0x26c02c8785041e 0x7dc1b440598f06) (w 0x1e0c22a844d0f1e 0xee204dc8f70ef6 0x26c3c8878f03ee 0x1ba04dc78308aa)))) (q (q (q (w 0x1b743bd80a19c46 0x179404d877f0eb6 0x1e43c0802b0f0e 0x19a204dc0590e3a) (w 0x1c7403c87810626 0x26c3c2820f80b2 0x16247a6878e8137 0x195c3c743138136)) (q (w 0x6e618981b90136 0x6e43c8864b0f1d 0xecc49c409b8136 0x34345d185030aae) (w 0xac3c384c31c7e 0x6e62f5809b0f1a 0x6e420788830f11 0xac3c385e5084e))) (q (q (w 0x11541a880790f02 0xc4e3c1820f0f0a 0xda6326858f0789 0x115418983a70f21) (w 0x26c3c1820f0f0a 0x115424c83688627 0x6e4522878886d3 0xda43c8845506a2)) (q (w 0x26c10787850f1e 0x38cc1c941b98f06 0x56415282a702e6 0xda43c881b90906) (w 0xc4c23a847d0f1e 0x16438e80790f02 0x1e1404d878d0f06 0x1d6c050409b841e))))) (q (q (q (w 0x1e1c2f2809b0efe 0x1c7403c87810056 0x2234253409b80b2 0x1c7404d877b0f1e) (w 0x1e04015878700b2 0x279455b402b80f2 0x16622a81f7013e 0x3ce203cc547102d)) (q (w 0x26e3e2861b16d6 0x180c74289e30c35 0x15fc2bc8e848143 0x6e65dd85f5119a) (w 0x83e01d86710599 0xa962ab85b51485 0xaa166c4551ad5 0x101c670431393de))) (q (w 0x23a439b43a78a22 0xee61a688468767 0x1eca1e2c7a10ff9 0x38b428243f79312) (w 0x304439544658a02 0x21ac2f18759051e 0x8eb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4279914870218403708932),(1,3219460),(3,131954348261448),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,1026943871617892404),(17,127008962437172),(18,522473087816867845),(20,139649050722388),(21,1376296),(22,999917328065290387),(23,139103321989303),(24,13825794191),(25,42374010715946587046437488984683856004),(26,1013416031312281672),(27,106115288719412),(36,572024230804594735),(40,1139537164662710374),(41,968380035039019060),(42,1148536116775346377),(43,572024230805119023),(44,633902076238726159125127102590),(45,1085494519158989007),(46,4888645092303967226868426057719870),(47,1013419880274649160),(48,131956496408688),(49,7674773364157073948806),(50,1148555908790026455),(52,8818336388738245034118),(53,9408924972110761762992),(54,936828446616682545),(55,3726625148994394161192),(57,279807093602304735902179852304),(58,609134811717862121814629720211),(60,9335133495515099644110),(61,140204713017532),(63,86321663205428),(65,117107988783156),(66,86321663090740),(68,117108525670452),(69,117107988668468),(70,702643465285042229),(72,1148557009375387855),(73,954845044417790005),(74,1071984270166769830),(76,633902378027459205012183679138),(77,77380587534777040806412476),(78,1148557009174143191),(79,9445746393866841956512),(80,42540468506038256780661740131998466101),(83,414375701106630682),(84,3689763192640899457053),(85,9335137992517187469517),(87,14352030798594919841836),(89,7859159740101682143365),(98,9372085506265330876488),(99,15436791927),(100,9335097462319832473652),(101,954875284611965093),(102,1031442526463664276),(103,218259836706869),(104,1148557009375518910),(108,17114833059),(114,454917444138770437),(117,2693458846134158270468),(118,722992045481072482645258338308),(119,95119098552372),(122,92919806599220),(123,125905424130100),(125,828757449729155124),(126,125905692565556),(128,125905155432500),(129,633893310235221335506758541396),(130,1153060607123234868),(131,56629546983471),(132,1026915284114505781),(135,161631296618535),(136,10847144908894574551076),(142,69825498521629),(144,72544072586067930839965760),(145,522468140014772302),(146,1035923583082487942),(147,1035927981531652230),(150,35062649036818402492342276),(154,69826908004417),(155,12684615745),(157,38387564200849778854764616),(158,77380586962747860722294825),(159,1139548160516333618),(160,633901773527669405504108732564),(168,1013428127954157751),(169,62871743471248287080743046),(170,9335178463332792803345),(172,69825297129531),(173,2361457992901016780828),(176,1966243),(179,9408668240540165546146),(181,102266259734690),(183,522473088689250349),(185,4362584109),(189,869295340913229876),(190,38387896309796549073379396),(193,71335183677961889806721077),(194,17047404663),(198,9408924972109620846761),(204,140202094755904),(206,531481385576685615),(207,572019281995890735),(208,105016045478050),(209,72846340790326953747202212),(212,314470019238906591668364230700),(214,139103590449315),(216,16040190086),(219,138551418142772),(220,633902378470248612377576964258),(223,1148544913673740489),(225,522473088756654133),(229,6510215247),(230,77380661308242536896782496),(233,1040453574143418569),(235,60147491025595662605033500),(237,633883637574137173534135525521),(238,77077913200375332196516015),(243,123709488275657),(245,1085469776657268881),(250,860288146155643045),(251,9445872500154771898583),(254,12282388532),(255,12550823988),(256,12013690932),(259,9076816011044274528403),(260,631425893818038048723517841570),(261,8412616117599836217397),(262,4026966052),(263,69823350874153),(266,1153060609002873020),(267,7315398701),(268,140200686117036),(269,103916265185332),(270,109964048203817),(271,132506520821961),(272,846777896962129972),(273,846777896961998900),(274,828760198978109492),(275,846774597487591476),(276,846777896022474804),(277,139103590490275),(278,104465954168998),(282,116011228913830),(284,4280153592338427166765),(285,101717107875892),(287,106115288604724),(289,105565532782645),(295,572017632728195119),(296,1837530776884428879),(297,2089123),(298,77380144830927622167339181),(299,633902378359595186575514108066),(302,572024230469156911),(303,77380144655278989489971345),(304,8523409190181766955072),(305,1139543209829392436),(314,1044953874296258641),(317,77077913200372031916605492),(318,869298643609600157),(320,139100906020916),(321,1139514621251829917),(322,106115557072948),(323,106115556941876),(324,46733606740021),(325,55531042127945),(326,9408978994412817670317),(328,8449437548707335872564),(329,139100905906228),(330,139100905775156),(332,7084410015748688412725),(333,9371846762701945110557),(336,1139548160517185588),(338,572019281995743270),(342,1035951622306848870),(343,1148524020670759074),(349,77380661434346623454306356),(353,4787225612414491381541579087167628),(355,42039411524905331163704892862692360253),(358,8302034750497564631185),(359,486445391383535689),(361,4706076166052303528145285402607748),(362,4888645092304779248445423617441966),(363,1071983720276877513),(364,1044958823038181577),(365,959372835784204340),(366,77077913330993465621053602),(367,132506654941347),(368,52232104517700),(369,1013427027905683604),(370,77078356138423477337596066),(371,74356907868083283227893843),(372,1080987620258488521),(374,68010010372119423368839315),(375,4280131069391414001717),(377,633901773564405265465680855092),(378,887298196832829572),(379,896305396087570564),(380,950348591616016516),(381,124804368744580),(383,9335137992517187461321),(384,8560329707622524969126),(386,405370700942614597),(387,972894630654926900),(390,8412616117598292688949),(393,1031427681042202664),(394,8302003219252859297927),(401,1031442526463230085),(402,4686004479958308077606),(403,572024230805094495),(404,1026932878649892996),(405,1026937276696404100),(406,1026937276964839556),(410,12027736547206319644740),(412,8560329705974398378119),(413,72846488539933675336630447),(419,9335160511064878801074),(421,42540468506039465927891830389152694429),(422,8523620417),(423,323987033116837066767744060425900089639057),(429,1139548160853401788),(432,50583239770188),(433,1040450275608510599),(434,4026966066),(435,77078356133924276428005582),(436,9408979020254092648649),(442,69827176570927),(443,224306412503116),(445,923326993851793540),(446,77077913330981370321977396),(447,77077913371520365246292130),(448,932334193106534532),(449,4686004481606971686959),(450,77078319244940828349309135),(451,986377388634980484),(452,119860593524899),(454,7951016561188798935245311600820270),(455,3431499767861364768796),(457,69826371108926),(460,3557171245),(462,77380144830940816575168676),(465,76775645023141755612676297),(466,131957302001805),(467,72846562322402519974977681),(469,508967238280798281),(472,53332622827535),(473,1135023664799686749),(474,572010485298831389),(475,77078356115907128467931293),(476,139654888955969),(477,9335137998564702265396),(479,932341890627543180),(480,1108004270019068111),(482,138551887667285),(484,140204713058509),(485,9408924968812025192593),(486,131948912115776),(491,968375087236694163),(496,63777379098629),(500,139104395731117),(501,609139043696163581410359566514),(503,7969925795479465107591),(505,557140121105158536195325837472),(507,954863187030450269),(508,807225766015705140516948082728),(509,522473086676082733),(511,8302034751047588880529),(514,135805122830438),(518,454914145603985449),(522,117112150016204),(523,8449577176790337634356),(526,55529699770421),(527,140202833797333),(530,1139537164663005286),(533,6174711876),(534,2400329),(535,378344154973380612),(538,70126147164364328548991125),(540,9408979010905961848994),(541,76775645059170552631640265),(543,50583239622709),(545,1139543209829318818),(547,122060287959238),(550,123709488226505),(561,35667591764660558150385714),(562,5172623585556725316543522345894022),(563,77380661308242536896733344),(565,1148548762098712766),(566,9408979023552627589282),(570,9408979005958292676649),(589,1148541615004631244),(599,35737349488681),(600,9408852905719624179910),(601,1148550411231813822),(604,5131999341297973902823682334802054),(607,9445746393866909065376),(611,15436906723),(620,9445872431976057176117),(621,1031441426146369683),(623,1108009218089877719),(624,53332018831433),(627,1040457421494190213),(634,279807697290302658488111005712),(635,65289853454959972908580996),(636,9076870067981147463751),(638,277331514832703043341415448604),(641,572019281996062790),(643,1153061708313092311),(644,127558852305022),(655,9335065917325862551684),(658,4280027473954996781060),(659,594283158466672309414565298359),(660,12685041717),(662,9335137992516717682876),(679,1080994217999302828),(680,1148557007093506231),(681,8892339564756990173340),(685,59380406329349),(693,9371954913419197161557),(697,40878264097695862766169724586585301020),(702,140753327800381),(704,85771907293237),(705,1080995317645164718),(707,1144045712428351662),(711,1148557008301678808),(712,1148541614467752146),(718,7969952817074611994737),(721,42540468506038256817591281268511187106),(728,13429734144349726933060),(729,69827176415294),(730,67627347927078),(732,77077913376038260135559344),(755,633902377990565717412976763025),(774,8449478085502699847732),(775,68916594038346598693904425),(776,1013427028241260745),(777,1148541614736023735),(779,4685981953712290537520),(785,8523265057949247488175),(789,9335115446478148223133),(790,77380661402831324217827543),(791,9482775003198496850098),(792,631419243840446821342454792354),(794,123159664648257),(795,314470925933356874332639920199),(796,9076662876560906420276),(797,9445818459157327061168),(798,4868350298464477935338960794452081),(802,1153061708313116862),(803,1135032463845400645),(815,77682855937216437751881885),(816,76472860093845647872565441),(819,3726625151743710273540),(820,53332622876701),(821,213858904293420),(822,3252228),(823,77077913376038258994585776),(824,3317764),(825,3350532),(826,1080950232232017972),(827,39585103085572),(829,3252489),(831,968391031027638324),(833,3318043),(836,3350821),(838,3252519),(840,3350823),(841,216057927548972),(843,217707194990636),(844,216060075294796),(845,222105241501740),(846,224854020571180),(847,125350835552297),(849,9335011874131072393349),(850,4990047229548098434626918186107015),(853,626468992294609343396711350366),(854,76473450452703651844030626),(855,9335137994716411322433),(856,628938526951468657993585328144),(857,8043753310768690528389),(858,3318085),(861,3252551),(862,3318087),(864,574474001996506921287833665669),(865,222657145061452),(866,217709342736460),(867,56631627399206),(868,9408924972111030313161),(870,1107991623957405748),(871,76170886965421564151513184),(875,1026900988382969956),(877,900800198816596040),(879,3285357),(880,6789226047683496304734),(884,954843394345042004),(885,1148557008301645986),(887,864771401797632064),(888,138548264091780),(889,1143994578694602878),(891,1144046262788145343),(892,657604719426961424),(894,49483258363977),(897,1040435979876753580),(904,4685981958108189401125),(909,118211795820692),(911,3800484174635657953284),(914,77078356138425126470737972),(921,9445881522749001416866),(927,1153060609002537133),(928,76473450493253093336817872),(929,131951194325124),(933,117657543164036),(934,100065357119620),(935,77380661380308926490812592),(943,8302034751047790207121),(944,29319882598398821862572060),(945,1153060599606190121),(946,463926292661289037),(948,1035908187637710950),(949,5192928283521803777459652908531928),(950,72544072545535535401287812),(951,55531914305541),(953,9408979023553701331106),(958,1008886589873487968),(965,1139548160516431934),(969,1107989974287310900),(970,76473450452716846520475810),(971,77077581330132536032485542),(972,869298643609600052),(973,633901773896662836518005932073),(974,139103322161345),(975,9408979020803110060134),(976,6510256201),(977,77077913371531360362569890),(979,139101174472756),(981,1135024214086041652),(983,572019281996062758),(1001,1148539965200310470),(1005,539804728798110070749487308935),(1006,6644211748),(1007,59380406329385),(1008,55528894382085),(1009,454900949786730537),(1010,8301994210401719582854),(1011,1148557008301301812),(1012,4279914870218403708969),(1014,8560329705973257527465),(1020,569519521387309359252769267859),(1028,631424986791600399434116333730),(1035,131956026753228),(1041,139648916004924),(1046,454910296507981865),(1050,508950742452011053),(1054,4280099542545560346697),(1055,454914145604149284),(1056,436895897461628957),(1060,846777897297674292),(1061,8855337954478413062225),(1063,74357239914028594649202823),(1064,55530236583941),(1065,9076874549041927962799),(1066,8781695141205239062694),(1067,8043748802220925706402),(1068,140754603188397),(1069,1153061708313116883),(1070,9445872513900076630220),(1071,140754603188460),(1073,7969952822025367298181),(1076,531485236082286662),(1078,1148557009375502561),(1079,33854018585810625662386222),(1080,2990429),(1081,140754603188412),(1082,140204712665140),(1083,9334881264244320411700),(1085,9335137996365948010692),(1087,8338793068525097844776),(1088,1040457422434017446),(1089,1040450275608510665),(1090,53332018757661),(1091,1085494519158907081),(1092,1153061709319864508),(1094,55531847458845),(1095,140204712927420),(1096,140200686051380),(1098,12818325552),(1099,981897982156210240),(1100,3320765255823988736044),(1104,9445872477611964604468),(1105,959370087072161844),(1106,846777896961876020),(1107,7933005284632488460420),(1108,1107986675685277759),(1109,1153060609606557748),(1110,4280099535396788412452),(1111,1148522370933645490),(1113,1148550411634614491),(1115,138003206561990),(1117,77380661380303427321823394),(1118,1153060609002676412),(1119,7969961829224622252167),(1120,9261094287947468816478),(1122,631419243840500862888850063522),(1123,1139514621251829812),(1124,8560329705973458854023),(1125,9445872506201884516550),(1126,1148522920622260386),(1127,522474188402360356),(1128,77078356084376432981581986),(1129,77380587354578072613175364),(1130,314472437570318808775186169892),(1131,1085494519158644788),(1132,77380661375799829842108599),(1134,17114267811),(1135,76473081517822177854128181),(1136,9445746396066402181280),(1137,140200551833772),(1138,1126021967331434643),(1139,67627750170660),(1141,968375087236694068),(1142,118210453332041),(1143,74357830281905343284166728),(1144,633902378470018916152197267508),(1145,62126769537041),(1146,631425288912419899384035377314),(1149,8523358256),(1150,9445881522749001547998),(1151,12684107838),(1152,572019281996005467),(1153,8892402627247341117606),(1154,1040457421426327604),(1155,9408979012007083122736),(1156,1107986675685253172),(1157,1148557009173881015),(1159,9335097462319832735945),(1160,9335097462319832735908),(1161,9335160511064274591891),(1162,1148557008301646014),(1163,8523620432),(1165,486444291267928132),(1166,9408979023552627531938),(1168,609124836751513567388557918260),(1169,454892702644117542),(1170,1080964527896445060),(1171,63778318884932),(1172,522468140014747721),(1173,896281204415586402),(1175,90717494353970),(1176,72846082535910472508784797),(1177,8412616123095850721344),(1178,62128917282889),(1179,9445818464106941382829),(1181,46733808074805),(1182,1148555905367113890),(1183,62128917299217),(1184,9335137992517187469520),(1185,59380540940356),(1186,50583239565348),(1187,9335065929424383320257),(1188,633901471333153050184327233708),(1189,4021845118365525942276),(1190,4686004481607575781446),(1191,1148557009375043636),(1193,1026930678417760325),(1194,8892393620595224207441),(1195,9408668240540568223906),(1196,1022420481855488052),(1197,9335137996365679403184),(1200,100064014368820),(1202,35738356121641),(1203,508960089106333764),(1204,968380035508920372),(1205,1080981019094589574),(1206,900800198816596009),(1208,46733808017444),(1209,53332622827593),(1210,46732801359908),(1211,1139516820879081524),(1212,71333560125763489279221905),(1213,900799097895395409),(1215,5192925804921273141655914646208686),(1216,69825297104947),(1217,131951059927081),(1218,77078356138423475189858356),(1219,9445881522749001547966),(1221,5192923330550728342758139654012981),(1222,77078356133924276428005577),(1223,869298094457782324),(1224,1107989974287310899),(1225,140202431152343),(1226,9224480046622218576019),(1227,1040437078246555688),(1232,55531847516245),(1233,572024230804963393),(1234,900812294249824388),(1235,8523358268),(1236,9445818464106941358256),(1237,127008023158985),(1238,628950011488757315355752054836),(1239,572024230469492830),(1240,1139542110049198132),(1241,139650863194285),(1242,1080973868241920017),(1243,98834371735454046510235724),(1244,77077322904561674620256413),(1245,1040455223679312073),(1246,1026922426577354792),(1247,972895730301067411),(1248,55531042054180),(1249,9408965501208202059959),(1250,13422952489),(1251,1139548159779282996),(1252,8412616123095850827840),(1253,531485236082286630),(1254,9408979023553701355727),(1255,76473265985268412507660340),(1256,968391031362986036),(1257,828762947757178932),(1258,1153060607525888052),(1259,1139543210634780829),(1260,69823350874141),(1261,77380661434359820882264239),(1262,7859209280796557885492),(1263,1112492474402897972),(1266,9445746394416463552672),(1267,1153060609606516845),(1268,76473819184913245789241396),(1269,77380144799408473029337248),(1270,127005875314740),(1271,1031427681043161140),(1272,15101247681),(1273,8523251547150365376687),(1274,1139511871331786804),(1275,1076430138118160478),(1276,8560320698774203703348),(1277,8301940153461960220805),(1278,9408708773487305965734),(1279,9335137994716478775348),(1280,35737148137501),(1281,77078356138428422992183348),(1282,5071211535724414080147698201575477),(1283,77380587521266241387331744),(1284,77380144857962415681773744),(1286,1108011417515778261),(1287,1148541614534877382),(1288,9408979014204631015586),(1289,108312969494662),(1290,77078355904214853150326836),(1291,8449568153646620778548),(1292,8560329705424642769097),(1293,77380661434325732129390767),(1294,1139503625396551732),(1295,1153060609002528820),(1296,9445872508947844579380),(1298,1148541614534877394),(1299,101167352037439),(1300,9408979012556504358964),(1301,572019282331623472),(1302,631424986976067842365536960560),(1304,1080943079768596521),(1306,9076626847213796245567),(1307,9408924972108614082722),(1308,46733271146501),(1309,633901773896424096260000751689),(1310,1148545463832207567),(1311,125908511531209),(1312,8449622215536330580174),(1314,1040453574210543817),(1315,1040432125746511913),(1316,60480052568102),(1317,4362469423),(1318,123709488275525),(1319,1139516821281816738),(1320,71636529585538082500870278),(1324,633902378211998707192077582498),(1325,30226466255621554296102916),(1327,1130533264211607716),(1328,572019281593229374),(1329,9408965508355497582782),(1331,77380661380311127124476073),(1333,69823350833199),(1334,139650191073343),(1335,62126769553425),(1338,63777626210742465494925444),(1339,77380661335251488196714671),(1340,9445818456959444779215),(1343,9408884439714182652111),(1344,454896551270432809),(1345,633883637721715641268445642897),(1347,8855446071661164216384),(1348,968391031363502228),(1351,382851603294158852),(1352,62128917225549),(1354,572022030372397118),(1356,633902378470248625024578281678),(1357,31131795439656287464644612),(1361,4021840617514677665836),(1362,1837530776884428881),(1364,1144030860094988372),(1365,8523620444),(1366,36876591452319023630884923),(1367,314472437570305301825064517668),(1368,508967237811183693),(1370,5192893616968061177324143782051902),(1371,1144034165945630846),(1373,9335178504565552709680),(1374,6510305365),(1375,9408979023552426025150),(1376,69826371133505),(1377,1837521980522930254),(1378,4280131069392286261289),(1380,69826572197929),(1381,62126769537065),(1383,33853243727977340482420752),(1386,522470889196527684),(1388,13423263785),(1389,9445818460806795624557),(1390,69825498669085),(1391,69825498669141),(1392,9445881522747390746814),(1394,463926291520200745),(1396,60480052543558),(1397,2250764014361342476316),(1398,140754468831293),(1399,4132561614353581309996),(1401,69826908004411),(1402,9076798001594171539657),(1403,1108007568553976009),(1409,9408979020803647135934),(1411,119861130412236),(1412,16913072169),(1414,522476937315917860),(1415,59380540940324),(1416,454914145604190212),(1417,981897982156251301),(1418,531481387456012367),(1422,55531511914574),(1424,522476937315917892),(1427,15052998081041377378381),(1431,141299458900032),(1432,4132561616003654074412),(1433,522473088353935396),(1434,4132561616003654074417),(1435,2353036843121386543772753092526116),(1436,141295700803648),(1438,118211795779732),(1440,140204713058492),(1441,9335133494965008072892),(1443,572022031244574779),(1444,77378373745326616365891759),(1447,14362935337),(1448,77380587593332631518183569),(1449,626470504595802700874704461969),(1450,179776191578188),(1451,118761551708293),(1455,1819489987478298665),(1456,77380661380308376600780976),(1457,9224480048822248685746),(1458,67103352950390560176005158),(1460,8892371093803612373193),(1461,1153060606586691772),(1464,139654888955999),(1465,3252265),(1466,1153060608197370044),(1468,1824027674583752780),(1471,53332622778385),(1472,103366442377268),(1475,4280131069392286523469),(1481,9445872513899806859326),(1484,9445746394416664518801),(1485,1153061709319905485),(1486,53331616145476),(1488,4362461201),(1489,531481387657076783),(1490,1067478469435760772),(1491,6510207049),(1492,13466573575556983988228),(1493,4353895526038445301828),(1497,722992045518114597826852093956),(1498,55531511914501),(1501,77380661434355418943291554),(1502,118761551454356),(1503,1139548160853377249),(1504,1153060609606951141),(1505,76473450290564718738555040),(1508,9408979023553499766974),(1509,62128917299273),(1510,609136020532996765652469997702),(1511,4353940564784773193801),(1512,9408979012556504359090),(1513,69825498619933),(1514,62128917159965),(1516,1139548160047677613),(1517,69826572460105),(1521,1108004270019092678),(1522,9445818456959444754633),(1526,140204712665245),(1528,4132561614353581309989),(1535,1031448024021876937),(1536,123709488275604),(1538,77380144848956865694474416),(1540,9445881516150320775343),(1541,9445818456959444771017),(1542,972894630990553221),(1543,4280153587390423343172),(1545,9408884439714182586569),(1546,9445881521099398504670),(1547,8781695141208057897161),(1549,382841706011574301),(1552,1153060608667033757),(1553,1153060609606557853),(1554,508962288800735305),(1556,8892375602351042011334),(1557,9445872513899807908013),(1560,35738288988177),(1561,1080994217999245484),(1562,9335137996365948010660),(1564,4021840609816753848364),(1567,968391031967555785),(1568,118211795853513),(1570,1044962119492493487),(1571,8302034751047589240992),(1572,1031448024021803156),(1573,9445881507353825304784),(1574,118761551274131),(1575,9445872508951535780027),(1578,1139534415481462938),(1584,508967236401635369),(1585,140202431144134),(1586,1049465172316979241),(1587,77380661380308926557970608),(1588,12818325564),(1589,13503584176538181550119),(1590,1107986125593821247),(1591,64986773368766330706116740),(1592,8892375602351109120196),(1594,1139543212245655740),(1595,968378385771675814),(1596,140204713058533),(1597,752166015869927494),(1598,140204713017569),(1599,139652338819167),(1600,98414075805749),(1610,8523251547150365376678),(1613,9408924972660920205478),(1616,10847216996728672141352),(1627,17047142519),(1630,1148541614467727558),(1632,123709488275652),(1634,1080995317645107374),(1635,46733271195701),(1639,6510329933),(1642,3431499767861163425820),(1643,31888924573700),(1645,1135017066924613713),(1646,9224371956382669381779),(1648,8892402627796626940069),(1649,2400260),(1650,450384154677518340),(1651,54978534506533),(1652,261234070108045351),(1653,508967237542551600),(1654,1008926177124515936),(1655,77380587593335931865243849),(1656,49483258363908),(1658,999917878962176183),(1659,999917878961954963),(1660,55528894382121),(1661,17047535735),(1665,8191322731717166416004),(1667,77078245444448234050519202),(1668,4362510381),(1670,572019281996062765),(1673,1148550411634647206),(1675,1108007568553853107),(1676,454910296508039221),(1678,8523368657785120546951),(1679,454899300049428509),(1680,1085491219751510161),(1681,9408979015304142626978),(1682,55529699713069),(1684,11879309377),(1685,123709488275589),(1686,65289927187904618432553070),(1691,522473088689348653),(1692,1842007985816510510),(1693,3800484189480675614761),(1694,12819243073),(1695,436900296850522116),(1699,1139543212715417788),(1700,80273342496881),(1702,2416644),(1704,34156176249234388490338350),(1707,9076667380160534036652),(1709,572024229798355023),(1711,33852616394546051948019728),(1712,572022031244599355),(1713,35737685041193),(1714,572022030170824763),(1715,4169459615997910360105),(1716,31888924573737),(1718,292187098531859828609406042184),(1719,59929893929037),(1721,1148522370866495654),(1722,1139514621787897884),(1724,4280081526497447944268),(1725,1639370194458222636),(1726,9408663734191759081536),(1728,217707664891948),(1729,4280095031798100721668),(1730,1008875592206516276),(1731,631425892858636198657391329308),(1732,9445872508951535845429),(1733,1157564208629153856),(1734,2990084),(1735,1148557008100139191),(1736,9408979013656820613184),(1737,1107989974287311011),(1738,29140078370845),(1743,1157564204669861984),(1744,9408979015306290380975),(1750,138553096519884),(1751,1035947774888738918),(1755,1126035161202991267),(1756,98531808225646263629627464),(1757,1819489987679658030),(1758,1135033561142566982),(1763,77380144848953015792959657),(1769,51132458672198),(1770,1148557007630540963),(1775,141304358772848),(1777,869299743725289634),(1778,9371648620262064889941),(1783,609133602644441503856661151876),(1789,141303419248704),(1791,348491517940618170736226026941536013877432),(1793,722992045481018437799791337476),(1795,628947897750361596845895303334),(1799,35062390949057099511480348),(1800,74357830281905344559308966),(1801,9335137992516784357521),(1802,9335137994716478775460),(1804,58337681405931764137042065),(1806,75868655510490963856244798),(1811,62129655373872),(1813,1148557008704381135),(1818,35738356121604),(1819,9445818456959042035872),(1821,2393579379407687608887615991267372),(1823,572019281996005441),(1824,4026966021),(1825,2361457992901016723484),(1826,2361467001749538906140),(1829,74355690162291986120744989),(1831,12684009508),(1832,1076464776895717551),(1834,574473094822490829555171377284),(1835,77078356138428975969476770),(1836,74355727132368819156926515),(1837,77078356138431724748464290),(1839,9445818460256972906672),(1842,9076816020391130185906),(1843,3252297),(1845,9335137994716411928752),(1846,981897982156275784),(1852,77078356138405333248000157),(1853,277331515607596912021892333612),(1855,139104060399804),(1857,633902378470208070085325897885),(1858,633902378470275652120437309614),(1859,1153060609606852813),(1862,9445872513900076630225),(1865,77380587431177754084917405),(1868,1819516376227233845),(1869,9408884439714383716527),(1870,9335083938325132976273),(1871,69826572460049),(1872,454917444139032612),(1874,9445872508947844579485),(1877,138001461469350),(1879,9335137994716479037636),(1880,508967235126427693),(1883,1148557009375502524),(1884,1842034374364053553),(1888,450404497790377988),(1889,124807321944247),(1890,140754468757692),(1892,4280099521651886374956),(1893,454899300519288878),(1897,1148557008704118946),(1898,508960090247274500),(1901,14905261979071758606377),(1902,135252279746723),(1904,1107989974220062771),(1905,1967624014094070759004298413441052),(1906,69823350825001),(1907,1157564208629399648),(1908,130298906320937),(1911,62127776047141),(1912,1819524076029878332),(1915,1819489987679600669),(1916,122105787664418719232401412),(1917,4280099521651886374916),(1918,1026935627428962436),(1921,9335137992516583399625),(1922,9408965510005369061569),(1925,9335137992517186986129),(1926,1031444175731146949),(1927,508967236468842544),(1930,633902378470253114877692625053),(1933,8523265057949247439010),(1934,5192925804921273132636621099106478),(1935,120411020501188),(1936,950363987329343654),(1937,8486403073003550941265),(1939,77078356160951919358484642),(1940,5192928280801130306443337251930246),(1941,9408979012556504391863),(1946,116561655005225),(1947,74356059178275094559817890),(1949,53331481927709),(1950,35738289037353),(1951,531481387657338959),(1954,8523251547150365376647),(1955,1148522370933645363),(1956,29319919532424863888818204),(1960,1837530776884461597),(1961,69826371108911),(1966,63778922995717),(1972,35738289086493),(1974,1085487370991116421),(1975,2416713),(1976,287232618106990083076927111196),(1977,3317833),(1978,139651399532585),(1981,33852062992223840661471248),(1982,77380661375799829842084023),(1984,77077323003650213278130359),(1991,1153060608935755995),(1996,137455463973027),(1997,53332488609865),(1998,139652338556988),(2001,9076694405056833142919),(2002,120401758355460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755309 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159c5f284ed069d 0x189c1d485770906 0x18143768b070b66 0x186c34e85410bfa) (w 0x6cc0da8a211a8e 0x2764132826904e2 0x6144d382a711f6 0x195c2c48759103a)) (q (w 0x1f2a138c72b0812 0x21b440e879d134e 0x1f2a1a7cc7504ca 0xaa23ec79d1a52) (w 0x16a428984a7808a 0x11f472f856f0fe2 0x2ab2265c65707e2 0x23ec38f8a8f049a))) (q (q (w 0x37c26185df134e 0xc2c184851d0056 0xb3c26889430fe2 0x1f2c1d485df0a62) (w 0x132c40a84c30f3a 0x2fc2266c34f1026 0x1fc41678ea10eca 0x2d7c47d44d58986)) (q (w 0x371c6dc802b0d7a 0x17fc30084d506a2 0x169c55a85550b7a 0xa9c1d48589099a) (w 0x1f2c32b83f108fa 0x132c40a84c30f3a 0x2d52266c34f1026 0x250c2ff8db90612)))) (q (q (q (w 0x15542988627059e 0x130c26685a90b56 0xa9c23e84cb102a 0x204c3ce87cb0cae) (w 0x11f61f883a9069e 0xaa265cf6d06d5 0x18344b4414d829a 0x3de07b802a899b)) (q (w 0x1c9a26ac97b1095 0x1964179429b8536 0x5260a4802a85e7 0x127c53f85d11e09) (w 0x144c1cf8ced09af 0x1d7451b8a67031a 0x6362b686530a0e 0x127c1a1885b089d))) (q (q (w 0x13a632985f10ada 0x1c2a27dc2b30f6d 0x15142d384010086 0x47c6b940438056) (w 0x174c2ea8043118a 0x17c432087b70ba2 0x33b41bf87f3146e 0x194c283818d09d2)) (q (w 0x204427d875d0ada 0x190469e89a88087 0x6363258826823f 0x28f424e8ced023e) (w 0x10c3e685f10ada 0x3052021c8110ba2 0x10e2e88043031a 0x34da274c247168d))))) (q (q (q (q (w 0x390c0ad82130b86 0x14ae2478d508a47 0x215a297c5711205 0xcfc2098c410972) (w 0x14f62a08cec8973 0x30e22b7c5431855 0x7642c345778722 0x22bfc5a10b56)) (q (w 0xb2c1628d09032a 0x206a0cac26f0bc6 0x5aa2c2c26510e6 0x15d426384151e56) (w 0xaa20ac0d10a82 0x29d22c5ca4713da 0x27a426385dd00ee 0x88c4528b8113da))) (q (q (w 0x212407789ef03fa 0xaf2111c5fb0476 0x94e0b18d9304a6 0xa041298909118d) (w 0x8ec15f85fb0446 0x99450a8f9c8447 0x186a15ec2230eb2 0xd34408865713d2)) (q (w 0x8ec42480ef0eb2 0x20722c6c223057a 0x3bc3ac858d02ce 0x88c15e823b1092) (w 0x3c2c138880082cf 0x18a4583848308fa 0x1c2430d85fd0c0a 0x1a7c40888fb038e)))) (q (q (q (w 0x61401585410a76 0x88e30f881d054e 0x88c32b81351021 0x4d65a08185103a) (w 0x17d4471864b13b5 0xa4c4638f9d030b 0x4d63ac813504ca 0x88e20185170e81)) (q (w 0x79c10f869f1051 0x26b429742719eea 0x24aa15ec5ed19f6 0x15042d388cb0aaa) (w 0x113441d8ab70986 0x7dc06181eb16d2 0x3b9c201845500b2 0xa5434f88331052))) (q (q (w 0x39ac41440598502 0x1c5c05481eb08f2 0xaf402c803f0992 0x1ce4138880f1eea) (w 0x4d401582bf134e 0xa0414a826502ce 0x208c463405982c6 0x3e6202cc26500b2)) (q (w 0x6144d888c7046a 0x180c471864b130e 0x4d42fd829300b2 0x1a7c29e405982ce) (w 0x3adc4448915093a 0x244471864b1606 0x1b1c2b340a9929e 0x1a5c35f8d610666)))))) (q (q (q (q (q (w 0x4bc33686730dce 0x23ec0da81bd0076 0x6c2c483a90bd6 0x123c362412f8056) (w 0x2dcc34b81590922 0x129c0978ced0716 0x20a447d81bd036a 0xac09a80a90d3e)) (q (w 0x1a5c300805c825f 0x6d43858b73080e 0x145c47d81bd038e 0x1143f9405d854e) (w 0xac414805d030b 0x3dd202ec02319f6 0x13ca0f5c02b069a 0x17040858b150666))) (q (q (w 0x19cc6c18c770d7e 0x20ec40785e10076 0xd4467d84c903fa 0x2a401181eb043e) (w 0xcea11ac1350056 0x245c0b58b13079e 0x243c27280c909c6 0x6cc30e85d10c0e)) (q (w 0x145c11a82a70592 0x14ec02e81eb0456 0xac09a80a9025e 0x1a7c29d861c8193) (w 0x172097c6050056 0xac09a80a90a76 0x39fc2988ac480bb 0x17400d85df11f6)))) (q (q (q (w 0xd1c260812f1052 0x2a42fd81fd0192 0x59c015813500b2 0x17632b88bc8037) (w 0x31043d9893f00e5 0x1edc34f8bcb0f62 0x14c43df87b9122a 0x120c51640738a8e)) (q (w 0xb04301853100e6 0x29b414e85f30f7e 0x22642aa8eb080e7 0x12a424184870c92) (w 0x32625683d507ba 0x205a03dc26500f5 0x1924097c49d093e 0x180c03985950aaa))) (q (q (w 0x1efc16087b50be6 0x1ce298829d14da 0x34e409ac2511131 0x1cc03d416784da) (w 0x32423b847102ce 0x180c14f82a30582 0x24543db87bf0be6 0x1ce536829d0f6a)) (q (w 0xb2c0e2869d0269 0xa7c151847708e2 0x1edc3df87b300e6 0xa7453687b5122a) (w 0xa7c55e889880f7 0x12b416283d507ba 0x1eca064c1c50376 0xd343d641358f42))))) (q (q (q (q (w 0x8d628c887a83d7 0xe2c2d880e51b19 0x1b5c19684290986 0x352401587710456) (w 0x1ba42f0876905fa 0xbd43a182df03ce 0x250424c857e84a3 0x147437883790cae)) (q (w 0xcb41d0840308aa 0xbd43a182df03ce 0x8ac378425184a2 0x1bc2128c2f504a2) (w 0x1d0c17d8a13186a 0x9c428c84a684e3 0x9c612886db0e86 0x1d2215ec6511895))) (q (q (w 0x26c28f8265134e 0xaf437987710cae 0x9c41958efd08a2 0x1d2c17a874304a2) (w 0x9c6572869e84a3 0x17b42618b1515dd 0x2b544678b2102ee 0x35243a182df0ed2)) (q (w 0x179419582f505fa 0x1df4196838b0dae 0xb2a195c6e904a2 0x6cc0f7874915da) (w 0x25fa196c2f50e86 0xde478e433b8a3a 0xcb419d83291dfa 0x250c29881630e86)))) (q (q (q (w 0x1b5c17e82f50ed2 0x12140ac866a82c7 0xcb629b8aef0db2 0x2c5419683911add) (w 0x58c32c87491746 0x5dc2618d490e86 0x1da44a185df119e 0x17ac17a877105fa)) (q (w 0x9443be86f30dae 0xbf43b482710056 0x1d2c1958dd50dae 0xbd43b882510efa) (w 0x144c3f1802a82c7 0x2dac5a882650f4e 0xcee17e865903e6 0x189c54a804910dd))) (q (q (w 0xcec3a482a70592 0x1040be838b0df2 0x36dc36d83290bfa 0x58c27685f705be) (w 0x17ac17e8d490e86 0xcac6ea86f30dae 0x1dc4128877d0e96 0x38544d2416385ea)) (q (w 0xbec3a187710456 0x58e17a81631426 0x94a0bec5fb18d9 0x1a7c3a282430bf6) (w 0xac0b48cc10efa 0x5a63ac8163035a 0x5c02e8d1f00b1 0x11345cc81f70712))))))) (q (q (q (q (q (q (w 0x6b436b865708aa 0xfc37c840702c6 0x39ea02cc7430e92 0x3cfc3ef8d09072e) (w 0x1df434f82711342 0x1da43a285ed00b2 0x1ba43a5896d05be 0x35243a1802b02d2)) (q (w 0x1bc40b181ad0dae 0xa7463740598e92 0x14740a381b30592 0x35406980d70e86) (w 0x7c42988ab482d3 0x170437c84cf0812 0xc0c14580410b7a 0x330432b82a70dd2))) (q (q (w 0x1bcc36d85eb0e86 0x1b5c2ef816901b2 0xb3a0b4c163035a 0x85c19642519296) (w 0x5a41a6877c84a7 0x1d2402c80d90de6 0x1d3202cc7590de2 0x1d0c06980d50346)) (q (w 0x147447686da81b3 0x1643a1875901b2 0x5a6062874481b3 0x129c0468a890ea1) (w 0x58c0d687590d3e 0x294015851f0efa 0x4147748c208347 0x6b436b81a3002e)))) (q (q (q (w 0x1d543a1865902c6 0x16437880d90056 0x1a7c416816881b3 0xb1c68c41698c42) (w 0x14740a341a38606 0x7bc2f581a30ea2 0x3640b4802b143a 0x3540698d490e86)) (q (w 0xafc0b181ad0dae 0x1bc402c851f0efa 0x57c6be874481a7 0x1dd415f80d501ae) (w 0x1d3202cc05901a6 0x261c75b8889082a 0xabc3a585f31e4e 0x1641c086030ade))) (q (q (w 0x34e37887430cb2 0xbe40b1808d086d 0x354131874c81ab 0x35637880590e86) (w 0x308c25085c9089d 0xbe417b874b01aa 0x196402c83870702 0x34c378851f0e86)) (q (w 0x1147578e6c81a7 0x16427b40d58d3e 0x27b46d740d782c6 0x1a245d9874d0986) (w 0x11cc1e8835706ee 0x340c24184a90956 0x1b5c2ef803d1e76 0xbec06a802b13fe))))) (q (q (q (q (w 0x1641bd83870702 0x5c660877d0e86 0x1b6c37881630cfe 0x5e3a580d708a6) (w 0xbec3a18235094d 0xd5c25540d582c6 0x94c6dd894316f2 0x130c5d18b15107a)) (q (w 0x1d3206bc5eb0bc6 0x35c6d785130fda 0x10741328b410de6 0x35436b80450056) (w 0xe1c17b82fb1a92 0x33043be874306f6 0x5c06986ef0e96 0x58c37880590702))) (q (q (w 0x39b42298430802f 0xbe40b1874b002e 0x1641bd83870702 0x3141a686ee802f) (w 0x1bc43a68d490c42 0x2d042948bd081a7 0x1643a182fb05f2 0xaa06ac74d0de2)) (q (w 0xb4c3b180d78a3a 0x34c3be86570806 0xbec0b18eaf0dae 0x1d343788b070e86) (w 0xe0473680d50de6 0x34e02c838706f6 0x34c00b87a10dd1 0x36618184d881ab)))) (q (q (q (w 0x195c0b18d890dae 0x1ba406a877d0e86 0x5e37880d3002e 0x162069c40305d1) (w 0x126424d40598026 0x57e11586ac81ab 0x18b20b1c5cf1a2d 0x21c35941698be6)) (q (w 0x6b611587948347 0x2912009c01305d9 0x1154233422b893e 0x77615a81dc846b) (w 0x8220edc0bb03b5 0x7f449042098c06 0x9c620d87f884a7 0x3cda14bc29716a5))) (q (q (w 0x194404c42af9dba 0x95e2fa82568133 0x9203ac07700e9 0x7dc08140258bd2) (w 0x40e05e85e680ef 0x93a0e1c5af0385 0x5e427e424f832e 0x29e25280a6856b)) (q (w 0x2532163c5f108c9 0xd7c16142df8bde 0xba632585a28587 0x1e6a176c5e51159) (w 0x23744ab42f58cb2 0x784015432983fa 0x78e0f1802a83c3 0xaa0f2c1e50055)))))) (q (q (q (q (q (w 0x3bc01540f181e2 0x7560ea802a81df 0xaa0f6c1ed0055 0x146401541ef83de) (w 0xcb6287802a8657 0xaa19dc51b0055 0x1454015435f8a26 0x8f611e802a86f3)) (q (w 0xaa11fc23f0055 0x76401541f183e2 0x4e609c802a83b3 0xaa07ac0f50055) (w 0x44c015423b8476 0x45608a802a8227 0xaa08dc11b0055 0x3cc01541198232))) (q (q (w 0x3e607c802a81e7 0xaa08bc1170055 0x50c0154145828a 0x52e0a5802a8287) (w 0x492015c1470055 0x4a412041258252 0x9060948520828f 0x2ad2094c1290485)) (q (w 0x17ec6f742438bd6 0xdec1c08387160e 0xe263a6805905f2 0x17f41c484831345) (w 0xe1c58385fb0bba 0x17ac0fe837b0702 0xbec3a68a290de6 0x1bc400b805905f2)))) (q (q (q (w 0xbe413186ee85f3 0x5c37887430e9a 0x98e30686cc802f 0x141217cc1ef0295) (w 0x13fa1bdc5f90232 0x1d0c2b6850905ee 0x8b217bc6f305f6 0xe0608c82fb847a)) (q (w 0x17c43a1835f05ed 0x1260248f7a85ef 0x20c217bc2f70de5 0xd7c01543879492) (w 0x10560f883898232 0x1076413834d0fad 0x360a17cc23d05f1 0xe5418744318b8a))) (q (q (w 0x11962018a18861f 0x1194233c34d104d 0x15b442382f90fae 0x1e5c37b881b1206) (w 0x5c0168237078e 0xcf428285d9012a 0x8da23ec81b0bf6 0x17641dc84858f2e)) (q (w 0x206c2fd833d0a0a 0x32540788de28773 0x1b3a078c23d0292 0x11f407887d70772) (w 0x1dc419e85050bb2 0x3b2a1dcc81b0bf6 0x21a40cd8ce904ce 0x66e2f68d250d8e))))) (q (q (q (q (w 0x38ea23ec33104a1 0x268423b8471162a 0x328224dc5ed0986 0x1f5c60d85c31ede) (w 0x16ec19344a18bda 0x210c65086e10aae 0x26e4498868b108e 0x8f43d088270006)) (q (w 0x2bc34243278ee2 0x1f741b280ed02ea 0xc3458ca10b86 0xc9c3eb82890336) (w 0x1cdc2f185ed007a 0x2be15f87c10942 0x6520cdc4911c1d 0x11220cac26f1c82))) (q (q (w 0xbaa193c44f06ba 0x7640b5435d847e 0x192c78a41d983ca 0xc7c04384368893) (w 0x8f44fe44378826 0x8f411744a18232 0x378c11e8702894b 0xeae2ac83aa894f)) (q (w 0x8b2279c04f1bc5 0x3cc31544f7822e 0x1f4227ec5471222 0x120c67a426184c2) (w 0x26ac41089af0f6e 0xef41b844ff8826 0xcf416b850d0876 0x33e42df84fe8877)))) (q (q (q (w 0x15c66b44ff904a 0x8342df81fb1a6e 0x38c4ba81c3004a 0x14262f585df104a) (w 0x1424401845309fd 0x13fe02287f31022 0x10be022803b085d 0x14264e883070ef9)) (q (w 0x131c1028e6510ad 0x26ac193877d17c6 0x17ec3ae83190622 0x25218cc413117e) (w 0x2f8a193c3410236 0xacc4b44341979a 0xc6618c85088a1f 0x34b4241810b16c9))) (q (q (w 0x3c2284c5570dc2 0x754084816b0406 0x4640a5814903c2 0x105c18c40f186f2) (w 0xd02084c413117e 0x7d40a543198826 0x5aa0fac22d0466 0x2334101822d0226)) (q (w 0x7940a6434192ae 0x145607b89d28a27 0xd7c2b6811910a9 0x46419683008a33) (w 0x5260fa81488a37 0xd920fac2e90c3d 0x6ac43982651dc2 0x17cc159890b1d0a)))))))) (q (q (q (q (q (q (q (w 0x3c9a174c81110ea 0x7a4157451d8be6 0x77615982eb03ba 0xa143cc811304a5) (w 0xabe1e48cec84a7 0x253c3db88e30035 0x207a00dc7cd104e 0x1edc6c38c791a3e)) (q (w 0x20442c4849d15c2 0x6c4088091055e 0x1cca00dc8270f9a 0xabc28fc5f3093a) (w 0x209c40880910eba 0x225c2ba8506855f 0x14740488b9b118e 0x2400780588a43))) (q (q (w 0x225c24e877280b3 0x16404885f31736 0x38c23c89448a53 0x15be11e81dc8a7b) (w 0x15fe02c851d10e5 0xb3c4678bab17e1 0x3bc10c458d8986 0x1c54159825e8433)) (q (w 0x1f042b7803f0f82 0x422cdc81b0be6 0x3400288a718c6 0xacc11e84f68b43) (w 0x20c429e869e8b47 0x35c2b683268a7b 0x16b644887c0864f 0x2c3c1cbc397085d)))) (q (q (q (w 0x10be34f8ae501c6 0x15b41bf85071b59 0x10bc418437f80b2 0x87c02a837f1072) (w 0xdfe022880d0ffa 0x36b429f849d05b9 0x101c31d874f0b56 0x145c01f871503e6)) (q (w 0x393c2cd41f380b2 0x20c429e80e30e6e 0x206c1a8817b03e6 0x26441b241f39612) (w 0xd7c08a8e10885f 0x127403c885e8a7b 0xd0203cc8d10412 0x28122cdc23d051a))) (q (q (w 0x217c30d83a104fe 0x9fe301887510ba 0x2c0088015002d 0x1ee44a984d88017) (w 0x30d44ad80ca8023 0x9642e881d909c6 0x14ec02c82151782 0x125c53c40158656)) (q (w 0x96601787b08197 0xe863e4802f0f65 0x502034c00500d1 0x22ea049c8e50126) (w 0xbf449d41418e7e 0x85610a8d8904ca 0x10445d583fb1661 0x130c68c82cf0856))))) (q (q (q (q (w 0x8543e789331392 0xfee3e385890bc2 0x1ee42988aed1a31 0x82e3d882150416) (w 0x2ed40bb804501d5 0x20c4323883f1236 0x24dc47a40eb8ffa 0x297a0bbc56d0b72)) (q (w 0x3fe2a580ff0642 0x12cc32186090015 0x2a10ac5f30932 0x7bc33789a907e2) (w 0xc862b688b306be 0x138e1fe85450b4d 0x26004800f002d 0x3fc00b8fa31979))) (q (q (w 0x2642a282d518ca 0x9c42e985d50012 0x17d424c89c31812 0xacc259800b07fa) (w 0x2345de40098c26 0x38dc005400f840a 0x6260c4807081ff 0x102454182f11bc6)) (q (w 0x8f402087150182 0x3fa138c05903de 0x3fe22889eb11c2 0x191419e85d507d5) (w 0xacc7c0823d1386 0x51216ac5f30932 0x168410a812705a2 0x126416e8255030e)))) (q (q (q (w 0x1d3c60280590f46 0x100c0f785a90aea 0xfc37f412781ae 0x13c0f1818e828b) (w 0x3cc272421581e6 0x61c0a642558a92 0x3bc42441818302 0x1edc09a87b0830f)) (q (w 0xb4645482c4826b 0x38d416ec6711d31 0x1fec0aa804687d7 0xf8400186790f42) (w 0x374a259c5e30c06 0x75c2234545865e 0x24d45d38483090e 0x1fbc40581951796))) (q (q (w 0x1e843e341d78966 0x75e0eb84b38f92 0x152e68483e107d5 0x75c40187cd104a) (w 0x168633285e308b6 0x16be3f887a11001 0x16862d085b19022 0x16ce11d811711d5)) (q (w 0x61e11d8293030d 0x16842dbc23b0682 0x16860b08665026a 0xa745d386c31d31) (w 0x12b4241845f1efa 0x210c27083df1796 0x170c07645b98ffa 0x173e478861a81db)))))) (q (q (q (q (q (w 0x75c25985b91019 0xf846c082dc83af 0x1f344128d091cce 0x16840eb88030fe6) (w 0x16c42f1813508b6 0x58430185ce83af 0x3ae41bb42dd8476 0xb741e2880c8967)) (q (w 0x4d40eb82dd104e 0x5c441a45a18b42 0x163656a858c8b63 0x16322dcc8f11681) (w 0x1124393458d8606 0x2a2e7c0590f62 0x2444c985dd9736 0x8ec2dc45e78c96))) (q (q (w 0x204a2dcc0590c96 0x1fc463c84e10b1a 0x16242f380c7102a 0xf1422d85e10b42) (w 0x11862308462818f 0x116c2d085e71019 0x31e0638801018e 0x116c231c5e7104d)) (q (w 0x31e2d080c71022 0x19342368e8701a9 0x1934008858d8c06 0x32f2008c5f30f82) (w 0x17841a98429081e 0x1634057840f865e 0xef425d458d8be6 0x12643268367013a)))) (q (q (q (w 0xcc401282508977 0x20ba057c0af1062 0x2f4167870d14de 0xedc25d829d0a62) (w 0x5842c680af122a 0x15245c94251818e 0xd9c48a81b9053a 0x6e60b0864d0c06)) (q (w 0x21a2198c1950e6d 0xb14137872f081e 0x2740dc829d0aaa 0x17b41288331122a) (w 0x6e606381610022 0x20e402881950e61 0x1cc20dcc0c70372 0x1934081425180a2))) (q (q (w 0x40c0ca872a8207 0x116440d80410e12 0x11b2081c0c70372 0x1f5c2f9849902c2) (w 0x40e06381030f96 0x1c9c38280bd0975 0x1fec3e38f6914de 0x1fc43fe8915053a)) (q (w 0x2452081c0c70206 0xa743c941b998d2 0x6e43e0823b058a 0x191c037426f8be6) (w 0x1f04189840f9062 0x9be1378265111e 0xb7632682dd0f69 0x40c063826f1036))))) (q (q (q (q (w 0x168601e8e3484df 0x2740d788c7111d 0x14522f7c161122a 0x181e2d9823b0cea) (w 0x9bc3e585ef0fad 0x1ff2081c103018e 0x31c3f887c70372 0x223c3fe426f8206)) (q (w 0x31c081826f04ca 0x1f240dc880c8207 0x2032137c0c70206 0x31c1378265111e) (w 0x40e08188010206 0x832008c0590021 0x5b451c8d1919ca 0x3da2137c0590132))) (q (q (w 0x150400545ef853a 0x40c13780108c17 0x1ccc3fe426f818e 0x194424c85f304de) (w 0x9be02c80c70206 0x206c1a78d191025 0x31c081826f0fe2 0x184e328873e84df)) (q (w 0x184c41c858d015d 0x31c08180110132 0x2be137826500b2 0x2c0b5825b18a9) (w 0x24402e86130aea 0x1ff212dc915013a 0x40c063825b015e 0x2be137826500b2)))) (q (q (q (w 0x150c06a88bb0f69 0x2bc40d857d00ba 0x40c328826f04ca 0x1f02057c059018e) (w 0x2cd2137c0590dd6 0xb3c1458bab0822 0x3ac41886470986 0xb1416482650626)) (q (w 0x20e43fe85ed0b42 0x9bc04c898502da 0x31c02c84990b12 0x319a075c0af0206) (w 0x3dc1ce800b07e2 0x206a1cec6510656 0x2bc07587b50b72 0x99430940af8206))) (q (q (w 0x20343aa80990372 0x31c05781030f66 0x1baa057c0af1002 0x2bc3eb87cb0e92) (w 0xa3c6ff40af818e 0xacc32786030aa2 0x209c32782e8818f 0x120c334872681d7)) (q (w 0x1e843fe8d8f018e 0x2bc09a823d01d6 0x179c1e241038be6 0x116c231810308b6) (w 0x309433341038206 0xea46c8830d004a 0x1f041b389151422 0x16424c82bf0f7e))))))) (q (q (q (q (q (q (w 0x195424c88d90373 0x1e9c51d8d9085d3 0x1eec30189151422 0x126415f88910f82) (w 0x40c174865500b2 0x17c3d842e9815e 0x17e08180af05d2 0x96a138c2710f81)) (q (w 0x9c2174c0590a3a 0x40c02f82e90caa 0x17c17487fd015e 0x203202fc0af0206) (w 0xacc5e58483157e 0x1fbc40185f3015e 0x17c3d9805f1016 0x15bc28e880c8207))) (q (q (w 0x1ecc32987550be6 0x40e02f80af0206 0x40c138c3a11019 0x17e02f80af057e) (w 0x27c402f88110b5e 0x2a02fc05f015e 0x192c048851f0696 0x72a057c5f30c06)) (q (w 0x12cc165410387aa 0x3a64151829f02ce 0x2af454881030d86 0x19dc5d0869a82cf) (w 0x34241f081cb8ce2 0xd2e2f1830d8512 0xf8433643f186a2 0x40c54886c508c7)))) (q (q (q (w 0x147e2f1851d957a 0x15f602f83f10faa 0xf8471a8a6f0ced 0x1f3441285e31a12) (w 0x15f602f83510afa 0x18843eb8b390a51 0x15f41f885298b12 0x12740a0457d80be)) (q (w 0x2442248e790016 0x194460541418c96 0x17a2c6c4990893 0xda43eb43f187e2) (w 0x126402f83f10892 0x74023457d8afa 0x11e6c0867b041a 0xb1416588f3038a))) (q (q (w 0x1686405805f06a2 0xccc2dcc7dd1941 0x38d434686bb003a 0x16e22f3c5ed1b02) (w 0x1a5c00e83330d1a 0x3a640dd86770d7a 0x9b42f382c914de 0x16e62f6810304ce)) (q (w 0x202c02f83510b42 0x15f43e48803100e 0x1ca4057880c8b43 0x16843e48059032a) (w 0x20322d0c57d00be 0x16842be805f06d2 0x15f420182bc8afb 0xaf602f85a108aa))))) (q (q (q (q (w 0x1f2a2beca1b1d09 0x8521f8c2bd07e2 0xfc440042158a92 0x1ec06442bd857a) (w 0x1ee2c482c50596 0x69c0d5812f14c5 0xac74e821502d6 0x326301833b01ee)) (q (w 0x1ee40d3c4c307f1 0x3bdc12287210192 0xb240d981bb0966 0x1aec03d826500e6) (w 0x1bfc36186c50d1e 0x5545488abd0206 0x180c2c483510f6e 0xfdc6bc866880e7))) (q (q (w 0x1ca03dc5e10e42 0x16415e805f0b6e 0x181c1d9836080e7 0x1a3c35d81a71062) (w 0x2af408186c30d8a 0x1cc41387c11522 0x162415e805f06a2 0x1eec2db883880e7)) (q (w 0x58415e80730193 0x17b406440738b12 0xaf42c4816100e6 0x210c2db87be80e7) (w 0xaec1a340c980b2 0x2e6c263800b093a 0x17cc048864b18f2 0x1641488956842b)))) (q (q (q (w 0x5bc24d429183fa 0x130c16282cb053e 0x108c4a1416f8bc2 0xb242e389a1166a) (w 0x3dc41248247049a 0x130c5d18b1502de 0x8ec05282911062 0xd820b7c5e1157a)) (q (w 0x12b424580b5014e 0x5bc39b83b30cd2 0x32410a88270f82 0x144a053c073057a) (w 0x2d611d832901de 0x5be41b82151071 0x29e03982bd014e 0x1cc05385ed02dd))) (q (q (w 0x16dc3eb4073857a 0xaf403987ad0e92 0x29e1848c0e80e7 0x1d6415e85b71035) (w 0x1ce03987b500e6 0x11aa0b7c98d00bd 0xcec4fc82d90b06 0x8ec11781130932)) (q (w 0x532124c1fd0be6 0xcec18982490342 0x68607a823b00b2 0x69c0878559070d) (w 0x19cc00186bf0d16 0x640d088311746 0x17b42d98cf7002e 0x12641a888390f82)))))) (q (q (q (q (q (w 0x10aa0d0c58908aa 0x17a124c4eb05fa 0x1cc2c4816f0342 0x16240b787d7057a) (w 0x8540b741a180e6 0x1124421416f857a 0x17c24c81a102de 0x162416e416f80e6)) (q (w 0x2d43da41a19036 0x5bc0d0881901ae 0x1ce15e805f00e6 0x1eca05ac3ad0245) (w 0x16dc406412380e6 0x1d5415e812302df 0x120c104407380e6 0x1c843db87c10cd2))) (q (q (w 0x6865f687c08247 0x23440b48e870015 0x8560b0864f0c06 0x1ca126c49d0015) (w 0x58409142918342 0x33c2091c29100e6 0x29c148c103157a 0x1edc3dc81c3004a)) (q (w 0x1c091829f8bc2 0x1ed402f835100e6 0x1154032876a8247 0x27c4032c5f30932) (w 0x1cc02f81230caa 0xaee0f68e188247 0x60a15ec3e10521 0x17841a08ec30302)))) (q (q (q (w 0xcec11e82b302c2 0xca602f80730246 0x26840128b151a7d 0x17d406388310986) (w 0x31c41c823d0bda 0x31c41385f5047a 0x3202063c23d0bea 0x3a146ff8a1b04ca)) (q (w 0x17d432786030aa2 0x223439b43418566 0x3ac2f083411062 0x1cc11e8329018e) (w 0xcdc16a40c78246 0x17c06386551f02 0x31a091c12300e6 0x31e039812313e2))) (q (q (w 0x1eea091c1ed0299 0x21d43e042d58bda 0xcde03980c70653 0xd8603980c70a1e) (w 0xc4a032c65500c9 0x58419b85f504a6 0x206a1c3c073018e 0x42c52485551216)) (q (w 0x17d415981fd045e 0xe1c40a8813066e 0x1cc063823f06c2 0x178c7a38210818f) (w 0x178c1a0880c866f 0x31c03987b3047a 0xd8443a880c86c3 0x2032063c073018e))))) (q (q (q (q (w 0x2d425443619216 0x1edc0d083f7095a 0x35c0a640b58bc6 0x194c2bf41a183de) (w 0x2d605a8072870f 0x8f42b78265066d 0x194c05a85f50566 0x8d205ac073018e)) (q (w 0x2d44f88035024e 0x194c2c4805f06a2 0x203205ac073018e 0x2d403980c7070e) (w 0x68205ac0b51002 0x194c0f7835d0432 0x28242a94127847e 0x1e642ba89490b52))) (q (q (w 0xa1c3d3865304f6 0x7bc11f8127050a 0x1cc06380b501ae 0x102a02fc05900be) (w 0x1c41df818f073e 0x59c3db4073809e 0xd240d840b58f7e 0xc601885010a0a)) (q (w 0x1cd2063c1671031 0x205c0b3884309fa 0x178402c89931c96 0x4641968a3d1d36) (w 0x49e02f85f1098a 0x238c46285db1ae5 0xcb474d84c504aa 0x49c41341a18232)))) (q (q (q (w 0x116c02f80590342 0xc0c5ce8666824f 0x59c3fd882f09c2 0x6c609385e107c2) (w 0x104423f8e670da5 0xc0c14580a70856 0x1fcc412881f0386 0x17c40938e4b0362)) (q (w 0x29e02f81190bc2 0x29c3e387a10f99 0x1e843f840a7826a 0x44053c0a71022) (w 0x34241f540118f6a 0x210c2f0854a824f 0x4402f80590342 0x2c03480928363))) (q (q (w 0x3a4c05e804f03c6 0x364397870d1d06 0x38ac6d082b7119a 0x19343018915013a) (w 0x49a034c49900b2 0x392c0348831004a 0x6c402085e10be2 0x29c008805f0232)) (q (w 0x377c06c884280d3 0x29c0d88069105e 0x9469281ca80d3 0xa2403487f5004b) (w 0x4405381210362 0x163c40d406980be 0x34002803308b2 0xc0428082c70af2))))))))) (q (q (q (q (q (q (q (q (w 0x4642f884c5065a 0x193426c400d80be 0x3440983031036 0x29c00880690fe2) (w 0xbdc07c84e6801b 0x2c0b584191226 0x13141bc890f04aa 0x4644081150236)) (q (w 0xdec2ec85f10909 0xde405a80338232 0x147c3e64069867a 0x17c00680690faa) (w 0x1a4063881080d3 0x1cca034c0690f96 0x206c326890f01aa 0xde40df85f1098a))) (q (q (w 0x92049c05900be 0xd4404988130512 0x1a402f800d037e 0x3403481bf0f96) (w 0x47c005400d80be 0x180c048864b0a0e 0x1ec43d087b6804b 0x192c72d81f480d3)) (q (w 0xf14049c56d0be2 0x1a408c85010086 0x1641af856d0be2 0x225a021c05f001a) (w 0x2ce40488b9b0a0e 0x15b42c486210fae 0x17c401287c0814f 0x10c481811906be)))) (q (q (q (w 0x29c02f800d0ada 0x2d02021c05f001a 0x34414e80a791fe 0x3402f881b016b) (w 0x10e02187cb0086 0x5dc53f83fd0015 0x194424c8c150ba2 0x79427140c79166)) (q (w 0x174431f825701aa 0x15b42f881190a02 0x1ed40d8c65106be 0x341af8043018e) (w 0xe02006c05900be 0x3402f81350566 0x72e02c8ed28087 0x13140e5837b0f81))) (q (q (w 0x12842ec837a83eb 0x1c0fa829e8433 0xde419e821906a2 0x10e02f800d0086) (w 0x3c842ec828d1189 0x8f408c84a114ee 0x1ed40fac64f0566 0x3402f80591036)) (q (w 0x135c00540438086 0x8662b686530a0e 0xd7c4d48e571036 0x10c0f786530ada) (w 0x10e006805f00b2 0x95e25085d51385 0x187c4a9853105dd 0x348c1048d9106d2))))) (q (q (q (q (w 0x126432a82bf0bc2 0xa1602086fe84f7 0xc8402c827b0f81 0x10c4f882570caa) (w 0xeca006c05f001a 0x1ff4466893501f6 0x16dc31e8c95104e 0x7f411d811907ae)) (q (w 0x17c02c813508b6 0x42021c00d0192 0x17c431084c51826 0xf3c036401186f2) (w 0xe942c985950062 0x304c2aa8b430a62 0xa541bc85f1182e 0x3d7476a40318022))) (q (q (w 0x2d0c24185310956 0x17844d08471089e 0x1ee401885d70f6e 0x1ec37f82950022) (w 0x1eb43db8a9102aa 0x17c402c86030b6e 0x10c19e800d0192 0x16cc1dc401180be)) (q (w 0xde400887c10232 0x46006805f0086 0x192c5cd85070015 0x8ec28c40318122) (w 0x7fc11240438f82 0x3dc29e843502d6 0xd7c02c84c511ae 0x15b4018804280db)))) (q (q (q (w 0x46006805f0022 0x4640c388e31929 0x206c3da81fd0476 0x46008800d00be) (w 0x304c0b5820705ed 0x3dc44384e70a7a 0x17c431084c511ae 0x1282021c32706be)) (q (w 0x34194807b83fa 0x862008c01100be 0x194c2b6835f1352 0x24743e040c983de) (w 0x4400685f10046 0x11b207dc05900be 0x1ff2103c4990be2 0x81c0df80fb081e))) (q (q (w 0x16402f800d0022 0x4400682dc81f7 0x177207dc0fb1036 0x1b210cc651139a) (w 0x344c1ce80430272 0x10e45985f100b2 0x5dc328811f0f95 0x10c1c2800b07fa)) (q (w 0x22cc32880c70432 0x16407d856d06be 0x44006805f0be2 0x27c410387c08087) (w 0x34008804300f6 0x13e2006c05f00b2 0x2ac46e9883d0aaa 0xcf41bc80328023)))))) (q (q (q (q (q (w 0x343d9805f03ae 0x2032019c00d1002 0x3402f805903ea 0xce00680330f66) (w 0x3243e480251019 0xd7c2b6800d0be2 0x34400805f0066 0xf6c1e98376804b)) (q (w 0x6ec2c9845d0d3a 0x3a4c1648531102e 0x5b43948267076e 0x23342aa8f69058a) (w 0x1fbc6d0829d056e 0xda424c8915013a 0x19341d08e2b1002 0x202c012805f00b2))) (q (q (w 0x1ecc006880d001a 0x31c4004033801a 0x17c012803306be 0x5ba012c00d00b2) (w 0x1ecc012800d00b2 0x3944683400d801a 0xb12012c15d0572 0x58a019c2c91db6)) (q (w 0x10e4578a63198a 0x358c34b8d811e79 0x17e006828916e6 0x12ba012c0250085) (w 0xa42021c1c91ac6 0x11d43e5406d8076 0x34ec10a882e80f7 0x147c41b87d5079a)))) (q (q (q (w 0x31e02f800d00f6 0x34036ca9100d9 0x962ea802481f7 0x31e07d80c71085) (w 0x31c02f80eb0f99 0x492063c0c70f6e 0x3e8c3248d730356 0x47e021800c81d7)) (q (w 0x47c3eb83690439 0x1ec208fc0c7001a 0x31c3e0898d0372 0x31c32a849911b2) (w 0x1143fd411f823e 0x47c092c84306d2 0x1f2a08fc0c7001a 0x206409cc9f10086))) (q (q (w 0x31e006811f018e 0x47e32681cd06cd 0x1f320b1c1cb018d 0x3ec00681630086) (w 0xca0b1c0fb104e 0x19b43388d091b02 0x1141e6816f8076 0x24720bbc163001a)) (q (w 0x5dc06385f100b2 0x195424c88d88373 0x6e402187d70f82 0x210a0dcc00d02ee) (w 0x1640bb81b9040e 0x143448740c7818e 0x4e40b14177898a 0x31c40c80c7001a))))) (q (q (q (q (w 0x5e41518aea818f 0x91c53185550b2a 0x72456582c9053a 0x4e630180c7001a) (w 0x2e8c35386df0a71 0xe440bc8aeb04f2 0x298c2aa85970b2a 0x2b2c164829d048e)) (q (w 0x12ba0b1c5ed0392 0x72409c81b99402 0x151c34f4139801a 0x2b2c13282bf1686) (w 0x11471383e6839b 0x16c40bc86d1007e 0x2b2c0e484af16e6 0x4e4097838b039a))) (q (q (w 0x2b5209cc00d018e 0x5e455185391752 0x165c675859507aa 0x1b441341cd8bc2) (w 0x3ec09c8d8483af 0x340eb80c70c42 0x47e103811e81f7 0x3209cc5ad0fad)) (q (w 0x3ec25d81d79612 0x18241f984b0842b 0x20e2123c4990ba6 0x91c00687d702c6) (w 0x12ec10a82350caa 0x3ec24c80c700b2 0x4843d64235814a 0x75e10381d6848f)))) (q (q (q (w 0x81e02c80fb046a 0x311c4dd822b102d 0x126411a820708aa 0x241c584420781f6) (w 0x3ec006821d0392 0x1cdc0e481b8843b 0x115408f800d0272 0x3ec0638059042a)) (q (w 0x3ec0eb811f840e 0x34c25b413980b2 0x47c09c84551376 0x271208fc0fb0932) (w 0x3407d821d0182 0x174c075411f823e 0x12642f98a25141e 0xa7448a87c103fa))) (q (q (w 0x1f5a075c1c90592 0x47c22a80eb131a 0x291400680c701f6 0x3ec08f84550932) (w 0x3ac0df806481d7 0x1fea032c0fb023e 0x35ca075c8250f42 0x5d414e81330216)) (q (w 0x7f416584af0592 0x5ac0d58c7681f7 0x25e208fc8e31a0e 0x4e614a80fd0a92) (w 0x4bc4218e9d1305 0x1a5c122811e8357 0x6cc0da81bd0272 0x1645b9898301f6))))))) (q (q (q (q (q (q (w 0x209434f87d503fa 0x31c301800d00ca 0x209434f80eb0356 0x3ee0068065018e) (w 0x11e44428ec10959 0xd4442180fb0e6a 0x1a7c01d84c901d6 0x1943df800d104a)) (q (w 0x1e8400340c7818e 0x31e0328825018e 0x19406381250019 0x31e036881080cb) (w 0x1612075c00d00ca 0x1f2c565881b0c9a 0x194075800d13e2 0x34c06a84bc81d7))) (q (q (w 0x3ee326858f13ca 0x19603280eb1031 0x58a075c16f0019 0x180c0528e9d025e) (w 0x47c0dc8728823f 0x2aec40383df0fde 0x99434f8a470e0e 0x1ecc0758acb02aa)) (q (w 0x3440581c91006 0x47e032880d0c06 0x2012092c64f10bd 0x19409287630a8e) (w 0x4bc00688750c9e 0x1f24032880d1b1e 0x47e03287b3023e 0xe8448a81c91129)))) (q (q (q (w 0x34405811f101a 0x196032880100ca 0x2af42708ba70d85 0x4963cf881a823f) (w 0x1f042f981fd046d 0x209a09cceb71036 0x1a7c40887b70152 0x5d4099810b0272)) (q (w 0x1941658265095e 0x3ae14e80eb001a 0x6ae2c485290331 0x1d8c39781410f71) (w 0x34032805918f2 0x1f5c0f987c0837f 0x66433481bf03af 0x1942c486211672))) (q (q (w 0x2ce405b82af001a 0x3ac03285890c42 0x31e40f987d6837f 0x16243108b390d3e) (w 0x2a20f9c00d00ca 0x25840f988270a42 0x2ce40cc800d00b2 0x6fc03285890c42)) (q (w 0x2e6c12640a981d6 0x3ae3258b030122 0x220dfc9650019 0x1f5c01a81e906a2) (w 0x19442c4800d0f82 0x26322856d00ca 0x17cc02c849914b2 0x66414e89150ca2))))) (q (q (q (q (w 0x2a40df80650b12 0x17cc24c8a58837f 0x17d410c41e98ca2 0x5b432888bb092a) (w 0x6fc0b681e91036 0x164032829d0152 0x6fc0b681e90f6a 0x19402c829d0152)) (q (w 0x209a0dfc2c90153 0x188459c800d03ae 0x187a0ebc0650b12 0x2c2a085291e4e) (w 0x75c5818091093a 0x162402c86211672 0x6fc0ebc5f300ca 0x16417281aa83e7))) (q (q (w 0xacc3eb420780ca 0x6ac03242158f82 0x275c33487208357 0x127400581ab0566) (w 0x85404882070906 0xacc00d41ab80ca 0x6fc59c81ab0f6e 0x1942c4800d0c42)) (q (w 0x63400d41f383e6 0x7cc16481988037 0x2a605480650b12 0x164581800903d1) (w 0x2624c80650ca2 0x31e4605860f0a41 0x194402c82e904b6 0x854004418d8932)))) (q (q (q (w 0x6640068065031a 0x6fc004c0650b12 0x31e43fe40a98152 0x280c3da418d8d92) (w 0x25920dfc0591036 0x47c01941e9837a 0x122c1d880b88067 0x13c42e084268173)) (q (w 0x2e4362856908ee 0x1a5c12581390216 0x188455e8b730dce 0x7a416282650b12) (w 0x178407588390bda 0x17c05481bd036a 0x3415f80650036 0x1f0447f8eb681d7))) (q (q (w 0x13c1d98248823f 0x1c541e2818f0a2e 0x14fc4a780fd04ca 0xa7408f88cd058a) (w 0x19402c801b01d6 0x2a40e382bf0366 0x6a027c05f001a 0x75c10a81ab1422)) (q (w 0x13c032800d00b2 0x34ec05787b0809f 0x1eec3dc87c10e42 0x20c40a0872e80bf) (w 0x7ec1848b36815f 0x38c54087e30b86 0x2e459386c281d7 0x47e3418abd012e)))))) (q (q (q (q (q (w 0x36ec13382c11082 0x16242f080eb1a72 0x2a400681b500ca 0x164420805f015e) (w 0x6c34f800d00ca 0xafc0278065001a 0x6ac27d801a809f 0x17e032800d03ae)) (q (w 0x120c4c2404f809e 0x19402c88410cd2 0x1cac73c8b408273 0x66402c881b0272) (w 0x1ed440880650b12 0x15d4463404f809e 0xca018ceb70062 0x31e43e0802303d2))) (q (q (w 0x13c0548065031a 0x24c40d4033801a 0x16428580330f6a 0x1c32019c04f00ca) (w 0x169c2e78401027a 0x141c005854116c2 0x6cc006864b0122 0x246032856d0152)) (q (w 0x34e413382c1023d 0x24441880eb1b76 0xcc02781c71082 0x6d403285890bc2) (w 0x3434f80a9001a 0xe9c3f840918066 0x4e4395813d052e 0x1c2440988cd0c96)))) (q (q (q (w 0x1ed4092881b037e 0x1640e380330122 0x13b405481b3001a 0xce032804f0ada) (w 0x1942c4805f0331 0xafc019801a809f 0x6e032800d009e 0xce3e08c790f71)) (q (w 0x31e438a83cb0661 0x2a400681c70932 0x2452027c01b00ca 0x13c41880af0bde) (w 0x19400d803300b2 0x16ac28b8b08809f 0x20c438a853f0812 0x19440d98059130a))) (q (q (w 0x340e380650036 0x16404c804f0152 0x6c24c80650066 0x204c1a7881a8067) (w 0xce00d80650066 0x20e42c68d3b0ff9 0x1624075826504b6 0x319456d404f836a)) (q (w 0x17e2648351059e 0x102402f8c0b0ff9 0x13c4c288390e2a 0x6cc2f0805904de) (w 0x340e380650ca2 0x6c24c80330152 0x1ac04e8b088067 0x6c0d980330ada))))) (q (q (q (q (w 0xce054800d00ca 0xcc40d8965014d 0x3403280a9037a 0xcc004801a8067) (w 0x2c0c2f787288013 0x203402c8141130a 0x6e00487b300ca 0x2403283c91019)) (q (w 0x6c24f849d0016 0x4b200dc0091002 0x1ca4524803b1b2a 0x2f240a088050aaa) (w 0x34032805918f2 0x6c3e482b30bea 0x2440685e30012 0x6c3e488071122))) (q (q (w 0x1ecc00488010012 0x243d9400d8012 0x2400d87c906c2 0x26032800d0ada) (w 0x374c006c32f0fa5 0x1b7c6bd401b8012 0xeac36a84c3042e 0x6c66a8481179e)) (q (w 0x6545e5848308be 0x1eec3d687b1126a 0x2421087bf0f6e 0x120c543401b85aa) (w 0x113c2a286c48067 0x117c5d3804f8cda 0x104c5e58483007a 0x1edc3df85f30012)))) (q (q (q (w 0x1efc3db87b1126a 0x1960208d5e80bf 0x310409784b90889 0x114c0b084130be6) (w 0x24600487c100d7 0x17a04ccc41102d 0xf4027405f8122 0x17cc5e5893508be)) (q (w 0x24608180090826 0x16e468480470589 0x16dc04880478fee 0x276301815502c2) (w 0x108425585730959 0x36ec00040a78826 0x178c684803d0ce2 0x3ae1aa81070153))) (q (q (w 0x17cc0048ba7014e 0x27441b87fb032a 0x27602f81610b6e 0x117c053c103009d) (w 0xf449a8bcb020f 0x210c04887fc823f 0x2f2c023409d813a 0x3ac3fd40478906)) (q (w 0x5842db8047106e 0x11e24184ab136a 0x210c2418bcb0ff9 0x27602f809d008e) (w 0x2094092c03d024d 0x5842db87f3025f 0x17e04e805f104e 0x1f5449a8413014d)))))))) (q (q (q (q (q (q (w 0x2a1c49a845f007a 0x1f343ea87c70be6 0x17c019805f0012 0x19940b480988067) (w 0x24019806b00aa 0x1562f987728067 0x193c54c405f8f82 0x2420f803280d7)) (q (w 0x1f0432787328133 0x113a04ec0590be6 0x17cc32788fd0786 0x27404c40a78826) (w 0x17cc0128230813b 0x274159823d00b2 0x17cc57b40258132 0xcec07c814c8133))) (q (q (w 0x74c04887b0813b 0x3e601287bf0012 0x4e639081950f59 0x3e620f80f90f6d) (w 0x20459e413d8012 0xd244b3801705fa 0x206209844f065e 0x5a0a0c01119a9)) (q (w 0x113c6b98349040a 0x205a0b0c1190be6 0x2e942a68b3d19ba 0xb1400b82651686) (w 0x113c14e88cd0692 0x74c20985f302c2 0x2401281a10c06 0x78c0a9416180b2)))) (q (q (q (w 0x2b45a18c3302ba 0x11bc048870500c6 0xc7c01388170816 0x6840e98087167a) (w 0x143018155004a 0x24209813d02c2 0x244393415380b2 0x74c2f98e4b02a6)) (q (w 0x9409e81190bc6 0x11cc02740918012 0x2144027c9350206 0x104c2f980810e46) (w 0x24d20a9c1d30f8e 0x205c22e81030282 0x2940438b3d063e 0x1c8a0a0c4210be6))) (q (q (w 0x54c00c8141009e 0x17cc04887c71b22 0x4642f181d30826 0x24012813d0342) (w 0x4943e6404f80b2 0x74c02787f30123 0x1ff2027c009004a 0x17cc0278827023e)) (q (w 0x2401281d30826 0x2d0c5288c32809f 0x1c4c2378063015a 0x9c02088170816) (w 0x140438b3d063e 0x58430181a10e6a 0x1f543fd88431c96 0x74c20985f3009e))))) (q (q (q (q (w 0x4f401281190bc6 0x12b2002c0590012 0xd0c22740278ec2 0x9420985f3000a) (w 0xacc17d40058012 0x4f40128119000a 0x1420f8008800b 0x46411d88ea800b)) (q (w 0x9400280f9009f 0x16402f80058012 0x44c7558808804b 0xc8a02fc05902ca) (w 0x340044087810e 0x18bc26084ee801b 0x5ac32482030aaa 0x238c45d805f127a))) (q (q (w 0x17b400284130be6 0xd6202fc0590012 0x130417e84ef12aa 0x14fc07984e509d6) (w 0xcac006805f03ca 0x2a2006c0050bda 0x65400680af1746 0x3602c80050bda)) (q (w 0x2ce410a85a31e51 0x20e43fe800d0fae 0x1402a85890c42 0x17cc57b802500b2) (w 0x33841c4400d8012 0x2e9c41e8027079e 0x1ff441887d7032a 0x7941af85e3104e)))) (q (q (q (w 0x14042e884c11a0e 0x3240e981191a26 0x17cc006856d06be 0x2400280550842) (w 0x18e2006c059004a 0x17e2d9823b0f56 0x104c31c89dd089d 0xdf411d85b300b2)) (q (w 0x17cc0048025001a 0x104c2c88059000a 0x29c03540058012 0x2bdc004801b0f82) (w 0x2b62006c0090be6 0x14004800d03a6 0x6e0b787c6801b 0x2c22012c005008a))) (q (q (w 0x1400680251b1e 0x3404c8008801b 0x1545848004801b 0x17cc57b8059001a) (w 0x2b64002400d8012 0x1560228004804b 0x1fdc0e481b902c5 0x180c4c2858b0ff6)) (q (w 0x9402a87fd0f8e 0x9602c800d000a 0x9434f8209036d 0x16400680050c42) (w 0x2420985f315ea 0x422012c7b7000b 0x9402a87f308a6 0x107c004800d000a)))))) (q (q (q (w 0x2f2c3df40058012 0x120c3db87c10792 0x127c24e800b0932 0x131c13f400d800a) (w 0xf2432781cb00f2 0x9602c84130be6 0x216202ac0590b35 0x80c29386310c66)) (q (w 0xf2421e8c770bb2 0x127c24e800b0872 0x3c63b406b80b2 0x10cc5ab8d1d12d6) (w 0xcc08c81a100d6 0x104c1e480550872 0x127400584990012 0x1641a88005093e))) (q (q (w 0x20e407584aa801f 0x1424c88270906 0x68c62682f68133 0x46464d843d0692) (w 0x210c198809906be 0x127424180091796 0x3c4138621093e 0x2660028499001a)) (q (w 0x2ce40ee8265085d 0x85411e8bcb1086 0x3c41380990fae 0x120c2f98621001a) (w 0x16da007c0050932 0x143c02f409980b2 0x24007800d0132 0xd8be6)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4279914870218403708932),(1,3219460),(2,17114579159),(3,131954348261448),(4,2089172),(5,14631420108),(6,140202161545256),(8,40878446518035762688594151984522174537),(9,8302003219252859297939),(10,633901773564567417595610333224),(11,9798992004),(13,900825483422638121),(17,127008962437172),(18,77078356021324938552549558),(19,3579046696654052360220),(20,139649050722388),(21,1044931881714614312),(22,999917328065290387),(23,139103321989303),(24,77078356138427325628039220),(25,77077876473539064499798056),(26,1013416031312281672),(27,106115288719412),(33,62126769479721),(35,42374274409554657641185159241894731816),(36,2576168112700791787168167268515856),(39,1040449723703918632),(40,1139537164662710374),(41,968380035039019060),(42,1148557006153900072),(43,572024230805119023),(44,163),(45,1085494519158989007),(46,1139543211977056444),(47,623996136670797282224537763880),(48,131956496408688),(49,7674773364157073948806),(50,4132399462224859856936),(52,123158725574741),(53,42374274387271132471215085771887665318),(54,62128917225513),(55,3726625148994394161192),(57,39881383628531535882996300375548731537),(58,74357276821028091041325203),(59,633901772974213054942915207252),(60,633902378470248624474352525474),(61,9408979005949635633193),(63,86321663205428),(64,40878446656714971692193240409136963657),(65,117107988783156),(66,86321663090740),(67,1031442526463303813),(68,117108525670452),(69,117107988668468),(70,702643465285042229),(72,8265006098279184277557),(73,77078356138428975969394850),(74,1071984270166769830),(77,77380587534777040806412476),(78,8449514110450958114856),(79,9445746393866841956512),(80,42540468506038256780661740131998466101),(84,40136536924206),(85,9335137992517187469517),(89,7859159740101682143365),(90,1148557009375518785),(92,53331616055322),(98,9372085506265330876488),(99,1008923971859161129),(101,9445818456959042117839),(102,1031442526463664276),(103,218259836706869),(104,1148557009375518910),(105,123709689569481),(106,140202833862860),(107,132506789158952),(108,9445872431976057217077),(114,454917444138770437),(118,722992045481225611629860028420),(119,95118829191208),(120,4685801179857093708947684585807912),(121,125905692565544),(122,90718635196456),(123,125905154768936),(125,9408979012007151345824),(126,125905692565556),(127,9445818456958974992544),(128,125905155432500),(129,7584096335),(130,1153060607123234868),(131,40878264097695863430270531686959226884),(132,554662427527168882059179196468),(135,161631296618535),(136,10847144908894574551076),(137,100617059360808),(138,127005338427432),(139,100616522227752),(140,127005875298344),(141,127004801294376),(142,69825498521629),(144,72544072586067930839965760),(145,8560158546095391252520),(146,62127306448949),(147,62126769479684),(148,105565531840553),(150,35062649036818402492342276),(151,8855446014478573379637),(154,123159531028662),(155,12684615745),(156,105565331357749),(157,38387564200849778854764616),(159,1139548160516333618),(161,828759099600830504),(162,12214992937),(163,105565532897321),(164,9076843020546001387560),(165,1044936280432230440),(166,1044936280432214056),(168,1013428127954157751),(172,69825297129531),(173,2361457992901016780828),(175,9335137994714801250492),(179,508960089911599157),(181,102266259734690),(183,4362510377),(185,4362584109),(187,1139537714687353033),(189,869295340913229876),(190,968374537145335871),(192,1067480667385077800),(193,71335183677961889806721077),(194,123158724870185),(195,1139511322648936488),(196,7674696811761380884625),(202,4362510365),(204,140202094755904),(205,314471832369458167671006314524),(206,531481385576685615),(207,572019281995890735),(208,77078356093391327206850600),(211,807225766015705142166215524392),(212,314470019238906591668364230700),(214,9335137994716411928769),(216,77077913371531359154356264),(220,35737349464093),(225,55531981676597),(229,140204712976577),(230,2292184662248006083130300085698564),(234,106114751782952),(236,1085469776657268776),(237,77378373727311666691154065),(240,106114751766568),(243,123709488275657),(245,105565331120225),(246,106114751537192),(247,132504104607784),(248,132503030603816),(250,77078356093371535997550632),(251,9445872500154771898583),(254,12282388532),(255,12550823988),(256,12013690932),(261,77380587593315037787889717),(262,4026966052),(263,69823350874153),(269,103916265185332),(271,132506520821961),(272,846777896962129972),(273,9335137999664482885833),(274,828760198978109492),(275,846774597487591476),(276,846777896022474804),(278,104465954168998),(284,4280153592338427166765),(285,101717106917416),(286,106115288719400),(287,106115287646248),(288,1080992019110461481),(289,633898146602546530435076145214),(291,8855477610603995463744),(295,69825900978223),(296,1139537164662259740),(297,74356059200793091890380840),(298,9335097462319832473640),(300,1139534414206214216),(302,572024230469156911),(303,77380144655278989489971345),(304,8302003224200056979520),(305,9076829514694921568308),(312,123709285892160),(314,1044953874296258641),(318,869298643609600157),(320,139100906020916),(321,1139514621251829917),(322,12214992969),(323,106115556941876),(324,46733606740021),(325,55531042127945),(328,508960089911689220),(329,139100905906228),(332,7084410015748688412725),(333,9371846795138343542856),(336,1139548160517185588),(338,572019281995743270),(342,1035951622306848870),(346,33853944681726445720387612),(349,58337681405931762861875240),(350,4280153585190527664181),(353,584378126515440842473337012364),(358,8302034750497564631185),(360,9076626847213795418172),(361,4706076166052303528145285402607748),(363,1071983720276877513),(364,1044958823038181577),(365,959372835784204340),(367,572019281996005446),(368,52232104517700),(369,1013427027905683604),(371,74356907868083283227893843),(374,454910296172437540),(377,76473450290564717329252404),(378,76473782548135769654329385),(380,8892375584756708196392),(383,9335137992517187461321),(386,405370700942614597),(387,972894630654926900),(390,4280027470655723577384),(391,11953940570858649591812),(393,1031427681042202664),(394,8302003219252859297927),(396,74357424381469331946012806),(402,4686004479958308077606),(405,132506789388328),(406,128108608659496),(408,138548934615093),(410,12027736547206319644740),(412,8560329705974398378119),(413,128108474212392),(416,5172640919135089908973200345038901),(419,9335160511064878801074),(421,382845555107602472),(422,8523620417),(423,1139543212245655766),(429,1139548160853401788),(430,77378373754336014173110312),(431,132506789404712),(433,1040450275608510599),(434,4026966066),(442,69827176570927),(444,128108608430120),(445,8560329705973257527336),(447,5192928284126082107215890159927337),(449,4686004481606971686959),(452,8892371075659052908584),(454,7951016561188798935245311600820270),(455,3431499767861364768796),(457,69826371108926),(459,59929021423657),(460,3557171245),(464,1139534415010627648),(465,76775645023141755612676297),(473,1135023664799686749),(474,572010485298831389),(477,9335137998564702265396),(480,1108004270019068111),(484,140204713058509),(486,131948912115776),(491,968375087236694163),(496,63777379098629),(500,139104395731117),(503,7969925795479465107591),(507,954863187030450269),(509,42540427911494584116154314234710720565),(511,8302034751047588880529),(514,135805122830438),(518,454914145603985449),(522,8892371075658247446568),(523,8449577176790337634356),(526,138553499058303),(527,140202833797333),(530,1139537164663005286),(533,6174711876),(534,2400329),(536,4280095031797429460996),(538,70126147164364328548991125),(539,968391031631618181),(540,9408979010905961848994),(541,76775645023141755679858889),(543,50583239622709),(545,1139543209829318818),(547,122060287959238),(550,123709488226505),(560,4353954072834540789810),(561,218260843438133),(562,8892375605650248097993),(563,138553498525761),(574,3800484189480675762180),(594,74356059205296692592427048),(595,8523265057398753345576),(599,35737349488681),(607,9445746393866909065376),(611,15436906723),(613,72845824385085578860331141),(614,8449577165794013626420),(618,1080973871396167761),(621,1031441426146369683),(623,1108009218089877719),(624,53332018831433),(628,572022031244566587),(633,58337718276889817516220557),(634,279807697290302658488111005712),(635,855785096552177704),(639,72543813890235456817635369),(641,572019281996062790),(644,534855083523314612758394052711),(650,8449437548705657290792),(653,1040457421293019176),(654,522479685692203061),(657,287232616852611486064744710172),(658,4280027473954996781060),(661,314470926154735826961646960686),(662,9335137992516717682876),(663,8892371093252916764838),(670,9076883578784056729640),(679,1080994217999302828),(685,59380406329349),(693,9371954913419197161557),(699,4021840612565532917804),(702,42540468506038256780661739032084406450),(704,85771907293237),(707,1144045712428351662),(711,1148557008301678808),(718,7969952817074611994737),(727,117661972889697),(728,62127776178221),(729,968374534258720808),(730,67627347927078),(773,1139543212782469326),(774,8449478085502699847732),(776,1013427028241260745),(779,4685981953712290537520),(785,8523265057949247488175),(794,123159664648257),(795,314470925933356874332639920199),(796,9076662876560906420276),(798,4868350298464477935338960794452081),(803,1135032463845400645),(815,77682855937216437751881885),(816,76472860093845647872565441),(820,53332622876701),(822,3252228),(824,3317764),(825,3350532),(826,1080950232232017972),(831,968391031027638324),(840,3350823),(841,216057927548972),(843,217707194990636),(844,216060075294796),(845,222105241501740),(846,224854020571180),(847,125350835552297),(849,9335011874131072393349),(850,4990047229548098434626918186107015),(853,626468992294609343396711350366),(855,9335137994716411322433),(856,628938526951468657993585328144),(858,3318085),(862,3318087),(864,574474001996506921287833665669),(865,222657145061452),(866,217709342736460),(867,56631627399206),(870,1107991623957405748),(880,6789226047683496304734),(894,49483258363977),(904,4685981958108189401125),(909,118211795820692),(911,3800484174635657953284),(914,77078356138425126470737972),(943,8302034751047790207121),(945,1153060599606190121),(950,72544072545535535401287812),(951,55531914305541),(965,1139548160516431934),(972,869298643609600052),(974,139103322161345),(976,6510256201),(979,139101174472756),(983,572019281996062758),(1005,539804728798110070749487308935),(1006,6644211748),(1007,59380406329385),(1008,55528894382085),(1010,8301994210401719582854),(1011,1148557008301301812),(1012,4279914870218403708969),(1060,846777897297674292),(1063,74357239914028594649202823),(1065,9076874549041927962799),(1067,8043748802220925706402),(1071,140754603188460),(1073,7969952822025367298181),(1080,2990429),(1082,140204712665140),(1083,9334881264244320411700),(1087,8338793068525097844776),(1088,1040457422434017446),(1089,1040450275608510665),(1090,53332018757661),(1091,1085494519158907081),(1094,55531847458845),(1095,140204712927420),(1104,9445872477611964604468),(1105,959370087072161844),(1106,846777896961876020),(1107,7933005284632488460420),(1108,1107986675685277759),(1109,1153060609606557748),(1115,138003206561990),(1119,7969961829224622252167),(1120,9261094287947468816478),(1123,1139514621251829812),(1124,8560329705973458854023),(1125,9445872506201884516550),(1127,522474188402360356),(1129,77380587354578072613175364),(1130,314472437570318808775186169892),(1135,76473081517822177854128181),(1137,140200551833772),(1139,67627750170660),(1141,968375087236694068),(1143,74357830281905343284166728),(1149,8523358256),(1152,572019281996005467),(1153,8892402627247341117606),(1154,1040457421426327604),(1156,1107986675685253172),(1157,1148557009173881015),(1163,8523620432),(1169,454892702644117542),(1170,1080964527896445060),(1171,63778318884932),(1172,522468140014747721),(1175,90717494353970),(1177,8412616123095850721344),(1178,62128917282889),(1181,46733808074805),(1183,62128917299217),(1185,59380540940356),(1186,50583239565348),(1187,9335065929424383320257),(1193,1026930678417760325),(1196,1022420481855488052),(1197,9335137996365679403184),(1202,35738356121641),(1205,1080981019094589574),(1208,46733808017444),(1209,53332622827593),(1210,46732801359908),(1211,1139516820879081524),(1216,69825297104947),(1221,5192923330550728342758139654012981),(1223,869298094457782324),(1226,9224480046622218576019),(1227,1040437078246555688),(1235,8523358268),(1237,127008023158985),(1241,139650863194285),(1243,98834371735454046510235724),(1245,1040455223679312073),(1246,1026922426577354792),(1247,972895730301067411),(1248,55531042054180),(1251,1139548159779282996),(1253,531485236082286630),(1255,76473265985268412507660340),(1258,1153060607525888052),(1259,1139543210634780829),(1260,69823350874141),(1263,1112492474402897972),(1267,1153060609606516845),(1268,76473819184913245789241396),(1273,8523251547150365376687),(1274,1139511871331786804),(1275,1076430138118160478),(1276,8560320698774203703348),(1277,8301940153461960220805),(1283,77380587521266241387331744),(1286,1108011417515778261),(1289,108312969494662),(1291,8449568153646620778548),(1295,1153060609002528820),(1296,9445872508947844579380),(1299,101167352037439),(1301,572019282331623472),(1304,1080943079768596521),(1306,9076626847213796245567),(1308,46733271146501),(1311,125908511531209),(1312,8449622215536330580174),(1317,4362469423),(1318,123709488275525),(1319,1139516821281816738),(1325,30226466255621554296102916),(1328,572019281593229374),(1333,69823350833199),(1345,633883637721715641268445642897),(1352,62128917225549),(1354,572022030372397118),(1357,31131795439656287464644612),(1362,1837530776884428881),(1364,1144030860094988372),(1365,8523620444),(1367,314472437570305301825064517668),(1373,9335178504565552709680),(1374,6510305365),(1376,69826371133505),(1377,1837521980522930254),(1380,69826572197929),(1381,62126769537065),(1383,33853243727977340482420752),(1388,13423263785),(1390,69825498669085),(1391,69825498669141),(1394,463926291520200745),(1396,60480052543558),(1397,2250764014361342476316),(1401,69826908004411),(1412,16913072169),(1414,522476937315917860),(1416,454914145604190212),(1418,531481387456012367),(1422,55531511914574),(1431,141299458900032),(1433,522473088353935396),(1436,141295700803648),(1440,140204713058492),(1443,572022031244574779),(1444,77378373745326616365891759),(1447,14362935337),(1451,118761551708293),(1455,1819489987478298665),(1457,9224480048822248685746),(1460,8892371093803612373193),(1464,139654888955999),(1465,3252265),(1466,1153060608197370044),(1468,1824027674583752780),(1471,53332622778385),(1475,4280131069392286523469),(1489,531481387657076783),(1491,6510207049),(1497,722992045518114597826852093956),(1501,77380661434355418943291554),(1503,1139548160853377249),(1504,1153060609606951141),(1505,76473450290564718738555040),(1509,62128917299273),(1513,69825498619933),(1514,62128917159965),(1516,1139548160047677613),(1517,69826572460105),(1521,1108004270019092678),(1522,9445818456959444754633),(1535,1031448024021876937),(1536,123709488275604),(1538,77380144848956865694474416),(1542,972894630990553221),(1547,8781695141208057897161),(1553,1153060609606557853),(1556,8892375602351042011334),(1560,35738288988177),(1561,1080994217999245484),(1562,9335137996365948010660),(1564,4021840609816753848364),(1567,968391031967555785),(1568,118211795853513),(1570,1044962119492493487),(1572,1031448024021803156),(1574,118761551274131),(1575,9445872508951535780027),(1584,508967236401635369),(1589,13503584176538181550119),(1592,8892375602351109120196),(1594,1139543212245655740),(1595,968378385771675814),(1597,752166015869927494),(1598,140204713017569),(1599,139652338819167),(1616,10847216996728672141352),(1627,17047142519),(1632,123709488275652),(1635,46733271195701),(1639,6510329933),(1642,3431499767861163425820),(1643,31888924573700),(1645,1135017066924613713),(1649,2400260),(1651,54978534506533),(1652,261234070108045351),(1654,1008926177124515936),(1655,77380587593335931865243849),(1656,49483258363908),(1660,55528894382121),(1661,17047535735),(1668,4362510381),(1670,572019281996062765),(1680,1085491219751510161),(1682,55529699713069),(1684,11879309377),(1685,123709488275589),(1695,436900296850522116),(1702,2416644),(1707,9076667380160534036652),(1709,572024229798355023),(1712,572022031244599355),(1713,35737685041193),(1714,572022030170824763),(1715,4169459615997910360105),(1716,31888924573737),(1718,292187098531859828609406042184),(1721,1148522370866495654),(1722,1139514621787897884),(1728,217707664891948),(1729,4280095031798100721668),(1733,1157564208629153856),(1735,1148557008100139191),(1738,29140078370845),(1743,1157564204669861984),(1758,1135033561142566982),(1777,869299743725289634),(1778,9371648620262064889941),(1789,141303419248704),(1793,722992045481018437799791337476),(1795,628947897750361596845895303334),(1801,9335137992516784357521),(1806,75868655510490963856244798),(1811,62129655373872),(1818,35738356121604),(1823,572019281996005441),(1826,2361467001749538906140),(1829,74355690162291986120744989),(1834,574473094822490829555171377284),(1836,74355727132368819156926515),(1843,3252297),(1845,9335137994716411928752),(1852,77078356138405333248000157),(1855,139104060399804),(1862,9445872513900076630225),(1871,69826572460049),(1874,9445872508947844579485),(1880,508967235126427693),(1888,450404497790377988),(1890,140754468757692),(1892,4280099521651886374956),(1893,454899300519288878),(1905,1967624014094070759004298413441052),(1906,69823350825001),(1911,62127776047141),(1912,1819524076029878332),(1915,1819489987679600669),(1916,122105787664418719232401412),(1917,4280099521651886374916),(1921,9335137992516583399625),(1926,1031444175731146949),(1927,508967236468842544),(1933,8523265057949247439010),(1935,120411020501188),(1937,8486403073003550941265),(1946,116561655005225),(1949,53331481927709),(1954,8523251547150365376647),(1956,29319919532424863888818204),(1960,1837530776884461597),(1961,69826371108911),(1977,3317833),(1978,139651399532585),(1991,1153060608935755995),(1997,53332488609865),(2002,120401758355460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755309 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1424c804f0065 0x1f5c59c837e801f 0x2c1e485890842 0x24002849f093a) (w 0x114006404f8c42 0x68408c806a8133 0x1ec43fe83c9008e 0x1424f849d0016)) (q (w 0x31da035c0590132 0x2d5c08c876d040a 0x1ff41e480470872 0x127400584130f62) (w 0x2640028009093e 0x2643e3805900d6 0xdcc06b8032808f 0x120c25583cf1356))) (q (q (w 0x2c18884530932 0x24002849f093a 0x26400d4033808e 0x127400580331882) (w 0x6e0048005093e 0x2c3fe80550049 0x26400d849f093a 0x1ff2019c0050012)) (q (w 0x310401940478792 0x1424f849d0016 0x14c46b340338012 0x1e442f85550fea) (w 0x72c327890b0fee 0x2c00387fd004a 0xcc00d849f093a 0x16400280090132)))) (q (q (q (w 0xcc00d82bf009e 0xdcc0278240800f 0x12ac1e78a3f1356 0xcc00d82bf0906) (w 0x2c003831108a6 0x24002849f093a 0x1c00787b0800f 0x21d43fe400f8132)) (q (w 0x11c04c8007001e 0x26424f849d0016 0xf543fd400f800a 0x19b43fe86c50792) (w 0x19fc393803b08e6 0xe2c24184a90956 0x3c34f8f0d0016 0x2424e8099000e))) (q (q (w 0x104c61f8005093e 0x127c24e800b0012 0x31043f94007800a 0x127400580090132) (w 0x1424c8007093e 0x1e6f2880e800b 0x2f6c00287a1101d 0x6e1ab8524801f)) (q (w 0x202a012c4ab07a2 0x1fea007c00f0f42 0x3c2f187ef0a3a 0xce14d87ee801f) (w 0x2aa2012c48d0049 0x203a023c0050f42 0x2032027c005069a 0x1643d9823d1786))))) (q (q (q (q (w 0x1964147825e80ab 0x1f2405d805480d7 0x11c5bf8707009e 0x1f1a023c00f0f42) (w 0xd343ff404f869a 0x3143d84055800a 0x1ff402a80798f8e 0x3c2c48005008e)) (q (w 0x1c7cd8928801f 0x1401e84e1004a 0x1ca2003c00f0bc6 0x14003880f023a) (w 0x140078033001e 0x3e6b28cc6800f 0x22a2012c113149d 0x1b43fd4033840a))) (q (q (w 0x56a023c0070f42 0x5f44c0405589d2 0x314027409983f2 0x143ff85890ffa) (w 0x11e02387a10f62 0x13e1088e450425 0x28fc00584c700e9 0x23418c83c11882)) (q (w 0x60a03ac4130b02 0x13142f4850b0a76 0x221c73f800a811b 0x14441040a78a76) (w 0x195c05880fe80a3 0xa62056cc010a5a 0x32c00540af9366 0x32632b80ab03ee)))) (q (q (q (w 0xaec6f180f300e5 0x1ce02c80bb03da 0x1c6c5ab89ab00e9 0x32e2fd841308a6) (w 0x3ae0ea823d1691 0x1c4089859f05f1 0x76c059804b04fa 0x16411e81ef0176)) (q (w 0x124c24b8a408097 0x13dc27980708167 0x1c602c81ed047a 0x8f4116802505d5) (w 0x137c005402580b2 0x5aa079c455089a 0x16414140f980b2 0x47e02c879881ff))) (q (q (w 0x2a0a09ec059118d 0x1643f2414180b2 0x55602c885682a7 0x27a20b0c0591775) (w 0x1646f1416380b2 0x5a602c8ea482cb 0x110a0b5c0591cf1 0x16478d417d80b2)) (q (w 0x63e02c8a20831b 0x18320d0c05903b5 0x16417941a380b2 0x6d602c82d28357) (w 0x229a0dbc0590585 0x16413141bf80b2 0x74e02c84a68397 0x24a0ebc0590999)))))) (q (q (q (q (q (w 0x164078409380b2 0x76602c81d881e3 0x94a0edc05903e9 0x1640d841dd80b2) (w 0xc602c80308363 0x504178818902c9 0x16632e84090182 0x35c0a68a1318e1)) (q (w 0x114405980c88283 0x256c0aa8c288313 0x78e22a865703ee 0x26020f2c33d0d81) (w 0x52a0f4c1f91152 0x3584674411b8236 0x381c0ae81d28297 0x131419685f90232))) (q (q (w 0x27cc04e892482bb 0x232470382b103aa 0x17e408c8379098a 0x7ce11e80f0813b) (w 0x131408c832d0a01 0x5ae0b58b4083eb 0x80e78f83ef0015 0x30d2103cf490951)) (q (w 0x3ac2104cbc10ba2 0x1224312417182e2 0x17e40fa42158aba 0x1cc43978721042f) (w 0x8762468e588433 0x178c10980db0285 0x1354116c1ed0457 0x46411e821d122e)))) (q (q (q (w 0x20dc3ea87bf0bf2 0x8761a6835117b6 0x4424380cf0d89 0x178c5d38bcb126a) (w 0x57441981190bf2 0x87442287c31076 0x2c1d48026819f 0x10dc4198f8f0022)) (q (w 0x1c2108081010e 0xf7c2f18847103a 0x1ce41a881190bf2 0x392c4228bcb0906) (w 0x33c33187d9126a 0x20ec3e185f90232 0x462f1821d108a 0x2652013cadd0df9))) (q (q (w 0x5c263848d1182 0x2ec351807300e2 0x1ce2fd823d051e 0x135403980270e69) (w 0x245c1e783d907a2 0x1efc4218819000e 0x17b42768bdb0faa 0x41a039c34d06a2)) (q (w 0x2f2c49a803d0906 0xd440038413108a 0x1cc3e1881d0bf6 0x7e411540118022) (w 0x10438581ed0466 0x24411e81190bf2 0x208400887b7104a 0x67c27a40738022))))) (q (q (q (q (w 0x2dc3628b4707b6 0x1b84733848f0922 0x209402085570bd6 0x1cc09787cd047a) (w 0x11400887b71052 0x1ce00287b48023 0x1ea040c1250f95 0x363c0404087800a)) (q (w 0x2f2c241881b00e6 0x1440c8011000a 0x4400288110022 0x1ce2fb84048023) (w 0xd62048c45117c5 0x1cc048832f149a 0xbc03b86fe819f 0x1de22884210cb6))) (q (q (w 0x18c1eb804d0c79 0xd2408c823d0182 0x1dc41c87c10e2a 0x24426f83c10016) (w 0x33c1e783e300e6 0x982031c41308a2 0x1da031c063024a 0x18c00840778082)) (q (w 0x16c4777820c80c7 0x3c1c186968123 0xc1419a40918122 0x1afc0488491091e) (w 0xbc3e1866d0ce6 0x91c3e84091807a 0xf4c1ed801a819f 0x178c1d0803d0122)))) (q (q (q (w 0x1714116401b8022 0x191c02084290e2a 0x203408c823d02ba 0x33c00d88390f82) (w 0x18c00883510bc6 0x494090401b824a 0x32dc67d8847005e 0x6e008801b0bd6)) (q (w 0x202031c02f0fb1 0x6c040c81b0f3a 0x1e743e5401b8022 0x6e022801a8123) (w 0x178c01e8f731df1 0x178c01e8000820f 0x155c2f6810700aa 0x1c441064001824a))) (q (q (w 0x155c083c1710732 0x16ec1aa84ee824b 0x155c2f6819f06ea 0x6c2ab81070002) (w 0x6e67484f08003 0x15410885c303f6 0x206a083c5ed0bc6 0x18c3e140918122)) (q (w 0x1f0a031c03d024e 0x18c423412f805e 0x1fa2000c0110002 0x9c2031c5e300aa) (w 0x2020aec0911802 0x60008011000a 0x2a2040c02f0f7d 0x1efc08c8e070322))))))) (q (q (q (q (q (q (w 0x1f542fb84c5065a 0x1db210ec0050102 0x11442098d2b189a 0x11fc4388536845b) (w 0x104421584cf0736 0x202c14583030386 0x8744178d25045a 0x1cd42f188370946)) (q (w 0x210c04087d5032a 0x206402280010022 0x93c05440818002 0x1f54002884511f6) (w 0x204008881900c2 0x17fc0cd40018002 0x17ec50640118b7a 0x16a42b8817c8103))) (q (q (w 0xd7c32c8917079e 0x10437f81eb03e2 0x43db87c10f76 0x1f3c0e188d28337) (w 0x70e2f182711266 0x2b41428d210271 0x82c3d9413988a2 0x1ed43e08d9f0272)) (q (w 0x16241a8819b0946 0x3440a419b8002 0x66440e421d9076 0x20a4023881c8333) (w 0x1f0a116c009101e 0x1f0a006c7b5001a 0x3211ac7b5000a 0x9c398400d8336)))) (q (q (q (w 0x2e9c1ec8f230342 0xd4411e8659122e 0x9c1a687d0804f 0xbe2013c8211072) (w 0x24ba0cdc11906be 0x4642f183890132 0x123438081f1048f 0x9260cd87cd0082)) (q (w 0x130426880db0711 0x7d42808531103e 0x6cc70e835b0c3a 0x269c47d82a704ca) (w 0x17ac2f18249069a 0x9c1af811900e6 0x4013819b083a 0x440244027801a))) (q (q (w 0x7c447d8d09048e 0xd3417c87ca8023 0x205408c800106be 0x9e00680271022) (w 0x94401789d90fa1 0x2bc4c540499072 0x432b80ad0a5a 0x120c204875e815f)) (q (w 0x114402082470e2a 0x2bc19888fb0366 0x1cc08c862104c2 0x7c600080490336) (w 0x24cc49d82650385 0x387430d41c384e2 0x70c4d382a704ca 0x17ac1a88657002a))))) (q (q (q (q (w 0x41af81190336 0xa2400887148387 0x20343eb81950082 0x178c0cd81f10386) (w 0x128c2f580010b12 0x4600680270092 0x14f476282651d95 0x204c39581690322)) (q (w 0x206c1a78e4b0cae 0x46400885f90122 0x42f180270092 0x105438b4011801a) (w 0x108400280290082 0x206c049881c804f 0x874116835f004e 0x1440a402786a2))) (q (q (w 0x36441940499076 0x195c0578015101e 0x46440e88470336 0x9c02481b10bf2) (w 0x41a8800d0022 0x211c002881a801b 0x16402087148023 0x9e0f7823d002b)) (q (w 0x1f2a006c0450019 0x20a2020c7d9000a 0x9202cc811000a 0xed4390402582ca) (w 0x19640f7848d004a 0x1aa049c00107d2 0x17f437f8629053a 0x24c1478c2301d6)))) (q (q (q (w 0x12345bf85ed02fa 0x1ae0008659001a 0x1cda003c0070b5d 0x5a049c48d076a) (w 0xe3c0388a950066 0x24c052804b0176 0x1f0466d85fb047a 0x17b4000806b1036)) (q (w 0x245c1e78aab174e 0xd4400680070842 0x170c63d80988067 0x17b42f1804f06aa) (w 0x4741c78a950556 0x108401987cb0f5a 0x2aac48b8ba7000e 0x342f68351091a))) (q (q (w 0x961f48024800f 0x362c3e687b703de 0x1e0008007104e 0xbc09c820b04e1) (w 0xce0008dfb06a2 0x401980270f81 0xfea013c0070122 0x1d2019c5ed06a2)) (q (w 0x57422880ad1a56 0x1eb42fd803304e2 0x2446fd80270fae 0x342768001000e) (w 0x7bc0128234800f 0x1c00880411672 0xd92000c0010b12 0x29aa003c26703f6)))))) (q (q (q (q (q (w 0x9b44d34025849e 0x1a1c07684f0804f 0xb243388193032e 0xf40548e351746) (w 0x3468485ed0bc6 0x1b0a000c0450002 0x3cec56e8b7912e6 0xce19c8016801b)) (q (w 0x12e2fd82051aad 0x1eec3da82d70f71 0xb5c386406b8f62 0x1c638287090e1e) (w 0x8f415d865f0341 0x188456e821900d6 0x2a54038829d0946 0x16642ca8aa50aaa))) (q (q (w 0x30e45bc893f039e 0x1a7434d85eb0b12 0x245a038c6930d42 0x17ac579807107ba) (w 0x1d678784f480e3 0x24e40f802f1061 0x164c2ca8067039d 0x19e34986a11872)) (q (w 0x198432d80bf013d 0x1f043db87b50e42 0x144398409f8f62 0xbc41040519072) (w 0x1ac04982171072 0xe40e780748153 0x2a42aa80670cda 0x1c434986970d42)))) (q (q (q (w 0x1d61548b4680cf 0x1c403380a90aaa 0x12347a940678bd6 0x84a054c55f00e3) (w 0x15c2df85e319ce 0x842033c5eb00ce 0x2be2f181fb04d6 0x1a7434d8b791ea1)) (q (w 0x3b2205dcbd5015e 0x2ec06cc5e302b6 0x19c2f58af301d7 0x7ec07540ed8002) (w 0x2602075c5e30422 0x4763f0855b0a56 0x19b43b785c30fc1 0x83209cc0af0d2e))) (q (q (w 0x1f8407481fb02b6 0x6340f0822a81d3 0xe2c04f823d0232 0x18a424780e919e2) (w 0x17ac06c81fb0c02 0x335a04fc55d0272 0x3a404f804f03f6 0x204204fc1390bc6)) (q (w 0x27c02840d98122 0x3b400080670272 0x189c05b8624813f 0x4e402a82110b7e) (w 0x200a05bc5eb0bc6 0x27c05b40e984e2 0x84204fc00100ce 0x1b0c2df86a904ee))))) (q (q (q (q (w 0x178c530825d152a 0x164a05bc1570bd6 0x3b62f18533170e 0x19c3f0849119e1) (w 0x16ec2ff839301da 0x157c02b82ab0b7e 0x42f58067013e 0x1ffc440883280cf)) (q (w 0x8d40ed8119103a 0x1ffa04fc0110092 0x203a076c1db03e6 0x4e640e87ff0e36) (w 0x364002812f1051 0x3b411a412f8022 0x44024809f0992 0x21fa033c00100ce))) (q (q (w 0x15204fc7d1098a 0x265c07580950aaa 0xde42f5809f0f9e 0x1f2c3e887c7067a) (w 0xdc202ac0410176 0x11544dd809f81a6 0x152075c33d06f2 0x1f1c07587cd0152)) (q (w 0x19c3e887cb0082 0x3ac40f40558002 0x1ac10b88130fea 0xa9c08e866c80cf) (w 0x1c0ca805100ce 0x239a035c55d0aaa 0xa9c3368627003a 0x1a5c03585eb0bc6)))) (q (q (q (w 0x204a035c34d000e 0xa208ec833000a 0x1314015825511c6 0xb240d9811d065a) (w 0x134c0fc8237053a 0x7400f82130fba 0x4642f18167024e 0x238a0abc2350bf2)) (q (w 0xcb42628e0704aa 0x19c08e8237035e 0x84c3ee84d303f2 0x178c093801d003e) (w 0x8d42fc81190b12 0x1ac008804902ae 0x1ae0dd8a4a80cf 0x156000805500ce))) (q (q (w 0x20e43e880c50f75 0x55e310800100cf 0x5763e3819b0f61 0x3143da41679356) (w 0xf340b381698f96 0x1540ab86210002 0x1f240cd87b282cf 0x55c00083cd02ce)) (q (w 0x66c3e0416780aa 0x41e681670fae 0x3b020abc05502ae 0x22144a284ad0042) (w 0x1a5a010c88d08f2 0x17ac2f18af308c6 0x15941f08d3e82cf 0x178c0b38aab00e2)))))))) (q (q (q (q (q (q (q (w 0x66c3db415782ae 0x19c0ae80eb0f9a 0xf34310815701b2 0x8d20abc0550002) (w 0x55c02480410336 0x55e02a8001079a 0x1fec40c80eb1049 0x2b418687ee82bb)) (q (w 0x178c3fe87f30e4e 0x240c70e835a815b 0x9940f187b70232 0x23ec4d382a70366) (w 0x209a0b3c35f0bd6 0x654056816708ca 0x3fa056c15d06be 0x195c02e8cef0ae2))) (q (q (w 0x9941ad85a882cf 0x181447d89a70366 0x195c47781670016 0x204408c85f90806) (w 0x1fc440d872b0f6a 0x1440ae835f015a 0x1540008195069a 0x14422415d82ae)) (q (w 0x3fc1ad41679032 0x14bc48185d10e72 0x8d408c837b1c96 0x142fb87ff067a) (w 0x5f6024835f0bc6 0x1240be80b51039 0x55c0ae801102ce 0x202a02ac0550002)))) (q (q (q (w 0x14205ac7fb03ce 0x1eca028c195069a 0x3143d941578a36 0x16fc027415d8f92) (w 0x1554312839300e2 0x35d47628c17091a 0x142f180c50cb2 0x20120bec3cd0bd6)) (q (w 0x114c5ab415782ae 0x2a44148418d8826 0x5c00c818d100e 0x8f441084f70096) (w 0x1f44033842502ca 0x1eec41c87f7000a 0x64413682ca8323 0x1f1a0c8c16d0732))) (q (q (w 0x5b401387b103a6 0x1540c880050ffe 0x24c3e741978002 0xbf446f819b8f72) (w 0x39c0ab8bd31276 0x39e139820d01b6 0x5f20abc1650949 0x178c3d687b3057a)) (q (w 0x5f62468ccf06f2 0x2642aa804f0725 0x12340be8119012a 0x39c1bc814f0bc6) (w 0x12fa027c191067a 0x26ec32d80bf01a6 0x2663db87ad0e42 0x17640ab80eb0f99))))) (q (q (q (q (w 0x13c04c811906f6 0xde42fb816d01ce 0x26ac0138191067a 0x402a8191032e) (w 0x3b46848040809f 0xcf402782350a36 0x402a8191032e 0x1f5c56080ac809f)) (q (w 0x13042aa81570472 0xdec04a88310bb2 0xcf43e081190a36 0x13c3fe801106f2) (w 0x42f181910bee 0x3c2027c05502da 0x5a411e8589013a 0x188401387b50f96))) (q (q (w 0x71416540958002 0x3443e5881904da 0x25440e88e303b6 0x1fc402a816d0f6a) (w 0x206c02788150002 0x3134065404f809e 0x114c0c688bf002e 0x15600087f70826)) (q (w 0x208402a806d100d 0x13c3e88067084a 0x14400087bb000a 0x15605480ba80a3) (w 0x19b42ff83750d2d 0x40c01d820700cf 0x15404acaf3091a 0x1fcc00280c50bd6)))) (q (q (q (w 0x13c21087b1005e 0x11c3f740998002 0xbc3f98099008f 0x1f1a04cc0010f62) (w 0x13c0008099041e 0x2762c4896a8133 0x145e9805502b9 0x36c17e88de815b)) (q (w 0x10344a2842b0f72 0xebc03886968177 0x1b45b98071959e 0x11dc2388af3122e) (w 0x43d9803f0176 0x85477140bb8bd6 0x2fe10685bf03f6 0x31403685eb0129))) (q (q (w 0x1c204ac0050002 0x2af40368b73199e 0xfc5798917091a 0x2b405d80950f92) (w 0x1ee2038c5eb0002 0x113433081770ec6 0x2563d687b70cb6 0xb400b831b06d9)) (q (w 0xe8c46483bd078e 0x207c26282d70a1a 0xbc062858909fe 0xdc2016c33d000a) (w 0x48422a85110806 0x1c404a802d0f9a 0xb619e80011356 0x35a202dc05b014d)))))) (q (q (q (q (q (w 0xb400380719dca 0xb602780510132 0x3144d5806d101d 0x143ff87d9025e) (w 0x38c4b84095846a 0x311407f805b023a 0x59c358851105fa 0xfc0ca87390086)) (q (w 0x1ffc11a89ab101e 0x211202dc0050092 0x4a402d40438086 0xb40248095057e) (w 0x3532016c04f0002 0x53c0e081110076 0x358c3e3404981ba 0x43d88049018a))) (q (q (w 0x3143e7405b800a 0x5e43ef80958f72 0xf340ae808d041a 0x37400289ab0092) (w 0x4028805b1ac6 0x102028c02d009e 0x8d402480c51ac6 0xb4002800100a2)) (q (w 0xaac05c402d809e 0x1a0434b86c5012e 0x2dcc5798abd199e 0x17ac0028bd316e2) (w 0x1ff44d5880d0022 0xbf41b540518002 0x10ec41880e305da 0x26ec01a80d30b12)))) (q (q (q (w 0x14028882708aa 0x26ac40687c1067a 0x13c00087fd1072 0x1892028c02d0fae) (w 0x20c416b855516e2 0x16fc0bc88270fbe 0x124109820d006a 0x143eb805101ba)) (q (w 0x1f042f180110bd6 0x13c00087fd1072 0xb4008820f005a 0x19c66a402d809e) (w 0x2bcc081803b199e 0x188402a8c7f1556 0x5a402480d90bd6 0x13c01680010c42))) (q (q (w 0x84c05f89448093 0x122028c5e30bd6 0x13c06c816900da 0x83c01686210002) (w 0x5bc03d4049809e 0xb40278049103a 0x18da016c02d1036 0x123408182df199e)) (q (w 0x143ff87b1018a 0x152024c7f10f8e 0x32c390404f824a 0x494054810680b7) (w 0x19e0168557009e 0x2aac336847b0d89 0x17b458a876f15ba 0xf3410f80950986))))) (q (q (q (q (w 0x9d448b407b800a 0x16c6268c0d037e 0x19c1e680d700f6 0x4016804908a6) (w 0x1ee05280ca80b7 0x22fc03d859d0e71 0x16c0208235018a 0xb4024841308a6)) (q (w 0x41a02dc0050002 0x672046c557024a 0xf5405b89b70666 0x494046819f07ba) (w 0xe3a046c04f0bda 0x123448b81031202 0x174409f40979556 0x28e204cc5e30306))) (q (q (w 0x11c452d861d04ca 0x356c2148427072a 0x174404c85bf0b8a 0x178c04a853b0306) (w 0x1ae40d340a5879a 0x11dc56186990d22 0x17b456f8b15163a 0x35c05280a78986)) (q (w 0x12403383cd02ba 0xb402d80050002 0x203c28e80c48093 0x16c0248041046a) (w 0x12600085e3000a 0x18840b4804f012d 0x124000802d0842 0x6642c4834080b7)))) (q (q (q (w 0x1ed411e805b103a 0x1f2c01684ed0bc6 0x2340b4405b8092 0x12402d8009103a) (w 0x25a024c02d0002 0x365402a405b8842 0xb4024805b00ab 0x2b941cb8b0c80b7)) (q (w 0x87c04a806781c6 0x178c02d83cd00f2 0xb402480870842 0x27409c405b8002) (w 0x1ec06288bf0e72 0x1ffc020823508a6 0x21c210841300b6 0x25a02dc0010092))) (q (q (w 0x20740b4807b80aa 0x4210808700b6 0x12202dc049005a 0xd9203dc02d00f6) (w 0x2a442e18131039a 0x38407185570276 0x1ec028c12500a2 0x4016804900aa)) (q (w 0x29428b809480f7 0x7ec15a4087879a 0x33e43ef820d0612 0x8404380e315ca) (w 0x24023807b02ba 0x4016804900b6 0x200402a80508043 0x203c03680c4808f))))))) (q (q (q (q (q (q (w 0x240108041046a 0x86000804900b6 0x1ed440e80470189 0x16c00480210f96) (w 0x8601680010092 0x313400b4047869a 0x104c2298863117e 0x124186880e8093)) (q (w 0x1ffc11a81950e72 0x42f18005008e 0x45c6b940498042 0x136c5ec801711c6) (w 0x83408e81f904ca 0x7400f88cf0426 0x1fc42f181270032 0x5ac40c881d0c06))) (q (q (w 0x6543da872b103a 0x76004881c8033 0x402480470032 0x840b78021005a) (w 0x1f1c12c87f28033 0x8f428480c4803f 0x79c22987cd0f6e 0x86310801f0bda)) (q (w 0x178c2188e0312e9 0xe4c155810e808f 0x69c2b084911396 0x1a1c34786b9008e) (w 0x178c1f086710006 0x8407480498bda 0x11e67180468043 0x362028c5e31df5)))) (q (q (q (w 0x28fc40f40218042 0x1edc062858909fe 0x188400f81e70f9a 0x1a6c2b184f080b7) (w 0x4b46c186710b82 0x178c0578d950076 0x36402d80e90bda 0x1c7c491407b8042)) (q (w 0x130c0728cf91536 0x3a46ca80af00f6 0x1ee01080d900b6 0x10fc49d86b5061d) (w 0x25d2043c15b0d36 0xc9204bc5e30862 0x17b42b1810d0556 0x145c29d8098813b))) (q (q (w 0x189c2ab83cd012a 0x21c0fd86010552 0x188400f809701ba 0x1ec01d85ed013a) (w 0x8406c805b01d2 0x8340fd852280b7 0x1ec02d80e319f2 0x8601085e3013a)) (q (w 0x8402dc12f0081 0x23ec15281d08043 0xcca01cc039054e 0x1ee00d8ca10ac2) (w 0x1a4c3508ce90071 0x1c34d8671000e 0x1af403d4007804e 0x9e349868b0d36))))) (q (q (q (q (w 0xb400c80070041 0x6401080250002 0x11a003c02d0002 0x2062012c5e307c2) (w 0x2043fa4039869e 0x82023c7ef0f62 0xb400c8007041e 0x79c40740078002)) (q (w 0x1ee00287ff1052 0x2c42e682990141 0x3541e482e30c22 0x3ec0c580d3096a) (w 0x31f4447858f0c9a 0x20443f88457103a 0xd2c03dc07b003a 0x2062768021057e))) (q (q (w 0x115405e8e130085 0xfc3ff88290e2e 0x204004881d0e72 0x1c03d8421032a) (w 0x400c8021057e 0xf32003c02d09da 0x663fe821f011a 0x35c1978c7b0291)) (q (w 0x1ff402788430896 0x1182010c5fb0bda 0x2dc4555820703d2 0x8f42fd8021162a) (w 0x6441884c30f82 0x17b431085e30fae 0x1ff42298413005a 0x66003880d0002)))) (q (q (q (w 0xf344b580550e6d 0x1f0445f821f019a 0x863fe84530826 0x6401080671061) (w 0xb400085e3069a 0x1c40d8007101a 0x405380248033 0x1892010c019005a)) (q (w 0x962b1810d0b6a 0x10e04b80dd010d 0x94021852300a1 0x188401d8b71001e) (w 0x83c2f685e317a6 0xb400080190042 0x79c40d400f800e 0x18a00cc8270ffa))) (q (q (w 0x862ab85ed024a 0x3c00080191019 0x2bc6b44019800e 0x1f5c01a81250042) (w 0x12404e820f0f82 0xb400788270032 0x1c00880070002 0x1fc400287fe8003)) (q (w 0x3e004880e800f 0x663e380350f61 0x863da81e70f65 0x9616c81a50b0d) (w 0xa82016c4550875 0xd3400840438002 0x17ec022805e8093 0x206c0f387fd0f82)))))) (q (q (q (q (q (w 0x40248827057e 0x206c0eb87c08093 0x12600080490fae 0x114c19d833f06dd) (w 0x13e0008317082e 0x2422028c1d501f1 0x1eda02ac0010476 0x15411a805f83d6)) (q (w 0x174430e87a7027a 0x14ec1958c350b96 0x18e00080f70312 0x145450b8083002d) (w 0x40fe823b0b66 0x3477b8ef080cf 0x41430b87210376 0x128c1ef86630956))) (q (q (w 0x3600082bf0f7e 0x3c3417083db1f49 0xcbc1a282df06b2 0x213c2238073007a) (w 0x2cc17e831d002e 0x34ac2288cc10106 0x104c00687b71802 0x43df8235000a)) (q (w 0x1dc5ed87b6801b 0x1efc11a800d0f5a 0x13c03180670f62 0x289c162400d8092) (w 0x1f2c132813d0226 0x1ed44bb823b0626 0x402480f7001a 0x22fc1018144801b)))) (q (q (q (w 0x310418b841708a6 0x1e2027c0010826 0x1c0028589069a 0x108426480470fe6) (w 0x18e024800d009e 0x28ac1ee81711871 0x35846308ee51596 0x19e2ab85eb0392)) (q (w 0x1fec03381d70f8d 0x1ec43f987f700c6 0x13c0038047120a 0x400684210992) (w 0x32023c00d008a 0x11c10f87f1008a 0xdc63f86e0809f 0x8c40a80670f96))) (q (q (w 0x3402788190992 0x1ed40008621008e 0x1a9400b4063808e 0x10c113810109ba) (w 0xc5c0fe808909b6 0x6e439540438002 0xf3c1ef87f10086 0xb24132829d1576)) (q (w 0x17d430181c91596 0x193c2be4043903a 0x10c3e580370346 0x1ed401181fd0bea) (w 0x13c40c8063103a 0x40238049001a 0x2246248b4e8087 0x14c4515404f8002))))) (q (q (q (q (w 0xc5c6248bff139e 0x18e00080390392 0x151c07d82030185 0x22c4e7881d002e) (w 0x31245ff8063060e 0x13c5a7831708ae 0x1e743da8023102a 0x11c021881101b2)) (q (w 0x360008049001a 0x822021c00103ad 0x407b86570656 0x41408c4e808f) (w 0x13e4ac84e48093 0x18e10080830449 0x18a033c0b51031 0x79c08440638002))) (q (q (w 0x1e2a039c00108a6 0x1de29d8c350ba2 0x13a03cc34d0469 0x3dc0a6817f0302) (w 0x1e843d8404f8002 0x1eb43e087a702be 0x403c800d0f66 0x534027805080f7)) (q (w 0x3dc143822103fe 0x13e000823f0676 0xf9402783f70959 0xcec11f81230dfe) (w 0x1ec09a87bf01ee 0x3403c87ad0946 0x1ec3df806d0002 0x882028c00d0f66)))) (q (q (q (w 0x411240798002 0xde000803680f7 0x8a2040c001044d 0x404140878002) (w 0x226000821a8107 0x802045c0010115 0x40fe408d8002 0x25e00081fe812b)) (q (w 0x1e9a04cc00101f9 0x4149409d8002 0x29600087e68143 0x21da053c0011091) (w 0x408f40a98002 0x2be00088a0815b 0x2422058c0010279 0x44ac40b38002))) (q (q (w 0x2de00086cc816b 0x263a05cc00112ed 0x457540bb8002 0x2fe0008874817b) (w 0x26f2061c0010d3d 0x445240c58002 0x33600088aa8197 0x2752068c001138d)) (q (w 0x408240d38002 0x37600089de81ab 0x27d2070c00102c5 0x44fc40e38002) (w 0x3b6000872481cf 0x63a078c001143d 0x445140fb8002 0x3fe000863881fb))))))))) (q (q (q (q (q (q (q (w 0x8a080c0011765 0x447540238002 0x41600081aa8207 0x5ea083c00105e9) (w 0x402941098002 0x43600082da80a7 0xa1a03fc00100fd 0x433a410f8002)) (q (w 0x21600080848223 0x8fa07bc00101ed 0x40e5411d8002 0x48600083ba823f) (w 0x8ea07ac00101e9 0x407741238002 0x1be000806e81df 0xd72092c0010625))) (q (q (w 0x40c341278002 0x4b600085b28253 0xc2097c00103b9 0x69407c40018002) (w 0x1241118e6b015e 0x21400b40318cae 0x1efc02387c08093 0x2b62023c0510f6e)) (q (w 0x1443db87bf0062 0xafc02381470f82 0x6b402282588063 0x1edc3df87ad0f82) (w 0xc6018804700a2 0x13c19d80e7011d 0x7c3fe4047801a 0x7140dd81a8803f)))) (q (q (q (w 0x38fc47d82a70922 0x234023404f8aae 0x2740438079016a 0x11e07b811d0f82) (w 0x1eec023804f0f59 0xc42c48351005a 0x1443db82350012 0x52c152402d801a)) (q (w 0x9543e040478aae 0x25c015811501f2 0x131419684350102 0x6ec13280470f76) (w 0xa9c4d381b3038a 0x32dc01880f711f6 0x342015c00d0012 0x1f0404e80790baa))) (q (q (w 0x1edc01587ad023a 0x8d401680f700a2 0xac56480308057 0x2dd4330402d846a) (w 0x1f0404e865b089a 0x1443db802d0f5a 0x1ec4022802a805b 0xb42015c7b5005a)) (q (w 0x48c0928265012a 0xb601585fb0056 0x72018c0b90f95 0x494132800d134e) (w 0x152016c02d0056 0x2c43eb40478bf6 0x4942fd812f008e 0xaa023c02d0056))))) (q (q (q (q (w 0x11c01680f70062 0x200a016c0471036 0x34000880f069a 0x4407813718ea) (w 0x6006880d1016 0x165c51581710aed 0x13245658ee51ac2 0xac0118cfb0392)) (q (w 0x155c016800d0012 0x344038001001e 0x2f2000c02b0046 0xc62468af30cd2) (w 0xfd42d285170309 0x11e016838b19da 0x11c41085610d89 0x5642aa848f1cfe))) (q (q (w 0x2dcc038853b1ac2 0x119c01888250e16 0x30c413281b3037a 0x3b9415389a711f6) (w 0x4310802319f6 0x2d7a018c02d0056 0x214a023c02d0ce2 0x2642d280f9035e)) (q (w 0x1c5c1228077080e 0x6f40e380471b02 0x17ec01680950366 0x11e28b853b0056) (w 0x5d4099810b18ed 0xb2c257829d00a3 0x2545b980470592 0xb400680090076)))) (q (q (q (w 0x1e8400340478056 0x40b38011008e 0x6d2000c03100b2 0x120c39b83ff13f6) (w 0x1c438a815904d2 0x269c0b98c310366 0xb401582a711f6 0xc6201851708aa)) (q (w 0x1ff4023c0450059 0x145c01240318062 0xac01182231cd6 0x1562fe8242804b) (w 0x1cd2018c6af0061 0x5641348483059a 0x5cc51887fb00e2 0xa9c47d89a7008e))) (q (q (w 0xc60008031005a 0x59c00880251ee9 0xb4000800d0012 0x25402840018062) (w 0x724164829d0596 0xb244b2802d0056 0x601680010392 0x440d80390c69)) (q (w 0x2b24000800d003a 0x4006801d005a 0x1f2402188008003 0xc6000802b001a) (w 0x204440c81071035 0xac2e485fb0f96 0x1aaa01cc001005a 0x2dcc39186c50ac2)))))) (q (q (q (q (q (w 0x2b7c29d8669199e 0x1f343ea87d7091a 0x8c67d802d0002 0x11e2f086210056) (w 0x1f42028c11f0055 0x40158023008e 0x1f3201cc03900a2 0x10c000802d00da)) (q (w 0xac0168039018e 0x11400c40398062 0x40168025008f 0x402887d50fae) (w 0x9601585fb0c42 0x1f1c6c1845505cd 0x13243e8803b008a 0x17ec2f080230002))) (q (q (w 0x47c01680250056 0x4048802b0bf6 0x102011c0310072 0x4015801d0086) (w 0x5a000c00d0046 0x5a006c0fd0196 0x1ea011c0830116 0x3fa012c08b01ea)) (q (w 0x4b401280170106 0xae2fd80950246 0x204403987f3008a 0xb602f834d1006) (w 0x1f343e580c30055 0x402f802d0f92 0xc631a87ca805b 0xe607180a9002d)))) (q (q (q (w 0x1060968123104e 0x9a4013835300dd 0x2e8c0b984c30d8e 0x46414e8821058a) (w 0x1cb408182310216 0x17ec04a81230082 0x9e000881f0bd6 0x106153817300e1)) (q (w 0xccc363404382b2 0x114339812b0d7e 0x159c18484c309a6 0x123c37386c500ea) (w 0x23ec5b980410922 0xec2f085eb1592 0x207c020c0431dca 0xb402f834d004e))) (q (q (w 0xe43eb40278002 0x1c8a01cc12d0246 0x1f34061803917a6 0x402f802d004e) (w 0x19642a740278062 0x404e80cd0c3a 0x2f8c45b80dd01de 0x47404e80fd037e)) (q (w 0x1964093402d831a 0x21a018c09d03de 0x14600b803981ea 0x17ec096812f0019) (w 0xb2006c11d012a 0x332016c4531882 0xc414e86290bfa 0x12345ed87bf165e))))) (q (q (q (q (w 0xafc3e0802d0f62 0x18da016c00d0bd6 0x17ac2618503162a 0x5c045803880bf) (w 0xb601680268073 0x2542fd81291aad 0x444028406d823a 0x203403687b280a3)) (q (w 0x5a016c027005a 0x47407780f50096 0x343db404b825a 0xe607e8038801b) (w 0x9c016800d1005 0xb600080c3001b 0x200c3db80730309 0x2aaa006c00d005a))) (q (q (w 0x1fc024402d8766 0x1f04096804b010e 0x1084016811d021e 0x3d41f68e54805b) (w 0x34c0a681550016 0x7bc32c80d713ae 0x46a024c001023a 0x1bfc3dd81ed06f2)) (q (w 0x1446678e9f00be 0x2741a880490f7e 0x38c246806d0f72 0x12a2024c001023a) (w 0x1234034804907ee 0x34210802d00da 0x2e4413402d804e 0x9c01687b70096)))) (q (q (q (w 0x12600080c2805b 0x146185892701c9 0x123c5888b3319e1 0x2dc14e88d50922) (w 0x36c02889c10212 0x1edc2fd88270172 0x17840168049103e 0x42f58027001a)) (q (w 0xf742398d6c801b 0x245c5ed8aab07aa 0x205440c84c30aae 0xe40b28f450062) (w 0x1cac40d809d0252 0x47440985eb021a 0xb600080950186 0x1c22024c00d1035))) (q (q (w 0x27408e82bb1d3e 0x4a40b280311032 0xb440080490ad6 0x3440880c30f6a) (w 0x3600080270c42 0x44c08b80b10071 0x3c40ec40278246 0x34a40f1402d83c6)) (q (w 0x4409800d01ae 0x32424180428063 0x204c00684550062 0x93c03240318002) (w 0x8c414e82c902e6 0x17ec01887f5018a 0x24c3e78813012a 0x20c400684a30f72))))))) (q (q (q (q (q (q (w 0x1fd40228001105e 0x128c04987cf0062 0x20bc41887b9001a 0x100c5b440318002) (w 0x464081403988aa 0x11400087b9018a 0xc441580390fea 0x44178813001a)) (q (w 0x195c02a86188063 0xbf42654043801a 0x4c0aa8943002e 0x10c02e8531062a) (w 0x23ec4d381b304ca 0xe44038403054e 0x115432b81f703ce 0x79c3d9880d001a))) (q (q (w 0xcbc6de4013801a 0x106c4df83d71106 0x1f04091812d0282 0xe606b845503c6) (w 0x4c020800d1a52 0x2034323806e8027 0xafc3e087fd0056 0x2d8a024c0010062)) (q (w 0x106c1eb80e10232 0x4b409480cb002e 0x404a85fb0246 0x254c03787b080a3) (w 0x12429680510f66 0xc400689a704ca 0x12601880130002 0x2c2429680411e69)))) (q (q (q (w 0x4c00689a704ca 0xb2009c0490062 0x175c019402d8cae 0x79419e8883137e) (w 0x1f5a019c4550a22 0x35c01c802d03de 0x14405980b0805b 0x1f5c3d685fb0246)) (q (w 0x41406082848073 0xbc00a40498f82 0xe408e81ef0092 0x27da00ac02d0032) (w 0x2efc2d385fd0906 0xbfc07d854103be 0xfc22687010016 0x3422a840303ee))) (q (q (w 0x37ec3eb80470bd6 0x2e0068031002a 0x1f0404e805d128d 0x2c0068351006a) (w 0x3400a80470026 0x362005c0310026 0x36c5574013857e 0x16a405385310aaa)) (q (w 0x269c0d98265180a 0x100c32b82a711f6 0x35c2f585df001a 0x8c0a940158246) (w 0x35402088008033 0x1f6a016c00d0cae 0x150c5f2861b08d2 0x1c240218f030032))))) (q (q (q (q (w 0x30c40d9880104ca 0xa9c47d8041134e 0xb400684030cae 0x206c3da80151036) (w 0x4a4070861a802b 0x195c3da81370246 0x114005800d1036 0x2c01880150fe2)) (q (w 0x2c009800b0f96 0x142005c00d0946 0x20643df8013826e 0x210c1a883cd002b) (w 0xf3401880410016 0x34005835100ce 0x2c00a88428033 0x2c00c87fb008a))) (q (q (w 0x5403087d4802b 0x6fa005c00d0016 0x78c03e81b7009a 0x77c05184410112) (w 0x3ec07888cb0166 0x3cc02e80ab0a82 0x25432b845503ee 0x43dc40158bf6)) (q (w 0xd44027800a8033 0xb407587ba805b 0x1ac00d402d801a 0x155c2618d0d1ac2) (w 0x8a018c00b0037 0x3004209845106c6 0x254c0374023801a 0xc43dd80230f66)))) (q (q (q (w 0x17ac00c802d0f62 0x660058ac90002 0x6e00585eb0035 0x20e4011c1190465) (w 0x48c00988310036 0x2b2400085fb012a 0x1ed4009c0190016 0x20542fc80228033)) (q (w 0x25400988130036 0x2b2400080190246 0x128c0cd40138016 0x279c51540198002) (w 0x33a402b81930bfa 0x1f0404e865b00ea 0x155c68689cb0f5a 0x2c00680130032))) (q (q (w 0x84228809a8037 0x27404884a301d2 0x43d687c10cb6 0x10b42e081008043) (w 0x7c4a9828b007a 0x6c3dd802101d6 0x177c04884a30bd6 0x400680130032)) (q (w 0x8609181028037 0x33a011c7af0015 0x42c08c8023055a 0x2c2c4801b0042) (w 0x4c00680910032 0x30450386608037 0x115401f86ff089a 0x1eb4006865b013a)))))) (q (q (q (q (q (w 0xb6022801e8043 0x24425187c10042 0x8600680130036 0x244251815101d1) (w 0x3422a809e8063 0xd423e801e806b 0x1f5c1a3803101ca 0x130c04885fb012a)) (q (w 0x13b412084c70946 0x64197800b0b12 0x14c000800d0026 0x130c57480230216) (w 0x6c04880210aae 0x3400980190016 0x26fc065863c8033 0x16240068455067a))) (q (q (w 0x2b401680950016 0xbc01b88390c46 0x16242518019019e 0x8404a800b0036) (w 0x2e009800d0122 0x2c1c6400d846a 0x17d4471822e8027 0x4440e8129004e)) (q (w 0xac0058123012a 0x28d200cc00d057e 0x99405882c50226 0x17ec091809500a2) (w 0x64004881d108e 0x1f0a00cc00b001a 0x7540a1401b8016 0x18c00b80ad022e)))) (q (q (q (w 0x3c01480250176 0x25400c87d9023a 0x211a00bc00b0036 0x6c00e804b0172) (w 0x643ec80170842 0x643e540178016 0x206a00cc017000a 0x6400b8005017e)) (q (w 0x6600080c3002f 0x2c3ff81e71039 0x6e00580191052 0x66005801900b1) (w 0x1600d80050fe1 0x7e00c81e70f69 0x7c076800b0021 0x64033801b0032))) (q (q (w 0x16005800f000a 0x1400dc045002d 0x3a346198372800b 0x193463e8603014a) (w 0x4200fc00108ae 0x86005881d111e 0x2c4120857b02c1 0x84326801f0142)) (q (w 0x5c0f3881d0022 0x342c4800b0002 0x1fc2002c019000a 0x6400287ff083e) (w 0x6c005800f0016 0x182a007c421000b 0xea44238121068e 0x17ec04a80030026))))) (q (q (q (w 0x130c26385890076 0xcc67d883b1746 0x2c00b8833000e 0x5400840038002) (w 0x1c001803f0e2e 0x31aa001c0170016 0x5c40998b0d1c4e 0x259437380df0a6a)) (q (w 0x2c0e485e516e6 0x2b2c1648005002e 0x20cc00188450392 0x11400080170016) (w 0x1f6400e8019001a 0x24005800f002e 0x16a001c2bf001e 0x400580170186))) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h15 h16 h28 h33 h44 h52 h53 h60 h62 h64 h76 h110 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u11 := (R (R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44) u140 140)
  have u4 := (R (R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44) u140 140)
  have u3 := (R u11 (R u4 (R u1 Z90 1) 4) 11)
  have u68 := (R u4 Z141 4)
  have u75 := (R u11 Z512 11)
  have u9 := (R u15 (R u12 (R u11 Z513 11) 12) 15)
  have u27 := (R u15 (R u12 (R u11 Z518 11) 12) 15)
  have u43 := (R u15 (R u12 (R u11 Z519 11) 12) 15)
  have good : Claims4 f s2755309 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4114 u43 43),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u121 Z1271 121),Z2053,(R u57 Z3118 57)⟩,⟨Z492,Z1533,(R Z2354 u62 62),Z3445⟩,⟨Z929,Z1724,Z2642,Z3903⟩,⟨(R u85 Z1106 85),(R u101 Z1894 101),Z2853,Z4023⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4134,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1336 u122 122),Z2117,Z3211⟩,⟨(R (R Z666 u69 69) u79 79),Z1557,(R Z2432 u79 79),Z3546⟩,⟨Z982,Z1757,(R Z2695 u124 124),(R Z3945 u27 27)⟩,⟨(R u85 Z1157 85),(R u101 Z1937 101),Z2906,Z4042⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),Z4161,(R u12 (R u4 Z159 4) 12),(R u12 (R u4 Z159 4) 12)⟩,(R (R Z1445 u76 76) u124 124),Z2207,Z3259⟩,⟨Z823,Z1608,Z2488,Z3661⟩,⟨Z1030,Z1801,Z2793,Z3984⟩,⟨Z1195,(R u101 Z1995 101),(R u57 Z2926 57),(R (R Z4063 u27 27) u62 62)⟩⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R u85 Z1493 85),(R u37 Z2281 37),(R Z3313 u124 124)⟩,⟨Z897,Z1647,Z2586,Z3816⟩,⟨(R u85 Z1062 85),Z1850,Z2823,Z4002⟩,⟨Z1219,Z2029,(R u60 (R u57 Z2949 57) 60),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4119,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1282,Z2057,(R u121 Z3143 121)⟩,⟨Z504,Z1539,Z2390,Z3496⟩,⟨Z934,Z1729,Z2646,(R Z3908 u43 43)⟩,⟨(R u85 Z1110 85),(R u101 (R Z1904 u69 69) 101),Z2859,Z4027⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4140,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1340 u122 122),(R (R (R Z2141 u10 10) u44 44) u170 170),(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R (R Z697 u10 10) u16 16) u142 142),(R u15 Z1569 15),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3603⟩,⟨Z989,Z1761,(R u101 (R u85 Z2736 85) 101),Z3950⟩,⟨(R u85 Z1167 85),Z1958,Z2910,(R Z4048 u62 62)⟩⟩,⟨⟨(R Z269 u5 5),(R u21 Z1452 21),(R Z2219 u75 75),Z3263⟩,⟨Z830,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2541,Z3668⟩,⟨(R Z1039 u68 68),Z1811,Z2797,Z3988⟩,⟨Z1200,(R u101 Z1999 101),(R u121 Z2935 121),Z4068⟩⟩,⟨⟨(R Z400 u68 68),Z1503,(R u101 Z2316 101),Z3318⟩,⟨Z903,Z1653,(R Z2592 u122 122),Z3823⟩,⟨(R u85 Z1069 85),Z1865,(R Z2830 u53 53),Z4008⟩,⟨Z1223,Z2034,(R u57 Z2956 57),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4124 u43 43),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1311 u10 10) u28 28) u154 154),(R u57 Z2070 57),Z3188⟩,⟨(R Z508 u76 76),Z1543,(R u15 Z2402 15),Z3506⟩,⟨(R (R Z962 u3 3) u27 27),Z1749,Z2679,Z3913⟩,⟨Z1129,(R u37 Z1908 37),Z2875,Z4033⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4146 u62 62),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1390 u75 75),(R (R Z2164 u110 110) u122 122),Z3242⟩,⟨Z709,Z1584,Z2468,Z3633⟩,⟨(R u4 Z1001 4),Z1771,Z2753,Z3954⟩,⟨(R u85 Z1171 85),(R u37 Z1962 37),(R u57 Z2917 57),(R Z4053 u27 27)⟩⟩,⟨⟨Z288,(R u21 Z1462 21),Z2250,Z3298⟩,⟨(R u21 (R u1 Z849 1) 21),Z1638,(R (R Z2563 u52 52) u178 178),Z3691⟩,⟨(R u21 Z1045 21),Z1818,Z2803,Z3994⟩,⟨Z1205,Z2016,(R u121 Z2939 121),Z4072⟩⟩,⟨⟨(R Z405 u68 68),Z1514,Z2330,Z3325⟩,⟨Z921,Z1657,(R (R Z2616 u52 52) u179 179),Z3866⟩,⟨(R u21 Z1078 21),(R Z1869 u68 68),Z2839,(R Z4014 u62 62)⟩,⟨Z1227,Z2045,(R u121 Z3036 121),(R Z4104 u43 43)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4129 u43 43),Z35,Z35⟩,Z1325,(R u121 Z2102 121),(R Z3206 u122 122)⟩,⟨Z651,Z1547,Z2414,Z3522⟩,⟨Z971,Z1753,Z2686,Z3941⟩,⟨(R u21 Z1140 21),(R u37 Z1912 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4038⟩⟩,⟨⟨⟨(R u12 (R u4 Z152 4) 12),(R Z4152 u62 62),(R u12 (R u4 Z152 4) 12),(R u12 (R u4 Z152 4) 12)⟩,Z1421,(R (R Z2169 u110 110) u122 122),Z3251⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1597,(R Z2484 u110 110),Z3644⟩,⟨Z1020,Z1797,(R (R Z2778 u53 53) u62 62),Z3960⟩,⟨Z1190,(R u101 Z1985 101),(R u57 Z2922 57),(R Z4057 u27 27)⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1482 85),(R (R Z2273 u76 76) u124 124),Z3305⟩,⟨(R u85 (R u65 Z875 65) 85),Z1643,Z2577,Z3810⟩,⟨(R u21 Z1053 21),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2812,(R Z3998 u43 43)⟩,⟨Z1215,Z2022,(R u121 Z2943 121),Z4078⟩⟩,⟨⟨(R u65 Z449 65),(R Z1525 u62 62),Z2342,Z3352⟩,⟨Z925,(R u101 (R u65 Z1703 65) 101),Z2627,Z3899⟩,⟨(R u21 Z1085 21),(R u101 Z1889 101),Z2849,(R Z4018 u27 27)⟩,⟨Z1235,Z2049,(R u121 Z3040 121),Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z4115,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,(R u121 Z1274 121),Z2054,(R u121 Z3132 121)⟩,⟨Z495,Z1536,Z2382,Z3447⟩,⟨Z930,Z1726,Z2643,Z3905⟩,⟨(R u85 Z1107 85),(R u101 Z1895 101),Z2855,(R Z4024 u43 43)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4136,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1337 u122 122),Z2122,Z3231⟩,⟨(R (R Z668 u69 69) u79 79),(R u15 Z1561 15),Z2435,Z3547⟩,⟨Z983,Z1758,(R Z2697 u124 124),Z3946⟩,⟨(R u85 Z1158 85),(R u101 Z1938 101),Z2907,Z4043⟩⟩,⟨⟨⟨(R u4 Z160 4),(R Z4163 u62 62),(R u4 Z160 4),(R u4 Z160 4)⟩,(R (R Z1446 u76 76) u124 124),Z2213,Z3260⟩,⟨(R (R Z824 u76 76) u79 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3663⟩,⟨(R Z1036 u68 68),Z1808,Z2794,(R Z3985 u27 27)⟩,⟨Z1196,(R u101 Z1996 101),(R u57 Z2927 57),(R Z4064 u27 27)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1496,(R u37 Z2284 37),(R Z3315 u124 124)⟩,⟨Z898,Z1649,(R Z2588 u122 122),Z3817⟩,⟨(R u85 Z1065 85),Z1852,Z2824,Z4003⟩,⟨Z1220,Z2030,(R u60 (R u57 Z2950 57) 60),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4120,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1288,Z2058,(R u121 Z3144 121)⟩,⟨Z505,Z1540,(R u15 Z2391 15),Z3500⟩,⟨Z936,Z1732,Z2674,Z3909⟩,⟨(R u85 Z1111 85),Z1905,Z2862,Z4029⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4141,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1372,(R (R (R Z2143 u10 10) u44 44) u170 170),(R (R Z3235 u64 64) u191 191)⟩,⟨Z699,(R u15 Z1573 15),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3604⟩,⟨Z990,Z1762,(R u101 (R u85 Z2742 85) 101),(R Z3951 u43 43)⟩,⟨(R u85 Z1168 85),(R u37 Z1959 37),Z2911,Z4049⟩⟩,⟨⟨Z284,(R u21 Z1455 21),(R Z2220 u75 75),Z3292⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2548,Z3670⟩,⟨(R Z1040 u68 68),Z1813,Z2798,Z3990⟩,⟨Z1201,(R u101 Z2000 101),(R u121 Z2936 121),(R Z4069 u43 43)⟩⟩,⟨⟨(R Z401 u68 68),Z1506,(R u101 Z2320 101),Z3319⟩,⟨Z904,Z1654,(R Z2593 u122 122),Z3824⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z1866 u68 68),(R Z2832 u53 53),Z4009⟩,⟨Z1224,Z2042,(R u60 (R u57 Z3000 57) 60),(R Z4100 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4125 u43 43),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1312 u10 10) u28 28) u154 154),(R u121 Z2093 121),Z3193⟩,⟨(R Z509 u76 76),Z1544,Z2409,Z3517⟩,⟨Z967,Z1750,Z2680,Z3914⟩,⟨(R u21 Z1130 21),(R u37 Z1909 37),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4034 u27 27)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4147,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1391 u75 75),(R (R Z2166 u110 110) u122 122),Z3245⟩,⟨(R Z723 u110 110),Z1586,Z2471,Z3635⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1787 u3 3) u33 33) u43 43),Z2765,Z3956⟩,⟨Z1182,(R u37 Z1969 37),(R u57 Z2918 57),(R Z4054 u27 27)⟩⟩,⟨⟨Z290,(R u85 Z1475 85),Z2251,Z3299⟩,⟨(R u85 (R u65 Z862 65) 85),Z1640,(R (R Z2565 u52 52) u178 178),Z3745⟩,⟨(R u21 Z1046 21),(R u4 Z1822 4),Z2804,Z3995⟩,⟨Z1206,Z2017,(R u121 Z2940 121),Z4074⟩⟩,⟨⟨(R u65 Z437 65),Z1517,Z2333,Z3327⟩,⟨Z922,Z1658,(R (R Z2618 u52 52) u179 179),Z3868⟩,⟨(R u21 Z1080 21),(R Z1870 u68 68),Z2840,Z4015⟩,⟨Z1228,Z2046,(R u121 Z3037 121),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4131 u43 43) u62 62),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1326,(R u121 Z2106 121),(R (R Z3207 u110 110) u122 122)⟩,⟨Z654,Z1551,Z2416,Z3524⟩,⟨Z972,Z1754,Z2689,Z3942⟩,⟨(R u21 Z1142 21),(R u37 Z1913 37),Z2887,Z4039⟩⟩,⟨⟨⟨(R u12 (R u4 Z155 4) 12),Z4153,(R u12 (R u4 Z155 4) 12),(R u12 (R u4 Z155 4) 12)⟩,Z1422,Z2198,Z3252⟩,⟨Z817,(R Z1600 u79 79),(R Z2485 u110 110),Z3645⟩,⟨Z1024,Z1798,Z2790,Z3981⟩,⟨Z1191,(R u101 Z1986 101),(R u57 Z2923 57),(R Z4058 u27 27)⟩⟩,⟨⟨Z333,(R u85 Z1487 85),(R (R Z2275 u76 76) u124 124),Z3306⟩,⟨Z883,Z1644,Z2579,Z3811⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z1845,Z2813,Z3999⟩,⟨Z1216,Z2023,(R u121 Z2944 121),Z4080⟩⟩,⟨⟨(R u65 Z450 65),Z1527,Z2344,Z3353⟩,⟨Z926,(R u101 (R u65 Z1704 65) 101),Z2630,Z3900⟩,⟨(R Z1102 u150 150),(R u101 Z1890 101),Z2850,Z4019⟩,⟨(R u57 Z1242 57),Z2050,(R u121 Z3041 121),Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u121 Z1277 121),Z2055,(R u121 Z3137 121)⟩,⟨Z502,Z1537,Z2385,Z3488⟩,⟨Z932,Z1727,Z2644,Z3906⟩,⟨(R u85 Z1108 85),(R u101 Z1896 101),Z2856,Z4025⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4137,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1338 u122 122),(R (R Z2138 u44 44) u170 170),(R (R Z3232 u64 64) u191 191)⟩,⟨Z671,Z1562,Z2437,Z3598⟩,⟨Z985,Z1759,(R Z2698 u124 124),Z3948⟩,⟨(R u85 Z1159 85),(R u101 Z1941 101),Z2908,Z4045⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z4164,(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,Z1447,Z2217,Z3261⟩,⟨(R (R Z825 u76 76) u79 79),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3665⟩,⟨Z1037,Z1809,Z2795,(R Z3986 u27 27)⟩,⟨Z1197,(R u101 Z1997 101),(R u57 Z2928 57),Z4066⟩⟩,⟨⟨Z353,Z1500,(R u37 Z2287 37),(R Z3316 u124 124)⟩,⟨Z899,Z1650,(R Z2589 u122 122),Z3820⟩,⟨(R u85 Z1066 85),Z1855,Z2826,Z4004⟩,⟨Z1221,Z2031,(R u57 Z2954 57),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4122 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1309 u10 10) u28 28) u154 154),Z2060,(R u121 Z3150 121)⟩,⟨(R Z506 u76 76),Z1541,(R u15 Z2392 15),Z3501⟩,⟨Z943,(R Z1734 u33 33),Z2676,Z3910⟩,⟨(R u85 Z1112 85),(R u37 Z1906 37),Z2863,Z4030⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4143,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1388 u75 75),Z2152,(R (R Z3236 u64 64) u191 191)⟩,⟨Z700,Z1580,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3613⟩,⟨(R u4 Z992 4),Z1763,(R u101 (R u85 Z2745 85) 101),Z3952⟩,⟨(R u85 Z1169 85),(R u37 Z1960 37),(R u57 Z2915 57),(R Z4050 u27 27)⟩⟩,⟨⟨Z286,(R u21 Z1456 21),(R Z2221 u75 75),Z3293⟩,⟨(R u21 (R u1 Z842 1) 21),Z1634,Z2551,Z3689⟩,⟨(R Z1041 u68 68),Z1814,Z2799,Z3992⟩,⟨Z1202,Z2009,(R u121 Z2937 121),Z4070⟩⟩,⟨⟨(R Z402 u68 68),Z1511,(R u101 Z2322 101),Z3321⟩,⟨Z906,Z1655,Z2594,Z3825⟩,⟨Z1076,(R Z1867 u68 68),Z2837,Z4010⟩,⟨Z1225,Z2043,(R u60 (R u57 Z3001 57) 60),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4126 u43 43),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1314 u10 10) u28 28) u154 154),(R u121 Z2096 121),Z3199⟩,⟨(R Z511 u76 76),Z1545,Z2411,Z3519⟩,⟨Z969,Z1751,Z2683,(R Z3916 u62 62)⟩,⟨(R u21 Z1131 21),(R u37 Z1910 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4035⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4149,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1392 u75 75),(R Z2167 u122 122),Z3246⟩,⟨(R u15 (R u11 Z737 11) 15),Z1588,(R Z2482 u110 110),Z3639⟩,⟨Z1017,(R (R (R Z1791 u3 3) u33 33) u43 43),Z2766,Z3957⟩,⟨Z1187,(R u37 Z1970 37),(R u57 Z2919 57),(R (R Z4055 u27 27) u43 43)⟩⟩,⟨⟨(R Z296 u69 69),(R u85 Z1478 85),Z2254,Z3300⟩,⟨(R u85 (R u65 Z868 65) 85),Z1641,(R (R Z2567 u52 52) u178 178),Z3746⟩,⟨(R u21 Z1049 21),(R u4 Z1825 4),Z2806,Z3996⟩,⟨Z1213,Z2019,(R u121 Z2941 121),Z4075⟩⟩,⟨⟨(R u65 Z440 65),(R Z1523 u62 62),Z2336,Z3328⟩,⟨Z923,(R u101 (R u65 Z1692 65) 101),(R (R Z2619 u52 52) u179 179),Z3896⟩,⟨(R u21 Z1081 21),(R u37 Z1873 37),Z2841,Z4016⟩,⟨Z1230,Z2047,(R u121 Z3038 121),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4132 u43 43),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1328,(R u121 Z2109 121),(R (R Z3209 u110 110) u122 122)⟩,⟨Z663,Z1553,Z2420,Z3525⟩,⟨Z979,Z1755,Z2692,Z3943⟩,⟨(R u21 Z1144 21),(R u101 Z1932 101),Z2889,(R Z4040 u43 43)⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),Z4155,(R u12 (R u4 Z156 4) 12),(R u12 (R u4 Z156 4) 12)⟩,Z1425,Z2201,Z3257⟩,⟨Z818,(R Z1603 u79 79),Z2486,Z3649⟩,⟨Z1026,Z1799,Z2791,Z3982⟩,⟨Z1193,(R u101 Z1987 101),(R u57 Z2924 57),(R Z4060 u27 27)⟩⟩,⟨⟨Z336,(R u85 Z1488 85),Z2276,Z3310⟩,⟨Z894,Z1645,Z2580,Z3813⟩,⟨(R u85 Z1060 85),Z1846,Z2814,Z4000⟩,⟨Z1217,Z2025,(R (R u121 Z2945 121) u122 122),Z4082⟩⟩,⟨⟨(R Z455 u75 75),Z1529,Z2347,Z3359⟩,⟨Z927,Z1712,Z2639,Z3901⟩,⟨(R u85 Z1103 85),(R u101 Z1891 101),Z2851,Z4021⟩,⟨(R u121 Z1265 121),Z2051,Z3105,(R Z4112 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4117,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1280 121),Z2056,(R u121 Z3138 121)⟩,⟨Z503,Z1538,(R u15 Z2386 15),Z3495⟩,⟨Z933,Z1728,Z2645,Z3907⟩,⟨(R u85 Z1109 85),(R u101 Z1898 101),Z2858,Z4026⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4139 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1339 u122 122),(R (R (R Z2140 u10 10) u44 44) u170 170),(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R (R Z693 u10 10) u16 16) u142 142),(R u15 Z1563 15),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3602⟩,⟨Z988,Z1760,(R Z2699 u124 124),Z3949⟩,⟨(R u85 Z1166 85),(R Z1957 u110 110),Z2909,Z4046⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z4167 u62 62),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,(R u21 Z1449 21),(R Z2218 u75 75),Z3262⟩,⟨(R (R Z826 u76 76) u79 79),(R (R (R Z1630 u16 16) u64 64) u160 160),Z2537,Z3666⟩,⟨(R Z1038 u68 68),Z1810,Z2796,Z3987⟩,⟨Z1199,(R u101 Z1998 101),(R (R u57 Z2929 57) u185 185),Z4067⟩⟩,⟨⟨(R u4 Z372 4),Z1501,(R u101 Z2313 101),Z3317⟩,⟨Z901,Z1651,(R Z2591 u122 122),Z3821⟩,⟨(R u85 Z1068 85),Z1858,(R Z2829 u53 53),Z4006⟩,⟨Z1222,Z2033,(R u57 Z2955 57),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4123,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1310 u28 28) u154 154),Z2064,Z3155⟩,⟨(R Z507 u76 76),Z1542,(R u15 Z2398 15),Z3505⟩,⟨(R (R Z957 u3 3) u27 27),(R Z1735 u33 33),Z2677,Z3911⟩,⟨Z1128,(R u37 Z1907 37),Z2869,(R Z4032 u62 62)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4144,(R Z87 u68 68),(R Z87 u68 68)⟩,Z1389,Z2158,Z3239⟩,⟨Z703,Z1583,Z2467,Z3632⟩,⟨(R u4 Z995 4),Z1765,(R u101 (R u85 Z2746 85) 101),Z3953⟩,⟨(R u85 Z1170 85),(R u37 Z1961 37),(R u57 Z2916 57),(R Z4052 u27 27)⟩⟩,⟨⟨Z287,(R u21 Z1458 21),(R Z2222 u75 75),Z3294⟩,⟨(R u21 (R u1 Z847 1) 21),Z1635,(R (R Z2562 u52 52) u178 178),Z3690⟩,⟨(R u21 Z1044 21),Z1815,Z2802,Z3993⟩,⟨Z1203,Z2011,(R u121 Z2938 121),Z4071⟩⟩,⟨⟨(R Z404 u68 68),Z1512,(R Z2325 u110 110),Z3322⟩,⟨Z920,Z1656,(R (R Z2615 u52 52) u179 179),Z3854⟩,⟨(R u21 Z1077 21),(R Z1868 u68 68),Z2838,(R Z4013 u62 62)⟩,⟨Z1226,Z2044,(R u57 Z3010 57),Z4103⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4128 u43 43),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1319,(R u121 Z2100 121),(R (R Z3205 u110 110) u122 122)⟩,⟨(R (R Z643 u5 5) u9 9),Z1546,Z2413,Z3521⟩,⟨Z970,Z1752,Z2685,Z3917⟩,⟨(R u21 Z1133 21),(R u37 Z1911 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4037⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4150,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,(R Z1393 u75 75),(R (R Z2168 u110 110) u122 122),Z3247⟩,⟨(R u15 (R u11 Z743 11) 15),Z1592,(R Z2483 u110 110),Z3641⟩,⟨Z1019,Z1796,(R (R Z2777 u53 53) u62 62),(R Z3959 u62 62)⟩,⟨Z1189,(R u37 Z1972 37),(R u57 Z2921 57),(R Z4056 u27 27)⟩⟩,⟨⟨(R Z297 u69 69),(R u85 Z1481 85),Z2260,Z3304⟩,⟨(R u85 (R u65 Z873 65) 85),Z1642,Z2574,Z3756⟩,⟨(R u21 Z1050 21),(R u4 Z1831 4),Z2811,(R Z3997 u43 43)⟩,⟨Z1214,Z2020,(R u121 Z2942 121),(R Z4077 u62 62)⟩⟩,⟨⟨(R u65 Z441 65),(R Z1524 u62 62),Z2340,Z3351⟩,⟨Z924,(R u101 (R u65 Z1698 65) 101),Z2626,Z3898⟩,⟨(R u21 Z1083 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2842,Z4017⟩,⟨Z1231,Z2048,(R u121 Z3039 121),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4133,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1331,Z2112,(R (R Z3210 u110 110) u122 122)⟩,⟨(R (R Z665 u69 69) u79 79),(R u15 Z1556 15),Z2425,Z3545⟩,⟨Z980,Z1756,(R Z2694 u124 124),Z3944⟩,⟨(R u85 Z1156 85),(R u101 Z1934 101),Z2902,Z4041⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),(R Z4159 u62 62),(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,Z1431,Z2202,Z3258⟩,⟨Z819,Z1606,(R Z2487 u110 110),Z3651⟩,⟨Z1028,Z1800,Z2792,Z3983⟩,⟨Z1194,(R u101 Z1988 101),(R u57 Z2925 57),(R Z4061 u27 27)⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R u85 Z1490 85),(R u37 Z2278 37),(R Z3311 u124 124)⟩,⟨Z896,Z1646,Z2583,Z3814⟩,⟨(R u85 Z1061 85),Z1847,Z2815,Z4001⟩,⟨Z1218,Z2028,(R u60 (R u57 Z2948 57) 60),(R Z4084 u43 43)⟩⟩,⟨⟨Z491,Z1530,(R Z2353 u62 62),Z3380⟩,⟨Z928,Z1723,Z2641,(R Z3902 u27 27)⟩,⟨(R u85 Z1104 85),(R u101 Z1892 101),Z2852,Z4022⟩,⟨(R u121 Z1268 121),Z2052,(R u57 Z3117 57),Z4113⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
