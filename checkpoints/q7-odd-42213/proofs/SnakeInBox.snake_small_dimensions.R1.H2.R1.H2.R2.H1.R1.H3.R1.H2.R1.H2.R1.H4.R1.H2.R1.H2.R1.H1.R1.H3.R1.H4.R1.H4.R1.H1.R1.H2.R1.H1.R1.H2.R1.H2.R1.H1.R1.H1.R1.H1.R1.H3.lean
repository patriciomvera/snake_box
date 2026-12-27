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
private def s2744146 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228243495) (lf 14027432077) (lf 141303419347177)) (node (lf 9887797121270329483268) (lf 103916265447589) (lf 14698569875) (lf 139654822838458)) (node (lf 3691175955) (lf 106115557138589) (lf 69825498701903) (lf 3195205)) (node (lf 56627600613383) (lf 125908377215173) (lf 132506789404901) (lf 1376296))) (node (node (lf 13221568645) (lf 62125695688745) (lf 14966972615) (lf 974899)) (node (lf 7674566190327676371080) (lf 531458844581478422) (lf 531476438915366982) (lf 9445881521099197104318)) (node (lf 102814874558611) (lf 69823216705591) (lf 140202699579599) (lf 3293521)) (node (lf 1035923583082487942) (lf 56630687883271) (lf 62129722662957) (lf 109964048269376))) (node (node (lf 10134560903) (lf 106114751766697) (lf 53331750363153) (lf 1859763)) (node (lf 1946329107) (lf 106115288703145) (lf 119311441764553) (lf 3293443)) (node (lf 105563922071696) (lf 35738289143856) (lf 15436906723) (lf 3219847)) (node (lf 8560118005452542083208) (lf 1035945575865442438) (lf 69826438291535) (lf 123159530176596))) (node (node (lf 2751537157) (lf 3691405331) (lf 123709085524113) (lf 8523800631)) (node (lf 99516339626117) (lf 9224227824150620029082) (lf 15101288661) (lf 3227943)) (node (lf 125905692598437) (lf 9445602264933327044768) (lf 56631493189671) (lf 100066027552796)) (node (lf 7315365933) (lf 8560262142083443769480) (lf 1144046262788341934) (lf 131956697071716)))) (node (node (node (lf 1204359) (lf 12819243183) (lf 1941709) (lf 9445818464107210014928)) (node (lf 95118293082253) (lf 846777897163571364) (lf 63777379336260) (lf 572024230805094462)) (node (lf 5838921751) (lf 851282596235411612) (lf 6376087639) (lf 3211591)) (node (lf 10847144907794660253702) (lf 125907840311429) (lf 132506789404841) (lf 1474612))) (node (node (lf 13221666949) (lf 62125695672361) (lf 16040714383) (lf 811091)) (node (lf 7674638256168252833928) (lf 101717107859607) (lf 531476438915268630) (lf 141304358904001)) (node (lf 1286173) (lf 8523341879) (lf 794718) (lf 3178861)) (node (lf 22542605918217) (lf 118211393167559) (lf 132507057823949) (lf 125357211287616))) (node (node (lf 11208351879) (lf 132504104607917) (lf 101553901350691461298487312) (lf 958549)) (node (lf 1946329093) (lf 4228358203) (lf 123159866671304) (lf 3244301)) (node (lf 29140078370853) (lf 106115691421873) (lf 522476937181675588) (lf 100065222246416)) (node (lf 483375) (lf 44535120437257) (lf 13503584176538181550126) (lf 1736788))) (node (node (lf 40134926016521) (lf 12550840499) (lf 1728595) (lf 17114783975)) (node (lf 810733704834072708) (lf 33539064504349) (lf 15101239453) (lf 3244331)) (node (lf 99517413499013) (lf 55530505183301) (lf 531481387455791142) (lf 117658213859356)) (node (lf 15906250925) (lf 1695949) (lf 1974385) (lf 1966192)))) (node (node (node (lf 2483101701) (lf 11745419407) (lf 7449747535) (lf 9445818464106941382832)) (node (lf 1140973575) (lf 846777897163456660) (lf 14564368595) (lf 141304358985967)) (node (lf 100065692762246) (lf 69823350956091) (lf 8523604055) (lf 3162443)) (node (lf 127005338443943) (lf 1026937276964839556) (lf 128108474212521) (lf 116560447045686))) (node (node (lf 1006706695) (lf 62125695639569) (lf 62127843434569) (lf 2056439)) (node (lf 12013707411) (lf 9076653869361651925158) (lf 122609976533143) (lf 141304291655872)) (node (lf 6375563287) (lf 106115691372719) (lf 15101272273) (lf 3162479)) (node (lf 26391030841352) (lf 118210990497927) (lf 131957301805228) (lf 139650862661696))) (node (node (lf 13356032135) (lf 132504104607889) (lf 123709085573265) (lf 7852433461)) (node (lf 5704425477) (lf 4228341811) (lf 6376087579) (lf 3293467)) (node (lf 55528088969221) (lf 106115691323553) (lf 128108474179749) (lf 117657408552976)) (node (lf 1532079) (lf 43985364615176) (lf 140203907735759) (lf 131955757547606))) (node (node (lf 110510650499207) (lf 12550824083) (lf 6107619411) (lf 16577781943)) (node (lf 3691175955) (lf 33538661785629) (lf 119860996178076) (lf 3178801)) (node (lf 810742502202318980) (lf 55531042086981) (lf 128108608413863) (lf 139648446742556)) (node (lf 12684992653) (lf 5436448837) (lf 62129789829168) (lf 12684992653)))) (node (node (node (lf 4630814725) (lf 16040452239) (lf 7449862223) (lf 958515)) (node (lf 113261375774854) (lf 279253416822489110) (lf 972894631594852500) (lf 140203773386943)) (node (lf 1476558856) (lf 4362592303) (lf 123710025162959) (lf 3342667)) (node (lf 100617059360903) (lf 56630687899719) (lf 1080992019110232232) (lf 126456051843126))) (node (node (lf 2617434119) (lf 97318524493969) (lf 62128917192781) (lf 2056419)) (node (lf 14161207443) (lf 9076653868811560468630) (lf 9076770979996205891734) (lf 3195139)) (node (lf 106113677893777) (lf 140200551833775) (lf 9445746397715736690848) (lf 3309935)) (node (lf 128105521160329) (lf 127008023044231) (lf 62129856897103) (lf 131954818023496))) (node (node (lf 2751537159) (lf 3691421747) (lf 132506252353741) (lf 974935)) (node (lf 83418980840616371454885892) (lf 16845873339) (lf 1794203) (lf 3260709)) (node (lf 10773348923201055662084) (lf 7121298999747529801888) (lf 1062975421309026468) (lf 131951059927056)) (node (lf 4094042157) (lf 8560262142083443769540) (lf 140203773452463) (lf 126458870415456))) (node (node (lf 110512261111941) (lf 522450545680990244) (lf 14698586323) (lf 1702429936633724986)) (node (lf 712727) (lf 106115557187765) (lf 6510338139) (lf 3277117)) (node (lf 30239724216359) (lf 11953940565911115702276) (lf 8781695141208057757862) (lf 117659019165736)) (node (lf 1433647) (lf 5167947789) (lf 132507192107217) (lf 1433647))))) (node (node (node (node (lf 141838207991812) (lf 7449468967) (lf 1679557) (lf 132507057660081)) (node (lf 9887797121271134789636) (lf 103916265447573) (lf 981902380739747986) (lf 2089087)) (node (lf 5838659603) (lf 106115557073053) (lf 6510338127) (lf 3227973)) (node (lf 56628540203047) (lf 117111478853765) (lf 128108608659657) (lf 100067638165556))) (node (node (lf 11074117765) (lf 35737416622097) (lf 16040714439) (lf 1007715)) (node (lf 7674638247921714299016) (lf 101717107957911) (lf 423386199232135190) (lf 9445881518900173848766)) (node (lf 119857237680274) (lf 8523341883) (lf 1008928926708973774) (lf 3342673)) (node (lf 1035927981531652230) (lf 12027664488512367419398) (lf 62129722466349) (lf 116561118134336))) (node (node (lf 11208302727) (lf 97318390276241) (lf 62127843385361) (lf 1728691)) (node (lf 3556941843) (lf 105565532897460) (lf 123709622509769) (lf 3326211)) (node (lf 123156108116112) (lf 4362584124) (lf 1876069) (lf 3342715)) (node (lf 8560118009301034123400) (lf 1646665) (lf 69826438291503) (lf 125358553464916))) (node (node (lf 4899020805) (lf 3959840787) (lf 132505178546321) (lf 7986798679)) (node (lf 117108525670533) (lf 1548349) (lf 15101288605) (lf 3309863)) (node (lf 99517145063557) (lf 9445602263833815416992) (lf 61029808136231) (lf 105563585773596)) (node (lf 3984766962290204639244) (lf 8560262142083443753096) (lf 1080995317645164718) (lf 1867876)))) (node (node (node (lf 9798992004) (lf 11879702671) (lf 15906480269) (lf 9445818464107210014896)) (node (lf 112710479126669) (lf 846777897163571348) (lf 63777379336212) (lf 572024230804963390)) (node (lf 47832446984199) (lf 1564735) (lf 8523604059) (lf 3227975)) (node (lf 10847144912193109417990) (lf 125908377182341) (lf 128108608430249) (lf 139650057355316))) (node (node (lf 13221798021) (lf 62126769446957) (lf 8781650092566125265038) (lf 811059)) (node (lf 1543675923) (lf 100617327796375) (lf 122610110881943) (lf 141304358772929)) (node (lf 15944663597068) (lf 8523341871) (lf 6510329936) (lf 3260781)) (node (lf 26940786663433) (lf 127007486189767) (lf 132507057823917) (lf 126456722931776))) (node (node (lf 13355835527) (lf 106114751733905) (lf 123709085573321) (lf 958517)) (node (lf 3557007381) (lf 4094124083) (lf 1794139) (lf 3293453)) (node (lf 55528357437477) (lf 106115691421857) (lf 522476937181675556) (lf 105562780467216)) (node (lf 163831125229612) (lf 43985364631620) (lf 140203907735783) (lf 139652204838996))) (node (node (lf 4899282953) (lf 12148170899) (lf 5839167571) (lf 17114783959)) (node (lf 954848892909928580) (lf 35738221977645) (lf 15101173917) (lf 3260715)) (node (lf 125906229502117) (lf 55531042054213) (lf 531485236082032678) (lf 123155772080156)) (node (lf 12684992677) (lf 1794253) (lf 62129856946257) (lf 2080894)))) (node (node (node (lf 4630585349) (lf 16040452263) (lf 5436465167) (lf 9445818463007429755056)) (node (lf 9961593105863934074886) (lf 1499191) (lf 14295916741) (lf 141304358953199)) (node (lf 117657878806662) (lf 35738356211759) (lf 8523604047) (lf 3195211)) (node (lf 100616656707719) (lf 1630279) (lf 132506789159081) (lf 117659958689846))) (node (node (lf 1543577607) (lf 62126769446929) (lf 62128917192783) (lf 2023651)) (node (lf 14161191059) (lf 9076653869361651925142) (lf 9076798002144061571270) (lf 141303352131776)) (node (lf 6375858199) (lf 140200686117047) (lf 17248821465) (lf 3211631)) (node (lf 26391030824968) (lf 127007083520135) (lf 130307430383788) (lf 116561655005256))) (node (node (lf 7305658333200028598407) (lf 8855301943827497320616) (lf 123709085556937) (lf 2023543)) (node (lf 5704687637) (lf 8254906427) (lf 1827035) (lf 3178789)) (node (lf 55528894341157) (lf 141300197744801) (lf 1062977070778040516) (lf 123154966773776)) (node (lf 12483674284) (lf 128106595147973) (lf 140203907735727) (lf 1753174))) (node (node (lf 110512261111943) (lf 1482805) (lf 5839151123) (lf 16577650871)) (node (lf 5838659603) (lf 11658630518499585720348) (lf 1826911) (lf 3211569)) (node (lf 1026915284316102788) (lf 55531042021381) (lf 131407143297191) (lf 105564391079976)) (node (lf 15906349229) (lf 7315529805) (lf 62129789599792) (lf 15906349229)))) (node (node (node (lf 9463472261) (lf 8781505959783715618958) (lf 14027448519) (lf 1007735)) (node (lf 216182128902242312) (lf 531458844581576742) (lf 1761367) (lf 9445881521099734106334)) (node (lf 180232) (lf 69823350956079) (lf 140202833862871) (lf 3178833)) (node (lf 127005875364007) (lf 47833655336967) (lf 1080992018976014504) (lf 131953610063926))) (node (node (lf 4764917767) (lf 132503030849705) (lf 53331750395921) (lf 2056403)) (node (lf 14161240211) (lf 106115288719541) (lf 9076798002144061472918) (lf 3227907)) (node (lf 123705863938193) (lf 1144019871287689390) (lf 1859683) (lf 3342703)) (node (lf 6789194545579406164104) (lf 963883583378350214) (lf 62129856897071) (lf 1638472))) (node (node (lf 4899020807) (lf 3959857203) (lf 123709085556881) (lf 974903)) (node (lf 99516339626131) (lf 16845889723) (lf 16846151899) (lf 3309861)) (node (lf 10773348927599370608644) (lf 9445602264933595545776) (lf 1062977070777794724) (lf 1179664)) (node (lf 7315267629) (lf 7969930299079227113608) (lf 131407143362735) (lf 1835104))) (node (node (lf 110512261177481) (lf 522450545680990228) (lf 14295916691) (lf 17114816731)) (node (lf 3691175943) (lf 106115557187741) (lf 53332690001999) (lf 3309885)) (node (lf 56628003282983) (lf 117111747322053) (lf 9076843046387410583718) (lf 123156577386536)) (node (lf 3288719399) (lf 14027432133) (lf 141303419363561) (lf 3288719399))))) (node (node (node (node (lf 1106053) (lf 7449600047) (lf 15906480325) (lf 141303419314385)) (node (lf 86321394720901) (lf 101716973625493) (lf 1744981) (lf 69826438225983)) (node (lf 47832446984211) (lf 103915996946589) (lf 8523620447) (lf 3293509)) (node (lf 56628540137479) (lf 125907571875973) (lf 128108608659625) (lf 105565196386356))) (node (node (lf 13221601413) (lf 62126769446959) (lf 13893165199) (lf 1007699)) (node (lf 7674638256168252850316) (lf 105015777091751) (lf 531476438915366934) (lf 9408965512754617893054)) (node (lf 119859250954395) (lf 4228309039) (lf 1843297) (lf 3277139)) (node (lf 1384489) (lf 12027736546106405347334) (lf 1639371844329504812) (lf 117660629778496))) (node (node (lf 13355786375) (lf 132503030833321) (lf 62128917192721) (lf 1126035161941164210)) (node (lf 5704425491) (lf 105565532897448) (lf 123709622493385) (lf 3350935)) (node (lf 123158188531868) (lf 4362584112) (lf 55531981545509) (lf 85771570872336)) (node (lf 8560118009301034107016) (lf 40136939708425) (lf 13503521126143398363182) (lf 126458065109076))) (node (node (lf 2751602697) (lf 11289668611578937106450) (lf 132506252353681) (lf 7986798647)) (node (lf 117110136348821) (lf 35738222026805) (lf 14698586269) (lf 3162411)) (node (lf 125906229469349) (lf 1613893) (lf 531485236082262086) (lf 109961632350236)) (node (lf 11879686309) (lf 647245) (lf 1144046262788145326) (lf 1884262)))) (node (node (node (lf 1089541) (lf 16040468655) (lf 5436465223) (lf 8892402629997261095088)) (node (lf 112711552835717) (lf 828761849185206420) (lf 522464291522641940) (lf 572024230268092478)) (node (lf 118209782145171) (lf 35738356244535) (lf 69825364418639) (lf 3293511)) (node (lf 100617059377319) (lf 954875284611965060) (lf 132506789388489) (lf 105565330604086))) (node (node (lf 7231862348606289805445) (lf 35737416572945) (lf 1712209) (lf 679987)) (node (lf 5570207763) (lf 105015642742935) (lf 119311441649815) (lf 141303419248833)) (node (lf 32987295203340) (lf 106115691405495) (lf 794704) (lf 3309933)) (node (lf 26391030841380) (lf 113812943986823) (lf 132507057627309) (lf 131954281152576))) (node (node (lf 11208417415) (lf 132504104607913) (lf 132505178595529) (lf 7852564565)) (node (lf 5704491029) (lf 4094124059) (lf 6376087635) (lf 3244303)) (node (lf 29139809902597) (lf 106115691389105) (lf 522473088689405988) (lf 109960827043856)) (node (lf 1433773) (lf 40136872591368) (lf 132507192058063) (lf 125358687682646))) (node (node (lf 79791760605864921497911300) (lf 12550856883) (lf 6107603027) (lf 17114783927)) (node (lf 1237015) (lf 35738221977629) (lf 14295867549) (lf 3309867)) (node (lf 125905692565637) (lf 46734143692805) (lf 131407277777095) (lf 126454307012636)) (node (lf 11611185293) (lf 1794255) (lf 62129856716849) (lf 11611185293)))) (node (node (node (lf 2483200005) (lf 12819226767) (lf 6375989319) (lf 958563)) (node (lf 113811198713999) (lf 34638307680279) (lf 117112149942421) (lf 140204578824415)) (node (lf 1543675913) (lf 4362592311) (lf 123710025195735) (lf 3244363)) (node (lf 127005875314855) (lf 47834058006599) (lf 1080992019110461608) (lf 123157516910646))) (node (node (lf 2617319431) (lf 91882494582086001678942224) (lf 53331750395977) (lf 2023635)) (node (lf 10403111059) (lf 9076626847213796245654) (lf 8191327264458147414166) (lf 3162371)) (node (lf 34086605471758) (lf 140200686117039) (lf 15101272225) (lf 3244399)) (node (lf 101716705222823) (lf 127008023109831) (lf 1957999) (lf 117661166649416))) (node (node (lf 1122313) (lf 8855234388183685070992) (lf 132505178579145) (lf 1040503)) (node (lf 46732801187861) (lf 12819341499) (lf 1794259) (lf 3195173)) (node (lf 55528894275589) (lf 106115557105825) (lf 1062977070778040484) (lf 125353990062096)) (node (lf 1417261) (lf 128106595147913) (lf 132507191861423) (lf 139652339056726))) (node (node (lf 92918464454789) (lf 33538661720085) (lf 12470404365078758055954) (lf 8523833435)) (node (lf 188423) (lf 11658630518499585654812) (lf 53332690034775) (lf 3309875)) (node (lf 1026919682631049348) (lf 11953868503918762827780) (lf 9076870068535266394310) (lf 109962437656616)) (node (lf 15906218125) (lf 5436448781) (lf 62129655382064) (lf 15906218125)))) (node (node (node (lf 10000343173) (lf 1450033) (lf 16040730831) (lf 974947)) (node (lf 360314359609671688) (lf 531458844581576726) (lf 52232641470535) (lf 9445881521099734106302)) (node (lf 163848) (lf 8523358271) (lf 140202833862863) (lf 3211601)) (node (lf 127005875298439) (lf 56629748359175) (lf 1941613) (lf 1490998))) (node (node (lf 4765048839) (lf 106114751783057) (lf 62127843418129) (lf 2056371)) (node (lf 7748434236364146507923) (lf 101717107974313) (lf 9076798001593970114710) (lf 3252619)) (node (lf 123708011454621) (lf 1581121) (lf 6913040483) (lf 3252619)) (node (lf 8560118009301034123428) (lf 1035941177416278150) (lf 69826572574799) (lf 139651399532616))) (node (node (lf 40134925950983) (lf 3557187603) (lf 132505178579089) (lf 8523800679)) (node (lf 117108525670547) (lf 12550824091) (lf 14698569883) (lf 3326245)) (node (lf 99517413531813) (lf 9445602264933595545760) (lf 1892455) (lf 92369446043676)) (node (lf 4094009381) (lf 8560226109437932765320) (lf 140203773255855) (lf 139653010145376))) (node (node (lf 900799099506311300) (lf 522446697188851732) (lf 14698602707) (lf 17114816699)) (node (lf 5838659591) (lf 103916399665309) (lf 69825498701911) (lf 3350935)) (node (lf 30239321546759) (lf 125907840344261) (lf 9076870068535266164902) (lf 126455112319016)) (node (lf 4228259887) (lf 1712333) (lf 132507192074449) (lf 4228259887))))) (node (node (node (node (lf 1204357) (lf 11879702695) (lf 13758931085) (lf 141303419117745)) (node (lf 95117487743109) (lf 103915996881045) (lf 46734814781461) (lf 572024230805094494)) (node (lf 5838659591) (lf 864795044787617948) (lf 69825364451415) (lf 3342661)) (node (lf 10846928735012546469894) (lf 125908377247941) (lf 132506789404873) (lf 123157382692916))) (node (node (lf 11074183301) (lf 35737416605737) (lf 16040845519) (lf 1007667)) (node (lf 7674638256168252850312) (lf 105015777091735) (lf 531472590289027094) (lf 141304358904033)) (node (lf 119859250946194) (lf 69823216672815) (lf 6510329936) (lf 3318163)) (node (lf 26940786663461) (lf 12027736550504854511622) (lf 1639370194458083372) (lf 123158187999296))) (node (node (lf 10134610055) (lf 106114751766673) (lf 101553901283135817486237712) (lf 958565)) (node (lf 46732801122323) (lf 1531963) (lf 123159866687688) (lf 3178761)) (node (lf 1351717) (lf 4362567728) (lf 59930162274341) (lf 92368640737296)) (node (lf 385069) (lf 44535120453641) (lf 13503584177088541343790) (lf 131955623329876))) (node (node (lf 4899086345) (lf 12282405043) (lf 8855446076609906966728) (lf 7986667575)) (node (lf 117110136283269) (lf 35738222026781) (lf 15101239501) (lf 3195179)) (node (lf 125905424130181) (lf 46734412161093) (lf 531485236082262054) (lf 116558702215196)) (node (lf 12685025453) (lf 181425459019852) (lf 1144045712428351662) (lf 139653412798566)))) (node (node (node (lf 1409359877) (lf 12819226791) (lf 6376005711) (lf 9445818464107209818288)) (node (lf 918828892453707908) (lf 846776247694688404) (lf 63777379221524) (lf 572022031244836926)) (node (lf 118209782145159) (lf 4362592315) (lf 6376054863) (lf 3342663)) (node (lf 96218610196615) (lf 1026932878649892996) (lf 132506789388457) (lf 109963377180726))) (node (node (lf 1105927) (lf 62126769446953) (lf 53331750412361) (lf 4501537042519412064306)) (node (lf 10134659219) (lf 7010591510958326464662) (lf 118211661586583) (lf 141304291786944)) (node (lf 6936696433977169445004) (lf 140200686117051) (lf 17248821471) (lf 3342701)) (node (lf 22542538801160) (lf 127008023060679) (lf 130307497500845) (lf 1572928))) (node (node (lf 13355901063) (lf 132503030800529) (lf 132506252353743) (lf 7852564533)) (node (lf 3556941829) (lf 8254890043) (lf 8255168603) (lf 3277077)) (node (lf 55528894308389) (lf 106115691389089) (lf 522476937181429796) (lf 116557896908816)) (node (lf 1532077) (lf 43985364631560) (lf 132507192058031) (lf 126458199326806))) (node (node (lf 92918464454791) (lf 12282388627) (lf 5704933395) (lf 16577781975)) (node (lf 188435) (lf 35738221912093) (lf 123159933714588) (lf 3326251)) (node (lf 125906229436549) (lf 55530236715013) (lf 131407277777063) (lf 1277980)) (node (lf 15906218149) (lf 14631420108) (lf 62129789829200) (lf 15906218149)))) (node (node (node (lf 4630683653) (lf 16040583343) (lf 7449731143) (lf 958547)) (node (lf 95667176464518) (lf 34638307581975) (lf 14295802005) (lf 140204578824383)) (node (lf 180244) (lf 69823350956087) (lf 140202833862875) (lf 3293515)) (node (lf 127004935774343) (lf 56630151028807) (lf 1049465172316979368) (lf 125356540198966))) (node (node (lf 4764803079) (lf 106114751783081) (lf 62127843418185) (lf 2023603)) (node (lf 12013723795) (lf 9076653869361651826838) (lf 9076798002144061571222) (lf 3187075)) (node (lf 51681207468046) (lf 140200551866551) (lf 15101206689) (lf 3285391)) (node (lf 101716168319113) (lf 127007486173319) (lf 69826572574823) (lf 125357748158536))) (node (node (lf 1140924423) (lf 1466419) (lf 114912724066449) (lf 974951)) (node (lf 46732801122309) (lf 12685107379) (lf 2056411) (lf 3227941)) (node (lf 10773132750418941878276) (lf 106115288670369) (lf 1044961022799544484) (lf 126453501706256)) (node (lf 3288703013) (lf 119310502109321) (lf 140203773452495) (lf 125359358771296))) (node (node (lf 110510650499205) (lf 270245118056103956) (lf 14430150867) (lf 8523833403)) (node (lf 450583) (lf 11658617006051033448476) (lf 69825498701915) (lf 3178813)) (node (lf 1368103) (lf 11953940561512800755716) (lf 9076870068535266394278) (lf 116559507521576)) (node (lf 8707709976289488437388) (lf 7315497029) (lf 132507192107241) (lf 8707709976289488437388)))) (node (node (node (lf 11074084997) (lf 35737416622121) (lf 14027448463) (lf 974931)) (node (lf 6493974569610265067656) (lf 531454995955236886) (lf 52232641372183) (lf 9445881521099733975230)) (node (lf 10404369013426366930962) (lf 4228341815) (lf 140202699612375) (lf 3244369)) (node (lf 819750800968704134) (lf 56630687948871) (lf 62129722662989) (lf 139650191573046))) (node (node (lf 9597689991) (lf 132504104607919) (lf 62128917192777) (lf 1859795)) (node (lf 1220629) (lf 106115288719529) (lf 123709622509781) (lf 3260675)) (node (lf 123708011454609) (lf 35738356260913) (lf 15504023779) (lf 3187075)) (node (lf 8560081976655523119240) (lf 1035945575462789254) (lf 69826572574767) (lf 117661971955796))) (node (node (lf 1140924421) (lf 3959873587) (lf 132506252353737) (lf 8523800663)) (node (lf 117110136283283) (lf 16845856923) (lf 16846119067) (lf 3211559)) (node (lf 95119098552453) (lf 9445602264933595480224) (lf 61029808365639) (lf 98966515908636)) (node (lf 7315234853) (lf 8560262138234951729288) (lf 1144046262788341966) (lf 126459138850916))) (node (node (lf 900812293645844612) (lf 522450545680875540) (lf 14430134419) (lf 16846119099)) (node (lf 5838921751) (lf 106115557138605) (lf 6510338135) (lf 3178821)) (node (lf 56628540153895) (lf 112713432342661) (lf 9076870067985174806694) (lf 131952670539816)) (node (lf 7449485359) (lf 15906513101) (lf 132507191877809) (lf 7449485359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12823f6c3150685 0x18dc15b47ef8732 0x34c08b42af855e 0x5a41828290856f) (w 0x99c159416981c2 0x1fce23584a48fe3 0xcbe197833503a5 0x1fd630f86250d15)) (q (w 0x128e254861f0945 0x34c13d44a989fe 0x1fe612c86510fef 0x1fee33585210965) (w 0x1ff62b4862b053d 0xa3ffc3990945 0x15da400c05900c2 0x45a401c6370c82))) (q (q (w 0x16dc344480581fe 0x18d431d869a900f 0x202e313829c9013 0x18b4252480d8d16) (w 0x96414e480f8c42 0x122a409c1091023 0x19ac25b481588d6 0xa3c0db828a902f)) (q (w 0x199c08484a69033 0x12d431a84ba9037 0x12ee28c83a9096b 0x207607383830931) (w 0x1592254c0f90951 0x1cdc395481f8a7a 0x2086314854c8e57 0x12e2411c3af0af5)))) (q (q (q (w 0x96413e4825875e 0x20a63128686904f 0x12d2247c649091d 0x74a415c51b0762) (w 0x192c413482d8482 0x20c6008800f105f 0x9da419c30b0689 0x1a2a13bc27f0c32)) (q (w 0x1c9c38b427f8caa 0x18660e583e70dda 0xa2a41ac5d303a5 0x20e606f883784d6) (w 0xaca41dc3b10015 0x1b14377483d8616 0x19b415946ef8396 0x2106235848c907f))) (q (q (w 0x74a421c62b0a99 0xc5c1a2484583ca 0x654338857c908f 0x212e0c682ae9093) (w 0x1532426c33703a5 0x1924420484f8a7a 0x214633a868a9083 0x214e31a86430569)) (q (w 0x72a42ac62d0919 0x16dc34746ed8dda 0x216621185e690af 0x182242dc6ad0c21) (w 0x189c13e485d880a 0x2186126836090bf 0xad2431c7f50949 0x9340e148658ce6))))) (q (q (q (q (w 0x135c32248678b26 0x10b402a83e290d3 0x21b61c0855690d7 0x9ea437c67f0c89) (w 0xc741a248718c5a 0x21d639e86ba90e7 0x16c243bc0030dd2 0x21e62a9855703de)) (q (w 0xf9c00188750e29 0x21ee12c827890eb 0x128243ec73d0e29 0xa6a43fc65f09fa) (w 0x220e330888184b2 0x14aa442c14f0a99 0x1b1436148878a0a 0x1b1613580bc8d87))) (q (q (w 0x222624486290a91 0x20da445c26d0c89 0x9b40e9483781b6 0x220e18b8882911b) (w 0x223e32880d50915 0x1e82448c32d06b9 0x14b23d4c7a906d6 0x16b41f74893887e)) (q (w 0x2256308860b0836 0x225e30881e90c11 0x16ca409c6671025 0x74a44cc609112e) (w 0x3fc251489b8cfa 0x227e07c811a913b 0x46a450c21d068d 0xdac24448a381da)))) (q (q (q (w 0x229e066875e914b 0xa454c42d0a59 0xd6a455c6bd0d76 0x122a456c20f040e) (w 0x16ca457c27d0c5a 0x22c6305861107fe 0x21ba459c0650235 0x1ac1e648b588fa)) (q (w 0x22e60768116916f 0xaca45dc42d0c19 0x123a45ec19b111a 0x99c14448bf817e) (w 0x230e0c881d29183 0x72a413c0d3104d 0x5ac460487790ee 0x231e21f83ca918b))) (q (q (w 0xa6a374c6e90395 0x1c541f348c98c56 0x232e17c81d28e2b 0x233618282fd03a5) (w 0x9f2467c0550239 0x3343b248d190aa 0x234e00f807e8ecb 0x9f20f5c1eb0515)) (q (w 0xada46ac65101a6 0x34c45348d781ee 0x1ac0338746914f 0x1af435d880091b3) (w 0x198407b82a08d77 0x2006313868a8d7b 0x1ad635b86b50005 0x128a35bc3290d79)))))) (q (q (q (q (q (w 0x13cc29446bd81da 0x237607d811a91b7 0xa8246fc0bf022d 0xa62470c667062a) (w 0x47214cc2a10c42 0x15408d42a180c6 0x129c316829e91c7 0x239e1c5855691cb)) (q (w 0x23a60f982d9060d 0x6ba475c0cf0239 0x95c15948ed829e 0x23b603588ec91df) (w 0x23c623d826f0c89 0x29c04f840108cd 0x23d618a888091e7 0x191247bc477096d))) (q (q (w 0xd1a16ec2df05ba 0xbfc46542df845a 0x23e623b84989197 0x9f447dc62b0a95) (w 0x18441ff860a91fb 0x23fe10880988c17 0x128a480c06b0361 0x1592481c3990a22)) (q (w 0x232a482c4a70c52 0x241e1b0835d047a 0xcba484c0cd0ec1 0x242e1ae8363048e) (w 0x44a486c5b70d0d 0x74a487c007000a 0x79c12a49118bb2 0x244e1b0835d041a)))) (q (q (q (w 0x74a48ac5190965 0xd841ae81e705f6 0x246625f88f8922f 0x246e23e85150965) (w 0x19cc086847f0971 0xccc28d869e923b 0x1943a6491f8ce6 0xc0c0e9492180d6)) (q (w 0x1934246492385f6 0x249e29e8566924b 0x1c0638e87410e01 0x24a602780510569) (w 0x15a2495c4230bc9 0x14fc2bb492d8c52 0x24c62db8926925f 0x248a499c23f06c1))) (q (q (w 0x24d61b083630662 0x8fc0e989231121 0x1592448c9350492 0x146429c49378c46) (w 0xe4c2bf4939889e 0x1faa49ec5b51277 0x25063e9893f8a22 0xd824a1c44307a1)) (q (w 0x9240e94945840e 0xd741b1832d0662 0x25260cd82b0928f 0x129a4a5c469094d) (w 0xcb40e9492d925a 0x19b419982b0929b 0x23de25f88f6929f 0x254600e801f0521))))) (q (q (q (q (w 0x67a48fc6ab123d 0x254e10782ad009a 0x129a42bc65510ad 0x82442249558732) (w 0x255e022857a908b 0x19a42bf86390d39 0x256e320828892b3 0x18424aec6410519)) (q (w 0xa4afc58d08be 0x146c25a46c38d86 0x258e03483d092c3 0xac24b2c23f1195) (w 0xad24a2c331128a 0xcc44654967833a 0x25ae1b1836112d3 0x213219dc2d50675))) (q (q (w 0x5bc146484d8672 0x25be10982b092db 0x99c3f8820f0569 0x2526338894892e3) (w 0xcea4b9c6710fe1 0xf8219dc7f112e2 0x7ac14649758766 0x205e28d881683d7)) (q (w 0x25de0bb830b055d 0x1d624bcc5b70be1 0x19124bdc22f045a 0x81c157497d85b2) (w 0x260629e856892ff 0xcee133833b0515 0x260e199866d0fe1 0x5ca4c2c89b0d39)))) (q (q (q (w 0xa3424c89878702 0x2400280ea9313 0x16a41be855281d7 0x7340e883089317) (w 0x263e31e869c931b 0xd824c8c53f0ae9 0x1eb24bfc33112fe 0x226a3a5c74b0462)) (q (w 0x264e351869f0ba6 0xddc1f3887d0e05 0x25ac4b2894690fb 0xbfc124836292cb) (w 0x265631c855892d7 0x1a8635086310d45 0x1a8e3dd836b0fc5 0x12ea47fc04911fd))) (q (q (w 0xaec4c144bb8986 0x20ae261882a9307 0x1fba413c651104d 0x197440349978cc6) (w 0x22163278884900f 0x2382481c0f91205 0x19c445e48e18212 0x2666330868a917b)) (q (w 0xa4aac66312a9 0x1ae400146c18d82 0xe35f80028d73 0x72a35fc6e50395) (w 0x1bac0e546e58dce 0x99637a82648397 0xf9a373c71107cd 0x1c5c1f346eb8e26))))))) (q (q (q (q (q (q (w 0xf9e38c83e68deb 0x19e223ac72508e9 0x1cfc39846798e86 0x1afe39f86be8e23) (w 0x1b52373c73f0dcd 0x1d0435c46d58e82 0x1b963a086e48d73 0x1b5a375c7410dd5)) (q (w 0x1cf437046d78e7a 0x1c0e39e87028dc3 0x1b62385c73d0e15 0x1cdc00146d98e6e) (w 0x72e39b81ca8007 0x1b42365c7270d95 0x1c9c38246d18e4e 0x1c36393870c8e0b))) (q (q (w 0x1b02389c7270e41 0x1c9c37a46c18e4e 0x1b7637e86dc8deb 0x24c237ec8bd055d) (w 0x18ac13e47178cba 0x1c860a788fc8e33 0x9e2392c3151025 0x1dba393c14f1086)) (q (w 0x96c43b473185da 0x9ec0a6873784ba 0xe041f1473d84ee 0x1c9a39fc45f0b1a) (w 0xe141f147278c9e 0x15ea3a0c58d08be 0xca440947438ce2 0x7ac183828a9087)))) (q (q (q (w 0x9ea183c63d0cfa 0x213441f48bd84b2 0x24c618e834291fb 0x266e22f859307c1) (w 0x1f0e32486470f85 0x15340ed83f70c31 0xe6c455499d8a96 0x267e25284a308e6)) (q (w 0x1f8a4d0c1630519 0x162440149a38c8e 0x1940d949a58b96 0x193c13c49a78462) (w 0x91c4a649a9829e 0x25361b1835d047a 0x27a4d5c2e3068d 0xa224d6c209042a))) (q (q (w 0x11b443a49af804e 0x33424749b188de 0x26d621f83d09367 0x14b24dbc0cd0239) (w 0x51c2a649b98872 0x122405f86290522 0x21da4ddc64d091e 0x17c24dec17b0302)) (q (w 0x8f40e949bf8b6a 0x3c445549c1848e 0x271628285289387 0x1f2a4e3c0f70539) (w 0x3dc08b49c9938a 0x16dc0bf85669397 0x10e41f349cd8a7a 0x111429644398866))))) (q (q (q (q (w 0x273e064811c888b 0x14a24e8c17f124d 0x275621c89d389f2 0xa5e08d82970361) (w 0x21ca406c0f71019 0x8bc1a349d7845e 0x276e066811693b3 0x98414e49dd81ee)) (q (w 0x1b0a4f0c0f113bf 0x34406289e381ea 0x45a4f2c11d0236 0x1b0c4f3c0c501de) (w 0x27544f2806100b2 0xaec46049d58a5a 0x27ae316829c93d3 0x1be24f6c147051d))) (q (q (w 0x27be17b81cb8396 0x46a367c0030d9d 0xc541a249f181ee 0x27d6177834693e7) (w 0x27de07880c1022d 0xc4c14b86bb0dd1 0xd1c1778345061a 0x236c259429793ee)) (q (w 0x27de0f089ee8d77 0x1a3a4fcc17f0ad1 0x27324fdc3290a0a 0xea43fd49cd8cc2) (w 0x27fe06086c093fb 0x17d2219c4330a59 0x10fc1e881b30a8e 0x2140544a0180d6)))) (q (q (q (w 0x2816313829a9407 0x281e035836b07a1 0x282604280770151 0x1a2a505c2bb0565) (w 0x3d408d4a0d8646 0x270a508c059141f 0x1ac08d49c381f6 0x2856323854e9427)) (q (w 0x14aa50bc9830fd5 0x10e621c8a198a06 0x207a50dc9d50f91 0xe4c1d787e50cae) (w 0x1e744e687e4943b 0x19ac339866f0fd6 0x17b450e86ba939b 0x1eec26089cd0a5a))) (q (q (w 0x286c23b87e31126 0x15a40d4854a8d77 0x17ac08d86570a7a 0xebc50e80ed0fca) (w 0x273425984b70726 0x1eec260852d11b6 0x11dc4d187e31402 0x273618c83448bd7)) (q (w 0x17aa500c66b0d49 0x17ae3e98a1b0d76 0x1aee0fe81ff0d11 0x286e0fe81ff0d1d) (w 0x46c0d780390d69 0x19406880c50a8e 0x11b4223848b0912 0x1ca439686e70e26)))))) (q (q (q (q (q (w 0x14a41f9840f0b4a 0x191c0ed85478a5a 0x274c37347138786 0x21d238dc4470e36) (w 0x3144e9872d81ea 0x1c6c032811d0236 0x1c6e207837306e2 0x1c7250ec0bf0239)) (q (w 0x99c162471d8dd6 0x1c6a50fc291051e 0x14a438988890786 0x1c4e2f586470a5a) (w 0x169238dc71d088d 0xfcc38ec6e70e52 0x11b4452472983b6 0x103c0ed87290a8e))) (q (q (w 0x22222a3c52d0a52 0x17ac38985470d46 0x281435d45478c8e 0x1bc2389c1fd03f6) (w 0x5c2a746f18d7e 0x19bc1d784b28e53 0x16960ed85a4940b 0x28861ba86c30e0d)) (q (w 0xaec1454a23802e 0x130425b4a2584ce 0x6ac14f4a2788ee 0x1ac4f84a298236) (w 0xd6c17f89929457 0x28b635482bb0666 0x1f940d5862b0ad1 0xe4c1d7811b1452)))) (q (q (q (w 0x130451384b301da 0x28ac3dd4a2988ee 0x28a632d8a29145f 0x43c518c10d0015) (w 0x1304513881d1467 0x13e43964a3588ee 0x12f41c988b706de 0x47408d80ab01da)) (q (w 0x28d43dd806b086a 0x19ac23b840f0f3a 0x19ac51484f30fd6 0x13cc3e485050fd6) (w 0x151e2a3852d0a52 0x1cb60fe81fb0531 0x362380c701088d 0x51c50f40d98d9e))) (q (q (w 0x28a601d85688d9f 0x28de0ff81fb124d 0x47251cc5cb0fc9 0x152a51dc06101a2) (w 0x28fe3238a3d8a7a 0x122c24783711361 0x290e20c85649483 0xc043b74a45882a)) (q (w 0x28a601c8a28948f 0xa6a524c3f106e9 0x172c3084a4b8616 0x293e29e8548949b) (w 0x1ca2528c06b035d 0x1bbc397472982a2 0x19dc13f4a538b4a 0x1aa43f5427f8622))))) (q (q (q (q (w 0xa4252ac7e90f5e 0x1a8252bc2bb148e 0xebc2ba4a598b96 0x29762e5858714b7) (w 0x297e32b853d1451 0xf3a4c0c6571301 0x99c5054a6180d6 0x298e05580d89417)) (q (w 0x2a209c4130a55 0x1ac08e4a658056 0x29a622083d094cf 0x1f8a535c05911b9) (w 0x1840d945478a8e 0x28d43dd4a6d82a2 0x209251ac6730f92 0x249a537c4770982))) (q (q (w 0xe45314a718cae 0x29ce0d8811b023a 0x2a53ac6731415 0x2fc4e54a7781ce) (w 0x6cc05f86ce94f3 0x4cc08b46cf823a 0x3b427984b494f7 0x1b3e0d286ce94fb)) (q (w 0x1b2426880810259 0x110445586c307ce 0x2ac0a58435085e 0x6c429685290072) (w 0x46c08e8a6d0366 0x13e438a408180d6 0x22ac38f412d9156 0x1945208447018a)))) (q (q (q (w 0xfcc44444d180b2 0x191c26846c987e2 0x29fe1a387ae89a3 0x28ec26886cf05c6) (w 0x22ac38f844689a3 0x1b24268444780ca 0x17ac2968529081e 0xe44d844d18c8e)) (q (w 0x10bc08d81b10912 0x34432383d10d92 0x1c7e035836b023a 0x1c02540c7350b89) (w 0x27da380ca4907e2 0xb240d6854f0402 0x1b8414b818a93ef 0x153410086e90a7a))) (q (q (w 0x27dc0f08345035a 0x1c0450f81470a9e 0x1b3c08b8065017e 0xd1418782e30266) (w 0x191c0d28273068e 0x1ebc508840f14da 0x14a429685470bd6 0x29cc1718080852f)) (q (w 0x9cc14b806b0d9e 0x1c6a040c54714da 0x19dc344429780ca 0x1c6e07b829e8d9f) (w 0x6a438d8a350f39 0x15242a7862b0c3a 0x194380829707e6 0x285c3ce42978c8e)))))))) (q (q (q (q (q (q (q (w 0x46c07680f70c3b 0x141427c82970e03 0x14a420784f314da 0x2ac09642978a5a) (w 0x46c08e81b10072 0x20414b806b086a 0x29b42968529081e 0x13ba040c5470bd6)) (q (w 0x1342096c4990806 0xa5e04085470e3e 0x1c0450889e7088d 0x1944f844479476) (w 0x103c282844689a3 0x1c7c29685290d92 0x20432385470bd6 0x12f2040c7e3052e))) (q (q (w 0x184a14bc6a512a6 0x89c37644478b3a 0xc6c1a244f9843e 0x173c0cd85768a8f) (w 0x1c0632d89d08bd7 0x264a040c0810fa5 0x19b41998a2d0492 0x18e4352471f8d52)) (q (w 0x37c0f5898893a3 0x12e24c4c81d04d6 0x27de33983b1021e 0x122250bc4770979) (w 0xfd40954a2d88da 0x1a3c30d868c8257 0x1aa4197899287eb 0x8fc19789848d1b)))) (q (q (q (w 0xf32347c6a90492 0x394512498586de 0x5fc0d74a358602 0x161c2e5860a9493) (w 0x29ce35485cb0d1e 0x281626084771409 0x161c541c3af07c1 0x1264201838e950b)) (q (w 0x2a2600380df150f 0x1faa545c40f0a51 0x13c0884a8d8a0a 0x22aa547c4b70966) (w 0x284650889e71476 0x13de28084f70e29 0x46a280c66513f1 0x8fc0e941338266))) (q (q (w 0x110429549f98492 0x2a4e31e828c9523 0x2a5607683930979 0x2a5e25e863f0af5) (w 0x152254cc3a907dd 0x37c0054a9b87e2 0x2a7e23b881c953b 0x67a550c37f07c5)) (q (w 0x2a8e2bd85750426 0x2a961f0802107b1 0xa2a553c0df0931 0x85c2f149af935e) (w 0x2aae26b86809553 0x2ab61d8810f0969 0x2262557c47f0015 0x23341454ab18ba2))))) (q (q (q (q (w 0x3343b448cd81ca 0x2ad620e85e49567 0x2732534c06714d1 0x1cb41a242238446) (w 0xd1255bc3150e5b 0xe5c5214ab9946e 0x5436b81569577 0x2afe1c984b2957b)) (q (w 0xe9a217c42f1431 0x28661e883cb00b6 0xe8a522ca450a55 0x2a2c2964ac1807a) (w 0xc4c0c1829a9517 0x61414f4ac38cca 0x1bb437486c11386 0x10442068564958b))) (q (q (w 0x2ae2522ca450823 0x6c0524ab98632 0x147c2594ac7814e 0x2b2e0ef81569593) (w 0x123a52ec66b14b9 0x2b12566c37301a2 0x108c1de4ac58cca 0x2b4627f8528959f)) (q (w 0x23a569c0b90905 0x2b5605280a70036 0xaba56bc3170685 0x10841e04ad981da) (w 0x259e338896695b7 0x1aac199897f122d 0x19a42e5868e922f 0x2b7602283bc92ff)))) (q (q (q (w 0x184a4abc04312ad 0x10fc2954adf8b52 0x2b8e197835c95c3 0xe0c4c34ae592d6) (w 0xa340f58172930f 0x192405f881495cf 0x16ac0b5855495d3 0x2bb61b589ba95d7)) (q (w 0x25ba452c64d1149 0x198c3f9496f842e 0x2bc61b589b295df 0x122a579c04d0341) (w 0x16f43434af581a6 0x2be60ef871c95ef 0x226a486c65d1219 0x2134350869f12de))) (q (q (w 0x250e033894295f7 0x682422c32d1089 0x2bfe1578afd840e 0x184a422c8451181) (w 0xc144624b0188be 0x2c0e070896c918b 0x14e2582c36b091d 0x122a583c4c308be)) (q (w 0x196c14e4b09899a 0x14fc3224b0b84b2 0xa2c1358a64961b 0x32c08b4b0f8522) (w 0x2c4e2e986a09623 0x175c58ac3ab0ae9 0x172c34d4b178cd2 0x19bc52d4b198cd2)))))) (q (q (q (q (q (w 0x2c7628e86a09637 0xbb413d4b1f8ba2 0x19bc25c4b2181aa 0x2c960f781709647) (w 0xa42412c66f1049 0x1262593c1650582 0xc2c14e4b298702 0x108425c4b2b81ee)) (q (w 0x9644e34b2d896e 0x2cc62018498965f 0x2cba599c22d0689 0x12da59ac6610652) (w 0x12e259bc4b3009e 0x19c08d4b39809a 0x1a6c554869e9677 0x2cf607f811a9553))) (q (q (w 0xa62405c65b1015 0x18ec59b4b3f82ee 0x3b44ed4b418c62 0x2d1617187ec9687) (w 0x3345a3c0650239 0x2d2e0fa85b09693 0x15f25a6c47b1651 0x16c25a7c66f075e)) (q (w 0x22c0544b5183e6 0x2d4e22686108117 0x21ae08e886b0a59 0x11342c6838107b1) (w 0x6942cb4b558752 0x2d5e2e886108b2f 0x12da5acc3bd0965 0x2c942a94b5b88fa)))) (q (q (q (w 0xf8a592c63f0aae 0x19cc15c4b5d88be 0x2d8610185c696bf 0xa325b1c25704f5) (w 0x1b840c54b6584ce 0xaf40b28b6496cf 0x2dae03b83da96d3 0xf6455284050721)) (q (w 0xfa42278ab096db 0x203c14f4ab18d4e 0x12dc1dc8aae96df 0x1792557c66f096a) (w 0x9a4144420d841a 0x8dc4164b7182ca 0x2dce33882b0905b 0xf025bac46b094d))) (q (q (w 0xf641f18423008a 0xa424b839096ef 0x2dee334857496f3 0x222a537c66f14dd) (w 0x19a42be488b8ce2 0x80c0c34b7d8b96 0x1b125bfc5650ad2 0xfba5c0c47b01be)) (q (w 0xa725c1c44b08a6 0x2e1607f8667101e 0x6e011801b0375 0x2b2239bc73704f5) (w 0x1292564c66b08fa 0x11ac32c8b8781f2 0x2e2e2d785589713 0x2e3610c84290bc5))))) (q (q (q (q (w 0x218a5c7c63d1289 0x2e462888655063a 0x26825c9c06b113d 0x130454f49a181ce) (w 0x2e5624d8080953f 0x2e425cbc065035d 0x66c4974b9181f2 0x20563248814925f)) (q (w 0x14a2414c8290949 0x14fc52e4b9989fa 0x2e76321828c9737 0x1414194880b1331) (w 0x1304594499981ee 0x14fc52d4b9f88ee 0x2e86202838c94b7 0x1a945d1c63b0979))) (q (q (w 0x2e9e279890c974b 0x2dc24c4c47b1311 0x24ca5b8c2c105f2 0x2b944b588cb065e) (w 0x218619988609267 0x712572c5d116a5 0xffc2a94b5382be 0x2eae13682b09753)) (q (w 0x12a2497c671125d 0x196c47a4bad8726 0x2ec632d829e975f 0x22ea5d9c65b1101) (w 0x118450448bb8b6a 0x102c5a54a098276 0x2de62018b789697 0x2d5239fc4c50e7d)))) (q (q (q (w 0x19844fd4b558982 0x259615d896493f7 0x2222539c66914e5 0x193436448898c9a) (w 0x1c4e33087128d93 0x2412499c6a91265 0x19645ba49058cc6 0x1c86327872096eb)) (q (w 0x245a14bc66b052d 0x19b457d4917827a 0x2dbe3338b6e95f7 0x15f2414c65f1051) (w 0x2a222bcc5790c66 0x192c45e457d88f6 0x2a2629e8884917b 0x9ea4ffc0c913fd))) (q (q (w 0x16842e34bb58c96 0x9f25dbc7350dd2 0x1640d74bb982aa 0x5fc14f4bbb8302) (w 0x2efe2a08644977b 0xe6423980f3094d 0x193c13e4bc18cc6 0xb24165829a9787)) (q (w 0x23264648566978b 0x2cc40158551071d 0x2f1e07f81188aa3 0x288a38cc6150e31) (w 0x2f2608e811b0156 0x21d25e5c0f30949 0x12840798bcd873e 0x167c2a44aef95de))))))) (q (q (q (q (q (q (w 0x18a430b8369179f 0x185e0738a9c86d3 0x2a76335847d0979 0x2dba5e8c1d702b5) (w 0x196c3cf4bd381fe 0x1a443224bd58caa 0x196c3c946918d26 0xca443146938cb2)) (q (w 0x15fa431c1090a22 0x12f2488c6691222 0x17ca5ebc66b0a36 0x2bda5ecc1fb0406) (w 0x253a57bc6250c3e 0x11d25edc2bf032a 0x14425a4475899a 0x11425a44cd809a))) (q (q (w 0x168430c4bdd8082 0x2f7e2a6854b07ee 0x2f8633783af1235 0x42619481090531) (w 0x1a1a5b5c38316d5 0x20a25f1c6750a0e 0x12925f2c0f90a22 0x1a225f3c0f90a12)) (q (w 0x1c3c1d24be99016 0xdc0688beb8d86 0x206c4f3811b022e 0x1fda5f6c0f908d6) (w 0x11441f747f784b6 0x1884400445188b6 0x1b04371818888b7 0x20062c18a5a8c43)))) (q (q (q (w 0x296e2e288ab0e69 0x1d6a5f7c8030569 0x1832220c7bb0882 0x1b1a0f2c1ef03ca) (w 0x61a036c06d0d6a 0xfd2363c6e90dc2 0xc3427c46e18a1a 0xd7a5f8c343068e)) (q (w 0x18ac2b34bf38272 0x2fde0bf8bf5853e 0x11fc339810d096d 0x2fee0a7827c97f3) (w 0x2ff60e1801f0379 0x2ffe32a86570fcd 0x30060f981e906bd 0x22aa601c0f9022d))) (q (q (w 0x54c13c4c0581ea 0xaf44604c078c96 0x13ec27a87149813 0x302e42686a489eb) (w 0x21d2590c6511641 0xaf44d04c0d86ce 0x24ee0bb893a981f 0x2e1e32f8511170d)) (q (w 0xa6a608c5810aed 0x5fc0d84c1382fe 0x195c12c8c12982b 0x305e033811c9827) (w 0x30660bf80f70531 0x2f4a60dc0d30231 0xca414c4c1d82fe 0xac457982b2983f))))) (q (q (q (q (w 0x3086342829895e7 0x218a084c17f0211 0x19a434e48638cb2 0x30961c985789847) (w 0x1af615c83930d79 0x2392613c1771201 0x4142524c2981fe 0x30b610e88729857)) (q (w 0x206a617c40f10e9 0x301a618c0ff13d6 0x127c14c4c0785d6 0x7842a54c339302) (w 0xbac3774c3583ba 0x3b415c4c3785ca 0x8744194c398616 0xe84085892c9877))) (q (q (w 0x24b60ee83468217 0xac261ec6d70dd1 0x30cc60e4c3f8cda 0x18dc1444c3382fe) (w 0x310e03581b29883 0x2ce256cc30b15b1 0x1441de4b3980a2 0x311e2dd8618988b)) (q (w 0x1b8a624c275068d 0x31365bf8c4b8d82 0x313e2d0859f0c31 0x2b12628c04b0779) (w 0x27c2629c0cf0186 0x270c374406780ce 0x315e069811c98ab 0x45a44ec4fd1139)))) (q (q (q (w 0x2b2c2a44c5981e2 0x30c43a4acb8a9a 0x316e12f829a90eb 0x6ca62ec06111d5) (w 0x153262fc14b044e 0x2602630c15106e6 0x14b2631c1810742 0xc443674c65886a)) (q (w 0x29c40d38a3c98cf 0x31ae03583a298d3 0xf42636ca110dd1 0x34443e4c6f80d6) (w 0x1ba40be88aa98e3 0x3cc07e86c298e7 0x31de0a681ae98eb 0xd0263cc5bf0dd1))) (q (q (w 0xd44724c7b8456 0x1b7a63ec0ff006e 0x2fc6014c7f8dca 0x31fe63f81889903) (w 0xc6e18d83110dd9 0x24de2db8937100d 0x183a470c17f11c1 0x75c13c4c8388ca)) (q (w 0x321e3118566990b 0x42a644c5b7121a 0x69c13c410b830a 0x61612c83411102) (w 0x53c1b587191109 0x322e21683da910b 0x223a410c36b1041 0x22aa447cb210c5a)))))) (q (q (q (q (q (w 0x3f408c4c8d81ae 0xf40d84c8f80b2 0x324e1d28c91806e 0x80416481dd0dd9) (w 0xd1c0d881b30d82 0x325608a80fd068a 0x24b60d6892d02b5 0x31d436183a1094d)) (q (w 0x6c40198b74992f 0xd025bac1810742 0x99613282d10596 0x1c54168c3710911) (w 0x1fcc2538415099e 0x11ac32c8649192a 0x99431780c501a2 0x196432486c11156))) (q (q (w 0x2dd406280d108d6 0x105c2e344cf8a7a 0x28fc0d389271302 0x28dc397873b0b4a) (w 0xf9c283827e96eb 0x69c49385c10dda 0x1cbc5ba85a5147e 0x89c32c8c970d82)) (q (w 0x290a493cc63043e 0x22ac38a8aef073e 0x8bc4934a4388d6 0x11ac32482d1099e) (w 0x3140688273099f 0x324425349279806 0xe92577cc750d86 0x324a5bac4a7082a)))) (q (q (q (w 0x11ac3f984a7082a 0x1964577870f192a 0x324606280d108d6 0x2dd264ac46b114a) (w 0x1b0c3878b8901f2 0x314068846b0cb2 0x326602c889e96eb 0x1c8c2244b7596ea)) (q (w 0x22dc1cd83950d86 0x2dd4503836b0d92 0x8b42f480c501a2 0x11ac4524395992a) (w 0x324411787e88893 0x300c49383950892 0x1c8e64c88aa872b 0x133e06280d1099d))) (q (q (w 0x13d4493c6c90a59 0x13d607e88ab0a52 0x13ec02c806b17d5 0x13d43f984a70236) (w 0xe54267846b0cb2 0x300c06280d104e6 0x133e5f383e6872b 0x122a1cac3950f01)) (q (w 0x52c51f44f58c92 0xc4c18b8bb70dd2 0x30cc38088ab061a 0x11245f54b7598c6) (w 0x112606280d1082a 0x3440628b7514d6 0x11ac40d8415102a 0x1e0432c80ff0fe6))))) (q (q (q (q (w 0xe6c5f64395872a 0x1d844c1876296eb 0x7ec0c547638ee2 0xfba3b8c1af0366) (w 0x30ce2718bb789d6 0x2c2452180f3022d 0x31846318b890cb2 0x1924235853d05a2)) (q (w 0x3145f38a429613 0x318c63082d11612 0x11ac32c86490a7a 0x129c01e81ae9487) (w 0x1dc207ec0fd00b2 0x1ae425386df022a 0x34423580fd0892 0xe543d74b09818a))) (q (q (w 0x51c52b879c872b 0x20540668b09017e 0x2e2452183950cb2 0x325c16884ce872b) (w 0x11ac40d84150c92 0x34432c80ff0fe6 0x1122168c815018a 0x105440a82d116ea)) (q (w 0x3fc3f9846b1036 0xb463c083950cb2 0x62a1cac65917c5 0x2f4407e4449838e) (w 0x133e36e8aef0d86 0xc3c1a182cd0269 0x24e10f84f90126 0xe8407e8bd11925)))) (q (q (q (w 0x1bdc37c86b50db2 0x18ba07ec4cf0e1e 0x99416485610cf2 0x24c1a38345125a) (w 0x2844366806517ce 0x2fac36086db099e 0x11ac32c84a700b2 0x9cc32480c501a2)) (q (w 0x2fac470889f00d6 0x1ebc44f806b00b2 0x31406882d10a22 0x3e42538415102a) (w 0x24e5c4846b0cb2 0x9965238a250f39 0x15860d78bd10361 0x291c17989ed03c5))) (q (q (w 0x1bb42b385c70452 0xc9418f82570c56 0x5fc60c86c1053e 0xfe41328bed0742) (w 0x129c1bb80fd07ee 0x9cc267873b0e0e 0x11ac244833d0cb2 0xd9c1f340fd8c92)) (q (w 0x14445f3848901fa 0x129c20a80cd017e 0x3440628649099e 0x24c32c846b04e6) (w 0xb445c4881501f2 0x19b43f340938f02 0xbd207ec2b50ce2 0x34c3c441cb8396))))))))) (q (q (q (q (q (q (q (q (w 0x24e601809303c7 0x996175815304ed 0xb462c3845f07b1 0x18ba179c25f0dd9) (w 0x2d9c37443778abe 0x32244bb885687f3 0x157e0ce857a899f 0x19e6196833103a5)) (q (w 0x1b7c3b846cd8566 0x52417582768db3 0x1cee33b8a0c8def 0x1a2a3f9c1db0365) (w 0x2dea470c6770592 0x24b62c085cb0a7e 0x1ba24f6c66d0571 0x1ba2110c2290442))) (q (q (w 0x27d2506c30f0632 0x53441749f5844e 0xb4c3174a4381ae 0x1d7a52bc29b05a7) (w 0x13fc3ed475f8ec6 0x2bbe08384a68ec7 0x19a429f85cb1821 0x19b4199869e9613)) (q (w 0x2f8e0bf856a96eb 0x154a1cdc39b15dd 0x4144ef4aef8b02 0x277e29f8aee820b) (w 0x24a52bc25f14ad 0x25145794aef834a 0x2516133866d0666 0x1862608c3130dd9)))) (q (q (q (w 0x325c1f34c61863e 0x122c24480c506e2 0x1964324846b159a 0x2f6e1338bda98c7) (w 0x2bec0ae82ff13d1 0x318c3ec4c9184ce 0x32423ecc79517b6 0x1f64355879d0582)) (q (w 0x318c5f647d98126 0x1eba5edc46b114a 0x13fc2798bdb0fb2 0x1f663f585090a1e) (w 0x1e163248af50f09 0x1e2e3248af50f15 0xd745f6c2371245 0xafc19986ab06c2))) (q (q (w 0x229c3c18787027a 0x14245ed881501a6 0x1e143c584ff0a1e 0x1e0e23580930fb2) (w 0xd8c3c2c2ff065d 0x232c571478b86c2 0x1e2e3c582370482 0x1f8c59380cd148d)) (q (w 0x20540498783017e 0xd8c120832e8127 0x24c0f1478386ba 0xd82049c7af102a) (w 0x20b23ecc32f105a 0x2c9e1b1835d065a 0x129a5edca2916fd 0x31d408d86c3006e))))) (q (q (q (q (w 0xf9c32c846b018a 0x122400b850f18c7 0x142440a846b0c92 0x19045a2828e9923) (w 0x1eec0b285910aae 0x32441b883670fc6 0x12241b287810f3a 0x19242358815017e)) (q (w 0x1bb21b3c09315de 0x1e2240ac2e505d6 0x24c1b3879d0e4a 0xd9e06987868127) (w 0xdc4287850918c5 0x11ac2458489159a 0x26043f245098c92 0x2ba45b4472582ee))) (q (q (w 0x1e0404985090fc6 0x2bd43c4409395de 0x24e324846b0126 0x2c02235c5b50d41) (w 0x164c0e145098b26 0xc0c3ec4787849e 0xbee355878305f6 0x30223c1c0f91621)) (q (w 0x15464547d982ca 0x1e22295c11d0a56 0xffc1ee4ae98c3a 0x2bd635387e895df) (w 0x2d1622f85930c21 0xd12049c0931711 0x8040c44c09844a 0x318e1b683cc8313)))) (q (q (q (w 0x2dca049c5110125 0x24c5c44c8b832a 0x70c2c781748127 0xdb46064b898376) (w 0x31406886c2981b 0x324e0eb83469923 0x224264ac5bf0d11 0x1ab43d748918d5a)) (q (w 0x32160ec8c84992f 0x2c9e5938bed1269 0xf6a5f6c92b0aed 0xcea1bfc45306fe) (w 0x114e13381eb0d9a 0x15da3c3c07b0f0d 0x4e41ac45cf8b9e 0x155c5d085549937))) (q (q (w 0x327e2da8576993b 0x17c2650cc9107cd 0xa45d04ca383ae 0x1a225d0c5570aaa) (w 0x5740e94ca58c4e 0x329e145829104d2 0x159a654c39f0945 0x2f7a2ddc5bb0306)) (q (w 0xc141474cab8c46 0x32be01a8620995b 0x227a593c13d164d 0x16d42bc4cb180aa) (w 0x32a62868ca89967 0x123265ac9290015 0x22ac50645458a8a 0x32e622a8612996f)))))) (q (q (q (q (q (w 0x2c02593c2bf164d 0x4f417d4b6d96da 0xe861d08bcc85f7 0x122a5e6c3931965) (w 0xbac0ac4cb38ca2 0x74a65dc27b04fa 0x304211cc2430472 0xc7442b4243861a)) (q (w 0x32f600882769823 0x1fba65fc1dd0395 0x12c1dd47ef8cbe 0x129407684ce8097) (w 0xb8c13b44cf8cbe 0xac44568af29983 0x331610982ae9987 0xf72663c5cd0af1))) (q (q (w 0x173430843918722 0x16fc2de8caa9993 0x32ae39d83f50d16 0x332e1c2816f0aad) (w 0x70a666c04d0af5 0x17642bb4ccf905a 0x2fb65f6857a99a3 0x331a669c3ab0af1)) (q (w 0x230c6684cc78756 0x3322461c66903a6 0x19c45f74cc9889a 0x2c562e68b1497df) (w 0x94a5e6c1771799 0x28605480a10416 0x62a105c6c11029 0x89440a4c4b9896)))) (q (q (q (w 0x33562ec892e99a3 0xc5418c8b671419 0x311e2dc8c4696cf 0xb8405d84dd0905) (w 0x6c205dc26d1116 0x130c5f0405d80ba 0x2a7628f8a9c89bb 0x20025f0c267181d)) (q (w 0x161c66348018cde 0x4163338104981f 0x2c522f5c6710bd5 0x76c5294b158b0e) (w 0x21161a4884494a7 0x2ee25f3c47117cd 0x19443fb4bb98c9e 0x302e3368c0a8fef))) (q (q (w 0x2f8a54bc66f152d 0xb043c54be38cca 0x224609e88908f17 0x16ea430c6a910c1) (w 0x194445745bb8cca 0x30c63338c30915f 0x2512085c6670215 0x197464449458576)) (q (w 0x331e326854c9913 0x290263ec66718f9 0x19545f44a418c9a 0x211615d884497d3) (w 0x2492430c2bf10c1 0x1754308492586d6 0x144460845d5889a 0x18c431e82b89823))))) (q (q (q (q (w 0x16f42db8bea8c63 0x33660f085f099af 0xf6a66dc14d04f9 0x31f408d4cdd96f2) (w 0x1db6066876c99bf 0x1bbe11582250ddd 0xaca670c31d07e9 0xfd2671c6330c82)) (q (w 0x19042da82b90616 0xe4c076857b0af2 0x13f4338887f094a 0x339e12e827c99cb) (w 0x99413b81550e6d 0x4e449a4ce98c9e 0x33b617284f899d7 0x151a677c19b03a5))) (q (q (w 0x33441a24cf1843e 0x33ce18d8cd18686 0x33d629f858310d9 0x6f45fe81ef02e9) (w 0x82610481d297fb 0x30e608b8c390685 0x152a18dc22b0635 0x2d8c61c4cf794a6)) (q (w 0x200c35e4b6385da 0x1a1c18585b50af2 0x13f467286250fea 0xbbc37646bd8ce2) (w 0xc6c1a342ef85ce 0xbc4376431b8686 0xda438a42f185d2 0x30e6009854c86d3)))) (q (q (q (w 0x33cc18d81c71029 0x33ce13682b899cb 0xc2c2bf864116e5 0x20a43fa83930b6a) (w 0x33e633884a50946 0x2fa42da8c251861 0x2cfe07f8b3f01fe 0x31fa612c4730c41)) (q (w 0x80463e81dd0592 0x204c14f8bc7117a 0x3fc3338259105e 0x2f365e6882899f7) (w 0x309267ec89d16de 0x2e145b784a5064e 0x9da612c0ff0cce 0x33f2649c2eb1926))) (q (q (w 0x2fea67ec4fd01fe 0xf42514bfb8c9e 0x34062ed857e99ff 0xfba624cc490365) (w 0x105c5404d03870e 0x197c2518829133e 0x341601b8bea9503 0xf3236cc6b90db1)) (q (w 0x8143fa4d0787e2 0x197c5408829094a 0x2dbc67f8c249503 0xc4427c4c2581fe) (w 0x2a188c3470686 0x175c6814cff84de 0x252e1c9894a9a13 0x129425384fb1a09))))))) (q (q (q (q (q (q (w 0xfa41f5852289f7 0x141c23884a48a47 0x17cc2d18c789a0b 0x1c5411084370bea) (w 0x22ac083899e8443 0x168e2398c2a820f 0x30ae19381791101 0x1d1a49ec93d0941)) (q (w 0x14a3a3c22f0466 0x14e1db857f0852 0xede3fa893d07e9 0x1fd61fd841d07dd) (w 0x288a49ec6790df9 0x2ef263cc27704ba 0x190c1584bbd84b2 0x48c1704d0b8c6a))) (q (q (w 0xb8646f828e8247 0x343612682c106b5 0x343e160815d0511 0x472688c4790c89) (w 0x34560358d138196 0x2c7268bc5171631 0xe646144b1d866a 0x177458e4d1982fe)) (q (w 0x2414185846a8bbb 0x3a258ec0ff1862 0x179c3074d1b815e 0x25ec49081b29a3b) (w 0x34663338d189a3f 0x3fc58e84f30945 0x34860358b3c963b 0xd125f8c2ef17e1)))) (q (q (q (w 0x2fc65f88313043e 0x3322634c64718d1 0x16dc6344cc98b0e 0x79c1294c6992f2) (w 0x243431284ce9a47 0x243431287ee899f 0x24360ce8b728fdf 0x2f4a692c17f1911)) (q (w 0x16dc5fb4c219842 0xd0c115824297ef 0x3b441f4d27868e 0x40c0834d2984ae) (w 0x31e43934103933e 0x31d2083c14f1352 0x1844e7499f80c2 0x16e41cf881e939f))) (q (q (w 0x156c29f859898f3 0xd942ce81470ab2 0x1a44b185f50366 0xbba118c3c30462) (w 0x16661a18345043e 0x349a1cac5b70729 0x313c2fa496385de 0x349e1cc8b1c8beb)) (q (w 0x34ae06780c30d85 0x34b62c8838107b9 0x34be314849d0ac9 0x30e647581551871) (w 0x4725b1c0cb16c5 0xe6445b4cbd997a 0x34ce63a87069a63 0xf6269ac9ff05dd))))) (q (q (q (q (w 0x255269bc3e3008a 0x11541f749eb93d6 0x18c4c24d39889a 0x34ee00b83cc930b) (w 0x258a239c4731795 0x31325e5c11713fe 0x128a626c3991782 0x3fc61889050d0a)) (q (w 0x18c3148c4c9a7b 0x3e444f895500b6 0x1ae44ff82a0989b 0xeea69fc6df0dc6) (w 0x35062ba857700a2 0x1e826a1cc3513dd 0x1b026a2c7731726 0x1562150c9ff0542))) (q (q (w 0x8d26a3c16f0716 0x214465546f18de2 0x32ae21185e290a3 0x18c425e82130ae6) (w 0x19b434f86a10c76 0x146c26184b29a93 0x15d444a81d29a97 0x18e433d867d0bd6)) (q (w 0x1aa42e5897f1846 0x18ec6a548958666 0x15e26a6c673123e 0x331a34cca970d32) (w 0x39c4b64a9786d6 0x11dc25f84b2998f 0x26462e689909a9f 0x31ca438c8710915)))) (q (q (q (w 0x1cfc3dd4c7382f2 0x35463ed87c90fc6 0x104420786290941 0xbc617887368943) (w 0x2a5608d8a95079d 0x278e1f380ef13c5 0xae2425c2bf1095 0x32c5a34d5380a2)) (q (w 0x2dd628b8b749aab 0x12ca6abc0cb182d 0xdac5274d598752 0x357606988b89ab7) (w 0x35626afcc870d11 0x2a6acc5190986 0x2ab45fc8d61954a 0x1464261844b0752))) (q (q (w 0x14fc677857e955b 0x2364490877499df 0x35961958c949ac7 0x19bc259863f0afd) (w 0x35a631f84b29acf 0x2ec26b5c41b07dd 0x19ac6a54bb184b2 0x35b645381169a97)) (q (w 0xefa6b7c0050221 0xed45bd44ad895a 0x3c08b4b7b8bae 0xcc5204d718236) (w 0x29065668117023a 0x2c226b9c13f014d 0x2cc26bac92d00a2 0x25744734d778c86)))))) (q (q (q (q (q (w 0x4c4d8495d82de 0x474247848b0066 0xdc2b449b1822e 0x297c08d8d79806a) (w 0x9bc08680bc9af7 0xd443b4d7d88fe 0xa646b8811b04be 0x196c4f0872d053a)) (q (w 0x18dc32184b28e5b 0x35fe04987a490ef 0x27e2118c4430461 0x2bcc1b0844384da) (w 0x11c428389969b03 0xb044658ca68a0f 0x146c4048d4a932f 0x360e18b8be8994f))) (q (q (w 0x104620883970795 0x122a646c0c71919 0xef46a74d8588de 0x36261de84bc9b0f) (w 0x1a7c350863b0ba2 0x106c1de4d8b8cd6 0x363e19086ce9b1b 0x2b062b38ac10ac9)) (q (w 0x55432788fb1771 0x23de28d88f69b23 0x361a6c9c111096d 0x1a826c3c3ed0a2a) (w 0xef46c984230666 0x364e355851b0cd6 0x1b026cac0350231 0x17926cbc0c501a2)))) (q (q (q (w 0x36662bd85750426 0x2cda6cdc06b1835 0x145459b4d9d8a32 0x191426f83ee9b3f) (w 0x2d426d0c53f076a 0xaec50f85570b02 0x25b41c5816f1a8e 0xe2e29f8b6904ce)) (q (w 0xa04474c8e90ab1 0x2e0423d82dc943f 0x344633d8d109b47 0x369615e81930375) (w 0x21e222bc45707b9 0x369e1ec8ba99752 0x1b4c371844902b5 0x3fc07986b50d82))) (q (q (w 0x47408d8039002a 0x8bc03589010366 0x5c400f83dc81e7 0x21e42a981ef07fe) (w 0x260c026894e82e3 0x1ae21eec2670576 0x204c06c43ff8186 0x20842444105820a)) (q (w 0xa844b144498c9a 0xed44c8482181e2 0x15462a8849892c7 0x27a4c8c3811649) (w 0x107e09c80a9083e 0x248a6d4c5a90aa5 0x2644594423d847a 0x223644686cc9323))))) (q (q (q (q (w 0x14ae2958a7d022d 0x14e427084e71ad5 0x134c2108d0294fb 0x19bc23b8aaf0972) (w 0x29260358a4889a7 0x204414f82011589 0x22ac02d8a0e955f 0x16c01c811a941f)) (q (w 0x36ae0358a949ad7 0x2a8a6d6c0ed1425 0x13941f74ccd999a 0x24526d8c4ed1b5f) (w 0xfba48ac66f076a 0x36d62738db389c2 0x14226dbc4e707dd 0xfec3074db98b66))) (q (q (w 0x237602d88dc9b77 0x4ba6dec53f0e85 0x49a05ac0af016a 0x11ec553412789b2) (w 0x2a9e66f862089b3 0x1ad25f8c9ff17e1 0xdd437f86bf04c6 0x337e1f8837884c7)) (q (w 0xb425adc51516b5 0x75c13b4dbf875e 0x2c40054dc183b2 0x1a9c5264027804e) (w 0x371650683449b87 0x287265cc5ad1971 0xfb42774dc780aa 0x86404c4dc987d2)))) (q (q (q (w 0x866489869c8133 0x74a489c06b136d 0x52c5ef49b7842e 0x3a600280e89b97) (w 0x26da68dcd1b150d 0xb54309861103e6 0x37360bf86b6936f 0x16844bc81d71479)) (q (w 0x97c6394dcf8c8e 0x110e221835a98e7 0x8f649a823d1299 0x33ca49ac45515bd) (w 0x191256fc673065a 0x2bc05884b709b6 0x134c05b86448163 0x11dc058849909ae))) (q (q (w 0x258a058c53f0cde 0x16a44ef40b78cde 0x266214809889a7 0x136e031805b1155) (w 0x258e4968d750775 0xa7c14e86df0311 0x33ce3548b188313 0x107420d88090ff5)) (q (w 0x277e2d589de8ff7 0x203619486551019 0x12f2282c50519c1 0xa7a155c6430556) (w 0xe4c2b24ce181f6 0x374623486290966 0x14fc2c182130af5 0x177c2f2866f075e)))))))) (q (q (q (q (q (q (q (w 0x2fce1288bf28bbf 0x280a05bc581016d 0x1aa42f34a0380ea 0x1a326e9c60d0c26) (w 0xee45914dd58cd6 0x9bc08682b49647 0xeb46964dd78ce6 0x1ab46414d2d80e6)) (q (w 0x7742a74c8384a2 0x3a600480e88a9f 0x2b5c6ecc1d90689 0x14a26edc3170e5a) (w 0x25dc64444f789ee 0x248c1ac497790ae 0x377633d8aa89913 0x1cb252cc6a914b1))) (q (q (w 0x3dc1a1834503b2 0x20d4605472d862a 0x377e10b85e4906b 0x27404d843d0105) (w 0x101c1c640838122 0x33c1ff4091804a 0x1a9431e82b08137 0x1034250409d8cda)) (q (w 0xb540f3820887ff 0x258423f81108413 0x101e335851b0966 0x2cb425c83d515b9) (w 0x10f641888ea881b 0x1da2250c177193d 0x4c1ba44b98196 0x23ae6a887e89063)))) (q (q (q (w 0x2b7607780f5196d 0xd0c1a3811b044e 0x30160778c04965b 0x327e3e480930fa5) (w 0x2f0e246862d1785 0x32de33883b30abd 0x135c6f0cb1507dd 0x154c0b584090b62)) (q (w 0x19c41c08cf511e2 0x378e65b8ccb0016 0x12044344de58a7e 0x1f4c4df8b1a9bcf) (w 0x2fc3c0822f1082 0xa3c3ec87e90f5e 0x16740f985ab13d2 0x5ac2ab855506ca))) (q (q (w 0x37943e482670a7e 0x120443748418b06 0x21346ef857690df 0x19c405d828b054a) (w 0xaa436249bf84ce 0x32726f2c2670516 0x210629f816b1082 0x24bc64ec2170571)) (q (w 0x26fa6f4c6710336 0xb541f783bb1316 0x19c43a182b90846 0x73c00482670a7e) (w 0x2cc23f847b0c76 0xa2a4dfc4810172 0xa9613382d5054a 0xe3416acde10b61))))) (q (q (q (q (w 0xa042ab8555080a 0x14fc33880bb12e6 0x11ec31d81cf000e 0x2ee24080b908fe) (w 0x2ec15289bf0aed 0x2ee29f86710166 0x4341f7898b0775 0x15dc15c84231256)) (q (w 0xb6c33f80090e86 0x99c05d86451136 0x73c0e886710a7e 0x155420282d4854b) (w 0x25cc1428ba10aae 0xa946f280df015e 0xb7416c867f05b6 0x19c40e780bb0c8a))) (q (q (w 0x210205dc2670a7e 0x15540f9828f01be 0x14fc0cd81d302d6 0xa9605d800704ce) (w 0x1a5c2aa85ab1bbd 0xad432281d3050a 0x2bc0598de90572 0x1d0c21180bb04ce)) (q (w 0x19c429f82a50aee 0x15540f9828e854b 0x2aac32242d582d6 0x74c66a8de90172) (w 0x19c405d82a505aa 0x25b205cc2670a7e 0x2ee0b78ccb1742 0xa3c0e9848312f9)))) (q (q (q (w 0xeec5d085ab07da 0x140b78ccb0aaa 0x120604987ca854b 0x1fac4becb910f5d) (w 0x19e4486498b8fa6 0x2ec05c88410016 0x262c29f82670576 0xe2416a85b08177)) (q (w 0xa942ab85551742 0x674005816f1996 0x19c42bb8575125e 0xa9605c82670a7e) (w 0x5bc5328cb70719 0xfac2d888790aaa 0x19c444d86450906 0x172c05c82670a7e))) (q (q (w 0x32dc0054483854a 0xb542ab80291742 0x2e4133853f02d6 0x210424180ba9083) (w 0x2c66583ba8177 0x176c6f48743009e 0x99c29f80bb0336 0xfba05dc2a50172)) (q (w 0x191423c8d031b52 0xeec02782b905b6 0x2bac0e982670ae6 0x19c405d853f0bd6) (w 0x5bc00542a58b9a 0x2a2b9c19d0907 0x6742b9892f91ce 0x2e4152857b0ae7)))))) (q (q (q (q (q (w 0xa9633880bb0a7e 0x24be005816f125d 0x2e429f85730aed 0x155a2b9c6710176) (w 0x19140b582d5092a 0xae44958697109a 0x6743a1804f1bd2 0x2e4133853f125e)) (q (w 0x12562b986710176 0x15cc24a8de30549 0x294205dc53f0176 0x2e449742a582ee) (w 0xee42af44958a7e 0x17342d8455f8ce2 0x29941c4855507de 0x155a2b9c53f0016))) (q (q (w 0x74c45a85730906 0x15ec2ba819b1082 0x125405c82670ce2 0x15ce29f80bb0abe) (w 0x74c0cd85cf0b61 0x15541c483ef116a 0x2104005816f0aae 0x125405c82670ce2)) (q (w 0x15cc1da853f0abe 0x16043f440b98176 0x213434040bb8172 0x21340b58cac892b) (w 0x2d7c32281210d02 0x43423f80db0d8a 0x486133853f0ce2 0x5bc1c484090ab1)))) (q (q (q (w 0x15c429f81210016 0x4861f583b90172 0x5bc1c48a1f05c1 0x434257800b0c8a) (w 0xac415c82bb01da 0x15c4133853f0ce2 0xb8609083b90172 0x12be0b783890ab1)) (q (w 0xd143b988b70f41 0x35f414181f7043a 0x375c426830b024a 0x5ac2ac83650122) (w 0x191416d8681109a 0x1024257800b08fe 0x160c133853f0ce2 0x2e42b883930b0a))) (q (q (w 0xb8409083eb0772 0x16bc04681f68123 0x375c65a88cb02d6 0xaec1988679108a) (w 0x19c4170809104ce 0x1562046c0b90ae2 0x27643d0409196a2 0x46c46c81218eea)) (q (w 0xfbc23e886883ef 0xed4133853f0ce2 0x299c3dd408d811a 0xad2170c0bf0f02) (w 0x19c415d89290226 0x11c425344af84ce 0x1bfc38386e718ea 0x6466f84370862))))) (q (q (q (q (w 0x8bc45b8c4314c2 0x2bc0f545738cb2 0x12bc5b982b50cf2 0x19c42b987a30576) (w 0x1ecc3df839304ce 0x16142c185430eee 0x15ce04680b90ae2 0xb6c13381eb0929)) (q (w 0x26bc01488e8892b 0x12bc005816f01c2 0x2b4c3228495015e 0x24a415a83bb07da) (w 0x160c133853f16e6 0x23433880b90ae2 0x1de453387b48053 0x24c55984958126))) (q (q (w 0x1b1602781128d2f 0x1ed2048c2810121 0x8bc04987791886 0x160c04987790f4a) (w 0x24414742818b0a 0x2bc1c68281028e 0xeec1f486c5000e 0x160c133853f009e)) (q (w 0xaec04680b90b02 0x1252048c5730052 0x16140468573017e 0x1ed224ac0b90b06) (w 0x1f52362c779116e 0x24c3bc87a513ae 0x12541478305109a 0x2342c285830d2e)))) (q (q (q (w 0xae42b980290576 0x19c405c85710122 0x51c140409184ce 0x15cc01482bb0122) (w 0x1f42014c08d0172 0xa43e380918126 0xa605c8581011a 0x1ee42c28b930efd)) (q (w 0x23605c85830b02 0x12bc41c896916e5 0x1f42140c2670576 0x23605c8581011a) (w 0xd0424ac22f0f01 0x228410d44af8616 0xae402783bb084a 0x16142c18267095e))) (q (q (w 0x2e42b886710ada 0x28a2b6c2e3011a 0xd1c0e9874703e2 0x2c03f88f105b2) (w 0xfa4212841b0716 0xae4141804f0776 0x160c133853f0562 0xa0469182e3011a)) (q (w 0x16142b886710052 0x12bc05c85810ada 0x23405c858505c6 0x2e42c28494895f) (w 0x23c0504495811a 0x347c27485350adb 0x51c0b588d3098e 0x106c14785510716))))))) (q (q (q (q (q (q (w 0xeec30b846907d2 0x99c076804f094e 0x1e0432c82810726 0x16042b88029095e) (w 0x12be05c85830b0a 0x99c25788330571 0x125433880b90ae2 0x17240ee831a892b)) (q (w 0x1b742f8815b0406 0x1c1c382859d0e22 0x10c466f85590dfe 0x310c53081470032) (w 0x1b1411783651202 0x150c24a87790f6a 0x160c139853f0aba 0xa424283930b0a))) (q (q (w 0x1dc20adc08d0172 0x1bfc1bc80010032 0x2f9c37586e70dbe 0x22dc53084370862) (w 0x1e843d2806b0cb2 0xa04046815b0ee6 0x160c2ae85430526 0x2e42b883930b0a)) (q (w 0xfba046c029090a 0x56e6a384d70812 0xa0626f84ed0249 0x4345c08da31b42) (w 0x11dc322815b0016 0xa404683b9076a 0xa6133853f0ce2 0xa041f785210d01)))) (q (q (q (w 0x2e046d184bd09be 0x11dc3228029021a 0x236338853f04ce 0x351c147840916a1) (w 0x1a546ef415b82de 0x12f42bf8b5f084e 0xa06338810f033a 0x2a0adc0e702b5)) (q (w 0x1914140815b011a 0x99c29f867108ee 0x23601480b90b02 0x74c677819b1939) (w 0x56e01482670ce2 0x1dfc3d682df0eb1 0xa3c18281248337 0x368c26f815b02d6))) (q (q (w 0x23c406f82671702 0x66a140c53f0ce2 0x25bc677419b83ee 0x7ac17c88cb03ef) (w 0x99c33882bb144a 0x7dc0e942df8052 0x20e40f5831b85b2 0x23c406f802904ce)) (q (w 0x2aaa1dcc53f0ce2 0x2f943d8443185b2 0x244421844958f4a 0xb6414080290552) (w 0xee429f867111e2 0x27c29b81448863 0xc140f381f10146 0x264003807f0862))))) (q (q (q (q (w 0x19c41dc82a90afe 0x66c00480290a7e 0xa0407680df05be 0x2e42c185810b0a) (w 0x13a4298856c828b 0x1544263853509ce 0x66c0a2828f02d6 0x11ec046858104ce)) (q (w 0x1614140807f01da 0x1c05c85830012 0x46a0a2c0df05be 0x23c050819b9ac6) (w 0x14d427384e90a62 0xa3c0b58551098e 0x1604133814505c6 0x1fc076847b011a))) (q (q (w 0x160c00485850502 0x37c16f80070172 0x28633e891080ff 0x51634083ed0bc9) (w 0x15fc0a2867b1a11 0x287c6a3800b033a 0x5ac147830503e6 0x14fc33881cd039e)) (q (w 0xa405c858104ce 0x1ac3c0414580fe 0x56c076811b0f76 0xa0605c85850b06) (w 0x14d42748ad50335 0x10a42a880ed098e 0x2ad414782b907d2 0xb6416d82530bca)))) (q (q (q (w 0x15fc050828103a2 0x2e42c085850b06 0x99c322808d0052 0xa3a0cdc6710a7e) (w 0x67467782d90906 0x2e40a2819b0ade 0x99c322807f0052 0xa2a0a2c6710a7e)) (q (w 0x19140a281eb0636 0xa4133853f0ce2 0x66e5c887d2828b 0x1fac0cd8be50f49) (w 0x33bc0e985b50bb2 0x94e04680290ce2 0xe6c37689ff1805 0x8bc09087790eba))) (q (q (w 0x2e4c3dc4121868e 0x1de2140c7d10efe 0xa0411781210cb2 0xd0c1a3831903ae) (w 0x51c14782e305fa 0x310c3dd4121858e 0x4841408781045e 0x16042c2858304ce)) (q (w 0x514234808d0172 0x35143d2412184a6 0x2e42c285830242 0x3cc3dd4121811a) (w 0x2e2a079c7e90f02 0xe1c090814582d6 0x48a090c2df0a7e 0x19f442682b10506)))))) (q (q (q (q (q (w 0x99c33881d10bca 0x22e40ad4123833a 0x2c0ce857f0246 0x48405f80e701ca) (w 0xa405c85810ce2 0x5141f583e900fe 0x377a090c53f070e 0x5ac4f44123909a)) (q (w 0x1f4a0a2c6791196 0x5143d780f381e6 0x9cc2ae8543042e 0x6742bf85810b0a) (w 0x234014853f0ce2 0x3ca10bc0b90b06 0x16042ae854304e6 0x2e42c1808d0b0a))) (q (q (w 0x14fc2bf85b5092a 0xac415d808d0052 0x19c40ce8267042e 0x175c68883ee811b) (w 0xa40ce857f011a 0x19c429f82670242 0x2c073838a811b 0x1fe03f8121011a)) (q (w 0xaec486896f0289 0x19c40ce857f04ce 0x512046c0290a7e 0xaec338897312e2) (w 0x232c17f81f681e7 0x2bc00589af05f2 0xaec16f808d01e6 0x23601482670ce2)))) (q (q (q (w 0x1a02079c10f12cd 0x132416e84df17ae 0x11fc48e8d7d0c8a 0x24c13386710fa6) (w 0x2e42c1853f1b5a 0x2d7a090c07f0052 0xb8c1a0830b184e 0x7de1178267051e)) (q (w 0x14c2bf81230571 0x6b4005805502ee 0x51c0b7816b0366 0x1604133853f0ce2) (w 0x56a014c0290172 0x7dc34b82fd060a 0x4846d68029051e 0x2e42c2858304ce))) (q (q (w 0x160c3dd80bb045e 0x23f419d40298172 0x1e02029c26703d6 0xa405c81218b0a) (w 0xb82014c07f0f92 0xa405c85850b06 0xa404687ae8053 0x36c070800a8053)) (q (w 0x2364bd874a80ff 0x1eba05cc9210362 0x36e32582790e62 0x11e424c84e501d1) (w 0x56e1c089de8247 0x230a0fbc9cf0e45 0x207a10bc6390cfa 0x94e32b898116c2))))) (q (q (q (q (w 0xa646b8803d0209 0x41607f8c31100a 0x2492140c66b11ed 0x1b6c35a8d9708de) (w 0xa0e02d80630da6 0x67a163ca111b89 0x10ac33880490422 0x177216dc5750af2)) (q (w 0x13c25642dd8d56 0xb86198884a85bf 0x168a17ec2ff1a1d 0x39c4ae431b8cce) (w 0xd0633d8b748677 0x24d21c3c47d1b3d 0x130c6df438b8b1a 0xee63308d8e8737))) (q (q (w 0x512214c5210ff5 0x198c63c41458662 0x120e30f8d2e8863 0x225224ac64d1ab5) (w 0x8244db44ad8cda 0x28631c80a0895f 0x11221ffc66307fd 0x197449b444986d6)) (q (w 0x14c60618ce689bf 0x30a229bc66517e9 0x187c6e8456d8cc6 0x15c632f86bc8adf) (w 0x33e22b9c66513d5 0x193c61c45a38cbe 0xefe6c983be8b93 0x31322eec06b1659)))) (q (q (q (w 0x69411845e58cc6 0x187e22f8dc28463 0x322a327c3931259 0x134a333c679057e) (w 0x19ec68b44d386fa 0x21344c946958d4e 0x1af64268baa8d2f 0x1a5a362c8630f39)) (q (w 0x217444c46978cda 0x1c464bf8dc28dcf 0x9345a285b517c9 0x226c10385768e47) (w 0x10aa103c6690c72 0xdf41f74743889e 0xe6e1cd80b709ba 0x36223a3c1d70a95))) (q (q (w 0x1d2e3398009021a 0x1d6615d86790561 0x155a3b8cd7f0f45 0xa721c2c583070a) (w 0x208a3b9c2cb0592 0x1dd6337853f0b06 0x1dfe335851b166d 0x1ece03080d10231)) (q (w 0x1ed610082050ad5 0x1ee61e78cdf0799 0x226a3e3cc0d0799 0x5fc3fe47d18bb2) (w 0xb4c4f047fb8cae 0x1afc35a825f015a 0x540ef8acb0da6 0x2b629e884f149e)))))))))) (q (q (q (q (q (q (w 0x1eba169c4eb1531 0x1fac58e86ab062a 0x30c448284a30d0a 0x1f4c07f83931047) (w 0x208e07f88229067 0x17d618682330be9 0xc7c420cc4f0bdd 0xc2c35586a10b6a)) (q (w 0x16dc1908840908b 0x17d43d788450fd6 0x97c2b188408beb 0x132c2fa829d0532) (w 0x132e29e87e90b76 0x145c5c283290fd5 0x117c3ad84cb09e6 0x3fc2168b8308c2))) (q (q (w 0x208c1cf86630fc6 0x295c10286ec873f 0x1c040a5849d0532 0x1e042a68c1d02fe) (w 0x1541ed899b06ca 0x1dbc08b811b13fe 0x1f2426280ff09d2 0x42c3f1853d0126)) (q (w 0xe7c41186631346 0x16540d280ac8297 0x1541ed83e106ca 0x157408b811b1622) (w 0x131407f84e90ede 0xe7c08580930f92 0x14f40a587e90b76 0x2b633189a30fc6)))) (q (q (q (w 0x2e0c1ed80551679 0x20cc056838109c2 0x1f4c04987c9098a 0x2dc441681bc815b) (w 0x20a20a5c2c102ca 0x10ec293439f8ac6 0x46c6b8806d0742 0x129425184710732)) (q (w 0x42c07f84ff0636 0x13fc5e943a18cb6 0x1276325887a8877 0x221c3028a030881) (w 0x15466788671712 0xd843f583010236 0x93415f886106b2 0xcc40c681d1039a))) (q (q (w 0x1eea220c2e101da 0x46c59d805510ce 0x1dbc09c84408997 0x45c26580cb0eb6) (w 0x110617080ed031a 0x253c33685d3131d 0x17a419e87eb14aa 0x11043c444cb8662)) (q (w 0x219a220c2bf04ce 0x1ffc3dd859591c6 0x1f9433987d309fa 0xcc42208c8b0562) (w 0x63426582e101da 0x2b443e94441857e 0x99c3ac86730997 0x1f6a2ddc6ad0fb6))))) (q (q (q (q (w 0x16ea220c6ad0882 0x32222ddc26705fa 0x1d6c588876f0272 0x1e242ca87bb1676) (w 0x3b412684410b76 0x1dba220c2bf055e 0x92c67585959622 0x1f4c255809c8b77)) (q (w 0x6ec2f285510bf6 0x78c02a87c90386 0x1f9408b811b017e 0xac43dd8643134a) (w 0x1ac4359866d0f0e 0x9cc14981a50276 0x2245c444ab855e 0x70c3028a030152))) (q (q (w 0x235427487c88bcb 0x1acc33682b104ae 0x6ec0a385e50d5e 0x165447184ab04e6) (w 0x1abc1368c3e8957 0x12ae255824f0472 0xac433688730fd5 0x1ebc10e823904da)) (q (w 0x1fac60887d28473 0xac43f2866d0ce6 0x107405145e59916 0x13b41f780950436) (w 0x57c00d81d309ca 0x2834604401b8376 0x2c01788ab0dd2 0x33c17282eb0036)))) (q (q (q (w 0x9e406d87c90186 0x9bc13688d504fa 0x6ec0a385e504ae 0x8e43d787e911c6) (w 0x17f405140958c96 0x2e243f581ed0d3a 0x11c5c881c30376 0x28cc00587d30082)) (q (w 0x6c3e441ed855e 0x6ec0a380db11aa 0x12ac04a81ed00ea 0x99c137826d0f12) (w 0x1ebc31b82570c7a 0x19cc0cd87ea8037 0x1ebc00d82b10cda 0x2bc005401b8472))) (q (q (w 0x6ec146804100ea 0x4fc2638a86812b 0x1e1c1ad8361050e 0x1f2426787e90882) (w 0x5940b180931282 0x1f9412582af012a 0x253c3f586351916 0x25615886730fa6)) (q (w 0x11043f48941099d 0x1f4c04a87890b76 0x253c3f286730fd6 0x3b400d8c8b0562) (w 0x1e45a9401b855e 0x36e43187ea812b 0x22b20cdc1670389 0xdf422b41ed931a)))))) (q (q (q (w 0x8645c782548473 0xccc1b0835d03ce 0x8663548a4c83cf 0x2c34334889d0fd5) (w 0x1e7400584d704d6 0xe4c29f80291996 0x11e4586425588f2 0x74c1f7826d0cfe)) (q (w 0x14fc33885eb162a 0x2d1a0adc4d302b6 0x1894659435d83c6 0x1fac54681e30d0e) (w 0x19c42ba85b50f12 0x1f4c1cd87db0a7e 0x2ec0ad87c90126 0x24b43f586550bd2))) (w 0x177 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(13,57430765657770610599968913),(19,98417364869254),(20,127008962437301),(37,963883583378350223),(41,74356022284786947610296468),(46,328789163828887559),(51,4899397649),(54,21762140573662811898560516),(63,99516339626118),(64,1026920227353051177),(65,5435965562736259444524163035881476),(69,62871706577752443885592712),(70,1080969473349263401),(72,131955757547605),(73,712789),(74,70125113957525223443341445),(76,16040190086),(77,216057591799814),(78,77077802650515278864507046),(80,9408970008105223291046),(86,1013427577392259127),(88,571997517233665424539738333316),(90,6936696433976968110220),(91,1085494519158989007),(92,8855337980868839153702),(93,72846340961489030502465719),(108,25389360799403214108672004),(109,17046364215),(116,98966516703367),(117,116558702747783),(121,8523364137141049639047),(126,55617340012335922936791142),(129,14647246270964299276292),(130,391859351230799900),(131,250089278182088114108220383238),(132,572013783363805225),(133,56630687752199),(144,128108608659496),(145,8080646798915438805127),(147,12483518610),(149,364833902961049620),(150,67707889651730002742575252),(153,6375858184),(162,1031430430359216309),(165,8560320680630919962790),(173,72846340961489031307796663),(180,828761848849604741),(184,39881545959620373092647898144558088357),(194,292188910518474554870438731817),(196,970580657874800283588296359942),(205,70126146975193350909526149),(229,2361457992901016780828),(241,12080291861),(242,8892402627796626940069),(243,42540468488705281107735880878813085840),(245,828761849185280148),(246,77378373727310018296209564),(251,1787976883573596178),(259,77078282337941882249027756),(260,12819341489),(261,19647295310230786880356356),(262,1144046262788145329),(267,9408970008657193697449),(268,77077913376038258994585776),(272,980486898678163469707078221865),(273,4362461201),(280,8855468541822558871569),(284,70126147069782688925884552),(286,77378373727311666556936337),(289,1819489987813892140),(297,110621361578704934185582662),(298,315820422606223264895997638682348291366999),(305,1703910595355922326867723553914884),(306,454899300049461268),(315,32988905898004),(319,69825297129531),(320,1148541614467752086),(321,1319610221861609481),(331,5172633490890096238072543470485671),(332,34088551759894),(336,1823997983205769222),(338,91814120202276),(341,74357129229051205103542439),(343,855785096552431766),(347,5704687638),(355,382841705675980841),(360,72846304040972138493558980),(361,8302016736099055493277),(362,70126147164347284642439316),(365,4827787959671130988326630935019688),(366,1148541613930717359),(367,1035947224730230935),(368,869295345141883030),(375,1819489987679600669),(376,8194380697984353468021411825106948),(377,1819484489450373164),(381,9408852893623251181725),(382,869294245831614633),(387,77078282130749907755303060),(392,1819524072808611881),(397,51682885427219),(407,140200686117036),(413,8560320691626237665413),(416,9445881507354026451127),(430,98961751089169),(435,1008905279020638229),(436,119687825560921992612921417),(443,302093037177455999925646581810),(447,68010047270111171421732997),(450,8523427210626784854149),(451,9076811514592278274183),(453,9445818459157327061168),(456,4706083592785844875715963922743428),(458,572019281995980887),(461,8892371100951109099721),(463,38387195225429858958237718),(464,463924093772029992),(475,4990044759106894469259077324824638),(476,69826370822199),(479,42373807876991340754220011892117749894),(494,1148524020133961863),(499,224306412503116),(506,69826371108926),(508,30829748465705265861550086),(511,56630687965263),(515,77077323008161509486805126),(518,609136927743874817037295599753),(520,4353895526038445301828),(521,53332622827535),(527,62569032400989367489888392),(532,9445881502405955821775),(535,6510207049),(536,508963389520404559),(537,7584096335),(540,1837530776884428879),(541,53332152868902),(542,3691421701),(544,77682376110182646448201894),(545,633898145016045481903657509043),(546,7584096273),(547,9445818460806795624557),(548,55531042054180),(552,123709689569425),(553,76775866172376166591283348),(557,69825297104947),(565,1153061707239112815),(569,64877494984723),(570,14757823148216879308818),(576,139652204838999),(577,495452590235639891),(583,5704810516),(586,486445391383535689),(590,32989040255012),(592,9076843046387409870887),(593,51682885550102),(596,6510272582),(598,9408924972660920164535),(599,9445818460806795747517),(602,999917878962077846),(604,963856087936049173),(605,1013428127551529110),(613,1753185),(614,999917878961823879),(615,55617339782623201728381015),(616,3691323409),(617,1085494519158907081),(620,972894630655205523),(621,218257957208073),(622,1040455223679312073),(623,572019281995808830),(634,5704925204),(635,217711825920076),(636,1819489987478298665),(637,19608181983793746379245087631119294468),(640,463924642386993193),(642,69826371133505),(643,572013783632502857),(644,77380144848953015792959657),(657,123160269340877),(661,65289927264474060448079892),(664,63775231475731),(667,495452587550883862),(674,35062575457030233252995092),(675,69823350833199),(679,4280131069390273093677),(680,70427898945374174726889620),(687,8560329705974398378119),(688,88255274414892394825711620),(694,463918595073040422),(695,74357129233564145680179283),(696,70126220757660545743331415),(697,3800421132488084480022),(700,1071984270166769830),(702,8412688192242479177875),(714,10469416982),(715,1049465172316979241),(716,1819489987746668573),(721,571983915489803958286568579094),(722,1639371844329504817),(740,55531914305541),(743,74357830281905344559308966),(746,77380144830928721678827695),(750,328798510952816644),(751,76775645059170552631640265),(773,9445818464106941358256),(779,117110136283270),(780,3320765255823988736044),(782,869294243952181302),(783,77077913376038260135502000),(784,30829305680793252013326340),(792,1130507972356915350),(807,1148550411634647111),(819,8523265057399156080809),(828,106115691372716),(838,9408947495606255362220),(839,9408947495607329104049),(840,9482775003198496850098),(841,14362787959),(842,1148550411634614491),(843,9445881516150320717996),(844,631419546256445733528854118550),(848,1153061708313116862),(849,125357748035653),(858,213856219611140),(859,8523276326),(860,216055242866692),(861,572024230804594735),(862,77078097640791172657283238),(863,213858904293420),(864,222652312633348),(865,224851335888900),(866,12214853719),(867,17531416839961858464342022),(868,55531042119757),(869,3318029),(870,74356059178275094828253334),(871,572022031244574779),(872,3318043),(874,3219749),(875,3252517),(876,252556090025577527100190015492),(878,3350821),(880,572017631654699070),(882,216057927548972),(883,77380144857964065150599365),(884,217707194990636),(885,216060075294796),(886,222105241501740),(887,1842034374364053553),(888,33852062992223840661471248),(890,222657145061452),(891,292763115857453076),(894,8523251547150365327510),(896,495452590638030889),(897,3252549),(898,3318085),(901,3252551),(902,3318087),(904,77077913376038260135559361),(905,69822679752751),(906,217709342736460),(907,572019281996062758),(908,54429382639636),(909,64874877435942),(910,4132561614353581309996),(911,9408924967160811806901),(912,486444288650321940),(913,633898146196686644964741865559),(914,126455045201990),(915,454900949786730537),(916,4280131069388460826629),(917,3285357),(918,532535),(920,85766269542453),(923,287220224957064504800886964228),(925,69826907979835),(926,287220224957064504802296365062),(927,8892362091552025682056),(928,72846230253995843654844549),(929,72846562295392469364818062),(931,4280131069392286261293),(933,569519521387309359252769267859),(940,74356059173770395689255078),(943,47153641555681391724101660),(945,15033163863),(946,900805693085909013),(950,1035913683047981077),(952,117661972824128),(953,531458295094239254),(954,1040457422434017446),(959,9408852906269715611783),(961,5838905373),(962,1148524020670898357),(965,9445881489759290073248),(980,8412616123095850721344),(985,46731995824133),(986,531481385576685615),(988,97926681115942210632744964),(993,15302557813),(995,222854899623056137107407962118),(1000,1148555909729673388),(1004,1031427681043259561),(1014,4362567735),(1015,4685981958111276752969),(1016,9076653869361651949718),(1017,490917101146767368),(1018,131406270963909),(1019,46733271195701),(1020,46733271162933),(1021,463909248217456662),(1022,4353895510643671613462),(1023,463922444504735766),(1024,1071983720276877513),(1025,1071984270166614182),(1026,5838921748),(1027,572024230469492798),(1028,1153061708313116883),(1029,67624126308374),(1030,8523595831),(1031,51682885394454),(1032,531458844581601302),(1033,47832917008437),(1034,1819489987679658030),(1035,9408852906269715611798),(1036,6936791021115222950025),(1037,47834259308599),(1038,7969952822025367494789),(1039,531485236082286662),(1040,279796514173028361962101334022),(1042,8523368657784919367830),(1043,46732935602212),(1044,572017632124526614),(1045,9408852905719019782279),(1046,106115355779241),(1047,30240126828564),(1048,11953868503918762827785),(1050,77078245457959033134047404),(1051,846777897163399315),(1052,959370087072440467),(1053,968384434159108228),(1054,9076626847213796114495),(1055,9408695262688423854230),(1057,69824827285557),(1059,69823350890544),(1060,8781695141206178586793),(1062,140200551833772),(1063,522474188402360356),(1064,314472437570318808775186169892),(1065,950360688727212182),(1066,522464290582978580),(1067,572019281996005438),(1068,1144045712428294318),(1069,72846562326919316090921136),(1071,554006529398046740),(1073,8523538487),(1074,7932928714643804045462),(1077,8560262138234816700436),(1078,8560320698775009566884),(1079,9076816018189959184531),(1080,522464290046124052),(1081,8523358256),(1082,27203708975707365268570116),(1083,999917878962077875),(1084,8855482116403384385732),(1085,522450545815232548),(1086,30226466255621554296102916),(1087,572010484829143110),(1088,531458844581601318),(1089,571992890495377446),(1090,3726625148993387438100),(1091,8523620432),(1092,59380406591556),(1093,9224412492627606724791),(1094,74356059178275094559817878),(1095,46733606690845),(1096,8892344059559383851165),(1097,7584096329),(1099,9445818464106941382829),(1101,140204578291884),(1102,572010484829044791),(1103,712712),(1105,1237000),(1106,55531042127945),(1107,98966516178965),(1108,1712225),(1109,218254266122244),(1111,46732801245204),(1112,77380144857964065150337196),(1113,2751643665),(1115,40136872591401),(1116,1237012),(1117,8892393620595224207441),(1118,32989040254996),(1119,9999917124),(1120,846777897297813668),(1122,8449437548707872874653),(1123,508960089106333764),(1124,4353927053983474966566),(1125,106115557138606),(1126,7859141737249454276765),(1127,1122324),(1128,4280027468455894876180),(1130,46732801359908),(1131,5704704053),(1133,1826913),(1134,4899397639),(1135,1220630),(1136,572022030170824763),(1138,4353823453049633685526),(1139,8560320698775009263749),(1141,5018018846189288063048),(1142,454903698095939622),(1143,9076653869361651695667),(1144,9224480046622218576019),(1145,4868332964281059952614886513688712),(1146,531460493849042982),(1148,972895731307806868),(1149,522476937181290532),(1150,9408668240540568223894),(1151,13825794191),(1152,40135395975206),(1153,69825901289545),(1154,495452589698629654),(1155,77378373754333815486283921),(1156,819740899793092629),(1157,77380661164111953577377937),(1159,14362534021),(1161,46734143463453),(1162,8523409190731657134287),(1163,77077322904561674620215446),(1164,1013428127954141332),(1165,9076811514592278274246),(1166,972895730301067411),(1167,9408965501208202059959),(1168,109960826789897),(1169,106115557081245),(1170,454910297112125460),(1171,55531847458893),(1173,1144046262788087982),(1174,1148550411634647238),(1175,70126147164364877029589126),(1176,8523358268),(1177,9408924951217289207968),(1180,77380144799408473029337248),(1181,9076870067985173766183),(1182,8523265057949247438998),(1183,17046429783),(1184,17047404639),(1185,62127306473489),(1186,633902377621486702610177392800),(1187,77380144655277889710121120),(1188,8523251547150365376687),(1189,950368930701697046),(1190,77378373745326616365760657),(1191,9408708773487305965734),(1192,846777897163235461),(1193,105014636109975),(1194,463918595878494230),(1195,9076843046387410083975),(1196,77380661366797577248817318),(1197,1022420481855627428),(1199,77380144857962415681773744),(1200,9408852906269715513494),(1201,77077913371533560258347208),(1202,9445818439364641202336),(1205,77380144655275690485457056),(1206,8449437547608159715461),(1207,9076874545743393079471),(1210,70126220906302428157116551),(1211,55617339886213690410459230),(1212,572019282331623472),(1214,12885942359),(1215,1148550411634352305),(1216,56631627399206),(1217,1148524020133961878),(1218,55530236723205),(1219,7859218307238809895077),(1220,65289853477490068022427795),(1222,103915929854108),(1223,9445881518900173586611),(1224,4706086069875033720009534223843460),(1225,77380661402831873436532908),(1226,1130533264211607716),(1227,869294245563146388),(1228,8523620407),(1229,72846082639502610793832584),(1230,2353009607533532761797753332678692),(1231,1842020079101992969),(1232,7859141737249454235781),(1233,1867893),(1235,62125158727697),(1236,454896551270432809),(1237,12684107824),(1238,7047444454062500708488),(1239,846777897163571333),(1240,522464291254272020),(1241,5704810525),(1242,508960089106317320),(1244,7584096333),(1245,6936804533558808584260),(1246,31131979875570177766735876),(1248,106115355779217),(1249,218256749289476),(1250,1040481),(1251,64875347238962),(1252,139652204601428),(1253,450580),(1254,4362469423),(1255,2751700997),(1256,9408947493957323702462),(1257,794715),(1258,62128917225513),(1259,69826572197929),(1260,62126769537065),(1261,5704491030),(1262,5704704029),(1264,64875347238931),(1265,405366852517289988),(1266,27448221704),(1267,696339),(1268,869298094457921700),(1270,9408695262138332397718),(1271,2250764014361342476316),(1272,450568),(1273,4362526768),(1274,35737148137501),(1275,7969961829224622252167),(1276,132504104681649),(1277,69826371133495),(1278,9408812373322977894601),(1279,222653050953734),(1280,9408965508355497582782),(1282,1040453574143418569),(1283,454910296977907753),(1284,8301940153461960220805),(1285,9076667383459068944534),(1286,217707664891948),(1287,218257957208068),(1288,26642915369),(1289,4899282966),(1290,59380406452260),(1291,9076798001594171441302),(1292,98531217821736868141146180),(1293,572022030170726447),(1294,1220616),(1296,25390246441303524050518020),(1297,25390246441303524251942918),(1298,869298094457921684),(1299,9076798001594171465878),(1300,531481387455406087),(1301,4899397673),(1302,63777782014020),(1303,13422223401),(1304,968374535333134468),(1305,118209782145156),(1306,959372835784401053),(1307,531481387656945711),(1308,140203907735654),(1309,5704589317),(1310,522476937315917860),(1311,59380540940324),(1312,55531042095124),(1313,382836208453361669),(1314,531481387456012367),(1315,106115557138460),(1316,463910897484898340),(1317,860252403705200678),(1319,522476937315917892),(1321,4132561606655657517102),(1322,141295700803648),(1324,9408924972110560370878),(1325,277332120254906584634660798468),(1326,9408924972110828986569),(1327,56631627014151),(1328,43985364631593),(1329,25389360799404313821626372),(1330,108312969494662),(1331,4899282964),(1332,53331213451281),(1333,3691323399),(1334,55528558764037),(1335,1040449725718405270),(1336,60480052568102),(1337,9408924972109419585729),(1338,7932969250889076744342),(1339,959366236432646278),(1340,1220663),(1341,6375858196),(1342,77379554490087315307290784),(1343,12885393456),(1344,314470623664994976676645617668),(1345,70126220906306276918108296),(1346,72846304000439192561197192),(1347,68916741670855888258367620),(1348,463926291520200745),(1349,794703),(1350,17046446175),(1351,74357129233564152391712914),(1352,53332622778385),(1353,1130504673687797908),(1354,74357129229057795260227592),(1355,454917444139032612),(1356,981902929958609095),(1357,4280131069392286523469),(1358,1148538315932745878),(1359,968391031363379333),(1360,70125667467949770584162437),(1361,609136625549358428175966994566),(1362,8560262142083443769477),(1363,2069021197763733339731811557851140),(1364,633902378359595187678180262094),(1365,17047707834),(1366,8560302678328783478967),(1367,19608202169634354490088709730781511684),(1368,9408924972660719100111),(1371,35737819275286),(1372,531481387657076783),(1373,4353895526039519092809),(1374,14646949005897947717653),(1375,9076798002144061571143),(1376,807172572984494191654445105224),(1377,463906499438460975),(1378,255033179546539802133392408580),(1379,7674638256168252850309),(1380,1148538315999994054),(1381,722992045518114597826852093956),(1382,6778691589),(1383,1076486768202145926),(1384,794711),(1387,69823350931511),(1388,828762947890700311),(1389,1035950524204638342),(1390,292768613348335620),(1391,7932969249239809179798),(1392,62128917299273),(1393,77380661164111953577476256),(1394,77380661380308926490812592),(1395,68915560935102388437680260),(1396,869277199910748212),(1397,8892375604550803300525),(1398,6936804533558808584265),(1399,71637415024765417651994760),(1400,55531042054173),(1401,609136019573626447386241253544),(1402,141304358772848),(1403,572019281391935567),(1404,4132561614353581309989),(1405,77380661294714143680905388),(1406,1035925232349929606),(1407,569509848836932696514374058118),(1408,77380144848956865694474416),(1409,8449437547608159789189),(1410,55531042054164),(1411,77380144799411771564171424),(1412,1148550411634647206),(1413,34088551882774),(1414,9224480049372071608498),(1415,7268863942938726662278),(1416,3557007382),(1417,9445881516150320775343),(1419,9408884439714182586569),(1420,9445881521099398504670),(1421,8781695141208057897161),(1423,9445881516150522241214),(1424,382841706011574301),(1425,8523368657784918950023),(1426,70126147096801536703266948),(1427,9445746381770603176093),(1428,8449581680390569533588),(1429,105011279749170),(1431,64875347238965),(1432,972894631594926228),(1433,35738288988177),(1434,8523276341),(1435,9076798002144061571207),(1436,9076770979996205637767),(1437,4899127313),(1438,5838921736),(1439,8560329651539981877303),(1440,1130525566757953671),(1441,10134134813),(1442,77380144857960215047700649),(1443,2751627281),(1444,46731995881489),(1445,16108069005),(1446,8449581680389965119635),(1447,8781695141207319584934),(1448,131957301805245),(1450,8892362086054467592393),(1451,77380661380308926557970608),(1452,4990042282019735149658621567631494),(1453,9076811514592278274198),(1454,72846340934460285912645768),(1455,7932955736241568268438),(1457,74355690162291986120744989),(1458,828762948898160788),(1459,3763428559650096996358),(1460,1031424932129874068),(1461,65289853509024612403519621),(1462,348489191426497603892315798599155198771376),(1463,423386197419933718),(1464,1031430430090764457),(1465,8523251547150365376678),(1467,591805464962424588981524570308),(1468,15302434965),(1469,9408884439714182652111),(1470,9408924972660920205478),(1471,727944410211952903635519995910),(1473,123709689569481),(1475,8523538514),(1478,131957436235919),(1480,8523538497),(1481,5839069225),(1482,1026938924687958057),(1483,22542538801169),(1484,8523620439),(1485,9408924972111030313161),(1486,950360688592978068),(1487,1031442526463664276),(1488,70126147164364328548991125),(1489,9261373532570748764310),(1490,631423777755100336306609701014),(1491,1004372544080191591),(1492,8855482116403384426692),(1494,13355458647),(1495,35737819324454),(1496,30240126844950),(1497,34088551882790),(1498,32988906012692),(1499,123709689544861),(1500,454892702778163205),(1501,56627600588807),(1502,4353895502397200211990),(1503,9224480048822248685746),(1504,56630687899667),(1505,35062575393970490674806804),(1506,531458295094239270),(1507,47832446959624),(1508,3099395317541934006278),(1509,34154552728566126646312966),(1510,574473998380395573308752715798),(1511,4280153587390423343172),(1512,10773348927599706152964),(1513,51682885427238),(1514,17047142519),(1515,9408852905719624155286),(1516,62127776063527),(1517,727944410211952903635519995927),(1518,999917878961578119),(1519,2353039319001465177594693394219044),(1520,959367338091946117),(1521,495452588557656105),(1522,8523726935),(1523,7919591511),(1524,572017629976780822),(1525,30830486416546749686530052),(1526,628947897750361596845895303334),(1527,71939646596753318401589398),(1528,2398324450103681785862),(1529,77380144655278989489971345),(1531,38387748713329258184122390),(1532,999917878961954963),(1533,454892702778335252),(1534,586853704731351957705168593062),(1535,17047535735),(1536,9445800424966601416864),(1537,712724),(1538,26642407428),(1539,454899300049502253),(1541,9408965508355497320620),(1542,27203967239142594794635270),(1543,1085494517682479270),(1545,463904850171043881),(1546,463901001410486280),(1547,4899110929),(1548,56629010030633),(1549,46732801130504),(1550,463922444504588329),(1551,69822679662614),(1552,4685972942113311342614),(1553,9445881521099197178046),(1554,38387158331941710465400836),(1557,4686004449718382747689),(1558,11879309377),(1559,28715308994614063085436932),(1560,47833453936695),(1561,15101182109),(1562,522473088689348653),(1563,1842007985816510510),(1565,12819243073),(1566,161082346160172),(1568,1112492474403037348),(1569,40135395975204),(1570,1035941177416278183),(1571,34156250045217882449068076),(1572,2398315446753523048456),(1573,30829600855720029130375172),(1575,34156176249234388490338350),(1576,1035941177416278159),(1577,255033179546553315131432206357),(1578,2140070035821533782020),(1579,5704687624),(1580,3691151379),(1581,531458844850053158),(1582,3557105669),(1583,454899299512557576),(1584,27203708975712865108738092),(1585,382846105198592005),(1586,6510190665),(1587,572022031244599355),(1588,4685981960860659916841),(1589,98530627489892762130653190),(1590,382837857251065897),(1591,43985364615209),(1592,247615211824315199224088666133),(1593,16624611785777595736539140),(1595,238713322789208069),(1597,508942496182009901),(1598,47832446869511),(1599,30829748429675369062522886),(1600,1220695),(1601,8892402629996791210129),(1602,522446697188958253),(1603,554007632735428646),(1606,1787975784867209222),(1607,47831507435527),(1608,224855832305670),(1609,35737685041172),(1610,4686022498755535159343),(1611,141303419248704),(1612,5838807047),(1613,58337681405931764137042065),(1615,1753300),(1616,3320796782122099712006),(1617,508967238280519717),(1618,572022031244574771),(1619,77380661366794279854874822),(1620,572013783364001814),(1621,1080995317645107374),(1623,30829305680793252013350916),(1624,1122391),(1627,8560329705973458854023),(1628,77380144830927622167199917),(1629,5922750836580945777829956307550212),(1630,32988905766917),(1631,2361457992901016723484),(1632,103907405889556),(1633,42540285907390561996526975170991505576),(1634,8818399452329718177942),(1635,8449568153646822473861),(1636,9445818460256972906672),(1637,8560320698774204096645),(1638,609136625549358428175966994583),(1640,1819516376227233845),(1641,8781695141206782714022),(1642,9408884439714383716527),(1643,314470926228392185669124931588),(1644,508967235126427693),(1645,4279883343371408932869),(1646,68916741648332942184980616),(1647,11953940565911451246596),(1648,531454995955236871),(1649,1022421581367271574),(1650,1819524076029878325),(1652,30527775292244086690578438),(1654,14905261979071758606377),(1656,69823350825001),(1657,9408965510005369061569),(1658,1040457422299799716),(1659,2353036843121386543772753092526116),(1661,3763527634444456624148),(1662,8560329651540653170743),(1663,100617327526020),(1664,74357461319989076585472166),(1665,1031444175731146949),(1666,572022029969711126),(1667,364833905914200072),(1669,950363987329343654),(1670,77380144655278989490167977),(1673,3557007368),(1674,40135731519517),(1676,463918595274367017),(1677,4624924244112600568747583270477956),(1678,5192925804921273132636621099106478),(1680,47833655205929),(1682,4685981958111276490793),(1683,9445881440274957803575),(1684,9408695262688422813719),(1685,224853684822022),(1686,69218862422775455957721223),(1688,463918595274473513),(1689,178676478173188),(1690,2398351474450225078278),(1691,8560262142083443753095),(1692,132505782591689),(1693,328801257114370053),(1694,572013783363928119),(1695,1328602024195014662),(1696,609138438975003871660595593416),(1697,287232618106990083076927111196),(1699,8707894651364685815941),(1700,633902377990552206066352316566),(1701,9408852905719624179910),(1702,77077323003650213278130359),(1703,9076811516241478590662),(1704,8891943188059350794312),(1705,74356280566225577106915463),(1706,29139809837073),(1707,40135731421201),(1708,9076811512392852299977),(1710,10134134837),(1711,4686004479958308077606),(1712,70125667467947571359662214),(1714,572024230805119023),(1715,71939609662750368669941926),(1716,9076820523440800456902),(1717,4899266567),(1718,98966516178966),(1719,100065692762245),(1720,180229),(1721,68009752068149049088393352),(1722,1148550411634647175),(1723,972894631259168916),(1724,531481387455291399),(1725,531481387657347079),(1728,348490022376541597985392625091791163818144),(1729,572017630178107414),(1730,63777378828307),(1731,609136020865056176127402901638),(1733,42540468476322859470383818767812706438),(1734,1035942826683719814),(1736,486444288650149893),(1738,21441953300487),(1739,222656809050118),(1740,628947897750361596845895565510),(1741,382846104058011670),(1742,74357239914028594649227399),(1746,55315034761450421757214855),(1747,594281345004146898479219261636),(1749,74357129229057795260227625),(1751,117111814455453),(1752,14295875741),(1753,123709354000588),(1754,15101239502),(1755,123709689602254),(1756,5192893614550836853534866678317225),(1757,77380144857966262630260912),(1758,8560329707622524969126),(1760,29140346839060),(1761,77077913376038260135559344),(1763,1220745),(1764,15034081436),(1765,19276098101260002734855728285442482217),(1766,69825901027369),(1767,572019281996062765),(1769,4888645092304779248445423617441966),(1770,9408924967162288283820),(1771,968375087236694163),(1772,35738289152045),(1773,69823350890518),(1774,633902378211994207992644591822),(1775,1144046262788145343),(1779,1108009767845380243)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2744146,get4 s2744146 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2744146 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6c2da89fb0fb5 0x1e7449687eb1002 0x13cc5b744578176 0x11342e682db02ee) (w 0x33f43ed42db981e 0xb6c1f784e10957 0x24c3e484d301fe 0x2ec3ce84570fa6)) (q (w 0x2ee29f892d0fd6 0x1e2458884e50edd 0x3fc27087db04aa 0x56c269879d07de) (w 0xecc3e980930f92 0x2ee05d83af0756 0x56e2a9840910f1 0x1f4c04987c90702))) (q (q (w 0x95605d853f075e 0x14fc67a838102e1 0x1e740f1882e85b7 0x51c0b88a650abe) (w 0x1f4c23f853f0f12 0x95416d87c90126 0xd743ad41718176 0x1243fa81e90146)) (q (w 0x2d2c00585b10086 0x155c2aa838506fa 0x1f4c23f847d02e2 0x15ec16d87c90126) (w 0x14fc3c086350aea 0x2a92024c2550176 0x130c26e81719706 0x8e43ad44578fb6)))) (q (q (q (w 0xfbc08e805500ca 0x109c0f18d99153a 0x1f4c400866f097a 0x45a2ddc53f0126) (w 0x1f242dd80ed03c6 0x2ec3c0804905b6 0x8e41f7404984aa 0x1fac3ad8b17153a)) (q (w 0x14fc35b80f71166 0x154a0f1c77502ee 0x1e0211cc37d15de 0x2a8c3ba804303c6) (w 0x24c3e9866f199a 0xa43ce82550a7e 0x19a455141e38092 0x1d6c67e80710fd6))) (q (q (w 0x13043ed87d3134e 0x21e46d38239098a 0x1f2467a8381028e 0x124014879d03c6) (w 0x14fc05d87e904aa 0x232c4f440498f02 0x2ee133886480e3 0xb8400580411b49)) (q (w 0x5fc58487e483c7 0x3dc6ed423982ee 0xb6e3238a4e84ab 0x472170c329138d) (w 0x16ca2ddc117133e 0x2620fac1f50816 0x102e05280a9007e 0xf3a254c3990951))))) (q (q (q (q (w 0x1cd437584db1a0e 0x28321e7c5c70e66 0x1c1c41845e59422 0x32645118bc90b76) (w 0x17d607c84a28bd7 0x2a822fdc96f15e5 0x7c43645fd80f2 0x1a92302c63f164a)) (q (w 0x186231ac5e31136 0xebc34c466398ce 0xa0c3148aca8cff 0x1a6608e892500c6) (w 0xd02357c5810959 0x226c44546b18d56 0x136c4f2477583a6 0x274c4f383e70e2a))) (q (q (w 0x15aa3c3c42f18ca 0x1ed41a281fb03fe 0x32c41ed47b58cae 0x66e03c819a9047) (w 0x1aac17d823d03cd 0x8f63da86be83cf 0x2c6a17dc17f0875 0xa0c0ab443b9ad2)) (q (w 0xa0e1f68ddc82af 0x3142418c0ff1841 0x10040474833884a 0x82410a89ad014e) (w 0x1e22047c8cb05fe 0x161c38842159196 0x14741f7471188be 0x37c0f148418a2e)))) (q (q (q (w 0x20b45b48be100e2 0x18dc352407196e2 0xa3454985b50fd6 0xc2c27984831a7a) (w 0x25543ff8399017e 0x1eec3f28bc70ae6 0x6ec2c8858500aa 0x59416080ff0296)) (q (w 0x2a0f1cb71105a 0x268446580df031e 0xa7c12b8289051a 0x3fc32c81e302ee) (w 0x29da0c7c1650582 0xb0446589971072 0x2b41d087da83c7 0x36e21d0c1a50936))) (q (q (w 0x52c1b0814309ce 0x28d42c9824d0882 0x99c17e86790036 0x133c3f4401b8582) (w 0x253c3f589410036 0x126c1d0879d04ce 0x1e7200dc7e50582 0x1c60b2818f00e2)) (q (w 0xabc07689410ffd 0x99c4a782fd0cf2 0x6c3dd82c10936 0xda41e7414b8fca) (w 0x261434284711156 0x128c2538bc10832 0x15b40c18c31120a 0x52c3ce80ff0216)))))) (q (q (q (q (q (w 0x1eec1cc80710fc6 0x6e32c87e50036 0x1c60cb819103c5 0x199a085cc81132d) (w 0x18820a5c26705fa 0x2f4c18d803d1ae2 0x3fc2ae81a50946 0x10942c5804a831f)) (q (w 0x1a9410d82170142 0x24fc33483350bb2 0x7e411b818f09e6 0x52c3ce810b039a) (w 0x1d8a025c49b00e2 0xe645e987bb015a 0x5dc3f2849b0ada 0x78a038c04b0036))) (q (q (w 0x1c43ce818d0326 0x23aa00dc04b0036 0x15ac31485b710fe 0xf6a025c6590ad2) (w 0x1c626284e11706 0x1e744658c811449 0x288c23889548143 0x213c36183f707ce)) (q (w 0x268c51f8ca91776 0x27146a8410b8fc6 0x46c3f4805500d6 0x14442a18485099e) (w 0x32414681470216 0x3b460180bf0182 0x12144a782af0fd6 0x28d43b782670576)))) (q (q (q (w 0x2b443ed414b8f3a 0x44c4c484c5031f 0x1ac3dd861d0936 0x52c0bb8199035e) (w 0x28419889490fca 0x99c05f828d028e 0x44e3c0879d0576 0xe4c0388b990fb5)) (q (w 0x44c08585430096 0x1ac08a87bb130e 0xa340a381af00aa 0x121405f80c10192) (w 0x52c0bb8a350ede 0xaec13389490fca 0x1e040e6879d0662 0x1f6a025cc030142))) (q (q (w 0xa34040802b1232 0x43c5198617198e 0x1f6a038c7d304ce 0x185c0408b39097e) (w 0x260c15a8453028a 0x11dc339807114ea 0xaec133804b0fa6 0x23a025c7810f3a)) (q (w 0x1d6c02a89ad0046 0x232c18088b30236 0xa2c14680f70696 0x12c53c804b0f02) (w 0x8c12b8b2a8047 0x2afa011c04b0cb6 0xd941f783cd0a32 0x12fc6bb849909c2))))) (q (q (q (q (w 0x2043dd87db00d6 0x190c31b849b153e 0x232c1c98d0080e3 0xd9458787bb116e) (w 0x23e30b8499103a 0x1eec4838b3b0eb5 0x23c26285330a6a 0x1eea047c4e107de)) (q (w 0x139c04740a19726 0x23c0c787d2811f 0xa7c0bb817f0fca 0x95c03887d301fe) (w 0x1904321826b0016 0x1c632d86170c6e 0xc84047c0f11589 0x30543f5829f03ae))) (q (q (w 0x1a74035817f1492 0x18042fb87bb0fca 0x7e45a8858d0b02 0x351c14888cb0812) (w 0x271c038816f0676 0x1904135800b001a 0x196c31b82570c7a 0x2e5426340718c2e)) (q (w 0x14d41b040c98fb6 0x310c10e80c90a66 0x2e0c27740c98f76 0xe4c05083db07fa) (w 0x135424887d31036 0x17aa085c46908ee 0x44e2a6854b07ee 0x44c314853d09f5)))) (q (q (q (w 0x3fc40280c10236 0x130426287d30fb6 0x42c24c80c90786 0x7c01587e31346) (w 0x196c242800d198e 0x51c1458301148e 0xae30b8071051a 0x1f92024c5830091)) (q (w 0x1f6c3e9804905f6 0x1e044c484c5173e 0x42e44987da8193 0x15dc3f48551097e) (w 0x14fc3dd81770472 0x2aac2ec81af0cde 0x232c17c866f161a 0x1ac14681470516))) (q (q (w 0x2cf43e9414b8f76 0x1ac52487e50296 0x2b9c23d80c90f76 0xa340a3802b0016) (w 0x1e04025802300e2 0x36741f7402b8c2e 0x1cfc5734071870e 0x45c3f48055017e)) (q (w 0x196c07b8bf713e2 0x11dc3bf87eb000a 0x19bc3f28637097e 0x29e414640c98f02) (w 0x3243dd8a49028e 0x1e0431b866f0fca 0x2cc2064c02b0096 0x12fc064807114f2))))))) (q (q (q (q (q (q (w 0x1c623b802b0096 0xec426083810a55 0x20405f8a670f76 0x28ba064c49b0fb6) (w 0x1f6c04080c9173e 0x12c3c0849b00e2 0xbec3ed40718056 0xa7c0d481128193)) (q (w 0x2b9c27d82570c52 0x45c03080bf0182 0x1243f189a30236 0x34843dd80c90fca) (w 0x3fc32d87810fb6 0x241c35580da8227 0x227c032875b027e 0x1f4c08980230f02))) (q (q (w 0x12c015800500e2 0x22ac110402b890a 0x1fa44d3875a80cb 0x44e1ac89f91382) (w 0x44c09c88b30eb5 0xa2c1488269028e 0xac523876f01ca 0x8c03887d301fe)) (q (w 0x1d6a011c04b0f02 0xf941ba402b89a2 0x1b0c5f5854d0e0e 0xc6c25181a90c52) (w 0x196c5e98c1d094a 0x18402c806b01fe 0x14fc2c08aea80e3 0x52e0bf85368227)))) (q (q (q (w 0x6a628b851d1b6d 0x24543f48bf70fc9 0x138427383ef1272 0x78e23b865b097e) (w 0x85e24d8b9f0101 0x2fc50987bb0996 0xfba10dc0f7022e 0x2cc4003857d0162)) (q (w 0x2cdc25b86170222 0x14bc3378477140a 0x12fc6e687e5122a 0x1fac06d87d308ee) (w 0xa4c10d87db0d56 0x139c48a83ee8163 0x11dc25f821b89c2 0x1f8c4d1807085f7))) (q (q (w 0x348408d87bb0092 0x12607b878109fe 0x34643dd80ad0191 0x2fc10b40718fa6) (w 0x2b650981170f76 0x1dfc0d48a7d080d 0x1f6c0f184bf0fd6 0x3dc1498477015a)) (q (w 0x11842628538815b 0x1ac3ad81a90f76 0x12444f88b30fb6 0x1f4c03880db0fca) (w 0x121407b80b1015a 0x1eea024c04b0f02 0x91c1af404b9426 0x130c21d407185fe))))) (q (q (q (q (w 0x74a056c66f075e 0xc9465740b185b2 0x6a6591800a8193 0x31ca0f1c3070f11) (w 0x147c141421784c2 0xb6610781a2848f 0x2c4417ec43d1385 0x1dcc1008cbe860f)) (q (w 0x2aba1acc29f053a 0xf621b4c2590cb6 0x3ec6174375875a 0x11bc236801307e2) (w 0x14a408b852d023a 0xe8606684f51366 0x27c21d6ca8b1481 0xaec3c443e580aa))) (q (q (w 0x10ee3c18788884b 0x1106028804307b5 0x16ca230c2bb0175 0x2c040cd85fd012a) (w 0x1ab415f824d0b26 0x146c34b446d88be 0xabc0f6888c88df 0x7b633c867314ea)) (q (w 0x263418482d715e5 0xc262218cc285af 0xb5a221c4090b65 0x183c2c385fb04ce) (w 0x117c35683551602 0x161c1d78aa48907 0x2ab42f386108923 0x353c27844a788be)))) (q (q (q (w 0xfa41f684c78a32 0x10aa268c5e710b2 0xb2215c3a90a32 0x3b41e983d511be) (w 0x10ac1f78b5b1236 0x183c2d681f503de 0xcc404b84a709a2 0x4fc1a886790666)) (q (w 0x19cc00289470612 0x117c24888910d5a 0x183a1e9c4c308da 0xcc41a481f309a2) (w 0x19cc22f86ad0cf2 0x8fc1aa8d808693 0x120c0e684d086ab 0xd84339845f0c1e))) (q (q (w 0x7cc22144838d5a 0xd241aa848289ab 0xd5644886730d5a 0x247c350863d0bf5) (w 0x120e33983330a36 0x5bc3a0801d16c9 0xd540f984d505ae 0x120c44886730612)) (q (w 0x130c236845f0922 0x16341e942d78d5a 0xcc41a489f9094e 0x224424182d7065a) (w 0x130c248846d0d5a 0x102430742d788be 0x12ec5ad85e707de 0x1ab41538331069a)))))) (q (q (q (q (q (w 0x117c26184910ce6 0x2d6c15186448613 0x25c21583ef08fa 0x73c6008aab027e) (w 0x19cc00284430812 0xc2435685f70986 0x12442c6854105ae 0x24e204bc45f0986)) (q (w 0x183c26885e7027a 0x19cc35684a7012e 0x25e22f84c30922 0x4f42718939176d) (w 0x35b43b342a38d5a 0xd2607687891622 0x1e043b78d550eb5 0xd7c09f878908da))) (q (q (w 0x25c26182a3131a 0xb5c18486ad0576 0xfb41d484c6812f 0x306c3e4430987d2) (w 0xfbc1bf84e700aa 0x2b7c28a80ed0962 0xd5c4fc8afd0a72 0x12442368005012e)) (q (w 0xc2416b82bb0f12 0x19cc22f84c30546 0xd2440b40978d5a 0x247c1f7863b09ce) (w 0xa8c18480970682 0x130c33982d70576 0x92465c40978d5a 0xb5e04b8c9e8547)))) (q (q (q (w 0x3e43bb88b30e9d 0x2d243a843498126 0xd243df87790ed2 0x139c16b434d827e) (w 0xd0458f83ee85af 0xb421a0c6ad0666 0xd5c57f42d18756 0x300c3e9435186a2)) (q (w 0x16cc0f7802d017e 0x183c4af83d503ea 0x14e448783510c22 0x117c3568adb0846) (w 0x36cc168846d000a 0x1f4a016c4c50706 0xe0c01683db1962 0xd32016c45f098a))) (q (q (w 0x257c0fa42d1827a 0x2a405380991906 0x1ab409f825100ee 0x1f521a6c00508be) (w 0x1c8c1a443518902 0x25941ae43498d5a 0x1efc35682d10ef2 0x2540cd85b285a3)) (q (w 0xafc12685930a12 0xb443a840958d5a 0x2541a8834d0692 0x25c16b8341005a) (w 0x117c411402d8fd2 0x2a243c44095898a 0x1243c087e50fc6 0xe0437385930b0e))))) (q (q (q (q (w 0x109c210809506ca 0x131422f86ad0a72 0xaec1338ae68093 0x3e4459875c812b) (w 0x1e2406580978e8a 0x163460180bf012a 0x104157419b8b26 0x2c33c873f0086)) (q (w 0x99c4c481eb012a 0x320421d84c50576 0x256274813f012e 0xd6c13782ad0179) (w 0x7cc0058bfd024a 0x16cc0398997039e 0xe0424983e116f2 0x17546648b770846))) (q (q (w 0xafc1268b450a12 0x117c356819b012a 0x4fc1f784c509d2 0x138464f83ef0092) (w 0xb43f487d3193e 0x28cc5ad83ee8093 0x25633984c3155a 0x43448e8b5b1531)) (q (w 0xfba04bc6730986 0x130c08783870976 0x25c00540bd8ce6 0x1260168049017a) (w 0x117c5af84030881 0x130c4fb8643021e 0x27e42d68d1c817b 0x49619686790662)))) (q (q (q (w 0x1ab4087882b017a 0x49205ec3e908be 0x1a045df412587d2 0x68457e81d10716) (w 0x205c0928b5f07d6 0x1ab422f847f0986 0x2f4005826f021a 0xacc15f86730aba)) (q (w 0x43423f8817024a 0x157405e800b04de 0x19cc261845f0d5a 0xa8c51981ec8337) (w 0x1ab415f8593164e 0x183c24185e685a3 0x92465c85ad0b0e 0x1ab444881ed039a))) (q (q (w 0x1d5a0f6c3e908be 0x2bf41088d73172e 0x4945af81770342 0x9bc23f8817081a) (w 0x2f43be814f0016 0x1ab42c685870fbe 0x1e2433984c308be 0x2f616881ed0576)) (q (w 0x190c005804316bd 0xebc4128a85123a 0x2f415186790fca 0x28cc261845f0d5a) (w 0x24c3e240bd8336 0x1c7c3c441258f9e 0x2f42738c9e8337 0x1eec3f4802d0092)))))))) (q (q (q (q (q (q (q (w 0x1264e287bc805b 0x8a05ec127025d 0x6e3e98c9f0036 0x1f6a011ca8d0a51) (w 0x4be0168127938a 0xd6c686897f15f9 0x148c03b8a3083db 0x16340fa85b30146)) (q (w 0x50c23186110c1e 0x1aa4499871f1306 0x27e417f83010576 0x84c108819905f2) (w 0x1faa03bc7eb1196 0x99c15d8077129e 0xf740f6894e80ef 0x1dc3f583330d52))) (q (q (w 0x1eec01687e9025e 0x1de3c482670576 0x2a097c4630285 0x33c43a4199803a) (w 0x84617287f683eb 0xaee67888150621 0x119a168c86f07dd 0x79a16bc401083a)) (q (w 0xcc44a441e7827a 0x6a651981a885f3 0x6a4005819d10a5 0x2060408788833b) (w 0x1b620d4c0cb0edd 0x28cc41243119ad6 0xd260f985b28683 0xf821a6c1a7053d)))) (q (q (q (w 0xd461ef85790fea 0x85e14e82170531 0x241a1aac9bb0f11 0x25d21abc90b0f0a) (w 0x1ecc10b435d92ae 0x104026835086bf 0xeae2d088fa86a3 0xfba1e9c2e518fd)) (q (w 0x9c416843d59592 0xb460bb8b7c84e3 0xa0c55483e909e1 0xa0e335828287c3) (w 0xa22180c3010f11 0x22a1f5c16b05fe 0x1e22045c13904a2 0x18ec24c4401935e))) (q (q (w 0x18c0678118881b 0x10ae2c38b4e8843 0x18ac314854511a9 0x328c2a5443b81a6) (w 0x301458844418b42 0x119e2c3861e8887 0xec45ee8b8319b9 0x3943c44387870e)) (q (w 0x9ae135878881cb 0xec62df86bb0be5 0x2f7a236c3991a79 0x25e20a8ccd702a2) (w 0x32c649448183be 0x6fc14281c28907 0x2cc0578816850b 0xc1618287888167))))) (q (q (q (q (w 0x1e220aec15d0f11 0xa343c442898512 0x5a60b48788851b 0x1e22248c7f10f11) (w 0xbfc3c4428b8516 0xa3e147878885ff 0x1e22148c2910f11 0x37c3c440e181c2)) (q (w 0x39e073878881bf 0x1e22160c2c10f11 0x20643c4416382c6 0xaf615e87888927) (w 0x1e22133c2670f11 0x5943c4426984d2 0x5ae0b5878882cb 0xb0a0b7c16f0f11))) (q (q (w 0x9cc0ba42c384e6 0xa1e143878882eb 0x1e22253c8c10f11 0x260c3c444c792d6) (w 0x13564a8878889a3 0x1e220f5c1eb0f11 0x256c3c444f192da 0x13ee505878889eb)) (q (w 0x1e2228aca750f11 0x20743c445178afa 0x148e52387888a3b 0x1e22295c8cd0f11) (w 0x23143c4452f9266 0x14d658187888a67 0x1e2229bc2731649 0x2d943c44545953e)))) (q (q (q (w 0x15ae30b87888aa3 0x1e222b6cc410f11 0x9cc1b3445388a6 0x15ce4a2878886cf) (w 0x1e222bec273114d 0x1e2c3c445858fb2 0x16ce41b87888b43 0x1e222eacccb0f11)) (q (w 0x13643c4433b8676 0x176641c878889b3 0x1e222f3c2731a35 0x5143c443dd87ba) (w 0x14e0298788828b 0x1e222f5c92f0f11 0x9cc09142d585aa 0x1fe03f87888247))) (q (q (w 0x1e22074c27301d1 0xa43c445fb998e 0x17f63ac87888053 0x1e2205dc0bb0f11) (w 0x9cc30246019526 0x185e5ce87888c0b 0x1e2200dc01b0f11 0x7b43c4407180e2)) (q (w 0x9ce139899083db 0x1e22089c1130f11 0x2bb43c4446188c2 0xd5e1ab87888c3b) (w 0x1e221f5c3eb0f11 0xbbc1a14285850a 0xbbe18b88470e26 0xdce1b988551771)))))) (q (q (q (q (q (w 0x4e009801111a1 0x2b021c2c53f0709 0x299a30fc53d0b6e 0x17a4118466781a6) (w 0x1a0627683ee8463 0x96414f8c2b18a9 0x184c1fd855a8dcf 0x33c66d43fb8b52)) (q (w 0x220419086e68e3f 0x15e20a6c14d0292 0x212431c863f052e 0xed42908b7b0bae) (w 0x1b9e4b785e2852f 0xa0a391c4c31505 0x14e45838b8309ba 0x18fc59442838a36))) (q (q (w 0xf8c022856b0bd6 0x321a2f5c4d907b2 0x19ac50b461b8c36 0x359c4a986a48e83) (w 0x12d458b85d70b16 0x19bc259863f0c76 0x13044fe474f875e 0x2cd43f5475988ee)) (q (w 0x187a3b1c79d0ebb 0xb6c2cf86eb0e12 0x142216dc5130a16 0x325a284c6ad049a) (w 0x1fb43d8461f95ae 0x14240a085390c3e 0x1ec24982e30692 0x14643b188771336)))) (q (q (q (w 0x13a454c87590896 0x12ec0578b9f0986 0x139c04b84e107de 0x5fc60f87ea8693) (w 0x1d6407683490f02 0x139c27083ef0976 0x1f9427380970f3a 0x13841f784c3122a)) (q (w 0x215a1a4c47709ce 0x1f8c3f4832905b6 0x1e743f5836505b7 0x2e7c24c83490fca) (w 0x24546ac80af0ca6 0x25c1f787590976 0x11dc26183c30936 0x66204bc4e709c2))) (q (q (w 0x2ca4057c3db17ba 0x2ba0ccc4770702 0xb6c3f540af892e 0x1d641e1849b0f3a) (w 0x11dc24c83650332 0x194c33980af0fca 0x2a6428c89151ab2 0x11dc26183ef1706)) (q (w 0x2be04b84e709c2 0x11dc26189150fc9 0x1f8c38087808333 0x444020899b0f3a) (w 0x12ec0578b55012e 0x356433984c30752 0x4420ccc19908ee 0x6642da8743008e))))) (q (q (q (q (w 0xea428c84bb012e 0x11dc6ac8673015e 0x11e27084e707de 0x25e5b78bcd0945) (w 0x2be14d862b0a01 0x1a920ccc1db0e8d 0x1a6a16dc69b06a6 0xd26335867b0a3e)) (q (w 0x1e8a1a9c0290101 0x177c400444b856e 0x125e32a8d648927 0x2be0bf8665015d) (w 0x2bc185846b17c5 0x12ee32888708933 0x1fca284c17d19c1 0x16342a9461f8292))) (q (q (w 0x156a329c37d0b52 0xd6a375c59102ca 0xf8a11fc6a9047e 0x13ba380c58d1a72) (w 0x344c3b543fd87fa 0x154216845f0a5a 0x16341c083df07b2 0x19c4417879c87b3)) (q (w 0x2ca405f8027161a 0x51c277847909ae 0x37241e08cf509a6 0x9e29283d90936) (w 0x2fc2c6838110d5 0x12e443543c1973e 0x16341c080270782 0x287459440278fb6)))) (q (q (q (w 0x2c6e38b4c8783 0x2ca21ecc0270e7e 0xe0403c801d0c0a 0x9c39f83d90973) (w 0x11c3ed40278b1a 0x194c39f84ee87b3 0x2ca4139863f00e6 0x9c00280e90246)) (q (w 0x34b2013c58d0702 0xfbc29b800b089a 0x3a62c6838108f6 0x48e1f7844d06e9) (w 0x3a459480dd0015 0x9c27684e50246 0x1c0206ec3810b1a 0x9c27280dd0972))) (q (q (w 0x2a013c58d0702 0x3761c0802709b2 0x3a609184551a6d 0x48e2ea863f0a39) (w 0x48c1c080e901b9 0x1dea06ec58d004e 0x10b42968753168e 0x118c59480bf09c2)) (q (w 0x1634091800b1a6e 0x11e41c0802709b2 0x180c14240e981ba 0x11402880e90dd6) (w 0x1364091800b1a6e 0x9c06e84791652 0xf02013c3810b1a 0x9c1ef805508f2))))))) (q (q (q (q (q (q (w 0x9e1c0858d01ba 0x1912022c04f1aa5 0x13143ed405184d6 0xe7c61240dd804e) (w 0x13f407f8bd3113a 0x18cc4e840e9819e 0x37426084ca8247 0x28cc28a4027804e)) (q (w 0x151406f800a81bb 0x32646954273973e 0x1a9c58f42858b76 0xe7e01b86c286eb) (w 0x1b1a1e0c16b051d 0xc2c58543df807a 0xd940a388d0889b 0x115606985530aaa))) (q (q (w 0xbba23cc4430e29 0x2f6430d42ef8542 0xec62db865d0762 0x12ea23dcdd90685) (w 0x144c1f344b981aa 0x7ec30d44bb8a16 0x35e226bc65d0d76 0x3014244811b0c52)) (q (w 0x26c40688c9110fa 0x195c32483e70e2a 0x5be0b7828e89fb 0x19cc23f810d0979) (w 0x220401c88108a2b 0x122c1f88c708a3b 0xfc44d844898912 0x22fc147448f891e)))) (q (q (q (w 0x18945d3856e8a6f 0x29ec344456f8b6e 0x180e0698b048b77 0x153a06bc0d706e5) (w 0x33434c437383c2 0x1984170454f8c9a 0x18160038d6e85c3 0x1d120a6c14d104d)) (q (w 0xbba319c0f71676 0xaea177c8dd13c2 0x201a15dcc5d0d82 0x2b230dc5b70c36) (w 0x16143c0463f8b0e 0xf2c007839e8b0b 0xc4c62a439f87a2 0xb5412b829b053e))) (q (q (w 0x1eea16ac65b03aa 0xebc6a546538f0e 0x13de4e184f68d33 0xa420e2c1c50f01) (w 0x51406e46eb8602 0x5960b287808e03 0xa2a39fc26b0519 0x13fc3e047438c7a)) (q (w 0x1d4e28784a48e8f 0x15ce35585a10ae5 0x1e022d0c5ab0c1d 0x106c30841c18382) (w 0x24b42e5896312fe 0x33ca20dc5810d52 0xfbc2908b7b0c72 0xe4c0bb88e48ec7))))) (q (q (q (q (w 0x1d9e07f85750aee 0xa64168c39305a1 0x1d9c091830b1862 0x1da633485cb01fe) (w 0x1dde34e8c3b0c15 0x313a3bcc2c90d9d 0x3ec036477b8a16 0x3ee08b811d01e2)) (q (w 0xd0c24181fd0e6d 0x47408b83470066 0xce06582ed0c96 0xc1404480b50179) (w 0xaa42bf4089839e 0x14642e683b5097a 0x10e430c40b58ce6 0x5ba05ec2eb186e))) (q (q (w 0x1e1c3c840e181c2 0x73e2c9878082df 0x91a0fec6370555 0x117404542478cd6) (w 0xaa6290874e8117 0x8fa141c4c30505 0x11c6c3423f866a 0x10e613385fc8557)) (q (w 0x11ba241c47f0e95 0x196c28e446f8d4e 0x164e33287fc8a3b 0x10ea06bc65101ad) (w 0x7fc26b443b8c2a 0x135e32e8bf683ff 0xe1a0ceca330339 0x19345e143878986)))) (q (q (q (w 0x4e06880128b9b 0x1d0a068c53d1af5 0x2c631e81eb0162 0x1e02120c2410f01) (w 0x57c3c04245848a 0x5760ae878082bf 0x1e0211bc2370f01 0x9343c0424b8496)) (q (w 0x163e2c78780849b 0x1e022c8c5910f01 0x162c3c045898b12 0xafe15f87808b17) (w 0x1e02160c2c10f01 0x8ec3c0424f849e 0x6d60da87808477 0x1e0203dc07b0f01))) (q (q (w 0x1bc3c0407580ea 0x1ce039878080df 0x1e020b1c1630f01 0x6e43c042bd857a) (w 0x6360c687808373 0x1e020c8c1910f01 0x6543c04197832e 0x5860b08780832b)) (q (w 0x1e020b3c1670f01 0x6dc3c0407980f2 0x64e0c98780836f 0x1e020dec1bd0f01) (w 0x70c3c041bb8376 0x6fe0df87808387 0x6820cfc1a5033d 0x6940b941a1834a)))))) (q (q (q (q (q (w 0xb160d282c482e7 0xeb20d2c1a50b35 0x51427d459b819a 0x18560b285568bfb) (w 0x15ea326c24d0385 0x263c1584651832a 0x83c0cf474b8cda 0x19463388650841f)) (q (w 0x19ac28d83bf1a9d 0xefe25f804708ee 0x1bc23a7c2bf06c1 0xb0400d46bb8d76) (w 0x1df63248d848de3 0x1eea3c0ca710fc5 0x4413e47859a42 0x6fa3c4c0cf0232))) (q (q (w 0x2a3c5c1950b12 0x6de00f81b71bae 0x1c8a326c2bf0c99 0x1fac09387d588be) (w 0x233c64f842b0b96 0x109c33f8ddf01a6 0x375c28a82b9057a 0x15e43e4800b1466)) (q (w 0x19cc1d7857b0c82 0x57c0e04427993e 0x1e433f884d054e 0x3b415b82bc854f) (w 0x8c15382b90562 0xebc2bd86410f92 0x19e2153cc9f0ce6 0xafc0e08b7302be)))) (q (q (q (w 0x109c153845682bf 0x306a153cc9f075e 0x33a201aca5f006a 0x80c01a86c705ca) (w 0x195c1328981103e 0x16c69f8bda884f 0x2c8408e862b04ba 0x195c06987af022e)) (q (w 0x16dc31185ba88af 0x1fac3f48b7f12ee 0x1ae448b88910dbe 0xafc3c389e70fb6) (w 0x8f4369457b8526 0x1c645da8cbb03ba 0x97465d423d8c56 0x2dfa2ddc6d50d72))) (q (q (w 0x109c2dd86df047a 0x16c2bd87af0422 0x45c08e80ed00c6 0x192c32b829301a6) (w 0x8f63ce84570ede 0x32ea213c01318c5 0x180c1758ac3187a 0x84411e87f904b2)) (q (w 0x192c21380d3067a 0x115e03f8290847b 0x32c1768cbd0065 0x15fc0cf85888067) (w 0x2c642e586390aea 0xbb6160835a833f 0x8ee122823b03a5 0x15d60ca82bf129d))))) (q (q (q (q (w 0x1bf22bdc2bf0561 0x19e415f83bb009e 0xfc052404f8ca2 0x1f4434f403f8152) (w 0x39437540a98d42 0x2a0457b82208777 0x14445c3873b0206 0x14442d141039a0a)) (q (w 0x1fbc3f2422181f2 0x1fa43dd89410fa6 0xafc0ca82208b77 0x1eec3ce85bb0206) (w 0x203c2db87890f5e 0x210c07c8be51722 0x1954341864b0a22 0xeda081c49b0bd2))) (q (q (w 0xabc15a830b0c82 0x19c40ca85a301da 0x5600a81588443 0xaba0acc1670379) (w 0x31ea1dbc193021e 0xbec3d545a385d6 0x10741ae8d6085f7 0x20042c1853f0bbe)) (q (w 0x28821aec3af0cde 0x46220ecc4314da 0x1d3a01bc0370076 0x17fc1a4403b8666) (w 0x292c50045bb8c0e 0x2f8c28085b50c56 0x15e2280c17f0cca 0x7120cbc3b3032e)))) (q (q (q (w 0x59c473424f849e 0x177e090853f0767 0x271a06ec33301b9 0x57a2ffc329194a) (w 0x8dc0ba81d304da 0x6540e181c10482 0x404105415f8b16 0xabc0c681d282eb)) (q (w 0x70e47e884d04da 0x2fba105c1650aa1 0x15462c485cb032a 0x316a301c66d0d79) (w 0x90e11384f90486 0x13e60ca81211b79 0x1ae2127c075049d 0x171c3998d7114d6))) (q (q (w 0xa6420b820504c2 0x17a43fd814b053e 0x81607b817f0cae 0x99c1ee81ed0561) (w 0x6820f6c333084a 0x924301888d009a 0xd6c11f824d13f2 0x63421c42618666)) (q (w 0x22ba20bc2ff042a 0x982303c14f01aa 0x2c443b04665857e 0x1d0426484b48d7b) (w 0x104457c43bd877a 0x104629e8495109e 0x2fca264c15d065d 0x2d1c3ce875b0666))))))))) (q (q (q (q (q (q (q (q (w 0x1e7433280d31396 0x327c33580d31396 0x16ac1c846d5890a 0x147c54e8dd50082) (w 0x24002883b07de 0x1562002c5f90bee 0xeda004c5a91b76 0x2021c8c333057e)) (q (w 0xede04987e30c0e 0x65e0e785cb032d 0x1d6c2acc30b17e5 0xb8c3b78067165e) (w 0x195c417887b0196 0x54c1b445f78c96 0x2cbc2fb80c3063e 0x149a1b4c0f70cae))) (q (q (w 0xf241e282531576 0x27fc36d87391596 0xda429781390ede 0x19c08d800f0eb6) (w 0x14f432b80f71396 0xda65c987d2801f 0x2a743a085210d01 0x1dbc38387b90726)) (q (w 0x33c06580ed0d86 0xbc533811b0156 0x1e721e4c06b0f92 0xf241ee8527945e) (w 0x9c3dd83690f76 0x16921b4c7c90fc6 0x14c4361841d0e5e 0x53c51f83f718ba)))) (q (q (q (w 0xbc24d80811512 0xfba1e4c6470a86 0xf762e58a730692 0x30d45fd8a3704c5) (w 0x41c511841d18ba 0x28fc1fb8bbb0a62 0x126c040814f1512 0x1f8c29e86571346)) (q (w 0x9c3ac83dd0fca 0x1dba083c7c90f76 0x32c290851f0d02 0x47407684d11b16) (w 0x28ac3ce83330096 0xa92131c3c300d6 0x134431882a5829e 0xccc61186af0fc6))) (q (q (w 0xa941a943dd8b96 0x1f8c1ee84b112b2 0x126c19986af14b2 0x28ac3ce42a58b96) (w 0x1f240838263054a 0x6bc034875a820f 0x1eec307814708ba 0xfbc1c585a90012)) (q (w 0x1a7435086390a42 0x26335868f0692 0xfbc2d5851f1ba9 0x118c1c58ae50c26) (w 0x16345a3875b04a2 0x157466086d480d3 0x1f942c384ac84a3 0xedc0a7876f04a2))))) (q (q (q (q (w 0x1dc06980690fc6 0x1a62428c9f0786 0x199c0f689130a45 0x327c33580690f76) (w 0x10a43084069890a 0x57414441ed8ba2 0xb6c6ea863d05fe 0x14bc33585d10a42)) (q (w 0x23bc5da42518582 0x98e58880cb01da 0xede2e9818d0e95 0xa42131c2630edd) (w 0xf7616082ed0992 0x6462c481910b9d 0x8ea20ec17f1191 0x10a6304860f0b2e))) (q (q (w 0x163c2d582450c25 0x1dbc39884b888bb 0x31bc0ab83d0895b 0x28b40ef84110d92) (w 0x1a8c2248889159a 0x156a0abc7bb0fc6 0x2d620efc58f02ca 0xf46335851b0efe)) (q (w 0xfbc54c85d1194d 0x337a208c4eb09c6 0x16a40ef44498e0e 0x34c3e441df9a06) (w 0x12e63e488850963 0x172c6e18897040d 0x1f600e807c840f 0x138e3f28c190f39)))) (q (q (q (w 0x1f943ce8657165d 0xd5e09f83568b0f 0xd7a038c13f00e1 0xe244ca435f81ee) (w 0xb6a0b6c5af02da 0x15ac53e82dd0162 0x353c1e8877f0846 0x146c3358477097e)) (q (w 0x1f9468c879c8163 0x1a8421183d085b7 0x146c23b84bf1a9e 0x15ac5988db285bb) (w 0x1a7c33d83ee8713 0x1696335851b06ea 0x174430885a10b2d 0x20245eb45a1889e))) (q (q (w 0xe4c2da80ed0b53 0x5fc24c841d0532 0x113c1f745af8a36 0x162412682190c16) (w 0x2f5a10cc5cb0d2a 0x19a40cf857f009a 0x2c6431c85cb1012 0x16b4307419f8a36)) (q (w 0xed41f7857f88b2 0x1145eb419f833e 0x165c0b6800b021e 0x18f423785ad1ba6) (w 0x247c58984830c76 0xfbc22c866d0a36 0x5b6358833306ea 0x10a21bac0670eb5)))))) (q (q (q (q (q (w 0x163c0f981f10816 0xd84257832d0cf2 0x1d6c09f8465129a 0xafc448876f1aae) (w 0x24e46da432d849a 0x13845c1440b897e 0x139c42084c50a72 0xebc31e86e68853)) (q (w 0x353415f891f0d42 0x120e335851b0666 0x16940d1834f0379 0x375415181ef000a) (w 0x2b9458087110a36 0x117c12686110ba6 0x2d1c3a44005839e 0x7aa151c7911212))) (q (q (w 0x2d04321869f069e 0x19ac28d83870efe 0x27a1a7c2830986 0x17cc10e80a705ae) (w 0x71204fc5b5171a 0xa32053c1e903de 0x5bc3c742d782c6 0x20f41a1416f8f2a)) (q (w 0x2b743608cd0870f 0x64c08780ba895f 0x224c3f44539857a 0x16b637783e68b4b) (w 0x173e3ed86530f91 0x17de18f83250395 0x18ec5a08acf0965 0x17e6335869f0d42)))) (q (q (q (w 0x2f5a047cc93011d 0xf14076848d08d2 0xe4c324811d022e 0x8f62e7823d01a6) (w 0x1f92303c0330edd 0x1ebc64f823d847a 0x136c45146098f76 0x8ac4f38a0d0922)) (q (w 0xaf41a183470616 0x1fa43f6866b0f3a 0x51c22b876e8457 0x1a8c29e8a970a9e) (w 0x14e415e85850fc6 0x8ac171872d0f3a 0x8ae3048c9f0fca 0x47408d80f51b2d))) (q (q (w 0x283437689e709b6 0x8ac3d744578632 0x1eea115c7c90f76 0x8f604987d3047a) (w 0x55a22bc30f08ad 0x115c1a182e30b0a 0x7543f287bb0cae 0x19242f4879d08de)) (q (w 0x8f411585cf0e5a 0xfbc2278b5682af 0x1a9c2c7816507f6 0x1f240ab8c9e8457) (w 0x1ed428783ce82af 0x3e42fa8be7120a 0x8f65e083990cae 0x2b8a0abc1570f5d))))) (q (q (q (q (w 0x194c3ed43fb8482 0x115e1b389ca889f 0x79c6a48b430edd 0x19ac3ce8333057e) (w 0xd8a0f3c6ab0a36 0x1aac09e830107f6 0x277431943638582 0x235c160836306ae)) (q (w 0x55c22786ab03ce 0xcb43ce41e78f76 0x55c22781e70d56 0x1f40dd432d91ae) (w 0xd6c1ee80eb05b2 0xd8c17f815d06ae 0x93435582c10336 0xcb43dd407d82ae))) (q (q (w 0x146c0f38dd500fa 0x280203ec157089e 0x1f43e440eb8b6a 0x16b41a3407d993e) (w 0x334418c830f017a 0x274c4dc84330dea 0x1b411186ec817b 0x324c07a80130d82)) (q (w 0x84415b89e7023a 0x1c540098c0482af 0x274c21989b9023a 0x79e069864b0896) (w 0x301403682230dd1 0x55a036c9e701ea 0x1ebc1e1864b01a6 0x111407d415780fa)))) (q (q (q (w 0x45a07dc0d3087a 0x1044303422385fa 0x55c3e442d98d4e 0x3441d18b7e82af) (w 0x195c3f242fd8a7a 0x14d451988fc8633 0xeb2196c2670a66 0x6644ce8a0d157a)) (q (w 0x274c1a18347061e 0x192429e8a451572 0xeb424383548333 0x350c16582cf0c5e) (w 0x14f455c819905c6 0xaf4094832d0fc6 0x4ac27e41998c92 0x276c29685030262))) (q (q (w 0x1dbc066859b0a52 0x1f6c3ce89d30332 0x1f940ab807d0786 0x4ae39687af0632) (w 0x29144e589d31941 0xdc45e7413181a2 0x327c09587ae8333 0x2ab42f181228257)) (q (w 0x63428d85910baa 0x99c33582bd0562 0xb2c10481c48597 0x1e415e85910b0a) (w 0x16e43c042cb82c6 0x1c3c36f82fd030e 0x34455c86c30d72 0x279c00682cb0fc6))))))) (q (q (q (q (q (q (w 0x195c29c8bf90016 0x24c1e187e50f3a 0x61e2f484c30a36 0x15541b286410a6d) (w 0x1cb40c342cb8ab6 0x1ebc0ab812b00fa 0x61e353841082af 0x122c0768469102d)) (q (w 0x19243b780cd022e 0x55c3f48187059f 0x4ae095807d0986 0xdf41eb80a70b61) (w 0x5942c886150aaa 0x4ae0958c9e82af 0x1dba17ec40f091d 0xc663ed879d0742))) (q (q (w 0x6ea095c12b0f91 0x1fa2104c2ad0412 0x1f41e1879d01f6 0x3ec22b879481f7) (w 0x10cc4e989e281f7 0x35c0cc82ad856e 0x19243ca87970876 0xcf407b8358856f)) (q (w 0xd6e2be89ca865b 0x205a1ebc5910aa5 0x15f41f0863b1172 0x146c2618283027a) (w 0x3ec3558c9f0cd6 0x326a07dc12b00fa 0x4c15643fb8496 0x34c32489b9023a)))) (q (q (q (w 0x29c22a40138fd2 0x3b402a81c319c6 0xd9c3248117023a 0x164415f83330026) (w 0x4e03e812b01f6 0x1f6c06983ad0fc5 0xea424140138026 0x1f400986ab1a9a)) (q (w 0x4e64f80fb0256 0xdf441d89fd07a9 0x18542ea81570c86 0xc0427a85b30512) (w 0x29e0b285910582 0x3ee125807b0389 0x11143a483a10e89 0x195c32d879882af))) (q (q (w 0x3ec0ab87da8387 0x1fa42c88165014e 0x4ac00982c100fa 0x14f40cc8130814f) (w 0x70c3f2879d0fc6 0xcbc1fd41318c92 0x4c43f4415782ba 0x372053c0a70fb6)) (q (w 0x37613384170802 0x4ac00982c1014e 0x207c3f140a78cd6 0x1a842da81318fca) (w 0xf5c05987430696 0x102420183930222 0xfbc6a588170386 0x18e431d8b410906))))) (q (q (q (q (w 0x91c14183e10612 0x1aac1b1851b0986 0xb0403e866b014e 0x1f2464f812b0026) (w 0x9ec69481168027 0xbf429440a78c96 0x34c32587950a5a 0x6f403981a28167)) (q (w 0x9340e7823f038a 0x964094832c8223 0x1fe40e180d3105e 0x2ce09580b306b6) (w 0x199417180d3014d 0x2cc3368333057e 0x29e09580130d52 0x327c01680050505))) (q (q (w 0x17a403e83c3014e 0x1f2409580130d52 0xbb42648110800b 0x1dc16086a9049a) (w 0x4ba053c3c30bd2 0x174c458861112be 0xc04354852f042a 0x93416080a705fe)) (q (w 0x4ac0098005039e 0x2f43ca400580fa 0x11ec1e940138f36 0x27cc3f681fb0a3a) (w 0x1f632d88f5062a 0x1e72048c0bd0121 0x16c25740a791ae 0x279c08e81171926)))) (q (q (q (w 0x192421380b381a6 0x4846de83930fd2 0x29c00287bb032a 0x1f8c06b80b2814f) (w 0x2c143f040b3814e 0x2ce05380d30166 0x99408e806d022d 0x84405987b701ae)) (q (w 0x1b63d780a701a6 0x2ecc18982230dd1 0x51c46781c102ee 0x4c3fc882f03ba) (w 0xb0c069858b0422 0x19a433f82b88027 0x194432080d31172 0xebc2c58013032a))) (q (q (w 0x1eb40f387a68027 0x4e002806d0026 0x1dc400980910fb5 0xd4400540138026) (w 0x1a644b0817108fe 0x24626184dd075e 0x1b4002858b193e 0x2ebc3ce40138026)) (q (w 0x113c215819502ee 0x1ebc00280130b96 0x11641f7406d993e 0x2c6431c820716f6) (w 0x29e34a86a70a36 0x4c2c4806d193e 0x35741574013800a 0x5bc19982bf032a)))))) (q (q (q (q (q (w 0x1b646b8013000a 0x2ce29f86510f39 0x2f62ba86410ca1 0x2f43f480b3056d) (w 0x4c036858b075e 0x1b664f88d7000a 0x172c35483490ec5 0x16243058c9f0167)) (q (w 0x1b412686a90b96 0x247a036c013000a 0x1e7405ec5750c7a 0x14009806d193e) (w 0x1b62c580908027 0x1eea009c8d70025 0x1fa406bc7db1126 0x65429c82a68223))) (q (q (w 0x14088858b0f3a 0x93c3ad412b8026 0x28cc3dd8a6902c6 0xa42a8842b0d46) (w 0x1f6c3ce82bd032a 0xa32097c5890b96 0x6445d081d304d2 0x162429f811302ca)) (q (w 0x14097812a82df 0x1cb43d7412b8026 0x1cc03c800a825f 0x327c097812a82e3) (w 0x74c138800a8257 0x134c1c28191162e 0x19a429f811302ca 0x15d2089c1970b12)))) (q (q (q (w 0x55c07d419184ce 0xb0418c875b0602 0x162c0098191088a 0x4ac32987e9000a) (w 0x162430580b281f7 0x2ce12686a90b96 0x4ac05980fb0fb5 0x1bc409540fb800a)) (q (w 0xb5207dc0fb0026 0x6fc0bb829b061a 0x1e742d8865b03d2 0x11f432282570f5e) (w 0xfbc00680210cf6 0x2e845bd8405071a 0x4840b285550aae 0x4c334853f0052))) (q (q (w 0x3600280fb00da 0x2dcc03f80891099 0xaf40ca8539056a 0x1e72010c66904ce) (w 0x4ec010807f8e5a 0x153c4a1876f0eb6 0x1ebc3dd86a30fc6 0x3ec036800d0fd2)) (q (w 0x3664f80050026 0x8ac08981b502dd 0x8634a86691612 0x81c35387770ee1) (w 0x8455883ef08b2 0x162434a86a7014e 0x14334800d0b96 0x1eea006c0fb0026))))) (q (q (q (q (w 0x1b43ce875b00ce 0x6443558c9f06ae 0x4c07d800d0582 0x322002c7c9000a) (w 0x1c6c6b8811b0186 0x196c4e58b2f01ee 0x804553400d84b2 0x3fc06780c31762)) (q (w 0x302a009c81319f6 0x860e68339198a 0x19e1a28ced0685 0x20fc5008cab03f9) (w 0x60402e406d855e 0x86010806c80bb 0x1a7a036c6f7058d 0xc2c07683931746))) (q (q (w 0x19ac6098bbd0932 0x26e451d82ac8193 0x18f401040fb800a 0x18ec1c985008043) (w 0x44e33584b7096a 0x1fa2063c0c70ef9 0x68207dc7db01f6 0x11435289ed0426)) (q (w 0x8bc069806c808b 0x2b1a095c7af000a 0x11444e08a33171a 0x19f46a486a1027e) (w 0x1e7448f83330eb6 0x146c00280d3168e 0x4ac07d86ab048e 0x324355812e8257)))) (q (q (q (w 0x195c07d851b0256 0x3b408940c9800a 0x3243f4412b977a 0x1cda064cc9f0fca) (w 0x8bc0364157991a 0x2c2c0ba818480db 0x142447a831502f2 0x19a0b7c65b04b2)) (q (w 0x22ac3608c93141a 0x47407780f500c2 0x366c3dd4175822e 0x18ec6a4869901da) (w 0x1aac28d891f0666 0x20bc58883588303 0x196c12c87f901ee 0x1b43d781810f3a))) (q (q (w 0x1407d80c901a6 0x3aa036cc9f0fd2 0x5fc14c814b0616 0x1be439585a68193) (w 0x7844f782f71572 0x16d42f985f107e6 0xd1418582c91402 0x3ae32b822f13b2)) (q (w 0x1f6a07dc9f5058d 0x8bc4f9418193aa 0x6060c08004830b 0x46c38785b918d5) (w 0x3dc36187fb0296 0x64651d8a6b13ce 0x3241c9863b1a95 0x44c076851b0ff6)))))))) (q (q (q (q (q (q (w 0x7744de40c98a36 0x28ec4f383450592 0x1eec53f89011886 0x44e117833d0fca) (w 0x65e3d785730f39 0x65a0ccc3050781 0x604002806d0226 0x19ec1698d4a8347)) (q (w 0x3ac3f241b58c76 0x1aac0da80050f5e 0x146c03681a30506 0x30ca075c1290302) (w 0x1e7401481a5052e 0x175c1da85a88347 0xcbc05441b58a36 0x3ac0d180048153))) (q (q (w 0xfba0d1c06d0302 0x130c27584dd0552 0x60407581a3037f 0x1dbc11780fa81d7) (w 0x6040368005032e 0x244c3dd40fb81d6 0x3ac00281978ede 0x744d5828e81d7)) (q (w 0xf6c020800b003e 0xfbc3d7822f0806 0x21dc4b0847f1706 0x1a6426e82a90d56) (w 0x3ac2618283075e 0x146c002806d01f6 0x6443d540eb8302 0x11ac0a540fb8936)))) (q (q (q (w 0xa4c27187e50616 0x61407d86ab01ee 0x60400280eb0a36 0x1eec0358c1481f7) (w 0x6d461941918fca 0x140c280ea8347 0xdb442a41858f5e 0x22410b829d017e)) (q (w 0xc2c0ea81a301da 0x8c4351408980e2 0x2243ad41a39286 0x1aac324865b0346) (w 0x85c18580708113 0x3dc45987b30e9a 0x1aac05481d50112 0x196c28d866b030a))) (q (q (w 0x60407d800501d6 0x3ec0c081bf00da 0x226489876e80e3 0x1c63dd800500e2) (w 0x2c00e801f0c2d 0xb1420183db0082 0x12d423f8b8307de 0x1a6426e82a90d56)) (q (w 0x1c42618283075e 0x14075829301f6 0x760c0851b00da 0x7e00281130f5d) (w 0x62c1a281c716cd 0x3dc01c855d0f5e 0x47401c8d970dc6 0x2e404689210236))))) (q (q (q (q (w 0x7400f81970276 0x1d7a00fc0050302 0x3b406687650c66 0x4fc490811b023a) (w 0x1a0c00f833d027a 0x74002818100da 0x258431d8044803f 0xe628d866b102e)) (q (w 0x28444d381dd1419 0x1ebc3ad89d9068a 0xe2022c13b011a 0x334133811701da) (w 0xd14185876f0f3a 0x11426187af045e 0x1b40c0801d003e 0x28cc1624039800a))) (q (q (w 0x2fc02a828b06fe 0xb8c07681170236 0x276425a887707de 0x1ebc1d784dd0552) (w 0x130c28d806d0072 0xe60028181003e 0x7c26180c90fc9 0x11601c80050302)) (q (w 0x185c0f5837f02e5 0x45c08d80bf00aa 0x21dc2c183ef01da 0x1a6426e82a9096a) (w 0xb1402283af0122 0x1403680390526 0x60400f84c30a36 0x101c2c1834e8073)))) (q (q (q (w 0x2bec0e681a0808b 0x18f45a08425129e 0x1433583e10546 0x1c635584c30a36) (w 0x2440548d4d0089 0x130c28d866b075e 0x3243b640458d56 0x4fc02280711396)) (q (w 0x7c2618039027a 0x1b40028181003a 0xe9c3e3401d8fd2 0x1dcc28481ab0202) (w 0x1864385825f178a 0x87c1138c650e2a 0x27cc4e987ed085e 0x130c064401f8cb6))) (q (q (w 0x1e6c39687ac8073 0x7600e8c9e808b 0x30c62480591155 0x31741a28175141a) (w 0x1f22036c34705d6 0x10bc37a401d803a 0x12038c9d318ca 0x384519406d80da)) (q (w 0x1dbc33582670572 0x1f6a046cc9f0f3a 0x6b40bb808d0102 0xb8c16389f503ba) (w 0x1b40028093068e 0x1a43d7406d8616 0x742f4868314aa 0x1a63ce87db000a)))))) (q (q (q (q (q (w 0x24618a806d80da 0xc7c28481570dd1 0x196c3248259064a 0x1b02054c0051486) (w 0x17dc37680d50efa 0x290c32d83250a12 0x1405482c904b2 0x2e603680910153)) (q (w 0x1405c8149104d 0x2fcc01540b980da 0x1ebc1d083190a46 0x17a43418a550172) (w 0x14149830b003a 0xae3ed809100da 0x5b2036c5e50009 0x1ebc01682490786))) (q (q (w 0x1a9c2f480050f3a 0x24635085cb003a 0x1a9c335851b1326 0x24c00e87d30616) (w 0x642036c02b00da 0x172c00287e50072 0x1b43e9851b0d42 0x7401586a70126)) (q (w 0x146c4c940398616 0x327c036c6a70cd6 0xc2c015803903aa 0xe61a2802b803a) (w 0x3b45d240b980d2 0x2bc14c85b50726 0x2be335817f083a 0x2be0578a390d41)))) (q (q (q (w 0x1a0c3ed8a5511b6 0x196c002801d0bd2 0xac05c80390193 0x1e7419987ae8173) (w 0x35605c8039019b 0x3865848d75041d 0x3ae002829309c5 0x235c07580e10101)) (q (w 0xa4c049801d000a 0x35405c802b01d7 0x2e604987d30fb6 0x24c3e980eb0191) (w 0x1a9c048806c8193 0x1f4c066851b003a 0x2e401c806d8126 0x1f4c28d80ae8123))) (q (q (w 0x1a9c002865b0126 0x7541af40af803a 0x196c00287ab065e 0x22dc49d81b081ab) (w 0x19ac3d087a900d6 0x172c31f829301c2 0x2bc06a8b190c72 0x244002865b0b5e)) (q (w 0xe43e9851b0056 0x7405c86a70126 0x25fc19a819e81c3 0x172c34a80e1065e) (w 0x196c2d780af01aa 0xe43e980910526 0x1404980b90d4e 0x1eea015c02b003a))))) (q (q (q (q (w 0x89c2f240399736 0x19e03880668123 0x2441a182e518d9 0x14015821f044e) (w 0x140c209813680e3 0x14b43148488815f 0x5dc05785c70ace 0x1ba417382cd011a)) (q (w 0x1a0c4e98a110e6a 0xd0c17185430bd2 0x1f9432b87870122 0xac113821f0c92) (w 0x1400e87db00e2 0x194c2c682ca811b 0xd0c2d5816b05c6 0x234185879d109a))) (q (q (w 0x1a4038801d0fb6 0x96c1b88cf680e3 0x53c4d487270c56 0x2bc49386f4811b) (w 0x31c36889d3023e 0xb9419f888f015f 0x17a4324808d102a 0xac002821f003a)) (q (w 0x143ed80810fc6 0x1c603480710126 0x2e63248a4302dd 0x365c62c40c7800a) (w 0x8e412140d58d82 0x745358a3b01aa 0x356002865b0056 0x1406a80c70101)))) (q (q (q (w 0x31e03887db0126 0x19240158c850151 0xfbc1c586528153 0x52c1c980ed153a) (w 0x242da85d117c6 0x8743f282390f5e 0x24c3e980050056 0x742f4868314aa)) (q (w 0x31c03880c90616 0x1c412c80a88013 0x1c406480090102 0x1f6c04980c7000a) (w 0xa404880668013 0xac00e80390f3a 0x19e64f80050012 0x2054172833f015d))) (q (w 0x19c44787e3011a 0x87c00e85e90c92 0x14040802b000a 0x1a43ed80670126) (w 0x1400f803880cf 0x24c00e80090aba 0x1f80ce 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289377796),(2,17114497064),(4,1148544363850793045),(6,56078784438312),(7,1569466269516460798321091187251002291541133349451301453830),(9,459414994439020584),(10,10773348923201055662101),(13,117660697690164),(14,17114726612),(15,631418639303826613215311863873),(16,42374010713468591236929872551197696150),(17,2080865),(19,132506520821961),(20,127008962437172),(21,140201960316976),(22,1013416031312281672),(25,4362510365),(26,3800484189479333322759),(27,4764893191),(29,77380661164109204261437480),(31,7674638256168252833927),(34,131954281726064),(35,123709488275657),(36,139651399295048),(37,13422108694),(39,38552297673994586739378987887391768616),(40,9224480046622016954420),(41,74356022284786945529905204),(46,463910897015136263),(50,21103786568223535939442643953273323524),(51,1148541064509562934),(54,9408852904061967007798),(55,79723788034088),(57,110510113611816),(58,79723788017704),(59,869295340913229876),(60,110510113595432),(61,110510650499112),(62,459402899811115048),(63,1491009),(64,1026874047126208553),(65,5435965562736259444524163035881476),(68,85767611818025),(69,8892253987565024190600),(71,17115128945972698464917962596785750020),(73,712789),(74,70125999540867744992256132),(75,70126220505419381507285014),(76,16040190086),(77,216057591799814),(78,77077802650515278864507046),(79,39881687938962874232937166036769054800),(80,13422485545),(83,9408924972660920426711),(86,71939646596775861007605961),(88,42540468449086667190567510202576732212),(89,9408924972110090608680),(90,4888632711090813229307391123071159),(91,1085494519158989007),(92,382841706145816617),(93,7932928714642998607924),(94,77077544409622790312222760),(100,631417127703298742582581379127),(102,140200550858806),(104,64878099079175),(107,15034024049),(108,25389360799403214108672004),(109,17046364215),(110,631423776906419487483338588200),(111,117107988783156),(114,117108525670452),(115,117107988668468),(116,38386973832958183658029077),(121,8523364137141049639047),(126,55617340012335922936791142),(129,900789752046477365),(130,391859351230799900),(131,5192928280800576773472199637631017),(132,572013783363805225),(133,15033311305),(136,16107962568),(144,128108608659496),(145,1148548762098712766),(146,126458200227942),(147,1835135),(149,5172564159598545557571659400388649),(150,67707889651730002742575252),(151,1572919),(152,1035953266540527686),(153,6375858184),(162,1031430430359216180),(165,495452587550908438),(166,38387748587202080204464166),(168,778594546588209039530539657057330310892026162519946182662),(172,70126146975193350708174888),(173,1080991469287522500),(174,95118829191208),(175,4685801179857093708947682840977448),(176,125905692565544),(177,90718635196456),(178,125905154768936),(179,125905155432488),(180,828757449729155124),(184,110510717607976),(195,9408924968811555791005),(196,970580657874800283588296359942),(198,100617059360808),(199,1835095),(200,1035937869149372457),(201,100616522227752),(202,127005875298344),(204,8449410521610939695156),(205,9408924967160811806772),(206,69823436044559764602110084),(207,2854842513474000277851872620734457832185118893),(210,1080992018976014377),(212,10469416981),(219,64986515060305552884154408),(220,128105520898088),(221,6789194543930004275240),(222,8560118009300832780328),(225,15436529783),(226,8560118009300698333224),(229,2361457992901016780828),(231,132506789158952),(239,596756317982466026143079628840),(241,77078282130749906077515828),(242,8892402627796626940069),(246,633902378027490730761478856880),(250,3320765255823652986886),(251,1787976883573596178),(255,69825900978223),(258,1085436786341503017),(260,472950223541218124266982146088),(261,8449437548705657290792),(262,1144046262788145329),(264,46733606740021),(266,106115557081140),(267,35665599322618872151064580),(268,77380661380308377942892584),(269,8523409190731657158866),(272,571983915489628312953298804776),(277,631422266265797937140041416744),(283,106114751782952),(285,132503634845736),(286,4649083966363760402497),(288,106114751766568),(290,132503030833192),(291,9445881515601102069975),(293,106114751537192),(294,132504104607784),(296,77077913299463870181965864),(297,110621361578704934185582662),(298,8523358263),(304,5192928282312693445347946916151479),(305,74355948497810651093631029),(306,454899300049461268),(307,12282388532),(309,12013690932),(313,8449577176790337634356),(315,32988905898004),(319,69825297129531),(320,1148541614467752086),(322,224855966785577),(323,103914923008052),(324,846777896962129972),(325,846777896961998900),(326,828760198978109492),(328,846777896022474804),(332,34088551759894),(336,1823997983205769222),(338,42540468476323161443485216849279918121),(339,574474001516824003782439387176),(341,74357424422003927749927046),(349,4685765757837814939654),(350,101717106917416),(351,106115288719400),(352,106115287646248),(359,9408852906269715169365),(360,9408924972660919164967),(363,6789203541231573303336),(364,77077913344504265039159349),(365,1035927975692410921),(366,5192928282312287594472423474921662),(367,1035947224730230935),(368,8523276338),(375,38387748533164382838251549),(376,8194380697984353468021411825106948),(377,1819484489450373164),(380,8523265057949247488175),(381,8302003224200056979520),(383,106115557072948),(387,218256749535261),(392,2068986535140217422234470829850628),(397,51682885427219),(407,140200686117036),(413,8560320691626237272116),(416,69823436044574059461533828),(420,1153061708313092311),(422,35665341045686590859681814),(425,8523219974117707382825),(426,6936804489577269592116),(427,77380661308229890432180276),(430,628946084029577262529404018834),(436,77077913200345089720352809),(441,522473086676082733),(442,9664274487),(443,302093037177455999925646581810),(451,74355727132375417769959484),(452,68010047306144916779876404),(456,9408807857626910089256),(458,572019281995980887),(461,8892371100951109099721),(463,15089796980401340850194),(469,4280153587387268964388),(472,572019281995890735),(473,8560320698775009009704),(475,633902378027301561982795505704),(476,69826370822199),(477,7859182271294428389428),(478,5172583969057284454208146504859782),(479,631418941572175005576223408262),(484,532355022271660110745675923497),(487,2555860942179922658159066190561298),(488,631418941572179510276503748808),(492,118211795820640),(494,633902376256405119307027480616),(495,21460573363691889757585447),(498,1122359),(499,224306412503116),(501,8449478081654073696308),(506,69826371108926),(508,30829748465705265861550086),(510,123159933755548),(511,56630687965263),(512,846777896961876020),(517,9445818456958974992544),(518,1130522268021588116),(523,9076667382909312073768),(525,77077913371533560258298049),(526,4353927053983474966569),(527,62569032400989367489888392),(528,40135731363845),(530,106115288719412),(532,9445881507353623863456),(535,6510207049),(536,508963389520404559),(540,9076667379610039926836),(542,3691421701),(544,4280153592338427166765),(545,218256615120900),(547,9445818460806795624557),(548,15052993570294655918084),(550,105007051874326),(553,76775866172376164510892084),(557,69825297104947),(558,9445818459157528158248),(560,7932969247039644942388),(563,9408924972110761762992),(566,572013783363952695),(567,9408924968811555643564),(569,64877494984723),(570,14757823148216879308818),(572,3320765255823653052420),(573,4362584109),(576,4685981958108189401125),(585,76775645023141755612676297),(586,486445391383535689),(587,69827176570927),(590,32989040255012),(592,9076843046387409870887),(593,51682885550102),(595,846777897297674292),(596,56631359103049),(597,8560329704868980383799),(598,85767611752501),(599,279794095878617722693699551236),(600,14227513365),(602,999917878962077846),(604,954818651239129129),(605,224308895670348),(611,77380144655275689948479540),(613,1753185),(614,999917878961823879),(615,55617339782623201728381015),(616,1148524020133707828),(618,846777894210412596),(619,4685981958108659130390),(620,972894630654926900),(621,218257957208073),(622,1040455223679312073),(623,572019281995808830),(632,8449437545956878884916),(635,4685909885671214080004),(636,1040457421293019176),(637,9076667383459068690484),(642,69826371133505),(643,572013783632502857),(650,999917328065290387),(651,8412688192242478899252),(654,34088551882759),(659,13423263785),(661,7859141735599918260276),(664,63775231475731),(666,8449437545957482864692),(668,968374534258720808),(674,968391031362986036),(675,69823350833199),(679,30528513220562076968484893),(684,77380144655277887897870399),(687,8560329705974398378119),(688,88255274414892394825711620),(693,117107988676660),(694,1112492474402897972),(695,74356907868083283227893843),(696,70126220757660545743331415),(698,9408879915220948369448),(700,1071984270166769830),(701,74356059205296692592427048),(703,77380144857960215316136109),(706,1031427681042202664),(707,126456051515445),(708,132506789404712),(709,128108608430120),(711,132506789388328),(712,128108474212392),(713,463909248217432086),(714,10469416982),(715,1049465172316979241),(716,1819489987746668573),(720,42540468476322859581028254412111716393),(721,508942496181952557),(722,16106922057),(733,9408924965513020973233),(740,55531914305541),(742,3726625146244608327700),(748,959370087072161844),(750,328798510952816644),(751,1040457422299242536),(755,4624924244112600568734388795244597),(757,574473397201542205999301558324),(762,6308945990),(764,633902377621617325143594959038),(765,8449568153646620778548),(766,9076829514694921470004),(767,69826908110903),(768,1130504672546816052),(769,9408681751889541693606),(770,12215050373),(771,10469515317),(778,8560320698773867495464),(781,572019281995743270),(782,6936804489577269633076),(783,490921499461754888),(784,30829305680793252013326340),(792,1130507972356915350),(794,5172623587974540044265836049186988),(806,72846340790326953545629736),(807,1148550411634647111),(808,8560329705973257527336),(809,13422567509),(817,2576158206761814298244303869558828),(818,5192928282312693445347946916143144),(819,46734143561769),(828,106115691372716),(838,9408947495606255362220),(840,9482775003198496850098),(841,14362787959),(842,1148550411634614491),(843,9445881516150320717996),(848,1153061708313116862),(849,125357748035653),(858,213856219611140),(859,8523276326),(860,216055242866692),(861,2576168112700791787168167268515856),(862,819740897712709654),(863,213858904293420),(864,222652312633348),(865,224851335888900),(866,12214853719),(867,17531416839961858464342022),(868,55531042119757),(869,3318029),(870,74356059178275094828253334),(871,572022031244574779),(872,3318043),(875,3252517),(876,252556090025577527100190015492),(878,3350821),(880,572017631654699070),(882,216057927548972),(884,217707194990636),(886,222105241501740),(888,117660696608808),(890,222657145061452),(896,8449577165794013380660),(897,3252549),(898,3318085),(902,3318087),(905,69822679752751),(906,217709342736460),(907,572019281996062758),(910,4132561614353581309996),(911,522446697188892677),(912,486444288650321940),(913,70126220946838673564442760),(914,126455045201990),(916,4280131069388460826629),(918,532535),(923,287220224957064504800886964228),(925,69826907979835),(926,287220224957064504802296365062),(927,828752501322965044),(928,9408839394920943370390),(931,1008922871139590228),(937,531472590289100822),(940,1148536116775346377),(942,17046102069),(947,609138438975003871654152167479),(948,631422266376505425375194177591),(952,117661972824128),(954,77077544414123640489361580),(955,5192928283521803781967651052036161),(956,572022031244566587),(957,314470926154735826961646960686),(959,9408852906269715611783),(961,5838905373),(962,109957001699369),(963,6510256201),(965,72846303851798961427906600),(985,46731995824133),(988,97926681115942210632744964),(993,15302557813),(1002,72846340961486832418758792),(1023,463922444504735766),(1024,1071983720276877513),(1025,1071984270166614182),(1028,1153061708313116883),(1029,67624126308374),(1030,8523595831),(1031,51682885394454),(1033,47832917008437),(1034,1819489987679658030),(1037,47834259308599),(1040,279796514173028361962101334022),(1044,572017632124526614),(1048,572018181410316326),(1049,126457260597391),(1050,77078245457959033134047404),(1053,968384434159108228),(1062,140200551833772),(1064,314472437570318808775186169892),(1067,572019281996005438),(1069,72846562326919316090921136),(1071,554006529398046740),(1073,8523538487),(1081,8523358256),(1085,522450545815232548),(1089,571992890495377446),(1091,8523620432),(1096,8892344059559383851165),(1101,140204578291884),(1105,1237000),(1106,55531042127945),(1108,1712225),(1109,218254266122244),(1113,2751643665),(1115,40136872591401),(1117,8892393620595224207441),(1118,32989040254996),(1123,508960089106333764),(1133,1826913),(1134,4899397639),(1135,1220630),(1136,572022030170824763),(1142,454903698095939622),(1144,9224480046622218576019),(1145,4868332964281059952614886513688712),(1148,972895731307806868),(1151,13825794191),(1153,69825901289545),(1154,495452589698629654),(1162,8523409190731657134287),(1165,9076811514592278274246),(1166,972895730301067411),(1169,106115557081245),(1173,1144046262788087982),(1176,8523358268),(1182,8523265057949247438998),(1184,17047404639),(1188,8523251547150365376687),(1189,950368930701697046),(1190,77378373745326616365760657),(1194,463918595878494230),(1195,9076843046387410083975),(1214,12885942359),(1216,56631627399206),(1218,55530236723205),(1228,8523620407),(1233,1867893),(1242,508960089106317320),(1249,218256749289476),(1250,1040481),(1251,64875347238962),(1252,139652204601428),(1253,450580),(1254,4362469423),(1255,2751700997),(1259,69826572197929),(1261,5704491030),(1264,64875347238931),(1267,696339),(1271,2250764014361342476316),(1274,35737148137501),(1279,222653050953734),(1280,9408965508355497582782),(1282,1040453574143418569),(1283,454910296977907753),(1284,8301940153461960220805),(1286,217707664891948),(1287,218257957208068),(1288,26642915369),(1289,4899282966),(1290,59380406452260),(1292,98531217821736868141146180),(1293,572022030170726447),(1299,9076798001594171465878),(1300,531481387455406087),(1301,4899397673),(1303,13422223401),(1305,118209782145156),(1309,5704589317),(1310,522476937315917860),(1311,59380540940324),(1316,463910897484898340),(1321,4132561606655657517102),(1322,141295700803648),(1325,277332120254906584634660798468),(1326,9408924972110828986569),(1328,43985364631593),(1329,25389360799404313821626372),(1330,108312969494662),(1331,4899282964),(1333,3691323399),(1335,1040449725718405270),(1341,6375858196),(1344,314470623664994976676645617668),(1347,68916741670855888258367620),(1350,17046446175),(1351,74357129233564152391712914),(1352,53332622778385),(1354,74357129229057795260227592),(1356,981902929958609095),(1357,4280131069392286523469),(1363,2069021197763733339731811557851140),(1364,633902378359595187678180262094),(1368,9408924972660719100111),(1371,35737819275286),(1372,531481387657076783),(1377,463906499438460975),(1381,722992045518114597826852093956),(1384,794711),(1388,828762947890700311),(1392,62128917299273),(1396,869277199910748212),(1400,55531042054173),(1402,141304358772848),(1412,1148550411634647206),(1416,3557007382),(1419,9408884439714182586569),(1420,9445881521099398504670),(1428,8449581680390569533588),(1433,35738288988177),(1434,8523276341),(1435,9076798002144061571207),(1437,4899127313),(1439,8560329651539981877303),(1448,131957301805245),(1454,72846340934460285912645768),(1457,74355690162291986120744989),(1461,65289853509024612403519621),(1462,348489191426497603892315798599155198771376),(1465,8523251547150365376678),(1470,9408924972660920205478),(1471,727944410211952903635519995910),(1473,123709689569481),(1480,8523538497),(1481,5839069225),(1484,8523620439),(1487,1031442526463664276),(1492,8855482116403384426692),(1494,13355458647),(1496,30240126844950),(1497,34088551882790),(1498,32988906012692),(1500,454892702778163205),(1501,56627600588807),(1504,56630687899667),(1509,34154552728566126646312966),(1512,10773348927599706152964),(1513,51682885427238),(1514,17047142519),(1518,999917878961578119),(1519,2353039319001465177594693394219044),(1521,495452588557656105),(1522,8523726935),(1523,7919591511),(1524,572017629976780822),(1525,30830486416546749686530052),(1526,628947897750361596845895303334),(1528,2398324450103681785862),(1532,999917878961954963),(1533,454892702778335252),(1535,17047535735),(1537,712724),(1538,26642407428),(1539,454899300049502253),(1541,9408965508355497320620),(1542,27203967239142594794635270),(1543,1085494517682479270),(1547,4899110929),(1553,9445881521099197178046),(1558,11879309377),(1560,47833453936695),(1561,15101182109),(1569,40135395975204),(1570,1035941177416278183),(1571,34156250045217882449068076),(1572,2398315446753523048456),(1573,30829600855720029130375172),(1575,34156176249234388490338350),(1577,255033179546553315131432206357),(1579,5704687624),(1582,3557105669),(1583,454899299512557576),(1584,27203708975712865108738092),(1586,6510190665),(1587,572022031244599355),(1588,4685981960860659916841),(1590,382837857251065897),(1591,43985364615209),(1595,238713322789208069),(1598,47832446869511),(1599,30829748429675369062522886),(1601,8892402629996791210129),(1607,47831507435527),(1609,35737685041172),(1610,4686022498755535159343),(1611,141303419248704),(1612,5838807047),(1615,1753300),(1627,8560329705973458854023),(1628,77380144830927622167199917),(1629,5922750836580945777829956307550212),(1641,8781695141206782714022),(1642,9408884439714383716527),(1644,508967235126427693),(1650,1819524076029878325),(1656,69823350825001),(1658,1040457422299799716),(1661,3763527634444456624148),(1663,100617327526020),(1666,572022029969711126),(1669,950363987329343654),(1674,40135731519517),(1682,4685981958111276490793),(1683,9445881440274957803575),(1685,224853684822022),(1688,463918595274473513),(1689,178676478173188),(1690,2398351474450225078278),(1692,132505782591689),(1693,328801257114370053),(1696,609138438975003871660595593416),(1703,9076811516241478590662),(1707,40135731421201),(1708,9076811512392852299977),(1711,4686004479958308077606),(1714,572024230805119023),(1720,180229),(1729,572017630178107414),(1733,42540468476322859470383818767812706438),(1734,1035942826683719814),(1736,486444288650149893),(1738,21441953300487),(1749,74357129229057795260227625),(1751,117111814455453),(1752,14295875741),(1755,123709689602254),(1760,29140346839060),(1764,15034081436),(1765,19276098101260002734855728285442482217),(1766,69825901027369),(1767,572019281996062765),(1770,9408924967162288283820),(1771,968375087236694163),(1779,1108009767845380243)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2744146 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c00f80b90101 0x7e64f800500ce 0x308c31c8a5d0ca5 0x295406487d30616) (w 0x172c2f48683003e 0x19c049801d0012 0x30cc25640098fb6 0x14353821d0b42)) (q (w 0x2400e846f0056 0x1e74004801d05b2 0x299c05f8198803f 0x184c2c687bb0112) (w 0x1f8c3ad85ab08ca 0x24353821d04ce 0xac002822d003a 0x743ce846f003e))) (q (q (w 0x16043f1401f8012 0x2400e801f014e 0x165c223401f993e 0xe62a183c3092a) (w 0x1eec0c384c3059d 0x1f943ad84650072 0x8b400e86a7043a 0x2400f802b000a)) (q (w 0x2d405f86008073 0x183c1f78a6703de 0x213425c84650afe 0x1eec31c879d0eb6) (w 0x119c58c86a11012 0x146c01c85cb0d2a 0x7400486a7043a 0x7c0158005045a)))) (q (q (q (w 0x1b4004401f993e 0xcf4097801f803e 0x7434182048073 0x67a002c005003e) (w 0x73435385cb0d2a 0x19c00287e480cf 0x1f4c28d87af1baa 0x7400f82930072)) (q (w 0x24049802b043a 0x3b422640058f92 0x11dc33585f9096e 0x23c08b4009800a) (w 0x1d0200fc2591586 0xae1c983c71146 0x2aa407688df0819 0xdec260866b144e))) (q (q (w 0xf6a01cc24707de 0xff441d800b00e6 0x13042a284d91b62 0x1eba033c3ef06f6) (w 0x205439b406980fe 0x3d407780630d82 0x192c6498117023a 0x45c07784ae80db)) (q (w 0x47407a80631926 0x1acc01c4071822e 0x44446d80050eb2 0xb9400f40398fb6) (w 0x12f200fc43d117a 0x34ea026cc45009a 0x47454a8a630056 0x11dc33584850236))))) (q (q (q (q (w 0xaf416b4089800a 0x13ba046ca3304ce 0xb7c519840d01c6 0x28041b2863d0566) (w 0x19ac1c98423118e 0x18d2047c3ed07d2 0x2461208237065e 0x181a054c6ab0161)) (q (w 0x143d780af89d2 0x60c5e540b18072 0x1e743f2876f0b26 0x3b41e6805b0f5e) (w 0x12fc47c836509d2 0x23402287bb011a 0x353c1c980b10ad6 0xe414084bf0efe))) (q (q (w 0xe600284770cd6 0x1af2022c13911e5 0x1aac076800909d2 0x140888281097e) (w 0x23fc04e40098072 0x15409c8045013e 0x2c4408d875b0ede 0xccc3ed843f1676)) (q (w 0x19ac04883bd01da 0xe40048391057e 0x92c042841e808b 0x46c3ad876f00aa) (w 0x2c0768b3b1622 0x1f6c0478515097a 0xccc00284770cd6 0xe40048391057e)))) (q (q (q (w 0x841594045808a 0x1143f440218cd6 0x8408683bf0f76 0x2419982bf0722) (w 0x42a004c039000a 0xe400482c10152 0x19ac06e4009800a 0x243f440218582)) (q (w 0x36c43b740098f76 0x3b43ac8b110073 0x143358009144e 0x19ec2a08050808b) (w 0x151403382731076 0x1d6459b84b3008a 0x19ac00480470982 0x4c2004c00508ee))) (q (q (w 0x59c0e240458386 0x1e72028c0790b22 0x19e004855d001a 0x140048a0501ad) (w 0x1540dd40858fd2 0x2d8c01c8004811b 0x2f43d781950c96 0x19c04284bf122a)) (q (w 0x19ac00284770012 0x19e4108bca8073 0x12fc3bf89150711 0x2401c808508ee) (w 0x13b454c4009800a 0x15642c3403989ca 0xc0c3ce87bb06ea 0x24335868d0d52)))))) (q (q (q (q (q (w 0x1e7407b8594810b 0x16d40224085810a 0x12cc54c83930692 0x73c26080271972) (w 0x934354868d010a 0x2423b866b00d2 0x1f43d74045800a 0x24059855d0f3a)) (q (w 0x379c0964045808a 0x20ec2b5803904d6 0x151459b84b30a82 0x11dc33584c1004e) (w 0x174402681ba80fb 0x18f4005869b00de 0xeec144814301ce 0x57426385d907ba))) (q (q (w 0x1aa434682c105fe 0x11dc3358069049a 0x14022800900fa 0x240598068808b) (w 0xecc5194045808a 0x63441a81230c62 0x1362c781d10ba6 0x1be002802b0a59)) (q (w 0x16d4348853b0ac9 0x226c0e986a504da 0x19ac4268697009a 0x1432b800908ee) (w 0x159445d83ca809b 0x15542ad853b06ca 0x13412285ab02c2 0x2432b858f00de)))) (q (q (q (w 0xac3998252809b 0x2ae4036852d0136 0x1a0c02687e301a2 0x2432b842f0bd2) (w 0x3b42ca404d800a 0xe443328d8b0606 0x1ebc52a80cd0d1a 0x1a0c3f287bb009a)) (q (w 0xa4c00485e90cd6 0xea026c7db008a 0xcc3b5403b8d52 0x50c01d88a90f4e) (w 0xf8c2318d390b76 0x2c01c838300f2 0x130459b84b317f2 0x11dc335804d039e))) (q (q (w 0xee02280050012 0x152c02a82750239 0x18340f2859d0f16 0x1ebc1a1852d085a) (w 0x162432587db0fc6 0x48c605830b048a 0x2c242bb86390a76 0x172c2c480b3032a)) (q (w 0x114004866b0076 0xa340b18a328077 0xaf4133856b00a6 0xec0cd804d8a72) (w 0x243358005008a 0x163c30285e68077 0x13a433e823b03da 0x11dc1e885d10d36))))) (q (q (q (q (w 0x19ac25f8281008e 0x162405340458d4e 0x21c03a80a280df 0x8ec22e81410bce) (w 0x11419b884d0666 0x1a9c16e840b0502 0x353c3bf8d8d1066 0x11dc03784e90cd6)) (q (w 0x28a022c4bf008e 0x7b40dc838f004a 0x78c47c81410456 0x94433e856b0476) (w 0x174434d84e9008a 0xaac4198d8d07d2 0x353c205806f07a2 0x1a9c02384bf0efe))) (q (q (w 0x11dc33580090076 0x10fc6d54009800a 0x3b401c8594804b 0xe62608a270966) (w 0x11dc33580250f75 0x963f48009000a 0x1423b866b0071 0x1ac6248a668077)) (q (w 0xec01287da808b 0xee2938008804b 0x70c3ce812b0fc9 0xec2608a050012) (w 0xb94374403b800a 0x87c11385dd180a 0x1ebc5098c5d008a 0xda2022c0090f76)))) (q (q (q (w 0xa9408387e50792 0x12143dd80450d52 0xec01285e90012 0x11dc3358039000a) (w 0x222012c7db000a 0x1ac5338a6b17e2 0x943d7879d0012 0x2f445dd40398f76)) (q (w 0x1c1c35a86dd00ba 0x22dc00b83790dfe 0x10d408d802b0156 0x150c3f28a671b56) (w 0x126c040806b06a6 0x1423b84850cd6 0x9401c87bb0012 0xe651780088057))) (q (q (w 0x99c01dc5fb1465 0xe43ce8ae9084a 0x1a0c24d802b0102 0xae0128009000a) (w 0x130459b82730101 0x11dc335849b0056 0x1f6c0128009000a 0x3b45098008804b)) (q (w 0x1eec00280250502 0x260028025008e 0x1fa43b780550115 0x2b843ad8b110236) (w 0x1a43ed8a9101ee 0xfbc28d84f30f3a 0x9600485210a3e 0xfbc00284ed0c0d))))))) (q (q (q (q (q (q (w 0xae00485210a3e 0x984171892304c5 0x1fa452a80b3076e 0x1ebc06682bf15c2) (w 0x9414987db0056 0x146c279866b0d06 0x3c3f240258012 0x237416080b30d52)) (q (w 0x77c4d187e300d2 0x1f6c3ce8ae10fd2 0x146c27980050d06 0x24290851f07de) (w 0x84026400f804a 0x19ac0028025001e 0x8646d8008801f 0x1f6a012c19516f9))) (q (q (w 0x26004851b0042 0x122010c7871392 0x72a010c0210012 0x4842aa402b8ef2) (w 0xe5c1ce81f48073 0x2c1068158808b 0x157c6eb8577076a 0x19cc29f81950ca2)) (q (w 0xafc44840498242 0x29404c8c8280bb 0x19e40f881f3007e 0x119409f894d06c2) (w 0x29945ae403f8d5a 0x73c0058079038a 0x5ec0ff81b080d3 0x19740bf814c80df)))) (q (q (q (w 0x7342ed804e80eb 0x19c40ca8bed0aee 0x33fa027c53f0242 0xcc411b894900a2) (w 0x162c29f8cb717da 0x57a028c671032a 0x15d413782bf02e2 0xe629f803880f3)) (q (w 0x14fc0ca81210aed 0x2060b0877480fb 0x334a042c6ab0851 0x9042d840878bae) (w 0x15a2044c1c50aaa 0x3a467d408b8406 0xa7c01e87b8811f 0x1c0c45589c309b6))) (q (q (w 0x147463f40918dd2 0x2760ec8cd88133 0x26d204fc67100f9 0x472051c0630032) (w 0x192c13e8147011a 0x13c15f8048811b 0x30c50786e88093 0x168c1728225019e)) (q (w 0xc74498887300e2 0x284c63284f6809f 0x29632582590e3e 0x29e50c839f0e1d) (w 0x3fc46e809b0311 0x26e32c825919f6 0x36da054c5a50fb5 0x12fc48d8d4f0a32))))) (q (q (q (q (w 0x12fc10d87e48157 0x13a43b740b188ee 0x2c605880a88167 0x1d6c316824b0119) (w 0x34c3518c17091a 0x1f240ca82bf0092 0x1d743d787e50f3a 0x2d605883c30c96)) (q (w 0x1c205cc04f0f95 0x2c405a80b901a6 0x53c22440718fa6 0x1b646958a61116e) (w 0x2ac06180f50726 0x1ac62e8a670236 0x1f4c337875d090a 0x199c3e440ab8fca))) (q (q (w 0x1c605480710156 0x1ba41fc8c771809 0xa8417840ab81ea 0x47407780f500c6) (w 0x2c632580cb1622 0x47402d80630e6d 0x2c4059405b8c96 0x3704240827680c7)) (q (w 0x2e606580b2816b 0x2f62db809d016a 0x15941e380450239 0x125c21b86230cea) (w 0x1162db86570762 0x1f2401580d300b5 0x16dc32b80630162 0x2d2022c045009e)))) (q (q (q (w 0x11404e80bd0962 0x11603880a90b6e 0x13e2b283df0acd 0x16e37a86fb05e9) (w 0x2d2031c18d0561 0x1143f54071813a 0x192c015873c808b 0x1c62db8070813b)) (q (w 0x11602280090fa5 0x1141e181030fd5 0x2d623687ea8163 0x11205ecd330f71) (w 0x7405480b91806 0x45405e401d8162 0x21cc0ff806c808b 0x7600e87e880db))) (q (q (w 0x198a054c6250915 0x144c05384370bda 0x1e72053c2250a16 0x3c3cf40b1966a) (w 0x1e7a007c00d0f26 0x3a05ec7930012 0x1904079400f8162 0x19340de81b70abe)) (q (w 0x6542c4824d057e 0x324c05486ba8163 0x2a660b821110e6 0x1f9405880af05f5) (w 0x34c05440c7803a 0x2c406387c90f5e 0x195400e85e90c96 0x1f4c00781270fca)))))) (q (q (q (q (q (w 0x2a600487ea801f 0x243e740c78fa6 0x3c06340c98fce 0x1e740ca8570801f) (w 0x1d6a047c7e5011e 0xafc3b7803f1aae 0x25f401fc24d00ba 0x162404787db0d8a)) (q (w 0x176007801d0fca 0x14fc03e87670f39 0x1e745d6802480fb 0x1f942c487eb0136) (w 0x1ebc31c8776804b 0x2ac410c8d4107de 0x943ed8af50d2a 0x1fac33485cb00fa))) (q (q (w 0x19643f2858900ba 0x17a41e1800f0936 0x3174188400f803a 0x53c29888ed00d6) (w 0x2dc6d840258c96 0x34543b787e5003a 0x3c3e987db0042 0x2943ce40218786)) (q (w 0xa4c012405d801e 0x1f6c01087e300ba 0x6a45334021801e 0x325c3d7840b027a) (w 0x1763e9801d015e 0x1ac02e8c570f91 0x86063800f0042 0x3e44a084211501)))) (q (q (q (w 0x7424d86830bd2 0x1e143ce405d8042 0x193c3f1407d8786 0x31745098025008a) (w 0x7403e829314ce 0x1fac3f28093001e 0x1e92007c02100ba 0x1e72010c7b10012)) (q (w 0x7459a8025807e 0xfe06387af024e 0x2ed202ec25918a5 0xfa03ec2e504b6) (w 0x1ee2036c00f00da 0x1b0426d839d01a2 0x195c37686e90e0a 0x26e0ff8546811f))) (q (q (w 0x34c49882e5011e 0x24c2052c0c3019e 0xfc03680a505d6 0x1eba01fc0c7001e) (w 0x2d2012c7db004a 0x17a452a80251a4e 0x240c2f484a9047a 0x106404583ce804b)) (q (w 0x2554482862908e2 0x2f041cc86570ffe 0x74012803e80db 0x18ac5144025801e) (w 0x195c325873d176a 0x22e5338024807f 0x1cec367847506ed 0x192c1ce80030646))))) (q (q (q (q (w 0xe33b825b0cae 0x3d439d8d2b0975 0xc53088b707e2 0x34c32b811b011e) (w 0x1ac03780c3019e 0x1a2409986868007 0x1c1c31387b90ac6 0x28f40ec8d2b04f2)) (q (w 0x187c6218bbb035e 0x195c32580030292 0x31c03580cf01a6 0xe012800f0116) (w 0xfc4283828507cd 0xe6453083ff1a62 0x1bc07c806c80df 0x3c01280030bd2))) (q (q (w 0x9bc3664003803a 0x22f2007c673021a 0x1e5a00ac49d002a 0x1e3c3cc87931002) (w 0x1d5c4008754803b 0x72a012c74d0ea2 0x1ba436b8015060e 0x1f8c04f87e4802b)) (q (w 0x144024406d803a 0x1e7415f87e30fca 0x5600a86830bd2 0x16d4024c3230d9d) (w 0x195400a8b3500da 0x1e7427c87e2802b 0x2cd403685e11256 0x1a0c2f4801503f2)))) (q (q (q (w 0x2ecc28e8620802b 0x96c174827a80a3 0x3d408b406d8c96 0x9dc0aa873700df) (w 0x116a045c64b0396 0x2965dc8d910ef6 0x110c2e4862b1771 0x2d6065806d0dd2)) (q (w 0x65449e82410119 0x45c076879d057e 0x22e05a808b04b6 0x301409a80310235) (w 0x1ba405a811f0063 0x33c37686c10da2 0x142c345408d8186 0x23632a808d0cea))) (q (q (w 0xac4401858b0f75 0x1e7415f81950ce2 0x22c2da808d0616 0xc00a8b350fca) (w 0x281405687c0811b 0x1cec27987bb0b16 0x1f9404580d3011a 0x5459a86550b6a)) (q (w 0x22e4e287d30006 0x189c3448a7b0d0d 0x192c05a802b04f6 0xf643e4408d8caa) (w 0x22c04680d30f76 0xc00a89c50fa6 0x167c54d85ee8117 0x11e402d408d8c96)))))))) (q (q (q (q (q (q (q (w 0x192c13d8bb90a26 0x28143f2405b802a 0x16c06987bb0f92 0x19d41fa84f3011a) (w 0xcac3e986270c46 0x22c0e485bf1aca 0x560018655002a 0x31a006c00d0179)) (q (w 0x220a00ac7af002a 0x1c8a02dc3170132 0x1f5c2c584dd1706 0x7404f87cd0f6e) (w 0xc740528c048117 0x45c08e80550116 0x16f42da807d0fca 0x27c03d87b6811b))) (q (q (w 0x7600e808b004a 0x3014344801110bd 0x192c08b811d063a 0x1ba402d808d0caa) (w 0x142008c9c500fa 0x15c0414025862e 0x142c08f40518466 0x1ba442880318062)) (q (w 0x24c418e82e504ea 0x1b443608051003a 0x1f943258ce50d96 0x9432a8033138a) (w 0x7600880cf0186 0x319c18e803107e9 0x1b4436086550b6a 0x16d463386ed0dd2)))) (q (q (q (w 0x4406780c3003a 0x4606386550066 0x4400ec2251399 0x1e3a008c003002a) (w 0x1e5200ac7a10162 0x2db2012c7a70162 0x1ebc1cd824d192e 0x94261804708be)) (q (w 0x1f942c48015075e 0x1fa44e287d3166a 0x3200ac0110006 0x3243e980210162) (w 0x3600887e9002a 0xb9402d87130689 0xa9a00ac3170686 0x11c3ea819500e6))) (q (q (w 0x16243dd87db0f3a 0x543e980258fd2 0x4400189c50fca 0x882006c0c7001a) (w 0x218c3ce82bf1282 0x1f9434186590f5e 0x32008cb910936 0x20467a40138026)) (q (w 0x1e4685853f19aa 0x1e740668195057e 0x162c64f87af0026 0x1f943dd80110fd6) (w 0x4e00680030936 0x30c5d88313154d 0x33ec07f8813019e 0x14fc58b8db0802b))))) (q (q (q (q (w 0x303c6d840318b16 0x21c6d74051832a 0x65456887db09ce 0xcc3b780150f3a) (w 0x162c00887eb0026 0x126c3f287bb193e 0x15ea006c003001a 0x2cd406340138cf2)) (q (w 0x141401240158936 0x16d400984410f5e 0x15e43f186410a76 0x1e740ca84f90ca2) (w 0x31c2c583af002a 0x126c3f2866f0f76 0x340ea80030c96 0x30c5538bb08027))) (q (q (w 0x71c67d80ff019e 0x33540e940258fa6 0x162c15f80790c06 0xeac6034057832a) (w 0x1443f187e902a6 0x15c3d786070062 0x443f580250f3a 0x1f943dd87d3193e)) (q (w 0x192c00681d50026 0x1bc15d400d8006 0x33c4636401193ce 0x18402c8c4a8027) (w 0x8a40d981ad0a62 0x960a481c70c96 0x221c3ad842d16d5 0x3b451987db1166)))) (q (q (q (w 0xebc53780470982 0x543ce849b018e 0x8e00480228063 0x359402a80ab0231) (w 0xd94313825b07b6 0x1f8c0a785cd17f6 0x24745c185e906ba 0x1f6c26184dd005a)) (q (w 0x19541d780090046 0x34c00a879d018e 0x1f9424d80310f92 0x1ebc00680030f76) (w 0x16d454686868047 0x1f6c39087e31002 0x9dc016862703c2 0x8c0a4802504fa))) (q (q (w 0x31c32a80090f5e 0x34c00a879d0c96 0x1f9424d80310f92 0x4400680030f76) (w 0x31c01887c901a6 0xc24d87bb0fca 0x2e643e94015801a 0x1e0c3b74023802a)) (q (w 0x16f438f8bea804b 0x2f942fa8473101e 0x192c647894101f2 0x1e7401686830cb2) (w 0x8c3ed800d166a 0x1ebc00180150fa6 0x327c01187db0172 0x543e98b91002a)))))) (q (q (q (q (q (w 0x8e00a84ca801b 0x1aac214813d0049 0x1ebc01187db004b 0x1f4c64f80030f76) (w 0x3600687eb002a 0x1dbc01184e90fb5 0x5464f800d0066 0xbac172805c801b)) (q (w 0x17200ac2591586 0xd0c43d81d7061a 0x192c00f8015068e 0x260200ac2591586) (w 0x7e0698037006a 0x170c0bd832b1abd 0x186c11a40238cae 0x47402f831d10e6))) (q (q (w 0x2dfc2e083a28063 0x1b1c0184033809e 0x1f437286f30002 0x28a46ca85688003) (w 0x18ac12e86c1006e 0x1afc36980011976 0x195c325807d0dda 0x46e088728003)) (q (w 0x1bb438680328003 0x1f413286e50dbe 0x400f853d0cae 0x606980150136) (w 0x1ef43ee80470f95 0x1e0c3e940158012 0x2cc3ed87bb008e 0x1c404e401f8fb6)))) (q (q (q (w 0x1f22018c5b70cae 0x7e4e28003003e 0x19cc016856f0915 0x192c3d78b350f3a) (w 0x121464f84c301a6 0x24c00087db0f76 0x34c0368c6c8003 0x16401f81188067)) (q (w 0x1c401980310056 0x195c3d7802d0b6e 0x4403a879d01a6 0x7c06980010046) (w 0xc00689c50fb6 0x456880c68003 0x1401287ae801b 0x343ed80af0fb6))) (q (q (w 0x1fac00280030f76 0x1f2a000c001018e 0xb43c74003800a 0x93442d400d8f42) (w 0xd7423f8d588023 0x7e261866f0926 0x8e42b849f09bd 0x9656889c5018d)) (q (w 0xae18b865505dd 0x273c53380c1011d 0x1f9402681ff05ce 0xc74439893108f6) (w 0xac3ce80290ce6 0x13a4023876f0f76 0xcf424287d3018e 0xae00080250fb6))))) (q (q (q (q (w 0x13142c18ba90bd5 0xc6000853f0702 0xd0c08b819315b1 0x82c17180bf0ad6) (w 0x1cb43ce82bd0b0a 0x5c02240338002 0x34c453383990236 0x252c1ed401780d6)) (q (w 0x46c05f80551652 0x13145c180f9022e 0x5c3dd838109c2 0x1e7401487e50066) (w 0x1f6c01586590e5a 0x42428543004a 0x15ac39f800a802f 0xcec0de81c50086))) (q (q (w 0xb040b2858f049a 0x16dc2ff402b8002 0x31c01ac6550067 0x5c3d7802b0fd2) (w 0x17644ab800a806f 0x18542028b510112 0x14fc09080390bbe 0x416081650cde)) (q (w 0x19cc20b85848073 0xe43f280370f3a 0x1f4c00b87af0056 0x9c517402b8002) (w 0x28c04840378056 0x6443ed8a490452 0x12d426084bf0f76 0xa542798393064e)))) (q (q (q (w 0x2f8c20e80ed01e2 0x16dc26b8d250772 0x1fa432a84850aba 0x124c0728dc88073) (w 0x28bc0008047173e 0x150c01b80390fca 0xac3e98009018e 0x17f4212803a8057)) (q (w 0xac3ce867304ce 0x400b87af0fa6 0xb6c20d80da8057 0x1e7437880270f76) (w 0x1ebc24d801b084a 0x9e000802b002e 0x1f942c180310955 0x6c212879d0212))) (q (q (w 0x1ebc24d86f1004e 0xc6000802b002e 0xc2c35086ab031d 0x2f4c14c85b509e6) (w 0x1e7407f817f0296 0x126c378801b084a 0xde00087eb0f5e 0x1f9429f858302b5)) (q (w 0x9c1c08031006e 0x3fc025802b002e 0x1bc400d84250f3a 0x5c3d7802b0936) (w 0x8dc10a40178002 0x2f74266856d0376 0xbca013c001166e 0xae14c829d02f2))))))) (q (q (q (q (q (q (w 0x412018c3e50389 0xaa01bc485062a 0xd5a015c6f518c2 0x1faa01cc0010d56) (w 0xfe00b803b800a 0xa22021c79d1332 0x414640458002 0x13600081688097)) (q (w 0x1092028c0010515 0x417f40558002 0x166000829080af 0x39a02dc00101bd) (w 0x4133405d8002 0x186000828680bf 0x852036c001094d 0x4268406f8002))) (q (q (w 0x1ce00084d480e3 0xd5203ac00109e1 0x40f140798002 0x1f600084fa80f7) (w 0x27ba040c0010a2d 0x406c40838002 0x2260008a62810f 0x1002045c0010a55)) (q (w 0x429a408d8002 0x2460008560811f 0x176204cc00108a5 0x40a2409b8002) (w 0x14e0008052813b 0xa204fc0011595 0x421c40298002 0x29600080ba8147)))) (q (q (q (w 0x1da00dc0010035 0x42b540778002 0x2be00084608157 0xfaa058c0010c39) (w 0x40b240b38002 0x2de00082c0816b 0x58a05cc0010bf9 0x415e40bb8002)) (q (w 0x326000815c8187 0x1bc2065c0010a9d 0x42c240cd8002 0x34e000820a819f) (w 0x14e206ac0010e01 0x420b40d78002 0x10e02187da8003 0x1ebc05b824d0061))) (q (q (w 0xc6396858f016a 0x5f40bc851314b5 0x20343d98be913c2 0x373407b83290d6e) (w 0x126c3e480c7016b 0x5c0028bd50062 0x36600b8c9e8063 0xc63ce87e90062)) (q (w 0x5f420c825f00c9 0x17fc28587b313c2 0xca435b880d138e 0xc2032c66101ee) (w 0x1ada01ac7e5006a 0x19bc33085ff0942 0xd601a853f0242 0x36e01a8dcd0fc9))))) (q (q (q (q (w 0x5c3e480650069 0x1a0c06d801f0f76 0x36401885e90086 0xc04980c7003f) (w 0x7e3ce8017003e 0xe1a018c0170f91 0xb8c02f811701da 0x30c06980bf019e)) (q (w 0x327c00f8673003e 0x43d74035802e 0xd601a801f019e 0x5c01a8673193d) (w 0x49c0634035803e 0x252032c49b0087 0xb9c3b784eb1412 0x2ccc10e80130eb6))) (q (q (w 0xc74439893108f6 0x16340188035003e 0x158c60688b6812b 0x9fc04885c10a16) (w 0x1b0400986db18ce 0x150c18e80f508f6 0x2ffc035811b1476 0x299c06286830052)) (q (w 0x1eec0188035003e 0x7c01487e5012a 0xc605480650fd2 0x2a401889d70069) (w 0x237c03a403181b2 0x1f4076810f0016 0x154059800f0ce6 0x5c3d187bf013a)))) (q (q (q (w 0x3e018801f00be 0x1dba032c0310f5d 0x354076808f13b6 0x17c03280550172) (w 0x5c64f801f0ce6 0x133c03b400f801e 0x1e8c3a380551726 0x7c01480170f8a)) (q (w 0x3c04980350062 0x133c3ff802c806b 0xa4092851101f2 0x5c24d801f00aa) (w 0x3c24d80350ee2 0x3e01f8031002e 0x5e04d808d0015 0x7e02e80bb0095))) (q (q (w 0x2c02d810d00a5 0x17c06180d7003e 0x142c38e40298ce6 0x238420a8c6f07e6) (w 0x20c4c2836f0e52 0x24c407a8d350112 0x191c08d8cf114ce 0xc632a806b18be)) (q (w 0x195413f8a1b0105 0x11ec009403583b2 0xfe13f8013863a 0x69c38783a31301) (w 0x3442a68a070d86 0x17141b886c90a7a 0x142c39a87150092 0x279c50880130a26)))))) (q (q (q (q (q (w 0x192432a89d710e6 0x4e01f8cf11476 0x2dc12080c90375 0x2c05d8058807f) (w 0x35c00080168093 0x16605b805f0ce6 0x2d2024c09b0091 0x97c6e5405b8caa)) (q (w 0x32542de850b0c56 0x271c3d982171016 0x3dc19485ff101a 0x1f8a02ec6550c92) (w 0x73c0084065801e 0x11c3e4401188be 0x1c9203bc12700eb 0x24746eb83410726))) (q (q (w 0x35c034800708fe 0x30b4261879d0186 0x1e03b8013024e 0xa43e486a300f1) (w 0xb8c19e879d0186 0x1c00780651262 0xc2034c0650e5a 0x1c03287bb0026)) (q (w 0x1e03480650e5a 0x16c2da8011025d 0x1f2432a81270bfe 0x27a008c127008e) (w 0x1b0447c86db06ca 0x278431580bf00d6 0xb844e58d710236 0x12fc32a80f70652)))) (q (q (q (w 0x1f2432388dd024e 0xb8431688a48027 0x4403287bb0026 0x4e03a87ba8023) (w 0x1e72018c0290f19 0x262018c03100b2 0x1ebc3ce80550ce6 0x299c08d80bf01da)) (q (w 0x1f24009803100d6 0x4400381270d06 0xf0c016879c8063 0x1c00887af024e) (w 0x154448876e805b 0xb40068af10f3a 0x4400381270f5e 0x1fa43e9803100ca))) (q (q (w 0x2c0308026800f 0x2a3c31b801f150e 0x36007808108ee 0x1eba008cb91000d) (w 0x9e24d801b8036 0x9c3d780550d89 0x1e0088007005b 0x373c633801d009d)) (q (w 0x32a008c5b70a7a 0x162c153401d86d6 0x19540084031832a 0x29c01a4011800e) (w 0x279c00e8373022e 0x1a8c07688731262 0x65401882b50f76 0x1f8c3e480110fca))))) (q (q (q (q (w 0x30c06b80290f86 0x19cc02f8007067a 0x275c00786550526 0x1e4a00ec07f000e) (w 0x142014c01d0e5a 0x3b41a182e311be 0x6545b982b50616 0x1f3400887cf0ce2)) (q (w 0x30c02f8293003a 0x1c4eb800f0052 0x1e740198006803b 0xc600e87ae8053) (w 0x12fc00680ab0091 0x2b2006c0b7008e 0x343e486a30b16 0x152400c8621005e))) (q (q (w 0x13cc2858bdf189e 0x16fc2de862b04be 0x1adc40689e10b6a 0x1c19485ff05c2) (w 0x49c3f280650c8e 0xa43e98031001e 0xfa006c6550f3a 0x1ebc00080a300e6)) (q (w 0x30c33980a51466 0x6638b80068003 0x40bb81950fca 0x743e98065001a) (w 0x1f4c51580128003 0x194003800100ba 0x1f22000c79d024e 0x13400b876f13b6)))) (q (q (q (w 0x3b40878a3300ae 0xc405780550146 0x19cc02f801902ee 0x3603287d30002) (w 0xebc48e808d0339 0x4e02f81270986 0x1f2400980b10f75 0xbe4079806f002e)) (q (w 0x343d780550fca 0x1f4c000805f00ca 0xc5c0114001803a 0x1c2db80011b06) (w 0x33407f84d6801b 0x126c003800d0f5e 0x313c634400d8002 0x44218839518ce))) (q (q (w 0x16dc032865f1572 0x46000800d000e 0x9c009c0550f5d 0x4006879d0022) (w 0x1c2de86e0801b 0xf0c0a840118002 0xf42df862b04be 0xa6414e8011034a)) (q (w 0x278459f8c3117d2 0x33400687e50bd2 0x191c0038d050f5e 0x126c12a80ff00ca) (w 0x4600780010cbe 0x1294251862902a1 0x20c4342817d0636 0x3fc68280070b7a))))))))) (q (q (q (q (q (w 0x5e19080010cbe 0x152450a862b0699 0x8a4286802b07e2 0x1c2f888290bde) (w 0x66000865f1a0a 0x5c04b83c30349 0x343f285e90d0a 0x95407f87af019a)) (q (w 0x126c0328647000e 0x3c008832b0002 0x642868c4e801b 0xcac190800d1052) (w 0x33407f8d050022 0x191c32f82550f5e 0x1c000849b00ca 0x30c5c88026801b))) (q (q (w 0x36000800d0f3a 0x1e00689d7000d 0x6003802d0001 0x1e000872d0179) (w 0x23c2006c72d0f3d 0x31a005c00b00f6 0x64c05540118002 0x30c02f82b500a6)) (q (w 0x5e00087eb0cda 0xc3c0278c4714a5 0xd0c1a381db07ee 0x51c1718a3f0a9a) (w 0x2fc5f3804b00a2 0x4400b80ed022e 0x19429e86471572 0x30c19e86570526)))) (q (q (q (w 0x18a00bc07f00be 0x19b4061805f0672 0x19b4055800a8033 0x400b803a8017) (w 0x324104806c802f 0xad41588041109a 0x7c045800b0326 0x6433680c300be)) (q (w 0x36000800c8017 0x128a00cc0370009 0x1da42798bd305a2 0x3200ec0ff0b12) (w 0x1f8200cc0070032 0x27c3ef8067003a 0x206c3a983a5078a 0x1c2414f862b0c5a))) (q (q (w 0x27fc35c86210db6 0x2adc6b880c118fa 0x3fc00c81170236 0x268c0048693002e) (w 0x1e74007800d000e 0x1f9c0058004800f 0x2e00780010a82 0x2aa006c0010fd5)) (q (w 0x11402582090082 0x34002884d0192 0x2c0ca80fd16e6 0x30c02f8017067a) (w 0x3343d78001000e 0x21a002c00d0012 0x13fc6018d7108e6 0x1e0028c9901f2))))) (q (q (q (w 0x1662005c0250fb5 0x3044ff81f7141a 0x32643b789f51806 0x13a4008800f800a) (w 0x3c09480068023 0x4402186590fb6 0x12003c0010006 0x214050400f9166)) (q (w 0x3fc007875b027e 0x31c3d787eb0f3a 0x140058003000e 0x4c00d40038002) (w 0x2c0018525002a 0x1d42007c001000e 0x2401c80ed1676 0x8402a800d00e2))) (q (w 0x2c0078003000e 0x1ac08d80f90002 0x31a001c005001e 0x180010126) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h16 h28 h33 h44 h52 h53 h60 h62 h64 h76 h110 h122 h126 h188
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2744146 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1140 21),(R u101 Z1935 101),Z2896⟩,⟨(R Z270 u5 5),Z1325,(R u121 Z2109 121),(R (R Z3155 u117 117) u126 126)⟩,⟨(R u15 Z524 15),Z1538,Z2390,Z3633⟩,⟨Z946,Z1752,Z2674,(R (R Z4032 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z65 65),Z1189,(R u101 Z1995 101),(R u57 Z2922 57)⟩,⟨Z401,(R (R Z1366 u28 28) u155 155),(R (R Z2191 u44 44) u171 171),Z3261⟩,⟨Z650,Z1566,Z2425,Z3694⟩,⟨(R Z985 u81 81),Z1785,Z2766,Z4067⟩⟩,⟨⟨(R u65 Z116 65),Z1219,Z2029,(R u121 Z2943 121)⟩,⟨(R u12 Z460 12),Z1431,Z2251,Z3325⟩,⟨(R (R Z824 u76 76) u79 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3868⟩,⟨Z1039,(R Z1817 u97 97),Z2823,Z4115⟩⟩,⟨⟨(R u12 Z155 12),(R u57 Z1251 57),Z2055,(R u57 Z3012 57)⟩,⟨Z502,Z1496,(R u110 Z2356 110),Z3501⟩,⟨Z922,Z1657,Z2610,Z3945⟩,⟨(R u21 Z1085 21),Z1869,(R Z2854 u117 117),Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1157 85),(R u110 (R u101 Z1939 101) 110),Z2906⟩,⟨Z287,(R Z1336 u122 122),(R (R (R Z2138 u44 44) u46 46) u170 170),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u15 Z531 15),(R Z1551 u126 126),(R u15 Z2395 15),Z3644⟩,⟨(R Z959 u17 17),Z1757,Z2680,(R (R Z4048 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z70 65),Z1195,(R u101 Z2000 101),(R u57 Z2926 57)⟩,⟨Z405,Z1375,(R (R Z2195 u44 44) u171 171),Z3299⟩,⟨Z671,(R u15 Z1572 15),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64) u176 176),Z3810⟩,⟨Z992,Z1796,Z2791,Z4071⟩⟩,⟨⟨(R u65 Z126 65),Z1223,Z2035,(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u12 Z470 12),(R u21 Z1449 21),(R (R Z2275 u76 76) u124 124),Z3375⟩,⟨Z894,Z1634,(R (R Z2562 u52 52) u178 178),Z3902⟩,⟨(R u21 Z1050 21),Z1831,(R Z2832 u53 53),(R (R Z4122 u62 62) u126 126)⟩⟩,⟨⟨Z160,(R u121 Z1268 121),Z2064,(R u121 Z3036 121)⟩,⟨(R Z506 u76 76),Z1506,(R u110 Z2368 110),Z3521⟩,⟨Z926,Z1724,(R (R Z2618 u52 52) u179 179),Z3951⟩,⟨(R u85 Z1106 85),(R u101 Z1889 101),Z2859,(R (R Z4163 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1167 85),(R u37 Z1961 37),Z2910⟩,⟨(R u15 Z305 15),(R Z1340 u122 122),(R u110 Z2144 110),Z3239⟩,⟨(R (R Z559 u76 76) u79 79),Z1557,(R u15 Z2401 15),Z3661⟩,⟨Z969,(R Z1763 u97 97),Z2689,Z4054⟩⟩,⟨⟨(R u1 Z89 1),Z1201,Z2017,(R u121 Z2935 121)⟩,⟨(R u65 Z440 65),Z1389,Z2214,(R (R Z3313 u124 124) u126 126)⟩,⟨(R u15 Z737 15),Z1584,(R u110 Z2472 110),Z3818⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1800,(R (R Z2803 u117 117) u126 126),Z4078⟩⟩,⟨⟨(R u65 Z130 65),Z1228,Z2046,(R u57 Z2956 57)⟩,⟨(R u12 Z474 12),(R u21 Z1458 21),(R u37 Z2291 37),Z3447⟩,⟨Z899,Z1640,Z2583,Z3908⟩,⟨(R u85 Z1066 85),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2840,Z4129⟩⟩,⟨⟨Z174,(R u121 Z1280 121),(R u57 Z2076 57),(R u121 Z3040 121)⟩,⟨(R u12 Z515 12),Z1517,(R (R u110 Z2380 110) u126 126),Z3545⟩,⟨(R Z930 u81 81),Z1729,Z2630,Z3960⟩,⟨(R u85 Z1110 85),(R u37 Z1906 37),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1171 85),(R u37 Z1972 37),(R u57 Z2918 57)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1362 u28 28) u155 155),(R Z2167 u122 122),Z3257⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u15 Z1561 15),Z2413,Z3670⟩,⟨Z979,Z1773,(R Z2698 u124 124),Z4058⟩⟩,⟨⟨(R u1 Z102 1),Z1214,Z2025,(R u121 Z2939 121)⟩,⟨(R u65 Z447 65),Z1393,Z2220,Z3319⟩,⟨Z817,Z1597,Z2486,Z3824⟩,⟨Z1035,Z1811,Z2812,Z4110⟩⟩,⟨⟨(R u12 Z149 12),(R u57 Z1239 57),Z2051,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z484,(R u85 Z1482 85),(R u110 (R u101 Z2311 101) 110),Z3493⟩,⟨(R Z906 u17 17),Z1653,(R Z2592 u122 122),Z3914⟩,⟨(R u21 Z1078 21),Z1865,Z2850,Z4134⟩⟩,⟨⟨Z183,(R (R Z1310 u28 28) u154 154),(R u121 Z2096 121),(R (R Z3129 u53 53) u62 62)⟩,⟨(R u15 (R u12 Z519 12) 15),Z1527,(R u15 Z2386 15),Z3602⟩,⟨Z941,(R Z1737 u33 33),Z2643,Z4024⟩,⟨Z1129,(R u37 Z1912 37),Z2888,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1142 21),(R u110 (R u101 Z1936 101) 110),Z2901⟩,⟨(R Z272 u5 5),Z1326,(R Z2112 u97 97),Z3211⟩,⟨(R u15 Z525 15),Z1540,(R u15 Z2391 15),Z3635⟩,⟨Z954,Z1753,Z2676,Z4034⟩⟩,⟨⟨(R u65 Z67 65),Z1190,(R u101 Z1996 101),(R u57 Z2923 57)⟩,⟨Z402,Z1370,(R (R Z2192 u44 44) u171 171),Z3262⟩,⟨(R (R Z666 u69 69) u79 79),(R u15 Z1569 15),(R Z2430 u79 79),Z3696⟩,⟨(R Z988 u81 81),(R Z1787 u33 33),Z2769,Z4068⟩⟩,⟨⟨(R u65 Z117 65),Z1220,Z2030,(R u121 Z2944 121)⟩,⟨(R u12 Z462 12),(R (R Z1443 u76 76) u124 124),Z2254,Z3327⟩,⟨(R (R Z825 u76 76) u79 79),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2541,Z3872⟩,⟨Z1040,Z1818,Z2824,Z4116⟩⟩,⟨⟨(R u12 Z156 12),(R u57 Z1254 57),Z2056,(R u57 Z3013 57)⟩,⟨Z503,Z1500,(R u110 Z2359 110),Z3505⟩,⟨Z923,Z1658,Z2613,Z3946⟩,⟨(R Z1102 u150 150),Z1870,(R Z2855 u117 117),(R (R Z4146 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1158 85),(R u101 Z1941 101),Z2907⟩,⟨Z288,(R Z1337 u122 122),(R (R (R Z2140 u44 44) u46 46) u170 170),(R (R Z3234 u64 64) u191 191)⟩,⟨Z532,Z1553,(R u15 Z2398 15),Z3645⟩,⟨(R Z962 u17 17),Z1758,Z2683,Z4049⟩⟩,⟨⟨(R u65 Z71 65),Z1197,Z2009,(R u57 Z2927 57)⟩,⟨(R u1 Z408 1),Z1381,Z2203,Z3300⟩,⟨(R (R (R Z693 u16 16) u46 46) u142 142),(R u15 Z1573 15),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3814⟩,⟨Z995,Z1797,Z2792,Z4072⟩⟩,⟨⟨(R u65 Z127 65),Z1225,Z2042,(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u12 Z471 12),(R u21 Z1452 21),Z2276,Z3378⟩,⟨Z896,Z1635,(R (R Z2563 u52 52) u178 178),Z3903⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2837,Z4123⟩⟩,⟨⟨(R u12 Z161 12),(R u121 Z1271 121),(R u57 Z2067 57),(R u121 Z3037 121)⟩,⟨(R Z507 u76 76),Z1511,(R u110 Z2370 110),Z3522⟩,⟨Z927,Z1726,(R (R Z2619 u52 52) u179 179),Z3952⟩,⟨(R u85 Z1107 85),(R u101 Z1891 101),Z2862,(R (R Z4167 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1168 85),(R u37 Z1962 37),Z2911⟩,⟨(R Z323 u5 5),Z1341,(R u110 Z2148 110),Z3242⟩,⟨(R (R Z560 u76 76) u79 79),Z1558,(R u15 Z2402 15),Z3663⟩,⟨Z970,Z1765,Z2692,Z4055⟩⟩,⟨⟨(R u1 Z90 1),Z1202,Z2019,(R u121 Z2936 121)⟩,⟨(R u65 Z441 65),Z1390,Z2217,(R (R Z3316 u124 124) u126 126)⟩,⟨(R u15 Z743 15),Z1586,(R u110 Z2473 110),Z3820⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1801,(R (R Z2804 u117 117) u126 126),Z4103⟩⟩,⟨⟨Z139,Z1230,Z2048,Z2999⟩,⟨(R u12 Z475 12),(R u21 Z1462 21),(R u110 (R u101 Z2304 101) 110),Z3488⟩,⟨Z901,Z1642,(R Z2588 u122 122),Z3909⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1847,Z2841,(R (R Z4131 u62 62) u126 126)⟩⟩,⟨⟨Z177,Z1288,(R u57 Z2080 57),(R u121 Z3041 121)⟩,⟨(R u12 Z516 12),(R Z1523 u62 62),Z2382,Z3546⟩,⟨(R Z932 u81 81),Z1732,Z2639,Z4019⟩,⟨(R u85 Z1111 85),(R u37 Z1908 37),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1180,(R u101 Z1985 101),(R u57 Z2919 57)⟩,⟨(R (R Z374 u16 16) u136 136),(R (R Z1363 u28 28) u155 155),Z2170,Z3258⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1562,Z2414,Z3689⟩,⟨Z980,Z1774,(R Z2699 u124 124),Z4061⟩⟩,⟨⟨(R u1 Z103 1),Z1215,Z2026,(R u121 Z2940 121)⟩,⟨(R u65 Z450 65),Z1421,Z2221,Z3321⟩,⟨Z818,(R Z1603 u79 79),Z2488,Z3825⟩,⟨Z1036,(R Z1813 u97 97),Z2813,(R (R Z4112 u62 62) u126 126)⟩⟩,⟨⟨(R u12 Z150 12),(R u57 Z1242 57),Z2052,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z491,(R u85 Z1488 85),(R u101 Z2316 101),Z3495⟩,⟨(R Z908 u17 17),Z1654,(R Z2593 u122 122),(R (R Z3916 u62 62) u126 126)⟩,⟨(R u21 Z1080 21),Z1866,Z2851,(R (R Z4139 u62 62) u126 126)⟩⟩,⟨⟨Z186,(R (R Z1311 u28 28) u154 154),(R u121 Z2100 121),(R u121 Z3143 121)⟩,⟨(R u12 Z520 12),Z1529,Z2387,Z3603⟩,⟨Z943,Z1749,Z2644,Z4025⟩,⟨(R u21 Z1130 21),(R u101 Z1932 101),Z2890,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1144 21),(R u101 Z1937 101),Z2902⟩,⟨Z284,Z1328,Z2117,Z3231⟩,⟨Z528,Z1543,(R u15 Z2392 15),Z3639⟩,⟨Z956,Z1754,Z2677,Z4035⟩⟩,⟨⟨(R u65 Z68 65),Z1191,(R u101 Z1997 101),(R u57 Z2924 57)⟩,⟨Z403,Z1372,(R (R Z2193 u44 44) u171 171),Z3263⟩,⟨(R (R Z668 u69 69) u79 79),(R u15 Z1570 15),Z2435,Z3703⟩,⟨Z989,(R Z1788 u33 33),(R (R Z2777 u53 53) u62 62),Z4069⟩⟩,⟨⟨(R u65 Z118 65),Z1221,Z2031,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u12 Z463 12),(R (R Z1445 u76 76) u124 124),Z2260,Z3328⟩,⟨(R (R Z826 u76 76) u79 79),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2551,Z3896⟩,⟨Z1041,Z1822,(R Z2829 u53 53),Z4117⟩⟩,⟨⟨(R u12 Z158 12),(R Z1256 u17 17),Z2057,(R u57 Z3014 57)⟩,⟨Z504,Z1501,(R u110 Z2362 110),Z3517⟩,⟨Z924,Z1712,(R (R Z2615 u52 52) u179 179),Z3949⟩,⟨(R u85 Z1103 85),(R u37 Z1873 37),(R Z2856 u117 117),(R (R Z4152 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1159 85),(R u37 Z1959 37),Z2908⟩,⟨Z292,(R Z1338 u122 122),(R (R Z2141 u44 44) u170 170),(R (R Z3235 u64 64) u191 191)⟩,⟨Z554,Z1554,Z2399,Z3649⟩,⟨Z967,(R Z1760 u97 97),Z2685,Z4050⟩⟩,⟨⟨Z87,Z1199,Z2011,(R u57 Z2928 57)⟩,⟨(R u1 Z415 1),Z1384,Z2205,Z3310⟩,⟨(R (R (R Z695 u16 16) u46 46) u142 142),Z1580,(R (R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64) u176 176),Z3816⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1798,Z2795,Z4075⟩⟩,⟨⟨(R u65 Z128 65),Z1226,Z2043,(R u57 Z2954 57)⟩,⟨(R u12 Z472 12),(R u21 Z1455 21),(R u37 Z2287 37),Z3385⟩,⟨Z897,Z1637,(R (R Z2565 u52 52) u178 178),Z3906⟩,⟨(R u85 Z1060 85),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2838,Z4125⟩⟩,⟨⟨Z164,(R u121 Z1274 121),(R u57 Z2070 57),(R u121 Z3038 121)⟩,⟨Z512,Z1512,(R u110 Z2373 110),Z3524⟩,⟨Z928,Z1727,Z2626,Z3954⟩,⟨(R u85 Z1108 85),(R u101 Z1895 101),Z2869,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1169 85),(R u37 Z1969 37),(R u57 Z2916 57)⟩,⟨Z336,Z1353,Z2152,Z3251⟩,⟨(R u12 Z567 12),(R u15 Z1559 15),Z2409,Z3665⟩,⟨Z971,Z1770,(R Z2695 u124 124),Z4056⟩⟩,⟨⟨(R u1 Z91 1),Z1205,Z2022,(R u121 Z2937 121)⟩,⟨(R u65 Z443 65),Z1391,Z2218,Z3317⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),Z1588,(R u110 Z2474 110),Z3821⟩,⟨Z1020,Z1808,Z2806,Z4104⟩⟩,⟨⟨Z141,Z1231,Z2049,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z478,(R u85 Z1475 85),(R u110 (R u101 Z2307 101) 110),Z3489⟩,⟨Z903,Z1646,(R Z2589 u122 122),Z3910⟩,⟨Z1076,Z1854,Z2842,Z4132⟩⟩,⟨⟨Z179,Z1305,(R Z2086 u33 33),(R u57 Z3117 57)⟩,⟨(R u15 (R u12 Z517 12) 15),(R Z1524 u62 62),Z2383,Z3560⟩,⟨(R Z934 u81 81),(R Z1734 u33 33),Z2641,Z4022⟩,⟨(R u85 Z1112 85),(R u37 Z1909 37),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1182,(R u101 Z1987 101),(R u57 Z2920 57)⟩,⟨(R (R Z378 u16 16) u136 136),(R (R Z1364 u28 28) u155 155),Z2181,Z3259⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u15 Z1563 15),Z2416,Z3690⟩,⟨Z982,Z1775,Z2753,(R (R Z4063 u62 62) u126 126)⟩⟩,⟨⟨(R u1 Z104 1),Z1216,Z2027,(R u121 Z2941 121)⟩,⟨Z455,Z1422,Z2222,Z3322⟩,⟨Z819,Z1606,(R u57 Z2490 57),Z3854⟩,⟨Z1037,(R Z1814 u97 97),Z2814,Z4113⟩⟩,⟨⟨Z151,(R u57 Z1245 57),Z2053,(R u57 Z3010 57)⟩,⟨Z492,(R u85 Z1490 85),(R u101 Z2320 101),Z3496⟩,⟨Z920,Z1655,Z2594,Z3943⟩,⟨(R u21 Z1081 21),Z1867,Z2852,Z4140⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z1312 u28 28) u154 154),(R u121 Z2102 121),(R u121 Z3144 121)⟩,⟨(R u12 Z521 12),Z1532,Z2388,Z3613⟩,⟨Z944,Z1750,Z2645,Z4027⟩,⟨(R u21 Z1131 21),(R u110 (R u101 Z1933 101) 110),Z2891,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1156 85),(R u101 Z1938 101),Z2905⟩,⟨Z285,Z1331,Z2126,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u15 Z530 15),(R Z1550 u126 126),Z2394,Z3641⟩,⟨(R Z957 u17 17),Z1755,Z2679,Z4041⟩⟩,⟨⟨(R u65 Z69 65),Z1193,(R u101 Z1998 101),(R u57 Z2925 57)⟩,⟨Z404,Z1373,(R (R Z2194 u44 44) u171 171),Z3298⟩,⟨(R (R Z670 u69 69) u79 79),Z1571,(R (R (R (R Z2457 u16 16) u44 44) u46 46) u176 176),Z3756⟩,⟨Z990,(R Z1791 u33 33),(R (R Z2778 u53 53) u62 62),Z4070⟩⟩,⟨⟨(R u65 Z125 65),Z1222,Z2034,(R u60 (R u57 Z2948 57) 60)⟩,⟨Z469,Z1447,(R (R Z2274 u76 76) u124 124),Z3351⟩,⟨Z883,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2560,Z3900⟩,⟨(R u21 Z1044 21),Z1825,(R Z2830 u53 53),Z4120⟩⟩,⟨⟨(R u12 Z159 12),(R u121 Z1265 121),Z2058,(R u57 Z3015 57)⟩,⟨Z505,Z1503,(R u110 Z2366 110),Z3519⟩,⟨Z925,Z1723,(R (R Z2616 u52 52) u179 179),Z3950⟩,⟨(R u85 Z1104 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2858 u117 117),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1166 85),(R u37 Z1960 37),Z2909⟩,⟨(R Z298 u69 69),(R Z1339 u122 122),(R (R (R Z2143 u44 44) u46 46) u170 170),(R (R Z3236 u64 64) u191 191)⟩,⟨Z558,(R u15 Z1556 15),(R u15 Z2400 15),Z3651⟩,⟨Z968,(R Z1761 u97 97),Z2686,Z4053⟩⟩,⟨⟨Z88,Z1200,Z2016,(R (R u57 Z2929 57) u185 185)⟩,⟨(R u65 Z434 65),Z1388,Z2211,(R (R Z3312 u124 124) u126 126)⟩,⟨Z718,Z1583,(R u110 Z2464 110),Z3817⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1799,Z2798,(R (R Z4077 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z129 65),Z1227,Z2045,(R u57 Z2955 57)⟩,⟨(R u12 Z473 12),(R u21 Z1456 21),(R u37 Z2290 37),Z3417⟩,⟨Z898,Z1638,(R (R Z2567 u52 52) u178 178),Z3907⟩,⟨(R u85 Z1062 85),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2839,Z4126⟩⟩,⟨⟨Z173,(R u121 Z1277 121),(R u57 Z2074 57),(R u121 Z3039 121)⟩,⟨(R u15 (R u12 Z513 12) 15),Z1514,(R (R u110 Z2379 110) u126 126),Z3525⟩,⟨Z929,Z1728,Z2627,(R (R Z3959 u62 62) u126 126)⟩,⟨(R u85 Z1109 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1170 85),(R u37 Z1970 37),(R u57 Z2917 57)⟩,⟨(R (R Z347 u69 69) u79 79),Z1358,(R u110 Z2161 110),Z3252⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1560,Z2411,Z3668⟩,⟨Z972,Z1771,(R Z2697 u124 124),Z4057⟩⟩,⟨⟨(R u1 Z92 1),Z1213,Z2023,(R u121 Z2938 121)⟩,⟨(R u65 Z446 65),Z1392,Z2219,Z3318⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1592,(R u110 Z2476 110),Z3823⟩,⟨Z1029,Z1810,Z2811,Z4106⟩⟩,⟨⟨(R u12 Z146 12),Z1235,Z2050,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z479,(R u85 Z1478 85),(R u110 (R u101 Z2310 101) 110),Z3491⟩,⟨(R Z904 u17 17),Z1649,(R Z2591 u122 122),Z3911⟩,⟨(R u21 Z1077 21),Z1859,Z2849,Z4133⟩⟩,⟨⟨Z180,(R (R Z1309 u28 28) u154 154),(R u121 Z2093 121),(R u57 Z3118 57)⟩,⟨(R u15 (R u12 Z518 12) 15),(R Z1525 u62 62),Z2385,Z3598⟩,⟨Z936,(R Z1735 u33 33),Z2642,Z4023⟩,⟨Z1128,(R u37 Z1911 37),Z2886,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1187,(R u101 Z1988 101),(R u57 Z2921 57)⟩,⟨Z400,(R (R Z1365 u28 28) u155 155),Z2188,Z3260⟩,⟨(R Z643 u5 5),(R u15 Z1565 15),Z2420,Z3691⟩,⟨(R Z983 u81 81),Z1782,Z2765,Z4064⟩⟩,⟨⟨(R u65 Z115 65),Z1217,Z2028,(R u121 Z2942 121)⟩,⟨Z459,Z1425,Z2250,Z3323⟩,⟨Z823,Z1608,(R u121 Z2516 121),Z3866⟩,⟨Z1038,(R Z1815 u97 97),Z2815,Z4114⟩⟩,⟨⟨(R u12 Z152 12),(R u57 Z1248 57),Z2054,(R u57 Z3011 57)⟩,⟨Z495,(R u85 Z1493 85),(R u101 Z2322 101),Z3500⟩,⟨Z921,Z1656,Z2606,Z3944⟩,⟨(R u21 Z1083 21),Z1868,(R Z2853 u117 117),Z4141⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z1314 u28 28) u154 154),(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨(R u12 Z522 12),Z1537,(R u15 Z2389 15),Z3632⟩,⟨Z945,Z1751,Z2646,Z4030⟩,⟨(R u21 Z1133 21),(R u101 Z1934 101),Z2895,(R u21 Z1133 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
