import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2724620 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 828761849185206420) (lf 69825498701903) (lf 3178845)) (node (lf 1243008891726479364) (lf 103915996946589) (lf 1941613) (lf 126458199326806)) (node (lf 35736342732817) (lf 13893165191) (lf 8255135803) (lf 35736342732817)) (node (lf 385069) (lf 6107586579) (lf 3178765) (lf 385069))) (node (node (lf 13221798021) (lf 855785096552431766) (lf 9371954918371161129118) (lf 3342701)) (node (lf 100615985488019) (lf 106115691405495) (lf 69826438094895) (lf 100615985488019)) (node (lf 29140078370853) (lf 647245) (lf 1139548160517701820) (lf 29140078370853)) (node (lf 15906218149) (lf 12617996333166656798742) (lf 3424553) (lf 15906218149))) (node (node (lf 1188959098322862084) (lf 4228358203) (lf 1153045214430625952) (lf 3506557)) (node (lf 120407194820755) (lf 1441187619047702560) (lf 140753462198448) (lf 120407194820755)) (node (lf 1368103) (lf 14832738501) (lf 141304359002337) (lf 1368103)) (node (lf 35737416622097) (lf 14698569883) (lf 3359031) (lf 35737416622097))) (node (node (lf 96217938911367) (lf 68723839311925) (lf 13208364209916567371846) (lf 1835104)) (node (lf 52231030431771) (lf 9445602264933327044768) (lf 1728691) (lf 52231030431771)) (node (lf 26940786663461) (lf 1712209) (lf 9482770506747171569856) (lf 26940786663461)) (node (lf 3691421747) (lf 139103053766813) (lf 3293509) (lf 3691421747)))) (node (node (node (lf 9798992004) (lf 1396149973036711974) (lf 140202833862875) (lf 3408225)) (node (lf 10537312389) (lf 9298023808194401632412) (lf 16980484325) (lf 126459138850916)) (node (lf 88521357631633) (lf 127008023109831) (lf 17114816731) (lf 88521357631633)) (node (lf 1532079) (lf 14698602707) (lf 3211543) (lf 1532079))) (node (node (lf 4764852231) (lf 136901614297269) (lf 53332690051105) (lf 3285391)) (node (lf 118208171532423) (lf 140200686117047) (lf 16040911023) (lf 118208171532423)) (node (lf 10773348923201055662084) (lf 1794253) (lf 1720444884832075838) (lf 10773348923201055662084)) (node (lf 4228259887) (lf 122060220809366) (lf 3195179) (lf 4228259887))) (node (node (lf 11342520453) (lf 12685107379) (lf 1876069) (lf 3408255)) (node (lf 51129237069845) (lf 106115691421857) (lf 140753327751344) (lf 51129237069845)) (node (lf 10846928735012546469894) (lf 7449747535) (lf 17249067233) (lf 10846928735012546469894)) (node (lf 106114751783081) (lf 68725718605853) (lf 3522871) (lf 106114751783081))) (node (node (lf 82209907429036952849072140) (lf 68723570810909) (lf 131407143297191) (lf 2064508)) (node (lf 88521357615255) (lf 1679557) (lf 991336) (lf 88521357615255)) (node (lf 10920940888539839889416) (lf 1712335) (lf 3227907) (lf 10920940888539839889416)) (node (lf 12148170899) (lf 139103322218701) (lf 3244363) (lf 12148170899)))) (node (node (node (lf 2483200005) (lf 101717107957927) (lf 123710025162911) (lf 3424613)) (node (lf 1237015) (lf 69823350956091) (lf 16980484269) (lf 139654620758136)) (node (lf 123708011454623) (lf 14027382921) (lf 2072701) (lf 123708011454623)) (node (lf 3288702989) (lf 14765670548) (lf 3359007) (lf 3288702989))) (node (node (lf 11208302727) (lf 106115288703145) (lf 12986944728738600452128) (lf 3252619)) (node (lf 963857191810515078) (lf 140200551866527) (lf 140203773452463) (lf 963857191810515078)) (node (lf 99517145063557) (lf 5436448837) (lf 141304358985919) (lf 99517145063557)) (node (lf 7449468943) (lf 189124053770326) (lf 3326251) (lf 7449468943))) (node (node (lf 24740957921293) (lf 16845889723) (lf 13134550210374361710628) (lf 1179664)) (node (lf 85837127663781805736280084) (lf 106115691323553) (lf 811059) (lf 85837127663781805736280084)) (node (lf 100616656707719) (lf 14027448519) (lf 141304224751841) (lf 100616656707719)) (node (lf 11879702673) (lf 68725718491165) (lf 3408193) (lf 11879702673))) (node (node (lf 10134659219) (lf 103916399665309) (lf 130857387475110) (lf 100066161770526)) (node (lf 8191210140077751713934) (lf 1613957) (lf 2039992) (lf 8191210140077751713934)) (node (lf 101716168335497) (lf 15101206733) (lf 3326211) (lf 101716168335497)) (node (lf 1482805) (lf 14832738461) (lf 3359063) (lf 1482805)))) (node (node (node (lf 13221568645) (lf 105015642742935) (lf 140202699612375) (lf 3424615)) (node (lf 47832447049751) (lf 69823350956063) (lf 1135037413527748780) (lf 47832447049751)) (node (lf 864779649745649808) (lf 114362498449544) (lf 1711436585126035516) (lf 864779649745649808)) (node (lf 12685025453) (lf 52232775720983) (lf 3227941) (lf 12685025453))) (node (node (lf 13355901063) (lf 864792845495992488) (lf 1153045214564942032) (lf 3375485)) (node (lf 10404369013426366930962) (lf 9371810785588751548590) (lf 17248936145) (lf 10404369013426366930962)) (node (lf 125906229436549) (lf 7315628109) (lf 1153061708313116862) (lf 125906229436549)) (node (lf 16040583343) (lf 14832853147) (lf 3424565) (lf 16040583343))) (node (node (lf 112710479126669) (lf 1548349) (lf 125909249589412) (lf 1474612)) (node (lf 8117288054694580748428) (lf 106115288670369) (lf 2056403) (lf 8117288054694580748428)) (node (lf 127005875298439) (lf 16040714439) (lf 141304224555201) (lf 127005875298439)) (node (lf 12953460909) (lf 139103322218715) (lf 3522881) (lf 12953460909))) (node (node (lf 7748434236364146507923) (lf 139101174472885) (lf 66527500738601) (lf 126455112319016)) (node (lf 53328528793629) (lf 15369543813) (lf 8389615707) (lf 53328528793629)) (node (lf 792726454291169416) (lf 15101206673) (lf 3514795) (lf 792726454291169416)) (node (lf 1387141674136010772) (lf 1826911) (lf 3178841) (lf 1387141674136010772))))) (node (node (node (node (lf 1106053) (lf 846776247694688404) (lf 69825498701855) (lf 3342685)) (node (lf 99516339626131) (lf 139100905971885) (lf 68726792429645) (lf 126458870415456)) (node (lf 53328528777233) (lf 15503909063) (lf 17114833147) (lf 53328528777233)) (node (lf 163831125229612) (lf 1761491) (lf 3244303) (lf 163831125229612))) (node (node (lf 1543577607) (lf 855784546461073558) (lf 9371950412022486253726) (lf 3162479)) (node (lf 118208171532435) (lf 140200686117051) (lf 1648378493358686254) (lf 118208171532435)) (node (lf 55528894308389) (lf 745551) (lf 1153060608667254972) (lf 55528894308389)) (node (lf 15906349229) (lf 12617996332616565440534) (lf 3457321) (lf 15906349229))) (node (node (lf 9731907719) (lf 4228341787) (lf 6913040483) (lf 3539325)) (node (lf 981871590655615122) (lf 1441187619047604256) (lf 130857723101360) (lf 981871590655615122)) (node (lf 30239724216359) (lf 15906480325) (lf 141304359002305) (lf 30239724216359)) (node (lf 35737416605737) (lf 9224371956933029675162) (lf 3408183) (lf 35737416605737))) (node (node (lf 783713206245908614) (lf 68723839311917) (lf 13208364209916567371814) (lf 1867876)) (node (lf 86441664369572614550798358) (lf 9445602263833815416992) (lf 137454121795762) (lf 86441664369572614550798358)) (node (lf 57727112241189) (lf 53331750395921) (lf 3162371) (lf 57727112241189)) (node (lf 3959857203) (lf 15101305037) (lf 3342661) (lf 3959857203)))) (node (node (node (lf 1089541) (lf 1396149973036711958) (lf 123710025195679) (lf 3490145)) (node (lf 12147990677) (lf 9298010295745849426076) (lf 15906676941) (lf 136354743648356)) (node (lf 106113677910173) (lf 127007486173319) (lf 17114816699) (lf 106113677910173)) (node (lf 12483674284) (lf 14430134419) (lf 3277079) (lf 12483674284))) (node (node (lf 2617434119) (lf 106115288719529) (lf 53332690018337) (lf 3342703)) (node (lf 118209782210711) (lf 140200686117039) (lf 17114718415) (lf 118209782210711)) (node (lf 99517413531813) (lf 1794255) (lf 1720444884831944766) (lf 99517413531813)) (node (lf 7449485359) (lf 118211594469526) (lf 3244331) (lf 7449485359))) (node (node (lf 11342585993) (lf 12685107355) (lf 59930430971941) (lf 3441023)) (node (lf 51129505521685) (lf 141300197744829) (lf 1007715) (lf 51129505521685)) (node (lf 10847144907794660253702) (lf 7449731143) (lf 17249067201) (lf 10847144907794660253702)) (node (lf 11879702697) (lf 68725987057741) (lf 3522875) (lf 11879702697))) (node (node (lf 114910844690577) (lf 106115557187765) (lf 130857387704518) (lf 2080894)) (node (lf 88521357582479) (lf 15369609413) (lf 991320) (lf 88521357582479)) (node (lf 10920940892388331929608) (lf 14027448465) (lf 3252619) (lf 10920940892388331929608)) (node (lf 12550856883) (lf 123709890863261) (lf 3293515) (lf 12550856883)))) (node (node (node (lf 4630683653) (lf 105015777091751) (lf 140202833862863) (lf 3457381)) (node (lf 47832446984211) (lf 35738356211743) (lf 15906480301) (lf 47832446984211)) (node (lf 123705863938193) (lf 14027366537) (lf 1711436586065690716) (lf 123705863938193)) (node (lf 7315267629) (lf 14094467220) (lf 3522847) (lf 7315267629))) (node (node (lf 13355786375) (lf 136902151184565) (lf 12986944728738332016672) (lf 3449251)) (node (lf 1269787) (lf 105015642808479) (lf 1144045712428351662) (lf 1269787)) (node (lf 125906229469349) (lf 6241787981) (lf 1153061709118554334) (lf 125906229469349)) (node (lf 11879702695) (lf 6376104027) (lf 3211569) (lf 11879702695))) (node (node (lf 42333143965709) (lf 12550824091) (lf 13134568224772871192612) (lf 1277980)) (node (lf 85837127663781805736280076) (lf 141300197744817) (lf 679987) (lf 85837127663781805736280076)) (node (lf 127005875314855) (lf 14966989007) (lf 141304224751809) (lf 127005875314855)) (node (lf 106114751766697) (lf 12839366271999406604316) (lf 3440961) (lf 106114751766697))) (node (node (lf 10403094675) (lf 139100906021045) (lf 66527500755045) (lf 136350046027806)) (node (lf 1318945) (lf 15369543813) (lf 17181909176) (lf 1318945)) (node (lf 101716168319113) (lf 1712333) (lf 3350935) (lf 101716168319113)) (node (lf 1387141674136125476) (lf 16980353181) (lf 3408215) (lf 1387141674136125476)))) (node (node (node (lf 11074117765) (lf 855785096552530086) (lf 122610245099679) (lf 3178857)) (node (lf 47832446984199) (lf 69823216705591) (lf 1957999) (lf 47832446984199)) (node (lf 1008894837821505680) (lf 13289160840) (lf 1153060609606910172) (lf 1008894837821505680)) (node (lf 15906250925) (lf 48934106488855) (lf 3309863) (lf 15906250925))) (node (node (lf 13356032135) (lf 1116998273120780468) (lf 1013431976714698912) (lf 3391869)) (node (lf 87421711769747) (lf 9371810785588751483038) (lf 17248919761) (lf 87421711769747)) (node (lf 810742502202318980) (lf 14027432133) (lf 1148555359906676926) (lf 810742502202318980)) (node (lf 8781505959783715618958) (lf 14967070931) (lf 3473717) (lf 8781505959783715618958))) (node (node (lf 112711552835717) (lf 68723839311931) (lf 129757741613220) (lf 1490998)) (node (lf 8117414157133615939732) (lf 9445602264933595545776) (lf 2056371) (lf 8117414157133615939732)) (node (lf 819750800968704134) (lf 13893165199) (lf 17249018081) (lf 819750800968704134)) (node (lf 12953460905) (lf 123709890977949) (lf 3547567) (lf 12953460905))) (node (node (lf 1220629) (lf 106115557073053) (lf 1621361843598311524) (lf 136351656640566)) (node (lf 35736342749201) (lf 1630279) (lf 8389615675) (lf 35736342749201)) (node (lf 828755251310133384) (lf 1712273) (lf 3547567) (lf 828755251310133384)) (node (lf 101716973625493) (lf 69825498701915) (lf 3211609) (lf 101716973625493))))) (node (node (node (node (lf 1204357) (lf 846777897163456660) (lf 69825364418591) (lf 3318163)) (node (lf 10537312403) (lf 9298023808194401697964) (lf 68726792429613) (lf 136354475212896)) (node (lf 53330676293661) (lf 14430036103) (lf 16980599003) (lf 53330676293661)) (node (lf 1433773) (lf 1794259) (lf 3457297) (lf 1433773))) (node (node (lf 4764803079) (lf 106115288719541) (lf 1843297) (lf 3211631)) (node (lf 118209782145171) (lf 106115691372719) (lf 17114718439) (lf 118209782145171)) (node (lf 55528894341157) (lf 181425459019852) (lf 2089087) (lf 55528894341157)) (node (lf 8707709976289488437388) (lf 122609976533143) (lf 3522857) (lf 8707709976289488437388))) (node (node (lf 11342520455) (lf 94905178124558541550665754) (lf 15504023779) (lf 3359103)) (node (lf 1286173) (lf 1441187618913386528) (lf 1153052362329948336) (lf 1286173)) (node (lf 56628540153895) (lf 15906611405) (lf 17249067257) (lf 56628540153895)) (node (lf 35737416572945) (lf 1810525) (lf 3424567) (lf 35737416572945))) (node (node (lf 927828394321764486) (lf 68723839311901) (lf 13208337187768711561254) (lf 1884262)) (node (lf 86441664369572614550798350) (lf 1613893) (lf 2039929) (lf 86441664369572614550798350)) (node (lf 10920688686960707141640) (lf 1513262256791076940) (lf 3187075) (lf 10920688686960707141640)) (node (lf 12282405043) (lf 16980386013) (lf 3162443) (lf 12282405043)))) (node (node (node (lf 1409359877) (lf 1396146124410372118) (lf 123710025162959) (lf 3514795)) (node (lf 12147925125) (lf 9298023808193998979228) (lf 15906676909) (lf 138553766936676)) (node (lf 123705863954589) (lf 127008023044231) (lf 16846119099) (lf 123705863954589)) (node (lf 1417261) (lf 14698569875) (lf 3162395) (lf 1417261))) (node (node (lf 4764917767) (lf 136902151184567) (lf 53332555800609) (lf 3482023)) (node (lf 118209782145159) (lf 105015911309471) (lf 17114718383) (lf 118209782145159)) (node (lf 95119098552453) (lf 14631420108) (lf 1720444884026638398) (lf 95119098552453)) (node (lf 7449468967) (lf 122060220711062) (lf 3260715) (lf 7449468967))) (node (node (lf 756683911430455428) (lf 16845873339) (lf 13134568226422340206660) (lf 3506559)) (node (lf 51131384602653) (lf 106115691389105) (lf 1007699) (lf 51131384602653)) (node (lf 100617059377319) (lf 7449862223) (lf 141304358772929) (lf 100617059377319)) (node (lf 106114751783057) (lf 53332555702301) (lf 3277119) (lf 106114751783057))) (node (node (lf 1543675923) (lf 106115557187741) (lf 130857387704486) (lf 100066027552796)) (node (lf 122606352326807) (lf 13758931077) (lf 2097401) (lf 122606352326807)) (node (lf 97318121824421) (lf 15101206735) (lf 3260675) (lf 97318121824421)) (node (lf 12282388627) (lf 139103322218653) (lf 3342667) (lf 12282388627)))) (node (node (node (lf 10000343173) (lf 105015777091735) (lf 123710025097375) (lf 3539301)) (node (lf 30238650327047) (lf 69823350956087) (lf 139104127590573) (lf 30238650327047)) (node (lf 123708011454621) (lf 13960265924) (lf 1711436586065690684) (lf 123708011454621)) (node (lf 7315365933) (lf 14765555860) (lf 3178789) (lf 7315365933))) (node (node (lf 10134610055) (lf 136901614280873) (lf 12986944727638820388896) (lf 3187075)) (node (lf 32437673631771) (lf 140200551833775) (lf 17248936173) (lf 32437673631771)) (node (lf 125905424130181) (lf 7315529805) (lf 1153061709118554302) (lf 125905424130181)) (node (lf 12819226791) (lf 14967087323) (lf 3375413) (lf 12819226791))) (node (node (lf 9887797121270329483268) (lf 16845856923) (lf 129757741859012) (lf 1294366)) (node (lf 85837127663781805736230924) (lf 141300197744801) (lf 1666398938913718322) (lf 85837127663781805736230924)) (node (lf 127004935774343) (lf 16040730831) (lf 17249050849) (lf 127004935774343)) (node (lf 11879686313) (lf 12839492372788972978204) (lf 3473729) (lf 11879686313))) (node (node (lf 12013707411) (lf 106115557138605) (lf 57731273498665) (lf 123156577386536)) (node (lf 18144022470673) (lf 15369609413) (lf 2056315) (lf 18144022470673)) (node (lf 6789194545579406164104) (lf 14027432081) (lf 3416479) (lf 6789194545579406164104)) (node (lf 1387141674136125460) (lf 139103053652125) (lf 3424599) (lf 1387141674136125460)))) (node (node (node (lf 11074183301) (lf 855785096552530070) (lf 140202699579599) (lf 3260777)) (node (lf 10256632915856606773254) (lf 69823216672799) (lf 69826438291535) (lf 10256632915856606773254)) (node (lf 1008911880453079184) (lf 13960265864) (lf 1153060609606910140) (lf 1008911880453079184)) (node (lf 12684992677) (lf 12617996333166656897094) (lf 3375401) (lf 12684992677))) (node (node (lf 7305658333200028598407) (lf 1116998273120780456) (lf 1153045214564941984) (lf 3416479)) (node (lf 120407194837147) (lf 1581121) (lf 15906513073) (lf 120407194837147)) (node (lf 1026915284316102788) (lf 14832771277) (lf 141304359002361) (lf 1026915284316102788)) (node (lf 1450033) (lf 16846151899) (lf 3506485) (lf 1450033))) (node (node (lf 9961593105863934074886) (lf 68723570860085) (lf 1892455) (lf 1572928)) (node (lf 8117414157133615890572) (lf 9445602264933595545760) (lf 1859795) (lf 8117414157133615890572)) (node (lf 1035923583082487942) (lf 16040845519) (lf 17249018049) (lf 1035923583082487942)) (node (lf 11879653521) (lf 16980353243) (lf 3178821) (lf 11879653521))) (node (node (lf 29139004465171) (lf 139101174472877) (lf 1621361843598311464) (lf 123159664394326)) (node (lf 53328528793617) (lf 14430101703) (lf 8523833435) (lf 53328528793617)) (node (lf 828759099802173576) (lf 15101206673) (lf 3383707) (lf 828759099802173576)) (node (lf 846777897163571364) (lf 69825498701911) (lf 3227993) (lf 846777897163571364))))) (node (node (node (node (lf 1204359) (lf 1499191) (lf 123710025195735) (lf 3375457)) (node (lf 12147925139) (lf 9298023808194401697948) (lf 1639370194458083372) (lf 139653010145376)) (node (lf 53330676293649) (lf 15503777927) (lf 16980598971) (lf 53330676293649)) (node (lf 1532077) (lf 1728659) (lf 3178773) (lf 1532077))) (node (node (lf 1543626759) (lf 101717107974313) (lf 53332690051161) (lf 3244399)) (node (lf 100615985488007) (lf 106115691372703) (lf 16040911055) (lf 100615985488007)) (node (lf 55528894275589) (lf 1695949) (lf 1720444884832075870) (lf 55528894275589)) (node (lf 3288719399) (lf 122060220809414) (lf 3162411) (lf 3288719399))) (node (node (lf 9731907717) (lf 12819341499) (lf 15436906723) (lf 3383707)) (node (lf 18143888236565) (lf 106115691421873) (lf 140753461969072) (lf 18143888236565)) (node (lf 56628540137479) (lf 1695823) (lf 141304358969537) (lf 56628540137479)) (node (lf 11215841098488869093392) (lf 68725987057755) (lf 3506487) (lf 11215841098488869093392))) (node (node (lf 44533509398541) (lf 68723570810925) (lf 127008828350631) (lf 2031736)) (node (lf 86441664369572614550765582) (lf 178125984538628) (lf 8121024600) (lf 86441664369572614550765582)) (node (lf 10920940892388331929636) (lf 15101206735) (lf 3195139) (lf 10920940892388331929636)) (node (lf 12550840499) (lf 15101304989) (lf 3195211) (lf 12550840499)))) (node (node (node (lf 4630585349) (lf 1396149973036613654) (lf 140202833862871) (lf 3391845)) (node (lf 810733704834072708) (lf 1564735) (lf 16980484301) (lf 136354877866086)) (node (lf 106113677910161) (lf 1035945575865442438) (lf 1144052860663316666) (lf 106113677910161)) (node (lf 4094042157) (lf 14765670596) (lf 3490077) (lf 4094042157))) (node (node (lf 10134560903) (lf 136901614297257) (lf 12986944728738600517664) (lf 3539315)) (node (lf 819742003734659206) (lf 140200551866551) (lf 16040714415) (lf 819742003734659206)) (node (lf 125905692598437) (lf 1679437) (lf 141304358985951) (lf 125905692598437)) (node (lf 7449600047) (lf 66526963769431) (lf 3309867) (lf 7449600047))) (node (node (lf 15944059559941) (lf 12819325107) (lf 13134568226422340206628) (lf 3539327)) (node (lf 51129237020685) (lf 106115691389089) (lf 1007667) (lf 51129237020685)) (node (lf 96218610196615) (lf 7449731087) (lf 17249050873) (lf 96218610196615)) (node (lf 12953460911) (lf 68725987057693) (lf 3375425) (lf 12953460911))) (node (node (lf 1812111379) (lf 139101174472891) (lf 127008761233574) (lf 136349911810076)) (node (lf 122608365609119) (lf 1876165) (lf 17181909176) (lf 122608365609119)) (node (lf 101716705222823) (lf 14027448465) (lf 3293443) (lf 101716705222823)) (node (lf 837769598330101906) (lf 16980353229) (lf 3211601) (lf 837769598330101906)))) (node (node (node (lf 11074084997) (lf 101717107859607) (lf 140202833862815) (lf 3359079)) (node (lf 47830836371463) (lf 69823350956079) (lf 139104127393965) (lf 47830836371463)) (node (lf 123708011454609) (lf 114362498449544) (lf 1711436586065559612) (lf 123708011454609)) (node (lf 11879686309) (lf 1761367) (lf 3195173) (lf 11879686309))) (node (node (lf 11208417415) (lf 136902151184553) (lf 123710025212065) (lf 3219847)) (node (lf 50029859676187) (lf 140200551768223) (lf 16040960209) (lf 50029859676187)) (node (lf 125906229502117) (lf 7315497029) (lf 1153061709118423230) (lf 125906229502117)) (node (lf 16040452263) (lf 16846135515) (lf 3391797) (lf 16040452263))) (node (node (lf 95118293082253) (lf 9224227824150620029082) (lf 129757741858980) (lf 1376296)) (node (lf 6936696433977169445004) (lf 106115557105825) (lf 2056419) (lf 6936696433977169445004)) (node (lf 127005875364007) (lf 14966972615) (lf 17249050817) (lf 127005875364007)) (node (lf 106114751766673) (lf 15101305051) (lf 3506497) (lf 106114751766673))) (node (node (lf 10403111059) (lf 106115557138589) (lf 66527500754985) (lf 125355600674856)) (node (lf 35736342749213) (lf 13758931077) (lf 8523849851) (lf 35736342749213)) (node (lf 828759099802173604) (lf 1843409) (lf 3449251) (lf 828759099802173604)) (node (lf 1387137825643986964) (lf 9298167940976811278492) (lf 3490135) (lf 1387137825643986964)))) (node (node (node (lf 13221666949) (lf 828762948696850582) (lf 122609976598687) (lf 3309933)) (node (lf 10256777031044682629126) (lf 96114251522628260181950494) (lf 69826438291503) (lf 10256777031044682629126)) (node (lf 1351717) (lf 13960249480) (lf 1153060609606779068) (lf 1351717)) (node (lf 11611185293) (lf 12617996333166656897046) (lf 3408169) (lf 11611185293))) (node (node (lf 1122313) (lf 1531963) (lf 1153045214564843680) (lf 3441021)) (node (lf 120407060603027) (lf 1441187619047702576) (lf 140753462198480) (lf 120407060603027)) (node (lf 1026919682631049348) (lf 15906513101) (lf 17249067261) (lf 1026919682631049348)) (node (lf 35737416622121) (lf 14967070875) (lf 3522869) (lf 35737416622121))) (node (node (lf 87420906365063) (lf 35738221977629) (lf 61029942616103) (lf 1753174)) (node (lf 1302559) (lf 9445602264933595480224) (lf 1859763) (lf 1302559)) (node (lf 1384489) (lf 8781650092566125265038) (lf 17248821441) (lf 1384489)) (node (lf 1466419) (lf 14832853149) (lf 3227973) (lf 1466419))) (node (node (lf 29139004465157) (lf 139101174472861) (lf 1621361843598295080) (lf 125358687682646)) (node (lf 53330676293663) (lf 15503843527) (lf 8523833403) (lf 53330676293663)) (node (lf 828759099802157192) (lf 5839151123) (lf 3178761) (lf 828759099802157192)) (node (lf 846777897163571348) (lf 53332690001951) (lf 3277145) (lf 846777897163571348))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14aa349c1e50439 0x1a5e14e869589ee 0xa8e15182ab0315 0x183a155c4cd0a55) (w 0x10741d3460f8c7a 0x1a6e32385f08d33 0x1a5a34ec6470b81 0x18f431d469f8806)) (q (w 0x82a351c6090d43 0x192c2e3852b099e 0x17d42fb85770af2 0x17de269839e8b8f) (w 0x7c352c0850011 0xe4200fc38f0722 0x78410546a789b2 0x191c32246a98132))) (q (q (w 0xeb2356c6390d57 0xe4a357c40d05fa 0x1ace04686b185e2 0x1ad628185430a3d) (w 0x179a35bc63d0ba1 0xddc21c46b98c6e 0x1af6281851e8d77 0x181a35fc2790d69)) (q (w 0x1b0e32286c18c8e 0x16e215bc2b70315 0xc1401e46c58c66 0x1b2634e85b48d8f) (w 0x182a360c6c10be1 0x1adc2db460b8c1a 0x1b2e18183aa8c1b 0x195c32e82370ccd)))) (q (q (q (w 0x133626685268d9b 0xeb2367c2e9071d 0xa5429546d1860a 0x1b5632385ce8da7) (w 0xc7235ec5410d79 0x162404e46d786ee 0x162634e85ce813b 0xb8a36cc2e90729)) (q (w 0x170410446db83b6 0x1b7e1bb84408dbb 0x148a370c1e103ed 0x15e42c746e38912) (w 0x16bc30285ea8dcb 0x87a373c183064a 0x7a40ff46e982a2 0x21c00446eb810e))) (q (q (w 0x1bbe0ed82da8ddb 0x147a378c3050011 0x15cc2d846f384f2 0xe0c1c845b18306) (w 0x1bde26884508deb 0x1b0e21886c30d2d 0xcb237cc3f30721 0x1bf61ef86fb87e2)) (q (w 0x1bfe18d833b0639 0x148a31ec63d0b6d 0xeaa1fac3f5091e 0x2141ca448f860a) (w 0x22380c2e907e2 0x534110470383da 0x1c1e157818a8e0b 0xb0c322c6d50c89))))) (q (q (q (q (w 0x114e22986628dab 0x14aa30bc6470c2d 0x16bc0c144fd89fa 0x1c260aa817c8b5f) (w 0x87a385c3590965 0x1c0e0a983070e06 0x1c361da83410659 0x2fe1c680bf0785)) (q (w 0xe3624881d50991 0x352387c2ab073d 0x76c0be4711879e 0x56c0c481ee8e27) (w 0xb0211bc2370466 0x1b1431f45898b12 0x7e37e801e8e2b 0x145a38bc6330c7d))) (q (q (w 0x1c6e0fc87198e2a 0x145a376c08d0dd9 0x5c101471d879e 0xfbc19e8289063e) (w 0xcb400482e9072a 0xa262708385070e 0xcb40f483b709c5 0xe4417882e90012)) (q (w 0xa2637682890726 0xba438fc0890729 0xe1c196800907e2 0x1b62390c01f070a) (w 0x1c96196872387e2 0x1c341c84727870a 0x14bc287470d8726 0x18e21dec189077a)))) (q (q (q (w 0x10b428b452f8d3a 0x191c2e786390582 0x13dc14a82090b82 0x145c29782088e53) (w 0x19aa297c4f7052a 0x8a432d472b8a8a 0xa54104472d8cb2 0x16262c482088e5f)) (q (w 0x1adc31d4731852a 0x1ca2399c2c10d6f 0x18d42d3472984c2 0x19ac39486688e6b) (w 0x196c0f085450a9e 0x1162394c4ed0282 0xdd4196473785de 0x7141c284c30ca2))) (q (q (w 0x194c162801f037a 0x145c24083cf085a 0x15dc2e8863f0a2a 0xdd62db85b90aea) (w 0x47c09187370cc5 0x19a427b83748e73 0xdd62a2854f0cd6 0xd0c38f473b83e6)) (q (w 0xe1c290832d0012 0x141c00f83f3070a 0x98412f86690ca6 0x1cd42c0473d84b2) (w 0x7140e180550306 0x163c16280d3037e 0x2cc2ba85790ba2 0x145c12b863b0c82)))))) (q (q (q (q (q (w 0x3141e78105051a 0x1c7a02ac23f057a 0x19a402a865307e2 0xe1c004800b0a9e) (w 0xba419781f109b2 0x1ec1ba81f88017 0xba4005839300ab 0x2e39e873909da)) (q (w 0xcb41c2850d09c5 0x1cf439d84cf0016 0x84432b818b0e72 0xec394822f02ae) (w 0x13c4276846708d2 0x1541c8400b85fe 0x13b41c284e3076e 0x1c6433440c58e72))) (q (q (w 0x1ec1e283ef03f2 0x152069c393071e 0x6f40b240558e72 0x5c2ba81a50b3e) (w 0xa1c18f863b007e 0xfc41a2833d0a2e 0x19a402a8395078a 0xe1c004854f00b6)) (q (w 0xaf439d84cf01a6 0xba439c818703e2 0x56c10880c5065a 0x13c4276814102be) (w 0xdcc18f403f830a 0x1d4386405585d2 0x1424271853b03de 0x194c08287310cd6)))) (q (q (q (w 0x1541968385003e 0x5c40a9865b03c2 0x13c40a0803f0cae 0xcb201fc18703e2) (w 0x13641c28521092e 0x19a4329801f07e6 0xfc12c826104be 0x119c234803b0016)) (q (w 0x14f415c400b85fe 0xaf4130873d0cd2 0x194c1c2801e807f 0xb0402a8105065a) (w 0x17042be85cf007e 0x8e40f0820902e2 0xa3c10981b50cb6 0xec0a081f10016))) (q (q (w 0xaf417f84ed09e2 0x7c04587268017 0x56c0c281890512 0x19641038235003f) (w 0xec15e800b0e5a 0x2e17f84f108ce 0xf3c01fc71903e5 0x1c84329405b84d2)) (q (w 0x1ce40f084f700b6 0x196432d866b0cd2 0x8cc11685470aa6 0xbfc00586cd0cba) (w 0xec27284f109da 0x13dc335400b88ce 0x1ce411c805b0a8e 0x19640f0820702be))))) (q (q (q (q (w 0x195c0b88054818b 0x4143984165818a 0x14f432e866b04be 0x7840b286690aa6) (w 0x1caa0b2c6590282 0x19a439c805b09ee 0x14ec335405b8a9e 0xe741fc83fd034b)) (q (w 0x145c31c857d0be2 0x19a41e7805b099e 0x197432b825f0a9e 0x196c116822f0426) (w 0x13b4278865902ca 0x8d4114801e8427 0x84a00fc4f10466 0x133c26980d309b2))) (q (q (w 0x197412f82e900b6 0x8bc32b8739045a 0x13c427681650cb6 0x7d202dc2fb0cb2) (w 0x17c42dc839d09a6 0x18e431f857d0aee 0xf3c03d83fd0a2e 0x19a41c8866b04d2)) (q (w 0x13d428283b70a12 0xa3c2c440d3870a 0x414297866b0a76 0x19a413480c50d9a) (w 0x1c341c883c507ba 0x196427684f109ca 0x3161c284e303be 0x4141da87310349)))) (q (q (q (w 0x1974127873d071e 0x2411b81ef05e2 0x84432d80c500ea 0xe1406984e303be) (w 0x7c32c805b065a 0x197c27887210ca6 0x50417d830305fe 0x2c23384690076)) (q (w 0x7e07886548017 0x189202dc0ff0ca9 0x1d625183250d72 0xb0a062c6330be9) (w 0x14ca069c0ff0532 0x18cc2e240f18a06 0x14ac10481658c96 0x16ac3188568834b))) (q (q (w 0xa0c0c541ef8002 0x84e31985a08423 0x145a108c2730421 0x145a119c5750c76) (w 0x7840f942378d46 0x93e265844e847f 0xe72139c1e50401 0x784104428787fa)) (q (w 0xa3609184508513 0x1e215cc5730ae1 0x6740c5432f83d2 0x1a4c10081ff055a) (w 0x7ac0c5437583ca 0xede14a8288873b 0x692233c4f70a2d 0x11a627b8403053a))))))) (q (q (q (q (q (q (w 0x145a24bc2a105b9 0x1834160453d8e66 0xcb22b8c1f50a8f 0x131c26083510926) (w 0x8de11b842e8ae7 0x1264263819b097d 0x5bc0ad419b897e 0x142c0c5416f8366)) (q (w 0x15e635b85148aef 0x15a62b585690001 0xb6a2b5c57d0db9 0x7f22bec1b50366) (w 0x15ec2d2458183ca 0x163e2bd85c88b13 0x60a2bdc57b0b7d 0x16ac0c141ef83de))) (q (q (w 0x16962f483248b43 0x62a2d5c26b0315 0x7fa138c28104e2 0x133c3694281833a) (w 0x16fe24a84568b73 0x22e0c4cf0a55 0x168a2b1c5650ac6 0x7ac12b45658c5a)) (q (w 0x1716149820e8b47 0xe422e4c5030a69 0x13b22f4c07b078a 0xbe422c45f18a9e) (w 0x189611484f08beb 0x1a8e27b82950a79 0x7d435bc4cf0a2d 0x15d42db863b0d73)))) (q (q (q (w 0x163631a858c8aeb 0xe861d086c10865 0x138a2dbc2f90729 0x1e231dc38703da) (w 0x1b7604286c18176 0x1ae2158c2b10a75 0x36a29dc6410b7a 0x151c0f945bd817a)) (q (w 0x19061c183a88a8f 0x94e12a825309c5 0xac2125c24b0509 0x71416242558a16) (w 0xac613a85aa850b 0x10ea285c6c903e9 0x156c34345ab8822 0xe52343c4ed0016))) (q (q (w 0x151434346b985ca 0xa64295468789da 0xcfc26046c9880a 0x2dc373433f898e) (w 0x18cc32540b5816a 0x6140c382ba816f 0x1400180b0830f 0x145438b86108e1b)) (q (w 0x2941c583aa8e2f 0x1c7e05280088e33 0x1c86154840f0a6d 0x9b6136827b0315) (w 0xe601c803b043d 0x9ee24e849f0dcd 0x1a5a393c44508d9 0x73c1704697880a))))) (q (q (q (q (w 0xb8c152826c8e53 0x9b424b472b85c2 0x1cac0ec81cf0316 0x125e1b8844084db) (w 0x18cc30843e987d2 0x2de05b86188c23 0x10fa39ac36d087d 0x103421f47398822)) (q (w 0xf6c21e473b86da 0x18b4309473d880e 0xa940ec818a8c27 0x1cfe16e82e30542) (w 0x1d0622182fb08c9 0x86a3a1c2a10315 0x5c10247458552 0x15343904747802a))) (q (q (w 0x1c86244851c8a9b 0x14d23a4c03308dd 0xddc263474b89ae 0xae615c80008e9b) (w 0x34406a80510169 0x56410f405181ea 0x1d3e12382ba816b 0x86a15ac2b50e0d)) (q (w 0x6d410f4707836e 0x118a3a8c1e50d26 0x1d443a744638886 0xa04100474f8d26) (w 0x17662ed85d88503 0x7fc3a883750e9d 0xaa4349437583ca 0x14d62bb85348e9f)))) (q (q (q (w 0xe4230cc6330c31 0xbac22a463387ca 0x9bc0c547518916 0x624145475384fa) (w 0x11142354755830a 0x164e2ed85928eaf 0x1b223acc3070dad 0x12b42bb46c989ee)) (q (w 0x1b52256c5390a6e 0x12b22bbc6c90532 0xade2528255056e 0x1b5613a81d905c5) (w 0x6e00d819f0279 0x1c223a7c2250e9d 0x8bc2784709808a 0x171604c85c48eb7))) (q (q (w 0x22b7c56f0001 0x15b400045678ace 0x15b62d381828003 0x60a2d3c5a90305) (w 0x172c12241838b5a 0x16a62f28324848b 0xc922d6c5e70649 0x17b419245cb8bd6)) (q (w 0x135631784d4864b 0x16122c8c6470b21 0x176c12245858c5a 0x176e31a8622848b) (w 0x16a22b6c6350ad9 0x18dc2cb45a98c6a 0x159e31b85668b2f 0x16b22d3c6370b4d)))))) (q (q (q (q (q (w 0x18c42cc45ad8c6e 0x177e31885de8b33 0x18722f2c6310bf9 0x18a400045e78c52) (w 0x60e31481828003 0x15ba2f0c6050bc1 0x18142e5456f8c0a 0x48c37b81f28b97)) (q (w 0x17b617880088bd7 0xbbc18f45fd870e 0x183c2f5460586ee 0xbcc18f45eb8c7a) (w 0x264105461d86ee 0x54c23746238526 0x193c2c7820a8c53 0x78414e86970c5b))) (q (q (w 0x104c196462f8132 0xa7435446318812 0x18de15a821c8c6b 0x1aa2323c1310401) (w 0xa4c285c1e10a16 0x1aa60a9846c8d2f 0xb740e681d70e85 0xa9417042e385c6)) (q (w 0x1d0e00e81fc8def 0x62a3aec5030a6d 0x13f20e6c1d7039a 0x51423141d787f6) (w 0x13d627a851e89fb 0x1d7e1c580a300f1 0x20e04180bb03d2 0x147a05dc2250b01)))) (q (q (q (w 0x22c1c847618a0e 0x11923b2c3f30ec7 0xbf434c4767828a 0x1da61f786ce8d33) (w 0x8723b5c41b0659 0x2a4368476d844a 0x123e054848e8da3 0x2227dc4fb0a2d)) (q (w 0x1c7a3b7c0a30152 0xc0c1d34771815a 0xb9c15c85e28ee7 0xb6c13a84ac8bc7) (w 0x1dd62a582250552 0x119212dc25b09f5 0x69c231402d805a 0xac01641a78356))) (q (q (w 0x118e19882e6805b 0x147a27dc4a5098d 0x14aa3bbc20309b6 0x130a3bcc29109fe) (w 0x7943b6477b86f6 0x1df625284708edb 0xfda3bfc4010a55 0x121a1a0c3930682)) (q (w 0x128a3c0c5cb0c3e 0x55c236462b8c56 0x76425647838952 0x1dd62a582a90eea) (w 0xe9a14fc5cd053d 0x2b41d545cd860a 0x1bfc1964785860a 0xeac20c802f0f0f))))) (q (q (q (q (w 0xc141c18699074e 0x1b9e3bc86e68f13 0xc723bcc5d30581 0x1e361bd878b8086) (w 0x1a7435585b90415 0x152c15184ac8b73 0x73c1518534895b 0x14aa29ac54b03b2)) (q (w 0xd2c232478f8d56 0x514221847509fa 0x14d4252833e8697 0xe4a19fc54b094a) (w 0xe0c3b9479185d2 0x1e4e181831c8ee7 0x1472399c73308cd 0x124428e47958a0e))) (q (q (w 0x14cc26b846c8f2f 0x11aa3ccc545094a 0x2c3cdc53309ae 0x1e662a28799094a) (w 0x14f61e782650a79 0x172a2bcc5790581 0x11c21fdc40107f6 0x1672200c4a705fe)) (q (w 0x1514276456b8ad6 0x7640e7818a8f3b 0x1e8617e832c8f3f 0x6e101801b01ad) (w 0x1e8e2e7869d0415 0x1e9614984030b71 0xc7a3d3c3830d65 0x107c1d347a985da)))) (q (q (q (w 0xba43d047ab85fa 0xe4c32083ab077e 0x7a404380a300f2 0x1e9c00447ad8706) (w 0x16e23d6c7ad0f5f 0x11c18e45b9852a 0x11ac0db815a808f 0x6418a47b188de)) (q (w 0x21c1c947b3863a 0x1d0e3a181fe8f6b 0x1ede18280ad0759 0x149a3dcc38b0011) (w 0x123c3d647bb89ee 0x12ac0cd47ad8706 0x11ac343846c8f7b 0x98428a46878a4a))) (q (q (w 0x14c4128850e8f7f 0x4f6177813c8a1f 0x13ba298c4150e69 0xd5c18745518aa2) (w 0x1f062aa851a8e6b 0x146a3e1c3e50729 0x1e7c37b47c58912 0x1f1e39f826f0ea6)) (q (w 0x1d2229ac4a50a69 0x122c26447498062 0x1f2e00b85f48f93 0x1a5427b82330c91) (w 0x1722119c3cf04d2 0x155c3e347cd8a86 0x13be2a984ee8f8f 0x154e36a82a305b9)))))))) (q (q (q (q (q (q (q (w 0x115a09ec2f10279 0x11b23e7c48d026e 0x115a005c46b0016 0x111422a47d1888a) (w 0x1c1e0dc87068fa7 0xe523eac3830755 0xdc0ae413d827a 0x1f6618183148faf)) (q (w 0xe3a3edc383071d 0x4f410047dd85de 0x1f860d9815c8fbf 0xddc26447e38442) (w 0x1f9e05687d48fcb 0xe3a3f4c377087d 0xa7407147eb85e2 0x1a7c201864f0b26))) (q (q (w 0xff414a85c68b27 0x1fbe23984e88fdb 0x1fc604482f10729 0x11aa3f9c3af09d5) (w 0x1294299446b85fe 0x12ac20985388a67 0x1fd617783928827 0x147a3fbc1a10275)) (q (w 0x11e427447f984fe 0x1ff622287368ff7 0x1ffe1c183e50fd5 0xeaa400c57b0c29) (w 0xd041c8480385fa 0x1e8e3d182c08683 0x1b4a0e2c1c50585 0x156c276480589ee)))) (q (q (q (w 0xa4c07f82c2900f 0x20261c185cc8587 0xcb2405c55d09d9 0xeac1d683530712) (w 0xc401b831d0dfe 0xdc1d546ff88de 0x203e086843c901b 0x2012408c2ef08a9)) (q (w 0x7840fa481387fa 0x205e12f81f4902b 0xc7a40cc3830ed1 0xee41c8481b86d2) (w 0x107c36843c18782 0x207e183831a903b 0xe42410c4110da1 0xe0c3654823870e))) (q (q (w 0x1e562448794904b 0x10ea413c3870fe9 0xc0c2384829882a 0x78414a820a9057) (w 0x20be1c485cc905b 0x1bfe18186ff0f61 0x1bfa3d8c0910415 0xda42634831888a)) (q (w 0x13241aa84c09067 0xda41778314906b 0x12bc260483785fa 0x20ee17f831c9073) (w 0x1a6241ec1050581 0x5540bd483f8706 0x210e1c483a89083 0x1152422c4dd08a9))))) (q (q (q (q (w 0x1fde26e84590fee 0x5ea423c377063d 0xf8c36c417b82a6 0x21260a9821e8db3) (w 0x1524193836d0f79 0xea418687b886db 0x10a40d247b9875a 0xa5427b87310a5e)) (q (w 0xd64019830e834b 0x4ea214c315063e 0x6b40a440218042 0x13ca0a4c46108ca) (w 0x91c0c54461845e 0x146e28f851b0346 0x1c7627b82690e39 0x8da3dec3e30d9d))) (q (q (w 0x191a11bc3cf04ca 0x2b4374408d811a 0x54403b80b08c8f 0x89c0f2808c8dd3) (w 0x212e07b82c0811b 0x1fd2393c1570e4d 0x13341cf484d8706 0x213e26e8736899b)) (q (w 0x5da2e4c4a50b91 0xff429348518256 0xa8c394452789ee 0x154e2a986d50562) (w 0x5fa255c4ab1065 0x129434346d5825a 0x1ae603d86b88d0f 0x1102394c3f30a3d)))) (q (q (q (w 0xa64160435386a6 0xf5619983d49067 0xfd2429c1110dbd 0xf9c36f43f584fe) (w 0x14fc2e44855822a 0xfd62ab83f48b93 0x154a29ec1050a79 0xa043ef45538a96)) (q (w 0x13f623a84fc8fbf 0x1a2623b84790d11 0x7ba146c4430519 0x6a4120806d005a) (w 0x8340b381f703e6 0x163c2c4857b0512 0x7ca0f7c14503c2 0x15ec0f78167031e))) (q (q (w 0x63e0a281e10b12 0x69c0d7856b02cd 0x69e27e814508ea 0x4c016806d0add) (w 0x1a740fb8451041a 0x167c2ce863d0c1e 0x11d4091844303c2 0x340fb41af828a)) (q (w 0x63e0f0857b031e 0x3c0f7c33705cd 0x63c30a8451089e 0x16bc2f081af02d2) (w 0x69c221814508ea 0x13520d3c12303c2 0xb9a0d7c5010702 0x83619b85a50bbe)))))) (q (q (q (q (q (w 0x69c10681af0bc5 0x114422783370326 0x59c1a5818f0c2a 0x11d42328169004a) (w 0x3c2012c443028a 0xde422040f18a82 0x7dc400845082cf 0x12441418522831f)) (q (w 0x7de2af8854835f 0x692106c3af09cd 0x10f20d2c1e104c2 0xac04f424186a6) (w 0xeb204fc20b0412 0x10ba104c02f0066 0x1182105c4330666 0x3fc2b842838a9e))) (q (q (w 0xb9e14c84030b82 0x117c2b7859b0295 0xedc0368095035a 0x25634e84030b72) (w 0xcb433283090e31 0xbc41ee84730012 0x1fd41c983910cc6 0x197c1c187690f0a)) (q (w 0x254334814b8cb6 0x14b433384e90fe6 0x57c03d84030d2a 0xb9c16085cf0022) (w 0xae204ac0ff0532 0x1f407180e5004e 0x18041ea807f0192 0x82c1a483250b52)))) (q (q (q (w 0x173c2c8842f0866 0x7ca105c5d70c16 0x100c2e080950d8a 0xa6407f87790532) (w 0xd5c1da8420812b 0x1ff434042b98756 0x1fd434643258cfe 0xa2419283830296)) (q (w 0x13a43f9847702c6 0x1fd20a5c123023e 0x48c0a5868b109e 0xa6420186950cae) (w 0x47c2e7869d00f6 0xb042e8863d03e6 0x100c2e080ff012a 0x17fa04ac2e70532))) (q (q (w 0x52e1d8847f0bce 0x195c2a784610cb5 0x1b403780e282c7 0x2e42c6858680df) (w 0x4840b140b98102 0x6c429584ff0ada 0xa6429680ff01ce 0x13941d841638806)) (q (w 0x16941b1805c864b 0xe8c01485690b06 0x10c40b185f9064a 0x6c41a780b90192) (w 0xaac3d280e301ce 0x3fc037869b0022 0x14b40eb85910cd2 0x100c34a852b09fe))))) (q (q (q (q (w 0x11fc0a440298532 0x168425181250242 0x11ec0b5405d8c4e 0x186c2ca80e38252) (w 0x48c23e844c81cf 0x6ac0d680e70293 0x10402e8181093e 0x118c2d2833506c6)) (q (w 0x186c2ee857f0692 0x16941a780e48083 0x10421883cd0192 0x25c2b4856f0b36) (w 0x14b42e086230736 0x14ac27f84cb03ae 0x3fc03785870102 0xec400882990806))) (q (q (w 0x38a020c4e50bf2 0x60424f81ab0292 0x4840a5802c80bb 0x1742d084a3024a) (w 0x17fc2f285970bce 0xcd419883b10bf6 0x32421883490b52 0x8c01380e50172)) (q (w 0x176c2b180970056 0x139426580290082 0x3fc03786170022 0x14b40eb85910d3a) (w 0xa64201852b09fe 0x175c30782130c16 0xb042e785d10ba6 0x254173829901fe)))) (q (q (q (w 0x100c07f85c10a8e 0x82c16040238532 0x1a540eb82e70046 0x100c14c852d01fe) (w 0x9e22286a88047 0x2094181821708e1 0x1764160402989e2 0xa64011802d8c9e)) (q (w 0x65c261402381fe 0x2941d440418342 0x124004405d8716 0x5da037c70902fa) (w 0xf4a04ac17d002e 0x27204bc5a90c02 0x89c2c0409d8ace 0x18dc0a6839c8173))) (q (q (w 0x5418b40c98442 0xa22071c2f1072a 0x6540d340e5828a 0x78407281f30536) (w 0x167430b869d0c7a 0x48c2cf860f089e 0x872072c4750886 0x1152073c21b0fae)) (q (w 0xe7a010c4570042 0xdc0ad41218126 0x52e1f3843a8293 0xafa0adc1e50435) (w 0xec40641638c1a 0x6561e3827a82d7 0x65e2e385f70c59 0x7ca0d3c12303e5))))))) (q (q (q (q (q (q (w 0xf9c2d541d783c6 0x7b405086dc8417 0x5141074213870e 0xa5c14885ae84f7) (w 0xa6e04485b6852f 0xafc144816103e5 0x5862ec858f0af6 0x604f80010b15)) (q (w 0x145204fc1070389 0xc520e2c263090a 0x564237428986ee 0xa84152818a8557) (w 0xf2192c21d05cf 0x9740eb403d80be 0x33c065806880bf 0x33e154853680d3))) (q (q (w 0x3c20ebc4d708a9 0x125409d40f18962 0x276036809c84bb 0xcc633081110ca9) (w 0x115a199c14d0561 0xcde0978335891a 0xd26097848d08b5 0x1b6c3a981db0ded)) (q (w 0xd3e221844e8697 0x95c10d80e90dd1 0x326064818b03d6 0x3a628b84cf03e5) (w 0x62a12bc1dd02f9 0x2e21a9c1cb03aa 0xab40c540b98266 0x74c06442ad8566)))) (q (q (q (w 0x32615482db0392 0x74e25281d50981 0x18a2159c1e51091 0x1d321b1c84909be) (w 0x9b21bcc1db0852 0x12240eb426d8abe 0x4fc0bb41d78f8a 0x1c0c1b14381812a)) (q (w 0xe2e205832c86c7 0xc5a1d1c79f05bd 0xdd2176c37105da 0xdd60f28281064a) (w 0x95a097c12f0b7d 0x12a423642578096 0xede2aa87c48763 0x203a1e6c0451081))) (q (q (w 0xbac22d43d587da 0xd44187442f8916 0x221a8c31b063e 0x1ab440940398072) (w 0xdcc264444d88ce 0xec61d8818a88a3 0x8ac1a585030191 0x195412c86968193)) (q (w 0xb8413781cc88bf 0x43e153810f05c6 0x73610d857d01cd 0x131a137c49b0015) (w 0x97422c4461894e 0x4e422c425d88aa 0x20d419642f385e6 0x1154282879f05d6))))) (q (q (q (q (w 0x1224390879509ae 0x119625887cc88c7 0x14223dc4790cc5 0x1192028c0d500a6) (w 0x3563a9827d0546 0xa8e115814d0701 0x11820e9c49103a5 0xf8428f438186d2)) (q (w 0x1196248818a88c3 0x135c28387830a46 0x129c235447d8a3e 0xd3e23a834e88d7) (w 0xb0423fc6450b81 0x1482245c2950e62 0x62a1f0c50507c2 0x123626b85070f06))) (q (q (w 0xaca23fc47f0ae1 0x11d414642b3844e 0x82e086820a851b 0xd2a136c11504d9) (w 0x150c064434b8456 0x9609180248193 0x3c63ae80f10a35 0x147c291850708c9)) (q (w 0xda425784c688cb 0x9041f4838a892b 0x9061f6810d07aa 0x9630b85650049) (w 0xb021c5c22d0aa1 0x41432943d588fe 0x19dc239867887db 0x11dc341447f8d12)))) (q (q (q (w 0x11dc33244a38cea 0x11ec32b44af8cae 0xf64205843c88f7 0x132e1b388288963) (w 0xad226ac3070011 0x74e29f85c903a6 0xad633184730cc9 0x11ce10887610315)) (q (w 0x1b0227ec5f10ccd 0xe141964501870e 0x97400e87c28a37 0x97622282ef0e6e) (w 0x148604283870df1 0xc1c05380430079 0x8b4277403d82b2 0x9fc08186528087))) (q (q (w 0xa9c08782dd0ca2 0x9fc171410381e6 0x3e407e86530ca2 0x3f607981030caa) (w 0x131a081c0d50d69 0x741ca410f8952 0x43a16ec2f90bea 0x1b7c23e875305ae)) (q (w 0xb8e2ac83e506ee 0x194a17cc7f309f9 0x23c1c844ef8e52 0x14141c2863b0fd6) (w 0x13a412e847a8a6f 0x13f417c866104bb 0x2540d0813e85f3 0x60c14f453f82ee)))))) (q (q (q (q (q (w 0xf741f7832c8307 0x1aac24d84cc853f 0xbec30384710d36 0xe861fe83a10866) (w 0xfbe36f80ed0d75 0x7b431487eb09a9 0x1b7a266c4df09c2 0x4b40bd44d587ca)) (q (w 0x2840048215055a 0x155426a417b814e 0x35406444d581e6 0x150420b80f08193) (w 0xfbc32a40d58a06 0xf5414782990446 0x96435d84cd07f2 0x196c0a9855508fa))) (q (q (w 0xbe432c84d507ca 0x3c40e9866a81e3 0x3c632e865b05f2 0x3c40e9c7f30cc1) (w 0xebc171866081e3 0x86c1c682e687df 0x1bc1d081ed06c2 0x19842ab81db01fa)) (q (w 0x19ac115815305c6 0x3261f783970192 0x87c0f681db00dd 0x3c411580c90122) (w 0x32617c865b02a6 0x196c06482830ccd 0x13d429540c985f2 0x163c285864f04b2)))) (q (q (q (w 0x3f63fe866281e3 0x1942141c4eb0ccd 0xf54079810102ce 0xe64120865304be) (w 0x784311882d0caa 0xa541d7866107ca 0x14843f5800882cf 0x147c32983cd09b2)) (q (w 0x1b8412c825f023e 0x59c2e1863d102a 0x59e1d7866107ca 0xf9406a845f0d79) (w 0x19ac2aa816681ab 0x9741d7866101aa 0x8ec14183af0cc2 0x32433382070cba))) (q (q (w 0xfa419640d58cb2 0x195419885310962 0x3c20b3c559084a 0x59c31a8405053a) (w 0x15641f281030cd6 0x74c06a86590192 0x97c27740c98cce 0x13b406440d584b2)) (q (w 0x1f72064c0c90a9e 0xbd419640f189b2 0xe4418385fc8207 0x220b3c31d063e) (w 0x6426e83870e92 0x660b38391072a 0x20b43f681650e1d 0x2020b3c3fd052a))))) (q (q (q (q (w 0x3f2040c5630b0e 0x48207ec11f0246 0x11ac196412186fe 0x13741c282e90477) (w 0xebc33086330f86 0x32403d86670506 0x2741bf839e8193 0x17c4064409d8102)) (q (w 0xcec1aa832c8193 0x17ac35c81f88483 0xa0e2d8862a84bb 0x1fd20b1c163034d) (w 0xb8e24482ef108a 0xbd61ee8385071d 0xb6a17cc1db02ed 0xcb219dc1db0462))) (q (q (w 0x4ac0fe43558802 0x26432a41fd8462 0xe3611684f286ff 0x40a1ccc3f30ff1) (w 0x75e3e281d70a0a 0x14ca1cfc80103f1 0x13843ef43a18812 0x11921e6c3e50c66)) (q (w 0x20e40c543d58ea6 0x135c283812f06a6 0x23a097c1d70912 0xdc421c41d780e2) (w 0xfa60d7847286e3 0xe021f7c08b0ca5 0x9e4010445f837a 0x1f1437184d704fa)))) (q (q (q (w 0x128c27440218912 0x486090808084fb 0x32e06680cb03f1 0x20ea066c0110101) (w 0xbbc18c436b86d6 0xfa40e5810e8633 0xe1c0438390821f 0x141424a842288cb)) (q (w 0x1bcc35f81cf0222 0x11f623f84e888e7 0x1f0213ec7f304f9 0x122413e83e501e2) (w 0xcc18a40f188fa 0x29c111447f863e 0x12c612f884a8947 0xcb2266c2b509d1))) (q (q (w 0xeda26ac36906e6 0x74c2aa83e5025e 0xc7a078c4cd01e2 0xa842d1412f82e6) (w 0x1ddc3c18210876f 0xf3409e84dd047a 0x15541f281af0c66 0x5660ac84a2827b)) (q (w 0x43e2aa8377021d 0x56e0a9822702b5 0x3c2087c3e5021d 0xc1c37641af8192) (w 0x4f426381b308e2 0xddc1f484730952 0x13942aa86df0d76 0xe5c0d7810f07ca))))))))) (q (q (q (q (q (q (q (q (w 0x202078c0f103a6 0x4142a3406d80da 0xe0c1d3410f84be 0x6be2538756827b) (w 0x1020d9c3830d9d 0x61419383730966 0x16941e480808083 0xf5c21d40818ad2)) (q (w 0xf6435d42118816 0xf361158704874f 0xe9e2ac8407074d 0xfa63ee84470a6d) (w 0xfa21d3c3a70cbd 0x1bcc1d380c9070a 0xe9e2ac850507b2 0xe9a067c409019d))) (q (q (w 0xe662ac85050732 0xe2e1c580f10ccd 0x1e143d087190011 0xe641c187ff1032) (w 0x1d4a1c5c38b0cbe 0xb2611582c90e0a 0x1edc02e87b30011 0xd9e206836705fa)) (q (w 0xeb41d583bb0841 0xe9e27087908733 0x173a04ec1210139 0x98401141218f1e) (w 0xf660f5879e8777 0x5d21f4c0e705c2 0x1c4058412d825a 0x10261f1849682eb)))) (q (q (q (w 0x10861f1855f0dbd 0x7842da80250b75 0x11ce0888738804b 0x173221ec3d70879) (w 0x101c2e64497881a 0x138607d85768947 0xe4425c84dd0015 0xdc3a244ef8032)) (q (w 0x13d60f282250e9e 0x18f435086b7034d 0x41e08382848a07 0x3a631e86a101d1) (w 0xa163fa82ef0fed 0x151a283c41b1085 0x135418f450b84c2 0xc961ce83248a3f))) (q (q (w 0x35a1cec3d70659 0x1ed206bc07100ee 0x44c21d4531870e 0x92c06e411387ce) (w 0x40416240dd81b2 0x101c421424b84ca 0x40e20d81028877 0x14a2299c3df0721)) (q (w 0x1aac0408805069a 0x173c008807d0056 0x142c2b887a307a2 0x78439886a30582) (w 0x206132829509ee 0x1142132c54909f5 0xcac1fb44518926 0xa6439944fb864e))))) (q (q (q (q (w 0x14de3d083aa8a17 0xe0c40c86410836 0x16e42e745418156 0x151e3b787b88a87) (w 0x2a2a8c003011d 0xf6416d45558e96 0x65e0cb869487b3 0xe522acc3730f91)) (q (w 0x100c36143138626 0x9ee149827a8ac7 0x87a2b2c30d0755 0xf522b3c1ed014a) (w 0xc0418c43d58aae 0x1c40044319808a 0x16ba2b4c8090c82 0x1c2a841ad835a))) (q (q (w 0x306060875e8aa3 0xe0c3f585690de9 0x15ae14a809e8ad3 0x15b617887711049) (w 0xaaa11bc105046d 0x85c1974577860e 0x88a10bc1e503fe 0xcbe0ab87270372)) (q (w 0x15fe1ac87510659 0x116422b83430475 0x11bc2bf846c8477 0x7941c384e30a1a) (w 0x7ec11d4343888a 0xd0c10b80710d26 0x94c126850d04a2 0x794222838709c6)))) (q (q (q (w 0x55c3e7818a842f 0xcd211dc217088a 0xcbc10f818b03f6 0x8ec10b81e500e2) (w 0x68c101424d888a 0x9341d8813708ae 0x79422282170476 0x15dc17980088407)) (q (w 0xaaa101c203088a 0x4dc05d4217861a 0x2d205dc2e70562 0xf7c2a840b5815a) (w 0x4de1c28393071e 0xecc0d5833900e9 0xafc23387bf069a 0x1744321852b0a52))) (q (q (w 0x16d431e857b0d56 0x13ba11dc26109ee 0x3a40fc83c500f6 0x1a5432786490af6) (w 0x9362ad866107fa 0x98c15f81930a29 0x94e15283cc84a3 0xdc20fec27503f9)) (q (w 0x1424067426387c6 0xaae1c484a2819f 0x118a05dc2a50175 0x614151430d8aae) (w 0x862ab80208547 0x2142028c0f500a1 0x54c0ad82e703b6 0xcbe1bb826481eb)))))) (q (q (q (q (q (w 0xcd60ed822b02ed 0xd0e2a485090741 0xdc633584ab0659 0x145a132c53504c9) (w 0x20ca1c4c4f90766 0xb9c10d43a18a86 0xc2c0d7421b844a 0xd141c28009065a)) (q (w 0xc2e1ca83930a62 0x94007800d031d 0x514072823f02d2 0x36091844303c2) (w 0x62a007c0851045 0x9626f81eb066e 0x15c2072c40b0879 0xf6c1e1416983c2))) (q (q (w 0xf5c3ee40bd817a 0x4cc17c418f870a 0x12436a41eb8462 0x4d609a817e85f3) (w 0x15520bfc7550af9 0xc5a19bc545094a 0x79410f431789aa 0xb9c0ed812c843f)) (q (w 0xec6183878a825b 0x39a17bc2f70729 0x1243d443c38e0e 0x193c2ec856a879b) (w 0x13743e587f687b7 0xf6e1ed8812887b 0x214a22bc2951079 0x155c1d144598abe)))) (q (q (q (w 0x94c012821c8747 0x4d60248134804b 0x992129c2b10cb1 0xddc1bc426586ee) (w 0x9e613c865886f3 0xaae15584970659 0x1d9a231c3df0b79 0xf8c17b40b7816e)) (q (w 0x22604486b085ef 0x27205ec40b0179 0xc0418a409d8022 0x7ae19981ea8603) (w 0x4d41e682f90931 0xe2c11581db0fca 0xc92199c3770abe 0xb9c3b6822102fe))) (q (q (w 0xa2c12480e682ff 0xf640e640e78eaa 0xbb400a82f6839b 0x103420383a5065a) (w 0xe2c2af826d02fe 0x8861a2849882ff 0x9262af82d70fc9 0x131a145c3030f65)) (q (w 0xbb61bb83670966 0x1c2c17bc40d0279 0x10341af43258966 0xf5c21c435f85fa) (w 0x124c1af832d080e 0xa940318325098a 0x45c16882e70552 0x11cc001873f039a))))) (q (q (q (q (w 0xccc1bb828b0abe 0x68c19284c480c7 0x157c17382a5058e 0xb5c1f442c786ee) (w 0x92417042d7839e 0x5fc35d42498abe 0xe2c2af81a30442 0xb1c16b824882ff)) (q (w 0x136c1e142498abe 0xaa4207854d0a72 0x187400a827285af 0x68c0bf80e70272) (w 0x9b41c581cd0492 0xccc1bb828b05ae 0xb1c03140e78abe 0xccc2af82d701ce))) (q (q (w 0x1312031c3770516 0x1104259832d068a 0xb3416786af0876 0xa2c2af8215054a) (w 0x157c17640e786ee 0xcb209cc3770516 0x1cf439d844107d6 0xe7208ac55f022a)) (q (w 0x5fe2af843704c6 0xddc145855908f9 0x5fc35d8407065a 0x4543aa82df0666) (w 0x8941c5813906ee 0x39e03180e70abe 0xcb208ac2fd05ed 0x1104203813987c6)))) (q (q (q (w 0x18c07382d9087e 0x18e2af8377022a 0x103c06782630659 0x18e2af811500c6) (w 0xc3a073c1d908a1 0x11640718423067e 0xc9c194826307c6 0x18c00183770abe)) (q (w 0xe5400a884681c7 0x5fe178832d07ae 0x1f8a0d1c2ff0511 0x1c3426382d105b2) (w 0x1cd41ac843f0222 0xccc00183770abe 0x1ecc178817f0346 0xed4220411186ee))) (q (q (w 0x38c088417f887e 0x104c196406380c6 0x33e2af82a9019e 0x12bc23d82ff035d) (w 0x1fbc33140e389d2 0xe04214866505de 0xcb407181db0e9a 0xcd2071c3770abe)) (q (w 0x6140d084b302a6 0x76c3a687e50932 0x13a2088c55f0716 0x63c08881a188f6) (w 0x1262067c0cf0656 0x33c0714111830a 0x38e21d832c819f 0x1e820c2c3670ee2))))))) (q (q (q (q (q (q (w 0x6be05287190876 0x33e0318185019d 0x2c20c2c3830f79 0x1c40eb842309ea) (w 0x98c1f186d908b2 0xca4193855f03ee 0x23c1c387bc8163 0x1b6422c84230e9e)) (q (w 0x2c40fb826307c6 0x33c1938329030a 0x1bba031c55f00c6 0x7ac05c40b18456) (w 0x11ec07a82b48173 0x2943d740cf844a 0x83432f876d015a 0x80c05c80bb095e))) (q (q (w 0x2941ba40b98cb2 0x1e9c3c280090dda 0x33c106865f0706 0x149432c82250172) (w 0x1f8205cc0630cc2 0x2ee16d833b0a6a 0x3b408d837b098d 0x152c2a987750e9e)) (q (w 0x9ac3cf8277044a 0x86c33582b1036e 0x1d12067c1e504ea 0xaa42a584f50176) (w 0x18c05c80cf0cd6 0x2e632c81e5044a 0x1f1c264837b0235 0xfcc150879f054e)))) (q (q (q (w 0x155c17384910a46 0x85429b865e8177 0x1e7c22880f10176 0x147428284d90542) (w 0x18c2ab82e70922 0x11f205dc2a50ea6 0xc342ab80bb0162 0x3b6078867c819f)) (q (w 0xfcc2a080770185 0xf5432f83b9104a 0x30e0f880c9076e 0x155c06187970315) (w 0x11ac073832c8187 0x30c26b8505091a 0x30e2ab80b9019e 0x3ac01a837b00c9))) (q (q (w 0x137c0dd84c70446 0x1e0c25481570702 0x73c0c483a308fa 0x155c05d80b10186) (w 0x32432f4035861a 0x12a40ab84710606 0xd43a9847d03e2 0xf7419640658172)) (q (w 0x1942ac84950042 0xd43a981cf0aae 0x2540eb82e28043 0xd2c164814d0546) (w 0x1d4c0e780210456 0x2e40f8803504fe 0xf2c0ca40218aae 0x7ec18587d2806b))))) (q (q (q (q (w 0x11143fe82ef05e6 0x12d4408406589e2 0x2e222800b09da 0x2c04ac8070cc1) (w 0x6640ce81768017 0x2ee05485648163 0x972061c22d0cb9 0x140a067c1230c7a)) (q (w 0x1922067c0cf078a 0x42c32940e78a06 0x10d41ff83cf0caa 0x1b2a075c0f30866) (w 0x12e43ec40f589ba 0xa6276856d0052 0x130a085c6250cb1 0x98407341118222))) (q (q (w 0x198c32f80c30a4e 0x1bf43f540e78cae 0x129c18484708237 0x137423586fc82af) (w 0x13c2044c0890fe2 0x196a061c65b0186 0xa432d41898c4a 0x220cac65f0053)) (q (w 0x194c01e82130112 0x190c083871d0ca2 0x195c31e857b0ba2 0x195413084f1045e) (w 0x13b42a786690776 0x2540c486590186 0x9bc073403d8cb6 0xe541c983c509ba)))) (q (q (q (w 0x1ec01480950016 0x19a4130803d03f2 0x3f406184ed0a9e 0x196c278822f0cae) (w 0xd02014c1890cb2 0x28410980790782 0xa41788009070e 0x69c03d81df02b2)) (q (w 0x1954147803d03f2 0x3f41dd8261049a 0x65433486630cae 0x62432c84f1045e) (w 0x196c04a84250016 0x19ac06184ed0a9e 0x19aa005c4ed0a8a 0x98440a40298f3a))) (q (q (w 0x11c4120831c807b 0x26c04e40798636 0x7cc0fa8467085a 0x1a8406282c1105a) (w 0x192c2ec858f0af6 0x8c119864f0c92 0x19ac1fe82951026 0x98400581e10f3a)) (q (w 0x139436682350cb2 0x1bec007408982be 0x46c2a380090836 0x50432980bb02ae) (w 0x8c0d2853d0caa 0x1e7433584f7052a 0x984044865f0706 0x57c27286cd0016)))))) (q (q (q (q (q (w 0x19a2044c2350cb2 0x254044809d8be2 0xd3403a408989e2 0x30e0f081608177) (w 0x6040df8163090d 0xd342e580750c3e 0x201429483b30672 0x190c32784670a2a)) (q (w 0x9840f084f70186 0xf3c1f7839080eb 0x30e32f8383078a 0x14ca062c80b0cb9) (w 0xf1400c40e7870a 0xdec350808b0a26 0x14f432886490ca6 0x13dc1ed88130472))) (q (q (w 0x1e7433584f1052a 0x31432b8095057a 0x197c044800b040e 0x3bc035811c8033) (w 0x1e6419b84c1097e 0x2542128545094a 0xd52035c0c5057a 0x171439180e70282)) (q (w 0x4242c7808b0caa 0x194432786590ca6 0xf6c40980750a7a 0x1ac335829509ee) (w 0x31432b809508ba 0x6a035c0890016 0x77c12c80b30116 0x26431182c10b26)))) (q (q (q (w 0x14f4329865500b6 0x163c2ec829509ee 0x130a00dc8130c9e 0xcb4253840102de) (w 0x13c41bd87230762 0x22c005820708c6 0x12a40e8877a8133 0xf6c328809904e2)) (q (w 0x6c27b853d0ca6 0x195c14a80750cb2 0x314240806b08ba 0xa40058089012a) (w 0x6632f84490032 0xa5403a80650cb1 0x198c22286870cd6 0x2c22e86570032))) (q (q (w 0x19aa00cc0c50112 0x2c1478295066e 0x1efa00dc0c5012a 0x3d437f4065849e) (w 0x83c048800b040e 0x1dfc0e282830286 0x2c22e84f70a52 0x1a7404486570036)) (q (w 0x1a8412d85cf0d56 0xe5c06180c50ba2 0x522035c0950032 0x200c0b5816f0222) (w 0xcb4253815706de 0x1944045879101ce 0x1ac29e809f0ca6 0x13c41c1866b09ee))))) (q (q (q (q (w 0x22410386570f3a 0x31404a85110016 0x1ae224801b0032 0x196422e80750cad) (w 0x224062801b00d6 0x6e3ce866b0016 0x22410388310cc5 0x27400d80190016)) (q (w 0x6601884708017 0x6e017803700f1 0xc627b82950a79 0x15ec309864300c9) (w 0x19613081f30b76 0x196a035c2350cb1 0xa542b840758eb6 0x4bc217407983c2))) (q (q (w 0x1962044c37305d6 0x1d0c32c409984ee 0x28e05183ac813f 0x1962045c08b0cb1) (w 0x133c2b840b383d2 0x30e12f853d020a 0x3be0bc81fb02f9 0x196207ac12b0cb1)) (q (w 0x7fc32c40fd8402 0x44611486588213 0x196208dc2750cb1 0x7c4047411d840a) (w 0x21e0438658811f 0x1962095c1fb0cb1 0x4c432c412f8462 0x50e11386588263)))) (q (q (q (w 0x19620a4c1e50cb1 0x4cc32c415783ce 0x5660f882388267 0x4fa09dc1f10275) (w 0x1d1c32c413f83e2 0x58e140865882c3 0x19620b5c7650cb1 0x1acc32c40838106)) (q (w 0x6263d6865882df 0x19620cac1f10fed 0x1bb432c41998f4e 0x2360468658833b) (w 0x19620dbc2b30cb1 0x7f432c41bb85e6 0x7160f8853e837f 0x3220adc15b0cb1))) (q (q (w 0x7c40eb40c983e2 0x73e2328658839b 0x196206ec1f101b9 0x1bac32c41d18a62) (w 0x4de0f8813683af 0x19620ecc1f10aa1 0x86c32c41df8406 0x79e10f865883cb)) (q (w 0xa120f4c1f10879 0x1d8c32c41eb83e2 0x3be077865883e3 0x6ba0fbc7f10d49) (w 0xe0c3f541af8366 0x6bc1c187850012 0x6ce3f581cc835f 0x14da0fdc3830c82)))))))) (q (q (q (q (q (q (q (w 0x2be15580af0876 0x7f60c281af0706 0x61403886af01c5 0x20840cc800881c7) (w 0x38c0fe841103f6 0x2bc1bb820a81c7 0x6bc1c180e3010a 0x2be1c18391030a)) (q (w 0xf8c1eb81150659 0x2c40b040af815e 0x29c156817b0012 0x50c0db815b0142) (w 0x97c3d140a782a6 0xce424340b183c2 0x38e13085170f7e 0x116a08ac1450349))) (q (q (w 0x3e42b1415b8266 0x586059850081f3 0x15d20bdc33d07ed 0x197a0c2c269079e) (w 0x113433541a58fe6 0x202c3ce80750cba 0x19a4333865304d2 0x1d61bb865f0cc2)) (q (w 0x1d40d2c1a50cc1 0x5402681cd075a 0xe141da83dd0fea 0xddc1bd8369065a) (w 0xbbc18d8315067a 0x7340124075878a 0xd2411582e7026a 0xdc2012c1db05de)))) (q (q (q (w 0x152c2568559076a 0x15ec321871d0cd6 0x76c012865b102a 0xbbc1a4826900f6) (w 0x146438a86e0804b 0x121c09480e10306 0x14c027843107f6 0x16642d981c700ce)) (q (w 0x16c42d085a70c42 0x6a40c882430b5e 0xb14061871101a2 0x12bc012865d07da) (w 0x182437284e908ee 0x19940c2853b0ba2 0x1ec1e2844904d2 0x206417a832c804b))) (q (q (w 0x19a4027c83705de 0x21341818653004a 0x9603a87f30cbe 0x1982029c3e501d9) (w 0x157c1bc4067804a 0x1fd400a804c8187 0x30c21f81e9022e 0x18141bb82ef0e6a)) (q (w 0x7a43fa404d8abe 0x30e1778049002a 0xb04028828f003d 0x194412581010382) (w 0x1b942e884af0096 0x197429d857509d2 0xd5c1ad8269009a 0x194c03d83470346))))) (q (q (q (q (w 0x1cc038832d0cd2 0xf8c0618009104e 0x14c0338605031e 0x9403a83c505de) (w 0x1360578660803f 0x199a00fc025003e 0xc7c22d84bb09da 0x21341778015003a)) (q (w 0x740e683a8803b 0x4ea00ec383109a 0x1e7427880410112 0xc7c00b8667085e) (w 0xed41fb817b085e 0x2bc181804f003a 0x7600f807505de 0x12fa00fc01f0ccd))) (q (q (w 0x201c27d84890a9e 0xd44187831106b2 0x1d400e801f0016 0x18141fb401d85de) (w 0x7ac26e80450ea2 0x76409b87f505c6 0xe177801d0006 0x13741c382dd011d)) (q (w 0xbbc001838f072a 0x11440d832c8007 0xe140ca80090ea2 0xe3c14d800f09ba) (w 0xc62007c00305de 0xcb40ca800906d2 0xc0200ec2ef070e 0x1fd200fc32d06d2)))) (q (q (q (w 0xf7c00f801d0d4a 0xbbc001800f07e2 0x74061851e803b 0xbbc001800f07be) (w 0xc0e880088007 0xdcc23f400f85de 0x13740b7401d803e 0x74007401f8376)) (q (w 0x3e001801f05de 0x199c00ec27d0cbd 0x1734222818f004b 0xed40e8801f0012) (w 0xe141778003071e 0x4ac22d4041801e 0x13e27684f10976 0x1040ad84bd01dd))) (q (q (w 0x11fc02780330076 0x1fd40e8801f0012 0xbbc001800f070a 0xc6c02280248067) (w 0x11142e6804f0066 0xe3c1da87f5031e 0x3c004847f070a 0xbbc00181d1003e)) (q (w 0xc14104831a804b 0xc1c00c881e8067 0x13cc0198667003a 0x4cc09584b70976) (w 0x11fc012873708aa 0x243fa838f076a 0x7c007818f070a 0xe177800303a2)))))) (q (q (q (q (q (w 0x22007c3770295 0x106428480bf105e 0xa64016401987be 0x191c38f401d8d92) (w 0x1b64108832c803f 0x9640eb806e804b 0x3ec270801d037a 0x29c32a82570ca2)) (q (w 0x13a423d814302a6 0x9200ec65d03be 0xc26640258996 0x19ac334801d005b) (w 0xc15a401d81e2 0x6dc046801e8067 0xcc0ef847b0286 0x10c333401f8292))) (q (q (w 0x68433340218042 0x6fa01dc22d0456 0x71426440418292 0x3ac15a836102a6) (w 0x193430583af09ce 0x8cc329872b0d2a 0x54c2b3806e8087 0x124096404f856a)) (q (w 0x1992028c5670012 0x8640a983ab0e82 0x13c3c280510282 0x104021865f0706) (w 0xec33182e703b6 0x100c34a864b0c32 0xa9c32a80630cc2 0x19ac0108669051e)))) (q (q (q (w 0xe3433381a10552 0xcd40cf80d68083 0x54c329836300de 0x11ec15a823305f2) (w 0x19a41d784e70172 0x1982021c66b0cce 0x1574333804300c6 0x199a021c66b080a)) (q (w 0x1042ae804f899a 0x20ac25c831480a3 0x1b2c2b683030432 0x10c32f838300a2) (w 0x10416582d305aa 0xaa4173828f0076 0xc01082a70caa 0x13a422e80328043))) (q (q (w 0x7400f865e8077 0x130c0ee8650803b 0xd940fc837700d2 0x198404b85ef08f6) (w 0x109c2d684490896 0xe2424083390f02 0x161429587bf08ce 0x17442ea86ab0d42)) (q (w 0x6c425082bf0b9e 0x98427b81810356 0x1f44331401f8936 0x10608f84810896) (w 0x15e432180c70489 0x17c40b80410f7e 0x32a021c26103c6 0x1efc23380e30896))))) (q (q (q (q (w 0x19242ec86a10582 0xd34310852b0c9e 0x13dc02182830b62 0x10e11d82610cca) (w 0xfe4215800f0cc1 0x18e407986ab0a56 0x13dc02087bf0af2 0x10b41e9400f84c2)) (q (w 0x19242ec80e90582 0xd34301852b0c9e 0xa0c2d883210646 0x10c329800f00be) (w 0x7c130866509ee 0x114a021c4eb0476 0x18fc32b8611004e 0xafc12881c30326))) (q (q (w 0xce41a68096804f 0x3a429587bf0712 0x173c2e886ab0d42 0xf9c1ca82e5004e) (w 0x126c13084f70ca6 0x2ec29540278cc2 0x142c35583c907a2 0x13dc25880f70b9e)) (q (w 0x1ec013405184c2 0x3c0f981f909a2 0x19541dd80510ca6 0x7c021818d055a) (w 0x13ac11d82610cca 0x197429284e9003a 0x3e01d828f0042 0xaec1df824701b5)))) (q (q (q (w 0x130c1ae81b9065a 0x3741be80590226 0x37c07d81870ca2 0x9200fc0f30cba) (w 0x194c00f865506ee 0x7e4065866100f6 0x120402083c5085a 0x1efc23381bd01e6)) (q (w 0x176435082bf0582 0x3c294864f0c92 0x7427582610476 0xa3c01d866509d2) (w 0x1494010865d0a22 0x17a428b400f89ee 0xcbc18181a4803b 0x11ec0a983530efa))) (q (q (w 0x19ac15780330006 0x472007c4e9001e 0x7440a401f8132 0x1f5200ec63d0d42) (w 0x1c4c32b40218de2 0x46008806c804b 0x9e32980f70ca9 0x792019c05b0cc1)) (q (w 0x11d400640418292 0x10e0ea8656801b 0x195a028c0f50cad 0x76c32b40538392) (w 0x16e117865680b3 0x195a02fc22b0cad 0x77432b4067825e 0x1b60b6865680d3))))))) (q (q (q (q (q (q (w 0x195a037c1cb0cad 0x11432b404b8096 0x1c60988656808b 0x195a039c1430cad) (w 0x53c32b4075829a 0x2360aa86568113 0x195a04bc1530cad 0x5c432b40498092)) (q (w 0x2e60b98656814f 0x195a05dc1510cad 0x5dc32b406b80d6 0x30e0be8656817f) (w 0x572063c1790cad 0x57c11e40cb82be 0x35e0af815881a3 0x36e0348097018d))) (q (q (w 0x5c05c85670011 0x2e602f8024802f 0x376282827f08c1 0x10e021806f0315) (w 0x19a200fc08b003d 0xf5c09c406f81e2 0x38e37e87f081c3 0x5a200cc83f0032)) (q (w 0xbc3ea40e98526 0x1f9c004402f860a 0x16c27840398072 0x8740da80ca80b7) (w 0x3ae0f680a50ace 0x1c5c2428125089d 0x102076c267090a 0x10608d825300ea)))) (q (q (q (w 0x1d60f6808f074d 0x39607284150659 0x3be20486310fd1 0x66c072835d0845) (w 0x396210843f02fe 0x1cc05d80ad03cd 0x286050822280e7 0x15ca056c08d018d)) (q (w 0x95415b879b0086 0x15241a184a5082e 0x199413d865c8087 0xfe130803e8177) (w 0x6437887010f41 0xb2063c83f01c6 0x1fec331402d8ee6 0x44e40c866881eb))) (q (q (w 0xc18a83030999 0x106419682e906e6 0x3d2016c02d083a 0x7dc0e640f58006) (w 0x6c024833d0626 0xc0c412831b062a 0x97c03c401b85d2 0x640fb872480f3)) (q (w 0x45e1c187890d32 0x1dc403d80e90cf5 0x6419687d50e46 0x3fc3488699018e) (w 0x192200cc3830046 0x199a00ec6d3003a 0x123c00440298052 0xe0c3368671010a))))) (q (q (q (q (w 0x1fac02d83f9003a 0x9841c185690dea 0xf3c01483bb09ee 0x13f43348667078a) (w 0x19ec1098020803b 0x2094348868f001a 0x64339876f022e 0x19bc00187f10d16)) (q (w 0xe7c146400d84c2 0x107c08140198246 0x1e7433583bb0caa 0x1ec33280190cc6) (w 0x15a43ed86f505ca 0xf3c006800b04c2 0x199a006c01d078a 0x360068019813a))) (q (q (w 0x1c075401d812a 0x48416040298016 0x34057868480f7 0x6cc1c8400d803a) (w 0x199c00680c4803b 0xcac17e8316801b 0x31e071804905e2 0x1e143d580e30011)) (q (w 0x2071c3830426 0xf40f0807d00fe 0x190c0a3858f0af6 0x204233852f01ee) (w 0x60f0825f052a 0xe6203fc08d0185 0x193c200858f0f62 0xc0c234869f0282)))) (q (q (q (w 0x2074004408d853a 0x3ae12f845681d3 0x143c1de80cb0445 0x5404780750c76) (w 0x141c196834100aa 0x2ac3d580e30c82 0xc22384ed0be2 0x13c406b87850016)) (q (w 0x4200ac3831016 0x14bc416823f028e 0x196c0f08001007a 0x19941cb801500b6) (w 0x190c2bd858f0016 0x109427b82610a2e 0x17c433483bb0caa 0x134335880b0cba))) (q (q (w 0x199c3ce8667001a 0xc07780e48003 0x14b2006c55f06ee 0x13fc355856f035a) (w 0x49c092807d0056 0x122c058807b0b9e 0x97c075810f00f2 0x4614a81e1020a)) (q (w 0x196a00ac1010101 0x22015c66b0102 0x2201ec049008a 0xbec1bd80470f1a) (w 0x7d4066823e808f 0xeec334404983c2 0x1aac373404d8caa 0xfc24185b5078e)))))) (q (q (q (q (q (w 0x197c1fe8065034e 0x48c27b82610002 0xd428185f2807f 0xfc26981e3050e) (w 0x432f844301da 0x127424f84f704c2 0x199c36684f0807f 0x197c1fe866a80cb)) (q (w 0xc33140758002 0x16e02d865a80f3 0x26c327857b0091 0x440b388050126) (w 0x432f866b00f2 0x1d400c806504c2 0x199c3ce866700b6 0x197408a866a8023))) (q (q (w 0x202c333800b0cca 0x11c01f40498cce 0x84c08387bb0ca2 0x33c32985d10c92) (w 0xff427b8475046e 0x19ac03c804d0cb6 0x197c288800b0cca 0x199c06282610002)) (q (w 0x1e7400880190092 0x25433340118cce 0x199a008c011007f 0x10b403d4049818a) (w 0x19a427b8261089a 0xff402d84fd052a 0x19ac02480110cc2 0x46000865f0cce)))) (q (q (q (w 0x460088425007d 0xa341a7801303dd 0x119c38d863f0c22 0xa4414b80350bc2) (w 0x3b432485270d2a 0x48c2218475019e 0x6403c84f704c2 0x44000865f07fa)) (q (w 0x199c00586650092 0x1e7433380950cd6 0x137c05a40018cce 0x2e405f8017042e) (w 0x4604b805900be 0x107c20d801b0659 0x2f419640138ee6 0x1b6426586a70a36))) (q (q (w 0x133200bc10d07ce 0x134009c0030026 0x4016866b0a22 0x200cc0af0cc2) (w 0x78404640138026 0xb433580110cb6 0x133432a86610002 0x197405780030002)) (q (w 0x4632f80130032 0x19ac01180130ca9 0x2bc3308001005a 0xa7c00e40138cbe) (w 0x13341c188250702 0x6e00080030033 0x3741ea84950659 0x761fa855707e6))))) (q (q (q (w 0x197402c85570036 0x197c00886690026 0x155c18680188027 0x194c12f865d00b2) (w 0x197c00886690002 0x35200cc01304b2 0xcb428283e10976 0xf4378831d06d2)) (q (w 0x19a408980c70a42 0x16400e401b84b2 0x4c00c801b0cba 0x4632f80110cd2) (w 0x107c40e80a30011 0xf7414f82f10f42 0x4e1c186f50726 0x17b200cc1ed0141))) (q (w 0x6e01e88470eb2 0x6604b800f0031 0x12c1b580550659 0x5407986510422) (w 0x196c1bb85250056 0x324334801b0032 0xac0010022 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,983093),(1,229),(5,2040039),(6,1135030815518367904),(7,105015642398841),(8,5771796520),(9,1139528916916232340),(10,571996306093835618224471080989),(11,123705729720468),(13,127008693698600),(15,869295894159401012),(16,118207567511684),(18,869295894293446696),(19,86871888109601),(20,9187446923794593243177),(22,17114521721),(23,14429528199),(24,4686035998006323896349),(25,123155906043937),(28,7932928714643803881604),(29,991335),(30,9799016488),(32,869298644212678696),(33,1148544913673281576),(34,9195020328),(35,9799082055),(37,9731907624),(39,16644882660),(40,95118829191208),(41,106114751782952),(46,122060220588179),(49,123708011634809),(51,106115287646248),(52,11879456808),(53,136901613223976),(54,97317987590184),(55,8322490455),(56,90718635196456),(57,968374534258720808),(60,100),(61,38387896201692564689485856),(63,8523224521151400173608),(65,968361341596360756),(67,10000425012),(68,96218475716648),(69,10537312308),(75,127005875298344),(76,106115556941876),(78,2039932),(79,846777896961876020),(83,101716033871912),(86,8523188485757311442984),(87,1843415),(89,12013690932),(91,115758484614792717451845673),(93,93700237387129035210088470),(96,8080642276071874658451),(97,828759099600601128),(100,139103723774005),(104,1116998273120780329),(105,11806488217657465503775),(109,8523220010955307024424),(112,15101305038),(113,118209782210717),(115,14698127508),(116,968387730009636996),(119,140754602959008),(120,16979533911),(122,991273),(124,314474552489432272435614572573),(126,828760198978109492),(132,846777896961998900),(133,16711606324),(136,136901614297140),(142,846777896022474804),(149,101715899752500),(158,14899929286),(159,1026915284114505781),(164,12282388532),(171,12550823988),(176,5866771763054439981108),(177,828760199582089268),(178,3137847),(181,139102315061300),(186,963857191810539654),(196,14429708340),(203,314474552378733797443608436758),(204,14429495348),(206,10000318516),(231,14765154356),(233,15033376855),(235,103366442246196),(248,120960373202996),(272,1135037413527888044),(297,106115557081140),(306,140203236532417),(316,139101174472756),(335,16980353230),(346,126459139006569),(348,628941248031114869486241693846),(353,11806353092075787255839),(407,140203236532400),(408,106113677393950),(416,9298167939327006572692),(417,140203236532443),(438,1148556458747240655),(447,86867257516055),(464,314465182133594509408584589334),(493,314474552489409746191140593681),(512,15503843494),(559,140752992198705),(583,118211594150023),(643,120410952949910),(670,4612235510912603635741),(672,139102650818719),(711,3547447),(732,15237582613718174720022),(736,1720444882952634419),(748,3547457),(760,2072825),(780,3449191),(791,4686035992508094652447),(847,14093884498192760234015),(848,3416445),(867,7932847631706153353351),(869,127008023134358),(872,122060220391559),(875,15101116552),(888,118210855846020),(894,14832746653),(896,13758603411),(918,136901613240372),(919,11437553318590417354790),(947,108202698242201285109932073),(949,1004420928229703839),(962,118211594346631),(963,119860593475720),(968,14094540948),(969,127008023117960),(974,2089209),(976,119861197504711),(1017,8120967255),(1021,8120999977),(1025,118211594543254),(1026,14093884498192558989367),(1027,2040033),(1029,2040001),(1036,16980304077),(1038,118211392823431)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2724620,get4 s2724620 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2724620 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x5a006c3310019 0x197400a8653010a 0x6c06480df001a 0x363308011072e) (w 0x15c025813f01b5 0x3ec01380d90ca2 0x3840ba807701e6 0x88c14c826100f6)) (q (w 0x3c0f6865d0802 0x18bc32d8063012e 0x1c0068655080a 0x1984001801b000a) (w 0x19a427b8001072e 0x43f980110192 0x1c0408c40058022 0xdb419680ef00d2))) (q (q (w 0x10c132832f0036 0x1e00183430a92 0x324002866b03a6 0x2002c0110002) (w 0x3d400286650076 0x206400940018002 0x360148038800b 0x582007c7f30ccd)) (q (w 0x21c07e40118002 0x19c00f40138166 0x400940158002 0x20c07486fc8027) (w 0x5e000838303e2 0x408881490019 0x661e780f8801b 0x42200ec6f10639)))) (q (q (q (w 0x408e401f8002 0x9e000808a8047 0x4aa014c001010d 0x4059402b8002) (w 0xe60008148806b 0x9e201dc00102ad 0x4396403f8002 0x12600082528087)) (q (w 0x5aa025c00102c5 0x404f404d8002 0x15e000818880ab 0x67202cc0010331) (w 0x40e7405b8002 0x18e00081d680bf 0x7c2032c0010215 0x404c40698002))) (q (q (w 0x1ae000806a80eb 0x1c2033c00100cd 0x402840718002 0x1ce000807280a3) (w 0x13a000c0010081 0x2b2020c00308ba 0xe44004803d0056 0x29c3c9402b80be)) (q (w 0xac14f83690802 0x16e42e780d3037a 0x10433286cb0122 0x164201865b0706) (w 0xae06886550cba 0x1a437e845f01a5 0x193c15a86530bb2 0x13dc34f84e90a7a))))) (q (q (q (q (w 0xa5401586690ac2 0x196c32e86670caa 0xae00183830a4a 0x6f423c804500fd) (w 0x18c16184e90012 0xe842dc82590b9e 0x10433286cb0122 0x1954019840300b2)) (q (w 0x196c32e86670cc6 0x197c00183830056 0x1b44004402b8cc2 0x20743b5403380b2) (w 0x2064014805b0066 0x16400b4005800a 0x19a427b853d0ca6 0x197c32d8295000a))) (q (q (w 0x16330802b0cba 0xe4405282b900b9 0x1643c2805b0012 0x2200bc3830a4a) (w 0xd02015c06300aa 0x1504071848f00b6 0x5c1c180ab0a0e 0x30a002c65f000a)) (q (w 0x62c0298089005e 0x18c00f80090076 0x5403a805100e2 0x8200ac067004e) (w 0x164033803f00c6 0xdc0338024802f 0x16401e8009002e 0x5e033803f00c6)))) (q (q (q (w 0x16c00480710045 0x5c334401f80c6 0x18c01e801c802f 0xd84350851704b2) (w 0x13dc34f80190c92 0x1e1a00cc059079e 0x1bc4019881d0836 0x164031801f007a)) (q (w 0xd0401a80c0803b 0x261c1805b0012 0x2a404480610d8d 0x740248009008a) (w 0x5c288801500ce 0x4015400980b2 0x6033803900e6 0x19c00480190ca9))) (q (q (w 0x196c00b80150ca6 0x3d433080050002 0x13c2000c6670cbe 0x26000800580d6) (w 0x195440281650175 0x2c32e80430cd2 0x1e8409e83f909e2 0x39c026800900ae)) (q (w 0x200c04880270f22 0x41c180690dfa 0x194c018865a802b 0x3400bc65d0cd2) (w 0x17c4000800900b2 0x1984000880b002a 0x2600780018cbe 0x2dc2e0400d800a)))))) (q (q (q (q (w 0xa54107872f0736 0x274004400f828a 0x110c23a800e802b 0x163c00186630cca) (w 0x3e00588050c9e 0x1d9a00cc0650cb5 0x11d40138011008e 0x5c328837f0886)) (q (w 0x81c00586630cca 0x65c30c80030122 0x201414a800f0c96 0x41fe801907b6) (w 0x542888009001a 0x202c00440018cba 0x197a000c6610002 0x1b5a004c001015e))) (q (q (w 0x38420082ff014e 0x13a415a801b00be 0x130a005c0030002 0x884253840100da) (w 0x17c009804b01c2 0xddc00d80350052 0xc03782b50a22 0x24000800b09d2)) (q (w 0x199c03c87fb0cce 0x19aa000c001100e 0x26000865f005a 0x1982000c0010cd5) (w 0x199407883af000e 0x400484eb0082 0x199a002c0050cce 0x4331879d0ff6)))) (w 0x3000a 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h28 h36 h42 h56 h58 h59 h64 h76 h100 h106 h108 h116 h120 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2724620 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1338 u122 122),Z2390,Z3742⟩,⟨(R (R Z481 u12 12) u42 42),Z1543,Z2753,Z4126⟩,⟨Z791,(R u100 Z1798 100),(R u57 Z3124 57),Z791⟩,⟨(R u21 Z1044 21),(R u57 Z2083 57),Z3372,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1392 u123 123),Z2432,Z3817⟩,⟨Z550,Z1580,Z2826,Z550⟩,⟨Z894,(R u37 Z1873 37),(R Z3209 u122 122),Z894⟩,⟨(R u85 Z1109 85),(R Z2195 u59 59),Z3510,(R u85 Z1109 85)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u21 Z1449 21),(R Z2487 u108 108),Z3878⟩,⟨Z657,(R (R Z1629 u28 28) u64 64),(R u120 (R Z2907 u116 116) 120),Z657⟩,⟨Z936,(R u101 Z1936 101),Z3293,Z936⟩,⟨Z1190,(R u101 Z2320 101),Z3572,Z1190⟩⟩,⟨⟨Z343,Z1513,(R Z2615 u59 59),(R (R Z3931 u12 12) u76 76)⟩,⟨Z740,Z1657,(R u121 Z2944 121),Z740⟩,⟨Z990,Z2011,Z3313,Z990⟩,⟨(R u57 Z1239 57),Z2365,Z3639,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1363 u28 28) u59 59),Z2411,Z3759⟩,⟨(R u106 Z503 106),Z1550,(R u120 Z2790 120),Z4141⟩,⟨Z805,Z1808,(R u121 Z3143 121),Z805⟩,⟨(R u85 Z1066 85),(R u121 Z2102 121),Z3424,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z101 1),Z1424,Z2439,Z3823⟩,⟨Z556,Z1586,(R u120 Z2839 120),Z556⟩,⟨(R Z906 u17 17),(R u101 Z1891 101),(R (R Z3233 u59 59) u64 64),(R Z906 u17 17)⟩,⟨(R u21 Z1131 21),(R (R Z2219 u108 108) u123 123),Z3519,(R u21 Z1131 21)⟩⟩,⟨⟨(R u100 Z183 100),(R u85 Z1478 85),Z2541,Z3882⟩,⟨Z678,Z1635,(R u120 (R Z2911 u116 116) 120),Z678⟩,⟨(R Z957 u17 17),(R u37 Z1961 37),(R u120 Z3298 120),(R Z957 u17 17)⟩,⟨Z1213,Z2339,Z3579,Z1213⟩⟩,⟨⟨Z377,Z1519,Z2639,(R (R Z3938 u12 12) u76 76)⟩,⟨Z751,(R u106 (R u100 Z1749 100) 106),(R (R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64) u188 188),Z751⟩,⟨(R Z1013 u28 28),(R u120 (R u100 Z2043 100) 120),Z3321,(R Z1013 u28 28)⟩,⟨(R u121 Z1271 121),Z2369,Z3665,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1369,Z2415,Z3778⟩,⟨Z512,Z1557,(R u120 Z2794 120),Z4166⟩,⟨Z813,(R u100 Z1851 100),Z3158,Z813⟩,⟨(R u21 Z1079 21),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3460,(R u21 Z1079 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1431,(R Z2459 u64 64),Z3854⟩,⟨(R Z560 u76 76),Z1595,Z2850,(R Z560 u76 76)⟩,⟨Z923,(R u37 Z1906 37),Z3241,Z923⟩,⟨(R u21 Z1145 21),(R (R (R Z2247 u12 12) u36 36) u42 42),Z3525,(R u21 Z1145 21)⟩⟩,⟨⟨Z261,(R u85 Z1488 85),(R Z2565 u58 58),(R (R Z3895 u12 12) u76 76)⟩,⟨Z694,Z1640,(R u57 Z2927 57),Z694⟩,⟨Z970,(R u101 Z1985 101),Z3302,Z970⟩,⟨(R u120 Z1218 120),Z2349,Z3615,(R u120 Z1218 120)⟩⟩,⟨⟨(R u65 Z434 65),Z1532,(R (R Z2645 u116 116) u123 123),Z3965⟩,⟨Z776,(R u106 (R u100 Z1753 100) 106),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z776⟩,⟨Z1023,(R u100 Z2048 100),Z3327,Z1023⟩,⟨Z1288,(R u106 Z2373 106),Z3716,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1384,Z2420,Z3787⟩,⟨Z531,Z1563,(R Z2804 u117 117),Z531⟩,⟨(R Z824 u76 76),(R (R u100 Z1867 100) u116 116),(R (R Z3184 u58 58) u64 64),(R Z824 u76 76)⟩,⟨(R u85 Z1104 85),Z2177,Z3491,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1441 u76 76),(R Z2482 u108 108),Z3873⟩,⟨(R Z643 u5 5),Z1601,(R u120 Z2893 120),(R Z643 u5 5)⟩,⟨Z929,(R u37 Z1913 37),(R Z3262 u123 123),Z929⟩,⟨(R u85 Z1170 85),(R u101 Z2311 101),Z3566,(R u85 Z1170 85)⟩⟩,⟨⟨Z288,Z1500,(R (R Z2591 u116 116) u122 122),(R (R Z3923 u12 12) u76 76)⟩,⟨Z719,Z1649,(R u121 Z2940 121),Z719⟩,⟨Z982,(R u101 Z1996 101),Z3306,Z982⟩,⟨(R u120 Z1223 120),Z2358,Z3619,(R u120 Z1223 120)⟩⟩,⟨⟨Z455,Z1539,Z2662,Z4027⟩,⟨Z781,(R u106 Z1758 106),(R u57 Z3111 57),Z781⟩,⟨(R Z1038 u116 116),(R u100 Z2055 100),Z3337,(R Z1038 u116 116)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2382,Z3725,(R (R Z1314 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1339 u122 122),Z2392,Z3749⟩,⟨Z491,Z1544,Z2770,Z4134⟩,⟨Z792,(R u100 Z1799 100),(R u121 Z3132 121),Z792⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 (R u106 Z2093 106) 121),Z3385,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1393 u123 123),Z2434,Z3818⟩,⟨Z551,Z1583,(R (R Z2829 u53 53) u56 56),Z551⟩,⟨Z898,(R u37 Z1879 37),(R Z3210 u122 122),Z898⟩,⟨(R u85 Z1111 85),(R Z2196 u59 59),Z3512,(R u85 Z1111 85)⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1461 21),(R u57 Z2490 57),Z3879⟩,⟨(R Z666 u69 69),(R (R Z1631 u28 28) u64 64),(R u120 (R Z2908 u116 116) 120),(R Z666 u69 69)⟩,⟨Z941,(R u101 Z1937 101),Z3294,Z941⟩,⟨Z1193,Z2325,Z3574,Z1193⟩⟩,⟨⟨(R Z347 u69 69),Z1515,(R Z2616 u59 59),(R (R Z3932 u12 12) u76 76)⟩,⟨Z747,Z1658,(R (R (R u121 Z2945 121) u122 122) u123 123),Z747⟩,⟨Z993,Z2026,Z3317,Z993⟩,⟨(R u57 Z1242 57),(R u106 Z2366 106),Z3641,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1364 u28 28) u59 59),Z2412,Z3762⟩,⟨(R u106 Z504 106),Z1551,(R u120 Z2791 120),Z4145⟩,⟨Z806,Z1810,(R u121 Z3144 121),Z806⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2106 121),Z3427,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z102 1),Z1425,Z2442,Z3825⟩,⟨Z557,Z1588,(R u120 Z2840 120),Z557⟩,⟨Z920,(R u101 Z1895 101),(R (R Z3234 u59 59) u64 64),Z920⟩,⟨(R u21 Z1133 21),(R (R Z2220 u108 108) u123 123),Z3521,(R u21 Z1133 21)⟩⟩,⟨⟨(R u100 Z186 100),(R u85 Z1481 85),Z2554,Z3883⟩,⟨Z684,Z1636,(R u57 Z2923 57),Z684⟩,⟨(R Z959 u17 17),(R u37 Z1970 37),(R u120 Z3299 120),(R Z959 u17 17)⟩,⟨(R u120 Z1215 120),Z2343,Z3596,(R u120 Z1215 120)⟩⟩,⟨⟨Z399,Z1527,(R (R Z2641 u116 116) u123 123),(R (R Z3939 u12 12) u76 76)⟩,⟨Z755,(R u100 Z1750 100),(R (R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64) u188 188),Z755⟩,⟨(R Z1014 u28 28),(R u100 Z2044 100),Z3322,(R Z1014 u28 28)⟩,⟨(R u121 Z1274 121),Z2370,Z3668,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1372,Z2416,Z3780⟩,⟨Z528,Z1559,(R u120 Z2795 120),Z528⟩,⟨Z818,(R u100 Z1857 100),(R (R Z3179 u58 58) u64 64),Z818⟩,⟨(R u21 Z1080 21),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3467,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1433,(R Z2460 u64 64),Z3861⟩,⟨Z618,Z1596,(R Z2858 u117 117),Z618⟩,⟨Z924,(R u37 Z1907 37),(R Z3258 u123 123),Z924⟩,⟨(R u85 Z1156 85),(R u37 Z2278 37),Z3546,(R u85 Z1156 85)⟩⟩,⟨⟨Z262,(R u85 Z1490 85),(R Z2566 u58 58),(R (R Z3918 u12 12) u76 76)⟩,⟨Z695,Z1641,(R u57 Z2928 57),Z695⟩,⟨Z971,(R u101 Z1986 101),Z3303,Z971⟩,⟨Z1219,(R Z2351 u42 42),Z3616,Z1219⟩⟩,⟨⟨(R u65 Z437 65),Z1533,Z2649,Z3978⟩,⟨Z777,(R u100 Z1754 100),(R (R (R Z3104 u108 108) u116 116) u122 122),Z777⟩,⟨Z1029,(R u120 (R u100 Z2049 100) 120),Z3328,Z1029⟩,⟨(R (R Z1310 u28 28) u58 58),(R u106 Z2374 106),Z3718,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1389 u123 123),Z2421,Z3793⟩,⟨Z532,Z1566,Z2806,Z532⟩,⟨(R Z825 u76 76),(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z3205 u122 122),(R Z825 u76 76)⟩,⟨(R u85 Z1106 85),Z2179,Z3505,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1443 u76 76),(R Z2483 u108 108),Z3874⟩,⟨Z645,Z1603,(R u120 Z2899 120),Z645⟩,⟨(R Z930 u81 81),(R u101 Z1932 101),(R Z3263 u123 123),(R Z930 u81 81)⟩,⟨Z1180,(R u101 Z2313 101),Z3568,Z1180⟩⟩,⟨⟨Z292,Z1504,(R (R Z2593 u116 116) u122 122),(R (R Z3924 u12 12) u76 76)⟩,⟨Z720,Z1654,(R u121 Z2941 121),Z720⟩,⟨(R Z983 u81 81),(R u101 Z1997 101),(R u120 Z3307 120),(R Z983 u81 81)⟩,⟨(R u120 Z1226 120),Z2359,Z3620,(R u120 Z1226 120)⟩⟩,⟨⟨Z459,Z1540,(R (R Z2668 u36 36) u56 56),Z4062⟩,⟨Z785,Z1765,(R u57 Z3112 57),Z785⟩,⟨(R Z1039 u116 116),(R u120 (R u100 Z2056 100) 120),Z3339,(R Z1039 u116 116)⟩,⟨Z1328,Z2385,Z3726,Z1328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1340 u122 122),Z2401,Z3756⟩,⟨(R u106 Z492 106),Z1548,Z2771,Z4138⟩,⟨Z793,(R u100 Z1800 100),(R u121 Z3137 121),Z793⟩,⟨(R u85 Z1060 85),(R u121 (R u106 Z2096 106) 121),Z3395,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1421,Z2435,Z3820⟩,⟨Z554,Z1584,(R u120 Z2837 120),Z554⟩,⟨Z901,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3211,Z901⟩,⟨Z1128,Z2214,Z3515,Z1128⟩⟩,⟨⟨(R u100 Z177 100),Z1470,(R u121 Z2516 121),Z3880⟩,⟨Z671,(R (R Z1632 u28 28) u64 64),(R u120 Z2909 120),Z671⟩,⟨Z945,(R u101 Z1939 101),(R u120 Z3295 120),Z945⟩,⟨Z1199,Z2329,Z3575,Z1199⟩⟩,⟨⟨(R Z348 u69 69),Z1516,(R Z2618 u59 59),(R (R Z3933 u12 12) u76 76)⟩,⟨Z748,Z1712,Z3052,Z748⟩,⟨(R Z1010 u28 28),(R (R Z2032 u36 36) u56 56),Z3318,(R Z1010 u28 28)⟩,⟨(R u121 Z1265 121),(R u106 Z2367 106),Z3661,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1365 u28 28) u59 59),Z2413,Z3763⟩,⟨(R u106 Z505 106),Z1552,(R u120 Z2792 120),Z4146⟩,⟨Z807,Z1811,(R u121 Z3150 121),Z807⟩,⟨Z1076,(R u121 Z2109 121),Z3441,Z1076⟩⟩,⟨⟨(R u1 Z103 1),Z1427,Z2448,Z3830⟩,⟨Z558,Z1591,(R u120 Z2841 120),Z558⟩,⟨Z921,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3236 u59 59) u64 64),Z921⟩,⟨(R u21 Z1142 21),(R (R Z2221 u108 108) u123 123),Z3522,(R u21 Z1142 21)⟩⟩,⟨⟨(R Z188 u76 76),(R u85 Z1482 85),(R Z2562 u58 58),Z3885⟩,⟨Z687,Z1637,(R u57 Z2924 57),Z687⟩,⟨Z967,(R u37 Z1972 37),Z3300,Z967⟩,⟨Z1216,Z2344,Z3610,Z1216⟩⟩,⟨⟨(R u1 Z408 1),Z1529,(R (R Z2642 u116 116) u123 123),Z3945⟩,⟨Z757,(R u100 Z1751 100),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z757⟩,⟨Z1016,(R u120 Z2045 120),Z3323,Z1016⟩,⟨(R u121 Z1277 121),Z2371,Z3670,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1373,Z2417,Z3783⟩,⟨Z529,Z1560,Z2797,Z529⟩,⟨Z819,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R Z3180 u58 58) u64 64),Z819⟩,⟨(R u21 Z1085 21),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3488,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z125 65),Z1435,(R Z2461 u64 64),Z3866⟩,⟨Z621,Z1597,(R u120 Z2887 120),Z621⟩,⟨Z925,(R u37 Z1908 37),(R Z3259 u123 123),Z925⟩,⟨(R u85 Z1166 85),(R u101 Z2304 101),Z3563,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1493 85),(R (R Z2588 u116 116) u122 122),(R (R Z3919 u12 12) u76 76)⟩,⟨Z697,Z1642,(R (R (R u57 Z2929 57) u58 58) u59 59),Z697⟩,⟨Z972,(R u101 Z1987 101),(R u120 Z3304 120),Z972⟩,⟨(R u120 Z1221 120),(R Z2354 u42 42),Z3617,(R u120 Z1221 120)⟩⟩,⟨⟨(R u65 Z440 65),Z1537,Z2651,Z4025⟩,⟨Z779,(R u106 Z1755 106),Z3105,Z779⟩,⟨Z1036,(R u100 Z2050 100),Z3331,Z1036⟩,⟨(R (R Z1311 u28 28) u58 58),Z2375,Z3719,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1390 u123 123),Z2425,Z3797⟩,⟨(R Z533 u12 12),Z1572,Z2823,(R Z533 u12 12)⟩,⟨(R Z828 u76 76),(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z3206 u122 122),(R Z828 u76 76)⟩,⟨(R u85 Z1107 85),(R Z2191 u59 59),Z3508,(R u85 Z1107 85)⟩⟩,⟨⟨Z139,(R Z1445 u76 76),(R Z2484 u108 108),Z3875⟩,⟨Z648,Z1606,(R u120 Z2901 120),Z648⟩,⟨(R Z932 u81 81),(R u101 Z1933 101),Z3291,(R Z932 u81 81)⟩,⟨Z1182,(R u101 Z2316 101),Z3569,Z1182⟩⟩,⟨⟨(R Z323 u5 5),Z1507,Z2594,(R (R Z3925 u12 12) u76 76)⟩,⟨Z723,Z1655,(R u121 Z2942 121),Z723⟩,⟨(R Z985 u81 81),(R u101 Z1998 101),(R u120 Z3308 120),(R Z985 u81 81)⟩,⟨(R u120 Z1227 120),(R u106 Z2361 106),Z3632,(R u120 Z1227 120)⟩⟩,⟨⟨Z465,Z1541,(R (R Z2672 u36 36) u56 56),Z4124⟩,⟨Z786,(R u100 Z1796 100),(R u57 Z3117 57),Z786⟩,⟨(R Z1040 u116 116),(R u120 Z2057 120),Z3341,(R Z1040 u116 116)⟩,⟨(R Z1336 u122 122),Z2388,Z3727,(R Z1336 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1341,Z2409,Z3758⟩,⟨(R u106 Z495 106),Z1549,(R (R Z2776 u53 53) u56 56),Z4140⟩,⟨Z797,(R u100 Z1801 100),(R u121 Z3138 121),Z797⟩,⟨(R u85 Z1062 85),(R u121 (R u106 Z2100 106) 121),Z3412,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z99 1),Z1422,Z2436,Z3821⟩,⟨Z555,Z1585,(R u120 Z2838 120),Z555⟩,⟨Z903,(R u101 Z1889 101),(R (R Z3232 u59 59) u64 64),Z903⟩,⟨(R u21 Z1130 21),(R (R Z2217 u108 108) u123 123),Z3517,(R u21 Z1130 21)⟩⟩,⟨⟨(R u100 Z180 100),(R u85 Z1475 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3881⟩,⟨Z672,Z1634,(R u120 (R Z2910 u116 116) 120),Z672⟩,⟨Z956,Z1958,Z3297,Z956⟩,⟨(R Z1205 u56 56),Z2332,Z3578,(R Z1205 u56 56)⟩⟩,⟨⟨Z369,Z1518,Z2636,(R (R Z3937 u12 12) u76 76)⟩,⟨Z749,(R (R (R Z1734 u33 33) u36 36) u42 42),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),Z749⟩,⟨(R Z1011 u28 28),(R u100 Z2042 100),Z3319,(R Z1011 u28 28)⟩,⟨(R u121 Z1268 121),(R u106 Z2368 106),Z3663,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1366 u28 28) u59 59),Z2414,Z3776⟩,⟨(R Z506 u76 76),Z1553,(R u120 Z2793 120),Z4151⟩,⟨Z811,(R Z1817 u97 97),(R Z3155 u117 117),Z811⟩,⟨(R u21 Z1078 21),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3456,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1429,(R Z2458 u64 64),Z3841⟩,⟨(R Z559 u76 76),Z1592,(R u120 Z2842 120),(R Z559 u76 76)⟩,⟨Z922,Z1905,Z3240,Z922⟩,⟨(R u21 Z1144 21),Z2229,Z3524,(R u21 Z1144 21)⟩⟩,⟨⟨Z258,(R u85 Z1484 85),(R Z2563 u58 58),Z3886⟩,⟨Z689,Z1638,(R u57 Z2925 57),Z689⟩,⟨Z968,(R u37 Z1974 37),(R u120 Z3301 120),Z968⟩,⟨(R u120 Z1217 120),Z2345,Z3614,(R u120 Z1217 120)⟩⟩,⟨⟨(R u1 Z411 1),Z1530,(R (R Z2644 u116 116) u123 123),Z3958⟩,⟨Z760,(R u106 (R u100 Z1752 100) 106),(R (R (R Z3101 u108 108) u122 122) u123 123),Z760⟩,⟨Z1020,(R u120 Z2047 120),Z3325,Z1020⟩,⟨(R Z1282 u81 81),(R u106 Z2372 106),Z3690,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1375,Z2418,Z3784⟩,⟨Z530,Z1562,Z2799,Z530⟩,⟨Z823,(R (R u100 Z1866 100) u108 108),(R (R Z3181 u58 58) u64 64),Z823⟩,⟨(R u85 Z1103 85),Z2170,Z3489,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1438,Z2465,Z3868⟩,⟨Z622,Z1599,(R u120 Z2888 120),Z622⟩,⟨Z927,(R u37 Z1911 37),(R Z3260 u123 123),Z927⟩,⟨(R u85 Z1168 85),(R u101 Z2310 101),Z3564,(R u85 Z1168 85)⟩⟩,⟨⟨Z287,Z1496,(R (R Z2589 u116 116) u122 122),(R (R Z3922 u12 12) u76 76)⟩,⟨Z718,Z1646,(R u121 Z2939 121),Z718⟩,⟨Z980,(R u101 Z1995 101),(R u120 Z3305 120),Z980⟩,⟨Z1222,(R u106 Z2356 106),Z3618,Z1222⟩⟩,⟨⟨(R u65 Z443 65),Z1538,Z2656,Z4026⟩,⟨Z780,(R u106 Z1756 106),(R u57 Z3106 57),Z780⟩,⟨(R Z1037 u116 116),(R u120 (R u100 Z2054 100) 120),Z3333,(R Z1037 u116 116)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2379,Z3722,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1391 u123 123),Z2426,Z3816⟩,⟨(R Z534 u12 12),Z1579,Z2824,(R Z534 u12 12)⟩,⟨Z883,(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z3207 u122 122),Z883⟩,⟨(R u85 Z1108 85),(R Z2193 u59 59),Z3509,(R u85 Z1108 85)⟩⟩,⟨⟨Z141,Z1447,(R Z2486 u108 108),Z3876⟩,⟨Z651,(R (R Z1628 u28 28) u64 64),(R u120 (R Z2906 u116 116) 120),Z651⟩,⟨(R Z934 u81 81),(R u101 Z1934 101),(R u120 Z3292 120),(R Z934 u81 81)⟩,⟨Z1187,(R u101 Z2317 101),Z3570,Z1187⟩⟩,⟨⟨Z331,Z1512,Z2601,(R (R Z3930 u12 12) u76 76)⟩,⟨Z724,Z1656,(R u121 Z2943 121),Z724⟩,⟨Z989,Z2009,(R u120 Z3310 120),Z989⟩,⟨Z1235,(R u106 Z2362 106),Z3635,Z1235⟩⟩,⟨⟨Z476,Z1542,(R (R Z2673 u36 36) u56 56),Z4125⟩,⟨Z787,(R u100 Z1797 100),(R u57 Z3118 57),Z787⟩,⟨(R Z1041 u116 116),(R u57 Z2080 57),Z3351,(R Z1041 u116 116)⟩,⟨(R Z1337 u122 122),Z2389,Z3729,(R Z1337 u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
