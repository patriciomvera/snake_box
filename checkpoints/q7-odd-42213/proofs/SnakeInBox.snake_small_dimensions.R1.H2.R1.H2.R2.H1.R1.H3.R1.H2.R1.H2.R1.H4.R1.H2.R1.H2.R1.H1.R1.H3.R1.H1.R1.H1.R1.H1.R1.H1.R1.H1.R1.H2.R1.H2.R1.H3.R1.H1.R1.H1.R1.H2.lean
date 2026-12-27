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
private def s2728058 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 6509830173) (lf 139649252048936) (lf 6509830173) (lf 6509830173)) (lf 68723839311931) (lf 6376087579)) (node (node (lf 92918464454789) (lf 3359031) (lf 92918464454789) (lf 92918464454789)) (node (lf 96218610196615) (lf 15772418144) (lf 96218610196615) (lf 96218610196615)) (lf 140200686117023) (lf 140752589668560)) (node (node (lf 12013756563) (lf 3506533) (lf 12013756563) (lf 12013756563)) (lf 15906349229) (lf 13893165191) (lf 139104127590573)) (node (node (lf 10404369013426501148690) (lf 125354795368476) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33538661834789) (lf 16040714383) (lf 16980599003))) (node (node (node (lf 1409359877) (lf 3457297) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454609) (lf 13087719478) (lf 123708011454609) (lf 123708011454609)) (lf 139101174472891) (lf 12839492372788972978204)) (node (node (lf 112711552835717) (lf 3506497) (lf 112711552835717) (lf 112711552835717)) (node (lf 26940786647049) (lf 16644923512) (lf 26940786647049) (lf 26940786647049)) (lf 1441187619047702576) (lf 13134568226422339960868)) (node (node (lf 10537312389) (lf 3391859) (lf 10537312389) (lf 10537312389)) (lf 12819226791) (lf 647245) (lf 9372022478413690945710)) (node (node (lf 51129505521685) (lf 123155906297886) (lf 51129505521685) (lf 51129505521685)) (lf 846777897163456660) (lf 15101206733) (lf 140754468946108))) (node (node (node (lf 7231862348606289805445) (lf 3490077) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29139809902597) (lf 12885778496) (lf 29139809902597) (lf 29139809902597)) (lf 9298023808194401697948) (lf 69825364353055)) (node (node (lf 113810124955783) (lf 3342667) (lf 113810124955783) (lf 113810124955783)) (lf 828759099802173576) (lf 9445602264933595480224) (lf 127008828350631)) (node (node (lf 47832446984199) (lf 3408255) (lf 47832446984199) (lf 47832446984199)) (lf 11215908654132681342992) (lf 5436448837) (lf 1007699)) (node (node (lf 1302559) (lf 1335363) (lf 1302559) (lf 1302559)) (lf 855784546461073558) (lf 14430134419) (lf 1153061709118423230))) (node (node (node (lf 11208351879) (lf 3244331) (lf 11208351879) (lf 11208351879)) (node (lf 6641602578041397330052) (lf 16644595832) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705567) (lf 140202699579551)) (node (node (lf 7674566190327676371080) (lf 3490139) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288703013) (lf 13758931077) (lf 1941739)) (node (node (lf 5972877321) (lf 9664552976) (lf 5972877321) (lf 5972877321)) (lf 7084346957107568115856) (lf 5436465223) (lf 991320)) (node (node (lf 8191210140627843104918) (lf 16912769148) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228358203) (lf 122609976533143) (lf 17249050849)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 6509830161) (lf 13087703092) (lf 6509830161) (lf 6509830161)) (lf 35738221977645) (lf 14967070875)) (node (node (lf 756683911430455428) (lf 3506487) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127004935774343) (lf 126459138850916) (lf 127004935774343) (lf 127004935774343)) (lf 105015642808479) (lf 1153045214564843680)) (node (node (lf 1946329107) (lf 3424615) (lf 1946329107) (lf 1946329107)) (lf 3288719399) (lf 127008023109831) (lf 69826438291503)) (node (node (lf 120407060603027) (lf 136349911810076) (lf 120407060603027) (lf 120407060603027)) (lf 1387141674136125460) (lf 53331750395921) (lf 16846119099))) (node (node (node (lf 4630683653) (lf 3408153) (lf 4630683653) (lf 4630683653)) (node (lf 1335331) (lf 126456051843126) (lf 1335331) (lf 1335331)) (lf 106115557138605) (lf 53332690034719)) (node (node (lf 918828892453707908) (lf 3293509) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 10920940888539839889416) (lf 17047576702) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1441187618913386528) (lf 125909249589412)) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 12175328519692063703106) (lf 17248936113)) (node (node (lf 85837127663781805736280084) (lf 136350046027806) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1396146124410372118) (lf 15101206673) (lf 1720444884832075870))) (node (node (node (lf 2617319431) (lf 3522847) (lf 2617319431) (lf 2617319431)) (node (lf 55528894275589) (lf 139650862661696) (lf 55528894275589) (lf 55528894275589)) (lf 1564735) (lf 123710025195679)) (node (node (lf 927837191354310790) (lf 3293521) (lf 927837191354310790) (lf 927837191354310790)) (lf 876603) (lf 565315) (lf 127008761233574)) (node (node (lf 100615985488007) (lf 85771570872336) (lf 100615985488007) (lf 100615985488007)) (lf 106114751783057) (lf 7315497029) (lf 679987)) (node (node (lf 86441664234464075638292494) (lf 15033172003) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 106115288719529) (lf 14094467220) (lf 17249067261))) (node (node (node (lf 13356032135) (lf 3391789) (lf 13356032135) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 17047249022) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216607263) (lf 9371950412022486253726)) (node (node (lf 7674638256168252833928) (lf 3211615) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094009381) (lf 15369609413) (lf 1941613)) (node (node (lf 1261056276323024916) (lf 139647641436176) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 3557187603) (lf 6375989319) (lf 17181909176)) (node (node (lf 1318945) (lf 100066832859176) (lf 1318945) (lf 1318945)) (lf 94905178124558541550665754) (lf 122060220711062) (lf 17249018049)))) (node (node (node (node (lf 1204359) (lf 3490055) (lf 1204359) (lf 1204359)) (node (lf 106113677910173) (lf 126455917625396) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311917) (lf 68725987057755)) (node (node (lf 42333143965709) (lf 3211583) (lf 42333143965709) (lf 42333143965709)) (node (lf 6715398561535624495238) (lf 138553766936676) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371810785588751548574) (lf 8634112179769926238370)) (node (node (lf 3557007381) (lf 3309933) (lf 3557007381) (lf 3557007381)) (lf 4228243495) (lf 13356277897) (lf 16040911055)) (node (node (lf 120409073901723) (lf 10940039198) (lf 120409073901723) (lf 120409073901723)) (lf 101716973740197) (lf 1712335) (lf 1711436586065690716))) (node (node (node (lf 11074084997) (lf 3522841) (lf 11074084997) (lf 11074084997)) (node (lf 811043) (lf 138550679928886) (lf 811043) (lf 811043)) (lf 139101174472877) (lf 69825498701903)) (node (node (lf 43432789794823) (lf 3260743) (lf 43432789794823) (lf 43432789794823)) (lf 92919941079177) (lf 106115557171361) (lf 61029942616135)) (node (node (lf 2080563207) (lf 3391869) (lf 2080563207) (lf 2080563207)) (lf 35737416622121) (lf 1925325) (lf 17248690353)) (node (node (lf 103914654638235) (lf 11275624488) (lf 103914654638235) (lf 103914654638235)) (lf 105015777091751) (lf 6107619411) (lf 14093884496544365527102))) (node (node (node (lf 2617434119) (lf 3309863) (lf 2617434119) (lf 2617434119)) (node (lf 95119098552453) (lf 15033983072) (lf 95119098552453) (lf 95119098552453)) (lf 35738356211759) (lf 140202833862863)) (node (node (lf 44532435656713) (lf 3408215) (lf 44532435656713) (lf 44532435656713)) (lf 1532077) (lf 1614019) (lf 57731273498665)) (node (node (lf 819742003734659206) (lf 92368640737296) (lf 819742003734659206) (lf 819742003734659206)) (lf 97318390276241) (lf 14027432133) (lf 2056371)) (node (node (lf 88521357615255) (lf 15435874339) (lf 88521357615255) (lf 88521357615255)) (lf 136902151184565) (lf 52232775721043) (lf 141304358969569))) (node (node (node (lf 2751537159) (lf 3227955) (lf 2751537159) (lf 2751537159)) (node (lf 30239321546759) (lf 14362173526) (lf 30239321546759) (lf 30239321546759)) (lf 106115691405495) (lf 53332690051105)) (node (node (lf 1812127763) (lf 3440993) (lf 1812127763) (lf 1812127763)) (lf 7315234829) (lf 56630687948871) (lf 13429788191944845393964)) (node (node (lf 1269787) (lf 92369446043676) (lf 1269787) (lf 1269787)) (lf 12282405043) (lf 14027448519) (lf 2056315)) (node (node (lf 53328528793629) (lf 117659019165736) (lf 53328528793629) (lf 53328528793629)) (lf 12819325083) (lf 8120901719) (lf 3162371)))) (node (node (node (node (lf 1597587) (lf 3244301) (lf 1597587) (lf 1597587)) (node (lf 123708011454623) (lf 138550545711156) (lf 123708011454623) (lf 123708011454623)) (lf 68723570810909) (lf 53332555702301)) (node (node (lf 95118293082253) (lf 3375425) (lf 95118293082253) (lf 95118293082253)) (node (lf 1384489) (lf 136354877866086) (lf 1384489) (lf 1384489)) (lf 1581121) (lf 13134568226422340206628)) (node (node (lf 99516339626131) (lf 3309935) (lf 99516339626131) (lf 99516339626131)) (lf 7449468943) (lf 114362498449544) (lf 16040714415)) (node (node (lf 981886983952621714) (lf 105563719991326) (lf 981886983952621714) (lf 981886983952621714)) (lf 846777897163571364) (lf 14027448465) (lf 14020088513050138345532))) (node (node (node (lf 13221601413) (lf 3293467) (lf 13221601413) (lf 13221601413)) (node (lf 1859747) (lf 117660629778496) (lf 1859747) (lf 1859747)) (lf 139100905971869) (lf 52232909938719)) (node (node (lf 96216999387271) (lf 3195211) (lf 96216999387271) (lf 96216999387271)) (lf 6789194545579406164104) (lf 141300197695665) (lf 13208364209916567371846)) (node (node (lf 5838659591) (lf 3506557) (lf 5838659591) (lf 5838659591)) (lf 26941055115281) (lf 1794243) (lf 1153052362329948336)) (node (node (lf 846764701413228692) (lf 12215148598) (lf 846764701413228692) (lf 846764701413228692)) (lf 855785096552530086) (lf 1761491) (lf 141304358756543))) (node (node (node (lf 10134560903) (lf 3457321) (lf 10134560903) (lf 10134560903)) (node (lf 125905424130181) (lf 15436636262) (lf 125905424130181) (lf 125905424130181)) (lf 69823350956079) (lf 122610245099679)) (node (node (lf 82209907429036952849055752) (lf 3539287) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1532067) (lf 1613893) (lf 893035)) (node (node (lf 2214780949) (lf 13087408144) (lf 2214780949) (lf 2214780949)) (lf 11879686289) (lf 13758931085) (lf 137454121795762)) (node (node (lf 122606218076311) (lf 1925283) (lf 122606218076311) (lf 122606218076311)) (lf 1116998273120780468) (lf 12617996333166656897046) (lf 141304358772929))) (node (node (node (lf 9740061023700435124228) (lf 3424565) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56628540137479) (lf 139652339056726) (lf 56628540137479) (lf 56628540137479)) (lf 106115691372703) (lf 12986944728738332016672)) (node (node (lf 14161191059) (lf 3375461) (lf 14161191059) (lf 14161191059)) (lf 15906250925) (lf 12027664488512300269574) (lf 16980484301)) (node (node (lf 50029859659795) (lf 10469531676) (lf 50029859659795) (lf 50029859659795)) (lf 12282388627) (lf 16040714439) (lf 8523833435)) (node (node (lf 35736342749201) (lf 11275165736) (lf 35736342749201) (lf 35736342749201)) (lf 9224227824150620029082) (lf 6376104027) (lf 3252619))))) (node (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (node (lf 35736342732817) (lf 100067638165556) (lf 35736342732817) (lf 35736342732817)) (lf 33539064504349) (lf 104576584825608357357961242)) (node (node (lf 9731907717) (lf 3408183) (lf 9731907717) (lf 9731907717)) (node (lf 127005338443943) (lf 136354475212896) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309471) (lf 123709957996704)) (node (node (lf 14161240211) (lf 3539301) (lf 14161240211) (lf 14161240211)) (lf 15906218125) (lf 15503909063) (lf 9298226494919463764140)) (node (node (lf 87421711769747) (lf 126454307012636) (lf 87421711769747) (lf 87421711769747)) (lf 29140480991253) (lf 8781650092566125265038) (lf 16980598971))) (node (node (node (lf 2483101701) (lf 3522833) (lf 2483101701) (lf 2483101701)) (node (lf 864779649745649808) (lf 117659958689846) (lf 864779649745649808) (lf 864779649745649808)) (lf 103916399665309) (lf 1826911)) (node (node (lf 112711552966797) (lf 3522881) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727649128457) (lf 16912449643) (lf 57727649128457) (lf 57727649128457)) (lf 1441187619047702560) (lf 130307497435301)) (node (node (lf 12147990677) (lf 3506547) (lf 12147990677) (lf 12147990677)) (lf 11745419407) (lf 745549) (lf 17248936173)) (node (node (lf 51131384602653) (lf 125354929586206) (lf 51131384602653) (lf 51131384602653)) (lf 1499191) (lf 123709085556881) (lf 139105000063164))) (node (node (node (lf 1105927) (lf 3522845) (lf 1105927) (lf 1105927)) (node (lf 55528894308389) (lf 15772155968) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401632412) (lf 105784551419033653416149022)) (node (node (lf 927828394321764486) (lf 3178833) (lf 927828394321764486) (lf 927828394321764486)) (lf 828759099802157192) (lf 9445602264933327044768) (lf 131407143297191)) (node (node (lf 100615985488019) (lf 3441023) (lf 100615985488019) (lf 100615985488019)) (lf 106114751783081) (lf 6241787981) (lf 1007667)) (node (node (lf 34636696870935) (lf 1597603) (lf 34636696870935) (lf 34636696870935)) (lf 106115288719541) (lf 14698569875) (lf 1153061708313116862))) (node (node (node (lf 13355835527) (lf 3260715) (lf 13355835527) (lf 13355835527)) (node (lf 8412526040113757855906) (lf 16912449603) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 34638307647519) (lf 140202699514015)) (node (node (lf 7674638247921714299016) (lf 3178845) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094042157) (lf 1876165) (lf 1958123)) (node (node (lf 5972959253) (lf 15771762704) (lf 5972959253) (lf 5972959253)) (lf 1466419) (lf 6376005711) (lf 8121024600)) (node (node (lf 8191210140627843104910) (lf 17046683683) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4094124083) (lf 122060220809414) (lf 17249050817)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 6510092321) (lf 117659824472116) (lf 6510092321) (lf 6510092321)) (lf 35738221977629) (lf 14698569883)) (node (node (lf 1155085) (lf 3522871) (lf 1155085) (lf 1155085)) (node (lf 100617059360903) (lf 15301697636) (lf 100617059360903) (lf 100617059360903)) (lf 140200551833775) (lf 140752589553824)) (node (node (lf 3556941843) (lf 3457383) (lf 3556941843) (lf 3556941843)) (lf 4228259887) (lf 118211393151111) (lf 13503516619794991923246)) (node (node (lf 120409073885339) (lf 138548935098396) (lf 120409073885339) (lf 120409073885339)) (lf 1387137825643986964) (lf 1513262256791076940) (lf 9372081034554964132026))) (node (node (node (lf 78582687194285503361908741) (lf 3424537) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 303139) (lf 12214689846) (lf 303139) (lf 303139)) (lf 106115557138589) (lf 53332690001999)) (node (node (lf 17043571204103) (lf 3342661) (lf 17043571204103) (lf 17043571204103)) (node (lf 10920940892388331929608) (lf 138555109113976) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 106115691421857) (lf 1062975421309026468)) (node (node (lf 2080563219) (lf 3187075) (lf 2080563219) (lf 2080563219)) (lf 16040452239) (lf 1695949) (lf 16040730801)) (node (node (lf 85837127663781805736280076) (lf 138549069316126) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1396149973036613654) (lf 1712273) (lf 1720444884832075838))) (node (node (node (lf 4764803079) (lf 3178789) (lf 4764803079) (lf 4764803079)) (node (lf 88253503491431971867082756) (lf 14362001475) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356244535) (lf 123710025162959)) (node (node (lf 1187857) (lf 3342673) (lf 1187857) (lf 1187857)) (lf 10994736881380318609442) (lf 581699) (lf 130857387475110)) (node (node (lf 118208171532423) (lf 86871082516496) (lf 118208171532423) (lf 118208171532423)) (lf 12953460911) (lf 5167947789) (lf 1666398938913718322)) (node (node (lf 86441664369572614550798358) (lf 15033720928) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136902151184567) (lf 14094467220) (lf 141304359002337))) (node (node (node (lf 7305658333200028598407) (lf 3178801) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368103) (lf 123159664394326) (lf 1368103) (lf 1368103)) (lf 96111964126363120197550110) (lf 1843297)) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (lf 3020201997) (lf 13758931077) (lf 68726792429645)) (node (node (lf 1261056275651919880) (lf 86871887822876) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 3959873587) (lf 7449731143) (lf 17181909176)) (node (node (lf 2214846493) (lf 105564391079976) (lf 2214846493) (lf 2214846493)) (lf 12819341499) (lf 999917328870719638) (lf 141303956119745)))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 1335431) (lf 1335431)) (node (lf 123705863954589) (lf 12080472116) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311901) (lf 53332555816989)) (node (node (lf 24740957888517) (lf 3277119) (lf 24740957888517) (lf 24740957888517)) (node (lf 8486322024707362447522) (lf 139653278580836) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 9371810785588751483038) (lf 1876069)) (node (node (lf 3556941829) (lf 3342701) (lf 3556941829) (lf 3556941829)) (lf 7449468967) (lf 14027366537) (lf 16040911023)) (node (node (lf 837756402579759250) (lf 92369580261406) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973740181) (lf 14027448465) (lf 1711436586065690684))) (node (node (node (lf 13221568645) (lf 3195163) (lf 13221568645) (lf 13221568645)) (node (lf 1351843) (lf 139650191573046) (lf 1351843) (lf 1351843)) (lf 139101174472861) (lf 53332689936415)) (node (node (lf 9961593105863934074886) (lf 3293511) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 101716705222823) (lf 141300197728441) (lf 57731273252903)) (node (node (lf 3691241495) (lf 3416479) (lf 3691241495) (lf 3691241495)) (lf 26941189333009) (lf 1695939) (lf 140753462198480)) (node (node (lf 103914386186381) (lf 12080021539) (lf 103914386186381) (lf 103914386186381)) (lf 105015777091735) (lf 5839151123) (lf 141304358985967))) (node (node (node (lf 4764917767) (lf 3375401) (lf 4764917767) (lf 4764917767)) (node (lf 125905692598437) (lf 15301640259) (lf 125905692598437) (lf 125905692598437)) (lf 35738356211743) (lf 123710025097375)) (node (node (lf 44533509398537) (lf 3424599) (lf 44533509398537) (lf 44533509398537)) (lf 1925293) (lf 1630403) (lf 66527500754985)) (node (node (lf 963857191810515078) (lf 98965710602256) (lf 963857191810515078) (lf 963857191810515078)) (lf 11879686313) (lf 15906513101) (lf 1859795)) (node (node (lf 88521357582479) (lf 15436374118) (lf 88521357582479) (lf 88521357582479)) (lf 136901614280873) (lf 52232775721031) (lf 141304358969537))) (node (node (node (lf 1140924421) (lf 3309875) (lf 1140924421) (lf 1140924421)) (node (lf 56628540153895) (lf 15772336214) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405471) (lf 106389051217826615441096736)) (node (node (lf 10134659219) (lf 3490145) (lf 10134659219) (lf 10134659219)) (lf 90673421238059478307602444) (lf 47834057990151) (lf 16980484325)) (node (node (lf 17044376608787) (lf 98966515908636) (lf 17044376608787) (lf 17044376608787)) (lf 12550840499) (lf 14966989007) (lf 8523849851)) (node (node (lf 2214846481) (lf 123156577386536) (lf 2214846481) (lf 2214846481)) (lf 16845889723) (lf 8120967257) (lf 3187075)))) (node (node (node (node (lf 873787397950718084) (lf 3293453) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106113677893777) (lf 139650057355316) (lf 106113677893777) (lf 106113677893777)) (lf 68723570745373) (lf 68725987057693)) (node (node (lf 112710479126669) (lf 3408193) (lf 112710479126669) (lf 112710479126669)) (node (lf 26940786663433) (lf 138553901154406) (lf 26940786663433) (lf 26940786663433)) (lf 35738356260913) (lf 107598382910851810972958756)) (node (node (lf 10537312403) (lf 3342703) (lf 10537312403) (lf 10537312403)) (lf 11879702695) (lf 13289160840) (lf 140203773452495)) (node (node (lf 1286173) (lf 10603749406) (lf 1286173) (lf 1286173)) (lf 846777897163571348) (lf 15101206733) (lf 1711436585126035516))) (node (node (node (lf 11074183301) (lf 3326235) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (lf 139100905906333) (lf 69825364451359)) (node (node (lf 113809185431687) (lf 3244363) (lf 113809185431687) (lf 113809185431687)) (lf 828759099802173604) (lf 7121298999747529801888) (lf 13208364209916567371814)) (node (node (lf 5838921751) (lf 3539325) (lf 5838921751) (lf 5838921751)) (lf 35737416605713) (lf 1925339) (lf 140753461969072)) (node (node (lf 846764701413228684) (lf 12885426211) (lf 846764701413228684) (lf 846764701413228684)) (lf 855785096552530070) (lf 1794259) (lf 140203773386943))) (node (node (node (lf 11208302727) (lf 3522857) (lf 11208302727) (lf 11208302727)) (node (lf 99517413499013) (lf 1925187) (lf 99517413499013) (lf 99517413499013)) (lf 69823350956063) (lf 140202699612319)) (node (node (lf 114910844559501) (lf 3293529) (lf 114910844559501) (lf 114910844559501)) (lf 1925307) (lf 1459208065340948484) (lf 909419)) (node (node (lf 1543675913) (lf 117657408552976) (lf 1543675913) (lf 1543675913)) (lf 12953460905) (lf 15906480269) (lf 2039929)) (node (node (lf 122608365592719) (lf 16643981347) (lf 122608365592719) (lf 122608365592719)) (lf 1116994424628740264) (lf 12617969311018801217558) (lf 17249050873))) (node (node (node (lf 92918464454791) (lf 3473717) (lf 92918464454791) (lf 92918464454791)) (node (lf 88858040197222780681601030) (lf 125359358771296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117047) (lf 12986944727638820388896)) (node (node (lf 10403111059) (lf 3391845) (lf 10403111059) (lf 10403111059)) (lf 12684992677) (lf 12027736546106338197510) (lf 16980484269)) (node (node (lf 10404224882845128286226) (lf 13087506460) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12550824083) (lf 13893165199) (lf 8523833403)) (node (node (lf 53330676293663) (lf 15771959336) (lf 53330676293663) (lf 53330676293663)) (lf 1548349) (lf 6241869907) (lf 3260675))))) (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 53330676293661) (lf 105565196386356) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860085) (lf 14967070931)) (node (node (lf 11342520453) (lf 3424567) (lf 11342520453) (lf 11342520453)) (node (lf 100616656707719) (lf 138553498501216) (lf 100616656707719) (lf 100616656707719)) (lf 140200551866551) (lf 140752589668512)) (node (node (lf 7748434236364146507923) (lf 3359079) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707709976289488437388) (lf 14430036103) (lf 1957999)) (node (node (lf 102815008792731) (lf 10469859356) (lf 102815008792731) (lf 102815008792731)) (lf 33538661720085) (lf 1712209) (lf 17114816731))) (node (node (node (lf 4630585349) (lf 3277077) (lf 4630585349) (lf 4630585349)) (node (lf 1008894837821505680) (lf 123157516910646) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139100906021045) (lf 53332690034775)) (node (node (lf 918820095555379332) (lf 3547567) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 10920688686960707141640) (lf 16913358972) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 11806208975238779502624) (lf 129757741859012)) (node (node (lf 12147925125) (lf 3539315) (lf 12147925125) (lf 12147925125)) (lf 16040452263) (lf 647235) (lf 16040960209)) (node (node (lf 51129237020685) (lf 126454441230366) (lf 51129237020685) (lf 51129237020685)) (lf 1396149973036711974) (lf 14027432081) (lf 140754468831420))) (node (node (node (lf 1006706695) (lf 3359007) (lf 1006706695) (lf 1006706695)) (node (lf 55528088969221) (lf 136352327729216) (lf 55528088969221) (lf 55528088969221)) (lf 9298010295745849426076) (lf 123710025195735)) (node (node (lf 927837190414786694) (lf 3211601) (lf 927837190414786694) (lf 927837190414786694)) (lf 385069) (lf 9445602263833815416992) (lf 130857387704518)) (node (node (lf 118208171532435) (lf 3506559) (lf 118208171532435) (lf 118208171532435)) (lf 97318524493969) (lf 7315529805) (lf 811091)) (node (node (lf 52228882915351) (lf 14362001443) (lf 52228882915351) (lf 52228882915351)) (lf 101717107974313) (lf 1720516) (lf 1148555359906676926))) (node (node (node (lf 11208417415) (lf 3309867) (lf 11208417415) (lf 11208417415)) (node (lf 8412490009117514285188) (lf 16913031292) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216672815) (lf 9371954918371161194702)) (node (node (lf 7674638256168252850316) (lf 3244381) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288702989) (lf 1613957) (lf 1925347)) (node (node (lf 1261025489326342152) (lf 136349106503696) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 3691421747) (lf 7449747535) (lf 8121024600)) (node (node (lf 8191210140627843072142) (lf 17046986878) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 4228341811) (lf 122060220809366) (lf 141304224555201)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 53330676293649) (lf 123157382692916) (lf 53330676293649) (lf 53330676293649)) (lf 68723839311925) (lf 16846119067)) (node (node (lf 15944059559941) (lf 3359035) (lf 15944059559941) (lf 15944059559941)) (node (lf 127005875364007) (lf 15772450916) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833759) (lf 6913040483)) (node (node (lf 29139004465171) (lf 3506535) (lf 29139004465171) (lf 29139004465171)) (lf 3288719375) (lf 127008023044231) (lf 13503584176538449985582)) (node (node (lf 102815008776339) (lf 139648446742556) (lf 102815008776339) (lf 102815008776339)) (lf 11363464594523139899412) (lf 1513254010252525584) (lf 2072701))) (node (node (node (lf 9463472261) (lf 3473689) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 15772074038) (lf 319523) (lf 319523)) (lf 139101174472885) (lf 69825498701911)) (node (node (lf 25840603766799) (lf 3211591) (lf 25840603766799) (lf 25840603766799)) (node (lf 10920940892388331913224) (lf 139654620758136) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 106115691389089) (lf 129757741613220)) (node (node (lf 3691175955) (lf 3219847) (lf 3691175955) (lf 3691175955)) (lf 8781505959783715618958) (lf 1679555) (lf 17248919761)) (node (node (lf 85837127663781805736230924) (lf 139648580960286) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 11437260579116744491030) (lf 15101206673) (lf 1720444884831944766))) (node (node (node (lf 1543626759) (lf 3211559) (lf 1543626759) (lf 1543626759)) (node (lf 88255274378863047984037892) (lf 14362894422) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244511) (lf 140202833862871)) (node (node (lf 44533509398543) (lf 3227987) (lf 44533509398543) (lf 44533509398543)) (lf 1433773) (lf 680003) (lf 1071983720075411622)) (node (node (lf 118209782210711) (lf 9663963152) (lf 118209782210711) (lf 118209782210711)) (lf 11879702673) (lf 7315628109) (lf 2056419)) (node (node (lf 86441664369572614550798350) (lf 15301640227) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 136901614297257) (lf 1605780) (lf 141304359002305))) (node (node (node (lf 1122313) (lf 3211569) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 125358687682646) (lf 30239724216359) (lf 30239724216359)) (lf 96114251527134608856825886) (lf 53332690051161)) (node (node (lf 1543675923) (lf 3375457) (lf 1543675923) (lf 1543675923)) (lf 7315234853) (lf 15369543813) (lf 68726792429613)) (node (node (lf 1261056276323024904) (lf 10469269532) (lf 1261056276323024904) (lf 1261056276323024904)) (lf 3691405331) (lf 7449862223) (lf 2039992)) (node (node (lf 18144022470673) (lf 11274838056) (lf 18144022470673) (lf 18144022470673)) (lf 12685107355) (lf 66526963769431) (lf 17248821441)))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 1597575) (lf 1597575)) (node (lf 106113677910161) (lf 15772057652) (lf 106113677910161) (lf 106113677910161)) (lf 33538661785629) (lf 68725718605853)) (node (node (lf 9887797121270329483268) (lf 3309887) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8486285992611741450374) (lf 15435915366) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588483047582) (lf 59930430971941)) (node (node (lf 29139004465157) (lf 3211631) (lf 29139004465157) (lf 29139004465157)) (lf 4228243471) (lf 13960265924) (lf 17114718415)) (node (node (lf 981871590655615122) (lf 98966650126366) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916265447573) (lf 15101206735) (lf 1711436586065559612))) (node (node (node (lf 10000375941) (lf 3244315) (lf 10000375941) (lf 10000375941)) (node (lf 1368227) (lf 12885450816) (lf 1368227) (lf 1368227)) (lf 103915996946589) (lf 69825498701855)) (node (node (lf 9961593105864873598982) (lf 3342663) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 101716168335497) (lf 106115557105825) (lf 61029808365607)) (node (node (lf 5838725143) (lf 3441021) (lf 5838725143) (lf 5838725143)) (lf 35737416622097) (lf 1794255) (lf 140753462198448)) (node (node (lf 6936696433977169445004) (lf 12080930868) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 101717107859607) (lf 6107586579) (lf 141304358985951))) (node (node (node (lf 4765048839) (lf 3408169) (lf 4765048839) (lf 4765048839)) (node (lf 99517145063557) (lf 15302418532) (lf 99517145063557) (lf 99517145063557)) (lf 69823350956087) (lf 140202833862815)) (node (node (lf 82209907429036952849072140) (lf 3473751) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1532079) (lf 1728707) (lf 66527500738601)) (node (node (lf 963870386419851410) (lf 100065222246416) (lf 963870386419851410) (lf 963870386419851410)) (lf 106114751766673) (lf 14027432077) (lf 1859763)) (node (node (lf 122606352326807) (lf 1925155) (lf 122606352326807) (lf 122606352326807)) (lf 136902151184553) (lf 52232775720983) (lf 17249067233))) (node (node (node (lf 2751537157) (lf 3375413) (lf 2751537157) (lf 2751537157)) (node (lf 56627600613383) (lf 136353804124246) (lf 56627600613383) (lf 56627600613383)) (lf 140200686117051) (lf 12986944728738600517664)) (node (node (lf 10403094675) (lf 3514795) (lf 10403094675) (lf 10403094675)) (lf 11879686309) (lf 56630151012359) (lf 15906676941)) (node (node (lf 32437673631771) (lf 100066027552796) (lf 32437673631771) (lf 32437673631771)) (lf 12148170899) (lf 16040730831) (lf 8389615707)) (node (node (lf 4362346527) (lf 125355600674856) (lf 4362346527) (lf 4362346527)) (lf 12550824091) (lf 1549304248956297302) (lf 3195139)))) (node (node (node (node (lf 1089541) (lf 3293455) (lf 1089541) (lf 1089541)) (node (lf 123705863938193) (lf 105565330604086) (lf 123705863938193) (lf 123705863938193)) (lf 106115557187765) (lf 68725718491165)) (node (node (lf 95118293049477) (lf 3440961) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727649128487) (lf 139653412798566) (lf 57727649128487) (lf 57727649128487)) (lf 35738356162593) (lf 13134550210374361710628)) (node (node (lf 12147925139) (lf 3482023) (lf 12147925139) (lf 12147925139)) (lf 12819243183) (lf 13960265864) (lf 140203773452463)) (node (node (lf 51129237069845) (lf 13087522846) (lf 51129237069845) (lf 51129237069845)) (lf 828761849185206420) (lf 1712333) (lf 140754468946156))) (node (node (node (lf 13221666949) (lf 3391773) (lf 13221666949) (lf 13221666949)) (node (lf 29140078370853) (lf 125357211287616) (lf 29140078370853) (lf 29140078370853)) (lf 7084401006900703232156) (lf 69825364418639)) (node (node (lf 96217938927759) (lf 3260747) (lf 96217938927759) (lf 96217938927759)) (lf 792726454291169416) (lf 9445602264933595545776) (lf 13208337187768711561254)) (node (node (lf 47832446984211) (lf 3359103) (lf 47832446984211) (lf 47832446984211)) (lf 35737416572945) (lf 1053962173398220994) (lf 140753327751344)) (node (node (lf 846763051944411276) (lf 12886237248) (lf 846763051944411276) (lf 846763051944411276)) (lf 828762948696850582) (lf 1728659) (lf 1153061709118554334))) (node (node (node (lf 13355786375) (lf 3162411) (lf 13355786375) (lf 13355786375)) (node (lf 125906229502117) (lf 1597547) (lf 125906229502117) (lf 125906229502117)) (lf 34638576148511) (lf 140202699579599)) (node (node (lf 97317584773257) (lf 3359067) (lf 97317584773257) (lf 97317584773257)) (lf 1053944579064430754) (lf 1679557) (lf 876643)) (node (node (lf 5972877333) (lf 123154966773776) (lf 5972877333) (lf 5972877333)) (lf 11879653521) (lf 1062963875027648652) (lf 8121024600)) (node (node (lf 7010483411371519295630) (lf 16644333688) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1116998273120780456) (lf 12617996333166656798742) (lf 141304224751841))) (node (node (node (lf 9731907719) (lf 3506485) (lf 9731907719) (lf 9731907719)) (node (lf 88859811084653856798556166) (lf 126458870415456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691307167) (lf 141302345490641)) (node (node (lf 12013723795) (lf 3424613) (lf 12013723795) (lf 12013723795)) (lf 11611185293) (lf 14430101703) (lf 15906480301)) (node (node (lf 10404368998033204142098) (lf 117658213859356) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 6863008549520194945170) (lf 16040845519) (lf 8255135803)) (node (node (lf 2214830097) (lf 136350717116456) (lf 2214830097) (lf 2214830097)) (lf 35738222026805) (lf 8255152219) (lf 3293443))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457285) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 4362346513) (lf 12080144436) (lf 4362346513) (lf 4362346513)) (lf 68723570860061) (lf 16846151899)) (node (node (lf 11342585993) (lf 3473719) (lf 11342585993) (lf 11342585993)) (node (lf 127005875314855) (lf 139653010145376) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866527) (lf 1153045214564843680)) (node (node (lf 1220629) (lf 3408231) (lf 1220629) (lf 1220629)) (lf 1433647) (lf 15503777927) (lf 69826438291535)) (node (node (lf 120407194837147) (lf 15771861020) (lf 120407194837147) (lf 120407194837147)) (lf 1387141674136125476) (lf 53331750412305) (lf 17114816699))) (node (node (node (lf 2483200005) (lf 3375385) (lf 2483200005) (lf 2483200005)) (node (lf 1008911880453062800) (lf 125356540198966) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 139100906021021) (lf 69825498701915)) (node (node (lf 918828891648401540) (lf 3227973) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 10920940892388331929636) (lf 17046683755) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1441187619047604256) (lf 129757741858980)) (node (node (lf 810733704834072708) (lf 3252619) (lf 810733704834072708) (lf 810733704834072708)) (lf 12819226767) (lf 745551) (lf 17248936145)) (node (node (lf 51131384569877) (lf 15771877406) (lf 51131384569877) (lf 51131384569877)) (lf 1396149973036711958) (lf 1843409) (lf 2089087))) (node (node (node (lf 1543577607) (lf 3490079) (lf 1543577607) (lf 1543577607)) (node (lf 55528894341157) (lf 138551351017536) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808193998979228) (lf 140202833862875)) (node (node (lf 927837191354318991) (lf 3244369) (lf 927837191354318991) (lf 927837191354318991)) (lf 876591) (lf 1597507) (lf 130857387704486)) (node (node (lf 118209782145171) (lf 3539327) (lf 118209782145171) (lf 118209782145171)) (lf 11879702697) (lf 5436448781) (lf 811059)) (node (node (lf 52231030431767) (lf 14362632278) (lf 52231030431767) (lf 52231030431767)) (lf 136901614297269) (lf 1720468) (lf 141304359002361))) (node (node (node (lf 13355901063) (lf 3326251) (lf 13355901063) (lf 13355901063)) (node (lf 8412526037914533249156) (lf 17046683715) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216672799) (lf 9371954918371161129118)) (node (node (lf 7674638256168252850312) (lf 3277149) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7315267629) (lf 15369543813) (lf 2056427)) (node (node (lf 10330573015638220111880) (lf 138548129792016) (lf 10330573015638220111880) (lf 10330573015638220111880)) (lf 3959857203) (lf 5436465167) (lf 2097401)) (node (node (lf 8191210140077751713934) (lf 98967321215016) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4228341787) (lf 118211594469526) (lf 17249018081)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 88521357631633) (lf 125356405981236) (lf 88521357631633) (lf 88521357631633)) (lf 35738221912093) (lf 1126021967331868826)) (node (node (lf 24740957921293) (lf 3391803) (lf 24740957921293) (lf 24740957921293)) (node (lf 127005875298439) (lf 136354743648356) (lf 127005875298439) (lf 127005875298439)) (lf 140200551768223) (lf 15504023779)) (node (node (lf 1946329093) (lf 3539303) (lf 1946329093) (lf 1946329093)) (lf 7449485359) (lf 8486466157489704943750) (lf 17114718439)) (node (node (lf 120407194820755) (lf 10603487262) (lf 120407194820755) (lf 120407194820755)) (lf 1387141674136010772) (lf 15101206735) (lf 68726792364093))) (node (node (node (lf 10000343173) (lf 3490073) (lf 10000343173) (lf 10000343173)) (node (lf 417827) (lf 136351656640566) (lf 417827) (lf 417827)) (lf 106115557073053) (lf 53332690001951)) (node (node (lf 43432789811215) (lf 3227975) (lf 43432789811215) (lf 43432789811215)) (node (lf 101716168335525) (lf 139654889193596) (lf 101716168335525) (lf 101716168335525)) (lf 106115557171377) (lf 1892455)) (node (node (lf 5838659603) (lf 3375485) (lf 5838659603) (lf 5838659603)) (lf 1450033) (lf 1794253) (lf 17248919729)) (node (node (lf 88521223397525) (lf 11274616867) (lf 88521223397525) (lf 88521223397525)) (lf 101717107957927) (lf 1728595) (lf 1720444884026638398))) (node (node (node (lf 4764852231) (lf 3227943) (lf 4764852231) (lf 4764852231)) (node (lf 99517413531813) (lf 15033172035) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956091) (lf 123710025162911)) (node (node (lf 26939175837705) (lf 3359063) (lf 26939175837705) (lf 26939175837705)) (lf 1417379) (lf 811075) (lf 66527500755045)) (node (node (lf 118209782145159) (lf 10939924496) (lf 118209782145159) (lf 118209782145159)) (lf 106114751766697) (lf 7315496973) (lf 2056403)) (node (node (lf 86441664369572614550765582) (lf 15302156388) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115288703145) (lf 1761367) (lf 17249067257))) (node (node (node (lf 1140924423) (lf 3326257) (lf 1140924423) (lf 1140924423)) (node (lf 56628003282983) (lf 126458199326806) (lf 56628003282983) (lf 56628003282983)) (lf 96114251522628260181950494) (lf 53332690051153)) (node (node (lf 1812111379) (lf 3408225) (lf 1812111379) (lf 1812111379)) (lf 7315365933) (lf 1630279) (lf 13429720636300764741676)) (node (node (lf 1261056276323008520) (lf 10940022812) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 92484965266054652776169490) (lf 7449731087) (lf 17181909176)) (node (node (lf 35736342749213) (lf 13087604776) (lf 35736342749213) (lf 35736342749213)) (lf 16845873339) (lf 6510288983) (lf 9482770506747171569856)))) (node (node (node (node (lf 1335443) (lf 3227913) (lf 1335443) (lf 1335443)) (node (lf 123705863954577) (lf 136351522422836) (lf 123705863954577) (lf 123705863954577)) (lf 68723570810925) (lf 68725987057741)) (node (node (lf 86321394720901) (lf 3350935) (lf 86321394720901) (lf 86321394720901)) (node (lf 8486322024707295297670) (lf 15772467302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371806279240076607646) (lf 13134568226422340206660)) (node (node (lf 10182836931262867980292) (lf 3285391) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 7449600047) (lf 114362498449544) (lf 17114718383)) (node (node (lf 981886983818403986) (lf 100066161770526) (lf 981886983818403986) (lf 981886983818403986)) (lf 101716973625493) (lf 123709085573265) (lf 14020088513050138345532))) (node (node (node (lf 11074117765) (lf 3277083) (lf 11074117765) (lf 11074117765)) (node (lf 1466531) (lf 13087801408) (lf 1466531) (lf 1466531)) (lf 139100905971885) (lf 69825364451415)) (node (node (lf 87420906365063) (lf 3162443) (lf 87420906365063) (lf 87420906365063)) (lf 101716168319113) (lf 106115288670369) (lf 61029808136231)) (node (node (lf 3691175943) (lf 3473789) (lf 3691175943) (lf 3691175943)) (lf 35737416605737) (lf 1925327) (lf 130857723101360)) (node (node (lf 720662262378037388) (lf 12214255651) (lf 720662262378037388) (lf 720662262378037388)) (lf 105015642742935) (lf 12470404365078690807826) (lf 141304358985919))) (node (node (node (lf 79187223900077411688054791) (lf 3424553) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 125906229469349) (lf 15435874371) (lf 125906229469349) (lf 125906229469349)) (lf 35738356146207) (lf 140202699612375)) (node (node (lf 82209907429036952849072136) (lf 3490135) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1925295) (lf 1859779) (lf 1925227)) (node (node (lf 963870386419851398) (lf 105562780467216) (lf 963870386419851398) (lf 963870386419851398)) (lf 12953460909) (lf 15906480325) (lf 1728691)) (node (node (lf 87421577519247) (lf 1335403) (lf 87421577519247) (lf 87421577519247)) (lf 864792845495992488) (lf 12617996333166656897094) (lf 17249067201))) (node (node (node (lf 2751602697) (lf 3391797) (lf 2751602697) (lf 2751602697)) (node (lf 56628540203047) (lf 138552827412566) (lf 56628540203047) (lf 56628540203047)) (lf 106115691372719) (lf 12986944728738600452128)) (node (node (lf 12013707411) (lf 3539297) (lf 12013707411) (lf 12013707411)) (lf 12685025453) (lf 56630687883271) (lf 15906676909)) (node (node (lf 50029859676187) (lf 105563585773596) (lf 50029859676187) (lf 50029859676187)) (lf 12550856883) (lf 14966972615) (lf 8389615675)) (node (node (lf 6509830175) (lf 126455112319016) (lf 6509830175) (lf 6509830175)) (lf 16845856923) (lf 1794139) (lf 3227907)))) (node (node (node (node (lf 872488965) (lf 3326223) (lf 872488965) (lf 872488965)) (node (lf 123708011454621) (lf 12214362166) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187741) (lf 12839366271999406604316)) (node (node (lf 112710479093893) (lf 3473729) (lf 112710479093893) (lf 112710479093893)) (node (lf 57727112241161) (lf 16643981419) (lf 57727112241161) (lf 57727112241161)) (lf 11806208975238779502624) (lf 13134568224772871192612)) (node (node (lf 99516339626117) (lf 3359091) (lf 99516339626117) (lf 99516339626117)) (lf 16040468655) (lf 13960249480) (lf 140203773255855)) (node (node (lf 51131384569883) (lf 117658348077086) (lf 51131384569883) (lf 51131384569883)) (lf 846776247694688404) (lf 14027432081) (lf 1153060609606910140))) (node (node (node (lf 13221798021) (lf 3440925) (lf 13221798021) (lf 13221798021)) (node (lf 55528357437477) (lf 126456722931776) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697964) (lf 69825364418591)) (node (node (lf 113810124972175) (lf 3293515) (lf 113810124972175) (lf 113810124972175)) (lf 828755251310133384) (lf 9445602264933595545760) (lf 13208364209366475784230)) (node (node (lf 47832447049751) (lf 3383707) (lf 47832447049751) (lf 47832447049751)) (lf 11215841098488869093392) (lf 1679437) (lf 1007715)) (node (node (lf 846764701413179532) (lf 1597475) (lf 846764701413179532) (lf 846764701413179532)) (lf 855785096552431766) (lf 14698602707) (lf 1153061709118554302))) (node (node (node (lf 10134610055) (lf 3195179) (lf 10134610055) (lf 10134610055)) (node (lf 125906229436549) (lf 16643981379) (lf 125906229436549) (lf 125906229436549)) (lf 69823216705591) (lf 122609976598687)) (node (node (lf 6493974569610265067656) (lf 3391835) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1417261) (lf 15369609413) (lf 1007723)) (node (node (lf 5972959255) (lf 125353990062096) (lf 5972959255) (lf 5972959255)) (lf 12953460881) (lf 1695823) (lf 991336)) (node (node (lf 8191075032088930599054) (lf 16912449571) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1116998273120764072) (lf 12617996332616565440534) (lf 141304224751809))) (node (node (node (lf 11342520455) (lf 3522869) (lf 11342520455) (lf 11342520455)) (node (lf 100617059377319) (lf 15033262176) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117039) (lf 141302345490593)) (node (node (lf 14161207443) (lf 3457381) (lf 14161207443) (lf 14161207443)) (lf 15906218149) (lf 15503843527) (lf 139104127590605)) (node (node (lf 10404369013426366930962) (lf 123155772080156) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1482805) (lf 14966972559) (lf 17114833147)) (node (node (lf 4362346525) (lf 138549740404776) (lf 4362346525) (lf 4362346525)) (lf 35738222026781) (lf 6241869851) (lf 3326211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2ac60f784530945 0x2ace278862b0bad 0x2ad6415892911e1 0x47c12d84350741) (w 0x2ae61b883ba956f 0x2aee08f82550741 0x119c55ec7730f59 0xbec17e81b4957f)) (q (w 0x11d423f82dc9583 0x2b163a087ac9587 0x23ea563c7d90d15 0x233c2ee48fb9266) (w 0x5b4564c827101e 0x29e2ac80a69597 0x2b3631785ef0bb9 0x233a567c65d0bc5))) (q (q (w 0x24fc4404ad1927e 0xe9c56ac82715a7 0x2afa56bc36502d2 0x24cc4984ad98c6a) (w 0x1e4456ec8ef15b7 0x2b7e37586170cea 0x2b860388075000d 0xb2c232826d0749)) (q (w 0x1fe44258861049a 0x1c3f887f70fe6 0x2b8e19580c4849b 0x38a572c7550d8d) (w 0x2ee29e80a90176 0x662573c74f0f79 0x2ba60db81bf07da 0x2bae2ec8ad1104d)))) (q (q (q (w 0x2bb63d68743074d 0x201440589431112 0x14f2577c8d311ae 0x1762578c6530c92) (w 0x46c00d4af38e92 0x2bd62e285c7007a 0x1e7457bc74f0b8d 0x2bee1b283a695f3)) (q (w 0x1dfc3ce4afd827e 0x2c0649f893c95ff 0x2c0e0c181190369 0x2c1632584fd0bd1) (w 0x494583c4e50b91 0xe22585c74f1613 0x1d242058b0d8222 0x2b3609a8acc961f))) (q (q (w 0x11ce239847d05b9 0x20f2588c68d0d71 0x2c4e477883d9266 0x2c563bf87cd0f41) (w 0x2a0c4d482191489 0x21e4494883e962f 0x2c66499889a907f 0x2c6e3e987c7148d)) (q (w 0x2c6c55787df1491 0x2c7649688b89637 0x1e8258fc5a70d01 0x10b458a4b218efe) (w 0x2c9649f88ec9647 0x247c3a54b27927a 0x123c16e491f901e 0x2cae3e387669653))))) (q (q (q (q (w 0x1792596c92910f1 0x1f02597c5b90cc2 0x2912598c6610902 0x2c6c5558aad0f9a) (w 0x242c48e88d49637 0x2cd656988749667 0x1a9259bc48d0775 0x233a59cc4e30de6)) (q (w 0x2cee2eb8b25964a 0x228459ec8f511e5 0x2d0658c8876967f 0x2cbe53a8b2f1559) (w 0x1ea25a1c5030bcd 0x13742e24b458e82 0x2d263bf879e968f 0x17a25a5c371166d))) (q (q (w 0x2d3e3308b4d8a0a 0x2d325a8c4550f59 0x24fc44c4b538c9a 0x2d5e3e58b2096ab) (w 0x14725acc6cf14f5 0x24b44194b5b8b4e 0x2d7656988989067 0x17325afc34f05b9)) (q (w 0xd6c2624b6189ba 0x2d9644083a496c7 0xe2a5b3c5a70d15 0x1bcc3d24b6986ca) (w 0x2db63a8879e96d7 0x21025b7cb5d094d 0x23ac45f480b9016 0x2dc6165852910ca)))) (q (q (q (w 0xe6a5b9c2850779 0x2dde08e8b7586ea 0x12f25bcc11d0035 0x141400d4b7b86b6) (w 0x2dfe12783a096fb 0x219a5c0c42d0f41 0x171a433c2cb1002 0xa141df4b838b72)) (q (w 0x1d1c34e4b8588f2 0x2e2621c87a0970f 0x2afa5c5c78305b9 0x14725c6c677164e) (w 0x21da5c7c51b0aa2 0x298400d4b919266 0x1be43d24a6193ba 0x2e5647a887c9727))) (q (q (w 0x17325cbc5050bcd 0xefa5ccc4dd0236 0x121416e4b9b84fe 0x2e7e5aa893c973b) (w 0x2d042544ba1894e 0x2df62698b7c9747 0x1e9233fc67f0f41 0x19145a64ba58dd2)) (q (w 0x2ea649f8904974f 0x1de43d64bab91f2 0x2ebe3c0860e975b 0xb02432c8650595) (w 0x15e43904bb18512 0x2ed63f6873a9767 0x183a5dbc5570e65 0xb0a5dcc5c30312)))))) (q (q (q (q (q (w 0x17625ddc34f049e 0x200c4414bbd958a 0x2da41b28877074e 0x26444ce801a977f) (w 0x2f0630d81ac933b 0x8d411b83bd1371 0x2f161ad82c09787 0x24d25e3cb5d0945)) (q (w 0x1e541c48b2d965a 0x2f26088861b0832 0x1e525e5c9291269 0x2f3e1c78bcd965a) (w 0x29e25bcc12516f1 0x226c25184550f9e 0xd941c488771006 0xa1c1ea8a231472))) (q (q (w 0x2f4e30d879497a3 0x1f6c53c8a770ee6 0x21e440289350f9e 0x2f444f88243071e) (w 0x29dc3ef8a38900b 0x173243cc4190816 0xbfc1308bd18076 0x138c35286a9055e)) (q (w 0x44443c880514da 0x1d9c3b682351416 0x2d8429e48058402 0x21e65bc85c70b76) (w 0x2de65398235100a 0x6c26e81210b99 0x2bd42dd85bd0a7a 0x29cc5bc897d15eb)))) (q (q (q (w 0x8d426984ff0a06 0x256a5bcc6c100d2 0x1ed43c54bd5867a 0x1ed616b82d50c0e) (w 0x1e541d28ad3125d 0xe925ebc77308aa 0x22642514bd988aa 0x11545e383a497b7)) (q (w 0x2c6658c893097bb 0x24a444e4bdf8946 0x18243324be190ae 0x2f8e0f281dd0aee) (w 0x222c2ef880d11b1 0x2f9e27186a897cb 0x147a5f4c7890eb1 0x2fb626e8beb8b3a))) (q (q (w 0x106430d8bcd070d 0x2de62f78b7897df 0x245243cc23510f1 0x2fc63858529163a) (w 0x24a44694bf388b2 0x1ef25fac94311a7 0x24a44424bf78efe 0x1eb41d288859286)) (q (w 0x2fee49387f697f3 0xb725fec00710c2 0x24a442b4bff886e 0x2ffe2128bfe90af) (w 0x1e525fdcbfb1175 0x1e52600c8031262 0xd941c34c0395ba 0x2fee5fd8528980b))))) (q (q (q (q (w 0xe72603c73f0d31 0x18b42eb4c0986e2 0x30360c3860e9817 0xb72607c3650749) (w 0x1a72213c4270876 0x2c9c3d64c118486 0x116c31a86791827 0x1ffe40087fe982b)) (q (w 0xb72400c3750209 0xe741cd848305f6 0x1d6260bc3711572 0x23bc33a4c1986ee) (w 0x235e47a88d69837 0x20c28f4c1d9112 0x2dd608c8b74983f 0xb72610c7710f59))) (q (q (w 0x11545fc4c2386ee 0x309e3c08758984b 0xe2a614c7730f29 0x2b7433d4c2b8476) (w 0x30be23884be985b 0x30c633a8b3f0945 0x1e5259dcb3b0ce9 0x2d042514c3397be)) (q (w 0x14f261ac3891683 0x1cec39a85710dfa 0x300c33a4c3789a6 0x1cec17c87329807) (w 0x30ee59286749873 0x30f63998c390e05 0x30fe18d82b30521 0x1e4a620c78705b9)))) (q (q (q (w 0x10342548c439632 0x82c2068bdc988b 0x30741d44c4786ca 0x4ec1b285dd1893) (w 0x2f8c4cc4c4b8c5a 0x313633581e903ee 0x20c2627c1070379 0x10bc2394831901a)) (q (w 0x314610884c50986 0x1fde3fc87f7000d 0x1c0a3fcc80f16c9 0x2d9639a873b0aa6) (w 0x5b2629c18503c1 0x16fc5f44c5580ee 0x315e433891a97d3 0x161462cc6e90e6d))) (q (q (w 0x31762c2873698b7 0x8d41468c230775 0x31861b8839898bf 0x222a42dc80d10b5) (w 0xa0c16e488b901a 0x2036406887e98c7 0x302243fcbfd0595 0x21841654bfd878e)) (q (w 0x30263a383a490c3 0x14a2632c73f0d2d 0x107416e48bb9176 0x10d421182dc98cf) (w 0x31ae521897718d3 0x2aba636c7cf1551 0x31c63e78c6f8fb6 0x31ce3c2865b1819))))))) (q (q (q (q (q (q (w 0x20a263ac06d02dd 0x5bc63bc8771266 0x31ee47d885498f3 0x2f6263ec2fb0735) (w 0xdf25b7c45516de 0x1d0c5a841018202 0x32061e38c6098ff 0x1a9a641c3c71571)) (q (w 0x4cc1d54c858e02 0x82c1008976990f 0x322e3a187ac9913 0x1fc63f987f1000d) (w 0x12a23f9c467190d 0x247442c4c8d9136 0x19d2647c82d10b3 0x31242ed4c918402))) (q (q (w 0x324e09d83651893 0x310264ac1290bb9 0x196c3e24c418dce 0x188c60d4c978f0a) (w 0x4dc0b64c1b9006 0x326e0c3853c9933 0x2274415c9291055 0x327e1bb83f8993b)) (q (w 0x302a650c4530755 0x1efa651c62d1876 0x8d461f4ca58efe 0x329e3a187a8987f) (w 0x10f2654c135132d 0x113c62b4cab8602 0x1ea43d683170e16 0x2d565aa88ce995b)))) (q (q (q (w 0x28e2657c1070b8d 0x32c650e8a051896 0x1a426984ff10f1 0x32ce3ed876690f3) (w 0xea265ac3d30ed9 0x1aa265bc5db0e92 0x233c65b4cb989da 0xb5c43c4cbb9102)) (q (w 0x12a464e816c90f3 0x32fe1e3876c997b 0x8d465a88790522 0x1154619487980d2) (w 0x12343e24cc18ee6 0x3316089816e9987 0x19e43c9832f18b5 0x2264476892f0952))) (q (q (w 0x4a431185e498b7 0x312c5184cc78cea 0x60c0dc4cc994ee 0x311c3f48a389997) (w 0x32cc2818cc91896 0x312e277826b16f2 0x1a411a84d315e9 0x1e2c080875895eb)) (q (w 0x15ec2bb81e7030a 0x2f244ba8af50a6a 0x16bc3a481290892 0x302c2ee8abd132e) (w 0x203c467893d159a 0x32c4105840d18b6 0x28b4511862d0fd2 0x140c66487731896))))) (q (q (q (q (w 0x9ac11a84ef0f4e 0x32cc5bc86c10d86 0x1d0c3ca410190f2 0x24c4658c3891897) (w 0x30d2498c80310ee 0x1d643e283630892 0x128a664c5bb0f0a 0x1f1440184491136)) (q (w 0x2f241c4877110ee 0x3336088840d0416 0xe246668c1b10ed 0x186c088840d0416) (w 0x4043e78a329837 0x333e6368af4999b 0x333a62cc32f18b1 0x2632667c10109fe))) (q (q (w 0x333e66781010f9e 0x23bc2dc8cc70751 0x203c4018a791102 0x1d0443a88771926) (w 0x186c60d8bc90712 0x13bc2068ccf0222 0x4045bc86c304d6 0x22061058ccd06ca)) (q (w 0x2e564178b950711 0x2206080888118e1 0x40444087cf1491 0x2c9433c41018fd2) (w 0x1d2465148818bba 0x306e3b9861b1792 0x404649c3cb0ed9 0x33361ac80e4998f)))) (q (q (q (w 0x60c16e801b013a 0x2bd204ec1df0906 0x13bc60d897709fe 0x28e45248a4316f2) (w 0x27462641df998e 0x290c034823509a6 0x7dc4cc8c8903d2 0xb7204ec20912ae)) (q (w 0x6c0c28097199a 0x2741db814303c6 0x2bd42bd85710aee 0x824644899912ae) (w 0x134c0ef81e903ee 0x4041468069046a 0x140c3e78cc71486 0x2743f48a46813b))) (q (q (w 0x13b42e6409d9966 0x21dc5878c0a83bf 0x20a44078803119e 0xa8c34e4c4d904e) (w 0x23fc60584a90e8a 0x200c40488cf1136 0x21d443b887b101e 0x138c5488243071e)) (q (w 0x259c2d5851f09b2 0x31340b7806d00ee 0x444205820b18e2 0x29dc27f8af51316) (w 0x2a9404e8b7909de 0x32cc080828713fe 0x1d3c5a348098a06 0x200c4778678919f)))))) (q (q (q (q (q (w 0x32b43d488770aca 0x203c121893d071e 0x41c2718c5b1302 0x171c2e2862d05be) (w 0x1e143c4898d05ba 0x26144b888cf0a7a 0x134c57a897d12da 0x1b9c206820b046a)) (q (w 0x1abc27f87710e9e 0xa341438b790d86 0x140c04e88090202 0x27c43168a009007) (w 0x16f41bc8758901f 0x46c0c1810490ef 0x261624387c4919f 0x313631687cf1435))) (q (q (w 0x80430d88ed0cea 0x2bd465d8973127e 0x282c50c8a150276 0x13bc13581011406) (w 0x1d9c43c8cb316f2 0x1e5a080c50309fe 0x1cdc50d86e90ee6 0xcf44a985ab0f9e)) (q (w 0x228449c84a9065e 0x313433a88f311ea 0x82c4b9861b0826 0x28544f38a0515ea) (w 0x21e45bc86c31416 0xf3428184ff0ece 0x1e5e3b681010796 0x254e49c887d1961)))) (q (q (q (w 0x278c5338bfb15c1 0x14f4664880f154e 0x188c315851f09ba 0x4bc30085470b0a) (w 0x6b433d867500da 0x23cc0b781690352 0x254c47a882f1082 0x44430d88051836)) (q (w 0x1b0c36084d309de 0xf34281887916f2 0x274206820b0202 0x1e5c3b684ff0ece) (w 0x17340178bea8c03 0x6c2dd84e50a7a 0x180440188770eb2 0xebc36084d3046a))) (q (q (w 0x1a427f87670202 0x31b2300c7970eda 0x4844c346c39946 0x1394361861b0b9a) (w 0x21dc3ac801b0b5e 0x82c30086e714e6 0x13bc11a8797013a 0x1d9c5bc86c109a6)) (q (w 0x4041d7850300d2 0x202450c409d8eda 0x32cc43c8767013a 0x40649f8852813b) (w 0xe1a300c1870371 0x23242c646c19682 0x7c460146c391d6 0x16e42f247978832))))) (q (q (q (q (w 0xfdc1fa87589007 0x14a458e88e8900b 0x10fe1f6843e9013 0x312420c7871309) (w 0xcf425440c58646 0x23262148c6690f3 0x111a474c2fb0885 0xe22220c44105a2)) (q (w 0x2d741d54447966a 0xf1c3b448f3894e 0x7842bd8c9a930b 0x261e2698af103ca) (w 0x2a1a570c64f0d05 0x1d9c04e8af18fce 0x2c7626c85cc95eb 0x17225a0c85b054d))) (q (q (w 0x7fc2544b798b72 0x24fc47c4bfb8826 0x1d9c3e78af49837 0x50c0c681e695eb) (w 0x116c3d64c4d8906 0x1d1c34c4c5b8c7e 0x1cd2636c38b18cf 0x54a64dc73b0aa6)) (q (w 0x39a651c0170026 0x16a428b4cb1817a 0x5d40bb8b709977 0x24f660d893c998f) (w 0x306e16682d10925 0x54a664c68f0d91 0xb72667c00b0012 0x2f2c47e4cd18e3a)))) (q (q (q (w 0x178a669c7931797 0x19142f14cd58c96 0x17042f34cd78b7e 0x298266dc14719b3) (w 0x337e0328cdd828e 0x338620f842f05b9 0xb441b982650731 0x19c03483bc99c7)) (q (w 0x1c1c3848b7099cb 0x33a63a286bc99cf 0xeb2675c68f0d8d 0x250c44387b10e86) (w 0x24244858929123a 0x33b61a584c2875b 0x130c262847719c1 0xb746708c2e99df))) (q (q (w 0x30be67783570696 0x1aea678c59b0d15 0x24a447e43ad875a 0x13141ab847291fb) (w 0x24744854cf3897e 0x1a2267ac6bd1217 0x193c3444cf78b2a 0x406080890499f3)) (q (w 0x21fa482c0ad198d 0x5d40b980ab015a 0x2ae0f681cb039e 0x1dba056c91d11fd) (w 0xfac47448ff8fce 0x11ca474c39d0736 0x33ee25f84c506aa 0xb7267ec0bd0659)))))))) (q (q (q (q (q (q (q (w 0x1314238847706ae 0xa341dc4cff897e 0x33a667485da9a03 0xfe2681c47105b9) (w 0x11ec1dc4d05830a 0x342626c869c9a0f 0x342e01780310741 0xa42686c1850371)) (q (w 0x343e19083b700ca 0x1b22688c6f30f3d 0xcc3544d1380ba 0x1b343a687be9a2b) (w 0x34663aa839c9a2f 0x2a268dc5a70e75 0x1ffc0034d1d8ab6 0x6b40478cc68fff))) (q (q (w 0x2322663c1ed0352 0xa3c1de4d1f8696 0x130c23b88c89a43 0x2f40f24d23898a) (w 0x349e05b80e69a4b 0x2e72249c3eb0925 0x97c1ce4b9d8916 0x2ae419083bc9a53)) (q (w 0x1a3435d4d2b86e2 0x2ae469584929a5b 0x31f663e839c8927 0x1294451c8a51145) (w 0x2e7455c44a5928e 0x34c601b81be9a5f 0x124a699c68d0d79 0xdc41cd8d2b182e)))) (q (q (q (w 0x34d619e89648927 0x160a69bc47b1571 0x31043df4d39817e 0x172427182649a77) (w 0x2eac34e4d3d873a 0x55c00881549a7f 0x86423984c282ab 0x350603283b882af)) (q (w 0x1a92484c9291211 0xb72494c6f509be 0x11126a1c4310842 0x1efa222c2cd05aa) (w 0x1a3c3624d458ea2 0x212645288489a8f 0x2d6a6a4c7730f55 0x1dcc62d4d4b8a0e))) (q (q (w 0x1f0438b8c409a9b 0x116c5d04d4f8f86 0x2ca46a74ba19a9a 0x33fa594c70f1082) (w 0x131268fcd231a3e 0x1f02691c42906ae 0x354662082dd090e 0x9926a9c63f1579)) (q (w 0x2b8a01bc03705fa 0xe40534ae38b02 0x31603080c4814f 0xda687c2351a1d) (w 0x8d414940378466 0xdf611b837c8527 0x1c823c5c6e70f15 0x134c28747218dc6))))) (q (q (q (q (w 0x1a4626b86908a1f 0xa5a148c2350521 0x8d414a4297846a 0x1c0e3708702852b) (w 0x982132c23304c9 0x8cc13342618466 0x9a6119826884cf 0x2eca131c23304c5)) (q (w 0xf0c69b4bb38dc6 0x1bc636c86f09a6f 0x9ea377c6d90ddd 0x8b413e427b845a) (w 0xdbe117836e84fb 0x13e22dbc4cd0b6d 0x132c27d44f98996 0x92e115824a89f7))) (q (q (w 0x136a386c6db0e19 0x1b6c38544db8992 0x2e160a48b848e17 0x2ec25a7c14b169d) (w 0xf3c5dd4bb180fe 0x31ae4de8c6a9777 0x32826aac3cd0ed9 0xb4c61b4d57827e)) (q (w 0x261e1098986986f 0x33ea671c2d919c5 0x186c3cb4cfb842a 0x339e36d8ce68f2f) (w 0x2ea60bcd2b182d 0x8ac12640bb802a 0x1ff63fe8006849b 0x1a3fac7f5000d)))) (q (q (q (w 0x201c01540078ff6 0x15e40880568057 0xb2a3fdc85d0595 0x218c165480790be) (w 0xbce43482f28597 0xdba408c87106dd 0x22341f4436f90e6 0xfa644783e890bb)) (q (w 0x14a242fc8b70a51 0x22f429448639172 0x21c645f852890d3 0x16da294c8c10a51) (w 0x237430145b7919a 0x223646f860290e7 0x1d2a301c8e10c05 0x24943a5488f9242))) (q (q (w 0x1d2e491874a916f 0x2172422c93f1089 0x24fc439485d927e 0xbce49982f290e7) (w 0x22321f4c93307d1 0x24cc447488d9266 0x208648e8820911f 0x20ba015c91d0055)) (q (w 0x23d4423482f91ea 0x15e47a8056908f 0x210a301c8f50c05 0x22944114843914a) (w 0x1fee49587fa9047 0x1fd242fc92b10bd 0x24b440347f5925a 0x218e4968862900f)))))) (q (q (q (q (q (w 0x213a40bc927102d 0x249c453484f924e 0x229e49388ae914b 0x16da408c9271021) (w 0x245c45845b7924e 0x1e48b8006915f 0x21a2165c9170595 0x23ac40d4869922e)) (q (w 0x2076475881c9037 0x22a241cc8eb1071 0x23ac45948a991d6 0x22ce47588da9163) (w 0x21c23fec8eb0ff9 0x225c40f487191d6 0x20ee44b883a903f 0x6a437c89710dd))) (q (q (w 0x135400d45338a66 0x1346268801a89ab 0x6a44bc9bf0035 0x131c00d48b994ba) (w 0x134e269801a898f 0x6a26bc4d70035 0x14e400d452d8a5a 0x22f64f7801a8a73)) (q (w 0x6a45fca550035 0x299400d48c1946e 0x236e534801a919b 0x6a46eca4d0035) (w 0x296400d48df9442 0x23ae528801a91c3 0x6a47aca090035 0x25ec00d491792b2)))) (q (q (q (w 0x6600c853c8037 0x14f248ec9c30a79 0x5429e400f801e 0x14f64ec891c802b) (w 0x225a348c2390d21 0x275c45c48978452 0x131e4e084c69173 0x2e1226bc23909ad)) (q (w 0x26c445e491d8792 0x22fe4e788be917b 0x2332460c9bd1181 0x279446d48cd93c2) (w 0x23764e388dc91b7 0x238246fc9b911bd 0x272c47548e193a6 0x23d64da88f491d7))) (q (q (w 0x6a48bc94f122d 0x317c1df401b92de 0x248e0fd8c149243 0x31b205dc0090175) (w 0x3c26a49258486 0x2b9c38a8927802a 0x2e1c1c3492b8b7a 0x1944493492d8486)) (q (w 0x16ec37086f91256 0x249e2e38af90b7a 0x17342de84e509a9 0x10344c5492b8b8e) (w 0xd9c43f49338816 0x138c28f493f86d2 0xc4132494f8b4e 0x24b24acc39d18fa))))) (q (q (q (q (w 0x2982496cb9111f6 0x2a8400780150032 0x114c09f83a692df 0x26fe14386c892f7) (w 0x270e4a3888b074d 0x275e32386510029 0x2bf24ecc3010f41 0x110c1cd49ef88ce)) (q (w 0x28263a8878718fa 0x288612b83750739 0x1cd251bcb9d0775 0x114c5194a4d8e1e) (w 0x9541ce4a5188b6 0x1034209897294ab 0x29762ca868094b3 0x24140e74a658ca2))) (q (q (w 0x2be0e780af0396 0x24161b2844715f9 0x29a638782870d8d 0x340a57ccba3070d) (w 0x131425f834906aa 0x2e1e23b84c2970b 0x2e165c28d430692 0xe6260ac7050f55)) (q (w 0x338c1b98c5f8076 0x1a6439f879098db 0x2e2a671c8fb15b6 0xbe63d287a105f2) (w 0x2e2e137827510fd 0x992681c77f0f81 0xe641cd803b05fe 0x35663d287a10ea2)))) (q (q (q (w 0x31b61b98c6d0735 0xd261aa834905b9 0x2eb21aac12d0fed 0x1d3c2f34bad8c4e) (w 0x3576087816e9ab7 0x19d26afc2731a59 0xdcc6824d618c52 0x35963b887a09ac7)) (q (w 0x359e116822b054d 0x1e0432c85bf1819 0x17040a281049ad3 0x4640c183751ad7) (w 0x1d403887fe9adb 0x35c659386749adf 0x1ffc1b5812d074d 0x8fc138826d10ce))) (q (q (w 0x35ce15682ab048a 0x35d6096836d074d 0x35be6ba8d6f1ae5 0x35ce0a684790775) (w 0x28bc4d483710786 0x35e631386749aef 0x25ba6bdc3c318c1 0x1d241d34d7d8cae)) (q (w 0x36063c187a09aff 0x35e2003c0071049 0x83c4bb48258c26 0x48c2e34d7992ae) (w 0x361613986bc9b07 0x4942634d878d1a 0x13f45674d89823a 0x197c32c896e959f))))))) (q (q (q (q (q (q (w 0x2d1c0a685e51b17 0x4243fe4d8d8b72 0x5400c88c09b1f 0x5446d4d91801e) (w 0x3a26c9caa9001e 0x349a6cac0970106 0x12042604d2780fa 0x2dc04c80de9b2f)) (q (w 0x366e1e183ba9b33 0xd526cec4610f59 0x53c46d4137826e 0x367e09983a686ab) (w 0x29845a6c14b1699 0x17142e384e5023a 0xa6c0b64da18b72 0x251c42481ca9b47))) (q (q (w 0x222c5808aec9b4b 0x1e42576c8f711da 0x52c5cb4da78dbe 0x36ae3bb87949b53) (w 0x349c5304407880e 0x5145304dad9b2a 0x2ab453a8b2f169e 0x5140a58a60965f)) (q (w 0x33760a78cdc969f 0x36be185830f0f55 0x36c6185830f0f5d 0x179a6d9c7050e71) (w 0x142c00a4db5829a 0x365e3eb8d968a17 0xd061a087fb10d5 0x230a350c0290d41)))) (q (q (q (w 0x178a6dbc58d10be 0xb9c3784db98a06 0x136c3ff88aa9b77 0x36fe26480291b7b) (w 0x37061b883c30735 0x340a67ec48919f9 0x5344014dc3891a 0x371e3ff88b49b8b)) (q (w 0x21826e4c6dd0d31 0x353a1f2c3e51022 0xf0c23d84bd0852 0x21bc29448118fae) (w 0xc2c18483aa90df 0x369e36c8da69b97 0xaa26e6c68d111d 0x1e6a6e7c22d0456))) (q (q (w 0x10046d54dd185c6 0x374e10a8d969b57 0x45a361c6c310c9 0x17cc3b24007800e) (w 0x375602986bc822f 0x34b618783091a59 0x375e2b4856d0d71 0x136a6eac0511ba9)) (q (w 0x1c3c39d4dd98a82 0x377634686969bb7 0x3182350c2450d41 0x16326efc3c3085a) (w 0x11ca6f0c5270a46 0x219c4894de38df6 0x1ea26ddc6d91b76 0x1eb26f2c6df0db6))))) (q (q (q (q (w 0x73a6f3c44f0ef6 0x1f0a6f4c30b061a 0x5fc0e54deb8e1e 0x37be28186c49bdb) (w 0x18c433c85650f51 0x372636c8dc89be3 0x37ce37682e30f25 0x360a6fac44f0945)) (q (w 0x31943c94df78b72 0x366e1b88d9a98cb 0x13426fcc0ed000d 0x37dc4b54dfb807e) (w 0x100422684a29bfb 0x1bb46038df2889b 0x141408e88be980f 0x16e42f38b090b8e))) (q (q (w 0x5a2700c1291bff 0x3262701c5b9195e 0x9c1544c9980e2 0x37461738dd09c0b) (w 0xab2703c70f0f89 0x25d2704c24500ea 0x37dc4c64e0b9bee 0x5bc64782ac9c1b)) (q (w 0x384638786ca9c1f 0x1eb2709c73f1be1 0x8cc6fd4e158892 0x385e0a683c09bf7) (w 0x1eb26c8ca431b21 0x4cc1d44e198c62 0x387638a8bf69c37 0x2d2621b86fb1691)))) (q (q (q (w 0x39270fcc6d05b9 0x380a710c0bf0b32 0x1f245904e019c02 0x388e00c84d29c07) (w 0x8446a783570981 0x1bba712c7d70902 0x1c2a377c8711222 0x349c45f470b9236)) (q (w 0x35b41af85ab1b2a 0x1472488c9a312be 0x188c02c86790b0a 0x178c07984d111e2) (w 0x17144158b090b8e 0x273c2dc8e011bfe 0x1b4c54485030be6 0x1efa478c1170daa))) (q (q (w 0x378c39e495f9586 0x244451e4de38982 0x82c0fb82091302 0x1b5447881e90402) (w 0x1c5c5ff4117822e 0x24462008df491e3 0x2606198833710c9 0x29b46fac6d50ec9)) (q (w 0x1b1a08bc5f3022e 0x2d226ffc713051a 0x17cc6fa4e018f92 0xd5c6a74e2794da) (w 0x20463eb847b1022 0x64007801511b9 0x1d5c2e34e2994e6 0x6fc01b839f1c57)))))) (q (q (q (q (q (w 0x38be23b84bc9c5b 0x2622716c1231c59 0x36b2718c61b1bee 0x224c2374e33841e) (w 0x17ac3a986c488df 0x2442449c5030e1e 0xaaa71acdab1632 0x114471bc4a717c2)) (q (w 0x4b40be4e3984da 0x2174415816d0266 0xdac2518899113a 0x4b620087770896) (w 0x91403a86a10055 0x19ec3fb85410a8e 0x23f459e8d751932 0x24dc49c888b1062))) (q (q (w 0x1bac3c8893b126a 0xcc419b886116e2 0x35bc37585288057 0x2b4c56d88570f22) (w 0x129c44c889b113a 0x1dcc31886270056 0x2d42015ce3508aa 0x1f12015c02b1ae2)) (q (w 0x1b1468786a18e9a 0x140c3878e111126 0x1cf42d5896490bb 0x1792449c32f067a) (w 0x31f469e493999ba 0x343e5848375023a 0x298469ec5050bc5 0x188c49c83dd1a1e)))) (q (q (q (w 0x35be2dc8b0913ba 0x35c6282814f0bcd 0x298471dc11d0b8d 0x38f62dc8b091ae2) (w 0x195c02c8b8f12dd 0x16e456785e30bce 0x1ba44494e3f8a0a 0x228c56d84a70f22)) (q (w 0x11545a889471282 0x38fc55687ef0ee6 0x28bc1ee8d0f14c2 0x2c247188d6f1c7a) (w 0xa64335878d0b72 0x45c5228a7513ba 0x32944788b209127 0x27743e48b49173a))) (q (q (w 0xaa2478caab1542 0x379c5b84e4184d6 0x387e5ff8e1e9c87 0x19744b786f90f39) (w 0x387c38b8bf70cae 0x27743bf87c91692 0x128a5a4caab1542 0x2d2270fc82b113a)) (q (w 0x5ba478c8f107ba 0x2e7c3d74b49993a 0x38f45174e45894e 0x2d3c6c585e89c8f) (w 0x392e03e851c9c93 0xcf44b28e4d8b56 0x31fc1d34e4f948a 0x226463fcad31602))))) (q (q (q (q (w 0x4cc7278e51894e 0x29842828e491352 0x28bc1ee84551a1e 0x35bc71e8b09168e) (w 0x224c4788aad0b72 0x29d44ee8299148a 0x2b0c6a74893822e 0x40415548f18fae)) (q (w 0xd2c5618d3a9a1f 0xaa269dc7d706ae 0x1a34139869d18f6 0x10ac0918dc09adf) (w 0x38f658087ac9b83 0x35dc40886351559 0x35de31189dd145e 0x393e22e84630681))) (q (q (w 0x36ce6af86e91b65 0x221c47d890b0d32 0xa8472783ab1106 0x25ba150c2730d1a) (w 0x2dc438a87850a7e 0x117423187c30f82 0x297c54f89db0892 0xe6425680e89c9f)) (q (w 0x1f0c39c87510606 0x357c11d87050f7a 0x221c42c890b054e 0xa8472783ab1ca7) (w 0x26a409986290c66 0x1dc4b285ab1ba6 0x126454f89db00da 0x23c41ab842905be)))) (q (q (q (w 0x1f5c4ee8aa10c46 0x2845974e5584e6 0x216c154823b060a 0x357c4b7890f0dfa) (w 0x1f0438287150f0a 0x10a43eb84810f86 0x277455088f106ae 0x2ab442e8a9904e6)) (q (w 0x29d46bb82990c46 0x13bc57385e28143 0x2b9e6af86bd0e0a 0x393c1d588871216) (w 0x26a409986290c66 0xb7c3eb8e550142 0x1a344ee8aa111e2 0x2ab442e8a9904e6))) (q (q (w 0x29d46bb82990c46 0x2ab442e8a990da2 0x2863118a750532 0x18a61af82150981) (w 0xd7c2d582151bc5 0x36844d446338fc6 0x188c0508635165f 0x224c08b8a75151e)) (q (w 0x145c01789588143 0x337c4b784e10b3a 0x341c32b865d0bc2 0xdc41e188111a6e) (w 0x15ac35e45e193ba 0x9cc34686d11abe 0xdb4231887e99bf 0x4cc70d83ab06d6))))))))) (q (q (q (q (q (q (q (q (w 0x16ac1508e531aef 0x1d4038807712ca 0x297c54f89db00da 0xd5c21482df0932) (w 0x2a8447882730da2 0xa8609987d713ba 0xd8c083823b073d 0x216c70d81650552)) (q (w 0x378e099888b1062 0xa846f1890f15cd 0x2a8447884290fae 0x9cc34686d113ba) (w 0x2cbc14c885d1532 0x21763878c9a8543 0x8fc15382e70d31 0x222c42d88fb1aee))) (q (q (w 0x1d2a573c90f120e 0x1dd430881790c06 0x218c555836d0b6a 0x1ce445686f90fea) (w 0x1af466f870509f2 0x2a7c4ed8ae71abe 0x9cc346853f14be 0x217454c81798da2)) (q (w 0x1c403b896506be 0x180e2ce87d700ea 0x1f5c3878d3b10b9 0x2c427a805690bb) (w 0xaa4197824502f2 0x243c486885b0556 0x15e139813319be 0x118c386823f18ad)))) (q (q (q (w 0xeac6af82a906d6 0x2b4c5d488591c36 0x9cc0998827105a 0x5e626e85c88163) (w 0x13d60b281070b72 0x13d436880570161 0x1674301885d1532 0x19744d4896f0266)) (q (w 0x28bc15086570cc2 0xa6455687d70bc2 0x2a8454f89db13ba 0x224c08b8a75151e) (w 0x2b6459740578142 0x38c433a88ed1602 0x2c672387e31556 0x1e42150c5b91b71))) (q (q (w 0x23b456d8ba91b66 0x1dcc718867511de 0x1e0405d8a6089eb 0x171c3d086fb023a) (w 0x17866c18aa10f4a 0x1782301c4fd0bc5 0x1786555842d168e 0x2c41508a9909ea)) (q (w 0x391c54785b91612 0x25942d5835f00da 0x1c143d440b180ee 0x23b4580873b09eb) (w 0x24363b98e310cea 0x15c53a80a10161 0x2ca058c1171126 0x211c45a81cf103e))))) (q (q (q (q (w 0x1af4384888909f2 0x2b9c1d687f319be 0x119c54c868d04e6 0x5846d089a90542) (w 0x297c54f89db0162 0x29d40508e47151e 0x1c403a8057022e 0x74c07140b180ee)) (q (w 0xa8454c4b2f81d2 0x2a3c0588c578da2 0x2aaa058c11714ea 0x35de3f186751c62) (w 0x36ce0b68ad50fe5 0x1b24362832505b9 0x1e8437d874d0f06 0x4cc6d94de38f4a))) (q (q (w 0x3bc6e384f89b67 0x73c0e58245009e 0x211c15486bd02ca 0x1c1c42c890b105e) (w 0x1fcc1d688871112 0x4cc54c868d04e6 0x36844d482a108ce 0x315c53a8a5f13b6)) (q (w 0x29d45478e470162 0x2c602b80a1022e 0x219262bc5030a39 0x1c2427c845f1162) (w 0x337c35e87ad0dda 0x2ea458087911abe 0x23b43b98e3115b6 0x1f8c6bb8aab11de)))) (q (q (q (w 0x1a3453a8a9f13b6 0x24342f04d7784e6 0x2c2462b8a991aee 0x16ac1af8a750b72) (w 0x29d40508e47151e 0x224c038806d00ae 0x178608b807712ca 0x17843688c571531)) (q (w 0x1b403b89650b56 0x178608b8a75151e 0x1b2c3a187050f61 0x2b4c580826b074e) (w 0x26a441384671b66 0x179c0948b4f02da 0x243628185b91612 0x35de2c8859d12dd))) (q (q (w 0x362c6d0c5b9168d 0x9cc6d989a91b8f 0x391c2f0890d1532 0x45c53a80a10162) (w 0x221456c45e180ae 0x362a6d9c7f3121b 0x5cc3fa4e31968e 0x360c0e588ad1312)) (q (w 0x337c35e884709f2 0x119c3f98ae71112 0x1a341398dc71352 0x16ac62b8a990da2) (w 0x1c403b816112ca 0x2a7c4ed806d00ea 0x2b9e53a85b914be 0x251c4188caf02c9)))))) (q (q (q (q (q (w 0x1f8c6f14dc795b2 0x26a46e38aab085a 0x140c2f38129169e 0x16e45848aa113ba) (w 0x5d4027887e9bc7 0x73c122823f0212 0xaa435e81650396 0x2164485882f108e)) (q (w 0xeb444388890e12 0x26a423381330fe6 0x2d1c6c18d8b1312 0x2a64368868d04e6) (w 0x17842dc8ae71bc6 0x28402b80b11c8e 0x297c54f89db1126 0x13e08b8a75151e))) (q (q (w 0x35b41af85ab1b59 0x262452289a912ca 0x80410581f70412 0x45c53a804f03d2) (w 0x15e5ef8c28809f 0x1fca050c7830f3d 0x228c44584a70536 0x45e38986ca8163)) (q (w 0x1e7a14dcb49094d 0xeb616e8bff0df6 0x37ea2f0c7731805 0x1d343634893802a) (w 0x2b9e3e7870f0f7a 0x2d263de874d0d89 0x1f3c573870f013a 0x2f7e445890e95cf)))) (q (q (q (w 0x123c6a74dad874a 0x391e21a8c691bc7 0x30ce30d84131865 0x38e2621cc430945) (w 0x2b541d54e398662 0x189c45d4ad582da 0x13fc3654e4f8c62 0x1fe44294e538e22)) (q (w 0x31ee63d869c9cab 0x395e11582311b9e 0x364e55480191b25 0x30ca72cc7cf0ecd) (w 0x1c143d74e5b8ee6 0x397e59f86749cbb 0x398653386611335 0x398e32c865f1b21))) (q (q (w 0x1a341398d0f0d79 0x20bc0b24d0f8da2 0x323e647816c9ccb 0x162433d42ab8556) (w 0x39a630d86749ccf 0x39ae1ab834b05b9 0x39b611b82330731 0x39be0b78ab50cf1)) (q (w 0x6a738c8ef0ce5 0x131200dc123024a 0x1dcc0154e7386be 0x13f42828e228057) (w 0x1dcc22a8c329c47 0xe7c01b81b49ceb 0x39e61a680e49cef 0x1bac37685670d85))))) (q (q (q (q (w 0x369c3c8867706d6 0x2b6c59e83a7039e 0x25044a2888b1092 0x2afc116826d128e) (w 0x4cc31a87731b66 0x2c46e346c388ce 0x25dc4c58abf128e 0x119c09985b90c6a)) (q (w 0x226456983a68163 0x128c73dc7431b8f 0x396a73ec4131866 0x396e50e8a3114a2) (w 0x31fa73fc11d09a5 0x2c22740c4530c6a 0x138428f4e838b72 0x3a1e3e7804e9d0b))) (q (q (w 0x178a58ccb190951 0x388a744c4fd0cbe 0x200c2f3860909ba 0x4740a281050b92) (w 0x3a2e74185b906ea 0x3a0c7458da911bd 0x3a2e4dc8a2d0b72 0x6a746c373073d)) (q (w 0x3a3e5c1801b823a 0x128c20987db1199 0x236c22a8c7f1132 0x188c09481451182) (w 0x2332748c5e30bce 0x39d646088db1cea 0x3a0c73a811d1705 0x16e46d48e8f1ceb)))) (q (q (q (w 0x8dc613853c9d27 0x2d1c71d84d709a6 0x36a47478e911d26 0x309e2dc8e831d12) (w 0x147263fc45518fd 0x3a462d58e8f8106 0x1b2436283250521 0x31ac74682dc9d27)) (q (w 0x147c05e8359007e 0x47c04b80e101d2 0x25dc6bc85ab0106 0x31ae0068a4312ae) (w 0x28cc70587db1cb5 0x13c1e389971d0e 0x383409180b09af3 0x1d62058cb831bfa))) (q (q (w 0xe4c29d86070d22 0x1c9c5c186670d96 0x164032851d0b22 0x39d428285e30bce) (w 0x16e433587db0162 0x1b9434840b18f9e 0x147401985148d23 0x13c0588d789bfb)) (q (w 0x3a2c3e78c268163 0x35e622a8e50984f 0x13c1e38c270161 0x309e13988f28163) (w 0x38da706c11d0b91 0x2c43b64e5184e6 0x317c1cd40b1809e 0x13c058876698bf))))))) (q (q (q (q (q (q (w 0x14140a785e88163 0x39d62e084d49cb7 0x2c9e33a8b270f51 0x1daa743c7730f51) (w 0x3a361e88e8b8fd2 0x2302058c04f0162 0x35b44ab8e911c9a 0x141463584d29d23)) (q (w 0x26646b689bd1d22 0x7dc10582011912 0x13c0588e8d0412 0x31ae38a8c3c8163) (w 0x2bfa748c09b037d 0x2f40724e958df2 0x123c3df4e97869a 0x31a41cd4e998e2e))) (q (q (w 0x32fc5114e9b8246 0x13a74ec0b1009e 0x157c7144e9f9cb2 0x173429485bb09ba) (w 0x292c30b86110b8e 0x209c6d14ea194e2 0x18d46d98e811af2 0x38a26d1c20b0266)) (q (w 0x16f42dd84d50a02 0x13fc5374e81938e 0x139474085c69d47 0x16ac28f851d09ba) (w 0x3a96036807712b6 0x13e47298d0f14dd 0x1474456898100b6 0x157c2c8886310e2)))) (q (q (q (w 0x23747148e810086 0x16ec26e84e5025a 0x171c2e6883b0b7a 0x271430b86111d42) (w 0x4b61058a711496 0x330410783fb1c59 0x25f414c833d12b6 0x13e622a87731866)) (q (w 0x1a545b8826d0549 0x1e4420888ad8dd6 0x215c5d68e191852 0x226c44e8b0115b6) (w 0xac27c84a71132 0x48c752812d1c6a 0x25f45388a4b138a 0x115453687731866))) (q (q (w 0x3a746d1899f0416 0x3a7c53c80b11472 0x129a015c0b114ee 0x3a044518e4d17aa) (w 0x1374272894711ba 0x171c2e68b510b7a 0x3a92096c4550cda 0x1154619897d0246)) (q (w 0x29dc72c8a790ee6 0x2c451c820b1d3a 0x83c71644f9809e 0xcf44ad86c3133e) (w 0x1dcc619897d0532 0x3a7422a805707f6 0x28e41058a7714da 0x38243fb466d8162))))) (q (q (q (q (w 0x38e44308e3704e2 0x22b4253889d10ae 0x35d45d68e190f22 0x2b4c5808adb10ae) (w 0x129c44c889b113a 0x13e402b84110cda 0x25f4091812d1c6a 0x29e43b984551866)) (q (w 0x292c4e2804f1cb2 0x28e474e820b14e2 0x2c40158a6d14ee 0x4b6277851c8057) (w 0xae0158cb3009d 0xac27cc3d10edd 0x4cc4cf466d809e 0xac3f4866c8d87))) (q (q (w 0x34b4253402b809e 0x1a5e37586968cdb 0x22b60998453074d 0x19e25eac2890579) (w 0x39ec6194d0f9bae 0x368e09984531562 0x375e0998453039d 0x386622882770749)) (q (w 0x4dc716c2790751 0x38d643288610ffa 0x343c2b285610d71 0x38e648a870c9a1f) (w 0xb6073802d01c9 0x12a273dc70f0e6d 0x195c2f14e818676 0x3a7e38786c49d3b)))) (q (q (q (w 0x1b1a650c1331941 0x1e9c57ac6c515ea 0x3a9620687929d43 0x1e2a753c0fb0331) (w 0x9923dbc7b707e6 0x194c67b4ea989c6 0x3aae447894099ef 0x1252756c7dd0ed5)) (q (w 0x1daa248c49105aa 0x15dc28744958fa2 0x3ac63f0879c9d5f 0x2e1a759c6f30f39) (w 0x33fc2108d431cd6 0x34ee3878d3a99ff 0x1cf2689c05b1a25 0x2b7433b4eb58dea))) (q (q (w 0x3ade30d89fe95bb 0x176275cc7410bb1 0x1e5a75dc675164a 0x25023cbc6350ee6) (w 0x2af4600c7731802 0x329275ec61b0832 0x1f8c67f4ebf8f9a 0x3b0605e81dc99ff)) (q (w 0x1daa761c7df0ed5 0x1f3c3b7476b8fb6 0x348c56184be9d8b 0x3b263a08eba9d8f) (w 0x13947544ecb9806 0x30b6616879a9d53 0x172a766c09901d1 0x9743534ecf8b76)))))) (q (q (q (q (q (w 0x2743634ed18dee 0x18bc33c4ed38d8a 0x1a3c3534ed583f6 0x3b6656885d89daf) (w 0x173276dc5b90bcd 0x47445e4ea99d52 0x35046414edd824a 0x1d0476c4d4186e2)) (q (w 0x248e33c892311da 0xd2620f834918a1 0x19d220fc4331629 0x2ccc35c4ed99826) (w 0x2ccc35e4edf8bba 0x3b8628185149667 0x33ea771c5b90b89 0x138c2e243498692))) (q (q (w 0x3b9e18d82949dcb 0x72a774c5a70e79 0x8845c24eeb833e 0x3bb60a78eda970b) (w 0x3bbe0ea81d9036d 0x1894778c5b11d75 0x37442544ef38c22 0x1a2277ac4111ba3)) (q (w 0x8bc1d24ef78b4e 0x4ec2ed4ef9845a 0x3bf634787589df7 0x72a77fc4e50b89) (w 0x18d44a3884908ce 0x80433d4f0195b2 0x3c1608881689e07 0x131a783c20b02d1)))) (q (q (q (w 0x182c77f85c701ea 0x18b422a8aee9e13 0x3c3638b87c29e17 0x49a787c6090d09) (w 0x3c462e280f5007a 0x1d7a789c5f10ec1 0x3c5e5298f158d9e 0x48478cc4e50b99)) (q (w 0x3c763f08b1e9e37 0x16b43434f1f8c12 0x115448f8bda9e43 0x7a43ea8a670ee6) (w 0x133c26686830d02 0x1d825edc40d06ca 0x17b43b04f238be6 0x3c9e27f86c49e4b))) (q (q (w 0xdd40cb4f298e36 0x1c3c3de4f2b86e6 0x192c2c786829e5b 0x3cc632887c29e5f) (w 0x3c2634f338e2a 0x138c2e44f358032 0x3ce617f82609e6f 0x293a79dc4330f41)) (q (w 0x1b543af4f3d9e46 0x3d0608185c69e7f 0x17c479b85b91495 0x140c28d4f438ec2) (w 0x1c5433187c29e8b 0x3ec0ec81509e8f 0x1b3c52b82a11686 0x3c4c525875f0b72))))) (q (q (q (q (w 0x10c43cf4f4994a6 0x3d409084c69e97 0x3cda7a7cf431e9b 0x292c1bf85b91e22) (w 0x36247a14f119e26 0x3d247a78f11140e 0x3d0e7898a4a9e23 0x2f9a7a4c7e10f41)) (q (w 0x3d42e34f4f8d1e 0x16e477f4f518206 0x1e827aaca4b1ea7 0x1f1c0cb8f5787da) (w 0x3a640cc4f598efe 0x3d643d083ed084e 0x296c4e087c70efe 0x302c3168aee9eb3))) (q (q (w 0x3d6e26684cb0276 0x299c22a84c71eaa 0x3a240ca4f559eb2 0x17245a38121001e) (w 0x17bc52584e50b72 0x3d562638a5b1eaa 0xfb40cb8f4d1255 0x1f7477f874f0f42)) (q (w 0x293a7acc4c71382 0x30427aacf591eaa 0x240a7acc4cf0992 0x23ec34f4b419682) (w 0x3c247aa8a1e9ebb 0x3d5651a8f1114be 0x172a7afc3d118bd 0x8447a681bf0072)))) (q (q (q (w 0x1e843a787830332 0x3c2421987df098e 0x3d867888a5f1eaa 0x2dea7b1c5970d11) (w 0x20344814f6587aa 0x3da634f838b1ecf 0x294c26784c90486 0x1ba47b289ed1a22)) (q (w 0xd9408887df0f3e 0xfdc1f88f5f140e 0x25e40cb83f507da 0x287c2638f551ec2) (w 0xfd67888a5f1e12 0x6a27aac4fd0bcd 0xe2241fc389107e 0xe6a7afc91f10ea))) (q (q (w 0x2e0c5254f6187a2 0x367e1b28d9e9ecb 0x177c46c888b15f9 0x3db63e38d029ed7) (w 0x20fa1facf5107e9 0x20fe1b284190222 0x27b4529829f0d39 0x10411d825504be)) (q (w 0x171c08184d509ca 0x23ec26784c91382 0x20c40b6806d11a2 0x210c0d5808b0276) (w 0x13342f78efb11b2 0x36245c18a4b0996 0x186c0b8883f140e 0x25e4527820114c6)))))))) (q (q (q (q (q (q (q (w 0x22c6258c488117 0x3bec4688adb0276 0x292c26584cd0bde 0x20fc5038d891706) (w 0x25e4527861b0402 0x3d82045c17114c6 0xfec2098a351e56 0x20fc5038d890116)) (q (w 0x804531861b02e2 0xaf2045c979149e 0x3d3478c4103865e 0x297c1fa808b098e) (w 0x3d0450f8f091e22 0x3c2450f808b1e9a 0x22e1fa8f1114be 0x129a14fcdc70945))) (q (q (w 0x140c5c743f5867a 0xfdc1f887c08993 0x20fe3b98b5087ef 0x292c229813f1ed5) (w 0x132c32a864d1336 0x20fa784c623099a 0x299c755c7731d56 0x133c26686231e12)) (q (w 0x4ec2ef4f0986ca 0x367a78cc4cd0996 0x193c4cd8f2b88ce 0x235c4458f191496) (w 0x13341b2874b116e 0x3d063118773099e 0x1d2a7a6c7e70ecd 0x1dcc26784cd06ca)))) (q (q (q (w 0x297c7a6808a8e97 0x1f443b3408b9e22 0x3c461e88a068fa3 0x22227a8c5b91a79) (w 0x114c0e58f61908e 0x4cc65081f51ed7 0x3dbc6d4899a9edf 0x3dbe31182730b72)) (q (w 0x3dae0998f6b1159 0x82c7b58eab1cc1 0x13341b28f09149e 0x281a730c623099e) (w 0x3dbc4f68e61196a 0x1d9a730cf5102e2 0x398451a8eab8fd2 0x3c266598a629cc3))) (q (q (w 0x39860458a1f1cc2 0x17a42b985bf0029 0x19428e8b8f0bce 0x52c2f54f6f80b6) (w 0x266c1058f009ee3 0x7645338a63146a 0x34f43ed87e90252 0x5c43b385e71cb2)) (q (w 0x3d34527850d0ea6 0x3dd637986a69ee7 0x3dcc7bbcf6f0d91 0x296c7308a570a1a) (w 0x179a730c08b143e 0x1d2c5034f7380ca 0x3de63ef83d114c6 0x28d441f87db14c5))))) (q (q (q (q (w 0x1db446b89451ef2 0x3c663168f190c5a 0x299c78c87e7149d 0x3de610986849e33) (w 0x287c72c8f190ecd 0x52730ce611496 0x3d345274f198b42 0x1d2c7888a349ef7)) (q (w 0x3bec7ad88d708aa 0x1d2e26684cb0bde 0x3bea788c4e30d49 0x3d6e26684cb0bde) (w 0xe227bec3650711 0x18340cb4f7f820e 0x16e45cb4f818f06 0x3e0e2c8851e972f))) (q (q (w 0x297a7c2c60b0b8d 0x1a127c3ce611e46 0x3c4c52f4f898432 0x154c2854f8b9cc2) (w 0x193c0a586870bd6 0x1d3c3c1860d0332 0x10cc3d287a10022 0x6663f28a5b043e)) (q (w 0x142e304864f0329 0x64a7c4c7e51f11 0x3e043f28f891eae 0x64e0cc80110a16) (w 0x3e040cb83ed1e91 0x293a0cccf1f0022 0x1d3c69e43ed8fc2 0x1a140d887a09e3f)))) (q (q (q (w 0x292c0cc8f1f07da 0x22c7c38a4f1f16 0x1d0c4a28b508333 0x114c0e58f6b108e) (w 0x266c533813303ea 0x664311864f0c9a 0x22c0b88193146a 0x292c7c38a4f143e)) (q (w 0x3d841d341939f16 0x7fc25141998396 0x3c4c69e8a4a8363 0xfb652f860b0c12) (w 0x281c2068bc71b3d 0x65422981f51bee 0x193c5a6460b9336 0x292c008860b1e93))) (q (q (w 0xfb452f8a631e26 0x39847c38a4f0326 0x275a1f6ca1f0116 0x1f6456386850b36) (w 0x2b1e3f68f0e8c17 0xfb451a8011032a 0x3c3e0458f87149e 0x3c3c0ec8b4d1e85)) (q (w 0x7660458e6114be 0x55428587ed163d 0x28d400881d90432 0x22c7c38a4f07da) (w 0x3c3e5d38f4283b3 0x3c4c525850b1699 0x440ec8f0f032a 0x398452f8f87149e)))))) (q (q (q (q (q (w 0x3d247a141958116 0x3d046fb8a0683b3 0x14145a985e914ce 0x1a0a285cf131496) (w 0x299c7a08b538b36 0x3cbc3058a07002a 0x298c10f8a5b1bee 0x142c10f8155158e)) (q (w 0x298c1f68a35032a 0x297c7c38a4f0326 0x7640458a1f1cc2 0x398452f8f87149e) (w 0x7d4251408b8116 0x3b920cac4530327 0x17c452581d98b72 0x142e27185cc87db))) (q (q (w 0x182e5828ba70029 0x141430580590a39 0x171c2e28d8909ba 0x17c452585a70b72) (w 0x16f42e3460b94b6 0x182e3058760958f 0x3cd25d3c5b91685 0x1bcc0504e61802a)) (q (w 0x398652d8e608143 0x183a787c6530d05 0x1f0a797c6470f0a 0x134a79ac5730aea) (w 0x223c4414f419a7a 0x295c1f68f169e87 0xfb62f88a4b0542 0x292c09f8be513dd)))) (q (q (q (w 0x1944325899b14ce 0x132c1f686230ca6 0x39821f6ca07099a 0x3c4c52586451b42) (w 0x287c305876107da 0x17143a7879c93df 0x154e2a8855317cb 0x2ebe73085bb175d)) (q (w 0x14e42f88f1f1495 0xe2420c89790236 0x3bfc48f810710ea 0x16ec30787710b8e) (w 0x25e626784cd1382 0x2f6c34087ed1469 0x27bc4bc8e610b42 0x281c1b2876107da))) (q (q (w 0x25e60458a1f0c16 0x2ebc2f88da11495 0xfb44f7897914c6 0x287c30587610116) (w 0xd9422a83a68117 0x22c3b38a5e87db 0x22e0458a5f0fce 0xe1a305c5bf1a79)) (q (w 0x3dbc7494979881a 0x27b4058868f1992 0x22c5278a5b07a6 0x3a4a058ca4b0a06) (w 0x36224e0c5031eee 0x266c2dc8f371b52 0x298c01582731b66 0x1f6c53389ed14ae))))) (q (q (q (q (w 0x1d9c72c83d30162 0x22c5278a1f0eda 0x3dfc5c140b18b9e 0x1dcc20688b7101a) (w 0x1f6c5338a3514c6 0xd943b38e590fd2 0x133c26680b1140e 0x234c7ad40b1943e)) (q (w 0x299c316883f1286 0x292c0458a4f1cb2 0x133e7848a1f0162 0x293c50f874b0edd) (w 0x1fa40588a4b0116 0x396453384cf146a 0x26c07440b19e12 0x1cea3a5c5a5099f))) (q (q (w 0x22c79e49ef8b22 0x1cd2045c0b114be 0x2c32058c73d0aea 0x138c28a4a1f86ca) (w 0x2f6e38c8734975f 0x19d26c4c2050945 0x16e45674e618c5e 0x3c5e22483c09e13)) (q (w 0x1d7a78fc5bf0bc9 0x1d4c3524f3d8da6 0x1aa479c86a49eaf 0x169c28f4f398ea6) (w 0x3dbe3f08b6a9eb7 0x1dfc37987c90f39 0x3dfe29786669eef 0x1334265862f0bad)))) (q (q (q (w 0x3e1e1b183889f03 0x38727c4cad10bad 0x6240824e1d8ca2 0x12341e041898b86) (w 0x3e3620684a29f17 0x1f54295859518d5 0x3e3e57983a898d7 0x31a46b1c4871ac5)) (q (w 0xd641a682dd1882 0x17942868e749f23 0x26c0db4e758bd2 0x2f5c3388bf89f27) (w 0x19c622a877317ba 0x2f5e12b83730731 0x1cd25afc34316bd 0x1e942138713068e))) (q (q (w 0x15e402e850e9f2b 0x14a27cbc5150a3e 0x2dc27ccc54d0bf2 0x9827cdc45f08ca) (w 0x1a9417d8f9d807e 0x1af4189827a9f3f 0xf343b7427b8d72 0x34e62c98d388edf)) (q (w 0x3e8621987e30f49 0x3e8e2de811d1001 0x329278cc58f1e31 0x2bcc1d34fa5973a) (w 0x3e9e5688ad30276 0x1e7418083eb05b9 0xe4c1be4fa98f42 0x7ac782439381ee))))))) (q (q (q (q (q (q (w 0xec01782b89f57 0x17c0eb80c29f5b 0x24fe49f83889f5f 0x2f4a74ec5bf1d39) (w 0x2d1a5e9c7730832 0x158427d4fb18ea6 0x11543168bbc9f67 0x8ac11789789f6b)) (q (w 0x3ede3f389c892f3 0x3ee630d84131805 0x3eee1cd80f3112d 0x5a27dec11d112d) (w 0x5344c74e1f9c3e 0x1dc19e829a9f7f 0x29560928a548537 0x225a5b9c14f16e5))) (q (q (w 0x317c7dd4fc19ae2 0x3f0e52a88969f77 0xdc41de8285023a 0xbc15f4fc5878a) (w 0x3c4c4e24fc784aa 0xedc7e38897029e 0x3cc1e28cbf13b6 0xee40328fc29f8f)) (q (w 0xdc47e280f31f8e 0x17c43ae4fc5878a 0x3f2678989da9f8f 0x3ec0a94fcb997e) (w 0x95415d4fcd850a 0xee40a3831d112e 0xf145b9827f1a56 0x51c7e14fcf86e2)))) (q (q (q (w 0x27141b883c516e6 0xdc452a4fc39f96 0x31f416e4a55878a 0x225c2e0810507e2) (w 0x3f3c7e18ab914aa 0x8a47e589c516e6 0x3f141e2837113aa 0x51c741889687e3)) (q (w 0x276c2f889c5029e 0x16ac28f4b73997e 0x3f162d387369f87 0x1d92675c28d19d5) (w 0x140c6644fcb8da6 0x3cda7e7c6d5139a 0x1d844ed4fd18b72 0x276a7eaccbf1fa7))) (q (q (w 0x225a7ebccbf0be2 0x140c1478cdb1bfa 0x169c7eb89c51f9e 0x32fc4ed86d313a2) (w 0x27227e7c3f1135e 0x276c7e78fd78be6 0x17627e7cfd5197e 0x1a744e64b45968a)) (q (w 0x147c26c84e31fb3 0x388a7edc2310456 0x16a428f4fdd8c8a 0x140c69989d09fbf) (w 0x34fc699c22d09de 0x8ac28f851d09b2 0x16a47eb4d3f8462 0x3f3c65f89db1a7e))))) (q (q (q (q (w 0x34cc0808dce9faf 0x1f4041889719b6 0xfc44d78fd700da 0x35c404441019f9e) (w 0x34ce1f88e830b72 0x3a0c4018fdd0a35 0x395c4e484d90b36 0x34fc2f98b7300ee)) (q (w 0x2734080894d1a66 0x32fc4ed89d50452 0x7647e783f1135e 0x4042f889c48203) (w 0x4067ea8cbf13b6 0x225a1f8c07702dd 0x19346814b73801e 0x2f6477c89e30892))) (q (q (w 0xe72699c22f045a 0x6444b4d3f8eae 0x27126e7c00f002a 0x8b469983a90276) (w 0x1fc6a54d33845e 0x4744d789d1112e 0x27342e386d50d9e 0x3f3e0ec85b91d06)) (q (w 0x176408385af0b8d 0x1a040f4862302d2 0x17c409d85a70d16 0x235c4178fcf138a) (w 0x26dc3f08d331112 0x34242e24fd58202 0x27140ec85b9139a 0x23ec7ea87650be2)))) (q (q (q (w 0x8c41158d331106 0x342608089b70fc2 0x194c4458e1b131d 0x3c6400a89030d02) (w 0x13644e688970d36 0x17147728b47023a 0x1d3c3c08b0b0b8e 0x8b43d28b810dd2)) (q (w 0x8c411589d5045e 0x10b408089b70fc2 0x220a34dcd091376 0xea44e684d91eba) (w 0x1d3c09d8ee50b8a 0x3f3c5c086e9138a 0x8ac117822d0f4a 0x4044db87e10462))) (q (q (w 0x1a6c68489bb085a 0x34263f087668d37 0xea234dc69b13b6 0x3c8c4e44d338276) (w 0x1d9c4ed869b1ebb 0x3f563a98be69f9f 0x276a7ebc70f1949 0x8b45ec4fdd9e46)) (q (w 0x1f6c7e94fe1845e 0x17cc4ed4fe39f9e 0x3f3c3ed869b1392 0x365444b469b9fc6) (w 0x2d3410785ab1ada 0x104c311894d12da 0x263c5fc832f067a 0x36cc22a8b6f17ba)))))) (q (q (q (q (q (w 0x8b472c89e30ee6 0x26bc08089b7045e 0x82c34d89df07a6 0xf444dd8f4d1392) (w 0x35b644287aa96df 0x2dca5b7cb6f0ed9 0x18b43d44b73802a 0x18b46124db38ee6)) (q (w 0x8b472c89e30ee6 0x271408089b7045e 0x277c7a689c916de 0x3a344dd4b6f8d36) (w 0x186c33d4b6f96de 0x3f3e5b78fc89d1b 0x19344f187731849 0x277c117822d0c46))) (q (q (w 0x271408089b70d36 0x1fc7de4c259f9e 0x26bc4e6894f1e6e 0xa844e886d30d9e) (w 0x27242dc8e83184a 0x276c3b0875f0be6 0x253e7e789c516de 0x3be2612c283022d)) (q (w 0x1dcc08089b71ada 0x3d7234dc69b13be 0x119c25d898f0432 0x1c3c4f1869b0892) (w 0x276c4a789bb0e0a 0x1a6e08089b716de 0x1b143aa8fbb174d 0x2ec461288c90d36)))) (q (q (q (w 0x140c4ea822906b6 0x1a6e4a789bb079e 0x1b247498065174d 0x40634d85030202) (w 0x2d6c26c806d1cad 0x1b544e485a70a2a 0x40434789cd009e 0x173c281869b135e)) (q (w 0x2712027cb6f13b6 0x2d92027c04f1f9e 0x2f5a080c7d70e1e 0x225a34dc3cf083a) (w 0x16c5108d191a2a 0x1a6c5af82bb0586 0x26ec1e789d50452 0x3ef2510c257129e))) (q (q (w 0xaec02d8a21005e 0x95c34d8b5f0586 0x26ec4ea8229079e 0x3cf44d74257929e) (w 0x276c02789d104ae 0x3c544e6425796de 0x276c02789d104ae 0x2b0c676404f96de)) (q (w 0x95e7638d231192 0x1a6e02789791365 0x27324a7c015112d 0x3f62510c6d51e6e) (w 0x8ac2e48f3709b2 0x3aac4ed4b5f8462 0xf547454a219442 0x28844d78fc916df))))) (q (q (q (q (w 0x26ec1c5810716be 0x8bc44785af0d36 0x13c4d982310456 0x1a7a510c8fb1722) (w 0x274452686e9163a 0x8ac79b89cd0d9e 0x7dc7304a4d8462 0xd6c3eb8a4c96bf)) (q (w 0x1a6c4dd877313c6 0x27be38a89ee949b 0x2f9c37a8259129d 0x1c3c4e886cf139a) (w 0x1d4c4ea873b0e7a 0x253e4f785bd0b76 0x27bc4a7859d16e5 0x16ec4ea835b0fae))) (q (q (w 0x41c1c5494f8b7a 0x1a6c4dd894f149a 0x13c4d9822b045e 0x26ea4a7c77313c6) (w 0x276c3b683d50d36 0x1f4c3b3494f929e 0x1bdc3eb895e8fa7 0x1c3c271868f0d4a)) (q (w 0x1b4c36a89d1139a 0x1a6c4dd87d313b6 0x2754114894f135e 0x253e3b989e30ee2) (w 0x26ea4afcb910d35 0x1dcc4f1895f0fa6 0x23ec4a7875e8fa7 0x2e4451087d313b6)))) (q (q (q (w 0x253e12882c28fa7 0x3f6a4afc3cb1f91 0xcf4036894d0b56 0x8ac1168d670552) (w 0x25e443d80ad10aa 0x5ba510c04f1366 0x272410584a90546 0x1d9c2e381070fce)) (q (w 0x17bc7db8766949b 0x247c2d78a21149a 0x8bc72c89e30ee6 0x1034414889b0462) (w 0x3c4c4ed897910ea 0x26bc02789b30fa6 0x26ec78989db079a 0x34cc4db495f92be))) (q (q (w 0x220c117822d12be 0x3c4c4ed876d0fa6 0x257e3878ea08fa7 0x2e924bcc3770771) (w 0x1d3c2e54a2187f6 0x2dce2778c0a949b 0x277a58ec1071639 0x27323e9c7d31966)) (q (w 0x2e9626c86e90d3e 0x128a5ebc5730d15 0x150c3104ced88b6 0x1f4e3e98fc89a2b) (w 0x2d9a68cc21916cd 0x1d046054d338fca 0x34126b3cdf10ac2 0x46c7e04d0586ee)))))))))) (q (q (w 0x26dc4b68b831dfe 0x10343b9867117de 0x1f3c4ef89c913c6 0x8bc11687db0fce) (w 0x1f4c4e285b90456 0x19c63b3804f1366 0x19c63388eab1375 0x373a5f7c477077d)) (q (w 0x13bc67a4dcf93aa 0x16b467c4cf5910e 0x80c0f7894d131e 0x26cc20584a303d2) (w 0x7be3e989c5009e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,163423802475829895813851561988),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,99515802632220),(21,1026920227353051177),(22,7674638256168252850309),(27,125355601207437),(39,1482787),(43,38388006873149807692054560),(69,1491011),(78,1121523314164293729),(80,1153060608197230779),(83,108313439240333),(85,3189150858733221330172583010611119795462086660),(86,3481957),(87,26125523834744210752942738446213621525698821931025),(88,140753327743152),(93,38884340957047103400135936313234882695),(98,113260906021007),(128,631425590996296345203831603372),(129,761199607497687089),(139,127006881996966),(150,13959757895),(155,14647012062339642089476),(170,117659959279767),(171,5192876282482411811793592086970527),(188,14094540948),(196,8080475631340185878675),(201,1441187619047702559),(202,1441187618913443871),(204,232751467765222564116929134614),(216,1441187619047702557),(236,1876183),(239,15369142405),(247,96723511315481727714222109),(293,10773132750418941878276),(294,28318010464902690997973752619012672195767316824068),(299,633902377769060655749609570464),(304,810742502202318980),(305,1026919682631073957),(306,1026915284316102788),(307,1026919682362613892),(308,1026919682631049348),(317,7261830578286269596025549368918022),(318,10847144907794660253702),(328,819750800968704134),(329,1035927981531660455),(330,1035923583082487942),(331,1035927981531652230),(333,26598766387497143118233617),(335,19647332235249081641074710),(336,15503966423),(341,257518126310462718574569111560),(357,14794766160564486242338),(377,126034501461787381667758092),(380,77380587561783242991714466),(416,262462633281657466569179283472),(420,633896029395834120409508454545),(426,76774722469722402436710526),(439,14905230450026009223186),(446,837769598330101906),(457,837771247731761301),(470,633901773896631307477961785506),(498,2150091414754444278743078294274066),(500,126035017979635242799349786),(502,11437553318590417379350),(504,10330573020586693525521),(506,11806208975237504303121),(507,1153061707239088283),(515,1711436584052023325),(527,140204712665245),(531,9335106447525364908189),(543,9298023808193998979227),(544,1135012671898681500),(546,1135011022027219100),(547,1400652473018236948),(550,11806479192865621934111),(567,120897230824728158263427102),(569,8633945526239057166495),(584,1144019871287656606),(585,5152311453301138413230828601655444),(586,140204444491960),(594,14130498728526183006240),(611,80273342496835),(612,127008023093384),(615,62871706577752443885592712),(616,887298196832829572),(617,896305396087570564),(618,950348591616016516),(619,124804368744580),(621,178125984538628),(634,1720506457818873950),(636,140754200043701),(637,1468229558850871302),(645,1876116),(647,1035945575865442438),(660,15053020595190753755202),(662,923326993851793540),(665,932334193106534532),(668,986377388634980484),(670,119860593524899),(681,140754468610253),(731,1787978535861379090),(752,314474552489441286234153910304),(768,8080520668986331078804),(769,122060220809423),(773,122060489285767),(788,9445602264933595340945),(793,76473192036149884418777233),(822,7261894951168312449307894763348000),(824,2039843),(831,9335178524913900683425),(840,15436906723),(843,107599010100150317097787460),(845,169333179818019),(848,1148548762098712766),(864,19647332235247982129479712),(865,963857187447693335),(887,269902968788186869195566759980),(888,1639378441399271468),(897,1135037413527748780),(901,1837529677708247086),(902,1648386740299874350),(912,1144045712428351662),(933,7563957791726800871560),(949,16980582584),(951,140754199961769),(965,1144052860663316666),(971,38388006895680449608409117),(986,1157563659545469103),(987,1157563659545428159),(1000,17114800353),(1001,712739),(1016,14351864145614343290884),(1017,1396185707164516383),(1018,14499438098204019703812),(1019,14647012050793696116740),(1020,1860020734655873062),(1021,14352044302795457003554),(1022,14942159955973048942596),(1023,15089733908562725355524),(1024,7748447747163028619411),(1025,14899929238),(1026,124258908332187),(1027,14499618255385133416482),(1028,12950091770787864870978),(1029,3514653),(1030,3547445),(1031,9371909852130196578344),(1032,9408839382824302059682),(1035,3252489),(1037,3318029),(1038,3318031),(1039,3350799),(1040,3481873),(1041,3547409),(1042,106390158035981287140098077),(1045,3449113),(1047,3514649),(1048,3547417),(1049,3219739),(1052,3318043),(1053,3350811),(1054,3416349),(1055,14093884498192558989367),(1056,1148548761762881695),(1057,3547421),(1058,3383583),(1059,3514655),(1060,3547423),(1063,3252519),(1067,3449129),(1068,3481897),(1069,3547433),(1070,9408893446912027926690),(1071,14352044320389790793794),(1072,14610298719827390726178),(1073,14499618272979467206722),(1074,14905446625006743552034),(1075,15089914065743839068194),(1076,14794766178158820032578),(1079,11252991316006586122306),(1080,14942340130748496445506),(1081,124826092304153396034289690),(1083,137454121574547),(1084,11806208974137992675345),(1087,2150098843603384418178676142686212),(1088,240188780625143531241661005846),(1090,3137847),(1093,3547447),(1094,126035018123768025208995866),(1095,1878068121400131634),(1097,70730204155725630730969234),(1099,80273342496803),(1105,3547457),(1106,3252549),(1107,3252551),(1108,3318085),(1110,1396151622304153631),(1111,3285319),(1112,3318087),(1113,3318105),(1115,1945622115810689074),(1116,80273342496875),(1117,14610298737421724516418),(1118,756685010740740136),(1119,1026900988382969956),(1120,864771401797632064),(1124,8633945525140149616802),(1126,1134987379439861884),(1127,7748434239113395355795),(1129,3449175),(1131,3514711),(1133,1143994578694602878),(1134,963850593599782998),(1135,819735405523927094),(1136,1035908187637710950),(1140,623979815286658158755778363540),(1141,1008886589873487968),(1144,9408893441963420123298),(1145,19647332212727234408218646),(1146,810728206269186100),(1149,3416421),(1150,3449189),(1151,16711950520),(1154,26296424243129542303277076),(1156,3449191),(1157,3481959),(1158,11474446839726003904543),(1160,11806488233050628382752),(1163,657604719426961424),(1166,869295344739147911),(1167,1860053722890649650),(1168,70730683699002957085638806),(1169,21103462059576420658155866020131364886),(1170,881506399244266231986032812052),(1171,9445881522747591639188),(1172,15369781453),(1173,10872848518),(1174,126034354072493372836585513),(1176,15385147558008749203476),(1177,1134992872366907445),(1180,74961592138865116760277112),(1182,3137893),(1183,419245489656327939787882393938688118669316),(1191,6789194547778630516869),(1193,15790975927630359339028),(1196,68915560935102388437680265),(1199,140204444541154),(1207,1117012568181407864),(1212,855786745887121574),(1213,11437373174605322534943),(1216,122105418783587037975224354),(1218,140754199961781),(1219,579423947990079194407487381654),(1230,711649014467035166),(1247,1040455772025577641),(1248,8634116682269236576424),(1249,1724912745834758166),(1259,9408893443614701092999),(1260,1153060609606918317),(1271,140754602811568),(1284,631425591623309979134427627668),(1295,1387141674270367773),(1296,140754467790909),(1307,631420148985217471730276384918),(1318,16845930644),(1320,1144014365272825887),(1322,100617462030469),(1324,810733703222796349),(1326,140752589668559),(1328,1116972980930379896),(1330,140754602959055),(1332,1148544913740587177),(1368,11806208974138932191261),(1369,103366958043227526810714191),(1370,2892057),(1371,828761848849604741),(1372,855785096552554646),(1373,6936804533563372576901),(1374,1720444885033271358),(1375,14093884498192558907423),(1376,6383316631413488566420),(1377,9408893426020367302818),(1378,1720444882952806462),(1379,1212563),(1380,10367493556174091501590),(1381,28413003779752411122548744),(1382,1540284404713701407),(1383,140202162667727),(1384,3383639),(1385,3383607),(1386,26598655675505854201905160),(1387,26598655675514100539113492),(1388,14093884498192760234015),(1389,3416445),(1390,14056855885013754445856),(1391,309521885785522518650746675232),(1392,1013428127618302111),(1393,131401304367238),(1394,130857387319462),(1395,1148554809681100897),(1396,65892360838755939798630540),(1397,10367493556174091599894),(1398,13023973324872827199510),(1399,12655038443398636167190),(1400,1157564758922084448),(1401,12617996333166656643094),(1402,1121527164602957950),(1403,2056340),(1404,19647258416744840498020384),(1405,1396149973036736534),(1406,11437373172956055117855),(1407,140754603188460),(1408,3383679),(1409,56826191963905616159858828),(1410,123709488226454),(1411,14094073989),(1412,14094344325),(1413,16845807749),(1414,1387141674136125469),(1415,1387154319325175837),(1416,13208364209916567396422),(1417,2892061),(1418,140204712665276),(1419,9150310206077084893214),(1420,1715907196182986784),(1421,1157494381789249600),(1422,565269),(1423,17181712606),(1424,140754603188412),(1425,140204712665269),(1426,2892119),(1427,314473646274705433077383626784),(1428,633902377769231813425566597279),(1429,17114833145),(1430,3121461),(1431,62870636590030026458628232),(1432,9445881521097653362847),(1433,12654934865557425012774),(1434,2548021),(1435,9408668240540568117398),(1436,16980418786),(1437,240188780772721991280061104160),(1438,3514721),(1439,2892097),(1440,13171443669380897226788),(1441,127008023134358),(1442,945889557857576023181557948438),(1443,1720525),(1444,9445881514501657575622),(1445,9408668240540769443990),(1446,122060220391559),(1447,9150553421901131186296),(1448,14093884496543291547703),(1449,123709957972128),(1450,2810177),(1451,140204712927420),(1452,8412724170455587283040),(1453,15101116552),(1454,2629943),(1455,12986944727638820446239),(1456,1679508),(1457,9445602263833815359648),(1458,77380550686334786272100524),(1459,17181712544),(1460,1387138925356941332),(1461,140754468774076),(1462,1153060608666992819),(1463,16711688361),(1464,2150158270771006118241827568320546),(1465,103370499953202615735214162),(1466,846777897163399315),(1467,103366442524819),(1468,14430011540),(1469,9445602264933595545769),(1470,968383332164452484),(1471,6936804533563641110676),(1472,1153060609606557877),(1473,1761428),(1474,5192923326925168382534466739126417),(1475,77378373727311667630825632),(1476,1153060609606459549),(1477,17614360195764927671581866039235985412),(1478,2576175533993503016825790451154975),(1479,13758939272),(1480,3416373),(1481,140754468577468),(1482,1265544484197122068),(1483,14429634695),(1484,13758603411),(1485,7010591510958125162646),(1486,9408893424920318804130),(1487,3137857),(1488,38388006850631808615448607),(1489,1391648023012311072),(1490,107603142729321958389088291),(1491,15503909014),(1492,3383655),(1493,2941285),(1494,1720444883154198590),(1495,15369633990),(1496,1040432680804884615),(1497,1144045712428294318),(1498,1071980420332527792),(1499,1153052360450875589),(1500,1126021967331434643),(1501,869294245496037512),(1502,945889557857503962288917823510),(1503,2287643992258964013076),(1504,703187724824897537175839735820),(1505,101166009729078),(1506,869295894495019144),(1507,1400655222401368096),(1508,4612235510911798231069),(1509,3121509),(1510,1391681012522254396),(1511,37783433282875301464145940),(1512,13154689157),(1513,14020097521897922011165),(1514,8523188488507969568903),(1515,1153045214631944352),(1516,11437553318590417354790),(1517,1153051260871901359),(1518,38385793119740276106379296),(1519,2941239),(1520,2629929),(1521,5152286701149998147341654684778638),(1522,140754468831428),(1523,15369781412),(1524,1017933926738911410),(1525,13758922888),(1526,1679496),(1527,7121271975400382447766),(1528,274854729019115366590001463342),(1529,21103746043025664075431042373938323519),(1530,3137879),(1531,1153061709319880926),(1532,38387896201690914952200230),(1533,1441220604597764125),(1534,1121496924677243028),(1535,9335106447525834768546),(1536,1724948484660625468),(1537,309521885637935054162676383776),(1538,1387141674270367780),(1539,940942028866989159237143601188),(1540,1396170314471628838),(1541,103367843486943064869191750),(1542,9224371956382669463709),(1543,1396149973036736550),(1544,107598235323386771133603881),(1545,1589840495638200382),(1546,1720506457818873918),(1547,579411555725583813176189960340),(1548,1126024165750956215),(1549,1144019871287582878),(1550,2810167),(1551,114362363814021),(1552,1720513054888411198),(1553,8633900483645847994530),(1554,127006881996969),(1555,255035295425001063863829135382),(1556,1711437685778513980),(1557,1387199398496583700),(1558,309517654397557393561750044704),(1559,633896029395834131954581897373),(1560,240188780772721979184090939424),(1561,37783433305396048984014877),(1562,19647332235247982129446932),(1563,9445804942310728138925),(1564,140753461969069),(1565,12654903335411828588576),(1566,77380550686334786272362700),(1567,833265998501306502),(1568,1148555905367113890),(1569,37783433354935644885319712),(1570,37783433354935644281241632),(1571,38388006895667805359087654),(1572,217903744076384856869003640854),(1573,1711436584052031539),(1574,8191196642473344655502),(1575,846763051944345621),(1576,633896029395834128106291191965),(1577,67102393593621030745907350),(1578,10330573020586693541905),(1579,127008023117960),(1580,130855843242033),(1581,14093884496542821785631),(1582,130857722839121),(1583,846777897163571333),(1584,846777897297813668),(1585,70730683680981960566825122),(1586,940942028867007175288410374204),(1587,13134568226422339821604),(1588,8633927506343123763357),(1589,9408974513356131803343),(1590,8412562077158187901096),(1591,1157564758922084476),(1592,141303955308668),(1593,1148538315596882077),(1594,1261083218116083732),(1595,2531609),(1596,1391660665516752904),(1597,10957834409676634619940),(1598,828761849185280148),(1599,15237582613718174720022),(1600,1121499673590669476),(1601,1121500773102297238),(1602,1139536614974136484),(1603,1396149973036613663),(1604,105563586043937),(1605,1720444882952634419),(1606,1873533183140954144),(1607,1337617469988323336),(1608,12986944728738600517661),(1609,16711688375),(1610,12618253041644019048518),(1611,1148548761561579679),(1612,10330573028283878998023),(1613,140753461944496),(1614,2629913),(1615,9224227824150620070042),(1616,1396151622304055327),(1617,117658684211351),(1618,1153061709319880894),(1619,1720444884026638387),(1620,819741999438938135),(1621,8744621485983115149468),(1622,63473212966838806576712375464853078050),(1623,1720341),(1624,62870636662092569238446216),(1625,2072825),(1626,16711590057),(1627,846844681869239050419101286422),(1628,125909249327237),(1629,1013418780964036744),(1630,26598766378493792154206216),(1631,16711606453),(1632,38388006873149807557795872),(1633,9408965508355497320607),(1634,10330573027183763193861),(1635,25942836127355921462632720756362311845709443399697),(1636,127008962560166),(1637,6936696435076882399379),(1638,7674624745369370738828),(1639,117658348609669),(1640,77077839598069161934553250),(1641,1607853794636169276),(1642,1013428127752904902),(1643,123709756727494),(1644,118210788769939),(1645,118210789040275),(1646,9150553435095270719608),(1647,13208332683068297371689),(1648,8633945525139679756445),(1649,126035128867289459990429732),(1650,896317493198864519),(1651,2576140873485644109582156943425570),(1652,7261949420530040947505290333700118),(1653,1071983720276615343),(1654,11806488200064943783967),(1655,5192876272810673208979631618916509),(1656,140752589529248),(1657,633896029395852146902847193247),(1658,11474771087354705494054),(1659,1153045213557817503),(1661,633896029395852146902847185041),(1662,71937838568131166416920721),(1663,76473192036147686804832416),(1664,8523251547150365376687),(1665,1153061709319749822),(1666,75564874335441879613825181),(1667,9408708773487305965734),(1668,16980582625),(1669,846777897163235461),(1670,6936818032816711508116),(1671,7261974179330826700152283356323872),(1672,1153060609606852796),(1673,127008760733831),(1674,12839492372788973019164),(1675,77380661366797577248817318),(1676,140752589430943),(1677,140753462108336),(1678,1067447680156934276),(1679,633896029395834131955856982176),(1680,8523224525002509566087),(1681,9445602261634590810272),(1682,67102393539577835217404049),(1683,7674638256169192398983),(1684,8449437547608159715461),(1685,828762948898250902),(1686,13208337187768912715823),(1687,631420148985217473379543826582),(1688,6936718953624775065733),(1689,139103321989280),(1690,9150233644881339097129),(1691,1148524020133961878),(1692,8781650092015765151889),(1693,9408893446911222489250),(1694,122060220809351),(1695,950360688592978068),(1696,9187334333803909259399),(1697,9335106449725394895010),(1698,1153061708312854707),(1699,130857387729094),(1700,1720444885033402430),(1701,127008693616775),(1702,14093884498192089227295),(1703,9445881505702812680354),(1704,633902377769191254640641196191),(1705,14093884498192089202719),(1706,16711606441),(1707,11437373174605322436639),(1708,77380587534761645697310888),(1709,138003139313814),(1710,10330573015638689775621),(1711,108202919607636520111366185),(1712,106389051208818866430148639),(1713,77078245219249011094184093),(1714,140754468438139),(1715,63477777053699592164183603969190912032),(1716,1139531116677685405),(1717,7932901679850289528979),(1718,1400689311288770622),(1719,257522661737762751783578664968),(1720,118211594346631),(1721,7932969247590541836447),(1722,170428463505427),(1723,136354073288824),(1724,38386863053414549262958614),(1725,869298094457921700),(1726,77078171589914098054824056),(1727,1396161518378606614),(1728,140754468438203),(1729,14094344349),(1730,108202698242201285109932073),(1731,108202698242202934377373737),(1732,11806353092076257116189),(1733,9150589481488032718968),(1734,1117010917370093688),(1735,122406174359337265258348548),(1736,981897982156210240),(1737,1144034165945630846),(1738,7674638256169058181253),(1739,9408708775685859311775),(1740,435807185773826451725500874887),(1741,869299193969549462),(1742,14093884496543291498527),(1743,1396149973036736543),(1744,1761485),(1745,309514328670817699280869122077),(1746,115758115495227372037423126),(1747,208915598762076),(1748,118211594150023),(1749,1711436584052072507),(1750,1616826354777866278),(1751,1720444884831576111),(1752,1720444882952527919),(1753,14093884498193632993367),(1754,968389381894627487),(1755,32039854998555396720312336),(1756,127008492937426),(1757,307042075775525141743355133986),(1758,22972136520616394549673988),(1759,2804215866271247515654),(1760,106115154485405),(1761,9445881522747390484639),(1762,122060220588191),(1763,1445689568937787414),(1764,1603340298196131876),(1765,1396146124343336982),(1766,15385134053259932745778),(1767,119860593524771),(1768,940931148534558564588571697184),(1769,9408708775685859303569),(1770,13208337187768711176199),(1771,86441664383096057883779086),(1772,178126320082948),(1773,1153061707843240112),(1774,13134568226422474448964),(1775,1139516820879220900),(1776,184724061036560),(1777,77380661294709195140251807),(1778,210015244607582),(1779,1720444882952659003),(1780,86441664311034065799340054),(1781,1153061707843354814),(1782,389329884951174371177438968872876080545810),(1783,130857387704535),(1784,945892580172179104599290535968),(1785,14020088513049668231213),(1786,66527232196649),(1787,14429888669),(1788,163423802475829896913564516356),(1789,108312969494662),(1790,13960265861),(1791,127008761110703),(1792,140204712566957),(1793,17114833084),(1794,89464347758918367367462917),(1795,1148555359436914878),(1796,10920940921525859852293),(1797,968373987589931036),(1798,115461875736723),(1799,257518126310462717475057467400),(1800,140203236311206),(1801,945892580172075521807861014560),(1802,1720480069539807326),(1803,7932955736241568268447),(1804,11437445232199360462895),(1805,1396146124410372127),(1806,1153061709319774415),(1807,26598766387507588478713876),(1808,7637744768021773295756),(1809,70730204196258027511496836),(1810,77077212224099429976891549),(1811,8412679134458776567849),(1812,981902380337037398),(1813,1466516),(1814,11437445226701466550279),(1815,77378373745326616365891759),(1816,9150589481488435372152),(1817,614081130122138649675026276472),(1818,3456759802610970293228846808983953707645419524),(1819,257511175503540295367743766536),(1820,1765480330611507246),(1821,14094344339),(1822,1860056473280430142),(1823,1148554258850832504),(1824,10921224649951181832200),(1825,4259615213975922570278424086425014243451830306),(1826,38387453479834795660148768),(1827,5192928278685214825575074892079261),(1828,74961333834901890245099640),(1829,114362498031751),(1830,13288743047),(1831,119688342092277903713206338),(1832,2109625634075198725154377962881032),(1833,15503843494),(1834,1337603177880895526),(1836,2089209),(1837,122060220588167),(1838,1720506457818644542),(1839,11843246596168608317472),(1840,106389051208817217095598111),(1841,8228216242957416915008),(1842,1932061833804546056),(1843,106389051208817216424509457),(1844,106390084249006641569333277),(1845,1053948428160475298),(1846,103366442524835),(1847,29319919509901364703690760),(1848,125731864331660682236395552),(1849,9445602263833815285905),(1850,8523395679379461947524),(1851,4624854909797813294788254985568404),(1852,7674633752568625479820),(1853,1148547662855405744),(1854,309514328670826706480123846678),(1855,7342619381939397771396),(1856,11806208974138261110801),(1857,14429888645),(1858,114362967720069),(1859,1720444885033402462),(1860,118211594543263),(1861,16711688376),(1862,106390084249003342497579037),(1863,114362498031749),(1864,7564011834922329342097),(1865,8523413684433464918150),(1866,140754603188429),(1867,7674633752569565028492),(1868,1153061709118038175),(1869,70728949664524332602507421),(1870,140202431144134),(1871,140203236540614),(1873,963884133066260566),(1874,14020088513050138124341),(1875,981886983952621719),(1876,94569275629716),(1877,2040001),(1878,139104932864184),(1879,1035950524204638342),(1880,139105000063201),(1881,140754468946149),(1882,1153047412648550576),(1883,9297915671219567656989),(1884,12618126940854452674582),(1885,240188780772721991280060792854),(1886,38388006895683748747452445),(1887,1148557009173881022),(1888,57430433512784046031290513),(1889,139104932602040),(1890,17114800312),(1892,304562569583731467790135328790),(1893,2535541389237231524984684995149846),(1894,62870636653085369849487496),(1895,14698446996),(1896,125909249466541),(1897,1121527164602957921),(1898,106389051190802268360810527),(1899,129757876101284),(1900,314473645795076575262272897056),(1901,14430027926),(1902,815243901531111464),(1903,2231322579063310946033274303594518),(1904,127008023118020),(1905,1761476),(1906,1876178),(1907,1035925232349929606),(1908,140753327890608),(1909,5801001907481576369783034735730710),(1910,118210789040263),(1911,8227964015537009361036),(1912,240188780772735502629034262550),(1913,37782510941183411803652118),(1914,114859759342597481028755488),(1915,140752589668512),(1917,12617969311018801217591),(1918,1126026915805282482),(1919,1720453),(1920,314474552489265612859512143894),(1921,12986944727638820388893),(1922,10330573027183763365910),(1923,10330613578824077721620),(1924,17114521807),(1925,103670074941846170930438166),(1926,1153061707239112879),(1927,1013424279260496031),(1928,15839568098),(1929,991319),(1930,8121016421),(1931,824256599484973119),(1932,1053966022494265479),(1933,1286277),(1934,16980386014),(1935,122060489285782),(1936,1153045214564450449),(1937,991329),(1938,8120967255),(1939,130857387704527),(1940,140203236540623),(1941,1396185707164639263),(1942,1153061709118496990),(1943,1148541614736162970),(1944,9445881514501254799550),(1945,1153061707440578750),(1946,1153061706366836926),(1947,15369650324),(1948,8449559153044570308740),(1949,1153060609606557853),(1950,8121016361),(1951,8120999977),(1952,67103316034428948330987652),(1953,1400686560898859058),(1954,127008023019656),(1955,1153061706232479903),(1956,123709487833223),(1957,9445872513899807908013),(1958,2040033),(1959,15504023716),(1960,14899929223),(1961,1761413),(1962,118211594543254),(1963,129757741736132),(1964,13134550210372281212969),(1965,15101100168),(1967,36875853429412795251048468),(1968,2547999),(1969,9445746397715132317841),(1970,9932816451),(1971,2924853),(1972,267425577478455521127019347988),(1973,28412155085398837291114522),(1974,1148557009912316094),(1975,139103590686908),(1976,8191322758108935348359),(1977,968389381894496391),(1978,139103590695076),(1979,17114833125),(1980,1153045214564442269),(1981,16710893635),(1982,1387141674270367764),(1983,9371954918370355814558),(1984,12618009843965538885663),(1985,13893140616),(1986,14698111124),(1987,1387207095547764756),(1988,15237433991633413226566),(1989,9408663734191356371094),(1990,11806479192865823432736),(1991,846844682090604492249092112406),(1992,631420148874509976893289373841),(1993,7563885732483294199953),(1994,633901773380122498152300560541),(1995,1076486769141743812),(1996,123314455468334038047637570),(1997,21103644591356310488466181658901839906),(1998,887308094182588581),(1999,71335072983966311997833381),(2000,139104060186781),(2001,99516138307731),(2002,633902378470239620021729198242),(2003,15237433991633413062711),(2004,77380587633866126736605346),(2005,10330573027183696257046),(2006,6789194545579406041221),(2007,927826745524093071),(2008,1859789),(2009,1468229559052197894),(2010,7748727257968783139535257269100566),(2012,309521885637935051962109394973),(2015,968374535332323358),(2017,13154525320),(2018,130857723240624),(2019,8121024599),(2021,66527366414377),(2022,64684283618913795393675415),(2024,15369691284),(2025,16643719203),(2026,15369658532),(2027,1153061709319823550),(2030,16643792931),(2031,123708212650120),(2032,1396185707835744291)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728058,get4 s2728058 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728058 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cf438c85511b9d 0xfc13083470e6a 0x10ec21386a70d4a 0x3acc5b5874d0f02) (w 0x13c4ea82290de6 0x26bc2818c24929b 0x1d7c36786d513a2 0x27144ea8229084e)) (q (w 0x273433889db0fa6 0x19c47e9498f929a 0x41c26c8f68935f 0x1ba42dc85c70b8a) (w 0x25344e6898f0f4a 0x2714118822b045e 0x253602789b30fa6 0x388c09380f30bcd))) (q (q (w 0x8a477f85c7168e 0x25343e989c513aa 0x8a63c0874f009e 0x1e724c7c6711fb9) (w 0x16e42e28ee5174a 0x2b43e989c50462 0x8ac117838b10f6 0x25344b681110452)) (q (w 0x2e0a114c04f1366 0x8a44ef494d820e 0x271432686808453 0x263c4e485a70fa6) (w 0x1b3c0ec89cc93ab 0x1f4c4e2875f139b 0x2e9a4efc67113b6 0x187c0f7845b1f7e)))) (q (q (q (w 0x15342fd85b711ca 0x30a43c9891f136e 0x1411787731fc2 0x10343e989c50462) (w 0x21d4569804f1366 0x203449d8b911136 0x263c4e482290d36 0x278a002c9df13a2)) (q (w 0x2d9a002c00513aa 0x2d9c4e441ef843e 0x1ba43994231931e 0x1dcc3d487930e0a) (w 0x2714311864d13c6 0x21d458085a70fa6 0x10641c3880d1276 0x2724118821f12da))) (q (q (w 0x8a400289bb131e 0x8bc02789b30456 0x263c4e485a70d02 0x1fb44c789c8800b) (w 0x2e0c4e24229800a 0x225a118c1070fa6 0x16e46b881471dfe 0x27422dbc7d3138a)) (q (w 0x1d7c2db8ba7139a 0x21d45698bd9136e 0x8b4117822b0716 0x19c44ed804f1366) (w 0x26ec11887d3138a 0x1f544e4404f8452 0x19c44ed89af0be6 0x1602789e3000a))))) (q (q (q (q (w 0x13e10e85a91b29 0x3f5a114c3c71a81 0x1f54532422b8f92 0x8be1af8dd2845b) (w 0x3e62118c21d1f25 0x1dfc50445b78db2 0x1a6e0fa8dd68ce3 0x347a3e9c53718d5)) (q (w 0x1f5449348978786 0x249e1028c3291cb 0x2e1212bc7d704ad 0x7d47b5496d8fca) (w 0xa6e103829a931f 0x301a4d7c6d11add 0x18b449149b385c2 0x26de3688d5e9247))) (q (q (w 0x21724ddc7c71641 0x1b54544485d8a62 0x21c4b249c58da6 0x1fc53049c993fa) (w 0x3cc66c49cd93fa 0x27562ac81ba93a3 0x30424edc24f1bbd 0x43c6c749df8d1a)) (q (w 0x6444949e3800a 0x48c57b8b889127 0x3b46ea887e9413 0xe2c1c3830b07c2) (w 0x203460783a9054e 0x9cc1b2888b10b6 0xb8c1c3487f800a 0x216c406887f054e)))) (q (q (q (w 0xa9a43fc27306ca 0x1b4469683171caa 0x1ff2532c9b704e6 0xea40148dd501da) (w 0x23ec569838b0d3a 0xd9442a88531722 0x90c34683a30116 0x2c8600282730da2)) (q (w 0x203443f80210715 0x21fe1d1808b06ca 0x1a64012854909b5 0xaa443f89030d3a) (w 0x1b4443288a91642 0xd94532868d04e6 0x144db86db0486 0x1df42da88b69153))) (q (q (w 0x22ec45284da8b6b 0x16d46de477d8a92 0x152417388a90efa 0x21fc481869d0d32) (w 0x1b6c66f83a30116 0xaa402582a7136e 0x1a3413986d10d7a 0x9241c54549800a)) (q (w 0x9d403882a88b6b 0x1df63e58bf684eb 0x1cf243fc7d51e41 0x1d6245bc6fb06b2) (w 0x155c3d24b858d22 0x2b4c5688f8e9713 0x2f662d4868a974b 0x301e2d9812f0bb5)))))) (q (q (q (q (q (w 0x30461c58f670d39 0xe961f083e30749 0x1e921f1cc090d75 0x36fa604c6fb086e) (w 0x140b7816d01da 0x309609785d881db 0x28020f7c7ed03dd 0x49473f4c338daa)) (q (w 0xea266cc5c718d7 0x37d267cc13d06da 0x1ecc3ac4d1f8be2 0x34b638e87c48f67) (w 0x1d72592cb250bb9 0x1b8c66845ed8bda 0x6448b4cd18d9a 0x258e4b18015001e))) (q (q (w 0x1a1a5ebcbd70d09 0xf241df4d418b42 0x23ec4924d5f88f2 0x363e1038e809adf) (w 0x11541b28dc70941 0x371e06686769b7b 0x373e02c805d0bd1 0xeaa6e9c50319ad)) (q (w 0x1ea26ebc467027e 0x176272ac7790c6e 0x13ea72bc1350c72 0x18f45b84e7f916a) (w 0x172a740c0050c6e 0x7d40b64ea18ea6 0x19d277cc1351d8f 0x32b2790c6790a86)))) (q (q (q (w 0x140554cad800a 0x331e0028cc68157 0x2e2a673c00519cd 0x143f84b8b800a) (w 0x1fd600287f48fe3 0x1fda3ffc0050ffd 0x143fe47f7800a 0x219600288648ffb)) (q (w 0x219a057c005015d 0x144304867800a 0x1fee00287fa90c3 0xb2a403c005100d) (w 0x1472142cb800a 0x2dc60028b709c87 0x26021f2c00507c9 0x141a04981800a))) (q (q (w 0x36fe0028dbe8683 0x37e2003c005000d 0x146dd4df9800a 0x4de00281369b77) (w 0x3e6a71ac0051c69 0x1449f4f5d800a 0x64e22d8192800b 0x1eb249fc5ef13e1)) (q (w 0xf5c3b54d659aca 0x231419d858c8ed7 0x1dba7b4c86316e2 0x139428d4f6b8fb6) (w 0x322c0fd8c349f1f 0x9f27c9c45b0c6a 0x28a2428c7fd10a2 0x239a7ccca270d9e))))) (q (q (q (q (w 0x3e6e68a886990d2 0x72c0e6804d0ffd 0x345408a819d021a 0x1594294885f11c6) (w 0x1b6c33a86791e42 0x228459e8899108a 0x4362718a6c809b 0xb2c1238b830b9a)) (q (w 0x73c0bf8319106e 0x4442f7815d0396 0x7ec31a845b0216 0x226442281070db6) (w 0x2eb43d781fb0946 0x116c31a87ad0ef6 0x7ec64586c11f26 0x3d920cec45b0c6a))) (q (q (w 0x22640268ad11f02 0x3e4c083819d0946 0x1ebc0fd8abd175a 0x1b2a026c63508b6) (w 0x6765d38503076a 0xc66536824313e1 0x1cda0cec19d0ed9 0x228c2514f658e42)) (q (w 0x116c0268f81928e 0xbd439b404d83f6 0x1fc44094f9385fe 0x54475481380f2) (w 0x3ede5408019001e 0x39a27ddc7ff0a51 0x86c2604e69840a 0xea43a386ba9f7b)))) (q (q (q (w 0x35b46074fbf9752 0x35b613b870908ca 0x3f062e081470bc9 0xaea7e4c2430715) (w 0x318a7e7c2c10062 0x238c30f4c63846a 0x1434364461f90be 0x189445d485f8512)) (q (w 0x9fc6114fd38c56 0xf341df83bb1847 0xefc6118a369faf 0x3f665ce87c49847) (w 0xfe27edcb5d1561 0xe9a7eec74d0eaa 0x1e7a7f0c3650276 0x3c427f1c6e10dce))) (q (q (w 0x2a827f2c6e50dc2 0x3f945464fe78ebe 0x22ec45384fa9fd3 0x3dc62868f709fd7) (w 0x321a7f6c273181d 0x7cc0b64c8784e6 0x3fa4368875e9fdf 0x10144324ff193f6)) (q (w 0x1a645908a6505de 0x2e4447d8ba9070e 0x90c153885510a6 0x28541398365154a) (w 0x12bc1e88a2d1fc6 0x1b5c19784b90796 0x27ec7f486d10d1a 0x117c17788a88973))))))) (q (q (q (q (q (q (w 0x2e441b28fed070e 0x1a644298ba915a6 0x1a34121885511f6 0x12e474548a98da2) (w 0x1a6225ccff11542 0x22a41534a659682 0x12e61ad84b89643 0x1b8c3f58ed31f6d)) (q (w 0x1b9429d85370a62 0x17c46f78e289683 0x1b8c5a08aa11d17 0x1b9429d85370a62) (w 0x14c43718e8a9683 0x14c6372853b0a6e 0x2d0429887671541 0x1d9a29bc4b9152e))) (q (q (w 0x1b8c7698a810fd6 0x12e625c8a970dca 0x12e455085370ec1 0x14de09d8ba48973) (w 0x39fa29dc13b0bb9 0x13bc64a47eb8ffe 0x32563668b418782 0x1a9273fc7a31549)) (q (w 0xb4c745c6a71f3a 0x223a7f1c6e50dc2 0x14c4550488f8b66 0xacc47f8a808a63) (w 0x1b9437186c71da6 0x16b43994ff18a62 0x3fce7698a810fce 0xb4c2988ff106c2)))) (q (q (q (w 0x1b9437082d70dc6 0x1b8c7f945318972 0x1d827f8c6e50dc2 0x3fc45508ff38a62) (w 0xb5c16984b906c2 0xf407a84d29fe3 0x82c09d8d78807b 0x3c2c2ee4d798c5a)) (q (w 0x1d845504ff58c5a 0x14c437286e31da6 0x35fc77d45319502 0x1b1c15988fe9aff) (w 0x1b943718ff31542 0x39fa298c5311fe2 0x1b8437383fb081a 0x3fc61b883b89cff))) (q (q (w 0x1a62013c0270495 0x31aa125c2e905de 0x3c5454642e98a0a 0xbbe2988a971fca) (w 0x2dc2635c6cf1fd1 0x39645504fe5862e 0x10244334fe985de 0xd40dc4ff387fa)) (q (w 0x3dc5c140358376 0x29cc2dc875906fa 0x285473f8dbd0276 0xcbc37282db0dce) (w 0x6ee25c8a43145a 0x6ea73fc7e71501 0x3fa45548d55196a 0x28b20ddc2ef1542))))) (q (q (q (q (w 0x29ca7f4c4551aaa 0x2a046bc8ff78b72 0xe443b387590fce 0x1b9c3538fe30eda) (w 0x290c19786e50dc2 0x35e40154ff98972 0xf5c3b387e71502 0x12e452183a3065e)) (q (w 0x90c5904ffb93f6 0x3fea590c6d104e6 0x2e2a7fcc76d1ff2 0xa9c7fdc36706d2) (w 0x2e4442b83871c12 0x311444d889d0dda 0x103436882430952 0x2a94546820b0ee6))) (q (q (w 0x1f9c3ed8fe31502 0x290c1978a5b0dae 0x12e44fd8531152e 0x28b41e38767142a) (w 0xa9e0dd876d1ff2 0x2dc2298c5ab0e65 0xbbc55046d78822 0x4a41e042a7854e)) (q (w 0x50467447338892 0x1f3c298485789ee 0xa9c55482ef1542 0x1b8c16981bb06c2) (w 0x6ee25c86e105ae 0x3bb2153c20b094d 0xa4e14a829300d2 0x1a9a169c0691ee5)))) (q (q (q (w 0x3f8216bc6e50dc2 0x1dcc3c942ef978e 0x1b84371873486c3 0x14c63f484b98376) (w 0x3c2c57989c30f5d 0x18b42f7813b08aa 0x33a63ed84b8978f 0x3fd457986b717f1)) (q (w 0x2f1c2f7862d1e16 0xac5fcc13b08aa 0xf1c1e98a2d13f6 0x1dcc3b685311486) (w 0x3b4c54b8ce9154a 0x396455486e50dc6 0x26cc6738db29ee7 0x2c0436889110952))) (q (q (w 0x27ec45188fb15b6 0x23dc47788ed0c22 0x19e456f8c03079a 0x2fe42f7862d145a) (w 0x82c3b9876d14b6 0x2aa43728ed3152e 0x6ec72c87370b0a 0x285420686e10dc6)) (q (w 0x33a455286931ee6 0x171a7fcc5311486 0x339a16dc2db0726 0x37cc37583938c22) (w 0x1ae434c86770952 0x2b459e889b1276 0x2e44406844f1752 0x1b0443a887b10fa)))))) (q (q (q (q (q (w 0x90c31184ef070e 0x27ec40185e70da2 0xd8c16d83cd029a 0x3fe453985b90eb2) (w 0x2854206804d134e 0x1b9c349868d1ee6 0x2a943b9876d14b6 0x3b4c54b8a430416)) (q (w 0x1cdc2c28aa90dca 0x6ec2988e5919d2 0x3fda16dc6e10dc6 0xe44516875917f2) (w 0x14c452186e7078e 0x33a455287730eda 0x2aa43718ed3152e 0x2a3416b86e51cb2))) (q (q (w 0xd94360439185b6 0x10341e68a2d1fd2 0x8ec1c88a151fc6 0x82c16d8a8d05ae) (w 0x33a455285311486 0x39fc72c8aa90eda 0x397c25442d78972 0xe4657989c285b7)) (q (w 0x4ec41f84b995de 0x90c1c3453188aa 0x1b9e22a8e508d27 0xe224d3c03b04c1) (w 0x18b429d49c387f6 0x27ee1b383868a77 0x18c631887070f51 0xab250ac7fd1301)))) (q (q (q (w 0x233a516c23f066e 0x233e2de83790286 0x1a0a521c0750ff9 0x9c43fb4a5b8b52) (w 0x4e43ff4a8d90c2 0xf1455c4aa5825e 0x1e440b88609553 0x33a61058f8c902f)) (q (w 0x32da648c61b1921 0x32de09d804b0092 0x128a6f9c8071099 0x37cc13e4e518892) (w 0x116422788649be7 0x39fe16b8fe69cbf 0x1ab20efc12103bd 0x1b8c7e24f738a22))) (q (q (w 0x6ee54081bb0dc2 0x25ea370c73f0d75 0x1cfe317813f15e6 0x1fda540c6171ccd) (w 0x9e442b41418282 0xc4418b86ba90af 0x3e3610683f49ccf 0xb5c5508f250375)) (q (w 0x31ac54b8def14e6 0x1b9416b8aa11cfe 0x4e40b541bb8dc6 0xc8c14a42d780e2) (w 0x3e2c24681e500c2 0x3e2c4b546e38426 0x247a372c975131a 0x195437145fd8bfa))))) (q (q (q (q (w 0x175c2b58e868dc7 0x195443f4a738c7a 0x2a863ea87c2952f 0x31ae3878655091a) (w 0x45a6f7c6ed0f25 0x1541544117851a 0x11b6448846c9cff 0x3f1621687e51ab1)) (q (w 0xe3a7f1c7770f25 0xdba7f3c2430816 0x10bc6a7436f8ffa 0x91c1c74e259c4a) (w 0x10446f74fe98812 0x3fe62d385149fef 0x1b2a7fec6f30e79 0x10047f14e5d9cba))) (q (q (w 0x13c41378b709fc7 0x3ffe14786c884df 0x40063b88e150775 0x11c423b823505b9) (w 0x400e0dd83bb077a 0x247a702c0211c09 0xe3a48fc6df0dba 0x3672802c23d0812)) (q (w 0x8f41264d9d8ef6 0x1aa126c24306ca 0xf843d65007816e 0x10144fd50098ef6) (w 0x402e21984c093f7 0xa5205ac3150169 0x12c73f431580c2 0x14402382a89cff)))) (q (q (q (w 0x28ea73fce7f0bb6 0xee2806c7e10fc6 0xe3a807c237046a 0x1efa11ec23d082a) (w 0x1c3c36350118e1e 0x405623d87c0a027 0x1df280bc74d0d49 0x1c04130477d8e3a)) (q (w 0x406613984fa8e03 0x6860d381a10945 0xb720d3c1bb1585 0x6ec05d42dd8376) (w 0x11ce0dd84728177 0x305a490c1bb1241 0x6ec6284ac38376 0x2d960dd8b64982f))) (q (q (w 0x31a2213c1bb084d 0x6ec4644c518376 0x31a60dd8ce09193 0x30f24c3c1bb130d) (w 0x6ec6774c3d8376 0x33be0dd8cf299c3 0x225a594c1bb1651 0x6ec5ce48978376)) (q (w 0x33ce0dd8cfa973b 0x350a0abc1bb02ad 0x6ec5ff4cfb8376 0x350e0dd8d5097ff) (w 0x34ba249c1bb0925 0x6ec51b4d2f8376 0x3e0dd800e946f 0x5217cc1bb05f1)))))))) (q (q (q (q (q (q (q (w 0x6ec00c40158376 0x275e0dd89d68033 0xeb2319c1bb0c65 0x6ec47843ad8376) (w 0x35460dd8e4691e3 0x39aa723c1bb1d35 0x6ec12b4e6b8376 0x34ee0dd8d3a84af)) (q (w 0x30ba67fc1bb19fd 0x6ec7114c2f8376 0xd260dd83489c47 0x3ea24b6c1bb12d9) (w 0x6ec4e04e9b8376 0x3e960dd8fa49383 0x3e427cac1bb1f29 0x6ec78c4f918376))) (q (q (w 0x224e0dd88929e33 0x3f5a080c1bb0201 0x6ec7ec4fa98376 0x318e0dd8c629faf) (w 0x23d20ddc1bb1845 0x11444324c23801e 0x3c00c88de9fb3 0x407600c88cca037)) (q (w 0x308a80fc7050e75 0x1a9a810c019002a 0x409612990238dee 0x409e00780191179) (w 0x2d8c67d835b170d 0x40a674c8d42970f 0x40a2815c48f1e19 0x1a62700c77f1c02)))) (q (q (q (w 0x123c16e50298d1a 0xee40e88fcca05b 0x6ec16e837707f2 0x7466ea827a8377) (w 0x1e6a13dc0970081 0x1d0c1c34dd5881a 0x3c00a901c9f9b 0xff42048864a03b)) (q (w 0x40c62098970a05f 0x25227e6cfcd0f29 0x1f247004949840e 0x8dc119839c9c03) (w 0x40d6346869ca067 0x2dfa696c48f1a59 0x2dfe2458b9d18a2 0xb7281bc06f02d9))) (q (q (w 0xaf481cc34706a6 0x3eae09a8faaa077 0x6e404c818505b9 0xb7281ec427037e) (w 0x6ea81fc4890906 0x11ec25e8343069e 0x15dc2bc87bc8377 0x1dd444650418a1e)) (q (w 0x410e67d84bc911b 0x41162048247070d 0x411e38783530e69 0x406a813c015204d) (w 0x11c416e501b802a 0xd6c7cb8d1aa093 0x8cc6ef89e0a097 0x412623b9048a09b))))) (q (q (q (q (w 0x413e0a1814911d5 0x30ba828c2ed070d 0x314c16e4c2f8fda 0x36bc2505053a07e) (w 0x3acc37990168943 0x3f3c13482baa02f 0x415e73584c0a0ab 0x2d8c670834318d1)) (q (w 0x5240a18a6096c7 0x41662458e9a99c3 0xdc463e90030925 0x32161298c84a0b7) (w 0x358a82ec7130d8d 0x3bea6b1c2dd1882 0x4ec0b44b339666 0x417e329896e9df7))) (q (q (w 0x25ba830c7190e71 0x1ec6cc50638cb6 0x41963f08eb29b33 0xa5a833c52f0cd1) (w 0x220c1d3506980d2 0x36661a88d98a0d7 0x3aea836c4f11101 0x1bb4740506f83ee)) (q (w 0x41be317906ea0e3 0x2d8a6a1cde31a85 0x137c3564b63843e 0x19444b746ad8dea) (w 0x198c8314de38c8e 0x10bc38b8b64a0c7 0x318c82e507398d2 0x1164250507585ba)))) (q (q (q (w 0x147c2b8850e8943 0x1c1436545718a36 0x18f42788edea0ef 0x163c2cd896e9dbf) (w 0x3ea681f8fa8a0f3 0x12a2081c26b0205 0x5a259fc67b167e 0x3394269507b98ee)) (q (w 0x314e2438c52a0fb 0xf0283fc59512dd 0x167439e50818912 0x2d8e1e48b62a107) (w 0x3de2842c1f502d1 0x8d415d4f798caa 0x13c47dd50878466 0x13bc83b508989ee))) (q (q (w 0x422e3fe8e5ea0ef 0xcd4722508d80e6 0x3f662258fd8a11f 0x424638e848f1949) (w 0x3baa849c34305f1 0x417416e41a38346 0xf043aa83771dd7 0x370c5565095a07e)) (q (w 0x26a484bc6230c5a 0x412425e50998c5e 0x426e1e4835b0df6 0xf245c3877f0375) (w 0x427641381688377 0x1e82842c1352109 0x8cc7ba509f884e 0x428e27a8ed2a143)))))) (q (q (q (q (q (w 0x932852cba90a91 0xc7417c424d8482 0x23e442d90a485f3 0x1a3412186991206) (w 0x15f468150a586ca 0x3152853c77f0f7e 0x8241f84c558412 0xd7c2d5901ea153)) (q (w 0xe3c5108924a157 0x936126838a924b 0x1e82856c6fb034d 0x8644c950af8f02) (w 0x42ce47f8a0ca163 0x39ac85ac7110e75 0x1e043c1896f1aee 0x137c7ce8f4b13ba))) (q (q (w 0x1a3c37986a50d4e 0x1a9438086a89e97 0x8ac85687348e03 0x1aa27cecd3b0e1e) (w 0x224a12fc4e704be 0x1e0473584df0162 0x29ea058c6a70d4a 0x273a856c9f30daa)) (q (w 0x8e44d886d51eea 0x1d340584f758466 0x2c63798d110142 0x3afa619cc331525) (w 0x1c743634d118e3a 0x6b40488cc69d7f 0x42de09a89a8998f 0x33ec21881a71a21)))) (q (q (q (w 0x276e4ed90489a23 0x415a7fec5a71ff9 0x424c26050b988e6 0xf2413f9054a127) (w 0x42ee63b838ea0ab 0x411a050c0a11cd5 0x318c75f50478df6 0x164485a4c6385ba)) (q (w 0x42d637d82dc9d7f 0x1d343c18dff0f4a 0xbdc39a50bd8f42 0xd3465850bf8df6) (w 0x61c051896ea183 0x3c9a861c1b9037e 0x1c5c7d24f278e22 0x40a2862c4270876))) (q (q (w 0x2e7c64550298da2 0x11545ee84a3218f 0x43268318dc297bb 0x1e8a865c1ff12fd) (w 0x9ac83b50cd8f02 0x1ea42278ce6a0ef 0x121c81650cf8f5a 0x43462778acaa05b)) (q (w 0x428e3a687712145 0x1a02869c71d1f49 0x248286ac58f0ca6 0x161c33c50d7a07e) (w 0x1dc1038e0ea1b3 0x21544688e7ea1b7 0x437637f879c9cff 0x109a86fc07102d9))))) (q (q (q (q (w 0x2dc2870c7a12122 0x87407350e386ce 0x439e1f5843ca1cb 0x1aaa840c28d2101) (w 0x3e9c41342fb85f6 0x431e8638c34a1d3 0x277a70ec7cb1c39 0x85c54b49df8da2)) (q (w 0x2b861098ae0952f 0x3ff2850c2392141 0xb9c6dd4ffd8fc2 0x2d7e2f78b5e9b77) (w 0x1faa72bc5b11cad 0x17bc29d47eb8996 0x358e6288d628a77 0x2e1a617c21f185d))) (q (q (w 0x1f248624b878792 0x2b0e8198ac2a18b 0x3faa491c1fb1245 0xf145bf4feb8996) (w 0x4226265908896ff 0x124a84dc7e32135 0x1d448004493a066 0x38962408e24a003)) (q (w 0x6ea852c6d12149 0x17bc83741bb8f9a 0x152612185488f9b 0x41ca137c4cb04dd) (w 0x3794656506f8fae 0x2be0f680ae995b 0x10e40918e2b0735 0x36661078d98a0e7)))) (q (q (q (w 0x1f32712c7d71c49 0x10cc83747cd826a 0x340c3be8e9aa0df 0xeb624383ac8efb) (w 0x42d2243c6490d01 0x340e3d087a50f06 0x1c6439d50b5884e 0x21642a447198b22)) (q (w 0xf2c75650eb9752 0x43b604b8ce09d5b 0x29a44df8b731559 0x43be3a883c096e7) (w 0x42d282fc64920bd 0x3494829502ba056 0x2f7c35e4d25a07e 0x1bc648986f097bf))) (q (q (w 0x1dfc84883ad0455 0x1c6c69c43ad8f92 0x7fc0b449138cc6 0x42460c381e0a0a7) (w 0x3122863d0c70945 0x1d1e09d8b330e8e 0x1a1a599c68d1531 0x2262343c21320be)) (q (w 0x6461150f19f4e 0x268a611c64713ae 0x27da879c9930daa 0x27164e289f50d9e) (w 0x43d64f986d314f9 0x2e7437d90bf0f3d 0x1dfc3e4822b0e1e 0x3c3e2c78f0ea17f))))))) (q (q (q (q (q (q (w 0x3b5e3478f9f1dad 0x1f2411590471739 0x40e461b8c629f3f 0x3e7c11c8a6898c7) (w 0x2a4c3678a9c94d3 0x283c3678a109f3f 0x2d665ac8a7ca08f 0x1c141e084490f5d)) (q (w 0x4a436486cb0eaa 0x2c0460585d909de 0x3e5287bc62d15a2 0x43e63f090a10de6) (w 0xb7287dc14911b5 0x274a6c0cbff1b02 0x26724e7c9cf0d9e 0x404c4f250fd8032))) (q (q (w 0x135a809c2350472 0x43fe00a8019001e 0x13ea880c74d0f41 0x31c43b344fb9162) (w 0x1e8a882caad2207 0x109c85a8723149a 0x442626e896ea20f 0x1b148838723219a)) (q (w 0x441e3ed84271e4e 0x4bc03a908b1915 0x5bc16b838b200a 0x20c4406894502d2) (w 0x13bc60588d911ae 0x2a3c121910714be 0x1f6c54f8a1713fa 0x82c6ff8427217a)))) (q (q (q (w 0x1bec86b42d78c5a 0x1f6c1ef89a90f46 0x45c2135005a17a 0x4a409a84ef200a) (w 0x45e31685d91816 0x109c251828d1e2d 0x5a4094900507f6 0x23644518831210a)) (q (w 0xb5c3a68755022e 0x262208bc20b0932 0x32cc54142d79966 0x22c47d98678a00b) (w 0xb7c43e8e5f167a 0x90c86b90c7071e 0x27f454789a90816 0x1abc54f83df142e))) (q (q (w 0xa8c25448b18932 0x285c4fe840b2117 0x20c40b78cb3220f 0x442e10588d91146) (w 0x4d409c8cb31161 0x442c2ec8c0b0252 0x18b4105811705ae 0x42043b389a8a21b)) (q (w 0x13bc2ee8acd0252 0xe2415189e6a21f 0x20c440684a902de 0x1b2c88788d91146) (w 0x1c4c14683fb0eaa 0x82c85a90bd1bfe 0x3c846db8678a21f 0x20bc59e8df12152))))) (q (q (q (q (w 0xe2c43a887d1602 0x285c4fe8a8f0486 0x16c46599111953e 0x444e3a48741099a) (w 0x4436105862d221a 0x209c251873302d1 0xa343aa90f71132 0x42f41fd84271bfe)) (q (w 0x1e3485f91050416 0x24c20781aca22b 0x210c58087eb195a 0x2c9c47b88ed0ad6) (w 0x27e47f540938cea 0x5bc33c82a30ac2 0x228c4188b3d0952 0x445e1058947128a))) (q (q (w 0x37943d4856b1fd5 0x186485e83fb222e 0x4bc09c80930c26 0xb5c88585d91816) (w 0x18b410586af222a 0x24e3c690bf220a 0x42fc882862d221d 0x1d9c458510f8f1a)) (q (w 0x302c09481350272 0x443c16b910b0bb2 0x18b410580930e86 0x24e3c690bf220a) (w 0x1c8c3a684270f45 0x141c36586c90e26 0x46c0908a61051e 0x4e4458510f8fb6)))) (q (q (q (w 0x1764605804d0252 0x443c16b910b0816 0x82c04987db142e 0x42fc882862d221a) (w 0x82c31691130f1a 0x24e3c690bf220a 0x84c0b7910705ad 0x2e444d4882f1136)) (q (w 0x431c1c7845b10fa 0x2c7c1fd81e90c46 0x2a3c12190bd16ce 0x1f846848a1713fa) (w 0x42fc8828093200a 0x32cc4ee40938f1a 0x421409a8aeaa20f 0x302c09488b0a217))) (q (q (w 0x2e445688e7f0bb2 0x90c458c38f10ea 0x285c4fe8a8f0816 0x442c88a82d70ece) (w 0x4414316820b0126 0x39fe3c69107217e 0x13342d887672221 0x18b473f87490e82)) (q (w 0x441c85f91050416 0x1dc4b24e7f8f1a 0x26a4417821702de 0x431c1c7845b10fa) (w 0x2c7c1fd81e90c46 0x2a3c12190bd16ce 0x40146848a1713fa 0x441c85f91051cfe)))))) (q (q (q (q (q (w 0x443c08b4e7f8f1a 0x1e3488390bf220a 0x45e73f87e1200a 0x45c16b840b1161) (w 0x27f412180932216 0x82c3ed8a17151e 0x39fc3f090050c5a 0x1e3488390bf220a)) (q (w 0x1d042d891108127 0x82c31680930e92 0x1f6c3f08a5f200a 0x441c85f91051cfe) (w 0x37c45f940938f1a 0x3c846f28ac50f52 0x13343a088f7128e 0x2a1c6848aac822f))) (q (q (w 0x2e4447d892485af 0x1dac51748b18486 0x5a2049c4990126 0x2bae094892595d6) (w 0xda4097907b0715 0x39fe6f88cac97e7 0x44362d9812f1249 0x12564cac902d1)) (q (w 0x443e7f4838f0492 0x128a6b7cb911add 0xfec5ab51119cbe 0x2a3c6848a7aa227) (w 0x1dfc3e390e0a22b 0x12a410b8d34a22f 0x2e4422d889b1352 0x42f41fd838f218e)))) (q (q (q (w 0x445412190bf05ae 0x7a454187e113ba 0x1a2c3408623145e 0x32cc54187e10b4e) (w 0x27ca16bc0930bde 0x283269ac9fd1a12 0x34d416b8a171a12 0x25ba049c0930bde)) (q (w 0x1a3c59c42d78b76 0x2f9c5e887009673 0x3dba380c68f09c6 0x1a0a69ac6f31dae) (w 0x2ce40494ed78b2e 0x2c04653838a8127 0x2ce647b88ed101a 0x401a653c11b158d))) (q (q (w 0xa3c283814900fa 0x28147568a0c9edf 0x2ad40b450079406 0x18bc09a8679156b) (w 0x34466888b14a17f 0x1dc59c90ab12c9 0x2ce61218e6f0cf2 0x33ec855c7130e75)) (q (w 0x42f288ac63306be 0x20a45c8838f07f6 0x4d488a89a8a233 0x4464854816912ca) (w 0x3e745568b390b0a 0x90c84c85ef13ba 0x11e41af900a9673 0x8044d489651312))))) (q (q (q (q (w 0x2ce40f481f70412 0x27f450b8f4b151e 0x13b45e88cb89673 0x29143f18b389e97) (w 0x2ce66598a2f0126 0x42f467d84b52155 0x27743f285a716ce 0x33c482f86849f3b)) (q (w 0x2a0c3f28b171352 0x8845ec500b948a 0x59403b89652133 0x1f944fe900b026a) (w 0x2a0a855ca451506 0x259288aca451f3a 0x402c34581f30b52 0x7a45228a830fca))) (q (q (w 0x28bc59c9114a233 0x2bfa049c0931966 0x1e8a4ecc77f13b2 0x2bfe86b84270df6) (w 0x2ce611b82350779 0x3f92720ce4121dd 0x2ce486b4fe58ad6 0x25c09081bea1af)) (q (w 0x446e05f81e4a22b 0x49c2e3511d8ca6 0x21dc890ceff223f 0x1faa891c7810b76) (w 0xbe426251258096 0x3c4c04942f9897e 0x3f3c17f82688127 0x1bcc54744bf8576)))) (q (q (q (w 0xc1c81787fd0492 0xe2c1c486fb05ba 0x43bc1b183770f46 0x277452f8a9f0782) (w 0x1d246155127948a 0x234c0518b73060a 0x1eb42bc894312de 0x1dc43c089bf0d8e)) (q (w 0x102c3d189890e9a 0x18b486386fb2072 0x123481f8483155a 0x4e44d491270892) (w 0xa1c0948135025e 0x291410589dd0bde 0x45e2d8811696e7 0x2914556862d0bb2))) (q (q (w 0x11be165846ea24f 0x20c45688a69224d 0x82c5b98169104e 0x24c3578d55148a) (w 0x431c5564b738bde 0x2bac1e08f8b0892 0xd8c3a4910b1352 0xc7416e4aeb8712)) (q (w 0x18b45348aaca217 0x82c2f7828715d6 0x2dcc1fd8d55148a 0x45c87b4aeb8126) (w 0x291414386af155a 0x10ec890411794d2 0xde416e86fb0f46 0x3e2c696875706ee))))))))) (q (q (q (q (q (q (q (q (w 0x188c3168aad0efe 0x5a44d48129022e 0x2774522820b210a 0x21f4406882f1aaa) (w 0xa1c2f78aeb10ea 0x3dac54141178126 0x285a08bc093022e 0x45e04981171ed6)) (q (w 0x2b4458087051689 0x19e427788ed0d96 0x28ba575c62d1102 0x1dba08bc1171966) (w 0x2d1c4b747dd8fba 0x10f25b9c74f0f02 0xddc4df8b47130e 0x40fc1e087550eae))) (q (q (w 0x2dcc3d0879d0602 0x1f744ee828721aa 0x2d9c0ea8b1e887b 0x1dc462d8aac930f) (w 0x10f24dfc7a116ae 0x116c863443d930e 0x44141fd8623130f 0x1e3485e8a69163e)) (q (w 0x29a60fa87dd13ba 0x3dae0fa863f130d 0x285c21e8a691351 0x41e221ec7dd148a) (w 0x21477f851f0b76 0x17540b247dd89ca 0x10f63f0843c94d3 0x45c21e8d09145d)))) (q (q (q (w 0x1f7c3b741178126 0xcc6fd82b8887b 0x1d5c1ad8fad0b92 0x357c1dc814319c2) (w 0xa1c1e4891d08f2 0xd6c84d873c8edf 0x6ec5568aeb0b0a 0x10f44ee82870b9e)) (q (w 0x8940438bc48377 0xf245c381bb0866 0x1dbc54189dd050e 0x4d40fb87e3087a) (w 0x2a0c2f7876f1352 0x10f47ce41bb887a 0xf5476141bb8376 0x45c0dd8a2f087b))) (q (q (w 0x1ccc25140938126 0x102c7c381ff20a6 0x1a3c12c8cb8822f 0x24e78980928377) (w 0x1c143658ae51681 0x1d0456287a90892 0x2c04568862d21ee 0x1cae39586ca8e67)) (q (w 0x3ac23b7d02f221d 0x1be637c8b470e9e 0x1dfc3e586550ef9 0x247619a82a68efb) (w 0xee2575c3670711 0x1c1422486cd0eaa 0x17745a28ac509de 0x2d065688b010bb2))))) (q (q (q (q (w 0x2d1265cc5b310a1 0x14ec5d28d5fa0ee 0x16f479d81269d63 0x1f9477285cd0e9e) (w 0x46c47a4ec389c6 0x332e08d8cca91eb 0x46c5304f8794c2 0x3eb66848a449f3b)) (q (w 0x41de144835d0579 0x8ec88a8ccb11d6 0x2e441c4838b07f6 0x220c4d0895d12fe) (w 0xfb4783908520a6 0x7a40b5806d06ca 0x230283cc13b02d2 0x8ec88a8ccb20ee))) (q (q (w 0x41de1c4838b07f6 0x2e942ec84651971 0xe8c0458ad11f4e 0x1df45564cb98276) (w 0x34243bec9dd1352 0x426a85ed0852137 0x42f44138ad312f6 0x2a1a85ec3651f5a)) (q (w 0x2a0c4e589a1222e 0x42148298f0712fe 0x270c4dd50d58276 0xb8425449bb950e) (w 0x417a4e1c409071e 0x16a4341851f09ba 0x43de68489a912ca 0x1b48428f1320f2)))) (q (q (q (w 0x5a410381e902d6 0x435283cc0930276 0x24c7899079217a 0x11241158aaca0f3) (w 0x209c56983ed1fc2 0x3c4c09d907921ab 0x1e3488251178126 0x448609d83ed220b)) (q (w 0x18847d988af11cd 0x19e42d88b0f00aa 0x17642ee86751e42 0x82c8908f6d0c46) (w 0x112485e91171376 0x23dc7f083a907da 0x20c45c88ad315a2 0x1e3483c8829104e))) (q (q (w 0xd94789813b0d5e 0x2c0475848af8126 0x239e316813b15a2 0x7dc4ab90771331) (w 0x1b40f48c890412 0x209c43a816b02d2 0x28ec3b38b1b11ce 0x1e344578a451f5a)) (q (w 0x24c1b28f130276 0x222c4a387ac915f 0x1da61ea87689377 0x209c31f84671f4d) (w 0x1da488c81692016 0x126409d866b0fca 0x11cc3f190928ed3 0x44546658a611b32)))))) (q (q (q (q (q (w 0x26244b289a90866 0x7a4100820903ee 0x2a0c4ee813b02d2 0x239c4134d998ed2) (w 0x1da63b48a831b32 0x1da46cccd111559 0x3c4c457843d13ba 0x272487b47698126)) (q (w 0x291414c81e9040e 0x84c7c348af9506 0x102c19789891762 0x22bc17784a707f6) (w 0x1f741d183d91352 0x11543b485ef1506 0x29141f68ad31132 0x1f76049813b1e26))) (q (q (w 0x15bc2ef84fb205d 0x1ebc5628db1008a 0x18fc0e78165094e 0x251c3ee81f51ed6) (w 0x20bc42388d71132 0x11544448ad31116 0x24c09d86af07da 0x13ee7898a45153e)) (q (w 0x1f7622981f505dd 0x13ec556909b2226 0x3c4c0498a451506 0x13ee65987690bde) (w 0x24144a383fb1ac9 0x18fc2338fe11116 0x1f94688900b155a 0x126421e89dd1506)))) (q (q (q (w 0x24c3b485ef09f6 0x2cac50d44fb9e26 0x3c1c41388e70ed3 0x34245028a0d0bde) (w 0x4ec27d8a17087a 0x2a3a21ecf130126 0x220c5c887011f92 0x1df227dc9fd06ca)) (q (w 0x13ec1b283ed12f6 0x435478347018276 0x29143808a830bde 0xe8c1eb876d0276) (w 0x1c0621e8f130126 0xbe426184211cd5 0x3f842248467162e 0x1f94335849909f6))) (q (q (w 0x13ee4ee8d11155a 0x117c2ec85b30499 0x9c41d1808b0c5a 0x3f846cc83650752) (w 0x209c5c88ad315a2 0x277454f813b1052 0x1f8c1a4424d8bde 0x7dc4b289891352)) (q (w 0x9340b48c550402 0xf6c27d8a830bde 0x4ec1d189dd13fa 0x1c04049843d1e26) (w 0x9c63ef8766849b 0x1daa126c701049a 0x9347898a170746 0x285c1388093087a))))) (q (q (q (q (w 0x25d2049cf13049a 0x8d41438283216a 0x9c63a985c6849b 0x32521a4d0b51bfe) (w 0x1d343a8877109ea 0x1dc45688b011c2a 0x13d62959066887b 0x19a227dcf131311)) (q (w 0x394c2e382130b76 0x1342380cb1f16ce 0x13a429e80150032 0xa3485a44ed89da) (w 0x1df66ff90b48ed7 0x277485a828d0e01 0x1e9c2e78761145e 0x24c083811109f6))) (q (q (w 0x27743a9877c8e03 0x1c042f885c7145e 0x24c088810709f6 0x1c067898a8289f7) (w 0xd1c25f44fb89f6 0x42d412686f30efb 0x26e44ba83d91f2a 0x27741a48988849b)) (q (w 0x444083824d0ec2 0x93627d85ef0126 0x1e84094843b21ad 0x1daa1a4c43d1682) (w 0xd2485b443d846a 0xc7439d43499682 0x19e42c28e2b0772 0x42d4389834911da)))) (q (q (q (w 0x2624522820b087a 0xf7c7928a2f13ba 0x24c0888107049a 0x93627d862d0bde) (w 0xc7612687e10e01 0x1b1c21387230f45 0x171c3a7875320ba 0xa1c3b089dd1312)) (q (w 0x109e2d88c0a8693 0xd2421ec761145d 0xd262f78111020e 0x15ac0b680710fd5) (w 0x449c2ee8b451062 0x17bc3d38ad11602 0x13ee522820b0c5a 0x230c4718de11a29))) (q (q (w 0x19d433c80710fe2 0x209c476816d18aa 0x18b42f7878d09f6 0x13ee522820b14be) (w 0x1d3c79391090b95 0x10ec57f90cd0e9a 0x277486b82cd0df6 0x27f427d8129216e)) (q (w 0x41c3578f251312 0x10f408581130222 0xd241ef83490bde 0x936049824d063a) (w 0xc762198af70f41 0x262217cc21f05f1 0x41c18ecf13063a 0x1f8c12680930222))))))) (q (q (q (q (q (q (w 0x3c4c50b424d849a 0x437a126c24d0693 0x17bc7da443b8272 0x3e54141877c887b) (w 0x13ee3f090f9216a 0x1a1a21ec13b0879 0x2e4c4d4878120fe 0xe1c1fd89bf0f42)) (q (w 0x27f469a8a8f0486 0x10f454187e109f6 0x222c5c888d7128e 0x29141f688831112) (w 0x44478989dd1312 0xf641a4813b06ca 0x93612683a30126 0xbe621987e505f1))) (q (q (w 0x41c08887e30639 0x1772126c24d0126 0x4ec5d28cb900aa 0x9341a4431d95a2) (w 0x1334605424d9966 0x14f426943d98996 0x139426e85bd0b76 0x147c2e384ff0a0e)) (q (w 0x8d426a443d8a3a 0x1d4c2de86c91a26 0x171c2e680330a22 0x22145de443d887a) (w 0x18b422a83ed1e16 0x128c2278980899b 0x1dfc87044fb8952 0x2764869909e8e03)))) (q (q (q (w 0xd94456476b8efe 0x176c31591248efb 0x4ec65447df8bb2 0xfec44c81948fd7) (w 0x291451789a91f4e 0x1c0422486230f42 0x8ac796841f0ed6 0x2ab44c4877f0f92)) (q (w 0x444126876113ba 0x239454147018126 0x17c42f789dd155a 0x24c12681070e02) (w 0x3a6474d47019966 0x1dfc4da87c90456 0x1dae380824d1436 0x26d4049810711c9))) (q (q (w 0x24e380824d1436 0xfec50190f10945 0x27643d08a051f4a 0x17c43bf89b51a22) (w 0x283431781f7142e 0x1f243b589950126 0x286c11584490e1e 0x1c043b4824d0e02)) (q (w 0x16c42ec4093849a 0x40f23b4c637049b 0x9b4607476b841e 0xddc65547f188ca) (w 0x43bc1e087a10f3a 0x22be05b80e0915b 0x15d62a885750029 0x230e4968b1d071d))))) (q (q (q (q (w 0x2482385c8670e15 0x1bec85c48e3a092 0x23963d087a50f06 0x3cda482c3790781) (w 0x248637984e31eae 0x36fa08ac1150b69 0x17124dfc38f06d2 0x9cc5d24ac58b76)) (q (w 0x5a463b8f7c95ff 0x2cae5ca8168963b 0xd9409d82010222 0x2b4457983889683) (w 0x5a441488271722 0x239610888e49727 0xee25d8c1111725 0x4fc57f4c0f8eae))) (q (q (w 0x3256458882895ff 0x32a61ad83cf0979 0xe62655c13b18a9 0x1cfa65cc3cf049e) (w 0x125a39fcad315a2 0x263a24bc2cd05a2 0x3f224c7c36d01de 0x49c2e54d0990ea)) (q (w 0x64007801509aa 0x345637f84ed0a7a 0x1d642e580f706f9 0x20347028fc886fb) (w 0x4294814890310b6 0x9cc1b286d10486 0x35963a48c0a9a6b 0x36664138ad115e5)))) (q (q (q (w 0x444100907b1f91 0x378618483409b63 0x427270ad0bb02dd 0x2e547834e2b974a) (w 0x3a661b2840b0222 0x3acc80b878109d9 0xea43a28bde9d63 0x1d1e3a387491892)) (q (w 0x17125efc4b116cd 0x3d9c1c74c498e9e 0x1aac4d385ca9e6f 0x33ec73590608d57) (w 0x191c79644218842 0x2b4c6438a98934f 0x2e605c80e29eaf 0x340a7b3c34d00fa))) (q (q (w 0x12047a34d0399f6 0x3db62c8851c9ed7 0xb727c3c13b1639 0x1e0c642903917b6) (w 0x3cc25edc6f30e9a 0xd6c68d4c8588fe 0xb341ad90549e63 0xd6c1e490869f2b)) (q (w 0x10b41e783989f4b 0x3ac27d6c233046e 0x4ec3a34bdb97b6 0x3212758c2730e8f) (w 0x3cc0934c858e3e 0x3b9452e82d69f6b 0x405e2cd868085af 0x3f12223c4471fc1)))))) (q (q (q (q (q (w 0x34545f2503d8786 0x14f426a4be589da 0x1d3c86e80151a2b 0x2f942e28ca703be) (w 0x43a48424be589da 0x13bc6bf506188a6 0x209c3658ad315a2 0x4ec56a816d04d6)) (q (w 0x41de6048d80a0cf 0x239283cc06303c9 0x21c44c048e58866 0x41fe19884a6a0f7) (w 0x2ef2843c6e92051 0x119c09f8aef0722 0x2ef6856875e8723 0x39823aed0ad0eb9))) (q (q (w 0x116483f4e6183f6 0x10c42168e8aa0ff 0x1bcc7598b6b0e9a 0x19d42248c128de7) (w 0x3ace1a682dc9827 0x1154512904f0781 0x80477d50938892 0x426e14783b89df7)) (q (w 0x26d2624cc490f41 0x349c45e4e6d9cda 0x188284ec20f1b2a 0x26fc496462190d2) (w 0x2a92434c2430d26 0x1d46ae49bf80ea 0x331603a8cc49abb 0x2a9a852cdbf1f91)))) (q (q (q (w 0xcdc25450b79bca 0x3ce42e250b9881e 0x17640298feaa177 0x164c81340538bae) (w 0x11a43d74feb8b3e 0x4f609e8140a17b 0x3c120a0c0490fed 0x42c3ff4f058276)) (q (w 0x1f2481550d38226 0x276c3f18ca8a057 0x50c87d4ca9885a 0x2e9435985dca1ab) (w 0x16f471d46b395a2 0x435e00784d49c77 0x2f9a08bc111022d 0x1d7a86ec2330472))) (q (q (w 0xbec35550df938a 0x1aae85889ea85f7 0x31ca858c13b07d9 0x17428a4c738b76) (w 0x5241e050e18a3e 0xe4631f8390a1d3 0x38b2878cb590ebd 0x3f6443087fd027a)) (q (w 0x1674007413d8896 0x44c3fe4e2d8b22 0x4e427b85dca1ef 0x30962d98c24a1f3) (w 0x419252dc21d14b5 0x327a5edd0a117b6 0xa3c874447188e2 0x3eb67d689bc993f))))) (q (q (q (q (w 0x3fc614383c51fe1 0x41963ed87e31489 0x428619f87fb10d5 0x4ec5fc8f0b1d71) (w 0x27a25fcc62d0bde 0x323275cca0108aa 0x2e8c822492d925a 0x1eb25d1c3650676)) (q (w 0xb72646c77b08be 0x1e1c6ff86c5186e 0x34ec3df874d0f0a 0x43a623d87d70e1e) (w 0x310a87dc5030d91 0x19341505109881a 0x17cc72c8a9ea227 0x2b449b8ea4a22f))) (q (q (w 0x1b7c36c82431b92 0x445e88b8aa6a243 0x396c892ceff1171 0x1934893cfc10b72) (w 0x28ac538911714fe 0x6445c5117954e 0x2a7a894c015001e 0x2a9c88b8e590ec2)) (q (w 0x44ae2dc85e2a22f 0x44b65098ea51481 0x351a897cb9f0f55 0x449c5384d478e22) (w 0x368489451279456 0x7d422d9108a253 0x192c3229128a213 0x22e2893ca71224e)))) (q (q (q (w 0x2a7a894c147029e 0x44c653f8cbf1e46 0x44ce8938f2314fd 0x44d61058c931481) (w 0x90c5888bab1b91 0x3f0a5d5c6db0da2 0x311419e89610106 0x139c3b387db1546)) (q (w 0x27e45208bab1516 0x1b643b683cd0796 0x2a5427791350dbe 0xa7472244e78a06) (w 0xf2c22489f91482 0x9ac1de83c1079a 0x250c48486bf0d72 0xde47e086231bca))) (q (q (w 0x2a5427391291172 0x1b6c27785030a0a 0x449214ed1350dba 0x16e414e8cdb1ae2) (w 0x44c45099133153e 0x29c488b912714fe 0x1064601429d9456 0x1b7610084e78c36)) (q (w 0x14ac2ce87211f25 0x9b45464961859a 0x2eae3f38a84951b 0x2526e4c6490d05) (w 0x1a41484f938a9e 0x39aa88bc6c70d8a 0x348c6778157083a 0x81c0fa894a82af)))))))) (q (q (q (q (q (q (q (w 0x26640f98956883b 0x1a41e0494b883a 0x44963228b1e9a47 0x10c43d251278fca) (w 0x1fc0a951298df6 0x2e6c1dc83790582 0x12ac25a8cfb04fe 0xd8c5ca51318f42)) (q (w 0xa3409483b902ca 0x1a4489148e391c6 0x2c7c3028b959dca 0x27c4088807711c6) (w 0x2e04505897d12b6 0x864898822103d2 0x12ac21883fb224e 0x1e043f287a119f6))) (q (q (w 0x24c2dd8b948863 0x1f943c08b810862 0x238e32390148863 0x27745cacf13138d) (w 0x10c68938ead0862 0x1e0421884b10f41 0x1e0479d8d330fca 0x401c1a444318fca)) (q (w 0x3c4c75689dc8693 0x32a47ca8d02a00f 0x1a8c6244f958fca 0x1f946ef842d0f4a) (w 0x377e2bb8dfc8d47 0xb5c761cec30b1e 0x1a8c5f2852b0fca 0x3c4c75684310fca)))) (q (q (q (w 0x42ac3688c9485af 0x2a640888f9513fa 0xe8c3f280930692 0xb5c547821f1312) (w 0x34cc0f4866b0932 0xd267568f13200e 0x40f421689db16f5 0x1f9416b83490786)) (q (w 0x1a8c7e242d7a00e 0x2d0c14a43498786 0x51c80183bd059a 0x1a8e1bc80110b82) (w 0x4a41358bef1a05 0x20a442a81650552 0x1b5408881fd1162 0xbe453a897d03fb))) (q (q (w 0x29b418c8ead00ee 0x1a8c50589f112b6 0x25b41a482d70fca 0x16e47a9911e8d47) (w 0xc6403b81fc93b7 0x256c5368a7512fa 0xbe44ed8a0b13e2 0x1f944b686a31d5a)) (q (w 0x14f20fec34905ae 0x10cc10f8b8917ae 0x5c4e38ee313b6 0x336c268421f8fca) (w 0x3d4c6d08d711c46 0xbe621885b91dc6 0x256c3d080771c81 0x215411084b1095a))))) (q (q (q (q (w 0x3cc71488b117ae 0x1f942e38b47020e 0x29d436a8a0b0862 0xf2e2de8a6d0796) (w 0x31243a784e5223d 0xf2c0f78bdf0f42 0xbe450589f10632 0xd2410f81fd0fca)) (q (w 0x3d020fec43105ae 0x2f94325912b1f82 0x297217cc5b91ea6 0xbea1e5c7e51d86) (w 0x1e743d2874d0e9e 0xf2c2768e290dfe 0xd2410f81fd05f2 0x7f616b84310fca))) (q (q (w 0xbe60fe87e517b5 0xb5c0fe89c71f29 0x413465442f985f2 0x2e2400c42fb8f1a) (w 0x3f041dd864b0956 0x2e1c4ed8379028e 0x3b8c17d821f16c6 0xb5c21887e505f2)) (q (w 0x33ea0fec1fd0792 0x87e1e484ab1736 0x135216bc64b0c05 0xb5c72d8fc11bfa) (w 0xbe6325858f09fa 0x3fe21a4c0771fdd 0x6400784d11c46 0x1b5453643cb802a)))) (q (q (q (w 0x3d8a218c9f114ea 0x240a844ab8c96 0x1c6c28486c4895b 0x53c0a384d08c07) (w 0x1e7620c8a1e8d47 0x22c60b6802102d1 0x1d1e13c84f70e8d 0x12434d8f611aad)) (q (w 0x5b4003869b808a 0x4184413898f1162 0x17bc09d862f0e7e 0x5b4069867892db) (w 0x4ec7d3882711da 0x5040b649db8bde 0x20c46ba83ab1162 0x14a454088f71116))) (q (q (w 0x218443389db0c56 0x129c2088401066a 0x4ec2f78ef30946 0x2a040248fba8283) (w 0xeac31588b102da 0x3e9c4158b3d1aea 0x226444e88a115a6 0x4ec2f78ef30282)) (q (w 0x3bd46d588608283 0x16ac1ac80e893b7 0x76c2bf80c6943f 0x76e3ab8178818f) (w 0x36da5b1c6110a51 0x51c0824b89866a 0x22625cdc5c106f2 0x102c0264bdb9c7a)))))) (q (q (q (q (q (w 0x2fbe206804c97bf 0x21e264ac0f302a5 0x15447b24ca9840e 0xd9422345518a56) (w 0x8d411c86c8888f 0x38f64e385031a67 0x390632e86572041 0x187a72dcf131415)) (q (w 0x2024321461f8a9a 0x15a45b846438e0e 0x3ab65968bd29013 0x39b2761c7ed16cd) (w 0xe727a0c9b5085a 0x8cc00982370036 0x237c70b89909ec3 0x8dc00b845508b6))) (q (q (w 0x112411a8013001a 0x26d400d839e9c2f 0x23ec63385b48037 0x21ea633c2491722) (w 0x3d8e1b2887521d6 0x39b41ce81230885 0xb641198237059e 0x104c00d42cf936a)) (q (w 0x4c11b83fb081a 0x81c1f8401b8466 0xd94206829e846f 0x39b63258d3c87e3) (w 0x2e827b2c6451a79 0x7d45d041f983f2 0x1e1c63186c49743 0x3cb4387874d0f0a)))) (q (q (q (w 0x1d042ed4c638faa 0xb3423f84429f2b 0x1f2c58f444387d6 0x3eee3f690988f97) (w 0x3b4a7e0c13318a9 0x10f42e387270ea6 0x34dc0328d069f8b 0x1fd2683c3710786)) (q (w 0x1f547bc4fef8216 0x1a34733866c9ef3 0x401e03e88ae8cdb 0x405644d8adb0f35) (w 0x2e4456d8c4b0d25 0x83610688789897 0x21e65c88adb1f99 0x3f3634686d11a1d))) (q (q (w 0x40f6085824317e5 0x3ea2826c61d16e1 0x286a7d4c9e521aa 0xab284ccaad196a) (w 0x14246a34c8f991e 0x3aa612e8ea89a8f 0x1404855c06d0a39 0x2a7444989af0b22)) (q (w 0xfc46d8fc509ba 0x17342de85bb09b2 0x2a4c500823b0b8e 0xe5c1e38a331d52) (w 0x42643b68a1b0ece 0x1a345324893955a 0x3d345434a6584e6 0x224e55688931d53))))) (q (q (q (q (w 0x1734285803f04cd 0x99c27190ba9f8b 0x29227e2cfc50076 0xfc5e850999d56) (w 0x42ee1bf8fc497a3 0x4ec6028c7702d9 0x435632c8f1e98ef 0x29441b2840d0d81)) (q (w 0x3e543c846c19466 0x21d44068ad11276 0x426684c8aaca1d7 0x3bea578c20b15e1) (w 0x35545194efb8bde 0x4f45d18812a23f 0x5a44588cb70216 0x447c1b2813b18ee))) (q (q (w 0x2b4c14c8a67154e 0x21425d1c40d15a2 0xea44588cb70216 0xd9409d8c7702d2) (w 0x299c53c8ba3223e 0x10345688ad30532 0x5140a588da9747 0x449e2dc8b432247)) (q (w 0x16e401f803b0b91 0x2ecc62e86788077 0xbfc40185e70c46 0x9a48919127059a) (w 0x8ec5d185b90076 0xc2c1978a9306fe 0x200c32c8d928b93 0x9a4891912712c2)))) (q (q (q (w 0x29e42dc803b1d12 0x33a425485c90bde 0x2cf444d8c71081a 0x21d443e8b91105e) (w 0x3aa43b38af106fe 0x2ab444990bb2132 0x30142068c6e8b93 0x1d9c11d85c9223e)) (q (w 0x2ab444990bb2132 0x20546c780788b93 0x32dc42887f5027a 0x5a40b688b10216) (w 0x20bc44d80798752 0x21f45c88ad315a2 0xbbc2288c0510ea 0x4a48918a790bde))) (q (q (w 0x1fd61b28a67154e 0xd942f7813b00f1 0x20bc43a8ad115a6 0x128c254830b10fa) (w 0x2a9c6028b911136 0x13b42e2407994ce 0x16e4401865f0cb2 0x8ec3fa807914f2)) (q (w 0x3aa43b38af10532 0x94c7d48a332132 0x224c85d85c904b2 0x14040354079955a) (w 0x1bfc6c9806b8182 0x1db43d182af056e 0x236c772874f0b76 0x146a37fc259194e))))))) (q (q (q (q (q (q (w 0x1bfc46d805900ce 0x2abc4c684e3194e 0x1e41fd840d0816 0x2ab484c85c904b2) (w 0x1b0203cc8932176 0x26b40fa823b1aaa 0x44145578b6f1492 0x224c03c90bb155a)) (q (w 0x400c1bb82dc80f3 0x1726657838e84b3 0x1d7a1aac14706a9 0x142466a46c19866) (w 0x1e40ec86c08a13 0x2d0c7cf875e8d83 0x1bfe03c81d90b72 0x1b3c3fac68d1821))) (q (q (w 0x2b4c4278e1b04fa 0x118c43a82df10c2 0x2da41b2826908ba 0x9f611d837f177e) (w 0x1d942f98b5b150d 0xb04395851c902b 0x286c1cb88151f3e 0x19c032805904fa)) (q (w 0x28cc4d688db0086 0x4a4351912301e6 0xfc5c181070dfe 0x1e455389e509b2) (w 0x1b0414c81d91526 0x43ec0798ea084fb 0xc402c82b111b6 0x3e7c5d385030a36)))) (q (q (q (w 0x764360827d0ebe 0x3c4c53c427d80f2 0x3cc07d81b48d83 0x44420c838e8dff) (w 0x9f436080788e57 0x9f62de8e0c80f3 0x21b409c9037067d 0xc2c43288070ffa)) (q (w 0x163240ac4a90946 0x213e33d86750ac6 0x10fe0db843f037d 0x214620982030951) (w 0x3c7a3fac2430fe9 0x196427648938c8a 0x2bc62818ff892c3 0x1db45adc5f31559))) (q (q (w 0x2f9c3a985c496d3 0xf5a5b7c4e300f2 0xe8c1ed8ba39d56 0x2ece14c837f16d2) (w 0x145438284ef1621 0x25a419785ab0e6e 0x32a425484d90dd2 0x2b444d89df2052)) (q (w 0x21d443d8b911752 0x2f9e368840d0486 0xd52619c94d071d 0x2d0c4b487271d1e) (w 0x2a746548503033a 0x30cc5c88be71136 0x2abc524840d0416 0x2ab46598c930ece))))) (q (q (q (q (w 0x17bc53c85b90be6 0x28cc5b78a930486 0x38b46fe4bb39766 0x179c2f191230cb2) (w 0x1d643b88bc897cf 0x2e0c08d80f7131a 0x140c3488eff11b6 0x114c4d68da917ce)) (q (w 0xd94105894d186a 0x2abc5198a49081a 0x2ab46598d5507aa 0x2da45d98a010be6) (w 0x17bc53c85b916de 0x2d6e1e98b5a9767 0x286c5ad802b1401 0x2da45b785ef1766))) (q (q (w 0xb8c170838e96b7 0x7fc0888c3496d3 0x104c22a8b6f86ca 0x2f9e3ea8dda9767) (w 0x1782619c6fd2105 0x3b2459345e18c5a 0x388c27e800e98bb 0x2964600883e98df)) (q (w 0x30064428dd694b3 0x32265bccb31431 0x40544284cd58656 0x383622d80569baf) (w 0xcf40fc4e238826 0x3b2672c8a1a83f3 0xdb467c85b31e85 0x3e9c4768b5e9e87)))) (q (q (q (w 0x31fc44c4b5f8bde 0x3e9e00481269f3f 0xf8e445890907c5 0x592739c21b1ce5) (w 0x14347764fa99062 0x2a361b58a8c9ff3 0x285a841ce59142d 0x426650b87e90ece)) (q (w 0x1eac4a383e31285 0x42ee1fd85e087c7 0x31a4217871316c9 0x12e625c8abca20b) (w 0x844677834b18d1 0x4ec25c4c17982e 0x167475a44b98c5a 0xd2c67d80a099df))) (q (q (w 0x12962528abc8143 0x2bc46e984dd2041 0x411a75ac5b90a12 0x1d6275aceb503b2) (w 0x3dc2f290478c0e 0x2ad433d511f81e6 0x3c8c75a8a0c956b 0x17ae0a685ea9d6b)) (q (w 0x17322c0c58119a9 0x1f5c7964cd58a26 0x2e3631a8b8c9e5b 0x1eaa0a0c20b0281) (w 0x2acc5b8512788aa 0x44ce39687a2a263 0x285c89aceb50ebd 0x196432f9020a26f)))))) (q (q (q (q (w 0x285c75a8e5aa043 0x28275ac78d196e 0x14ac7bf40a18fc6 0x285c75a875e9eff) (w 0x3ef275ac78d196e 0x1f5c3904fbd86be 0x179a89cc7370e7a 0x51c1de513b8a1a)) (q (w 0x1f8c681513d86f2 0x17d46e380b29a07 0x5fc45885270bfe 0x207441c88b30ffa) (w 0x104c2088de910ca 0x24446ba81cf0396 0x222c42484a3094e 0x2bb44a38899104e))) (q (q (w 0x28140fa883f18fe 0x281c23391352132 0x3ad450c85cf1426 0x4a46b88a030086) (w 0x188c5cb814b132a 0x3902059c5b91a7a 0x34f40598a1b168e 0x48447a40b38b72)) (q (w 0x249c4b985c70a4f 0x3684810899508b6 0x28143b985b90166 0x1f9c506875b2132) (w 0x3ed2059ccb70ece 0x200c5c185271dfe 0x2ce2dc80b31ea2 0x3d4440180f309a5)))) (q (q (w 0x6346b54527a256 0x2ce0599136831b 0x40245b8841108d5 0x1dcc3d68e87062e) (w 0x3e9a2fac871112a 0xf430745ff8022 0x1f5c6f5403d8b8a 0x12a422b86d6912b)) (w 0x115e105844d054e 0x2fda36bc7c91d29 0x1dfc3e08e9b0652 0x1167)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,51177427936563469212387987540404125700),(3,19949194611137382822494212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,89618586804285),(19,10773132750418941878293),(21,1026920227353051177),(22,7674638256168252850309),(26,846764701413228677),(27,125355601207437),(29,14429757573),(30,619037123106298518987569537158),(38,4685909879624235917343),(39,1013406683718885509),(41,56826647007791321735491507969835253836),(43,38388006873149807692054560),(53,7637699731475139723399),(60,17047003262),(69,1491011),(73,139103724535895),(78,1121523314164293729),(80,1139536612759576738),(83,108313439240333),(85,389300641935207681905832873525591345864708),(86,3481957),(87,389300641935232441916208542080267184160785),(88,9445872502352050094242),(89,118209580621876),(90,9961593115210722435078),(92,62870636662084321626095751),(93,4422080338314117699579800034803847),(98,113260906021007),(99,1004407731942195343),(118,84628054342292522089381894),(128,77078319199902630703136940),(129,761198506106298407),(134,117660965437526),(138,11363649242107862032389),(139,6491133728864293958913399215005725),(150,13959757895),(155,1787965339640979460),(158,28317776302992558027903688022702974432708674076676),(160,2535563673064448460008581669249041),(170,117659959279767),(171,633893309312739997939427180703),(188,14094540948),(196,8080475631340185878675),(198,7932942222692631871635),(201,1441221704109490207),(202,1441187618913443871),(204,232751467765222564116929134614),(206,1121527164602867895),(208,11806335077677747380245),(209,708130115659372115451963482134),(211,1148524020670759074),(216,1441187619047702557),(221,127008962322565),(232,7261830578286269596025549368918039),(236,1876183),(237,13758783636),(239,15369216133),(247,15101075613),(252,38388006850631808145678353),(254,139103321989303),(262,11806353092076122742801),(271,626455997522892336470261244054),(276,1121500773102297223),(277,140204712976574),(278,17114603727),(279,1148524020469325969),(280,8301958157414907936913),(283,10330573033781437038609),(286,11363433064927097757716),(293,13134550210374361653293),(294,12617996334815991488534),(299,9408708773487171616928),(300,58337460022479383659036822),(303,125909249466501),(304,810742502202318980),(305,1026919682631073957),(306,1026915284316102788),(307,1026919682362613892),(308,1026919682631049348),(311,17614360255194815450199064448174727207),(312,1859732),(314,10920940922624901677063),(317,59243416400319521383055493),(318,13154820243),(328,819750800968704134),(329,1035946123473518759),(330,1035923583082487942),(331,1035927981531652230),(333,3246919725036272254993),(334,7181353014),(335,19647332235249081641074710),(336,15503966423),(339,1441205211435089968),(341,257518126310462718574569111560),(357,1806001728584532012),(359,1135012671562997812),(361,118211594215559),(363,123709488251087),(365,240188780772721979183956623392),(366,102266259734690),(372,968383333439651989),(375,26296534932603932728795168),(377,126034501461787381667758092),(380,1013428127551381666),(381,1139516820879220905),(394,1035923583082487951),(396,8412679160296561352741),(398,8376949633909195156103540165115908),(416,32038895664264827462058000),(420,10330573020586626433041),(426,9371914363979785339006),(432,1711437685778645052),(439,163425616602537183589726994436),(446,75566202600099326507532468),(456,572005537026596895),(457,21104030009139818081447655068085469228),(466,1396149423549374502),(470,9408979015303337099423),(485,8302016736099391078562),(492,12618144956902229598275),(497,314473646274736963220564008998),(498,262462330902642123870004674578),(500,126035017979635242799349786),(502,11437553318590417379350),(504,37781330218940160975044630),(506,11806208975237504303121),(507,1153061707239088283),(515,1711436584052023325),(526,86871082803233),(527,140204712665245),(528,633901773380005391369460228258),(531,103367843486944714203783238),(536,9150611998933997396054),(541,10330573045876065042439),(542,15503851668),(543,623979814880775734392358338700),(544,1135012671898681500),(545,9408974489714014150812),(546,1135011022027219100),(547,3210012724991399206932),(550,11806479192865621934111),(555,435582200996410978102041023924234304749599),(566,118479379190005248588890142),(567,311992928758686608703401328670),(568,9224241334949502181530),(569,869299742987010207),(579,1153045214363517087),(584,1144019871287656606),(585,76773873924016205959708820),(586,140204444491960),(587,1144019320927789214),(592,115464222261428487545389103),(594,314474552378630200908149293088),(597,9445746393866841620625),(598,819742003734659205),(604,38388006895680451890364471),(607,71637267356225689452093606),(611,80273342496835),(612,127008023093384),(614,314466089676631050460145819670),(615,62871706577752443885592712),(616,887298196832829572),(617,896305396087570564),(618,950348591616016516),(619,124804368744580),(621,178125984538628),(627,309521885637935051961304088605),(630,125908712800453),(634,1144036915261579422),(636,140754200043701),(637,1000352270494106844473351020576),(644,1040455223410835663),(645,1876116),(647,1035945575865442438),(659,999917325649092740),(660,15053020595190753755202),(662,923326993851793540),(664,38388006882169653008277559),(665,932334193106534532),(667,15237433991633413005350),(668,986377388634980484),(669,12618144956902162350135),(670,119860593524899),(676,7261835529744121302002566739337220),(680,76775497444672370961154222),(681,140754468610253),(696,1035945575193837702),(698,1076480171736342663),(704,131402243891334),(730,11363649242107861958661),(731,15053034108739421585474),(740,1387224137977995300),(752,314474552489432276835808804896),(757,8191322758108935544991),(758,66527433597015),(762,4259615217133082459089990270190542307224633374),(766,15237452008780970213426),(767,98966516703367),(768,8080520668986331078804),(769,1148544913740849359),(773,122060489285767),(783,269902968640626434001976442908),(784,307041169708493860410606764060),(788,9445602264933595340945),(792,14093884496543895789647),(793,9334921799390081573009),(801,172881887584468717800025651669693069017118),(822,886461786031288140784654999584),(824,77078282130749907755303060),(831,9335178524913900683425),(835,633900261816902501809832304760),(840,15436906723),(841,11363649245956354228265),(843,107599010100150317097787460),(845,28412966787176825496870919),(848,1148548762098712766),(849,7932987261437885997188),(853,8301791526421677801502),(854,15369609380),(857,1022570210552941657016003649558),(864,139652339056761),(865,963857187447693335),(875,17114833101),(878,37783433305411993647620125),(880,13208422760010325221414),(881,5172583969358076896419974768468118),(882,440756830163169145189180882972),(883,2576123542324171682469133957726216),(887,269902968788186869195566759980),(888,1837536825003573292),(889,1153060608197271720),(892,16980385997),(895,6936696433976968110220),(896,1139537711398051893),(897,1135037413527748780),(901,33551602663459632861003820),(902,1648386740299874350),(908,140751381332143),(912,1144045712428351662),(917,1387177408263913501),(921,1022608294668062850242853929047),(927,124825169939925362268364831),(931,3837386686477556441095),(933,7563957791726800871560),(942,8412724196295184220248),(948,12618144953603694714902),(949,76470978287233507569860753),(951,67132261031769992436841700808414363654),(958,1396151622304178207),(965,1144052860663316666),(971,38388006895680449608409117),(974,1387177408398270493),(985,9482775003198496850098),(986,1157563659545469103),(987,1157563659545428159),(997,140204712927454),(998,436899747228958751),(1000,17114800353),(1001,1148556458747240655),(1006,3210026235790281318431),(1007,56826565865771693236519065709631840260),(1013,100066162040855),(1016,11437553313092724973609),(1017,1396185707164516383),(1018,257522661737762750684671057940),(1019,1787965337157812228),(1020,1860020734655873062),(1021,1751958533056086060),(1022,1823994134176776196),(1023,1842008532686258180),(1024,7748447747163028619411),(1025,14899929238),(1026,124258908332187),(1027,1769972931565568044),(1028,2150170653798176453410861072367660),(1029,3514653),(1030,3547445),(1031,9371909852130196578344),(1032,9408839382824302059682),(1033,19948751844240868136501252),(1034,239478005721007714291532738462482783696481508820926468),(1035,2150079032935904588249800676261892),(1037,3318029),(1038,3318031),(1039,3350799),(1040,3481873),(1041,3547409),(1042,106390158035981287140098077),(1045,3449113),(1047,3514649),(1048,3547417),(1049,3219739),(1052,3318043),(1053,3350811),(1054,3416349),(1055,14093884498192558989367),(1056,1148548761762881695),(1057,3547421),(1058,3383583),(1059,3514655),(1060,3547423),(1063,871611341004838072228642029584),(1064,11806479192864883712017),(1067,886468435123296014099766763527),(1068,3481897),(1069,3547433),(1070,1148544912331382946),(1071,1040455773166313607),(1072,1783483730447679532),(1073,14499618272979467206722),(1074,1819512527466643500),(1075,1842030525603495980),(1076,8458527407222744255625150104674310),(1079,11252991316006586122306),(1080,14942340130748496445506),(1081,124826092304153396034289690),(1083,137454121574547),(1084,15385147558008749203492),(1087,1148541614937079953),(1088,240188780625143531241661005846),(1090,3137847),(1093,3547447),(1094,126035128804232467466305562),(1095,15385134050510213890067),(1097,123709756727446),(1098,1148544913472233662),(1099,9445602261084834906272),(1105,3547457),(1106,3252549),(1107,3252551),(1108,89767428043307229095829545),(1110,5192923314230155959457504298238102),(1111,62870046294216368882516103),(1112,1261056276323024901),(1113,1153061709319749794),(1115,1153060606787821713),(1116,80273342496875),(1117,14610298737421724516418),(1118,756685010740740136),(1119,1026900988382969956),(1120,864771401797632064),(1121,1032535083889495139595179073572),(1124,869298644079460514),(1126,1134987379439861884),(1127,100615985537171),(1129,3449175),(1131,3514711),(1133,1143994578694602878),(1134,963850593599782998),(1135,819735405523927094),(1136,1035908187637710950),(1137,77380661420837475651690679),(1138,9445872482558760181917),(1139,124830113842983000997552183),(1140,623979815286658158755778363540),(1141,1008886589873487968),(1144,1148539963723579554),(1145,19647332212727234408218646),(1149,3416421),(1150,3449189),(1151,16711950520),(1154,855784545655636115),(1156,3449191),(1157,3481959),(1158,11474446839726003904543),(1160,11806488233050628382752),(1161,9408879922918536241297),(1163,657604719426961424),(1166,11806353092076257009681),(1167,227056332455986),(1168,16980418708),(1169,314466089676631058707153936406),(1170,28413003779759008192315412),(1171,4612235510912603635741),(1172,15369781453),(1173,10872848518),(1174,2109620683221846651329439890481184),(1176,15385147558008749203476),(1177,1134992872366907445),(1180,74961592138865116760277112),(1182,3137893),(1183,963862685744308264),(1188,702640711069343772),(1189,105563720646689),(1190,1761301),(1191,6789194547778630516869),(1193,15790975927630359339028),(1196,68915560935102388437680265),(1199,140204444541154),(1200,8449613206687204286623),(1201,981897982155816976),(1206,1967609153070722035388248402157596),(1207,1117012568181407864),(1212,855786745887121574),(1213,11437373174605322534943),(1216,14905446628855839596585),(1218,140754199961781),(1219,314465182133594508309072961556),(1223,3468280650071825096723),(1230,711649014467035166),(1235,9445881521098727366875),(1239,31133566403654604560826376),(1241,114861087508177387602190381),(1243,13208364209366676987945),(1245,1400689311288639550),(1247,15089828501748629823497),(1248,1040455773166420136),(1249,96725429056282854917668884),(1250,1035953269896061033),(1252,1116968032187777040),(1254,9150242661430939549736),(1255,1035953269560516713),(1256,118210788761747),(1258,7564052382712339865754),(1259,1148541615004549255),(1260,140754603188397),(1261,8032775134194596109512938606673952),(1263,13134545706772720951337),(1265,1823994134915096582),(1271,140754602811568),(1277,1387177408666705956),(1284,140754468380829),(1290,2150098845719447346883892655210500),(1295,779210706197250184),(1296,140754467790909),(1302,89464348029149190027550728),(1307,77075810226508334890238102),(1313,14942159959821339664390),(1318,16845930644),(1320,1144014365272825887),(1322,100617462030469),(1324,445705566935737865860366737463),(1325,123709957578897),(1326,140752589668559),(1328,1116972980930379896),(1330,267426484357436292723076571172),(1332,84628312655266244783669256),(1337,945889557857643573877366472783),(1344,106390084249003342296252433),(1350,2150098842696874520912291057254404),(1355,140202833338513),(1360,1148548761964495038),(1362,1842020080779714564),(1364,855784546662424726),(1368,11806208974138932191261),(1369,103366958043227526810714191),(1370,29319845722925069865500692),(1371,828761848849604741),(1372,855785096552554646),(1373,6936804533563372576901),(1374,1720444885033271358),(1375,14093884498192558907423),(1376,6383316631413488566420),(1377,6789226077373397647508),(1378,1794244),(1379,1212563),(1380,28413003779752411122548756),(1381,28413003779752411122548744),(1382,1540284404713701407),(1383,140202162667727),(1384,3383639),(1385,3383607),(1386,26598655675505854201905160),(1387,26598655675514100539113492),(1388,14093884498192760234015),(1389,3416445),(1390,14056855885013754445856),(1391,309521885785522518650746675232),(1392,1013428127618293917),(1393,131401304367238),(1394,130857387319462),(1395,1148554809681100897),(1396,65892360838755939798630540),(1397,1387141674538803220),(1398,13023973324872827199510),(1399,12655038443398636167190),(1400,127008694264004),(1401,12617996333166656643094),(1402,1121527164602957950),(1403,2056340),(1404,19647258416744840498020384),(1405,1396149973036736534),(1406,11437373172956055117855),(1407,1022569605757963434224976732191),(1408,3383679),(1409,56826191963905616159858828),(1410,123709488226454),(1411,14094073989),(1412,14094344325),(1413,16845807749),(1414,1387141674136125469),(1415,1387154319325175837),(1416,13208364209916567396422),(1417,2892061),(1418,140204712665276),(1419,9150310206077084893214),(1420,1715907196182986784),(1421,1157494381789249600),(1422,26598581888537805700907028),(1423,17181712606),(1424,38387195256937462955900969),(1425,140204712665269),(1426,13023824702788266934294),(1427,314473646274705433077383626784),(1428,77380661335267430309839007),(1429,26598581879528957178724372),(1430,3121461),(1431,62870636590030026458628232),(1432,9445881521097653362847),(1433,1117019159478968419),(1434,2548021),(1435,9408668240540568117398),(1436,101167352012950),(1437,240188780772721991280061104160),(1438,3514721),(1439,240188176162202190482673893408),(1440,29319698144457886989197341),(1441,127008023134358),(1442,945889557857576023181557948438),(1443,1720525),(1444,9445881514501657575622),(1445,9408668240540769443990),(1446,122060220391559),(1447,9150553421901131186296),(1448,14093884496543291547703),(1449,123709957972128),(1450,2810177),(1451,140204712927420),(1452,8486529217774857560160),(1453,139646433239129),(1454,2629943),(1455,29319919527919613517422623),(1456,1679508),(1457,1010196854899879905402200621122),(1458,9445868003702573760684),(1459,17181712544),(1460,1387137825576951828),(1461,140754468774076),(1462,1153060608666992819),(1463,2398355985748178935837),(1464,262470492037476332793191841836),(1465,1139548711078707320),(1466,846777897163399315),(1467,103366442524819),(1468,14430011540),(1469,9445602264933595545769),(1470,968383332164452484),(1471,631407152995754114171500994708),(1472,1153060609606557877),(1473,1761428),(1474,1126026365982359730),(1475,77380587377132908953485472),(1476,2150158271677774314969489882882095),(1477,2150190453584585897409895756611588),(1478,314474552489432272435614580767),(1479,13758939272),(1480,3416373),(1481,232759326963686727465188900884),(1482,14362632313),(1484,13758603411),(1485,968374535534575763),(1486,1148522920622260386),(1487,3137857),(1488,4686035992508765700127),(1489,1121498024256110760),(1490,124825059259460919339827222),(1491,15503909014),(1492,3383655),(1493,1157563659410440288),(1494,1720444883154198590),(1495,15369633990),(1496,232759326963686727465188958230),(1497,4686035980413466746909),(1498,1071980420332527792),(1499,1153052360450875589),(1500,1126021967331434643),(1501,869294245496037512),(1502,1026943871618064480),(1503,2287643992258964013076),(1504,703187724824897537175839735820),(1505,101166009729078),(1506,869295894495019144),(1507,4685968444013389815863),(1508,4612235510911798231069),(1509,3121509),(1510,1391681012522254396),(1511,37783433282875301464145940),(1512,1351813),(1513,14020097521897922011165),(1514,8523188488507969568903),(1515,140752589545632),(1516,140752589160593),(1517,1445725307562344510),(1518,38386863053417298511839264),(1519,4685909879623765975069),(1520,2629929),(1521,5152286701149998147341654684778638),(1522,9445872502353727963316),(1523,1148544913673683120),(1524,1017933926738911410),(1525,13758922888),(1526,1679496),(1527,4686035998006323879967),(1528,274854729019115366590001463342),(1529,26599578003701240913100819),(1530,3137879),(1532,4685936918815998222391),(1533,1441220604597764125),(1534,1121496924677243028),(1535,1139514621721690274),(1536,14130777965446639697951),(1537,309521885637935054162676383776),(1538,1387141674270367780),(1539,1540279456911376403),(1540,140754468380845),(1541,103367843486943064869191750),(1542,9224371956382669463709),(1543,950363987329343654),(1544,257522057164172478927826354196),(1545,472931482903230484319969148960),(1546,1720506457818873918),(1547,9445602261633315627165),(1548,1126024165750956215),(1549,1144019871287582878),(1550,2810167),(1551,114362363814021),(1552,1720513054888411198),(1553,77077323039681759478710324),(1554,1540282755513507859),(1555,255035295425001063863829135382),(1556,1711437685778513980),(1557,1387199398496583700),(1558,309517654397557393561750044704),(1559,8301904129064732737693),(1560,240188780772721979184090939424),(1561,140751247114413),(1562,19647332235247982129446932),(1563,9445804942310728138925),(1564,140753461969069),(1565,12654903335411828588576),(1566,9445868003702574022860),(1567,833265998501306502),(1568,1148555905367113890),(1569,37783433354935644885319712),(1570,37783433354935644281241632),(1571,38388006895667805359087654),(1572,140754468503740),(1573,126035128835757662777286697),(1574,8191196642473344655502),(1575,846763051944345621),(1576,851279847053607069),(1577,77077212197062438848536726),(1578,10330613578822467108881),(1579,127008023117960),(1580,130855843242033),(1581,14093884496542821785631),(1582,2576138395792324455421943671422998),(1583,846777897163571333),(1584,846777897297813668),(1585,9408879932815751585954),(1586,940942028867007175288410374204),(1587,126034501659974902866935813),(1588,869298643609600157),(1589,1148544913673478303),(1590,8412562077158187901096),(1591,981902929958592674),(1592,141303955308668),(1593,140202430685341),(1594,1261083218116083732),(1595,217903743264660562530921611272),(1596,1391660665516752904),(1597,10957834409676634619940),(1598,828761849185280148),(1599,15237582613718174720022),(1600,1121499673590669476),(1601,1121500773102297238),(1602,9445881507353221144751),(1603,11437445230550092947487),(1604,105563586043937),(1605,1720444882952634419),(1606,1720444882952609847),(1607,257518126310462717475057483784),(1608,12987070831177568550941),(1609,16711688375),(1610,963857191810539654),(1611,1148548761561579679),(1612,10330573028283878998023),(1613,140753461944496),(1614,2629913),(1615,8523251546600273862791),(1616,1396151622304055327),(1617,117658684211351),(1618,1153061709319880894),(1619,1286291),(1620,1441187618913329169),(1621,84628386437738941538181137),(1622,945824577910268267328631742508),(1623,1720341),(1624,62870636662092569238446216),(1625,2072825),(1626,16711590057),(1627,136901278269492),(1628,7121289988699581685929),(1629,1013418780964036744),(1630,26598766378493792154206216),(1631,16711606453),(1632,38388006873149807557795872),(1633,9408965508355497320607),(1634,10330573027184367370245),(1635,3166850113202627106908418604445470220431294481),(1636,127008962560166),(1637,846764701547470995),(1638,7674624745369370738828),(1639,117658348609669),(1640,631419243840446821342454792354),(1641,1607853794636169276),(1642,14026965129),(1643,123709756727494),(1644,945865335302799494),(1645,118210789040275),(1646,9150553435095270719608),(1647,13208332683068297371689),(1648,9150409306713055330424),(1649,126035128867289459990429732),(1650,896317493198864519),(1651,314470321470415540720478142508),(1652,11806479210458210877493),(1653,1071983720276615343),(1654,11806488200064943783967),(1655,140752857964720),(1656,140752589529248),(1657,77378373745326614956466321),(1658,11474771087354705494054),(1659,1153045213557817503),(1660,1396163716931960851),(1661,1139516821281816738),(1662,71937838568131166416920721),(1663,9334921797192467628192),(1664,8523251547150365376687),(1665,139101174349986),(1666,75564874335441879613825181),(1667,1148524020133961863),(1668,15200572009439448866836),(1669,846777897163235461),(1670,6936818032816711508116),(1671,7261974179330826700152283356323872),(1672,1148557008704118946),(1673,127008760733831),(1674,65894242622850078675615876),(1675,77380661366797577248817318),(1676,140752589430943),(1677,140753462108336),(1678,1067447680156934276),(1679,66527232188457),(1680,8523224525002509566087),(1681,7342659925882862485639),(1682,4503148070054836992469201363058833),(1683,7674638256169192398983),(1684,8449437547608159715461),(1685,828762948898250902),(1686,9408965504507206557855),(1687,77075810226509984157679766),(1688,6936718953624775065733),(1689,15503769763),(1690,3984960646211910934569),(1691,1148524020133961878),(1692,8781650092015765151889),(1693,1148544911525945506),(1694,122060220809351),(1695,950360688592978068),(1696,1153045214564819104),(1697,9445881505701604638879),(1698,1153061708312854707),(1699,127008962699471),(1700,1720444885033402430),(1701,127008693616775),(1702,14093884498192089227295),(1703,9445881505702812680354),(1704,633902377326320781931528315037),(1705,14093884498192089202719),(1706,16711606441),(1707,11437373174605322436639),(1708,77380587534761645697310888),(1709,138003139313814),(1710,10330573020586693599237),(1711,63477573954780866815444479026143748118),(1712,106389051208818866430148639),(1713,77075699505508196780597405),(1714,103367843486943064869093427),(1715,63477777053699592164183603969190912032),(1716,1139531116677685405),(1718,4686022490505305563183),(1719,126034501659974902867107860),(1720,118211594346631),(1721,7932969247590541836447),(1722,170428463505427),(1723,136354073288824),(1724,4685909891719199383600),(1725,869298094457921700),(1726,77078171589914098054824056),(1727,846844681869239050419571187734),(1728,9445872475962495828130),(1729,14094344349),(1730,108202698242201285109932073),(1731,108202698242202934377373737),(1732,11806353092076257116189),(1733,9150589481488032718968),(1734,1117010917370093688),(1735,1441187618913361937),(1736,981897982156210240),(1737,1144034165945630846),(1738,7674638256169058181253),(1739,9408708775685859311775),(1740,10367493556174091345942),(1741,869299193969549462),(1742,1720444882952609823),(1743,1396149973036736543),(1744,1761485),(1745,309514328670817699280869122077),(1746,115758115495227372037423126),(1747,208915598762076),(1748,118211594150023),(1749,1711436584052072507),(1750,1616826354777866278),(1751,1720444884831576111),(1752,250093207633638145530783834134),(1753,14093884498193632993367),(1754,968389381894627487),(1755,32039854998555396720312336),(1756,127008492937426),(1757,4575283464424686755886),(1758,38385793119740276307787798),(1759,342311506240749574),(1760,106115154485405),(1761,9445881522747390484639),(1762,122060220588191),(1764,1013430326641557663),(1765,1396146124343336982),(1766,15385134053259932745778),(1767,122060220211335),(1768,940931148534558564588571697184),(1769,127008694296791),(1770,14020088505352482988085),(1771,309517654212968340239404998673),(1772,178126320082948),(1773,1153061707843240112),(1774,13134568226422474448964),(1775,122609506836613),(1776,32038895664264827327799312),(1777,9408956494009484279928),(1778,210015244607582),(1779,1720444882952659003),(1782,389329884951174371177438968872876080545810),(1783,14020088513049668321325),(1784,945892580172179104599290535968),(1785,262474118076930293647676858374),(1786,66527232196649),(1787,14429888669),(1788,19949194611138482535448580),(1789,108312969494662),(1790,13960265861),(1791,127008761110703),(1792,9408979010355534774431),(1793,17114833084),(1794,10920940888539839766533),(1795,1148555359436914878),(1796,10920940921525859852293),(1797,968373987589931036),(1798,38388006873149807557607455),(1799,257518126310462717475057467400),(1800,140203236311206),(1801,945892580172075521807861014560),(1802,26598581879521260597313544),(1803,968363538605678655),(1804,11437445232199360462895),(1805,1396146124410372127),(1806,140204712927439),(1807,26598766387507588478713876),(1808,7637744768021773295756),(1809,38388006873149805678551069),(1810,9408839382822892593309),(1811,8412679134458776567849),(1812,981902380337037398),(1813,232759326963664201220714840084),(1814,14631444613),(1815,77378373745326616365891759),(1816,9150589481488435372152),(1817,614081130122138649675026276472),(1818,421967749342159459622661963987299036446724),(1819,257511175503540295367743766536),(1820,1765480330611507246),(1821,1482899),(1822,15503482966),(1823,1148554258850832504),(1825,519972560299795235629690440237428496515116),(1826,38387453479834795660148768),(1827,6789217068525882196125),(1828,74961333834901890245099640),(1829,114362498031751),(1830,13288743047),(1831,119688342092277903713206338),(1832,1441256888481579040),(1833,15503843494),(1834,1720444884026613847),(1835,1540281106246066207),(1836,2089209),(1837,117659824758836),(1838,115460939060763134205345854),(1839,14905541226988472623148),(1840,106389051208817217095868447),(1841,8228216242957416915008),(1842,1932061833804546056),(1843,13208337187768711503919),(1844,106390084249006641569603613),(1845,106115355779234),(1846,1013428127752904839),(1847,29319919509901364703690760),(1848,125731864331660682236395552),(1849,9445602263833815261329),(1850,8523395679379461947524),(1851,4624854909797813294788254985568404),(1852,7674633752568625479820),(1853,1148547662855405744),(1854,309514328670826706480123846678),(1855,520009945263176616334979436204861916807200),(1856,2576128491667288936085707345477676),(1857,14429888645),(1858,114362967720069),(1859,1720444885033402462),(1860,118211594543263),(1861,8707894651362471149736),(1862,106390084249003342497579037),(1863,114362498031749),(1864,7564011834922329342097),(1865,8523413684433464918150),(1866,140754603188429),(1867,7674633752569565028492),(1868,29319698045375946273562646),(1870,140202431144134),(1871,140203236540614),(1872,15235317908),(1873,963884133066260566),(1874,14020088513050138124341),(1875,981886983952621719),(1876,139654687866976),(1877,2040001),(1878,11400659863431165681693),(1879,1035950524204638342),(1880,31435871735624143372476457),(1881,837766849014022289),(1883,9297915671219567656989),(1884,9371765736939972976680),(1885,240188780772721991280060792854),(1886,38388006895683748747452445),(1887,140752992198832),(1888,57430433512784046031290513),(1889,15101075616),(1890,17114800312),(1891,10330573033780765966344),(1892,136901278285876),(1893,2535541389237231524984684995149846),(1894,62870636653085369849487496),(1895,14698446996),(1896,125909249466541),(1897,1121527164602957921),(1898,106389051190802268360810527),(1899,1013431975841890449),(1900,314473645795076575262272897056),(1901,14430027926),(1902,815243901531111464),(1903,2576138397908276708162469263695894),(1904,127008023118020),(1905,1761476),(1906,1876178),(1907,1035925232349929606),(1908,140753327890608),(1909,8523413677835724046498),(1910,118210789040263),(1911,8227964015537009361036),(1912,240188780772735502629034262550),(1913,37782510941183411803652118),(1914,114859759342597481028755488),(1915,140752589668512),(1916,10330573045877675646984),(1917,10330613578273650876436),(1918,1126026915805282482),(1919,1720453),(1920,314474552489265612859512143894),(1921,12986944727638820388893),(1922,84628054391824422818545693),(1923,10330613578824077721620),(1924,17114521807),(1925,103670074941846170930438166),(1926,1153061707239112879),(1927,123708950970527),(1928,15839568098),(1929,991319),(1930,8121016421),(1931,824256599484973119),(1932,123709689569415),(1933,1286277),(1934,16980386014),(1935,122060489285782),(1936,12986944728738331992096),(1937,991329),(1938,8120967255),(1939,15503999183),(1940,140203236540623),(1941,1396185707164639263),(1942,1148555359436914881),(1943,1148541614736162970),(1944,1153052361591627945),(1945,1153061707440578750),(1946,1153061706366836926),(1947,1607818055877165076),(1948,8449559153044570308740),(1949,1153060609606557853),(1950,8121016361),(1951,8120999977),(1952,1139516820946182196),(1953,4501446954581060010003),(1954,127008023019656),(1955,1153061706232479903),(1956,123709487833223),(1957,15369781381),(1958,2040033),(1959,15504023716),(1961,1761413),(1962,118211594543254),(1963,1022613434336582954025738379295),(1964,13134550210372281212969),(1965,15101100168),(1966,2576128490155799620174094440783916),(1967,36875853429412795251048468),(1968,101167217795100),(1969,93393320049403090404974596),(1970,1013430327111729287),(1971,936844939492425863),(1972,17614096561584327188230061121174118446),(1973,1153061706232504479),(1974,13893157000),(1975,1040432129908023431),(1976,8523395679382683246727),(1977,1062975419496824969),(1978,1139503075641204841),(1979,17114833125),(1980,140202833338525),(1981,16710893635),(1982,1387141674270367764),(1983,1144037465621373086),(1984,1724914395572043808),(1985,13893140616),(1986,14698111124),(1987,26599578035236885074542612),(1988,15237433991633413226566),(1989,9408663734191356371094),(1990,11806353092076256960529),(1991,13288669317),(1992,77075699519013497903227025),(1993,9887945740058032709636),(1994,12618126937555850543126),(1995,1076486769141743812),(1996,8486529194685113376822),(1997,2515281262251981717995589676318748),(1998,9150292207624044707960),(1999,11843381704155617222678),(2000,139104060186781),(2001,99516138307731),(2002,106115154387107),(2004,1950076232314028040),(2005,10330573045876870340637),(2006,1139510222869782592),(2007,927826745524093071),(2008,1859789),(2009,1468229559052197894),(2010,810733704968315012),(2011,1008926177124515936),(2012,309521885637935051962109394973),(2013,15101075601),(2014,9445602264933595324561),(2015,1022632168259496368033604354070),(2016,84628386437721348412530705),(2017,13154525320),(2018,12080971941),(2019,8121024599),(2020,11363649242107862130708),(2021,66527366414377),(2022,7261974179028521453763783190454304),(2023,828759099802173573),(2024,15369691284),(2025,119687567288493311217205314),(2026,15369658532),(2027,77078245444448234050519202),(2028,14905446628856175190060),(2029,11474167580812160262173),(2030,1022421581635739802),(2031,123708212650120),(2032,1396163717401862197),(2033,1711436585125814331),(2034,2251609936497299083896645445173292),(2035,93091014645392451370721300),(2036,11363649248705133256724),(2037,981899629007347752),(2038,11437445230550093045801),(2039,14499438108649581494276),(2040,1040435979809628329),(2041,15089914069593136472110),(2042,314466089676631053209595994134),(2043,14020088513049668362285),(2044,127008022913159),(2045,2150190453584401461496005454520324),(2046,139103590686896),(2047,1040455772025577607),(2048,115461676867485035196833886),(2049,7121271975400583823510),(2050,139103254282336),(2051,7674566198024459092103),(2053,9335169459981761642526),(2054,141304223498304),(2055,104465954168995),(2056,1153061709118496958),(2057,15503483006),(2058,1445724207111176252),(2059,140752589668557),(2060,98530332310453589293457414),(2061,981897982156128310),(2062,1135026966690889852),(2063,140751448440943),(2065,125909249400996),(2066,125909249401001),(2067,981897982156013608),(2068,13134568225872583925796),(2069,9408979010354259681437),(2070,1148522919883980959),(2071,14905446628856040955950),(2072,6198808639032118452264),(2073,101167217795220),(2074,13134550211474074664996),(2075,10330573015638220087303),(2076,102266461036706),(2077,6862949995027451101320),(2078,30528623964068666933510163),(2079,860288145685758111),(2080,77380661420840224095264902),(2081,633901771793504323591621427362),(2082,11363649248705133297709),(2083,1017936126030790834),(2084,869299743725289634),(2085,633894821650741259777816928425),(2086,20771337599841348607198328976205774877),(2087,8264965591174996852832),(2088,11363685274753373192237),(2089,10330573033780631748628),(2090,564558995337248886891071504553),(2091,77378373754336014845100192),(2092,77380661434362016550019234),(2093,76773578771606326192816276),(2094,127008761045158),(2095,9150598493085333971064),(2096,28413003779749663887056916),(2097,9408956492908697215096),(2098,141304223694912),(2099,589329277412942559915836440584),(2100,1035937327917416615),(2101,1873531533537984534),(2102,2089328377956747197197809147445270),(2103,77077433585028865186873501),(2104,172884213794315999365151217887529065201710),(2105,139100570427549),(2106,8523413677835724071074),(2107,1153060604975890594),(2108,67102725648525156399890567),(2109,2150158270771006118245676664365097),(2110,60150848751903525773131908),(2111,11806488200064071442464),(2112,8523220018653901873302),(2113,140199813120052),(2114,10330573045877675646996),(2115,13135149190224514719780),(2116,262474421489161483201370275844),(2117,96717939678192776861974537),(2118,21103644531931259114139731069113540614),(2119,314470018906806646047871598609),(2120,67103463518288104782012566),(2121,4543700508048247943509575008264255),(2122,69822218365786218780942486),(2123,5192923331154859071525899773665367),(2124,106114952658996),(2125,8523251547150365376647),(2126,515036255277603405470345863208),(2127,9445872513895646904477),(2128,32038674262801896899411984),(2129,115461677160245397711233118),(2130,6247232244784786599469680049668102),(2131,1153061709319626942),(2132,10330613578822467092497),(2133,13960265737),(2134,8412724196295184293984),(2135,140754468692156),(2136,11437553330685716389941),(2137,1121497474365390900),(2138,1153060604506030237),(2139,210023767433310),(2140,11806208965891655467037),(2141,467979722856769426562849890336),(2142,14093884489946221633567),(2143,29319698144468880561790996),(2144,7674633752569565028488),(2145,5030547669827696657812613565153400),(2146,9408978992213727133853),(2147,314465182133603519358027694100),(2148,633902378470284639525328380024),(2149,1008892084880941089),(2150,139104060399804),(2151,63473212966837899587181743815665393708),(2152,60147527910078256949411848),(2153,1842008535035191302),(2154,120410952949910),(2155,65894242622850079749456006),(2156,106389051217824415813468177),(2157,257518126937683543927621320721),(2158,1876131),(2159,126459139391609),(2160,13960249479),(2161,2150158270771006118239079124811820),(2162,68009751991577410062631048),(2163,7084410015749225414812),(2164,1148544911525994658),(2165,765084727195139066520700239894),(2166,614073573708567749238702841976),(2167,1130507972356915350),(2168,1035953273654157408),(2169,8412471989218493407262),(2170,8486511172590022500448),(2171,14942159966418610831366),(2172,12618036868861905264647),(2173,127008761372838),(2174,65894058146376852752597022),(2175,124809201172684),(2176,140754468757692),(2177,16711139452),(2178,5192920850138506127530135626465437),(2179,16979878008),(2180,38388007008281436214435871),(2181,860289795288826018),(2182,3468384250455507763219),(2183,51177428023221085793878941840464576518),(2184,1000352270494106844473351045152),(2185,140203236532439),(2186,846764701413154949),(2187,8781690634856698331304),(2188,9335169459981761642529),(2189,67103020796430335752716433),(2190,68009715161141307633746065),(2191,8338914727846705537171),(2192,37782879934618826499858473),(2193,9371914350785645805694),(2194,140752589643991),(2195,14093884496544365289527),(2196,140754468479149),(2197,14899929286),(2198,114855037223830736656498795),(2199,1445725307562475582),(2200,31240779577656025886140571816975046870567011860524),(2201,1157564209234059452),(2202,118209580572724),(2204,71335109796399012845584558),(2205,1040449725516660871),(2206,968375087236694163)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728058 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e477f85271705 0x22ce3e488b28a4f 0x285c47ac0b31d91 0x1dcc2734973a26a) (w 0x23ec56d8c6489cf 0x286622a84a6932b 0x2e5e27286a3174d 0x18f472f854d10e1)) (q (w 0x3a1c3d587930f2a 0x2034580893b1caa 0x3fba5fbc77310ea 0x2b446b34c658226) (w 0x359e31686791602 0xbde1f582f72215 0x7721f5c59f200d 0xddc0c283c1018a))) (q (q (w 0x371e088897c9ad7 0x136a6f4c2051f71 0x1d140e844db804a 0x2ea456885dd0bae) (w 0x4ac09887f683a3 0x4c610e8bd88257 0x20025ecc5071ffd 0x20061b8839b076a)) (q (w 0xa3467583290781 0x15e449480188653 0x155c79380188af3 0x1b1a675c6a90d4e) (w 0x1d643c486c90af2 0x15e634783710b7a 0x3cc55c839719d5 0x1e241f985791002)))) (q (q (q (w 0x16f43ac880507de 0xb721f9c3710d1e 0x5c347828d1da2 0xe5c811457987e6) (w 0x3cc19483bd05ba 0x15e41f9801706e2 0xc041cf43298d1e 0xca4775825d0d4e)) (q (w 0x1a3c00b83f30af2 0x97c269432986e2 0x1b1c3628235051e 0x14521f9c3290d1e) (w 0x138c26986a50e4a 0x43741f98bd904be 0x3ffa194c3290d1e 0x168c87243f38a1a))) (q (q (w 0x10608f80408af3 0x11ba392c78719a1 0x9746bd48018662 0x25aa12ed0491192) (w 0x53c690480583ea 0x31f451b84929573 0x13b4352449386e2 0xbc7508ed289db)) (q (w 0x146c2d587270112 0xcf44284a378a2a 0x134c268851a90a3 0x33ae218875e99a3) (w 0x1e6c185854516e1 0x3bd46d584a90946 0x12ae11084aa8a8b 0x3486295852f0cc9))))) (q (q (q (q (w 0x35ee6ae843b0fed 0x37ae2d387d50d01 0x87443f4e418c9a 0x2af418b8e8690ff) (w 0x3ad619182909d37 0x3daa063c327018d 0x1f646424ed18fae 0xbc61788f92990b)) (q (w 0x1f2a6e2c64f1b89 0xdec0c647cb8c8e 0x32e62148cb8831b 0x238a775c2172239) (w 0x16fc7b248e38f0a 0x97623b825c9ea3 0x2392058c7e30161 0x1d3439248e58fc6))) (q (q (w 0x32ae2f78caa8e4b 0x1522385c6db0e15 0x40cc82d454986ca 0x3b7e3838ede9ecb) (w 0x4152692c20f1a49 0x1f8c2104f6b859a 0x1bce3f186f28843 0xf2a0abc7ed02ad)) (q (w 0x155c2a843cb8a7a 0x155e36887f48aa3 0x436a249d0330925 0x7dc85f47f5867a) (w 0x2fce0858bf29f27 0x3e6a715c13b1c55 0xb1c5c445438a86 0x2d7e3178b5e858f)))) (q (q (q (w 0x375a532c6d114c9 0x17bc4734b898826 0x7b60f68cc691cf 0x3da2434cb9110d1) (w 0x369c4ed42c7858e 0x17d66f285f493b7 0x2a422a2cda70a89 0x2f9a663ca9b0d9e)) (q (w 0xf2415d4da78b4e 0x62c2384dd786b6 0x44b20c5c78918d2 0x1e144d344718db2) (w 0xde40c449a78faa 0x353e5ce8d4e8313 0x363a4bccb9d12f1 0x247c2944f698822))) (q (q (w 0x4bc09d8aa506de 0x1b7c1648ea50272 0xb2655285290db2 0x2f9a1b7cbb71879) (w 0xc6c363491f9a76 0x1e525dbc74d1882 0x33b22fcc7750bf2 0x2e7c0c94be79f3e)) (q (w 0x1bf42ae4d4d9a9a 0x1a627cdc0a30abb 0x41241dc4f9f85c2 0x10645864fa78786) (w 0xfae04d83ea961b 0x3d8c01280211821 0x9cc4548c050552 0x86121868d06ca)))))) (q (q (q (q (q (w 0x1ba45808c150e6d 0x1dcc2518c431132 0x11547c09126804b 0x80c1fa4c1583fe) (w 0xfd62d68e788407 0x33b622d8bdb19d9 0x147273cc6490d09 0x399443e4f63856a)) (q (w 0x3e061b28c349ccb 0xaaa7dccbab0ecd 0x15227f7c077040e 0x220c5c88fc90226) (w 0x1526443890b10b2 0xea227cc4f9196d 0xf1c2494fff8a92 0x40262dd8ee4a00f))) (q (q (w 0x253a810c6b71689 0x23dc6b3494f810a 0x38a811c8271062 0x386409e50338656) (w 0x299611f8a64827b 0x1f0270cc33d1c6d 0x1dba3e0c7850cb6 0x1f5c6ed476f8ffa)) (q (w 0x38de1b883bc9bb7 0x5ba155c33d0555 0x12a24dfc169137e 0xcdc20886ed202a) (w 0x416e0598a1aa0ab 0x156e181855b0e05 0x392a85fc62d1d35 0x18b42984e4b8a0e)))) (q (q (q (w 0x280c85990db8bde 0x426414c83d7140a 0x286a859ccb70eb6 0x1d6c8599083a106) (w 0x10041b5829ea167 0x2b4c5688d7ea1cb 0x13ae27585cc9aff 0x147a759c3591d65)) (q (w 0x214742510b810a 0x3b62742c00f1c5a 0x447622d81fb0c6a 0x3f52896c8310691) (w 0x3b227e2c5c51f8a 0x42645028a0321b6 0x282c7a68a0d0eb6 0x280e6aa8cb711ea))) (q (q (w 0x15ac38583e51b99 0x100422c812f11de 0x3b6475d86751676 0x82c59390550bc2) (w 0xf9631687730bde 0x41fc7fb8a731c85 0x228c56d8ad11602 0x1dcc47b88ef11da)) (q (w 0x251c45189109b9b 0x302a764ce4316e2 0x19e42b08df117ea 0x2c647fb4bf58c5a) (w 0x41fa58cc411066e 0x3b2455e8df1973e 0x37345fa88711cbe 0x281c50983e50c22))))) (q (q (q (q (w 0x18b456f90b30746 0x82c3b98b190bde 0x42645028f4d141a 0x42fa1f2ccb70eb6) (w 0x359a7ead07f173e 0x42ce44c88a1167a 0x1fdc03a8caf02dd 0x10ec859891110c2)) (q (w 0x16cc7ea8ec92046 0x2c641f285af0b62 0x284c3b9862d15be 0x282c2f7820b140e) (w 0x42645028a0313ce 0x3d3450688f50eb6 0xf963ad9083196e 0xf9450784e31f89))) (q (q (w 0x186c59f43e59406 0x398247ac2050826 0x1cda501c62f164a 0x2f2c6ee4a058dfa) (w 0x283e3f68d18940f 0x284e1f28761142d 0x282a592c0991999 0x17cc2f88a0d2226)) (q (w 0x282e50983e5142e 0x19ea509c61b1e05 0x2cfe30d84130a8a 0x28341f28f23142d) (w 0xc2c0e3846e941b 0x36ac77a84a90946 0x30944589088838f 0x18bc0fb8acd026a)))) (q (q (q (w 0x32de3f190569797 0x33361af85ab1a4d 0x177268cc09b01c9 0x11443fd4d27826a) (w 0x2cfe1028b3e9cc3 0x396a68ec3031a39 0x2ce1f28a170166 0x282e0598a0b1435)) (q (w 0x28441f28f3d142d 0x308a4f3c9e71416 0x169c7cb8b1f09ba 0x28343ea871512e6) (w 0xf9472d8a1692e7 0x1e1c81c8d1a9417 0x25cc505864d0f7a 0x279c50689b50faa))) (q (q (w 0x396a4b9ca0b20b6 0x2cc50d8c630c9a 0x285c4da89e712e6 0x41d2059ca0d07ca) (w 0xf963478789204a 0x39aa4b9c53d18dd 0xd6c21680a118da 0x279e5b58d58936b)) (q (w 0x189e3bc86271959 0x3ff2210c4210f3d 0x11d473540a18142 0x194438a89ef0f86) (w 0x1c3c347911688eb 0x232646480b28f3f 0x1b3c39d871114dd 0x247e2d3891e9417))))))) (q (q (q (q (q (q (w 0xbca506c5a72095 0x92c11f8339011e 0x2ca125c8fb0dda 0x194471442f3885a) (w 0x3f2c54d43398c8e 0x3d4473680149423 0x286e7028006942f 0x83c0f181b31d2d)) (q (w 0x58c3b04b6b817a 0xa7c4418b911efa 0x10341b2845507da 0x17bc579829e9847) (w 0x318e1058f0b0c5a 0x31a2636c13b0999 0x6ce10781b31d82 0x2af43d5856d0ddd))) (q (q (w 0x1bbe23e8c688adb 0x2ca6acc65d1af9 0xdb454646718ce2 0x18b4539805286db) (w 0x171c2dd8d9080a7 0x2a360918a7396c2 0x131621689b50989 0xd026bec6b70a75)) (q (w 0x484583434180ee 0x38161398ffe960f 0xd0272dc5890ce5 0x1b6417387f1074a) (w 0x22a42a480210552 0x90c3688d351642 0x3fb21a0c27306ca 0x44121d2c3650a92)))) (q (q (q (w 0x4dc72744af895e 0x1fc60f981648a93 0x111a454c90d1e55 0x339c385490d88ce) (w 0x3aec3a08ed89643 0x3ab43954e4f8c5a 0x38161b28e049cdb 0x2afa606c6491819)) (q (w 0x3c7a74bcf2b110a 0x41c4924ead8cae 0x137480b85cd0c46 0x3b062808514924b) (w 0x3b262948fd321b1 0x15fe0f0857f03b9 0x223a77ac3c30165 0x140c6fe488f86d2))) (q (q (w 0x17340178f5a9e07 0x134c28a4f0b89ca 0x225e44b80b29e7b 0x2ebc61e87111389) (w 0x1c841438dd6987b 0x3ba438182cd05fe 0x1fb40fe835b1a36 0x3d4616687029baf)) (q (w 0x238c8048dd719d5 0x3e5a471c7ed0a6a 0x346c75f8a0b021a 0x4362d387ed06b6) (w 0x27c461e86d31d45 0x1d7c2d387ed021a 0x3c4c4718e2903fa 0x1a8c79e410d9d56))))) (q (q (q (q (w 0x1452471c14f028e 0x31bc00a801909a2 0xbe617c88e31126 0x51c66d889318dd) (w 0xbe62d382f891c7 0x16e416b91250a79 0x3c2c3f6810d05f2 0x19a46838152821b)) (q (w 0x2d8450780f31f6a 0x14ac3f681ef202e 0x204405942f98a5e 0x49c2de8b469023) (w 0x2d8450786691a6e 0x368417c81ef202e 0x3c2c086852b0a5e 0x3704059410d8fda))) (q (q (w 0x282e8608cfa85f3 0xf0c17d842d13cd 0xf245bd42fb8fc6 0xbb6176838e885b) (w 0x34321b0c41706c2 0x8441a58e6b18d2 0x38ec5e884d493cf 0x3c4c53b4b7b8b8e)) (q (w 0x51c74188ea987b 0x3e9c0328f1314d6 0x23aa686c9cb06e2 0x253c03f83a101e6) (w 0x10a41ab8bbb049e 0xf0c079839a929f 0x9743ae4bbb86e2 0x19453583b90be2)))) (q (q (q (w 0xdc41e188eb029e 0x253c5dd8c5f1396 0xdc41e18d0d0852 0x32e4801475d8166) (w 0x9745de83710786 0x3c8c3ae89cb1b36 0x1e9212ec0b3021a 0xf0e3f190490df6)) (q (w 0x1d7a3aecf2314d5 0xf0a4a7cfa51eea 0xf0e23b894f19f6 0x29ba5ddcf210c41) (w 0x3c4c5354bbd9e26 0x32e471389f09973 0x17c2d580c29973 0xcb439d83c103a6))) (q (q (w 0x1c4c1468ebf0eaa 0xb5465b90df1bfe 0xf0c2168d030696 0x32e2058c0b10fc6) (w 0xa3436585030126 0x33ec86f837f0e26 0x74e7898a6c8187 0x974058810d0185)) (q (w 0x3ed449040c38de6 0x87c13f8f6b1f9e 0xd2c06183c9170e 0xdfc058843319f6) (w 0x2c64a787e304ba 0x11aa061c6170725 0x409210fc8071122 0x36cc51143938d1e)))))) (q (q (q (q (q (w 0x237c43a850d1602 0x1d641b1837b070e 0xabc1f285bb1992 0x1a9c27681bb0476) (w 0x3b4c38287230e22 0x28cc5188a25081a 0x1f3c3ed87e720ea 0xf540598a1d0726)) (q (w 0x1d9c4dc868f07a6 0x1fa41eb41bb8eda 0x6ee0dd87670eda 0xe5c2e385bb09d9) (w 0x3b4c39187110d4e 0x1a3c0dd87e7144a 0xe1a0ddc7670eda 0x250c40688d31aca))) (q (q (w 0x13ea1bdcdb3128e 0x1e2a1c3d07f205e 0x1c8c78843938c0e 0xf0e3478ed30ece) (w 0xf9633a887911dd 0x37ec1bc85c11df9 0x179a216c68f07e6 0x196c848446b876a)) (q (w 0x13ee3a18ea489db 0x39d2286cb2d1d49 0xfc21686a30726 0xb4437b86a50d4e) (w 0x3eda01fc68f12be 0xb7437a837717d2 0xca46a3803f1d16 0x272c659868f1bfe)))) (q (q (q (w 0x3494220403f9e9a 0x1e2460c83f90c0a 0x6461bb903f0322 0x15ec6268f4b11d5) (w 0x25740c88fb70aee 0x24ec1da88a31952 0x3a9436386c5193e 0x1ba437a872306ee)) (q (w 0x37fc74582dd207e 0x10344f989cb0d1e 0x64619480b31476 0x1db40c886f71e21) (w 0x35344d087730ece 0x257c543803f14d6 0x3ee451d840d0d1e 0xca40598c931966))) (q (q (w 0x35541e181bb1e9a 0x30ec2ee403f8376 0x6ee6128d7a8323 0xe221c9c41110cd) (w 0x137481343c389f6 0x90c5c888c2885b 0x1d046f4800689f7 0x20c475d88b102d2)) (q (w 0x23b45688c2511ee 0x15de2f7820b0cea 0x34022bdc48b1a01 0x2d543ef447788ee) (w 0xa8c3a4815b0952 0x2e4427d8693071e 0x82c12185ef17e6 0x10f2151c075081a))))) (q (q (q (q (w 0x3f222e0c6790b0a 0xac059460598f2 0x1a3e3a98b428c0f 0x2e5c0ce87271dc1) (w 0x67651289cb0ece 0x12a444d8b910b91 0x16ec5d58207081a 0x3edc19e87671966)) (q (w 0x16442d5859d12ba 0x3a943828c588b93 0x24ec5fb86a797f6 0x2e444068b191136) (w 0x10340888fe703fe 0x139460f46f38ee6 0x10f237ace4b11d6 0x226c5c8838f020e))) (q (q (w 0x233c37a895d1952 0x35344d086f312fe 0x39645d58a87081a 0x28942e487671966) (w 0x29ec1218a7f149e 0x6760ce8a6b007e 0x6742e4ceab1475 0x27cc6aa8a24833b)) (q (w 0x32fc059419d833a 0x676512819d0de7 0x261a391c40d1a99 0x31440df478983ea) (w 0x6767a6819c8fbf 0x25d2448cdcd17e9 0x167480d48c39bd2 0xac1eb49218b22)))) (q (q (q (w 0x406c72982b513d2 0x24847708c5709ba 0x1db4755819d007e 0x382c059494f9446) (w 0x265c5288bef124e 0x674150894f0cb2 0x28cc3b98eab143a 0x406a4a7ca231cb2)) (q (w 0x147c28e84ff09ba 0xad402d8eb492bf 0x406c3888e530b06 0x257c28a876d09ba) (w 0x17bc46149879242 0xbc269811b14a3 0x261c02e85110b9a 0x3aac50e89b912be))) (q (q (w 0x2b9c519862d0ee6 0x261e490819d129e 0xa2428e87270d95 0x2cb628383d700fe) (w 0x329c2e385390246 0x1db475589b9160e 0x294652885bb0ece 0x28cc3b9862d130e)) (q (w 0x6747558a1d15ce 0x294450e4987929e 0x188c4a7819d1d56 0x1f3c5198773130e) (w 0x3d4439b4a518ece 0x16c15a8c3f0522 0x24843888e5312be 0x1f3c6908a510cca)))))))) (q (q (q (q (q (q (q (w 0x19ac01f876d0ece 0x253c2e7878d033a 0x32cc5184665930e 0x11aa332c6651243) (w 0x11ae332819d013a 0x253e47789411cfd 0x2dc408984f30ff9 0x27ec1c7847110ca)) (q (w 0x18444a78b9115b6 0x300c58c8fd515be 0x1dcc206820b207a 0x132c05982430c5a) (w 0x1d2429288908997 0x2e444fd86930e16 0x2c6456f86db129e 0x3f5412184cb06f6))) (q (q (w 0x10341058c030c22 0x132e31680b30ee6 0x1c9c46084e11dc1 0x3b4c1f98f271b22) (w 0x1fa40ce87530b7e 0x19942818cdb0ece 0x1db423586ca87e7 0x35c44608dfd0e4e)) (q (w 0x19942818cdb07e6 0x17021f9c7670fd2 0x23b410490a9020e 0x3dbc3998957104e) (w 0x27ac46788c1051e 0x1b744bb8f1b1aaa 0x19943b683c70166 0xfcc51c862d0bde)))) (q (q (q (w 0x1f6c5238773033a 0x3152235c7670fd2 0x39343998957104e 0x13862f7828f0a0e) (w 0x4d42708ca71181 0x25dc78d846b1332 0xf1c4f580b30dba 0x18b42f7876d1aaa)) (q (w 0x19940ce83f31472 0x1fa43ed8a470ee6 0x32fc33243f38ece 0x13865cf8abc88d7) (w 0x2246316852599d2 0x3fe471e8b97146d 0x1d9c0ce85cf0a06 0x253e332876d079a))) (q (q (w 0x256c382912f1951 0x11242838e4d0d96 0xa3c5ec8755193e 0x25f44678f1b11ba) (w 0x2fbc206899f1cda 0x29dc4f883190ee6 0x1d9c3ed819d007e 0xf3423580b307e6)) (q (w 0x257e4a786650eda 0x170428e810718e9 0x1b2c41388ed0e4e 0x199414785070e66) (w 0xfcc105862d0ece 0xa3e0ce895f0bde 0x1d45318aa30edd 0x443405984cb20fe))))) (q (q (q (q (w 0x132e2f7862d0416 0x264c4b888cf1179 0x421405981170996 0x82c0b4816f008e) (w 0x290c1c341178bde 0x45c5298a8b13ea 0x1b4023851f09ca 0x16140b7910d02d2)) (q (w 0x23b42e08679020e 0x1ccc44c882710ea 0x1fa43ed803f0d5e 0xf3423580b30ece) (w 0x82c31686650eda 0x6744af85ef07e6 0x42ac0b74117851e 0x170433c81070b0a))) (q (q (w 0x132e0ce882711da 0x2941fc830505b9 0x29608d80f50882 0x640528f850209) (w 0x16442d587310e5a 0x2b1c26840a58b7a 0xa3c1e68a3709ca 0x1d9c11a86650eda)) (q (w 0x17060ce8117013a 0x3c84313844f058d 0x23dc16f84a30952 0x20c481182dd1142) (w 0x110449983f9105e 0x46c07a816f1cde 0x147403685c1020e 0xf6485b90a3014a)))) (q (q (q (w 0x13442658ad11602 0x28dc27284dd04ce 0x2741d883b5075e 0xa3c08b8235051a) (w 0xfc357820b0bde 0x1d9c3e787e90fb6 0xf3423580b307e6 0x67431686650eda)) (q (w 0x27448240a592be 0x147446d84490252 0x16ac7258ce902d2 0xa8c4b4889b1052) (w 0x1abc70a806d00ee 0x82c206824316b6 0x355450087e91492 0x1db41e380b318e2))) (q (q (w 0x6744a78a790cca 0x1d9c3e7803f1526 0x2f6446d409d814a 0x41c2e387530b7a) (w 0x1f3c0528665013a 0x71c33a409d8ece 0x20a4477893b02d2 0x1cac625880d1136)) (q (w 0x82c206861b0222 0x3c6c4c641178486 0x2746aa8a01022e 0xfc549819d16b6) (w 0x199465f80b3154e 0x1f3c0528a4918e2 0x147201fc7670fd2 0x3f7481d409d8e4e)))))) (q (q (q (q (q (w 0x33441fd828910be 0x2e0c08389d1186a 0x26b4105860908a6 0x448c6c98a870922) (w 0x147427285730cfa 0x27941d18f450992 0x1db41ea8a490ece 0x32d4059803f06ca)) (q (w 0x140c5d382a100f2 0x236c4e885c6814b 0x140c052807f010a 0x89c0ee40a58b72) (w 0x329c3078fb50c92 0x45e2de818f0b8e 0x3d46c9857d03cd 0x171c65384dd1f6a))) (q (q (w 0x2b8c08b85bd0b8a 0xad436486cb0e9a 0x1124042807f11b6 0x81c1778453135a) (w 0x2abc206808712d2 0x2cc0528a790126 0x1db41ea8a49196a 0x20bc4a94117807e)) (q (w 0x45c28885c4831f 0x1fc04288db0b7a 0x33443988bd4822f 0x67628e851b09ca) (w 0x33442728ac51d09 0x45c4f2850709fe 0x1d9c03c89e5033a 0x40c254419d822e)))) (q (q (q (w 0x2e44569889b0752 0x26340ff8b0d10ea 0x103408b819d194e 0x29e4049813b155e) (w 0x2cc5248365014a 0x1e401f8cb507aa 0x38ec5d140938eda 0xe8c1eb40a58746)) (q (w 0x45e18087028207 0xfc3b680930149 0x40e081876c814b 0x676041807d11b5) (w 0x71e1b282431821 0x3f0a113c5071c99 0x27941138cd109ca 0x4941eb4227814a))) (q (q (w 0x2d6c47a42678b9a 0x3342147c585150e 0x279428d850704ce 0x171c09183d68547) (w 0x364c14785bb131a 0xcf46598aaf0b22 0x13745248a0112d2 0x139466885070a3a)) (q (w 0x24c75582270546 0x29401f83a30eda 0x1352113cf4d13ca 0x171413387531a26) (w 0xa3e3b6803f0746 0x29411389e50a26 0xa3a151ceab0126 0x89c755809313ca))))) (q (q (q (q (w 0x2fec638428f814a 0x5944c6882f1142 0x4ec21e81070246 0xf5c5d3820714f2) (w 0xa3c27288db00b2 0x6744b4833d0546 0x3aac524822700da 0x1db40498a01014a)) (q (w 0x24e01f83a30ece 0x254a052c6250499 0x63c782419d967a 0x322430d81110832) (w 0x24a0c7c5ef12ee 0x13ac00742279cb2 0xa3e2068f7c849b 0x20bc56d88a11ba1))) (q (q (w 0x4392151c4111052 0x15d428e43018896 0xa7a1d7c51b0d96 0x22141f643b188a6) (w 0x179c31181290f5e 0x1b2c38284550bc6 0xeaa1f9c03f0a06 0xe8c04583a706da)) (q (w 0xe9e6598fb886db 0x244a1fcc5bb0b8d 0x1dcc88e444189fe 0xe8c34789c088d7) (w 0x167c28f4491807e 0x2f424781e28997 0x6d404c8d6283c7 0x4ec36141b583c6)))) (q (q (q (w 0x163c78c90d6891f 0x344c28d44eb8b36 0x3c68a45138a0e 0x104c0ff8cc08b37) (w 0x17067dc8a3b12fe 0x404c09d85ef1fe9 0x134c46088eb11ba 0x40c44ff462789de)) (q (w 0x19f62c880148ccb 0x592347ce530029 0x2274535882b0276 0x1b402c88510922) (w 0xfc725851d12ba 0x29aa361c50713e6 0xa6c25288f30baa 0x1b2c22a826b05a6))) (q (q (w 0x1f3c393833d0126 0x1b0c726803f12ba 0xe9c28389f30826 0x1344083812312fe) (w 0x16ec5628b090b8e 0x28ec4e58e3b0ece 0xa6e65a876d07a2 0xe9e02c8065075d)) (q (w 0x1d4c2e284dd0d1d 0x19f21d7c29b0d92 0xebc02d851d171e 0x1d4c584429b8536) (w 0xe8c14d8e9311d6 0xa6e71d8cb5007e 0x52133c4e504cd 0x1bd42c983af87f2))))))) (q (q (q (q (q (q (w 0x25fc4ae812316c2 0x141c14d81ff040e 0x99c71d8a3b11d6 0xe8c65a876d07a2) (w 0x164c21e429b807e 0x8240918a8d12ae 0x1db41e8820b1912 0x23dc7468b1a887b)) (q (w 0x3bec413883111ce 0xe5c7a7802b0bde 0x2a345398977020e 0xfc3ad89eb0b22) (w 0x1db41e88767196a 0x89a252c585087a 0x3c1c2c9c82711ce 0x17bc01f813b020e))) (q (q (w 0x16ec2ba86c48cfb 0x15d62e385cd0ea6 0x3ada33ec67d0055 0x23dc049867b0f8e) (w 0x3bec413883111ce 0x68a347c03f0bde 0x19dc55889471092 0x1c1457688990f5e)) (q (w 0x1b2c0498eb918fe 0x396409486231326 0x12441508da905a6 0x25c434789f10b72) (w 0xe5c0918f4f0cfa 0x16142528575020e 0x1d9c65a803f0746 0x89a0d1c43d0eda)))) (q (q (q (w 0xfc4f8843d978e 0x129421e802a894b 0xae3828cb5007e 0x255c51c85931955) (w 0x1244365802b13d6 0x392c28e805900b6 0x32d401f81a3175e 0xae14d876d07a2)) (q (w 0x38ec01584d71d25 0x32d43b683d104ce 0x189a015c03f0746 0x99c01585030a0e) (w 0x1db41e88f4d1c76 0x2cc65a803f0746 0x4945e88d3e8057 0x19944f541a39612))) (q (q (w 0xa6e2e0803e84cf 0x449a1e8c1331d8d 0x542cd4491910a 0x18943098ef0894b) (w 0x1dcc22a89268aeb 0x164e53b897d1472 0x3f222cdc40b16dd 0x200a2e0cf2b166a)) (q (w 0x17bc56446658c46 0x164c644813b0c5a 0x28ec5d9897e8cfb 0x46c33e8fb90d1f) (w 0x13bc28185c7020e 0x170c659803f0056 0x170e72c80931d56 0x1b1436482b50139))))) (q (q (q (q (w 0xe8c75583d70b86 0x1d9c015837f007e 0x46c1fc409d8eda 0x27604e80188b87) (w 0x189c00784e51589 0x3aac04e85030a0e 0x3e3c66846c3807e 0x34cc3648289056a)) (q (w 0x27475583d70d86 0xac1bf803f0746 0x54204ecf270eda 0x1b0e5a185e30cb2) (w 0x222c16989471cb9 0x3cac23380f309a2 0x26ac5c18ee31dfe 0xfc74e86590126))) (q (q (w 0x178c3118cb30056 0x147415a8ba28deb 0x1dbe2be85730d96 0xdfc1d186f5203a) (w 0x1db4659803f0056 0x1bd628185e31686 0xac1bf83a30edd 0x140c2f1876d007e)) (q (w 0xfcc75589988edf 0x3a5c07984d105a6 0x24c5c18ee31dfe 0x1dbc87f8e9d0cb2) (w 0x2d0c2f186230dea 0x8e401f802b0a06 0x3aac59643f38ea6 0x1d9c3b6803f0746)))) (q (q (q (w 0x134237ac02b06fe 0x171477f860f01ea 0xa6c0c78a3881eb 0x32cc01f837f14b2) (w 0x436c4bb418f8056 0x63c347861b0b26 0x3d426886230b86 0xac2e385c51dfe)) (q (w 0x3aac1138cb3007e 0x8e43a690ff0dea 0x63e04e83f30ea6 0x13fc72985911ec5) (w 0xfc1d18eab07ae 0x63c3b6802b06fe 0x291c2668226831f 0x29dc09d85ef1d56))) (q (q (w 0x2741f9818f1f72 0x276659802b007e 0x1c1421e418f968e 0x1d4c2dc8ed314ee) (w 0x291c7dc803f031e 0x132211cceab1966 0x24a14dd0fb056a 0x46c07b867d0f66)) (q (w 0x13bc2de8179020e 0xad404286c90c4e 0x3b4c3b38cb3007e 0x1db414d84dd0a26) (w 0x13745f5809d1d56 0x1d4c0c74093813a 0x12441f640938126 0x21c26540f78ee6)))))) (q (q (q (q (q (w 0xfc07b8226831f 0x1c1457a42278056 0x81c14f822708aa 0x1374206818f12ba) (w 0x27401583651476 0x24c535813b0472 0x1db2049ceab007e 0x3ec404e80930536)) (q (w 0x40c01f4093813a 0x3aac049802b06fe 0x41443c9402b9e9a 0xf4c059403f882e) (w 0x2763b98c448127 0x2522081c45507e1 0x115461a418f83fe 0x52c460422786ca))) (q (q (w 0x112c7304239828a 0x1e0401e85c68537 0xad6759802c807b 0x203a1e9c42b0165) (w 0x26c460186230a4e 0x1e2a1f6ca010ee6 0x1aac76143ef87de 0x41046fe43f38932)) (q (w 0x10f62f78b408857 0x17bc09d820118b9 0x3c8c4fe44918c5a 0x41c77d44c99d56) (w 0x86c1af84ce8997 0x133e62f80b2899b 0x1a12289c6632235 0x1a2c2ca90270c8e)))) (q (q (q (w 0x193458f459399e2 0x11d63ec84748b87 0x16bc7e38ee51389 0x2c7c3239027124a) (w 0x170c4f885f108ea 0x164c0f486ab0266 0x1f6448f810d13d2 0x26c450084c913e6)) (q (w 0x11d675589fd0932 0x27c41f985f10721 0x27f408689e908ea 0x10b457843f39d56) (w 0x3b9458f89c50c8a 0x27f41f987ed0b72 0x3aac4fe875f1d56 0x14746e78088885b))) (q (q (w 0x12ac32584fd1bfa 0x1fb42d383f3085a 0x10b679189f287e7 0xfce75589fd07e6) (w 0x12ae6cf8b350f39 0x409a264c5f90a89 0x3a742dc8acf168e 0x16e43118d3c8a8b)) (q (w 0x353444c89f118fe 0x48c4b882670362 0x4cc08180b31dba 0x7d424c84670f1a) (w 0x164e6fb80b28363 0x6c60d883f313d5 0xfce0d887d11401 0x16e43268d3d1db9))))) (q (q (q (q (w 0x17c41f889f10166 0x4cc0fa83f313fa 0x11d44f584531402 0x1f444fe43f38362) (w 0x6c450083f30ec2 0x151417480b287e7 0x65444d8b911efa 0x27ac50081071362)) (q (w 0x2ca174c1b108ea 0x99c20685458246 0x24fa2e1c9eb0f1a 0x41c0998e1f05d2) (w 0xfcc4f981fb08a6 0x6c423a85c313d6 0xba63308d428363 0x3b8c7fb84e913e9))) (q (q (w 0x251c61487a90186 0xac4fb89ed1276 0x188c863844f0ee6 0x89c4f4814d1006) (w 0x41c2068bef1326 0x3aac4f585b902f2 0x1ab43c58b8487e7 0xd8c1e0829305aa)) (q (w 0x20341c783890476 0x188c863844907e6 0x89c4f4814d1006 0x264c206852f0056) (w 0x27fc72c8a0117de 0x5e40838eab13d6 0x3aac4f5820b0b72 0x36a413e88bc82f3)))) (q (q (q (w 0x2cc2dc84dd1d06 0x26c433385268527 0x3964297852b0cd6 0x204a0bcc1790526) (w 0x5bc0788047003e 0x210c5e081a902d2 0xf1c5a540479062 0x264c4f48129101e)) (q (w 0x421477d81691922 0x2274450882b167a 0x27c42f78eab13d6 0x23dc3158c908527) (w 0x15d441882a316e2 0x27a409d844b0996 0x12a4224830b0452 0x17bc30d82930946))) (q (q (w 0x48c76e89710416 0x27e44f681070b86 0x2cc4f88eab13d6 0xa8e29f8b610453) (w 0x4a409d900713d1 0xa8c4ff43f39d56 0x7c3fb42a382f2 0x2f0409c812f1fa6)) (q (w 0x202c0b4816f1922 0x24c44a9882911de 0x11d62f7861b0222 0x1cc4a88feb2139) (w 0x22ba265c9ed0fee 0x34c4a8809b041e 0x132c7e986790b0a 0x14fc4fc89ed065e))))))))) (q (q (q (q (q (q (q (q (w 0x4bc02185ef0a5e 0x13a603681351326 0x1d240118ab30591 0x24c41c4838f0c22) (w 0x226c5688b9115b6 0xb262f7840d1132 0xe245b4836710c1 0x13a426588f7101a)) (q (w 0x33a4254832f0616 0x14bc01589f70592 0x1034105847512e2 0x27e429f8eab13d6) (w 0x264c097804313da 0xc2c89844cb826a 0x33a4254874906ce 0x22841c489c30c22))) (q (q (w 0x20bc5c8893115a2 0x82c2068829104e 0x132c0b744e98bde 0x46c45e84e902d2) (w 0x25c45b081070242 0x27b410585ef08ea 0x14fc01589f713f2 0x27c475589eb081a)) (q (w 0x5e60bc89ff0546 0x1382151ce591401 0x19644c9819308b6 0x200c7aa8623204e) (w 0x132e2dc8eab13d6 0x64c22d863509c1 0x27a408180b289c3 0x264c0a5814d1dba)))) (q (q (q (w 0x82c265812909c2 0xa8c75585c313d6 0x2ca265c9ff02f2 0x27a45c984491906) (w 0x4d40d8862f1c3e 0x27c42f789eb0416 0x6c675581070b86 0x128c22487cf0f81)) (q (w 0x27ac10580b30526 0x31cc4b88eab0b86 0x138608381b11326 0x2cfc54080471275) (w 0x1484023c89b11de 0x186c27084751262 0x27b42fb8c7312e2 0x17bc4f5820b13f2))) (q (q (w 0x3aac08385c313e2 0x11a270c1b11326 0x186c23a89310a46 0x792023c5ef0416) (w 0x27a20d7c1e7035e 0x6bc224848d05de 0x48408d88bd0182 0x27e44f6804712e2)) (q (w 0x198c2af820b020e 0x65c3e783f6835f 0xa4c251844903ce 0x3b7408e89710182) (w 0x198c0d780b30246 0x6c44c984e1204e 0x170c4f889eb0416 0x8a20cbceab020e))))) (q (q (q (q (w 0x11c0d6867b0a8e 0x82c4fc89ed0c36 0x170c4f885ef13d6 0x20a441e8eab020e) (w 0x24c2023c83111ee 0x6be41484e90c2e 0x48c290804712e1 0x27b40d780b30452)) (q (w 0x27ac01589f713f2 0x3aac08385c313e2 0x320c30b8c12808f 0x6c63b980b30452) (w 0x79e173850d1385 0x1ff4278802306f5 0x79c72f8b710186 0x184430b82c90952))) (q (q (w 0x22442f0844f08b2 0x280440787730362 0x4e4097819713d2 0x5a40b781290276) (w 0x27c42f785c3008e 0xac4fb89f913da 0x3aac4f5820b020e 0x11e0bc89ff0996)) (q (w 0x65e755820b13d5 0xf1c1b88c7d1a9d 0x11c5c141b18f9e 0xa4e2f08a008453) (w 0x264a1bac3750165 0x2fe44b68a010cc6 0x186c3b683c713d2 0x16bc2dd8ebb204e)))) (q (q (q (w 0x3aac4f589ed0b8e 0x65c311802b13ee 0xfde05983f30bde 0x11d610584e902dd) (w 0x11d416481e70951 0x2dc42948aa50226 0x113c22c86110c2e 0x28041f687731122)) (q (w 0x27b409a89930cc6 0x103401589f713f2 0x3aac4f5820b0abe 0x3c6c45e41e78bde) (w 0x25c429487ff0086 0x42c08881130c2e 0x79c7798b931d76 0x27e44f6820b0bde))) (q (q (w 0x3aac4f5840d0c46 0x438c1c441e78abe 0x128c254830b1386 0x1dd43088c028593) (w 0x16bc2de81e687db 0x171c2dd90270b8e 0x11c0bc89ff07ee 0x15da0f3c22913e2)) (q (w 0x7ec1fbc19109ee 0x27a2265c5ef0c5e 0x132c30d896d197e 0x27dc4f680b307e6) (w 0x3aac4f581fb0056 0x27ac5f782a28997 0x132e4c984cb1d56 0x27a44518e510781)))))) (q (q (q (q (q (w 0x16c6d98bc7128e 0x160c28e870500b2 0x140472c85911402 0x22f43ab90270182) (w 0x3c6c2e383f9194e 0x132c0bc8eab13d6 0x11c11489f103ce 0x3064ff861b12e2)) (q (w 0xf1c4f48bf90545 0x2cc01589f70eda 0x30475589eb081a 0x65c4ff822913e2) (w 0xa8e1fc90268183 0x138637585891859 0x1124274c7cf1e8d 0x10342f08a0105de))) (q (q (w 0xa8c2f78eab13d6 0x27c402384cb02f2 0x65c4ff80c10452 0x27a424684e885df) (w 0x10342f08a0105de 0xa8c2f78eab13d6 0x132c060819702f2 0x8a44f889ff008e)) (q (w 0xbf41078e2085df 0x5041cf895105ea 0x112481689e90ea2 0x13a40d887bd1aa2) (w 0x27e44f687150f9e 0x132c75589eb1362 0x6c440783f68363 0x17bc17780b307e6)))) (q (q (q (w 0x3aac4f589ed0546 0x79c01589f702f2 0x27fc023822913e2 0xa4a023c1970182) (w 0x99c4f885ef1cb2 0x8a40608197008e 0x1f7a023ceab13fe 0x1d0c61a40c18246)) (q (w 0x48e2058927040a 0x44a20bcc48d0f81 0x4444e141978fc6 0x10d405941b183fe) (w 0x8a612d80b283cf 0x2ca127c24f0165 0xe74059425b8732 0xa4e55b80b284cf))) (q (q (w 0x2ca151c39b0165 0x10a405942ef878e 0xe661cf80b285eb 0x2ca1cdc3a10165) (w 0x2aec059439d9606 0x49e1bf8126873f 0x2ca08fc11f0165 0x47405941198232)) (q (w 0xe561ca80b2823b 0x2ca092c1250165 0xf3c0594397872e 0x95612a80b28743) (w 0x2ca1e2c3c50165 0xdcc059437186e2 0xf1e21180b286e7 0x2ca1e7c4250165))))) (q (q (q (q (w 0xdfc1ef43f39616 0xf6e1bf83da87bf 0x9821ebc37f07ad 0xdfc134426186fe) (w 0x98e1bf826284d3 0x2ca1fbc4390165 0x31840594423886e 0x10a664080b2884b)) (q (w 0x2ca21acac30165 0x2ff4059443798a2 0x132e69b80b28873 0x2ca274cd0b0165) (w 0x23a4059450198fa 0x14865ff80b28a1b 0x2ca291cd2f0165 0x34a4059452b9a56))) (q (q (w 0x11161bf84448aef 0x2ca2c1cd830165 0x2c2405945c392b2 0x189e59180b28c1f) (w 0x2ca330ce470165 0x95c059467d9cee 0x1a165c080b284af 0x3ce2347cfa30165)) (q (w 0x3a0c05946ab86fe 0x1b267c880b28d5b 0x2ca37acc090165 0x2824059476f99b2) (w 0x1ece52a80b28f3b 0x2ca3e3caa90165 0x380405947d19eca 0x1f7e6b180b28fb3)))) (q (q (q (w 0x2ca407cb750165 0x41cc059483d96fe 0xeb61d680b290bf 0x1c0212fc25f0165) (w 0xdfc1be470186fe 0x22161bf88ac86fb 0x439a448cd810165 0xdfc25f48ad86fe)) (q (w 0x22be7f880b2897f 0x2ca45ec37f17c9 0x41dc05948e99f5a 0x55e0ab80b291eb) (w 0x2ca482c9850165 0xdfc7da49139ec2 0x24fe71d80b2924b 0x2ca21fc37f087d))) (q (q (w 0x2ddc059427d84fa 0x253e68380b29293 0x2ca238c37f08e1 0x10405944938926) (w 0xdfe1bf85fe8083 0x2ca194c3290165 0x38dc05945ff9f4e 0x131626280b292a3)) (q (w 0x2ca4accb7b0165 0xbec059495f936a 0x6d60da80b285f7 0x2ca0d1c1a30165) (w 0x1d8453a40b38182 0x1e7e3cf8a6e8183 0x25b60a4814311b9 0x43f24b8c7731791))))))) (q (q (q (q (q (q (w 0x22ba4c2c015001e 0xf1c1cc48af907a 0x17bc5e543c786e6 0xe4e2008392930f) (w 0x6d60da81e3086d 0x105402280ab1025 0x4541c48165039e 0x186c56e8bd28157)) (q (w 0x78e78d8f9c822b 0x2274568882b0375 0x42e472f41bb9132 0x21c445d81bb1b12) (w 0x184c2f7862d040a 0x278c88644158c32 0x397c430843b0fee 0x42e483f8d5d089e))) (q (q (w 0x105485990231b12 0x10562f7862d040a 0x23dc4128f211c85 0x209c41890231602) (w 0x443230cd07f2172 0x8ac54c49938212 0x36246db84491f9a 0x380c54783fb1952)) (q (w 0x17bc52f8a9f1eee 0x19d433c8f210c26 0x23dc5568e691556 0x209c41886191752) (w 0x297c54f81bb1af6 0x37a20ddc5ef1326 0x114c2cd46138e82 0x2e4456d83c28b37)))) (q (q (q (w 0x1866272910a8787 0x26c678d811b0a59 0x26d655687891351 0x238e00b8da111c5) (w 0x27067a68f1514c1 0x7647a988bf11c2 0x238e47185b91ae2 0x36844718dd30795)) (q (w 0x28fa471c5b905ae 0x2a743f681e90206 0x169c7208b1f0d06 0x238c6e98a290c8a) (w 0x1dbc01e81291536 0x16e450b8cd71e3e 0x19166e9864513a6 0x3cc4708dcf0a39))) (q (q (w 0x142427e8dfd0b8e 0x16e4582858f0c96 0x142432283ca8a13 0x3bfc49243cb9b42) (w 0x163e2dc88030a13 0x179a322c9c1117d 0x285c0a8889312e6 0x238c2dc82d785ae)) (q (w 0x224c00c464b9b42 0x224e6d080f3160a 0xf2c0ec86ad0c89 0x192c327858f1e92) (w 0x169c57043cb9126 0x16e41e5811b05ae 0x16e42e38da111c6 0x1fb41ad8ee885af))))) (q (q (q (q (w 0x163e30a86428797 0x1772321c2131a81 0x2c045688ba51abe 0x192e1738f9e8c8b) (w 0x1ef2266c59d0999 0x178a449c7850cae 0x3c8445d48e39ee6 0x25ce08981590fee)) (q (w 0xa7a4e0c2d71445 0x29e24e1c3650816 0x9cc62349c59cb2 0x1f5c1a584bc93a3) (w 0x7c60f88b8c93a7 0x29d24f1ceab1471 0x3aac53a49e99e9a 0x1b4c3cf843093d7))) (q (q (w 0x1d7c3cfc9f10eb6 0x29ba4fac34b13db 0x29aa4fbc70f1e2a 0x1d842f984e3141a) (w 0x1f5c38789f714da 0x1d6c06049f79472 0x17cc68d8a6a8183 0x27dc3eb835b0182)) (q (w 0x1f5c39d40c19472 0x17cc2d38a6a93ef 0x23dc4188fc093f3 0x82432d8679133e) (w 0x16ac2ce895b1c52 0x27fe79a86230b0a 0x27fc53585a10671 0x1e7c3b249ff8f86)))) (q (q (q (w 0x27e44ff847f0ecb 0x1e7e4f88a230fae 0x27e44fb871713d9 0x1e7c4fb49ed93ea) (w 0x1c5c3b2479f93ea 0x28e406089ed0f3e 0x304086875c8183 0x30651c89eb1472)) (q (w 0x39e467b8cf11c51 0x28453b475d8432 0x119c5df84ab0632 0x371c3ae899f091e) (w 0x17cc53581ef12fa 0x271c7558a750ec2 0x1d6c67540a19446 0x55e10c81568633))) (q (q (w 0x86620c861b1261 0x37634480dd0e75 0x49a0e1c1c302c9 0x17343a985bd1e96) (w 0x52255c4e30b8a 0x1354494807f1f06 0x329c3a985bb0d56 0x138c86e85c503be)) (q (w 0x164476041df8956 0x13542e244ab802a 0x138c0ef827d21ba 0x12ac2ce90e08d13) (w 0x97c3a9860e8957 0x138c255868884bf 0x1afa0efc1df04be 0x17c44fc425f9752)))))) (q (q (q (q (q (w 0x1fac2478a228c1f 0x138c56281de891f 0x16f42dd84a483bf 0x1a260338d22894b) (w 0x14dc29d90210639 0x2c04568862d0276 0x1aae33186a0863b 0x3e1a3a9cb9d0f7d)) (q (w 0x1d7610084190222 0x28ba3b2c2c70951 0x4244df479f966e 0x434a3f5c82b1af6) (w 0x261a494c9bf0876 0x2d124c3c5ef1cae 0x26fe5808ad10c5a 0x1ee63bf87b920b1))) (q (q (w 0x84c4f5c5a70d05 0x27d610b868293db 0x27c24fbc7d51e65 0xe624f8c2d71e26) (w 0x25c71042298452 0x182c29c49f98d92 0x182e32b87851772 0x36724ffc6110ce9)) (q (w 0x27c42164a018c6a 0x10b47a689fc885b 0x27f4659804693e3 0x11e4f889f3085a) (w 0x10b604b811f037d 0x132222bc2c708ad 0x12a2264c563081a 0xbc2068c0d101a6)))) (q (q (q (w 0x3aac55645639032 0x27c616b8a791e26 0xdfc2de842b09a9 0x25bc2a98b61168e) (w 0x344467d87cb190a 0x27745ab841f0c4e 0x10ae755877f0fca 0x10ac78984990181)) (q (w 0x12b2215c2d713e2 0x1dc7d4400b8016 0x8843d68965128e 0x4ec5eb863f08ce) (w 0x29d44b7900b2232 0xb5c21584990cd6 0x312426e87810ee2 0x41c3c684f905e6))) (q (q (w 0x1f94342874f0b8e 0x3c4c18c44ad808e 0x312427182d7095a 0x5218cc7e505e6) (w 0x134458f8d1b0afa 0x137418c88e906b6 0x1a14624878107e6 0x1f9424c82f3127e)) (q (w 0x29742be8f308633 0x402445e43f38fca 0x33ec19284be895b 0x49c3d080170962) (w 0x129430c87810b8e 0xf2c1ad8f310cd2 0x169c0f78b670df2 0xfcc2568b1f141e))))) (q (q (q (q (w 0xb5c21587a70fca 0x381454c43cb8632 0x123c7898701151e 0xe8c5078eab0142) (w 0xc6416b842b0fca 0x49a050c3cb008e 0x13ac52e8f3b1bbe 0x142c256874f0b7a)) (q (w 0x28486e8ee52012 0x2bf2050c7e50632 0x1ff41c3431988ba 0xbc5bc43cb998a) (w 0x44c03a8e1487e7 0x216c13a83ca8857 0x288a247c8a31062 0x1eb2256c0a103fa))) (q (q (w 0xce46f544b19b4a 0x41141e744bf8dae 0xc4c68d8df32072 0x322c3d780510e0a) (w 0x2c0463f8b911bce 0x226c36a86cf0862 0x128c3af8bdd1132 0x1d6c4e38a7107f6)) (q (w 0x12b451c84550fc2 0x3c9c5de405194da 0x1e843c08e291e2a 0x7a431180512202) (w 0x29b45b386f9163e 0x288c25f8a790fc2 0x30453c405183be 0xb0e16180468183)))) (q (q (q (w 0x13121e7c3d30735 0x9b447944318fc6 0x1b2476687de897f 0x1dcc76c44c5a182) (w 0x13e6657838c89d7 0x142e5c88caf1ef9 0x154e20c861b0f35 0x11a30ccb7d1db5)) (q (w 0x2f1402342bf857e 0x180c3a68f2c8f97 0x4fc5d246038cba 0x1f960ef8a7a827f) (w 0x3eda45ec1df16b1 0x19647db48e9971e 0xf463748f38cbe 0xf628285b91b42))) (q (q (w 0x271e3eb81a70981 0x2bea4f8cb730f41 0x9fc21b49bb9376 0xf141b8900f0772) (w 0xc6c2d280e493e7 0x39604d80b3017a 0x31cc67e871f0499 0x12561778494849b)) (q (w 0xeba38fc5a31a31 0xebe2bc80e70b2e 0xb3418f860d1fad 0x2cc0db8ae913ae) (w 0x151400880db0b46 0x26c4eb887e81b7 0x15141d780db01c2 0x38602f805901b7)))))))) (q (q (q (q (q (q (q (w 0x79c18fc099037d 0x1f1c05e8314875f 0x1b9432a848d03ca 0xdc41d1818f12d6) (w 0x7fc0fa87a703d2 0x194438f898483cb 0xc8c1928aa10c8e 0x1b8c14a8ee70916)) (q (w 0x7a4059431586e2 0x26445ce80990916 0xc541e0841d03ea 0x794371841d03d2) (w 0x2ca18ac1f506e2 0x26445ce848b0132 0x36a059c3710dc6 0x2cc1e0805b00c2))) (q (q (w 0x1b8c20e8991062a 0x7940fa81e906e2 0xa4c08c899c80b7 0xef4291883d050a) (w 0xf143e38b371672 0x7d41b881e500b6 0x144c0728fb680b7 0x26842468f8b09da)) (q (w 0x16c4bf89cb12ba 0x82c10381e906e2 0x37a02dc1ff03ea 0x3b9c14a80bd0106) (w 0x18682780970292 0x2ce08f86c90499 0x2cc3ef84370451 0x47c4e5837100c2)))) (q (q (q (w 0x27cc1cf4061a09e 0x413c2468061078a 0x1864bf895d1342 0x3a059ca97122d) (w 0x1f544fb86430f82 0x5240a180b30caa 0x7fc02d8061091a 0x7a4103820b03ea)) (q (w 0x26143288ed68167 0x3ec07f82311e5e 0x384667899d192a 0x2cc20e85931322) (w 0x7d40ff805b00c2 0x2ce0f482070416 0x2cc0c78a9712d5 0x7d40ff805b00c2))) (q (q (w 0x16e0f482070416 0x16842ae406198d6 0x3a9c4eb89d50146 0x2e7424287bd03ce) (w 0x19c3668d170e9a 0x1f54651815300ca 0x16c0f4870f134e 0x2b041cd406780c2)) (q (w 0xecc2458b9d086e 0x1bfc01b839a8147 0xca41b8857b086e 0xde00b80f3115e) (w 0x1c9427f8b530031 0x2ce00b87c50f0a 0x194400c82311295 0x10dc38e80b30c8e))))) (q (q (q (q (w 0xdc1da867d03ce 0x3cc07d88af0146 0x12641b88067002e 0x18402d832903d2) (w 0x19e0ff8804806f 0x2a8201bc061006e 0x2e7421684370e3a 0x267420e811f075e)) (q (w 0x53c03381f51322 0x18401b864d028e 0x268201bc05b03d2 0x3eda030c20b03ea) (w 0x75c4fc82b50b4a 0x3bbc70381b50f0e 0x413c04b811f18e6 0x81c105895d1396))) (q (q (w 0xdc030848d03d2 0x82c86540a380b6 0xde01b80a30167 0x16c0338c6b0165) (w 0x10743ea81308147 0x36e051805b18d6 0xe74475811f1d21 0x257428980991f6e)) (q (w 0x1f7c21b82070416 0x42047c584ed046a 0x36c030848d193e 0xdc0f483710146) (w 0x3c4c4cf403780b6 0x256202dc1f50b26 0x244c13384350292 0x16c0cd83710a8a)))) (q (q (q (w 0x28e105895c80b7 0x272c1b8852b0cc1 0xc6c2e180de81b7 0xee433087b3017a) (w 0x15dc1498097207e 0xdc406d904f023e 0x81c051820b1396 0xb204bc1e900c2)) (q (w 0x3382016c0bd0b52 0xee418d802d11fe 0x198206dc3710912 0x23fc4ee40df86e2) (w 0x26a206dc0db01be 0x36c47f80df83ea 0x36e02d81e9012e 0x36c10388ff12c9))) (q (q (w 0x1f4202dc09700b6 0x16e02d80370a8a 0x25f204bc1ff1311 0x7fc6e280db9e26) (w 0x19e02d80b300ce 0x19c04b8f4d0165 0x3714059405b80b6 0xbbc04b81ff01b6)) (q (w 0x1f843ce406780b6 0x4640dc40db80ce 0x15140dc40e18306 0x524775801481cb) (w 0x134426a85ca81ff 0x15140df809b01fe 0x38421680e5030e 0x2642a281be81c3)))))) (q (q (q (q (q (w 0x1d62070c0e1207e 0x43fc1f7801909aa 0x194c324809b002a 0x2dac05e83f5005a) (w 0x79c21b903f069a 0x36c07085ad06e2 0xb601b81e900ce 0x27c01c8ecf12c5)) (q (w 0x5247d78917036e 0xf0201bc8cf0a8a 0x31401b89eb018e 0x122421b403786e2) (w 0x258a01cc1b903ba 0x7a401c818716c2 0xe610380670a8a 0xe40a48f1b122d))) (q (q (w 0xb44678f0f006e 0xb6103806703d2 0x2d8434186490a79 0x194c52d40378a8a) (w 0x4c48b85ad006e 0x7a40168017001a 0x2a0a016c20700ce 0xb402d82ef0ebe)) (q (w 0xca487a40378416 0xb45418037215a 0x16c17783c50416 0x43cc19489a4805b) (w 0xf140fa80470da6 0x16c177802d01be 0xbbc01680df0ebe 0xf42f1402d80b6)))) (q (q (q (w 0xb5c54340378b72 0x199a02dc5f30073 0x3c4c5114067a15e 0x155c0ad89ae8137) (w 0x181c12183651c0a 0x28446f409f917e 0x3c4c53040bd83fa 0x31616b88dd1e9a)) (q (w 0x314063cf2311d5 0x3862fc83ec81b7 0x171c1058107044d 0x24c46d89bd081a) (w 0x1d9c3b68e590fd2 0x3144758d5511be 0x2602072c4d10b72 0x24b41c7836921ee))) (q (q (w 0x27ec105801b09f2 0x216c40689bd04ea 0x90c4dc89031926 0x11c303809f13be) (w 0x136426388b901ca 0x238445f80c511d6 0x36c4ee85b90056 0x278200dc4d111ba)) (q (w 0x36c4ee801b1966 0x394466401b89a2 0x6c3688cb3008e 0x36c4ee802b11c2) (w 0x6e46e88bf09a2 0x17bc755876314c1 0x27e00d80c511d6 0x3144758f250035))))) (q (q (q (q (w 0x40f4247890281cb 0x26e4379824313be 0x396447088db17f2 0x82c07289dd0056) (w 0x131c45c809f137a 0x17bc45f84d109b2 0x27e00d80c511d6 0x6c06285ed11d5)) (q (w 0x277472c89e481cb 0x26f207fc4d101ca 0x3aac08cc8df17f2 0x6c06288eb1aaa) (w 0xac470809f008e 0x3fc26880e513ba 0x273c72c89dc813f 0x462072c9e52026))) (q (q (w 0x1b4475580471aaa 0x314475802b11c2 0x27c072801b117e 0x1d84530409f89a2) (w 0x23ac00d85ef013e 0x3b8c00dc4e3018a 0x27c5ca9106813f 0x3d3447540e5919a)) (q (w 0x233405e80c681ff 0x2f4755896e817b 0x39429685390a66 0x3c4c659896e817b) (w 0x14cc29c852d119a 0x27c46e40c781ca 0x193419c40c7818e 0x4660a6896c81cb)))) (q (q (q (w 0x28a0a1c64f11e5 0xb640c540a3840e 0x56e36f847082a7 0xfaa0c3c2151999) (w 0x3d044af418b841e 0x6d623f89d2831f 0x25620ebc3710bfd 0x2ce412c41dd8466)) (q (w 0x79e2f78f9283cb 0x2fc207cc0f9223d 0x115463142298db6 0x6ce37781b28463) (w 0xf0a119c5ef0971 0x1dcc8844235881a 0x9662418d6a849b 0x1282010c6d10041))) (q (q (w 0x1f8c21042938ee6 0x3762d680dc856b 0x3d216cc4b3095d 0xd3c02340f58b76) (w 0xc8e1a88046862b 0x11a192c353008d 0x93c023425184a2 0xca61a18046849f)) (q (w 0x11a19cc35b008d 0xf540234343879a 0xd461e48046869f 0x11a1a9c3a1008d) (w 0xd1c023435b86ba 0xd161a28046868f 0x11a159c2b3008d 0x2040234087810e))))))) (q (q (q (w 0x1ee03d80468103 0x11a03fc07f008d 0xf14023425584aa 0x9fe13f804686bb) (w 0x11a140c281008d 0xa2402342838506 0xa1e14380468513 0x11a129c253008d)) (q (w 0xabc0234085810a 0xac61588046855f 0x11a15bc2b7008d 0x24c0234285850a) (w 0xaee15d80468127 0x11a15cc2b9008d 0xaf402342c18582 0xa4614c8290808f))) (w 0x99214ac2990529 0x2658532 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,51177427936563469212387987540404125700),(3,19949194611137382822494212),(5,100066162565253),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,108311694327940),(16,38387195256940211869229097),(18,515036253764817218455659315232),(19,10773132750418941878293),(21,2040039),(22,100609676443681),(26,846764701413228677),(27,139103120842914),(28,139652406165600),(29,14429757573),(30,1139532765945454754),(31,114859316620756203868667949),(32,59243416400315122732539956),(35,792724804889280552),(38,4685909879624235917343),(39,1013406683718885509),(40,9335065928873150455894),(41,4259907860301326860611455543664248167953219660),(43,38388006873149807692054560),(45,1144032511308800089),(48,123155906043937),(51,633902076238721659923882016926),(53,7637699731475139723399),(60,17047003262),(61,79723788034088),(63,9195020328),(64,79723788017704),(66,9195003944),(67,9731907624),(69,1491011),(73,136901613223976),(75,1116978477548445729),(77,117659958976566),(78,38388006945207401125904416),(79,118207298977924),(80,139103321989175),(81,123154966519841),(82,12618009845614873600022),(83,108313439240333),(85,126718214638977763584954337988144778451033393140322959314483576850),(86,3481957),(87,389300641935232441916208542080267184160785),(88,139101174423673),(89,123155771826209),(90,9961593115210722435078),(92,62870636662084321626095751),(93,4422080338314117699579800034803847),(94,869275001425002620),(96,117656200593472),(97,2576175538225075449395465035399212),(98,123704857116804),(99,80273342496892),(104,11806281034482084618249),(109,80273342496889),(110,9445804946160562086025),(111,1116979577060073505),(112,114852564986307396525064224),(114,1148541615004549206),(118,84628054342292522089381894),(122,9224371956379448156294),(123,38388006954214600514904086),(124,1017933926738600083),(127,1121476580557750368),(128,77078319199902630703136940),(129,38388006751547119590703126),(134,123708011634809),(138,314474552489441279634735104029),(139,1135037413527748797),(140,824246153117728854),(142,10000425012),(143,86321663090740),(145,37782510824075525559132180),(146,10000310324),(147,702643465285042229),(149,1787965338030366724),(150,13959757895),(152,140752589136017),(155,1787965339640979460),(158,3456759802611396243640586916833859183545827332),(159,124825059259460919339827231),(160,2535563673064448460008581669249041),(161,1004420928095117408),(169,8080543201829485658269),(170,117659959279767),(171,8301904129063323426868),(173,1711473419906539573),(188,1153061707037728927),(195,106113543577735),(196,8080498149338322731155),(197,923325345322639495),(198,968376734893375635),(199,1139516820946296884),(200,240188780772721991279255486486),(201,1441221704109490207),(202,1441187618913443871),(203,16980123821),(204,232751467765222564116929134614),(206,13023964316573926596628),(208,11806335077677747380245),(209,12349120564),(211,1148524020670759074),(215,382498151756759435198178190410558715895828),(216,11807303351597028188189),(217,477901982886594815883943747725),(218,1148524020469530799),(221,65967969625543085155113219779864035357),(225,84627131806909561951125512),(227,257522057164172480027539349524),(232,68627358568342417009362104317175578664),(233,125358687854692),(235,7121267465752837111860),(236,1876183),(237,13758783636),(238,90719642501172),(239,229),(241,1116979029250982008),(242,7121271975400315388054),(243,436896997979709460),(246,386578382959305066761281567924922548912145),(247,15101075613),(248,314474552489432272435614572573),(252,38388006850631808145678353),(254,139103321989303),(257,11806208975237504278545),(262,11806353092076122742801),(268,15385147560757058314260),(271,262462633466165444101101944862),(275,38385793119740276307656724),(276,33551455035463848864268334),(277,140204712976574),(278,17114603727),(279,1148524020469325969),(280,38386973832963681686052886),(281,4686035998007800348727),(282,15385147566805177770004),(283,10330573033781437038609),(284,7932964730244871258176),(286,11363433064927097757716),(293,8458074321168365905515481684746257),(294,4686036004053637832735),(295,95118829191208),(296,95118829854760),(297,125905692565544),(298,90718635196456),(299,9408708773485896532020),(300,510087820219872651512143593616),(301,846777896962129972),(302,106115153993780),(303,15237506057474526461990),(304,774711505958502453),(305,1026915284316102709),(306,1026915284114505769),(307,828760198978109492),(308,1026915284114505781),(311,17614360255194815450199064448174727207),(312,1859732),(314,10920940922624901677063),(317,59243416400319521383055493),(318,13154541620),(319,100617059360808),(320,96218475716648),(321,127005338427432),(322,100616522227752),(323,127005875298344),(324,127004801294376),(327,11363757335096324431892),(328,819750800901324841),(329,115464222261430136812830767),(330,1035923583015108649),(331,1035927981531652230),(333,14352044306644888641580),(334,7181353014),(335,19647332235249081641074710),(336,15503966423),(337,846777896961998900),(339,1441205211435089968),(341,2109588495873245323925044154474504),(343,101716034101288),(344,91820295004200),(345,101716705206312),(346,76473782525626025237815458),(347,101715899654184),(348,6789194543930004275240),(349,828759099600830504),(351,828753601908244520),(352,828759099600601128),(353,828759099466383400),(355,2150158271677774314969489882955825),(356,3568538477255042852988783921808678113652244500),(357,1806001728584532012),(359,1135012671562997812),(361,118211594215559),(363,1843415),(364,623991603678498999639901225117),(365,240188780772721979183956623392),(366,102266259734690),(372,9445881501853313941663),(374,11363685274753373151252),(375,136901614297140),(376,1207024624592855044),(377,139101174472756),(378,106115557072948),(379,105016045478050),(380,106115154288692),(381,139101174423604),(384,4611978784842451255318),(394,106114751766568),(396,11437373171306787676191),(398,1022576859423561586442282270724),(399,6936754982421794029713),(401,97318390079528),(402,11879686184),(404,106114751782952),(412,12953460776),(416,38387195256942410892484649),(417,136901614297128),(418,97318524297256),(419,11879702568),(420,10330573020586626433041),(423,136902151184424),(424,106115288719400),(425,106115287646248),(426,9371914363979785339006),(429,11879456808),(430,101717106917416),(432,114859316629765052390809620),(438,767554863178799545422083964932),(439,9445868003702574022853),(440,12282388532),(441,12550823988),(442,12013690932),(445,21104030006662124282079054351051431972),(446,75566202600099326507532341),(447,85771907293237),(451,1000352270494106844472881258528),(456,572005537026596895),(457,15089999660526313381934),(458,103916265185332),(459,101715899752500),(460,846774597487591476),(461,846777896022474804),(466,3800484176835083935785),(467,1040451373978804359),(470,9408979015302062006324),(472,19647258425752038678978582),(483,842263300809064500),(485,3568500369119495740125717051162949580197347334),(487,7121271964953813876788),(488,10330573033782376652808),(489,106115556941876),(491,864792845495894069),(492,12618144956902229598275),(493,1116994424628641845),(495,1116998273120665653),(497,314473646274736963220564008998),(498,2535541389237231524969841118445600),(500,126035017979635242799349786),(502,37782510954695860020543520),(503,1144052860663316669),(504,37781330218940160975044630),(505,118210654445701),(507,139100905775156),(508,1794196),(515,1711436584052023325),(522,21103644608692004916113431088352010269),(526,86871082803233),(527,140204712665245),(529,139100905906228),(530,846777897297674292),(531,103367843486944714203783238),(532,1121499673590530100),(533,26598581879524009644916741),(536,9334921797191058325556),(539,851275997957562420),(540,1121496923536261172),(541,10330573045876065042439),(542,3579060196456274501661),(543,623979814585573784367605579829),(544,1148544912465322129),(545,9408974489714014150812),(546,1135011021691519029),(547,3210012724991399206932),(550,11806479192865621934111),(555,3568289390562598732612826836184051238398541855),(565,38388006895682650980753439),(566,118479379190005248588890142),(567,311992928758686608703401328670),(569,869299742987010207),(570,1393940871747516481620580793547631532068470792),(571,8523265057949247488175),(579,1153045214363517087),(583,39553304301884672546185907291023925112483078209554),(584,38387453493360439627014173),(585,7084378487251285475380),(586,1148554809278128180),(587,1144019320927789214),(594,14161658060),(597,14631338119),(598,1139534415145738326),(600,314473645684251962642765398038),(607,160950945486661509220533534742),(610,5172529480954918044955637892317236),(611,80273342496835),(612,63144820480370397701593152072028954656),(613,1148524020133707828),(614,923344037020311688),(615,846777896961876020),(617,896305396087570564),(618,950348591616016516),(619,124804368744580),(621,178125984538633),(624,2535551293664240172732358511034385),(627,314474552489441284032781615133),(628,846777894210412596),(629,314474552489441286234153926688),(634,1144036915261579422),(637,15385052987364376748073),(640,828760199582089268),(644,945841693789429813),(645,1878116497361395765),(646,623979815286658157105034461236),(647,1035945575865442438),(656,1139514621251829812),(658,38388006895683748948852789),(659,14899929250),(660,15053020595190753755202),(664,38388006882169653008277559),(667,15237433991633413005350),(668,986377388634980484),(669,12618144956902162350135),(673,307041169708493862060008423452),(674,10537312308),(676,2576128492272046993798201084141572),(680,9371981930071911170222),(681,14020088505352818434077),(683,31133566403653505653219348),(685,138554371768461),(689,1783485376896278532),(694,4259615217133407014786686390476987362814967852),(696,1035945575193837702),(698,29319808829440770737152022),(703,7637807818416556556438),(704,131402243891334),(705,14094147636),(711,11602063193991935350354824634216382410221104119837),(713,14429691956),(717,292764215905869853),(730,11363649242107861958661),(731,15053034108739421585474),(736,314467297384812425589882609684),(740,136904230830144),(752,314474552489432276835808804896),(757,8191322758108935544991),(758,66527433597015),(762,519972560685161018099072178292426002579486),(766,15237452008780970213426),(768,8080520668986331078804),(769,1148544913002586305),(770,250090486259258411708183642120),(771,1026874047126208553),(773,9408825884118638370948),(775,117661770915929),(777,37782510954694210417598493),(780,968362990394032260),(783,269902968640626434001976442908),(784,307041169708493860410606764060),(787,140204712665140),(788,9445602264933595340945),(792,14093884496543895789647),(793,9334921799390081573009),(802,1022608292601703233373065371670),(805,13134550210374361554989),(816,6789203555527171481652),(818,14429634655),(822,886461786031288140784654999584),(824,77078282130749906077515828),(831,9335178524913900683425),(834,1153060609606557748),(835,633900261816902501809832304760),(836,896320791733747847),(839,84672462872628),(840,15436906723),(841,11363649245956354228265),(843,107599010100150317097787460),(845,28412966787176825496870919),(848,1148548762098712766),(849,7932987261437885997188),(851,7708107993881532259955217197867037),(853,9408911459111648346271),(854,14429495348),(857,1022570210552941657016003649558),(864,139652339056761),(865,571994494771515404431431712902),(868,77075551877505264414498868),(875,17114833101),(878,37783433305411993647620125),(880,13208422760010325221414),(883,2576123542324171682469133957726216),(887,7121303503895436451997),(888,1837536825003573292),(889,16711606324),(890,140754468315188),(892,16980385997),(896,139103723774005),(897,1135037413527748780),(901,4095636594410358423596),(902,1648386740299874350),(908,140751381332143),(912,1144045712428351662),(913,4686035992508765741087),(917,1387177408263913501),(921,1022608294668062850242853929047),(927,124825169939925362268364831),(931,3837386686477556441095),(933,7563957791726800871560),(937,77380661420844620061180066),(942,37782510927672061018415133),(946,435579043755362817560307727573784619073568),(948,12618144953603694714902),(949,76470978287233507569860753),(951,945865334027501620),(958,1396151622304178207),(964,38386863053417298377564180),(965,1144052860663316666),(971,38388006895680449608409117),(974,140754468184116),(975,631424380225563594487413801014),(986,1157563659545469103),(987,1157563659545428159),(988,9408979010905961848994),(992,1153061707037786271),(997,869295894293446696),(998,436899747228958751),(1000,9371774752391269875764),(1001,1148556458747240655),(1004,9408979010354259681332),(1006,3210026235790281318431),(1007,77075441242078467832651828),(1010,15033204832),(1013,8539907198078623305105032962375709),(1016,10330316304961767612424),(1017,1396185707164516383),(1018,31435318229693849606979601),(1019,1787965337157812228),(1020,1860020734655873062),(1021,1751958533056086060),(1022,1823994134176776196),(1023,1842008532686258180),(1024,20937491029981659904123799625613516830),(1025,14899929238),(1027,1769972931565568044),(1028,2150170653798176453410861072367660),(1029,3514653),(1030,3547445),(1031,846777895552704564),(1032,9408839382824301903924),(1033,19948751844240868136501252),(1034,239478005721007714291532738462482783696481508820926468),(1035,2150079032935904588249800676261892),(1037,3318029),(1038,3318031),(1039,3350799),(1040,3481873),(1041,3547409),(1042,106390158035981287140098077),(1045,3449113),(1047,3514649),(1048,3547417),(1049,3219739),(1052,3318043),(1053,3350811),(1055,14093884498192558989367),(1056,1148548761762881695),(1057,3547421),(1058,3383583),(1059,3514655),(1060,3547423),(1063,871611341004838072228642029584),(1064,11806479192864413949969),(1067,886468435123296014099766763527),(1068,3481897),(1069,3547433),(1070,1148544912331382946),(1071,139100570230836),(1072,1783483730447679532),(1073,14499618272979467206722),(1074,1819512527466643500),(1075,1842030525603495980),(1076,1032473428561901739074327486470),(1079,11252991316006586122306),(1080,14942340130748496445506),(1081,124826092304153396034289690),(1083,137454121574547),(1084,15385147558008749203492),(1088,240188780625143531241661005846),(1090,5192923314230155959449807045705781),(1093,3547447),(1094,126035128804232467466305562),(1095,15385134050510213914643),(1096,9445872472114070831156),(1097,1153061708313092311),(1098,1148544913472233662),(1099,9445602261083559821364),(1105,3547457),(1106,3252549),(1107,3252551),(1108,4686035998005652791327),(1110,7084410015748688412725),(1112,1261056276323024901),(1113,140204712902818),(1115,1153060606787821713),(1116,80273342496875),(1117,14610298737421724516418),(1118,1035951067718557792),(1119,1026900988382969956),(1120,864771401797632064),(1121,3691784822940294361216161908531254),(1124,869298643609600052),(1127,100615985537171),(1129,3449175),(1131,3514711),(1133,1143994578694602878),(1134,963850593599782998),(1135,819735405523927094),(1136,1035908187637710950),(1137,71335072965966209152745609),(1138,1139516819469754525),(1139,15238051006223510855735),(1140,8265123243003632222304),(1141,1008886589873487968),(1144,1148539963723579554),(1146,1153060604506030132),(1149,3416421),(1150,3449189),(1151,16711950520),(1154,140754199961652),(1156,3449191),(1157,3481959),(1158,38386604776479519527919636),(1160,11806488233050628382752),(1166,11806353092076257009681),(1167,1148544913673560226),(1168,136901412487222),(1169,314466089676631058707153936406),(1170,702644564997996597),(1171,4612235510912603635741),(1172,1012719580189832895337616187424),(1173,10872848518),(1176,15385147558008749203476),(1177,1134992872366907445),(1180,74961592138865116760277112),(1182,3137893),(1183,1204276),(1188,103366442246196),(1190,1761301),(1191,1148524020133584948),(1192,828762947891413044),(1193,15790975927630359339028),(1200,8449613206687204286623),(1207,1117012568181407864),(1208,4686035998005518549021),(1209,32154218092820564943416929650175900702134165979142),(1212,77075920911479125554020514),(1213,11437373174605322534943),(1216,14905446628855839596585),(1219,846835615589746799793427546143),(1223,3468280650071825096723),(1225,3468384250455507836947),(1226,126035128867289459990233148),(1230,711649014467035166),(1235,140203236532443),(1240,923326994590113926),(1241,114861087508177387602190381),(1242,5152346105344007353028597613240340),(1243,13208364209366676987945),(1245,38387896201690914952224790),(1247,124826276843654475745517590),(1248,123707272642614),(1249,19647332212729982784610326),(1250,136903559987286),(1251,77076142290418560287391904),(1252,1116968032187777040),(1254,9150242661430939549736),(1256,314474552710815711071929016361),(1260,140754603188397),(1261,980563370873363775201135149088),(1263,13134545706772720951337),(1265,136903559659584),(1267,7121240438657044947092),(1268,123709420404822),(1270,123709957595293),(1271,140754602811568),(1272,9445872512798282973304),(1274,1013431975908991121),(1275,140202833731774),(1277,1387177408666705956),(1279,106390084249006641771118624),(1280,1720444883153936415),(1281,240188176162233718429179961366),(1282,1071971074282225837),(1283,14056905430107952029764),(1285,5131964671117859730789843736862856),(1287,15101075615),(1288,9298194909241751044137),(1289,12987070831177165832221),(1290,2150098845719447346883892655210500),(1292,11806488200064608370720),(1293,49183545378064469805294304435057606662),(1295,779210706197250184),(1296,140754467790909),(1302,89464348029149190027550728),(1318,16845930644),(1328,1116972980930379896),(1330,32644797613767974040477737),(1332,84628312655266244783669256),(1344,106390084249003342296252433),(1362,1842020080779714564),(1370,29319845722925069865500692),(1372,8523364137141049639047),(1374,1720444885033271358),(1375,14093884498192558907423),(1378,1794244),(1381,28413003779752411122548744),(1382,1540284404713701407),(1383,140202162667727),(1384,3383639),(1385,3383607),(1386,26598655675505854201905160),(1387,26598655675514100539113492),(1388,14093884498192760234015),(1389,3416445),(1391,309521885785522518650746675232),(1394,130857387319462),(1397,1387141674538803220),(1398,13023973324872827199510),(1399,12655038443398636167190),(1401,12617996333166656643094),(1403,2056340),(1404,19647258416744840498020384),(1405,1396149973036736534),(1407,1022569605757963434224976732191),(1408,3383679),(1411,14094147717),(1414,1387177408264028189),(1415,1387154319325175837),(1416,13208364209916567396422),(1417,2892061),(1418,140204712665276),(1419,9150310206077084893214),(1420,37783433323410446352719904),(1422,26598581888537805700907028),(1423,17181712606),(1424,2576140869556192473976843096408108),(1426,7674624745370176069774),(1427,314473646274705433077383626784),(1428,77380661335267430309839007),(1429,26598581879528957178724372),(1431,62870636590030026458628232),(1432,9445881521097653362847),(1433,1117019159478968419),(1435,9408668240540568117398),(1437,240188780772721991280061104160),(1438,3514721),(1443,1720525),(1444,9445881514501657575622),(1446,122060220391559),(1447,9150553421901131186296),(1448,14093884496543291547703),(1450,2810177),(1452,8486529217774857560160),(1453,139646433239129),(1454,2629943),(1455,3579082729298288107551),(1456,1679508),(1457,1010196854899879905402200621122),(1458,9445868003702573760684),(1459,17181712544),(1462,1153060608666992819),(1464,262470492037476332793191841836),(1468,14430011540),(1470,968383332164452484),(1473,1761428),(1476,37782916774043986040168465),(1477,2150190453584585897409895756611588),(1478,314474552489432272435614580767),(1479,13758939272),(1480,3416373),(1481,232759326963686727465188900884),(1483,1040449724644516002),(1484,13758603411),(1485,968374535534575763),(1486,1148522920622260386),(1488,4686035992508765700127),(1490,124825059259460919339827222),(1491,15503909014),(1492,3383655),(1494,1720444883154198590),(1496,232759326963686727465188958230),(1498,1071980420332527792),(1499,77078282337941328869294242),(1501,3925099952609621029030692009565788943832842268),(1502,126458199482470),(1504,703187724824897537175839735820),(1505,101166009729078),(1507,4685968444013389815863),(1510,1391681012522254396),(1511,37783433282875301464145940),(1513,14020097521897922011165),(1517,1445725307562344510),(1518,38386863053417298511839264),(1519,4685909879623765975069),(1520,2629929),(1521,5152286701149998147341654684778638),(1523,314465182133594509408584589334),(1525,13758922888),(1526,1679496),(1527,4686035998006323879967),(1529,3247018799279936634899),(1532,4685936918815998222391),(1533,1441220604597764125),(1536,14130777965446639697951),(1538,1387141674270367780),(1539,1540279456911376403),(1541,103367843486943064869191750),(1542,9224385467181551575197),(1543,950363987329343654),(1546,38387896273750158593155101),(1547,9445602261633315627165),(1548,1126024165750956215),(1549,1144019871287582878),(1550,2810167),(1552,1720513054888411198),(1553,38388007003754196415979542),(1554,1540282755513507859),(1555,255035295425001063863829135382),(1556,1711437685778513980),(1557,1387199398496583700),(1558,309517654397557393561750044704),(1559,8301904129064732737693),(1560,240188780772721979184090939424),(1561,140751247114413),(1562,19647332235247982129446932),(1563,9445804942310728138925),(1564,140753461969069),(1566,138552827412601),(1568,1148555905367113890),(1569,37783433354935644885319712),(1573,126035128835757662777286697),(1575,846763051944345621),(1577,77077212197062438848536726),(1578,10330613578822467108881),(1579,127008023117960),(1581,14093884496542821785631),(1586,1769950940997263366),(1587,126034501659974902866935813),(1588,869298643609600157),(1590,38386973837479376276873269),(1591,981902929958592674),(1592,141303955308668),(1593,140202430685341),(1595,217903743264660562530921611272),(1597,10957834409676634619940),(1599,15237582613718174720022),(1603,11437445230550092947487),(1604,105563586043937),(1605,1720444882952634419),(1606,1720444882952609847),(1607,257518126310462717475057483784),(1608,12987070831177568550941),(1611,1148548761561579679),(1612,10330573028283878998023),(1613,140753461944496),(1614,2629913),(1615,8523251546600273862791),(1616,1396151622304055327),(1618,1153061709319880894),(1619,1286291),(1620,1441187618913329169),(1621,10330613578273650974737),(1622,945824577910268267328631742508),(1623,1720341),(1624,62870636662092569238446216),(1625,2072825),(1629,1013418780964036744),(1630,26598766378493792154206216),(1632,38388006873149807557795872),(1633,9408965508355497320607),(1634,10330573027184367370245),(1635,9298194966416557285481),(1637,846764701547470995),(1639,117658348609669),(1641,1607853794636169276),(1642,14026965129),(1645,118210789040275),(1646,9150553435095270719608),(1647,13208332683068297371689),(1648,9150409306713055330424),(1649,126035128867289459990429732),(1650,896317493198864519),(1651,314470321470415540720478142508),(1652,11806479210458210877493),(1654,38387896201692564555038751),(1655,140752857964720),(1656,140752589529248),(1657,77378373745326614956466321),(1658,11474771087354705494054),(1660,1396163716931960851),(1661,1139516821281816738),(1663,9334921797192467628192),(1665,139101174349986),(1666,75564874335441879613825181),(1668,15200572009439448866836),(1671,7261974179330826700152283356323872),(1677,140753462108336),(1678,130302598029444),(1679,66527232188457),(1683,12617996333166656798751),(1686,9408965504507206557855),(1688,6936718953624775065733),(1690,3984960646211910934569),(1692,8781650092015765151889),(1693,1148544911525945506),(1694,122060220809351),(1698,1153061708312854707),(1700,1720444885033402430),(1701,127008693616775),(1702,4686035992508765798431),(1705,14093884498192089202719),(1707,11437373174605322436639),(1708,9408956492909435781240),(1709,138003139313814),(1710,10330573020586693599237),(1712,106389051208818866430148639),(1715,1022644862607760086704482541600),(1716,1139531116677685405),(1718,4686022490505305563183),(1719,126034501659974902867107860),(1720,118211594346631),(1721,7932969247590541836447),(1722,170428463505427),(1723,136354073288824),(1724,4685909891719199383600),(1725,8052809885671291033511787118174226),(1726,846789374361613980964590379047),(1727,124824837894019089818902550),(1730,108202698242201285109932073),(1731,108202698242202934377373737),(1732,11806353092076257116189),(1733,9150589481488032718968),(1734,1117010917370093688),(1735,1441187618913361937),(1738,7674638256169058181253),(1739,9408708775685859311775),(1740,10367493556174091345942),(1743,1396149973036736543),(1744,1761485),(1745,309514328670817699280869122077),(1747,140203236532400),(1748,118211594150023),(1749,1711436584052072507),(1750,1616826354777866278),(1751,1720444884831576111),(1752,250093207633638145530783834134),(1753,14093884498193632993367),(1754,968389381894627487),(1755,32039854998555396720312336),(1756,127008492937426),(1757,4575283464424686755886),(1758,38385793119740276307787798),(1759,342311506240749574),(1761,9445881522747390484639),(1762,123709488029855),(1763,963856087936049173),(1764,1013430326641557663),(1765,1396146124343336982),(1770,14020088505352482988085),(1772,178126320082948),(1773,1148544912532709552),(1774,13134568226422474448964),(1776,32038895664264827327799312),(1777,9408956494009484279928),(1778,210015244607582),(1780,37783433305411993647718429),(1781,17114603742),(1782,389329884951174371177438968872876080545810),(1783,14020088513049668321325),(1784,14130777953351474946080),(1786,66527232196649),(1788,19949194611138482535448580),(1789,108312969494662),(1790,13960265861),(1793,17114833084),(1794,3800484172986658922518),(1795,1148555359436914878),(1796,10920940921525859852293),(1798,38388006873149807557607455),(1799,257518126310462717475057467400),(1800,140203236311206),(1801,945892580172075521807861014560),(1802,26598581879521260597313544),(1803,968363538605678655),(1804,257511175503508768520681955336),(1805,1396146124410372127),(1806,140204712927439),(1809,38388006873149805678551069),(1810,9408839382822892593309),(1813,28413003779744165188075540),(1814,14631444613),(1815,77378373745326616365891759),(1816,9150589481488435372152),(1817,614081130122138649675026276472),(1818,421967749342159459622661963987299036446724),(1820,1765480330611507246),(1823,1148554258850832504),(1826,38387453479834795660148768),(1828,74961333834901890245099640),(1829,127007552839815),(1830,13288743047),(1831,314466089824209518744547098646),(1833,15503843494),(1834,1720444884026613847),(1835,1540281106246066207),(1836,2089209),(1837,871539107576435633693263134737),(1839,14905541226988472623148),(1841,8228216242957416915008),(1842,1391629878520086536),(1843,13208337187768711503919),(1844,106390084249006641569603613),(1845,106115355779234),(1846,4686035998005518434333),(1847,29319919509901364703690760),(1848,125731864331660682236395552),(1849,9445602263833815261329),(1853,1148547662855405744),(1854,309514328670826706480123846678),(1856,2576128491667288936085707345477676),(1859,1720444885033402462),(1860,118211594543263),(1863,114362498031749),(1866,140754603188429),(1867,4686035996356385349663),(1868,29319698045375946273562646),(1869,1720444885033271343),(1870,140202431144134),(1871,140203236540614),(1872,15235317908),(1874,14020088513050138124341),(1876,139654687866976),(1877,2040001),(1878,140202431144086),(1879,1035950524204638342),(1880,31435871735624143372476457),(1881,102266460979345),(1886,38388006895683748747452445),(1887,140752992198832),(1889,15101075616),(1890,17114800312),(1892,4549891086257631877541269697154801142233038865),(1893,2535541389237231524984684995149846),(1896,140201625657503),(1898,106389051190802268360810527),(1901,14430027926),(1903,314468205850267250514920595478),(1905,1761476),(1908,140753327890608),(1910,118210789040263),(1913,37782510941183411803652118),(1914,106115288719412),(1915,140752589668512),(1916,10330573045877675646984),(1917,10330613578273650876436),(1919,1720453),(1920,314474552489265612859512143894),(1921,127008023117957),(1924,17114521807),(1926,1153061707239112879),(1927,123708950970527),(1929,991319),(1930,8121016421),(1931,824256599484973119),(1933,1286277),(1934,16980386014),(1936,12986944728738331992096),(1937,991329),(1938,8120967255),(1940,140203236540623),(1941,1396185707164639263),(1942,1148555359436914881),(1947,1607818055877165076),(1949,1153060609606557853),(1951,8120999977),(1953,4501446954581060010003),(1958,2040033),(1961,1761413),(1962,118211594543254),(1963,1022613434336582954025738379295),(1964,13134550210372281212969),(1965,15101100168),(1966,2576128490155799620174094440783916),(1967,36875853429412795251048468),(1971,936844939492425863),(1972,1441220604597739537),(1974,13893157000),(1975,1040432129908023431),(1976,8523395679382683246727),(1979,17114833125),(1980,140202833338525),(1981,16710893635),(1982,1387141674270367764),(1983,1144037465621373086),(1984,19647332235249081842401300),(1987,26599578035236885074542612),(1988,15237433991633413226566),(1989,9408663734191356371094),(1990,11806353092076256960529),(1994,12618126937555850543126),(1995,1076486769141743812),(1996,8486529194685113376822),(1997,936861435589664925),(2000,139104060186781),(2005,10330573045876870340637),(2008,1859789),(2009,1468229559052197894),(2011,1008926177124515936),(2012,138555176222816),(2013,15101075601),(2014,9445602264933595324561),(2015,1022632168259496368033604354070),(2020,11363649242107862130708),(2022,7261974179028521453763783190454304),(2024,15369691284),(2025,119687567288493311217205314),(2028,14905446628856175190060),(2029,11474167580812160262173),(2030,1022421581635739802),(2031,123708212650120),(2032,1396163717401862197),(2033,1711436585125814331),(2034,2251609936497299083896645445173292),(2035,93091014645392451370721300),(2036,11363649248705133256724),(2039,257518126937683543927755554833),(2041,15089914069593136472110),(2043,14020088513049668362285),(2045,2150190453584401461496005454520324),(2048,115461676867485035196833886),(2050,139103254282336),(2054,141304223498304),(2056,1153061709118496958),(2057,15503483006),(2058,1445724207111176252),(2059,140752589668557),(2060,98530332310453589293457414),(2063,140751448440943),(2065,84931724737819969954897952),(2068,13134568225872583925796),(2069,9408979010354259681437),(2073,72240992360238507778736264),(2074,13134550211474074664996),(2075,10330573015638220087303),(2079,860288145685758111),(2081,633901771793504323591621427362),(2082,11363649248705133297709),(2083,1017936126030790834),(2084,869299743725289634),(2086,20771337599841348607198328976205774877),(2089,10330573033780631748628),(2090,37782658519626953905217568),(2094,127008761045158),(2095,9150598493085333971064),(2096,28413003779749663887056916),(2097,9408956492908697215096),(2098,141304223694912),(2099,589329277412942559915836440584),(2100,1035937327917416615),(2101,1873531533537984534),(2102,2089328377956747197197809147445270),(2103,77077433585028865186873501),(2104,172884213794315999365151217887529065201710),(2108,67102725648525156399890567),(2109,2150158270771006118245676664365097),(2110,60150848751903525773131908),(2111,11806488200064071442464),(2112,8523220018653901873302),(2114,10330573045877675646996),(2115,13135149190224514719780),(2116,262474421489161483201370275844),(2117,96717939678192776861974537),(2118,21103644531931259114139731069113540614),(2119,314470018906806646047871598609),(2121,4543700508048247943509575008264255),(2122,69822218365786218780942486),(2123,5192923331154859071525899773665367),(2125,8523251547150365376647),(2127,9445872513895646904477),(2128,32038674262801896899411984),(2130,6247232244784786599469680049668102),(2131,1153061709319626942),(2132,10330613578822467092497),(2133,13960265737),(2136,11437553330685716389941),(2137,97020982933966261701959712),(2138,1153060604506030237),(2140,11806208965891655467037),(2141,467979722856769426562849890336),(2142,14093884489946221633567),(2143,14093884498192760496175),(2144,7674633752569565028488),(2145,5030547669827696657812613565153400),(2146,9408978992213727133853),(2147,314465182133603519358027694100),(2148,633902378470284639525328380024),(2150,139104060399804),(2151,63473212966837899587181743815665393708),(2152,60147527910078256949411848),(2153,1842008535035191302),(2154,120410952949910),(2156,106389051217824415813468177),(2157,4686035998007800373303),(2160,13960249479),(2164,1148544911525994658),(2165,765084727195139066520700239894),(2166,614073573708567749238702841976),(2167,1130507972356915350),(2168,1035953273654157408),(2171,14942159966418610831366),(2172,12618036868861905264647),(2177,16711139452),(2182,3468384250455507763219),(2183,51177428023221085793878941840464576518),(2184,1000352270494106844473351045152),(2186,846764701413154949),(2190,38387896215218208723443743),(2192,37782879934618826499858473),(2195,14093884496544365289527),(2197,14899929286),(2198,15975276707141749227537),(2201,1157564209234059452),(2204,71335109796399012845584558),(2205,1040449725516660871),(2206,968375087236694163)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728058 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98a130c29904c1 0xa641ee42638532 0x22614c8088857b 0xf6a1cec29907bd) (w 0xa641eb439f8532 0x6ee10581ba8533 0x15b20d7c40d035d 0x18446b043a18db2)) (q (w 0x1aa417f8260875f 0xabc3b642618d4a 0x35141dc43b394c2 0x404c26986c4876b) (w 0xf0e46d84d70e1e 0x267446f84d31b69 0x15c7068cc11c2e 0xd441df43c5818e))) (q (q (w 0x26cc6f043c9850e 0x31a2156c2ad0552 0x2f0c1df84bb04fe 0xe8c1a8814d08f2) (w 0x3aac06d8a60879b 0xf5e1a884c287ab 0xf6e1038f692221 0x236a1eac3d51181)) (q (w 0x237c1eed0db1cb2 0x31447583d50686 0x1db404f88dd018e 0x20a421d83ca87bf) (w 0x396427d88db1136 0x22fc12186d117e6 0xac47083df04c2 0x135c00d88b9098e)))) (q (q (q (w 0x82c04f88dd0bde 0x31447583d5081a 0x185c7644261818e 0x1ffc43689db067e) (w 0x44c0858c650fee 0x82c20680e1221e 0x386674830b0bde 0x23ac1308f2514c1)) (q (w 0x31604f88dd018a 0x14540448eaf01b9 0x169c049851f1f2e 0xac062801b11fe) (w 0xf7446040898fce 0x23aa06ec0c71d56 0x2262e780dd0112 0x22446f80c51209))) (q (q (w 0x10a414a83b281bb 0x1e2c1f783b905aa 0x135429c87590f6e 0x3743f487cf059e) (w 0x22446f837105de 0xac063878d09ae 0x1db2044c0c514c2 0xf7c53040c78126)) (q (w 0x77c30380fe81bb 0x314530808901ba 0x3166d790a08113 0x422206dc0db0111) (w 0x251c5d640dd9e42 0x3b7c5f98543091e 0x2a4434682430da2 0x1bcc1a18bdf03be))))) (q (q (q (q (w 0x248c5188e4f0eda 0x39645578bf908b6 0x4d45518a63148e 0x2a6c7dc85ef03ee) (w 0xb0a07fceab0056 0x8c1c542618672 0x27a011c11302d6 0xc601882b7227a)) (q (w 0x290215bc3510f95 0x291a167ca9f1d56 0xad216aceab1966 0x2e9c6ad8a99210e) (w 0xad60ef8a8f13ba 0x3cc01780590179 0x277c26c8b790a2e 0x2f61218aab056a))) (q (q (w 0x12f215ac7811e75 0xd1c16e43b386a6 0x10344da43d5864a 0x35c40f143dd9556) (w 0x28bc1efc5b90b8e 0x26244a3888b1e56 0x15141e743eb97be 0xfbe08d80da879f)) (q (w 0x43c21fac2510571 0x336c0a780db1e06 0x10a6653897e8843 0x25740f981650222) (w 0x1b403f808702a2 0x22244178f3f0a3a 0x289409489a11e56 0x52c6fe80da82a3)))) (q (q (q (w 0x29ec2108151028a 0xd0422a83a48297 0x7ce79f8a7a82a3 0x16e46b883ef0b99) (w 0x42c1b4838a87df 0x23ac07985cc8717 0x3ce28d807f010a 0x2a1c7848e9d1f6d)) (q (w 0x50c51289a11d2e 0x3cc27284dd0d46 0x2e9c6dc85030c46 0x16e44e586d516b2) (w 0x77c53d85f114d6 0x11ec1eb40f38be6 0x2a14079875e87af 0x1ab413e88ea8843))) (q (q (w 0xde48238c6e84fb 0x17944758edb0d22 0x139426e86a3172e 0x10b62dc8d711396) (w 0x2df403f8e9d11d1 0x3c2478d89cb11d6 0x10d62f985f114d6 0x15145b083f91f6d)) (q (w 0x7640f9843488e3 0x10d62f88a6b1732 0x3eda23fcf1b0c15 0x29ac784847f086a) (w 0x3e0221ac9cb0be2 0x19742f4448988a6 0x3ab44e58c6f1f6e 0x12be72c8a828943)))))) (q (q (q (q (q (w 0xcbc0234435886a 0x141c14486ca8973 0x3a745a38fb68987 0x1dba263cf090b72) (w 0x16e44e584c70a0a 0x141402c8eda898f 0x12842848b8289a3 0x131c2dc84351b42)) (q (w 0x29ac2f884ae886b 0x164405d4435886a 0x19c11284970a6a 0x36c01b84d11b52) (w 0x63c6d08949097a 0x272c42f82f30862 0xde35685b9086a 0x2a0c0ef86af21e1))) (q (q (w 0x51447540bb8b92 0x9f20c7cb4d0bd2 0xc6c14844a1885a 0x14d47298ebf074e) (w 0xbcc01b806706a6 0xa842818435201a 0x29ac51d8ba704ba 0x29f40158a830be2)) (q (w 0x47436140378176 0xb042e38fb700fe 0xce43f9826b1ca6 0x251c36a888b06a6) (w 0xdc5428abf0ebe 0x10d454381431342 0xa8431185030b72 0x97451281df14f6)))) (q (q (q (w 0x2a0c2f88a6b1476 0xde05d8a7d0056 0x14bc26e83a704f9 0x29ac5d38503006e) (w 0x29f40158a830be2 0x24945c140378176 0x1dcc542900d056a 0x3cac44589470f5a)) (q (w 0x28ec512800b08ce 0x26841508623174e 0x2c05884208017 0x16742c881431f6e) (w 0x2e9c28182a10296 0x2a0c0ef8435150e 0x2e01b8a3b1d56 0x2c01bc1df21e1))) (q (q (w 0x2e51d8eab1506 0x29ac2f88eab1505 0x43c2005ca3b0016 0x137c5f540b1974e) (w 0x3edc6378f6c8177 0x32cc542414b9396 0x41f4776808884fb 0x49401d84388523)) (q (w 0x2574101897e856b 0x14742c885ab08e2 0x242c44c8d8509de 0x1b441d5888715a6) (w 0x10d4543845504e6 0x1bcc512813b0016 0x29ac0ef8a7b0d1a 0x80e063802b14fa))))) (q (q (q (q (w 0x242c2d5812d1b09 0xeac19e888712ba 0x24c13986d1184e 0x1bcc51284550eda) (w 0x1a340058435150e 0x1472096c02b14fa 0x1b442d583ab19ea 0x28c3b6809304e6)) (q (w 0xac53e868d025a 0x2a1c3798a2508aa 0x4b63f2800b086a 0x25740a5820f0e95) (w 0x1b44373832f067a 0x29f40058435150e 0x2ec0a5431b8056 0x268486a831b14f6))) (q (q (w 0x4a40b0815f0266 0x31c3798a25025a 0x188c29340bb8406 0x2a1c4e5841317ba) (w 0xac53e8273086a 0x9f400580b312fe 0x289410180c70176 0xdc54140bb8de6)) (q (w 0x128201bc6af0176 0x4b62dc8d7103be 0x16443c0913300cd 0x2f9c62b83fb0296) (w 0x188c0a181291342 0xdc53e8db9174e 0x16e421a8a871b42 0x17c4535812d144a)))) (q (q (q (w 0x2c05980bb1506 0x36c36a84c2806f 0x76449f8a7b16b2 0x104c60a875f0e0a) (w 0x25fc01b8a850ee6 0x29ac0968a250d5a 0x2a1c05d8a830be2 0x315a01bc00b086a)) (q (w 0x29ac2dc8db90ae6 0x2a0c01b84710be2 0x15147e890f10176 0x2a0c2f88a6b006e) (w 0x57461a40378176 0x2a1c033c455053e 0xdc1b2800b086a 0x2ec206827c8177))) (q (q (w 0x2ee54180370016 0x220c5c8828f04f9 0x2ec0af816315f6 0x10d454384551506) (w 0x63a05dc0370016 0x368478d8c6f0286 0x2cc6118a851ad2 0x2a1c4e5815f00c2)) (q (w 0x2ec01b800b086a 0x1d7c0ec8b588297 0x2d620aec0bb0542 0x23ac38281f30986) (w 0x3c6c3af87af03b2 0x222c4bf8947194e 0x2684099877d1386 0x36840ae86230286))))))) (q (q (q (q (q (q (w 0x2c21a8a8708aa 0x2ee0a580bb006e 0x16e40ef842d0b89 0x1db205dc0bb144a) (w 0x44c7fd414b8686 0x24dc1c786931fee 0x1af448180ad101a 0x147426c84ef13be)) (q (w 0x32a44ae85ab0a3e 0x1b4427d889b120e 0x1dcc206868d0486 0x32cc0ef8a8514f6) (w 0x2c01b8a7f149e 0xac53e8435150e 0x29ac2f88a830296 0x2b14255415d8176))) (q (q (w 0x38c17e826882bf 0xd6c0318069008e 0x18e00485ab1c9a 0x289409d810304f9) (w 0x10d4543800b02ba 0x2ec53585f11506 0x329c4754069806e 0x16ac1ad80631b2a)) (q (w 0x1a40f480a30166 0x11540ef8a7b074a 0xac53e815d144a 0x2ec53585f11506) (w 0x2c01b8435150e 0x329c0908088806f 0x13740a140699706 0x2ee4e585271dc6)))) (q (q (q (w 0x3b6a0a1c03307e5 0x1a44bf415d8a22 0x268422d875b1386 0x2c0308129150e) (w 0x3b8c0ae8147144a 0x134447584350176 0x3082034c0370286 0x222c3ac8623128e)) (q (w 0x144464386912256 0x289403480c703be 0x3b8c0ae814701fa 0x23ac05d89a108b6) (w 0xac53e814309a2 0xdc0058435150e 0x24fc47540698b72 0xd9403340bb8d5a))) (q (q (w 0x19c205842880cf 0x23ac0f980870146 0x2a1c01b803309c6 0x2a0c05d800b086a) (w 0xce2dc85c500d2 0x21447581470161 0xcc51281df03e6 0xce0348a83006e)) (q (w 0x1b4c4ae80a31c31 0x115403f807d04e6 0x17453e8eed144a 0x2a0c01980592276) (w 0x10d454385b900d2 0xce01b806d0016 0x44f41dd83210529 0x401202ec379028e))))) (q (q (q (q (w 0x2a140198a6b0be2 0x1a3436886bc80cf 0x77c41f8a7b0ba6 0x221c445890b128e) (w 0x115409d82730756 0x29f40058435150e 0x29ac2f88a830056 0x128a034c0670066)) (q (w 0xde446790930166 0x9ac03e808311d6 0x215465482a912ba 0x1b4412184fb1136) (w 0xac53e803700da 0x1bcc2068d4d1342 0x17c45418069144a 0x2c033803314d6))) (q (q (w 0x19e3f28435150e 0x1a60338087006d 0x329c4bf89c3127d 0x4ec03f808511d6) (w 0xdc00584550146 0x10d4543803314d6 0x2a0a005c06900ce 0xcc53585f10296)) (q (w 0x2e0058a2500ce 0x2a1a01bc3250585 0x2c3b040679cb2 0xb02058ca8300d3) (w 0x201c23640bb850e 0x3f62028aea818f 0x50e2ed85690bb1 0x51e1dc82f70575)))) (q (q (q (w 0x57622c87091a91 0xe001810b0009 0x2de05b8f1b0111 0x2c447438e671011) (w 0x1dcc3468ce70f56 0x1bb4123869882c3 0x105c3768cd302c7 0x17bc31690f8831f)) (q (w 0x1a641c2879883e7 0x1d143a088fb15b6 0x79403282948407 0xce4735835712f2) (w 0x19623d84bd036a 0xbd4464827f03ad 0x7961a8806483af 0x11a18dc0850a3d))) (q (q (w 0xa1415b425184a2 0x1c3c261438580fe 0xfce317813e874b 0xaea210c1df1521) (w 0x9fc1da4429849e 0x77c66343b58e2e 0x6d622281b4885b 0x1bf418285550e71)) (q (w 0x10e60ef8a92860b 0x2eda222c28320b9 0x3c06d446d9872 0x1654007c019002a) (w 0x269c19c8ddb1936 0x1bf439c40158e1e 0x49c0ed40198b42 0x191c00741db86f2)))))) (q (q (q (q (q (w 0x12866788ef70ca2 0x3c5a3874f0f7d 0x130e4fb87c30c8e 0x2542263c24f0849) (w 0x134e1ae8285029e 0x108e1ae8423098d 0x3a0adc15b1545 0x17ec2fe44c79d2a)) (q (w 0x2fe05f800e89ab 0x5f43bb836b07d1 0xcfc4368833100e 0x7941da8c6882fb) (w 0x93c01b41e588f6 0xedc17b82b8806f 0x1bdc47182c285ef 0x195c2df88f104a6))) (q (q (w 0xce44f78cef001e 0x1fc14b42538fae 0x3a14bc2c30576 0x120417487c11866) (w 0x1cf2174c7d713de 0x16ac04380e30ab6 0xba412980c9044a 0x3263eb833913de)) (q (w 0x3c2d5865b0449 0x3c3464d873b1a36 0x95c46484430e2e 0xf4c17987d713de) (w 0x394192801884a7 0x1b1c3a687bd0ea6 0x663ea870f050e 0x1f5c4498603001d)))) (q (q (q (w 0x2141e143b58e1e 0xc8c07443c380fe 0x34b2191c20f0132 0xb021f4c4450e9a) (w 0xed2221c3470506 0xce43eb870f1936 0x1f5470e84c6876b 0x2d241ea8c36898f)) (q (w 0x1c3c32a88411652 0x10a226bc7d5134e 0xee42428b9d07aa 0x10a61b8835d050e) (w 0x47e08f8d310731 0xdb422e846310c1 0x137e32d800e86db 0xeac1d4836b018d))) (q (q (w 0x40442368da6818f 0xdae2d387d50e1e 0x4362236c07d01b5 0x4c06d44ed8c56) (w 0xca006c017001a 0x2e6463740138be6 0x3478d847f16fa 0x34f43b785e2802f)) (q (w 0x3102019c00d0b72 0x1c3c70386a1088a 0x3cc3b04445801a 0x343af88b3085a) (w 0xf5a019c2a10066 0x10d43b040f38fae 0xce16b803287af 0x2492216c2871c21))))) (q (q (q (q (w 0xe9c0428cd51362 0x140c5d3851b0a2a 0xf5a1d3c00d09ba 0xce019864d1e46) (w 0x73c0e680f102fd 0x1d2c05f80e681e3 0x10cc7de40bf841e 0xd6c05f41cd8fc6)) (q (w 0x10d62cc800e87af 0x1b7c36d91270539 0x13fe13f8cfa89f3 0x140e1b18f171915) (w 0x141667390bd16e1 0xb2218bc317043d 0x20a44178b911142 0xc3442480f08593))) (q (q (w 0x1c242828e45128e 0x384c68740f1858a 0xb1647b890f128e 0x35dc4e483d712c9) (w 0x22cc36b8d58861b 0x1cb44f843d7801a 0x141e6bb8591219a 0x28bc113851d07f6)) (q (w 0x329c08389cd16fa 0x2ab45c18f1b07be 0x82c288c00d07ae 0xf472445139966) (w 0xf66d08eff1b16 0xf5c5568bdf1352 0x144c00685b91312 0x1a4407c45139966)))) (q (q (q (w 0x36840ec80f9801e 0x16e449281271eaa 0x148e20582268a37 0x25ba1d8c1330761) (w 0x2b3c23f81e316c2 0x14ae00685b91c7e 0x186c4c4852d955a 0x326a299c5131556)) (q (w 0xeec13f82b30e42 0x44c2a442b38782 0x115411381030a4a 0x22229cc20b081a) (w 0x14e45178d71119e 0x14cc5f789a91e36 0x262430b8a5f153e 0x144c55585b90c36))) (q (q (w 0x41c2448a2e8a67 0x25bc76d8b6119ba 0x2ab4567801708fe 0x342dc804d03f6) (w 0x7ee1b283b0802f 0x134416984b90951 0x82c5c8809f1136 0x1e4519828f0236)) (q (w 0x39640838343131a 0x16e45c18eff0eda 0x142c4a0428f881a 0x186c14743b196a2) (w 0x36a404f428f8a66 0x16e44ba89970236 0x3bfc0a586230762 0x10342dc85271706)))))))) (q (q (q (q (q (q (q (w 0xa3c5f7800d0ee6 0xeea147c5330c36 0x3481f82dd06ee 0x21d461580468777) (w 0x4a428e8c7f0e62 0x27c76d84d105a6 0x148c4c5811b16fa 0x41c6388a3106ca)) (q (w 0x3bfc3b3814b0c46 0x82c2dc85271706 0x14cc147847f801a 0x233c30c428f8a26) (w 0x2ab454c8021145e 0x26a45a7852b174e 0x77c78d8a8f002e 0x5e006840d1312))) (q (q (w 0x12e61218f3713bd 0x46c268cd7101b5 0x2fbc244898d1466 0x144e08385b9081a) (w 0x277c58c893d219d 0x26944cd89a30ee6 0x19640074523935a 0x144c2918e890a67)) (q (w 0x188c26c84dd1cb2 0x3b8c5c18eff03b2 0x3401585b90a4e 0x185c30880170416) (w 0x258200bc28f0c36 0x31fc68445138cbe 0x41c517812906ca 0x2e0c1ef8ba7151e)))) (q (q (q (w 0x188c1eb8aad03be 0x262400b8aab051e 0x148e54c82a11532 0x1b4434684d9038d) (w 0x2a3c0838a2f0b8a 0x148c0ef8b8307be 0x71e2dc828f1312 0x16e45c18509174d)) (q (w 0x136425c45238336 0x77c54785c50a7b 0x102c08885231532 0x71e14785b9038e) (w 0xac00b8cb31535 0x2c042814523838e 0x277c0a782d311f2 0x136404f8a310aae))) (q (q (w 0x3bfc65381510c46 0x342dc85271dc6 0x148c881894d1966 0x53e1478017038e) (w 0x71c0a8ccb30841 0x14f20a7c14f002e 0x262c4998ee30222 0xa3c0a781511966)) (q (w 0x5e29181c7002e 0x29ec3c485131341 0x53e7a68623081a 0x53c033cf4d00cd) (w 0x12e47a68a7c829f 0x2e0c26c8107029e 0x103401585271dc6 0x1dcc1d8414f801a))))) (q (q (q (q (w 0x3d341a18a87144a 0x149c3b68e590c46 0x53c006840d0b72 0x53e00b8cb31f72) (w 0x54611b8c9d1951 0x46015801100b9 0x3e202ecbdb0945 0x49c7aa81d909ba)) (q (w 0x3b8c5c18eff124a 0x2a0a07cc02b0b72 0x5e0a7801705ae 0x171a0a7cc1b1159) (w 0x1e3416a41c78a12 0x329c26841d9802e 0x8de2dc8eff01f2 0x28744548da91331))) (q (q (w 0x3aac2dc8a3b148e 0x3e4653809f046e 0x76400b85b91dfe 0x34d4510802081f3) (w 0x76620b8b708043 0x195c32e84dd001d 0x3452485271dc6 0x3e607c80171d56)) (q (w 0x171477f8b970a35 0x119c4dd42379706 0xa3e4d486350266 0x8de00685b9046d) (w 0xb4e19483511c5d 0x3cec3b888e5051d 0x29141ef8a2f001a 0x5c5419065002e)))) (q (q (q (w 0x342dc803c851f 0x2e440cf8388807b 0x4cc23388830332 0x18d408883651e56) (w 0x67e100803d1352 0x67c11bc237145d 0x3e414789891506 0x67c1eb8aac833f)) (q (w 0x1bbc0f0419f81f2 0x8440a281831996 0x2df42f441e1801a 0xa3e0068f1b03c2) (w 0x362c5cc89cd17d9 0xa3e78d8b4f051e 0x60c66581b3036d 0x6ce00682110236))) (q (q (w 0x25ba1d8c2110799 0x78c26e8f550312 0x35c41f78cdd013e 0xa3c4d488a9145e) (w 0x262400b8a451e36 0x2a0c55585b90c36 0x11e483c85ea813f 0x3dc454c8341145e)) (q (w 0x16e478d8b4f01b6 0x26240ef8a8f0422 0x38c400b8a450c36 0x67c555809f0b72) (w 0xdf204fc0f91506 0x1d443aa8d8b0ab2 0x63408281e1036e 0x46c0a288cf0306)))))) (q (q (q (q (q (w 0x5c5228211013e 0x2aac2dc861b1312 0x5e07c8a83033e 0x2b6c42c89fb0559) (w 0x20a44168b9111f6 0x186c78d8988813f 0x337440141059556 0x26a44548a2f020a)) (q (w 0x67c5558a83002e 0x624637410581f2 0x179c6b881e316fa 0x4147bf8f1b19ba) (w 0x5c4d488a9145e 0x1e9c2dc861b1312 0x3e4541819f1556 0x118c5b84017801a))) (q (q (w 0x434c58e8ad7080a 0x2c72082c1330a52 0x14a408290d3082e 0x14ac4c441058266) (w 0x2a0c0cf8aab0c36 0x5e07c8017155a 0x28605081fd145d 0x5a07cc64116e1)) (q (w 0x18244b7401785ae 0xeea0a2cf550bca 0xec40a683150652 0x19641d3418386a2) (w 0x2aa0c4c2a11b16 0x2e44417884702e6 0x119c44188890332 0x4441008f2b0c6a)))) (q (q (q (w 0x22ca055c13306ca 0x26a40558aad1ab2 0x297c54f8da1007a 0x2ae00681df151e) (w 0x7c71a808f1025 0x9e422e817302ca 0x6a40d6813304ee 0x202c4d48e1b1b3e)) (q (w 0x21f41748ad3105e 0x25c45868aad10ea 0xd940558aab0832 0xce452f8a9f002e) (w 0x344c481110402 0xefc27f84bc803f 0xd440a68479011f 0xd440474173801a))) (q (q (w 0x65c824408f801a 0x12648328339011e 0xec15c418d801a 0xd4419c8cfb04fe) (w 0x340c68cdd0102 0x41241db83f48077 0x3374040803b097a 0x41941a88339031a)) (q (w 0x5cc112800d0932 0x33fc19c849920ca 0x410a01dc00d06a2 0xadc45b827f2092) (w 0xd4419c85ab010e 0x6d40644081801a 0x2df426e831a8193 0x3b6c1bc896f1aee))))) (q (q (q (q (w 0x5346b98e8921aa 0x5ce00685b906a2 0x5dc2a381ed1b6d 0x11a40d481ad0c62) (w 0x45475e88431602 0x1dcc31a893b125e 0x3ca08ac41917a6 0x26a408a8aad0192)) (q (w 0xec555838502e6 0x2a6400f8a2f06a2 0xce452f8a9f002e 0x26240888a830402) (w 0xee0c4801f801a 0xaec112807b0061 0xd4414380bb19fe 0x28ba064c00d0672))) (q (q (w 0x2a0c01d80c90156 0x2ae201dc01f1312 0x8ec018838d06c6 0xd4414380bb0576) (w 0x24ec4068f7d145e 0xec555841917a6 0x44400f83b5155a 0x7e19c8a831312)) (q (w 0x344f887192169 0x7c219849920ca 0x2f347be40318672 0x2ae04282508077) (w 0x14b2064c28f003d 0x2a0c06489a91152 0xc60188aab003e 0xd443eb83b503c9)))) (q (q (q (w 0x3c6c49c40c9801a 0x2e6a079c5b91efe 0x337404481450236 0xe142dc80f31e36) (w 0xc451781830192 0x1034660401f803e 0x19d4264867a8063 0x20c456d88a111ee)) (q (w 0xaca064c829105e 0x48c4b8844906c6 0x3d5455587ef1b16 0x5340c4803d1006) (w 0x2f7c11389a9145e 0x2a0c2dc820b155a 0x44400f8a450816 0x4dc095846e822b))) (q (q (w 0xcfc067808d02ca 0xb9443087fb10d6 0x6a40d6830b07ce 0x226c414880b17f6) (w 0x2aac091821912a6 0x44408a87a707ae 0x297c54f80170816 0x2a0c00f8a450416)) (q (w 0x35c446783c4819f 0x33047068a2f1352 0x2ab42888aab081a 0x33c4c48f1b0a56) (w 0x7c522820b002e 0x2a6200fca830b72 0x362c51782a10682 0x36840ef8a8f1b1a))))))) (q (q (q (q (q (q (w 0x1c2c27e80bc819f 0x1ea423489f1017b 0x322c1fd85850b0e 0xe3c33b874306ce) (w 0x2c0447b823d1f92 0x209c4188b9111f6 0x2a3c12180171052 0x2ab431a878d03be)) (q (w 0x4cc11b411587ae 0x27c42b280bc826f 0x322c1fd87a908d2 0x19dc2d5874306ce) (w 0x259411e8fc9071e 0x2e4447d8b0111ee 0x20a44138831022a 0x77c5478243002e))) (q (q (w 0xf5c55686350f1a 0x2a647028236817b 0x1dc4b285ab18ae 0x4dc05e816500da) (w 0x291483280cf1352 0x4445418201003e 0x2ab44c481df151e 0x363451740bd87ae)) (q (w 0x102c5ef82271352 0x8041eb8aad017a 0x2f64c481111506 0x22ec067c5870ced) (w 0x2340b2812b038a 0x1cf2046c20100ee 0x2344b285ab06be 0x29143eb8b311352)))) (q (q (q (w 0x602046ca5f153e 0xbc400080750386 0x2fec4c0881b1072 0x1dd4046812310a2) (w 0x1e542a786e90ee2 0x6a40d684070aa6 0x2ab4406880b1276 0x254c44d882911de)) (q (w 0x106410c8e6d0e56 0x2a3c12180bd1556 0x2624100811103be 0x7c5418a9f002e) (w 0x18a423c839e8003 0x36a046c00d19e6 0x16e44678d711e36 0x2e9c78d8b4e817b))) (q (q (w 0x2f451783411532 0x2a6208ac1df151e 0x844f8834b1d7e 0x41942198a2f216a) (w 0x77c5478a4507be 0x86006852b155a 0x3c6c0f18b9b0111 0x16e46b880f3028a)) (q (w 0x22478d8cdc8113 0x8455588a9145e 0x14ac55681151352 0x86000801f1506) (w 0x28bc018803d1555 0x28ba01ec017017a 0xfac1ef8c8b0b82 0xf44d4845b0c6a))))) (q (q (q (q (w 0x77c2958a8f155a 0x7c54180210416 0x90c04f40018002 0x16e46578000803f) (w 0x23410a8a0a8003 0x39947be4021801a 0x69a01ec4190222 0x3416e4089801a)) (q (w 0x27e0068472811b 0x2322079c00d086d 0x346344115801a 0x4ae00688968247) (w 0x33ea09bc00d1739 0x342904145801a 0x606006892a82e7 0x21720c1c00d0c65))) (q (q (w 0x344084189801a 0x6660068660831b 0x95a0cfc00d1cd5 0x3469d41a7801a) (w 0x6d60068cfe8353 0x1b220dbc00d18dd 0x343b741c3801a 0x7860068e24838b)) (q (w 0x41220f2c00d0fb1 0x3481f41ed801a 0x86600687de83fb 0x425211bc00d185d) (w 0x34837423d801a 0x95e00690b484a3 0x2242147c00d2189 0x3468142a1801a)))) (q (q (q (w 0xace006909e855b 0x239215cc00d0ed5 0x3447a42dd801a 0xba600690e885cb) (w 0x3aca178c00d1165 0x342184315801a 0xca60068c168637 0x247a1a0c00d13cd)) (q (w 0x3416c434b801a 0x3d600680f485b3 0x55a1b3c00d0759 0x343dc4157801a) (w 0xe9e0068b7c86fb 0x40aa1d6c00d138d 0x3426243b1801a 0x1960068064876b))) (q (q (w 0x94a148c00d0521 0x3417b4253801a 0xede00683d485ef 0x51a0ebc00d03ad) (w 0x3400c4147801a 0xf1600684d68033 0xdaa1e6c00d0851 0x1dc3f8400d801a)) (q (w 0xf6099803c86d7 0x3d6a000c2d70001 0x36c04282c31bf6 0xe9c5c78e4887ab) (w 0x4a4332867487bf 0xf9e498816911de 0xec285815920d5 0xd943b9803108aa)))))) (q (q (q (q (q (w 0x21c7ef403b881a 0x2924454899882b3 0xec512434f869e 0x3d341a18a871f72) (w 0xd0e2dc876d1966 0x29f45148dc51349 0x200c5cc8e6287d7 0x25dc78d823901b6)) (q (w 0xd941a789711b52 0x52c2dc876d143a 0x47558a4905aa 0x2c1c65380da8473) (w 0x35c47368977069f 0x1db451e82990486 0xb5475581df0b72 0x47558a490472))) (q (q (w 0x8e416b8a3a8473 0x11fa11cc0011d56 0x15442e243ef9966 0x3b6c86a87b5036e) (w 0x1d640b281291006 0xe24002836300de 0x924123880d018a 0x13e45138bcf1276)) (q (w 0xec3b98c291222 0xf9c185832f16b6 0x20a44a08ce90952 0x82c2e789311136) (w 0x1d9c0ef86910116 0x1034015814b1966 0x164a685b907de 0x103401881fb1359)))) (q (q (q (w 0x28cc5f789968077 0x52c00283ef0076 0xf02002c3430416 0x21dc3db87b5052a) (w 0x2fb4017812703b6 0x200c86a800f0b8e 0x32cc0a68e89017a 0xac0ef86910ece)) (q (w 0x3aac3b682991ae2 0xd3c4c5402f8b72 0x35c455789ab17be 0xe2c87b403b8b72) (w 0x216c4068bcf04ea 0x24ec12186d11cbe 0x268c4cd89a51632 0x2fbc3b980571852))) (q (q (w 0x285205ec40d0416 0x42c254844d04ea 0x312c1f3889b10aa 0x32466282430da2) (w 0x299c5ad8a93135a 0xec20680bd153a 0xa641d1829d005e 0xac2e781df0eda)) (q (w 0x82c0028eab1966 0x26840308e0c8077 0x103416b802f150e 0x1401d8cb31f72) (w 0x1600080170472 0x1200bc3250155 0x1cca000c0011cb2 0x27b44d440058bde))))) (q (q (q (q (w 0xbe316863f1506 0x417c4fa403b8c46 0x2af474d821e80c3 0x18dc5688b011cae) (w 0x2cac1fd8b148157 0x2a0c08882010bde 0x2aac20f80a11312 0x29d409d8365148a)) (q (w 0x6bc0b440bd8002 0x17bc2058bb0818b 0x223c71a41278416 0x323401f80230d6a) (w 0x2b6c3b983650752 0x4194047414d9d0e 0x48c25d408f8672 0x54c04641af8422))) (q (q (w 0x6142bf825882a7 0x84423c835f033e 0x2e442da831c836f 0x2f44148827155a) (w 0xd94088875d1df6 0x453a85ef145e 0x8c01f8e3483f7 0x209c43a888b111e)) (q (w 0x26fc4a38941125e 0x1dcc119845f1b66 0xc1c5b28aad0e0a 0x1304091842f04a2) (w 0x4ec1b28a9f14be 0x453a85ef145e 0x87e5558a8f0d1a 0x3e1c7798adf03b1)))) (q (q (q (w 0x14d42af830d0412 0x28bc09d8a9f14be 0x7660008a750bde 0x2b7c20b902316e1) (w 0x4ec7c381691de6 0x119431687730bde 0x38ca11cc23308be 0x8244b285ab0366)) (q (w 0xce454f8a5f0472 0x1f5c55681df151e 0x453a82dd1556 0x235c87c41b3945e) (w 0x219471a87fd1112 0xc744978875007e 0x17bc1b281130216 0x117c232862d0ee6))) (q (q (w 0x156c89c42598466 0x27242d58b2f2182 0x8e40d9820912ca 0x119422f825903b2) (w 0x2ab43b982330c5a 0x29d454f8a5f0fae 0xce454c8a2f0002 0x2aac10881df151e)) (q (w 0x8cc55641b385ba 0x6cc10f84490902 0x262416e82111556 0x29d40ef8a8f03f6) (w 0xce454c8a2f0002 0x381454741b3948a 0x28bc09d81df0366 0x6ce54c800114ea))))))))) (q (q (q (q (q (q (q (q (w 0x7665418b171d85 0x6ce0e08a450366 0x130455684490465 0x2aac19482d91b2e) (w 0x16ac71941fb8422 0x8244b28ccb043f 0x297c7be823907f6 0x17bc3ae8989153e)) (q (w 0x453a81df151e 0x82481b4295945e 0x18048608122853b 0x259418689c90b56) (w 0x41c08587fd053a 0x8c01f8865052a 0x239c497882710ea 0x1dcc119846508be))) (q (q (w 0xce40fd87d7155a 0x4ec1b28a9f14be 0x1d744c4821103be 0x17bc3808aab145e) (w 0x12ea011c00114ea 0x1a4c4b283fb06be 0x1124413887518aa 0x1f5c556823311ce)) (q (w 0x2a3c011839f0652 0x1d744c481df0422 0x28bc09d83650bde 0x453a87011556) (w 0x70452281b303b2 0x9fc04282b68047 0x23c0a28ce10367 0x1452047ca4508f2)))) (q (q (q (w 0x143c6bb896f09ba 0x17845568ed10f82 0xfec0478aab0c36 0x11e40008a75097a) (w 0x29141c283510672 0x18b4273408f9312 0x1f5c3f18aad1556 0x29144c48201011e)) (q (w 0x453a85ef0046 0x6bc0d980da811f 0xce423c808f119e 0x8c522838506a2) (w 0x100c6dd8d6e811f 0x385441485890666 0x1dc8548e6f1c1e 0x51610081110486))) (q (q (w 0x841fd806d1c29 0x512010c5ab0c52 0x2aac0108965212e 0x453a85ef08f2) (w 0x8610081110486 0x40a46bd85631781 0x2b4417880b00ee 0x21ec43e8e150856)) (q (w 0x2fcc088872b0832 0x5162f782430402 0x51455590650041 0x29140008a7514be) (w 0x23c54c86d10046 0x25942d587388043 0x40a485487050dd2 0x2c04056882f1b66))))) (q (q (q (q (w 0xe3c43a887b10fa 0x90c0008a750bde 0x2a943838528815b 0xfb48448acb06f6) (w 0x17bc104807715be 0x6be31687730486 0x6bc0d9c21f12c9 0xfec05681130216)) (q (w 0x84454f8a5f0982 0x323a056c00114ea 0x82403b81b70252 0x766197835f12ca) (w 0x41c10480771c29 0x13747198a4d12ca 0x1f0483187bf1aee 0x48c5568f0d0e2e))) (q (q (w 0x76426080ad07f6 0x453a85ef08f2 0x77c54782430da2 0xb7455588cf0422) (w 0xccc0558b70815b 0x383c4139023080a 0x8242f790a91c2a 0xb142fa41d980ee)) (q (w 0x214c42d8b010156 0x6bc2028b8b0552 0x2fcc56f81d90226 0x90c2f7820900ee) (w 0x1b443b9818f0c5a 0xd7c71941af8d1a 0x2ab40d789650b56 0x233c55580ad0fae)))) (q (q (q (w 0x2a3c010898905ba 0x291454f8a5f03be 0x2a6401183a30382 0x86047800114ea) (w 0xf2405d808519c1 0x23e23c833906a2 0x6dc0c2803519c1 0xca416c84c1033e)) (q (w 0xd60ef821108f2 0x2b4458080ab00a5 0x209c20284170e92 0x90c8548e150c0a) (w 0x17bc1048adf00ee 0x232029c62d0ee6 0x1cdc38887132186 0x6fc6bb81850ab6))) (q (q (w 0x2ae0ef86010372 0x1c4c1468ae508ed 0x2aa056c4b30246 0xe8c54f8053020e) (w 0x2a3c04782110d5e 0x262401a80ad03be 0x2ab43b9862d0dba 0x17bc3808aab05d2)) (q (w 0x8c010800114ea 0x262446781b3148a 0x2ab43b9862d0dba 0x2aac522802305d2) (w 0x29d42f780210e02 0x1dc86840538002 0x3f7436281290412 0x1ca40db8965030a)))))) (q (q (q (q (q (w 0x2b4029835f033e 0x1b744c48479006a 0xba455687730c5a 0x29d42f787011556) (w 0x8c010808f0002 0x283c5414021948a 0x95a010ca450042 0x8e832843305a6)) (q (w 0x29d405e83911559 0x44c63340358002 0x13c40828e350dd6 0x395c612827702c6) (w 0x1acc18c8acd10ae 0x2b4c5688ba9027e 0x4d4414882711f6 0xd9431781f70bde))) (q (q (w 0x162473840538d1a 0x185c37588130406 0x1acc4c388570bb2 0x5b43178ad11752) (w 0x14c0b4810b1162 0x23e0fb81350bde 0x43e430b8e5b1025 0x22c40b6862f130e)) (q (w 0x2b60fb85ef026a 0x38d420b82471809 0x222c18c8fe108c6 0x21d447680ad11b2) (w 0x5a4458810b011e 0x77c547803500a6 0x4d454f8a5f06ca 0x844d481f70bde)))) (q (q (q (w 0xd60008a751532 0x8c0da80810449 0x29141a88aab20ca 0x12f423d8aac8047) (w 0x17643a08ade80a7 0x7dc2f78135130e 0xfec029408f8c5e 0x924382838d1b66)) (q (w 0x3c842c290890e76 0x453a8a9f0cf2 0x280420b850480a7 0x14c3eb8aad071a) (w 0x422412484f114be 0x29d454f862f1e42 0x3c8484481130002 0x2b345798e57184a))) (q (q (w 0x2e445688b0111ee 0x2a7c41488271062 0x18bc0fb85ef026a 0x29d454c83391352) (w 0x28bc0118a4506a2 0x4010866b006a 0x1b744c44053951e 0x29d44d4862f0bde)) (q (w 0x4010866b0046 0x86c17e8a1e815b 0x1cc161896504d2 0x74089816700da) (w 0x1d040568adf2112 0x2b3472b8c250bb2 0x7dc2f78135153e 0x2a6419c89a90c5e))))) (q (q (q (q (w 0x8c522835114ea 0x843358035145e 0x77c0298a8f0002 0x17bc648898880a7) (w 0x8c53a89a90c5e 0x2b600080210cd6 0x280467384171bdd 0x19205ec7731b66)) (q (w 0x2f455687d704a2 0x25140568ef31e42 0x2b4446b8adb11da 0x77c547805311a2) (w 0x7dc2f7813514be 0x2a6419c89a90c5e 0x8c522835114ea 0x843358035145e))) (q (q (w 0x313c56b40238002 0x404479684490c12 0x25bc39a83030f0a 0x1c3c4f7810104a2) (w 0x26240ef87d70312 0x28bc454875d155a 0x26a40fb85ef026a 0x2aac52283390042)) (q (w 0x453a80230e02 0x3ec17e81bc806b 0xef408d812303da 0xde44c484770772) (w 0x2ab404289cd0f2e 0xa1c17480bb0576 0x1c04555803506a2 0x17bc52283390046)))) (q (q (q (w 0x844d4800114ea 0x36c46cc8faa8047 0xd631785ef026a 0x734481912d12c9) (w 0x65c37481ed2052 0x1bac85240539f42 0x277c81490f915e6 0x209c5c888fb15a2)) (q (w 0x48a032c2431052 0xd7c7de87390656 0x3b7c56f8528815b 0x1f5c7798aad0ee6) (w 0x2642ad81ed015a 0xd7c10d80e901ce 0x24a403689650b56 0x2aac032816d0692))) (q (q (w 0x2fcc01a898900a6 0x1a343688243145e 0x2a640ef8a8f1c0a 0x4d45228a9f14be) (w 0x26a431781f70bde 0x8c0008a750042 0x112403b9066806b 0x94473984bd12ca)) (q (w 0x77c3eb81a90e1e 0x22a43ae8aad1312 0x17bc5228a2f073e 0x8c01089a903ee) (w 0x29d401a87011556 0x42fc11440538002 0x209c8118b01137e 0x1cdc3898152815b))))))) (q (q (q (q (q (q (w 0x3a44b780990ab6 0xd7c10d84cd0abe 0x1b44b285290b56 0x2b40b683491252) (w 0x26240ef8a8f15be 0x2ab43b987971de6 0x1c04555805305d2 0x18bc01180350d5e)) (q (w 0x2a7c52f85ef03ee 0x844d48135148a 0x1472011c00114ea 0xf4036804720d2) (w 0x21da01ac1eb145e 0x11ec39085350f16 0xd441c284bd07aa 0xb3416882ff006a))) (q (q (w 0x1a4426e8703022e 0x2aac01089a91f2e 0x7bc4c481df0142 0x169c19c873b1dd2) (w 0x29140118a830fda 0xa1c15d40358002 0xbfc4868a2f06a2 0x2c7c334852f0e06)) (q (w 0xd41a58ebf155a 0x844d483391dd2 0x106408881df0fda 0x453a81ef1312) (w 0x8c54180a11556 0x3eec4b24035948a 0x1cac43e882f06d6 0x262408880350486)))) (q (q (q (w 0x2aac0ef81ef151e 0x4d40118a830142 0x29d452280211352 0x1b5c86440218002) (w 0x3412011caad0f92 0x418c1d840358906 0x14e10580c4807b 0x5b443886170191)) (q (w 0x28bc09d83f11fb2 0x453a8a9f14be 0x1b1a04cc0210416 0x264143848d0d42) (w 0xfa4420808d05be 0x2aac31186250c56 0x1c3c0008a750e02 0x186c064816e8177))) (q (q (w 0x32f205ec20b0222 0x28bc04c813b066e 0x1894010840d0416 0x2660008a750c56) (w 0x30a414981b12099 0x2b6c20686370c7a 0x20bc45088271602 0x20a45c8811101fa)) (q (w 0x254c40581ac818b 0x18dc31e88bb0c3a 0xb9c43340e9881a 0x57448884a90b6e) (w 0x2c044508c290f26 0x20a4413882f15b6 0xfc0be40fb8ee6 0xc3c5c88adb0216))))) (q (q (q (q (w 0x36f407b8883088e 0xd9409d90b108aa 0x1e4a07bc773081a 0x4163b98c290c3e) (w 0x5ba08bc44f1429 0x244074412394d2 0x2a94048c7f70a52 0x48c31e863700e6)) (q (w 0x4bc09c8111018a 0x4fe030896481d3 0x26a48298bed01d2 0x48c03685a70c7e) (w 0x2a0c78e8aab018a 0x297c54f86230c5a 0x8404b89890222 0x8f2074c00114ea))) (q (q (w 0x1ffc0484153850e 0x2cca048c63d0c6e 0xda45308f5f1a96 0x444010840b01d6) (w 0x1bc039809081d7 0x4fc08880c50246 0x13742728a8f01d6 0x3a42e88f5b09c6)) (q (w 0x1dcc2d3863f1352 0x2aac062812300da 0x188c3168a831e3a 0x26240888a5f153e) (w 0x453a8021012e 0x28bc09d8e988123 0x17bc31789a91b86 0x29d478e87c91506)))) (q (q (q (w 0x262431180210002 0x36da062c091155a 0x2f0450980d10a8e 0x24c44058b3d1136) (w 0x18ac30d80bd12a6 0x44420585ef0c4a 0x3a66f58a82817b 0x2ab40628aab017a)) (q (w 0x297c4c480970122 0x840008a75153e 0xec44d440918c46 0xec5418aad0c5e) (w 0x188c53a8aab1e3a 0x2f620682c88077 0x244311802f14e9 0x185c05e402f8002))) (q (q (w 0x67454040bd8192 0x1cc3fb8fd30c2e 0x314c18a40c58bde 0x3144b2820f1c66) (w 0x5a40948139025e 0x28bc46780bd0246 0x188c54f8a5f1f0e 0x189410585ef081a)) (q (w 0x846398d770c56 0x2440178aad0076 0x453a862f1352 0x27ec34a86b8818b) (w 0x3e54237870d1d4a 0xcd47ec8919154a 0x363c43885292112 0x228430b8ce90952)))))) (q (q (q (q (q (w 0x2e4456d8ad11752 0x20a4413882f0192 0x1a3410585ef081a 0x48e30b84e081d7) (w 0x5b4552813f8a52 0xc3405d8a9901d6 0x17bc2068a9f14be 0x31cc31586250416)) (q (w 0x18bc4d4802f155a 0x840ef8a8f14ea 0x44c00080910076 0x12a205dc0c50216) (w 0x228430b89fb20f6 0x20a441780c91722 0x1c54661415d881a 0x2cdc29f875112de))) (q (q (w 0x5b449481290a52 0xe74121809902ba 0x126454f8a5f0176 0x189410585ef0c46) (w 0xbc5568c730c56 0x2a3c53a862f1352 0x24401d802103be 0x434c09f40998002)) (q (w 0x185c43c40bb80de 0x434c25485291136 0x2fc0388243065e 0x1b405d8965061a) (w 0x2a3c6bb80c50132 0x18bc4d481df18e6 0x17bc10586250c56 0x103453a8a9f14be)))) (q (q (q (w 0x8400080910076 0x2ab4074802f155a 0x1d92017c623005e 0x19e47908d67104a) (w 0x21f45c88b3d1136 0x1164227910f10ea 0x2a3c011840b218e 0x25c54f8a5f03be)) (q (w 0x28bc09c85ef0222 0x4d44d4840b087a 0x844c4802f024e 0x39a2011c00114ea) (w 0x8c555861b033a 0xbc0008a750bde 0x262408880210816 0x378c82f89b48047))) (q (q (w 0x102c0178f1d0df2 0x2a0c4c481110042 0x13cc2ef403b8046 0x1bac30a813916e2) (w 0x228458781b1221e 0x2e4411a893115a2 0x102c4148827105e 0x1a9c74340718222)) (q (w 0x2034580889b1276 0x2a0c2d388751722 0x2aac55687730046 0xbc4c480210076) (w 0x177c5aa8bfa8123 0x594037804b067e 0x443c3fd813910d6 0x2445878fe91fce))))) (q (q (q (q (w 0x431c22c844f00e2 0xbc54f8a5f155a 0x444010840b012e 0x2a3c01d8aab1312) (w 0xee0008a7503be 0x20bc0b2806d0a3d 0x4d40ac8fe710fa 0x378c4d4822309ba)) (q (w 0x1f542508b1f0caa 0x169c0ef8a8f0076 0x25c08880231506 0x12640008a751312) (w 0x17dc18640238042 0x359c1e580d10c42 0x5bc33c8f210cea 0x2e444178b3d1136))) (q (q (w 0x1164887887510fa 0x13486381391352 0x66c54f8a5f1726 0x44340ef8a8f0046) (w 0x29d4010820b0bde 0x1a6201dc02f0002 0x1c243588ff30de2 0x135472a85d70702)) (q (w 0x23dc33a86210b62 0x20c447d8ad11602 0x161c2c48829104e 0x17bc3468e6f02de) (w 0x1da2038c4090416 0x209c811854315a2 0x79c22d90851c9e 0x24610585ef026a)))) (q (q (q (w 0x259404cc35b1c65 0xbc73780710b0a 0x82c2f781df151e 0x2444d488cf0076) (w 0x8c52f8a9f0336 0x1c0454c8bf9145e 0x840008a751556 0x2eb4846830c80e3)) (q (w 0x3c8433a86210bee 0x2b4458088f703e6 0x297c41388312046 0x82c2f7819b153e) (w 0x397c384908e818b 0x1cc3fb87fd10c2 0x2662d5809881d3 0x5a409c80e912ca))) (q (q (w 0x17bc8868071018a 0xff4204802f0416 0x2444d488cf0076 0x8c52f8a9f0336) (w 0x1c0454c8bf9145e 0x840008a751556 0xc54800803480e3 0x83c88a8e3319c2)) (q (w 0x123c4b289470b56 0xe7412186d10fea 0x2444d488cf00e2 0x2fe4517803b07f6) (w 0x66c24c8a9f14be 0x77c5478a990046 0x8410585ef221a 0x453a8aab0e02)))))))) (q (q (q (q (w 0x4ec5174035805e 0x380c1fd828f1726 0x17bc1058035155a 0x2aac53a802f0042) (w 0x59201ac0230002 0x2504418888f01d2 0x1e843b88c5b128e 0x1e241fd840907fa)) (q (w 0x2ab44d48043026a 0x1a1c06d8965083a 0x3c6c65381311bc6 0x169c78e87e10df2) (w 0x2a3c34680351506 0x2aac3808a9903be 0x453a8a9f14be 0xd6011802f0042))) (q (q (w 0x3a1c6b38ff71641 0x20345808b3d1276 0x2b7c887887510fa 0x14943b98459089e) (w 0xfb454f8a5f155a 0x82c2f78b930272 0x453a840d005e 0xd401081df151e)) (q (w 0x5bc2c380bc8077 0x103410583ed1cde 0x3fa407084a880e3 0x2e4456d88a111ee) (w 0x1034414882f1062 0x42247c440918416 0x1d2440a8adf1132 0xfb41c480fd0e86)))) (q (q (q (w 0x2e4c09c8091025e 0x246206820b0bde 0x2cf444d80d10cf1 0x2a6205ec87d1722) (w 0x2f47f480730122 0xc3452f8a9f00e2 0x4d44d4803b18e6 0x17bc10580231726)) (q (w 0xbc206800114ea 0x8401a81df151e 0xd8c1438f8a8123 0x1c405e83890122) (w 0x28bc54f8a5f061a 0xec63981291f0e 0x2e4c09a89a90046 0x1034017820b0bde))) (w 0x453a8021006a 0xe3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14429388853),(1,6247244621162532862840330510295044),(2,124830114095222515898785879),(3,19949194611137382822494212),(5,15033172057),(6,140203236532414),(7,14631420108),(8,9187446923794593243177),(9,123159731707993),(10,9445881510652963987496),(11,95118896963624),(12,9408879932813133660200),(13,108311694327940),(15,46691668915620350620890377441205420040),(16,136347495432245),(17,136349911810101),(18,515036253764817218455659315232),(19,10773132750418941878293),(21,2040039),(22,100609676443681),(23,136347495686197),(24,38388006873149807222235168),(25,17114521721),(26,1116960885362302996),(27,828757448319205416),(28,139652406165600),(29,9372062948129247764500),(30,77078356169938775366148216),(31,114859316620756203868667949),(32,59243416400315122732539956),(35,792724804889280552),(38,4685909879624235917343),(39,1013406683718885509),(40,9335065928873150455894),(41,170158797820741758010324758863310529675284),(43,38388006873149807692054560),(45,1144032511308800089),(46,38387896201692564689485856),(48,74961702787801061480603768),(49,8412368394333375078440),(50,382498151695907253720408660963786733305874),(51,16711139424),(52,15033376864),(53,7637699731475139723399),(56,9150125545845093105684),(60,17047003262),(61,79723788034088),(63,9195020328),(64,9445872482560169353256),(66,9195003944),(67,9731907624),(68,140200686117036),(69,1491011),(70,12483674284),(71,6937277368653714134570985050529823),(73,136901613223976),(75,1116978477548445729),(76,74959267587867864046960680),(77,117659958976566),(78,38388006945207401125904416),(79,106115691282591),(80,1139547060267655288),(81,123154966519841),(82,12618009845614873600022),(83,108313439240333),(85,41875712476791679768077213199609528440),(86,3133427584607204868231662495436812479547834390),(87,389300641935232441916208542080267184160785),(88,16644833376),(89,123155771826209),(90,9961593115210722435078),(91,5866771760855215366264),(92,62870636662084321626095751),(93,93545788363844781036630719241256956305508956326993929),(95,65894131807252909323853960),(96,117656200593472),(97,2576175538225075449395465035399212),(99,51510140682738183356459431167650938902),(100,5699666612955786457115277891379232),(103,106389051217826614836723729),(104,11806281034482084618249),(109,9798992004),(110,3925075451780742223041072426098931491997368324),(111,1116979577060073505),(114,1148541615004549206),(116,11601851326021518975445353038336094258475344928774),(117,115603023236691092694945293487470007705527300898000811788022718468),(118,84628054342292522089381894),(120,14161920102095138001024206787878018213646294650811763153690652),(121,103915527053364),(122,1126021967331369094),(123,1416267478904251615154927673535952078149746704),(124,21103644603739337658778825546034151455),(125,382498484449131593350447798069839689908256),(127,1135044003617234975),(128,77078319199902630703136940),(129,38388006751547119590703126),(130,63140905975320217622819762066220875804),(134,123708011634809),(138,106115557081140),(139,21103644531931259114162261711701196804),(140,824246153117728854),(142,10000425012),(143,6936777500419930759220),(145,309515538777355047513528467473),(146,10000310324),(147,29319919505389520148471830),(149,1153027619761160244),(150,1008924526312685620),(152,140752589136017),(155,140200551833772),(158,3456759802611396243640586916833859183545827332),(160,2535563673064448460008581669249041),(161,12617969311018801291286),(162,2535556246633507596799176966742045),(163,57128534202866953104949288),(165,16711606312),(166,171563034824164040804667458654726058591083698179155747387553988630),(167,76773873955544700342730805),(168,3246919723936760627217),(169,8523220015354293174312),(170,117659959279767),(171,1013416031379775540),(172,123708212650024),(173,1711506409751666741),(175,1605767),(176,34897343597550057887119129673395410492580658888748),(185,139100905914420),(188,1153061707037728927),(192,1212550),(193,1139516821214584977),(195,106113543577735),(196,140203236368577),(197,923325345322639495),(198,1148539963723669556),(199,37783433336941040000999469),(200,240188780772721991279255486486),(201,1441221704109490207),(202,1441187618913443871),(204,828760199649271860),(207,12953534641),(208,11806335077677747380245),(209,12349120564),(211,1148524020200898612),(215,95044101629425987673090377936272742367784655722364945),(217,74959894786179616807518224),(221,8052730667180552387098781711409181),(225,9408636702147627589684),(226,115462076678196),(227,115459191136309),(232,68627358568342417009362104317175578664),(233,125358687854692),(235,869298644212678696),(237,7563989327369485713461),(238,90719642501172),(239,229),(240,1148539963723473053),(241,1116979029250982008),(242,1148557008099860532),(247,15101075613),(248,314474552489432272435614572573),(249,12618144960201368461319),(252,38388006850631808145678353),(254,105015642783903),(262,11806353092076122742801),(268,9408623198495705374772),(275,38385793119740276307656724),(277,140204712976574),(278,17114603727),(279,1148524020469325969),(280,38386973832963681686052886),(281,4686035998007800348727),(283,1013416031379972253),(284,172884213733456389944582290705991873069076),(293,8458074321168365905515481684746257),(294,4686036004053637832735),(295,95118829191208),(297,9408708776236152127540),(298,90718635196456),(300,172884213733461341704739432227091469631509),(301,846777896962129972),(302,106115153993780),(303,15237506057474526461990),(304,869295894159228968),(305,1026915284113858601),(306,1026915284114505769),(307,828760198978109492),(308,1026915284114505781),(311,17614360255194815450199064448174727207),(312,1859732),(314,10920940922624901677063),(317,59243416400319521383055493),(318,136904231059552),(319,100617059360808),(320,96218475716648),(321,127005338427432),(322,100616522227752),(323,127005875298344),(324,127004801294376),(327,1148557005885464733),(328,64986552030362041398100088),(331,69520023849412203543560232),(332,864792845494951977),(333,14352044306644888641580),(334,10330613578821191999495),(335,19647332235249081641074710),(336,1153060604506112052),(337,846777896961998900),(339,1441205211435089968),(341,2109588495873245323925044154474504),(342,16980123822),(343,101716034101288),(344,91820295004200),(345,1153060609606402205),(346,1121514516997251124),(348,9334836215053907296401),(350,1116998273120780329),(351,828753601908244520),(352,828759099600601128),(354,1069618581174728013414566322208),(355,2150158271677774314969489882955825),(357,1806001728584532012),(359,8053940288),(362,16711123008),(363,1843415),(365,240188780772721979183956623392),(370,140754468323380),(374,11363685274753373151252),(375,136901614297140),(376,17114833118),(377,139101174472756),(378,106115557072948),(379,472950223541218124266982146088),(380,106115154288692),(381,139101174423604),(384,4611978784842451255318),(386,77380034028856642444304548),(390,74961444312681806664368144),(394,12483698833),(395,274854727617041208801543684126),(397,1139516820946157620),(399,6936754982421794029713),(401,62870525909568882736169000),(402,11879686184),(412,12953460776),(416,869292045533159572),(418,97318524297256),(419,11879702568),(420,10330573020586626433041),(421,140203236532417),(425,106115287646248),(426,9371914363979785339006),(429,11879456808),(430,101717106917416),(432,114859316629765052390809620),(435,1148557008703840308),(437,10330361345905977884689),(438,8032601757908981983470255819898884),(439,9445868003702574022853),(440,12282388532),(441,12550823988),(442,12013690932),(446,1148557008167231671),(447,85771907293237),(450,106115154108456),(451,1000352270494106844472881258528),(456,572005537026596895),(457,15089999660526313381934),(458,103916265185332),(459,101715899752500),(460,846774597487591476),(461,846777896022474804),(462,1116998273119723561),(464,519972560685230348484481522552444830597164),(466,140203235794984),(467,118210855846020),(470,9408708775685859410080),(471,106390084249004992301891615),(473,77378373754336014173110312),(474,631412290081838163164841181236),(475,12483698728),(477,6789226073525979439254),(481,1040411787466358824),(482,1148544913673281576),(483,842263300809064500),(485,3568500369119495740125717051162949580197347334),(486,1148544910853832744),(487,869295894159401012),(488,10330573033782376652808),(489,106115556941876),(491,1148557009845149816),(492,12618144956902229598275),(493,1000352270494192435406595129361),(494,5152356036066554647059088728825876),(495,74961333632211318167601272),(497,314473646274736963220564008998),(498,2535541389237231524969841118445600),(501,8486470603907814309918),(502,37782510954695860020543520),(505,124825169939925361597136927),(507,139100905775156),(508,1794196),(515,1711436584052023325),(522,21103644608692004916113431088352010269),(529,1139511322648936488),(530,846777897297674292),(531,103367843486944714203783238),(533,26598581879524009644916741),(534,1148544911861538856),(538,119860794851473),(540,17046683748),(541,10330573045876065042439),(543,623979814585573784367605579829),(544,1148544912465322129),(545,1040432680737505320),(546,9408879931164336685096),(550,11806479192865621934111),(555,3568289390562598732612826836184051238398541855),(565,38388006895682650980753439),(566,80274080735364),(567,311992928758686608703401328670),(568,1008919576765530164),(570,1393940871747516481620580793547631532068470792),(579,1153045214363517087),(580,19647258425753687946420244),(583,39553304301884672546185907291023925112483078209554),(584,38387453493360439627014173),(585,7084378487251285475380),(586,1148554809278128180),(587,1144019320927789214),(592,140754602959008),(594,14161658060),(597,14631338119),(598,1139534415145738326),(599,140202765910112),(600,314473645684251962642765398038),(607,160950945486661509220533534742),(609,1153061708313141438),(611,140204712927450),(613,1148524020133707828),(615,846777896961876020),(617,968374534258720808),(618,1860040528415645746),(621,178125984538633),(623,1148540514352070815),(624,2535551293664240172732358511034385),(628,846777894210412596),(629,314474552489441286234153926688),(630,106389051190802268293431313),(634,1144036915261579422),(637,15385052987364376748073),(640,828760199582089268),(643,1139547059193872504),(646,623979815286658157105034461236),(647,1035945575865442438),(658,38388006895683748948852789),(660,15053020595190753755202),(664,38388006882169653008277559),(665,1004420928229703839),(667,15237433991633413005350),(668,2576175536713696719357858403508277),(669,12618144956902162350135),(674,10537312308),(685,138554371768461),(696,1035945575193837702),(698,29319808829440770737152022),(704,131402243891334),(705,14094147636),(711,11602063193991935350354824634216382410221104119837),(713,14429691956),(717,292764215905869853),(730,11363649242107861958661),(731,15053034108739421585474),(752,314474552489432276835808804896),(758,66527433597015),(771,1026874047126208553),(775,117661770915929),(777,37782510954694210417598493),(787,140204712665140),(792,14093884496543895789647),(802,1022608292601703233373065371670),(805,13134550210374361554989),(822,886461786031288140784654999584),(824,77078282130749906077515828),(831,9335178524913900683425),(834,1153060609606557748),(836,896320791733747847),(839,84672462872628),(840,15436906723),(841,11363649245956354228265),(843,107599010100150317097787460),(845,28412966787176825496870919),(853,9408911459111648346271),(857,1022570210552941657016003649558),(864,139652339056761),(875,17114833101),(880,13208422760010325221414),(889,16711606324),(890,140754468315188),(892,16980385997),(896,139103723774005),(897,1135037413527748780),(902,1648386740299874350),(913,4686035992508765741087),(927,124825169939925362268364831),(931,3837386686477556441095),(942,37782510927672061018415133),(948,12618144953603694714902),(964,38386863053417298377564180),(974,140754468184116),(975,631424380225563594487413801014),(997,869295894293446696),(998,436899747228958751),(1000,9371774752391269875764),(1001,1148556458747240655),(1006,3210026235790281318431),(1013,8539907198078623305105032962375709),(1018,31435318229693849606979601),(1019,1787965337157812228),(1020,1860020734655873062),(1021,1751958533056086060),(1022,1823994134176776196),(1023,1842008532686258180),(1024,20937491029981659904123799625613516830),(1027,1769972931565568044),(1030,3547445),(1031,846777895552704564),(1033,19948751844240868136501252),(1035,2150079032935904588249800676261892),(1038,3318031),(1039,3350799),(1040,3481873),(1041,3547409),(1045,3449113),(1047,3514649),(1048,3547417),(1052,3318043),(1053,3350811),(1056,1148548761762881695),(1058,3383583),(1059,3514655),(1060,3547423),(1063,871611341004838072228642029584),(1064,11806479192864413949969),(1068,3481897),(1072,1783483730447679532),(1073,14499618272979467206722),(1075,1842030525603495980),(1076,1032473428561901739074327486470),(1079,11252991316006586122306),(1080,14942340130748496445506),(1081,124826092304153396034289690),(1083,137454121574547),(1088,240188780625143531241661005846),(1090,5192923314230155959449807045705781),(1093,3547447),(1094,126035128804232467466305562),(1098,1148544913472233662),(1105,3547457),(1106,3252549),(1107,3252551),(1112,1261056276323024901),(1117,14610298737421724516418),(1118,1035951067718557792),(1121,3691784822940294361216161908531254),(1127,100615985537171),(1129,3449175),(1131,3514711),(1149,3416421),(1150,3449189),(1156,3449191),(1157,3481959),(1166,11806353092076257009681),(1168,136901412487222),(1171,4612235510912603635741),(1172,1012719580189832895337616187424),(1176,15385147558008749203476),(1183,1204276),(1188,103366442246196),(1191,1148524020133584948),(1207,1117012568181407864),(1209,32154218092820564943416929650175900702134165979142),(1213,11437373174605322534943),(1223,3468280650071825096723),(1225,3468384250455507836947),(1226,126035128867289459990233148),(1235,140203236532443),(1243,13208364209366676987945),(1247,124826276843654475745517590),(1248,123707272642614),(1250,136903559987286),(1252,1116968032187777040),(1254,9150242661430939549736),(1256,314474552710815711071929016361),(1260,140754603188397),(1263,13134545706772720951337),(1265,136903559659584),(1268,123709420404822),(1275,140202833731774),(1277,1387177408666705956),(1279,106390084249006641771118624),(1281,240188176162233718429179961366),(1282,1071971074282225837),(1283,14056905430107952029764),(1287,15101075615),(1288,9298194909241751044137),(1292,11806488200064608370720),(1293,49183545378064469805294304435057606662),(1302,89464348029149190027550728),(1328,1116972980930379896),(1330,32644797613767974040477737),(1344,106390084249003342296252433),(1362,1842020080779714564),(1370,29319845722925069865500692),(1374,1720444885033271358),(1381,28413003779752411122548744),(1382,1540284404713701407),(1384,3383639),(1385,3383607),(1386,26598655675505854201905160),(1388,14093884498192760234015),(1389,3416445),(1391,309521885785522518650746675232),(1398,13023973324872827199510),(1399,12655038443398636167190),(1401,12617996333166656643094),(1403,2056340),(1404,19647258416744840498020384),(1407,1022569605757963434224976732191),(1408,3383679),(1416,13208364209916567396422),(1417,2892061),(1419,9150310206077084893214),(1420,37783433323410446352719904),(1423,17181712606),(1426,7674624745370176069774),(1427,314473646274705433077383626784),(1435,9408668240540568117398),(1437,240188780772721991280061104160),(1438,3514721),(1446,122060220391559),(1453,139646433239129),(1454,2629943),(1455,3579082729298288107551),(1456,1679508),(1457,1010196854899879905402200621122),(1459,17181712544),(1462,1153060608666992819),(1464,262470492037476332793191841836),(1473,1761428),(1476,37782916774043986040168465),(1478,314474552489432272435614580767),(1480,3416373),(1481,232759326963686727465188900884),(1484,13758603411),(1488,4686035992508765700127),(1490,124825059259460919339827222),(1492,3383655),(1494,1720444883154198590),(1498,1071980420332527792),(1501,3925099952609621029030692009565788943832842268),(1502,126458199482470),(1507,4685968444013389815863),(1518,38386863053417298511839264),(1520,2629929),(1521,5152286701149998147341654684778638),(1526,1679496),(1527,4686035998006323879967),(1529,3247018799279936634899),(1532,4685936918815998222391),(1536,14130777965446639697951),(1539,1540279456911376403),(1541,103367843486943064869191750),(1542,9224385467181551575197),(1543,950363987329343654),(1546,38387896273750158593155101),(1548,1126024165750956215),(1550,2810167),(1554,1540282755513507859),(1558,309517654397557393561750044704),(1560,240188780772721979184090939424),(1566,138552827412601),(1569,37783433354935644885319712),(1578,10330613578822467108881),(1586,1769950940997263366),(1590,38386973837479376276873269),(1592,141303955308668),(1593,140202430685341),(1595,217903743264660562530921611272),(1597,10957834409676634619940),(1599,15237582613718174720022),(1603,11437445230550092947487),(1604,105563586043937),(1611,1148548761561579679),(1612,10330573028283878998023),(1614,2629913),(1615,8523251546600273862791),(1616,1396151622304055327),(1618,1153061709319880894),(1619,1286291),(1620,1441187618913329169),(1621,10330613578273650974737),(1622,945824577910268267328631742508),(1624,62870636662092569238446216),(1625,2072825),(1629,1013418780964036744),(1630,26598766378493792154206216),(1632,38388006873149807557795872),(1633,9408965508355497320607),(1637,846764701547470995),(1639,117658348609669),(1646,9150553435095270719608),(1647,13208332683068297371689),(1648,9150409306713055330424),(1649,126035128867289459990429732),(1650,896317493198864519),(1651,314470321470415540720478142508),(1652,11806479210458210877493),(1654,38387896201692564555038751),(1660,1396163716931960851),(1671,7261974179330826700152283356323872),(1678,130302598029444),(1679,66527232188457),(1683,12617996333166656798751),(1692,8781650092015765151889),(1700,1720444885033402430),(1701,127008693616775),(1702,4686035992508765798431),(1705,14093884498192089202719),(1707,11437373174605322436639),(1710,10330573020586693599237),(1718,4686022490505305563183),(1722,170428463505427),(1723,136354073288824),(1724,4685909891719199383600),(1725,8052809885671291033511787118174226),(1726,846789374361613980964590379047),(1727,124824837894019089818902550),(1731,108202698242202934377373737),(1732,11806353092076257116189),(1735,1441187618913361937),(1738,7674638256169058181253),(1739,9408708775685859311775),(1744,1761485),(1745,309514328670817699280869122077),(1747,140203236532400),(1749,1711436584052072507),(1750,1616826354777866278),(1753,14093884498193632993367),(1755,32039854998555396720312336),(1759,342311506240749574),(1763,963856087936049173),(1764,1013430326641557663),(1765,1396146124343336982),(1770,14020088505352482988085),(1772,178126320082948),(1774,13134568226422474448964),(1777,9408956494009484279928),(1778,210015244607582),(1780,37783433305411993647718429),(1781,17114603742),(1782,389329884951174371177438968872876080545810),(1784,14130777953351474946080),(1786,66527232196649),(1788,19949194611138482535448580),(1793,17114833084),(1796,10920940921525859852293),(1798,38388006873149807557607455),(1800,140203236311206),(1804,257511175503508768520681955336),(1809,38388006873149805678551069),(1813,28413003779744165188075540),(1814,14631444613),(1817,614081130122138649675026276472),(1820,1765480330611507246),(1823,1148554258850832504),(1829,127007552839815),(1830,13288743047),(1831,314466089824209518744547098646),(1833,15503843494),(1834,1720444884026613847),(1836,2089209),(1839,14905541226988472623148),(1843,13208337187768711503919),(1846,4686035998005518434333),(1853,1148547662855405744),(1854,309514328670826706480123846678),(1856,2576128491667288936085707345477676),(1863,114362498031749),(1869,1720444885033271343),(1871,140203236540614),(1872,15235317908),(1876,139654687866976),(1877,2040001),(1880,31435871735624143372476457),(1889,15101075616),(1890,17114800312),(1893,2535541389237231524984684995149846),(1898,106389051190802268360810527),(1908,140753327890608),(1913,37782510941183411803652118),(1914,106115288719412),(1916,10330573045877675646984),(1920,314474552489265612859512143894),(1927,123708950970527),(1929,991319),(1930,8121016421),(1931,824256599484973119),(1933,1286277),(1934,16980386014),(1936,12986944728738331992096),(1937,991329),(1938,8120967255),(1940,140203236540623),(1941,1396185707164639263),(1951,8120999977),(1953,4501446954581060010003),(1958,2040033),(1961,1761413),(1963,1022613434336582954025738379295),(1964,13134550210372281212969),(1965,15101100168),(1966,2576128490155799620174094440783916),(1971,936844939492425863),(1972,1441220604597739537),(1975,1040432129908023431),(1979,17114833125),(1980,140202833338525),(1981,16710893635),(1987,26599578035236885074542612),(1989,9408663734191356371094),(1990,11806353092076256960529),(1996,8486529194685113376822),(1997,936861435589664925),(2008,1859789),(2009,1468229559052197894),(2012,138555176222816),(2015,1022632168259496368033604354070),(2022,7261974179028521453763783190454304),(2025,119687567288493311217205314),(2028,14905446628856175190060),(2029,11474167580812160262173),(2033,1711436585125814331),(2034,2251609936497299083896645445173292),(2039,257518126937683543927755554833),(2050,139103254282336),(2058,1445724207111176252),(2059,140752589668557),(2060,98530332310453589293457414),(2063,140751448440943),(2065,84931724737819969954897952),(2068,13134568225872583925796),(2073,72240992360238507778736264),(2074,13134550211474074664996),(2082,11363649248705133297709),(2089,10330573033780631748628),(2090,37782658519626953905217568),(2095,9150598493085333971064),(2096,28413003779749663887056916),(2097,9408956492908697215096),(2099,589329277412942559915836440584),(2102,2089328377956747197197809147445270),(2104,172884213794315999365151217887529065201710),(2111,11806488200064071442464),(2112,8523220018653901873302),(2114,10330573045877675646996),(2116,262474421489161483201370275844),(2117,96717939678192776861974537),(2125,8523251547150365376647),(2128,32038674262801896899411984),(2131,1153061709319626942),(2132,10330613578822467092497),(2133,13960265737),(2137,97020982933966261701959712),(2140,11806208965891655467037),(2141,467979722856769426562849890336),(2144,7674633752569565028488),(2153,1842008535035191302),(2157,4686035998007800373303),(2160,13960249479),(2165,765084727195139066520700239894),(2166,614073573708567749238702841976),(2167,1130507972356915350),(2172,12618036868861905264647),(2182,3468384250455507763219),(2190,38387896215218208723443743),(2192,37782879934618826499858473),(2195,14093884496544365289527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2728058 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25941bb83151c65 0x1c41ce8151166e 0x233c01d8c731aee 0x28bc09481351352) (w 0x17bc1058f871726 0xbc24c800114ea 0x8401a840d0046 0x2745c882ec8077)) (q (w 0x21841ed833b1136 0x103403987f70ffa 0x417c26e84aa80e3 0x233c3418dc914c2) (w 0x10341138a2f1e36 0xf741098aad0b4e 0xd43c68021005e 0x1ce01d8a830046))) (q (q (w 0x1840c581e316c1 0xf74039820712ca 0x1e34011802f0042 0xec54185a7006a) (w 0x2d8487081e2806b 0xd46f58de309ba 0x8c01d8a830b4e 0x2947908528806b)) (q (w 0x13dc56888f721a6 0x2b2c41388312046 0x34201dc5ef02da 0x176444088d91146) (w 0x172c28c85af09de 0xfe44b7407380da 0x6c670828500d6 0x6e46784dd09ca)))) (q (q (q (w 0x16ec6bb80730619 0xec036801b0b96 0x41c0178a9f14be 0x8c01a820b0bde) (w 0x1c0454c8bf9145e 0x84556800114ea 0x128c6c78e5e80d7 0xe0c358903480e7)) (q (w 0x16c426a8e551816 0x19e433a89731bb2 0x2b4458088fb167a 0x226444d88a12166) (w 0x4e434685ef0216 0x2460898aa51156 0x12a4039832f0365 0x1ac09c87fd0122))) (q (q (w 0x44c0178a9f14be 0x82c0ef8a8f0216 0x2fe45178023119e 0x453a87011532) (w 0x1ae01a8021155a 0xc3404ec06f01d1 0x1b400d85cb0b76 0x259200dca9f14be)) (q (w 0xc1c15382b9066a 0x1fdc3fe88611cbe 0x6c01d81390122 0x297c035840907fa) (w 0x44c083802f153e 0x82c0ef8a8f0216 0x2fe45178023006a 0x453a87011532))))) (q (q (q (q (w 0x277a00dc021155a 0x240c0f98f211b7e 0x1b4424788d911ee 0x82c2f7810b0486) (w 0x236442481ce80d7 0x27440990f9008a 0x13401d840907fa 0x6c4d4813508b6)) (q (w 0x297c3808a9900d6 0x42c089802f153e 0x2ab401a81df151e 0x82c0008a750bde) (w 0x22641ed401b8042 0xa1c14e80050ffa 0x2a7c52f8a99015a 0x436c517820b0bde))) (q (q (w 0x22042c380ba800b 0x14844803b008b 0x42c0898a9f14be 0x1dcc56f840d07da) (w 0x453a85ef155a 0x2a3c01780210416 0x6c555803503be 0x14a485983da800b)) (q (w 0x1409c8aa50ffa 0x2a7c52f809912ca 0x2b7c1f6810b0226 0xbc10585ef0ee6) (w 0x26a446781df151e 0x28bc011840d1a9a 0x2ab400d8aab21b6 0xd40008a750042)))) (q (q (q (w 0x1ff4811843a800b 0x1458c8e5f16e2 0xfb456f8459089e 0x2aac20687730a4a) (w 0x297c2f7820b0036 0x44c0178021153e 0xd40ef8a8f0216 0x160008a75155a)) (q (w 0x21143bc877b1bd9 0x4d422d889900ba 0x25941fd883500e6 0x1e843fb87fd1352) (w 0x1f84021905f0262 0x2a7c52f81811e3a 0x2bdc5b0819b14ea 0x84c82f86828037))) (q (q (w 0x6c3918aaa8077 0x2d8401d89a901be 0x2ab40028a830b4e 0xbc010800114ea) (w 0x42c08981070046 0xf44d44005806a 0xfec1478a2f0fba 0x453a86d71c06)) (q (w 0x6e00280230042 0x13c47508e9f1531 0x25bc44084dd09de 0x28ba01dc55f0b0e) (w 0x2a647088537050e 0x209c07584ef00aa 0x14a40b68acb21a6 0x3b2c30b803b0176)))))) (q (q (q (q (q (w 0x44c0838a9f14be 0xbc1f687a70216 0x453a85ef0416 0x2aac20681df151e) (w 0xc340e080210036 0x8c002803518e6 0xa1c00b8a608077 0x2b7a00bc3a502a6)) (q (w 0x1c542948cc30ee2 0x297c831896f0abe 0x1a544fd403d953e 0x363c18588611fc6) (w 0x2b6c0e88ce90952 0x23bc47688a3101a 0x42242c3867911ee 0x2a6401e853f0a52))) (q (q (w 0x1fdc467884d002e 0x4e45528a2f18ca 0xc3401d81290276 0x42c0898a9f14be) (w 0x17bc105802f07da 0x77c547800114ea 0x8400d8aab081a 0x14011803518e6)) (q (w 0x32a464e8c54802f 0x1b419780be8077 0xf61b28c7715f2 0xd641dd90ed087d) (w 0x28bc4678e33069a 0x35dc083820f007a 0xe74002802318e6 0x2a3c00b82430932)))) (q (q (q (w 0x29d42f7803503be 0x6c555840d0002 0x1e7a011c0210416 0x2be463b812906c6) (w 0x259419e80770076 0x5c1ce82430046 0x140ef8a8f0932 0x453a85ef081a)) (q (w 0x8400d8aab0416 0xa1c13886c6802f 0x11456540238e1e 0x3b2a01ec5ef07da) (w 0x10b454c90890c2e 0x1161f68a9f09de 0x8c54c868d0d7d 0x36dc2b280491216))) (q (q (w 0xf440988d50c2e 0x2b2c2ee8a031102 0x41c54f8a5f008a 0xfb4002810b0226) (w 0x2a3c2f7820b005e 0x28bc09a803503be 0x103400b89a90fba 0x29d4010801b1556)) (q (w 0x2bcc34940238002 0x20a44138b9115a2 0x228c8458868808b 0x15647b88ef009b) (w 0x13646c804d11a1 0x19e402685611599 0x10ec494852900aa 0xf9430b80451df2))))) (q (q (q (q (w 0x26a409a80230486 0x17bc10583ed002e 0x453a8a9f14be 0x10340ef8a8f005e) (w 0x5e010801b1556 0x2d8400dcde31bd5 0x1400b8a830043 0x2252002c035020e)) (q (w 0x5e240818920c6 0x188c31781e11351 0xbe1a08d968047 0x325a01acb130355) (w 0x2cea022c1790e4e 0x136102861b0c26 0x27643488c190119 0x329425287171eee))) (q (q (w 0x1f243bf822b214e 0x1ddc49340558dae 0x1ce4388b711fb2 0x156178837d00a9) (w 0x24631c81771119 0x10aa04cc75d1535 0x4e408b409d8482 0x28ca052cc3105b6)) (q (w 0x10642f7875d0bc2 0x32cc53b40ad8c36 0x2f65dd86748177 0x316042807f01b5) (w 0x1384064881302d9 0x103427b90890c2e 0x32610585ef1de6 0x9e4386825f10e9)))) (q (q (q (w 0x2dc43fb8915208a 0x1a341b28fd310c6 0x24ec445813c81a3 0x1bac8758dd5208a) (w 0x14a2070c3650c2e 0x23bc48389291f9a 0x3da074c5ef1052 0x14c40818637040e)) (q (w 0x3ae09d840d1a9a 0x278a07bcdc9001d 0xc207ec0050002 0xc610585390c2e) (w 0x292c018814b1445 0x3f400280bb14e2 0x3d3453540318002 0x40028031022f))) (q (q (w 0xc60028001138a 0x4098c1df14d9 0x365423680e6827b 0xcbc2d580b7041e) (w 0x226c10684a912b6 0x39b44be88cf09f6 0x267c09e82430da2 0x29bc4e88bef1446)) (q (w 0x82c20680310056 0x3f400080050176 0x45c0008005138a 0x2e92018c001000a) (w 0x17bc56889bf1afa 0xb5400240bb8c5a 0x222c4a2814c81cf 0x234446b882710ea))))))) (q (q (q (q (q (q (w 0x4ec29d80bb11b2 0x1d9c00240fd9ada 0x18b42f780fc822f 0x16d440b40fd8ee6) (w 0x21d4104803f02d6 0x8e427b892f104e 0x3f46b680bb08be 0xd9409d823304b2)) (q (w 0x77c0a58a3d143a 0x290452485ef0ee6 0x1fa451d8a35147e 0x1401581170f9e) (w 0x147a680e70062 0x39e2f7800a807f 0xd1c1408269008d 0xacc06280db059a))) (q (q (w 0x11e0ef8f1b194e 0x3ee2038d10d00e1 0x3aa07eca3118da 0x2a5453e8a290132) (w 0x1f9c07380fd0056 0xc401f81170fb6 0x4ec0814099800a 0x185c03884748207)) (q (w 0x113c22c840d0bc2 0x1292038c62d0a4a 0x434c2e385290abe 0x18c4aa8071020e) (w 0x31406d8bed0086 0x185c0ef8f1b194e 0x18b42f0897507da 0x40c5158a25015a)))) (q (q (q (w 0x3f4206808b0f9e 0x45c3ed87e701ce 0x26401f80050062 0x29fc0758a2480c7) (w 0x3f4031820b03fe 0x1f9c07387db007e 0x18e0028031022e 0x2314440803d0b19)) (q (w 0x157c070886301a2 0xfe4549800f0192 0x42c0ef845116c2 0xc0414f81070226) (w 0x4ec10580531de6 0x2a74553840d06ca 0x18c6388a33150e 0x1f3c01f802b0116))) (q (q (w 0x1408b87e701ce 0xf6002814b0062 0x25142548631058d 0x177446c88d71146) (w 0x44c08590891102 0x185c1f6877300a6 0x1494227840d0bc2 0xa643b6403f8c5a)) (q (w 0x14e01e80051d56 0x14a43fe90b3070d 0x1ff402180da80c7 0x260c4678e5f1e36) (w 0x2fcc04e805d1632 0x82c3168e6d134a 0x1dcc0738a7d1a9a 0x2a6c3f38243081a))))) (q (q (q (q (w 0x77c65987671512 0x295c54a8eab147e 0x14029803d0056 0x1940b640438062) (w 0x3a2032c24317e6 0x240447d8b3d13fe 0x3b40d7801e80e3 0x1b40328139026a)) (q (w 0x1a7426c815f0ae2 0xac0008adf00e2 0x90c51a82cf0746 0x28f4346803d0da2) (w 0x291c3b9804303be 0x28ec31680e71966 0x3aac02987670fce 0x36a00fc031000a))) (q (q (w 0x1962d58e8f1c9a 0x1394041812104f5 0x1945f1814901b6 0x2dc59281fd04c6) (w 0x26644ab88cf0b56 0x7c0f481f70412 0x90c51d8e6d12ee 0x1d9c51e8a470fce)) (q (w 0xf400081df1966 0x1475587a700a6 0x105404e80a48003 0x82c20581271326) (w 0x18a00fc62d0bde 0x4bc09c8617154a 0xfc2f083ed013a 0x18b42f7820b081a)))) (q (q (q (w 0x18e6598004807f 0x3c8427784271b6d 0x23dc16280650cf2 0x1fd4247896711b2) (w 0x90c368806b17e6 0x77c4d58a91119e 0xfc031898b01fe 0x14c01e8005003e)) (q (w 0x18b42f7820b0086 0x3d6200fc0010062 0x234452988fb0da2 0x56a01fc3d903be) (w 0x3794659894115b6 0x17bc316803f003e 0x3aac0218031007a 0x226c1e5401f800a))) (q (q (w 0x414c30e812f1262 0xfe21d840d0222 0x12a41e583370005 0x24ec451880d20fe) (w 0x24a4294803f020a 0x18dc31e80fb0876 0x29ea001c40d013a 0x1ff201fc1df1e9a)) (q (w 0x123c72f88d921f2 0x2740018bf300ba 0x40a2001c773081a 0x23f44fd81610dd6) (w 0x24d44068ba91602 0x18f4082893b125e 0x63c121840d0c6e 0x1ae3b9868d0da2)))))) (q (q (q (q (q (w 0x127472f8e090ff9 0x250413a8c25157a 0x1ac27d885511a2 0xc4206800303fe) (w 0x1b44000818f0486 0x10c01f868d007a 0x7c0318fb90ee6 0x3d340054003800a)) (q (w 0x4484001406b800a 0xfc368806b1ef6 0x400f80631f72 0x6002803d0086) (w 0x147558e591491 0x396454e40038002 0x13bc032401f8056 0x26b438688cf1622))) (q (q (w 0x23c68789691236 0x241c3368ca91252 0x226c41488d111de 0x10340a284fb131a) (w 0x32cc368868d155e 0xf45538a670872 0x140298001003e 0xe001820b0062)) (q (w 0xa00fc62507d9 0x19a001c0051cb2 0x600180050002 0xc40008f4d01cd) (w 0x43842874001800a 0x12b451c40038a2a 0xc613f83b8800b 0x2002c00514ed)))) (q (q (q (w 0xcc519403d8ec2 0xcc53740439446 0xcc4d64053953a 0xcc5434063933e) (w 0x14535406594d6 0x2a4c0198a6c800b 0x2c16b800480cf 0x2ef2002c0010be6)) (q (w 0xb5c53b406b85ae 0x16e02d8a7880e3 0x23e2f982d70015 0x71c44240998002) (w 0x121c33f8047029e 0x394c252800f0f02 0x1445b38681050e 0x26430787e10df2))) (q (q (w 0x42f9800b0f4e 0x6402840478932 0x1c4023805b0066 0x17cc005800500d6) (w 0xf2002c001007a 0x1d82023c001011e 0x3c4c000405b80b6 0x4789800480d7)) (q (w 0x3ca438d86aa800b 0x23e2cf843480e3 0x77c04ccf3f14d9 0x1c04002809d8002) (w 0x30f40008047177a 0x2002c001008e 0xd1465840479e46 0x2b60ef81d2814b))))) (q (q (q (q (w 0x22f205bc75f0001 0x2dc02386af05ae 0x1b3c05680050002 0x160028001016e) (w 0xe2056c2d71495 0x365406d40398066 0x2de10a835f030e 0x25f2064c65f0a65)) (q (w 0x3a068c98d0066 0x2da070c07118e6 0x185c5b140b78b56 0x21cc612817a81d3) (w 0x2b4431285b10eea 0x3ee1f58a6e81d7 0x2bdc2528c0d001d 0x267a07ecb611e1e))) (q (q (w 0x2c16b8a39141e 0x1fda01ec047007a 0x3c4c01e40ff825e 0xce45da403d8002) (w 0x42e16b8a388207 0x4344e041038206 0x1a4000410b8216 0x352438281028227)) (q (w 0x119c795888b128e 0x4089810b0b4e 0xf601e8047000a 0x401e80390181) (w 0xf60008f13008e 0x41207ec21301f9 0x17456d863b0c82 0x93422d889b0db2)))) (q (q (q (w 0x44420681f50326 0x3946f541038ee6 0xe601c8a7916c2 0xb5c6e380fd133d) (w 0x1ac0568103020e 0xe40028047007a 0x41c03580470002 0xe6023800100d2)) (q (w 0x190456d80ad0209 0x1e2444d86d90c76 0x40e2068193049a 0x3142d38bed01ed) (w 0x3f4109811b1e1e 0x40c16b897d133e 0xd8434a83a081ef 0x2c045c88adb071e))) (q (q (w 0x226444d854d0c76 0x116c3c4875f1c1a 0x42068193049a 0x171a081c1ff0ee6) (w 0x3d2082cb61094a 0x112401240f5a1de 0x71c0a980f5064a 0xdfc143800f094a)) (q (w 0x3dc20681ff0336 0x11c01e806b0072 0x3c5c01240f5800a 0x214394811903b6) (w 0x3d47d88bed0d8e 0x169c72981050d02 0x267c07d82870336 0x89c4e0810305ae)))))))) (q (q (q (q (q (q (q (w 0x3dc056840d03fe 0x14023803d0072 0x76c1e0402580d6 0x11245f680850232) (w 0x188c324805d001e 0x3ec1438e53004a 0x89c4e0819b0ee6 0xb5c4cf840d03fe)) (q (w 0x2b402380f70206 0x1401e803900d6 0x4c478a8000804b 0x1a403582d7004a) (w 0x37aa012c0470002 0x29e403180698caa 0x4023806505ae 0x392031c06b004a))) (q (q (w 0x37ac00c800309ba 0xb5c2d381df0fa6 0x18c2cd80198086 0x143c682d714f2) (w 0x11c035802500ca 0x62021c03d0002 0x3de44cf81f50912 0x10343c682d714f2)) (q (w 0x19402180d10002 0xf40358039004a 0x160028001008e 0x1600282d70139) (w 0x663b085f30015 0x28f2000c0050002 0x160ef8a27021a 0x3a000c06b0001)))) (q (q (q (w 0x5e4246901713ee 0x36a012c7d50caa 0x3147ad8d4b09ca 0xd6c5cc82228073) (w 0xe43e9800f0942 0x1f541e2834b1b4e 0x19a01ec1df134e 0x1adc89340439e2a)) (q (w 0x41fb87a2808f 0x160c3ab839880c7 0x1ae000854507ee 0x42a28af700c5) (w 0x2161c980e880c7 0x2462d886150121 0x2761ba811d04cd 0x2b60008353079d))) (q (q (w 0x272068cfdb1941 0x50c80c409d8002 0x1fdc2d98cf9180e 0x4ec1d1808b114e) (w 0x3d60008a1a81cb 0x3de00082d70259 0xe4a07dc63519d9 0x3a4200883b01e2)) (q (w 0x447407d86170c22 0x3c63b9863508b6 0x160a081c0010b25 0x2b4c7df41058002) (w 0x43630d81f08217 0x128c44c87430ff1 0x4461028413124e 0x44e000820f0769))))) (q (q (q (q (w 0x20e03e808301b5 0x99a08bc00104b5 0x415141198002 0x4860008ef48237) (w 0xe62093c00105e9 0x41cd412d8002 0x4e600085448263 0xe5208ec0010239)) (q (w 0x4092413d8002 0x4fe0008396824b 0xdc20a1c00106e9 0x41b941458002) (w 0x52e00082f28293 0x3ca0a6c0010849 0x408a40f38002 0x53e00084ca822b))) (q (q (w 0x4aa0a8c00109d1 0x4280412b8002 0x56e000850c82a7 0x19c20aec00102e5) (w 0x40c6415f8002 0x58e000862682c3 0x37e2003c001000d 0x430341678002)) (q (w 0x5ce000819882df 0x133a0bcc001034d 0x4342417b8002 0x616000868e82fb) (w 0x1bd20c3c0010385 0x40e241898002 0x636000879c8317 0x7920c7c0010fa1)))) (q (q (q (w 0x410c41978002 0x676000880e8333 0xb920d3c0010541 0x449f41a98002) (w 0x6b600089488357 0x124a0d7c001129d 0x402041b18002 0x6ce00086f28083)) (q (w 0x9720dac0010635 0x40ee41b78002 0x70e00082fa8373 0xbba0e2c00105f1) (w 0x40d141c78002 0x73600083d28347 0x55a0e8c00106cd 0x41e341578002))) (q (q (w 0x24e000809283a7 0x9520ecc00106a5 0x401641db8002 0x7760008494805b) (w 0x93a0f0c00106b9 0x423841e38002 0x79e00083b283cb 0x108a0f6c00104a5)) (q (w 0x401b41f18002 0x9e0008026806f 0x75a0f9c00109a5 0x415a41d78002) (w 0x47e000811e83eb 0x354a000c0010799 0x2d7464341f79802 0x55a0c9c4550326)))))) (q (q (q (q (q (w 0x52404641fb83b2 0x7fe7dc8aaa83fb 0xf8c3a18dad0dc1 0x11ac30d80f08407) (w 0x81e04780e281e3 0x11624680451aed 0x1d82104cf231555 0x18445c640138026)) (q (w 0x20dc19f817f019a 0x73c3fd82cb10d6 0x212450c8d751b96 0x251c20888991116) (w 0x249c780830118fe 0x4cc31a8ad901f6 0x28bc54f89a908aa 0x33610587730026))) (q (q (w 0xe9c4e685070a39 0x6541fd8f530356 0x4cc31a8c7f1132 0x8240098a2f1352) (w 0x3c8c5224013819a 0x77c0b78012819b 0x4c7918a748027 0x36a009c0b1019a)) (q (w 0x4740648f53169a 0x4e0098b831b42 0x4c064c01914e9 0x6b40bd80da8027) (w 0x47409280da819b 0x4940ed811881f7 0x36c08e81b082f7 0x7840f9817b19ba)))) (q (q (q (w 0x4c0a2801902de 0x29aa064c0c903be 0x4e00980c901ee 0x36406a806f0169) (w 0x129c069816c80df 0x2bb444c88270cf2 0x2d6105845518fe 0x79a064c1d90f95)) (q (w 0x34e0a583390fc6 0x32206ac1db0261 0x33207bc07f0502 0x7640a281f303ae) (w 0x27c0f18296819b 0x49406a413188fa 0x3dc04640d581b6 0x4e408d814903c6))) (q (q (w 0x67405681db01b6 0x352056c1d9039a 0x77c0b740d5835a 0x1fc14480c881ef) (w 0xce409880d28193 0x2db408b412583b2 0x34c04f81e30df6 0x27e0a581d90fc6)) (q (w 0x1bb437580af1b6d 0x2b6c0e787910ace 0x251c4a081771092 0x119c56c810d1e02) (w 0x8043b986350266 0x27341ef40af8c36 0x4742e3410d9ea6 0x262405789a9021a))))) (q (q (q (q (w 0x2a3c54f8a5f015a 0x33451785b91556 0x29d400981df1506 0x64541816f0032) (w 0x40c53a40af83be 0xc840d340cd8032 0x20404384970582 0x1f8c19c81d90f4e)) (q (w 0x81a086c0d3013e 0x1e9419387811a3a 0x2403d82ad02fa 0xce40ec814b01aa) (w 0x6d411280d30fc6 0x4c05781d9013e 0x64541816f019a 0x24c3b6401383be))) (q (q (w 0x3ea057c01300f7 0x2ba066c3bd050a 0x7d414840d381ee 0x386208ec75b028a) (w 0x28e4ae80a300ee 0x80c05187051a71 0x9cc22a8a7b0da2 0x1bac2c7413183be)) (q (w 0x33040c9820317ba 0x1b443b984131886 0x29ec13e827308aa 0xac53e8a7f149e) (w 0x40c059897f0026 0x77c05780d31476 0x71c008811c8207 0x34c0578103144a)))) (q (q (q (w 0x460098eab0026 0x44057816f14d5 0x7f40b9401183be 0x21ba009c443006e) (w 0xcfc79087690aca 0xc3c5768aef0cf2 0x82c11880b505c6 0x29146bc8bc708aa)) (q (w 0xe8c045862d153e 0x440738f230276 0x1fc39782c0815f 0x5740d480d50f46) (w 0xa140ae80d4816b 0x2d2069c1e104fe 0x312046c08d0f06 0x2341a382c10356))) (q (q (w 0x34c0f081f1011b 0x2bc3b08aab145e 0x1d8205ac01101ce 0x6e2069c01101ce) (w 0x51408c82c100fe 0x5cc1a3827f03c2 0x26240f081450272 0x34c5228a2f1bd2)) (q (w 0x2bc07380b50ee6 0x2a6a057c0110c5a 0x2ba05aca4717f2 0x1c1c7ae40af80f6) (w 0x17842488e4f0836 0x25dc7798adf0c36 0x22c3b9862d1912 0x28f4520813b0746))))))) (q (q (q (q (q (q (w 0x992081c1df21b6 0x3c6c031806b0df6 0x35ec45d406383be 0x1ae1058f21017a) (w 0xb6a05ec7611555 0x18b419b840f082a 0x113c430411d8416 0xffc02e415d88b2)) (q (w 0x2eb403541778ef6 0x42cc580882b167a 0x41fc44c889d1142 0x18b44c9817710c2) (w 0x4740ae811d0416 0x2a7c52f862d0376 0x1ac031898880d7 0x4407380bd1e26))) (q (q (w 0x1ac7898a4480d7 0x1a7a035c0af0022 0x175c03a874501da 0x19e42b0823b0fee) (w 0x4b4430843b184a 0x23ec4698b3d16e2 0xfec200878f1062 0x25044a189450c22)) (q (w 0x2af4275805d128e 0x82c58c862d15be 0x3ac47640758ee6 0x18b467380c30cea) (w 0x220400e80fe8187 0x15ac2b280db0876 0x2a646568c9f2046 0x2b7c52f8db30186)))) (q (q (q (w 0x28bc0a2820b1632 0x18b45478de921b6 0x3ae0ef89a90ee6 0x259406d8f6f1531) (w 0x3a42c3801d1f9a 0x309433a86790ffa 0x234c4848b3d0876 0x251c4a189451062)) (q (w 0x219c41c88cf01d6 0x113c72f89a910c2 0x297c03a844908b6 0x5141058b19153e) (w 0x262409c90db145e 0x1dcc3168a8f1bd2 0x37c474d401d83be 0x82c3b0801d00eb))) (q (q (w 0x7600880e70c5a 0x7451e8df51489 0x1ac00880af01ce 0x54c132401d83be) (w 0xac65980b480d7 0x7400881b31242 0x13ac042805c816b 0x30c59340858ee6)) (q (w 0x397c433883901d2 0x157c0788085089e 0xfe456f8b19001e 0x28a40cd813916c2) (w 0x22c4618a271456 0x82c03a90db0ee6 0xac0d981df0c5a 0x74057801101ce))))) (q (q (q (q (w 0x16448554075816a 0x214c07a800f02d6 0x4e45b083f9104e 0x1d1c7a184ef0336) (w 0x3ac413981030176 0x1dcc0d98a1d0276 0x28fc368868d146a 0x39c0ef8a3d0056)) (q (w 0x2bc00880b500ea 0x434112401d803a 0x1d60ec8125036a 0x1d2042cc3d1555) (w 0x35411280c90102 0x52c3f181b5013e 0x173c0ec80ad010a 0x1f8c0c640758022))) (q (q (w 0x2165088aaa8103 0x15d4715810f01b9 0x23b4100813b1326 0x1b4413980bb1d62) (w 0x2a7c54789891532 0x18b40428f130102 0x2592040c1df0276 0x52c78989a90306)) (q (w 0x19144138cab017a 0x18b409d83910102 0x21604d8a2e8103 0x2140db81c31555) (w 0x39c2e780750102 0x3f9203ac011003a 0x2c9c0c883e10836 0x15d47658adf09d6)))) (q (q (q (w 0x1dcc31682010c36 0x20405689888103 0x4ec7898a9f151e 0x441d1808b01ce) (w 0x2160ef801d00ea 0x3e641fd80c901a9 0x80430d85ed0bc2 0x2b40ec81b712ea)) (q (w 0x42ec06a409b83be 0x26241c282010c36 0x764056809b145e 0x4400e808501ce) (w 0xbf4096408580ea 0x4142e68757014e 0x2ec413409b8272 0x2ac4b28a991956))) (q (q (w 0x4ec6658341016e 0x1e3409c81cd0422 0x2044c483911352 0x22c09d8a9f151e) (w 0x39c78981df0746 0x21403a8011003a 0xf8420d8316810b 0x178459384eb026a)) (q (w 0x2624100861b0102 0x2a7c5478a2f038a 0x21407380d314be 0x126431680750ee6) (w 0x3aac0ef8011003a 0x3c4c802401d803a 0x1d600e8a850022 0x2c046bf80470755)))))) (q (q (q (q (q (w 0x7409d800b15a6 0x5b2023c4550022 0x14740f2806d0166 0x3ac42d584ef0262) (w 0x1ec13986d10146 0x188c4d08047104e 0x14c409d84550722 0x1d43b9800b14f6)) (q (w 0xac53e80111476 0x63a005c1df003a 0x2892008c145019a 0x34c541800b0366) (w 0x1874838400b803a 0x7600e80b0808f 0x4ec64c88b101c9 0x2c755801c80eb))) (q (q (w 0x29b400ec2d70017 0x4e407e408183be 0x2067898080810b 0x2a3c005866b007d) (w 0x79a01fc1df0102 0xe2040c127092e 0x1b5453780398356 0xfc005875f0d9e)) (q (w 0x3ec0c0409f803a 0x29e13281168147 0x1854376831301f1 0x34460a805d0c3a) (w 0x48411b40ab9886 0x388c18080aa815b 0x4cc0f587730826 0x744f440ab88ce)))) (q (q (q (w 0x3c4c00ec00b013e 0x88c68e9032813f 0x1cec004807f20be 0x28c78e8b671dd2) (w 0x6341a385a70df2 0x2be0ec87e10352 0xcfc0de80cb0135 0x201c0b8886d0272)) (q (w 0xc241fd84111312 0x2ac0fb83010962 0x37c31f8ba11a9a 0x297c54f803f1352) (w 0x1dcc22a801d0276 0x310c023805c8137 0x25c20983011982 0x297c54f801d1312))) (q (q (w 0x11e01f877308aa 0xe654c80390015 0x11c20987091829 0x4ec00580851312) (w 0x26c01c8773003a 0x2c0578aab0073 0x78451781d9148a 0xa04046409b813e)) (q (w 0x1f840c481a90146 0x2c33581ff011b 0x27c04d80390163 0x46c09c89888073) (w 0x42059c3fb0826 0x2cc6a689a919c2 0xe4517814502f6 0x27c04d80b10f4e))))) (q (q (q (q (w 0x13d458f4011803a 0x1e9c2d3873d0e06 0x20401cc1df0016 0x1e342e787a70746) (w 0x7ec19c87ed0162 0x49c06a40818016 0x7ec3f683850072 0x20451783390016)) (q (w 0x2c43c68011148a 0x742e7809f0136 0xe601f8f3f0023 0x47c09682fd04c9) (w 0x2060ef8139037e 0x3d9a04dc12102ad 0x68c82f82230152 0x1be40518f1d16ce))) (q (q (w 0x6a40c4818d0b4e 0x392c06d409f8fc2 0x13c2d68a99030a 0x25944c4827302e2) (w 0x2ac0fb84b1065e 0x55431f8ba103f2 0x2a7c01f89a901be 0x1dcc22a813b14be)) (q (w 0x4415e809f1556 0x742e78a2f0932 0x12fa027c0390016 0x115404b80470662) (w 0x27c555804f010a 0x440058499057a 0x7401c8a2f0276 0x11c7618a44808f)))) (q (q (q (w 0x29a027c00b0072 0x12d425b81490346 0x29e0ef819f06ae 0x20c42e3810706d5) (w 0x1ec433489470b76 0x29c39d87050afa 0x4ec2e787a7163e 0x28455587730fda)) (q (w 0x28bc233801d0c7e 0x8844b285a70022 0x291400589a9009e 0x29145078039008e) (w 0x11e0058039008e 0xfec4b2821d0101 0x18c5558d4d03f2 0x20c05c404f8016))) (q (q (w 0x24111834d0152 0x1a2c0d481890356 0x169c3f086f90146 0x2aac2098d4c8013) (w 0x2c02789890012 0x462004ca451352 0x1ec2027c1df00d6 0xdac4138b01203e)) (q (w 0x68c053804f020e 0x1dcc09081350c7e 0x8844b280a11556 0x51400487ed0256) (w 0xe44d480470022 0x18e005801d0b4e 0x1bac35d826f1621 0x13641968ddd0e0a))))))))) (q (q (q (q (q (q (q (w 0x2445d485c500be 0x303c1df824b11f6 0x1a343688829104e 0x45454c836b0516) (w 0x13c25e909b020e 0x6ac0d180a701b6 0x48409a8145153e 0x18c22484610256)) (q (w 0x25940508aab007e 0x26243f6812b0442 0x440a28009015a 0x744d4800b008e) (w 0x417c78e40098072 0x6940b2405f8df2 0x162c03b833d01b2 0x208410b88c512ca))) (q (q (w 0x227c34188631056 0x18dc2ea86eb113a 0x15c25186230c7a 0x2c335805d1886) (w 0x1dcc00e8a5f153e 0x35a031c413007e 0x3a043d485650ade 0x1e5430a861d0a52)) (q (w 0x227c5808adb1042 0xcf442888991136 0x219c209877300ee 0x145c34480fa80d7) (w 0x1840418b6109ba 0x1ac4b281450356 0x1862248459089e 0x2aac3b98b1900c6)))) (q (q (q (w 0x169c042898900be 0x2a7c008801d007e 0x26c522802d14be 0x11c01c800b0012) (w 0x16dc3f588ba80c7 0x18f431b86eb113a 0x17462180570946 0x104c01f8773003a)) (q (w 0x2aac3b98b1900c2 0x169c042805f1312 0x2a7c008801d007e 0x26c522802d14be) (w 0x11c01c800b0012 0x2f8485c400980c6 0x3d340044011945a 0x137400140098016))) (q (q (w 0x77c78980668007 0x2e0ef8a8f0012 0x65c36b866309bd 0xb678a800a803b) (w 0x2ab453a83d71555 0x68201cc009005a 0x2d7c39f90611132 0xfe22985ef0c5e)) (q (w 0xfc54180af0119 0x740c689a91312 0x11e0048aad0f92 0x209c4c788b1000d) (w 0x18bc01f873f20c2 0xfe2f7820b0276 0xb451780471555 0x8b425240398072))))) (q (q (q (q (w 0x11e09c810516c2 0x16e471f80fb0b8d 0x15e0048aad14ea 0x38a02ec4511239) (w 0xdbc39e85810ab6 0x88c043815906b6 0x15a02fc1df0b4e 0x82c6d14061805a)) (q (w 0x13c402640638826 0x137487040678c56 0x37ac250805f1bc6 0x11c24c87d50b4e) (w 0x17e004878d155a 0x2ab401c80e700d2 0x1ae0048061005a 0x43e4040cc1d1aad))) (q (q (w 0x21601f862f04f2 0x23bc55a802719c5 0x212c3758a810b12 0xe4c14d8b7101d2) (w 0x21e228820b0822 0x236315858720d9 0x226c65e84db1329 0x1bb47b4833b114a)) (q (w 0x21c0918b711176 0x1a7a043c4510416 0x23ec013806f0a96 0x23dc4778ab51046) (w 0x212c3758a810b12 0xa6c5b880e9103a 0x104424d83931fb2 0x1a7a013c4510416)))) (q (q (q (w 0x136c337806f05d6 0x32f435988fb1042 0x229444c889b113e 0x207c3768f690676) (w 0x185c0748b711176 0x2340a084510d1a 0x3da2037c13b0416 0x13845b886ed202a)) (q (w 0x234043802700de 0x4ec346814108a2 0x2940cc40278416 0x2724107808f0646) (w 0x26a4639802712ca 0x82c7798301010a 0x2c04580471506 0x4ec5568a9f0072))) (q (q (w 0x1ac030802d145e 0x17c541406f8012 0x281a02fc9a900c6 0x1bac616879b0a82) (w 0x36dc3768c2c80c7 0x1ce30d841300e6 0x12a434f82e12141 0x24ec49a88a311fa)) (q (w 0x1bac616879b0a82 0x114430d841300e6 0x3bcc18080271cfa 0x9e09d868d00ce) (w 0x70401380691505 0x1bc4c4809700be 0x2a7c01c800b0116 0x1840168a2f155a)))))) (q (q (q (q (q (w 0x21da005c00900d6 0xc2013c0db02be 0xb60f081450916 0x10a013c0fb004d) (w 0xc678981df0012 0x4dc0f182f70299 0xa141de83b900b2 0x5140bd8173004e)) (q (w 0x2ab4013c02d03c2 0x1abc348800b0062 0x2e0ef80090932 0xb6789800900b5) (w 0x4b2018c18b1c21 0xc4157828301e6 0xe9409c81430b7a 0xedc2ad8e7a8073))) (q (q (w 0x139471681d30082 0xe406280db03b6 0xe60ef8139074a 0x16f404e82b10061) (w 0x2400983a50786 0x4e63981d10072 0x19401980510079 0x2c029802d1e46)) (q (w 0x13bc708402d8012 0xb6789802c8063 0x1a6c833403980ae 0x82c229862f007e) (w 0xedc50240418bde 0x21042228d77001e 0x11243118c9700e2 0x104c30d8e7d1d96)))) (q (q (q (w 0x82c09d80131312 0x26a400e8aab0bde 0x2a6401c870f0082 0x2ab40458a2f0016) (w 0x349a009c009005a 0xf4402580490102 0x18bc01f873f104e 0x131c01e40398bde)) (q (w 0x2ab40058a99134e 0x2401680131506 0x1a440138a9c8027 0x542013c1df0012) (w 0x5140ed82bf028e 0x1b02016c28703c2 0x24000802d06aa 0x7840a28287077a))) (q (q (w 0x4c24c800b004e 0x2ab40008a98804f 0x240058013004e 0x764130400180f6) (w 0x1e40ec809d018a 0x2e00480011492 0x2c0198f250181 0x222009c0090002)) (q (w 0x3540f3807f006e 0x7643eb833903da 0x2c0008013148a 0xcc78980c08027) (w 0x9e00480010016 0x169c6f186510005 0x5400582d71bd6 0x9c5228a830fae))))) (q (q (q (q (w 0xe009800b0002 0xc0498ec51491 0xa000c0090002 0x31a000c0011d56) (w 0x2413983ab1cce 0x50c02740038002 0x114413681108017 0x18ac06740138002)) (q (w 0x101c3ca877516e2 0x2e2456d8b3d0dd6 0x214419e889b1142 0x186c10290550826) (w 0x84401740158002 0x44a013c1cd0272 0x13a016c5ab0106 0x41478d82bd0eae))) (q (q (w 0xbe00081ef0272 0xce38284490985 0xfe405f81ab0105 0x4e40e983150b56) (w 0xf66fa8a92806f 0x77c000800916b6 0x1b41558968807f 0x26b42c8851d006e)) (q (w 0x82c01c800f09de 0x2d8436882731d62 0x3aac54e8a4907f2 0x4e401f8aad0056) (w 0x2d6c03c8a9314ce 0x24000816f0276 0xf4000403783be 0x3fba01ec1df0012)))) (q (q (q (w 0x42a020c001067a 0x114422588071c72 0x5b456a8011104e 0x25a42d5851d00da) (w 0x3ac427784f10082 0x2a7452486d104e6 0xf4556802b1d56 0x4ec01b898d0402)) (q (w 0x2d6c5498aa702de 0x460ef80010012 0x28cc01f81b31559 0x2a4a008c0090022) (w 0x416b8a791a3e 0x2ab2015c1df0012 0x44543802b1d52 0x430408a40118012))) (q (q (w 0x2015c22f042a 0x1b4089403781ee 0x4ec655816d12ca 0x13b45b8403d8002) (w 0xc04540805d1ed2 0x228409d820b1de6 0xfe41888f7105e 0x83c7198d950015)) (q (w 0xf401f8965030e 0x2a7c09c8c731aee 0x396400e8aab0416 0x2b4403a400b8002) (w 0x24ec497888b1062 0x18ac03986eb0f36 0x4154765801510c2 0x262430d80130826))))))) (q (q (q (q (q (q (w 0x2aac1808ef30016 0xaf401c89a9003a 0x2a7c04584990416 0xdc09d8e59151e) (w 0x2e0ef80010022 0x86c1af831f0759 0x73409c8cab12ca 0xc454c40138002)) (q (w 0x2bfc693801584d6 0x4c4138ad10a6e 0x396401380231352 0x58c55540138002) (w 0x77c080401d948a 0x40a457f88f88047 0x1bb411f80231532 0x4547878d05be))) (q (q (w 0x1b4434b402383be 0x3ecc6ec85610b1a 0x349c2ec86730e8a 0x222447d88d7167a) (w 0x18bc011836d1106 0x25941af813b153e 0x77c0008a8f118e 0x8c01589a88047)) (q (w 0x22ac45a801d0c36 0x1b42d58d7b0ffe 0x5a40b689650212 0x4ec655843b1162) (w 0x291400989890402 0x4e00080111cb2 0xfcc57f80151599 0x560008ad10c5e)))) (q (q (q (w 0xc32586ed14c9 0x5c54c86d10d1a 0x58c55580151352 0x209c47d8ad31752) (w 0x2c52280131052 0x2a7c01b808b0276 0x40088e59151e 0x4472c8a2f03be)) (q (w 0x12bc00c803701ce 0x3e6a001c0110032 0x3840cc84dd0b3a 0x2e24681452102) (w 0x4e72c80551555 0x72476a85671b6d 0x2b4430b884911da 0x3bcc2ec87cd11b2))) (q (q (w 0x5bc31781350416 0x16cc07781df0002 0xd2484288b1000e 0x2a7c009820b0876) (w 0x4d40088e5914be 0x1e0ef800102de 0xebc790856108ad 0x23dc566844d1daa)) (q (w 0x20bc4188ad11142 0x82c3178007104e 0x297c54f801302de 0x77c00080111cb2) (w 0x1a343688c7a800f 0xa41358a99054a 0x59c7c5800b048a 0x10ec62a90a90252))))) (q (q (q (q (w 0x66c52f8a8f028a 0x233c016896500ee 0x2e0ef80011cb2 0x11bc11d83110549) (w 0x3da41fd8401025a 0x21644508f8d041a 0xcf4005882d105e 0x233c016896500ee)) (q (w 0x66c09c80071352 0x5bc10581450746 0x440098e59153e 0x1e0ef80090002) (w 0x2e09a862f1d95 0xcf42708fd305b5 0x18c45d40158002 0x104c00f861b00ce))) (q (q (w 0x1464277804c802f 0x3c29f84dd1fa6 0x763878441192e 0x5e00086d1002d) (w 0x213c04a81710069 0x3c041853f030a 0x1c3c220801d192e 0x544b280171532)) (q (w 0x2a946bd88cb1032 0x297c54f8129025e 0x104c00589a920aa 0x39640b78a8f0c36) (w 0x77c000820b1aba 0x7400b8a98801f 0x2594084806d1af6 0x3c01d816902da)))) (q (q (q (w 0x2c4d48a5f153e 0x5bc547861b0826 0x77c0008e590416 0x12a44008d88801f) (w 0x20bc56d88a11b56 0x1234022800f1052 0x104c82a800b1352 0x2a3c00389890c36)) (q (w 0x82c1d18e59153e 0x4008801302de 0x5bc07381df0012 0x77c00080030032) (w 0x13c7a98cce800f 0x5840bc80fb03aa 0x2914090814f035e 0x2e00081451cb2))) (q (q (w 0x640058007095d 0x29d2001c0110006 0x77c00082d70132 0x3e72c8f13000f) (w 0x72c48a8175100d 0x26dc66f85d30e1a 0x222448588471b0e 0x2a643688c87110e)) (q (w 0xcbc19b83311b4e 0x114c09d8a8f153e 0x4e0ef80010012 0x3472580fb02b5) (w 0x25ec64383631532 0x4c24f889915a6 0x169c4d4822308a6 0x104c3ea84a103d2)))))) (q (q (q (q (w 0x262424c809f1556 0x82006c0011cb2 0x352c7ab40139cb2 0x3ec842807d104e) (w 0x342298013020e 0x28bc03489a90446 0xaf40178007001e 0x443ea8e590942)) (q (w 0x1e00084990006 0x2b4c0858033190d 0x4c083836b104e 0x2a644b286d104e6) (w 0x291409d834b0442 0x3c4c5178a8f162e 0x3043ea8e590942 0xb5c3358011000e))) (q (q (w 0x240ef80010006 0x77c04c8000800f 0x3600182d71e26 0x6a007c1dd0041) (w 0xc54182401389ba 0x4f409f8de30f76 0x33946f58485026e 0x1f40098cbb0d12)) (q (w 0x88c006800f01f6 0x1f542508047004a 0x4400381dd028a 0x12006c4990006) (w 0x3400580c11a3e 0x4416b80070746 0x480010006 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h36 h42 h56 h58 h59 h64 h76 h100 h106 h108 h110 h116 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2728058 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u12 Z790 12),Z4033,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1504,(R u37 Z2291 37)⟩,⟨⟨Z179,Z3572,Z179,Z179⟩,⟨Z968,Z4136,Z968,Z968⟩,Z1589,(R (R Z2482 u108 108) u110 110)⟩,⟨⟨(R u65 Z449 65),Z3782,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1111 85),(R u100 Z1798 100),Z2797⟩,⟨⟨(R Z644 u5 5),Z3953,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1293,(R u101 Z2000 101),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3395,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z823,Z4052,Z823,Z823⟩,Z1530,(R Z2354 u42 42)⟩,⟨⟨Z292,Z3618,Z292,Z292⟩,⟨Z1001,Z4157,Z1001,Z1001⟩,(R (R Z1628 u28 28) u64 64),(R Z2567 u58 58)⟩,⟨⟨(R u106 Z503 106),Z3835,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u85 Z1166 85),(R u37 Z1873 37),Z2858⟩,⟨⟨Z684,Z3972,Z684,Z684⟩,(R Z1340 u122 122),(R u120 Z2051 120),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨⟨Z87,Z3456,Z87,Z87⟩,⟨Z897,Z4073,Z897,Z897⟩,Z1549,Z2402⟩,⟨⟨Z344,Z3670,Z344,Z344⟩,(R Z1040 u116 116),Z1656,Z2636⟩,⟨⟨Z532,Z3882,Z532,Z532⟩,(R Z1206 u56 56),(R u37 Z1906 37),(R u57 Z2924 57)⟩,⟨⟨Z724,Z3991,Z724,Z724⟩,(R Z1393 u123 123),(R u121 Z2106 121),(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z930,Z4098,Z930,Z930⟩,Z1569,Z2427⟩,⟨⟨Z401,Z3739,Z401,Z401⟩,(R u21 Z1077 21),(R u100 Z1751 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u12 Z574 12),Z3912,(R u12 Z574 12),(R u12 Z574 12)⟩,Z1229,(R u37 Z1959 37),(R (R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z773,Z4014,Z773,Z773⟩,(R u21 Z1449 21),Z2214,(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3335,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u12 Z795 12),Z4037,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1511,(R u101 Z2317 101)⟩,⟨⟨(R Z188 u76 76),Z3578,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z972,Z4141,Z972,Z972⟩,Z1596,(R Z2486 u108 108)⟩,⟨⟨(R u12 Z460 12),Z3787,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u21 Z1130 21),Z1808,Z2824⟩,⟨⟨Z651,Z3958,Z651,Z651⟩,(R (R Z1311 u28 28) u58 58),Z2026,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3433,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z830,Z4058,Z830,Z830⟩,Z1537,Z2386⟩,⟨⟨(R Z298 u69 69),Z3639,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1013 u28 28),Z4161,(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R (R Z1632 u28 28) u64 64),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z512,Z3861,Z512,Z512⟩,(R u85 Z1170 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2894 120)⟩,⟨⟨Z694,Z3978,Z694,Z694⟩,(R (R Z1365 u28 28) u59 59),(R u100 Z2055 100),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3467,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z903,Z4078,Z903,Z903⟩,Z1553,Z2412⟩,⟨⟨(R Z352 u69 69),Z3694,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1057 21),(R u37 (R u1 Z1666 1) 37),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z555,Z3896,Z555,Z555⟩,Z1216,(R u37 Z1911 37),(R u57 Z2928 57)⟩,⟨⟨Z746,Z3999,Z746,Z746⟩,Z1425,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3528,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z934,Z4102,Z934,Z934⟩,Z1573,Z2434⟩,⟨⟨Z405,Z3752,Z405,Z405⟩,(R u21 Z1081 21),(R u106 Z1755 106),Z2753⟩,⟨⟨(R (R u12 Z588 12) u28 28),Z3917,(R (R u12 Z588 12) u28 28),(R (R u12 Z588 12) u28 28)⟩,(R u57 Z1245 57),(R u37 Z1969 37),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z777,Z4018,Z777,Z777⟩,Z1470,(R (R Z2221 u108 108) u123 123),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3347,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z806,Z4043,Z806,Z806⟩,Z1515,Z2332⟩,⟨⟨Z262,Z3608,Z262,Z262⟩,⟨Z983,Z4146,Z983,Z983⟩,Z1602,Z2537⟩,⟨⟨(R u12 Z471 12),Z3816,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u21 Z1140 21),(R u100 Z1848 100),(R u120 Z2838 120)⟩,⟨⟨Z660,Z3962,Z660,Z660⟩,Z1316,(R u120 (R u100 Z2043 100) 120),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3439,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4063,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1541,Z2390⟩,⟨⟨Z318,Z3647,Z318,Z318⟩,Z1018,Z1644,Z2600⟩,⟨⟨(R u12 Z517 12),Z3874,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1187,(R u101 Z1892 101),(R u120 Z2905 120)⟩,⟨⟨Z700,Z3982,Z700,Z700⟩,Z1372,(R u57 Z2076 57),(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3505,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z921,Z4086,Z921,Z921⟩,Z1558,Z2416⟩,⟨⟨Z371,Z3718,Z371,Z371⟩,(R u85 Z1062 85),(R u101 (R u65 Z1692 65) 101),Z2651⟩,⟨⟨(R Z559 u76 76),Z3900,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1220,(R u101 Z1932 101),(R u121 Z2941 121)⟩,⟨⟨Z751,Z4003,Z751,Z751⟩,Z1433,Z2171,Z3296⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3557,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z944,Z4127,Z944,Z944⟩,Z1580,Z2439⟩,⟨⟨(R u1 Z417 1),Z3760,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1086 21),Z1782,(R Z2777 u56 56)⟩,⟨⟨Z618,Z3943,Z618,Z618⟩,(R u121 Z1265 121),(R u101 Z1985 101),Z3105⟩,⟨⟨Z781,Z4024,Z781,Z781⟩,(R u85 Z1487 85),(R u12 Z2233 12),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3375,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z813,Z4048,Z813,Z813⟩,Z1519,Z2344⟩,⟨⟨Z287,Z3614,Z287,Z287⟩,⟨Z989,Z4151,Z989,Z989⟩,Z1606,(R Z2563 u58 58)⟩,⟨⟨Z491,Z3824,Z491,Z491⟩,(R u21 Z1145 21),(R (R u100 Z1867 100) u116 116),(R u120 Z2842 120)⟩,⟨⟨(R Z670 u69 69),Z3966,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1336 u122 122),(R u120 Z2047 120),(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3447,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4069,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1545,Z2395⟩,⟨⟨Z332,Z3663,Z332,Z332⟩,Z1036,Z1650,(R Z2615 u59 59)⟩,⟨⟨(R u12 Z521 12),Z3878,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1194,(R u101 Z1898 101),(R u120 Z2909 120)⟩,⟨⟨(R Z720 u110 110),Z3986,(R Z720 u110 110),(R Z720 u110 110)⟩,(R Z1389 u123 123),(R u121 (R u106 Z2093 106) 121),Z3247⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z925,Z4090,Z925,Z925⟩,Z1562,Z2421⟩,⟨⟨Z379,Z3724,Z379,Z379⟩,(R u85 Z1069 85),Z1712,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u12 Z566 12),Z3905,(R u12 Z566 12),(R u12 Z566 12)⟩,(R u120 Z1224 120),(R u101 Z1938 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z763,Z4008,Z763,Z763⟩,(R Z1443 u76 76),(R Z2193 u59 59),Z3300⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3566,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z956,Z4132,Z956,Z956⟩,Z1585,(R Z2460 u64 64)⟩,⟨⟨(R u65 Z441 65),Z3775,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1106 85),(R Z1787 u36 36),(R u120 Z2793 120)⟩,⟨⟨Z631,Z3947,Z631,Z631⟩,(R u121 Z1277 121),(R u101 Z1996 101),(R u57 Z3117 57)⟩,⟨⟨Z785,Z4028,Z785,Z785⟩,Z1496,(R u37 Z2278 37),Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3331,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z791,Z4034,Z791,Z791⟩,Z1506,Z2299⟩,⟨⟨(R u100 Z180 100),Z3574,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z969,Z4138,Z969,Z969⟩,Z1591,(R (R Z2483 u108 108) u110 110)⟩,⟨⟨(R u65 Z450 65),Z3783,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1112 85),(R u100 Z1799 100),Z2804⟩,⟨⟨Z645,Z3954,Z645,Z645⟩,Z1296,Z2009,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3399,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z824 u76 76),Z4055,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1532,Z2382⟩,⟨⟨Z293,Z3619,Z293,Z293⟩,⟨Z1008,Z4158,Z1008,Z1008⟩,(R (R Z1629 u28 28) u64 64),Z2586⟩,⟨⟨(R u106 Z504 106),Z3840,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u85 Z1167 85),(R u37 Z1875 37),(R u120 Z2887 120)⟩,⟨⟨Z687,Z3973,Z687,Z687⟩,Z1341,Z2052,(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨⟨Z88,Z3458,Z88,Z88⟩,⟨Z898,Z4074,Z898,Z898⟩,Z1550,Z2404⟩,⟨⟨(R Z348 u69 69),Z3689,(R Z348 u69 69),(R Z348 u69 69)⟩,(R Z1041 u116 116),Z1657,Z2639⟩,⟨⟨Z550,Z3883,Z550,Z550⟩,Z1213,(R u37 Z1907 37),(R u57 Z2925 57)⟩,⟨⟨Z736,Z3992,Z736,Z736⟩,Z1421,(R u121 Z2109 121),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3522,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z931,Z4099,Z931,Z931⟩,Z1570,Z2428⟩,⟨⟨Z402,Z3742,Z402,Z402⟩,(R u21 Z1078 21),(R u106 (R u100 Z1752 100) 106),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u12 Z578 12),Z3913,(R u12 Z578 12),(R u12 Z578 12)⟩,Z1235,(R u37 Z1960 37),(R (R (R (R Z3076 u28 28) u58 58) u59 59) u188 188)⟩,⟨⟨Z774,Z4015,Z774,Z774⟩,(R u21 Z1452 21),(R (R Z2217 u108 108) u123 123),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u12 Z796 12),Z4040,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1512,(R u101 Z2320 101)⟩,⟨⟨Z247,Z3579,Z247,Z247⟩,⟨Z979,Z4142,Z979,Z979⟩,Z1597,(R (R Z2487 u108 108) u110 110)⟩,⟨⟨(R u12 Z462 12),Z3789,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u21 Z1131 21),Z1809,(R Z2829 u56 56)⟩,⟨⟨Z654,Z3959,Z654,Z654⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2032 u36 36) u56 56),Z3155⟩⟩,⟨⟨⟨Z61,Z3434,Z61,Z61⟩,⟨(R u21 (R u1 Z836 1) 21),Z4059,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1538,Z2387⟩,⟨⟨Z305,Z3641,Z305,Z305⟩,⟨(R Z1014 u28 28),Z4165,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1635,(R Z2592 u122 122)⟩,⟨⟨(R u12 Z513 12),Z3866,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u85 Z1171 85),(R u101 Z1889 101),(R u120 Z2895 120)⟩,⟨⟨Z695,Z3979,Z695,Z695⟩,(R (R Z1366 u28 28) u59 59),(R u120 (R u100 Z2056 100) 120),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z904,Z4083,Z904,Z904⟩,Z1554,Z2413⟩,⟨⟨Z353,Z3696,Z353,Z353⟩,(R u21 (R Z1059 u5 5) 21),(R u37 (R u1 Z1672 1) 37),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z556,Z3897,Z556,Z556⟩,(R u120 Z1217 120),(R u37 Z1912 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z747,Z4000,Z747,Z747⟩,Z1427,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3293⟩⟩,⟨⟨⟨Z139,Z3545,Z139,Z139⟩,⟨Z936,Z4124,Z936,Z936⟩,Z1574,Z2435⟩,⟨⟨Z406,Z3756,Z406,Z406⟩,(R u21 Z1082 21),(R u106 Z1756 106),Z2770⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z3940,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,(R u57 Z1248 57),(R u37 Z1970 37),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u12 Z778 12),Z4019,(R u12 Z778 12),(R u12 Z778 12)⟩,(R u85 Z1475 85),(R Z2222 u123 123),Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z807,Z4044,Z807,Z807⟩,Z1516,Z2333⟩,⟨⟨Z264,Z3610,Z264,Z264⟩,⟨Z984,Z4147,Z984,Z984⟩,Z1603,Z2541⟩,⟨⟨(R u12 Z473 12),Z3817,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u21 Z1142 21),(R u100 Z1857 100),(R u120 Z2839 120)⟩,⟨⟨(R Z665 u69 69),Z3963,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1317,(R u100 Z2044 100),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3443,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4064,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1542,Z2391⟩,⟨⟨(R Z323 u5 5),Z3649,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1020,Z1645,Z2604⟩,⟨⟨(R u12 Z518 12),Z3875,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1188,(R u101 Z1894 101),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z705,Z3983,Z705,Z705⟩,Z1373,(R u57 Z2080 57),Z3239⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3508,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z922,Z4087,Z922,Z922⟩,Z1559,Z2417⟩,⟨⟨Z372,Z3719,Z372,Z372⟩,(R u85 Z1064 85),(R u101 (R u65 Z1698 65) 101),Z2656⟩,⟨⟨(R Z560 u76 76),Z3901,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u120 Z1221 120),(R u101 Z1934 101),(R u121 Z2942 121)⟩,⟨⟨Z755,Z4004,Z755,Z755⟩,Z1435,Z2175,Z3297⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3560,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z945,Z4128,Z945,Z945⟩,Z1582,Z2457⟩,⟨⟨(R u65 Z434 65),Z3762,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1102,Z1783,(R u120 Z2790 120)⟩,⟨⟨Z619,Z3944,Z619,Z619⟩,(R u121 Z1268 121),(R u101 Z1986 101),(R u57 Z3106 57)⟩,⟨⟨(R u12 Z782 12),Z4025,(R u12 Z782 12),(R u12 Z782 12)⟩,(R u85 Z1488 85),(R u12 Z2242 12),Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3378,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z817,Z4049,Z817,Z817⟩,Z1520,Z2345⟩,⟨⟨Z288,Z3615,Z288,Z288⟩,⟨Z995,Z4152,Z995,Z995⟩,Z1608,Z2564⟩,⟨⟨(R u106 Z492 106),Z3825,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u85 Z1156 85),(R (R (R u100 Z1868 100) u108 108) u116 116),Z2849⟩,⟨⟨Z671,Z3967,Z671,Z671⟩,(R Z1337 u122 122),(R u100 Z2048 100),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3449,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,Z4070,Z883,Z883⟩,Z1546,Z2398⟩,⟨⟨Z333,Z3665,Z333,Z333⟩,(R Z1037 u116 116),Z1653,(R Z2616 u59 59)⟩,⟨⟨(R u12 Z522 12),Z3879,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1196,(R u101 Z1901 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R Z721 u110 110),Z3987,(R Z721 u110 110),(R Z721 u110 110)⟩,(R Z1390 u123 123),(R u121 (R u106 Z2096 106) 121),Z3257⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3515,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z926,Z4092,Z926,Z926⟩,Z1563,Z2424⟩,⟨⟨Z395,Z3730,Z395,Z395⟩,(R u85 Z1073 85),(R (R Z1734 u36 36) u42 42),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u12 Z567 12),Z3908,(R u12 Z567 12),(R u12 Z567 12)⟩,(R u120 Z1226 120),(R u101 Z1941 101),Z3052⟩,⟨⟨Z770,Z4011,Z770,Z770⟩,(R Z1444 u76 76),(R Z2194 u59 59),(R u120 Z3301 120)⟩⟩,⟨⟨⟨Z173,Z3568,Z173,Z173⟩,⟨Z957,Z4133,Z957,Z957⟩,Z1586,(R Z2461 u64 64)⟩,⟨⟨(R u65 Z443 65),Z3776,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1107 85),(R Z1788 u36 36),(R u120 Z2794 120)⟩,⟨⟨(R Z639 u5 5),Z3948,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u121 Z1280 121),(R u101 Z1997 101),(R u57 Z3118 57)⟩,⟨⟨Z787,Z4029,Z787,Z787⟩,Z1500,(R u37 Z2281 37),Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3333,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z793,Z4035,Z793,Z793⟩,Z1507,(R u101 Z2313 101)⟩,⟨⟨(R u100 Z183 100),Z3575,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z970,Z4139,Z970,Z970⟩,Z1592,(R (R Z2484 u108 108) u110 110)⟩,⟨⟨Z455,Z3784,Z455,Z455⟩,Z1128,(R u100 Z1800 100),Z2806⟩,⟨⟨Z647,Z3955,Z647,Z647⟩,Z1305,Z2011,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z825 u76 76),Z4056,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1533,Z2383⟩,⟨⟨(R Z295 u69 69),Z3620,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1010 u28 28),Z4159,(R Z1010 u28 28),(R Z1010 u28 28)⟩,(R Z1630 u64 64),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u106 Z505 106),Z3841,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u85 Z1168 85),(R u37 Z1878 37),(R u120 Z2888 120)⟩,⟨⟨Z689,Z3974,Z689,Z689⟩,(R (R Z1363 u28 28) u59 59),(R u120 Z2053 120),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3460,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z899,Z4076,Z899,Z899⟩,Z1551,Z2409⟩,⟨⟨(R Z349 u69 69),Z3690,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1044 21),Z1658,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z551,Z3885,Z551,Z551⟩,Z1214,(R u37 Z1908 37),(R u57 Z2926 57)⟩,⟨⟨Z737,Z3997,Z737,Z737⟩,Z1422,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3524,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z932,Z4100,Z932,Z932⟩,Z1571,Z2429⟩,⟨⟨Z403,Z3745,Z403,Z403⟩,(R u21 Z1079 21),(R u106 (R u100 Z1753 100) 106),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z3915,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,(R u57 Z1239 57),(R u37 Z1961 37),(R (R (R (R Z3077 u28 28) u59 59) u64 64) u188 188)⟩,⟨⟨Z775,Z4016,Z775,Z775⟩,(R u21 Z1458 21),(R (R Z2219 u108 108) u123 123),Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z797,Z4041,Z797,Z797⟩,Z1513,(R u101 Z2322 101)⟩,⟨⟨Z258,Z3589,Z258,Z258⟩,⟨Z980,Z4143,Z980,Z980⟩,Z1598,(R u57 Z2490 57)⟩,⟨⟨Z465,Z3791,Z465,Z465⟩,(R u21 Z1132 21),Z1811,(R Z2830 u56 56)⟩,⟨⟨Z656,Z3960,Z656,Z656⟩,(R Z1313 u58 58),(R (R Z2034 u36 36) u56 56),Z3158⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3436,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4060,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1539,Z2388⟩,⟨⟨Z308,Z3644,Z308,Z308⟩,⟨(R Z1015 u28 28),Z4166,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1638,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u12 Z515 12),Z3868,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1180,(R u101 Z1890 101),(R u120 Z2899 120)⟩,⟨⟨Z697,Z3980,Z697,Z697⟩,(R Z1367 u59 59),(R u120 Z2057 120),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3500,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z906,Z4084,Z906,Z906⟩,Z1556,Z2414⟩,⟨⟨Z363,Z3701,Z363,Z363⟩,(R u85 Z1060 85),(R u37 (R u1 Z1677 1) 37),(R Z2646 u123 123)⟩,⟨⟨Z557,Z3898,Z557,Z557⟩,(R u120 Z1218 120),(R u37 Z1913 37),(R u121 Z2939 121)⟩,⟨⟨Z748,Z4001,Z748,Z748⟩,Z1429,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3294⟩⟩,⟨⟨⟨Z141,Z3546,Z141,Z141⟩,⟨Z941,Z4125,Z941,Z941⟩,Z1577,Z2436⟩,⟨⟨(R u1 Z408 1),Z3758,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1083 21),(R u106 Z1758 106),Z2771⟩,⟨⟨(R (R u12 Z590 12) u28 28),Z3941,(R (R u12 Z590 12) u28 28),(R (R u12 Z590 12) u28 28)⟩,(R u57 Z1251 57),(R u37 Z1972 37),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z779,Z4020,Z779,Z779⟩,(R u85 Z1481 85),Z2229,(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z811,Z4045,Z811,Z811⟩,Z1517,Z2339⟩,⟨⟨(R Z270 u5 5),Z3611,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z985,Z4148,Z985,Z985⟩,Z1604,Z2554⟩,⟨⟨Z476,Z3820,Z476,Z476⟩,(R u21 Z1143 21),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u120 Z2840 120)⟩,⟨⟨(R Z666 u69 69),Z3964,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1326,(R u120 Z2045 120),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3445,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4065,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1543,Z2392⟩,⟨⟨(R Z326 u5 5),Z3651,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1023,Z1646,Z2607⟩,⟨⟨(R u12 Z519 12),Z3876,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1190,(R u101 Z1895 101),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z718,Z3984,Z718,Z718⟩,Z1375,(R u57 Z2083 57),Z3240⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3509,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z923,Z4088,Z923,Z923⟩,Z1560,Z2418⟩,⟨⟨Z377,Z3721,Z377,Z377⟩,(R u85 Z1066 85),(R u101 (R u65 Z1703 65) 101),Z2662⟩,⟨⟨(R Z561 u76 76),Z3902,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1222,(R u101 Z1935 101),(R u121 Z2943 121)⟩,⟨⟨Z757,Z4006,Z757,Z757⟩,Z1438,Z2177,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3563,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z946,Z4130,Z946,Z946⟩,Z1583,(R Z2458 u64 64)⟩,⟨⟨(R u65 Z437 65),Z3763,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1103 85),Z1784,(R u120 Z2791 120)⟩,⟨⟨Z621,Z3945,Z621,Z621⟩,(R u121 Z1271 121),(R u101 Z1987 101),(R u57 Z3111 57)⟩,⟨⟨(R u12 Z783 12),Z4026,(R u12 Z783 12),(R u12 Z783 12)⟩,(R u85 Z1490 85),(R (R Z2244 u36 36) u42 42),Z3319⟩⟩⟩,⟨⟨⟨⟨Z35,Z3388,Z35,Z35⟩,⟨Z818,Z4050,Z818,Z818⟩,Z1527,Z2349⟩,⟨⟨Z290,Z3616,Z290,Z290⟩,⟨Z996,Z4153,Z996,Z996⟩,Z1614,(R Z2565 u58 58)⟩,⟨⟨(R u106 Z495 106),Z3830,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u85 Z1157 85),(R (R (R u100 Z1869 100) u108 108) u116 116),Z2850⟩,⟨⟨Z678,Z3968,Z678,Z678⟩,(R Z1338 u122 122),(R u120 (R u100 Z2049 100) 120),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3452,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z894,Z4071,Z894,Z894⟩,Z1547,Z2399⟩,⟨⟨Z334,Z3666,Z334,Z334⟩,(R Z1038 u116 116),Z1654,(R Z2618 u59 59)⟩,⟨⟨Z528,Z3880,Z528,Z528⟩,Z1199,(R u101 (R Z1904 u69 69) 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R Z722 u110 110),Z3988,(R Z722 u110 110),(R Z722 u110 110)⟩,(R Z1391 u123 123),(R u121 (R u106 Z2100 106) 121),(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3517,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z927,Z4093,Z927,Z927⟩,Z1565,Z2425⟩,⟨⟨Z396,Z3733,Z396,Z396⟩,(R u85 (R Z1075 u69 69) 85),(R u106 (R u100 Z1749 100) 106),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u12 Z569 12),Z3909,(R u12 Z569 12),(R u12 Z569 12)⟩,(R u120 Z1227 120),(R Z1957 u110 110),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z771,Z4012,Z771,Z771⟩,(R Z1445 u76 76),(R Z2195 u59 59),Z3302⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3569,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z959,Z4134,Z959,Z959⟩,Z1587,Z2469⟩,⟨⟨(R u65 Z446 65),Z3778,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1108 85),(R u100 Z1796 100),(R u120 Z2795 120)⟩,⟨⟨(R Z640 u5 5),Z3951,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1282,(R u101 Z1998 101),(R u57 Z3124 57)⟩,⟨⟨(R u12 Z788 12),Z4031,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1501,(R u37 Z2284 37),Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3334,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u12 Z794 12),Z4036,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1510,(R u101 Z2316 101)⟩,⟨⟨(R u100 Z186 100),Z3577,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z971,Z4140,Z971,Z971⟩,Z1595,(R Z2485 u110 110)⟩,⟨⟨Z459,Z3786,Z459,Z459⟩,Z1129,(R u100 Z1801 100),Z2823⟩,⟨⟨Z648,Z3956,Z648,Z648⟩,(R (R Z1310 u28 28) u58 58),Z2020,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3432,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z829 u76 76),Z4057,(R Z829 u76 76),(R Z829 u76 76)⟩,Z1536,Z2385⟩,⟨⟨(R Z296 u69 69),Z3635,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1011 u28 28),Z4160,(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R (R Z1631 u28 28) u64 64),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R Z506 u76 76),Z3854,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u85 Z1169 85),(R u37 Z1879 37),(R u120 Z2893 120)⟩,⟨⟨Z690,Z3976,Z690,Z690⟩,(R (R Z1364 u28 28) u59 59),(R u120 (R u100 Z2054 100) 120),Z3211⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3465,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z901,Z4077,Z901,Z901⟩,Z1552,Z2411⟩,⟨⟨(R Z350 u69 69),Z3691,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1052 21),Z1659,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z554,Z3886,Z554,Z554⟩,(R u120 Z1215 120),(R u37 Z1909 37),(R u57 Z2927 57)⟩,⟨⟨Z743,Z3998,Z743,Z743⟩,Z1424,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3291⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3525,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z933,Z4101,Z933,Z933⟩,Z1572,Z2432⟩,⟨⟨Z404,Z3746,Z404,Z404⟩,(R u21 Z1080 21),(R u100 Z1754 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u12 Z587 12),Z3916,(R u12 Z587 12),(R u12 Z587 12)⟩,(R u57 Z1242 57),(R u37 Z1962 37),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z776,Z4017,Z776,Z776⟩,(R u21 Z1461 21),(R (R Z2220 u108 108) u123 123),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z805,Z4042,Z805,Z805⟩,Z1514,(R Z2325 u110 110)⟩,⟨⟨Z261,Z3591,Z261,Z261⟩,⟨Z982,Z4145,Z982,Z982⟩,Z1599,(R u121 Z2516 121)⟩,⟨⟨(R u12 Z470 12),Z3792,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u21 Z1133 21),Z1817,(R u120 Z2837 120)⟩,⟨⟨Z657,Z3961,Z657,Z657⟩,(R (R Z1314 u28 28) u58 58),(R u100 Z2042 100),Z3178⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4062,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1540,Z2389⟩,⟨⟨Z309,Z3645,Z309,Z309⟩,⟨Z1017,Z4167,Z1017,Z1017⟩,Z1643,Z2594⟩,⟨⟨(R u12 Z516 12),Z3873,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1182,(R u101 Z1891 101),(R u120 Z2900 120)⟩,⟨⟨Z698,Z3981,Z698,Z698⟩,Z1369,Z2064,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3501,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z920,Z4085,Z920,Z920⟩,Z1557,Z2415⟩,⟨⟨Z365,Z3716,Z365,Z365⟩,(R u85 Z1061 85),(R u37 (R u1 Z1678 1) 37),Z2649⟩,⟨⟨Z558,Z3899,Z558,Z558⟩,Z1219,(R u37 Z1915 37),(R u121 Z2940 121)⟩,⟨⟨Z749,Z4002,Z749,Z749⟩,Z1431,Z2170,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3551,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z943,Z4126,Z943,Z943⟩,Z1579,Z2437⟩,⟨⟨(R u1 Z411 1),Z3759,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1085 21),Z1765,(R Z2776 u56 56)⟩,⟨⟨(R (R u12 Z591 12) u28 28),Z3942,(R (R u12 Z591 12) u28 28),(R (R u12 Z591 12) u28 28)⟩,Z1256,(R u37 Z1974 37),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z780,Z4021,Z780,Z780⟩,(R u85 Z1482 85),(R u12 Z2230 12),Z3313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3353,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z812,Z4047,Z812,Z812⟩,Z1518,Z2343⟩,⟨⟨Z284,Z3613,Z284,Z284⟩,⟨Z988,Z4149,Z988,Z988⟩,Z1605,(R Z2562 u58 58)⟩,⟨⟨(R Z484 u42 42),Z3823,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u21 Z1144 21),(R (R u100 Z1866 100) u108 108),(R u120 Z2841 120)⟩,⟨⟨(R Z669 u69 69),Z3965,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1328,Z2046,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3446,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4066,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1544,Z2394⟩,⟨⟨Z331,Z3661,Z331,Z331⟩,Z1029,Z1649,Z2613⟩,⟨⟨(R u12 Z520 12),Z3877,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1193,(R u101 Z1896 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R Z719 u110 110),Z3985,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1384,(R Z2086 u42 42),Z3241⟩⟩,⟨⟨⟨Z113,Z3510,Z113,Z113⟩,⟨Z924,Z4089,Z924,Z924⟩,Z1561,Z2420⟩,⟨⟨Z378,Z3722,Z378,Z378⟩,(R u85 Z1068 85),(R u101 (R u65 Z1704 65) 101),Z2700⟩,⟨⟨(R Z563 u76 76),Z3903,(R Z563 u76 76),(R Z563 u76 76)⟩,(R u120 Z1223 120),(R u101 Z1937 101),(R u121 Z2944 121)⟩,⟨⟨Z761,Z4007,Z761,Z761⟩,(R Z1441 u76 76),(R Z2191 u59 59),(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3564,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z954,Z4131,Z954,Z954⟩,Z1584,(R Z2459 u64 64)⟩,⟨⟨(R u65 Z440 65),Z3764,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1104 85),Z1785,(R u120 Z2792 120)⟩,⟨⟨Z622,Z3946,Z622,Z622⟩,(R u121 Z1274 121),(R u101 Z1995 101),(R u57 Z3112 57)⟩,⟨⟨(R u12 Z784 12),Z4027,(R u12 Z784 12),(R u12 Z784 12)⟩,(R u85 Z1493 85),Z2276,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3390,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z819,Z4051,Z819,Z819⟩,Z1529,(R Z2351 u42 42)⟩,⟨⟨Z291,Z3617,Z291,Z291⟩,⟨Z999,Z4156,Z999,Z999⟩,(R Z1627 u28 28),(R Z2566 u58 58)⟩,⟨⟨Z502,Z3833,Z502,Z502⟩,(R u85 Z1159 85),(R (R (R u100 Z1870 100) u108 108) u116 116),Z2852⟩,⟨⟨Z681,Z3971,Z681,Z681⟩,(R Z1339 u122 122),(R u100 Z2050 100),(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3454,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z896,Z4072,Z896,Z896⟩,Z1548,Z2401⟩,⟨⟨Z335,Z3668,Z335,Z335⟩,(R Z1039 u116 116),Z1655,(R Z2620 u59 59)⟩,⟨⟨Z531,Z3881,Z531,Z531⟩,(R Z1205 u56 56),Z1905,(R u57 Z2923 57)⟩,⟨⟨(R Z723 u110 110),Z3990,(R Z723 u110 110),(R Z723 u110 110)⟩,(R Z1392 u123 123),(R u121 Z2102 121),(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3519,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z929,Z4097,Z929,Z929⟩,Z1566,Z2426⟩,⟨⟨Z400,Z3735,Z400,Z400⟩,Z1076,(R u100 Z1750 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u12 Z572 12),Z3910,(R u12 Z572 12),(R u12 Z572 12)⟩,(R u120 Z1228 120),Z1958,(R (R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z772,Z4013,Z772,Z772⟩,(R Z1446 u76 76),(R Z2196 u59 59),Z3303⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3570,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z967,Z4135,Z967,Z967⟩,Z1588,Z2471⟩,⟨⟨(R u65 Z447 65),Z3780,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1109 85),(R u100 Z1797 100),Z2796⟩,⟨⟨(R Z643 u5 5),Z3952,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1288,(R u101 Z1999 101),(R u121 Z3132 121)⟩,⟨⟨(R u12 Z789 12),Z4032,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1503,(R u37 Z2285 37),Z3327⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
