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
private def s2728058 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293511) (lf 155653) (lf 155653)) (lf 55528088969221) (lf 69823216672815) (lf 1859683)) (node (node (lf 756683911430455428) (lf 3506559) (lf 756683911430455428) (lf 756683911430455428)) (lf 828759099802173576) (lf 15369609413) (lf 17114718383)) (node (node (lf 10537312389) (lf 15033172003) (lf 10537312389) (lf 10537312389)) (lf 97318390276241) (lf 14966989007) (lf 208915598770236)) (node (node (lf 1302559) (lf 139650862661696) (lf 1302559) (lf 1302559)) (lf 864792845495992488) (lf 12765696389844703002650) (lf 3522833))) (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (lf 8412490009117514285188) (lf 140200551866551) (lf 1892455)) (node (node (lf 43432789794823) (lf 136349106503696) (lf 43432789794823) (lf 43432789794823)) (lf 7315267629) (lf 8486466157489704943750) (lf 1153052362329948336)) (node (node (lf 47832446984199) (lf 100066832859176) (lf 47832446984199) (lf 47832446984199)) (lf 12282405043) (lf 15101206735) (lf 1153061709118554334)) (node (node (lf 8191210140077751713934) (lf 17047249022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1548349) (lf 1679517) (lf 3490079))) (node (node (node (lf 2617319431) (lf 3506533) (lf 2617319431) (lf 2617319431)) (lf 100616656707719) (lf 1441187619047604256) (lf 57731273498665)) (node (node (lf 82209907429036952849072140) (lf 136349911810076) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4228259887) (lf 1794253) (lf 137454121795762)) (node (node (lf 5972877321) (lf 13087703092) (lf 5972877321) (lf 5972877321)) (lf 103915996881045) (lf 1761491) (lf 17249050849)) (node (node (lf 53328528777233) (lf 126459138850916) (lf 53328528777233) (lf 53328528777233)) (lf 68723570745373) (lf 69825364418591) (lf 3178801))) (node (node (node (lf 13356032135) (lf 3539315) (lf 13356032135) (lf 13356032135)) (lf 10920688686960707141640) (lf 565315) (lf 16980484325)) (node (node (lf 10403111059) (lf 136350046027806) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 1712333) (lf 8523833435)) (node (node (lf 10404369013426501148690) (lf 126456051843126) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105015642742935) (lf 12617969311018801217558) (lf 3416479)) (node (node (lf 1008911880453079184) (lf 17047576702) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 9298023808194401632412) (lf 9371954918371161194702) (lf 3211583)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (lf 88255274378863047984037892) (lf 96114251527134608856825886) (lf 1876069)) (node (node (lf 9887797121270329483268) (lf 9663963152) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1417379) (lf 56630151012359) (lf 9372022478413690945710)) (node (node (lf 1237015) (lf 15435874339) (lf 1237015) (lf 1237015)) (lf 11879686289) (lf 13893165199) (lf 16980484285)) (node (node (lf 86441664369572614550798358) (lf 15033983072) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228358203) (lf 1794203) (lf 3424537))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9463472261) (lf 9463472261)) (lf 30239724216359) (lf 140200551833759) (lf 13208364209916567371846)) (node (node (lf 113809185431687) (lf 10469269532) (lf 113809185431687) (lf 113809185431687)) (lf 11879686309) (lf 13960265924) (lf 1007699)) (node (node (lf 100615985488007) (lf 117659019165736) (lf 100615985488007) (lf 100615985488007)) (lf 12282388627) (lf 1712333) (lf 1148555359906676926)) (node (node (lf 35736342749213) (lf 14362173526) (lf 35736342749213) (lf 35736342749213)) (lf 33539064504349) (lf 53332690034775) (lf 3309863))) (node (node (node (lf 2617434119) (lf 3424615) (lf 2617434119) (lf 2617434119)) (lf 127005875298439) (lf 106115557171377) (lf 893035)) (node (node (lf 7674566190327676371080) (lf 10940039198) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449468967) (lf 1925327) (lf 991320)) (node (node (lf 1261056276323024916) (lf 126455917625396) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 846776247694688404) (lf 14430134419) (lf 141303956119745)) (node (node (lf 6510092321) (lf 138553766936676) (lf 6510092321) (lf 6510092321)) (lf 103916399665309) (lf 140202833862871) (lf 3391797))) (node (node (node (lf 2751537159) (lf 3219847) (lf 2751537159) (lf 2751537159)) (lf 10920940892388331913224) (lf 1614019) (lf 16980484269)) (node (node (lf 1220629) (lf 11275624488) (lf 1220629) (lf 1220629)) (lf 35737416605737) (lf 1941709) (lf 16980599003)) (node (node (lf 120407194820755) (lf 138550679928886) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552431766) (lf 122060220809414) (lf 3547567)) (node (lf 319523) (lf 35738356244535) (lf 1585320401457315920) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (lf 99517145063557) (lf 140200686117051) (lf 13134550210374361710628)) (node (node (lf 112710479126669) (lf 100065222246416) (lf 112710479126669) (lf 112710479126669)) (lf 1532079) (lf 14430101703) (lf 17248936113)) (node (node (lf 2080563207) (lf 1925283) (lf 2080563207) (lf 2080563207)) (lf 7084346957107568115856) (lf 8781650092566125265038) (lf 1720444884832075838)) (node (node (lf 105014166282391) (lf 15436636262) (lf 105014166282391) (lf 105014166282391)) (lf 94905178124558541550665754) (lf 16980386011) (lf 3195163))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (lf 56627600613383) (lf 9371810785588751483038) (lf 131407143526599)) (node (node (lf 927837190414786694) (lf 100066027552796) (lf 927837190414786694) (lf 927837190414786694)) (lf 12684992677) (lf 13960265864) (lf 679987)) (node (node (lf 819742003734659206) (lf 11275165736) (lf 819742003734659206) (lf 819742003734659206)) (lf 33538661720085) (lf 1843409) (lf 17249067257)) (node (node (lf 6509830175) (lf 139652339056726) (lf 6509830175) (lf 6509830175)) (lf 35738221977629) (lf 69825498701911) (lf 3457321))) (node (node (node (lf 9597689991) (lf 3342701) (lf 9597689991) (lf 9597689991)) (lf 8486322024707295297670) (lf 141300197695665) (lf 1941739)) (node (node (lf 7674638256168252833928) (lf 105563719991326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702695) (lf 1679437) (lf 17181909176)) (node (node (lf 1269787) (lf 138550545711156) (lf 1269787) (lf 1269787)) (lf 1396149973036711974) (lf 1613973) (lf 3187075)) (node (node (lf 106113677910161) (lf 136354877866086) (lf 106113677910161) (lf 106113677910161)) (lf 139101174472885) (lf 140202833862815) (lf 3522869))) (node (node (node (lf 9740061023700435124228) (lf 3441021) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 101716168335497) (lf 1613893) (lf 69826438291535)) (node (node (lf 3557007381) (lf 12215148598) (lf 3557007381) (lf 3557007381)) (lf 11215908654132681342992) (lf 5436465223) (lf 16846119099)) (node (node (lf 10478020867438799962132) (lf 117660629778496) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 136901614297269) (lf 999917328870719638) (lf 3211529)) (node (lf 1368227) (lf 35738356211743) (lf 12986944728738332016672) (lf 3506497)))) (node (node (node (node (lf 873787397950718084) (lf 3359063) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229502117) (lf 106115691307167) (lf 129757741858980)) (node (node (lf 918828892453707908) (lf 123154966773776) (lf 918828892453707908) (lf 918828892453707908)) (lf 1417261) (lf 14430036103) (lf 17248690353)) (node (node (lf 5838659591) (lf 16912769148) (lf 5838659591) (lf 5838659591)) (lf 3557187603) (lf 1513254010252525584) (lf 141304358985967)) (node (node (lf 8191075032088930599054) (lf 16644595832) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 16845889723) (lf 2072801) (lf 3440925))) (node (node (node (lf 7231862348606289805445) (lf 3375461) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88859811084653856798556166) (lf 35738356162593) (lf 130857387704486)) (node (node (lf 26939175837705) (lf 123155772080156) (lf 26939175837705) (lf 26939175837705)) (lf 15906218125) (lf 745551) (lf 2056371)) (node (node (lf 963870386419851398) (lf 139649252048936) (lf 963870386419851398) (lf 963870386419851398)) (lf 11363464594523139899412) (lf 1728595) (lf 17249067201)) (node (node (lf 2214830097) (lf 15772418144) (lf 2214830097) (lf 2214830097)) (lf 68723839311901) (lf 69825498701855) (lf 3244331))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (lf 57727649128487) (lf 9445602264933595480224) (lf 1941613)) (node (node (lf 1812127763) (lf 123155906297886) (lf 1812127763) (lf 1812127763)) (lf 16040452263) (lf 7315497029) (lf 2056315)) (node (node (lf 50029859659795) (lf 13087719478) (lf 50029859659795) (lf 50029859659795)) (lf 11437260579116744491030) (lf 52232775721031) (lf 3260675)) (node (node (lf 123708011454621) (lf 16644923512) (lf 123708011454621) (lf 123708011454621)) (lf 103915996946589) (lf 140202699579599) (lf 3473719))) (node (node (node (lf 92918464454789) (lf 3359103) (lf 92918464454789) (lf 92918464454789)) (lf 6789194545579406164104) (lf 13758931077) (lf 17114718439)) (node (node (lf 99516339626131) (lf 1335363) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783057) (lf 6375989319) (lf 1711436586065690684)) (node (node (lf 12684861595) (lf 12885778496) (lf 12684861595) (lf 12684861595)) (lf 106115288703145) (lf 8120967257) (lf 3293453)) (node (lf 29140078370853) (lf 69823350956063) (lf 17248821457) (lf 3293509))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (lf 55528894341157) (lf 69823216672799) (lf 6913040483)) (node (node (lf 15944059559941) (lf 3539327) (lf 15944059559941) (lf 15944059559941)) (lf 828759099802157192) (lf 15369543813) (lf 16040714415)) (node (node (lf 12147990677) (lf 15033720928) (lf 12147990677) (lf 12147990677)) (lf 11879686313) (lf 16040730831) (lf 17249050875)) (node (node (lf 34636696870935) (lf 14362001475) (lf 34636696870935) (lf 34636696870935)) (lf 1116994424628740264) (lf 1827035) (lf 3277077))) (node (node (node (lf 4630585349) (lf 3539287) (lf 4630585349) (lf 4630585349)) (lf 8412526037914533249156) (lf 140200551866527) (lf 57731273252903)) (node (node (lf 9961593105863934074886) (lf 138548129792016) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7315234853) (lf 13356277897) (lf 140753461969072)) (node (node (lf 100615985488019) (lf 105564391079976) (lf 100615985488019) (lf 100615985488019)) (lf 12550840499) (lf 123709085573265) (lf 1153061709118554302)) (node (node (lf 1318945) (lf 123159664394326) (lf 1318945) (lf 1318945)) (lf 35738222026805) (lf 2072733) (lf 3522847))) (node (node (node (lf 4764803079) (lf 3539301) (lf 4764803079) (lf 4764803079)) (lf 127005875314855) (lf 1441187618913386528) (lf 66527500754985)) (node (node (lf 82209907429036952849055752) (lf 138548935098396) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288719375) (lf 1925325) (lf 2039929)) (node (node (lf 5972959253) (lf 117659824472116) (lf 5972959253) (lf 5972959253)) (lf 846777897163571364) (lf 1794259) (lf 17249050817)) (node (node (lf 53330676293661) (lf 15301697636) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187765) (lf 123710025195735) (lf 3211569))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10920940892388331929636) (lf 581699) (lf 15906676941)) (node (node (lf 12013723795) (lf 138549069316126) (lf 12013723795) (lf 12013723795)) (lf 35737416622121) (lf 15906513101) (lf 8523833403)) (node (node (lf 87421711769747) (lf 12214689846) (lf 87421711769747) (lf 87421711769747)) (lf 855785096552530086) (lf 12617996333166656798742) (lf 3449251)) (node (node (lf 1008911880453062800) (lf 138555109113976) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 9298010295745849426076) (lf 9371954918371161129118) (lf 3277119)))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 1335429) (lf 1335429)) (lf 99517413531813) (lf 96114251522628260181950494) (lf 59930430971941)) (node (node (lf 9887797121271134789636) (lf 10939924496) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1532077) (lf 56630687883271) (lf 17248936173)) (node (node (lf 2080563219) (lf 15436374118) (lf 2080563219) (lf 2080563219)) (lf 12953460905) (lf 16040845519) (lf 1153060609606910140)) (node (node (lf 86441664369572614550765582) (lf 15301640259) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 4094124083) (lf 16846151899) (lf 3473689))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (lf 56628003282983) (lf 140200551768223) (lf 13208364209916567371814)) (node (node (lf 96217938927759) (lf 10940022812) (lf 96217938927759) (lf 96217938927759)) (lf 12685025453) (lf 114362498449544) (lf 1007667)) (node (node (lf 118208171532423) (lf 123156577386536) (lf 118208171532423) (lf 118208171532423)) (lf 12550824083) (lf 14027432081) (lf 141304359002361)) (node (node (lf 53328528793629) (lf 15772336214) (lf 53328528793629) (lf 53328528793629)) (lf 68723570860085) (lf 69825498701915) (lf 3375401))) (node (node (node (lf 4764917767) (lf 3457383) (lf 4764917767) (lf 4764917767)) (lf 6715398561535624495238) (lf 141300197728441) (lf 909419)) (node (node (lf 7674638247921714299016) (lf 92369580261406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228243471) (lf 1794243) (lf 8121024600)) (node (node (lf 1261056275651919880) (lf 12080472116) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 846777897163456660) (lf 14698569875) (lf 17248821441)) (node (node (lf 53330676293649) (lf 139653278580836) (lf 53330676293649) (lf 53330676293649)) (lf 139100906021045) (lf 123710025162911) (lf 3424565))) (node (node (node (lf 1140924421) (lf 3375485) (lf 1140924421) (lf 1140924421)) (lf 101716168335525) (lf 1630403) (lf 15906480301)) (node (node (lf 1946329107) (lf 12080021539) (lf 1946329107) (lf 1946329107)) (lf 35737416605713) (lf 1679501) (lf 16980598971)) (node (node (lf 981886983818403986) (lf 139650191573046) (lf 981886983818403986) (lf 981886983818403986)) (lf 855784546461073558) (lf 122060220809366) (lf 3383707)) (node (lf 417827) (lf 35738356244511) (lf 12986944728738332016672) (lf 3408193)))) (node (node (node (node (lf 1597575) (lf 3244369) (lf 1597575) (lf 1597575)) (lf 125906229469349) (lf 106115691372719) (lf 13134568224772871192612)) (node (node (lf 95118293049477) (lf 105562780467216) (lf 95118293049477) (lf 95118293049477)) (lf 1925295) (lf 15503843527) (lf 17248919761)) (node (node (lf 3691241495) (lf 16643981347) (lf 3691241495) (lf 3691241495)) (lf 1466419) (lf 1712209) (lf 1720444884831944766)) (node (node (lf 122606352326807) (lf 1925187) (lf 122606352326807) (lf 122606352326807)) (lf 12819341499) (lf 2072795) (lf 3277083))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (lf 56628540203047) (lf 9371806279240076607646) (lf 127008828350631)) (node (node (lf 927837191354310790) (lf 105563585773596) (lf 927837191354310790) (lf 927837191354310790)) (lf 11611185293) (lf 13960249480) (lf 1666398938913718322)) (node (node (lf 963857191810515078) (lf 15771959336) (lf 963857191810515078) (lf 963857191810515078)) (lf 1387141674136125476) (lf 15101206673) (lf 141304358969569)) (node (node (lf 35736342749201) (lf 125359358771296) (lf 35736342749201) (lf 35736342749201)) (lf 68723839311925) (lf 53332690001951) (lf 3522857))) (node (node (node (lf 10134560903) (lf 3211631) (lf 10134560903) (lf 10134560903)) (lf 1384489) (lf 7121298999747529801888) (lf 1958123)) (node (node (lf 1204243) (lf 10603749406) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 5436448837) (lf 17181909176)) (node (node (lf 17044376608787) (lf 139650057355316) (lf 17044376608787) (lf 17044376608787)) (lf 1396149973036711958) (lf 14094467220) (lf 3195139)) (node (node (lf 123705863954577) (lf 138553901154406) (lf 123705863954577) (lf 123705863954577)) (lf 106115557073053) (lf 140202699612375) (lf 3359031))) (node (node (node (lf 92918464454791) (lf 3473789) (lf 92918464454791) (lf 92918464454791)) (lf 97318121808009) (lf 1459208065340948484) (lf 69826438291503)) (node (node (lf 3556941829) (lf 12885426211) (lf 3556941829) (lf 3556941829)) (lf 106114751783081) (lf 6376005711) (lf 9372081034554964132026)) (node (node (lf 10478020867438799962124) (lf 123158187999296) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 106115288719529) (lf 66526963769431) (lf 3227913)) (node (lf 1466531) (lf 69823350956087) (lf 1585320401054597152) (lf 3522881)))) (node (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (lf 125906229436549) (lf 140200686117039) (lf 125909249589412)) (node (node (lf 17043571204103) (lf 125353990062096) (lf 17043571204103) (lf 17043571204103)) (lf 3288703013) (lf 15503777927) (lf 140753462198480)) (node (node (lf 5838921751) (lf 17046683683) (lf 5838921751) (lf 5838921751)) (lf 3959873587) (lf 15101206735) (lf 141304358985951)) (node (node (lf 8191210140627843104918) (lf 16912449603) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12550824091) (lf 1843357) (lf 3490077))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (lf 100617059377319) (lf 11806208975238779502624) (lf 127008761233574)) (node (node (lf 44532435656713) (lf 125354795368476) (lf 44532435656713) (lf 44532435656713)) (lf 8707709976289488437388) (lf 12175328519692063703106) (lf 1859795)) (node (node (lf 2214780949) (lf 100067638165556) (lf 2214780949) (lf 2214780949)) (lf 1387141674136010772) (lf 6107619411) (lf 141304358772929)) (node (node (lf 4362346525) (lf 136354475212896) (lf 4362346525) (lf 4362346525)) (lf 33538661785629) (lf 69825364451415) (lf 3260715))) (node (node (node (lf 13355835527) (lf 3359091) (lf 13355835527) (lf 13355835527)) (lf 26940786647049) (lf 9445602264933327044768) (lf 68726792429645)) (node (node (lf 10134659219) (lf 125354929586206) (lf 10134659219) (lf 10134659219)) (lf 12819226767) (lf 5167947789) (lf 8523849851)) (node (node (lf 10404224882845128286226) (lf 117659958689846) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107957927) (lf 52232775720983) (lf 3293443)) (node (node (lf 123708011454609) (lf 16912449643) (lf 123708011454609) (lf 123708011454609)) (lf 139100905971885) (lf 122609976598687) (lf 3506487))) (node (node (node (lf 9731907717) (lf 3383707) (lf 9731907717) (lf 9731907717)) (lf 828759099802173604) (lf 1876165) (lf 16040911055)) (node (node (lf 10537312403) (lf 1597603) (lf 10537312403) (lf 10537312403)) (lf 12953460911) (lf 7449731143) (lf 208915598884924)) (node (node (lf 12684894365) (lf 15772155968) (lf 12684894365) (lf 12684894365)) (lf 136902151184565) (lf 1549304248956297302) (lf 3293455)) (node (lf 55528357437477) (lf 34638576148511) (lf 15101206689) (lf 3342661))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275589) (lf 69823216607263) (lf 15504023779)) (node (node (lf 24740957921293) (lf 85771570872336) (lf 24740957921293) (lf 24740957921293)) (lf 10994736881380318609442) (lf 1630279) (lf 140203773452495)) (node (node (lf 12147925125) (lf 15301640227) (lf 12147925125) (lf 12147925125)) (lf 106114751766673) (lf 14966972615) (lf 17249050861)) (node (node (lf 52228882915351) (lf 14362894422) (lf 52228882915351) (lf 52228882915351)) (lf 1116998273120780456) (lf 1794259) (lf 3375385))) (node (node (node (lf 2483200005) (lf 3293529) (lf 2483200005) (lf 2483200005)) (lf 8412526040113556504708) (lf 105015642808479) (lf 61029808365607)) (node (node (lf 9961593105864873598982) (lf 139647641436176) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7315365933) (lf 14027382921) (lf 140753327751344)) (node (node (lf 118208171532435) (lf 11274838056) (lf 118208171532435) (lf 118208171532435)) (lf 12148170899) (lf 14027448465) (lf 1153061709118423230)) (node (node (lf 2214846493) (lf 125358687682646) (lf 2214846493) (lf 2214846493)) (lf 35738222026781) (lf 1135030266031079580) (lf 3178789))) (node (node (node (lf 2617368583) (lf 3359079) (lf 2617368583) (lf 2617368583)) (lf 127004935774343) (lf 106115691389089) (lf 66527500738601)) (node (node (lf 97317584773257) (lf 139648446742556) (lf 97317584773257) (lf 97317584773257)) (lf 7449485359) (lf 1695939) (lf 8121024600)) (node (node (lf 1261025489326342152) (lf 123157382692916) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 846777897163571348) (lf 1728659) (lf 17249018081)) (node (node (lf 4362346513) (lf 15772450916) (lf 4362346513) (lf 4362346513)) (lf 106115557187741) (lf 140202833862875) (lf 3227955))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (lf 10920940888539839889416) (lf 680003) (lf 15906676909)) (node (node (lf 12013756563) (lf 139648580960286) (lf 12013756563) (lf 12013756563)) (lf 26941189333009) (lf 1679557) (lf 8255135803)) (node (node (lf 102815008792731) (lf 15772074038) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552530070) (lf 12617996332616565440534) (lf 3482023)) (node (node (lf 1335331) (lf 139654620758136) (lf 1335331) (lf 1335331)) (lf 9298023808193998979228) (lf 9371950412022486253726) (lf 3309887)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (lf 95119098552453) (lf 106115691405495) (lf 13134568226422340206660)) (node (node (lf 86321394720901) (lf 92368640737296) (lf 86321394720901) (lf 86321394720901)) (lf 1925293) (lf 12027664488512300269574) (lf 16040960209)) (node (node (lf 3691175955) (lf 1925155) (lf 3691175955) (lf 3691175955)) (lf 11879653521) (lf 14966972559) (lf 2089087)) (node (node (lf 88521357615255) (lf 15302418532) (lf 88521357615255) (lf 88521357615255)) (lf 4228341811) (lf 14967070875) (lf 3490073))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (lf 30239321546759) (lf 7084410014100092207262) (lf 13208337187768711561254)) (node (node (lf 113810124972175) (lf 92369446043676) (lf 113810124972175) (lf 113810124972175)) (lf 11879686285) (lf 114362498449544) (lf 811091)) (node (node (lf 118209782210711) (lf 125355600674856) (lf 118209782210711) (lf 118209782210711)) (lf 6863008549520194945170) (lf 15101206733) (lf 17249067261)) (node (node (lf 2214846481) (lf 136353804124246) (lf 2214846481) (lf 2214846481)) (lf 68723570860061) (lf 53332690034719) (lf 3408169))) (node (node (node (lf 4765048839) (lf 3506535) (lf 4765048839) (lf 4765048839)) (lf 8486322024707362447522) (lf 106115557105825) (lf 876643)) (node (node (lf 7674638256168252850316) (lf 98966650126366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7449600047) (lf 1925339) (lf 8121024600)) (node (node (lf 1261056276323024904) (lf 15772057652) (lf 1261056276323024904) (lf 1261056276323024904)) (lf 1499191) (lf 1728709) (lf 9482770506747171569856)) (node (node (lf 88521357631633) (lf 15435915366) (lf 88521357631633) (lf 88521357631633)) (lf 106115557138605) (lf 140202833862863) (lf 3473717))) (node (node (node (lf 2751537157) (lf 3391869) (lf 2751537157) (lf 2751537157)) (lf 92919941079177) (lf 1728707) (lf 9298226494919463764140)) (node (node (lf 3556941843) (lf 12080930868) (lf 3556941843) (lf 3556941843)) (lf 35737416572945) (lf 15906480269) (lf 17114816731)) (node (node (lf 1286173) (lf 12885450816) (lf 1286173) (lf 1286173)) (lf 106115288719541) (lf 118211594469526) (lf 3490055)) (node (lf 811043) (lf 69823350956091) (lf 1585320401457315872) (lf 3440961)))) (node (node (node (node (lf 1335443) (lf 3293521) (lf 1335443) (lf 1335443)) (lf 125905424130181) (lf 106115691372703) (lf 125909316706469)) (node (node (lf 112711552835717) (lf 13087408144) (lf 112711552835717) (lf 112711552835717)) (lf 1532067) (lf 13893165191) (lf 17248919729)) (node (node (lf 5838725143) (lf 16644333688) (lf 5838725143) (lf 5838725143)) (lf 3691421747) (lf 53331750412305) (lf 1720444884026638398)) (node (node (lf 105014166282383) (lf 1597547) (lf 105014166282383) (lf 105014166282383)) (lf 16845873339) (lf 1794205) (lf 3293467))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (lf 56628540137479) (lf 1581121) (lf 131407143297191)) (node (node (lf 1187857) (lf 13087506460) (lf 1187857) (lf 1187857)) (lf 15906218149) (lf 647245) (lf 2056419)) (node (node (lf 963870386419851410) (lf 136350717116456) (lf 963870386419851410) (lf 963870386419851410)) (lf 1387141674136125460) (lf 1712273) (lf 141304358969537)) (node (node (lf 53328528793617) (lf 126458870415456) (lf 53328528793617) (lf 53328528793617)) (lf 35738221912093) (lf 69825498701903) (lf 3162411))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (lf 26940786663461) (lf 9445602264933595545776) (lf 1925347)) (node (node (lf 1543675923) (lf 13087522846) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 7315529805) (lf 2039992)) (node (node (lf 32437673631771) (lf 105565330604086) (lf 32437673631771) (lf 32437673631771)) (lf 1396146124410372118) (lf 1761367) (lf 3227907)) (node (node (lf 123708011454623) (lf 139653412798566) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472877) (lf 122610245099679) (lf 3408183))) (node (node (node (lf 9731907719) (lf 3506557) (lf 9731907719) (lf 9731907719)) (lf 101716168319113) (lf 1679557) (lf 13503516619794991923246)) (node (node (lf 29139004465157) (lf 12886237248) (lf 29139004465157) (lf 29139004465157)) (lf 97318524493969) (lf 7449747535) (lf 2072701)) (node (node (lf 10478020867438799912972) (lf 125357211287616) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 136902151184567) (lf 6510288983) (lf 3178765)) (node (lf 1859747) (lf 35738356146207) (lf 15101321425) (lf 3547567)))) (node (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (lf 6641602578041397330052) (lf 140200686117023) (lf 1062975421309026468)) (node (node (lf 25840603766799) (lf 9664552976) (lf 25840603766799) (lf 25840603766799)) (lf 4094042157) (lf 127008023109831) (lf 140753462198448)) (node (node (lf 47832446984211) (lf 17046986878) (lf 47832446984211) (lf 47832446984211)) (lf 3691405331) (lf 1712335) (lf 141304358985919)) (node (node (lf 8191210140627843104910) (lf 16913031292) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 16845856923) (lf 16980385997) (lf 3522845))) (node (node (node (lf 1006706695) (lf 3424613) (lf 1006706695) (lf 1006706695)) (lf 96218610196615) (lf 1441187619047702576) (lf 130857387475110)) (node (node (lf 44533509398537) (lf 126454307012636) (lf 44533509398537) (lf 44533509398537)) (lf 1433647) (lf 1695949) (lf 1859763)) (node (node (lf 5972877333) (lf 105565196386356) (lf 5972877333) (lf 5972877333)) (lf 101716973740197) (lf 5839151123) (lf 17249050873)) (node (node (lf 6509830173) (lf 138553498501216) (lf 6509830173) (lf 6509830173)) (lf 68723570810925) (lf 52232909938719) (lf 3309867))) (node (node (node (lf 11208417415) (lf 3391859) (lf 11208417415) (lf 11208417415)) (lf 57727649128485) (lf 9445602263833815416992) (lf 68726792429613)) (node (node (lf 10403094675) (lf 126454441230366) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 7315496973) (lf 8389615707)) (node (node (lf 10404368998033204142098) (lf 123157516910646) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015777091751) (lf 12617996333166656897094) (lf 3326211)) (node (node (lf 864779649745649808) (lf 16913358972) (lf 864779649745649808) (lf 864779649745649808)) (lf 9298023808194401697964) (lf 140202699579551) (lf 3522871))) (node (node (node (lf 11342520453) (lf 3408255) (lf 11342520453) (lf 11342520453)) (lf 792726454291169416) (lf 1613957) (lf 16040911023)) (node (node (lf 12147925139) (lf 14362001443) (lf 12147925139) (lf 12147925139)) (lf 11879702673) (lf 7449862223) (lf 1711436586065690684)) (node (node (lf 12684861581) (lf 136352327729216) (lf 12684861581) (lf 12684861581)) (lf 136901614280873) (lf 1794139) (lf 3326223)) (node (lf 29139809902597) (lf 69823216705591) (lf 17248821409) (lf 3211591))))) (node (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (lf 88253503491431971867082756) (lf 96111964126363120197550110) (lf 8634112179769926238370)) (node (node (lf 42333143965709) (lf 86871082516496) (lf 42333143965709) (lf 42333143965709)) (lf 1433773) (lf 56630687948871) (lf 140203773452463)) (node (node (lf 810733704834072708) (lf 15302156388) (lf 810733704834072708) (lf 810733704834072708)) (lf 12953460909) (lf 16040714439) (lf 17249050813)) (node (node (lf 52231030431767) (lf 15033172035) (lf 52231030431767) (lf 52231030431767)) (lf 1116998273120764072) (lf 2056411) (lf 3408153))) (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (lf 1368103) (lf 140200551833775) (lf 61029808136231)) (node (node (lf 87420906365063) (lf 86871887822876) (lf 87420906365063) (lf 87420906365063)) (lf 7315234829) (lf 14027366537) (lf 1007715)) (node (node (lf 118209782145171) (lf 13087604776) (lf 118209782145171) (lf 118209782145171)) (lf 12550856883) (lf 15101206733) (lf 1153061708313116862)) (node (node (lf 18144022470673) (lf 126458199326806) (lf 18144022470673) (lf 18144022470673)) (lf 68723839311931) (lf 1826911) (lf 3211559))) (node (node (node (lf 4764852231) (lf 3408231) (lf 4764852231) (lf 4764852231)) (lf 127005875364007) (lf 106115691323553) (lf 1925227)) (node (node (lf 6493974569610265067656) (lf 10603487262) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228243495) (lf 1794255) (lf 991336)) (node (node (lf 10330573015638220111880) (lf 125356405981236) (lf 10330573015638220111880) (lf 10330573015638220111880)) (lf 828761849185206420) (lf 14698602707) (lf 17249018049)) (node (node (lf 6509830161) (lf 136354743648356) (lf 6509830161) (lf 6509830161)) (lf 139101174472891) (lf 123710025162959) (lf 3375413))) (node (node (node (lf 1140924423) (lf 3187075) (lf 1140924423) (lf 1140924423)) (lf 10920940892388331929608) (lf 811075) (lf 16980484301)) (node (node (lf 7748434236364146507923) (lf 11274616867) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622097) (lf 15906480325) (lf 17114833147)) (node (node (lf 120409073885339) (lf 136351656640566) (lf 120409073885339) (lf 120409073885339)) (lf 828762948696850582) (lf 122609976533143) (lf 3514795)) (node (node (lf 303139) (lf 139654889193596) (lf 303139) (lf 303139)) (lf 1564735) (lf 1843297) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 106115691405471) (lf 13134568226422340206628)) (node (node (lf 95118293082253) (lf 98965710602256) (lf 95118293082253) (lf 95118293082253)) (lf 1433763) (lf 12027736546106338197510) (lf 17248936145)) (node (node (lf 5838659603) (lf 1335403) (lf 5838659603) (lf 5838659603)) (lf 12953460881) (lf 16040714383) (lf 1720444884832075870)) (node (node (lf 105014166282395) (lf 15435874371) (lf 105014166282395) (lf 105014166282395)) (lf 4228341787) (lf 1843419) (lf 3522841))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (lf 56628540153895) (lf 9371810785588751548590) (lf 13208364209366475784230)) (node (node (lf 113810124955783) (lf 98966515908636) (lf 113810124955783) (lf 113810124955783)) (lf 15906250925) (lf 13289160840) (lf 811059)) (node (node (lf 118209782145159) (lf 126455112319016) (lf 118209782145159) (lf 118209782145159)) (lf 1482805) (lf 14027432081) (lf 141304359002305)) (node (node (lf 4362346527) (lf 138552827412566) (lf 4362346527) (lf 4362346527)) (lf 35738221977645) (lf 53332690001999) (lf 3424553))) (node (node (node (lf 79187223900077411688054791) (lf 3539303) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 8486285992611741450374) (lf 106115288670369) (lf 1007723)) (node (node (lf 7674638256168252850312) (lf 100066161770526) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449468943) (lf 1053962173398220994) (lf 2097401)) (node (node (lf 1261056276323008520) (lf 136351522422836) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 34638307581975) (lf 1728661) (lf 3162371)) (node (node (lf 106113677910173) (lf 15772467302) (lf 106113677910173) (lf 106113677910173)) (lf 106115557138589) (lf 123710025097375) (lf 3506485))) (node (node (node (lf 2751602697) (lf 3416479) (lf 2751602697) (lf 2751602697)) (lf 101716705222823) (lf 1859779) (lf 1957999)) (node (node (lf 1946329093) (lf 12214255651) (lf 1946329093) (lf 1946329093)) (lf 11215841098488869093392) (lf 1695823) (lf 17114816699)) (node (node (lf 33537051025429) (lf 13087801408) (lf 33537051025429) (lf 33537051025429)) (lf 101717107974313) (lf 122060220711062) (lf 3178761)) (node (lf 1351843) (lf 35738356211759) (lf 1585320401457250336) (lf 3473729)))) (node (node (node (node (lf 1597587) (lf 3342673) (lf 1597587) (lf 1597587)) (lf 99517413499013) (lf 140200686117047) (lf 129757741859012)) (node (node (lf 918820095555379332) (lf 117657408552976) (lf 918820095555379332) (lf 918820095555379332)) (lf 1053944579064430754) (lf 15503909063) (lf 15906513073)) (node (node (lf 3691175943) (lf 16912449571) (lf 3691175943) (lf 3691175943)) (lf 3959857203) (lf 53331750395921) (lf 14093884496544365527102)) (node (node (lf 7010483411371519295630) (lf 16643981379) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 12819325083) (lf 1843405) (lf 3391773))) (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (lf 88858040197222780681601030) (lf 35738356260913) (lf 130857387704518)) (node (node (lf 44533509398543) (lf 117658213859356) (lf 44533509398543) (lf 44533509398543)) (lf 15906349229) (lf 745549) (lf 2056403)) (node (node (lf 963870385950048390) (lf 138549740404776) (lf 963870385950048390) (lf 963870385950048390)) (lf 1387137825643986964) (lf 15101206673) (lf 17249067233)) (node (node (lf 53330676293663) (lf 15033262176) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311917) (lf 53332689936415) (lf 3195179))) (node (node (node (lf 13355786375) (lf 3342703) (lf 13355786375) (lf 13355786375)) (lf 26940786663433) (lf 9445602264933595545760) (lf 2056427)) (node (node (lf 1812111379) (lf 117658348077086) (lf 1812111379) (lf 1812111379)) (lf 11745419407) (lf 5436448781) (lf 17181909176)) (node (node (lf 50029859676187) (lf 12214362166) (lf 50029859676187) (lf 50029859676187)) (lf 1396149973036613654) (lf 52232775721043) (lf 3252619)) (node (node (lf 106113677893777) (lf 16643981419) (lf 106113677893777) (lf 106113677893777)) (lf 139101174472861) (lf 140202699612319) (lf 3424567))) (node (node (node (lf 11342520455) (lf 3539325) (lf 11342520455) (lf 11342520455)) (lf 101716705222793) (lf 15369609413) (lf 13503584176538449985582)) (node (node (lf 10182836931262867980292) (lf 1597475) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11879702697) (lf 5436465167) (lf 208915598884972)) (node (node (lf 88521223397525) (lf 126456722931776) (lf 88521223397525) (lf 88521223397525)) (lf 136901614297257) (lf 8120901719) (lf 3244301)) (node (lf 1351717) (lf 69823350956079) (lf 17248821471) (lf 3227973)))) (node (node (node (node (lf 1409359877) (lf 3473751) (lf 1409359877) (lf 1409359877)) (lf 8412526040113757855906) (lf 105015911309471) (lf 129757741613220)) (node (node (lf 43432789811215) (lf 15771762704) (lf 43432789811215) (lf 43432789811215)) (lf 3288702989) (lf 127008023044231) (lf 130857723101360)) (node (node (lf 47832447049751) (lf 98967321215016) (lf 47832447049751) (lf 47832447049751)) (lf 92484965266054652776169490) (lf 14027448465) (lf 141304358887647)) (node (node (lf 8191210140627843072142) (lf 17046683715) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 9224227824150620029082) (lf 2072781) (lf 3359007))) (node (node (node (lf 1543577607) (lf 3457381) (lf 1543577607) (lf 1543577607)) (lf 127005338443943) (lf 1441187619047702560) (lf 66527500755045)) (node (node (lf 82208726765350394861289480) (lf 15771861020) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 3288719399) (lf 1679555) (lf 1728691)) (node (node (lf 5972959255) (lf 12080144436) (lf 5972959255) (lf 5972959255)) (lf 101716973625493) (lf 6107586579) (lf 141304224751809)) (node (node (lf 35736342732817) (lf 139653010145376) (lf 35736342732817) (lf 35736342732817)) (lf 68723570810909) (lf 69825364418639) (lf 3326251))) (node (node (node (lf 13355901063) (lf 3506547) (lf 13355901063) (lf 13355901063)) (lf 57727649128457) (lf 1597507) (lf 13429788191944845393964)) (node (node (lf 12013707411) (lf 15771877406) (lf 12013707411) (lf 12013707411)) (lf 16040452239) (lf 14027432133) (lf 8389615675)) (node (node (lf 10404369013426366930962) (lf 125356540198966) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 101717107859607) (lf 12617996333166656897046) (lf 3350935)) (node (node (lf 1008894837821505680) (lf 17046683755) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 9298023808194401697948) (lf 140202699514015) (lf 3391803))) (node (node (node (lf 11342585993) (lf 3441023) (lf 11342585993) (lf 11342585993)) (lf 828755251310133384) (lf 15369543813) (lf 17114718415)) (node (node (lf 99516339626117) (lf 14362632278) (lf 99516339626117) (lf 99516339626117)) (lf 106114751766697) (lf 14027448519) (lf 1711436586065690684)) (node (node (lf 6936696433977169445004) (lf 138551351017536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136902151184553) (lf 6376087579) (lf 3457297)) (node (lf 55528894308389) (lf 34638307647519) (lf 1153045214564843680) (lf 3227975))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6a44f4c3f1087d 0x27ae2d188c08353 0x219441849ed8762 0xf641a548318f12) (w 0xd9210bc0ff042e 0x1b6c38949ef8642 0xa5a4f9c40313e3 0x1c4a4fac4110836)) (q (w 0x21bc41d49f78d52 0x1dac40c85629077 0x27ee0a689f98f0a 0x158a4fec5b30aea) (w 0x15a24ffc5b30aea 0x21ec40c4a018bb2 0x281643d87d29407 0x5241a98a078f0a))) (q (q (w 0x16e44f94a09862a 0x2836437886c9417 0x284637b8a0f905e 0x285632d8a138bda) (w 0x285e034806d0009 0xa14200822906a1 0x1d5c3d287b90412 0x143a787550ea2)) (q (w 0x286616f80b08413 0x32a50dc6bd0c71 0x287626780990152 0x1e1250fc6b70e41) (w 0xd4a510c55f1406 0x1f6c511c7130d56 0x20843b1876710fe 0x1ac42af4a25903a)))) (q (q (q (w 0x28a618a8352944f 0x21ec43c4a2b823e 0x28be23e8552945b 0x3c419a4a31820a) (w 0x28d635883b11467 0xa5a4ffc11513fd 0x18a2207c40f0832 0x21bc3cb4a378c06)) (q (w 0x25f251cc82f0f2f 0x28ee4dd88e103aa 0x25fa51ec86f0fd5 0x260251fc7350e56) (w 0x28fe51f89e70e7e 0x20b2520c869100d 0x291643c8a4390f6 0x216e3b5885b0d65))) (q (q (w 0x1b3a523c42b052d 0x21943e54a498e56 0x15042ee856a9497 0x177420e8724949b) (w 0x2794397897c949f 0x207a51fca3f13c6 0x1f1a40fc84b10b2 0x10a41b24a51940a)) (q (w 0x2956330861694a7 0x290c40c4a5788f6 0x20ca52cc55d1487 0x29763f88a5b906a) (w 0x279252fca3d0f91 0x15b2526c9ad149a 0x172c2b54a61892e 0x2996354870e94c7))))) (q (q (q (q (w 0x294a533c6e70e15 0x12642b74a698642 0x1c4a536c5dd14d7 0x21ec3f44a6f87e6) (w 0x29ce31f89b294e3 0x1e4253ac5310961 0x28143f4479190d2 0x29e617f829694ef)) (q (w 0xd4253dc30b08b9 0xc5419b4a7d8fa6 0x2a0635c870a94ff 0x1e6a541ca770881) (w 0x20ac40547678ece 0x2a1614284bb0f7a 0xd12543c24106cd 0x2a2e07e8a89864a))) (q (q (w 0x62546c0fd0031 0x1d7c3df4a8f8932 0x9041b447bf850a 0x29144f94a91882a) (w 0x16842674a938bde 0x137c2584a958b2a 0x21bc3e44a97895e 0x24544cc80189533)) (q (w 0x2a6e41a87ce9333 0xa5a54ec4990ad9 0x29c443c4a9f8842 0x2a8e52f84429543) (w 0x2112547c46b151d 0x2a9e41c8aa590f6 0xa12554c6e10e25 0x91414047bd8f7a)))) (q (q (q (w 0x2ab628386889557 0xa0a557c74b0d45 0x157a558c2ff0416 0x1d843ea4ab393ee) (w 0x29fc18a87c906a6 0x232446a801894ff 0x7cc1b388f091ab 0xc2c1404ab583e2)) (q (w 0x2ae653b843e956f 0xcd455dca4b10e1 0x2af607883bf0df6 0x1bea55fc86510e1) (w 0x2b0e19d8ac19576 0x26c2546c1051519 0x2b1621f83f30e62 0xcd43e487610fd6))) (q (q (w 0xdfc4ad8971062a 0x1b6c37d4ac78486 0x1cf44d889af1593 0x1f2c3b188710e62) (w 0x2b1c49481ff0676 0x26bc39f89708ec7 0x133a3e5c3bf0762 0xcc2a9854309d2)) (q (w 0x186c13582b5043a 0x1d8c4d2847b0c2e 0x7c44a180f10f96 0x6f436786d51356) (w 0x12cc01683488ec7 0x11d42cf84e107c2 0x150c2a284cf0032 0x161c36047cb8d7e)))))) (q (q (q (q (q (w 0x642678325158f 0x1f2c2a9847d08ea 0xa1c14887cb951a 0xdec1be83710496) (w 0x26ac0f8816d0ec6 0x2a5445b4a8d8daa 0x124c24b89ab151a 0x2a36319806108d6)) (q (w 0xa442c5871b0de5 0xfcc1a8471b8526 0xfcc55c83509597 0x28f651e886c959b) (w 0x21943f64acf887e 0x16342f04ad18f5e 0x2b4e0cf81970a0a 0x186a56ac7030d81))) (q (q (w 0x14a42594ad788f6 0x1f2a56dc47515b3 0x92c1438291152a 0x2a362ba8a8c8f97) (w 0xdec1be83710f95 0x214a3e5c6d503e2 0x290633a84bb1482 0x110240ec8651039)) (q (w 0x1b9c3904add87f2 0x21fc43287d695bf 0x2b8638983510faf 0x1ee4571c8630ea9) (w 0xf6c14b4ae5800a 0x1ebe43287ae95cf 0x20221e5c3cb15cd 0x28442f44ae395c6)))) (q (q (q (w 0x1d8443686fa8bd3 0x2b9e50786fa9423 0x12ea574c3150665 0x1a9c3074ae395c6) (w 0x2bb6190834695d7 0xd42577c5b10ab9 0x7fc3084af1862a 0x2bd6522871295e7)) (q (w 0x67c0cc8397085d 0x1d763af875c885f 0xa5a3afc32501cd 0xd1c1a2841f0562) (w 0x17b257bc32113de 0x20d44104af9905e 0x12ca57dc7db1043 0x3e45444afd80f6))) (q (q (w 0x2bfe36c87129513 0x2b82580c327052d 0x1ba43604b0387e6 0x2c1e50785f2960b) (w 0x10fa584c86b0df5 0x17b2585c5ed14ba 0x2b3c37d4a5994b2 0x297e52f843e961b)) (q (w 0x19ac2674b0f866a 0x11ac351869d09fe 0x2b9e57385ec9623 0xabe35182af0d35) (w 0x19b2589ca430bd9 0x92a58ac69b055e 0xa5a58bc2d104de 0x28f437c4b198dde))))) (q (q (q (q (w 0x2b3258dc3b30886 0x2c7618a81c90766 0x158c57dcafb06a9 0x2c7e2d8811b062a) (w 0x68c0d88ad311a1 0x4544fe4b218bce 0x1e3e3b4878e93fb 0xf4c2074b23829e)) (q (w 0x2c960e7845d08b6 0x2c9e3ab87550009 0x53a53ec76b14f9 0x138c3364b298f0e) (w 0x66a595c69d0d46 0x1bc0a64b2d82ca 0x2cc63df8856965f 0x144c599c6590d3d))) (q (q (w 0x2cde289869e966b 0x7c41238b0106c9 0x2cee19083429673 0x1f723d9c7690f65) (w 0x8fc14b47dd8ed2 0x1da63b487d0967b 0x1bda3e8cae50509 0xdc45764ae58cb2)) (q (w 0x1ee63dc828495db 0x12ea59fc6af06a1 0xf0c14b48099012 0xf641e482969683) (w 0x2d164bd88b31687 0x279a5a3c73113c1 0x2d2e3988b498e7a 0x2d363e4886f0f0d)))) (q (q (q (w 0xd125a7c83b0f59 0x2a0c5654b518562 0x3941964a8387e6 0xcb63558a6e81cb) (w 0x17ca565c3711675 0x2d560a78b539062 0x1d563ab8755142d 0xd5a3abc37113dd)) (q (w 0x6f44594b578226 0x1aac3894b598392 0x1d443a7800496b7 0x1d462018b568e9f) (w 0x1e2c3d8c8590f61 0x2d7e0de85ec96bb 0xc5457dcafb0ac1 0x4242b14b618236))) (q (q (w 0x2c6632b8b1896c7 0x2d9637685d70e51 0x2be63b085a715f1 0x27f25b3c1170299) (w 0x21943c449fd8362 0x5245b4c7ed0f13 0x2db6193839e96d7 0x2dbe2d88b1315dd)) (q (w 0x2c5a5b8c6e70e45 0x1aac3874b1783e2 0x19d41f68b3096e7 0x2dd63878713059a) (w 0x25c2538ca711031 0x2dde4aa893d163e 0x2d2a3e5c4930f95 0x11ac3e54b798dea))))))) (q (q (q (q (q (q (w 0x1b3a3e5c63300c2 0xdf436a4b7b8e7a 0x2dfe41685ec96fb 0x2e062b086b106a9) (w 0x2e025c1c4830c35 0x1f2a5c2c7d31032 0x2da40a647cb8526 0xdc436a4b878886)) (q (w 0x2df43e5824b1713 0x2c323e5c06103e2 0x1ca25c5c6db07e6 0x3cc0a74b8d8852) (w 0x1be41708b34971f 0x20b443584430be2 0x2a544594b358fd2 0x169c2b54b9192f6))) (q (q (w 0x25a25c9c5ed0212 0x25c25cac9af163e 0x2e5458f8b1d0e8e 0x89c5468b7b092e) (w 0x11ac54a4b1f890a 0x1bcc07286c0952b 0x142428281a102ca 0x2af44588a95098e)) (q (w 0x14e4358810907ce 0x2bbc2b189f1119e 0x1dac40c887913fe 0x2ddc0e483b3166a) (w 0x25944ad85b10e8e 0x125c5ca86db163e 0x89c0f884850e1a 0x2dec54686330c6a)))) (q (q (q (w 0x23c06640e58f96 0x2c7e35586fa90f3 0x1f244368b35866a 0xf9c5874b778ec2) (w 0x1bb436087290626 0x1fac21f4b958a86 0x1f24394876107ce 0x72455e83350db2)) (q (w 0x1f225cbc0f10766 0x72419a8b9715f2 0x25aa57cc0f10766 0x2a525cbc0e50e62) (w 0xb845994b99968e 0x3942498b989667 0x2e6e39888c49733 0xd525cccb9901ca))) (q (q (w 0x1f4c41785411726 0x2d843b587611362 0xcd435487c70f92 0x2e640788af9157a) (w 0x18d411384850766 0x2e5c18a80e5151a 0x2a6c19a47d38392 0x1f4c5a54a9b8f1a)) (q (w 0x1cc44c047d381ca 0x3963a380e50fa6 0x1f4e2b18a430be1 0x1b6c55e86b116dd) (w 0x2d861ba86d495f3 0xc240664b9381ca 0xa5c00c8093172f 0x24e0cc841f02c6))))) (q (q (q (q (w 0x2be445984931529 0x26044bd8a8d090a 0x2c825cccb9312e2 0x1840f8846b0126) (w 0x23445ac81a312f6 0x24e0e388930362 0x5940468b97052d 0xd84091819d0032)) (q (w 0x142427f85050126 0x2d644688893152a 0x2e640d181b1038e 0x91c03081f108d6) (w 0x1cc45c9897b01ca 0x1d1c4bf4093892e 0x2bba049cb7b0126 0x1d8440c87c9146a))) (q (q (w 0x2c863c287870ed6 0x110c356825f0c21 0x20643f5883f15de 0x1f343b587610eca) (w 0x7fc19d87c70f92 0x12cc238847b1392 0x19403788a30a6a 0x7245a58b21029e)) (q (w 0x2a5446180f10762 0x2a3424289af0926 0x90c49b89dd0126 0x1d9624b8b7b01ca) (w 0x21b403287611651 0x138407486fb0966 0x1b6435b84750aa6 0x1d842c384ce8ec3)))) (q (q (q (w 0x195c1d981c908d6 0x24c3b28a8d0926 0x24a42d889388ec3 0x151419486c08ed7) (w 0x20660b180e68f93 0x108c394486d81f6 0x3a459188369643 0x1cc44a94b238bda)) (q (w 0x17b45c9c5b11653 0x22bc43d81bd105a 0x253408d8a95170a 0x89c072893b1286) (w 0x1b3c3e58a8d090a 0x1bf2072c4970926 0x1a7c4a986590db6 0xbb444785350e62))) (q (q (w 0x1fc443a844305c2 0x2e4c2f68833106a 0x2a540e488af0772 0x250c4a6891f127a) (w 0x1b3c3e58a8d0c6a 0xdd41bb84970926 0x2cd237ec6d501ca 0x285a447c8750f9e)) (q (w 0x277c48d899f15c6 0x11d42678b950ed6 0x144c2d385af0966 0x194087857f09ae) (w 0x5c40ba85f30bda 0x1e6c419814f0292 0x2be444788350f1a 0x11ac24280f10ec6)))))) (q (q (q (q (q (w 0x1f2c54686350c66 0x7240728377092e 0x124c36780930766 0x2e6a2bfc6fd0daa) (w 0x22dc360853916de 0x121454a857f0ec2 0xd6c24b8a8d0c66 0x1b3c04981c901ca)) (q (w 0x15fe37e86d50926 0x1b0429c8b6f168d 0x7242bf86571356 0x18cc24286fd0126) (w 0xd6c24b86cf151a 0x2542049c6d501ca 0x1f2c36780930eca 0x21ec3d5409396f6))) (q (q (w 0x15fe52f833281cb 0x18ce41588150a31 0x18d61df81ab15cd 0x1b0237ec5410ad5) (w 0x2c821cdc39d0736 0xb5c05847618dde 0x1d9617684428ec7 0xf823cdc3cd1681)) (q (w 0xa2c1f242b18562 0x294419a43df87be 0x110453b835687cb 0x1b461b886d08f97) (w 0x24c419c745137d 0x1ecc1314a178d9e 0x2a365b5844294ef 0x110a54ac5410aa5)))) (q (q (q (w 0x285a571c3b90376 0x1c4a50bc6cf0e62 0x183a57cc5c107f2 0x2cd619b8b218d5e) (w 0x138e35184e30d39 0x2a125a0c0ab019d 0x10c25a3c15502ae 0x18ea5b5c2870516)) (q (w 0x1c0994b6f8c0a 0x2afc41e40098012 0x15a25c2c6f9157f 0x170c2b44b938b8e) (w 0x15242b64b958a8e 0x26625cdc1271733 0x2e7e02e8b9d824e 0x2e861e283d3052d))) (q (q (w 0xa2c19182210685 0x17c03083669747 0x19c43398a84974b 0x2ea6356862c974f) (w 0xd625d5c6050c71 0x21fc3ec87170d56 0x2124425886510b2 0x2eb617d845a86b3)) (q (w 0x20f21acc3590c55 0x2afc307483d90ca 0x2ebe32e81fb0dfe 0x115c22e8307081d) (w 0x212e42c884a9763 0x14842ff4bb38c5a 0x2ebe1e08bae976b 0x2ede29085c70bfd))))) (q (q (q (q (w 0x2d1a072c0e51089 0x2743e84845813a 0x62c0aa81530136 0x20fa04dc1a70312) (w 0x1d1436b409d90b2 0xd141c982b0907f 0xc1420742b1868e 0xa5a5dcc45708ba)) (q (w 0x11742068413060e 0x91c1b14bbb88ae 0x2ea65d48560977b 0xd8a5dfc165073d) (w 0x1741254bc1882e 0x18ea5e1c2d506c2 0xbc30d4bc580ae 0x2f2635e8346978f))) (q (q (w 0x125e5c5310d45 0x2145a3475d8eba 0x2d1e0d3817102ea 0xd9a5e6c2fb0f35) (w 0x104c3cd4bcf8492 0x33a5e8c45d08b6 0xe4c2184bd3814e 0x2a7e2138a9e97ab)) (q (w 0xd9a5ebc21b068d 0x2f6619089ef05aa 0x2f525edc6030c55 0xd1a5eac9ef17b2) (w 0x1fd43f94b5196a2 0x2f76301862c8fe7 0xd145ec8af717a9 0x105c4f74af78642)))) (q (q (q (w 0x2f7e056851097ab 0x8825f0cb190e45 0x2f8e1a3855308f6 0x4d25f2caa70c21) (w 0x116a09ac139001e 0xd8a09cc1d5081e 0x21944244be780ba 0x198c23b86169093)) (q (w 0xf541e3829690cb 0xa1c14883e297d3 0x2fae35c872287c7 0x1e8a5f6c6050c6d) (w 0x1b6c38847a38fea 0x2fc624d8a7497df 0x2c625f9c6db15f1 0x2fd639387250d02))) (q (q (w 0x2fd25fbc3e70e49 0x291e33c8761148e 0x2f365e88bcd1775 0x2f461e6830708b9) (w 0x2c6414b84230e49 0xc4159822097f3 0x143e2878a188063 0x2f0a02cc0590ec5)) (q (w 0x7bc018476383e2 0x9360f8824c8063 0x1a22379c6570de5 0x11ac25046898ca6) (w 0x181e23786068943 0x942125c1f10495 0x7c4127425183e2 0x19b6328866c849f)))))))) (q (q (q (q (q (q (q (w 0x872110c1ef0441 0x7bc111421d83de 0x8960f782248447 0x2ab210fc1ef043d) (w 0xdb45ea4a198ca6 0x197e324865e955b 0x8e211bc1e9046d 0x7ac18f423983d2)) (q (w 0x1236231848c863f 0x81a247c463091d 0x192c33b420783ce 0x11ce23084728cef) (w 0x2a4233ac64b0ce9 0x4ac5364a918252 0x2aae03b8aaa94db 0x2d12558c3791561))) (q (q (w 0xddc36a4b4591ea 0x2c461468b109787 0x2ee25d1c2951745 0x192c5d34bb983a2) (w 0x2e464b78b90974f 0x82250ec0131439 0x1d6c002420983ce 0x1d4e3a980048eb7)) (q (w 0x13a002c7590009 0x1ed4142404f8eda 0x1db63db82848eb3 0xc7a142c7bb0509) (w 0x1f7c1c8431f8f8a 0x1ed640284ba8723 0x12ea3dbc8070975 0x203425d47bb9016)))) (q (q (q (w 0x1f1641385808977 0x1aca2c0c8290b01 0x218435947df90ba 0x1ace42f86b2900b) (w 0x1f123cfc87b0f3d 0x21bc1c847c590f6 0x1f7e43787de8723 0x1e323bfc8590efd)) (q (w 0x20d43d0478d906a 0x13e41a804e8f43 0x1e722c0c8350b01 0x1fd43c0479d8fea) (w 0x1d6643387588f03 0x1d4a3dac8670f69 0x21a43b6475390d2 0x1ede43487b68edb))) (q (q (w 0x1fda3b9c8630ee5 0x218c3ff47f590c6 0xc7e431831e8fef 0xa12002c8550009) (w 0x20ac3bc428590aa 0x1dee415877a8ef3 0x1fe23cac82b0f29 0x20ac40047f99056)) (q (w 0x200641588148fff 0x1d6a403c82b1049 0x20ac3dd475b9056 0x1df63f3877c8f77) (w 0x62262c4c50031 0x11a400c446d88da 0x1f9e47b801888d3 0x62405c9950031))))) (q (q (q (q (w 0x11ac00c445f88be 0x11be237801888d7 0x6225fc4bf0031 0x249c00c44cb8996) (w 0x20564c68018901b 0x62412c96f0031 0x268400c4827933a 0x20ae4c280189053)) (q (w 0x6241ac9590031 0x262400c48559322 0x21764a0801890b3 0x6242fc8950031) (w 0x5c2674019916a 0x218647d84ce802f 0x133a006c00d099d 0x244443040138026))) (q (q (w 0x181e0fa8606899f 0x202a3f3c1e50fcd 0x23e422f480b921e 0x11be0fa846e88bf) (w 0x2032430c3731521 0x241c40a480d91d2 0x209647a8824902b 0x20a2413c919104d)) (q (w 0x23fc4154829923a 0x20d647888349057 0x216242ac90b10a9 0x23b442e48599206) (w 0x217e445885e90bb 0xda200cc8ab0031 0x1c50e48639672 0x21a60ff8b3490cf)))) (q (q (q (w 0x21be1d883b31185 0x21ee18c83170fa1 0x222e298847b0965 0xd1c5a8802d0441) (w 0x4c00b8998912b 0xd4a45ac9d9001a 0xd4a47bc3f1023e 0xd1247cc8830fba)) (q (w 0x1ae43778b5107c2 0x84c192834691f7 0x249e54f83649223 0x25061fc83f112d5) (w 0x22ba4acc211068d 0x62a4b7c3b30772 0x62c04f8189108a 0x2116209845a813f))) (q (q (w 0xc8c4c2c0330685 0x8c43e849899746 0x1b9c392422b8456 0xc8c4c48344931b) (w 0xc1417c82969313 0x9a403280d085f3 0xc1612981f70062 0x2aa24c8c10d164d)) (q (w 0x1adc2b645ab8b56 0x2656077814e8d6f 0x2efa4cec22f17b5 0xd3c13349a18646) (w 0xc6c3e8434f829a 0x287613283510402 0x2a462a4812501cd 0x3e607c8163064a)))))) (q (q (q (q (q (w 0xd3e3d9878f069d 0x2aa6228898905f1 0xd4a59aca450bd9 0xd9259cc10d063a) (w 0xdb45d1c12d082a 0x2efe4b388e10642 0x22d25eac36d1675 0x2dc44c6850b0ba6)) (q (w 0x2ff6358835297f7 0x11a2002c0050f05 0x1e0e192856b0256 0x2ffe44981cd1165) (w 0x300608680eb0291 0xd3e1a787550f71 0x180c3aac22f0c59 0x100c2dc87149807))) (q (q (w 0x3f4082845e980b 0x302624a84aa980f 0xd3a605c4e51169 0x13a45fd434f87fa) (w 0x12445004bfb94ce 0x176c2ea88b49403 0x167c096856b181b 0x3ac3ad4c0f8a82)) (q (w 0x4c00b88249823 0x4c4144c13801a 0x34260ac9e1001a 0x2f4a60bc08d00f6) (w 0x107422c4bd380ea 0x306e28f80d09833 0x3076046807b001a 0x264260fc36d06c9)))) (q (q (q (w 0x125c45e4117822e 0x308609788289323 0x29aa611c11306a5 0x28b45114a6b8256) (w 0x288e41b882d0fba 0xe2420482850fc5 0x309e32786f6984b 0x15ba614c12b1539)) (q (w 0x4ac24c80130bb6 0x30b636f86fa9857 0x2f4c4cc43ad875a 0x4944cc4c2f982e) (w 0x1692526ca4d14da 0x29344d64a6d8b06 0x4ac4cc4a4d93ca 0x4bc5ce4c31824a))) (q (q (w 0xb041628710973b 0x30d633786a09867 0x306261bc12d0ad9 0x1d643e04c198e72) (w 0x1ed440742f185e2 0x125c2b447b58a32 0x197e150865e901f 0x30e6239875d0ff5)) (q (w 0xd1261dc461004e 0x2b7a61ec32106da 0x10a44c64c3f8e5a 0x310e09686fc9883) (w 0x183a622c75d1005 0xc7c3dc4c478c9a 0xf345fa431f871a 0x1ce41b6841708aa))))) (q (q (q (q (w 0x4bc0938826871b 0xb0415f83569893 0x309e3248c269897 0x992626c6030fbd) (w 0x1c02627c1e903ce 0xe9c6164c51853a 0x314e0e88c18985b 0x3da319c6330f79)) (q (w 0x15e43664005800a 0x3156025862c81ef 0x2f6e16282bf17b5 0x13f627c84fd0c51) (w 0x315262bc3d11879 0x134c2394c558092 0x316e26a865e98b3 0x183262ec6790d45))) (q (q (w 0x12dc28c4c5f8c06 0x19a42074c618972 0x197c3df885098c7 0x192c387465f8c92) (w 0x1b8c3894c658c9e 0xb0c0c54c6787da 0x19e439342c38582 0x31ae24b863698d3)) (q (w 0x1c3a636c5350959 0x31be2da85f109ea 0x1be2623c649188d 0x10fa638c65d053a) (w 0xc8460f4c7387da 0x31d606a8004983f 0x10fa63bc03708d1 0x31c263cc3a707d6)))) (q (q (q (w 0x2d9a575c65d15d6 0x941324b6780d2 0x31461508c5098e3 0x9a263dc6790e51) (w 0x9a263ec20100da 0x18f263fc14f16ba 0x1a9c6374c818cf2 0x31de0f78c769907)) (q (w 0x304a642c12d06d5 0x16d43894c1392f6 0x32261fa8440990f 0x1692645c11306a9) (w 0x299a646c55309ca 0x32461ed8c8f8cd2 0xa5a045c08b017d 0x2a406740bf9312))) (q (q (w 0xc9446a80750026 0x14d460e83050692 0x237c46488871552 0x149406640a984a6) (w 0x11a2649c0ad183b 0xc141a481f31852 0xc3c29a8a310aa6 0x325607c81030a82)) (q (w 0x227c5188c2b10bd 0x168405480f9192a 0x2a62a081030b2a 0xd242728a6d0f05) (w 0x12aa3c1c5410aa6 0x154400c849900ea 0x28c4182878301fa 0x229c4428aa90a6a))))))) (q (q (q (q (q (q (w 0x94c05488bf1156 0x5c23540a98a82 0x2fd41838458860b 0x1e0e39c841d039e) (w 0x2052536c8570ce9 0xc3c29a8c1717a6 0x2aa646d889b01f2 0x30ae2f688310299)) (q (w 0x15a42b685a70212 0x14d444d4c958a82 0x3254032806f0962 0x190c4e084970af2) (w 0x1c8a64ac0f70c8a 0x318c3524c9793ea 0x2aa44ba4c6388b2 0x7240d881c71176))) (q (q (w 0x191464a81a3037a 0x1a041e548bb81ee 0x31ce1d38c729553 0x325617182e90f79) (w 0x269464cc6450d99 0x18e245dc5791176 0x324264dc67d048e 0xc1c5fa4c9d8e5a)) (q (w 0xe3639c8417071a 0x5c00680131055 0x105422a4c9f9356 0x7346174ca186da) (w 0x102e3f1840a9947 0x19e42b886bb0c6d 0x28f463947e3892e 0x2b441334ca5985a)))) (q (q (q (w 0x8a41f78ca78882 0x32ae35a87289953 0x32043f186370ec6 0x22823b1c4970cf2) (w 0xb8417686a50a6a 0x32b65ce856a8fc7 0xc9407e8b5117c5 0x12642b44be39462)) (q (w 0xe145f18999195f 0x28c448a85a7195a 0x4bc2b64cb18a82 0x12446054cb38932) (w 0x39c5cd85530b1a 0x32cc4cc812701fa 0x15045188321195a 0x14c54b88b49817))) (q (q (w 0x28042b4856d0ba6 0x1f8a65ac4990a82 0x283422086f70cb2 0x29bc441887d0fe6) (w 0x27943a686db07e6 0xe145f18999196a 0x28c46588c0b12ce 0x94c2f386f50a82)) (q (w 0x22ec4be89ad122a 0x2dc45548bfa8fc7 0x24543968c91153e 0x2a12554c9e313b2) (w 0xf2c05f4bfb98ce 0x199c27086a0817f 0x174c2ec82d3116a 0x2fc3408adf0e46))))) (q (q (q (q (w 0x2454373872d1922 0x10fa05fc9e313b2 0x2fa633c7890fda 0x1c5205fcaa9070a) (w 0x2a8438a4aa9945a 0x4b44704cb78882 0x32ee60589669973 0x32f66188c0d0add)) (q (w 0x14d465fc0750961 0x25f417688a11983 0x28b419683529987 0x11043f4832d940a) (w 0x23840898cc3198b 0x2f8c4cc8499197a 0x167c4b3838507e6 0x15046588c0b1462))) (q (q (w 0x1f8c4f180bf13ca 0x26b448a825312fa 0x27d45fa40bf9176 0x39413347e38e72) (w 0xbec4fa8be097c7 0x30f25f0c739060e 0x1c4a605c3cf0206 0x16e44f24cb1945a)) (q (w 0x24544b38bbf071a 0xffc1784bbf8b4e 0x196461a4cc387f6 0x212c3078c35933a) (w 0xd5c3ea87d91076 0x8bc301825b1986 0x1bb426888b484b7 0x1c9c3928a850cfe)))) (q (q (q (w 0x244c1f383fb07fe 0x342661c99713ae 0x1ae415c8343088a 0x19bc39087270d42) (w 0x212c131899d03ee 0xd5c663c7d90f62 0x16b42db825b1986 0x14d462988e10226)) (q (w 0x244c032806f1142 0xf3414c843513ae 0x27642d387e3060e 0x33261178739122a) (w 0x7dc15d80951499 0x213c33587b304ca 0x19fc376899d116a 0x107439387250cde))) (q (q (w 0x1f8c18383cd0e72 0x2744117891513b2 0x94c2d389e50ec6 0x15a204ac9ad177e) (w 0x18b43378485143e 0x1f644258a4d933a 0x16b42db8cc306ae 0x332404a88e10226)) (q (w 0x27643f182990e72 0x27441178603122a 0x94c2d389e50ec6 0x274432089ad177e) (w 0x26b412989e50ec6 0xff43de40958b4e 0xc3c0e884588b5b 0x28c461886fc8b6f)))))) (q (q (q (q (q (w 0x7446314bbf8a82 0x318e3a1830f0a6a 0x16e4661cbbf11c1 0x26b44e385a7012a) (w 0x225204ac0bf1176 0x11e429484ab0056 0x17642b38b9f116a 0xe345568bc10ba6)) (q (w 0x2e7e48a832106da 0x19044ce84fb0c59 0x1f42664c22f0c06 0xd5c18d831d07fe) (w 0x331c665c1131916 0x1bc450853504b6 0x244c032806d00d2 0xa6421a899713ae))) (q (q (w 0x8bc3208307079a 0x1ce448a89d90fc6 0x7dc1a4425b8226 0x514132831301d2) (w 0x1f743c787b31916 0x213c5264cc78226 0xf3439c825b198e 0x190448a89d90fc6)) (q (w 0x1d8c4e8822f0c06 0x138a12dccc304a6 0xa8430747638cf2 0x20ec66581fb04c6) (w 0x213c42387dd0f66 0x5642c086b2949b 0x278c18e853f0dba 0x1ff433387530f6e)))) (q (q (q (w 0x3324337848d0d42 0x244c526899d0c5a 0x180c268899713ae 0x27440acc641045e) (w 0x1bc450830f0ec6 0x14a439c806d00d2 0x19e45f087628b03 0x122402747638e72)) (q (w 0xb8410081590142 0x21343d9826704ca 0x8bc0898cc9109e 0x19dc0fd8b30809f) (w 0x2674132831b07fe 0x2a943d88c8b06ae 0x44c3c2878b140a 0x11d42a940a1845e))) (q (q (w 0x514074854102b3 0x190402780a08913 0x16043b189d10912 0x238445a81130a52) (w 0x96c2e985dd0bb2 0x279439c8b9f12ce 0x275c489891504a6 0x22ec4d689c713b2)) (q (w 0xd3a027c095017e 0x74417880a91802 0x197447083fd0802 0x28b437b8a0b0e26) (w 0x20b43c787b3141a 0x17b41d08837105e 0x1d0c4f186db15ce 0x265c4eb89130bce))))) (q (q (q (q (w 0x228465d8435138e 0x2a62a0880e8143 0x28345528c350ded 0x1b6c2f6882f105a) (w 0xd3e248856884b7 0x278c2cf8593116a 0x28405489d104b6 0xc3c65d89c70a82)) (q (w 0x28603788a10a6a 0x1a8c12dc66f0e1d 0x1b6c2f6882d145a 0x26b404a80a08913) (w 0x28645d80bf009e 0x200c0c5877d0145 0x19cc3ed848d0f42 0xd643a88cc90c5a))) (q (q (w 0x2744301822f149a 0x2efc47080a90806 0x275c48980a10282 0x25465d89c7132e) (w 0x1b402788bb135a 0x2742050c06f00d2 0x2842c0c6410152 0x28645d89ad138e)) (q (w 0x44c0a68a070ea1 0x35c622848c8efb 0x62c0c48201008e 0x1e84132862d028a) (w 0x19c43d8884b0f1a 0x1d441ac87d90fb6 0x44c4e88603045e 0x2efc47080a90806)))) (q (q (q (w 0x16044d689971226 0x26b44e38cbb0142 0x28602780951176 0x1ef22c0c4970961) (w 0x19cc24683fd0ffe 0x332431687130cba 0x2a9451686f7133a 0x20bc41686db141a)) (q (w 0x244c3a185ed13c6 0x2136117860313ae 0x1a8406586690131 0x164c2f1850b0a1a) (w 0x278c2cf85a3181a 0x16044e8884d0912 0x26b42f385411462 0x271c29a830f0e1a))) (q (q (w 0x26b404a80a11976 0x2fc0348065009e 0x122645d806f1142 0x1224320858113a1) (w 0x19403788a10a6a 0x122645d89ad138e 0x1aac426c66f0e2d 0x28b411383530c7a)) (q (w 0x1e14201877d140a 0x424618814d11c2 0x125c2a08a310ada 0x147429488b49663) (w 0x11d45918552973f 0x1df44708c0d0a82 0x122459889d1045e 0x26b404a80a11976))))))))) (q (q (q (q (q (q (q (q (w 0x282a244c04f1176 0x2cc63a8877d8fae 0x30340e884eb01a1 0x23040a9875289d7) (w 0x12342d181890ffa 0x332431689e30f42 0x1d445268b310fb6 0x8bc27588e10806)) (q (w 0x16044e886410c06 0x504450830f0a6a 0x194036806900de 0x26b44cb89d71226) (w 0x1ff62c185e289d7 0x2cc4113863d0cf6 0x202526c70d0bce 0x142c02986a3061e))) (q (q (w 0x164c5cf85e30b02 0x238452689e30e86 0x179c24b856d1862 0x2efe2a08a310e1a) (w 0x80450e875b0b59 0x1ecc133826505ca 0x332424645ad8fba 0xeb433987bd0ffe)) (q (w 0x213c43b899d0c5a 0x19043018baf045e 0x4340a2448d8db6 0x2284246878f0b5a) (w 0xec24c84ab00ea 0x3f44608999175e 0x11d42a985a101d2 0x23842ea8c0d173e)))) (q (q (q (w 0x275c48986db1662 0x26b42a08a31132e 0x43611786030c82 0x3ac0aa80470fa1) (w 0x6240c5820103f6 0x1e84132862d028a 0x19cc3d8884b0f1a 0x1d441ac87d90fb6)) (q (w 0x230447084030226 0x278c2cf85a3181a 0x1904301822f021a 0x12242758bbf13a2) (w 0x25402780a11976 0x275c4898253017e 0x22ec4d689c7132e 0xc3c29a8c2e808f))) (q (q (w 0x25f447088a101f2 0x7240d881c71182 0x26b402381a3037a 0x73406440479176) (w 0x131c05685250b4a 0x2565678ac8809f 0x1d42050c6eb0e15 0x1fcc3ee844104ae)) (q (w 0x238c2dc89e6817f 0x95e33e863c821b 0xa5c1e586690e15 0x122636d8ae686b3) (w 0x18e2246c01318ed 0x1cc433c87210d6a 0x1c8435a863689d7 0x13ac33c80930b5b))))) (q (q (q (q (w 0x1f7442744eb8e62 0x2fd250ec3511177 0xf645a18acf8856 0x2c361dc8b0c87b3) (w 0xd5a5d7c2e31951 0x18f25dfc14d140e 0x1eaa600c67b0926 0x2d3c3084c2f94fa)) (q (w 0x79c0f68c4f169f 0x278400b8c14986b 0x2aa6554882c982b 0x2c32622c7310d9d) (w 0x28b44f84ca98db6 0x330e52e85ec9977 0x331e2ea85db1825 0x180c1178be30c59))) (q (q (w 0x1e340a24be38c82 0x33363958a669997 0x99c5aecb5d0299 0x333e28b85f284cf) (w 0x334618382fb052d 0x334e0f981ef0685 0x17c2648cc9113e9 0x17aa66ac14f1062)) (q (w 0x41400c4cd7905e 0x4ac4534cd98206 0x117266dc10319b2 0x12641824cdd861e) (w 0xad433643058922 0x5ec062869f0692 0x110459986f682f7 0x220c43e87f3141a)))) (q (q (q (w 0x169c2f18a6f0a16 0x13942ca83050ad2 0x150451881030aa6 0x1b6c45388c911be) (w 0x14d447188e507e6 0x337e2f3873d0e62 0x338636d83f31619 0x1cf439888e311ca)) (q (w 0x234444388cf19be 0xc40bf4cdf86e2 0xbf40664ce38692 0x5ec6718b4302fa) (w 0x20a40bdc32501c2 0x12c4285850d00ea 0x305418285690ada 0x40c2a984e50b2a))) (q (q (w 0x247446285411462 0x94c452853513c2 0x339602387310e7a 0x143403a817b1069) (w 0x15b425885e30a16 0x16542d083050ad2 0x22c44b288f10206 0x339e29a85411462)) (q (w 0x196c32e84f70c65 0x309c37b85ef0636 0x283452d83530316 0x21f444087dd0f46) (w 0x27cc0f482291106 0x44c2dc86db1662 0x5ec41346338806 0x178c285850d00ea)))))) (q (q (q (q (q (w 0xc142b4856d0962 0x1654319891913ba 0x179c081855308ea 0x14d42a08a3104a6) (w 0x264452680a882f7 0x230c598822f117a 0x15a452689c09323 0x16545988305045e)) (q (w 0x241c4e289c908ea 0x2644081817b0aa6 0x28c412985e719ce 0x18cc451417b8a82) (w 0x33940bd889b1122 0x337c1b8873d0e62 0x4c234417b808e 0x16542d08553002e))) (q (q (w 0x259447888918206 0x224244dc5411162 0x28c448c88c313ba 0x28141a948918a82) (w 0x293635589918fd2 0x33961dc8b0d087e 0x25ac5a583f10226 0x32a2673c7311302)) (q (w 0x33a64aa89691282 0x2fc0c4816f0289 0x2fe20181130f46 0x1a9c5fd84d30c19) (w 0x220c6028a6f09ea 0x318462d80bf1086 0x32543df880110a2 0xb8c31985b9074a)))) (q (q (q (w 0x13d433a864105d2 0x266c3df85ef10ae 0x20b431989db122e 0x110417183b5074a) (w 0x6a405f8883180a 0x100c19687850fd2 0x272205fc5b90226 0x1fa40d480bf0772)) (q (w 0x100c08985b9065a 0x25d4319897e817f 0x1cc46738ce9017e 0x3f423540bf8e7a) (w 0x337c1b880be82df 0x28c205fc04702f6 0x11e4259417b8a82 0x200639880468ceb))) (q (q (w 0x15a2428ca3d0885 0xc1251ec4910bb6 0x1bf42b6858d08ea 0x3f409280e70aa6) (w 0x30160bd8541064a 0x5ec6028c291069 0x316e47889650a82 0x17ca630c3230691)) (q (w 0xdc462d4cdf906e 0x11a2673c0bf008e 0x336c2a98475099e 0x15a42b685d5024a) (w 0x150451e817b0302 0x336607e8cd899b7 0x642358595099d 0x3e445f8c048033))))) (q (q (q (q (w 0x11d400c4ceb802a 0x5ec66d8cd90aa6 0x336e6758541147a 0x10fc1dc873d104d) (w 0x20a41f9832d0fd2 0x169c0848125104a 0x209a675c5690ada 0x33b6412882919c2)) (q (w 0x1bf42c684c30b49 0x3f409280e7180a 0x179c6768015064a 0x30a466d816d02f6) (w 0x2c142674cef8a82 0x2c16237846b03e6 0xc94602865515a9 0x33bc2cf8b05002a))) (q (q (w 0x28f46148cdb19d6 0xcb2582c54102f6 0x1ec258432d87e6 0x92a66dc535180b) (w 0xb6631d863705b2 0xdc5a28c61052d 0x34425980ab0612 0x1ec07f808d0192)) (q (w 0x224c4598bff0a6a 0x339a5ffc00b12f6 0x11c05f8801160a 0x12c40298080817f) (w 0x226c248851d0ada 0x226e0bd854104a6 0x25ac44d873d19d1 0x11c1b888cf1002)))) (q (q (q (w 0x178a400c0bf016a 0x15a425885830a3a 0x273c2ca80169137 0x2cc446d48bd917a) (w 0x22f41178be31396 0x644488b9105da 0x226c24284970922 0x3364040855308ea)) (q (w 0x1bc05a82530bce 0x226a00cc17b0a82 0x224624c856d00a6 0x662a085e70032) (w 0x13342c386070d81 0x11d444d85a5092e 0x33b419280fd0aa6 0x5ec2a085e70102))) (q (q (w 0x1cf400c889102da 0x150405a82530bce 0x195430340198e62 0x12c401784a8816b) (w 0x11c00c88008c0f 0x1cc45824019817e 0xfcc66240bf98b6 0xdc405f80189003)) (q (w 0x8bc3e54019808e 0x224607e8552817f 0x1b5244dc22f194d 0xd1200cc0470032) (w 0x13a466648bd930a 0x11c00c86ce930b 0x2c162c386f28033 0x2e4624c812f0add))))))) (q (q (q (q (q (q (w 0x29162f68a450e1d 0x1b4a5f1c6db0e1d 0x31861bd8c5b8e8e 0x209200cc0470032) (w 0x3e44498cdb1982 0x12645ff846a998b 0x234407c88f5198a 0x6c40e481bd16b2)) (q (w 0x11c00c8c61038e 0x2ffe33f8b148033 0x3316340842b0e45 0x33360818b430689) (w 0x640238b8912b5 0x336e24989a699b3 0x182c542822904c1 0xc941a44ce78cb6))) (q (q (w 0x20ac0be803119d3 0x165464f8495009e 0x12c4259847508fa 0x225c319853511ae) (w 0x94c2f3806500de 0x269458688b70206 0x31144d886db07e6 0x25c40e48cd9135e)) (q (w 0x20aa027c0470032 0x33403a803119d2 0x165464f80ad019e 0x235c0e68c170b42) (w 0xbb444b86330a6a 0x22dc081825305c2 0x2541d086db161a 0x26bc4d28cd907e6)))) (q (q (q (w 0xc600c89710392 0x329c1168c7d164d 0x1fb43d78baf0f72 0x321c37b8ce70882) (w 0x28343d78b390b56 0x1fac3f68a05145a 0xedc01884410fd2 0xfcc652804f012a)) (q (w 0x11c62289b10db6 0x7244d4898311fa 0x26944d7897119b2 0x121425840318032) (w 0xc45bd8046809f 0xc41bd86d68063 0x44c46b4633808e 0xc43a38632975f))) (q (q (w 0xb9c6444031808e 0x321e5ed84408c67 0xd4a306c65b0c19 0x9f2644c11307e2) (w 0x13f42f84ca5848a 0x6a45268b0c89fb 0xd420d4c11307e2 0xd52526c3ef0466)) (q (w 0x1d6c08b8cd9846a 0x18a2673c7bd0f72 0x13f627e84f509e2 0x332674c8530ced) (w 0x1a7a014c0cf0052 0xbac22140cd8cf2 0x33b62e9856899d7 0x1c3431b8a170c71))))) (q (q (q (q (w 0x33c61d986f899df 0x163c06d800d08d5 0x33ce02f85530b2e 0x1c7638e83990de5) (w 0x2ed267ac47b0441 0xb6c0584cf78b9e 0x1b4a16dc19b0332 0x14142504cf98e66)) (q (w 0x2fa4668884499f7 0x2f825ddcbbb078e 0xe8437d4be18cf2 0x2f1602a8bc499fb) (w 0x2e0a67fc6630d49 0x283c2f74d01805a 0x340e354855e941f 0x290e2f68a430abd))) (q (q (w 0x18d62dc86db0c69 0x341636d8a1110f9 0x2eea683c3bf13e2 0x1cfc3694bbb8e86) (w 0x1b4e39e86d29a13 0x115a685c7310dad 0x290a22bcbd113ea 0x343e5738d0d8d52)) (q (w 0x1c0267ac47d19e9 0x23c0684b07960e 0x199410c86189a23 0x18dc04986389a27) (w 0x345e30286169a2b 0x203268cc5410ad9 0x1d5a68dc10501fa 0x2c925f3c32117ce)))) (q (q (q (w 0x17b217cc3c505f2 0x207c31443c595ea 0x207c3164af58ac6 0x347624b84a8903f) (w 0x93a17cc2f91771 0x1a9268fc36905a2 0x4bc68c4d218a62 0x16a429d8a429a47)) (q (w 0x314662884429a4b 0x14c42ff4d27876e 0x7a40f583509a53 0x34b608d85609a57) (w 0x622697c6050d81 0x16e444187a30806 0x6f42f94d319416 0xd141928c769a67))) (q (q (w 0x3c40a44d358696 0x34e60e481489a6f 0x34ee2d883f31449 0x1b2269ec6810e4d) (w 0x18fc3634d3f8aee 0x350e2bc86c89a83 0x18da6a2c5730d91 0x35263428d478926)) (q (w 0x2c226a5c6790e41 0x119418a83b310b6 0x17343934b0988ce 0x3422f4d4d8cfe) (w 0x35462908d4f802e 0x8726a9c47b0aa5 0x14b46a84d55856a 0x355e6a189869aa3)))))) (q (q (q (q (q (w 0x12ba6acc6450d8d 0x177c3934d5b892e 0xf543854d5d8cfe 0x357e3028ad687ab) (w 0x46c57785b11449 0x2bca6b0c46508c6 0x210a230c46708c2 0x148c2ff4a7794ee)) (q (w 0x358e3b488428a47 0xcd26b2c4910ad9 0x308a42dc85b0f8e 0x1cac4c64d67862a) (w 0x35ae38386d69ad3 0x11026b6c991087d 0x125c54b4d6f85da 0x35464c98d509ae3))) (q (q (w 0xe761ce83970e49 0x2fda6b9c6db14dd 0x100c6b34bf78db2 0x35de3a286ce9aeb) (w 0x119c23283150d65 0x1ccc36744678db6 0x1cce1bd893e8d67 0x1f6a6bcc541195d)) (q (w 0xfc40c48d7b8f42 0x1b3a644c1131912 0x2dec4cd4d7d8e8e 0x14042a380129aff) (w 0x12c454b856d0ade 0x18626c0c05500ba 0x360431d4d838cc2 0x361e02e856c9b0b)))) (q (q (q (w 0x25b26c4cd77130d 0x20841f984670e66 0x118c2ba8d2d1ac2 0x11ec30b446788ca) (w 0x118c2ba8d2c8e67 0xc5419a4d6188ca 0x2a762a08a9c9b17 0x12ba6c6c5db14d5)) (q (w 0x35ec1a94d8f8936 0x6ec21f4d7b8312 0x364e0d7843e9b23 0x4c6a84d9587e2) (w 0x365e2a08a609aa3 0x353a6ccc0a91305 0x19840504d4f8026 0x14844c98d508143))) (q (q (w 0x264c6a74d5189c2 0x366e16986a09a9f 0x2c542fb85771b31 0x17de31f898f0cf6) (w 0x1c9a6ccc5451aa5 0x260a6cec5010a06 0x262a6cfc4910aee 0x367c254847b0bee)) (q (w 0x163c6a785991326 0x1f7c3ea45f78b2e 0x17de2fb86c69a9f 0x3542584c6db1611) (w 0x17de36485f70b1e 0x354618a83f306a5 0x265a584cb09133d 0x265c3a285f70d9e))))) (q (q (q (q (w 0xecc19945f78bee 0x2dbc6c082d89b3f 0xdf449280190c0a 0x125c2fb89871326) (w 0x361416c40199306 0x36163028d81892e 0x15046a98c29180d 0xc41178b3111a6)) (q (w 0x267c492898f1336 0x31141be80190e7a 0x261c4ab86d50d9e 0x25b200cc5550bee) (w 0x266c3a387311612 0x6449f86cf0e7a 0x20746b0401992ae 0x267c2d88d7310fe))) (q (q (w 0x260c2fb8987188a 0x263e6bf89570032 0x261c4ab84670dad 0x1d1c00c89830bee) (w 0x31144cf898f12da 0x24406840199afe 0x1a8a233c52f0123 0x17dc6ab452f8a3a)) (q (w 0x28ca00cc019132e 0x11ec25445f7862a 0x263e248851d12af 0x17b24cdc1c3087d) (w 0x15045004b098b66 0x355e2a3856a980f 0x185a6b0c6430d8d 0x355430b4d7f8d76)))) (q (q (q (w 0x12ca6aac6bb0c36 0xec421f4da18a62 0x369626085e29b47 0xdaa6d3ca030ab9) (w 0xecc21f4da98852 0x12f42908bfe9b57 0x289c1aa4bff8e6e 0x268621189a09b5b)) (q (w 0xbf414b8b191686 0xc8c1a14daf8612 0xbcc53c4db18426 0x141c02b84a094f3) (w 0x2a126d9c4a90966 0x8726dac3fd0802 0xb2411b4db7806e 0x1b5a11bc6290c5a))) (q (q (w 0x147c5ef42c986ee 0x151407e875e97bf 0x36ee54f8b709b73 0x281408d8a2706a5) (w 0x69469b4dbd9406 0xcc01582789a6f 0x21ee43d83349b7f 0x1bea676c54719d9)) (q (w 0x1bea6e0c6db077e 0xa8c3804dc3877a 0x283454c83bd0666 0xa1c14883dc9b8b) (w 0x371e278848e87bb 0x367e0f381eb1b3d 0x297e47583b314be 0x1f9a6e4c3b915cd)))))))) (q (q (q (q (q (q (q (w 0x1f9a6e5c34501b6 0x319c0a44dcd81fa 0x2566082895898cf 0x372a543c12f150d) (w 0x4b41b34dcb917a 0x37464ac87e69b9f 0xc841b3824101fa 0xac13f4dd386de)) (q (w 0x34fc47e427f8422 0xd8413f87e7025e 0x36c1b78b891226 0xd8c02e8dd084ff) (w 0xc846e980db04fe 0x34fc489427f86de 0x4ca6eacb891ba7 0x9ea099c24101c2))) (q (q (w 0x49c16987e70422 0x2a1c11d8bd906c6 0x37426ebc32106de 0xc841b78a87024e) (w 0x25626e8cdd511fa 0xa5a4acc36f0642 0x1524073839716a2 0x37444f789590fce)) (q (w 0x375447e8a871bae 0xdbc190890d03ca 0x5ec3f3427f84fe 0x15dc47e812f024e) (w 0x12ca1cbcb891226 0x14c434f4a878a6a 0x2eae1238baa9ba3 0x2dba6eac6430d99)))) (q (q (q (w 0x375e3228905092e 0x185a6ecc5411aa5 0x1b244894ae595ca 0x244a6eecb891bb7) (w 0x1f9a6efcb890aee 0x125c1248b9b0c0e 0x14c46ef88fd1bae 0x2e2448986431212)) (q (w 0x24026ebc27f11ce 0x244c6eb8ddf8af2 0x157a6ebcddd1712 0x18444824a6594ca) (w 0x378e2e183049bc3 0x121424b8bdd1211 0x11c45f28bdd83d2 0x7b40f384b30962))) (q (q (w 0x2f942998dde97cb 0x14ce6eb8b891226 0x2e6c5ee80e5189d 0x19403a807b0fce) (w 0x375c13f88e70a66 0x1504659808081cb 0x12ba299c27f02f6 0x149c0bd86fd1bc6)) (q (w 0x1bc61a890108e2 0x14cc5f28579072e 0x79448280e51112 0x239c5c48913121a) (w 0x12ca072cdd704fe 0x240437e847b0bea 0x2e244898579072e 0x128c44840e581ca))))) (q (q (q (q (w 0x1ec3f385491736 0x396072853300ea 0x244c072857711f9 0x53a072cddd1712) (w 0x343f3427f80de 0x4c00b87e6872f 0x1d043674527801a 0x17d608d83548a67)) (q (w 0x16645eecd431201 0x2b5a5f2c6cf1226 0x19e45b84c4f8d76 0x37766a189129baf) (w 0x377e5f2873d1bb5 0x166448085791225 0x2f966ef8be50e7a 0x14d407c8c170fcd))) (q (q (w 0x22244548a6b039a 0xb8417683b90b4e 0x2a0c56688c715c2 0x246c36d8b3107e6) (w 0x23bc0f581e9188a 0x245c1be88e701ca 0x35dc48081c917ca 0x1c42444c37b11e6)) (q (w 0x222436a4a838fae 0xe5e00983969113 0x377e36d85b10e1d 0x246c36d85b11605) (w 0x23bc0f581e9188a 0x240444488fd01ca 0x22265f289171aee 0x22264448c6111e5)))) (q (q (q (w 0x1b6c5814de39ba6 0x7a42d385c91236 0x23bc5f2891703d6 0x2c0e6f188fd01ca) (w 0x222c6a980771b99 0x190c31f88e7120a 0x5ec58180a91212 0x1b1c2bc89010a82)) (q (w 0x23f444489130d92 0x8fc12b4b039bc6 0x23bc5418d2a84af 0x2f9448b86db01ca) (w 0x231c0ea8bdc9a57 0x34ac1f3840308a6 0x23cc33786791236 0x23bc44489131606))) (q (q (w 0x372c6cb48c781ca 0x1e6c46386370d7a 0x7941858aab04ae 0x23cc1bc8497121a) (w 0x1746cb48c79606 0x125c072863b05b2 0x19461a40e5918e 0x14c42548a7508e2)) (q (w 0x241402386451202 0x231c47380e50c0a 0x22244898555092e 0x11c6f188fc808f) (w 0x1ce433c8b2a808f 0xde41e18db081cb 0x2f245e387e6918f 0x9ec14180551222)))))) (q (q (q (q (q (w 0x24340f288c714f2 0x84c58188f306f2 0x24440158dcc9223 0x29e4141827b00aa) (w 0x7941bc8213118e 0x231e58188f3121a 0x24244638d6111cd 0x231e4448913008e)) (q (w 0x24244638d411209 0x11e4448913008e 0x2f443cd89f51759 0x367c475445788ae) (w 0x4c3f34889808e 0x16842ca85268fcf 0x181457248c7921a 0x1914484890508f6))) (q (q (w 0x11c46f049118c86 0x7b40f385531aa6 0x24446be891294eb 0x29e61bf8c5a9223) (w 0x29d448888e71ba6 0x2224479833701d2 0x79c0f587df0a72 0x2a6402388eb03da)) (q (w 0x231a0f6ca0d1076 0x242433c86a30a3a 0x231e6a989050c7e 0x231a488c1b11611) (w 0x1b6c48d830b0e72 0x7ac19983bf1152 0x23cc02388eb03ce 0x19fc29748c79112)))) (q (q (q (w 0x198c10a87e68a5f 0x242431f890515ae 0x243435186a50cf2 0x14bc2a285430d76) (w 0x1f9c29483968fcf 0x243418587390a5e 0xcda1cbc5450a86 0x23cc1cb88c701d2)) (q (w 0x23ac0f381eb1112 0xe5e36d891b008e 0x1b541bf888911e5 0x1b3a1cbc3971226) (w 0x1ce464b47358e6a 0x11ec30286170cca 0x191448489050cf2 0x23cc39a89130c86))) (q (q (w 0x7941cb88e71112 0x1b6c48d86d9121a 0xe5e54c888883cb 0x246c1cb873511e5) (w 0x79436343978db6 0x2a640f683971226 0x7b6106828283cb 0x246a1cbc3751ba5)) (q (w 0xecc62287359592 0x244c6cf876910ee 0x23cc02388eb1a7e 0x17d44774397872e) (w 0x1f540f581e9072e 0x34fc48986d503ca 0x7a633c8cee83cb 0x12a21cbc32706c5))))) (q (q (q (q (w 0x245a2fac4850a26 0x10fa0f2c1e516f6 0x7946e947e787f2 0x13c43548aee83cb) (w 0x11c52f48c798de 0x23be43b8ac891cf 0xecc6cf89058ed2 0x1cf439889171236)) (q (w 0x2426367804711d6 0x24264848d7d11e5 0x2eca293c90d0a4d 0x376a486c7d9090a) (w 0x24246ee4a5f9212 0x245e5f2891694eb 0x68c4738bf70df5 0x79447e85c91a52))) (q (q (w 0x21dc02388eb0766 0x240448b88890ed2 0x23ac1d9873514ea 0x22243b48877008e) (w 0xecc5644735922e 0x21dc02388eb11cf 0x222648b88890ed2 0x149e2cb858f0a4d)) (q (w 0x24040f288fd176e 0x196434d4aab94ea 0x1b6c38786f90cde 0x23f42d385c91236) (w 0x1f1c516853103ca 0xefc199876910ee 0x240455581d91152 0x245c39a88f314ea)))) (q (q (q (w 0x7ac02388eb03ce 0x11c1a78526808f 0x23f453a89010a82 0x29d4480404783ca) (w 0x23ca0ecc0470e96 0x24020ecc1d91112 0x244c52f85790e6e 0x76448d80471212)) (q (w 0x7661b88be6808f 0x314a0f2c72d1bad 0x1b9c47d41e7861e 0x6ce0d9863283d7) (w 0x2f32293c4c917fd 0x70c586463386da 0x115e39c84568e6b 0x3222444c7391921))) (q (q (w 0xa6c57548a9835e 0x23ce320899c91d7 0x27023b1c4c30ec5 0x228247dc6430c8a) (w 0x266247ec93500fe 0x2e62480c93500ee 0x180c579490981b6 0x11c0778c109227)) (q (w 0x123600b848c81df 0xe2406a8c550fa1 0x98c19b83330582 0x1ecc3b48af106aa) (w 0x11c11783150fba 0x98c14e83328fa3 0xc543d987690fa2 0x30bc13147d1845e))))))) (q (q (q (q (q (q (w 0x8bc3208bdb059a 0x3543ad491791e6 0x18441aa802718aa 0x2a6441d8a05066e) (w 0x6418a87ad0f56 0x19040ff8603069a 0xcda48dc047045e 0xc543b487d1003e)) (q (w 0x11ca3e8c34d0032 0x1844307802309b2 0x246c13287d11086 0x8bc32087bd0ff2) (w 0x7fc18a89170c06 0x1fe602388f30c96 0x14fe372853f1009 0x136440487f508e5))) (q (q (w 0x11cc29f8c3888e7 0x183c26c82a10ff2 0x643e888430c22 0x23cc3258cc9069a) (w 0x18b4132804304c6 0x11c301822f0c82 0x1366102833688e7 0x8c6118806904c9)) (q (w 0x14fe33483090d49 0x36b2372c0b50d81 0x15823e8ca051406 0x18423fac53d021e) (w 0xd42402c3371ac6 0x18aa1a8c3890716 0x35461d438b967e 0x356023814f029a)))) (q (q (q (w 0x5ba4cec10f0abd 0xc741aa416f820a 0x15dc64c4a5f823a 0x16e42d989b094eb) (w 0x235c2d888e49557 0x1c643604aab9556 0x15ce2b986c48e33 0x2b9644381c1114d)) (q (w 0x2b940d581b51109 0x22163958ade836b 0x2b9620a837306d1 0x33aa434c83b10d1) (w 0x264421e4aeb838a 0x2bce1f983151323 0x15ba581c0b70bdd 0x2e52586c05300ae))) (q (q (w 0x16f42af4b3f892e 0x6bc0a645bd822a 0x11c5ba4b95822a 0x26e023809a96eb) (w 0x2e9a5a3c047168d 0x11c1154b99808e 0x1d3e023874e8457 0x1d723a9c0470ea5)) (q (w 0x11c593475d808e 0x1d6e023875a964f 0x27a3dec0470f79 0x11c3df409f808e) (w 0x1ee602387b88f7f 0x1db23acc0470eb1 0x11c142476d808e 0x2e9e0238bfa850b))))) (q (q (q (q (w 0xc7a542c0471509 0x11c64a431f808e 0xbc602382f0975b 0x125d9c0471875) (w 0x11c63a4005808e 0x197e023865e976f 0x45a5e3c0471849 0x11c6734117808e)) (q (w 0x2f360238db49793 0x364a023c04710f5 0x15d4494487b87f2 0x24dc2d188ac97b7) (w 0x21ec5eec3b30762 0x239c49b4be58fd6 0x283407888ad0b46 0xe043694be797ca))) (q (q (w 0x28b45ad83348da7 0x2f9c5ee887b0fd2 0x2f9454c85b907f2 0x2044175851897bb) (w 0xb225f2c7b7150a 0x11f42574be78e7a 0x2d6c0db8b0e97ef 0x8e25fdc3f90b72)) (q (w 0x258211cc75b0f52 0x278a3d4c95f0c7e 0x27c40788d4313d6 0x2ffe5fd83f90b72) (w 0x1ff2608ca5b0bd9 0x269a612c56d0a0a 0x354a617c9a51abe 0x11ec4d24c35989e)))) (q (q (q (w 0x168c5e188b09873 0x30ec5e189689877 0x1e4c14281f917ba 0x6240c5815f059e) (w 0x3b4078813d1ace 0x192c0db85b907f2 0x10fc3f4879f140a 0x16ac4f88715036e)) (q (w 0xfe42dc87130dc6 0x2d6c2bf8bff17f6 0x2c2c1fc85b9036e 0xb3e2dc83f9036e) (w 0x365c24b835f0c79 0x26940ff89288b57 0x16ae2d586d48f27 0xb3c44187f3087d))) (q (q (w 0x1a7a167c1b707f2 0x1dba3cfc2b50552 0x21623a7c0710e9e 0x26e400b800d0026) (w 0x2f763ae84ba8edf 0x10fc22183e91759 0x2ffe0e185ec97f7 0x18aa61dc1d708b1)) (q (w 0x313e55283550d5e 0x19cc2008a8315e1 0x49c2b546738466 0x7fc19b4a838a92) (w 0x31be27084aa98a7 0x31d623a81590056 0x32260d681b9114d 0x202259ec1f11679)))))) (q (q (q (q (q (w 0x2c02648c5af0b52 0xda41b28b018476 0x2c044934c9586ee 0xac2554b0186d2) (w 0x1ad435e839e992f 0xc5408d835299cf 0x194432b870a99d7 0x195432887329a57)) (q (w 0x364e36389d89ac7 0x2bc26cfcd631389 0x8bc5ab4dad845e 0x36c60d6814c96af) (w 0x24cc6cf86410d8d 0xa941d587bc9b6b 0xccc307891b122e 0x1eac54c883b154a))) (q (q (w 0x27740ff82630f5a 0x34ac4a6822f062a 0xdd4224837b12ca 0x180c32382e108a2) (w 0x11464998d9f0c82 0xccc1fe82a50ff1 0x281454c83151b5a 0x20ec30787ab154a)) (q (w 0x190430181ff0f5a 0x27642288c5a8ff3 0x29dc30744519b6a 0x246e3fc8262922f) (w 0x1dba228c30b08a1 0x194c3a48a779a2a 0x195426684c90986 0x15dc6358c9e98b7)))) (q (q (q (w 0x194c62d89d91a57 0x195426684c90986 0x130c3298d2a98b7 0x130e32a84cd0992) (w 0x316c26186cf13b1 0x1b3a264c451139e 0x194c68a89b90e92 0x114622889cf0caa)) (q (w 0x11444ec84c90d91 0x132608d87d088a3 0x1bda266c11b0ac5 0x12145b147498db6) (w 0x168c45f4b6386d6 0x36dc30b48bf93ba 0x19441468c5b8c32 0x14f43ef4d2b8caa))) (q (q (w 0x36b602e824a8fbf 0x26e2261c4c313b1 0x18e468a826f107e 0x36d626186550ca6) (w 0x26e43a285370d35 0x36d41888dcb9a2a 0xa4c329828d0986 0x130e22886550ca2)) (q (w 0x195432886531b95 0x372e26186c89b6b 0x11441888db513b2 0x20026dac293051a) (w 0x20062d881c90236 0x37362d88d3b0ac5 0x27726e9c6c913b1 0x34546e94dd78766))))) (q (q (q (q (w 0x26e426186550ca6 0x2ff65fe8d2c8987 0x276431c826f107d 0x36d432a86531b96) (w 0xecc45f44c38986 0x9410348bf8762 0x81e24c816e804b 0x273c6b18d411389)) (q (w 0x18fc6cf4d638986 0x36d61668a849b3f 0x372e6b18c4513b1 0x26e46e9c1c90bd9) (w 0x150437e8a630b4e 0x44c52d89ab11be 0x2bcc3f881090236 0xb844a688bf087a))) (q (q (w 0x11444bd896507e6 0x22fe3a289b8887b 0x27845e18b7d0879 0x10f66b189d91b96) (w 0x298e6b18b7d13b1 0x4f45bd8dd70669 0x11444bd831506a6 0x376e5e189649baf)) (q (w 0x1fac5028a991bae 0x227c0e284410fd2 0x10f44bd82e1061a 0x25342288d6313b2) (w 0xfcc6ed443d94c6 0x372c4f0843d113f 0x11444bd8d6313b2 0x298e2a089aa887b)))) (q (q (q (w 0x1b043a289b91002 0x34ac36a833d0d9e 0x195432886570c32 0x372e228897b05c2) (w 0x1d144dc88010061 0xd3417083810d9e 0x2006499845112f6 0x190411781ff1235)) (q (w 0x1b546e588009237 0xc5c18c822a9003 0xccc63e82631b97 0x1fb432e8a990f5e) (w 0x7fc2218b1b0fd6 0x72436d83b30c82 0x34ac4dc89dd138a 0x264c32387450e7a))) (q (w 0x130c4e7897b05c2 0x1b3c4a684511266 0x1b54400896506e2 0x14d434d4263887a) (w 0x98c6b189d88987 0x4c7 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,19949194611137382822494212),(4,117658348609669),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,1491011),(18,10773132750418941878293),(20,7674638256168252850309),(24,1026920227353051177),(35,51177427936563469212387987540404125700),(39,13959757895),(44,113260906021007),(69,370271745889421828350556932640439307141124),(72,62871706577752443885592712),(73,1121523314164293729),(74,4686035980413936566304),(77,389300641935207681905832873525591345864708),(78,3481957),(79,3189150858733424164177580376726053472253952017),(80,1153060608197230779),(84,15503966423),(90,15436906723),(95,255035295425001063863829135382),(102,1148547662855405744),(106,84628054342292522089381894),(114,631425590996296345203831603372),(119,1823994134915096582),(123,8121024609),(124,968373436358566035),(134,9372080983420290474079),(139,1787965339640979460),(153,64684283618913795393675415),(154,117659959279767),(156,5192876282482411811793592086970527),(172,14094540948),(183,896315842521899142),(189,14429888645),(212,37781330209932960311009309),(217,1441187618040832017),(218,711654512695975969),(236,1121500773102297223),(242,140204712976574),(243,1148524020469325969),(244,140204444541154),(245,77078282130749907755303060),(246,6789194547778630516869),(259,968383333439651989),(260,28318010464902690997973752619012672195767316824068),(267,828761848849604741),(270,810742502202318980),(271,1026919682631073957),(272,1026915284316102788),(273,1026919682362613892),(274,1026919682631049348),(277,2150190453584585897409895756611588),(280,10920940922624901677063),(283,7261830578286269596025549368918022),(284,252559716987521837668862312452),(293,819750800968704134),(294,1035927981531660455),(295,1035923583082487942),(296,1035927981531652230),(299,127006881996969),(301,1720506457818873950),(305,15772033151),(307,257518126310462718574569111560),(319,10330573020586693525521),(322,1806001728584532012),(343,140753461969069),(344,623979815286658158755778363540),(353,86441664311034065799340054),(356,140754199961769),(359,4685909879624235917343),(364,8523413684433464918150),(365,549707643026093256057979797638),(376,32038895664264827462058000),(380,633896029395834120409508454545),(386,70730204196258027511496836),(399,262462330902642123870004674578),(406,15237582613718174720022),(423,122060220809423),(424,1396149423549374502),(428,633901773896631307477961785506),(453,886458763938104537795170590758),(454,9408839382824302059682),(456,126035017979635242799349786),(459,855786745887121574),(461,124258908332187),(462,1153061707239088283),(470,208915598368797),(482,38387896215219308235046944),(485,9335106447525834768546),(490,9445872513899807908013),(492,5192928278685214825575074892079261),(494,1135012671898681519),(495,1135012671898681500),(497,1135011022027219100),(498,1400652473018236948),(517,120897230824728158263427102),(519,8633945526239057166495),(535,5152281742740121736583994464714894),(542,15772033193),(552,15772164273),(555,77077654945955001257967776),(559,80273342496835),(560,13134550210372281212969),(563,7563957791726800871560),(564,887298196832829572),(565,896305396087570564),(566,950348591616016516),(567,124804368744580),(569,59488956659663841706005026728650768388),(580,38388006895683750492340256),(582,8634058124478226407589),(583,1468229558850871302),(592,1035945575865442438),(605,15053020595190753755202),(607,923326993851793540),(609,140753462198417),(610,932334193106534532),(612,15237433991633413005350),(613,986377388634980484),(614,12617996333166656798775),(615,119860593524899),(620,11363649242107861958661),(625,140753461944496),(629,1148554809681100897),(638,7261974179330826700152283356323872),(647,131401304367238),(657,9445746397715132317841),(659,1148556458747240655),(663,140754602811568),(665,16980582625),(671,1153060606787821713),(697,66527433597015),(703,19647332235247982129479712),(704,127008023117960),(725,1121527164602867895),(726,9445881514501657575622),(731,9445602264933595340945),(734,12617982822367774785567),(756,37783433354953239219077200),(762,13154000967),(763,1387141674270367773),(771,13960265861),(774,107599010100150317097787460),(793,77379886400858108795830432),(794,38388006895680449608409117),(815,37480722140567033904218156),(822,1135037413527748780),(825,4686022490505305563183),(826,114362967720069),(827,1648386740299874350),(836,1144045712428351662),(857,17114800353),(859,138003139313814),(872,140754199961781),(873,9335174003169579925672),(882,1126026365982359730),(889,1144052860663316666),(894,14899929238),(908,9482775003198496850098),(909,1157563659545469103),(910,1157563659545428159),(921,15839568098),(922,4612235510912603635741),(932,208915733127276),(935,19948751844240868136501252),(936,1396185707164516383),(937,1769950938648330244),(938,108202698242201285109932073),(939,1121500773102297238),(940,1751958533056086060),(941,1823994134176776196),(942,1842008532686258180),(943,7748447747163028619411),(944,1148548761762881695),(945,1148544912331382946),(946,11806208974137992675345),(947,3514653),(948,3547445),(949,9371909852130196578344),(950,1769972931565568044),(951,1008926177124515936),(953,3252489),(956,3318029),(957,3318031),(958,11474446839726003904543),(959,3481873),(960,3547409),(961,77077212224099429976891549),(964,3449113),(966,3514649),(967,3547417),(968,3219739),(969,8412679160296561352741),(970,3318043),(971,3416349),(973,8633945525140149616802),(974,3547421),(975,130855843766437),(976,3514655),(977,3547423),(980,8486529194685113376822),(984,3481897),(985,3547433),(986,32039854998555396720312336),(987,14499618272979467206722),(988,1783483730447679532),(989,14942340130748496445506),(990,1819512527466643500),(991,1842030525603495980),(994,15237560095721782919194),(996,137454121574547),(997,19647332212727234408218646),(1000,124825059259460919339827222),(1001,240188780625143531241661005846),(1003,3137847),(1006,3547447),(1007,15385134050510213890067),(1009,9408893441963420123298),(1011,11806488200064943783967),(1017,3547457),(1018,1540279456911376403),(1019,3252551),(1020,89767428043307229095829545),(1022,1144037465621381278),(1023,3318087),(1026,257522057164172478927826354196),(1027,3318105),(1028,14610298737421724516418),(1029,80273342496875),(1030,756685010740740136),(1031,127008492937426),(1034,1026900988382969956),(1036,63475173286816934754680979),(1038,3449175),(1039,12654934865557425012774),(1040,3514711),(1042,864771401797632064),(1043,1134987379439861884),(1044,1143994578694602878),(1045,963850593599782998),(1048,2892057),(1049,1157564758922084448),(1050,819735405523927094),(1053,3416421),(1054,3449189),(1055,16711950520),(1058,77378373727311667630825632),(1060,3449191),(1061,3481959),(1062,14094388902452215398462),(1064,1715907196182986784),(1066,1035908187637710950),(1068,1008886589873487968),(1069,36875853429412795251048468),(1070,810728206269186100),(1071,657604719426961424),(1072,869295344739147911),(1073,70730683699002957085638806),(1074,15369781453),(1075,38884340957047103400135936313234882695),(1076,1032535084037082625523725967380),(1078,7748434239113395355795),(1079,1134992872366907445),(1084,62870636653085369849487502),(1085,1441221704109490207),(1090,1148557009912447198),(1092,77078356106882335416688802),(1093,15369773192),(1095,1927609364018274324),(1096,115461875736723),(1098,68915560935102388437680265),(1101,2109625634075198725154377962881032),(1103,9187536987537044676671),(1108,3468280650073100247066),(1114,1117012568181407864),(1117,2941239),(1118,846777897163571333),(1119,141303956201568),(1123,63477777053699592164183603969190912032),(1130,711649014467035166),(1139,1711437685778292789),(1141,114861087508177387602190381),(1143,237503035449404),(1145,13208364209366676987945),(1147,11437373174605322534943),(1148,1724912745834758166),(1149,1035953266741813289),(1150,1116968032187777040),(1152,9150242661430939549736),(1154,169883070341180),(1156,118210788761747),(1158,11474771087354705494054),(1160,1585320401054654495),(1161,107598235332395619655786537),(1163,267426484283635801780595769380),(1165,38387195256937462955900969),(1171,631420148985217471730276384918),(1184,1144014365272825887),(1195,15369633990),(1196,100617462030469),(1207,810733703222796349),(1218,1148557009912176828),(1220,8412562077158187901096),(1222,1153061709319749822),(1223,15369691343),(1224,19647332235249081641205782),(1226,10330573015638689775621),(1228,1116972980930379896),(1229,11806353092076257116189),(1230,12617996333166656897043),(1232,77078245219249011094184093),(1268,11806208974138932199455),(1269,139104864895004),(1270,9335169459979681243189),(1271,855785096552554646),(1272,1720444885033271358),(1273,14093884498192558907423),(1274,9408893426020367302818),(1275,1720444882952806462),(1276,10367493556174091501590),(1277,28413003779752411122548744),(1278,436896997308620808),(1279,1540284404713701407),(1280,140202162667727),(1281,3383639),(1282,3383607),(1283,2547993),(1284,26598655675514100539113492),(1285,14093884498192760234015),(1286,3416445),(1287,1715924790650994720),(1288,229256563998780),(1289,37783433354953239219077152),(1290,309521885785522518650746675232),(1291,1121523314164293758),(1292,1144045712428294318),(1293,130857387319462),(1294,1616826354777866278),(1295,1153061708313116883),(1296,10367493556174091599894),(1297,13023973324872827199510),(1298,12655038443398636167190),(1299,12617996333166656643094),(1300,1396149973036736534),(1301,11437373172956055117855),(1302,3383679),(1303,14094073989),(1304,14094344325),(1305,1387141674136125469),(1306,1387154319325175837),(1307,13208364209916567396422),(1308,2892061),(1309,9150310206077084893214),(1310,118211594543263),(1311,1157494381789249600),(1312,274854729019115366590001463342),(1313,29319919509905216349929494),(1314,38387896273767753061171232),(1315,633902377769231813425566597279),(1316,17114833145),(1317,3449141),(1318,11437445232199360462895),(1319,9445881521097653362847),(1320,2548021),(1321,9408668240540568117398),(1322,139103590695108),(1323,16980418786),(1324,29319919509905216350240800),(1325,3514721),(1326,2892097),(1327,1396163716931960851),(1328,127008023134358),(1329,15772311638),(1330,945889557857576023181557948438),(1331,1153061709319864508),(1332,9408668240540769443990),(1333,122060220391559),(1334,1837529677708247086),(1335,14093884496543291547703),(1336,2810177),(1337,8412724170455587283040),(1338,66527232188457),(1339,616566079173800146065191190732),(1340,16711688361),(1341,9445602263833815359648),(1342,1860020734655873062),(1343,2287643992258964013076),(1344,1153060608666992819),(1345,122060220588179),(1346,262470492037476332793191841836),(1347,13154525320),(1348,846777897163399315),(1349,103366442524819),(1350,26598766378493792154206228),(1351,968383332164452484),(1352,7932901679850289528979),(1353,314474552489441279634869321759),(1354,14430011540),(1355,13758939272),(1356,3416373),(1357,1265544484197122068),(1358,14429634695),(1359,9408893424920318804130),(1360,3137857),(1361,1391648023012311072),(1362,3383655),(1363,2941285),(1364,1589840494832894014),(1365,1144031963700273247),(1366,1148524020133961878),(1367,1071980420332527792),(1368,869294245496037512),(1369,945889557857503962288917823510),(1370,101166009729078),(1371,869295894495019144),(1372,1400655222401368096),(1373,3121461),(1374,563017027187785757),(1375,3121509),(1376,169882936098876),(1377,4612235490570833002516),(1378,6491007449612255085943938483675168),(1379,124259512500402),(1380,208915733127228),(1381,1121499673590669476),(1382,38385793119740276106379296),(1383,77380661294709195140251807),(1384,2629929),(1385,5152286701149998147341654684778638),(1386,1157564207623454898),(1387,15369781412),(1388,13758922888),(1389,1679496),(1390,11806488200064138477599),(1391,1153061709319880926),(1392,38387896201690914952200230),(1393,1441220604597764125),(1394,7121267464103569645718),(1395,37783433305411993647677472),(1396,1387141674270367780),(1397,1441187618913361937),(1398,1121496924677243028),(1399,103367843486943064869191750),(1400,1396149973036736550),(1401,38385793119740276307787798),(1402,2231322579063310946033274303594518),(1403,5152311453301138413230828601655444),(1404,14093884496542821785631),(1405,217903744076384856869003640854),(1406,114362363814021),(1407,1720513054888411198),(1408,5172593862300327173842513933123734),(1409,106389051217802972182487055),(1410,139654890217658),(1411,37782916796574630708477984),(1412,12986944725439729631263),(1413,29319919509893120380076064),(1414,122060220211335),(1415,19647332235247982129446932),(1416,9445804942310728138925),(1417,1544788004810981408),(1418,77380550686334786272362700),(1419,833265998501306502),(1420,1148555905367113890),(1421,37783433354935644281241632),(1422,38388006895667805359087654),(1423,208915598377011),(1424,13134568226422339821604),(1425,5497566634812253667336),(1426,633896029395834128106291191965),(1427,1787965337157812228),(1428,1157562005512503348),(1429,77380550686334786272100524),(1430,67102393593621030745907350),(1431,10330573020586693541905),(1432,4686035998005652668447),(1433,130855843242033),(1434,1724931989905801248),(1435,130857722839121),(1436,170428463505427),(1437,846777897297813668),(1438,8634116660276118233255),(1439,127008694296791),(1440,62870636662092569238446216),(1441,8633927506343123763357),(1442,7084401004151520624668),(1443,386578382675346380550001040468561434411025),(1444,1157564758922084476),(1445,141303955308668),(1446,2531609),(1447,10957834409676634619940),(1448,828761849185280148),(1449,1265564827511291936),(1450,3579064711049474375688),(1451,11437445230550092947487),(1452,105563586043937),(1453,1720444882952634419),(1454,1337617469988323336),(1455,1585320401457315869),(1456,16711688375),(1457,6937076842015235608097232731701335),(1458,1148548761561579679),(1459,10330573028283878998023),(1460,2629913),(1461,1144019871287582878),(1462,9224227824150620070042),(1463,127008962560166),(1464,1153061709319880894),(1465,1720444884026638387),(1466,7748194942241065255946334895611948),(1467,1878069768117198868),(1468,141304224751742),(1469,2072825),(1470,16711590057),(1471,1855536379099545632),(1472,846844681869239050419101286422),(1473,125909249327237),(1474,1607853794636169276),(1475,26598766378493792154206216),(1476,16711606453),(1477,4686035980413802307616),(1478,9408965508355497320607),(1479,10330573027183763193861),(1480,122060220588167),(1481,1013428127752904902),(1482,10330573045877675646984),(1483,7674624745369370738828),(1484,314470321470415540720478142508),(1485,118210789040275),(1486,9150553435095270719608),(1487,136354073288824),(1488,8633945525139679756445),(1489,7932969247590541836447),(1490,896317493198864519),(1491,519972560299795235629690440237428496515116),(1492,7261949420530040947505290333700118),(1493,1071983720276615343),(1494,14905446628855839596585),(1495,963857187447693335),(1496,633896029395852146902847193247),(1497,342311506240749574),(1498,1153045214564835488),(1499,19949194611138482535448580),(1500,633896029395852146902847185041),(1501,76473192036147686804832416),(1502,8523251547150365376687),(1503,26598655675505854201905160),(1504,9408708773487305965734),(1505,16711606441),(1506,127008760733831),(1507,311992928795602618697247981598),(1508,421967749342159459622661963987299036446724),(1509,140753462108336),(1510,2576128490155799620174094440783916),(1511,8523224525002509566087),(1512,9445602261634590810272),(1513,7674638256169192398983),(1514,869298094457921700),(1515,8449437547608159715461),(1516,828762948898250902),(1517,963862685744308264),(1518,262470492037476332790507159556),(1519,8781650092015765151889),(1520,9408893446911222489250),(1521,1720444885033402462),(1522,17614096561584327188230061121174118446),(1523,139104932520105),(1524,9335106449725394895010),(1525,1153061708312854707),(1526,130857387729094),(1527,1720444885033402430),(1528,127008693616775),(1529,14093884498192089227295),(1530,9445881505702812680354),(1531,13288669317),(1532,633902377769191254640641196191),(1533,1000352269719158943043713048608),(1534,846844681869239050419571187734),(1535,12986944728738331893789),(1536,15503843494),(1537,108202698242202934377373737),(1538,114362498031749),(1539,17114521807),(1540,936862535100989575),(1541,106115154485405),(1542,9150589481488032718968),(1543,9335169512214403211384),(1544,1932097572764844064),(1545,981897982156210240),(1546,1144034165945630846),(1547,7674638256169058181253),(1548,9408708775685859311775),(1549,7637744768020833730696),(1550,7637744768020833747084),(1551,869299193969549462),(1552,76774722469722402436710526),(1553,1396149973036711967),(1554,76775054691294902970728598),(1555,25502392427),(1556,118211594150023),(1557,3579091737045285126152),(1558,208915598417979),(1559,963860487056687190),(1560,9150553421901131186296),(1561,1720444884831576111),(1562,15369273492),(1563,968389381894627487),(1564,117660965437526),(1565,77378373754336014173970577),(1566,869298094457921684),(1567,140204713033950),(1568,9445881522747390484639),(1569,122060220588191),(1570,2089209),(1571,1603340298196131876),(1572,9298127387684947132540),(1573,1396146124343336982),(1574,15385134053259932745778),(1575,1022632168259496368033604354070),(1576,114859759342582637286236192),(1577,11363649242107862130708),(1578,13208337187768711176199),(1579,1139516820879220884),(1580,178126320082948),(1581,8707894651362471149736),(1582,1153061707843240112),(1583,13134568226422474448964),(1584,16711688373),(1585,76473192036149884418777233),(1586,210015244607582),(1587,26598766387507588478713876),(1588,1153061707843354814),(1589,130857387704535),(1590,108864805675144),(1591,112713231007880),(1592,89464347758918367367462917),(1593,11806488233050628382752),(1594,115462479855749),(1595,108312969494662),(1596,11806479192865621934111),(1597,1148555359436914878),(1598,10920940921525859852293),(1599,257518126310462717475057467400),(1600,140203236311206),(1601,945892580172075521807861014560),(1602,7932955736241568268447),(1603,7261894951168312449307894763348000),(1604,86871887847441),(1605,1396146124410372127),(1606,9298167939327006572692),(1607,1153061709319471277),(1608,119687567288493311217205314),(1609,7637744768021773295756),(1610,616564868735153834017265303702),(1611,936857587298771077),(1612,66527232196649),(1613,127008761110703),(1614,140204712566957),(1615,981902380337037398),(1616,77378373745326066475860127),(1617,614081130122138649675026276472),(1618,8523188488507969568903),(1619,257511175503540295367743766536),(1620,4686035980413936336925),(1621,1148548762098712766),(1622,74961592138865116760277112),(1623,122060220809351),(1624,1860056473280430142),(1625,118211594346631),(1626,1148554258850832504),(1627,38387453479834795660148768),(1628,9150553435095270621214),(1629,1860056473481756734),(1630,74961333834901890245099640),(1631,114362498031751),(1632,13288743047),(1633,1445708813008830496),(1634,1153061709118038175),(1635,8228216242957416915008),(1636,13208332683068297371689),(1637,1932061833804546056),(1638,70728949664524332602507421),(1639,12986944725439058542609),(1640,1053948428160475298),(1641,103366442524835),(1642,29319919509901364703690760),(1643,15348127970173154623520),(1644,11437445226701466550279),(1645,963884133066260566),(1646,9445602263833815285905),(1647,1945608371244236832),(1648,4686035980413466574877),(1649,4624854909797813294788254985568404),(1650,37781330218940159565733910),(1651,1022421581635739802),(1652,1765480330611507246),(1653,1396163717401862197),(1654,140202431144134),(1655,1148554810150936802),(1656,14020088513050138124341),(1657,579423948211471653439678988439),(1658,108313439436965),(1659,1153045213557817503),(1660,140204444491960),(1661,1035950524204638342),(1662,208919893876858),(1663,1153047412648550576),(1664,125909249106053),(1665,12618126940854452674582),(1666,210565000568892),(1667,4686035996356855111709),(1668,139104932602040),(1669,17114800312),(1670,37178048044886896098410518),(1671,309514329740854973939654590486),(1672,62870636653085369849487496),(1673,125909249466541),(1674,1121527164602957921),(1675,129757876101316),(1676,14430027926),(1677,815243901531111464),(1678,127008023118020),(1679,569509848836932696514374058118),(1680,140753327890608),(1681,118210789040263),(1682,3579078226250094084118),(1683,14020966716623856967712),(1684,140752589668512),(1685,129207985668264),(1686,12617969311018801217591),(1687,1126026915805282482),(1688,314474552489265612859512143894),(1689,1585320401054597149),(1690,7268863942938726662278),(1691,10330573027183696257046),(1692,10330613578824077721620),(1693,103670074941846170930438166),(1694,1153061707239112879),(1695,991319),(1696,8121016421),(1697,991329),(1698,8120967255),(1699,130857387704527),(1700,140203236540623),(1701,1153061709118496990),(1702,1153061707440578750),(1703,1400686560898859058),(1704,11437553318590417379350),(1705,15369650324),(1706,8449559153044570308740),(1707,122060489285782),(1708,8120999977),(1709,127008023019656),(1710,1153061706232479903),(1711,15504023716),(1712,8121016361),(1713,15772033145),(1714,118211594543254),(1715,1396149973036736543),(1716,1148557009912316094),(1717,139104932569272),(1718,19647332235249081641074710),(1719,11806208975237504303121),(1720,127008023093384),(1721,14093884498192558989367),(1722,1396185707164639263),(1723,2040033),(1724,14899929223),(1725,232751467765222564116929134614),(1726,2040001),(1727,129757741736132),(1728,8634116682269236576424),(1729,139103590695076),(1730,8634116683918504018088),(1731,968389381894496391),(1732,16710893635),(1733,1387141674270367764),(1734,118211392823431),(1735,127006747459719),(1736,1441187619047702557),(1737,16644923496),(1738,1441187618913443871),(1739,15503909014),(1740,15369142419),(1741,9445804952206936891567),(1742,1153061706366836926),(1743,129200737296487),(1744,15101100168),(1745,11806208975238309609501),(1746,9371954918370355814558),(1747,15237433991633413226566),(1748,9408663734191356371094),(1749,11806479192865823432736),(1750,819750800968704151),(1751,631420148874509976893289373841),(1752,10330573015088464273416),(1753,1076486769141743812),(1754,2251609936497372893390938420232236),(1755,887308094182588581),(1756,99516138307731),(1757,633902378470239620021729198242),(1758,15237433991633413062711),(1759,6789194545579406041221),(1760,1711437685778194461),(1761,1711436586065240109),(1762,1878069767647412269),(1763,1468229559052197894),(1764,309521885637935051962109394973),(1765,2150190453584401461496005454520324),(1766,314466089676631053209595994134),(1767,7932928714643804045471),(1768,130857723240624),(1769,1585320401457315905),(1770,66527366414377),(1772,15369691284),(1775,14093884498193632993367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728058,get4 s2728058 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728058 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191e24581211751 0x358c4ec87310985 0x10f4188826313c2 0x19441498653051a) (w 0x724220426388a2 0x9340308d22851b 0x1846c3424d849e 0x195432886188527)) (q (w 0x10f655c8cea8623 0x98c32886530d39 0x1c52261c74708a3 0xfcc69d8a2711f2) (w 0x1ebe2d885750236 0x2b82400c73d08a1 0x34ec6e68a270c4e 0xfcc3d785750b62))) (q (q (w 0x24cc01889938236 0x25ec1b8837d12ca 0x277436d86d50986 0x194c68a89cf1002) (w 0x2ae662289e10caa 0x1b6c2ba85b115cd 0xecc62289e10392 0x27743048ab9129a)) (q (w 0x2b86261897b1002 0x17ba5d4cb8b12c9 0x169c19987cf14b6 0x4b449986fd03fe) (w 0x1b041898ba906ee 0x237c57089ab0a82 0x2ae44a683b3059e 0x277436a86570c12)))) (q (q (q (w 0x278432a897b0392 0x3114400869f0a26 0x194432982630986 0x1b044c98a6291bf) (w 0x195c1b8833d12ca 0x1b6c36a84c312f6 0x34544e7880113ba 0x195462289e10ca6)) (q (w 0x195e46f89c50622 0x259444f83150afd 0x253469583b306ee 0x271418881f70cae) (w 0x130c4bd81c911be 0x278436a880113ba 0xc4622888bf188a 0x23e2228ccc30885))) (q (q (w 0x195e51284c3944e 0x20061f9811b1ae6 0x226a44fc1ff0665 0xe8419a489b87e6) (w 0x13362d884cc917f 0x1c3a46fc3170665 0x2eb22dac5b50ce2 0xba413448f98eb6)) (q (w 0x48c436493383f6 0x2c9a436c5450652 0x1d724a6c7b9045a 0x1ee24b2c10f0232) (w 0x36aa3b9c0710ee6 0x1045c0497b8392 0x1ef24e2c11b0086 0x364a4eec3f707da))))) (q (q (q (q (w 0x128c30f49e18622 0x2ae6113835694c7 0x98c32886531ba1 0x1a9c31542639372) (w 0x47c51388f68ca3 0x48459346a78b66 0x191e11a86468243 0x18ae16382cd0c55)) (q (w 0x6ce0d985151509 0x35ba40cc3291031 0x16c0cc49b98396 0x27646a2826280b7) (w 0x273c63589ab0622 0xc444ec89e11b3e 0x1be2131c6530caa 0x13413243118cba))) (q (q (w 0x10263f084088ca7 0xcea32ac6df0df1 0x2fd24d5c1ff0762 0xcea3c1c78307a6) (w 0xc424e7c3af0406 0x14c42544311876e 0x278633086a493b3 0x18ea32ac3a70ca9)) (q (w 0x7c414b4ae18492 0xd941b3840d0826 0x7c6384b8184c6 0x19243a489da9753) (w 0xc540fc82088e93 0x29c031420983fe 0x1b8c1c4871280c7 0x31c6330861e98d7)))) (q (q (q (w 0x1ee246fc3ab11bd 0x11621f5c3eb07ea 0xb2c05243f587ae 0xb2e0218652814b) (w 0x1584024803f04c9 0x1d0c4b942cb8596 0x7c41b146538e82 0xeec19d4cc383e6)) (q (w 0x19e439141f983f2 0x358e33c86389a57 0x27d2247c22f091d 0x98c14b49f584c6) (w 0x219e1318866852f 0x218a207c263081d 0x98c592486384c6 0x2cae1318b2a964b))) (q (q (w 0x1e6a5a1c2631685 0x98c5d0479b84c6 0x2c561318b149743 0x291a5d8c2631761) (w 0x98c3194a4784c6 0x2a7e1318a9e8c67 0x4e25dcc2631771 0x98c5f4413984c6)) (q (w 0xf2e13183ca97d3 0x2bda5fcc26317f1 0x98c4934af784c6 0x36131800c924f) (w 0x5a009c2630025 0x98c631401784c6 0xd66131835898c7 0xf623f1c2630fc5)))))) (q (q (q (q (q (w 0x98c66643d984c6 0x33461318cd0999b 0x115a679c26319e5 0x98c444445784c6) (w 0x2f861318be09113 0xc125ddc2631775 0x98c17c430584c6 0x36061318d8085f3)) (q (w 0x36126c3c2631b75 0x98c6d74d8584c6 0x1236131848c9b27 0x3252072c26301c9) (w 0x98c59e4c9584c6 0x98e1318b00967b 0x2172152c2a51799 0xfbc3de4b01801a))) (q (q (w 0x3400b88349b3f 0x5c00988549b57 0x19bc3514daf801a 0x5c0098b009b77) (w 0x374633286189603 0x5c4064dd7841e 0xc2c4224ddb801a 0x2fe2422ca7b17d2)) (q (w 0x29ee3738c9d198a 0xa5a64ec6030c1d 0x6340994cc58856 0xa5c193839f06c6) (w 0x315411b413384c6 0x8de0468038831b 0xcca131c3b30e01 0xebc3de4c558d56)))) (q (q (q (w 0xee44564ddd8746 0x315662a86fa9bc3 0xd1a53dc72d14f5 0x5326f1c1f303de) (w 0xc0c14b4de580ce 0x45469b4de785ee 0x109420f82969a6f 0xbcc17f8132884b)) (q (w 0x1152099c41708aa 0x80c1994de997d2 0x4c6ed4deb875e 0x36ae0098daa9bb7) (w 0x2f2a6f6c40d052d 0x37b26f7c30b1b66 0x4a442c4ded8826 0xa8c1994df18246))) (q (q (w 0x4a409189988547 0x2d445c08af69be7 0x19f431c4df58642 0xa5c58c89a09bef) (w 0x207e40f8d2c9343 0x1a82696c11b0291 0x175c45a4df98d06 0x37f603082509bf7)) (q (w 0x1f4a6ffc7d506a5 0x6c45214e01890e 0x17c02d4e038b66 0x17e5678bf880b7) (w 0x2b3e33184770c3d 0x2fe62e285cd1169 0x2caa6fdc5df1bf5 0x38165d083d30d02))))) (q (q (q (q (w 0x2cf614b8b3d1bed 0x12bc25984ff0941 0x3826337863c9c0f 0x2bd62df848715e9) (w 0x382e10a847f0c3d 0x110a64ac4251929 0x52252ec5f314ba 0x2e942354e0d969a)) (q (w 0xd541638bc6974b 0x108c5964bc799d6 0xfae59383ea965b 0x522707c5290d49) (w 0x7c413d4e11835e 0x121c5ee4e1383de 0x12147044e158916 0x367e1f48d9e9c13))) (q (q (w 0x10ae343842b16e1 0xc9c343cdf7052d 0x2dc6212836b0d7a 0x169c2d88c4113c9) (w 0x38662d988e11c2f 0xc2c3348ded08a9 0x1b9c0994e1b86e6 0x522099c373108a)) (q (w 0x4547084e1d8f0a 0x96e12d8d149c23 0x82270fcaa508e5 0x1ecc70f420983fa) (w 0x7fc30788431072 0x263270fc3150c06 0x263637387230a16 0x9fa597c1c7165d)))) (q (q (q (w 0x14d46dd4e21838e 0x82419b4dbb861e 0x388e33489f48413 0x2512712c1d51195) (w 0x19ec3514e27907e 0x22d45cf8cd11c53 0xf5448a86e90dd6 0x185c30c84771b6e)) (q (w 0x1a721eac6050cc2 0x2f8433c81e51c46 0x11fc10d861a8dd3 0x24ac32289b28dd7) (w 0x5d40438b469b6f 0x278629889e0968f 0x3342711cb4d0675 0x147471440a18142))) (q (q (w 0x19e433d8c149c53 0x19a4155869c9c57 0x38b617e8b408d3b 0x32726a3c67b1a8d) (w 0x1a0c34d4c9d8c82 0x38be5508b5a8d07 0x2b361f98acd087e 0x22e2718cdfb1881)) (q (w 0x89c7044e338376 0x33162118cc49c13 0x96a71ac48513f5 0x218a12dc6b50db2) (w 0x14542f84863884a 0x1eb440d82ca9c6f 0x1a6034814c8597 0x2c3a71ccdbd0f09))))))) (q (q (q (q (q (q (w 0x19044894e2f9c5e 0x27863a089e09227 0x244232fc2a10cbd 0x14ec2de49118aea) (w 0x13362ba84cc8b7b 0x21124d0cb431341 0x1ce4374484586e6 0x38562318e149c77)) (q (w 0x2bda70dc7431c35 0x10743c14af79bc6 0x387e3208e1e8f07 0x380a099c72f0265) (w 0x7fc239472f8aea 0x380e39c8e0488e7 0x27a5bacc6516e9 0x1ce43c1409f834e))) (q (q (w 0x1cbe08a872e8f07 0xd62701c3d71c05 0x84c6c143598846 0x2a943d884728847) (w 0x381645d862c9b07 0x1b9c215835903c9 0x13a453343598e5a 0x177c3428bde8857)) (q (w 0x38f60dd814894cf 0x2bea717ce2f087d 0x1abe08d881f0d5e 0x53240fc60313a1) (w 0x28145018789138a 0x236a71fc7e90fda 0x24ba720c8cb0c8a 0x23ee47d892d0c7e)))) (q (q (q (w 0x24b649586431369 0x2a7c334869d0e15 0x1b9c39681e50cf2 0x251c31f89488d3b) (w 0x29ce53989b49c87 0x19bc1b583e70e29 0x42431d863d0d7a 0x28b4577855f090a)) (q (w 0x20a2722c5b11406 0x18fc4854e478252 0x358c48e4907920e 0x11ba485c1f103ea) (w 0x358e0098017001a 0x2794724cb4b0d9d 0x39365bd88c09c97 0x17c2727cb7b1375))) (q (q (w 0x277452d87ff1b8e 0x38bc19d82990f9e 0x23841d881ff10c6 0xe1c4a78935138e) (w 0x1ffe21a862113ae 0x24d41d8825f0885 0x1e3c0a78b7b129e 0x97e0e488230fe6)) (q (w 0x45408c8b7b0ffd 0x97c2af8aef0212 0x16c40e485a31c9a 0x218e60887ce84bf) (w 0x24d44e381ff066e 0x1ac45bd8e51929e 0x392c0e485b104be 0x393a12fc6f50d3a))))) (q (q (q (q (w 0x97e12f8e538b32 0x288272acb7b1229 0x1ffa72bce11022a 0xb2c2af8aef0212) (w 0xcec3e38a991406 0x271c1d881ff0597 0x3934367894f126a 0x72412f8e570b46)) (q (w 0x395434e8e4b0b62 0x1b3c72847ff8dea 0x7242d887ff0d62 0x1bd472a869d1c96) (w 0xec416547ff9ca6 0x97c72b85a31c9a 0x253c4e3893503fe 0x393c2d881c90e7a))) (q (q (w 0x1a7472587ff0e82 0x394212fc6f51caa 0x7242d8825f0d62 0x1ffc39e87411c9e) (w 0x1bd472a869d1c96 0xb2e41b85ec84bf 0x10d412f86d312cd 0x1a76510814884bf)) (q (w 0xc640878e0d066d 0x14f4087869c8e83 0x1ffe4fc81488d3b 0x273c19d8205008d) (w 0x21a654c886893f3 0x26ea510c9dd087d 0x15d47294e4d8b32 0x181452b425f84be)))) (q (q (q (w 0x2dcc19b425f84be 0x20dc4168769145a 0x4a403a806294af 0x522031c2490936) (w 0x36ec4504b739062 0x33542f8806f14ae 0x19f43514a5783fe 0x36ee631830f17d2)) (q (w 0x2382728c78f0595 0x52445081151b76 0x295c2898e511c42 0x15d448a86e913ca) (w 0xc3c1fa46e99c32 0x238445088c1082a 0x68c0d881c7037a 0x253c1ea89c70dd2))) (q (q (w 0x97c4be8743126a 0x2dec7268b7b12ce 0xf562d188aa84bf 0x10a41fac6850e51) (w 0x26046d189528dd3 0xd9a394c3e70852 0xdaa455c1f303e2 0x13ec6da4a578626)) (q (w 0x173c056819e9b47 0x97e69f825e9b6b 0xcd452bc3e714ad 0x230470c83b11616) (w 0x2c2e12182c912fa 0x27b419a8a57087d 0x90c3f98bc312fa 0x238437489e493db)))))) (q (q (q (q (q (w 0x169c2d88bc3116a 0x1c0c4f688370bda 0x15d408481151616 0x168c5ac859f0b26) (w 0x27b61648e188dd3 0xfd64f2872907e9 0x2de446088b511c2 0x169c2d889ed0e06)) (q (w 0x1fc441b85ed1222 0x1ba40a4878d0f1e 0x168c2c9859f16b2 0xa1420546e98aea) (w 0x102e374825e850b 0x1ba62c9859f1169 0x25f2169c2d3052d 0x15d44f682c91ba6))) (q (q (w 0x169c2d883f48e53 0x1c0c37485ed1182 0x72470888e10b46 0x1fac3948bc312fa) (w 0x1f3c54c878d14b6 0xfd612f85750816 0x97c1fa8be71375 0xfd45f3894e87eb)) (q (w 0x19bc53243f584be 0x20b431e8a03145a 0x16c43e985f1090a 0xfd45bd89668817) (w 0x156e2ad814487eb 0xb221fac59907e9 0x31dc13c42c98e7e 0xc2c6df8553005e)))) (q (q (q (w 0xd8c0918df30d7e 0xdcc430841515ca 0x386c35247038486 0x279420585130616) (w 0x245412185550266 0x1fc55b41338592 0x211409983d703be 0x26ec48a824306e6)) (q (w 0x6c43a182c90e06 0x15d438188e1022a 0x4ce2cc82c91376 0x259c164c37f1a11) (w 0x4ce12f83f50266 0x2e0a12fcd451289 0x4ca1ebc605042a 0x286c5b141339a7e))) (q (q (w 0x1c3c1f3866f0c7a 0x16c472286a913ee 0x1ef21faca2d1406 0xa32205c3a5076a) (w 0x1704681428d85ce 0xc5c19a470395f2 0x211629e82388e53 0x1f44430ce0914c9)) (q (w 0x3ec42e49ed899a 0x295e299897c93ef 0x38f4572c5a31171 0x2112585c11b1a72) (w 0x36f43e8855f0802 0x46c1a680191406 0x1dbc45f8984908b 0x1cac6b4898d0bae))))) (q (q (q (q (w 0x2c2a45fc8d9137e 0x27924c2c1330b32 0x354467583e703ca 0x26140f2c785140a) (w 0x2c2e0998d3f0236 0x35445b1c6f51c95 0x169c2f64b838236 0x22fc0e48b831ad2)) (q (w 0x23dc1f385991616 0x281441b8ceb1aa2 0x1e1c3c2878f1532 0xc5469f811b130a) (w 0x28b44f648bf8266 0x26162d8811b1406 0x1e140a485a316b1 0x25cc3678a3f130a))) (q (q (w 0x1bd445f897d14ae 0x22fe0998d3f0236 0x27b63ee88830e25 0x46c0a481bd13d5) (w 0x1e1252bc5991376 0x16644dd8a57130a 0x5245038cea94af 0x26ec4c681bd07ce)) (q (w 0x168c46085990dd2 0xb2452b8a3f13ca 0x46c37a88bf086a 0x393245fc1331a7e) (w 0x22fe69f88bf0aea 0x22fa503cd3f1c99 0x29244a948bf96f6 0x15d469c8785130a)))) (q (q (q (w 0xb24299893d128a 0x4cc08d88bf129e 0x79469c42c99a7e 0x25f42cc89bb0aea) (w 0xd341c086d50236 0x7961648d3f0266 0xff42af853d0411 0x8b41a680190b62)) (q (w 0x1ba2104c31506aa 0x28fc4f2822d931a 0x280c67583e70412 0x1e1c3c28a99140a) (w 0x275c21a811b0dea 0x1d0c17c42098aea 0x6c445088c111c2 0x8240a48b2f037a))) (q (q (w 0xe0c2cc89bb0aea 0x46c1a68915126a 0x79409982c91a7e 0xbe639f86ce8413) (w 0x1b4a0f2c1e50412 0x79469f894f069a 0x253c17c81330592 0x11a2099cd3f03ca)) (q (w 0x12042678013002e 0x1b244f541e58906 0x281c2ba813301e2 0x4cc69f894e8267) (w 0x1a608c80688413 0x1f44422804d0ac5 0x2dfa026ca030236 0x2dec10442c98b62)))))))) (q (q (q (q (q (q (q (w 0x118c2328aee8413 0x34ec3eb8ab285f3 0x118e2d883f31aa2 0x110c21f83ed1759) (w 0x4ce5bd813288cb 0x2bc2240c5df1109 0x4a241c4010452 0x29b226fc4df0a06)) (q (w 0xca41b545038f7e 0x11ec6bf8d528a67 0x3d426c46d38cc2 0x1cfe11787d081eb) (w 0x21160a48b4d1b15 0x3c4442ca9b0291 0x22fe18a811b037a 0x2a645018a270669))) (q (q (w 0x281e0a487870f0a 0x47c39f4a3f81e2 0x29266008c148e7f 0xd0a52bc11b165d) (w 0x1a9a536c3790416 0x10ca353ca051406 0x1b02219c2870516 0x7cc0fa84cf0a86)) (q (w 0x19a415586a095e3 0x35c4544b0b8a02 0x19fc24040d7863a 0x1da45d48c528903) (w 0x387c64e88430f66 0x8bc18a864103fe 0x2e0e3588aee9153 0x34263c28a03144d)))) (q (q (q (w 0x3c40de8e0d18a5 0xafe15f82f09ad3 0x38726bfce23029d 0x2a6c69c4dbb8fa2) (w 0x2a6e18a83b101e2 0x2bec1aa86ad1c09 0x1a82357c6af0d62 0x33446fc4afb8a16)) (q (w 0x2b7a1e3c3c717d2 0x2b7e33f8d871616 0x2742585c5c51a95 0x357269cca0516ae) (w 0x14742584d87883a 0x381608d88449b7f 0x38262c9859f0edd 0x1aba706c9070d95))) (q (q (w 0x386611786af8236 0x33aa70dc0db020d 0x133c23643e587ca 0xfc471c8e109c3b) (w 0x280c2428bfc9c3f 0x89c3c2863d140a 0x388e08d8bbf029a 0x1102205c40b17f5)) (q (w 0x102c1f78bfb85c6 0x38e632c8c9c8817 0x47c51284c31565 0x36dc36344c38806) (w 0x2ace6db86c4944b 0x20b4722c1b71611 0xfdc5fd46a78d4e 0x392e23a876e97f7))))) (q (q (q (q (w 0xdaa17ec2fd052d 0xf9c1f9895d1be2 0x395e0de8d2c9ca7 0x2592669ccd311d9) (w 0x1b44ca4e5980da 0x2e3e0368b8e932b 0x110a5d9cbb318a5 0x48272dc3b505d2)) (q (w 0x104593411d823a 0x3cc076875c8243 0x397e23d84ac9cbb 0x158a091c1231c8d) (w 0x188e50187d10c46 0x391e0f781f515ad 0x3542712ce251245 0x15c2544e618236))) (q (q (w 0x4a41b54e638966 0x130e2e084c29ccb 0x1b1a696c5771a59 0x47466c4e6794e6) (w 0xfa46cf87b90eb6 0x1474294800c823b 0x39a6079875a99b3 0x39ae08c848b0ac5)) (q (w 0x12ca4cec53d1339 0x10345b64e6d84ea 0x2db61248e64881b 0x399639e874312f9) (w 0x39be17787590f81 0x46c4c98d3b1a05 0x37aa4c9c5b10aea 0xbae18a82eb1546)))) (q (q (q (w 0x2a8e37183fd0e25 0xa5a681c5c90ad1 0x1bbc64d86371622 0x2f8439186b50dda) (w 0x34ee20b87390cf2 0x2a2738c4970c75 0x31144eb4e738b92 0x21cc6784e758af2)) (q (w 0x19240ff8c47013a 0x39d44ef4e778c9e 0x33ce23e8cf29ceb 0x340c5c884911016) (w 0x172454185410dfa 0x26a44878e75136e 0x202a681c9df12c6 0x39d6009800d002e))) (q (q (w 0x340c62286c913ad 0x15042b44d0393be 0x252c67889789cf3 0x39f655087109cf7) (w 0x39fe4d484911cf1 0x202c2a0890f19e5 0x150437e8e79195e 0x39fc4b189a91506)) (q (w 0x33ce2cf8e74921f 0x2f8c43e8a0d0e91 0x170c3258cf313b6 0x340c48785a70b8e) (w 0x4bc40547499352 0x350c4eb490f824e 0x26da679c9b71712 0x25e273ac7491a86)))))) (q (q (q (q (q (w 0x311a73fc1c916c2 0x19040ff8a37154e 0x1ec5434aa78c96 0x276c58d82ed113a) (w 0x270c23f86cf0e7a 0xdd44988979154e 0x193c32486d506ee 0x125c4e684851cfe)) (q (w 0x25e412c8cb688ff 0xddc1ba83e71262 0x18a4113836706d6 0x319443f88490c5e) (w 0x202c1948a830b4e 0x12644e6847f121e 0x19343258485092e 0x283437b42599cfe))) (q (q (w 0x15a42d38c6510fa 0x150412c864f0c92 0x154c2808c9686eb 0x167c23e8593001a) (w 0x150465985691016 0x9645cd837513b6 0x33cc4a58e7513ae 0x26a46818749136e)) (q (w 0xefc573425992c6 0x128223fc1bd06eb 0x131c2c184cb1506 0x12cc2d280570056) (w 0x1aec3498d530952 0x2b5c567861f03ea 0x1692314c47b1abe 0x1aec2a186170cc6)))) (q (q (q (w 0x1e7a326c47b1aa6 0xa1c25e85290d12 0x14d40f182da8e93 0x131c2c186890f3e) (w 0xdac5b587490b4a 0xa1c3328d17049e 0x3c19480db01ba 0x18a40198107043a)) (q (w 0x11ec39886d50702 0x34bc25042db8c9a 0x131c2c185870dfa 0x151406d80df0b4a) (w 0x12cc03e805708d6 0x11ec34986630952 0x18a672387450c9a 0x5c25085830ad5))) (q (q (w 0x12bc25984ff0a52 0x41c13a800f01b6 0x187c35d82130daa 0x18a47058d170c2e) (w 0x18a63a2864d08f6 0x187c36a833f05b5 0x1d14326847b0e8e 0x8a44a642db8c52)) (q (w 0x19363a289bc8c53 0xd5244ec4dd0111 0x184125490f822e 0x33424a6c6390c6e) (w 0x2f445d881390786 0x7cc0fa86c08273 0x23944f4896a8787 0x6bc44349c39302))))) (q (q (q (q (w 0x6b44494887838a 0x23fa443c88711a2 0x141c35049cd9a7e 0xd3e2e3834e93d3) (w 0x2e44541860708d9 0x171c28d8491069e 0x2a0e0378db08a37 0x24a44d686451349)) (q (w 0x148e2e38522954f 0x18da5b5c47b0c3d 0x11a25c8c685093a 0x17da5e8c12f024e) (w 0x7c0a445f7877e 0x122c3574c47829a 0x2f42f846af846a 0x36f43c2882d029a))) (q (q (w 0x53264bc5750236 0x2ce41ab8c470242 0x333c41b87dd0f1e 0x1efc64b85af0976) (w 0xedc1d382e70f72 0x15d4692843f0882 0x1045ee41218236 0x16bc623814d199e)) (q (w 0x1e2452d8b3906ae 0x1fb43f88a051b7a 0x15d469281210fd2 0x30b43dc41218236) (w 0xc2406842e79a4e 0x367c4c847bf8a6a 0x2f760ed80ce9323 0x39a64bc6bf02b1)))) (q (q (q (w 0x32de2a48329024e 0xb3a658ccb10fd1 0xecc1674cf38762 0x36c60e287649a07) (w 0x24a21f2c31507c9 0x7d431d4e0b8062 0x23fc24b8e7583e2 0x17642e98b009cff)) (q (w 0x3a0e69f89429d03 0x2bc2709c30b1c25 0x198430e4af18dda 0x2a120fac1f503de) (w 0x2aec6e0461d89f2 0x23b41e88cd29d0b 0x20d464288c89d0f 0x7cc00a83f307f2))) (q (q (w 0xf9c0f880110016 0x131c2608af09193 0x20ec59084d895e3 0x1f32590c2051532) (w 0x321618a87c71b06 0x334c1a3810307c1 0xa540f781f30512 0x71413f428991da)) (q (w 0x165c2c784ce84ff 0xc541d98d6c99a7 0x3a2635485609b07 0xe4c143841b07c1) (w 0x3a2e0898b2e87c3 0xdb4556805d1781 0x3b43a94bc18642 0x180c3158c869d1b))))))) (q (q (q (q (q (q (w 0x1fac5068700990f 0x283458f889e9d1f 0x72c3b24b1f9532 0x2a645068c548397) (w 0x3b40ff87408ecb 0x24740918c9498ab 0x27945be8952992b 0x2d765ae82689d23)) (q (w 0x311c002875b0815 0x1fa43c280d716ce 0x15d42d98dbd1c3e 0x35e089899f13be) (w 0x35c4d88dd90061 0x260419f89391282 0x254c1b8896b06f6 0x176c6bc882881af))) (q (q (w 0x161c64681e501f2 0x185436786c115aa 0xc42a0821b0aa6 0x102e2f389391362) (w 0x4c05784950a21 0x169c349868b0cc6 0x150c52186171052 0x154c29c86bb0a8a)) (q (w 0x86c08d857519ea 0x12c230ac40b0432 0x14743cf4ad580ca 0x2f92246c48d1c56) (w 0x17b42f9865b0b5e 0x283441b8613185a 0x1e1c3c782e31076 0x46c692814d170e)))) (q (q (q (w 0x18c42584be58aea 0x1bc45285350f3e 0x23141dc8be500ca 0x180405a848d0b2a) (w 0x8841458b050d82 0x11c401b84e50a9a 0x24e40fb899f13be 0x2292246c9cb13ce)) (q (w 0x19403784b30a6a 0x15842fa85f289cb 0x1e143c78a03106e 0x14e42ba84e5029a) (w 0x24e430a848d0aa6 0x25ac1bd89810236 0xcf419f840b06e2 0x1bd4724433d8d9e))) (q (q (w 0x254c06b88e5067a 0x35e4f28e910daa 0x35c0e48c611301 0x245a06bc9e512a6) (w 0x26fa19ec22f0c06 0x279406b840b9aee 0x12366be898081af 0x1dd4111801b1139)) (q (w 0xb8c1c7875905b6 0x396c21f86f50cb2 0x2d2c1318db10886 0x24e419789df0d9e) (w 0x1da443b8a990fd6 0x1f3c3b3817502e2 0x7241d881f70676 0x23140788d77137e))))) (q (q (q (q (w 0x67c60b812289cb 0x23942d381cd015a 0x7242ba8e450bda 0x263c60282228247) (w 0xe0409189b10922 0x229417085350daa 0x25ec6d8844307ce 0xecc3b287eb105e)) (q (w 0x16542d089e7182a 0x10d40e484e50b46 0x24e419781f7091a 0x48e4f28d77137e) (w 0x532272c47b1aa9 0x17d608d8ae9169a 0x355a272c4e51aa5 0xecc2bf46158baa))) (q (q (w 0x1dd666c84b28aff 0x25ac4a083150afd 0x21dc74486f68aff 0x245e3e387691406) (w 0x20ca246c48d13c9 0x15d472b48338392 0x2f960928614969b 0x1d3a630cbc312d5)) (q (w 0x2714076811d05d6 0x46c2fa8149188e 0x267c4ef8c61062a 0xecc5018a0504a6) (w 0x2714076823885d7 0x17d40a48355188e 0xbac63083150236 0x2814129899f1362)))) (q (q (q (w 0x20a2175c3b31406 0x298470fc1250256 0xcc2a94e458a82 0x17c201bc541006e) (w 0x15b42d38a19166e 0x391414382b50dfa 0x150401b82251c3e 0x272c19781f705d6)) (q (w 0x3052175c2c105c2 0x39143a486fd0baa 0xdc51e82251c3e 0xbac2ba89b10a82) (w 0x2d2c1d9897b0886 0x2a643c68a5b0fd6 0x20cc19787c70f9e 0x48c246840b0d9e))) (q (q (w 0x2d22175c9e501ae 0xbac6308ae90766 0x48c24686cf03ee 0x1c2175c9e501ae) (w 0x1d4c08e877115d6 0x311c07689c50472 0x1c61aa8149029a 0x2814501878d0fd6)) (q (w 0x2ba43e387cf1532 0x26c42ba843d07de 0x267c4ef81091c3e 0x46c0384753862a) (w 0x280c50283150aea 0xb043e7878d0f8e 0x2a643f5843f0886 0x160c2ed8c1480e3)))))) (q (q (q (q (q (w 0x1dc62a086fd02b2 0x267c4ef807115d1 0x30540f28ad880e3 0x1bf413a85db0baa) (w 0x1d4c03889b10daa 0x1b3c419825303ee 0x32544b5848d0816 0x48c1758215041e)) (q (w 0x2312038c9e501ae 0xecc1d889e70b46 0x1c606b848d00e2 0x6bc0fb8bc30afd) (w 0x279c53c898111ca 0x1c409189e516c6 0xc9c14b407181ae 0xd3c60a40d79702))) (q (q (w 0x48e2a085970b1e 0x1c40918d43137d 0xbae2ca88c48247 0x32246c1271841) (w 0x2e4a3a9c5a10b2a 0x163c006449d893a 0x27162c18c149067 0x5fa50ccd3f1361)) (q (w 0xcea0bfc0db01c2 0x1c259bc0f1077e 0x2242038c1231432 0x379417741238a8a) (w 0x1db43ad87c30232 0x110c21f82c10f7a 0x17b427985189123 0x6fc2214a198be6)))) (q (q (q (w 0x170c6ab4b498772 0x2d8e24b89d88b87 0x1b545c9c57913c9 0x12cc34986ce9843) (w 0x386c2bc802b13ca 0x15ac657856902de 0x263c60a85830b2a 0x187c2a98acf123a)) (q (w 0x11ec0388ad70d76 0x31842ba89b098c3 0x32566be838098c3 0xcbc610834d0706) (w 0x121451b4e4584a6 0x14d434f84a90cde 0x11c432c88a505c2 0x244c64e8db10886))) (q (q (w 0x2a64552809d0fd6 0xecc0ff87c70f9a 0x2f446b24e498c82 0x5642ca847d182a) (w 0x2cdc07488c50aa6 0x395e2a0891d0676 0x22943478c050919 0x36c424b85ab14c2)) (q (w 0x2a6472487eb13aa 0x26041d981c91cae 0x2dec5b086cf13ce 0x26c42a0857913ca) (w 0x31844e581ff0aea 0x2f22246ce4512d6 0x28344ea8a4d185a 0x1fac31e8203140a))))) (q (q (q (q (w 0x142c138857f0fd2 0x15a425888e51386 0x3054182851d147a 0x564462847d0b2a) (w 0x3b407880f30aa6 0x267c4ef891d01d2 0x2dec4f383b30a82 0x25ac18a837f1302)) (q (w 0x3364303457f9786 0x15b42b48e1f0baa 0xb9c113890e9387 0x243e00d807d04fa) (w 0x231436086d91579 0x20a43b880fb01be 0x125c05a890f1c3e 0x110c61482e11386))) (q (q (w 0x28143f5887711ca 0x2a643b483f107de 0x15fc19a8b0f0f8e 0x26041d983150392) (w 0x2f0c1bf89e712d6 0x24e42bc89e516f6 0x30844cf89df091a 0x150463089cb00e2)) (q (w 0x2e4a246c5751362 0xc449c457f86fa 0x15d424689530afe 0x11aa246cc2118c2) (w 0x2c3a2bfc03301be 0xfcc18a81bb01e2 0x1cdc62e47718772 0x270e3358e0e921f)))) (q (q (q (w 0x2e4e25e84c70b49 0x2912244c5b10911 0x12440064c219a1a 0x13845804305860a) (w 0x2c0262ec5830a02 0x34362908c618b1e 0x34164b78d051ae5 0x2d22707cb7b12a1)) (q (w 0xfe404a4e1f9d1e 0x392662289529c8b 0xc7452f853d1a9d 0x36f441689109a9f) (w 0x1c0834dbd8aea 0x1f74424838a9caf 0x21260eb8cdc8717 0x348a56ec1af15b9))) (q (q (w 0x4b449d4cdd893e 0x18a618d86289d23 0x253a749cc45129d 0x253c3a38e958d9e) (w 0x220c1c5887e9d2f 0xe84244438b8e22 0xf4c33e8b2a9d33 0x195c4f84e9b9742)) (q (w 0x2ec417d8ba08caf 0x195a592cb25039e 0x33fa5d8c5b10236 0x2fa40504cff8a52) (w 0x11d458040a185f6 0x150424e8b63167e 0x263c2cb8c60893b 0x1b0224ec49d1c86))))))))) (q (q (q (q (q (q (q (q (w 0x38c360458b8b16 0x2d8e3318d16967f 0x2a424b8c5d0951 0x2dce5b985f298c3) (w 0x12766a1849d1289 0x97c686c4e11a19 0x352a12fc49d1286 0x16e45494d178e72)) (q (w 0x97e12f86c69527 0x3a52686cd0d1289 0x7240904d4b84be 0x390e1f987108243) (w 0xfe42f78cbb1059 0x16544b74cbb8b72 0x14744a98b011592 0x13844178a0d188a))) (q (q (w 0x72428985750be6 0x24f44a78e0f1a1a 0x39e274ac25f1d2e 0x3a444664e9d89fe) (w 0x25bc0e18cbb1716 0x383c2ca86fd115e 0x2c046a585131652 0x3a544a184e11d3a)) (q (w 0x253c74b893d1a1a 0x1b1a12fcc5d04be 0x2ca64a7896f893a 0x1c562dc83f90e29) (w 0x31762ea85db1601 0x23b41828dbf1601 0x253c24e8e829977 0x28224ec6f51c1e)))) (q (q (q (w 0x12f46d240a18e86 0x253c24e86c69a1b 0x30ea24ec6f51c1e 0x176461f4c3b861e) (w 0x127c2b64c3f8cfe 0xca409383669a97 0x1dc24a8e5e9b4b 0x15ec58180a29cbf)) (q (w 0x1d6c0af8c470972 0x1ef43bd8795100e 0x6241dc83b70586 0x11046398b390316) (w 0x1e143ee87a3087e 0xcb451188830fd2 0x3a5c49e81af1ae6 0x252c49f840312de))) (q (q (w 0xec24e89510aaa 0x23340848cb31276 0x32bc2d38a9d0256 0x97c255403b8a82) (w 0xec4a98e8108ea 0x126454e8053195e 0x1c6c126403b8a82 0x1f241f38bc306d6)) (q (w 0x41c39a893b01be 0x168401588af1a0a 0x14a425484b30ace 0x1bd42a0815908ea) (w 0x1b0c74b893d0db6 0x2d43678745128a 0x27da051c5a71c1e 0x142c34f415f8202))))) (q (q (q (q (w 0x160c62f85e30cb2 0x57c2a9847104be 0x1fcc41d8add05c2 0x27c4457888310fa) (w 0x317446683f90e6a 0x15042d3803b0146 0x3a5c49e86db0e1a 0x1b3c3a289450d86)) (q (w 0x28e70789471292 0x15040ac88ed0609 0x11f4071885c8587 0x154c16185870d82) (w 0x35e473c80b50a82 0x12ca161c0a30dfa 0xd4015849d84be 0x1bf4161815f1c36))) (q (q (w 0x19b201ac0a31af2 0x78434f817f0572 0x15a403f82770a16 0x32ec1d08d65147a) (w 0x21745c58b01060a 0x154c23e825f0b2a 0x1cd4457815f02b2 0xec5e1893b07e6)) (q (w 0xd432086d5123e 0x1bd42a088ed128e 0x25140e48e0f0db6 0x3a5c49e86cf0e8a) (w 0x355a01ac9490d86 0xac2d28e1b0b06 0x97c16d84b309d2 0x376423d803b02be)))) (q (q (q (w 0xee3a28e0f0dea 0x35e437e80db08d5 0xec01a40a39cf2 0x154463040358d9e) (w 0x2cc449d403b806a 0x19ec31e822706be 0x23345808d650a0a 0x5640548c5d0b06)) (q (w 0x251401a86d50076 0x150470786cf0e8a 0xedc20340359652 0x2f8c1668c6b150a) (w 0x1eec3f286db0e26 0x57e0078e568077 0x39220bfc73918d1 0x25bc4a78035806a))) (q (q (w 0x9de36d837483c3 0x365a161c3f30881 0x3a3216dc47d17a2 0x1bbc6f3437581e6) (w 0x231a220c6a30e42 0x16c42f88a2d1406 0xe4c15582d28973 0xdac02c81968557)) (q (w 0x22da02cc32702ca 0x70c6e442d381e2 0x1574356818c8727 0x6365528a030ac6) (w 0xfae085811107d5 0x42e0858111164d 0x2b1a088c49b15c1 0xd7c3af454b8a96)))))) (q (q (q (q (q (w 0xdaa2aec321068a 0xb761238bab05ba 0x159e2838865002d 0x18642738d47002d) (w 0x159c31c44e78c36 0x151436086f10c76 0x139a2b3c6050642 0x157406d89ef067e)) (q (w 0xe5437883990ace 0x18142a286c10736 0x344c14b43998642 0xe6400a8605048e) (w 0xa5c19f8dd08737 0xc8406d82dd06ce 0x18141cd8399002a 0x186415b834885bb))) (q (q (w 0xe6c16e86870432 0xc8430280150732 0x924375846a85bb 0x181431c863703e2) (w 0x1a34254439985ba 0x1bac23d846b0c2e 0x181472383990222 0x127c57042dd85ba)) (q (w 0xe607f80388733 0x2f521cdc2e30509 0x139e6f6879b0432 0x2f3a2aec1af114d) (w 0x249c57b4567825e 0x185a343c32116a2 0x16540af41e583ca 0x376a377c5430aa6)))) (q (q (q (w 0x154a389c58f0b2e 0x2040158d150d76 0x12a425785350d1e 0x21761768b488fcb) (w 0x229e2358469095d 0x2a12463caa70d8d 0x10fc38082c109aa 0x13566938c2d0886)) (q (w 0x1782291c1db0a45 0x2c9a466c4bd0982 0x3832476c99500d2 0x249e3868e471216) (w 0x20ac2a08a0119a5 0x542bc85771206 0x249e49380110016 0x25264f882cd17c5))) (q (q (w 0x25462c785971169 0x361a16bc2d70495 0x1664704496f8e72 0xa9e153889c93df) (w 0x15fa44ec5cb1885 0xf3453641ef83de 0x27de0e98db48aff 0x139a536c72d191d)) (q (w 0x1cb456f44e78826 0x2b1e2808e9c953b 0x140a52bc57514ad 0xc5423945038c96) (w 0x2b766f18df488e7 0xf1a56fc67115e9 0x1d2c09c43c78e86 0x1a1e6f186868273))))) (q (q (q (q (w 0x36ea3a0c0ed0e81 0x16cc6de4ae18236 0xcf6320833c95eb 0x261257bc3b91c3d) (w 0x69c5a349858aea 0xb9e61382e6834f 0x135201dcc650075 0x18fc4e444d5984e)) (q (w 0x14c44874b0393a6 0x2e840b3840c9653 0x192473d41678de2 0x2cc623b8b62881b) (w 0x2c2e39b86ed1615 0xe5a59cca9f17e9 0xedc5754397953e 0x243e5f0890e968f))) (q (q (w 0x1ad458c82d10c71 0x148629085108c73 0x21ea5a4c6dd0df5 0x183a5b1cbf31542) (w 0x37b41b14bab8536 0xefc5194bcf86da 0x8c00f88049467 0x1fe45748265190a)) (q (w 0x7fc3018315045e 0x8e0df8d6e803f 0x6fe1fc8cb10fcd 0x1f3a3f3c2710961) (w 0x193436748059996 0x1bc0e2826697e7 0x314c0798472984f 0x212c3d887d51532)))) (q (q (q (w 0x310e1aa84738fb2 0x299262ec3710d0d 0x1f40f64c618c4e 0x1e3c41b84b883db) (w 0x8541414c698f0a 0x476526811c842b 0x329a19ec1fb0679 0x175c3924a4d85da)) (q (w 0x33642554c6b8dda 0x323e1908366990b 0x53a133c2ed04cd 0x110a653c1491cb2) (w 0xba41db865d1d1e 0xae4276866c9977 0x13b62d889488573 0x200265fc49b197d))) (q (q (w 0x389c665c5750b62 0x94c1c0893d1276 0x341670786c31d2e 0x3414689ce9312a5) (w 0xc6c6b64d058d86 0x46c71f4d6f874e 0x28145018bfc9b0f 0xbf618482fc97fb)) (q (w 0x19d26dac07d0965 0x16e41e2467580fa 0x12726ddc3f9036e 0x34046aa449d80ca) (w 0x332c7244d018d76 0x1b0c74b893d1276 0xd44a18d77128a 0x313249dcbc31c1e))))))) (q (q (q (q (q (q (w 0x20bc27d8503063e 0x29641d383f7021e 0x12241e28a430bda 0x15d40e48a451976) (w 0x31ca18fc5b10db6 0x2e9c54288830fe6 0xba44288310974f 0x2a845fd4851876e)) (q (w 0xd344a5831e989b 0x24f46bb89451a0a 0xc7e70786c31d2e 0x34165fd8aa109d9) (w 0x1fa43f88a5b0971 0x5642ca8b009b7b 0x2c9c036814f01d2 0x1a46de8c730f72))) (q (q (w 0x34145d384ef18d2 0xc7c29c853b0a7a 0x28541c988af10a2 0x24fc4a586db0b62) (w 0x247c4a185750392 0x1b0c74b893d1276 0x383c6bb8945006a 0x354a18fc6c31a26)) (q (w 0x15d457785391646 0x250c2d88a030392 0xc7c4a38c4512a6 0xd43618e97127a) (w 0x255a457cd77128a 0x251c457848504be 0x15d40e48b7f063e 0x24f462289530b62)))) (q (q (q (w 0x35dc4a286c31d2e 0x127201ac0351286 0xc7c4a3803508f6 0x70c1dc8a5c806b) (w 0xc7e335869e84bf 0x2e5a24ecabf18bd 0x13542f9466b811e 0x61c14248af8772)) (q (w 0x349c221843f0582 0x311c70a4187985a 0x247a49dc563123f 0x6c44ff8115133a) (w 0x14d45e9491f8b66 0x1f410a493d861e 0x24fe08a8562842b 0x22ba4a1c3ef0eb1))) (q (q (w 0x3a0c4a748af8386 0x2cf201ac1e1006a 0x78630286f11bae 0xf44050898919a1) (w 0x13fc64f49458616 0x1c2e1e3870a928f 0x3342050c0a113c1 0x19fc29787270822)) (q (w 0x18144a644118b9a 0x1e6c01a494b8cf2 0x1a8c33d89a68f37 0x14c4487494d8c7e) (w 0x253e2988dee921f 0x16762c8859d193d 0x327a4a9c3d10069 0x274a4c4c5c50b9a))))) (q (q (q (q (w 0x2ea400249e19baa 0x362c0a186c894bb 0x35446b687d51532 0x2afe1d9831507e6) (w 0xd2231c11b08c5 0xc743144aef83d6 0xf444a2845c863b 0x18a631384cc87a3)) (q (w 0x28ba178c06f05e1 0x8bc6214a2f8202 0x2e5e28b85ea9603 0xa84241835105e1) (w 0x11cc00f82650c92 0x1904454891b0ff2 0x7e117831503fe 0x512178c4491d35))) (q (q (w 0x1df46ba4351835a 0x11ce5cc85028893 0xf12241cd8b12b5 0x19262d88a430d52) (w 0x2cda3bec22f15c1 0xc5458047f99d0a 0x35d43eb89f29153 0x2b862e98d569237)) (q (w 0x65a580c4950951 0xd20cbc19b0a1a 0xc643ef419b86da 0x19d40f6866c8fbf) (w 0xdcc1858d21042a 0x856298874b0b32 0x181a33ac4e90cd9 0x171c73c4ba7892e)))) (q (q (q (w 0x2f4e2cb88329753 0x2f4c5d4c4911751 0x310e18389c297a7 0x347a62fc49313b1) (w 0x243518447089e 0x33ec28385ff03aa 0x85400385310e96 0x181c23e883318be)) (q (w 0x160c2ff42158a62 0x2f4c2cb8214889f 0x20ce23584a8842b 0x18cc01a4bd388d2) (w 0x2c5433d88fa8c67 0xa1c33648fb92ae 0x253461c8db29a0b 0x1d2c1858bcb1c52))) (q (q (w 0x190c66d494d8a62 0x1d2c4a6892911f6 0x327c2cc86c70a62 0x20ca47dcd3f0b1e) (w 0x20ce097812717a2 0x4c00b84690951 0x146c41985c3060a 0xd3c669451b8a62)) (q (w 0x85447d851b0a82 0xd3e1c68034842b 0x8521c6c30f17b9 0x302c01a42158b2e) (w 0x170e7168be88a37 0x2162419cd3f135d 0x34fc4d1812702f6 0x240c1908bcf00ba)))))) (q (q (q (q (q (w 0xd2c06d885891f7 0x2ac410581ed00ee 0xd120f6c3cd060e 0x2536190836d01b6) (w 0xd8c2bb84e71565 0x2164097805d1346 0x22f4481832106da 0x23ec1e681ed129a)) (q (w 0x1b120f6c32106da 0x7b401a48fb925a 0xdb42bf8b8083db 0x307c2738a250642) (w 0x8546a181ed1206 0x350c4d141ed806a 0x139e69f89a686db 0x350c2bfcd3f1345))) (q (q (w 0x1db43f08406929b 0x1f863028dd6880f 0x127c5168ddf12b5 0xcac19988350f8e) (w 0x150c5b786c10626 0xf5c0fb826b03c2 0x1a2c33d861903ca 0x25741d98d150cde)) (q (w 0x1d1459e896b12d2 0x25543f087310e7a 0x18141be837f006a 0x78636a86cf11e2) (w 0x1b3c36a87470701 0x19bc522432b83c2 0x16c468a85750392 0x1d144b5895d0db6)))) (q (q (q (w 0xcac1bd89550e62 0x1b3c36a860512b6 0x1cf40f08d8512d2 0x2e0c19941e18d9e) (w 0x220c43f8769103a 0x16c4522432b9bbe 0x2fec6ee846487af 0x1b3c345873288cb)) (q (w 0x20ba24fc6051a2a 0x15b2399c5ed0eca 0x161469747e186be 0x153436045858de2) (w 0x18640fb83330626 0xa2c3328b050c2e 0x26fc56488770ed2 0x1dba199cbf30766))) (q (q (w 0xc9c31b85850926 0x316c14b86630d16 0x35dc48189730666 0x7a464d8b7b0d9e) (w 0xb7401a860516c2 0x7845e1849f03c2 0x7a6589856283c3 0x52435483930009)) (q (w 0x20dc3c78a43188e 0x17b44168a03133a 0x2ef2199c5750392 0xecc58f44138826) (w 0x16160188034893f 0x29820e0c1c104ed 0x1a3c68e46198d76 0x240c36782db0b56))))) (q (q (q (q (w 0x1d943f545ab92ba 0xecc345c4430cc7 0x1b3c5bd864d038a 0x1bc629a889905da) (w 0x2b8c678866f1665 0x3c448289aa903b 0x11f457e487f8766 0x36c2482ccbf10b2)) (q (w 0x21b448288990cc6 0x2d8c46c887f1172 0x311432689bf0766 0x257437886cf16f6) (w 0x268c0f089b303fe 0x35f44b945ab8b56 0x25722d5c5ab0c9b 0x16ae2d5892b1786))) (q (q (w 0x16ac331cb890069 0x17b22d5cd7712ba 0x1bc643a8a5b0b62 0x36aa43ac3931161) (w 0xe0243fc51d0a52 0x300413889210062 0x34742c084751b56 0x35f42d581e110fe)) (q (w 0x2a42c1895b0daa 0x11d46d5490592b6 0x289625984b10926 0x1444138805505ad) (w 0x11d46d5867b1802 0x21fc51284a90daa 0x15c0b7838085af 0x7242ba8a588a23)))) (q (q (q (w 0x14e62d885530a72 0x3ec521c57510e9 0x128c29c802b08d6 0x289416b848500ae) (w 0x1b6c6be895511e2 0x2414275896b0b62 0x290a16bc87f0b56 0x16c416b85398b2a)) (q (w 0x2554275896b0db6 0xb5e48285ab1afa 0x16ac6be853912a9 0x1b6c16b85a7120a) (w 0x13ae367873112d6 0x2c5c1258d050d3d 0x3004512805504e2 0x13ac2f0887f0cf6))) (q (q (w 0x1b543678731119a 0x1bd42d585e703c2 0xb5e16b89050aaa 0xb5c275cb7b12d1) (w 0x16ac04987e085af 0x27f4471453985ae 0x21fe16685028fc3 0x1a3c41284791a39)) (q (w 0x34541cc8d471826 0x1d1c2d586bb0a8e 0xb5c24b8b9b0d9e 0x1b5429c863c8733) (w 0x32cc41286070d1e 0xb5c24b8b9b0732 0x1d4a1ccc6cf0e8e 0x28bc35d84799a8e)))))))) (q (q (q (q (q (q (q (w 0x20b40e385ec8a73 0x92403183f51126 0x22cc29c886d104a 0x1b541b8803508fe) (w 0x25c42d8857505ae 0x25fc36d85ab0732 0x18e36787470e7a 0xeac16684fb0a05)) (q (w 0x291432481e91b86 0x4540d886f10df6 0xdc401a806311a2 0x25c42d885750daa) (w 0xb5c2d586210732 0x1d1c39e897f0db6 0x2e2416b40638d9e 0x1bc655089f08733))) (q (q (w 0xb6c3f248cd92f6 0x155424b8cdd1cfe 0x1b541bb86cf0b56 0x39f46d8490585ae) (w 0x330431e88970cde 0x1af45b683e70936 0x14e441582490222 0x235c3fc88b710da)) (q (w 0x1e4c36d8d030766 0x16ac0f089af1252 0xd403186cf0e7a 0xb5c36a83770732) (w 0xfd45bf49fd920a 0x16c416b8249144b 0x27f42ba80630392 0x289416b4a438b56)))) (q (q (q (w 0x15d403181c90b62 0x16aa512c5ab13fa 0xaec14b4aa196fe 0x3741ef8097073e) (w 0x1624073409781f6 0x1a643498017012e 0x25e2a2851d0a6a 0x238c15dc3b30911)) (q (w 0x32343c7886d172a 0x39c2f68589106e 0x1942a280350bce 0x28b412d80970962) (w 0x18c0e485751542 0x88c23489fd0b62 0x1f9423e847503c2 0xd7c1ad8a4306ee))) (q (q (w 0xb5c12386d506ba 0x1cf43a3839903e2 0x16ac51280930d9e 0x25c25880651646) (w 0x11a45508a2d04b6 0x1f9423e84750446 0x24c1ae835f06b6 0x290c51281f1048e)) (q (w 0x1cf40f081c90aea 0xe6403186cf0e8e 0x16c416b86d506ee 0x14ca031c9fd0b56) (w 0x20a41f381090126 0x32fc4bd81490962 0x22943f587870a6a 0x35fc032806f093e))))) (q (q (q (q (w 0x7241d981ff091a 0x2f0c49c87471302 0x1b541b880351696 0x7844e585ab05ae) (w 0x24e03186cf0e62 0xd7c55588191051 0x20bc60085ed0492 0x5642ca8b1f182a)) (q (w 0x7844e585ab091a 0xd41d98bc31272 0x2d2c16b86d506e2 0x1d1c39880631302) (w 0x44441440978d9e 0x231404b86bb0a8a 0xd404980e901e2 0x72416b86d506e2))) (q (q (w 0x24142d587471302 0x24e367873100c6 0x21dc0a481870bd9 0x1da43f58787105e) (w 0xecc0788b37163e 0x231204bc1ff0392 0x2f0c49c80970a72 0x272c2d5848d0126)) (q (w 0x2e2401a89df03c2 0x18c4c08b4b05ae 0x18e36787470e62 0x154049c68f0961) (w 0x18c1a68b6f05b2 0x14044e240978c0a 0x125c0548d710962 0x142c0ac89c481cf)))) (q (q (q (w 0x9c4414863d1212 0x125c073807700fa 0x39e36a80a90a82 0x160c2c781e30339) (w 0x12a2088c1690b2a 0x67623a818789c2 0x18f428781111c56 0x1f403b882904e2)) (q (w 0x10f41f888e507ce 0xecc03f88a5038a 0x39c4d8820913ce 0xdfc4c08b7d006a) (w 0x223a0f0c0630daa 0x3a40a282238f1a 0x7140f084a30aa6 0x1fc41488a50a8a))) (q (q (w 0x46c032807700fa 0x8244f383b300c6 0xdfc4c080e71362 0x7865be80350daa) (w 0x1de402080450115 0x8144c882390cb6 0x1dfc1aa8a3304c6 0x2a6450687651b8a)) (q (w 0x1fa43f587ef140a 0x71421e844307de 0x46c18a834d0032 0xc3445240418766) (w 0x285c13e82e10082 0x272c4ef80630c42 0xd412980711abe 0x279c36a837f1302)))))) (q (q (q (q (q (w 0x2df407389b10412 0x442020c0d303c2 0x2c460a88e507ce 0x147429a86a7087a) (w 0x26fc2ba81c904ae 0x10454b84b10bf2 0xecc3678063001e 0x39c4d8820913ce)) (q (w 0xd436a837f1302 0x3292020c1e116fa 0x12bc23e88a70d32 0x1a6425940458962) (w 0x285c453827d08fa 0x247402080450936 0x1060f086cf00e2 0x2e1a022c34d0701))) (q (q (w 0x19b2045c06f05da 0x18c434f40b1856e 0x12c42498c150a96 0x46c04588a481cf) (w 0x72401885750a6a 0x4464c085f9137e 0x361c0778d9f17f9 0x2b8c65d8a8d0fd2)) (q (w 0x26fc4628b590aea 0x305408d858f0b2a 0x125c24982e11362 0x44425880e7090a) (w 0xe8438389e70162 0xc9407e834902b2 0x646be8981008a 0x24e42a289df069a)))) (q (q (q (w 0x1c46af89cb0082 0x39e03186cf0daa 0x3be58b86910c79 0x20dc5af85af115d) (w 0x1e343c78a0d0fe2 0x46c0a688c50f0e 0xc42ba8b430afa 0x26fc33e8e2b0392)) (q (w 0x2c40778d770d3e 0x48c0ac84a70946 0x24741a6801901fa 0x39c0328545001e) (w 0x1c1c4f3844b1302 0x18c36a80411272 0x39e0388d5f0d9e 0x92c2ca85a11491))) (q (q (w 0x1c1c07383dd07be 0x104007834d0896 0x39e03186cf0daa 0x44619280fd0691) (w 0x104022c0450da9 0x18c03880e70222 0x1d441440e79afa 0x126c66041e180f6)) (q (w 0x229c23e8a868413 0x826073891d0412 0x144c4df848d04bd 0x164c4f385f90473) (w 0x1d4c27088c5182a 0x12bc24d8493114e 0x2294176891d0966 0xbaa124c9811272))))) (q (q (q (q (w 0x279c28e8c150472 0x8e65bc85f91302 0x260449c88a505da 0x229c24d84b108ea) (w 0x35f4104824908fa 0x247407386cf0082 0x1b3c27082388413 0x8240f088a505da)) (q (w 0x2604020893901ce 0x15d404542399afa 0xd242cb83a1137e 0xe0460a811b038a) (w 0x14442a986bf0a86 0x347425489b10926 0x1c448e8063069a 0x260402089390daa))) (q (q (w 0x8240f088a51afa 0x102a11cc23901ce 0xd241d0808b0aea 0xe0449c80710aa2) (w 0x1af436a8041069a 0x78445281c5178a 0x26c408d8d7d1302 0x11f441480531b2e)) (q (w 0x18c10480e70472 0x22e52d888e8083 0x362a073cc450081 0x1fc462841e18766) (w 0xedc3c3878d141a 0x8e61f48d6e8413 0x18f4124c4df0961 0xfc46b64257895e)))) (q (q (q (w 0xd4c18e835684b7 0x299a12fc34d0032 0x1b6c6dd42d78926 0x18f40848ab885d7) (w 0x18646c0431d8ada 0x22da1a9c063069a 0x14ac259435b8b46 0xe6602a863c86bb)) (q (w 0x2eba04bc09717d9 0x1f844d7439f8236 0x2f1425743dd97e6 0x1a3c53b43df8936) (w 0x3470e449f8a52 0x25c42ba8a4489bf 0xf745558b8b0db6 0x143c1a4842f0742))) (q (q (w 0xd3403d802d03c6 0x19bc03280630082 0x332c41543dd96b2 0x19f41ee8827104a) (w 0x18c1a681371a2a 0x6ec5c541378082 0x10be45c83b907bb 0x4dc287cbf312e6)) (q (w 0x127c25984df0b42 0x2dec39880410bc2 0xf7c16c84850926 0x15042a2854f0a9a) (w 0xd3435f86bb0a86 0xdec3678b7d00c6 0x15d46e641378daa 0x2164415890b0236))))))) (q (q (q (q (q (w 0x48c0b7849f904a 0x11aa288c4850aa6 0x39a24fc485093e 0x42403185751b9a) (w 0x39a299cb7d1c16 0x25c42ba81e90b62 0x1b541bd8b590a66 0x2e2c07345338212)) (q (w 0x22e40dd83b90a73 0x14cc5f989730a9b 0x164c2ca85891b72 0x11d423d849f002e) (w 0x124c24b849b0a22 0x1b541bd8063090a 0x2fca288c1371462 0x18c2c985950a9a))) (q (q (w 0x5c5bd8b928a67 0x1b541bd89730a66 0x33d22a6c12308ea 0x19ec2a7c1110f3e) (w 0x39c5c583a10a3a 0x1b541bd897300c6 0x15b60918bf316fa 0x338c077817d1925)) (q (w 0x71446c889902c6 0x168c2b681a3035e 0x1b3c031834d0a9a 0x3f4192800f0a22) (w 0x2df423d8533002e 0x11d436a837b12e6 0xa74281454d8246 0x2b3415e87151546)))) (q (q (q (w 0x89c12588830f96 0xc74020863d0fba 0xfc42778a010a16 0x169c2c188cb002e) (w 0xd4c0548109024a 0xc449189290392 0x2df4031834d0c42 0x11d400786d506f6)) (q (w 0x192214ec12308f6 0x378449b431d87e6 0x72418e80e68adb 0xc7603185750236) (w 0x16ae0d18ce316b1 0x25fc02086db07ad 0x19bc2d58b7b0e62 0x33d41438dad0c7a))) (q (q (w 0x1b541bd86cf0222 0x48c23d80fd064a 0x15d40318b7d069a 0x122407340e181c2) (w 0x307400b43d78aea 0x16540be88930156 0x6f45ac81c7168a 0x3bc4bf83d70346)) (q (w 0xc7407083a10e0e 0x1b541bd86cf026a 0xd34007812308ea 0x2342070c55500c6) (w 0x7240d88b5902c6 0x15d44c282c881df 0x4441438cf4826b 0x323431e81790496))))) (q (w 0x4d4020872b0d0a 0x1d7c2c4801701de 0x11d42a6829d01c2 0xd34007812301fa) (w 0xdec3678b7d00c6 0x38628881370daa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,19949194611137382822494212),(4,117658348609669),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1491011),(15,38387195256942410892484649),(17,11806208975237504278545),(18,10773132750418941878293),(20,7674638256168252850309),(24,1026920227353051177),(26,1474612),(27,14429757573),(28,59244043621148172366184581),(29,519972560685161018099072178292426002579486),(32,139654688727166),(34,1121501872412491831),(35,51177427936563469212387987540404125700),(38,8376949633909195156103540165115908),(39,13959757895),(44,4178646852091206847815849136537744),(45,8191250673024489439367),(47,9445881505701604638879),(49,16711999542),(52,10330573045876065042439),(56,17047003262),(69,1589839391965487124),(72,62871706577752443885592712),(73,141303284809864),(74,4686035980413936566304),(75,9482747977202887344296),(77,389300641935207681905832873525591345864708),(78,3481957),(79,389300641935232441916208542080267184160785),(80,1139536614907191458),(81,999917325649092740),(82,9961593115210722435078),(84,15503966423),(88,1135037413527748797),(90,15436906723),(95,255035295425001063863829135382),(102,1148547662855405744),(106,84628054342292522089381894),(107,58337460022479383659036822),(112,1121523315842130067),(114,77078319199902630703136940),(115,16711999614),(122,11363649242107862032389),(123,8121024609),(124,968373436358566035),(133,1787965338030366724),(134,9372080983420290474079),(136,103366241058963),(139,1787965339640979460),(142,3456759802611396243640586916833859183545827332),(144,2535563673064448460008581669249041),(145,13154820243),(153,1139537711398051893),(154,8522967772538641768480),(155,1121523315842375861),(156,68009198625297191075578015),(172,14094540948),(175,98966516703367),(179,66195809909387146512580765),(183,896315842521899142),(189,14429888645),(191,1148544913472233662),(195,13758939332),(198,68627358568342417009362104317175578664),(203,7637807818416556556438),(205,106115288719412),(206,1679558),(211,47189743978921096183509524786616369169),(212,37781330209932960311009309),(217,3568263527607189246879915393821370851401130001),(218,711654512695975969),(223,38387896201692564555038751),(224,314474552489441284032781590545),(229,11806353092076122742801),(236,1121500773102297223),(240,11363757335096324431892),(242,1062975421309206734),(243,1148524020469325969),(244,29319919509905215544623126),(245,77078282130749907755303060),(246,106115153993780),(247,896314743211597958),(250,139103590449315),(252,11363433064927097757716),(259,968383333439651989),(260,1265580219130290208),(266,123708011634809),(267,828761848849604741),(270,810742502202318980),(271,1026919682631073957),(272,1026915284316102788),(273,1265580218794811412),(274,1026919682631049348),(277,2150190453584585897409895756611588),(278,9445881522749135372408),(280,10920940922624901677063),(283,59243416400319521383055493),(284,4611978784842451255318),(292,8818525560816805150855),(293,819750800968704134),(294,1035946123473518759),(295,1035923583082487942),(296,1035927981531652230),(299,8523377655635371950215),(300,7181353014),(301,19647258425752038678978582),(303,767554863178799545422083964932),(305,1711436585125814325),(307,2109588495873245323925044154474504),(315,314474552489441284032781615133),(319,10330573033781437038609),(322,311992928758686608703401328670),(324,1135012671562997812),(326,11806353092076257009681),(329,118211594215559),(331,102266259734690),(337,11363685274753373192237),(338,21103705478202829551900480125868154935),(339,1207024624592855044),(341,105016045478050),(343,140753461969069),(344,623979815286658158755778363540),(348,138554371768461),(349,314474552489414261886067056672),(351,32038895664264827327799312),(353,11806488200064608370720),(357,1945608371646955552),(359,4685909879624235917343),(361,963856087936049173),(363,1148544912465322129),(364,8523413684433464918150),(365,1040449724644516002),(366,127008962437301),(371,119697677108564912152887328),(373,4686035998007867482143),(376,5192920850138506127530136230445213),(380,12618144956902229598275),(382,102266460979345),(386,981902929958592674),(392,14020088513049668362285),(399,1071971074282225837),(405,21104030006662124282079054351051431972),(406,15237582613718174720022),(409,2535541389237046958452660932624390),(414,32644797613767974040477737),(423,9408839382824301903924),(424,10330316304961767612424),(425,1121523315238043798),(428,9408979015303337099423),(429,139102582915100),(430,112713096372360),(438,123159664599126),(442,1769950940997263366),(453,314473646274736963220564008998),(454,8301971688004395319432),(456,126035017979635242799349786),(457,37783433305411993647718429),(459,77075920911479125554020514),(460,1071983718195863687),(461,20937491029981659904123799625613516830),(462,1153061707239088283),(463,117658347823127),(470,208915598368797),(481,16778936483),(482,38387896215219308235046944),(483,76473265890690621108625570),(485,1139514621721690274),(488,77380587377133459514605728),(490,16979877916),(492,633902377326320781931528315037),(494,4686035980413802307613),(495,127008761217159),(496,9408974489714014150812),(497,1135011022027219100),(498,3210012724991399206932),(501,262463238002884740210099412996),(506,1022608294668062850242853929047),(515,262462633466165444101101944862),(516,118479379190005248588890142),(517,139654687866976),(518,14020390286112150470763),(519,869299742987010207),(520,9445881507353221144738),(521,8523265057949247488175),(529,1139536614974202025),(530,860288145685758111),(533,1153061709319610556),(535,67705601854596109759422519),(537,1144019320927789214),(542,26296534932603932728795168),(544,77380661366792630117408930),(548,4686035998005652791327),(551,1153045214363517088),(552,29319919509893120245760032),(555,9408708773487171616928),(559,80273342496835),(560,13134550210372281212969),(561,38386973837479376276873269),(562,1000352270494106844472881258528),(563,7563957791726800871560),(564,887298196832829572),(565,896305396087570564),(566,950348591616016516),(567,124804368744580),(569,2576140869556192473976843096408108),(572,127008760897669),(575,37783433305411993647620125),(576,1148557009912193183),(577,93095184136492409348857876),(580,38388006895680451890348064),(582,139646433239129),(583,98530332310453589293457414),(590,14056905430107952029764),(591,4685791280266009736590368900677687),(592,1035945575865442438),(604,1022644862607760086704482541600),(605,15053020595190753755202),(607,923326993851793540),(609,572005537026596895),(610,932334193106534532),(612,15237433991633413005350),(613,986377388634980484),(614,12618144956902162350135),(615,119860593524899),(618,63144820480368886138476753365068382240),(620,11363649242107861958661),(623,8043730788922128744582),(625,140753461944496),(626,1031423281989845124),(627,126458199482470),(629,136901412487222),(630,14093884498192760496175),(638,7261974179330826700152283356323872),(641,4095636594410358423596),(647,623997043697108791136048906295),(648,1121523315842277557),(653,106115154288692),(656,8781663611061588770958),(657,9445746393866841890961),(659,1148556458747240655),(663,140754602811568),(665,9187519003381279227969),(668,75264155229758411514503200),(671,1153060606787821713),(677,124259512238227),(679,71938760999917591901569171),(685,84628312655266244783669256),(686,711654507393851420),(691,8523364137141049639047),(694,9297915703653281800232),(697,66527433597015),(703,123159664599136),(704,127008023117960),(706,1026874047126208553),(709,1017936126030790834),(718,1139534415145844822),(726,9445881514501657575622),(730,14093884496543895789647),(731,9445602264933595340945),(734,1540281106246066207),(737,5131964671117859730789843736862856),(756,37783433354953239219077200),(762,217903743264660562530921611272),(763,1387177408398270493),(771,13960265861),(774,107599010100150317097787460),(778,120410952949910),(782,2150170653798176453410861072367660),(785,1022570210552941657016003649558),(788,846789374361613980964590379047),(789,13208337187768711503919),(793,9445602261083559821364),(794,38388006895680449608409117),(796,77078282337941328869294242),(803,886468435123296014099766763527),(804,38386973837479376075358230),(806,136904230830144),(808,13208422760010325221414),(809,141304223498304),(810,1711436585125814331),(811,314474552378733797443608436758),(815,4575283464424686755886),(817,16711606324),(821,7674624745370176069774),(822,1135037413527748780),(825,4686022490505305563183),(826,138554371768492),(827,1648386740299874350),(833,1153051260939264175),(835,7084378487253365866644),(836,1144045712428351662),(837,37781330209931861873164320),(846,3468384250455507763219),(855,3837386686477556441095),(857,17114800353),(859,138003139313814),(872,140754199961781),(873,16980418708),(882,1126026365982359730),(884,139104865599608),(885,125909249466501),(887,120409678053511),(888,1445725307763671102),(889,1144052860663316666),(894,14899929238),(897,945889557857476940139921137686),(901,633901773896640326773589418146),(905,123708883927080),(908,9482775003198496850098),(909,1157563659545469103),(910,1157563659545428159),(916,1387141674538803220),(919,53332153090079),(921,309514329740854959095777886240),(922,4612235510912603635741),(927,1022569605757963434224976732191),(928,3247018799279936634899),(932,1144040762948034725),(935,19948751844240868136501252),(936,1396185707164516383),(937,13825712261),(938,108202698242201285109932073),(939,1121500773102297238),(940,1751958533056086060),(941,1823994134176776196),(942,1842008532686258180),(944,1148548761762881695),(945,1148544912331382946),(947,3514653),(948,3547445),(949,9371909852130196578344),(950,1769972931565568044),(951,1008926177124515936),(952,4686035980413466746909),(953,2150079032935904588249800676261892),(954,119859921879173),(956,3318029),(957,3318031),(958,255044061096568080794608992276),(960,3547409),(961,9408839382822892593309),(964,3449113),(966,3514649),(967,3547417),(968,3219739),(969,8412679160296561352741),(970,3318043),(971,3416349),(973,869298643609600052),(974,3547421),(975,130855843766437),(976,3514655),(977,3547423),(980,8486529194685113376822),(983,4685968444013389815863),(984,3481897),(985,3547433),(986,32039854998555396720312336),(987,14499618272979467206722),(988,1783483730447679532),(989,14942340130748496445506),(990,1819512527466643500),(991,779210706197250184),(994,15237560095721782919194),(996,137454121574547),(1000,124825059259460919339827222),(1001,240188780625143531241661005846),(1003,3137847),(1006,3547447),(1007,15385134050510213914643),(1009,1148539963723579554),(1011,936857586560737447),(1017,3547457),(1018,1540279456911376403),(1019,3252551),(1020,572025875709853725),(1022,1144037465621381278),(1023,28413003779752411122548756),(1024,38388006882169653008277559),(1026,1391629878520086536),(1027,3318105),(1028,14610298737421724516418),(1029,80273342496875),(1030,756685010740740136),(1031,127008492937426),(1034,1026900988382969956),(1038,7708107993881532259955217197867037),(1039,1117019159478968419),(1040,3514711),(1042,864771401797632064),(1043,1134987379439861884),(1044,1143994578694602878),(1045,963850593599782998),(1048,2892057),(1049,138552827412601),(1050,819735405523927094),(1053,3416421),(1054,3449189),(1055,16711950520),(1058,26598581888537805700907028),(1060,9445602263833815261329),(1061,3481959),(1062,14094388902452215398462),(1064,37783433323410446352719904),(1066,1035908187637710950),(1068,1008886589873487968),(1069,36875853429412795251048468),(1070,11806479192864413949969),(1071,657604719426961424),(1072,63477573954780866815444479026143748118),(1073,1391665617480384544),(1074,15369781453),(1075,4422080338314117699579800034803847),(1076,126034501659974902867107860),(1078,100615985537171),(1079,1134992872366907445),(1082,3691784822940294361216161908531254),(1084,62870636653085369849487502),(1085,1441221704109490207),(1087,4095636594410694066220),(1090,26598581879528957178724372),(1091,105563720646689),(1092,9408978994413287415970),(1093,15369773192),(1095,1927609364018274324),(1096,239478005721007714291532738462482783696481508820926468),(1098,68915560935102388437680265),(1101,2576123542324171682469133957726216),(1102,123709488029855),(1103,11363649245956354228265),(1107,729663413110751364),(1108,3800484172986658922518),(1109,101167352012950),(1111,517287690242321588260864987486463006875677),(1114,1117012568181407864),(1117,2941239),(1118,846777897163571333),(1119,29319698144457886989197341),(1123,9150611998933997527126),(1124,968363538605678655),(1126,38388006895683748948852789),(1130,711649014467035166),(1135,1387177408666705956),(1139,1711437685778292789),(1141,114861087508177387602190381),(1142,8052809885671291033511787118174226),(1143,237503035449404),(1145,13208364209366676987945),(1147,11437373174605322534943),(1148,2150098845719447346883892655210500),(1149,8486511172590022426712),(1150,1116968032187777040),(1152,9150242661430939549736),(1155,1035953269560516713),(1156,118210788761747),(1157,15503483006),(1158,11474771087354705494054),(1159,1148544913673560226),(1160,193520556761119),(1161,13134545706772720951337),(1163,93394131737685675240636438),(1165,4686035996356385349663),(1167,56830176156968597781785874687674908703),(1171,17114095737),(1174,8486511172590022500448),(1177,89464348029149190027550728),(1181,3813808562814048273380929705823936275034587154),(1182,869282699684225159),(1183,12617996333166656798751),(1184,1144014365272825887),(1185,117571946960034927953240108),(1186,9334921797192333533346),(1187,8043744301370278731862),(1188,1720444885033271343),(1189,9408879935012090527912),(1190,15034138745),(1191,77379738971037750632390825),(1192,136354543026296),(1193,139101174472756),(1195,15369633990),(1196,100617462030469),(1202,1842020080779714564),(1207,140201625657503),(1213,11806479210458210877493),(1218,15238051006223510855735),(1220,9408852910117939150934),(1222,1153061709319626942),(1223,15369691343),(1225,4685936918815998222391),(1226,10330573020586693599237),(1228,1116972980930379896),(1229,11806353092076257116189),(1230,1540282755513507859),(1232,77075699505508196780597405),(1237,93091014645392451370721300),(1244,11806353092076256960529),(1249,140751247114413),(1254,14362632313),(1255,11363649248705133256724),(1260,15101116612),(1262,14905541226988472623148),(1264,9298194909241751044137),(1268,9445795929614452318384),(1269,139104864895004),(1270,1400689311288639550),(1271,16980230240),(1272,1720444885033271358),(1273,14093884498192558907423),(1274,1148524020670759074),(1275,8301967182756440096913),(1276,51177428023221085793878941840464576518),(1277,28413003779752411122548744),(1279,1540284404713701407),(1280,140202162667727),(1281,3383639),(1282,3383607),(1283,232759326963686727465188900884),(1284,26598655675514100539113492),(1285,14093884498192760234015),(1286,3416445),(1287,1715924790650994720),(1288,229256563998780),(1289,37783433354953239219077152),(1290,309521885785522518650746675232),(1292,106397868775002447659925520),(1293,130857387319462),(1294,1616826354777866278),(1295,1153061708313116883),(1296,1000352270494106844473351045152),(1297,13023973324872827199510),(1299,12617996333166656643094),(1300,1396149973036736534),(1301,11437373172956055117855),(1302,3383679),(1303,14094147717),(1304,14094344325),(1305,1387177408264028189),(1306,1387154319325175837),(1307,13208364209916567396422),(1308,2892061),(1309,9150310206077084893214),(1310,118211594543263),(1311,232759326963686727465188958230),(1312,274854729019115366590001463342),(1314,38387896273767753061171232),(1315,77380661335267430309839007),(1317,3449141),(1318,257511175503508768520681955336),(1319,9445881521097653362847),(1320,2548021),(1321,9408668240540568117398),(1322,139103590695108),(1323,10330613578273650974737),(1324,29319919509905216350240800),(1325,3514721),(1326,49183545378064469805294304435057606662),(1327,1396163716931960851),(1328,127008023134358),(1329,1062975419496824969),(1330,945889557857576023181557948438),(1332,9408668240540769443990),(1333,122060220391559),(1334,140204712624301),(1335,14093884496543291547703),(1336,2810177),(1337,8486529217774857560160),(1338,66527232188457),(1340,16711688361),(1341,9408979010355534774431),(1342,1860020734655873062),(1343,2287643992258964013076),(1344,1153060608666992819),(1345,10330573020586626433041),(1346,262470492037476332793191841836),(1348,846777897163399315),(1349,103366442524819),(1351,968383332164452484),(1352,7932901679850289528979),(1353,38388006895676051696123935),(1354,14430011540),(1355,13758939272),(1356,3416373),(1357,29319698045375946273562646),(1358,9408979002109734609058),(1359,1148522920622260386),(1361,1720444882952609847),(1362,3383655),(1363,9150611998933997396054),(1364,1589840494832894014),(1366,1148524020133961878),(1367,1071980420332527792),(1370,101166009729078),(1371,869295894495019144),(1373,3121461),(1374,563017027187785757),(1375,38388007003754196415979542),(1376,169882936098876),(1377,4612235490570833002516),(1378,6491007449612255085943938483675168),(1379,14430118095),(1380,208915733127228),(1381,1121499673590669476),(1383,15369609380),(1384,2629929),(1385,5152286701149998147341654684778638),(1386,13960265737),(1387,15369781412),(1388,13758922888),(1389,1679496),(1390,9371774752393350267028),(1391,314468205850267250514920595478),(1392,140202431144086),(1393,1441220604597764125),(1394,139103254085660),(1395,37783433305411993647677472),(1396,1387141674270367780),(1397,1441187618913361937),(1398,1121496924677243028),(1399,77078282130749906077515828),(1400,17114554531),(1401,38385793119740276307787798),(1402,436896996771946527),(1403,4612172442924493283345),(1404,14093884496542821785631),(1405,9445795937860856701104),(1407,1720513054888411198),(1408,114363102429319),(1409,9298194966416557285481),(1410,139654890217658),(1411,37782916796574630708477984),(1412,12986944725439729631263),(1413,140203236532443),(1414,122060220211335),(1415,19647332235247982129446932),(1416,9445804942310728138925),(1417,1544788004810981408),(1418,9445868003702574022860),(1420,1148555905367113890),(1421,37783433354935644281241632),(1422,38388006895667805359087654),(1423,15385147562956551528489),(1424,126034501659974902866935813),(1426,9445602261633315627165),(1427,1787965337157812228),(1428,140203236532400),(1429,9445868003702573760684),(1430,77077212197062438848536726),(1431,10330613578822467108881),(1432,15504023757),(1434,1724931989905801248),(1435,1387177408263913501),(1436,9445881505702342918306),(1437,846777897297813668),(1439,1126024165750661267),(1440,62870636662092569238446216),(1441,851279847053607069),(1443,1441220604597739537),(1444,208915598630972),(1445,141303955308668),(1446,10330613578273650876436),(1447,10957834409676634619940),(1448,828761849185280148),(1449,1265564827511291936),(1450,3579064711049474375688),(1451,11437445230550092947487),(1452,105563586043937),(1453,1720444882952634419),(1454,257518126310462717475057483784),(1455,1585320401457315869),(1457,4686035992508765798431),(1458,1148548761561579679),(1459,10330573028283878998023),(1460,2629913),(1461,15839568036),(1462,8523251546600273862791),(1464,69822218365786218780942486),(1465,3579064711049474392084),(1466,945824577910268267328631742508),(1467,1878069768117198868),(1469,2072825),(1470,16711590057),(1471,1855536379099545632),(1474,1607853794636169276),(1477,4686035980413802307616),(1478,9408965508355497320607),(1479,10330573027184367370245),(1480,1148544913740849359),(1481,138553499181212),(1482,10330573045877675646984),(1483,106389051217824415679250449),(1484,314470321470415540720478142508),(1485,118210789040275),(1486,9150553435095270719608),(1487,136354073288824),(1488,869298643609600157),(1489,7932969247590541836447),(1490,60150848751903525773131908),(1491,127008023117957),(1492,15101255887),(1493,107598382910851810972803117),(1494,14905446628855839596585),(1496,38388006895680451890364471),(1497,6247232244784786599469680049668102),(1498,1153045214564835488),(1499,19949194611138482535448580),(1500,77378373745326614956466321),(1501,9334921797192467628192),(1503,26598655675505854201905160),(1504,1148524020133961863),(1505,16711606441),(1507,3456787025699210412184038061023333265229201430),(1508,421967749342159459622661963987299036446724),(1509,140753462108336),(1510,2576128490155799620174094440783916),(1511,58337423119986236008480930),(1512,7932987261437885997188),(1513,936837792733905028),(1514,869298094457921700),(1515,8449437547608159715461),(1516,828762948898250902),(1517,963862685744308264),(1519,8781650092015765151889),(1520,1148544911525945506),(1521,1720444885033402462),(1522,120410952949907),(1523,139104932520105),(1524,1139516821281816738),(1525,1153061708312854707),(1527,1720444885033402430),(1528,127008693616775),(1529,138555176222816),(1530,9445881505702812680354),(1531,13288669317),(1532,9408956494009484279928),(1533,11806488200064071442464),(1534,124824837894019089818902550),(1535,12986944728738331893789),(1536,15503843494),(1537,108202698242202934377373737),(1538,114362498031749),(1539,17114521807),(1540,936862535100989575),(1542,9150589481488032718968),(1543,9335169512214403211384),(1544,1932097572764844064),(1545,981897982156210240),(1547,7674638256169058181253),(1548,9408708775685859311775),(1549,7637744768020833730696),(1552,314470019017617729175658168342),(1553,1396149973036711967),(1554,76775054691294902970728598),(1555,257518126937683543927755554833),(1556,118211594150023),(1557,3579091737045285126152),(1558,208915598417979),(1559,963860487056687190),(1560,9150553421901131186296),(1561,1720444884831576111),(1562,15369273492),(1563,968389381894627487),(1565,9445602264933595324561),(1566,869298094457921684),(1567,140204712845519),(1568,9445881522747390484639),(1569,140751247253677),(1570,2089209),(1571,1261056276323024901),(1572,9298127387684947132540),(1573,1396146124343336982),(1574,14130777953351474946080),(1575,1022632168259496368033604354070),(1577,11363649242107862130708),(1578,30528623964068666933510163),(1579,1139516820879220884),(1580,178126320082948),(1582,9187343340453273714836),(1583,127008694198468),(1584,63477573697282085089167694072077672470),(1585,9334921799390081573009),(1586,210015244607582),(1587,26598766387507588478713876),(1588,84931724737819969954897952),(1589,1153061707037786271),(1590,108864805675144),(1591,112713231007880),(1592,139103590449316),(1593,11806488233050628382752),(1594,115462479855749),(1595,108312969494662),(1596,11806479192865621934111),(1597,1148555359436914878),(1598,10920940921525859852293),(1599,257518126310462717475057467400),(1600,140203236311206),(1601,945892580172075521807861014560),(1602,981893583572369541),(1603,886461786031288140784654999584),(1604,86871887847441),(1605,1396146124410372127),(1606,9298167939327006572692),(1607,828762948898177174),(1608,119687567288493311217205314),(1609,7637744768021773295756),(1610,1121498024256110760),(1611,13758783636),(1612,66527232196649),(1614,13134568225872583925796),(1615,981902380337037398),(1616,77378373745326066475860127),(1617,614081130122138649675026276472),(1619,1012719580189832895336810807316),(1620,4686035980413936336925),(1621,1148548762098712766),(1622,74961592138865116760277112),(1623,122060220809351),(1624,1445725307562344510),(1625,118211594346631),(1626,1148554258850832504),(1627,968374535534575763),(1628,9150553435095270621214),(1629,4612140917726900461600),(1630,74961333834901890245099640),(1631,127007552839815),(1632,13288743047),(1633,104465954168995),(1634,1148522919883980959),(1635,8228216242957416915008),(1636,13208332683068297371689),(1637,4686035998007800373303),(1638,6789217068525882196125),(1639,12986944725439058542609),(1640,106115355779234),(1641,15101182115),(1642,29319919509901364703690760),(1643,15348127970173154623520),(1644,14631444613),(1647,1945608371244236832),(1648,4686035980413466574877),(1650,37781330218940159565733910),(1651,1022421581635739802),(1652,1765480330611507246),(1653,1396163717401862197),(1654,140202431144134),(1655,1148554810150936802),(1657,4685909879623765975069),(1659,1153045213557817503),(1660,140204444491960),(1661,1035950524204638342),(1662,208919893876858),(1663,140752857964720),(1664,8449559153044570308745),(1665,4686035998006323879967),(1667,4686035996356855111709),(1668,10367493556174091345942),(1669,17114800312),(1670,1144037465621373086),(1671,309514329740854973939654590486),(1672,62870636653085369849487496),(1674,1121527164602957921),(1675,1148555359436914881),(1676,14430027926),(1677,815243901531111464),(1680,140753327890608),(1681,118210789040263),(1682,3579078226250094084118),(1684,140752589668512),(1685,1153061709118496958),(1686,10330721664664707792916),(1687,1126026915805282482),(1688,314474552489265612859512143894),(1689,1585320401054597149),(1690,7268863942938726662278),(1691,10330573045876870340637),(1692,1022613434336582954025738379295),(1693,1148544911525994658),(1694,1153061707239112879),(1695,991319),(1696,8121016421),(1697,991329),(1698,8120967255),(1699,15503999183),(1700,140203236540623),(1701,1040449725516660871),(1702,1153061707440578750),(1703,4501446954581060010003),(1704,11437553318590417379350),(1705,15369650324),(1706,8449559153044570308740),(1708,8120999977),(1709,127008023019656),(1710,1153061706232479903),(1711,15504023716),(1712,8121016361),(1713,124809201172684),(1714,118211594543254),(1715,1396149973036736543),(1716,250093207633638145530783834134),(1717,139104932569272),(1718,19647332235249081641074710),(1720,127008023093384),(1721,14093884498192558989367),(1722,1396185707164639263),(1723,2040033),(1724,14899929223),(1725,232751467765222564116929134614),(1726,2040001),(1727,26598581879521260597313544),(1729,37781330218940160975044630),(1732,16710893635),(1733,1387141674270367764),(1734,118211392823431),(1735,127006747459719),(1736,1441187619047702557),(1737,77075699519013497903227025),(1738,1441187618913443871),(1739,15503909014),(1740,15369142419),(1741,9445804952206936891567),(1742,1153061706366836926),(1743,14905446628856175190060),(1744,15101100168),(1745,2251609936497299083896645445173292),(1746,968375087236694163),(1747,15237433991633413226566),(1748,9408663734191356371094),(1751,1035947774888738918),(1752,1441187618913329169),(1753,1076486769141743812),(1754,114362364010629),(1755,8412724196295184293984),(1756,99516138307731),(1758,97020982933966261701959712),(1759,13893157000),(1760,1711437685778194461),(1763,1468229559052197894),(1765,2150190453584401461496005454520324),(1767,7932928714643804045471),(1769,1585320401457315905),(1770,66527366414377),(1772,15369691284),(1773,981897982156013608),(1775,14093884498193632993367),(1778,10330573015638220087303),(1780,633901771793504323591621427362),(1781,11363649248705133297709),(1782,869299743725289634),(1784,8264965591174996852832),(1785,9150409306713055330424),(1787,127008761045158),(1788,9445795929614452129967),(1789,9408956492908697215096),(1790,1035937327917416615),(1791,1873531533537984534),(1792,2089328377956747197197809147445270),(1793,77077433585028865186873501),(1794,26599578035236885074542612),(1795,1035945575193837702),(1800,10330573045877675646996),(1801,106115221495971),(1802,262474421489161483201370275844),(1803,5192923331154859071525899773665367),(1804,31435871735624143372476457),(1805,810733704968315012),(1808,10330613578822467092497),(1809,589329277412942559915836440584),(1810,8301791526421677801502),(1812,140752992198832),(1814,7674633752569565028488),(1815,314465182133603519358027694100),(1816,633902378470284639525328380024),(1817,1008892084880941089),(1818,60147527910078256949411848),(1819,106389051217824415813468177),(1820,13135149190224514719780),(1821,1148557008704118946),(1822,10330573033780631748628),(1824,8412471989218493407262),(1825,14093884496544365289527),(1826,4686035980413802119199),(1827,1876131),(1829,1008926177124458592),(1830,139104864895072),(1831,139103254282336),(1832,1265564827914010656),(1833,4543700508048247943509575008264255),(1834,16979878008),(1837,11806208965891655467037),(1838,1842008535035191302),(1839,1031438677770051719),(1840,11437553330685716389941),(1841,13960249479),(1842,141304223694912),(1843,1035953273654157408),(1844,14942159966418610831366),(1845,12618036868861905264647),(1846,936856487049109669),(1847,32038674262801896899411984),(1848,127008761372838),(1849,140203236532439),(1850,15503769763),(1851,37782879934618826499858473),(1852,14899929286),(1855,15503482966),(1859,1139516820946182196),(1860,12618126937555850543126),(1861,84628386437721348412530705),(1863,176480005750844),(1868,57126431012789236372529184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728058 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3be031813501cd 0x160c31e82491ab5 0xd4c054829300a6 0x25c0188929101a) (w 0xc651886cf16fa 0x224c609851f197d 0x71c41285950b42 0xc407781c916b2)) (q (w 0x4dc51886d506f6 0xd46bb80e10a22 0x138428e80128063 0x1546008012812f) (w 0x25c25484b108ea 0xc44b988590a66 0x4dc518851101c2 0x35dc01a86d506f6))) (q (q (w 0x14c02e82568063 0x25e3d780e680ab 0x22da070c56d1245 0x262077c9710772) (w 0x26606780c9055a 0x390a064c50f00c5 0x4c26f41378fae 0x1b6c1f9873482c7)) (q (w 0x5e64d788b712e2 0x1bf2124caa90bd9 0x2d6409a42578b4e 0x18c2ca80c902f2) (w 0x31140208d7d16f6 0x16c42ba87fe826b 0x5e60bc8b590236 0x24a149c4970269)))) (q (q (q (w 0xa4c31b863b04e2 0x18c1a68d7d0702 0x1b543678031065e 0x3240204093802e) (w 0x28bc3478cef1a2a 0x3423e84b30a86 0x125c24d849f00fa 0xe0404986cf16f6)) (q (w 0xcbc031834d1afa 0x229a064c6d50062 0x18ec122827117ee 0x35f41c080c91cea) (w 0xcbc031834d0126 0x24e6a386d50062 0x29842b485d50261 0x12c41388c948193))) (q (q (w 0xd3428585010c7a 0x1b540318031065e 0x358a149c4970ad2 0x125c2b482930b06) (w 0x4d46b142938d76 0x1f9a049c0930526 0xe042498c010a3a 0xcbc031834d1afa)) (q (w 0x24e04986d50062 0x121424b817901cd 0x564074819d0b42 0x2dec5f980e780c6) (w 0x19bc04b41358126 0x1aec2a08d15135e 0x25fc5f98063026a 0x35c204bcd7d16f6))))) (q (q (q (q (w 0x10209ace7104e2 0x3ec06f81790e32 0x12142a2815901d2 0x9c403e863b093e) (w 0x34543678b7b00c6 0x1b5409a847507be 0x11d456c80931afa 0x2dec07340418126)) (q (w 0x10435d8d7d0126 0x1b6c09b8d508083 0x4d603f835c81cf 0x4d444c81c50a71) (w 0x29e44b983b308ea 0x25c04980630082 0x11403140418062 0x35f40208031065e))) (q (q (w 0x2aec6c540319aee 0x10607883bf0df2 0x1161de82a30df1 0x2c6a031c37d0069) (w 0xfcc6c140938db6 0xc541f98b0e812f 0x4940958824826b 0x11dc7368ace826f)) (q (w 0xfa44a141798a52 0x9c61e78034833b 0x1bca149c525078d 0x33dc6ed429d872a) (w 0x232c712858f0b2e 0x16c25042a3886a 0xab62ba88be80b7 0x15d408d81bd1841)))) (q (q (q (w 0x350c49a42c98b62 0x3a45a6431d9afa 0x75c187809086a7 0xd7645e80348123) (w 0x24ac389873b0821 0xc764748939063a 0x24a415185770985 0x854490874b063a)) (q (w 0x202151cd7d126a 0x124430384b1161a 0xa8c38985230b8e 0x24aa151c74b0a62) (w 0x24d4151837b9a86 0x29442fb42a39afa 0x4942b7437d9ace 0xf1e5a484d4872b))) (q (q (w 0x56463a89091019 0x14c63743cf8a82 0x376c68c8475079e 0xf3e67685411402) (w 0xcb42a085a7195d 0x36445b187e91252 0x346c08188ad01c2 0x1bd40898097006a)) (q (w 0xf5e0d784350806 0xa8e1eb82a31245 0xf5e15186b31271 0x15042e48caf1a35) (w 0x15dc6c18929006a 0x44c0d783d7126a 0xc7449183f11272 0x1acc49a43d78546)))))) (q (q (q (q (q (w 0xa8c49c83d70d92 0xf3c103803487af 0x36543f58a991b16 0x248c49c80e911d2) (w 0xd2103c2a3063a 0x3841d983df8206 0x2f6a208c9230dea 0x3a40898c67040e)) (q (w 0xf5c49581b707e2 0xa8c18e84111246 0x1a84516884c840f 0x366c39142a38f0a) (w 0x177402f431d8d02 0x248c1d988ee80bf 0x1bcc37243d79afa 0xdac1268291159e))) (q (q (w 0xcec19a81f70626 0x38bc1f383d70ed2 0x248409686fd0b4e 0xecc2608031026a) (w 0x311449c8d031196 0x3a46be8923126e 0x248c0e4854102b2 0x48c406424d9afa)) (q (w 0x150423a817b1852 0x168407043d7806a 0x27c444187f310f6 0x24e446583f90b72) (w 0x35f44918937188a 0x1d3a126c24d07ae 0x53c06c803f003a 0x1e740ba81710292)))) (q (q (q (w 0xdc4534403f8f1e 0x232c49081090ed6 0x38445a6814916be 0x1fb43f8878914b6) (w 0x24a42ba8d7d1246 0x20dc2d78b5e81b3 0x34943c78209150a 0x248408d83e906a6)) (q (w 0x110c1f382c103b2 0x7242ba80d9087e 0x10440818d1b115a 0x248c498892501d2) (w 0x76601a89291afa 0x2d7c104c5a11159 0x24821a9c9290aea 0x35f4084811b18ba))) (q (q (w 0x280c4ce893a87af 0xd4c41b882d0f1e 0x7641eb8d251262 0xc4497803509a2) (w 0x15d46be89230392 0x1cc439243539252 0x3840f5843f07ce 0x7242d08d7d1246)) (q (w 0x169c3b58d7d1246 0x24dc26881d906a6 0x2fd20f5c24d006a 0xf9c6cf87310532) (w 0x168445680e11b22 0x1eec0f583711242 0xd4c2d3876b0b5e 0x7242ba83d71a4a))))) (q (q (q (q (w 0x248c4748931124a 0x76401a89291afa 0x7ae49b84d1049a 0x3ac70a8e890df5) (w 0x134449888ad01c2 0x724018892f1a4a 0x24dc2ba8d7d1246 0x311c2d0824d1252)) (q (w 0x7242ba83d70292 0x1fb45018a0d0f12 0x7640f587e90fd6 0x35f44918937006a) (w 0x7ae126892909a2 0x43c648801d164d 0x53c5af81750232 0x1e1c41787670292))) (q (q (w 0x15d40788b77111e 0x127e1d9822286a7 0x24940e483530411 0x248c1d984d11262) (w 0x24dc0f589291afa 0x311449c41eb849a 0x21ec1fc86f08413 0x169c6ed85d51196)) (q (w 0x35f449186fd1aca 0x16e4378424d8a82 0xd226ac87b07f2 0x4b468d8921012e) (w 0x42426a88cb0256 0x104449181c9049a 0x24dc0f582091afa 0xf9c3ab8034849b)))) (q (q (q (w 0x16cc6338921140e 0x248c0e48115040e 0x3a420889290aea 0x1cc463542079afa) (w 0xd406c843f07ce 0x35f420889230392 0x81c4658595115a 0xfc43b44d581d2)) (q (w 0x1fac41788af199e 0xd4c5bb84b5007f 0x15f42ca88ad09aa 0x248c0e48931124a) (w 0x3a420889290aea 0x12dc01f44d59afa 0x15d40e4835316ee 0x6840bb819e807f))) (q (q (w 0x10a421e892082ef 0x2034057817707ce 0xfc456810101f6 0x7240748931124a) (w 0xe720bbc5df09de 0xf9c0d0816b0e62 0x22b405780d9087e 0xd40818d1b01fa)) (q (w 0x13546ed85df02ee 0x248c0e482071196 0x35f407484111252 0x17cc26b81d8815f) (w 0x24c4492803f02ea 0x24a42ba89230392 0x1e5c6be80e90822 0x22b43c788370f0e))))))) (q (q (q (q (q (q (w 0xd40ec8103096a 0x35f40748923093e 0x3662448938807f 0xfc0a48109015e) (w 0x3a449485750822 0x9346be89230392 0x248a01fc1eb126e 0x2ce2057cd7d0392)) (q (w 0x1cc41b8832116a2 0x2b8459f880c8207 0x2d46ed84990dda 0x3764500847d079e) (w 0x2a540f580310a82 0x176c6ed416b807e 0x38c2a541778b06 0x35e473c880d060a))) (q (q (w 0x153a0cfc8e90dfa 0x25401a880d0742 0x12c41fc8d0300a6 0x232c6b28ac70a16) (w 0x160c0bb8ddb060a 0x376423e80b5033e 0x150454a816b1272 0xc449b88e9015e)) (q (w 0xfc0f58d7d1246 0x177c1d980d882d7 0x2e541eb88cb006a 0x17b441b878f029a) (w 0x248c03281c90aea 0x141425885a71afa 0xc9401a41778a02 0xfc0bb8936833f)))) (q (q (q (w 0x160c6ed816b1252 0x1b74573417783d6 0x7a4245833283b3 0x15d42d981b7040f) (w 0x24bc492803507ae 0x9366be89230062 0x35f44918d030411 0x376a104c8cb049a)) (q (w 0x145c583424d8b2a 0x1cc46ae43258cb6 0x24e421e83e70667 0x35f449183b30912) (w 0x8240f5824d0aea 0x24dc0b58929007e 0x10a41994353815e 0x122449c83531242))) (q (q (w 0x15d46be89230766 0x82405781eb049a 0x5ac4948937007e 0xacc0e68c9286a7) (w 0x4841a4888d0552 0xf9c66289210d72 0xccc081872107b2 0x24c4492867f0e62)) (q (w 0x8246be892311d2 0x40c3b582068207 0x15d41a9803507ae 0x35f44918925049a) (w 0x5dc018892f03d6 0x24dc01f816b1252 0x311406c403f815e 0xfc07089290aea))))) (q (q (q (q (w 0x35f449b816b015e 0x70c3558b0e807f 0x31aa057c3b10e6a 0xcfc14040d98852) (w 0x82c01a40e184fa 0x5ae1a180348207 0xd20bbc3470069 0xd1401a41eb842e)) (q (w 0x8261b88034840f 0xd2105c3cd0069 0xd2c01a42178692 0x41e1978106849b) (w 0xd207fc0ff0069 0x41401a40fd81fa 0xcce19f8034820b 0xd219fc3790069))) (q (q (w 0xdbc01a42118422 0xc8619080348687 0xd2191c3230069 0x84c01a43458792) (w 0x86610c80348427 0xe1a10dc21b0069 0xcbc1c14347865e 0xd2e19783808693)) (q (w 0x89210ec32f0439 0xcbc10f4225865e 0xd061a08034843f 0xd21a9c3db0069) (w 0x2b2c01a436f9676 0xde65a1803486e3 0xd21c0caed0069 0x2d4401a4383955a)))) (q (q (q (w 0xac61588034870f 0xd21cec3cb0069 0x2f5c01a43c997b2 0xf3619783e28797) (w 0xd207cc0f90069 0x315c01a43cf912a 0xf665ea803487af 0xd21edcca10069)) (q (w 0x28c401a43e3987a 0x10f666680348823 0xd222bc4570069 0x34d401a44b59112) (w 0x13566dc8034896f 0xd226fc32f1aa9 0x364c01a417b82f6 0x5be0b780348a1f))) (q (q (w 0xd2288c9590069 0x29ec01a452395ba 0x14e64d080348a67 0xd22a6ca890069) (w 0x1bac01a435986b2 0x108e21180348a9f 0xd2099c32f0265 0x1b4401a41398272)) (q (w 0x15f61978e1a8adb 0xd2091c1230069 0x2f0401a45ab9516 0x1036197840c8b8f) (w 0xd22f0c6870069 0xcbc37740398072 0x57e197815e8bef 0xd216ec2dd0069)))))) (q (q (q (q (q (w 0x323c01a45f9979e 0x18c61978d008c33 0xd21e8c3d10069 0x251401a41118222) (w 0xcbe19784e48c77 0x26b201ac0e10069 0x252c4d340e18d92 0x1a1e36d8abc89cb)) (q (w 0xd161918345042d 0x1d3a34cc575123d 0x62c1dd803d0136 0xf607a8335028a) (w 0x1a7204dca0f1b81 0x394447640f581d6 0x3d62ba80f5132e 0x238234ec6a90725))) (q (q (w 0x280c0848df30e06 0x21dc38046a7945a 0xec43558a330ed2 0x1afe23e8db48d67) (w 0x165c2c78ba9002d 0x334c0068bd28da3 0x1b442988ba90026 0x158a368c58f0b2e)) (q (w 0x28b450187d110c2 0xa861508baa8ac7 0x1c82048c5290121 0x15a2372c6ed0ba6) (w 0x1b444ad46eb94c6 0xc541d88d6c8ddb 0x1bc662289b08ddf 0xecc1d8835b135d)))) (q (q (q (w 0x14d46d9879e86b7 0x2a643f58db1112e 0x24a40fb821d0676 0x95412e862c8df3) (w 0x1da44ab833b090a 0x211c43b86930886 0x26bc5bb82630fd6 0x187c30086590e0a)) (q (w 0x11ec01889a715ae 0xcc37c425586b6 0x24a401880e904aa 0x1be623d835b0d9e) (w 0x30d4003802d1c0d 0x11ec01886f9065e 0x147424a89568df3 0x185c41584e90026))) (q (q (w 0x30d435d85430436 0x1c0e23d81231aa6 0x26bc0778e8f1589 0x187c36786590e0a) (w 0x1b54104833312b6 0x1c0c1ef88b70376 0x268a381c47b086a 0x6ec0e488b70b36)) (q (w 0x95636782550e27 0x24a43b48bc30905 0xd6c131825510ee 0x1c144d78d7d12e2) (w 0x11ec30f86cf0cb2 0x17dc270894684ab 0x9d470384b3095e 0x22da1adc6d50062))))) (q (q (q (q (w 0x1c4c37c44838b36 0x35f44b8835b86b6 0x956074825508f6 0x25c412a835b1869) (w 0x25c4381847b1afa 0x8bc58e42559afa 0x1be6109861e86b7 0x1c0e39c82fb08a9)) (q (w 0x25c20d5c1ab1525 0x35dc4d647059afa 0x1c566be89ac8e27 0x1b0c32184e5154d) (w 0x1c6636384e59252 0x35044d342fb85f6 0x253c4d147238cf2 0x2694364857908f6))) (q (q (w 0x25c439c86790e46 0x38636180e08e47 0x3842bc8bcb1345 0x25c439187390616) (w 0x1c8e39c86a281c3 0x1c962bc85311345 0x235c41b878f1d15 0x327c0e385d70be2)) (q (w 0x144c29a8529112e 0x2622395cd9d0b4e 0x1c9c39589a30a5a 0x139627286cc8a5b) (w 0x1ce4392852d0836 0x1c62296c92912b6 0xbec39287230d02 0xbec29687228e33)))) (q (q (q (w 0xbec34084e485f7 0x3864b880e10e32 0xdb217dc5791ba9 0x1c544b880e1042a) (w 0x165c64f40e192e2 0xdb60ea858f19ee 0xdf43c980a1135d 0x235c1cf840314fe)) (q (w 0x166c45b82d306da 0x26b436485791346 0x2864ad88ff1afa 0x30ba1b6c6c3118d) (w 0x1b1c41586430436 0x222c09184a900ae 0x268c1b6860908f6 0x1c5449485790e4a))) (q (q (w 0x4e60ea81388437 0x35f44d6821b0d91 0x1692050c9b10142 0xefc5bb421b89c2) (w 0xdf628f8c0886db 0xe7e0d1805b0369 0x16946b1866103c9 0x22842d881c083cb)) (q (w 0x1b3c4f289e31182 0x14d434686930e42 0x6f41df85f48383 0xd9c4f188c112ce) (w 0x7dc13a826d0daa 0x15d403281c116d6 0x95612a89ac8383 0x25cc4df8b8b12b9)))))))) (q (q (q (q (q (q (q (w 0x31145e183bf0372 0x26f445c88991afa 0x14c412a81c11376 0x37c2b7894d0a6a) (w 0xac08380810afa 0x160c2c985871aa6 0x14d428e81e50a86 0x12bc25484e10a62)) (q (w 0x164c0f240df88f6 0x8720e0c98f0b3e 0x33fc62180330616 0x16642bf44e5959e) (w 0xfac0d088d68a3f 0x260c4d4843f07ce 0xfae3a5894e8343 0x21404181a112e2))) (q (q (w 0x36c0dc814502ea 0x11ac44b8d9901ba 0x190c49486bf00fe 0x1e343b387eb0d8e) (w 0x14244478b77134e 0x327c1df8c5f0a0a 0x391c16988b7135e 0x1942c7853108f6)) (q (w 0xac04041a19116 0x17fc31881db1aa6 0x14c423d8cfb07d6 0x1a8a0dcc74b1116) (w 0x682062c5ff018a 0x165c6a1851f1a7e 0x354a0d0c0df129a 0x11ec03e802b0c62)))) (q (q (q (w 0x1c7c5f189be87d7 0x169c67f869f0cde 0x147e139821c8a0b 0x1f1c51685050552) (w 0x2b3c27481f7166e 0x15f437e85830b4a 0x26f46ec84a507d6 0x1b4406f88b90382)) (q (w 0x1bf2154cd430342 0x9f2274cdd901b6 0x24b44ae828306be 0x26fc36d86c70082) (w 0x1a5c34686930dca 0xcc30f86fd0cb2 0x86c2c184e90996 0x26f445c82a90966))) (q (q (w 0x376436884970382 0x11ec7238d430342 0x32e44b341a181be 0x1b6c04d80410b72) (w 0x26ec46089e5037a 0x1a4c36786e513c6 0x144c37e86590d1a 0xcc3ba84b30c3e)) (q (w 0x1b446ec847b0056 0x1042be856a8083 0x1fe2020c5411bb2 0x1392154cacf03ee) (w 0x60c0a2435f8e72 0x1e340b880af0307 0xd7c3e7879912fa 0x17744708b371496))))) (q (q (q (q (w 0x6f41548071188a 0x2b3c0fb8dd901d2 0x86c25980650b4a 0x11ec36881c10b06) (w 0x5e410e42a9877e 0x2b3c62286d50e92 0x230415489ba82f3 0x12cc016817913c6)) (q (w 0x160c2d2821b159e 0x1b4424b81c10082 0x1060d080df08f6 0x5e625e8b310941) (w 0x1a7c43b865904c5 0x87459b82730ed2 0x141c0dc879f12fa 0x128425283eb1726))) (q (q (w 0x10406f847b1c0e 0x6844f181f71182 0x354c0f78d2e8383 0x25440f285430b0e) (w 0x37c0bc81c10926 0x1a7a0bcc0410342 0x141c703879f0a3e 0x1ba40998b9f0066)) (q (w 0x5e42c986d30cc2 0x6844d680df08f6 0x11044f240338082 0x196417086950126) (w 0x21f457c88e08127 0x2ddc35989e50332 0xefc07887370bfa 0x314049808082f3)))) (q (q (q (w 0x25f40dd81790d46 0x11ac0dc857d01ba 0x14245c985071aa6 0x1aec32c84a507d6) (w 0x381c67d84a113c6 0x357c6388ad70c3e 0x391c46089ad0066 0x1040d080df08f6)) (q (w 0x198439e869a8067 0x12942838d771726 0xcc0188e070942 0xce23d80df0082) (w 0x1dc432888b0b49 0x354c369832f0d76 0xcc003815f0bee 0x147472f400788f6))) (q (q (w 0x15140b184df08da 0x2c02019c47b1c8e 0x2662020c0130a3a 0x9d436b80939a86) (w 0x185c29a86930102 0x216425784a915ae 0x354c07d846b08de 0x1042cd8e470066)) (q (w 0x11ec00385a10b2a 0xcc1f587748067 0x1e23d80070b2a 0x58c020854f0989) (w 0x16846a985950d76 0x1c0918e4707be 0x14c40f2403388f6 0x11ac25f84c50952)))))) (q (q (q (q (q (w 0x11ec00381231c8e 0x14a473140dd8066 0x1aec20840418082 0x10406e40df8a9e) (w 0x37600380df08f6 0x22e44b98ce112b9 0x16c4438d43137a 0x34fc050405b83c6)) (q (w 0x16c43be405b80b6 0x24d44b38575037a 0x95446089d11376 0xcc390807100b6) (w 0x3a42c9858f098e 0x398c29a85870b12 0x187c1998ba50c0a 0x132c65786bd1aa6))) (q (q (w 0x160c0918e4701be 0x3742a1847b000e 0x286552862e80b7 0x259c5a6822f0f0a) (w 0x23044e889bb126a 0xf9c5fa415f84aa 0x1e142d88bfd00e2 0x15dc08d8d2d0ffe)) (q (w 0x25846b0892082c7 0x58e242839f02c6 0x24ac4ae892d1c31 0x12142bb8163136a) (w 0x24a43928dd482c7 0x19bc0af8163134e 0x8641998ba500b6 0x163c26380330c3e)))) (q (q (q (w 0x14d42c48d5301d2 0x181430086bd1cc6 0x391c06f84cb195e 0x11ec00385830246) (w 0x16e24280dd0a86 0x1c920afcd4311f5 0x57e0af81638aee 0x15d436d85b10bd1)) (q (w 0x9544f189bb13ca 0x1964346872102be 0x161c2c9858f00b6 0x32bc3028e630a26) (w 0x48c72380df0996 0x150c23d80070b06 0x20c45a6405b81ba 0x259c2ba81bd0be6))) (q (q (w 0x57c12a88c11376 0x1a4c30f8333174a 0x3a42c7803300b6 0x1af473185131aa6) (w 0x37c2658caf0c0a 0x1c2c181231c8e 0x16e06e854308f6 0x1b5434983330c3d)) (q (w 0x1a5c01a415f8d9e 0x15c030805b0df2 0x37c2658e6302be 0x150c6a981231c8e) (w 0xd623d800701ba 0x66464481b51131 0x337c496405b8346 0x1860a786cd0f1e))))) (q (q (q (q (w 0x5e6289805b02c6 0x15d402d8b531c41 0x95448089bb1142 0x1dc029805102f2) (w 0x57c01a84af00ca 0x163c0198605195e 0x16242c18d5301d2 0x398c29a85130a86)) (q (w 0x391c06f80dd0996 0xd623d80070246 0x146037857516a9 0x16e24c8b0d095d) (w 0x24d44d681bd00a1 0x14646089bb1142 0x57e24d83991b1d 0x5e60d1845d16b1))) (q (q (w 0x24a444b806f00c1 0x58c47d81791a8a 0x1b5c02d805102be 0xd0434b868d0d26) (w 0x2b5c30b82130666 0x398c2898535006a 0x132c6a980e90b06 0x37c06e858f0a86)) (q (w 0x391c00381230066 0xb84571400788f6 0x1334630804c8067 0x280c2d8811b0992) (w 0x177c6554035945a 0x1c1c341839c809b 0xefc0788e0480a3 0x1d41be405b837a)))) (q (q (q (w 0x329c0348e5c80c3 0x15d42de869881bb 0x280c2d88a6481bf 0x1cdc6a6415f945a) (w 0x1b4469f892882c7 0x35dc49a419986f6 0x2dec01f41a18332 0x6844958199126a)) (q (w 0x13cc1d983c6807f 0x2ec05e84428333 0x2f63bb82a68177 0x11920d0c3fb1455) (w 0x2a520dacb8f0eb6 0x1b46bf41b98056 0x8c40da41c181e6 0x78e3f9878f0f66))) (q (q (w 0xfa070c0e11361 0x9c412641e58506 0x84e3a183d083df 0x14e210cc8bb0ea9) (w 0x956716850f1a22 0x1c02139c6db0789 0x2adc01f4283877e 0x2e4435a8d168553)) (q (w 0x47c3e8432f8bb2 0xcce00389b2823f 0xd062ed85d50edd 0xd7e2cf85930609) (w 0xdee39c89f508b1 0x33e21bec9ed1451 0x6ec2ae43998412 0x7240d788d8873f))))))) (q (q (q (q (q (q (w 0x38ca1e3c12d078b 0x72444c43d18392 0xc841e4843c87d7 0xf3c06343c99206) (w 0x10f428880ab05a2 0x7ac046842506c6 0xf246f880ff0796 0xfac0e489030642)) (q (w 0x68c2cd83c5038a 0x31e0d788e08157 0x22da07fc1bb1181 0x6ec44e81eb9a7e) (w 0xe7e05583d1073e 0xe7c07f8d7707a1 0x22741e840ab8156 0x82407f81bb03d6))) (q (q (w 0x26ea0f5c59b0156 0x7ac05582090d8e 0xb74496439f8392 0x7ac4dd839f1b6e) (w 0x2ac10483430392 0x390416e88dc83d7 0xd0c0d7803f0c86 0x2ac10481eb018e)) (q (w 0x8240f580c70d8e 0x249c21840ab8156 0x15a2063c28f1986 0x26fa0d7c54106be) (w 0xb762bc81eb8da2 0x21621cfcd3f12b5 0x266442a82fb0da2 0xb6217dc03f16f6)))) (q (q (q (w 0x11bc1a682fb092e 0x35dc69f899885b3 0xf2636882fb9056 0xf241e5cd4310b1) (w 0x10c673f8906879f 0x311458244418d8a 0x11a42a083c3052a 0x20ac1e789150dea)) (q (w 0x2dec48c43c388d2 0x11a41e789150786 0x35f436589988787 0xf0c1e488590aea) (w 0x21646a283c288bb 0x78c42144658792 0x198c0ff891318aa 0x2154414899311e2))) (q (q (w 0x119448a8031188a 0x202c22e88f50392 0x2054234847108be 0xf0c1e488590aea) (w 0xf242b9885888bb 0x311448e44658786 0x124e2348465122a 0x129641a899311e9)) (q (w 0xf2442c8bc31afa 0x215422e803f0786 0x11a423289150062 0x311448a445d8926) (w 0x119648e890b120e 0x35f401f8bc30949 0x216401888550c82 0x11941e188150792))))) (q (q (q (q (w 0x266222ec46908ba 0xf0c2ba845d0d92 0x384a1e1c3c910b2 0x11ec1e143c986fe) (w 0xd1c6e780c68787 0xb645bd88f11332 0x15542cc88590b0a 0xfc14a81f103e6)) (q (w 0x3952063c3c303ea 0x31e41380c7139a 0x12a4248859f099d 0x3dc42c85310b22) (w 0x7d45bd89990862 0x7c641385550786 0x133c240842d1319 0xa54147859f15e2))) (q (q (w 0x35dc42c41f38e7a 0x7cc4148993051f 0xc45f38855106a 0x7c441589cd122a) (w 0x31e41388f5018e 0x166442c83c90125 0x2a52049c827018e 0x34fc4e68585020e)) (q (w 0x166442c83c303ea 0x24520f8c16d007e 0x24c1ea81f11afa 0x1612049c0c7104e) (w 0x16641e540c794aa 0x35f445a41f1904e 0x12fc26584c503e2 0x2dec45a41f18126)))) (q (q (q (w 0x132c25f88271a7e 0x41a0f9c093098a 0x144c66a41f58b46 0x2a425480650b4e) (w 0x3dc31f8daf114e 0x31c01f8423102a 0x11ac2378a9501d2 0x72425f84cb098a)) (q (w 0x24c5bd89990af2 0x7c4412859910b2 0x7cc41588270786 0x24c0fa8a948127) (w 0x209c1e181f31056 0x31e2e583408127 0x59a07bc1c507d5 0x193c2064167852a))) (q (q (w 0x7d60e8893c83e7 0x18ea14ac5370719 0x106c38142d99d0e 0xe3619085f88683) (w 0x290206bc8ab01ad 0x15d45d843c98c96 0x16620f805887ab 0x3121f5c7430e15)) (q (w 0x1c2402840c58a6e 0xbc622582f080a3 0xfa17fc2ff007d 0xc0c01f43018602) (w 0x836106803e8607 0xfa081c103007d 0xc2c01f42f385e6 0xdde1bb803e8617)))))) (q (q (q (q (q (w 0xfa1bfc37f007d 0xcfc01f437386e6 0xc36186803e867f 0xfa17bc2f7007d) (w 0x9bc01f42f585ea 0x1fe03f803e84df 0xfa03cc079007d 0x1dc01f407380e6)) (q (w 0x846108803e80ef 0xfa1a1c343007d 0x8f401f423b8476 0x8fe11f803e847b) (w 0xfa122c245007d 0x83c01f42438486 0x1f603e803e841f 0xfa135c26b007d))) (q (q (w 0x9d401f426d84da 0x906120803e84eb 0xfa031c063007d 0x9e401f427b84f6) (w 0xa06140803e84f3 0x92a01fc27d007d 0x94c127424b84a6 0x8861298220849f)) (q (w 0x87a10ec2530439 0x94c1c2421f84a6 0x206129808084fb 0xd221a3c253068d) (w 0x94c1a5434984a6 0x3d60e480f484a7 0x185c30d82b50439 0x2a540748b54843b)))) (q (q (q (w 0x31b21a5c5790786 0x144c1a5438580fe 0x71c25784a900ca 0x27643b7838510be) (w 0x132c25f846b0786 0x9ac36a434b898a 0x1c40a43859332 0x106e5f58362881b)) (q (w 0x18da206c6450819 0x11bc33c890b08d6 0x11ac61b441f9052 0x2e2c46488d5106a) (w 0x108e04980951c8a 0x1cc40e483b31052 0x10b66be86cf104a 0x1b4442c85791332))) (q (q (w 0x24a218c5410126 0x41c2cd8859085a 0x10b62a083c3152a 0x2664218840d0d99) (w 0x1c220440d885a 0x266421885550696 0xda21a5c40d085a 0xafa206c24306e6)) (q (w 0x9a6134826511d6 0xda4229823b1741 0xdcc0968415156a 0x34fc41542bf869a) (w 0x10b66be89990696 0x116a17dc34b05f5 0x2d1c510443186e6 0x10b44124441838a))))) (q (q (q (q (w 0x332c6228828885b 0x10b41bb883508b7 0x20ac04982fb10b2 0x6d222ec6d50696) (w 0x20a43f5878700d2 0x7fc3a08c45163e 0x117c22e821d102a 0x15d423783c31016)) (q (w 0xecc0e4834b1056 0x24c17d8859085a 0x3b459382e6843b 0x7241d989f901e6) (w 0x2662173c97b0582 0xbec42c821d1a8a 0x31210ec34b1056 0x36cc254808119f6))) (q (q (w 0x20fc29880630966 0x1d14018821d0786 0x35f422d88248103 0x20442c40c58126) (w 0x15b2040c555018a 0x3160408835043a 0xa441b8824f0709 0x1c74379829d06c6)) (q (w 0xa2423684cb0d82 0x82406287470e62 0x11bc04088350642 0x266401880930dea) (w 0x18c36a4081843a 0x3164cc821d0127 0x3140038585051d 0x20610e89990102)))) (q (q (q (w 0xf2a062cc331cdd 0x20210ec0810da2 0xc2c0f24289879e 0x52c0108336851f) (w 0x369410e402181e6 0xaa2016c02d04ea 0x35f44bc421d86e6 0x2dec4bf429193ae)) (q (w 0x38e41f5429d9afa 0x24546cb86b713a2 0x7c217dc007138e 0x12ac06d802b00a6) (w 0xbec4898471152a 0x11520f8c1ff13c6 0xbdc14b42fb867e 0x168c4f1434b8606))) (q (q (w 0x7ba1c2cd0306e3 0x83413c41ef87be 0xa245d38e668787 0x26f21e5cb9b025e) (w 0x3c445c85a313e6 0x6b42b481450b4e 0x1fc09888990a92 0x3564258806500ee)) (q (w 0x1f6c3ee878d1106 0x257408488d91aea 0x4ac30382888263 0x26cc1e58131024a) (w 0x4c66ac89b28257 0x6b60768319066d 0x14a428e85830edd 0x33b43b743378952))))))))) (q (q (q (q (q (q (q (q (w 0x246c4df8c07079f 0x2f44063895d11b2 0x169c19b847d08ea 0x29cc6cb880f092e) (w 0x15dc4d185411206 0x10c219bc579000e 0xcdc36343eb882e 0x2162218c9bd085b)) (q (w 0xc1222dc17b0246 0x346405a83290b16 0x2f4416d856b10b2 0x32cc481847d08ea) (w 0x16543b742db8a82 0x268c603845d8b42 0x31144dd445f8aee 0x18f222fc45f08cb))) (q (q (w 0x12aa234c49b048a 0x1dbc2cf84750436 0x152a10dcc0719da 0x67c6468497016a) (w 0x2a3c0b7800713de 0x240c208821b0932 0xf3a10dcc070a82 0xf3e60384750946)) (q (w 0x11ae24c80531a31 0x1b1c62283371375 0x26f2236cc451376 0x11b6603846d13de) (w 0x86c03b83cf08b5 0x26ea10dc45f08da 0x86c62280070262 0x268c2bb84648437)))) (q (q (q (w 0x1474433421b8436 0x77c21984c7079f 0x6bc2358c290ffa 0x167c2d584550512) (w 0x168c4a9821305b2 0x5ec2a0821b1206 0x117e67e8206835f 0x26ec00386211ccd)) (q (w 0x49442c446d8c9a 0x392a237ca6b0ade 0x5bc0cf8a910b12 0x11bc42c845b0922) (w 0x11be0bd890314d6 0x92a16dc2db08b5 0x3004714805505a2 0x6bc3fe833f098e))) (q (q (w 0x2a424b821b0ca6 0x268c4b98d9703da 0x26d401889bb0aee 0x3f406441af88da) (w 0xa0422f876f00ee 0x308c11383131802 0x283419f830b0ea2 0x220c43e86450fba)) (q (w 0x26f436d89f30d8e 0x31c46c8403035e 0x125c2a0821b137e 0x1c4d980a90b4e) (w 0x268c4b981ed12ba 0x26d401889bb0aee 0x15422d40c988da 0x125c06484c108ea))))) (q (q (q (q (w 0x26ec2bb89a31b2e 0x15623689b50062 0x14a428e80c70ff9 0x365c24b80a90256) (w 0x26ec003821b137e 0x15602a89731afa 0x3592064c0071ccd 0x1dbc182851d0796)) (q (w 0x154064412b9206 0x1564b98d7d1376 0x268c2bb8d7d1375 0x399a02ac97300aa) (w 0x11dc56c40c99b2e 0x1dbc1828dbe835f 0x2dec4de424b9206 0x2e94691808085a3))) (q (q (w 0x41401b83808797 0x86c21789be806f 0x8c45c438180aa 0x147429a845d1132) (w 0x1fa43aa84850962 0xd5c3ec8a051096 0x26fc1f9822f0c82 0x257408d80550436)) (q (w 0x1c4d986030cc6 0x24c01889b51346 0x14d402787548047 0xbb43ec88991096) (w 0x8bc32080bf06ae 0x25741f986d500c6 0x15410d89bf0cc6 0x13e01889b50c06)))) (q (q (q (w 0x14d41ab890d0961 0x1b54031822f0c82 0x26d4301804f01ee 0x198c4ae83f30062) (w 0xccc02a821b137e 0x92c0e68466809f 0x226c17082ed1132 0x15410d89bf0c82)) (q (w 0x92a05fc031136a 0x185405f89b3035e 0x50409f811311b2 0x198c4ae804f0212) (w 0xb42011c0230126 0x198c4ae80230702 0x32cc00382da8047 0x164c125404f8a82))) (q (q (w 0x26ec2bb89a30b3e 0x32a44de40bf8046 0xfcc45c83d1017e 0x15dc4d1804f12ba) (w 0x86c4df80231376 0x14042c040bf80aa 0x15dc4d18541101e 0x8c4dd80bf08ba)) (q (w 0x2fc1ef8dd91cce 0x8c4dd85771346 0x35b409e8b0e8047 0x86c4df80bf87e6) (w 0x4f6011831500aa 0x15409e83b305a1 0xb4209ec9bb0046 0x28a43ea8a9903c2)))))) (q (q (q (q (q (w 0x26ec09e813f0286 0x15410d89bf07e6 0x168c4de413d8046 0x4fc1e88abf0283) (w 0x8c02a821b137e 0x1bbc57241af827a 0xd7c2b7810905b7 0x86c4df83f31206)) (q (w 0xe060d7802300aa 0x31c46c811305b5 0x26fc1f9859f0702 0x6bc01180550436) (w 0x4f6011813d0862 0x2520d7c42d0045 0x1b541bb8cbb13ba 0x26fc4db80071366))) (q (q (w 0x15ec40380550436 0x4f44ae855505b7 0x26ec01180550766 0x4aa0d7c9bd035e) (w 0x15042cf80070b26 0x4f44ae8b7b1376 0xe061bb86d48257 0x92a095c12b035d)) (q (w 0xf141e3861515b6 0x15409e895d0256 0xc440798dca8257 0x1da4439833b113e) (w 0x244c3168843013a 0x12cc2588471090a 0x211c6d888990a6a 0x7fc3208b1f0fd6)))) (q (q (q (w 0x26cc36d83b30c06 0x261c5bd8007137a 0x26fc02a8023136e 0xe0401889b50436) (w 0x4ac4d185771376 0x1062fb8040827b 0x257408d809705a1 0x86c4df8055027a)) (q (w 0x4ac4d185771376 0x7840a041af8046 0x2a640d7814307a2 0x4f44ae8e610faa) (w 0x86c4df812b1346 0x6e2011c0550046 0xb6c4ae402f805e 0x216409183d10ee2))) (q (q (w 0x1b0c2aa821b137e 0x22e41dc8023005e 0x128c2d089bd00aa 0x346430a830516f6) (w 0x11ac42c8903024a 0x3092091c023005e 0x150454a80a301b6 0x36e2518d188147)) (q (w 0x360c092c1411171 0x26fc46c83f90dde 0x257402a83c50212 0x48c05180db024e) (w 0x11ac42c89030436 0x2bfa095c023005e 0x1f7436085a71106 0x128c5ab80b51cf2))))) (q (q (q (q (w 0x25740958093000e 0x28c06d812701c6 0x216409188d907f2 0xc44da802f08d6) (w 0x15410d89bf1206 0x9d2017c5410046 0x28e25b821704fa 0x2544de805113dd)) (q (w 0x26fc1f98903078a 0x1461d080550436 0x28c02880c708dd 0x129c23a80fd033e) (w 0x10d40bd845b10b2 0x1461a6802300aa 0x492051c315017d 0x2fe02a83b30762))) (q (q (w 0x2bcc363825d00fd 0x4fc0a180f714fe 0x8c02880bf0146 0x26fc1f9802f1376) (w 0x322028c0550436 0x4c403e8859024e 0x8c028895d000e 0x2932028c02f1376)) (q (w 0x8bc321889901ee 0x25741f9807700ea 0x352c02b89b51a46 0xbc4dd805100a6) (w 0x15410d89bf0a82 0x93a017c02300ca 0x49c6d2836505aa 0x15dc72740518652)))) (q (q (q (w 0x15e4de802f1346 0x156430186410c59 0x220c0038d731366 0xd5c3ec87dd1096) (w 0x26fc1f9811b045e 0xc44da80550436 0xbc4d185771376 0xf4421f40a380ae)) (q (w 0x2164194886d1ca6 0x2264113807500f6 0x1fac3d68db104ca 0x19432081ff163e) (w 0x236401889b50046 0x257433183b316c6 0x268c2bb89bb0146 0x26fc02a8057005e))) (q (q (w 0x8a02bc3330436 0x24a051c05700fe 0x15dc08d89bb012e 0x15c01789a301ee) (w 0x15410d89bf0146 0x18c6b585aa8127 0x21642d188b90dde 0x3dc08d807700fa)) (q (w 0x24c4de8d3f1376 0x268c011805507e6 0x15c10d89bf005e 0xe044dd40238146) (w 0x15c01789a30aee 0x792011c02312ba 0x31144df40558606 0x24e01186c880af))))))) (q (q (q (q (q (q (w 0x90c14040a39376 0x31e3b68408817f 0x157a064c3ab0e51 0x11a06dc56109f2) (w 0x202001c00301da 0x29e05380ad0ea6 0x28dc5f1862b0c39 0x1b6c3018b990e22)) (q (w 0x1974101860e81c7 0xef432e8b850247 0x183c19886fe824b 0x1ab4354883b141a) (w 0x4ae27f89e8824f 0x4ac2928afb0ae1 0x35c02e824e8257 0xc2c6688307072e))) (q (q (w 0x17620b84550682 0x82c3cd823b0719 0xe74270831c81af 0x4c637386670856) (w 0x12ca02ec37300b9 0x83401f413d80fa 0x1dc120821c827f 0x50e33c84688283)) (q (w 0x9ea0d7c5b3023d 0x8ec20d41b98206 0x1c58141e18d02 0x92e1e68340841b) (w 0x37da12ec0071395 0xabc31c42d5847e 0x4c0068288855f 0x41c64b400d802e)))) (q (q (q (w 0x173c00640138652 0x171400640178b1e 0xb6e2cb8d290b9a 0x3218ec7dd16ad) (w 0x1c9c2e283318b2e 0x142c2f2433382c6 0x17fc2278b15002e 0x40c1b743418b2e)) (q (w 0x9040978618871b 0xd4c1c6412f8686 0x7cc4ed43538686 0xe36056800c83e7) (w 0x57436f831b0721 0xbbc3e187910eda 0x1740f08ba082bb 0x40c02a405d882e))) (q (q (w 0xd84155827880ab 0x199437581e483c3 0x174c2a387e3041e 0xc2c2978cff001a) (w 0x1dc128420f8e72 0x32128c1e504f6 0x107402f8c6b1386 0x1a9202fc7390a5e)) (q (w 0x14d403f80cb0572 0x17c10780b303be 0x2ce39c830b0a5e 0x3429a85d703bd) (w 0x34f427186a31796 0x115c3cd83e10d02 0x9c44a987390a5e 0x1b94197800c8197))))) (q (q (q (q (w 0x32107c6790e72 0x30fc39681310dca 0x1dc03e841e8263 0x23c18080d084f3) (w 0x8fc14042ab839a 0x138c107428185ee 0x83e18587390cf2 0x291c2d6834b1621)) (q (w 0x2c2c33c85d10ec2 0xd2c0dc42f78e6e 0x90c1b18421153e 0x1ee20dcc3210686) (w 0x97e12f83fb07fe 0x31a180c5d70019 0x31e1ab83550636 0x19e469582af1651))) (q (q (w 0xa22157c5310e6e 0x16bc71b431b80ea 0xe462c9800c865f 0xa221cbc59f187e) (w 0x2e00a800b0022 0xc12008c579005d 0x5600585950b42 0x540cf854b1919)) (q (w 0x15a405a8a8f02de 0x1504003817b195e 0x2c6200ac00b072e 0x19e463d8cab05aa) (w 0xcdc364402f8016 0x543638397041a 0x1ce41f540158152 0x83610d86c882df)))) (q (q (q (w 0x61a00ac6d10029 0x8320c3c475092e 0x5600a85c91a86 0x734233838d019d) (w 0x3210dc30d041b 0x390c12c42d58a4a 0x2fa219bc64f0c96 0xb34203438d8476)) (q (w 0x220c64184fc859b 0x22821e3c837109e 0x86e5cf88fd0436 0x138a12dc11304b5) (w 0xd9411d826f0d12 0xc5412d426f86d6 0xa5c193836484b7 0x321b2c00b084a))) (q (q (w 0x35dc02b43cd8baa 0x9fc5b48db080af 0xc4007805084ff 0x146658843e801f) (w 0xafa1f0c3bd1509 0x237c13442bf839e 0x2a6441d8a0d0f62 0x2a12134c7870f16)) (q (w 0x211450483ab07fe 0xfae08984bb1cba 0xfac72e83bd1089 0x22d21f5c1130976) (w 0x10266b2856b0b1a 0x4b417f82f306c9 0x303215fc373057e 0x32f20c3c0a9030e)))))) (q (q (q (q (q (w 0xd7c179cb9f0c0e 0xbfe005859f0b26 0x1e343d081530079 0x1f543ed8d7b1532) (w 0x6f46ba85b90806 0xf6089831501e2 0x238401e839713c9 0x271c4cb89d705fe)) (q (w 0x2143a7403d800e 0x54c0a2801d1792 0x44c119823507f6 0x322c6b3817102ea) (w 0x28143c6876711c2 0x27943e387cf00be 0x278c1df86871466 0x265c4eb8315007a))) (q (q (w 0x230407881bd0616 0xe3422a401d8016 0x4b420a805f86d2 0x17a042c00b06e6) (w 0x1ba202fc00b06e6 0x17c6f686690256 0x150421a8e650616 0x1c24149412b8016)) (q (w 0xf0a0a9c00b0dd2 0x54c22a8ded06c2 0xc2c0958b9d00f2 0x2c21a8e6506e6) (w 0x10d4732808503be 0x2c1b98bbb0616 0x8ec6f68de880f3 0x14d403f821d0a7e)))) (q (q (q (w 0x21600583730616 0x4f2059c24b0165 0x22d45cf8a8f08ea 0x28f430a8d190652) (w 0x15041b9812d1746 0x69c3da412b8016 0x5d42da815709ae 0x1e74516840502e2)) (q (w 0x21dc435809b1a0e 0xefc6e086db0b72 0x2794059816e8137 0x50409588e10136) (w 0x259c1b9807913c6 0x265c4eb89d1003a 0x3c44dd81bd0616 0x61c00ec00b1182))) (q (q (w 0x77c039802c80f3 0x90c05f8bbb04f6 0x26e005830b06e6 0x1e404d803d12cd) (w 0xf600e88c11376 0xb419c83130acd 0x90c05f827b03ee 0x1da46c5896706e6)) (q (w 0x278c1df8dc110ee 0x7410789e5007a 0x7618588c101e2 0x2b046c5402d8b46) (w 0x16842ca800c807b 0x165418282f280f3 0x4fa04dc00b0b42 0x26c00e40b380fa))))) (q (q (q (q (w 0x4ae60380788137 0x26c470844913ca 0xb44f1801d1376 0x1ce4107805c805b) (w 0x32b202ec00b06e6 0x150425e8d0d0ea6 0x131c2488c848137 0x4f63a9807d08fa)) (q (w 0x20420480fb196d 0x150404d813d173a 0x259c15f805d0282 0x1ba200ec01d005a) (w 0xecc5c5402d987e 0x17b40cc85f280bb 0x1e3c50687f1106e 0x9ba040c7870f1a))) (q (q (w 0x2bc34383e70626 0x35944f1874d181a 0x4b40c382ff0dfa 0x33cc09a88e112ce) (w 0x26ec2a081c913ca 0x3c400e897d0762 0x45c08582848137 0xbbc05c8083028a)) (q (w 0xa7c3dc87590f82 0x5c40ba82c1071e 0x1fac3c3876715c6 0x278c057836d111e) (w 0x3c404d870d005a 0x7244cb89d70762 0x26e4dd801d12fa 0x2384659886d0845)))) (q (q (q (w 0xecc5c58e4512ce 0x4ac4f285a313c6 0x72404d88c1027a 0x26ec2a0801d12fa) (w 0x2a400f89d0803b 0x271c6078c0d12ce 0x7c204dc59f000e 0x1ba4054c5030922)) (q (w 0x144c28a870f080a 0x17bc355831716b6 0x28b441b81f918a6 0x1e143c78a991076) (w 0x1bd400389c70f0e 0x2e601689e50b72 0x15040848d650dd1 0x1ba427a80a881f7))) (q (q (w 0xc5c5ad870f080a 0x314c2f785350d56 0x28b441b88a103f2 0x1e3c05c8a991076) (w 0x1c4e387870f0a 0xb44f285b90dea 0x35946028b9c8153 0x259c2c986e9060a)) (q (w 0x14d42c089d11152 0x514032806f1142 0x26c47080fb0152 0x6f42a0801d12fa) (w 0x1c4e380f11376 0xb44f288c10b3e 0x303c4b3409b8016 0xec4679813511c2)))))))) (q (q (q (q (q (q (w 0x6f401689e50136 0x26e46080f11376 0x2024054c5150bdd 0x20c0a2810b030a) (w 0x1a92041c1bd00de 0x20c4508535061e 0x25f439c8a4f11c2 0x582041c99713ae)) (q (w 0xa9c000806d0306 0x2b8c5d687790f2a 0x1b7404180af10ba 0x1bec26e86590db2) (w 0x5c40ba83ad0506 0x27943b4876710ee 0x223c3f58787105e 0xefc1b687f9166e))) (q (q (w 0x271c0ff809b13c6 0x23040de80f1000e 0x600e89bb13ae 0x2ee42db84150691) (w 0x1d4c144406d8016 0x15044368cb3147a 0x28f43a98c308107 0x259c00f89d11b2e)) (q (w 0x1c4e385410106 0x150461286fc803f 0x259c02e83708137 0xe1447040af8106) (w 0x72409589e5015e 0x2e60ff8268815f 0x11f4248851d0951 0x259c04d8b9d0ea6)))) (q (q (q (w 0x278c00f88e10892 0x26ec09585a313ca 0x744dd8001015e 0x1b40e885c28003) (w 0x20146c5401d8016 0x27d200fc3bf01e2 0x2c14b406d8016 0x2be005840e8137)) (q (w 0x1e6a07dc00b06f1 0x2c5d0410b8016 0x4f60058632822f 0x2fa209fc00b153d) (w 0x2c1ce41538016 0x5be00584c482c3 0x1d8a0b8c00b18c5 0x2c1a741838016))) (q (q (w 0x61e005843c830b 0x115a0ccc00b19a1 0x2c25a41a78016 0x7e60058be083e3) (w 0xc12107c00b1775 0x2c287424b8016 0x9be005878284d3 0x37b213dc00b0a65)) (q (w 0x2c21242838016 0xa5e00585388527 0x380a14fc00b16e1 0x2c71d42a78016) (w 0xbce0058a9c857f 0x2ce217fc00b1a75 0x2c17e43058016 0x84e005821285fb))))) (q (q (q (q (w 0x243a18bc00b1649 0x2c17843398016 0xd3e005835885e3 0x2a3a09cc00b0271) (w 0x2c1bd43598016 0x956005825486bf 0x32a1b0c00b0795 0x2c0f040cb8016)) (q (w 0xd2e005834a83c3 0x4c206bc00b01ad 0x2c17b41318016 0x6e600581b885ef) (w 0xd42005c00b055d 0x44c00f42af80de 0x63688000803f 0x1f40f28c771b41))) (q (q (w 0x2a5c65e43518512 0x145c0d9436586b2 0x288c19685ef0fd2 0x6ce2dc83f3036e) (w 0x20bc08482570bd9 0x5ba0dbcb770292 0x4ec6ff416f9b1a 0x1741f9803d1422)) (q (w 0xf61d983150db6 0x4ee194854b0495 0xdfc4c0844911a1 0x258401e89d284af) (w 0xf44ae436d93aa 0x35dc1bb89bf17e6 0x23721bbc6d516f6 0xde64da8961113a)))) (q (q (q (w 0x4dc37e85a1198d 0x1a1c51e88b30ea6 0x1b544aa831504ae 0x260414e83810a82) (w 0x4ea09bc0011afa 0x28bc1448b9b0b42 0x7fc65987f91166 0x1b5405a897504a6)) (q (w 0x35f401880070a82 0x35f44c08137053a 0x1b444b941378002 0x4de0008d7d026e) (w 0x230c43780f10269 0x2dec4f3896900f2 0x1a7a09dc3810392 0x19bc294828b0cea))) (q (q (w 0x1854317824b0de6 0x42402580491a32 0xc4c03386c1028a 0x1da40628335008e) (w 0x21dc30182050406 0x31cc19b895f1586 0x123401e86db1592 0x110c0db82c105c2)) (q (w 0x1e1c423887d12f6 0x7242aa8b770fd6 0xdb400380b50032 0xecc018838116f6) (w 0xf62a08a3d0276 0x1e42d28be50511 0x3a454a815908fa 0x2dec6148a3d007a)))))) (q (q (q (q (q (w 0x228a01ec5410bce 0x12c4370807f0366 0x12441d783a306fa 0xb3c4a081130a3a) (w 0x43447189690276 0x645bd89e713b6 0x2392023c03d0702 0x1261d9805d04b6)) (q (w 0x1244b58d03119d 0x7241c0803d008e 0x93c1b5403d86ee 0x4c3e4871d0e36) (w 0x323456d802b020e 0x20c37e8615001a 0x1b3c5bd812d147a 0x32cc0188007016a))) (q (q (w 0x15046be86d504a6 0xca42a585e28027 0x312414486fd1aca 0x238c67988c3145e) (w 0x150465985e713ce 0x8c40d68e688057 0x27743d987691586 0x214443b81ff0c82)) (q (w 0x2b2446d88d311ba 0x72468186db012a 0x8c447c40478766 0x1eb4076844318f2) (w 0x190458f81b70fd6 0x23940408b8f03fe 0x27544cf848d1396 0x4c01583b3008e)))) (q (q (q (w 0x2d4129834d04b2 0xc42aa80070daa 0x179c01e8d7d16f6 0xf14722402b8392) (w 0x1b4400989bf11b2 0xac5bd8bf30766 0x4e0008137007a 0x4a015c3030165)) (q (w 0xfd2000c001188a 0x166c4dd40138aea 0x101a023c5b1007b 0x28b42de89f11292) (w 0x2f1a024c5bb1406 0x20dc488811b062a 0x1e143c783bb140a 0x6f45a68575110a))) (q (q (w 0x166446089bb01e2 0x1c344eb89e30b46 0x44d6811b062a 0x1fe24f81488097) (w 0x7242ba83b1147d 0x18943ef8bc88107 0xd5455180450042 0x2f8c50686db062a)) (q (w 0xc2c732805e812b 0x73c08b845280bf 0x3160b3809a8167 0x6640b2819700b1) (w 0x1660e78415061e 0x279454c84d90069 0x2d3402587870f0a 0x259c18a80f100b6))))) (q (q (w 0x41e00089ad0aea 0x1f7c01080451791 0x21ac3c287c70fba 0x377c0af888310fa) (w 0x19bc36d83d507fa 0xa9c15e8b2b13ca 0x265c22c811707a6 0x259c08d831513ae)) (w 0x180c00089ad0aea 0x86c9e3138e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14429388853),(1,6247244621162532862840330510295044),(2,19949194611137382822494212),(3,229),(4,117658348609669),(5,140203236532414),(6,14631420108),(7,9187446923794593243177),(8,123159731707993),(9,124830114095222515898785879),(10,17114521721),(11,123710025072799),(12,1491011),(14,42540427928828162554867026166955810857),(15,37780961243513644277538824),(16,93097618683353631423643653),(17,15033172057),(18,10773132750418941878293),(20,7674638256168252850309),(21,95118896963624),(22,1148557009845149816),(23,9408879931164336685096),(24,2040039),(25,1441249195926757405),(26,1022576859423561586442282270724),(27,1121514516997251124),(28,59243416400315122732539956),(29,519972560685161018099072178292426002579486),(30,136349978919008),(31,792724804889280552),(32,13154443317),(34,114859316620756203868667949),(35,9150292195528476975191),(36,562167574183387098432073918064190512611372),(37,77078171144005498612146229),(38,9408911459111648346271),(39,1008924526312685620),(40,38387896201692564689485856),(42,828757448319205416),(43,16711139424),(44,7121267468501146378390),(45,37782510927672061018415133),(46,4686035980413466746912),(47,626455997559785814169500516392),(48,113812608000135),(49,136901613223976),(52,10330573045876065042439),(54,140200686117036),(56,17047003262),(57,79723788034088),(59,9195020328),(60,1687709),(62,9195003944),(63,37782178782677249575534612),(64,695760084589311375010125226016),(65,29319919505389520148471830),(66,9445872482560169353256),(69,1589839391965487124),(72,923344037020311688),(73,15033376864),(74,171563034824164040804667458654726058591083698179155747387553988630),(75,38388006751547119590703126),(76,515044717463179285298995593348),(77,12483674284),(78,3481957),(79,389300641935232441916208542080267184160785),(80,15237506057474526461990),(81,16644833376),(82,9961593115210722435078),(83,5866771760855215366264),(84,12986944728737727643665),(85,100609676443681),(87,106115691282591),(88,1135037413527748797),(89,58337681387912967446847645),(90,15436906723),(92,46691668915620350620890377441205420040),(93,11806281034482084618249),(94,1783485376896278532),(95,8523224525002375233576),(98,8080543199629858406557),(99,51510140682738183356459431167650938902),(100,1387177408666705940),(101,9408708776236152127540),(102,1148547662855405744),(106,84628054342292522089381894),(107,869298644212678696),(108,1153061707037728927),(109,12617969311018801291286),(110,1012719580189832895337616187424),(111,846835615589746799793427546143),(112,117656200593472),(113,34897343597550057887119129673395410492580658888748),(114,77078319199902630703136940),(115,38388006954214600514904086),(119,7896071240446439505981),(122,8052730667180552387098781711409181),(123,123154966519841),(124,968361341596360756),(125,103915527053364),(126,10000425012),(127,1116978477548445729),(129,95118829191208),(130,10000310324),(131,5030488228151415411185097954885661),(133,106115557081140),(134,191584964024626843223663758658173783651870330701226037),(136,103365100068916),(139,106115557081245),(142,3456759802611396243640586916833859183545827332),(143,124825059259460919339827231),(144,2535563673064448460008581669249041),(145,107599010100150317097590829),(146,37783433336941040000999469),(147,1032479775680835256240996524053),(149,17114521757),(151,968374534258720808),(152,1148557009174061108),(153,139103723774005),(154,38385793119740276307656724),(156,1013416031379775540),(158,1153027619761160244),(159,140200551833772),(160,106115154108456),(161,140203235794984),(169,139101174472878),(174,2556296107952543758779650910271776721382900004244473135120),(175,124826276843654475745517590),(176,139100905914420),(177,140202833731774),(181,846777896962129972),(183,968387730009636996),(184,1139516821214584977),(187,828760198978109492),(188,77378189259867080901795873),(189,14429495348),(191,1148544913472233662),(193,140203236368577),(194,1148539963723669556),(195,828760199649271860),(198,68627358568342417009362104317175578664),(204,12953534641),(205,106115288719412),(206,14352044306644888641580),(207,12013690932),(208,11437373171306787676191),(211,1148524020200898612),(212,37781330209932960311009309),(213,38388006895676051696115741),(215,124825169939925361597136927),(218,3568500369119495740125717051162949580197347334),(220,1148544910853832744),(223,38387896201692564555038751),(224,26598581879524009644916741),(229,11806353092076122742801),(236,37782510954695860020543520),(240,472950223541218124266982146088),(241,39553304301884672546185907291023925112483078209554),(242,828759099466383400),(243,1148524020469325969),(244,29319919509905215544623126),(245,139652406165600),(246,106115153993780),(247,869295894159401012),(248,1148557006153965620),(249,1711506409751666741),(250,106113543577735),(252,140203236270257),(259,846777896961998900),(260,136901614297140),(261,106115557072948),(262,65894131807252909323853960),(263,1139516820946346144),(264,90718635196456),(265,1139516820946157620),(266,123708011634809),(267,846774597487591476),(268,93997819861729392307134505),(269,74961444312681806664368144),(270,869295344537632808),(271,1026915284113858601),(272,1026915284114505769),(273,1265580218794811412),(274,1026915284114505781),(277,2150190453584585897409895756611588),(278,9445881522749135372408),(280,10920940922624901677063),(283,59243416400319521383055493),(284,4611978784842451255318),(285,100617059360808),(286,96218475716648),(287,127005338427432),(288,100616522227752),(289,127005875298344),(290,127004801294376),(292,38387453493361539205808160),(293,119861197504711),(294,846777896022474804),(296,69520023849412203543560232),(297,864792845494951977),(298,631412290081838163164841181236),(302,17046683748),(303,8032601757908981983470255819898884),(305,1711436585125814325),(307,2109588495873245323925044154474504),(308,9408636702147627589684),(309,101716034101288),(310,91820295004200),(311,1148539963723473053),(312,106115556941876),(313,38388006895683750492356640),(314,101715899654184),(315,314474552489441284032781615133),(316,1040411787466358824),(317,1148557008099860532),(318,1116998273120780329),(319,3246919723936760627217),(320,1040432680737505320),(321,106115691372716),(322,311992928758686608703401328670),(324,9798992004),(326,11806353092076257009681),(327,869295894159228968),(328,8053940288),(329,105015642783903),(330,1013416028762390664),(331,9408623198495705374772),(334,16711123008),(335,8523220015354763010198),(336,13134550210374361554989),(337,5699990995260531499331072037732414),(338,21103705478202829551900480125868154935),(339,9408866404422468894877),(340,869295894293446696),(341,62870525909568882736169000),(342,3579060196456274501661),(343,10330361345905977884689),(344,623979815286658157105034461236),(348,138554371768461),(349,314474552489414261886067056672),(351,140204712976577),(353,11806488200064608370720),(356,4685968444013389733917),(357,1945608371646955552),(358,274854727617041208801543684126),(360,136904231059552),(361,963856087936049173),(362,119860794851473),(363,1148544912465322129),(364,1139516820946296884),(365,140754602959008),(366,1144032511308800089),(371,4237577200328290599518554441311777854671167494),(373,4686035998007867482143),(376,76170850058410522416980125),(377,1148557007093473463),(378,97318524297256),(379,1148544913673281576),(380,12618144956902229598275),(381,77378373754336014173110312),(382,12483698833),(383,140203236270263),(384,1148540514352070815),(386,1153061707239055532),(389,12953460776),(390,11879456808),(392,14020088513049668362285),(395,1153027619828261021),(397,80274080735364),(398,15975344272682642645023),(399,1071971074282225837),(400,12282388532),(401,12550823988),(402,309515538777355047513528467473),(405,21104030006662124282079054351051431972),(406,15237582613718174720022),(407,106389051190802268293431313),(408,15101280462),(409,1153061708313141438),(412,140203236532417),(414,32644797613767974040477737),(415,106115287646248),(416,633902076201846187275021058208),(417,101717106917416),(418,842263300809064500),(419,1116998273119723561),(420,1116994424627699753),(421,12483698728),(423,1148557008703840308),(424,8301863592267556634664),(425,1139511322648936488),(428,118210855846020),(429,314474552710815711071929016361),(430,846777896961876020),(431,9408708775685859410080),(432,64986552030362041398100088),(434,74961333632211318167601272),(439,846777897297674292),(440,136349978951800),(441,106115288719400),(442,1769950940997263366),(444,8486470603907814309918),(448,16711606312),(449,1148524020133707828),(451,828760199582089268),(453,314473646274736963220564008998),(456,16980230348),(457,37783433305411993647718429),(458,999917328065093779),(460,1148554809278128180),(461,20937491029981659904123799625613516830),(463,117659958976566),(470,208915598368797),(483,1069618581174728013414566322208),(484,33551455035463848864268334),(486,1004420928229703839),(487,4422077862434039128819250236555399),(488,123155771826209),(490,4686035998007800348727),(491,1139516820878950452),(492,869298094457782324),(493,77378373745326066140176436),(494,4686035980413802307613),(495,10537312308),(496,20771337592410081520240228794521526318),(497,869298094457651252),(498,3210012724991399206932),(501,1393940869587338422021533934349156137067339782),(517,139654687866976),(518,8523265061247782141992),(520,14093951028),(521,8523265057949247488175),(537,1144019320927789214),(544,1000352270494192435406595129361),(548,4686035998005652791327),(552,29319919509893120245760032),(558,123159128023136),(560,13134550210372281212969),(561,38386973837479376276873269),(562,140202765910112),(569,2576140869556192473976843096408108),(572,127008760897669),(575,37783433305411993647620125),(577,123709420126236),(580,38388006895680451890348064),(582,139646433239129),(583,98530332310453589293457414),(590,14056905430107952029764),(592,1035945575865442438),(604,1022644862607760086704482541600),(605,15053020595190753755202),(609,572005537026596895),(612,15237433991633413005350),(614,12618144956902162350135),(618,84672462872628),(620,11363649242107861958661),(627,126458199482470),(629,136901412487222),(630,14093884498192760496175),(638,7261974179330826700152283356323872),(653,106115154288692),(656,8781663611061588770958),(657,9371774752391269875764),(659,1148556458747240655),(663,140754602811568),(677,124259512238227),(678,846777895552704564),(685,84628312655266244783669256),(689,1022608292601703233373065371670),(697,66527433597015),(706,1026874047126208553),(718,1139534415145844822),(725,103366442246196),(731,9445602264933595340945),(734,1540281106246066207),(739,1148524020133584948),(752,7084378487251285475380),(774,107599010100150317097787460),(785,1022570210552941657016003649558),(788,846789374361613980964590379047),(789,13208337187768711503919),(794,38388006895680449608409117),(803,886468435123296014099766763527),(804,38386973837479376075358230),(808,13208422760010325221414),(810,1711436585125814331),(811,314474552378733797443608436758),(815,4575283464424686755886),(817,16711606324),(821,7674624745370176069774),(822,1135037413527748780),(825,4686022490505305563183),(826,138554371768492),(827,1648386740299874350),(836,1144045712428351662),(837,37781330209931861873164320),(846,37782510954694210417598493),(851,68626425773109683751576269858317983809),(855,3837386686477556441095),(872,1843415),(884,139104865599608),(886,123707272642614),(888,136903559987286),(889,1144052860663316666),(898,136903559659584),(905,123709420404822),(919,53332153090079),(921,309514329740854959095777886240),(922,4612235510912603635741),(927,1022569605757963434224976732191),(928,3247018799279936634899),(935,19948751844240868136501252),(940,1751958533056086060),(941,1823994134176776196),(942,1842008532686258180),(944,1148548761762881695),(947,3514653),(948,3547445),(950,1769972931565568044),(953,2150079032935904588249800676261892),(957,3318031),(960,3547409),(966,3514649),(967,3547417),(970,3318043),(976,3514655),(977,3547423),(980,8486529194685113376822),(984,3481897),(985,3547433),(986,32039854998555396720312336),(987,14499618272979467206722),(988,1783483730447679532),(989,14942340130748496445506),(990,1819512527466643500),(991,779210706197250184),(994,15237560095721782919194),(996,137454121574547),(1000,124825059259460919339827222),(1001,240188780625143531241661005846),(1006,3547447),(1017,3547457),(1018,1540279456911376403),(1019,3252551),(1020,572025875709853725),(1024,38388006882169653008277559),(1028,14610298737421724516418),(1038,7708107993881532259955217197867037),(1039,1117019159478968419),(1040,3514711),(1049,138552827412601),(1053,3416421),(1054,3449189),(1060,9445602263833815261329),(1061,3481959),(1064,37783433323410446352719904),(1069,36875853429412795251048468),(1070,11806479192864413949969),(1073,1391665617480384544),(1076,126034501659974902867107860),(1078,100615985537171),(1082,3691784822940294361216161908531254),(1084,62870636653085369849487502),(1087,4095636594410694066220),(1095,1927609364018274324),(1096,239478005721007714291532738462482783696481508820926468),(1103,11363649245956354228265),(1108,3800484172986658922518),(1114,1117012568181407864),(1126,38388006895683748948852789),(1135,1387177408666705956),(1139,1711437685778292789),(1142,8052809885671291033511787118174226),(1145,13208364209366676987945),(1147,11437373174605322534943),(1150,1116968032187777040),(1152,9150242661430939549736),(1160,193520556761119),(1161,13134545706772720951337),(1163,93394131737685675240636438),(1177,89464348029149190027550728),(1183,12617996333166656798751),(1188,1720444885033271343),(1192,136354543026296),(1193,139101174472756),(1202,1842020080779714564),(1207,140201625657503),(1213,11806479210458210877493),(1218,15238051006223510855735),(1225,4685936918815998222391),(1226,10330573020586693599237),(1228,1116972980930379896),(1229,11806353092076257116189),(1230,1540282755513507859),(1237,93091014645392451370721300),(1244,11806353092076256960529),(1255,11363649248705133256724),(1262,14905541226988472623148),(1264,9298194909241751044137),(1269,139104864895004),(1272,1720444885033271358),(1275,8301967182756440096913),(1276,51177428023221085793878941840464576518),(1277,28413003779752411122548744),(1279,1540284404713701407),(1281,3383639),(1282,3383607),(1283,232759326963686727465188900884),(1285,14093884498192760234015),(1286,3416445),(1288,229256563998780),(1289,37783433354953239219077152),(1290,309521885785522518650746675232),(1292,106397868775002447659925520),(1293,130857387319462),(1294,1616826354777866278),(1295,1153061708313116883),(1297,13023973324872827199510),(1299,12617996333166656643094),(1302,3383679),(1306,1387154319325175837),(1307,13208364209916567396422),(1308,2892061),(1309,9150310206077084893214),(1314,38387896273767753061171232),(1318,257511175503508768520681955336),(1321,9408668240540568117398),(1323,10330613578273650974737),(1324,29319919509905216350240800),(1325,3514721),(1326,49183545378064469805294304435057606662),(1327,1396163716931960851),(1333,122060220391559),(1334,140204712624301),(1335,14093884496543291547703),(1336,2810177),(1338,66527232188457),(1342,1860020734655873062),(1344,1153060608666992819),(1345,10330573020586626433041),(1346,262470492037476332793191841836),(1353,38388006895676051696123935),(1356,3416373),(1357,29319698045375946273562646),(1362,3383655),(1367,1071980420332527792),(1380,208915733127228),(1384,2629929),(1385,5152286701149998147341654684778638),(1386,13960265737),(1389,1679496),(1391,314468205850267250514920595478),(1393,1441220604597764125),(1396,1387141674270367780),(1397,1441187618913361937),(1399,77078282130749906077515828),(1401,38385793119740276307787798),(1402,436896996771946527),(1403,4612172442924493283345),(1411,37782916796574630708477984),(1412,12986944725439729631263),(1413,140203236532443),(1417,1544788004810981408),(1418,9445868003702574022860),(1423,15385147562956551528489),(1424,126034501659974902866935813),(1427,1787965337157812228),(1428,140203236532400),(1430,77077212197062438848536726),(1431,10330613578822467108881),(1434,1724931989905801248),(1435,1387177408263913501),(1440,62870636662092569238446216),(1443,1441220604597739537),(1445,141303955308668),(1447,10957834409676634619940),(1451,11437445230550092947487),(1452,105563586043937),(1454,257518126310462717475057483784),(1455,1585320401457315869),(1457,4686035992508765798431),(1458,1148548761561579679),(1459,10330573028283878998023),(1460,2629913),(1462,8523251546600273862791),(1465,3579064711049474392084),(1466,945824577910268267328631742508),(1467,1878069768117198868),(1469,2072825),(1471,1855536379099545632),(1478,9408965508355497320607),(1483,106389051217824415679250449),(1484,314470321470415540720478142508),(1486,9150553435095270719608),(1487,136354073288824),(1497,6247232244784786599469680049668102),(1498,1153045214564835488),(1499,19949194611138482535448580),(1503,26598655675505854201905160),(1508,421967749342159459622661963987299036446724),(1510,2576128490155799620174094440783916),(1519,8781650092015765151889),(1521,1720444885033402462),(1527,1720444885033402430),(1528,127008693616775),(1529,138555176222816),(1532,9408956494009484279928),(1533,11806488200064071442464),(1534,124824837894019089818902550),(1535,12986944728738331893789),(1536,15503843494),(1537,108202698242202934377373737),(1538,114362498031749),(1539,17114521807),(1540,936862535100989575),(1544,1932097572764844064),(1547,7674638256169058181253),(1548,9408708775685859311775),(1549,7637744768020833730696),(1555,257518126937683543927755554833),(1557,3579091737045285126152),(1558,208915598417979),(1560,9150553421901131186296),(1565,9445602264933595324561),(1568,9445881522747390484639),(1570,2089209),(1571,1261056276323024901),(1573,1396146124343336982),(1574,14130777953351474946080),(1575,1022632168259496368033604354070),(1580,178126320082948),(1586,210015244607582),(1588,84931724737819969954897952),(1589,1153061707037786271),(1598,10920940921525859852293),(1599,257518126310462717475057467400),(1600,140203236311206),(1603,886461786031288140784654999584),(1606,9298167939327006572692),(1608,119687567288493311217205314),(1609,7637744768021773295756),(1612,66527232196649),(1614,13134568225872583925796),(1617,614081130122138649675026276472),(1620,4686035980413936336925),(1626,1148554258850832504),(1629,4612140917726900461600),(1631,127007552839815),(1632,13288743047),(1636,13208332683068297371689),(1637,4686035998007800373303),(1639,12986944725439058542609),(1642,29319919509901364703690760),(1643,15348127970173154623520),(1644,14631444613),(1648,4686035980413466574877),(1650,37781330218940159565733910),(1651,1022421581635739802),(1652,1765480330611507246),(1653,1396163717401862197),(1654,140202431144134),(1659,1153045213557817503),(1665,4686035998006323879967),(1668,10367493556174091345942),(1669,17114800312),(1671,309514329740854973939654590486),(1680,140753327890608),(1682,3579078226250094084118),(1684,140752589668512),(1688,314474552489265612859512143894),(1689,1585320401054597149),(1691,10330573045876870340637),(1692,1022613434336582954025738379295),(1695,991319),(1696,8121016421),(1697,991329),(1698,8120967255),(1700,140203236540623),(1703,4501446954581060010003),(1708,8120999977),(1714,118211594543254),(1716,250093207633638145530783834134),(1718,19647332235249081641074710),(1722,1396185707164639263),(1723,2040033),(1726,2040001),(1727,26598581879521260597313544),(1732,16710893635),(1734,118211392823431),(1738,1441187618913443871),(1743,14905446628856175190060),(1744,15101100168),(1745,2251609936497299083896645445173292),(1747,15237433991633413226566),(1748,9408663734191356371094),(1752,1441187618913329169),(1753,1076486769141743812),(1758,97020982933966261701959712),(1759,13893157000),(1763,1468229559052197894),(1769,1585320401457315905),(1775,14093884498193632993367),(1778,10330573015638220087303),(1781,11363649248705133297709),(1785,9150409306713055330424),(1788,9445795929614452129967),(1789,9408956492908697215096),(1790,1035937327917416615),(1792,2089328377956747197197809147445270),(1794,26599578035236885074542612),(1795,1035945575193837702),(1800,10330573045877675646996),(1802,262474421489161483201370275844),(1803,5192923331154859071525899773665367),(1804,31435871735624143372476457),(1808,10330613578822467092497),(1809,589329277412942559915836440584),(1812,140752992198832),(1814,7674633752569565028488),(1815,314465182133603519358027694100),(1816,633902378470284639525328380024),(1818,60147527910078256949411848),(1822,10330573033780631748628),(1825,14093884496544365289527),(1826,4686035980413802119199),(1830,139104864895072),(1831,139103254282336),(1832,1265564827914010656),(1837,11806208965891655467037),(1838,1842008535035191302),(1840,11437553330685716389941),(1842,141304223694912),(1845,12618036868861905264647),(1847,32038674262801896899411984),(1849,140203236532439),(1851,37782879934618826499858473),(1863,176480005750844),(1868,57126431012789236372529184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728058 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38146928a1507c1 0x131c277821b038e 0x259c08d89d7132e 0x4b600089ad0aea) (w 0x28541de8c691509 0x46c70281491a4a 0x10042d886db0aea 0x1e209bc3d507fa)) (q (w 0x1c4e3812d825a 0xff420085b10db6 0x278c39c89e507aa 0x259c00089ad0b46) (w 0x1f6c4108e6a8277 0x1143de8bc90eb6 0x3b401a886b0f8e 0x1b6c2ba831501e6))) (q (q (w 0xf541fe84010b62 0x1ce44f2813b006b 0x44d689d7132e 0x168c4f189d112ce) (w 0x10741ea89e48277 0x278c09d810d07ce 0x41c46085a3039e 0x44d68007138e)) (q (w 0x25f418589d112ce 0x41c45489c6820f 0x26b44b3811b000e 0xd02083c9d10002) (w 0x1d2c298800705b6 0x28ec2cc8001021b 0x6044be81071376 0x27941f383d4820f)))) (q (q (q (w 0xc5c1788c1908b2 0x328a09dc1cf13c6 0x4b446041598a6a 0x1c4e3857500b6) (w 0xff420085b10db6 0x259c00089ad07aa 0x59e0e38de4825b 0x1d6c0b385950435)) (q (w 0x1143de812d01da 0x21ac3c287c70042 0xf5420083fd130a 0x4ec39c89e50db6) (w 0xc544eb89970616 0x16c46080070236 0x15d409989e312ce 0x114a010c001135a))) (q (q (w 0x227c45083a1061e 0xf9c3c287c7165e 0x1ce44f283d5130a 0x271c0108349062e) (w 0x16c4608007039e 0x259c08d83150aea 0x44d6813313c6 0x26ec51d810c8043)) (q (w 0x26b408381330042 0x860c0897d0002 0x41e11d807d0439 0x105402f81531be6) (w 0x11d4254405f92fa 0x31ac2508b9f116a 0x278c24489e512de 0x26b422a83a100be))))) (q (q (q (q (w 0xdcc18584150002 0x9da02fc97d0282 0x1d0c4f289e30b62 0x23040de805f0e72) (w 0x26b42ba802112fa 0x41c144405f8002 0x105402f886d0166 0x25f40a083730616)) (q (w 0x197c434405f8042 0x1e1c28b82e50752 0x388466a8c7f1afe 0x6f407881ff00de) (w 0xe840328d7e8167 0x7629a85b7003a 0x744508e170165 0x26b42ba841513c6))) (q (q (w 0x6f407881ff0002 0x23b405e8174803b 0x1e343b3806f193a 0x1f3c6bf81c1013a) (w 0x3c459b83bf0f9a 0x15d40ff81bd0e82 0x278c732801c8167 0x44d689970166)) (q (w 0x2744320802112fa 0x14d4350401d80be 0x388433786591142 0x2743c68ddf193a) (w 0x1f1c3e687cf145a 0x44d685750676 0x19c425d409d83fe 0x38544fd832b12ca)))) (q (q (q (w 0x71c0378a1503b2 0x16c436d81ff0aea 0x41e0ac88a0817b 0x27407980ed017a) (w 0x275c4cb84590742 0x27600089ad039e 0x1bc02c810916b9 0xb8418788a1038e)) (q (w 0x4ee4b78078825b 0x1054096809d13ca 0x190400089ad0aea 0x21b400389c703fe) (w 0x2a1204ec5a313c6 0x31a41d582e50092 0x38846bf8c7f0f0a 0x4b603781c70aea))) (q (q (w 0x28b402483c70075 0x8ac13287ab0f66 0x4b407980bd0756 0x71c0378741142a) (w 0x4942d881ff0aea 0xee30186410db6 0x228429a830f1945 0x27439c89e50076)) (q (w 0x23042d1886d13c6 0x265c00389c7003a 0xd340c0897d13ae 0x44d689d10042) (w 0x1f46f9401d80be 0xc2c1b9840d017e 0x11e46f94049882a 0x66402c816519ce)))))) (q (q (q (q (q (w 0x105418b82f108b2 0x104a02fc007039e 0x45c33e82471436 0xef443f409d8896) (w 0x9cc52284ef0756 0x18840e380790912 0x1b6c2d8847f1182 0x4cc4f182ff13ca)) (q (w 0x7400089ad0aea 0x21b4083897d0042 0x1b6c2d8847f1182 0x25f401082ff13ca) (w 0x15d400e813313c6 0x38d205ec001135a 0x18dc08481c700de 0x164450816519ce))) (q (q (w 0x2f418781990d22 0x230420a805f013a 0x279436d85b108fe 0x15d409989e305fe) (w 0x740248001135a 0x254200ec97d0042 0x26ec51d874b19ee 0x764be8181003a)) (q (w 0x26b402584c313c9 0x3cc59040218002 0x121c1f58bc90cb6 0x16f44ce82330246) (w 0x188c0d089ff0c8e 0x28145018aa5023e 0x4543c387851076 0xc542d981b10aea)))) (q (q (q (w 0x145c66b40498c06 0x157c32d874f024e 0x2a9431180df0c8e 0x311c0a685b31406) (w 0x15d4024814901da 0x1d3a025c1b1022a 0x16cc06f8e6b172e 0x15d408a8c47029a)) (q (w 0x80c57440598362 0x33ac1ff8bc9077a 0x16441187dd0342 0x3b402587c7105a) (w 0x840248149188e 0x265c18a8007138e 0x6c42ba811513ae 0x26b44e8801d11c2))) (q (q (w 0x2140ef40218002 0x278c73285a3041e 0x2852024c97d06e6 0x45406f855f0d52) (w 0x12e2d981b10aea 0x20dc0008b091359 0x23840d885750f1e 0x166000801d135a)) (q (w 0x16cc2ba847f1181 0x179c02489ad11c2 0x1efa02fc001003a 0x228411281d70566) (w 0x51c032806b03ca 0x285470a801b01e6 0x26742af86a900be 0x4544eb89ff0b7a))))) (q (q (q (q (w 0x23842d981b10aea 0xdcc4d689d10616 0x844b3804912fa 0x271c000801d0bce) (w 0x15d4589800700b2 0x26b447085b30362 0x1e2010c001003a 0x279446087390a5e)) (q (w 0x15d44b3844900b6 0x25f4185801d11c2 0x26b4010813313c6 0x1e446040498002) (w 0xbfc60089e50c6a 0x4cc4f180490486 0x26b42ba897d0042 0x8600e88e10002))) (q (q (w 0x4546b48d091a6d 0x2eca024c5b30aea 0x32747358a270cb6 0x2a6441d8a031226) (w 0x1660ff87870f0a 0x30ec35082df022d 0x285425d405f861e 0x34944f286db15be)) (q (w 0xae4141805f0e72 0x75c06880cf011e 0x1944508535061e 0x1640a68a8301ba) (w 0x12446085a313c6 0x19040ff89670e82 0x1c4e388a90c06 0x25f44eb899713a2)))) (q (q (q (w 0x16cc0d88575022a 0x44d6801d11c2 0x1bc71140498042 0x212422a88a107ce) (w 0x1ce40fc8679054e 0x16c4f288c1000e 0x25f44b383490892 0x7447081b10aea)) (q (w 0x12409989e30042 0xf2202dc001135a 0x31a4516815f09da 0x19f4062405f8f0a) (w 0x22d404782b90d3e 0x75c04884ef01a2 0x228425d8535061e 0x53454180dd00ca))) (q (q (w 0x1c4e38a1500be 0x1b6c31a8d251182 0x278c02d82ff13ca 0x8402486210266) (w 0x265c2ba81b10b66 0x238408a897d13ae 0x8600089ad003a 0x19401f8dfd0961)) (q (w 0x7e0d28967003e 0x1a2426386f30f91 0x50422a8351082e 0xa2c15a801f06e6) (w 0x11d433680b1050e 0x744708db3016a 0x2304003859913c6 0xc2c3518d210b36))))))) (q (q (q (q (q (q (w 0x844dd874b0a62 0x254200fc00112fa 0x1d2c185801f1c52 0x7e4be80211376) (w 0x76c694850d12a1 0xabc03288a1052a 0x2cdc3e7878d028a 0x3c40d2801f03fe)) (q (w 0x1c2cd89c71182 0x26ec2cc874b13c6 0x7447081150042 0x7600089ad12fa) (w 0x2794396859f1c61 0x860e4807e803f 0x259c08d80810299 0x72400089ad132e))) (q (q (w 0x2040a7403f803a 0x16e0e480f10093 0x1fe3c38a0d11cd 0xecc447876702e9) (w 0x1e1c5068ac88123 0x3b4022815c813b 0xf941628a99141a 0xfcc57980e70faa)) (q (w 0xecc18a811b1cc2 0x156c0a740bd8db6 0x12ec0438090817f 0x16ec0358965010f) (w 0x3c403f80bf0b7e 0x26405689508123 0x24404cc8a103a6 0x38f46d08adb08fa)))) (q (q (q (w 0x19429885c111c2 0x16644f1807f017e 0x265c4eb85b11376 0x7407f88c101e2) (w 0xa7a048c001135a 0x1d7404340c58486 0x207a043c5bf0b76 0xc644cc885b17e2)) (q (w 0x3c400e83b101a6 0x19c035808681a3 0x264078807f017e 0x11d423e89c701a2) (w 0x2442ab8da108f6 0x1b6c29885c111c2 0x278c03f80bf00ca 0x275c2d889bb0b32))) (q (q (w 0x3fc46080f1132e 0x1fe00089ad003a 0x31044b3811b1535 0x26ec2ba85b311c2) (w 0x44d685990e5a 0x279446085a7003a 0x135c3da408780fe 0x1fac0ba8d330176)) (q (w 0x223c5bb876714b6 0x15d42d485af00b6 0x149a02dc0f10762 0x2464dd8951000e) (w 0x279404389e300b6 0x265c46080ff00fe 0x7400089ad13ae 0x16c02389ac80b7))))) (q (q (q (q (w 0x22c66740478002 0x15d40358b271922 0x328c59682fc80ff 0x43c03f88a1039a) (w 0x2fc0a481090232 0x38144b3886d0102 0xecc2d389d7132e 0x16545cf81c90aea)) (q (w 0x11c4f28371003a 0x26b42d988e100b6 0x15d4040407f8002 0xc9425d40878392) (w 0x21c0a689650133 0xecc4eb89970436 0x16bc2d481c90aea 0x26b42d988e10b2a))) (q (q (w 0xdc400e8007138e 0x1fc079800100b6 0x22d433f8b8c810f 0x12ec52984d10d72) (w 0x2040a680dd0212 0x265c0438347007e 0x15d42d3843513ae 0x16542d785a90392)) (q (w 0x16cc470804713ca 0x16c1b8801d135a 0x397404c403f8002 0xb84345404780ce) (w 0x228410d820d03fe 0x1fc01f8065008e 0x1c2ca89c7173e 0x16a42d785b311c2)))) (q (q (q (w 0x275c4cb85750392 0x16c1b883b3135a 0x16c01e801d0002 0xfdc43189f8807f) (w 0x271c00f83b11c5e 0x3fc4eb8997000e 0x259c08c857501e2 0x45447083b1055a)) (q (w 0x74460803f0106 0x2ffa00fc001135a 0x15d400f89e30116 0xec401f8001135a) (w 0x7e46080f1003a 0xec4111405b9c9a 0x20745f1407f81e2 0x1da451687eb10ee))) (q (q (w 0x26ec29887c71532 0x278c4f286db003e 0xfc460801d00b6 0x15945388ae28107) (w 0x514033804305de 0x27e43ac81190f82 0x20c51a89cf1356 0x38bc1fb83ed00fe)) (q (w 0xfc4eb899713ca 0x3c400e83b101fe 0x271c02d89e31182 0x10e00089ad000e) (w 0x10c003805b0a4d 0x26ec4a8801f1376 0xc34651401f803e 0xdc400f40438a6a)))))) (q (q (q (q (q (w 0x12e4188847280b7 0x28b452d887717c6 0x27e43e387cf0ed2 0x1b6c1fb83ed142a) (w 0x275c4cb89e5119a 0x15d4503811903b2 0x26b41d9803f0392 0x7400389c70002)) (q (w 0x724024407f80b6 0x1fc417384428093 0x1e1c3c68a99141a 0x369a041c1c90766) (w 0x224450a87e91c2a 0xcd406486ab0d62 0x464041810f03b2 0xecc0e48575140e))) (q (q (w 0x1fac05d85f08107 0x21e3e78a9914b6 0x273c035808313a1 0x265c4eb8049010e) (w 0x45447085950436 0x15d40e4801f140e 0xfc1d98001135a 0x7402d8007138e)) (q (w 0xc4c1218da880d7 0x124043833500d6 0x38144b389970436 0x7c03f85950212) (w 0x15d4503811511c2 0x16c1d9803f0392 0x12600089ad003a 0x228419382fd1945)))) (q (q (q (w 0x1241a3827f14a6 0x21b403f8595173e 0x259c084811511c2 0x15d40e48e05140e) (w 0xfc21a8001135a 0x7402d83b3003e 0x26ec2cd801e8093 0x15d461540498092)) (q (w 0x1ae2d1801e80b7 0x110203fc1e30595 0x59c009875b0fd2 0x265c4e8805f0486) (w 0x259c0e4857513ae 0x145402340139996 0x3854023c05b0fa6 0x3cc4eb89970026))) (q (q (w 0x28541d981d901da 0x26b42ba89e50db6 0xfc00e81c90002 0x278c0248007138e) (w 0x36f4220401380d6 0x4644b2875b0976 0x265c02188a10026 0x76407680f313ae)) (q (w 0x7242ba86db142a 0x21b400389c7007e 0x7c1d98b6311c2 0x1ac4f18ccb12ce) (w 0x44d6801d13ca 0x31a403440138092 0x21444ee8a850eb6 0x28541fb83ed0026))))) (q (q (q (q (w 0xecc36d88cd03b2 0x15d40e4806b13c6 0xfc00e89d7132e 0x1c4e380ed01e6) (w 0x44d689e50092 0x343a009c01f007a 0x10e2ba81c9007e 0x278c1d98001135a)) (q (w 0x266202dc01d00d6 0x50c06282430056 0x2e3436c8a148057 0x22d4277867f0976) (w 0x17e4eb89971bf6 0x1ee432a860b11bd 0x25ec2218aeb0582 0x1fcc3b48a0d031a))) (q (q (w 0x17c441b882f105a 0x134425d8e150a2a 0x1e9c01589d100be 0x259c1ba8b2710da) (w 0x42408d811912ca 0x275c4cb821b00b6 0xfc0ec80ed01e6 0x44d685750392)) (q (w 0x278c1d98007138e 0x1242ca801d00d6 0x2cba009c013003e 0x1cca015cdb116d2) (w 0x1c4e3801303fe 0x44d68575007e 0x72403589e30766 0x7640234013803a)))) (q (q (q (w 0x454021403f8aea 0x278c1d9801311c2 0x44d6801d00d6 0x5fa009c01f007a) (w 0x7620e81831bf6 0x169c2d9826f11c1 0xf651c8172803f 0x10e06c868f16c9)) (q (w 0x11e0e1869d14b1 0x1cd2024c72d0459 0x1eec5428d9f0dbe 0x29b417986e880b7) (w 0x278a024c049027e 0x7f40e0405f8b32 0x20e5bd89ae80d7 0x1f603e80770511))) (q (q (w 0xc94040874f0299 0x34941d9848b1c2a 0x1f1a040c1c90aea 0x37ac11a86770142) (w 0x1edc5428b2710a6 0x21e30183151922 0x37ac43b87dd0239 0xc5432d891704c6)) (q (w 0x16ec0e280bc8117 0xecc5b18801012e 0x438240998236 0x72402e40a18026) (w 0x1741c0895a80bb 0x405080130106 0x2ee6bb89a280bb 0x1bc4000801300ba)))))))) (q (q (q (q (q (q (q (w 0x269202ec0130002 0x2fe00080bd800e 0x73460b831b019d 0x225c1708535014e) (w 0x2c7c3f581cb0886 0x7fc3fc88b710da 0x340c4ad88d7017e 0x17401889a706b6)) (q (w 0x4c04181c90766 0x4c37880a10002 0x400980bb0002 0x57c31487d080bb) (w 0x20e2d885751406 0x252050c29d0025 0x1e143e387dd1102 0x20c411881b1042))) (q (q (w 0x256339811b099a 0x25205dc6cf0025 0x25636d85b10aea 0x1140a584d90ee5) (w 0x21ac3c287c7038e 0x20c1fe81370916 0xf5401a80950ce6 0x25d44aa83150236)) (q (w 0x15d436d80070702 0x25b44bb89791302 0x2ec398874712e6 0x28402e80130062) (w 0x8a01ac0131aee 0x118c5f940458aea 0x46c04b409592d2 0x25c244895c812f)))) (q (q (q (w 0x1d1402280950766 0x4c02e80bb0e7a 0x2644ae4097806a 0x25c0e481bb136e) (w 0x11439e8035012a 0x4c02e80bb0e8a 0x1f4c01f8518812b 0x22c3db80871022)) (q (w 0x272c006808109de 0x1c1f785a10b2a 0x35b446280f301da 0x2a6c0108d250472) (w 0xecc18a811b0392 0x25ac4df89d513be 0xc400c80951696 0x1d140228731006a))) (q (q (w 0xe0402e80130176 0x2ed400640218026 0x5e2cb858f002e 0x4c6be82530da9) (w 0x16c439940358042 0xecc02289b50392 0x27044e9874503fe 0x25dc0038b7b0d9e)) (q (w 0x4c01080311afa 0x1640a6403f80ba 0x210202cc1ff0e82 0xec05c40819822) (w 0x16408c811501aa 0x11c40208e0700ca 0x450a80810c22 0x25b4148834d0062))))) (q (q (q (q (w 0x180c010864103fe 0x1b6c01f800712ea 0x16c40228b7b12fe 0xd4367874512e6) (w 0xee02e80131afa 0x14d46028cc10511 0x1ec08082368083 0x2b4c094828908fa)) (q (w 0x19ac149821f0082 0x224c4368535014e 0x68c0d881c711a2 0x25cc3fc88b30076) (w 0x25d44bf874503fe 0x40038b7b0d9e 0x35f438680350042 0x72415d40018026))) (q (q (w 0x2dec009403b8aea 0x19043a0807e80b3 0x16400389c903fe 0x72401f80210076) (w 0x402e85b10aea 0x20ec32084608077 0xbe4003881b1316 0x21f450681f280ff)) (q (w 0x1fc01d8c6516f6 0x17401085750b62 0xee0098d7d007e 0x110c0da82e90005) (w 0x21dc3f9876917f6 0x1ac04e80691592 0x35dc4d940038766 0x196c64e406b800e)))) (q (q (q (w 0x28b441e88df01c6 0x21ac4388769154a 0xecc2dd8ac910ee 0x180c320812503fe) (w 0x31f43ad407f8db6 0x26744f8843913ba 0x1eb440d887d0462 0xecc001807f163e)) (q (w 0x409281ff00ba 0x1ac30180210c82 0x1645f986db007e 0x8a001c0130076) (w 0xa03fc0131aee 0x190403f8d891cee 0xec02c8bf300d6 0x4c010803f0002))) (q (q (w 0x35f462289808003 0x2752001c0010026 0x10201dc031188a 0x19dc4368a37090a) (w 0x13f4452885711ca 0x321c6d880dd0096 0x1e1c40d882f108e 0x2cc58f88c50fd6)) (q (w 0x190430189e70766 0x277c4cf825d16f6 0xd4000803b0042 0xc0e4805d0026) (w 0x862d481d88007 0xe0098c450005 0xc009800100ad 0x46bb80448003)))))) (q (q (q (q (q (w 0xd8a000c01300ba 0x16644d740038476 0xd636480008027 0xee4ea8015134d) (w 0xfe4d18015137d 0x268a020c59f0721 0x544d2404b8026 0x1b4402540579396)) (q (w 0x12e00085790046 0xd202cc2dd1361 0x164364404b8096 0x17669f800080b3) (w 0x12e0008d3f0095 0x1366a486850099 0x269203fc52b05a9 0x400380819ab2))) (q (q (w 0x22e6a18000810f 0x7aa04ac2f51681 0x305c1444097802a 0x2660e8830f03ea) (w 0x26204ec5db0799 0x26740ad40998a6a 0x16a429d86dd0f8a 0xde44d340a19406)) (q (w 0x235c0ea810c814f 0xd401186d112e2 0xd6045804b0dea 0xd2059c10f164d) (w 0x5a01ac0011a7e 0x2aba00bc1d50e96 0x1b444b840b98616 0x1bb205fc0b90177)))) (q (q (q (w 0x205dc0bb042a 0x19bc05f40c58126 0x35d43ee888317de 0x31405d85310806) (w 0xd4045804b0002 0xd404b80e0806b 0x469f808b0002 0x1b442cd82d2806b)) (q (w 0x22c000809300ba 0x2ee3688482812f 0x2fe0dd83b31c89 0x3004062c58f0661) (w 0x4d437680a70486 0x2ec05f83b30376 0xd404b805d0116 0x350400040358096))) (q (q (w 0x1743688035017a 0xd604580010126 0x24e00385270189 0x1b444d8804b0dea) (w 0xd4000808b007e 0x1b44043403580ba 0x15e40114035806a 0xd4000804b8d92)) (q (w 0x257c10a89748003 0x1740004035800e 0x165c0b1800c8003 0x17639b80d90852) (w 0x176c6c683950511 0x164c020847d0496 0xa22043c5410aa6 0x1f46d08bf108fa))))) (q (q (q (q (w 0xc342d081dc8117 0x2ca4293800d05b6 0x2c2c39b82f70672 0x350402b4097800e) (w 0x2ee3138e42814f 0x1e2043c59f010d 0x23e04783091836 0x2f60cf80fd02ed)) (q (w 0x2fe000833f03dd 0x123a05ec0010179 0x14f452f87f501b6 0xd3400c87f7164e) (w 0x452e40c58236 0x4368804e8193 0x33e2dc81be809f 0x407c816f00f1))) (q (q (w 0x34e5028c4e81a3 0x35648881af1059 0x10fc3f486ab14f9 0x3660e183b90e6a) (w 0x36e00081cd04a9 0x6c445081e711c1 0x1ec14440dd838e 0x40b5407b80ea)) (q (w 0x38e000817681bf 0x66a073c001040d 0x410540ed8002 0x3ce000821681e3) (w 0xf7a07cc0010499 0x407e41018002 0x416000810481fb 0xc82083c001033d)))) (q (q (q (w 0x4191410d8002 0x4660008952822f 0x3ea08ec00106dd 0x408540fb8002) (w 0x47e00083828217 0xe1a091c0010279 0x415841258002 0x4a60008160824f)) (q (w 0xf5a096c00115dd 0x41ec41338002 0x4de00083da826b 0x61209ec00107c5) (w 0x420841458002 0x160008004828f 0x16120a7c001176d 0x40c341538002))) (q (q (w 0x56e00081a682b3 0x7c20aec00106b9 0x426a415f8002 0x596000817a82c3) (w 0x148a0b3c00104d1 0x413d416b8002 0x5ce000829682df 0x16aa0bac0010a99)) (q (w 0x42e341778002 0x5fe00085e082f7 0x198a01cc0010071 0x410941838002) (w 0x61e00081ec830b 0xb62088c0010221 0x428d418d8002 0x6660008208832f))))))) (q (q (q (q (q (q (w 0xd3a0cdc00104e1 0x409c419f8002 0x68600083448273 0xcfa031c00100c5) (w 0x410841a58002 0x2ae00080aa834f 0xd0a0d6c0010731 0x408141b18002)) (q (w 0x6ce00082fa8207 0xd4a065c0010195 0x402a41b58002 0x96000802480ab) (w 0x35a097c001025d 0x401b40d78002 0x4c60008130806f 0x4e2000c0010371))) (q (q (w 0x45c04d41b7834a 0x6ee5f989e28373 0xe2c3558a1d0ca1 0x10a40218b9e837f) (w 0x7066a189e28087 0x2a4a008c0110d91 0x1d643e082ef016e 0x1e8c1618c4b0316)) (q (w 0x220c1db87e90fba 0x282c0678239065a 0x23841f981130b72 0x1b6c008896713ae) (w 0x44448040b78392 0x147424884b104ea 0x36541d081650dd2 0x44c2dc832d0fd2)))) (q (q (q (w 0x704008896711c2 0x350c4be40cf816e 0x24046df86e8838b 0xe840bb816506b2) (w 0xcb40e087e91b2a 0x238408985b9016e 0x54c067801112ce 0x350c4d640b7800e)) (q (w 0x2de05181c5016e 0x33e0b28a6b0511 0x33a068c16501a1 0x21c2cf80fd013a) (w 0x278c36d8734810f 0xfcc06880871182 0x21e05b801112ce 0x21c04ec04b1359))) (q (q (w 0x25c4008897c810f 0xa22008c0a3010e 0xa22043c17702ba 0x38a05bc0fd020a) (w 0x5fa067c105034e 0x33c5ce828901fa 0x12c0a981b1025e 0x3460038011021a)) (q (w 0x8ec1208129010d 0x4340da829306d2 0x34404e417f8362 0x27402789a2813b) (w 0x19c05240118022 0xaa2027c0c30182 0x1d0c0d94067834a 0x3e204ec1190616))))) (q (q (q (q (w 0x8f403340a5834e 0x35c04340c180ee 0x30e0d2810d025e 0x942068c1691919) (w 0x35e20c80af0206 0x29614481050149 0x45c08180c10135 0x69c144810101ce)) (q (w 0x6940cd8175017e 0x2960bb80a48137 0x19a05fc00702a5 0x272033c077048a) (w 0x3060d2830b01ae 0x40c3348a8101bd 0x6943a1809d015e 0x27c3da40af8232))) (q (q (w 0x1bdc27b865d0cb6 0x55c3d18a0d0316 0x6ac698888310fa 0x16e408984031416) (w 0xd9204fc1bd0db6 0x58206bc1651202 0x30c406b80fd01a2 0x26c460809f11c2)) (q (w 0x278c4e389d7132e 0x30c4b381650a82 0x26b400880071376 0x12c4dd81530096) (w 0x3462d1809f800e 0x14d4351866f0491 0x2741f387430616 0x167c2c983ce81af)))) (q (q (q (w 0x29421980730082 0xc2c0d281190186 0x6140ef80af013a 0x26b40d2870d015e) (w 0x12c0688011013e 0x1c02589bb02a6 0x1ce03186d48023 0x90405b409f8022)) (q (w 0x2fc04f40c386ce 0xde01b836081a3 0xd5a06fc6c3021a 0x15a408484850432) (w 0x29ba082c22f0ad6 0x4143ee85a71106 0x4161f9822f06ae 0x4340cc800f006d))) (q (q (w 0x1b6c084810512ba 0x168c03c8bf31aca 0x190430186c30a82 0xc406889b51366) (w 0xde003809f0022 0x226407b806f1499 0x3dc3378bde81ef 0xfcc4d98641037e)) (q (w 0x25ca082c007045e 0xb4201bc0d1006e 0xf4445c801119c2 0xde0688973006e) (w 0x25740cc800f01bd 0x44068809f006e 0x268a007c0111afa 0x1c007809f02a6)))))) (q (q (q (q (q (w 0x4624a8288801f 0xa0402a81b902b1 0x72451185ec806f 0x46c2d8897d07e6) (w 0x27e00780451a86 0x8ec12081290149 0x45432440d18362 0x5fc1b488e107ce)) (q (w 0x6c44be81c9008a 0x2dfa068c00f01a2 0x1142d880d10d4e 0x434067897d0392) (w 0x278c4b3800f0362 0x3c022809f0d92 0x3c02286c881a3 0x40474c80e681bf))) (q (q (w 0x23040d8810d001e 0x25f44b381c90726 0x11406886db01be 0x27e00785b1013e) (w 0x3464bf899313a5 0x2f3204fc073013d 0xb2432483c10ce2 0x22cc6928a150912)) (q (w 0x6436d85b116b2 0x25d44bc811b069a 0x278a089c0071996 0xed422841178d92) (w 0x4a60e485b105d2 0x4be1fb83ed0f71 0x14637183a500a1 0x2fec3f88a5b1ba5)))) (q (q (q (w 0x7242d880510f72 0x3d4094812f0252 0x34fc4f589d70b62 0x1460078045022e) (w 0x3c0288d3f12f9 0x16c41394051813e 0x28441640f58392 0x2862d88b990bda)) (q (w 0x1a43e9801b0165 0x31a427d84f50512 0x2844e88b7516da 0x214450a89971bbe) (w 0x332c4b3810d0392 0x1b6c2d889c70726 0x21b459a800711c2 0x277447087b90f2a))) (q (q (w 0x3d41f383f907da 0x259c0e4885113ae 0x271c1c988c11996 0x6e00386db0b62) (w 0x1b2400d8c4d1291 0x3c02285b10392 0x25d464c897c8037 0x3c04f80450036)) (q (w 0x88200dc00700a2 0x2dec0684051824a 0x3c0c184eb0062 0x28452240b38036) (w 0x9cc1f689dd0f2a 0x5b450a885105d6 0x21d44af896312c2 0x72466586db0032))))) (q (q (q (q (w 0xc40c180070b62 0x6c04f800f008a 0x147456a40a18166 0x1eac064800d0296) (w 0x5b42d085950f0a 0x20c3578d4f090a 0x46c70c822f0226 0x25b436d818312aa)) (q (w 0xc44bb86410c06 0x284022800712ea 0x6c04f800f0166 0x61406b81de8037) (w 0x69400785b10182 0x28641989e2813f 0x77c0338085013d 0x61405780a502f2))) (q (q (w 0xc2c05081190e86 0x1142aa81a50136 0x27844f14085801e 0x20c4168b5e813f) (w 0x34fc2d188c113a2 0x20e08d85b1013e 0x34fc47081711141 0x1e1452b81170232)) (q (w 0x46c26180830ac6 0xe7c4b340838b62 0x1042a88060813f 0x4cc09b808703be) (w 0x4643a18185031a 0x3b40c3819713c6 0x214041809f021a 0x3c00d80450aaa)))) (q (q (q (w 0xe241e08da28083 0x28541398a4503d2 0x16c40de8d251a1e 0x26c46040618db6) (w 0x34fc4eb89c700c2 0xd3400c80450236 0x1c00d8041001e 0xe8403380a48107)) (q (w 0x6f42b984890f52 0x26c0d281871162 0x3a640524085800e 0x259c4608141037a) (w 0x1140d2809b010a 0x104007801b0106 0x12241528a128107 0x1b6c2d88a151a4a))) (q (q (w 0x882042c34d0032 0x324c0888879011a 0x22841878099015a 0x1e42778085038e) (w 0x16542d88657173e 0x130c470819b039e 0x275c4e380611182 0x1c1a680190236)) (q (w 0x3c00d80451a7e 0xb32041c0830082 0x9cc08a83890782 0x6f40308489148a) (w 0x271c4b381971182 0x11406f899713ae 0x16c402086db0106 0x1c007801b086a))))))))) (q (q (q (q (q (q (q (w 0x393a00dc01b1afa 0x6c4de800f1a7e 0x2ff405d83568083 0x46c0118a05145a) (w 0x1861f9800f0036 0x117403283d10299 0x14d424281050962 0x8bc32080f71c32)) (q (w 0x2364030878500e6 0x46c1f984c30b4e 0x1b6c01189b31002 0x26d400789730082) (w 0x3e003801b0062 0x8e08680c302d5 0x26ec007818312b9 0x28a007c01b01be))) (q (q (w 0x311c062401b8036 0x6a020c11b16ce 0x1b44007c00f1afa 0x34fc00389a50037) (w 0x3c2f3806a80c3 0x1860038061138e 0x1ae07884330365 0x4e00d8013001d)) (q (w 0x166c45b80ef07b9 0x6c4b88013001e 0x19c08580a48027 0x2e44d381a50cfa) (w 0x14c4363863f0c8a 0x6c007801300c2 0x90c600859c8027 0x1b1c31f864509ce)))) (q (q (q (w 0x18400789af12b6 0x49a033c01b0026 0xd8c045859b01fa 0x19144d381b10486) (w 0x18400786c70c7e 0x1bd4009895b021a 0x256c10a801b00ce 0x4e007801b0026)) (q (w 0x3c009801b0e25 0x338200dcd3f0027 0x3c2cd88c101fe 0x19e007859913c6) (w 0x6c44b381a512fa 0x16640dd40838036 0x19a042c00f0bce 0x40446040878036))) (q (q (w 0x22e1d083b901ce 0x2d8c4708df30045 0x259c08680cf0116 0x20c042870d010e) (w 0x1a92011c0130036 0x1c00785310cea 0x1c341a6806b010f 0xc2c3a580850dea)) (q (w 0x292035c00f036e 0x1d2c0a0808701e2 0x1ac4b3830b001e 0x21437a802312fa) (w 0x356400dc01b0106 0x3b409c402380c2 0x8c033896680c3 0x1ae0038b1480cf))))) (q (q (q (q (w 0x1c5c4e8831d1105 0x2544035866f0cf6 0x278c36d874b0b2e 0x100c00985c10b32) (w 0x2384298801b12ce 0x8c033897d001e 0x8c033897d002e 0x166c0074017801e)) (q (w 0x278c1dc8b6280cf 0x3c03388c10b32 0x38a033c97d11c2 0x37e2028c00700a2) (w 0x1c085844d0162 0xad415182ae80d7 0x57411080e9060e 0x25440358135027a))) (q (q (w 0x3b408a85c10b2e 0x22842cc89e30db6 0x19c3a5812303b6 0x238400b801b021a) (w 0x3c00985310046 0xc1c1104083800e 0x1ac09a815d08aa 0x20c1f3859712a2)) (q (w 0x48c2cc80ed0a62 0x6c08680670e96 0x8c009800f002e 0x28443f54013800e) (w 0x19e1dc86db10ba 0x37cc3f980330051 0x2b2405689f710ee 0x19c45081d312a2)))) (q (q (q (w 0x278c1dc8ca907ce 0x14c42cd88c10b32 0x1844be80ab0036 0x5c011800f0026) (w 0x24cc5688e5a8027 0x3c6bb8012802f 0x1c69f8056801f 0x4e00389c7001e)) (q (w 0x5bc2cf85df0601 0x8e6a080128037 0x27944d6802d13c5 0x2bd2014c00f0046) (w 0x2384726802d87e2 0x278c00789e50036 0xa6014802312ce 0xa2464681070a95))) (q (q (w 0x301c03c8cb5016e 0x1bd436881650a82 0xce00789e5135a 0xca02bc3ef0519) (w 0x8c0148621016a 0x7240d44033800e 0x121c02340618772 0x24c4f240678b5e)) (q (w 0x114041c00f0dea 0x21601980230052 0x21e2d785151c01 0x9402784db0c25) (w 0x20bc5b987811076 0x196c6678517106e 0x674542877b0f4a 0x7241db84371b3e)))))) (q (q (q (q (q (w 0x3a3c5a3402587de 0x941928a850cba 0x180c09083ef010e 0x5ca012c1c90236) (w 0x73403f82ab012a 0x165401288a111fa 0x349411c802d11c2 0x6404989bb0392)) (q (w 0x275c01486f50026 0x8c4b3811b13ca 0x13e00780850066 0x238403080831375) (w 0x1c04269849c80c3 0x2c1a03fc65b160e 0xee402d87b50cba 0x184c14d8e6e80b7))) (q (q (w 0x21c43f9883d0886 0x2c1c38084d310ee 0xfbc1dc805b0cb6 0x349411c802519ca) (w 0x24408d860300ce 0x230407f80610302 0x1bd40098019009e 0x259c4f289d70052)) (q (w 0x3c04280330046 0xa2409687c88027 0x43421380028047 0x2dc01140038362) (w 0x1c00780a68047 0x78408e40259a7e 0xd8c029813f0206 0x564011824106ce)))) (q (q (q (w 0xc0d8810d019e 0x2d4009802513ca 0x1c00784350c42 0x34fc00780588007) (w 0x8e60080788027 0x9ac11f80fb01e5 0x9608081070046 0xe41a582b90199)) (q (w 0x69c23e8cd90342 0x50c012807d0512 0x8a012c0070202 0xdc13c80bd04da) (w 0x16540cf8025001e 0x962cc80968047 0xec0098d43007e 0x3202009c00f0006))) (q (q (w 0x34fc0094029890a 0x279409589ac8027 0x3232019c00f0026 0x125c65a8ced016e) (w 0x15044f286790262 0x26b47398033001e 0xc00989d113ca 0xd2c18f4033801e)) (q (w 0x1d840178b9f001a 0xf9c2d38b65009a 0x23041dc8ce51a1e 0x15d40e4811b0046) (w 0xb4470801b13c6 0xc4e880330cf2 0x3c00989e512ce 0xc01289d08047))))) (q (q (q (q (w 0x4c01189bb13ca 0x44e84023801e 0xc011801313ca 0xa3a000c073001e) (w 0x69405e807d034a 0x3c000898100e2 0x546a280e08007 0x4e00780010006)) (q (w 0x6cc03b805500d9 0x1ce418580cb014a 0x4009897d034a 0x57c04e40138006) (w 0x5469f80e08047 0x5600780010006 0x44be80230125 0x4c00a89bb0006))) (q (q (w 0x17ec60489508007 0x18c68589808027 0x600780010006 0x60008d7d0005) (w 0x8bc1ab862b018d 0x142001c001001e 0x8a406c4015820e 0x2a2011c00107de)) (q (w 0x1bec36e8a850b5e 0x283452d865b075a 0xbb43f587f115ee 0x70c65d83b910ba) (w 0x1ec06d40258002 0xf9c199402f8a6a 0x5f408840338cde 0x834006807b1926)))) (q (q (q (w 0x73429a85950b42 0xde08081a105fa 0x123401ccc991395 0xee0038001001e) (w 0xdc03282671149 0x1214472851d0962 0x38640e4802d001a 0x16542d08641045e)) (q (w 0xc46be89d51302 0x1c44e5803b13ca 0x40a9811b091a 0x201bc007001e) (w 0xe6003800f0072 0xfe00082ed184d 0xfa43b68ce901a5 0x2efc00b878507de))) (q (q (w 0x14d42588065029a 0x1214243803f114a 0x2604320822f1c32 0x27940188d7d13aa) (w 0xdc46281bd0072 0x272c4ef81530236 0x1c000800f091a 0xec0c189e4802f)) (q (w 0x5e007801712d6 0x1b444d88a751395 0xc6003800f0002 0x26fc018840b13c9) (w 0x42a00bc00f002e 0xc60f381d11c5a 0x36a01bc0bf0001 0x295c0a688a100ca))))))) (q (q (q (q (q (q (w 0x2a1201cc0010236 0x333c02b8b47065e 0x46c0e48d250472 0x1e3c41b878d0fe2) (w 0x328c60b80148077 0xec4508167039a 0x4042ca8b9f0072 0x6c4f181c913ae)) (q (w 0x10200ac001188a 0x21ac3ee878f1406 0x16c32d870110ee 0x343c01287b90b5e) (w 0x230401183b91976 0x278c11c8d25002a 0x9f401688e10036 0x275c00c84350392))) (q (q (w 0xdc08d8c45138e 0x560038001002e 0x75c187808f06bd 0x295c0a688a100ca) (w 0x40cd80dd0236 0x89c01489d08047 0x132439f893f004b 0x238401187851406)) (q (w 0x4622813b003e 0x238411780d4803f 0x278c15f801b13a2 0x392011c00112fa) (w 0x1cfc41c4029800e 0x7ec01489d1193a 0x271c37a82990cba 0x1832014c0070002)))) (q (q (q (w 0x316427885190c82 0x157c2f586ad1b8e 0x20ec4108a5b127e 0xa412f87d50fb6) (w 0xc3c08d89d70b66 0x44e388131142 0xc44704029800e 0x1fec40180230052)) (q (w 0x19429a88ed0eba 0x5240a688a101d6 0x46c52b8069188e 0x25f400f88c1037a) (w 0x7e0008017188a 0x6e00d891111c1 0x6bc39f802513fd 0x8e0008a030b66))) (q (q (w 0xc150865d0679 0x744e886410c06 0x6c4f1802311c2 0x20ec5028aa5106e) (w 0x7c3c387850f1e 0x6408d801512fa 0x31144e389d7006e 0x259c0038001002e)) (q (w 0xdc0228017188a 0x5c02584650096 0x10a402680788007 0x311402489e2802b) (w 0x439781528033 0x311c002853d000e 0x265c0e480691c22 0x54c08a8017188a))))) (q (q (q (q (w 0x16cc72880070002 0x1c00081530392 0x180c3208b4e800b 0x9c11389d104c2) (w 0x53c6d480150402 0x1a45978e210212 0x5b44cb89c7021a 0x21b401788a100de)) (q (w 0x560038001188a 0xa140fb82c704c1 0x2d1c1d083a701e6 0x1ec43f889b90396) (w 0xbb400a878b0f1a 0x21b401788a100de 0x5b4080800511c2 0x54c0e4810d069a))) (q (q (w 0x5c00c8c4513ae 0x16003800f0002 0x5608a85b31a1d 0xbb41928c9108a1) (w 0x1fc404401b8002 0x761dc802100ce 0x32442568485008d 0x2d9400684d108ea)) (q (w 0x7200fc67905ae 0xf200ec0010c82 0x58450c808902a2 0x2d94006807b09a2) (w 0x274433c82d7003e 0x1ddc00d88a1003a 0x43c4b288ed102e 0x32ec4cb89d70212)))) (q (q (q (w 0x271c1dc801511c2 0x7244ca8c4502a6 0x2742006c0070002 0x194476801f003a) (w 0x5240a688a101d6 0x265c4eb800d0056 0x271c1dc801511c2 0x462281c902a6)) (q (w 0xe6c4cd400d800e 0x28343f88c2d0886 0x10c00687870f1a 0x32ec00a88e10852) (w 0x271c00288c10772 0x7241a68c4513ae 0x400b801902a6 0x54c0228007001e))) (q (q (w 0x1c00080030096 0x1440b28008800b 0x5140ad80b70326 0x25f4076811f02f6) (w 0x26000810d188a 0x12c004800508c9 0x26b2001c0170006 0x1c00086d10102)) (q (w 0x366228d3f000b 0x62442981550ed9 0x23cc66485590cee 0x1f6c42587a11806) (w 0x27443208b570fb2 0xb8417482e31652 0xfc408d89c713ae 0x560038001001e)))))) (q (q (q (q (w 0x2c65f80b7024d 0x23dc5ab831313a2 0x5421d87e9140a 0x14c447081dd07e2) (w 0xee439b82db0346 0x230421a859913c6 0x42005c001188a 0x287c2908161028e)) (q (w 0x19fc0c88195031e 0x31142e8895102c6 0x1c82008c73705b6 0x4b45fc89510cfe) (w 0x5662287370b2e 0x1d43c28bf11a71 0x5407480b71c22 0x23840ee800b07e2))) (q (q (w 0x1400689670022 0x311416d827d0b36 0x10d400180170e6e 0xad407c40058002) (w 0x1b422284470d42 0x25440b1867f00d6 0xb6c2988c450b2e 0xcc5ab400b8e6e)) (q (w 0xabc3c28a0501a6 0x1904117800b01d2 0xce40ed89d11142 0x17c4be811b0dea) (w 0x34fc4b389c71476 0x38439b8c4505b6 0x1b442f38017000a 0x3c00380010006)))) (q (q (w 0x1c0408000800b 0x1e00186d11a7e 0x1a8415a82b701e5 0xc144a883090cfe) (w 0x6b4086859717f2 0x4a005c5310e6e 0x2c05b80750aa2 0x166c02e81dd000e)) (q (w 0x140d6873705b6 0x1e21a8003002e 0x240708a750069 0x1b44002834d000e) (w 0x3c0008003002e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728058 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R u1 Z5 1),(R u1 Z5 1)⟩,Z899,Z1571,Z2488⟩,⟨⟨(R Z188 u76 76),Z3885,(R Z188 u76 76),(R Z188 u76 76)⟩,(R Z1040 u116 116),(R u106 Z1755 106),(R u120 Z2841 120)⟩,⟨⟨(R u106 Z503 106),Z3999,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1220,(R u101 Z1986 101),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z724,Z4078,Z724,Z724⟩,(R Z1441 u76 76),(R Z2299 u46 46),Z3399⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,Z932,Z1592,Z2594⟩,⟨⟨Z318,Z3915,Z318,Z318⟩,(R u21 Z1080 21),Z1817,(R u120 Z2909 120)⟩,⟨⟨Z532,Z4018,Z532,Z532⟩,(R u121 Z1265 121),(R u120 Z2045 120),(R Z3258 u123 123)⟩,⟨⟨Z776,Z4102,Z776,Z776⟩,Z1500,(R u110 (R u106 Z2373 106) 110),Z3465⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3782,(R u1 Z91 1),(R u1 Z91 1)⟩,Z970,(R (R Z1631 u28 28) u64 64),Z2651⟩,⟨⟨Z377,Z3958,Z377,Z377⟩,(R u21 Z1131 21),(R u101 Z1891 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u12 Z574 12),Z4037,(R u12 Z574 12),(R u12 Z574 12)⟩,Z1331,(R u121 (R u106 Z2093 106) 121),(R u120 Z3304 120)⟩,⟨⟨Z792,Z4141,Z792,Z792⟩,Z1520,Z2401,Z3545⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3841,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1010 u28 28),(R u37 (R u1 Z1666 1) 37),(R u120 Z2790 120)⟩,⟨⟨(R u65 Z443 65),Z3978,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,(R u110 (R u101 Z1933 101) 110),(R u57 Z3117 57)⟩,⟨⟨(R Z644 u5 5),Z4058,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1384,(R Z2194 u59 59),Z3331⟩,⟨⟨(R Z828 u76 76),Z4161,(R Z828 u76 76),(R Z828 u76 76)⟩,Z1550,Z2429,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,Z906,Z1577,Z2541⟩,⟨⟨(R Z270 u5 5),Z3898,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1061 85),Z1784,Z2858⟩,⟨⟨Z512,Z4003,Z512,Z512⟩,(R u120 Z1224 120),(R u101 Z1997 101),(R u110 Z3204 110)⟩,⟨⟨Z747,Z4086,Z747,Z747⟩,(R u21 Z1449 21),(R u110 (R u101 Z2311 101) 110),Z3434⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R u65 Z62 65),(R u65 Z62 65)⟩,Z941,Z1598,(R Z2615 u59 59)⟩,⟨⟨Z333,Z3941,Z333,Z333⟩,(R u85 Z1103 85),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u57 Z2924 57)⟩,⟨⟨Z555,Z4024,Z555,Z555⟩,(R u121 Z1277 121),(R u120 (R u100 Z2049 100) 120),(R Z3263 u123 123)⟩,⟨⟨Z780,Z4127,Z780,Z780⟩,Z1506,Z2383,Z3505⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3787,(R u1 Z102 1),(R u1 Z102 1)⟩,Z982,Z1643,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z401,Z3962,Z401,Z401⟩,(R u21 Z1142 21),(R u101 Z1896 101),(R (R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R (R u12 Z588 12) u28 28),Z4043,(R (R u12 Z588 12) u28 28),(R (R u12 Z588 12) u28 28)⟩,(R Z1339 u122 122),(R u121 Z2106 121),Z3309⟩,⟨⟨(R u12 Z796 12),Z4146,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1532,Z2414,Z3564⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3868,(R u12 Z149 12),(R u12 Z149 12)⟩,(R Z1015 u28 28),(R u101 (R u65 Z1692 65) 101),(R u120 Z2794 120)⟩,⟨⟨Z459,Z3982,Z459,Z459⟩,Z1193,(R u110 (R u101 Z1939 101) 110),(R u121 Z3137 121)⟩,⟨⟨Z657,Z4063,Z657,Z657⟩,(R Z1392 u123 123),(R (R Z2217 u108 108) u123 123),Z3339⟩,⟨(R u21 (R u1 Z842 1) 21),Z1554,(R (R Z2456 u46 46) u64 64),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,Z923,Z1583,(R Z2565 u58 58)⟩,⟨⟨Z288,Z3902,Z288,Z288⟩,(R u85 Z1066 85),(R u100 Z1796 100),(R u120 Z2894 120)⟩,⟨⟨(R u12 Z517 12),Z4008,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1229,Z2009,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z756,Z4090,Z756,Z756⟩,Z1470,(R u110 Z2358 110),Z3443⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,Z946,Z1603,Z2632⟩,⟨⟨(R Z349 u69 69),Z3945,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1107 85),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u57 Z2928 57)⟩,⟨⟨(R Z559 u76 76),Z4028,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1305,(R u120 (R u100 Z2054 100) 120),(R u120 Z3295 120)⟩,⟨⟨(R u12 Z784 12),Z4132,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1512,Z2388,Z3512⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R u65 Z115 65),(R u65 Z115 65)⟩,Z988,Z1650,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z405,Z3966,Z405,Z405⟩,(R u85 Z1156 85),Z1905,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z618,Z4048,Z618,Z618⟩,(R (R Z1363 u28 28) u59 59),(R u110 (R u106 Z2161 106) 110),Z3318⟩,⟨⟨Z811,Z4151,Z811,Z811⟩,Z1539,Z2418,Z3570⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3876,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1023,Z1712,Z2823⟩,⟨⟨(R u12 Z471 12),Z3986,(R u12 Z471 12),(R u12 Z471 12)⟩,(R Z1206 u56 56),(R u37 Z1959 37),(R u121 Z3150 121)⟩,⟨⟨(R Z694 u46 46),Z4069,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1424,(R Z2222 u123 123),Z3352⟩,⟨(R u85 (R u65 Z868 65) 85),Z1559,(R Z2460 u64 64),Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3716,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z927,Z1587,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R Z298 u69 69),Z3909,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1076,(R u100 Z1800 100),(R u120 Z2905 120)⟩,⟨⟨(R u12 Z521 12),Z4014,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u57 Z1245 57),(R (R Z2034 u36 36) u56 56),Z3239⟩,⟨⟨Z772,Z4098,Z772,Z772⟩,(R u85 Z1488 85),(R u110 (R u106 Z2367 106) 110),Z3454⟩⟩,⟨⟨⟨Z87,Z3775,Z87,Z87⟩,Z959,Z1614,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z365,Z3952,Z365,Z365⟩,(R u85 Z1112 85),(R u37 Z1879 37),(R u121 Z2941 121)⟩,⟨⟨(R Z563 u76 76),Z4033,(R Z563 u76 76),(R Z563 u76 76)⟩,(R Z1313 u58 58),Z2064,(R u120 Z3299 120)⟩,⟨⟨(R u12 Z788 12),Z4136,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1516,Z2392,Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,Z996,Z1656,Z2753⟩,⟨⟨(R u1 Z417 1),Z3972,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1168 85),(R u37 Z1911 37),Z3105⟩,⟨⟨Z631,Z4052,Z631,Z631⟩,(R Z1367 u59 59),Z2175,Z3323⟩,⟨⟨Z819,Z4157,Z819,Z819⟩,Z1543,Z2425,Z3577⟩⟩,⟨⟨⟨Z179,Z3880,Z179,Z179⟩,Z1036,(R u100 Z1751 100),(R u120 Z2837 120)⟩,⟨⟨Z491,Z3991,Z491,Z491⟩,Z1216,(R u37 Z1969 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u110 Z707 110),Z4073,(R u110 Z707 110),(R u110 Z707 110)⟩,Z1431,(R u12 Z2242 12),Z3378⟩,⟨Z894,Z1563,(R u110 Z2475 110),Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,Z901,Z1572,(R u57 Z2490 57)⟩,⟨⟨Z258,Z3886,Z258,Z258⟩,(R Z1041 u116 116),(R u106 Z1758 106),(R u120 Z2842 120)⟩,⟨⟨(R u106 Z504 106),Z4000,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u120 Z1221 120),(R u101 Z1987 101),(R u110 Z3187 110)⟩,⟨⟨Z736,Z4083,Z736,Z736⟩,(R Z1444 u76 76),(R u110 (R u101 Z2304 101) 110),Z3417⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3724,(R u1 Z39 1),(R u1 Z39 1)⟩,Z933,Z1595,Z2604⟩,⟨⟨(R Z323 u5 5),Z3916,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1083 21),(R u100 Z1848 100),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z550,Z4019,Z550,Z550⟩,(R u121 Z1268 121),Z2046,(R Z3259 u123 123)⟩,⟨⟨Z777,Z4124,Z777,Z777⟩,Z1501,(R u110 (R u106 Z2374 106) 110),Z3467⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3783,(R u1 Z92 1),(R u1 Z92 1)⟩,Z971,(R (R Z1632 u28 28) u64 64),Z2656⟩,⟨⟨Z379,Z3959,Z379,Z379⟩,(R u21 Z1132 21),(R u101 Z1892 101),Z3052⟩,⟨⟨(R u12 Z578 12),Z4040,(R u12 Z578 12),(R u12 Z578 12)⟩,(R Z1336 u122 122),(R u121 (R u106 Z2096 106) 121),(R u120 Z3305 120)⟩,⟨⟨Z793,Z4142,Z793,Z793⟩,Z1527,Z2409,Z3546⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,(R Z1011 u28 28),(R u37 (R u1 Z1672 1) 37),(R u120 Z2791 120)⟩,⟨⟨(R u65 Z446 65),Z3979,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1187,(R u101 Z1934 101),(R u57 Z3118 57)⟩,⟨⟨Z645,Z4059,Z645,Z645⟩,(R Z1389 u123 123),(R Z2195 u59 59),Z3333⟩,⟨⟨(R Z829 u76 76),Z4165,(R Z829 u76 76),(R Z829 u76 76)⟩,Z1551,Z2432,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R u65 Z22 65),(R u65 Z22 65)⟩,Z920,Z1579,Z2554⟩,⟨⟨(R Z272 u5 5),Z3899,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1062 85),Z1785,(R u120 Z2887 120)⟩,⟨⟨(R u12 Z513 12),Z4004,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u120 Z1226 120),(R u101 Z1998 101),(R Z3206 u122 122)⟩,⟨⟨Z749,Z4087,Z749,Z749⟩,(R u21 Z1452 21),(R u101 Z2316 101),Z3436⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,Z943,Z1599,(R Z2616 u59 59)⟩,⟨⟨Z334,Z3942,Z334,Z334⟩,(R u85 Z1104 85),(R (R u100 Z1866 100) u108 108),(R u57 Z2925 57)⟩,⟨⟨Z556,Z4025,Z556,Z556⟩,(R u121 Z1280 121),(R u100 Z2050 100),Z3291⟩,⟨⟨Z781,Z4128,Z781,Z781⟩,Z1507,Z2385,Z3508⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3789,(R u1 Z103 1),(R u1 Z103 1)⟩,Z983,Z1645,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z402,Z3963,Z402,Z402⟩,(R u21 Z1143 21),(R u101 Z1898 101),(R (R (R (R Z3076 u28 28) u58 58) u59 59) u188 188)⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z4044,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,(R Z1340 u122 122),(R u121 Z2109 121),(R u120 Z3310 120)⟩,⟨⟨Z797,Z4147,Z797,Z797⟩,Z1533,Z2415,Z3566⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3873,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1017,(R u101 (R u65 Z1698 65) 101),(R u120 Z2795 120)⟩,⟨⟨(R u12 Z460 12),Z3983,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1196,(R u110 (R u101 Z1940 101) 110),(R u121 Z3138 121)⟩,⟨⟨(R Z669 u69 69),Z4064,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1393 u123 123),(R (R Z2219 u108 108) u123 123),Z3341⟩,⟨(R u21 (R u1 Z847 1) 21),Z1556,(R Z2457 u46 46),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3691,(R u65 Z27 65),(R u65 Z27 65)⟩,Z924,Z1584,(R Z2566 u58 58)⟩,⟨⟨Z290,Z3903,Z290,Z290⟩,(R u85 Z1068 85),(R u100 Z1797 100),(R u120 Z2899 120)⟩,⟨⟨(R u12 Z518 12),Z4011,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1235,Z2011,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z757,Z4092,Z757,Z757⟩,(R u85 Z1475 85),(R u110 (R u106 Z2361 106) 110),Z3446⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,Z954,Z1605,Z2636⟩,⟨⟨(R Z352 u69 69),Z3946,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1108 85),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z560 u76 76),Z4029,(R Z560 u76 76),(R Z560 u76 76)⟩,(R (R Z1310 u28 28) u58 58),(R u100 Z2055 100),Z3296⟩,⟨⟨Z785,Z4133,Z785,Z785⟩,Z1513,Z2389,Z3515⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3820,(R u65 Z116 65),(R u65 Z116 65)⟩,Z989,Z1653,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z406,Z3967,Z406,Z406⟩,(R u85 Z1157 85),(R u37 Z1906 37),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z619,Z4049,Z619,Z619⟩,(R (R Z1364 u28 28) u59 59),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3319⟩,⟨⟨Z812,Z4152,Z812,Z812⟩,Z1540,Z2420,Z3572⟩⟩,⟨⟨⟨Z173,Z3877,Z173,Z173⟩,Z1027,(R (R Z1734 u36 36) u42 42),Z2824⟩,⟨⟨(R u12 Z473 12),Z3987,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1213,(R u37 Z1960 37),Z3155⟩,⟨⟨(R Z695 u46 46),Z4070,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1425,Z2229,Z3353⟩,⟨(R u85 (R u65 Z873 65) 85),Z1560,(R (R Z2461 u46 46) u64 64),Z3619⟩⟩⟩,⟨⟨⟨⟨Z35,Z3718,Z35,Z35⟩,Z929,Z1588,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z305,Z3910,Z305,Z305⟩,(R u21 Z1077 21),(R u100 Z1801 100),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R u12 Z522 12),Z4015,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u57 Z1248 57),(R u100 Z2042 100),Z3240⟩,⟨⟨Z773,Z4099,Z773,Z773⟩,(R u85 Z1490 85),(R u110 (R u106 Z2368 106) 110),Z3456⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,Z967,(R Z1627 u28 28),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z371,Z3953,Z371,Z371⟩,Z1128,(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121)⟩,⟨⟨(R u12 Z566 12),Z4034,(R u12 Z566 12),(R u12 Z566 12)⟩,(R (R Z1314 u28 28) u58 58),(R u57 Z2076 57),Z3300⟩,⟨⟨(R u12 Z789 12),Z4138,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1517,Z2394,Z3522⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3833,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1001,Z1657,Z2770⟩,⟨⟨(R u65 Z434 65),Z3973,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1169 85),(R u37 Z1912 37),(R u57 Z3106 57)⟩,⟨⟨(R Z639 u5 5),Z4055,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1369,Z2177,Z3325⟩,⟨⟨Z823,Z4158,Z823,Z823⟩,Z1544,Z2426,Z3578⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3881,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z1037 u116 116),(R u106 (R u100 Z1752 100) 106),(R u120 Z2838 120)⟩,⟨⟨(R u106 Z492 106),Z3992,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u120 Z1217 120),(R u37 Z1970 37),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u110 Z713 110),Z4074,(R u110 Z713 110),(R u110 Z713 110)⟩,Z1433,(R (R Z2244 u36 36) u42 42),Z3388⟩,⟨Z896,Z1565,(R u110 Z2476 110),Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3661,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z903,Z1573,(R u121 Z2516 121)⟩,⟨⟨Z261,Z3896,Z261,Z261⟩,(R u21 (R Z1059 u5 5) 21),Z1765,Z2849⟩,⟨⟨(R u106 Z505 106),Z4001,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1222,(R u101 Z1995 101),(R u110 Z3198 110)⟩,⟨⟨Z737,Z4084,Z737,Z737⟩,(R Z1445 u76 76),(R u110 (R u101 Z2307 101) 110),Z3432⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3730,(R u1 Z43 1),(R u1 Z43 1)⟩,Z934,Z1596,Z2607⟩,⟨⟨(R Z326 u5 5),Z3917,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1085 21),(R u100 Z1851 100),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z551,Z4020,Z551,Z551⟩,(R u121 Z1271 121),(R u120 Z2047 120),(R Z3260 u123 123)⟩,⟨⟨(R u12 Z778 12),Z4125,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1503,(R u110 Z2379 110),Z3488⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3784,(R u1 Z100 1),(R u1 Z100 1)⟩,Z972,Z1638,Z2662⟩,⟨⟨Z396,Z3960,Z396,Z396⟩,(R u21 Z1133 21),(R u101 Z1894 101),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4041,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,(R Z1337 u122 122),(R u121 (R u106 Z2100 106) 121),(R u120 Z3307 120)⟩,⟨⟨(R u12 Z794 12),Z4143,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1529,Z2411,Z3557⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,(R Z1013 u28 28),(R u37 (R u1 Z1677 1) 37),(R u120 Z2792 120)⟩,⟨⟨(R u65 Z449 65),Z3980,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1188,(R u110 (R u101 Z1936 101) 110),(R u57 Z3124 57)⟩,⟨⟨Z647,Z4060,Z647,Z647⟩,(R Z1390 u123 123),(R Z2196 u59 59),Z3335⟩,⟨⟨Z830,Z4166,Z830,Z830⟩,Z1552,Z2434,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,Z921,Z1580,(R Z2562 u58 58)⟩,⟨⟨Z284,Z3900,Z284,Z284⟩,(R u85 Z1064 85),(R Z1787 u36 36),(R u120 Z2888 120)⟩,⟨⟨(R u12 Z515 12),Z4006,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u120 Z1227 120),(R u101 Z1999 101),Z3211⟩,⟨⟨Z751,Z4088,Z751,Z751⟩,(R u21 Z1458 21),(R u101 Z2317 101),Z3437⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,Z944,Z1600,(R Z2618 u59 59)⟩,⟨⟨Z335,Z3943,Z335,Z335⟩,(R u85 Z1105 85),(R (R u100 Z1867 100) u116 116),(R u57 Z2926 57)⟩,⟨⟨Z557,Z4026,Z557,Z557⟩,Z1282,(R u120 Z2051 120),(R u120 Z3292 120)⟩,⟨⟨(R u12 Z782 12),Z4130,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1510,Z2386,Z3509⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3791,(R u1 Z104 1),(R u1 Z104 1)⟩,Z984,Z1646,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z403,Z3964,Z403,Z403⟩,(R u21 Z1144 21),(R u101 Z1901 101),(R (R (R (R Z3077 u28 28) u59 59) u64 64) u188 188)⟩,⟨⟨(R (R u12 Z590 12) u28 28),Z4045,(R (R u12 Z590 12) u28 28),(R (R u12 Z590 12) u28 28)⟩,Z1341,(R u110 (R u106 Z2148 106) 110),Z3313⟩,⟨⟨Z805,Z4148,Z805,Z805⟩,Z1537,Z2416,Z3568⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3874,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1018,(R u101 (R u65 Z1703 65) 101),Z2804⟩,⟨⟨(R u12 Z462 12),Z3984,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1199,(R u101 Z1941 101),(R u121 Z3143 121)⟩,⟨⟨Z671,Z4065,Z671,Z671⟩,Z1421,(R (R Z2220 u108 108) u123 123),Z3347⟩,⟨(R u21 (R u1 Z849 1) 21),Z1557,(R (R Z2458 u46 46) u64 64),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3694,(R u65 Z31 65),(R u65 Z31 65)⟩,Z925,Z1585,Z2577⟩,⟨⟨Z292,Z3905,Z292,Z292⟩,(R u85 Z1069 85),(R u100 Z1798 100),(R u120 Z2900 120)⟩,⟨⟨(R u12 Z519 12),Z4012,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u57 Z1239 57),Z2020,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z758,Z4093,Z758,Z758⟩,(R u85 Z1482 85),(R u110 (R u106 Z2362 106) 110),Z3447⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,Z956,Z1606,Z2639⟩,⟨⟨Z353,Z3948,Z353,Z353⟩,(R u85 Z1109 85),(R u37 Z1873 37),(R u121 Z2939 121)⟩,⟨⟨(R Z561 u76 76),Z4031,(R Z561 u76 76),(R Z561 u76 76)⟩,(R (R Z1311 u28 28) u58 58),(R u120 (R u100 Z2056 100) 120),Z3297⟩,⟨⟨Z786,Z4134,Z786,Z786⟩,Z1514,Z2390,Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,Z990,Z1654,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u1 Z408 1),Z3968,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1166 85),(R u37 Z1908 37),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z621,Z4050,Z621,Z621⟩,(R (R Z1365 u28 28) u59 59),Z2170,Z3321⟩,⟨⟨Z813,Z4153,Z813,Z813⟩,Z1541,Z2421,Z3574⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3878,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1029,(R u106 (R u100 Z1749 100) 106),(R Z2829 u56 56)⟩,⟨⟨Z476,Z3988,Z476,Z476⟩,Z1214,(R u37 Z1961 37),Z3158⟩,⟨⟨(R Z697 u46 46),Z4071,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1427,(R u12 Z2230 12),Z3372⟩,⟨(R u85 (R u65 Z875 65) 85),Z1561,(R u110 Z2463 110),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,Z930,Z1589,(R Z2592 u122 122)⟩,⟨⟨Z308,Z3912,Z308,Z308⟩,(R u21 Z1078 21),Z1808,(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z528,Z4016,Z528,Z528⟩,(R u57 Z1251 57),(R u120 (R u100 Z2043 100) 120),Z3241⟩,⟨⟨Z774,Z4100,Z774,Z774⟩,(R u85 Z1493 85),(R u110 Z2369 110),Z3458⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3778,(R u1 Z89 1),(R u1 Z89 1)⟩,Z968,(R (R Z1628 u28 28) u64 64),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z372,Z3954,Z372,Z372⟩,Z1129,(R u101 Z1889 101),(R u121 Z2943 121)⟩,⟨⟨(R u12 Z569 12),Z4035,(R u12 Z569 12),(R u12 Z569 12)⟩,Z1316,(R u57 Z2080 57),(R u120 Z3301 120)⟩,⟨⟨(R u12 Z790 12),Z4139,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1518,Z2395,Z3524⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3835,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1002,Z1658,Z2771⟩,⟨⟨(R u65 Z437 65),Z3974,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1170 85),(R u37 Z1915 37),(R u57 Z3111 57)⟩,⟨⟨(R Z640 u5 5),Z4056,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1372,(R Z2191 u59 59),Z3327⟩,⟨⟨(R Z824 u76 76),Z4159,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1548,Z2427,Z3579⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3882,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1038 u116 116),(R u106 (R u100 Z1753 100) 106),(R u120 Z2839 120)⟩,⟨⟨(R u106 Z495 106),Z3997,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u120 Z1218 120),(R u37 Z1972 37),(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u110 Z717 110),Z4076,(R u110 Z717 110),(R u110 Z717 110)⟩,Z1435,Z2276,Z3390⟩,⟨Z897,Z1566,(R u110 Z2477 110),Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,Z904,Z1574,Z2537⟩,⟨⟨Z262,Z3897,Z262,Z262⟩,(R u85 Z1060 85),Z1782,Z2850⟩,⟨⟨(R Z506 u76 76),Z4002,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u120 Z1223 120),(R u101 Z1996 101),(R u110 Z3200 110)⟩,⟨⟨Z743,Z4085,Z743,Z743⟩,(R Z1446 u76 76),(R u110 (R u101 Z2310 101) 110),Z3433⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,Z936,Z1597,Z2613⟩,⟨⟨Z331,Z3940,Z331,Z331⟩,(R u21 Z1086 21),(R u100 Z1857 100),(R u57 Z2923 57)⟩,⟨⟨Z554,Z4021,Z554,Z554⟩,(R u121 Z1274 121),(R u100 Z2048 100),(R Z3262 u123 123)⟩,⟨⟨Z779,Z4126,Z779,Z779⟩,Z1504,Z2382,Z3500⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3786,(R u1 Z101 1),(R u1 Z101 1)⟩,Z980,Z1640,Z2700⟩,⟨⟨Z400,Z3961,Z400,Z400⟩,(R u21 Z1140 21),(R u101 Z1895 101),(R (R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u12 Z587 12),Z4042,(R u12 Z587 12),(R u12 Z587 12)⟩,(R Z1338 u122 122),(R u121 Z2102 121),(R u120 Z3308 120)⟩,⟨⟨(R u12 Z795 12),Z4145,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1530,Z2413,Z3563⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3866,(R u12 Z146 12),(R u12 Z146 12)⟩,(R Z1014 u28 28),(R u37 (R u1 Z1678 1) 37),(R u120 Z2793 120)⟩,⟨⟨Z455,Z3981,Z455,Z455⟩,Z1190,(R u101 Z1937 101),(R u121 Z3132 121)⟩,⟨⟨Z654,Z4062,Z654,Z654⟩,(R Z1391 u123 123),Z2214,Z3337⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4167,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1553,Z2435,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,Z1582,(R Z2563 u58 58)⟩,⟨⟨Z287,Z3901,Z287,Z287⟩,(R u85 Z1065 85),(R Z1788 u36 36),(R u120 Z2893 120)⟩,⟨⟨(R u12 Z516 12),Z4007,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u120 Z1228 120),(R u101 Z2000 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z753,Z4089,Z753,Z753⟩,(R u21 Z1461 21),(R u110 (R u106 Z2356 106) 110),Z3439⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,Z945,Z1601,(R Z2620 u59 59)⟩,⟨⟨Z344,Z3944,Z344,Z344⟩,(R u85 Z1106 85),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u57 Z2927 57)⟩,⟨⟨Z558,Z4027,Z558,Z558⟩,Z1288,(R u120 Z2053 120),Z3294⟩,⟨⟨(R u12 Z783 12),Z4131,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1511,Z2387,Z3510⟩⟩,⟨⟨⟨Z113,Z3792,Z113,Z113⟩,Z985,Z1649,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z404,Z3965,Z404,Z404⟩,(R u21 Z1145 21),(R u101 (R Z1904 u69 69) 101),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R (R u12 Z591 12) u28 28),Z4047,(R (R u12 Z591 12) u28 28),(R (R u12 Z591 12) u28 28)⟩,Z1358,(R u110 (R u106 Z2150 106) 110),Z3317⟩,⟨⟨Z806,Z4149,Z806,Z806⟩,Z1538,Z2417,Z3569⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3875,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1020,(R u101 (R u65 Z1704 65) 101),Z2806⟩,⟨⟨(R u12 Z470 12),Z3985,(R u12 Z470 12),(R u12 Z470 12)⟩,(R Z1205 u56 56),Z1958,(R u121 Z3144 121)⟩,⟨⟨Z677,Z4066,Z677,Z677⟩,Z1422,(R (R Z2221 u108 108) u123 123),Z3351⟩,⟨(R u85 (R u65 Z862 65) 85),Z1558,(R (R Z2459 u46 46) u64 64),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3696,(R u65 Z32 65),(R u65 Z32 65)⟩,Z926,Z1586,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R Z295 u69 69),Z3908,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z1799 100),(R u120 Z2901 120)⟩,⟨⟨(R u12 Z520 12),Z4013,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u57 Z1242 57),Z2026,(R Z3237 u59 59)⟩,⟨⟨Z771,Z4097,Z771,Z771⟩,(R u85 Z1487 85),(R u110 (R u106 Z2366 106) 110),Z3452⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,Z957,Z1608,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z363,Z3951,Z363,Z363⟩,(R u85 Z1111 85),(R u37 Z1875 37),(R u121 Z2940 121)⟩,⟨⟨(R Z562 u76 76),Z4032,(R Z562 u76 76),(R Z562 u76 76)⟩,(R (R Z1312 u28 28) u58 58),(R u120 Z2057 120),(R u120 Z3298 120)⟩,⟨⟨Z787,Z4135,Z787,Z787⟩,Z1515,Z2391,Z3519⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3825,(R u65 Z118 65),(R u65 Z118 65)⟩,Z995,Z1655,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u1 Z411 1),Z3971,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1167 85),(R u37 Z1909 37),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z622,Z4051,Z622,Z622⟩,(R (R Z1366 u28 28) u59 59),Z2171,Z3322⟩,⟨⟨Z817,Z4156,Z817,Z817⟩,Z1542,Z2424,Z3575⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3879,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1032,(R u100 Z1750 100),(R Z2830 u56 56)⟩,⟨⟨(R Z484 u42 42),Z3990,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u120 Z1215 120),(R u37 Z1962 37),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z698,Z4072,Z698,Z698⟩,Z1429,(R u12 Z2233 12),Z3375⟩,⟨Z883,Z1562,(R u110 Z2464 110),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3721,(R u1 Z37 1),(R u1 Z37 1)⟩,Z931,Z1591,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z309,Z3913,Z309,Z309⟩,(R u21 Z1079 21),Z1811,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z531,Z4017,Z531,Z531⟩,Z1256,(R u100 Z2044 100),Z3245⟩,⟨⟨Z775,Z4101,Z775,Z775⟩,Z1496,(R u110 (R u106 Z2372 106) 110),Z3460⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3780,(R u1 Z90 1),(R u1 Z90 1)⟩,Z969,(R (R Z1629 u28 28) u64 64),Z2649⟩,⟨⟨Z374,Z3956,Z374,Z374⟩,(R u21 Z1130 21),(R u101 Z1890 101),(R u121 Z2944 121)⟩,⟨⟨(R u12 Z572 12),Z4036,(R u12 Z572 12),(R u12 Z572 12)⟩,Z1328,(R u57 Z2083 57),Z3303⟩,⟨⟨Z791,Z4140,Z791,Z791⟩,Z1519,Z2399,Z3525⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3840,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1008,Z1659,(R Z2777 u56 56)⟩,⟨⟨(R u65 Z440 65),Z3976,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1171 85),(R u101 Z1932 101),(R u57 Z3112 57)⟩,⟨⟨(R Z643 u5 5),Z4057,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1375,(R Z2193 u59 59),Z3328⟩,⟨⟨(R Z825 u76 76),Z4160,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1549,Z2428,Z3591⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3883,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1039 u116 116),(R u100 Z1754 100),(R u120 Z2840 120)⟩,⟨⟨Z502,Z3998,Z502,Z502⟩,Z1219,(R u101 Z1985 101),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z718,Z4077,Z718,Z718⟩,Z1438,(R u37 Z2291 37),Z3395⟩,⟨Z898,Z1570,(R Z2486 u108 108),Z3645⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
