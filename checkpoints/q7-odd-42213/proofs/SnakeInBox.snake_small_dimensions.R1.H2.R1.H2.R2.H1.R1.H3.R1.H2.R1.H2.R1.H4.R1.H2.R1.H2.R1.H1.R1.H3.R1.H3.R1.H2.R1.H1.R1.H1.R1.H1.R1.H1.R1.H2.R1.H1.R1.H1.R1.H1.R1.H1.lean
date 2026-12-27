import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2613238 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 8389107757) (lf 16980599003) (lf 141838207991812)) (node (lf 1677893637) (lf 7315497029) (lf 3457321) (lf 1677893637)) (node (lf 99517145063557) (lf 1761433) (lf 3457383) (lf 99517145063557)) (node (lf 11745419407) (lf 127008828350631) (lf 1966192) (lf 11745419407))) (node (node (lf 13221798021) (lf 1613893) (lf 1720444884832075870) (lf 13221798021)) (node (lf 30238247673863) (lf 16040845519) (lf 3408183) (lf 30238247673863)) (node (lf 96218610196615) (lf 53332555817045) (lf 3252619) (lf 96218610196615)) (node (lf 12282405043) (lf 16175177933) (lf 131955757547606) (lf 12282405043))) (node (node (lf 40134925950981) (lf 56629748359175) (lf 1974497) (lf 40134925950981)) (node (lf 13745439023113) (lf 5704933395) (lf 3244363) (lf 13745439023113)) (node (lf 792726454291169416) (lf 69825498701911) (lf 3539327) (lf 792726454291169416)) (node (lf 103366241058964) (lf 140203773452495) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 7674566190327676371080) (lf 12101532530700077006856) (lf 3326221) (lf 7674566190327676371080)) (node (lf 855771900466610318) (lf 14295802005) (lf 3391835) (lf 855771900466610318)) (node (lf 11879686309) (lf 1843423) (lf 109963242962996) (lf 11879686309)) (node (lf 1531963) (lf 1007699) (lf 1531963) (lf 1531963)))) (node (node (node (lf 9798992004) (lf 1564735) (lf 16846119099) (lf 9798992004)) (node (lf 46730922074117) (lf 13758931085) (lf 3195179) (lf 46730922074117)) (node (lf 11611185285) (lf 1843401) (lf 3178861) (lf 11611185285)) (node (lf 62125695688745) (lf 127008761233574) (lf 123158724870216) (lf 62125695688745))) (node (node (lf 10134560903) (lf 13758963909) (lf 17114816751) (lf 10134560903)) (node (lf 10268893331) (lf 62127843434569) (lf 3309887) (lf 10268893331)) (node (lf 127004935774343) (lf 68725987057749) (lf 3375485) (lf 127004935774343)) (node (lf 12282388627) (lf 15906480301) (lf 131956428636256) (lf 12282388627))) (node (node (lf 92919001325703) (lf 127007083520135) (lf 3195139) (lf 92919001325703)) (node (lf 1261025489527685128) (lf 14295916691) (lf 3375445) (lf 1261025489527685128)) (node (lf 96768366002312) (lf 12913288357382577635406) (lf 116558433779736) (lf 96768366002312)) (node (lf 1396149973036711974) (lf 1144046262788145326) (lf 1396149973036711974) (lf 1396149973036711974))) (node (node (lf 1812111379) (lf 13490495625) (lf 3473689) (lf 1812111379)) (node (lf 999903581619536014) (lf 1540282755446358086) (lf 3318163) (lf 999903581619536014)) (node (lf 15906218149) (lf 1892579) (lf 1490998) (lf 15906218149)) (node (lf 12685107355) (lf 679987) (lf 12685107355) (lf 12685107355)))) (node (node (node (lf 2483134469) (lf 1432213954964701230) (lf 1711436586065559612) (lf 2483134469)) (node (lf 99516071190675) (lf 5302181903) (lf 3326251) (lf 99516071190675)) (node (lf 56628003282983) (lf 6376104027) (lf 3408241) (lf 56628003282983)) (node (lf 132503030849705) (lf 57731273269289) (lf 139651399532616) (lf 132503030849705))) (node (node (lf 11208417415) (lf 13758931077) (lf 17114718399) (lf 11208417415)) (node (lf 100615582834823) (lf 62128917192777) (lf 3227975) (lf 100615582834823)) (node (lf 819750800968704134) (lf 8389402717) (lf 3506557) (lf 819750800968704134)) (node (lf 1387141674136125460) (lf 62129856897103) (lf 138553901154406) (lf 1387141674136125460))) (node (node (lf 7379382255801213173892) (lf 1646665) (lf 3293443) (lf 7379382255801213173892)) (node (lf 10268876937) (lf 981902380739747986) (lf 3490133) (lf 10268876937)) (node (lf 1532077) (lf 9371954918371161194702) (lf 131951596797976) (lf 1532077)) (node (lf 105015642841255) (lf 13577312605488510992432) (lf 105015642841255) (lf 105015642841255))) (node (node (lf 14161207443) (lf 1794253) (lf 3490077) (lf 14161207443)) (node (lf 53328528744465) (lf 14430134471) (lf 3473761) (lf 53328528744465)) (node (lf 7449485359) (lf 15168209060) (lf 131953610063926) (lf 7449485359)) (node (lf 16845889723) (lf 1859763) (lf 16845889723) (lf 16845889723)))) (node (node (node (lf 13221568645) (lf 12819292335) (lf 16980598973) (lf 13221568645)) (node (lf 954846693886673028) (lf 16040730831) (lf 3424565) (lf 954846693886673028)) (node (lf 56628540203047) (lf 16846151899) (lf 3539313) (lf 56628540203047)) (node (lf 1080961229026328720) (lf 68727060930637) (lf 138552693194836) (lf 1080961229026328720))) (node (node (lf 40133852209159) (lf 47834058006599) (lf 2089201) (lf 40133852209159)) (node (lf 12282159239) (lf 8855446076609906966728) (lf 3457353) (lf 12282159239)) (node (lf 22542605918217) (lf 1826911) (lf 3408255) (lf 22542605918217)) (node (lf 103366241173668) (lf 69826438291503) (lf 139654889193596) (lf 103366241173668))) (node (node (lf 9731956871) (lf 12101532530700077023300) (lf 3449251) (lf 9731956871)) (node (lf 4093911061) (lf 1531270608053633044) (lf 3424599) (lf 4093911061)) (node (lf 4094042157) (lf 12986944728738600452128) (lf 1376296) (lf 4094042157)) (node (lf 104465887019158) (lf 16175194289) (lf 104465887019158) (lf 104465887019158))) (node (node (lf 1677893651) (lf 5436448837) (lf 3211559) (lf 1677893651)) (node (lf 1315079681447600132) (lf 999917328870719638) (lf 3228003) (lf 1315079681447600132)) (node (lf 11879702695) (lf 13208364209916567371846) (lf 1736788) (lf 11879702695)) (node (lf 68723570860085) (lf 8523849851) (lf 68723570860085) (lf 68723570860085))))) (node (node (node (node (lf 1106053) (lf 139100906021045) (lf 16980598971) (lf 1106053)) (node (lf 3556974613) (lf 14027432133) (lf 3506473) (lf 3556974613)) (node (lf 12148088997) (lf 1843413) (lf 3506535) (lf 12148088997)) (node (lf 16040452263) (lf 131407143297191) (lf 2064508) (lf 16040452263))) (node (node (lf 1105927) (lf 46734412161093) (lf 1720444884832075838) (lf 1105927)) (node (lf 47832447000599) (lf 16040714383) (lf 3506487) (lf 47832447000599)) (node (lf 127005338443943) (lf 68725987057755) (lf 3449251) (lf 127005338443943)) (node (lf 12550840499) (lf 16175177901) (lf 138552827412566) (lf 12550840499))) (node (node (lf 40133852274697) (lf 12027736546106405347334) (lf 139654890127584) (lf 40133852274697)) (node (lf 10330320810210796666888) (lf 6107619411) (lf 3293515) (lf 10330320810210796666888)) (node (lf 96768366002340) (lf 69825498701903) (lf 1179664) (lf 96768366002340)) (node (lf 1499191) (lf 140203773452463) (lf 1499191) (lf 1499191))) (node (node (lf 7674638247921714299016) (lf 13490512069) (lf 3375385) (lf 7674638247921714299016)) (node (lf 999887088542466190) (lf 990909030104334484) (lf 3440987) (lf 999887088542466190)) (node (lf 12685025453) (lf 1843361) (lf 117659824472116) (lf 12685025453)) (node (lf 4228358203) (lf 1007667) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 872488965) (lf 69823216705591) (lf 1144052860663316666) (lf 872488965)) (node (lf 46732801155093) (lf 15906480269) (lf 3244331) (lf 46732801155093)) (node (lf 12148056197) (lf 1843353) (lf 3309933) (lf 12148056197)) (node (lf 62125695672361) (lf 130857387475110) (lf 126457259802696) (lf 62125695672361))) (node (node (lf 11208302727) (lf 14295834821) (lf 17114816735) (lf 11208302727)) (node (lf 100615582834835) (lf 62128917192783) (lf 3350935) (lf 100615582834835)) (node (lf 127005875364007) (lf 6510321749) (lf 3391869) (lf 127005875364007)) (node (lf 12550824083) (lf 1135039063399170220) (lf 138553498501216) (lf 12550824083))) (node (node (lf 92919001325701) (lf 127008023109831) (lf 3227907) (lf 92919001325701)) (node (lf 1261025489527668744) (lf 14698602707) (lf 3391829) (lf 1261025489527668744)) (node (lf 96768365985928) (lf 17114587355) (lf 117657945423896) (lf 96768365985928)) (node (lf 1396149973036711958) (lf 1144045712428351662) (lf 1396149973036711958) (lf 1396149973036711958))) (node (node (lf 10134659219) (lf 936859236700815496) (lf 3490073) (lf 10134659219)) (node (lf 999903581216882830) (lf 1540282755446358038) (lf 3375457) (lf 999903581216882830)) (node (lf 15906349229) (lf 15906414757) (lf 109963377180726) (lf 15906349229)) (node (lf 16845873339) (lf 1666398938913718322) (lf 16845873339) (lf 16845873339)))) (node (node (node (lf 2483200005) (lf 12819325111) (lf 14020088513050138345532) (lf 2483200005)) (node (lf 117110136283283) (lf 7449731087) (lf 3309873) (lf 117110136283283)) (node (lf 30239321546759) (lf 6376087635) (lf 3441009) (lf 30239321546759)) (node (lf 97318390276241) (lf 62129453998121) (lf 117661971955796) (lf 97318390276241))) (node (node (lf 13355901063) (lf 14295801989) (lf 140204578824383) (lf 13355901063)) (node (lf 12282159251) (lf 53331750363153) (lf 3375433) (lf 12282159251)) (node (lf 1035923583082487942) (lf 68725718556749) (lf 3539325) (lf 1035923583082487942)) (node (lf 1387137825643986964) (lf 62129856897071) (lf 139653412798566) (lf 1387137825643986964))) (node (node (lf 7379454317793297612932) (lf 44535120453701) (lf 3326211) (lf 7379454317793297612932)) (node (lf 1270064576834265106) (lf 1744981) (lf 3539285) (lf 1270064576834265106)) (node (lf 1532079) (lf 1843297) (lf 138548666662936) (lf 1532079)) (node (lf 100617327796375) (lf 13577312605488242360368) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 12013756563) (lf 1794255) (lf 3522845) (lf 12013756563)) (node (lf 10805780625) (lf 14430134423) (lf 3490145) (lf 10805780625)) (node (lf 4228243495) (lf 15839297700) (lf 138550679928886) (lf 4228243495)) (node (lf 12550824091) (lf 1728691) (lf 12550824091) (lf 12550824091)))) (node (node (node (lf 13221601413) (lf 140200551833775) (lf 139105067180221) (lf 13221601413)) (node (lf 1237015) (lf 14966972615) (lf 3506485) (lf 1237015)) (node (lf 10846928735012546469894) (lf 14967070875) (lf 3359091) (lf 10846928735012546469894)) (node (lf 3691421747) (lf 68727060930605) (lf 139652204838996) (lf 3691421747))) (node (node (lf 40134925950983) (lf 56630151028807) (lf 2089185) (lf 40134925950983)) (node (lf 14429905047) (lf 1728595) (lf 3539273) (lf 14429905047)) (node (lf 57727112241161) (lf 53332690034775) (lf 3441023) (lf 57727112241161)) (node (lf 103366241173652) (lf 140203907735783) (lf 103366241173652) (lf 103366241173652))) (node (node (lf 11745239183) (lf 12101424440460528091144) (lf 3514795) (lf 11745239183)) (node (lf 10478164998020239933460) (lf 1531274456545656852) (lf 3473751) (lf 10478164998020239933460)) (node (lf 7315267629) (lf 1585320401457348640) (lf 116559507521576) (lf 7315267629)) (node (lf 100617260679318) (lf 16175177905) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 29138736029715) (lf 6241787981) (lf 3309863) (lf 29138736029715)) (node (lf 99517413531813) (lf 1761493) (lf 3342691) (lf 99517413531813)) (node (lf 12819243183) (lf 13208364209916567371814) (lf 1753174) (lf 12819243183)) (node (lf 8389107771) (lf 8389615707) (lf 8389107771) (lf 8389107771))))) (node (node (node (node (lf 1204357) (lf 139100905971885) (lf 17114816731) (lf 1204357)) (node (lf 5704458261) (lf 15906513101) (lf 3522857) (lf 5704458261)) (node (lf 11342749829) (lf 1745097) (lf 3539303) (lf 11342749829)) (node (lf 16040583343) (lf 130857387704518) (lf 2080894) (lf 16040583343))) (node (node (lf 1543577607) (lf 46734143692805) (lf 1720444884831944766) (lf 1543577607)) (node (lf 47832446984211) (lf 1712209) (lf 3522871) (lf 47832446984211)) (node (lf 100616656707719) (lf 6510321755) (lf 3187075) (lf 100616656707719)) (node (lf 12148170899) (lf 16980484301) (lf 139652339056726) (lf 12148170899))) (node (node (lf 40134926016521) (lf 127007486189767) (lf 3162371) (lf 40134926016521)) (node (lf 1261025489527685140) (lf 5839151123) (lf 3342667) (lf 1261025489527685140)) (node (lf 792726454291169416) (lf 69825364451415) (lf 1245208) (lf 792726454291169416)) (node (lf 34638307680279) (lf 131407143362735) (lf 34638307680279) (lf 34638307680279))) (node (node (lf 7674638256168252850312) (lf 110514274869385) (lf 3408153) (lf 7674638256168252850312)) (node (lf 999903581619568790) (lf 1761367) (lf 3490139) (lf 999903581619568790)) (node (lf 15906250925) (lf 1859683) (lf 131953475846196) (lf 15906250925)) (node (lf 8254873627) (lf 811091) (lf 8254873627) (lf 8254873627)))) (node (node (node (lf 1409359877) (lf 69823216672815) (lf 2072701) (lf 1409359877)) (node (lf 5704687637) (lf 6376005711) (lf 3260715) (lf 5704687637)) (node (lf 810742502202318980) (lf 1646745) (lf 3285391) (lf 810742502202318980)) (node (lf 62125695639569) (lf 62129454243913) (lf 131954818023496) (lf 62125695639569))) (node (node (lf 13355786375) (lf 13490495621) (lf 17114816703) (lf 13355786375)) (node (lf 10268893319) (lf 53331750395977) (lf 3547567) (lf 10268893319)) (node (lf 127005338427527) (lf 68725987057741) (lf 3416479) (lf 127005338427527)) (node (lf 837769598330101906) (lf 1957999) (lf 139653010145376) (lf 837769598330101906))) (node (node (lf 110512261111941) (lf 127008023044231) (lf 3252619) (lf 110512261111941)) (node (lf 10268893333) (lf 14430134419) (lf 3424597) (lf 10268893333)) (node (lf 163831125229612) (lf 17114587351) (lf 123155503644696) (lf 163831125229612)) (node (lf 1396146124410372118) (lf 1974385) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 14161191059) (lf 181425459019852) (lf 3522841) (lf 14161191059)) (node (lf 1318945) (lf 1540278906820018198) (lf 3408225) (lf 1318945)) (node (lf 3288719399) (lf 15839543492) (lf 123157516910646) (lf 3288719399)) (node (lf 12819325107) (lf 2056403) (lf 12819325107) (lf 12819325107)))) (node (node (node (lf 4630814725) (lf 140200551866551) (lf 1711436585126035516) (lf 4630814725)) (node (lf 99516071190661) (lf 100949364644900102929432590) (lf 3375413) (lf 99516071190661)) (node (lf 56628540153895) (lf 8255135771) (lf 3457393) (lf 56628540153895)) (node (lf 132503030833321) (lf 1621353597059530792) (lf 123159530176596) (lf 132503030833321))) (node (node (lf 13356032135) (lf 954875284611965060) (lf 1148555359906676926) (lf 13356032135)) (node (lf 14429642899) (lf 62127843385361) (lf 3408201) (lf 14429642899)) (node (lf 1035927981531652230) (lf 8389369941) (lf 3359103) (lf 1035927981531652230)) (node (lf 11363464594523139899412) (lf 69826572574799) (lf 138554572243056) (lf 11363464594523139899412))) (node (node (lf 9887797121270329483268) (lf 40136939708425) (lf 3350935) (lf 9887797121270329483268)) (node (lf 119859250946194) (lf 1531274456545771588) (lf 3359063) (lf 119859250946194)) (node (lf 12483674284) (lf 53332689952801) (lf 139648178307096) (lf 12483674284)) (node (lf 105015642742935) (lf 13577312604388730732592) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 14161240211) (lf 14631420108) (lf 3178789) (lf 14161240211)) (node (lf 1351717) (lf 14967038151) (lf 3514795) (lf 1351717)) (node (lf 7449468967) (lf 1892455) (lf 139650191573046) (lf 7449468967)) (node (lf 16845856923) (lf 137454121795762) (lf 16845856923) (lf 16845856923)))) (node (node (node (lf 11074183301) (lf 17114325175) (lf 16980484285) (lf 11074183301)) (node (lf 30238247673875) (lf 16040714439) (lf 3522869) (lf 30238247673875)) (node (lf 10847144907794660253702) (lf 14698569883) (lf 3391859) (lf 10847144907794660253702)) (node (lf 3959873587) (lf 1639371844329504812) (lf 123159664394326) (lf 3959873587))) (node (node (lf 22541666164741) (lf 56630687899719) (lf 2072817) (lf 22541666164741)) (node (lf 118209782145159) (lf 5839167571) (lf 3162443) (lf 118209782145159)) (node (lf 10920940888539839889416) (lf 69825498701915) (lf 3473791) (lf 10920940888539839889416)) (node (lf 99517749035156) (lf 132507192058063) (lf 99517749035156) (lf 99517749035156))) (node (node (lf 927837190414786694) (lf 12101532526851584983048) (lf 3547567) (lf 927837190414786694)) (node (lf 10478164998020239884300) (lf 14295916741) (lf 3490135) (lf 10478164998020239884300)) (node (lf 3020201997) (lf 1585320401457250336) (lf 123156577386536) (lf 3020201997)) (node (lf 104465886920854) (lf 1085498367919390896) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 46730922074131) (lf 7315529805) (lf 3375401) (lf 46730922074131)) (node (lf 95119098552453) (lf 1843415) (lf 3359079) (lf 95119098552453)) (node (lf 16040468655) (lf 13208337187768711561254) (lf 1835104) (lf 16040468655)) (node (lf 68723570810925) (lf 8389615675) (lf 68723570810925) (lf 68723570810925))))) (node (node (node (node (lf 1204359) (lf 138551150198956) (lf 17114816699) (lf 1204359)) (node (lf 29138736029701) (lf 15906480325) (lf 3162411) (lf 29138736029701)) (node (lf 12148121765) (lf 1745049) (lf 3228009) (lf 12148121765)) (node (lf 16040452239) (lf 130857387704486) (lf 116561655005256) (lf 16040452239))) (node (node (lf 4765048839) (lf 1459208065542299652) (lf 1720444884026638398) (lf 4765048839)) (node (lf 47832446984199) (lf 53331750412361) (lf 3277119) (lf 47832446984199)) (node (lf 127005875314855) (lf 68725718605909) (lf 3219847) (lf 127005875314855)) (node (lf 12550856883) (lf 16980484269) (lf 126458870415456) (lf 12550856883))) (node (node (lf 40134926082057) (lf 127008023060679) (lf 3187075) (lf 40134926082057)) (node (lf 1261021641035644936) (lf 14698586323) (lf 3359055) (lf 1261021641035644936)) (node (lf 92919873962120) (lf 69825364418639) (lf 109961363914776) (lf 92919873962120)) (node (lf 34638307581975) (lf 1080995317645164718) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 7674638256168252833928) (lf 13490512009) (lf 3424537) (lf 7674638256168252833928)) (node (lf 999903581619568782) (lf 52232641372183) (lf 3211615) (lf 999903581619568782)) (node (lf 12684992677) (lf 23757373539) (lf 138550545711156) (lf 12684992677)) (node (lf 12819341499) (lf 811059) (lf 12819341499) (lf 12819341499)))) (node (node (node (lf 4630585349) (lf 1432179320012849198) (lf 1711436586065690716) (lf 4630585349)) (node (lf 46732801122309) (lf 6375989319) (lf 3309867) (lf 46732801122309)) (node (lf 1368103) (lf 1008923978503880856) (lf 3375473) (lf 1368103)) (node (lf 11216124826914795126800) (lf 62129454243881) (lf 138551887888456) (lf 11216124826914795126800))) (node (node (lf 11208351879) (lf 14295867589) (lf 17114718431) (lf 11208351879)) (node (lf 12282175639) (lf 62128917192781) (lf 3178821) (lf 12282175639)) (node (lf 127005875298439) (lf 6510321741) (lf 3441021) (lf 127005875298439)) (node (lf 1482805) (lf 69826572574823) (lf 131956831289446) (lf 1482805))) (node (node (lf 110512261243017) (lf 963883583378350214) (lf 3260675) (lf 110512261243017)) (node (lf 10805780629) (lf 14698569875) (lf 3473749) (lf 10805780629)) (node (lf 1433773) (lf 17114587343) (lf 126454038577176) (lf 1433773)) (node (lf 11437260579116744491030) (lf 13577312605488510992464) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 12013723795) (lf 1695949) (lf 3277083) (lf 12013723795)) (node (lf 6509830169) (lf 1540282755446259734) (lf 3440993) (lf 6509830169)) (node (lf 4228259887) (lf 15839543460) (lf 126456051843126) (lf 4228259887)) (node (lf 12819325083) (lf 2056371) (lf 12819325083) (lf 12819325083)))) (node (node (node (lf 10000343173) (lf 17114325179) (lf 16980599021) (lf 10000343173)) (node (lf 117110136283269) (lf 14027448519) (lf 3391797) (lf 117110136283269)) (node (lf 56627600613383) (lf 104576584825608357357961242) (lf 3482023) (lf 56627600613383)) (node (lf 132503030800529) (lf 1941613) (lf 131955623329876) (lf 132503030800529))) (node (node (lf 1122313) (lf 1630279) (lf 2089213) (lf 1122313)) (node (lf 118209782145171) (lf 62128917192721) (lf 3424585) (lf 118209782145171)) (node (lf 1384489) (lf 1135030266232520908) (lf 3383707) (lf 1384489)) (node (lf 103915996995749) (lf 69826438291535) (lf 139654083887216) (lf 103915996995749))) (node (node (lf 112161729912964) (lf 57729259970569) (lf 3416479) (lf 112161729912964)) (node (lf 4093861909) (lf 1531274456545771540) (lf 3408215) (lf 4093861909)) (node (lf 3288703013) (lf 1585320401457348688) (lf 98967321215016) (lf 3288703013)) (node (lf 104465887019174) (lf 16175194349) (lf 104465887019174) (lf 104465887019174))) (node (node (lf 1220629) (lf 1679437) (lf 3309861) (lf 1220629)) (node (lf 1315075283132653572) (lf 14430036119) (lf 3539297) (lf 1315075283132653572)) (node (lf 7449600047) (lf 61029808136231) (lf 1638472) (lf 7449600047)) (node (lf 1548349) (lf 2056315) (lf 1548349) (lf 1548349)))) (node (node (node (lf 13221666949) (lf 1144019321196298414) (lf 2089087) (lf 13221666949)) (node (lf 47830433718291) (lf 13893165199) (lf 3359031) (lf 47830433718291)) (node (lf 100617059377319) (lf 16846119067) (lf 3506547) (lf 100617059377319)) (node (lf 3691405331) (lf 1639378441399271468) (lf 126458199326806) (lf 3691405331))) (node (node (lf 40133852209157) (lf 47833655336967) (lf 2072801) (lf 40133852209157)) (node (lf 1253401) (lf 6107603027) (lf 3195211) (lf 1253401)) (node (lf 10920940892388331929608) (lf 53332690001999) (lf 3506559) (lf 10920940892388331929608)) (node (lf 846776247694688404) (lf 132507192058031) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 97317584773263) (lf 12101532530700077023240) (lf 3383707) (lf 97317584773263)) (node (lf 10805764239) (lf 117112149942421) (lf 3539287) (lf 10805764239)) (node (lf 7315365933) (lf 1585320401323032608) (lf 1474612) (lf 7315365933)) (node (lf 855784546461073558) (lf 1007715) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 46732801122323) (lf 6241755205) (lf 3424553) (lf 46732801122323)) (node (lf 11611218085) (lf 1761481) (lf 3424615) (lf 11611218085)) (node (lf 12819226791) (lf 13208364209916567142438) (lf 1884262) (lf 12819226791)) (node (lf 8389107765) (lf 8523833403) (lf 8389107765) (lf 8389107765))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ba2ddc23d05d1 0x762233c4670a46 0xfe421245bd8342 0x170615e82ea8b7f) (w 0x170e20783e105a9 0x118c22f84d505dd 0x22c0d845c58192 0x14dc26a45c78336)) (q (w 0x172e29b849e8b93 0x13b42e6c52d0a55 0x17461f883868b9f 0x108a2e9c0a30189) (w 0x172423145d5875e 0xbaa2ecc2eb0baf 0xaf416b45db87d2 0x24404a80088bbb))) (q (q (w 0x178629b85348bbf 0xf3c20785cd0a21 0x178e04181b08a23 0x160c2f2c43f0af9) (w 0x17a618285788bcf 0x14dc26445eb8aee 0x10dc2c145ed89aa 0x12fa2f8c5850bdf)) (q (w 0x14dc27544bf8a4e 0xd7429ac5350be7 0x117c28d83ea8beb 0x17de29184988a37) (w 0x17e6280851709b5 0x7622fdc21d03b9 0x14b426545fd843a 0x1352300c4ed0bff)))) (q (q (q (w 0x180e17485f38be6 0x34a279c4f509e5 0x15a2069c31503ca 0x13320f2c5850bfa) (w 0xf8421043158a46 0x13b2303c2e90c0b 0x3ec0aa46098a5a 0x18360cd81b28c17)) (q (w 0xd72238c45b08e1 0x13a4261460f89d6 0x18460a6826d091e 0x181a309c0930011) (w 0x1242148c2910526 0x772149c14d08aa 0x5840aa4491824a 0x181e296849682c3))) (q (q (w 0x134430ac4f50935 0x186616c81b30c2f 0x55230dc60106bd 0x186c16d461d842a) (w 0x188627a84d08c3f 0x532311c53709f9 0xcc406e448f891e 0x17de2fb852e8c4b)) (q (w 0xcc40ff84110362 0x25c30946278106 0x18a619884108c27 0x54c18c842b0815) (w 0xa0c142836c8633 0xa1c1d5442b8572 0xa6c18d83508c57 0xfd218dc0e901c2))))) (q (q (q (q (w 0xfa40d843518812 0x136629184d88813 0x12da316c2e90a76 0x18c6277862f8a46) (w 0x1484225463384be 0xe5c110836c8c6b 0xdc40b483aa8c6f 0x5a40a5463986da)) (q (w 0x70231dc3ab02ca 0xdbc1b8841d05c2 0x8140aa463d8206 0x144c291847e8c7f) (w 0x18fe101863e88ff 0x18d426046418376 0x102a31ac26d0002 0x6a41fa81d903e2))) (q (q (w 0xfd421681d88c87 0x14ac20846458352 0x173c208464788ae 0x6f2325c35f0c93) (w 0x127c0e6460b8c16 0x8cc31c449f88be 0x193e0d081bc8c9b 0xdb2328c34105d1)) (q (w 0x18dc2074653872e 0x1324294863785aa 0xfe417484d508be 0x14b425a46558682) (w 0x196612c86578996 0x55232dc16506dd 0xe941b7465d8346 0x6ac20183f48cbf)))) (q (q (q (w 0x38c0f7821e8cc3 0x115422941ef81d2 0x5941ed862a843f 0x40c1b7814b06e2) (w 0xfd4203844287b7 0x41400482f10356 0xea4143815506e2 0x114e01a83530c76)) (q (w 0x6ec109816702a9 0x11560d085bd037a 0x1372315c1a707e9 0x1996251866389ea) (w 0x12f422384af044d 0x69c0aa422784da 0x12f607a8370895f 0xb5a200c40107e9))) (q (q (w 0x103a333c32b011a 0x8841b846538ca6 0xd7c30484968cd3 0x173c1af46098362) (w 0x180e301835a8b9f 0x103a335c60106b5 0xb5c26684590a5e 0x19603285428cdb)) (q (w 0xd6a337c2b106bd 0x17cc1ad46498c92 0x19ce20381548ce3 0xd7404d80ed0635) (w 0x116426a84ef05de 0x97c25984b708be 0x8dc15880470726 0x19940e644ef86a6)))))) (q (q (q (q (q (w 0x28c0cd82ef0ceb 0x13be1a084ee8cef 0x119233bc3410ced 0x117423646798b9a) (w 0xd7a33dc0cb08db 0xc54297467d854a 0x88420782db0cff 0x1a061b78371072e)) (q (w 0x1a0e20883e105ad 0x116422d852f09a2 0x2342c4990936 0xb5a225c44d0896) (w 0x14bc1f48459099a 0x113634284110362 0x1a1e16d865704b5 0xaf416b85ed0ca1))) (q (q (w 0x6cc1f482d68d13 0xd7a345c4970996 0xb2c1a8468d81e2 0xe840aa827506a3) (w 0xa04207468f8746 0x1a4625781d88503 0x74434746938256 0x1a3e1d1812b0d26)) (q (w 0x2411a82710c85 0x190e1b6836f0042 0xfd234ac1a10371 0x55434981a703e2) (w 0x117424246978256 0x129622e84a4890b 0x1a661af863104b5 0x55234dc1a50011)))) (q (q (q (w 0xe4c12e469d8246 0x15842ab8565008e 0x1a0422b808b096a 0x1a5c20781690a56) (w 0xbdc32183970d1e 0xe0401a82370576 0x91c1fc841f081a 0xaee09382d30496)) (q (w 0x155e17b82f10c85 0x1164297840f072e 0xd415d82d5099a 0xfe420f840d0702) (w 0x97a15dc2d3048e 0x11c2b0c2b10726 0xbdc17886968acb 0x8841b6837102d2))) (q (q (w 0xaee19483810576 0x157c306c08b0c19 0x14bc22c84990ad2 0xdc41cb80f5081e) (w 0x126619483f906da 0x183422ec45d0939 0x1a0416d80f509a6 0xca41fc855f0116)) (q (w 0xaec2b484990442 0x1a5215dc5450702 0xa1c11a4499820e 0xdc4321c019093b) (w 0x1a3e08183db06de 0x102c0a985570261 0xb340d2827107ea 0xdbc0108009046a))))) (q (q (q (q (w 0x18a2abc03506da 0x4c42a1818102f2 0x1dc00c801b0c9e 0xb6c11a82a50566) (w 0x8841b5828704b6 0x4dc1698035046e 0x14ac22b84b5008e 0x103c2978459099a)) (q (w 0xa961fc8329072e 0x102c18f80b501d5 0x54c0c0817f0632 0x2d620f840d0262) (w 0xfd405a80b70d2d 0x42c00482cd034a 0x156205ac371020e 0x1a3c05a8577054a))) (q (q (w 0xb4c2a28381006a 0x2d615d840d048e 0x2d41b781030aad 0xb4c1c0841f0576) (w 0x1a6205ac40d048e 0x150c02382b101e2 0x18c2bb85590b02 0x10e40aa818102f2)) (q (w 0xa241fa8557080e 0x14c16681a50506 0x40c0838009046a 0xdb41b782210042) (w 0x1a32078c035046e 0x15dc2c085430562 0xa140c0817900c6 0x101c1d581550516)))) (q (q (q (w 0x115c27685850872 0xfd41fb840f0a56 0x2402982cd034a 0x103401a81070216) (w 0x10e42c24053872e 0x4c40a783ab0517 0xa1c11a801f0c9e 0x3c4347805306e2)) (q (w 0x1a2a029c40d006a 0x3d433440f18116 0x22c26580f105b6 0x12d42b0858081e3) (w 0x11c2af80f108ae 0x1a140d840f18652 0x15da15dc3e3054b 0x161421c855901e2))) (q (q (w 0x1a1c01b845281e3 0x8dc1b783710442 0x101c0d583f48633 0x3fc0048155059a) (w 0x16041588319020a 0xa2c01a83530886 0xca4206808b0aee 0x48c11b80f10abe)) (q (w 0x8dc05a805301e2 0x91c16985450702 0x122c0a640538652 0x6ae1f381c8816b) (w 0x7261f183e90cd9 0x1a6a18cc4c104d9 0xc7e0e081bb0202 0xdae1f781eb0c15))))))) (q (q (q (q (q (q (w 0x1452229c3e10821 0x12d6278848b8a2e 0x4c41f7817f0869 0x10dc21c85b48983) (w 0x155e1d4836e8a2b 0x1982305c0190c75 0x3fc0048155059a 0x121409e4661820a)) (q (w 0x11c1c985610976 0x12162bb85590b02 0x1212336c01d0375 0x10f407a810f046e) (w 0x1a5a345c545048e 0xd4330468d820e 0x198634581230702 0x1602345c08b0365))) (q (q (w 0x10641fa468f887a 0x7c1b844198372 0x19a412d4697863e 0x1a5a12dc5770562) (w 0x2401a8155040a 0xd420c81a50346 0x106628b84b8840b 0x32c12d84b988d2)) (q (w 0x3ac02f80e484b7 0x100c1fa81f303da 0x52c2a1819302aa 0x22c12d80370086) (w 0x6b2021c5770abe 0x3bc021405f80e6 0x8dc1c08123040a 0x91c17a82f705e2)))) (q (q (q (w 0x10e2a2868f0cc2 0x11c077808504b5 0x91c1c082370ab2 0x10e02186610a8a) (w 0x1ce065846706bd 0x15da102c3a706dd 0x10e34782470086 0x212dc5ff08c9)) (q (w 0x160a178c447088a 0x312021c0530086 0x117c23180ef010a 0x15cc05182ed09aa) (w 0x1a32029c2bd046e 0x74004806d00d6 0x6841c086950376 0x1c41fa4445806a))) (q (q (w 0x5540f381eb0b7a 0xdc408581070012 0x6841878263088a 0xe0401a83530256) (w 0x1514029804305a6 0x1252029c0430b46 0x145c24044458b92 0x174c2eb82ec888f)) (q (w 0x1a22240c2bd0146 0x22c2f886618656 0x151411b80530ace 0xd6a029c0430b46) (w 0x19d4176456781de 0x1a36051819b0cd3 0x1912347c2bd0ad2 0x74004806d00d6))))) (q (q (q (q (w 0x1a5e0d086950376 0x132e265852b0c6d 0x18de16b825b0189 0x1a6607780850136) (w 0x79234dc25b05ad 0x70c2af81a10d32 0xf8c32946998652 0x128c16a81cd0442)) (q (w 0x117c22d84c90a52 0x28c17684d509ba 0x43c34c82bd0ad2 0x8dc19482bd0702) (w 0x194c04286888ca7 0x3c2329c329046e 0x8dc1cb836d04c6 0x98e09381af0702))) (q (q (w 0x9d40d482cf07e9 0x8b412282290012 0xd411b80f106e2 0xfdc07a81270702) (w 0x98c0e4840f0d16 0x116422d852f0936 0x1a2416b84cd09a2 0x194c0d7808b0d1e)) (q (w 0xca40878237057a 0x151402180530af6 0x13ac195856680a7 0xd0432884d508be) (w 0x8dc2bd85f1057a 0x14c2a28043081a 0xd0433886508087 0x3c615e865080a7)))) (q (q (q (w 0x15e20e4c03f0195 0x105c31542298086 0x8141b782dd02aa 0x10f424280f5097a) (w 0xe040878237060a 0x4ac09385450452 0x157c33b857a84c7 0x98c17d82cf8ad2)) (q (w 0x8a42a2810f046e 0xc7a131c40d0be2 0x17c220bc1230c7e 0xbec1274459881a) (w 0x5fc277858088b7 0x4c40d0864088bf 0x133422f85ea899b 0x116c14f824b0af6))) (q (q (w 0x10f421b8043060a 0x98c22c80350c26 0x116e09b85450452 0x184c22d84170ab1) (w 0x98e01a822904c6 0x69417180190011 0x58c0de814b07e6 0x3ee309831f01f6)) (q (w 0xfd408082c90011 0x3ec32e8613037a 0x93c1378273066e 0xc7c1b582fb060a) (w 0xd430983810246 0x406085800881f7 0xd6a091c3f50592 0x8cc1b8436b89d6)))))) (q (q (q (q (q (w 0x69422fc00908b7 0x48a277c613037a 0xd41c084ef036e 0x102c21c8484836f) (w 0x8dc27780f5036e 0x3ec2a28381021e 0x9cc0a9835304c6 0xbec01a8305049e)) (q (w 0x13be0108008836f 0x7041f981a505c6 0x6dc01a86130376 0x9bc1a98263066e) (w 0xc1417d824f04e6 0x7ac09141b7806a 0x193c0dd816702aa 0x3ec0db81310342))) (q (q (w 0xe0401a83530c26 0x3ee021857904c6 0x48e077833106d5 0x8a20dbc21d0869) (w 0x43c11b82cf05f6 0x1042167c0fb0a8a 0x14ac171c1b107c6 0x6c219bc457092e)) (q (w 0x189a1b5c46b0c2a 0x43c11b868d07c2 0x98c2c1819b0a8a 0xcc40ff860888af) (w 0x15dc15880ef0106 0x160422b857b048e 0x15142c285830872 0x15a40cd82cf04c6)))) (q (q (q (w 0xbbc2f9835c859f 0x125e25c80c888af 0x14a295c0470aca 0xfe4198862707d2) (w 0x15ec2c28545046e 0x1512029c54501de 0x14ac2f5460981de 0x1914004452b8136)) (q (w 0x9bc25e864d05ba 0x8dc182824f090a 0x1604304852b0872 0x43c11b80530872) (w 0x10c2a28381006a 0x49c2ac822904c6 0x160c11482fb059e 0x6a41fa404384c6))) (q (q (w 0x10c2af40538592 0x85c21a404381f6 0x85e33d84f681f7 0x8a6298849b05c5) (w 0x192131c3070085 0xd7401b804501da 0x14dc25984eb0ac2 0x3c41a082b109aa)) (q (w 0x15642bd85770b02 0x13340bc85790be2 0xa5c11b843d082e 0xc34180824f053e) (w 0x160c02180350bbe 0x1982032c2630abe 0xc040214263811a 0x15ec1318578852f))))) (q (q (q (q (w 0x1940218237060e 0x199a032c5f1052e 0x98e15e832b0c36 0x17c06a807507e9) (w 0x7fc04682a481ab 0x7fc046844c854b 0x1941fc80650652 0xb3e18385788593)) (q (w 0xb2616482dd8086 0x7d60fa81f307e9 0x8a2171c5f306ad 0x199c04684d109ea) (w 0x169415e832903fe 0xb2418383010b36 0x139a114c0650086 0xb261a4826d097e))) (q (q (w 0x101c09882150869 0x101c07d421582a6 0xd26025800881f7 0x10a02ec18100b9) (w 0xac42bb8181861a 0xbb2203c58104c6 0x26c265852d09ae 0xaf421a80e907ee)) (q (w 0x73c33282ec882f 0x26c06a80e2890b 0x8742b4819b090a 0xa7c20b8209085a) (w 0x3b40c0824f04e6 0x8dc08780fb080e 0xca40d78383006a 0xe04032857b057a)))) (q (q (q (w 0x93a06ac2290872 0xd406a829b0302 0x157c021830105ba 0xaf432a858481ab) (w 0xe042bd8329046e 0x81a071c065052e 0x193c34b821502ce 0xe0c1c08035024e)) (q (w 0x85608581bc8303 0x3ee07d840d040d 0x6f40a581a50691 0x53c0b381630262) (w 0x6ea07dc5df01f6 0x60407d831f0982 0x194206838301c6 0xc34127829b0bbe))) (q (q (w 0xd414b804301aa 0x10e02183070af2 0x1960a78153040d 0x15f206ac47f027d) (w 0x10c2c280e38876 0x59e19a82a481f7 0x17740c0c67f0821 0x8a60ff808d066a)) (q (w 0x9161258245061d 0xa5e17683e506f1 0xcd40c0c18105ad 0xebc21042a587f2) (w 0xc7e19a82d685bb 0x9821c0c3690711 0x19b434a44078cae 0x17b416b44178342)))))))) (q (q (q (q (q (q (q (w 0x1a6c061442d8b82 0xdfc2fc82ec8187 0x130604d81e4897f 0x76a265c0850549) (w 0xf22266c033006a 0xee430844d1853a 0xda41c343b9876e 0x139e291851289ab)) (q (w 0x82c10683450c21 0x1084146827d0736 0x14ec1e983d10846 0x13fc29b85230a1e) (w 0xfe408a837f09fa 0x17b4176427d875e 0xd1615e823d0bba 0xf9c27a850306f9))) (q (q (w 0xcd420843d189ba 0xbb41e8848489bb 0x121628b850087a3 0xf5425bc4e7096d) (w 0x11602282b504c2 0xad608782370711 0x582273c12b03ad 0xb41c4416182f6)) (q (w 0x14061f881b889fb 0x2281c3f10379 0x8f41e8421f843e 0x144e11e837e87a3) (w 0x75a10dc21b0c39 0x5fc0ed45178306 0x772295c1a10b7a 0x11522b0c10f0412)))) (q (q (q (w 0x8f425f44558a56 0x21415e82a48bbf 0x1c00180988bdb 0x185601881d68c27) (w 0xc7a27fc52309fd 0xaf42164523811a 0x186e0c68580885b 0x17230ec0af0bf9)) (q (w 0x7cc02f405d805e 0x7ce05184c080bf 0x112148c3470521 0xe3c13e4045831a) (w 0x9f62288000831b 0x2224c4490001 0x121c0a64001889e 0x1146244814c889f))) (q (q (w 0x9b20a6c48d0299 0x131413644878986 0xa56263829484db 0xc5a244c4e1062d) (w 0x138c18b448d89ca 0x130627c8366862f 0xfaa1b3c4fb06cd 0x147c1f544c38a3a)) (q (w 0xa5629b829487d7 0x130a244c52d0911 0x13d423544c38a5a 0x123627a848c88d7) (w 0x113a239c4ad08e5 0x149c224444f8a4a 0x114629384508893 0x141a256c5210961))))) (q (q (q (q (w 0x148426044b18a42 0x628680008983 0x9f20a6c50d0299 0x13a4243427d89d2) (w 0x11862558460890f 0x112255c69303b9 0x2ac00440458726 0x49c1c444c58162)) (q (w 0x68c1d18206898f 0x140c0e081bd06de 0x86c0ec44e18206 0x1396093838689c7) (w 0x13a616082bf0c69 0x187a27ac2b104c1 0xb6a27cc32b010a 0x21412dc0cb04b6))) (q (q (w 0xaec22644fb8656 0x113604e844a8577 0x141e15582af04d9 0xe7a286c0810195) (w 0xd6a1cfc4870a16 0x15a192c325067a 0x4541be40578512 0x142e03c827c8513)) (q (w 0x1132089c1130399 0x11c064444d8142 0x8440a684a68a3b 0xff4208414d83c6) (w 0x108a0fdc1fb0423 0x6ea253c16f02e2 0x60c31f451f8342 0x14961a685848a43)))) (q (q (q (w 0x97a293c2a70631 0x4c09e452d808e 0x14de1ff84228027 0xe1a320c4670191) (w 0x982322c3bf0256 0x18cc1af46318c62 0x45e08b837c8c67 0x123a326c1150279)) (q (w 0x1294282448f841a 0xd0c19e84868a0b 0xd0c19e83188ca3 0x32c233835c8ca7) (w 0x18c6318835688cf 0xe241c281830261 0xd6c30082d68cab 0xd6c29a84208cbb))) (q (q (w 0x19861fc84208a6b 0xc7a273c21909cd 0x3ec1c34665810a 0xb4207dc41f070a) (w 0x26c0ee466d80e2 0xebc1fc85108ce3 0x13f601584fc8a23 0x19de1ad85f305d5)) (q (w 0xde202ac46100a9 0x109a230c3b10476 0x12d41af4427875e 0x140c1b844b587a6) (w 0x173e2e784148cf7 0x19fe1d1810706dd 0x10e1c28043070d 0xe5c346c36906d9)))))) (q (q (q (q (q (w 0x145a349c2210d1f 0x25c10a4517830a 0x1a6609783808d2f 0x18560d086150b79) (w 0xa5234dc3690085 0x17241da82390522 0x17e41bc42918bc2 0x1a7e2fc837c852b)) (q (w 0xa5a33ec67d04d5 0x19da14bc5c90c46 0x1a86191833b0586 0xc46188831305ad) (w 0xfd2189c0a305d9 0x66c0d846a386d2 0x13ee07784fa8d4b 0xd7a353c5ff05a9))) (q (q (w 0xcac16d46a981de 0xeb434d46ab810a 0x185e30b81b08d5b 0x1aaa357c1030381) (w 0xeb41bc46b18c02 0x1ad61d4810c8d67 0xdc21c5c3ad0715 0x5ac1d546b786d2)) (q (w 0x107400f81c08d73 0xdc41b7865f046a 0x51a32fc10305f6 0x49c0ed46bb824e) (w 0x40c04881bc8d7b 0x1b06081864e8d7f 0x174a170c2e106e1 0x176c0e646c38116)))) (q (q (q (w 0x40c0d181b88d8b 0x82c10686108373 0x1b26010810c8d8f 0xde41be81750235) (w 0x1b2e1b484c68237 0xbfc2f582bd0af5 0xe3423046cd84a2 0x28c2ed81ca88c3)) (q (w 0x5022edc5c90b96 0x18a200ec01d002e 0x1042314c3f903fe 0xa8c1e346cf83fa) (w 0x58c00e43c7830e 0x1b461588632803b 0x1352369c23d06f9 0x181417544d58256))) (q (q (w 0x19d633a82ea8c0b 0xfb621a83ed05f1 0x108236ac0770d01 0xd7a36bc3f90682) (w 0xca42ee46d98662 0xdc4143863a8bbb 0xa7412746db86de 0x3ea36fc3870dbb)) (q (w 0xca415d43bb8776 0x1b8601082348577 0xa4227cc0ef09f1 0x69435f4291868e) (w 0xa461548290868f 0x15a2040c0810a15 0xee426042a98176 0x57c0bb81e3016a))))) (q (q (q (q (w 0x14fc20785bf0842 0x198c2e684c30912 0x29403485c109ae 0x123a034c2bd033e) (w 0x103c2df815f03c6 0x135c33185cd0a7e 0x103c0af80b4833f 0x78c106851b0a52)) (q (w 0x35c24643b9838a 0xee4212853f04da 0xba411c823d06ce 0x112c13e821f033e) (w 0x35c18b426d814e 0x14241ce83b5090e 0x57c0f1820d089e 0x14fc20785bf0842))) (q (q (w 0x198c26c819f0b9a 0x1a413685c109ae 0x1a61118225057a 0x71410f83670a35) (w 0x16fc11f823d014a 0x17242f082e905d6 0x104403482d681af 0x89406b85290992)) (q (w 0xa4c1b34069857a 0x8340af83eb01af 0x104411e81c503c6 0xba417585bf081e) (w 0x18842e485e10a62 0xaf403482d50992 0x67e20382d480d3 0x7162e585c90d89)))) (q (q (q (w 0x8f4162809f05d9 0x3142eb85c0843f 0x9b604a84c4847f 0x6061f183e90301) (w 0xde20d5c1ab06f5 0x4940a34293847a 0x8f417643178092 0xccc14082d486cf)) (q (w 0x3e2140c5cd0bfe 0x140c22d40f982ae 0xee621483f4876b 0xca41ab85f30b81) (w 0x5b40ba83d288b7 0xf4c0ad839e82eb 0x9ec1ad439f879e 0x11ec08e427b86ba))) (q (q (w 0x17440ed435b84fa 0x12361b484e48913 0xf4a1e5c3cb07b9 0xc8432e43dd8562) (w 0x28c11f448f8676 0x8a41f181668983 0x139608483728987 0x142e094824d0711)) (q (w 0x175e19f833b0631 0x774271811f095d 0x138e04a8214895f 0x72a2f9c2230c69) (w 0xdba31ac19b0146 0xb412746bf8dc2 0xc642568242805b 0xfe41a080688487))))))) (q (q (q (q (q (q (w 0x12b61fc85d480d3 0xb6a2eac08b018d 0x31a362c3730442 0xe6c30846e188da) (w 0x96611e82588dc7 0xbba372c0a30389 0x1b241b646e78146 0xc2412746c986de)) (q (w 0x112c32946e985fa 0x82610486708dd7 0x11ea338c3b30c21 0xd5a08dc11b04fa) (w 0xb72376c2b10682 0x13fc149462d8c5a 0xb74316853b07ca 0x1b9a149c23d075e))) (q (q (w 0xedc210462d8682 0x113c28443b78686 0xf4c0ad83ce889f 0x1426198856682b7) (w 0x1b4a2b3c0770d81 0x9941b946d3821e 0x1b9e1ef837a84cb 0x112a377c3af05ba)) (q (w 0x6411a46f1814e 0x57e0af83d48de7 0x3e609e80f9027d 0xa3c0078255044d) (w 0x170418882ed018e 0xaf416b82d904fe 0x1bbc2b0842684ab 0x109e097838887ab)))) (q (q (q (w 0x1092009c00d0025 0x2d20f1c3ff03c6 0xc620c5c18b0312 0x103a193c333064e) (w 0xe9c08643ff87c6 0xff40ce851a8ac3 0x146e05c81dc833b 0xdba377c0910011)) (q (w 0x12ba37ac0ff0746 0x40c33d44af843a 0x1bde1e380e88cf7 0x1ada37cc1030d29) (w 0x2c424846fb8206 0x6440ca81548163 0x86410981548323 0x18ec142826a8923))) (q (q (w 0xa160d486bc84d7 0x131a37ec3b307a5 0x47237fc6bd07e2 0x49428d411d82e6) (w 0x1c060c881488a37 0x17ca381c0a506cd 0x2e400445f3844a 0x4a40a347058166)) (q (w 0x1b2c268848c8253 0x99c0d387008e0f 0x1c0609386ff0d7a 0x1fc047844b064d) (w 0xe2203fc2d905aa 0x13441c3408f8dbe 0x17e62fc8366864f 0x17440ee818509a1))))) (q (q (q (q (w 0x1b7e09386ff0d7a 0x12422b3c5670abd 0xc3a00ec1d5003a 0x3bc33e470984d2) (w 0xc24176857d046e 0x17fc2bb85c909da 0xcd418f83450992 0x49c31f857f0b06)) (q (w 0x7c00e81d7023e 0x151404c8417002e 0xb4c360826d00d6 0x7604d81a1057a) (w 0x14c420883f903c9 0x160c19a831f0c42 0x1be415e81f70c7e 0x740d0852b0386))) (q (q (w 0xb40a4401d8ace 0x5540ca8701005b 0x131c0c284d1053a 0x69c1f881dd0ba2) (w 0xd94340409983b6 0x159e1be826d87be 0x104200ec01d0abd 0x19dc26b85cd01b2)) (q (w 0xd04194842d0b82 0xe1a06cc3f9057a 0x1a7c189467d877e 0x1b0633182548d3f) (w 0x128425185ff08d6 0x1c2e20e836e8e03 0x6e4280820502a9 0x51c0a581790c7e)))) (q (q (q (w 0x1a619480688373 0x1c3602580490011 0xdbc0d1816b040d 0x40c3578503037a) (w 0x43c11e85668d5f 0x188c09481470ade 0xc7c00484c90092 0xcd43578077012a)) (q (w 0xaf42b58103068e 0x15ae24e836e8acf 0x1c3e2be80690aed 0xf6c11e836506f9) (w 0x51c31185a7021e 0xc7c02484c90252 0xc7e15e85890012 0x4a40a386d30b65))) (q (q (w 0x182369c0090092 0xdcc11a80570506 0x58c20a8199072e 0x24090802f03ee) (w 0xf6c0a581470a02 0x24421c80d1019e 0x1b4c2c84057812a 0x188c298826d00ae)) (q (w 0xca416b84c90c42 0x254185870f063e 0xb4c35780770122 0x40c00e8567057a) (w 0xdf41b283da80af 0xcac16b84c90c46 0x16c411e830b0b56 0x1dc04a80090252)))))) (q (q (q (q (q (w 0x1c340a3810f0d5e 0x15c2c78103068e 0x1bb202bc30d057a 0x140c38540618c02) (w 0x40c0dc40958382 0x15c1a3870d019f 0x34637084de80af 0x1bec1ed864306dd)) (q (w 0xeaa090c10306d2 0xdbc0b582870882 0x40c28181c106e2 0xdbc00f849c8253) (w 0xa942d9419986e2 0x6e603b82bd0b62 0xaf42b982a50ae9 0xdc06342a580ee))) (q (q (w 0x12141be810f028e 0xc4c26f84db08da 0x6e411e82a50146 0x1dc08182bd0a8a) (w 0xd9428081f70aee 0x40c21d81290332 0xc3c21f82d30242 0x15c00e82e505a6)) (q (w 0x14840be81428243 0x140c0e080430c7e 0x5f613483da8253 0x6e6081867b0a06) (w 0xa961b4817d0df5 0x4661d9811906f5 0x160a18fc3990dc5 0xdc206cc0a301b2)))) (q (q (q (w 0x10540fb850102fa 0x6742988119063e 0x188419f833b0c46 0x15fc16b842d0992) (w 0x16042c182a504da 0x28c06c85850872 0x15142be832b0ad2 0xaf418481b900ee)) (q (w 0x40c0908057003a 0x19dc1a0858481b3 0xcac2b480a301de 0x10dc21f85450afa) (w 0x15c00e82bd01b2 0x8d431c401d8abe 0xa740c8802c80af 0x1af437f81a70ba2))) (q (q (w 0x49c04c402d824e 0x28c380863481b3 0x3a41e384348233 0x41411683728243) (w 0x3fc32d81448323 0x11ac3108254828b 0x67624a849b0b92 0xda40dcc127011d)) (q (w 0x9b6365803304ab 0x1af40ee84310ba1 0x12c31d42a5824e 0xdc41b78009050e) (w 0xd1e18b83f10352 0x51c1b2c1790269 0x43c0e643b38296 0xf6e3538538878f))))) (q (q (q (q (w 0x10ec2c283f90451 0xda436d42298afa 0x8a6114801c893b 0x179a12ac2550afd) (w 0x5cc0a642298452 0x7f40ba814c8a43 0x1b0c2e381cd06aa 0xe721aac19b0c6a)) (q (w 0x14c4314439d889e 0xaf404682d70c42 0x113e2c2801d0652 0x160a2b3c19b02cd) (w 0x15da227c229089e 0x116c1588573861a 0x41424e83b288b7 0x2b405480090096))) (q (q (w 0x177a1d9c545015e 0xc3421a8577075a 0x17f42bf810f07de 0x1276152821d0bf6) (w 0x18422e8c08d0039 0xe641cd816f03f6 0x43c1e783d3039e 0x15fc34d8381075a)) (q (w 0x10e42c082b1068a 0x134c25285690336 0x188429884cf0916 0x13242e482ed046e) (w 0x15cc15e832905ae 0xcfc19d849d0ba2 0x7415e845b0672 0xd1a0b7c4390b02)))) (q (q (q (w 0x2c40d4800901fa 0x12bc21c821d0bfa 0xac417185ba8163 0x17cc32c807e839f) (w 0xaf419f833b05ce 0x13b42ff852280ff 0xaf4158807f06ae 0x29421c85810652)) (q (w 0x2c42b98569014e 0x742a283b302de 0x113c21c85830452 0x9441a2825480ff) (w 0x8b413540b185ca 0x2c42bb804d0322 0x10e405c80b30012 0x26c11485830652))) (q (q (w 0x2c61aa8568809b 0x17041768237009a 0x10e42c0841f0136 0x117423684a5089e) (w 0x122c26485c909a6 0xaf404582d7099e 0x8a42c18329003a 0x1c2436d404d80fe)) (q (w 0x6a400480fd06e2 0x8742fe851b07e2 0xd4c17282d3095e 0x8a405f844f0872) (w 0x1702026c04d00fe 0x1342b480a30162 0x11b422e85c90916 0x134c26484cf094a))))))))) (q (q (q (q (q (q (q (q (w 0x160403f808b05ae 0xca4227841f0872 0x8a400e82bd0b06 0x1fe34983ce809b) (w 0x8f42dd83df0529 0xebc1a080b18526 0x121429f83d481fb 0x19aa0b7c4db0cc6)) (q (w 0x646333832b01de 0x6e210cc21903bd 0x99c0a441b98172 0xe2a12ac127098e) (w 0x5bc1744267846e 0x3bc31b416f847a 0xd0422c426b8656 0x15da14ac04d0452))) (q (q (w 0x364186857f02de 0x26c2a285810ad2 0x8a4195842c81b3 0x3640b7c5d1052a) (w 0x10f421b82bd05ca 0x10342f88295009a 0x2b400440d9809a 0xcac37640a98152)) (q (w 0xf3a056c5ff09da 0xeb41cb82910a1e 0xc8434d868d0be6 0x2b416c82d70442) (w 0xaf415880fd0afe 0x15142c085d10ae6 0x10f40b780a7014a 0x17c406c8229009a)))) (q (q (q (w 0x642026c04d081a 0xa5402680ad857a 0x2c200ec01d0452 0xa8c0f7404d875e) (w 0xe02058c3c50542 0x60c0c281870636 0x18416b40d98792 0x2c406c4061857a)) (q (w 0x36636e86548163 0x1820b7c30d0a89 0xf72030c08d0656 0x150c278861b0916) (w 0x18603085768323 0x10f42c0855f02de 0x7be20685f10bca 0x334054810b0129))) (q (q (w 0x10fc21e82e50162 0x179434d840d0bde 0x115434c86ee812b 0x138c28b84c509a2) (w 0x3cc0c840b18342 0x2c404a80ed06ba 0x15dc158869b075a 0x10f42c085ef061a)) (q (w 0x17c42f283410ab2 0x3f42b94095881a 0xaf40f780950afe 0x742a2843d0b02) (w 0x25620685f10bca 0x18342368139018d 0x17040ce867509be 0x22c15e80a30336))))) (q (q (q (q (w 0x33606885c08163 0x34611b810f0701 0x254056c3410159 0x3f62f2840d0be2) (w 0x15fa0c8c2bd04d5 0x14fc16e84210d5a 0x6761a085c10cc6 0x14ac248863f0931)) (q (w 0x26c05185690b7a 0x214077823e83df 0x25420685f10682 0x157c04a81ef0bca) (w 0xc34030409581fa 0x1862a2843d0b02 0x40c1b481990251 0xe4c1c685590afe))) (q (q (w 0x10f42c0830d0aee 0x157c03085f081fb 0x1034169854501fa 0x2b60568061812a) (w 0x28c07ec0850321 0x6741f186748253 0x156404280cd0276 0x16041a08095057a)) (q (w 0x33a066c0a3087a 0x33418786fb04d2 0x2fc1a982e505a6 0x184056855f0afe) (w 0x100c336862a80c3 0x12440aa82730b7a 0xda434d81070792 0x684273863f0d2a)))) (q (q (q (w 0xb9416980610ad2 0x2b42af843d083e 0x107428040618afe 0x33c134837106e6) (w 0xe342ac85770206 0x10f42c08061071e 0x17c404a80ad0abe 0xdc2030c5e5081a)) (q (w 0xdc204ac36d0ac2 0xe1a056c22d0216 0x41435b40cd8786 0xc9c1c440cf845a) (w 0x55434e80cc8277 0x6460878266819b 0x2520cec12b0431 0x7be0018095846a))) (q (q (w 0x1352102c1090409 0xec433842198786 0x2bc37b81b68453 0xc7416840af843a) (w 0x684271407580ea 0x8b619a8180836f 0xa4a11fc2c3091d 0xe34026426b871a)) (q (w 0xa4615e865c809b 0xa4e1c983910b5d 0xdf214ac3ef03bd 0x127c23142d98a0a) (w 0x1a7c1f3866885bb 0xf0407d42e38146 0xe441e840fb86d2 0x10dc2c842e9822a)))))) (q (q (q (q (q (w 0xc6e042854e85db 0x75c1f881a70199 0x1c1a066c1270436 0x1764062431d830a) (w 0x119a04fc2c5013e 0xac42f8834101de 0x10342bb8581008e 0x17942bc83050ab2)) (q (w 0xc862a2843d00c2 0x15e210bc047042d 0xa9404c432780c2 0xc141364099824e) (w 0xc8419382e50132 0x5ee0bd815484db 0x1232136c26d0ad1 0xb141ad431d863a))) (q (q (w 0x7140c88604858b 0x83416241918c5a 0x17242ed81c505d6 0x3bc2be42c58146) (w 0x1812190c0a3018a 0x15f41a0862d04ce 0x17242f081cd021e 0x10fc19084630b96)) (q (w 0x17c4136819b0146 0x17840c84267881a 0x6461a080a30b92 0xbba133c2670abd) (w 0x9c17740d181a2 0x99e1338544804f 0x772136c22f04e9 0x9c16243218066)))) (q (q (q (w 0x9e2e480a3038a 0x157c133c08304cd 0xd741928526858b 0xb142a2427b84f6) (w 0xa160558284858b 0x312053c0a70225 0x28c077808306d6 0xb1c1fa41138336)) (q (w 0xd1e24b825e868b 0x19a40e683e505b1 0xd561e3838885b3 0x28c17183e905b1) (w 0xd6e08a823d05c7 0xa4c2c6838f0b15 0x15dc1c6857e8527 0xe441ad436b8b02))) (q (q (w 0xdf6077854e86b7 0xcbe156832f06bd 0x174a070c1e901c1 0xf8402641e981de) (w 0xf4286404d84d6 0x29605286f0807b 0x9ae11b82e706a9 0x46e11e821f0235)) (q (w 0x188c14b81c706fd 0x112404081c8838f 0x46a040c47908f6 0xb5a08dc5c90c46) (w 0x7fc32441c98812 0x76a10fc0ef0662 0x133412742e78342 0xe240ed83bd05ee))))) (q (q (q (q (w 0xd40984355870e 0x104a01ac387070a 0x23419a81b10bee 0x1884360413183fe) (w 0x185c29141b188d6 0x11c320437f811a 0x9661c682588717 0x312089c1ff0225)) (q (w 0xed2006c0c9001a 0x3c27443b18216 0x32c16d82d7004a 0xd04026400f818a) (w 0x12ac0c28488804b 0xc7a1d9c14f0256 0xcc40fd841107f6 0x26c03b845483f7))) (q (q (w 0xf2a1dac0c90196 0xd22141c26f0506 0xa140938147062e 0xa7c15183ec850b) (w 0xb0416b431781d2 0xf1e15886d88693 0xebc2568209052d 0x82c29b42098bc2)) (q (w 0xf2e245839e852f 0x170a1e8c20d063d 0xc4a1e9c2230732 0xccc1e943d5888a) (w 0x1f4044827c8667 0xe140c183c880fb 0x11c2ea40898712 0xd16202834487a7)))) (q (q (q (w 0xaf416a865704b1 0xb5603d844884b3 0xf5615e83d50b8d 0x60634281810369) (w 0x46a0dac1ff06fd 0xd7a08dc03f0072 0xdb21bfc2ad065a 0x8f416c43dd8742)) (q (w 0xa9c22b42d9822a 0x11c32643e3867e 0x90e147824287db 0x172437282b505dd) (w 0x134424442b58146 0x6aa177c2f70766 0x182a0d5c4a509fe 0x4141b78371050e))) (q (q (w 0xfee1a0842c8767 0x19ba148c3290521 0x6ac29d4217842e 0x1a320d5c4230a82) (w 0xe422543a18742 0x8ec2f94409807e 0xda4285423b8482 0x5dc0f1820e8823)) (q (w 0x12a41fc84250cc2 0x6141e441e3890e 0x21e04382d4830b 0x5ee0f3816302f5) (w 0x1a52107c249084d 0x926083836f02d6 0x16f216ac1e70a3d 0x1b603682d500e2))))))) (q (q (q (q (q (q (w 0x7c428f806b0b79 0xda403683f503d6 0x9240aa406d8342 0x1c603683690256) (w 0x1c40d0806b03b5 0xdbc0b581be80d7 0x2cc0ce4071820e 0x1b4035807102aa)) (q (w 0x852035c1a106d2 0x1b608580ad0332 0x7c0cc820f0011 0xda4083807106e2) (w 0xe22056c06b0342 0x6841b4812f099a 0x7ae1eb836c82d7 0x1b4035816b0011))) (q (q (w 0x9d2036c1a106d2 0xfd4163826d07ba 0x93c01981df03e2 0x19fc0aa81a10706) (w 0xef403683690c8a 0x117c27781ea82d7 0xda40b58389025e 0x117a0b5c06d00d6)) (q (w 0x4bc0f8c0090216 0x1b40358369070e 0x1c416f83708493 0x10cc10d83f5020e) (w 0xcc0ce81df09a2 0xda40f8812f0712 0x924036806b0342 0x5ac11581ea80e3)))) (q (q (q (w 0xda4036824900e2 0xda403581f080db 0x5ae126842680e3 0x9d410183bd0755) (w 0x13bc11881bf06de 0x7e1b48009003e 0xd4400f810106e1 0xe1409580ad02aa)) (q (w 0x1c403581a10712 0x7e1b4806d02d6 0x4ac33e841b0755 0xd44165815507ea) (w 0x66411881bf04ea 0x24085837106de 0x1c403581a1015a 0x92c123836902d6))) (q (q (w 0x100200fc06d003e 0x9cc1e4406b8596 0xd1413a406d8816 0x1842a540718782) (w 0x23411640ad8a92 0x9b41b6410182ce 0x158c0b385a2833b 0xaf40da41678b26)) (q (w 0x6fe2cb85b50b42 0x9b40ce86b50d6d 0x69c0b0419d86d2 0x13c35e81dd0292) (w 0x1382027c127050a 0x5261b481030332 0x4760e5811d0399 0xfdc1ef86b30869))))) (q (q (q (q (w 0x16fc0bb866082c3 0x25e04b83b08397 0x4020efc34f062d 0xa1c141410183fe) (w 0x7c611c83e283d7 0xb62101c39107d9 0x11c08d422b8722 0x13c01686de8237)) (q (w 0x3fc08280cd098a 0x33c004402d850a 0x40c2b5404f8352 0x178a067c3690df6) (w 0x90c175422d83fe 0x55211cc0a30626 0x69e1f881a70dea 0x179a121c4b9018d))) (q (q (w 0xebc0d5424786a6 0x93c0444249822a 0x93613882d08497 0xd52136c3770c09) (w 0x15a12ac12704aa 0x22432a826f0006 0x2940c5428386d2 0xb1e12786548317)) (q (w 0x1c04240826b0981 0xafc16085f285ab 0x72a16cc2db05ae 0x17e414441cb8682) (w 0x8ae11583e707d2 0xa2627683e10c8d 0x1d603a805f07e9 0x1b2a16fc693081d)))) (q (q (q (w 0x180a152c2a505ee 0x13aa161c33b0586 0x3fc142411b8236 0x14400c84e4850b) (w 0x1aec0c9816504ca 0x33407f82850286 0x14609386cb0066 0x18aa066c3310d51)) (q (w 0x10d20c9c1550ce6 0xd72132c2f90706 0xac09a4285854e 0xfe01f8260826b) (w 0x98628082e10381 0x75c35e80510639 0x7c2af4051824e 0x199c1f0864a85c3))) (q (q (w 0xd7c27685ff03fe 0xddc31642eb8652 0xc4e19482d685ef 0x73215dc08b0575) (w 0x18d40fe83fb0a42 0xca40cd86a50146 0x1774269845d094a 0xd0414843178116)) (q (w 0x2f405b80088523 0xc76041855e816f 0xa6015802903b9 0x1adc1b7822f0755) (w 0x1b22015c10d06d2 0xeac11a836f0216 0x4b4127826f0c72 0xd41c38385029e)))))) (q (q (q (q (q (w 0xcc074403586d2 0x13440c286e9030e 0x4042af4033853a 0x1bec0be80ce8217) (w 0x195c16d40cf86d2 0xe4c03f84f4825b 0xda402183ad0562 0xf640d3825480ff)) (q (w 0x1a620bec3690c8a 0x110a0d3c12f0642 0xd4c05581d90862 0x2ae0d483690086) (w 0x1b2204cc1b90131 0xbcc0ec41b98756 0x8640c9821b07e6 0xb2c13241d986d2))) (q (q (w 0x3cc06f830f0bf6 0x8741a58067080a 0xa8c21582750792 0x19e1b4804306a6) (w 0x18a06fc2990571 0xda402180df00ce 0xa94177406386a6 0xda409386cb0132)) (q (w 0x6a416686a280cf 0x2661b4816b09de 0x15ec15e83db0dad 0x544138840b0132) (w 0x1b241108021046a 0xeb41eb836d06de 0xda41dd85850086 0x10f42c18329003e)))) (q (q (q (w 0xd0410f40218af2 0x157c17d857b0133 0x161421e858307f2 0x26206fc3690776) (w 0x37c2a2409987f2 0x5f400f8021060e 0x862b483690086 0x17fc2f4808b0bb9)) (q (w 0xbfc2bd86d70a72 0xc3421e85450b06 0x157c1dd85850042 0x10c1d68569003e) (w 0x11fc1e7402186d2 0x1a3425e8397027a 0x241c48233021e 0x10a402981a7049e))) (q (q (w 0xe4c1d683690862 0x156402380fb0aee 0xc142bb82b100ce 0xb941b480430b02) (w 0x37e245807e80a7 0x3ce29d853d0c5e 0x161206fc41901bd 0x11c07986d700a6)) (q (w 0xc142bb80670ab2 0x16041b48043075a 0x7c05f82c50b06 0x15e4080858280a7) (w 0xb14029801f0abe 0x150a029c01f017e 0xe5c0b2804500c6 0x88400c801b0462))))) (q (q (q (q (w 0x160408486b706de 0xb42ac830d0aee 0x2ac004821905ca 0x1842218431034e) (w 0x10c1a983070af2 0x66029854506d2 0x640dc824d0325 0x18422180ab0432)) (q (w 0x15141838579005a 0x7c1b482e500a6 0xa3c164401986a6 0x67c3188687057e) (w 0x160c1b683290442 0x107c0ec84370752 0x10c13782770792 0x7c2af808b06d2))) (q (q (w 0x11c2c083930562 0xbfc2bb80670ab2 0x642bd83010a8a 0x67c1f086808037) (w 0x15c19482210212 0xac42bc85830c72 0x252016c5810aee 0x15641c9802d040a)) (q (w 0x32a016c5810aee 0xf3c28c846d01de 0x6c01686c9072e 0x22c1b48043075a) (w 0x7c2af82b10af2 0x156402385810726 0x151417f857700ce 0x6e00c857b0602)))) (q (q (q (w 0x8dc1e784b70ac9 0xf143648089072e 0xe4c00d814f0786 0x15dc03382b10ab2) (w 0x10c1d6801f05fe 0xc042a2858106d2 0x15a401080190af6 0x15a400c857b05f6)) (q (w 0xc12540198042 0x18e40b4810d04de 0x6e1b4868d0d6e 0x15f2010c1010b29) (w 0x10e00c802d85fa 0x74c0e8836301d1 0xb4420583f5008b 0x8d40dc800502a2))) (q (q (w 0x9bc139829f0536 0xc0c18486e90036 0xe1c0978385003e 0x16aa029c44306d2) (w 0x1143514063848e 0x544002806d05a2 0xa8415181b900ae 0x224095826f04e6)) (q (w 0xc0c00f83690712 0xa1c0dc40058612 0x14268814f0d92 0x7c1b483090036) (w 0x10c07180530afa 0x1672002c5690032 0xc2c183857900c2 0x6c162857a8037)))))))) (q (q (q (q (q (q (q (w 0x6400f8043000a 0xc0c2be40058ad2 0x6c22080208037 0x10f4031801f0abe) (w 0x1600c8569000a 0x19c028820f009d 0x15a4002848d02fa 0x7c418c400586d2)) (q (w 0x6603d80c10812 0xf2432a826f03dd 0xdba00fc36909a2 0x1ae4130402187ae) (w 0xda41b786b7045e 0x4741cc83fe8087 0xe420480810632 0x173406280c900f2))) (q (q (w 0x13dc27684a508da 0x1a840f8833106be 0x160415884370b06 0x28c09b83750872) (w 0x3bc2bb8585000a 0x94407e85ea808b 0x11600280a3008a 0x1034002819b037d)) (q (w 0xecc067404f85a6 0x13c2af805186d2 0x103417282d30872 0x15441838596809f) (w 0x1512027c04f0872 0x19e2bc8053860e 0x15f418584410aa1 0x1442b3855e80db)))) (q (q (q (w 0x103403382d3000a 0x1672036c06d079a 0x18c03080ad0616 0x1b603382d300da) (w 0x2a407280ed05d5 0x10a4028855f00ea 0x1a6c1d98431085e 0x10e402782b106d2)) (q (w 0x70c2bb80690b0a 0x103418682d3000a 0x59a027c06d00ce 0xb4c002855f0336) (w 0xb4c028406d881a 0x13c0368149081a 0xc3403382d3081a 0x160c030857a809f))) (q (q (w 0x1514033804f00db 0x13c1808544809f 0x1514185857c809f 0x554083855680cf) (w 0xb441dc810b0346 0x1c001805704e2 0x1a6c07d82c70786 0x160c034858506d2)) (q (w 0x15ec2bb857900c2 0x70c180830d060e 0x13e033804f000a 0x1842c180690515) (w 0x19c2bb82cf000a 0xc04186857b009e 0x1c4138819c809f 0x13e027854480af))))) (q (q (q (q (w 0x70c07d83c5003d 0x1a6c2be401f800a 0x1c6193857a80cf 0x13c05f8441061d) (w 0xa0c019803480eb 0x10fc1b1836100a2 0x70c18780750876 0x157c02780bf000a)) (q (w 0xcc184857c8067 0xbf42bd4033805a 0xda431e40358afa 0xce00d803280eb) (w 0x1ee21c81910b09 0x11c28e80df08d1 0x40c010869a8103 0x862af803306d2))) (q (q (w 0x3bc28e807b08c5 0x1402780a30066 0x28c077808080f7 0x16040198005009e) (w 0x1ee2bd855900f6 0x9d40aa81a306a1 0x16041de83bf0742 0x1064245810700fe)) (q (w 0x32c11084690d6e 0x1a6c2bc808509f6 0x3bc2af804706d2 0x1ec17d8033009e) (w 0x86010807b8ab2 0xda403a865f061d 0xd4c02780bf0886 0x1ec2af82510066)))) (q (q (q (w 0x10c02840758042 0x1d421b855f0206 0x13a010c07b0042 0x17ac01980050252) (w 0x842bb40338042 0x103c1e884228043 0x10e1fc85310a7e 0x84028c2ff0af5)) (q (w 0xa5c02140218066 0xce26485e10c42 0xa5c0aa83c30b09 0x10e1d6800503c2) (w 0x840d782670af5 0x15da03ac04f017e 0x1fe03a807b85fe 0x2061b486bf0d19))) (q (q (w 0x2240c382f501d5 0x1bc21b83c9030a 0x6bc0e1805f035a 0xda403a80050042) (w 0xac427c405f8d36 0x884037c5790b02 0x1ac13a83a50d1a 0xda417d804f00be)) (q (w 0x10f42be807500fe 0x19a02fc07505fa 0x54c17e84370792 0x17e03a843d00be) (w 0x1adc110806f0af9 0x10441668009020a 0xbf41228385003e 0x9441b4804f017e)))))) (q (q (q (q (q (w 0x6bc03a82fb00fe 0x7e21e805f0042 0x3b4235831d0189 0x26c0e680e70946) (w 0x7d435182f903da 0xa8c0aa8403003e 0xe9c08781830542 0x9140408381070a)) (q (w 0x2fc1b4805f04de 0x14010819b035e 0xbf403f8251009e 0xad200fc07505f6) (w 0x171c24a85cb04d6 0x8e202fc19b07aa 0xc4430c82d704fe 0x66c05882bd014e))) (q (q (w 0x12542e485cb0116 0x19e306849b0c42 0x129426c80d10399 0xd0436b85410a76) (w 0x156c34d8045075a 0xc24010819b0b2a 0x28c00f8583060a 0x72035c005009e)) (q (w 0x7e405a84b1072a 0x7340b9805f03fa 0x1574380811906d2 0x28c035808b062e) (w 0x13c002819b06ea 0x94400f85830612 0xb7c16d401d8042 0x126c22e86210a66)))) (q (q (q (w 0x66c34080f50366 0xda40458329000a 0x8402783050b26 0x160c17f83090b3a) (w 0x4e4033406b803e 0x7a40e680c70b2a 0xc241ba80a3003a 0x12542e58083060a)) (q (w 0x66c116849b08d6 0x84128801f0b06 0xc4a00ec04f000a 0x16742c9806b07c2) (w 0x8b424d8621003a 0xc1417f85830106 0x14010819b0612 0x189a00ec01f009e))) (q (q (w 0x2c000846f01a6 0x189406d809d0142 0x11ac23880cb018a 0x8b40ff83310936) (w 0x8404180050336 0x160c000c04f01de 0x1a3c098400b803e 0x6d416d83e10442)) (q (w 0x126c3108083066a 0x14010819b045a 0x2c0318579009e 0xbec2ce4063803e) (w 0x168a033c0630606 0xbec033801f0002 0x742bb400180c6 0x4ec14e805680c7))))) (q (q (q (q (w 0x5440d6814f0702 0x6bc00f80030056 0x7406c80070042 0x70c1b4800105ca) (w 0xd043074003800a 0x13c00280450322 0xcb400c40078002 0x13cc06480c50cde)) (q (w 0x43c0e684a308d6 0x1c2ad869b0006 0x66c15886a1062e 0xf3400280a30042) (w 0xe027800100c6 0xc0c2ad808b05a9 0x840cd855d06d2 0x1402780010146))) (q (q (w 0x10c0fe8450800f 0x118c30385e10d4a 0x11e404380c508ca 0x8c27e811d028a) (w 0x43c0b9808f070e 0x66c1ba8635039a 0x28c172801d0042 0xda4002804f0002)) (q (w 0x76303822c8033 0x140cd80190942 0x840018007009e 0x32400e84648007) (w 0x66c0318003008e 0x1402780010146 0xe02780ef0042 0x35a003c43b0b09)))) (q (q (q (w 0xfac0fe81f9041a 0xaf40d8805f0232 0x28c0cd83750116 0xc0c2bc401987f2) (w 0x15f40038019003b 0x13c0008021000a 0x7c2c1800306d2 0xe220857c8003)) (q (w 0x600085810016 0x14d2002c3090aed 0xcfc1ab400b87c2 0x1b1c0f140198556) (w 0xc8c161401f8b7e 0x8e2de855e8043 0x157a015c1a50abd 0x14cc3414043882e))) (q (q (w 0x11cc06e404589a6 0x157a022c335008a 0x6ec2af404f837a 0x17e0e0855e80af) (w 0x157a031c0910abd 0x6842af40678126 0x1be0d1855e80d7 0x157a03ac1030abd)) (q (w 0x1a542af407f820e 0x21e22a855e8103 0x157a044c63f0abd 0x8542af408f8a56) (w 0x24e280855e8123 0x157a04ac5030abd 0x193c2af40a78c2a 0x2ae0db855e8153))))))) (q (q (q (q (q (q (w 0x157a056c6f90abd 0x25c2af40b1876a 0x33e34b855e812f 0x157a068c2e70abd) (w 0xfe431340d384c2 0x36604a837081af 0x160a03cc079013d 0x7fc26e409f80c2)) (q (w 0x181c2ff81c881b7 0x37e0c486fc81bb 0x38e0ff8331066d 0x1b94316826d004d) (w 0x17842e483410146 0x19e033804e804f 0x17842e483410c09 0x55403f808081cb))) (q (q (w 0x1b9a03fc08f0112 0x27a040c4a702da 0x9e400740e78986 0x2342a4400f85b6) (w 0x1a404f40eb8106 0x2b6056855880d3 0x27604e80a105e1 0x1562050c3e90c6d)) (q (w 0x2c32e407580ea 0x8c05980088017 0x52c2ac40f3814e 0x18c015804e81f7) (w 0x105400c81fa80c7 0x1242ac40198662 0x36e1fc80da8093 0x1562071c0e309d9)))) (q (q (q (w 0x3bc3254101828e 0x42bf41038662 0x41e148809e820b 0x37a084c5ed013d) (w 0x5c404040df871e 0x42e0ca85588103 0x1562086c1970ab1 0x47c2ac404b8096)) (q (w 0x3fe07f85588233 0x156208ec1250ab1 0x5042ac411f8286 0x49e09b8132824b) (w 0x1f603e834904f9 0x75a02cc059024d 0x402095c065024e 0x2a2097c0fb06ca))) (q (q (w 0x5ec08f40a980ea 0x16c02c413183ae 0x5940b480fa80b3 0xd3410e812080b7) (w 0x47405e80d08243 0x4ce0ac815e817b 0xc4a09bc10f0a25 0xca42ff85cd08a6)) (q (w 0x7540bd81248273 0xa5402c805c824b 0x2ec09081df01d2 0x4cc0a64059843a) (w 0x3a6049819880bb 0x274060847501f1 0x7e410840138026 0x3062488690813b))))) (q (q (q (q (w 0x3e62be83290b05 0x4862be832b0af1 0x77207cc0f90af1 0xaa424880c10232) (w 0xbec09040c18386 0xa9c2fa83b68243 0xfe112803e8277 0x8ea090c2fd0241)) (q (w 0x2d20a0c2c1057e 0xb6205ac1f903fa 0xc541bc84610482 0x4b401f41438c46) (w 0xccc308403f844a 0x4b62ff85cd013a 0x13c41a1833d0795 0x13e41af800b0446))) (q (q (w 0x160415880ef075e 0x15e42c2836b0afe 0x3ac01a85770a8a 0x103417d800105ca) (w 0x7fc08141458242 0x166415883f90207 0x51e2a485970b0e 0x5261be82eb0b61)) (q (w 0x2040ad812d073d 0x88c31185e10916 0x13ac2788343067a 0x2c30f84b509da) (w 0xe341d782b10cde 0x4158814901de 0x3d418a86c4825b 0x18a40c083970a5e)))) (q (q (q (w 0x4b42a981ff0a22 0x4841588149071a 0x89c35540f58002 0xcf415783150022) (w 0x14bc0c08045051a 0x3bc0ff85350206 0x163c1d783f90c52 0x48407a85470b16)) (q (w 0x51c07585810002 0x50a075c14505f6 0x132c294852f07ca 0xebc04581ff01b6) (w 0x169c2d485ab071a 0x3ac2a685890b2a 0xbf417d80010242 0x3bc17540db828a))) (q (q (w 0x16442cd85b90562 0x36c2aa85ad0b6e 0x36e17e82fb028a 0x37c0c4811101a9) (w 0x444040813e81ab 0xb0412086ea8103 0x13dc16b852d06b2 0x11a423685ff0832)) (q (w 0x96c065822308ca 0x45a06fc03f008e 0x188c16b82d907ca 0x119423182a70bfe) (w 0x96c06580df04a6 0x101c16d40df808e 0xb5c0a0852c81d7 0x119423485ff0832)))))) (q (q (w 0x19ba075c04701d6 0x166407780e381c6 0x1a2a07ac597086e 0x4cc1f4847701ee) (w 0x37424582d700fa 0xe412b845d0bfe 0x89427b84ed09e2 0xac430f866f00e6)) (w 0xbec06d80f501de 0x151404185810242 0xe617280350aee 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,231),(1,1974368),(2,1843272),(3,1843326),(5,314470019017617731374547206164),(6,1261025489527685125),(7,6896712539471997919559463507009556),(9,6003850750833714470338859465105429),(12,940940819941210074808142233646),(13,1744992),(14,1843284),(15,7748194943147316844747545991684140),(16,4612122917624860950560),(17,104465886789684),(18,4685981958111478079561),(19,1022576859423557065249462099972),(20,104465886683271),(21,12013690932),(22,1761376),(25,6916616149398299423720199720386615),(26,786518),(28,8855405539261833191464),(30,1261030437799796741),(31,257519336601517054284701794309),(33,103366375022644),(34,4612068857383210876940),(36,84121834545192),(37,84121834528808),(38,4685981958111276752969),(39,97867541938228),(40,1646678),(41,1744920),(42,15089778950056423038980),(43,103366039601204),(44,631421964071223009182487937065),(45,130303738839080),(46,911161954246790322149057339438),(47,103365100077108),(48,16979255381),(49,90170222338100),(50,16912982191),(51,959364588171845684),(52,4685909891720541708343),(53,12282388532),(54,14362312789),(55,12550823988),(56,16980295892),(57,29319845686869884097691656),(58,11073388584),(60,423386195876323347),(61,1761352),(63,1139512972588269620),(64,7748766923128263027132948168384520),(67,100615381483572),(68,139100905914420),(71,100617059221556),(72,97866468073524),(73,124807187562548),(74,124805576818740),(75,14295277620),(76,4686035998007800274969),(78,1711436584052023349),(79,8322211925),(80,27808430027330176501858324),(82,1787976884513071108),(83,104465886666804),(84,100615246479400),(85,100615582687284),(86,103366374359080),(87,631424986754742959874925396121),(88,10331000868598607716360),(90,1783494176009527342),(91,118209782145156),(94,968374534258720808),(96,118209782317096),(97,227806659927586938473215590408),(102,1585335794821365785),(103,117109934825524),(104,100616455241780),(105,117110606168116),(106,34155991790795351010910216),(107,4686035998005518549017),(108,107763146588212),(109,9372026971565944143925),(111,172880724449110320697915593921335784579092),(112,7010614031154278482062),(113,309519165554831903600069050388),(114,15237582622516415488022),(115,5839167541),(116,7822320310543424069684),(117,46691242977587406332416607242458177556),(120,12618144956902162473030),(121,104465886642228),(124,138553499222109),(125,96768030212136),(126,436896998315204630),(127,11611185192),(128,91270472073256),(129,4612235510913610194969),(130,102),(131,4685909891720541372436),(132,572004987136606233),(133,132503030833192),(134,132503030603816),(137,4612122915423690072089),(140,100617059360808),(141,7159948112750666827519010422333449),(142,100616522227752),(143,96768164659240),(144,1761373),(145,1855551772463710233),(146,57733181580107307199561768),(147,1035923583015108649),(148,436896998315450393),(149,623991300045073528683167268905),(151,8486322019207656554536),(152,6973693516461695598632),(154,1035927981531652233),(155,108205022563483070654767177),(156,15385147560759206051860),(157,314473646016451016044577366048),(176,886442145340542829720847048774),(183,1646616),(186,13577312602188096593959),(189,12819341489),(192,37782326446705681499455508),(197,279800745155142597782351831044),(198,2576175538829538314154138227048489),(213,314473646274736963220564008998),(226,15237433991081509568534),(227,1022571721747150195295640870967),(229,14093884498192760496175),(231,279805582297442758076450619465),(242,97866602233910),(245,76775681912113108056670382),(249,801710008743174167),(257,89464311009554755215458329),(260,68625107374388231244060619943562633286),(267,279803768724151291762180300820),(276,34156250045217882449068076),(277,257522661221276443965124845590),(287,3579078225700204052500),(289,1481698022776799240),(292,314473646385417427662821318697),(300,279805582112943788293202976836),(305,3579060210201847570464),(317,119696643221686665119080480),(320,15385147574503101579341),(322,12986944728737727979552),(324,1589839394113216572),(325,1974398),(329,1080990367828746281),(340,14429642806),(349,4612122914324513988633),(359,1253460),(366,1265541735216627734),(368,15503646772),(369,31435871731111196889497625),(372,255041945254959779763485745174),(374,139101643718728),(379,6936898554770341732061924385153049),(397,1035911484024725525),(399,37783101318059662709833774),(402,1585336894333083680),(407,1585320400316342304),(419,257515709381291294091886379016),(429,3800421132487614603289),(435,12618036865013211799574),(437,131956832010345),(446,1035911484024823841),(447,12987070831176427577376),(453,13023730101353877544982),(462,4132561606655657492524),(483,12987070839973862776864),(489,84627943648308485461057558),(516,1787969185918369801),(547,3481897),(550,1787959290313760772),(566,3547417),(579,222657145061452),(581,3481969),(598,14093884498193834369086),(607,272378244514514778272773226518),(610,100615582834820),(633,3514721),(643,1837530776884428881),(644,1585335794821480473),(648,314474553079800153585719410768),(650,17113776240),(658,14967038078),(690,99136086609449551411879961),(697,1253448),(738,28412966809682178847457288),(740,3383639),(742,3416445),(743,37782916796576829731733536),(747,1783478785128718412),(752,3383679),(756,1646676),(757,688200),(760,1032316),(761,27203967239142594794635270),(766,140200014921878),(767,3416405),(769,29319919527919614859722784),(772,10201341985),(777,116558434312327),(782,140200014921881),(785,3383655),(790,103367843486942513972305945),(793,257520848017045989606123896840),(804,37783433305411993916112928),(805,37783433305410893599178784),(808,1824027674583752780),(809,1783495277937418316),(817,3514711),(818,1531292598487629849),(823,12987016787981905764384),(828,3121433),(836,38386973855493776128655380),(856,1589824000480542745),(860,1135039063399170237),(870,1646675),(871,14020088513049064284205),(872,279805884528888644087987830792),(874,68310360011387797246804053),(889,954875284611965065),(897,103366957998188231062380563),(898,12282159236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2613238,get4 s2613238 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2613238 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x2d402c844d0ad1 0x3b407582bb07a6 0x1cc06a85250b06 0x15e4045857f007e) (w 0x1604158841f008e 0xa4c17d84370a8a 0xe401a85770002 0xe609082e501b6)) (q (w 0xe201fc13909d9 0x160a01cc2ff0602 0x1660cd843d01ae 0x3ec1b981eb0de5) (w 0x53c08583a301fe 0x15a417d80c100e7 0x15f4000858500b2 0x16601c82fd0a8a))) (q (q (w 0x1f608f813501f5 0x16601c843900b1 0x15e404580ef01bd 0xe442a2812105f6) (w 0x15fc2c2857700b2 0xe421c802d0002 0xb4128807a805b 0x4dc104402d8602)) (q (w 0xe611e83af0c46 0x73a02cc5f304b1 0x1ee15883570512 0x192a045c0af0672) (w 0x15da057c1ff0662 0x16142c0857f004a 0xb42bd857d004b 0xf7c08d40b58002)))) (q (q (q (w 0x10dc05a40c18da2 0x35e016857a81ab 0x36e2a281130b05 0x3761588263059d) (w 0x39c16740db81b6 0x35c06d80ef0a8a 0x40a06dc58101aa 0xac407780cd0182)) (q (w 0x306198838d047a 0x38a066c0db0ad1 0x153c2d880830662 0x3042c140838002) (w 0x5d41bd40c18386 0xc7c11486230916 0xe6427584f1067e 0x1ec1ef83fd0736))) (q (q (w 0x2bc01085cf06be 0x3042a981ff0662 0xac4041823d071a 0x35c06685810c12) (w 0x37406b407b81aa 0xfbc045408380f6 0x160c30e81ff0662 0x4082808301da)) (q (w 0x1ec06b80cd016a 0x15f42bb858101aa 0x1ec04f85e880f7 0x57402a408381ae) (w 0xadc15785070022 0x98c11f80450302 0x17a419881ff011a 0x20c06b807b0b02))))) (q (q (q (q (w 0x44077816e8023 0x72008c57d00f6 0x424003401d813e 0x740ff83030af2) (w 0x12b2003c01101ae 0x761d785e1038e 0x44003830b0a89 0xcb41568632800f)) (q (w 0x116121825e8023 0x160a02ac3430275 0x20e003807b887a 0x172407282f70389) (w 0x2642c2408b8682 0x1c21c857d01ae 0x151400384410106 0x2362bc83070107))) (q (q (w 0x1b3c20781cb0739 0x1734140853f013a 0x3c41fc84d70cc6 0x1c1e684390b0a) (w 0x15ec04f8329057a 0x41411e808d005a 0x1c001802d0af6 0x9ea001c0830ae6)) (q (w 0xa1424340078812 0xb619783250ca2 0x20e08780370201 0x4c2046c2e3068e) (w 0x2b4079808902fe 0x266001807500d6 0x17242e284eb000d 0x8f42b8862d0146)))) (q (q (q (w 0xd040778079009a 0x11b40068026800f 0xac41ae84f709d6 0x1c2b785af0146) (w 0x15dc2be834101de 0x10f404b83050132 0xbec2bd80530002 0x1e0018583087e)) (q (w 0x92006c2d30bd5 0x9e20f800104a2 0x1c14011821300fd 0xd6c2b6806b019e) (w 0x10f400680270b4e 0x15ec0298001000e 0xc2c1843f05f6 0x9e18282ec800f))) (q (q (w 0x3bc1c682b10119 0xd6c03a84370b6e 0xc11e843d0146 0x10dc04c8574809b) (w 0x2c203cc003012e 0x159425d80ef08da 0xc02385b70aea 0x10f40268079086e)) (q (w 0x14c0038027047a 0x9e17d857b0b06 0x10fc01384370b59 0x16ca013c583000e) (w 0x160c0038027086e 0x24c1b740078002 0xc0158066804f 0xdfc32985088057)))))) (q (q (q (q (q (w 0x4c226848309e6 0x3bc02380cb007a 0x4e0018391022a 0x55c1598493031d) (w 0x80c09f835f005a 0x178422384f70102 0x118c234846d0c46 0xe4408a80ef008e)) (q (w 0xb400980c8805b 0x4e19880ef008e 0x47c080817b0051 0x80400f4029823a) (w 0x142427586490bc2 0xd0402a80210022 0xcc4077823d07f2 0x7e17d857a8023))) (q (q (w 0x25411786b906dd 0xc003840d01b2 0xf611e822a805b 0x10409e801504b9) (w 0x48a00ac4b308fa 0x15fc2c283410116 0x28c00080070872 0x112020c01f00a6)) (q (w 0xe3415882e30106 0x28c006823d0b02 0xb403b801f00a6 0xc03a804101a6) (w 0xd6c006402d820a 0x36016801f00a6 0x162c1be838b078d 0xb400685af060a)))) (q (q (q (w 0x14c05f80a30082 0x6c00f8001000e 0xa4004400d8ad2 0x33c03a80ad0056) (w 0x42015c00300d6 0x15fc2c28391008e 0xac2bd85450aee 0x1c182843905f6)) (q (w 0x1e00683070002 0x17f405980a70011 0x46001806b043a 0xc1400f8001004a) (w 0x3403580cf000e 0x4ba003c01b0006 0x9a006c0090096 0x1d407d816300b6))) (q (q (w 0x24c36a401b8006 0xb7200fc00300be 0x15e2012c0c50142 0x1a42bb4027800e) (w 0x9c21c85850057 0x15a4180857b02de 0x17a016c5810a8a 0x4a42bd404181d2)) (q (w 0xb42b4802705fe 0xacc0868542808b 0x3bc032864b00fa 0x16141fc801f03ee) (w 0x3e400080750872 0x1c1a98579081a 0x4c145401f8006 0x42bb857f003e))))) (q (q (q (q (w 0x15a4016804500f6 0x1c02040138b02 0x16c103401f8006 0x364037836f04d2) (w 0x1d4027805f012a 0x1d400f402d8006 0x3840aa401f8006 0x5ec0bc802f0062)) (q (w 0x12407d801b0202 0x1d400f8063001a 0x6e00180ed0002 0x192c19c862302c1) (w 0xd7c301817b09d6 0xaf411e80f901f6 0x7dc0248443013e 0x18c006857b00e2))) (q (q (w 0x1c03a8301003e 0x9c000836b020a 0xf3418685770562 0x36001801306a6) (w 0x13ac02c85c90e05 0x1b441af833f0076 0x8f407c86030042 0x15ec038809f057a)) (q (w 0x414003800d0602 0xac4013800106d6 0xd4c1e6830d0aee 0x17400c400d8026) (w 0x5dc2e6848b09d6 0x12fc26b84db0b92 0x175c052836705d2 0x73c12c82250446)))) (q (q (q (w 0xaf4015823d01f2 0xc042bd8071013e 0xac4006801b022a 0x1c186857706d6) (w 0x4c1e6800106a6 0x15a42a28105004e 0x19bc11086b0801b 0xdc097401986e6)) (q (w 0x28c04286130186 0x15ec077802d0d9a 0x1d405f8001000e 0xbfc0368329081a) (w 0x6e001800d004e 0x15dc195841d0031 0xf3420f80ef0886 0x1d400f802706a6))) (q (q (w 0x21401f40198006 0xca407785770cde 0x9c00c85f10043 0x4c00d801f03ee) (w 0x19e40074019801a 0xc7c019840f0a22 0x8340058343067a 0x6ac04280ef0416)) (q (w 0xca408a838f075e 0x41c2cf400b87f2 0x1b4005831b06fa 0x9c05f800105fe) (w 0x9405180508017 0x45419480ef010a 0x9c00585f1020a 0x21419582168017))))))) (q (q (q (q (q (w 0x9c00580ef0aee 0x15a400680130032 0x3600180568017 0x8a007c00300d5) (w 0xc04340138006 0x6e00180428033 0x23a011c0030111 0xc04840258006)) (q (w 0xb600180aa8057 0x342017c00305c1 0xc03a40318006 0xde00180628067) (w 0x2a201dc0030159 0xc05e403f8006 0x106005857c8007 0x102021c5810882))) (q (q (w 0x14020404585fa 0xd40848578800b 0x7c0fb830b0a8a 0x944020800b000e) (w 0x27c2bc401f800a 0xd600380450af6 0x7400a820b0315 0x8f401e8249031a)) (q (w 0x15ec1c98105022a 0xfe40228005003e 0x1552002c043006a 0x2c2be843b0616) (w 0x135c2ff86648017 0x27c184859106ce 0x166c2d980a3057a 0x10417e843b0b4a)))) (q (q (q (w 0x1400380010016 0x46409840018ad2 0x3c00385990046 0x16000803b0066) (w 0x5540f380bb0025 0x46401185b500e6 0x1c17f81310a2a 0xec019802f001e)) (q (w 0x16002806d0002 0xcc01680370011 0xaa4009400b8002 0x10e4039815503ce) (w 0xbc0e1800705fe 0xec2c0840d00ca 0x1612002c0050002 0x15140778439020e))) (q (q (w 0xa4005857b0afa 0xfc03b803b0066 0x160400280270002 0x492002c5810882) (w 0x940eb80b7002e 0x15f2009c00f0232 0x160c17e82ff0042 0x15142bc80130046)) (q (w 0xcc00380030016 0x401d81f7007e 0x3f42be4003800a 0x4242c281f30876) (w 0xa42bd800b0a8a 0xec0fb8003004e 0xe000800f0066 0x49c18080070c25))))) (q (q (q (q (w 0x2ec00c8031004a 0x49a002c003005e 0x32005c0250c26 0x62006c07703ee) (w 0x3c00381db0016 0x2e0008003005e 0x41c194800d0c91 0xfe4000800f0682)) (q (w 0x4ac00d400d813e 0x46008821d0172 0x31c00480770055 0x15ec00280008013) (w 0x8f403b8688800b 0xc3426285770032 0x4017857f005a 0x1403080f90afa))) (q (q (w 0x3430480070af2 0x15e400284410afa 0x184221400d800e 0x107c0038579000a) (w 0x118c0044013801a 0x11c04d80b90166 0x15dc2a2800b0072 0xe3c00983090616)) (q (w 0xc007800d0b02 0x140038579013e 0x26000802f0afe 0x242c2801103c9) (w 0x1c2bc800500c2 0xc017800f0386 0x2 0x0)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h44 h58 h59 h64 h78 h79 h92 h96 h114 h116 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3946 u32 32) u78 78) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u124 := (R (R (R Z4076 u32 32) u60 60) u96 96)
  have u128 := (R u124 (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) 124)
  have u108 := (R u124 (R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123) 124)
  have good : Claims4 f s2613238 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u14 Z1520 14),(R u121 Z3137 121),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u14 Z470 14),(R u37 Z1911 37),Z3512,(R u14 Z470 14)⟩,⟨Z923,(R u124 (R u108 Z2259 108) 124),Z3789,Z923⟩,⟨(R u85 Z1167 85),Z2636,(R (R Z4075 u32 32) u96 96),(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1712,(R (R Z3232 u59 59) u64 64),(R u65 Z71 65)⟩,⟨Z520,(R u101 Z1998 101),Z3574,Z520⟩,⟨Z968,Z2330,Z3854,Z968⟩,⟨(R u121 Z1265 121),(R u114 Z2791 114),Z4129,(R u121 Z1265 121)⟩⟩,⟨⟨Z157,Z1775,(R u128 (R u124 Z3307 124) 128),Z157⟩,⟨Z567,(R u57 Z2074 57),Z3665,Z567⟩,⟨(R Z1036 u92 92),Z2388,Z3886,(R Z1036 u92 92)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2849,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z401,(R Z1844 u44 44),Z3380,Z401⟩,⟨(R u79 Z771 79),(R u108 Z2158 108),Z3735,(R u79 Z771 79)⟩,⟨(R u85 Z1103 85),(R u128 (R u108 Z2467 108) 128),Z4038,(R u85 Z1103 85)⟩,⟨Z1447,(R u57 Z2924 57),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1553,(R u121 Z3150 121),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z474,(R u101 Z1938 101),Z3519,Z474⟩,⟨(R u114 Z928 114),(R u124 (R u108 Z2266 108) 124),Z3810,(R u114 Z928 114)⟩,⟨Z1189,(R (R Z2644 u116 116) u123 123),Z4105,Z1189⟩⟩,⟨⟨(R u65 Z116 65),(R u114 Z1750 114),(R u128 Z3239 128),(R u65 Z116 65)⟩,⟨(R u79 Z539 79),Z2017,Z3611,(R u79 Z539 79)⟩,⟨Z972,Z2341,Z3873,Z972⟩,⟨(R u121 Z1277 121),(R u114 Z2798 114),Z4137,(R u121 Z1277 121)⟩⟩,⟨⟨Z175,Z1801,Z3319,Z175⟩,⟨(R (R Z590 u28 28) u44 44),(R u121 Z2100 121),Z3707,(R (R Z590 u28 28) u44 44)⟩,⟨(R (R Z1040 u92 92) u116 116),(R Z2408 u15 15),Z3929,(R (R Z1040 u92 92) u116 116)⟩,⟨(R (R Z1363 u28 28) u59 59),(R Z2856 u117 117),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z411 1),(R u108 Z1859 108),Z3436,(R u1 Z411 1)⟩,⟨(R u79 Z775 79),(R (R Z2191 u44 44) u59 59),Z3756,(R u79 Z775 79)⟩,⟨(R u85 Z1109 85),(R u121 (R u114 Z2516 114) 121),(R (R Z4050 u32 32) u96 96),(R u85 Z1109 85)⟩,⟨(R u85 Z1481 85),(R u57 Z2928 57),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1577 u15 15) u32 32),(R (R Z3181 u58 58) u64 64),(R u1 Z41 1)⟩,⟨Z488,(R u37 Z1971 37),Z3525,Z488⟩,⟨Z943,(R u37 Z2278 37),Z3827,Z943⟩,⟨Z1215,Z2657,Z4113,Z1215⟩⟩,⟨⟨(R u65 Z128 65),(R u114 Z1757 114),(R u128 Z3246 128),(R u65 Z128 65)⟩,⟨Z546,Z2028,Z3645,Z546⟩,⟨(R Z983 u81 81),(R u14 Z2345 14),Z3878,(R Z983 u81 81)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2812,Z4152,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z189,Z1818,Z3325,Z189⟩,⟨(R u108 Z606 108),(R Z2112 u97 97),Z3713,(R u108 Z606 108)⟩,⟨(R u85 Z1062 85),Z2429,Z3936,(R u85 Z1062 85)⟩,⟨Z1378,(R Z2881 u64 64),Z1378,Z1378⟩⟩,⟨⟨(R u65 Z447 65),(R u101 Z1891 101),Z3456,(R u65 Z447 65)⟩,⟨Z795,(R u108 Z2198 108),Z3761,Z795⟩,⟨(R u21 Z1133 21),(R (R (R u114 Z2591 114) u116 116) u122 122),Z4061,(R u21 Z1133 21)⟩,⟨(R u85 Z1488 85),(R u121 Z2943 121),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u79 Z1596 79),(R u128 Z3188 128),(R u65 Z65 65)⟩,⟨(R Z507 u78 78),(R u101 Z1987 101),Z3566,(R Z507 u78 78)⟩,⟨Z954,(R u101 Z2316 101),Z3832,Z954⟩,⟨(R Z1232 u96 96),Z2767,Z4122,(R Z1232 u96 96)⟩⟩,⟨⟨Z150,Z1770,(R u128 (R u124 Z3295 124) 128),Z150⟩,⟨(R u79 Z555 79),Z2058,Z3656,(R u79 Z555 79)⟩,⟨Z992,Z2382,Z3882,Z992⟩,⟨(R (R Z1336 u92 92) u122 122),Z2824,Z4167,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1839 u44 44),Z3333,(R u79 Z331 79)⟩,⟨(R u14 Z683 14),(R (R Z2141 u44 44) u58 58),Z3719,(R u14 Z683 14)⟩,⟨(R u21 Z1078 21),(R Z2457 u44 44),(R (R Z4019 u32 32) u96 96),(R u21 Z1078 21)⟩,⟨(R (R Z1390 u92 92) u123 123),(R u128 Z2894 128),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩⟩,⟨⟨(R u14 Z460 14),(R u37 Z1906 37),Z3500,(R u14 Z460 14)⟩,⟨(R (R Z908 u17 17) u50 50),(R Z2222 u123 123),Z3769,(R (R Z908 u17 17) u50 50)⟩,⟨(R u85 Z1156 85),(R Z2615 u59 59),(R (R Z4068 u32 32) u96 96),(R u85 Z1156 85)⟩,⟨Z1507,(R u57 Z3106 57),Z1507,Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1533,(R u121 Z3138 121),(R u65 Z19 65)⟩,⟨(R u14 Z471 14),(R u101 Z1932 101),Z3514,(R u14 Z471 14)⟩,⟨(R u114 Z924 114),(R u124 (R u108 Z2261 108) 124),Z3791,(R u114 Z924 114)⟩,⟨(R u85 Z1168 85),Z2639,(R (R Z4077 u32 32) u96 96),(R u85 Z1168 85)⟩⟩,⟨⟨Z88,Z1723,(R (R Z3233 u59 59) u64 64),Z88⟩,⟨Z522,(R u101 Z2000 101),Z3578,Z522⟩,⟨Z969,Z2332,Z3861,Z969⟩,⟨(R u121 Z1268 121),(R u114 Z2792 114),Z4131,(R u121 Z1268 121)⟩⟩,⟨⟨Z159,(R Z1788 u33 33),(R u128 (R Z3314 u96 96) 128),Z159⟩,⟨(R Z587 u44 44),(R u57 Z2076 57),Z3668,(R Z587 u44 44)⟩,⟨(R (R Z1037 u92 92) u116 116),Z2390,(R (R Z3903 u32 32) u96 96),(R (R Z1037 u92 92) u116 116)⟩,⟨Z1341,Z2850,Z1341,Z1341⟩⟩,⟨⟨Z402,(R u108 Z1846 108),Z3432,Z402⟩,⟨(R u79 Z772 79),(R Z2168 u122 122),Z3737,(R u79 Z772 79)⟩,⟨(R u85 Z1104 85),(R u128 (R u108 Z2480 108) 128),Z4040,(R u85 Z1104 85)⟩,⟨(R u21 Z1449 21),(R u57 Z2925 57),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1566,(R Z3155 u117 117),(R u1 Z36 1)⟩,⟨Z475,(R u101 Z1941 101),Z3521,Z475⟩,⟨(R u114 Z929 114),(R u124 (R u108 Z2268 108) 124),Z3816,(R u114 Z929 114)⟩,⟨Z1195,(R (R Z2645 u116 116) u123 123),Z4107,Z1195⟩⟩,⟨⟨(R u65 Z117 65),(R u114 Z1752 114),(R u128 Z3240 128),(R u65 Z117 65)⟩,⟨Z541,Z2019,Z3613,Z541⟩,⟨Z980,(R u14 Z2342 14),Z3874,Z980⟩,⟨(R u121 Z1280 121),(R Z2803 u117 117),Z4139,(R u121 Z1280 121)⟩⟩,⟨⟨Z181,Z1808,Z3321,Z181⟩,⟨(R (R Z591 u28 28) u44 44),(R u121 Z2102 121),Z3708,(R (R Z591 u28 28) u44 44)⟩,⟨(R (R Z1041 u92 92) u116 116),(R u79 Z2424 79),Z3930,(R (R Z1041 u92 92) u116 116)⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z2858 u117 117),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z434 65),(R Z1867 u116 116),Z3437,(R u65 Z434 65)⟩,⟨(R u79 Z776 79),(R (R Z2193 u44 44) u59 59),Z3758,(R u79 Z776 79)⟩,⟨(R u85 Z1111 85),(R u114 Z2586 114),Z4053,(R u85 Z1111 85)⟩,⟨(R u85 Z1482 85),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u79 Z1591 79),(R Z3183 u58 58),(R u1 Z43 1)⟩,⟨Z495,(R u37 Z1974 37),Z3550,Z495⟩,⟨Z944,(R u37 Z2287 37),Z3828,Z944⟩,⟨Z1220,Z2666,Z4114,Z1220⟩⟩,⟨⟨(R u65 Z129 65),(R u114 Z1758 114),Z3252,(R u65 Z129 65)⟩,⟨(R u79 Z550 79),Z2029,Z3652,(R u79 Z550 79)⟩,⟨(R Z985 u81 81),Z2346,Z3879,(R Z985 u81 81)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2813,Z4153,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z191,Z1819,Z3327,Z191⟩,⟨(R (R Z644 u5 5) u15 15),Z2117,Z3715,(R (R Z644 u5 5) u15 15)⟩,⟨(R u85 Z1066 85),Z2435,Z3938,(R u85 Z1066 85)⟩,⟨Z1381,(R Z2884 u64 64),Z1381,Z1381⟩⟩,⟨⟨(R u65 Z449 65),(R u101 Z1895 101),Z3458,(R u65 Z449 65)⟩,⟨(R u79 Z808 79),(R u108 Z2200 108),Z3762,(R u79 Z808 79)⟩,⟨(R u21 Z1140 21),(R (R (R u114 Z2593 114) u116 116) u122 122),Z4063,(R u21 Z1140 21)⟩,⟨(R u85 Z1490 85),(R u121 Z2944 121),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1597,Z3193,(R u65 Z68 65)⟩,⟨Z512,(R u101 Z1995 101),Z3569,Z512⟩,⟨(R Z957 u17 17),(R u101 Z2317 101),Z3833,(R Z957 u17 17)⟩,⟨(R u57 Z1239 57),Z2768,Z4123,(R u57 Z1239 57)⟩⟩,⟨⟨Z151,Z1771,(R u128 (R u124 Z3296 124) 128),Z151⟩,⟨(R u79 Z557 79),Z2064,Z3660,(R u79 Z557 79)⟩,⟨Z999,Z2383,Z3883,Z999⟩,⟨(R (R Z1337 u92 92) u122 122),Z2837,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1840 u44 44),Z3337,(R u79 Z334 79)⟩,⟨(R u14 Z694 14),(R (R Z2143 u44 44) u58 58),Z3721,(R u14 Z694 14)⟩,⟨(R u21 Z1080 21),(R (R Z2458 u44 44) u64 64),Z4023,(R u21 Z1080 21)⟩,⟨(R (R Z1391 u92 92) u123 123),(R u128 Z2900 128),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨Z462,(R u37 Z1907 37),Z3505,Z462⟩,⟨Z920,(R u124 (R u108 Z2252 108) 124),Z3774,Z920⟩,⟨(R u85 Z1157 85),(R Z2616 u59 59),(R (R Z4069 u32 32) u96 96),(R u85 Z1157 85)⟩,⟨(R u14 Z1510 14),(R u57 Z3111 57),(R u14 Z1510 14),(R u14 Z1510 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1544,(R u121 Z3143 121),(R u65 Z21 65)⟩,⟨(R u14 Z472 14),(R u101 Z1934 101),Z3515,(R u14 Z472 14)⟩,⟨(R u114 Z925 114),(R u124 (R u108 Z2263 108) 124),Z3792,(R u114 Z925 114)⟩,⟨(R u85 Z1170 85),(R (R Z2641 u116 116) u123 123),(R (R Z4078 u32 32) u96 96),(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1727,(R (R Z3234 u59 59) u64 64),(R u1 Z90 1)⟩,⟨Z528,Z2011,Z3579,Z528⟩,⟨Z970,(R u14 Z2333 14),Z3866,Z970⟩,⟨(R u121 Z1271 121),(R u114 Z2796 114),Z4132,(R u121 Z1271 121)⟩⟩,⟨⟨Z160,Z1797,Z3317,Z160⟩,⟨(R (R Z588 u28 28) u44 44),(R u57 Z2080 57),Z3670,(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1038 u116 116),Z2394,(R (R Z3925 u32 32) u96 96),(R Z1038 u116 116)⟩,⟨Z1353,Z2851,Z1353,Z1353⟩⟩,⟨⟨Z404,Z1848,Z3433,Z404⟩,⟨(R u79 Z773 79),Z2170,Z3739,(R u79 Z773 79)⟩,⟨(R u85 Z1106 85),Z2488,Z4046,(R u85 Z1106 85)⟩,⟨(R u21 Z1467 21),(R u57 Z2926 57),(R u21 Z1467 21),(R u21 Z1467 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1571,Z3158,(R u1 Z37 1)⟩,⟨(R u14 Z478 14),(R u37 Z1960 37),Z3522,(R u14 Z478 14)⟩,⟨(R Z930 u81 81),(R u124 (R u108 Z2269 108) 124),Z3823,(R Z930 u81 81)⟩,⟨Z1201,Z2653,Z4110,Z1201⟩⟩,⟨⟨(R u65 Z118 65),(R u114 Z1754 114),(R u128 Z3241 128),(R u65 Z118 65)⟩,⟨(R u79 Z543 79),Z2022,Z3620,(R u79 Z543 79)⟩,⟨Z981,Z2343,Z3875,Z981⟩,⟨(R Z1282 u81 81),Z2806,Z4140,(R Z1282 u81 81)⟩⟩,⟨⟨Z183,Z1811,Z3322,Z183⟩,⟨(R u108 Z595 108),(R u121 Z2106 121),Z3710,(R u108 Z595 108)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u79 Z2427 79),Z3931,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2859,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z441 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3439,(R u65 Z441 65)⟩,⟨Z777,(R (R Z2194 u44 44) u59 59),Z3759,Z777⟩,⟨(R u21 Z1130 21),(R (R (R u114 Z2588 114) u116 116) u122 122),Z4056,(R u21 Z1130 21)⟩,⟨(R u85 Z1484 85),(R u121 Z2940 121),(R u85 Z1484 85),(R u85 Z1484 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1592,(R (R Z3184 u58 58) u64 64),(R u1 Z45 1)⟩,⟨Z499,Z1983,Z3563,Z499⟩,⟨Z945,(R u37 Z2296 37),Z3829,Z945⟩,⟨Z1221,(R (R Z2671 u50 50) u60 60),Z4115,Z1221⟩⟩,⟨⟨(R u65 Z130 65),(R Z1760 u97 97),(R Z3263 u123 123),(R u65 Z130 65)⟩,⟨(R u79 Z551 79),Z2030,Z3653,(R u79 Z551 79)⟩,⟨(R Z988 u81 81),(R u14 Z2348 14),Z3880,(R Z988 u81 81)⟩,⟨(R Z1313 u58 58),Z2814,Z4163,(R Z1313 u58 58)⟩⟩,⟨⟨(R Z270 u5 5),Z1822,Z3328,(R Z270 u5 5)⟩,⟨(R (R Z669 u69 69) u78 78),(R (R Z2138 u44 44) u58 58),Z3716,(R (R Z669 u69 69) u78 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2444,Z3939,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1384,(R Z2885 u64 64),Z1384,Z1384⟩⟩,⟨⟨(R u65 Z450 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3488,(R u65 Z450 65)⟩,⟨Z883,(R u108 Z2201 108),Z3763,Z883⟩,⟨(R u21 Z1142 21),Z2594,Z4064,(R u21 Z1142 21)⟩,⟨(R u85 Z1493 85),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u79 Z1598 79),(R u128 Z3199 128),(R u65 Z69 65)⟩,⟨Z515,(R u101 Z1996 101),Z3570,Z515⟩,⟨(R Z959 u17 17),(R u101 Z2320 101),Z3835,(R Z959 u17 17)⟩,⟨(R u57 Z1248 57),(R (R Z2776 u50 50) u53 53),Z4124,(R u57 Z1248 57)⟩⟩,⟨⟨Z155,Z1773,(R u128 (R u124 Z3301 124) 128),Z155⟩,⟨Z558,(R u57 Z2067 57),Z3661,Z558⟩,⟨(R Z1013 u28 28),Z2385,Z3884,(R Z1013 u28 28)⟩,⟨(R (R Z1338 u92 92) u122 122),Z2838,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R Z349 u69 69),(R Z1842 u44 44),Z3339,(R Z349 u69 69)⟩,⟨(R u14 Z697 14),(R u108 Z2145 108),Z3722,(R u14 Z697 14)⟩,⟨(R u21 Z1082 21),(R (R Z2460 u44 44) u64 64),Z4025,(R u21 Z1082 21)⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z2908 u116 116),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨Z463,(R u37 Z1908 37),Z3508,Z463⟩,⟨Z921,(R u124 (R u108 Z2255 108) 124),Z3784,Z921⟩,⟨(R u85 Z1159 85),(R Z2618 u59 59),(R (R Z4070 u32 32) u96 96),(R u85 Z1159 85)⟩,⟨Z1518,(R u57 Z3112 57),Z1518,Z1518⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1550 u78 78) u96 96),(R u121 Z3144 121),(R u65 Z25 65)⟩,⟨Z473,(R u101 Z1937 101),Z3517,Z473⟩,⟨(R u114 Z927 114),(R u124 (R u108 Z2265 108) 124),Z3795,(R u114 Z927 114)⟩,⟨(R u85 Z1171 85),(R (R Z2642 u116 116) u123 123),Z4103,(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1735 u33 33) u50 50),(R (R Z3236 u59 59) u64 64),(R u1 Z104 1)⟩,⟨Z532,Z2016,Z3610,Z532⟩,⟨Z971,Z2335,Z3868,Z971⟩,⟨(R u121 Z1274 121),(R u114 Z2797 114),Z4134,(R u121 Z1274 121)⟩⟩,⟨⟨Z161,Z1799,Z3318,Z161⟩,⟨(R (R Z589 u28 28) u44 44),(R u121 Z2096 121),Z3680,(R (R Z589 u28 28) u44 44)⟩,⟨(R (R Z1039 u92 92) u116 116),Z2399,Z3928,(R (R Z1039 u92 92) u116 116)⟩,⟨Z1358,(R Z2855 u117 117),Z1358,Z1358⟩⟩,⟨⟨Z405,(R u108 Z1853 108),Z3434,Z405⟩,⟨(R u79 Z774 79),Z2188,Z3752,(R u79 Z774 79)⟩,⟨(R u85 Z1107 85),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4048,(R u85 Z1107 85)⟩,⟨(R u85 Z1475 85),(R u57 Z2927 57),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1574 u15 15) u32 32),(R (R Z3179 u58 58) u64 64),(R u1 Z39 1)⟩,⟨Z479,(R u37 Z1969 37),Z3524,Z479⟩,⟨Z936,(R u108 Z2271 108),Z3826,Z936⟩,⟨(R Z1206 u32 32),Z2654,Z4112,(R Z1206 u32 32)⟩⟩,⟨⟨(R u65 Z126 65),(R u114 Z1755 114),(R u128 Z3245 128),(R u65 Z126 65)⟩,⟨(R u79 Z544 79),Z2025,Z3632,(R u79 Z544 79)⟩,⟨Z982,(R u14 Z2344 14),Z3876,Z982⟩,⟨Z1288,Z2811,Z4150,Z1288⟩⟩,⟨⟨Z187,(R Z1813 u97 97),Z3323,Z187⟩,⟨(R u108 Z604 108),(R u121 Z2109 121),Z3712,(R u108 Z604 108)⟩,⟨(R u85 Z1060 85),(R u79 Z2428 79),Z3933,(R u85 Z1060 85)⟩,⟨(R Z1367 u59 59),(R Z2880 u64 64),(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨(R u65 Z446 65),(R u101 Z1889 101),Z3446,(R u65 Z446 65)⟩,⟨(R u14 Z790 14),(R (R Z2195 u44 44) u59 59),Z3760,(R u14 Z790 14)⟩,⟨(R u21 Z1131 21),(R (R (R u114 Z2589 114) u116 116) u122 122),Z4058,(R u21 Z1131 21)⟩,⟨(R u85 Z1487 85),(R u121 Z2941 121),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u79 Z1595 79),(R u128 Z3186 128),(R u65 Z63 65)⟩,⟨Z505,(R u101 Z1985 101),Z3564,Z505⟩,⟨Z946,Z2299,Z3830,Z946⟩,⟨Z1227,Z2753,Z4120,Z1227⟩⟩,⟨⟨Z141,Z1765,(R u128 (R u124 Z3291 124) 128),Z141⟩,⟨Z554,Z2031,Z3654,Z554⟩,⟨Z989,(R Z2379 u78 78),Z3881,Z989⟩,⟨Z1319,Z2823,Z4164,Z1319⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1834,Z3331,(R (R Z298 u69 69) u78 78)⟩,⟨(R u14 Z677 14),(R (R Z2140 u44 44) u58 58),Z3718,(R u14 Z677 14)⟩,⟨(R u21 Z1077 21),(R (R Z2456 u44 44) u64 64),Z4017,(R u21 Z1077 21)⟩,⟨(R (R Z1389 u92 92) u123 123),(R u128 Z2887 128),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩⟩,⟨⟨Z459,Z1905,Z3495,Z459⟩,⟨(R (R Z906 u17 17) u50 50),(R u108 Z2205 108),Z3764,(R (R Z906 u17 17) u50 50)⟩,⟨(R u21 Z1144 21),Z2613,(R (R Z4067 u32 32) u96 96),(R u21 Z1144 21)⟩,⟨Z1500,Z3105,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1601 u96 96),Z3211,(R u65 Z70 65)⟩,⟨Z516,(R u101 Z1997 101),Z3572,Z516⟩,⟨Z967,(R u101 Z2322 101),Z3840,Z967⟩,⟨(R u57 Z1251 57),(R (R Z2778 u50 50) u53 53),Z4126,(R u57 Z1251 57)⟩⟩,⟨⟨Z156,Z1774,(R u128 (R u124 Z3302 124) 128),Z156⟩,⟨Z565,(R u57 Z2070 57),Z3663,Z565⟩,⟨(R Z1014 u28 28),Z2387,Z3885,(R Z1014 u28 28)⟩,⟨(R Z1339 u122 122),Z2839,(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨Z387,(R Z1843 u44 44),Z3341,Z387⟩,⟨(R u79 Z755 79),Z2152,Z3724,(R u79 Z755 79)⟩,⟨(R u21 Z1085 21),(R (R Z2461 u44 44) u64 64),(R (R Z4035 u32 32) u96 96),(R u21 Z1085 21)⟩,⟨(R Z1393 u123 123),(R u57 Z2923 57),(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨Z469,(R u37 Z1910 37),Z3510,Z469⟩,⟨(R u114 Z922 114),(R u124 (R u108 Z2257 108) 124),Z3787,(R u114 Z922 114)⟩,⟨(R u85 Z1166 85),(R Z2619 u59 59),(R (R Z4072 u32 32) u96 96),(R u85 Z1166 85)⟩,⟨(R u14 Z1519 14),(R u57 Z3118 57),(R u14 Z1519 14),(R u14 Z1519 14)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
