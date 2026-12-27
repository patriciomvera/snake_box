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
private def s2614025 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 132503030800529) (lf 14564384981) (lf 3260675)) (node (lf 927837190414786694) (lf 68723570810925) (lf 69825364418639) (lf 3342661)) (node (lf 1261025489527685128) (lf 12101424440460528091144) (lf 68727060930637) (lf 3219847)) (node (lf 1035923583082487942) (lf 123709085573321) (lf 2105561) (lf 139652204838996))) (node (node (lf 13221568645) (lf 11363464594523139899412) (lf 6376104027) (lf 3375385)) (node (lf 14161240211) (lf 17114325179) (lf 14967038159) (lf 3375445)) (node (lf 10805764239) (lf 972891882211803272) (lf 62129856897071) (lf 1179664)) (node (lf 163831125229612) (lf 1728595) (lf 1711436586065690684) (lf 163831125229612))) (node (node (lf 13356032135) (lf 1396146124410372118) (lf 1810525) (lf 3309863)) (node (lf 117108257235091) (lf 13490495621) (lf 9445746397716005191888) (lf 3244383)) (node (lf 1351717) (lf 15906480325) (lf 1144046262788145326) (lf 1376296)) (node (lf 15906218149) (lf 1531270608053633044) (lf 1720444884832075870) (lf 15906218149))) (node (node (lf 110510650499205) (lf 1531963) (lf 139103053766869) (lf 3424565)) (node (lf 10268893331) (lf 113812943986823) (lf 13208364209916567371846) (lf 3178861)) (node (lf 30239321546759) (lf 16040714439) (lf 9445818464107209818288) (lf 1835104)) (node (lf 12819226791) (lf 1540278906820018198) (lf 17249067261) (lf 12819226791)))) (node (node (node (lf 9798992004) (lf 3959857203) (lf 14564384969) (lf 3416479)) (node (lf 7674638256168252850316) (lf 139100905971885) (lf 140202833862875) (lf 3424585)) (node (lf 10268893321) (lf 114912455614661) (lf 16980517101) (lf 3441021)) (node (lf 57727112241161) (lf 123709085556937) (lf 8389615675) (lf 126458870415456))) (node (node (lf 13221798021) (lf 11363464594523139899412) (lf 8255135771) (lf 3490073)) (node (lf 46730922074131) (lf 17114325167) (lf 1843297) (lf 3490133)) (node (lf 999903581619568782) (lf 1794255) (lf 69826438291503) (lf 123154966773776)) (node (lf 12483674284) (lf 6107619411) (lf 141304224768237) (lf 12483674284))) (node (node (lf 40134925950983) (lf 12282388647) (lf 8389369947) (lf 3457321)) (node (lf 810731505810817156) (lf 954875284611965060) (lf 9445746397715736690848) (lf 3440993)) (node (lf 1315079681447600132) (lf 1695823) (lf 13577312605488510992464) (lf 117659824472116)) (node (lf 8707709976289488437388) (lf 119311307530437) (lf 14093884496544365527102) (lf 8707709976289488437388))) (node (node (lf 6198790635083801870468) (lf 12819341499) (lf 139103053717709) (lf 3359031)) (node (lf 14429659287) (lf 127008023109831) (lf 127008828350631) (lf 3375473)) (node (lf 56628540137479) (lf 1712209) (lf 1007699) (lf 2080894)) (node (lf 16040452239) (lf 122610110881991) (lf 17249067233) (lf 16040452239)))) (node (node (node (lf 2483101701) (lf 12550840499) (lf 15101272277) (lf 3522821)) (node (lf 1812111379) (lf 138551150149804) (lf 15101321431) (lf 3162443)) (node (lf 1269787) (lf 114912455614601) (lf 139104396091565) (lf 3383707)) (node (lf 10920940892388331929608) (lf 123709085556881) (lf 16980599003) (lf 131956831289446))) (node (node (lf 4764917767) (lf 12685058213) (lf 16846135515) (lf 3440925)) (node (lf 3556974613) (lf 46734143692805) (lf 12986944728738600452128) (lf 3424599)) (node (lf 2214797329) (lf 7315529805) (lf 132507192058031) (lf 1245208)) (node (lf 4094009381) (lf 14295916691) (lf 1153060609606910172) (lf 4094009381))) (node (node (lf 40133852274697) (lf 855784546461073558) (lf 68725987057741) (lf 3195179)) (node (lf 30238247673875) (lf 56630687899719) (lf 1892579) (lf 3539297)) (node (lf 11342749829) (lf 5302181903) (lf 13577312604388730732592) (lf 116560447045686)) (node (lf 7449485359) (lf 990910679573217476) (lf 141304358887647) (lf 7449485359))) (node (node (lf 112161729912964) (lf 16845889723) (lf 1135030266232471756) (lf 3506487)) (node (lf 14429642887) (lf 1035941177416278150) (lf 127008761233574) (lf 3482023)) (node (lf 127005338443943) (lf 53331750412305) (lf 679987) (lf 131954818023496)) (node (lf 26941055115281) (lf 122609976533143) (lf 141304224686305) (lf 26941055115281)))) (node (node (node (lf 4630814725) (lf 12550824083) (lf 15101272265) (lf 3178765)) (node (lf 12013707411) (lf 1432179320012849198) (lf 140202699612375) (lf 3342667)) (node (lf 6241624091) (lf 7969930299079227113608) (lf 1135039063399170220) (lf 3506559)) (node (lf 11342766217) (lf 132506252353681) (lf 16846119099) (lf 139654083887216))) (node (node (lf 11208351879) (lf 34638307680279) (lf 14967070875) (lf 3227941)) (node (lf 46732801155093) (lf 13758963909) (lf 123710025179297) (lf 3391835)) (node (lf 10805780625) (lf 14027432133) (lf 140203773452463) (lf 126454038577176)) (node (lf 11879686309) (lf 981902380739747986) (lf 1153060608667254972) (lf 11879686309))) (node (node (lf 110510650499207) (lf 1482921) (lf 8389369941) (lf 3326251)) (node (lf 47832447000599) (lf 56630687883271) (lf 15168209060) (lf 3408231)) (node (lf 810742502202318980) (lf 14966989007) (lf 141303419347153) (lf 139650191573046)) (node (lf 11879702695) (lf 1761367) (lf 1153061709118554302) (lf 11879702695))) (node (node (lf 13892722831) (lf 1548349) (lf 53332690001999) (lf 3350935)) (node (lf 18143619768341) (lf 40136939708425) (lf 62129454243881) (lf 3506547)) (node (lf 127005875364007) (lf 53331750363153) (lf 2056371) (lf 123159530176596)) (node (lf 132503030849681) (lf 999917878962077846) (lf 3187075) (lf 132503030849681))))) (node (node (node (node (lf 1106053) (lf 1080961229026328744) (lf 123709622509769) (lf 3293443)) (node (lf 6493974569610265067656) (lf 8389107765) (lf 12913288357932669026382) (lf 3227975)) (node (lf 1261025489527668744) (lf 12101532526851584983048) (lf 68727060930605) (lf 3375485)) (node (lf 1384489) (lf 132505178595529) (lf 2097368) (lf 123159664394326))) (node (node (lf 13221601413) (lf 1387141674136125476) (lf 6241869851) (lf 3408153)) (node (lf 7748434236364146507923) (lf 12819292335) (lf 17114587351) (lf 3391829)) (node (lf 14966595727) (lf 181425459019852) (lf 69826572574799) (lf 109960827043856)) (node (lf 1433773) (lf 5839167571) (lf 1711436586065559612) (lf 1433773))) (node (node (lf 1122313) (lf 1396149973036613654) (lf 53332555817045) (lf 3375401)) (node (lf 117110136283283) (lf 14295867589) (lf 8302034753247350751392) (lf 3318163)) (node (lf 29140078370853) (lf 13758931085) (lf 1144045712428351662) (lf 116559507521576)) (node (lf 12684992653) (lf 12544200348022960848916) (lf 1720444884832075838) (lf 12684992653))) (node (node (lf 110511187370117) (lf 4228358203) (lf 123709890928845) (lf 3473717)) (node (lf 118207768879251) (lf 127008023060679) (lf 13208364209916567371814) (lf 3309933)) (node (lf 56628540153895) (lf 13893165199) (lf 1153054011731607728) (lf 1884262)) (node (lf 11745419407) (lf 1540282755446259734) (lf 141304359002353) (lf 11745419407)))) (node (node (node (lf 1089541) (lf 3557187603) (lf 119311441666201) (lf 3449251)) (node (lf 7674638256168252850312) (lf 103916332548268) (lf 15101321435) (lf 3457353)) (node (lf 10805780629) (lf 119310502125765) (lf 16175177933) (lf 3506557)) (node (lf 57727112224777) (lf 132505178579145) (lf 8523833435) (lf 131956428636256))) (node (node (lf 1105927) (lf 1387141674136010772) (lf 104576584825608357357961242) (lf 3522841)) (node (lf 3556941843) (lf 1144019321196298414) (lf 53332690051105) (lf 3539285)) (node (lf 999903581619536014) (lf 14631420108) (lf 13503521126143398363182) (lf 126453501706256)) (node (lf 3288703013) (lf 5839151123) (lf 141304224768221) (lf 3288703013))) (node (node (lf 22541666164741) (lf 12819292327) (lf 53332555767885) (lf 3506473)) (node (lf 954862087250813074) (lf 1630279) (lf 9445746396616225063072) (lf 3473761)) (node (lf 95119098552453) (lf 6376005711) (lf 13577312605488510992432) (lf 139650057355316)) (node (lf 1433647) (lf 121510330785989) (lf 141304358985967) (lf 1433647))) (node (node (lf 7379454313395251101828) (lf 12685107355) (lf 1135030266232520916) (lf 3408183)) (node (lf 118207768879239) (lf 127007486173319) (lf 131407143297191) (lf 3408241)) (node (lf 10846928735012546469894) (lf 53331750412361) (lf 1007667) (lf 116561655005256)) (node (lf 1450033) (lf 119311441649815) (lf 141304358904033) (lf 1450033)))) (node (node (node (lf 4630585349) (lf 12148170899) (lf 14564368585) (lf 3547567)) (node (lf 1812127763) (lf 1564735) (lf 140202833862863) (lf 3195211)) (node (lf 1270064576834265106) (lf 119310502125705) (lf 16980484301) (lf 3408255)) (node (lf 10920940892388331913224) (lf 132506252353737) (lf 16980598971) (lf 138553901154406))) (node (node (lf 10134560903) (lf 12148056213) (lf 14832853147) (lf 3490077)) (node (lf 5704458261) (lf 1459208065542299652) (lf 1585320401457348640) (lf 3473751)) (node (lf 6509830169) (lf 6241755205) (lf 140203907735759) (lf 109961363914776)) (node (lf 3020201997) (lf 14698602707) (lf 1153060609606910140) (lf 3020201997))) (node (node (lf 40134926016521) (lf 1499317) (lf 6510321741) (lf 3244331)) (node (lf 47830433718291) (lf 47833655336967) (lf 15906414757) (lf 3228003)) (node (lf 12148121765) (lf 7449731087) (lf 141303419363565) (lf 123157516910646)) (node (lf 4228243495) (lf 990910679573217428) (lf 141304358887615) (lf 4228243495))) (node (node (lf 9731956871) (lf 12550824091) (lf 1826911) (lf 3522871)) (node (lf 14429905047) (lf 1035945575865442438) (lf 130857387475110) (lf 3539313)) (node (lf 127005875314855) (lf 53331750395977) (lf 1666398938913718322) (lf 138551887888456)) (node (lf 62125695672361) (lf 999917878962176198) (lf 17248952545) (lf 62125695672361)))) (node (node (node (lf 78582687194285503361908741) (lf 837769598330101906) (lf 15101272217) (lf 3326221)) (node (lf 12013723795) (lf 1432213954964701230) (lf 14967070935) (lf 3359055)) (node (lf 6241394701) (lf 936859236700815496) (lf 1957999) (lf 3539327)) (node (lf 11342749833) (lf 8855446076609906966728) (lf 1144052860663316666) (lf 139654889193596))) (node (node (lf 13355835527) (lf 34638307581975) (lf 14698569883) (lf 3309861)) (node (lf 3556941829) (lf 112713432342661) (lf 123709890961617) (lf 3440987)) (node (lf 15100813465) (lf 14832771277) (lf 131407143362735) (lf 131951596797976)) (node (lf 12685025453) (lf 1744981) (lf 2089087) (lf 12685025453))) (node (node (lf 110511187370119) (lf 1482905) (lf 8389369933) (lf 3309873)) (node (lf 47832446984211) (lf 12027736546106405347334) (lf 129757540286628) (lf 3424615)) (node (lf 1368103) (lf 16040730831) (lf 1153054011731837136) (lf 1638472)) (node (lf 12819243183) (lf 52232641372183) (lf 1153061709118423230) (lf 12819243183))) (node (node (lf 11745222791) (lf 4094124085) (lf 69825498701911) (lf 3547567)) (node (lf 13745439023113) (lf 44535120437257) (lf 57731273269289) (lf 3252619)) (node (lf 127005338427527) (lf 62127843385361) (lf 1859795) (lf 126458065109076)) (node (lf 97318390276241) (lf 999917328870719638) (lf 3195139) (lf 97318390276241))))) (node (node (node (node (lf 1204357) (lf 1466419) (lf 15101272279) (lf 3326211)) (node (lf 7674566190327676371080) (lf 8389107757) (lf 12913288357382577635406) (lf 3375433)) (node (lf 10268893333) (lf 12101532530700077023240) (lf 1639371844329504812) (lf 3391869)) (node (lf 22542605918217) (lf 114912858284177) (lf 2056315) (lf 126458199326806))) (node (node (lf 11074183301) (lf 1387141674136125460) (lf 6376087635) (lf 3424537)) (node (lf 1220629) (lf 140200551833775) (lf 17114587343) (lf 3424597)) (node (lf 855771900466610318) (lf 1695949) (lf 69826572574767) (lf 116557896908816)) (node (lf 1532077) (lf 6107603027) (lf 14020088513050138345532) (lf 1532077))) (node (node (lf 22541666164743) (lf 11437260579116744491030) (lf 68725987057755) (lf 3408169)) (node (lf 117108257235077) (lf 13758931077) (lf 9445746397716005191840) (lf 3375457)) (node (lf 29139809902597) (lf 15906611405) (lf 1974385) (lf 1474612)) (node (lf 15906349229) (lf 1531274456545656852) (lf 1720444884831944766) (lf 15906349229))) (node (node (lf 110512261111941) (lf 8254890043) (lf 139103322218709) (lf 3506485)) (node (lf 10268893319) (lf 118210990497927) (lf 13208337187768711561254) (lf 3285391)) (node (lf 56627600613383) (lf 16040845519) (lf 1153054011597390000) (lf 1966192)) (node (lf 16040452263) (lf 122610110882003) (lf 141304359002337) (lf 16040452263)))) (node (node (node (lf 872488965) (lf 3959873587) (lf 14564384921) (lf 3482023)) (node (lf 7674638256168252833928) (lf 138551150198964) (lf 123710025162959) (lf 3490121)) (node (lf 14563942553) (lf 110514274869385) (lf 16175177901) (lf 3539325)) (node (lf 10920940892388331929636) (lf 114912724066449) (lf 8523833403) (lf 138553498501216))) (node (node (lf 1543577607) (lf 12148170917) (lf 14967087323) (lf 3277083)) (node (lf 46732801122323) (lf 1613893) (lf 53332555735073) (lf 3359063)) (node (lf 999903581216882830) (lf 1679437) (lf 140203907735783) (lf 139647641436176)) (node (lf 4094042157) (lf 14430150867) (lf 139105067180253) (lf 4094042157))) (node (node (lf 40133852209157) (lf 12819292311) (lf 68725987057749) (lf 3522857)) (node (lf 954862087250813060) (lf 47834058006599) (lf 1859683) (lf 3490145)) (node (lf 11611218085) (lf 7449747535) (lf 111225344864161882050265136) (lf 1490998)) (node (lf 3288719399) (lf 117112149942421) (lf 141304358985951) (lf 3288719399))) (node (node (lf 7379454317793297612932) (lf 12819325107) (lf 1135030266232520908) (lf 3424567)) (node (lf 14429642899) (lf 127008023044231) (lf 130857387704518) (lf 3441009)) (node (lf 10847144907794660253702) (lf 62127843434569) (lf 811091) (lf 123158724870216)) (node (lf 26941189333009) (lf 122609976631495) (lf 17249050865) (lf 26941189333009)))) (node (node (node (lf 2483134469) (lf 12550856883) (lf 119311307448473) (lf 3383707)) (node (lf 82814444134824463330082835) (lf 69823216705591) (lf 15101321423) (lf 3244363)) (node (lf 119859250946194) (lf 119311039013061) (lf 16980484269) (lf 3441023)) (node (lf 11342766245) (lf 123709085524113) (lf 17114816731) (lf 139653412798566))) (node (node (lf 11208302727) (lf 846776247694688404) (lf 14967070931) (lf 3522845)) (node (lf 29138736029701) (lf 1459212463857246212) (lf 1585320401457250336) (lf 3490135)) (node (lf 6509830161) (lf 5167947789) (lf 140203907735727) (lf 116558433779736)) (node (lf 7315234853) (lf 14430134419) (lf 1153060609606779068) (lf 7315234853))) (node (node (lf 40134926082057) (lf 1499305) (lf 8389402717) (lf 3260715)) (node (lf 30238247673863) (lf 56629748359175) (lf 15839543492) (lf 3342691)) (node (lf 11611185285) (lf 100949364644900102929432590) (lf 132507192107217) (lf 126456051843126)) (node (lf 7449468967) (lf 972894631594852500) (lf 140204578824383) (lf 7449468967))) (node (node (lf 113809185431687) (lf 16845856923) (lf 53332690034775) (lf 3211583)) (node (lf 118209782145159) (lf 1646665) (lf 1071983720075411622) (lf 3359091)) (node (lf 127004935774343) (lf 62128917192781) (lf 2056419) (lf 139651399532616)) (node (lf 62125695639569) (lf 999917878962176150) (lf 1157564759124345056) (lf 62125695639569)))) (node (node (node (lf 10000343173) (lf 1482805) (lf 14564270233) (lf 3391763)) (node (lf 14161207443) (lf 12819325111) (lf 17114587355) (lf 3178833)) (node (lf 10478164998020239933460) (lf 972888033719779464) (lf 69826572574823) (lf 83572547584016)) (node (lf 792726454291169416) (lf 8855378520966094717072) (lf 2072701) (lf 792726454291169416))) (node (node (lf 11208417415) (lf 1396149973036711974) (lf 16846119067) (lf 3211559)) (node (lf 5704687637) (lf 14295834821) (lf 141302345474209) (lf 3490139)) (node (lf 15100813457) (lf 15906513101) (lf 1144046262788341966) (lf 138548666662936)) (node (lf 15906250925) (lf 1531274456545771588) (lf 69827243532351) (lf 15906250925))) (node (node (lf 110512261111943) (lf 1384601) (lf 123709890978005) (lf 3375413)) (node (lf 47832446984199) (lf 118211393167559) (lf 15839297700) (lf 3457383)) (node (lf 30239724216359) (lf 14027448463) (lf 1153054011731837104) (lf 1736788)) (node (lf 11879702671) (lf 1540282755446358086) (lf 1153061708313116862) (lf 11879702671))) (node (node (lf 13892706439) (lf 68723570860085) (lf 69825498701903) (lf 3178821)) (node (lf 1261025489527685140) (lf 57729259970569) (lf 62129453998121) (lf 3449251)) (node (lf 127005875298439) (lf 62128917192721) (lf 1728691) (lf 131955623329876)) (node (lf 132503030833321) (lf 123709622509781) (lf 3227907) (lf 132503030833321))))) (node (node (node (node (lf 1204359) (lf 3691421747) (lf 123709622509721) (lf 3350935)) (node (lf 7674638247921714299016) (lf 139100906021045) (lf 123710025195735) (lf 3408201)) (node (lf 10805780631) (lf 12101532530700077006856) (lf 1639378441399271468) (lf 3416479)) (node (lf 26940786663433) (lf 123709085573265) (lf 8523849851) (lf 131955757547606))) (node (node (lf 13221666949) (lf 1387137825643986964) (lf 6376087579) (lf 3473689)) (node (lf 29138736029715) (lf 17114325175) (lf 9371954918371161194702) (lf 3473749)) (node (lf 999887088542466190) (lf 1794253) (lf 69826438291535) (lf 117657408552976)) (node (lf 1532079) (lf 5704933395) (lf 1711436585126035516) (lf 1532079))) (node (node (lf 40133852209159) (lf 12819292339) (lf 6510321755) (lf 3424553)) (node (lf 117110136283269) (lf 14295801989) (lf 9445746397716005126304) (lf 3408225)) (node (lf 1315075283132653572) (lf 15906480269) (lf 62129856946257) (lf 109963242962996)) (node (lf 15906218125) (lf 121510599237843) (lf 1720444884026638398) (lf 15906218125))) (node (node (lf 110511187435657) (lf 8254873627) (lf 139103322218701) (lf 3522869)) (node (lf 12282175639) (lf 127007083520135) (lf 13208364209916567142438) (lf 3342703)) (node (lf 56628540203047) (lf 16040714383) (lf 1007715) (lf 2064508)) (node (lf 16040583343) (lf 119311441748167) (lf 17249067249) (lf 16040583343)))) (node (node (node (lf 1409359877) (lf 3691405331) (lf 123709622493385) (lf 3514795)) (node (lf 1204243) (lf 138551150198956) (lf 140202833862871) (lf 3539273)) (node (lf 7969714099905612644488) (lf 119311039013063) (lf 139104396091597) (lf 3359103)) (node (lf 10920940888539839889416) (lf 132506252353741) (lf 17114833147) (lf 139653010145376))) (node (node (lf 2617434119) (lf 12148170901) (lf 14832853203) (lf 3375389)) (node (lf 1677893637) (lf 46734412161093) (lf 1585320401457348688) (lf 3408215)) (node (lf 1318945) (lf 5436448837) (lf 132507192058063) (lf 100065759117336)) (node (lf 7315267629) (lf 14698586323) (lf 141304224653533) (lf 7315267629))) (node (node (lf 22541666230281) (lf 12282290327) (lf 6510321749) (lf 3162411)) (node (lf 1237015) (lf 56630151028807) (lf 23757373539) (lf 3514795)) (node (lf 12148088997) (lf 6375989319) (lf 13577312605488242360368) (lf 109963377180726)) (node (lf 4228259887) (lf 121510599237829) (lf 141304358985919) (lf 4228259887))) (node (node (lf 9887797121270329483268) (lf 12819325083) (lf 1135028616763703500) (lf 3473719)) (node (lf 118209782145171) (lf 963883583378350214) (lf 130857387704486) (lf 3457393)) (node (lf 10847144912193109417990) (lf 62128917192783) (lf 811059) (lf 126457259802696)) (node (lf 62125695688745) (lf 118211661586583) (lf 17249050849) (lf 62125695688745)))) (node (node (node (lf 2483200005) (lf 12282388627) (lf 14564368537) (lf 3178761)) (node (lf 10134659219) (lf 69823216672815) (lf 17114603743) (lf 3293515)) (node (lf 4093861909) (lf 972891882211819716) (lf 15906480301) (lf 3473791)) (node (lf 11879653543) (lf 132505178546321) (lf 17114816699) (lf 138554572243056))) (node (node (lf 13355786375) (lf 1499191) (lf 16846151899) (lf 3178789)) (node (lf 46730922074117) (lf 117111747322053) (lf 1585320401323032608) (lf 3539287)) (node (lf 53328528744465) (lf 7315496973) (lf 140203773452495) (lf 123155503644696)) (node (lf 7315365933) (lf 14698569875) (lf 1139548160517701820) (lf 7315365933))) (node (node (lf 79791760533807327459983364) (lf 1499289) (lf 68725718556749) (lf 3309867)) (node (lf 47830433718279) (lf 56630687948871) (lf 15839543460) (lf 3359079)) (node (lf 12148056197) (lf 14027448519) (lf 141303419363537) (lf 131953610063926)) (node (lf 7449600047) (lf 990910679573102740) (lf 1153061709118554334) (lf 7449600047))) (node (node (lf 11745239183) (lf 9224227824150620029082) (lf 69825498701915) (lf 3277119)) (node (lf 1253401) (lf 44535120453701) (lf 62129454243913) (lf 3391859)) (node (lf 100617059360903) (lf 62128917192777) (lf 2056403) (lf 117661971955796)) (node (lf 11216124826914795126800) (lf 972895731106496662) (lf 3162371) (lf 11216124826914795126800)))) (node (node (node (lf 11074084997) (lf 33538661720085) (lf 8265118743802991411352) (lf 3277079)) (node (lf 12013756563) (lf 140200551866551) (lf 140202699579599) (lf 3293521)) (node (lf 10478164998020239884300) (lf 972891882211819656) (lf 62129856897103) (lf 100065222246416)) (node (lf 483373) (lf 8855446076609906966672) (lf 1711436586065690716) (lf 483373))) (node (node (lf 13355901063) (lf 1396149973036711958) (lf 9224371956933029675162) (lf 3227943)) (node (lf 46732801122309) (lf 117111478853765) (lf 123709622460577) (lf 3211615)) (node (lf 123156108083344) (lf 14832738501) (lf 1080995317645164718) (lf 139648178307096)) (node (lf 12684992677) (lf 1531274456545771540) (lf 69826438225983) (lf 12684992677))) (node (node (lf 84122371432581) (lf 100067639099544) (lf 139103322218715) (lf 3391797)) (node (lf 10256777044238822162438) (lf 127007486189767) (lf 1892455) (lf 3539303)) (node (lf 56628003282983) (lf 14966972615) (lf 1085498367919390896) (lf 1753174)) (node (lf 16040468655) (lf 1540282755446358038) (lf 1148555359906676926) (lf 16040468655))) (node (node (lf 13892968591) (lf 4094074925) (lf 69825364451415) (lf 3227973)) (node (lf 1261021641035644936) (lf 12101532530700077023300) (lf 1941613) (lf 3187075)) (node (lf 819750800968704134) (lf 101553901283135817486237712) (lf 137454121795762) (lf 138552693194836)) (node (lf 132503030833297) (lf 119311441764553) (lf 3252619) (lf 132503030833297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf723cec2d107b9 0x1b223cfc2d708f2 0x12cc312c6250dfa 0x1e8e2c385c48f43) (w 0xef23d2c3a307bd 0x17123d3c59f0ad2 0x18c00447a98ad2 0x1ab41f147ab80b6)) (q (w 0x4043d6c6210c2a 0x81c05c82248f5f 0x1ece24f83f28f63 0x1a143dac7110d59) (w 0x13942b782408f6f 0x183430786dd0ce2 0x58c1f186b30d6a 0x19a2306c2d109f6))) (q (q (w 0x1eee31087b98e22 0x1ef610380fd047e 0x1c1c38247bf8172 0x8f23e1c6c70f83) (w 0x51c0d0829702ba 0x17e42ff86370ca6 0x1f1600085f70bfa 0x170a3e3c0d901f9)) (q (w 0x1d404347c98a3a 0x175a03ac32b00e2 0x14242d847cb8aee 0x18823e7c5910f9b) (w 0x15ac11f47d18f6a 0x183c38a86710b8a 0x1f4e35886b50c16 0x16c23eac57107bd)))) (q (q (q (w 0xe8c1df47d78b1e 0x1f6e07483f48fb3 0xfe23eec7110e1d 0xf523efc48d05ba) (w 0x1baa3f0c0c7057e 0x1f8e2a4859f0f82 0x1d023f2c0b10449 0x17843eb47e784ba)) (q (w 0x1fae2f787608fd3 0x104c3ae47ed8ece 0x1daa3f8c75b0fdf 0x1cd23f9c417083a) (w 0x1fce3f987330826 0x1ab43fac7110d41 0x198437e86308fef 0x886110811f0ff3))) (q (q (w 0x1da43fdc5e10ecd 0x1a4e38086928ffb 0x1c3c3ffc7110d89 0x15ca401c4b51003) (w 0x160a37ac6150dea 0x1bf433048058bc2 0x1b7437886b2900f 0x202e3dc865c9013)) (q (w 0x1b1c406c7070d45 0x1ffe3ff86ac901f 0xb8c278481187ba 0x1b3636786cc9027) (w 0x99e21482670225 0x1a92214c7e70e61 0xf0c31888158dfa 0x12441fa43c3823e))))) (q (q (q (q (w 0x20662b485c0902f 0x1c1c363481b87ba 0x207e15b83d0903b 0xfe2410c58f0b65) (w 0x2096251882385ca 0x108e21384230961 0x1d9a213c207044d 0x161c3b288278bda)) (q (w 0x20a62e385c50a3a 0x20ae36b87110dd1 0x18ca416c5090b71 0x1b1425a46338c1e) (w 0x195c3618696905f 0x22418c1a10646 0xd4c40d48338186 0x181c32c435186a2))) (q (q (w 0x128c3ed43538342 0xc7419c831e8cb3 0x206e383865e8fb7 0x1aa441ac6cf0cc9) (w 0x20e61e08227106f 0x6a241dc80f096d 0x20ec1e2429f853e 0x20fe36786a8907b)) (q (w 0x1b5a420c49107f1 0x164421f48438e22 0x211e284855c908b 0x132232bc6570341) (w 0xcaa424c13b092e 0x1382425c42d067e 0x47a426c6150dae 0x201c384484f88aa)))) (q (q (q (w 0xa0c2d1822510a3 0x168a429c0b108aa 0x215e115885590a2 0xcaa419c0c71065) (w 0x11542d148598586 0xc8400f823490b7 0xf5c234833b051e 0xec41958009056e)) (q (w 0x15fa42ec57d075e 0x2419582130862 0xf541e982bf056e 0x68c0d3883310ba) (w 0x217612c825302fe 0xadc190833b07ad 0xebc1d8832b0f56 0x218615e83d490bf))) (q (q (w 0x304004485f90be 0x217e42f8863818a 0xc82432c4ff09ad 0xf52433c3690086) (w 0x212c1e94869858e 0x218e431884b87aa 0x69c21b85cd0b35 0x24063886890d7)) (q (w 0xfd2434c3ad01da 0x177a436c3ad10c6 0x21be25186590aee 0xce4438c33d09a9) (w 0x16ac2bf439b8736 0x41407183d30436 0xf42439c3ad10da 0x21de19588758586)))))) (q (q (q (q (q (w 0x10e425348798b56 0x496095812506be 0x10e602082df10bd 0xcaa42fc2bd09b1) (w 0x16642bf487b875e 0x21fe309870c90fb 0xa0c22a88550445 0x2176209885c9103)) (q (w 0x8aa441c5710449 0x25c00448858cbe 0x2226124825e910f 0x222e34282ad05fd) (w 0x1c54446c6fd0d61 0x1bf4344488f87ba 0xc14449c6c91123 0x168244bc4b5112b))) (q (q (w 0x21fe432867310fe 0x19b244cc58f0bad 0x8f4336c7150dfa 0x1a24182489b8b8a) (w 0x14c38e489d8c16 0x227e37d85fc8e3b 0x1352450c0010ca6 0x1462451c4ff055a)) (q (w 0x229626a84d90382 0x191a453c2890351 0x229a323c6ed0dfa 0x227c34a48a7850e) (w 0x168a44fc3230002 0x168a454c6090e0a 0x22b625b88ab8f86 0x22be30a86690481)))) (q (q (q (w 0xf72458c2c71149 0x13fc26a48b388f6 0xef4451859e916b 0x1a8c38386869147) (w 0x22e60de84d6916f 0x135a45dc51309a9 0x164c2bf48bd8a26 0x240d488bf8432)) (q (w 0x135426b82c5029a 0x81c11e48c18a26 0x231640085c49187 0x4ac093826f0555) (w 0x181630386048557 0x17d410d85950afd 0xb240028519034a 0x96419588a50766))) (q (q (w 0xd040ca84d88c0f 0x167a303c4a90c0e 0x6fc0d4486590ca 0x232610a857e918f) (w 0x232e30486c70965 0x19c4466c6cf0d69 0x23460308320919f 0xace2fc867d0565)) (q (w 0x2222469c3230d22 0x10ec2bf4889845a 0x235e0a084d891ab 0xefa46cc5910afd) (w 0x167a46dc44f017a 0xab426c48b5916a 0x12dc40e865e91bb 0xddc25a481d844a))))) (q (q (q (q (w 0x1f0e3e184b691bf 0x12ca470c1830851 0x9643a248119022 0x1040f0817f11c7) (w 0x239e40784b291cb 0x185433482931185 0x1d7a474c74d0d42 0x113447483bf0746)) (q (w 0xfa42c148e98172 0x56c47288e911d7 0x197c09b88ca91cb 0x15c41d182270e4e) (w 0x167a393c0b9089a 0xefc352860b0e12 0x76404387271197 0x13fc1a3817f03c6))) (q (q (w 0x136426a8141032a 0x1c82393c0b9089a 0x12cc09781370116 0xf7435686150d8a) (w 0x23a6226875f0746 0x23a2476c3a307b9 0x238c0bf81e303b2 0xc4c185830f0e4e)) (q (w 0xcac2c183e9083e 0x23942ec85850b2a 0x12a4165847306be 0x1cc427484eb0082) (w 0x19a446147278776 0x12da472c7030c2a 0x23943a248e986ee 0x6543a6844d10ca)))) (q (q (q (w 0xa4c0f0817f04b2 0x1c9c2eb85dd0b0a 0x13a4275804102b6 0x1d7c05c87d88e4f) (w 0x1c2430586a50e8a 0x12ca432c44d116a 0xc2c43248ab9156 0x16142c183e9083e)) (q (w 0x92c12985dd0bb2 0x156a432c3bb0952 0x12ca472c563037a 0x219439348ef8ffe) (w 0x1c9e39884e909d6 0x160a432c8eb0bb9 0x23c63ae88eb8802 0x81c42948f38ebe))) (q (q (w 0x5fc12c87450e9a 0x17742c281e10496 0x104177835f0bae 0x160a479c8f307b2) (w 0x23cc17a88f58fe2 0x158c3be48f389d6 0x23ca47bc413061e 0x6a2393c7310e4e)) (q (w 0x4bc09248f38b2e 0xf8c25a80cf11f3 0x185430586ad0d92 0x13f418286850d12) (w 0x12a4165837700aa 0x23f6467824091f7 0x23fe06c820707c6 0x1d92480c47b11f5))))))) (q (q (q (q (q (q (w 0x23dc17783570ac6 0x1fc447d874091ef 0x78c0f081d911ee 0x23de23d804102fe) (w 0x182c36488f90969 0xbbc18283630d12 0x104c1bb805509fa 0xb2c3ae87f10e82)) (q (w 0x23e247dc47b0952 0x1ed431748f98952 0x1154141811d07ba 0x9d42bf83a10162) (w 0x6a447c812d0222 0xd8c1ab835f11ca 0x1d143b2841305de 0x23ec2c182cb0eba))) (q (q (w 0x92c127824904a6 0x10423d88f702f2 0x13ac2c1875f09d2 0x18be3e086228223) (w 0xc1432586cf0d19 0x1da2346c3770322 0x23fc3a241118222 0x1da423d88fb8e9a)) (q (w 0x4440b982591207 0x4460ad82cb0ebe 0x40c315c6130c55 0x1cc44788110920b) (w 0x205438441118e4e 0xab42cf83c511e3 0x241e26b84d909fe 0x2e422684e90b0e)))) (q (q (q (w 0x168c2b483be9213 0x183c38486a91217 0x243633086650c16 0x9643a289090ed1) (w 0x17f40004909832a 0x1a941df45fd8bfe 0x89438485710c16 0xc022ffc90d0b46)) (q (w 0x1da2487c3c5116e 0x50426e49118e4e 0xefc3fb88b29227 0x15c41df49158746) (w 0x245e32f86a3044e 0x161c48cc2830bfd 0x1cc405c8911089a 0x1e8408149118222))) (q (q (w 0x246e09b84b68f43 0x242cd843d0145 0x8b411981570afe 0x16740bf825f034e) (w 0x247e1298744923b 0x107c1f383eb123a 0x10425489070b06 0x242422683bb09d2)) (q (w 0x244439887270222 0x1c9c3b4858705ea 0x24760d2859a87d7 0x44439880b307d5) (w 0x1d24059891487d7 0x1134165874705c6 0x1d2602781008e8f 0x15fc04e80a10259))))) (q (q (q (q (w 0x2419384a70b36 0x158c11681570a32 0xc2c18784d509b2 0x1674254841f05be) (w 0xb8c3ad409d8776 0x78c0f081d9013a 0x94c0bf81a3034e 0xfac2c187690e8e)) (q (w 0x1c9c08889091222 0x1cc427484eb0082 0x4461d9887c813b 0x1b9a187c02902b1) (w 0x1b8428243eb86a6 0x1c9e19186910bf2 0x19ca326c6130c99 0x224c18046738c26))) (q (q (w 0x5c40d44747896e 0xddc27e83049213 0x109a490c0551223 0x184c33344278172) (w 0x199e45081a08c27 0x1d142c380b91231 0x167a450c44d0e62 0x94c0bf491989fe)) (q (w 0x15fc2cd81a71247 0xb241da8213064e 0x135426b80290012 0x76404349258082) (w 0x94c0bf872103c6 0xda41bc80210046 0xab41a083010592 0x60c1dd80410596)))) (q (q (q (w 0x1c14304868700aa 0x161c22684ff0b3e 0x10f4076812c924f 0x78c0f0886b0b36) (w 0x16ec2ce817f034e 0xed4109857f04a6 0x24a626c81570012 0x24a43ad89270e81)) (q (w 0x1cc4274804104b2 0x249e450809d05c6 0x249c26b814f1249 0xeec27485bb1142) (w 0x12da450c59d05c6 0x4dc3a349279126 0x1d94390805506ee 0x764043875b0e82))) (q (q (w 0x165c2f381a903c6 0xce41a1857f124a 0xb2403683b50426 0xa40a781530012) (w 0xb2c26a84d7055a 0xddc48d414f8082 0x21c3ad87650e42 0xd1c19e81e303b2)) (q (w 0x179c2cb85190352 0x1c1430486c70ed2 0x84c2bf85850b3e 0x55c004806d076a) (w 0x13fc2ce804102a6 0x246e2f387688e8f 0x94c0bf81a30a32 0x9643a384d90682)))))) (q (q (q (q (q (w 0x53e2ce8041029e 0x23723a3c0b9122d 0x1a8c3a383c50282 0x24443b247478172) (w 0x1d143a386090d0e 0x8923a3c44d00aa 0x24962b58917921a 0x179c3a087470eb5)) (q (w 0x181c26b47478ed2 0x8642bf46078776 0x240d483b50b2e 0x17d43038151029a) (w 0x167448d80410952 0x5cc0b882cb0e8e 0xb2c450814f0e8e 0xb8c1dd873109d2))) (q (q (w 0x53e04e844d05d2 0x682303c37705fd 0x15bc11e46538ca6 0x8f414985de9143) (w 0xefc2b4859e9237 0x232a494c6a10e06 0xc0a495c56b0ae2 0x1a54191492d80aa)) (q (w 0x24be2b485a28d2b 0x1b2c377c6f10ddd 0x17842f387969263 0x5fc2c988c89267) (w 0x23940ec81970352 0x145c26b48e58ac6 0x165c0ca832b0352 0x92c2eb817f0b2a)))) (q (q (q (w 0x160c43283e903c2 0xed445f49358082 0x5440a680090352 0x197c3838622917f) (w 0x8c40df8158926f 0xa4164833f0b72 0x654444493989aa 0x6541dd89389113)) (q (w 0x1644444857e9273 0xf9c49c85130656 0xba417184e90b06 0x1a3c326818e87cf) (w 0x1d9402a84fd1222 0xb2c444c75b0e82 0xf9c2f6814102b6 0x22fa1f3c73105c6))) (q (q (w 0xf9c0b884e90082 0x22fe05c822687cf 0x1d942f68197108d 0x17b43b2419789d6) (w 0xddc46e83009273 0x1bc434543018eb6 0xc0449dc6270d17 0x27c10d43018206)) (q (w 0x24f645e832a813f 0x12d249fc8b70781 0x237441e49419126 0x1d6c0598377089e) (w 0xb8c27481970266 0xc020cbc3e70e62 0x1d0402a81330166 0x1cc417184e90596))))) (q (q (q (q (w 0x12da180c19707ce 0x24f246ec1030c4a 0x145426b49438b22 0xb8c180875a928b) (w 0x136415683c08603 0x9244a1857e928f 0x24f24a1c2e909d2 0xba427489430766)) (q (w 0x16044238764927b 0x1040bf81d909d6 0xf9c0cb8301127a 0x90c3dd8100832f) (w 0x65c49c858287cf 0x203431141978602 0x17e42fb80008603 0x53c0cb87668bf3))) (q (q (w 0x182435183be829f 0x211e3da865c832f 0x189c324c6f10c91 0x415985f69273) (w 0x17de3e883e08567 0xf8249ec1330965 0x364103894391fa 0x252e1d1874d1293)) (q (w 0x1a8e35187051145 0x228e1df830101f9 0x904156856b1169 0x1a843818671077a) (w 0x1ab435a86150c1e 0xe8c3a680d907c2 0x1134274815b123e 0x12742ef48b58596)))) (q (q (q (w 0xcac3b4894d8b2a 0x1d1c15c82df0496 0x13ac16584ff09aa 0x253e0b9821d09d2) (w 0xcac10b83b70afd 0xb0416f82b90012 0x104165874709b2 0x16140a0817309d2)) (q (w 0x253c495859f117e 0x182c30787090cca 0x24541df86a50d52 0x22d410e80b91296) (w 0x11340ad82cb0746 0x53c3b3809d0ebe 0x2cc1df46a58e62 0xf8435686150d42))) (q (q (w 0xe8c165874d01b2 0x19d414c4747889e 0x19d605c89148533 0x1854362844f1279) (w 0xe8c23d88b30d5a 0x1674165875f0ffa 0x22d63528731029e 0x23be23d88ef1165)) (q (w 0x22ca495c58f0bb1 0x24ac3b4494f8746 0x183c33882430526 0xe8c06c83e10d6a) (w 0x24aa121c15b0ebe 0x90c3b4874d0496 0x94c46d87448487 0x1ab430a86a10e9a)))))))) (q (q (q (q (q (q (q (w 0x90c3af83a3129e 0x1d7a121c2cb09d6 0x22d412182370e8e 0x53e398814f0d4a) (w 0x1da420088f70ebd 0x104c17742438eba 0x5e449582428c1f 0x1cc427581e102e2)) (q (w 0xa2a352c583029e 0x16d42d8826b038a 0x2442135c57f078e 0x1d941e3c3771282) (w 0xd8c1ab88f90ac6 0x104c02a847b05de 0x1d743f887410ed2 0x160c0a787310596))) (q (q (w 0x92c495824f07b2 0x13ac02086a502fe 0x80c0dc89448d6b 0x1ad435284e90a8a) (w 0x15dc135812c8d6b 0xd8c1ab835f11ca 0x1d743b2841305de 0x93c12582490d6a)) (q (w 0x13ac020817f04a6 0x1a942c1814f09d2 0x2264481426b87b2 0xf6416582ef06be) (w 0x9ac0b982590fde 0x1cc4275804102b6 0x1d72135c583029e 0x10043af46a5829e)))) (q (q (q (w 0x9ae2c1826b0d4a 0x1d7a35ac2070481 0x1184195474788f6 0xf541e9833f0fdf) (w 0x239623487ee916b 0x25c004802707a2 0x10041d683f5116a 0x1d1c47bc04105d2)) (q (w 0xeb41fa474788e6 0x2506127875f1207 0xf240d485a91191 0x50446b894509ae) (w 0xb2c20985ed1112 0x9ac35284e902b6 0x25460bc81730e62 0x1d6c47c8055078d))) (q (q (w 0xbbc1b187650e82 0x21e21e3c2cb07b2 0xd7c1f6857f0b22 0x1041e389410ebe) (w 0x1d1c2f685e109d2 0x5cc398826b0d4a 0x2544124824b049e 0x16ac40f832a878f)) (q (w 0x12d243cc57f0b22 0x4cc052810310ce 0x1b14310846907ae 0x219c43d887890cf) (w 0xe8443c4867857a 0x219c30a86ad1166 0xf1c17182df0ebe 0x13a416589510492))))) (q (q (q (q (w 0x1cc413586a50e8e 0x126c460832a878f 0x1d7c17483ad11ee 0x23ec0b884e90082) (w 0x1d1c0ad82cb04be 0x1ff439883c70d4a 0x21721e3c26b0b3a 0x16743fe461585be)) (q (w 0x13a402086148e8f 0x10041d688b48c2b 0x24043b2485d85de 0x5fc0f0875f0eb6) (w 0xba40c1804104a6 0x178430a885d06c6 0x1d1c02088330bda 0x1cc413586a5078e))) (q (q (w 0x9ac12c874084d7 0x15c4120426b878e 0x11b41e943c787c2 0x219e16384d890bb) (w 0x69c0d1826b051d 0x19a435683c6851f 0x212c43483f4878f 0x20cc1748401075a)) (q (w 0x1774121484b8082 0xd7c0a784eb0b02 0x90e398804105de 0x8d4434c0290011) (w 0xf4c1eb857d0762 0x96402082431066 0xa3c30a817903c2 0x12a4135846d1096)))) (q (q (q (w 0x212c1778329064a 0x96449180410c2a 0x53e0a7875d0082 0x1d3410388530ecd) (w 0x90c2c387668487 0x168a121c26b0e62 0x1c14147c2250ad6 0x89230ac6090cbe)) (q (w 0x214a32fc629106a 0x56c16589490ad2 0x9ac3b382070e62 0x1154141881c8e0b) (w 0x1d6c1bb81330162 0x1d94382875f05c6 0x1cc43b487670bce 0x1d34103824304d6))) (q (q (w 0xf8c3ff84b48487 0x207649d81008e0b 0x1154429857111dd 0x1da439882cb0b0e) (w 0x20d639881330ebe 0x4fa425c1330e61 0x1b40e3812b010e 0x23cc45884d7037a)) (q (w 0xd7c44485df0282 0xc941b1835705be 0x8aa036c4a90596 0xadc30588d70cc2) (w 0x16542d1832b0e12 0x235c442413f8b0a 0xcac36382b70c12 0x177c239849d0966)))))) (q (q (q (q (q (w 0x2c422a8283027e 0x93c125806d05de 0x56c41a85e71096 0x1cc427484eb0082) (w 0x5cc0bc86a504d6 0x1614454406d8486 0xa0c081857f0c46 0x4cc12480b108aa)) (q (w 0xb8c1d6875b00aa 0x1cc4274874100da 0x1d9c12181730d4a 0xb1c1eb406d84d6) (w 0x90e15e8320827f 0xd7c2e68437094d 0x173615e83d0856f 0x18261d882170afd))) (q (q (w 0x1b60a7806d0e89 0x1d9a0a7c2a10bbd 0x1b6135806d013a 0x2762c188eb0c1d) (w 0xa3a135c9050da1 0x1d12305c70b0cca 0x1986036860f84b6 0x2452352c3770e09)) (q (w 0x1b241ac0bd089e 0xc3c26a487984ae 0x221628988bd10f7 0x140ac82c909b1) (w 0xcac2c8857f0436 0xecc1954889910a 0x22264428889116b 0x19a4460c7110c85)))) (q (q (q (w 0x69c43988888cd3 0x160c12e817f0346 0x13a4020840d05d2 0x21e4330821d00da) (w 0x22262f6856290e7 0x22c044805f00e1 0xd8c1ab83250272 0x14c0fa868c80bf)) (q (w 0x1d9427e805f0e42 0xbbc165815b0eb6 0x60c0bf81d90346 0x5fc0ec88890082) (w 0x10417783570306 0x1d7c41a875c80bf 0x13ac02f87e680e3 0x17e439887900da))) (q (q (w 0x160c21c80710ff9 0xb2c02f82e3083a 0x236a02fc66100da 0x1c61d1844f1076) (w 0x22608a80a10afd 0x17c3b3468d813e 0xa0c05e891680bf 0x21ce206875e9077)) (q (w 0xfd41d983b50229 0x78c0f0812d0ebe 0x21cc12e817f034e 0x11ec43c88738082) (w 0x20ea444c06d08e6 0xfb4435857f040a 0x10412e817f10e6 0xfb63af844d0b3a))))) (q (q (q (q (w 0xd340eb83eb0a55 0x1e8c0db854704fa 0x167c2d184af0b82 0x1bf438186c50e2a) (w 0x253c35686b10e22 0xbba1a6c44d0b0e 0x21e41f643eb883a 0xb2c26f8889069a)) (q (w 0xfb602f806d09d2 0x2352044c59b0111 0x27c044c089087a 0x69c0f181e1025a) (w 0x874020825d02fe 0x1034436875c8a8f 0x1074431875c8d63 0x1ac425382ef086a))) (q (q (w 0x1ac61af84a90082 0x151a431c25d02fd 0x1b427488790d62 0xfb61f6805f0b3a) (w 0x384094821b0111 0x5fc0d381e303c2 0x167412b825d020e 0x9cc2bf4089843a)) (q (w 0x11ec1a6427584ea 0x13a40208088869b 0x2261f6805f00da 0x86c12e81a702fd) (w 0x10d407380e10afe 0xfc41af82b7094e 0x13a41f680890082 0x1da410e806d0952)))) (q (q (q (w 0x81c41d87808113 0x1ffc25740e78eb2 0x1aa4367860a856f 0xc8c34986be87db) (w 0x165c0a743f1890a 0x2060f18080829f 0x22c1c6894d0655 0x19c0ec81e303c2)) (q (w 0x97412b817e83b3 0x10416f81d9086b 0x1b409c806d09d6 0xddc390875b03b3) (w 0x12163b2807106fa 0x12140ec81350e41 0x1c1c35783e0894f 0x4ac2c280cf0d46))) (q (q (w 0xf822a3c3a30bbe 0x49a122c245119e 0x81c12280cf0d1a 0xa4c2e782a70e9a) (w 0xbbc19483630a8e 0x53c242812f094e 0x13ac02082cb02b6 0x1d7c1d1844d043a)) (q (w 0x2242f384e900be 0x1c4435688ec829f 0x1c841be84af0d8a 0x11cc1af82ef03b2) (w 0x11343af8765029e 0x179c02f80410596 0x1c44445414f8112 0x33c08283c707aa))))))) (q (q (q (q (q (q (w 0x4ac085885c83b3 0x13f42ef857703b2 0xc94194835f06ee 0x78421c82ef0eb6) (w 0x1f9c3a6817f03c6 0x1d9420b825704ba 0xb2c0ad875f0eba 0x1b425484eb0082)) (q (w 0x2242f3805f0b3a 0x784437414f829e 0x103412b825d02fe 0x13ac044814f0082) (w 0xa42044c66100da 0x218a0a7c28d034a 0x160a0ecc06d0082 0xa363ae8245882e))) (q (q (w 0x17741af83eb0b05 0xd343a2429190ca 0x137c206825b0ebe 0x22414685830596) (w 0x1d2a1a6c05f00da 0x11341a6825b01ce 0x7841228291051a 0x17c044887903b2)) (q (w 0x17e275804100da 0x1e3c036c41b0b05 0xa440f084348113 0x1d82044c0410112) (w 0x160c17780e78832 0x78443285dd06be 0x1d120ecc04102fe 0x1cc43af875d1296)))) (q (q (q (w 0x160c16587610822 0x202c11241e182b6 0xa4620c8582851b 0x17c0ec825903c1) (w 0xba449a41d989d6 0x76627584e903b2 0xbbc185851709a9 0x23cc1af85830656)) (q (w 0x21942ec85dd0b2a 0x1040ec81790496 0x2243b484eb09d2 0x135a044c4eb00be) (w 0x191c0c841d98682 0xc2e031832083c3 0x1d821a6c3ad07a9 0x2243b483c78bd2))) (q (q (w 0x116441d408980be 0x10d647885a287d7 0xa0c05e84590fb2 0x158c19e855c8873) (w 0xba416f841e890b 0x13f402a8190894f 0x13842b385c889d3 0x151e2b684e089d7)) (q (w 0x11643ec455d87c2 0x10d41df45978166 0x17262c38459086b 0xefa2e7c51d0b81) (w 0x1bf438a460b88b2 0x1a3626884f08cc3 0xfca349c8b7060d 0x121c1f946a3891a))))) (q (q (q (q (w 0x1fdc1df46a98766 0x13c39146ad8f4a 0x125c2ed46b180aa 0x1c8e05985c88d7f) (w 0x20c23a5c3610a81 0x1392405c5270a52 0x20ac270483b8ada 0x1344277482b8a96)) (q (w 0x218e37e86ec90bb 0xb443ec87f707c1 0x11642d147f78746 0x21b647885a490cb) (w 0x1c3a330c6610db5 0x1bc436e470f8fea 0x1bc624884c88dbb 0x1a2236bc8c10dad))) (q (q (w 0xc1c2a8868990c6 0x13c21bdc05306f6 0x240a3fac15b0596 0x14242d9486387fa) (w 0x21ce01b84f090df 0x132a43cc5750bb1 0x18140004889867a 0x222e24783f88c0b)) (q (w 0x23063cc81f50e59 0xc7a14fc2a5053d 0x24fc18142a585ce 0x23b60dc820291ab) (w 0x172605983a30b91 0xf4a36dc6fd0db5 0xae426a46fd88ca 0x2f430548f18a16)))) (q (q (q (w 0x23e626884ec91ef 0x1d92356c3a30d59 0x23ca47dc72103ea 0x14d62ee85db0a6a) (w 0x23cc0d482a10bb5 0xe601c80809203 0x27a040c4030fbd 0x3c4412409f84e6)) (q (w 0xd46240835084e7 0x21bdc1f506f5 0x17ec00046038c06 0x630080008bf7) (w 0x25200dc6110035 0x193c0d040958c3a 0x184632881a08c03 0xc8a0d0c6550341))) (q (q (w 0x1a5c191461d8d22 0xc8e34c83228c9f 0x10aa1aac69b06a9 0x1af421546518d72) (w 0x10ae35d842a8cab 0x133a348c6d3099d 0x1bdc2b944cf8daa 0x15ce37c85728d2f)) (q (w 0x2521aac71106a9 0x1c1c32840958e0e 0x1a5e38386968ca3 0x1952314c6cf0c51) (w 0x19ec31a46558d9e 0x6e33d801a8c6b 0x1872300c6ff0c01 0x1c042fd461d8dfe)))))) (q (q (q (q (q (w 0x184638086108bf7 0x18fa31cc6fb0c71 0x1bec33f463f8df6 0x19fe37d86828cf7) (w 0x2341c6fb0d21 0x1b940d040018dca 0x1a46361869e8343 0x193a301c6c30c05)) (q (w 0x19e430d464f8d86 0xdee27e837a8c37 0x23da03ac00300e9 0xfb605e845907da) (w 0x19e610582090ccd 0x1a661158225028a 0x8fa34dc3930485 0x1ae638d869f8ce6))) (q (q (w 0xf8c1d582d30bf9 0x5cc27746bb87be 0x64c323855082e7 0x191e0fa804f06fa) (w 0x1af61d383a5113d 0x20f2361c377060d 0xf12367c44f0166 0x1b5608186d38602)) (q (w 0xc1a372c44f0166 0x24942ff46f7924e 0x57c0b286668bff 0x1bee2c785da8df3) (w 0xc8a37fc0d10bf9 0xfda380c36f06ea 0x2bc08147078aee 0x37c000861e815f)))) (q (q (q (w 0x193c371850681bf 0x187e107823e8a0f 0x110c388c4770965 0x20962b8823e8fbf) (w 0x4aa481c5930b69 0x111c388491780e6 0x248e0b184e48e23 0x207a492c3450b69)) (q (w 0x584120481f88d2 0x245e0788916924f 0x1bfa49ac375096d 0x15408046ff81aa) (w 0x208e07888229277 0x68614d81a10ced 0x12841fc429b84c6 0x24fe2c485a28cef))) (q (q (w 0x73e0e781d10b85 0x250610682950479 0x25261d683ff07e9 0x1da24a5c2a70df5) (w 0xc4272494d8946 0x12c05b8102929f 0x253e017894e92a3 0x13b211ec2930479)) (q (w 0x154182495385c6 0x255e1b5830492ab 0xfe24acc017031d 0x16342e1495b819e) (w 0xa2428888208b1b 0x14c40bc84ee8513 0x257e449830692bb 0x225425b4961896a))))) (q (q (q (q (w 0x258e0b284e4912b 0x12da4b2c7dd0b8d 0x58c0c749678d9a 0x25ae14b865692d3) (w 0x21a4b6c51b0b81 0xfe2090c08d0242 0x6a24b7c0cf0596 0x164c27884ed03ca)) (q (w 0x16e42da85110aea 0x25ce194846c92e3 0x1bec44c81e71201 0x161c45542898512) (w 0x175c2ba84ee92eb 0x13b24bbc5e70a5a 0x14b402f85d70aea 0x1b7a4bbc5e712ee))) (q (q (w 0xaa429a49798ce6 0x11f423b864e8a6b 0x11f423b869492f7 0x25964b286c492fb) (w 0x25fe1d6840107a5 0xcaa4c0c5e711d5 0x20824c1c49b0942 0x24e408049858bc2)) (q (w 0x1bea4c3c1911273 0x113425949898bc2 0x263631284b49317 0x257c257498f8206) (w 0x264616e832a92bf 0xc824c9c3ad0fc1 0xfca15dc38d0576 0xc7a4cac2dd0942)))) (q (q (q (w 0x7940bf4997870a 0xaea4ccc4f109da 0x1f6c1cf42bb80c2 0xd6418f499b863e) (w 0x8418b499b9336 0x30c1ea499d863e 0x12cc40783be933f 0x268e0f3853e9343)) (q (w 0x26124d2c6fb1132 0x10c42cd4925924a 0xb9407a83f8934f 0x26ae1da80089353) (w 0x200625988010b81 0x1f5a4d6c5870b81 0x160a234c50f08d2 0xd6c2a0450f8bce))) (q (q (w 0x182e059860a8faf 0x9024d7c2cb07e5 0x180c37f89b182d2 0xfca4d9c6570ca6) (w 0x22427749b58932 0xbc2044c5bb09da 0x117419549b786c2 0x11aa4dcc3d108c6)) (q (w 0x1f8a235c471064e 0xf72238c51d0b0e 0x1bbc2a747e388e6 0x101c07488169377) (w 0x21ce01a8872937b 0x1ffe25987ff07bd 0xbc230dc61b00dd 0xfdc4dfc3f506be))))))))) (q (q (q (q (q (q (q (q (w 0x13824e1c3b51383 0x171a4e2c51f059e 0x24c425b49c78a3a 0x1f0c2d349c98a9e) (w 0x20ee41d879c8f87 0x272e286815309ad 0x2736276805f09dd 0x13524e7c4d109ad)) (q (w 0x274e27f89d189a2 0xeb41fb49d5855a 0x276615e83d693af 0x5f434649db8826) (w 0x231646284b293bb 0x18124efc4d11399 0x1aec4f0c0d301ae 0xd524f1c6950646))) (q (q (w 0x1ed429182cd06a2 0x202427043518fba 0x202640484e486ab 0xf424f2c2ad07a1) (w 0x103c2e649e7875a 0x276620789d88b9b 0x15763da88430ab9 0xc124ddc9bb0c4d)) (q (w 0xea43ff49e98d0a 0x27b61c984c893d7 0x10862108425077d 0x15fa212c0d907c1) (w 0x81c11249ef89a2 0xf4401383d293e3 0x27ce16084d8804f 0x3f2372c1330dc9)))) (q (q (q (w 0x2cc099844f0da6 0x27d640683bc8da7 0x3f24fbc133096d 0x113c1e249f98162) (w 0x10742c149fb8166 0x27fe28d89de93fb 0x13b2500c8370449 0x281629b8a0385be)) (q (w 0x4aa503c58f0f99 0x2f41124a0986ba 0x28360e081589417 0xc72507c4970bb9) (w 0x12942ee4a1185c6 0x1a7c35b4a138a66 0x28561c384c88d3f 0x285e1fa835f07ed))) (q (q (w 0x89250cc40107e9 0x205a50dc6f50cba 0xcfc1ea4817880a 0xee44f74a1d87a6) (w 0x28862f48582943f 0xf5a511c66109c1 0x4f42644a2588c6 0xfcc01f83f4944f)) (q (w 0x28ae1d684011453 0x13b40bd83650a81 0x5d42784a2d89e2 0x28c62048582945f) (w 0xfdc1fc83591169 0xf4204831f0fb6 0x17cc2c148b5806a 0x28b451ac4051467))))) (q (q (q (q (w 0xf4202888b07f2 0x135a445c2ed09e2 0x146c2794a378a12 0xc0c3db84249473) (w 0x28ee11884d68f6f 0x176a51ec0510201 0x207a51fc5d71346 0x892520c3ad07fe)) (q (w 0x13445174a438506 0x15dc5144a2f85ce 0x222644485b8948b 0x290a523c4911045) (w 0x19741114a43840e 0x71e0e385189493 0x1362525c3b110c1 0x28041e04a4d89a2))) (q (q (w 0x294615e8316949f 0x160a513c497144d 0x22d44cc4a538bde 0x134445ac2e30d1a) (w 0x171e40185c694ab 0x3fa401c5ed0b05 0xe0c5284a578602 0x16c0874a5985ba)) (q (w 0x297617883f294b7 0xfd24f3c2bd13cd 0xfd252fc3b30936 0x15ec26a4a618766) (w 0x136450684d494c7 0x292a533c57b14cb 0x36421440c18182 0x1f541204a4b8e9a)))) (q (q (q (w 0xfd417689aa94d3 0x77c2a049ab87f2 0xa5414b883083bf 0x29b6208858294d7) (w 0x16c44168593118d 0x79401482c9067e 0x142427684d509ae 0x106453684d10d1a)) (q (w 0xc3a463c5f30b06 0x135c187c4d5037e 0x142441685b10aea 0x7540b54a6f8bda) (w 0x20020b5c4e109ca 0x2712538c44d0b0e 0x9bc08a49c589ee 0xe041c4832a822b))) (q (q (w 0x3643ea823e84df 0x6a21c0c7b50f72 0x16d42d881c504d2 0x29d633986aa94e7) (w 0x26d233cc6790449 0x45409349b58766 0x161c141885a822b 0x29de14085a290b7)) (q (w 0x18e406e8927028d 0x29e632b86530c06 0x14fa53dc1b50b4d 0x88a53ec1e906ce) (w 0x1f0440d828114f6 0x1b5e36b84e294f7 0x264a44ac3771129 0x5e442e499387fe)))))) (q (q (q (q (q (w 0x206640c83de90bb 0x273a53fc04f0205 0x23f41ef4a818a12 0x2a0e209858291fb) (w 0x2182542c1531289 0x24aa543c3ad07fe 0x13444a94a898a5a 0x2a3633685c29517)) (q (w 0x2a3e2ef857707f5 0x2a462c3847b0b81 0x40a549c44d0fb1 0xd841774a958262) (w 0x143a54cc4ef152f 0xcf41904a9b8826 0x22254fc4d5153b 0x17c43e64aa18a5a))) (q (q (w 0x24d622589348be3 0x29b2551c5e310dd 0xf3c4e84aa58bde 0xd661ac84ca954f) (w 0xb22554c44d0bfd 0x119c4444aab8052 0xeb41fe86fc9113 0x71e1a381c6955b)) (q (w 0x291a50cc3ad1431 0x178c5444a478806 0x279e1ff89e69513 0x1a6a060c4150181) (w 0xffc52c469b881e 0x270e00389c287ff 0x1b3a492c58f1249 0xc944b946cf8266)))) (q (q (q (w 0xd46240835092e7 0x32e06580050199 0xd42066c5e11249 0x1c74399435186da) (w 0x3cc3a6471d8d62 0x194c4058682924b 0x17040db81d704c6 0x194438c859f0f46)) (q (w 0x1abc46687c10d2e 0x83c06d80910f4a 0x98c4b540918746 0x1c642cf87a3036e) (w 0x194635788cd0f82 0x1c0c2cf81b70ca5 0x8e413182970dea 0xc8c08b86548d2f))) (q (q (w 0x133c34b85c50e32 0x19441ee82cd05a2 0x3742fe86030c0a 0x193c08b842a8cab) (w 0x180437085050a46 0x17040db8263052e 0x1f0438c859f0f46 0x1abc466888d0ca2)) (q (w 0xe8c04886550f4a 0x1bd2048c2af0562 0x8e43028117899e 0x1e8c16982d101b6) (w 0x1ed43ee83dd07be 0x168c04883be8857 0xac421587030d42 0xd4c26740918746))))) (q (q (q (q (w 0xa5c0db85730857 0x168c168823904c6 0xf741ef87a30b3e 0x20fc3da87dd0e16) (w 0xe8c04883bd0d42 0x8e634983bc8123 0x1592291c5e51131 0x8aa288c51103fe)) (q (w 0x110413c83bf106e 0x1da22d9c5b10b66 0xa26239847b0512 0x1d3439880d90d59) (w 0x10643b08289089e 0x10243af8253083a 0x1b8a328c2f50fe2 0xd042dc46558d22))) (q (q (w 0x229c47289708d23 0x56c27985310a5e 0x18843dc87b514d2 0x1ebc08087630596) (w 0xa2409980550c1a 0x1d7c06c8aa50ec2 0x17b4129874d11d6 0x1ee43da8a688c1b)) (q (w 0x1d0430688f48d2f 0x9642f687310776 0x3fc3e884248c1b 0x1b8e06c805505a2) (w 0x1d8422083950995 0x4c409983bf0e42 0x18ac40680fd025e 0xe8c05986b70d5e)))) (q (q (q (w 0x4bc36a47af81b2 0x13242208043055a 0xe4c260831f062e 0xb2c23982890ec2) (w 0x19443d784250f4a 0x1d0405986e30eb6 0x1d3406c83a304b2 0x18343ae85ed04a6)) (q (w 0xb2c46342898e62 0x3fc31087b5084a 0x194420f875b00aa 0x36414487630b06) (w 0x2cc3a683d90746 0x1d04398860d0eba 0xa262f6825304b2 0x13742ba823110dd))) (q (q (w 0x15437282ad09aa 0x1d84328875b0a12 0xa243af8a350b06 0x1d7405982590e82) (w 0xa262f687310c1a 0x135c1c9c33f1555 0xa2612d82888c1b 0x19461d580d307c1)) (q (w 0x1f443d246e385a2 0x3643fb47af81fa 0x15ac2b884348fa3 0x1fde45084e2886b) (w 0x3fa41bc2d109c1 0xb441f048a181b2 0x36c1078240918f 0x25ae0d5814891eb))))))) (q (q (q (q (q (q (w 0x13124b8c5cb0afd 0x178444c435986b2 0x7340ea854e94b3 0x153c0d78506955f) (w 0xdc1fc4ab18a92 0x3b44d54ab38066 0x170255ac0050922 0x252a55bc58b08fe)) (q (w 0x14542d84ab98bca 0x180c320816c9577 0x2afe16a84e4957b 0x157a0b9c4d102e5) (w 0x185a2afc1c10372 0x180c31d46178bf2 0xddc2a74ac1828e 0x11d422189a09587))) (q (q (w 0x9042b784e2958b 0x2a344614ac79086 0x59c2948297151b 0xed407783f49593) (w 0x1a4619f86909597 0x10e621c856b07d5 0x2b364d582f107f1 0x88c11280171581)) (q (w 0x68c0d3828a802f 0x5d417684f09583 0x11e423a8694959f 0x116405e828e95a3) (w 0x130a147c7c11036 0x227a569c345067a 0x10541eb4ad5855e 0x8fa56bc2bf018a)))) (q (q (q (w 0x135a56cc20701b2 0xdc1774adb9556 0x13bc02084ec95bb 0x1a5433f82da95bf) (w 0x19fe341869485b7 0x2462c3847b0121 0x1f22341c1631185 0x2e407f47c98b0e)) (q (w 0x137415683c495c3 0x2b9631580fe95c7 0x297651583ad14b9 0x1a5a573c5031061) (w 0x3641f14ae981b2 0x21ee43d84d695d7 0x1092576c0db07bd 0x10641774825904a))) (q (q (w 0xeb40134aef880a 0x1ea43ce4af188ca 0x25f23d4c7b50fba 0xb4441d4af38bfa) (w 0x15e30b80569077 0x283a30bc6390ca5 0x1540c94a0f8526 0x1ed4421883a95eb)) (q (w 0x2bde02082f09077 0x190257cc5211061 0x202a0b5c16b0c06 0x15b441b4641888a) (w 0x1c5444686db0f3a 0x64a57dc47b1522 0x15743104afd8282 0x1f4c3ea86b895ff))))) (q (q (q (q (w 0x1f4e44785ce8d73 0x1c542b686db106d 0xb4428e85cf0fa6 0x20de13588e88fa7) (w 0x2baa447c03b05e1 0x18043704aeb88f6 0x2c0637c84e48dc3 0x17f2581c055060d)) (q (w 0x1c020b0c65302c2 0x2c1625984b5088a 0x1522583c5870b9d 0x24f20d7c54f035e) (w 0x184431e493d88aa 0x2c2e07988629613 0x139a584cb0902d9 0x159c2714b0d8a3a))) (q (q (w 0x2c4628e85cf161f 0x17f241dc1631075 0x6dc2a84b1381ba 0x11406b80fe836f) (w 0x2ae624b8ab88aa3 0xf8258ac0dd0c09 0x2c5e4f0860505b2 0x1d843a68ab90ed1)) (q (w 0x64c0e6816e9573 0x16142e0416f831e 0x1d344a587689633 0x63c4b581909637) (w 0x4c17c88d292d7 0x10841f080ff069e 0xefc1e083330f4a 0xaa449542f98746)))) (q (q (q (w 0xb3444f4b1d8a72 0x99437a489f8562 0x2c7e0be84f084cb 0x194a4acc00f12b1) (w 0x162c19141ed83da 0x81c0a187c49643 0x2c8e30284ce8f8b 0x19fa592c52d11f1)) (q (w 0x194a33fc2cd05a2 0x7b2593c1f303de 0xccc15941ed83e2 0x1d920f8c3bf0782) (w 0x227a503c767140e 0x1d3244fc2af05a6 0x9fc1154b299296 0x16fc2734b2b8286))) (q (q (w 0x45a2dfc1630d06 0x90411f81630b7a 0x134429684ee822f 0x2cbe0b184e6965b) (w 0x1bd2598c57509a9 0x14e429145bd8b7a 0x16f406d861e8deb 0x14540ac420f841e)) (q (w 0x15bc11e85dc8b7b 0x58c59784e50a36 0x61c4a081ec847b 0x99202bc5fd00ae) (w 0x143426b4187841a 0xaa40d441ed829a 0x1f408a812a841b 0x1454410407d81ca)))))) (q (q (q (q (q (w 0x168c2b58222822b 0x187e00c81f084cb 0x250624e84a50655 0x187e1e0861f044d) (w 0x5b2599c5210a9d 0x1104416416d83a6 0x2b561588ad4966b 0x2cde05480b70c09)) (q (w 0x152a0dac1b50445 0x2fc33345258a4a 0x1424598454b815a 0xa6630882989663) (w 0x21b259cc1b1028d 0x21b647b84590506 0x13ba54cca9909e1 0x24c42a74b3b8e96))) (q (q (w 0x1f2433084e69263 0x1c645884b3d8a3a 0x2cfe35988cd0dba 0x13ba5a0c14d1289) (w 0x20242124b438a62 0x2d1e46682f8968b 0x19ac338880d0c52 0xd4416689e89693)) (q (w 0x246226809093d3 0x1ada5a5c5390111 0xb5c3824ae595ca 0x2b9a382c47906de) (w 0x4452b4ae78a02 0x7542e14a578782 0x2d3600983c083ab 0x29ca5a7c2c91149)))) (q (q (q (w 0x1a2c1824b5183ce 0x14d629a890096a7 0x2d5628582b909b9 0x2a825abc2110351) (w 0x24245a14b5989a2 0x15d42c98b438352 0x2d7602380fe96b7 0xc74190835705e5)) (q (w 0x3645a48ad896bf 0x4ac53e85de96c3 0x53445c819c8bbf 0x1f563ea82249173) (w 0x1ed4314883f05f1 0x1ec417cc65d0cca 0x90253ec0b901b2 0x27d43894b6382b6))) (q (q (w 0x51c00c8a5693eb 0xa6a52bc6010c6e 0x1b842824b6583a6 0xddc15b879c8dc3) (w 0x2d9e4ea8548856f 0xb443ce856706a9 0x147423d83558fa6 0x113c09988e696d3)) (q (w 0xe3c16448e791b6 0xa8e1518250871f 0x203e1df880f095d 0x27b25b5c2790f61) (w 0x241435549ed8832 0x9040e98a56920b 0x9f4140842715b2 0x36453e82f91692))))) (q (q (q (q (w 0xe8c12a874d040e 0x238c47080b90306 0xa045b24a578ece 0x28e61658a3896db) (w 0x187e40d880d0c3d 0x1e925b7c443113d 0xb644a1469f8d3e 0xbbc27a4b7182d2)) (q (w 0x2dd61b3812a96e7 0x228a55dc58f1575 0x295a5bbc44f0266 0x11ec3a34b798fd6) (w 0x223a3ca5716f2 0x19aa070c0e101ca 0xdf40384197832e 0x239e1d188e694af))) (q (q (w 0x238c5bc874711c2 0xd5628e83548e8f 0x293c50d82b11645 0x2c8e31080fc9437) (w 0x6c42da880b1631 0x1c643d8842704f2 0x112c35b88cd0c26 0xf7c14a84410886)) (q (w 0xe8c23d869f0d5a 0x2daa0d8c2070172 0x110435b85b50c26 0x2e41d186ad07be) (w 0x2b6425581968887 0x11cc2ed82930f7e 0x2e41d1858f0886 0x1c644b689cc832f)))) (q (q (q (w 0x1d8c46685750b0a 0x11ec0d883df0886 0x292c3a681970ed2 0x6c60c183a304aa) (w 0x20342ba8141128d 0xbe435785b5084e 0xe8c3e888c70882 0x1d6c53e82790172)) (q (w 0x1d840c18a4b0522 0x1d3447087470362 0xb22221c8e304aa 0x293445e8a990006) (w 0x109c120814102b6 0xbe45a484d10897 0xeec14884430ec6 0x6c43b080b907b2))) (q (q (w 0x60c525874711c2 0x238c12a874d040e 0x110e0a287c48363 0xf722c2c0dd16e1) (w 0x1ee43da88430b7e 0x1ed444f88b28b7f 0x293c50d865d0b16 0xf022c5c3a3044a)) (q (w 0x20fc45983bf16de 0xe8c32e86650f6a 0x19cc0c384428d3f 0x133c46d86ab0d42) (w 0x1a7c11381450c0a 0x81c06d80dd0b16 0x113c35641878746 0x236a0c3c47b030e)))))))) (q (q (q (q (q (q (q (w 0x131a267c665107e 0x2d322c5c35f06ae 0x63c3328057107e 0xa542218227031a) (w 0x187c33586450d06 0xaaa02bc163040e 0xaae29d836506ce 0x79c0f481250d19)) (q (w 0x1d8230fc54103ca 0x27f43ad818700da 0x1d1e0d88741017a 0x1d943dfc2791669) (w 0xb445b48225122a 0x23f406d80570d3e 0xe8c103858508f6 0x4641df469f82c6))) (q (q (w 0x206c4068095044a 0xe8c06d88f50cd6 0x122c1954095840e 0x110444484c506b2) (w 0x8941df813b04f2 0xb442df865d0d42 0x1d8420d809500ae 0x16140b180bd0d3e)) (q (w 0x81c39887410e8e 0x1d3204ac1b10746 0x122e398811984ae 0xd9437d4095812a) (w 0x15fa2dfc58f0bb2 0x10b421785db04da 0x16d428a832b0352 0x17662c78821019a)))) (q (q (q (w 0x176413c84cf0449 0x22420d85370ec2 0x81c58e84d10b06 0x133e1d182570e9a) (w 0x146c14f8b2f0e99 0xf7423985d70bb6 0xefc35087b51086 0x20842da85150882)) (q (w 0x8f234fc58f0746 0x1ee43da88430fc6 0x1d3410382250cba 0xb4434f827904ae) (w 0x27f43ad84cf0ec6 0x1cc43a08769017a 0x2560d883a3012a 0x25604a860f0e61))) (q (q (w 0x1ab44cc80cf14b5 0x2f441a844f0596 0x1c8211ec4d108f6 0x133e097813914ae) (w 0x8f230fc2ab0c3d 0x277c082c61f020a 0x1fec2f781b107b2 0x1ff412b84cf0b02)) (q (w 0x17b43b287310b3a 0x8f604a875b0fd6 0x23f406d80bd00ad 0x8f43b181630b0a) (w 0x11ec0d887410746 0x95c3a682070fd6 0x2542ce87fd0e62 0x8f654b899880af))))) (q (q (q (q (w 0x13444ef861f01ca 0x15c17a83550ec6 0xe8c1ec8257099e 0x17b43b287fb0bde) (w 0x1fac23d81b10e62 0x15e2ce80950ffa 0xbbc04ac1e50d19 0x15c3a240e58a82)) (q (w 0x2584029872080af 0x1cc412d80568b0b 0x187e09b874880af 0x2aaa34fc13714fd) (w 0x29bc4e884d708ce 0x2e45b047478a12 0x18ac0c280fe8e93 0xbe447e86b7084e))) (q (q (w 0xe8c06c82070f4a 0x2b943d247c58172 0xb2c0ad868c8fc7 0x19241ee818f1017) (w 0x208632e86630f6a 0x5bc0c9863f164d 0x2c9c28d854c82df 0x16e42fe84ed09fe)) (q (w 0x110415882cb05ee 0x1bcc3ec83c107ba 0x190c326880d0f6a 0x82413c816f0c8a) (w 0xe8c41088bf0456 0x35c3e284d109be 0x2e402a87e301a6 0x3fc08b86208a9b)))) (q (q (q (w 0x109c0a1818506a6 0xbe414a82970482 0x36410387491692 0x45e3e280b90746) (w 0x64c45f8209164d 0x231a31fc64d0c26 0x4bc264464595ca 0x5740a1829a8e93)) (q (w 0x90411f8a7d084e 0x3641038b4905f2 0x2cac34c429b8172 0x65e06c81968d33) (w 0x15c3a081170535 0x11ec473429b8362 0x244a410c0570fb3 0x144c2d885b3067e))) (q (q (w 0x1da42c78b291282 0xe8c14d88210ffa 0xa6e02b80b90b3a 0x1d6c1ca84190995) (w 0x13c02a812f0e42 0x1ab43f187af0882 0x132420c875a8997 0x1c8407f838700aa)) (q (w 0x1aac09781310c56 0x117c1df88a30656 0x1d843f5844108ce 0x235c10588be9043) (w 0xf041f082ad113e 0x1d8c40687b509a2 0x3fc32286230c42 0xe8c17c84cb08fe)))))) (q (q (q (q (q (w 0x4aa41ac0550172 0x1d8c03c868d0496 0x4c416582d10e42 0x1ed408183dd025e) (w 0x1aac35084950c56 0x119c22f83bf0656 0xa443ad83a30882 0x2dd203cc7eb0ec2)) (q (w 0x1a34072824b092a 0x1d8c26884ed13ba 0xf7409782cb05a2 0x1a8431587b50206) (w 0xa443ad83d90d56 0x134446b854c81cb 0x3941e082ad0eca 0x33c10e807914de))) (q (q (w 0xa443ad8055106a 0x16ec3a081170e9a 0x6c414d87eb0ec2 0x15361d180570172) (w 0x15bc37c82630449 0x50c27084e709d6 0x184c31f86dd0e32 0xf7435b86b3119a)) (q (w 0x15343b1851d05a2 0x3941e082b10bfa 0xe8c03c8a6f0eca 0x45c3a685bb043a) (w 0x20d406980d7019e 0x1d84148875b00aa 0x6c43a0829b0fd6 0x235203cc0570172)))) (q (q (q (w 0x120423f83db15aa 0x20d406b80d300f2 0xe8c148875b00aa 0x6c402b80b90e82) (w 0x1e614d87610fd6 0x15c05c84cb0e81 0xa6c3b087eb0362 0x148c4108b5081cb)) (q (w 0xe8c07284730df6 0x6c402b80b90e82 0x163c14d87610fd6 0x2ae2072c0790ed2) (w 0xa6c03c80e501b2 0x2cc02b407980ae 0x45e1d18b7681cb 0x227c33f820f0e99))) (q (q (w 0xf041f08253055e 0x188c310880d0f6a 0x2d243ad805501fe 0x1d84265847f0522) (w 0x1d8a107c3a3022e 0x1c642e785c113fe 0x98e23d87a5119a 0x1d0402b80e5041d)) (q (w 0x83e03c87450362 0x36414dc2530e99 0x1d1402b820f07c3 0x229c2ec420f80f2) (w 0x4cc3d744cb8a6e 0x229c08a890089d7 0x13aa08ac6fb0552 0x15c072811508e6))))) (q (q (q (q (w 0x83c3b480790e8a 0x148c37a84ca81cb 0x1f8c3b1847309a2 0xa443ad80550c8a) (w 0xe8c07287610166 0x1d140d8874100ae 0xf84107876900f2 0x39603c874500ae)) (q (w 0x1ff423d80b309d5 0x3943f580570b3a 0x1e43a2805707c2 0x13ec05e818680af) (w 0x95c20e874d0eb6 0x1cc402b85830852 0x277c267810480f3 0x13f43ad841d04ae))) (q (q (w 0x12a402b83d90e82 0x9742f687650b76 0x1d8c27c87e681cb 0x1e42f6876501ca) (w 0x1d8a03cc73100ae 0x13f427d876516b2 0x160c214841d0eb6 0x1d1403c87fd0ed2)) (q (w 0x15c2ce873104b6 0x45a072c7d900f3 0x45e06c81058166 0x624131856b11f9) (w 0xe8c3a080b30fc6 0xa243b2847b00ae 0x3943a2825901b2 0x3943a2829b00f2)))) (q (q (q (w 0x40c0c5822a81cb 0x95431586130e82 0x65c46d874d0d56 0x176413c88a70e8a) (w 0x4cc29b85390166 0x15c1d184d113be 0x1d140cb874c830f 0x24120c4c25904aa)) (q (w 0x16cc1df81330316 0x142422087450172 0x13e43b28a070512 0x61c3b181890e82) (w 0x3943fe87690b1e 0x15c2ce83a300f2 0x39649b80fe80f3 0x13f43b282890e8d))) (q (q (w 0x61e268875b0306 0xeec5a482f90895 0x81c05c84d107b2 0x9543a2874d1496) (w 0xeec0c3874104b2 0x1d8420c841b0e62 0x15c03c87eb0b06 0x29f43df87d0830f)) (q (w 0x9543a2874d0172 0x13dc3a0876504b2 0x1d6c0c3876309f6 0x1d8420d84190e62) (w 0x15c03c87eb0b06 0x1e6144874480af 0x61e26a85bd09b1 0x626160815709b1))))))) (q (q (q (q (q (q (w 0x13ba0c5c03d09e1 0x54452641978a72 0x1c6c58841b18582 0x210c3ee8b10841f) (w 0x98e59d84f084bb 0xa262138b390f61 0x65a14dc9370455 0x22ea0cbc1a91212)) (q (w 0x14bc50142a98572 0xf860dc856485f3 0xc5643d84d7062a 0x160c30684d113a2) (w 0x1352225c4d113a2 0xc0ac4315862a 0x21ec1f084d68997 0x21ec0dc84d687c3))) (q (q (w 0x133e0ad8a388373 0x13ae10582091601 0x2aaa106c2a10419 0x15d426a84d70d22) (w 0xa8628485ed10de 0x252a29fc53f1255 0x774101454d88e6 0x271a042c08d010a)) (q (w 0x1d520eec6830cda 0x159628d851d13be 0x8f2022c0450201 0x16fc29f45b38006) (w 0x16f616481868a7f 0x12448845cf8006 0x17660aa89448093 0x2be2306c53910b9)))) (q (q (q (w 0x50c111463f8a3e 0x28421d83b88c8b 0x85446482770143 0x1ec0f48b728877) (w 0xff4578407b80fe 0x19fe2f989ec80ff 0x10d2348c40114b9 0x1c03e46f588b2)) (q (w 0xaae29b82aa80fb 0x2b1203dc1e300f5 0x13dc3e941e38752 0xd5627b83548df7) (w 0xa3a1b6c36d13d1 0xca403e428f8506 0x1d1e02a88a080fb 0x19fa3d2c3a31341))) (q (q (w 0x1e4233fc12f08e6 0x9423d7c4fd09f6 0x16c18f47bf8af2 0x1f4e4bc84e48fa3) (w 0x139a3ecc8af0c41 0x51411347e38db6 0x2d142b789429043 0x5ec346483581b2)) (q (w 0xb0418e485d85ce 0xb440b18b0c9113 0x4562f08114913f 0x228626885370111) (w 0xb2245dc0b30e71 0xc3c4e748d58672 0x240c0d4430f89a2 0x1eb407e48a7914e))))) (q (q (q (q (w 0x17b428483148f5b 0x276a18ac4d11006 0x13540c385af004a 0x239e15e885f1506) (w 0x14245378aa7083d 0x29b422548fd9006 0x17b42848a6f11fa 0x23f649884b48897)) (q (w 0x1fb43ae8a6d0ec1 0x189407e49018b3a 0x11cc23d8b1a8c4b 0x1d6c1bb8133131e) (w 0x240e02b89010eca 0x1ff423d8133131d 0x1d9402a83771206 0x239c3a0859d0eb6))) (q (q (w 0x15c48084d10eba 0x13443ae88e70896 0x112e398805707b2 0xb1c433802507ad) (w 0x9ae02a826a9203 0x1d72481c4d110bd 0x954225490580ae 0x76e0ed81a88897)) (q (w 0x13ca225c44b0e99 0x2d4c313491385de 0x13440a88866922b 0x9ec13f86569257) (w 0xa7c10a82509263 0x1a5c2678818928f 0x2a943ae44cf95d6 0x1d824b0c0571297)))) (q (q (q (w 0x25b606c80fd0266 0x11ec5758a391031 0x1f74120815b0ec2 0x25b431087b90f6a) (w 0x112c10380d912c2 0x11cc46f87649033 0x2b6414985db1512 0x188431587b90da2)) (q (w 0x1da42c7813301fa 0x20644b087fd0ec2 0x206622580d90b3a 0x3643da87dd099d) (w 0x4cc07e44cf88f6 0x160c3fe84cf0c42 0x20644a587f10ec2 0x112c02b80d90b3a))) (q (q (w 0x202c1f1444b8e8a 0x112e22587309017 0x29e2022c0d70089 0x15943ab48198286) (w 0x112e058844a8acb 0x1d1246fc4fd1605 0x81c40c494b8896 0x25864c681009033)) (q (w 0x2bb24b6c5130655 0x252c39843ab8756 0xa5c0ae88c29297 0x276e2298830931f) (w 0x27a619c835b0655 0x180a06ec0dd124d 0x249e49880ab0176 0x142415e8a6310c1)))))) (q (q (q (q (q (w 0x27f61d783d093db 0x197c07e446188c2 0x36409980b10cbf 0x1ed43ea49ff840e) (w 0x3f431186211036 0xc3e284830e8fab 0x40a501c3af0afd 0xa6c0814915922a)) (q (w 0x281e1e784d48537 0xc1234bc6971645 0x1f3c42c481d903a 0x277c4e8852f079e) (w 0x1f4a1e7c8030a12 0x1f3e4a182410ada 0x1f3a3e9cb6309e1 0xc7a41ac8350ae2))) (q (q (w 0x36441a49438706 0x13d241ac16305a2 0x13d629d817b05d6 0x2b6250dc0970191) (w 0x2bf426c428d851a 0x29bc2ba8a3a9473 0x20b628487cd105a 0x1ebc3b884f90edd)) (q (w 0x1d6c27b87628f5f 0x15c44634a3b8eca 0x1ed416588249497 0x56c31084f30f72) (w 0xf9e06c83e70202 0x1a32279c4fb1069 0x4cc39c4825832a 0x114e22984b6906b)))) (q (q (q (w 0x7e40d44a4f86e6 0x1f1e09987c683f3 0xd5637d856906a9 0x1bee15e841507a1) (w 0x114a52bc16304b9 0x12c4f0445386ea 0xeae1d58b1494b7 0x14aa057c04b015d)) (q (w 0xcaa295c5c103ae 0x1c021c2c38d070a 0x297625a84b3088e 0x2ada531c3730645) (w 0x36c5894a798a3a 0xbfc00982b481b7 0xf6c3e94a7d860a 0x3644fc47d38596))) (q (q (w 0x2d4053860493f3 0x29fe4a587388c0b 0x283a496c2d11259 0x3145334a0f8a36) (w 0xc8401b83169513 0xb44371816a952f 0x157411d84e682d7 0x66c190423b9086)) (q (w 0x134e26982348abb 0x5ae3da884302d5 0xfca553c4051441 0x23e2555c3ad07fa) (w 0x220c1df4ab78a5e 0xf3e2f683ce9573 0x22aa562c0b901f9 0x22ae09984550506))))) (q (q (q (q (w 0xc941c585430abd 0x5740b045438346 0x184c40c822282bb 0x27420b0c2070ce6) (w 0x2a241e8455f857a 0x28242614a8987ae 0x13f45614a09892a 0x57437f82409587)) (q (w 0x2b9610380a7016a 0x13bc276804102fd 0x89442885a495d7 0x169614180bd08b2) (w 0x2bb6314883f168d 0x23de05e8a0111ed 0xe724d2c5e51349 0x117c19383290be2))) (q (q (w 0x4f426082910b22 0x9421cec45f098a 0x1443b545f18082 0xd5c19547258e4a) (w 0x28562468a149403 0x19ac05e881b13e1 0xe76243839c95e3 0x2dc08180130789)) (q (w 0x1b1c40686d10c56 0x2bf615e84dc95f3 0x3f2580c28313fd 0x672007c101001e) (w 0x2c0e0a884d90042 0x2c3659280411659 0x2872322c2810c89 0x4c35e4b118afa)))) (q (q (q (w 0x40c1e283bf005a 0x11ec1aa4b1381fa 0x1a9616886a4962b 0x14fa146c2070519) (w 0x117442c4b198bc2 0x148e24785229637 0x2a8a26dc51309b5 0xd9c5474aa38b1e)) (q (w 0xefa547c12b06c6 0x11cc4d74b1d874e 0x14cc17883fa935f 0x2c8e2ed85dd0aee) (w 0x1632594c35705e1 0x1bbc558458d852a 0x2cd614b8ae6965b 0x1e9e15785010f4d))) (q (q (w 0x218a423c8470849 0x28843a54b39891e 0x28fa59dc68d09de 0x162c1774b458b2a) (w 0x101c07488408b17 0x115e22b87a69083 0x2a605480b70c05 0x13c427681e50a81)) (q (w 0x1e9e20083d4816f 0x83a52bc4f914ad 0x83e33786730dba 0xf42570c05515c1) (w 0x4ec03e4b478826 0x121c514407d892a 0x280e2ca8a02892b 0xc6a438c8711149)))))))))) (w 0x70419e8159003e 0x18dc8a509aa 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(7,1261025489527685125),(11,762589200042668544762002423814),(13,130868728892618215167950853),(19,990910679573217413),(28,113260906021007),(34,10330568516987066195975),(36,99136086609449551411879943),(43,16979255381),(47,127006949040225),(54,17181712537),(56,3579060210201847570464),(58,539804728798110070748749037703),(60,16980516916),(61,8523413693230765957263),(62,123708950913159),(63,1139534415213011077),(64,1013428127551529110),(66,594274089346039146732810502280),(68,140203706343650),(72,38388006895679902000422967),(74,131407143289007),(78,1153038616421261446),(79,100067639189659),(80,117661972979867),(84,1824004580007124998),(87,1261030437799796741),(91,9372026980363782439110),(96,117111478493331),(101,116560313385109),(102,140204712763580),(109,1787976884513071108),(110,11437373169107428777991),(111,3173083187703512612868),(112,10268893316),(114,1391626030229389320),(115,14564270176),(130,436896998315204630),(136,1017933926738911410),(138,140204712902837),(139,436896998315450393),(140,1253430),(144,7674638251220450508936),(146,628941247698974383220416757902),(159,990910679572709509),(167,16912982196),(174,17531453724441157293981700),(176,71946229990064425484256049839284043780),(181,562163752206666397268494633638829773340676),(182,10847144917140509089798),(183,49183728013849457856023566965331263494),(185,130857387352233),(195,9335070422577039343748),(196,124258304303237),(197,1040455772025315463),(203,9408879933363091505321),(208,567488191557648428),(215,13577312605488242360365),(216,127007083274373),(218,11363685274753373192237),(219,111225344837124888237309997),(220,1062973768954421416),(227,138554573168781),(231,1720444884831576111),(234,14093884496541143916583),(236,124258572869796),(237,105015844151468),(238,314470925933343354736255344681),(239,1144046262788145329),(240,13614165527149926465544),(241,3579078225700204052500),(246,132506319167657),(248,841824919413315696059228405764),(252,1085469776657350801),(262,17114325164),(263,93998668456996079970009126),(272,227799103071384261606997393420),(284,257519336601526065335468851208),(285,1022571721747150195295640870967),(286,591805162583386717836973244550),(289,972894631460675720),(290,17181614233),(302,124826276857169123925016614),(305,9372026980363782176934),(306,114859316620739711664037924),(307,155039394127890),(309,13023730101353877544980),(311,123709689569481),(313,1148536666665328775),(314,124258908332187),(324,762659318920820336917485920260),(326,26296424243129542303227924),(327,229256563695669),(328,17181712585),(332,283758665985802284),(333,18135842811238431282331656),(335,140200551833772),(336,1139543211104600252),(337,824256600089084054),(338,8523368653936024158343),(340,139103389196489),(341,8818584112558756855958),(345,2804229396311381688324),(347,279805582297442758076450619465),(349,972890232943943813),(365,30830929165428868883472390),(380,1085494518957596873),(384,2793753),(389,7969930299079092543621),(391,9335137995813507465384),(394,9335137995814312771752),(397,5111761499650803220531328954204325),(401,224306412503116),(422,972895731307806868),(424,15237582624165011775561),(425,224854020571180),(426,4685981958111276752969),(428,9445746396616225054880),(438,38387564205347329960124424),(445,4169450589554852831249),(448,15237433991081979469849),(450,119860794826897),(455,72846082621492610465308804),(457,995412079304810661),(461,8855455092055700259016),(462,9445872500154771898583),(469,123625283051928447866822660),(481,227806659927749087301925502988),(483,17249067104),(487,1139543212379775073),(496,77380144848953566018568360),(499,589329277375936477927898816520),(501,68725181423666),(502,562996688168910901),(504,4649007398023202455628),(511,1085485721992159433),(528,1531276106215890964),(529,12986944727088527310875),(530,12617964804669589348377),(531,11363577185613537116185),(532,327704),(533,459421591710056492),(538,4612100396326377119764),(540,68725315903541),(541,619038331847659695132846284983),(545,6287861431433450082987026082316294),(549,76473081297118850762317849),(553,1585329197751574560),(555,114860497212371975625351241),(560,1139531116745236676),(564,9445881522748665798861),(565,138553499295956),(568,314474553079800153585719410768),(578,1153054011731583152),(581,442392),(586,8302021240249378291847),(595,69823731201487537983512728),(613,810742502202318983),(615,124830113842983000930181145),(617,8744644003431160627348),(621,1139534964297597092),(628,89464679944432381115809817),(629,59485062437019034444321240645766553604),(633,3800421132487614603289),(634,1040455772629491847),(643,4575283472122610548780),(647,17114734808),(648,9445872508950126370961),(657,1148557009174143191),(658,111225861386506744799559727),(661,7748786679091591283086777245089855),(666,1153061708514443436),(671,77380661434356521609183406),(673,76775681912113108325081253),(675,13208364209916567248966),(677,25691813727839492241530886),(678,1153061709319430239),(680,10330568516986596392967),(686,7969930299079092674725),(687,129757875970249),(690,8855256880339204448310),(697,1927607717301207090),(706,2920924503773931374014305013145632),(709,633893310308999296356407574662),(710,1720444884026351671),(715,1531292598621872153),(722,4612235516961259692082),(729,591805162583386717836973244549),(734,626465972009548977187404972164),(735,1153061709319626942),(739,38387453493361538668937248),(740,4686035992510107975705),(742,1013430876733325513),(743,626465972009548977187404972167),(748,139103388934277),(751,631424986754742959875395158166),(760,7342659925882862485639),(763,1265559329550417942),(764,213856219611140),(765,216055242866692),(766,218254266122244),(767,4612100396326377136148),(768,213858904293420),(769,222652312633348),(770,1842001386330562566),(771,99136086640987943144570948),(772,1126024165952250003),(773,1531292598487629849),(774,140203236188335),(775,1253428),(776,216057927548972),(777,3547445),(778,15385147558008749203476),(779,161082346160172),(781,15089778950056423038980),(782,213861052039244),(783,10330613552982870114321),(786,1589788262325731348),(788,3514649),(789,3547417),(791,3121433),(793,3514653),(794,3547421),(796,3252517),(799,34156250045217882449068076),(800,2576175538225075449395465706487852),(802,11363757328498919055401),(803,279807093712985176152765308945),(804,3481897),(806,3547433),(807,222657145061452),(808,1540278906014343187),(809,217707194990636),(810,2990417),(811,222105241501740),(812,1148536666665402521),(815,18135842874288826065534996),(816,3137895),(819,2140029502323630850052),(820,2548009),(822,3137847),(825,3547447),(826,314466089824205014045945143321),(827,972895730905170070),(828,762589200042650530362150666244),(829,3252549),(831,1085491218744074273),(833,11437445230550093045801),(836,3023177),(837,3481929),(838,15503769766),(840,8486502191235465855176),(841,12581147876616525348872),(842,217709342736460),(843,232759023551541112353339916308),(844,93089501958331363368271878),(845,1085491219550249096),(847,10330613552982870097937),(849,8302007728900404797638),(850,279805582297442755326731616278),(852,1013430327178879174),(854,3468402264857574031380),(856,900799093062967305),(858,1396146124611698710),(860,115759333124481663594061846),(861,119998505593084561550655492),(862,3136320334185749331972),(863,1153061709118447806),(865,99136086640987943144554504),(870,3514721),(871,436895898468384793),(873,436895897662726166),(874,27808430103891370167140360),(875,10957861432924002074662),(877,3449191),(878,3481959),(880,4132561606655657492524),(881,12618036865012607426579),(882,436895897662726152),(887,3481969),(888,9445746394417134698656),(890,562996686692442132),(891,257520848017045989605989679112),(892,31131979875570177766735876),(893,990909030104375449),(894,9335065929974743187604),(895,1787959290313760772),(896,1837530776884428881),(898,34155954870289456265691158),(899,1130522268155822230),(903,3137877),(904,1585336894333083680),(910,900803498021822473),(913,4686035991410395021337),(914,7822320286348798533641),(915,4132561614353581309996),(931,84628017435285879810891796),(932,9445746397715736690721),(933,1144046262788087982),(974,12618036868861838114889),(975,12618036870511105556559),(976,29319919527889374464344072),(977,1720444885033271358),(978,29319919527919615060738068),(979,968391031967482004),(980,124826276812127629019258942),(981,110511187443849),(982,28412966809682178847457300),(983,1080990367828746281),(984,11363577188362450542617),(985,9408812373322977894598),(986,3383639),(987,2109586025132282222282367259844616),(988,3383607),(989,2547993),(990,18740379584583234373206036),(991,1130507972356915350),(992,3416445),(993,37782916796576829731733536),(994,28412966877248819520938009),(995,10330613578273650843668),(996,14093884498193834369086),(997,1153061708313116883),(998,1153060609606951132),(999,257522661221262924919569956886),(1000,7969930299079226761351),(1001,767592648161374726387134816306),(1002,232759023736076107084845989908),(1003,1144046262788169902),(1004,1265541735216627734),(1005,972890232944377992),(1006,3383679),(1007,12987079838376621940768),(1008,7969952822025367494789),(1009,15532653963203970646054),(1010,1387141674136125465),(1011,1253416),(1012,140204713017564),(1013,17249050720),(1014,17247993952),(1015,1139532216055480524),(1016,14563311688),(1017,119302649348120),(1018,127008760193063),(1019,886458763938104537795170590758),(1020,2531613),(1021,17249067132),(1022,17248010364),(1023,29319919527919614859411478),(1024,38387896273767753061204000),(1025,16980517080),(1026,17114833112),(1027,3449141),(1028,12654934865557425012774),(1029,12618613329614141186070),(1030,3416405),(1031,29319919527918515348176916),(1032,29319919527919614859722784),(1033,1040455773166575782),(1034,3449173),(1035,123709488251030),(1036,51509349549918677013035279974718914564),(1037,3416373),(1038,257515709381291294091886379016),(1039,9335025395928628043977),(1040,11363433067675876753413),(1041,999917878962102407),(1042,127006881947813),(1043,17248952444),(1044,14094469967244232998974),(1045,279807698323500495343442247728),(1046,1153060609002799272),(1047,1855536379099480096),(1048,3320765255823988736044),(1049,117110136283270),(1050,1035911484024823841),(1051,279803768724151286813908172808),(1052,25692699239112873404039188),(1053,1022569908321486752808014635049),(1054,29319845709414273399390228),(1055,3514709),(1056,123709488152729),(1057,3383655),(1058,9335052421375286984858),(1059,11400479695804758941721),(1060,9445881507353825247385),(1061,10201341985),(1062,15237506058024618049606),(1063,85838345315539250143461388),(1064,3121461),(1065,4612235510911798231065),(1066,1391681012522254396),(1067,37783433282875301464145940),(1068,119861063303365),(1069,1711437685778554933),(1070,127007083323527),(1071,124259109773476),(1072,972894631594893460),(1073,1013431976379195542),(1074,1711436586065502268),(1075,124259109470341),(1076,108312969494662),(1077,1157563659545469103),(1078,4612235516961259929653),(1079,1153060609606951100),(1080,1135039062661013700),(1081,127008760733831),(1082,990910679573217485),(1083,8117549295912521187534),(1084,1153061708313157822),(1085,1062973768954380456),(1086,1017933926403367090),(1087,11474892717531469922364),(1088,4612235510911798231076),(1089,1387154318989631508),(1090,9335070427524841701544),(1091,83023128215684),(1092,972888033719287941),(1093,1040455773837779079),(1094,3449175),(1095,1035941177416278159),(1096,3449161),(1097,2892105),(1098,279805884528888644087987830792),(1099,257520848090832965900962103304),(1100,1153061709319880926),(1101,38387896201690914952200230),(1102,15532626928410053623816),(1103,7261417109033268289162141384499241),(1104,17114652879),(1105,27808430166941764950343700),(1106,1135039062660972740),(1107,9445872497403442348204),(1108,1878069772278267964),(1109,4612235510914549719065),(1110,37783433305410893599178784),(1111,1860016886029533206),(1112,9298240001319292731525),(1113,12618144956902162448454),(1114,8523413693780588937384),(1115,2793801),(1116,1017908634884292744),(1117,1035911484024725525),(1118,139103389196452),(1119,11363577184513824161817),(1120,9372026932528314458153),(1121,1396149973036736550),(1122,38387896215219308503482400),(1123,12618036865013211799574),(1124,1126024165750956215),(1125,37783433354950489835978772),(1126,3514711),(1127,2810167),(1128,7969930299079092478085),(1129,3320765255824928448516),(1130,954878033391034500),(1131,15168208933),(1132,1139534965237235890),(1133,1531277205324841013),(1134,29319845686869884097691656),(1135,99136086532888357612363801),(1136,1384472),(1137,1384500),(1138,139103053717710),(1139,9335070431924297564328),(1140,12987016787981905764384),(1141,17181630677),(1142,1080961229026295973),(1143,38386973855493775927328800),(1144,132506319429833),(1145,140204578291884),(1146,1396163716931960851),(1147,4612068869479718101042),(1148,15973802182),(1149,131951059410985),(1150,279807698175895012607363776544),(1151,28412966809694825110355993),(1152,1017934476562047109),(1153,127007888842916),(1154,16980279383),(1155,68310359903299754909147156),(1156,1040433780048076967),(1157,114860497212360430753120276),(1158,11400650838089163833364),(1159,227806659853984634505198206984),(1160,99136086609449551411879944),(1161,71939609626716073085943942),(1162,257515709381291294091886362632),(1163,8191322747111268819079),(1164,1711498158918287452),(1165,767599902602380218662916603942),(1166,1144052860663316653),(1167,1499188),(1168,99136086609449551411879961),(1169,108202698242201285109932073),(1170,14429642806),(1171,274748717414916102),(1172,15200680126069894455316),(1173,127007888580741),(1174,812120101642940573180854870041),(1175,1711436584052219964),(1176,222105442885678),(1177,141304357945456),(1178,12987016787981436035104),(1179,2531609),(1180,1337586683192983560),(1181,10330505466592283009046),(1182,1585335794821480473),(1183,1711436584052031547),(1184,17114587340),(1185,8892303534860459884680),(1186,139103388934308),(1187,9408681751339047633046),(1188,999917329072070806),(1189,1139537711398584407),(1190,14967038078),(1191,13208337187768711176199),(1192,10330559509787811454981),(1193,1071983720075550921),(1194,99135754491495030974652441),(1195,99135754568059523376398344),(1196,10920940888539839766533),(1197,999917878962077719),(1198,1085494518957400239),(1199,257520848090887012944982867976),(1200,29319919473846178935914504),(1201,108202698242201285109817351),(1202,1589840494832894014),(1203,1932097572630560800),(1204,89464348038150891455676424),(1205,732948758678933967724783665156),(1206,139104127500494),(1207,999917878961037335),(1208,9482775003198496850098),(1209,138553499295951),(1210,38388006895683750760775712),(1211,1148550411634589793),(1212,2941239),(1213,1824027674583752780),(1214,1783495277937418316),(1215,120960709206164),(1216,140203907539157),(1217,14967038156),(1218,140204713017532),(1219,257506036793998641153001570312),(1220,140204712902846),(1221,12987070831177568526368),(1222,1265564827913945120),(1223,11437553313092724973609),(1224,981902929958609095),(1225,968391031363379333),(1226,972895731106570441),(1227,7969925795479599325320),(1228,8523413684433464918150),(1229,594278926931101696093542547592),(1230,972891882211819653),(1231,7969952822025031950483),(1232,29319919527918515347783700),(1233,1080995317645164735),(1234,77078356133924276428062926),(1235,1144052860663341242),(1236,8191327264457543311495),(1237,8523395679932774531204),(1238,1720444885033402462),(1239,972895731105652807),(1240,11437445226701466550279),(1241,51509674068472335329081600336944316420),(1242,1148538315999994054),(1243,1076486768202145926),(1244,8302007727800893161668),(1245,10367579136662780379184),(1246,123709488251033),(1247,569517707998579934010404946054),(1248,69521204589670402100478086),(1249,8486475169636828758163),(1250,13208377720165357969481),(1251,14093884491596093440062),(1252,279807698175895011507852148768),(1253,132506319233197),(1254,130857387704417),(1255,15839584420),(1256,15839584452),(1257,15503753325),(1258,15503040581),(1259,972895731307823254),(1260,1013430876733251732),(1261,29319882625419318772744236),(1262,127006882062471),(1263,15973802081),(1264,1842020078028251140),(1265,6936816844380297962602180143947780),(1266,990910679573217349),(1267,120960709206217),(1268,131406270963909),(1269,29319919527921814218211350),(1270,9335137987568781041812),(1271,137454457340082),(1272,1387141674270367764),(1273,124258304163973),(1274,1724929240522702916),(1275,1585320401323032601),(1276,10330568524685056933913),(1277,1531277205324726297),(1278,990912329042010308),(1279,3579060196456274501657),(1280,119860794851527),(1281,1148542164492001458),(1282,1148544913740783817),(1283,1062973771706212565),(1284,68010194893606654997430422),(1285,1387155418501259314),(1286,1067452079008948356),(1287,1153061707439792191),(1288,8523368657784315347080),(1289,1153061708514320574),(1290,77379554463065167384281233),(1291,972895731106570390),(1292,122060220833942),(1293,810731505945059460),(1294,972894631594926228),(1295,75566387103578757971460242),(1296,17114603736),(1297,14130701413602044952646),(1298,8302007727800557535380),(1299,9445881507353825247377),(1301,122060220833927),(1302,76775645023140106882039943),(1303,127007083274375),(1304,17181630665),(1305,16175079640),(1306,16175079639),(1307,139104396001444),(1308,89468849462566580436410376),(1309,131956832010345),(1310,10330505461644010897425),(1311,77380661420845722727334094),(1312,1139528917520589001),(1313,1387177408398270484),(1314,1130525566757953671),(1315,123709488177287),(1316,1855516035382657060),(1317,12618036865012607639574),(1318,15503753380),(1319,1585320400316342304),(1320,972894631460675782),(1321,16980386008),(1322,1040449724912943272),(1323,124826276857168573564903465),(1324,140204713033950),(1325,15089828488003660734473),(1326,15054128493344745832480),(1327,120411020517526),(1328,999919528296767638),(1329,15052980062794308763721),(1330,1017921280006226052),(1331,950367285595668612),(1332,103374594981762691779313686),(1333,38386715538020300621275180),(1334,17181712597),(1335,1139543211641307304),(1336,38388006954232195318456352),(1337,9445872513898734149806),(1338,2793783),(1339,14020088513049064284205),(1340,14093884491596093415511),(1341,15385147558008279416877),(1342,812186592599899358982828531782),(1343,9334863232799689334808),(1344,139104396042404),(1345,17181614281),(1346,139103388999853),(1347,118211795820692),(1348,66498890031618931985547417),(1349,130857387614409),(1350,38387896273748508990152742),(1351,77077212323189069018562710),(1352,14093884498193632993367),(1353,12544348973408069525524),(1354,1261021640901402632),(1355,972891882211803271),(1356,8523413693230765883526),(1357,140203907522761),(1358,8744729581171271827592),(1359,8338901211549661692040),(1360,140203907670242),(1361,140204713058492),(1362,16980386005),(1363,17114603735),(1364,4612122914324513988628),(1365,1013431976379195590),(1366,1139534415213011092),(1367,13577312602188096593959),(1368,7464233777429770646554098381996108),(1369,999917878961578119),(1370,1040455223477985427),(1371,132506654990534),(1372,102770058275970783923052564),(1373,1153061709319733421),(1374,30829305680793252013326340),(1375,108202698242201285311119367),(1376,12685050031),(1377,111225344864155832655675433),(1378,10330559516384881221654),(1379,1022632168259496368033604354070),(1380,4686022490505305563183),(1381,999917878961954963),(1382,549710667369995835210221011076),(1383,1040455773166313607),(1384,1783478785128718412),(1385,8744770122914773704864),(1386,27203967239142594794635270),(1387,990909029500002437),(1388,11437373172956055117849),(1389,8707881132868618485957),(1390,963883583378350217),(1391,130857387704455),(1392,84627943648308485461057558),(1393,12544848909800682725396),(1394,8052884153005523859052699559600149),(1395,37783101318059662709833774),(1396,15237433991081509568537),(1397,8781690634856698331304),(1398,15827698275141298602004),(1399,1013429226996031622),(1400,1400666217383387189),(1401,38386973868998523199995908),(1402,89464347903039054343864345),(1403,1035941177416278183),(1404,13023815693936053395461),(1405,314474552969101674194794111049),(1406,129756667912356),(1407,84931097580054907558871062),(1408,4612122915423690072089),(1409,1017910284151734405),(1410,123323420671532149682978848),(1411,14093884498193834369118),(1412,30829748429675369062522886),(1413,1013431976379195575),(1414,140203907670151),(1415,13208422760010325221414),(1416,972894631259168916),(1417,6896712539471997906047565113270292),(1418,4685981958111478079561),(1419,1012738319093439253095324467204),(1420,9408979020254427988142),(1421,1013431426489106629),(1422,1531274456545263635),(1423,1040455772025577607),(1424,1837538475210555468),(1425,42540468476322859470383818767812706438),(1426,140203907670214),(1427,1783487578738401321),(1428,1035942826683719814),(1429,1387137825308483604),(1430,8620331124837915860719091705299020),(1431,108202919607636518030991401),(1432,139105067212996),(1433,111225344837137533896097839),(1434,2576175538829759688598220207243319),(1435,1842018978516606982),(1436,1148541614467752086),(1437,72544072590577029636014246),(1438,314474553079782138635239276582),(1439,103670075013913113367658534),(1440,139103388934313),(1441,8892371099299224060073),(1442,77380661375804228358594766),(1443,990909030104375492),(1445,140203236540591),(1447,76171182090807096301387908),(1450,132504910110884),(1451,99517816225964),(1453,9335183037310157815977),(1454,10330505457795518857223),(1455,69521204585161854402232454),(1456,26297272802364132197343252),(1458,567488191758958631),(1459,111229698309275175898185797),(1462,4649142491166938669095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ea514c0c507a9 0x211c3d845fb814e 0x10d411448478746 0x1f041324229921a) (w 0x159c2d142659036 0x23de14188f6886b 0x5ae026804702d5 0x12da0c9c9390325)) (q (w 0x24e61b9890d88a2 0x1d624b0c05512c1 0x299c2e64b4989e6 0x2d364ec8025057a) (w 0x299a35ac1630d69 0xd740414a67857a 0x142c26a4083811a 0x299e533886086bb))) (q (q (w 0x1f3e0b182d10f9d 0x11c0b487d90201 0x2d461d687a682d3 0xeb401480250f4d) (w 0x11742318a008f4f 0x2162262c4c50992 0x26ac1fb842d06be 0xd941f9435f875a)) (q (w 0xd941fc4b5389da 0x1544b44b5986c2 0x11c017810092d3 0x62e0c58998805f) (w 0x232351c2e90d45 0x267a043c0870246 0x9f40ae41238762 0xb6e1a782da933f)))) (q (q (q (w 0x2d8e14285030b4d 0x298215ac32f0569 0x126c42c4b69890e 0x4cc02a889696d7) (w 0x28a615f8a2896df 0xf4a5b8c5590641 0x21b25b9c3b10186 0x200a2b5c56b0ae2)) (q (w 0x11ec4ba486d8812 0x2dd604b8a8692eb 0x1ed457487f507c5 0xb0c51247f581b2) (w 0x2ba61948b44944b 0x1304083835707f1 0x2baa1acc48d06b2 0x1543724b458346))) (q (q (w 0x2cfc1078a6896ef 0x22534c16309f2 0x2dee0788b7981da 0xc0644b7d9356) (w 0x19cc36d87f696ff 0x2e0623d86ac8fef 0x26323d2c44d0f49 0x187e09b861f06fa)) (q (w 0x9d243cc8791399 0x1024287498d8142 0x9ae13588e89707 0x2daa5c2c36f07e1) (w 0x1fdc38a44a18942 0x1e8a3fbc5c30e36 0x1ae623d80d90d72 0x23e427780410b15))))) (q (q (q (q (w 0x1d1a5b5c29109a2 0x15fa180c5970602 0x25c04c83f5086e 0xd7c04d857e812f) (w 0x25c1e983d50862 0x274204bc4d1075a 0xd7e42c80998a16 0x17f2218c625096d)) (q (w 0xbba21bc04d008e 0x11b2312cb25161a 0x3a45304b0d8676 0xb541678ad4964b) (w 0xd5c3e587b2970f 0x103459247b386b6 0x10041d683f2964b 0x2e2e28689d09713))) (q (q (w 0x2524a7c94f1361 0x25629e854105c6 0x171229ec48f1349 0x1344567452b8a56) (w 0xb2c23988968b8b 0x160a4d2c3f707ea 0x221c50c49b18bea 0x1c5bf48879456)) (q (w 0x28f609b8a3c959f 0xad618282b50605 0x2262181c5e308d1 0x163c2ed8a7303ce) (w 0x9c443897e860b 0x236a234c3ad0802 0x184c05e85e39106 0x220e363880d0da2)))) (q (q (q (w 0x2d025bfc1e70a81 0xd0c1644b4189a2 0xc3452640238046 0x13440cc819b09e2) (w 0xc3605a85fa8333 0x6ee13481bb03b5 0x21f20edc2e7163d 0x71411a4269876e)) (q (w 0x220e2c15309ae 0x55c004423590ce 0xbb458f4235846a 0x21f61d988d88bf7) (w 0x55c19582c509b5 0x166c194854089b7 0x14dc501832a91b3 0x1c7447d81908a6f))) (q (q (w 0x15fc2ea82508e3b 0x280e4ee80088bab 0xfae1f580bd0de9 0x145c37ac85909a9) (w 0x5344a381a8963f 0x23da4a3ca4d0c1a 0x1e5c3c38b8d8746 0x91c35f47878efa)) (q (w 0x2241dc85d50af2 0x5f426884110bd2 0x24501803f05da 0x293450689d0848f) (w 0x107c12a88590af3 0xb9c1768253048e 0x95c123c0091406 0x15e612985788d7f)))))) (q (q (q (q (q (w 0x1d1441c80b90e61 0x5043af875d0746 0x2244b884d7040a 0x94c1dc84d10b06) (w 0xcac2bc8341055a 0x95c00482ed0d7e 0x1e5e5678b108af3 0x94414f851713a1)) (q (w 0x94c2bc88590f2e 0xfc35f832b02fa 0x251a2bcc2570012 0x5340cb46bf90b2) (w 0x17541a0821509ae 0xee40b984d1128e 0xbb401f85790d7e 0x5ce004832b02fa))) (q (q (w 0x65e1d78acf07a9 0xd0e1a3834313a1 0xd1e3a581a70b35 0x5622bcc2bd1715) (w 0xaf42bc830b8616 0xc822bcc4151206 0x2c454a45d58716 0x27441c98a808d7f)) (q (w 0x5b412043938a12 0x75c4d6416d847e 0x124458547978f46 0x126e24d8b248f47) (w 0x294224ac3b30929 0x127c3d949478826 0x12962528a8e8f67 0xd624d6c2e916a5)))) (q (q (q (w 0x13ec4964359880e 0xfae14183ea880f 0x25a2496c4d11675 0x36434b496989f6) (w 0x1f3e27d87ce8d2f 0x5aa0b4c0d502d1 0x6c4004416b80aa 0xae404c4a03945e)) (q (w 0x15ae2b588f6941b 0x1b9c191847f0a55 0x35459b452b9642 0xc8c21b81030202) (w 0x1f92373c47d12fa 0x134440947e58506 0x28be1758ab69027 0xebc004832b114a))) (q (q (w 0xf5c1ea8123068a 0x28bc1954a5189a2 0xf7a1aec4d106ba 0xb6e06c842505b6) (w 0x13221efc49108d1 0xd144e844c98f66 0x28be29c88f28f67 0x240a540c5e900d9)) (q (w 0x62c1554a8f8466 0x58c28e87f6952b 0x2c463f685829617 0x1732590c2ef016d) (w 0x1f4a592c3af08ba 0xfc0924b3789a2 0xd8403d81e705de 0xc5a7407b8e96))))) (q (q (q (q (w 0x134405b8999064a 0x2cee1778998824b 0x29a606c847b14d1 0x21e62f3852d10f1) (w 0x134448182bd0635 0xe941d38ad48637 0x1e8256ac3c5077e 0x296c08147a180aa)) (q (w 0x1c044864a5b81fa 0x2c1423c84750646 0x1e5e23d8796921b 0x1486290815f09c5) (w 0x7e2166c2cd12ad 0x17cc14841f983fe 0x66c19e84dc83ff 0x1f6e15c87db062e))) (q (q (w 0x255e56e88731331 0x22940e0833d0615 0x22a256eca4d13a2 0x1892454c6c70ad2) (w 0x27c2bf46259142 0x27542cf4b058142 0x11d41d4881093ab 0x5ae0b586c49023)) (q (w 0x23224fbc45513ed 0x722464c1a911e6 0xdac25a41c98046 0x3cc251894896a7) (w 0x12bc198859e9293 0x1341834b8b88a2 0x2d7606a8b5c860f 0x2202447c363111d)))) (q (q (q (w 0x2f452148818b0e 0x117c233832a9487 0x272e26889ca971f 0xcaa5c8c5950bb5) (w 0x15a4456435f86be 0x1b1c406828311b6 0xefa5c9c44d096e 0x2e45544b95889a)) (q (w 0x2e045b282409553 0x27c406c8ad90502 0x184c339844d040e 0x2d9605c8a930d56) (w 0x218442f802514c9 0x1afa42fc413057a 0x2e3249bc7e5126e 0x11ec3d24a65840e))) (q (q (w 0x75c01886668f4b 0x2fc462828104fa 0x25d453887ff015a 0x11ec3d288ef0b0e) (w 0x2982056c44d0746 0xb8418b40bf8932 0x3d4077800883af 0x199e058874485c3)) (q (w 0xcc41bf86550a09 0x195612d873c8a0b 0x19023ffc01d0011 0xb0c28c445188a2) (w 0x19062688a4d09ae 0x1f4409248c582b2 0x24b43a587d702fe 0x17a42f984d115d6))))))) (q (q (q (q (q (q (w 0x29444e847d18b06 0x240c15e81890466 0xe4c3e648ef89a2 0x20b24bacb4116b6) (w 0xa41c743938726 0x135c0ab887a871f 0xc9445285190592 0x13b40d1817b05de)) (q (w 0x29462688aeb09de 0x1b0a45bc8b70789 0x146c1bb84fd16ce 0xcaa361c4d1139a) (w 0xb1c3d9426984d2 0x1ece26889011162 0x5e11280a7002d 0x134430487b30011))) (q (q (w 0x12742c08b9094c3 0xedc4f7449d854e 0x5625adc59514e3 0x2744526851704aa) (w 0x22845ad832b0572 0x21ea5adc21704a6 0x16042ed4b678a32 0x2324479829f07ca)) (q (w 0x232214fc4d10c1a 0x102450843e58c1a 0x14540df89849193 0x1344402829f128a) (w 0x25161278b58837f 0x94c12a830f0541 0x854088832a861f 0x284643d81a90a16)))) (q (q (q (w 0x55426a88d507c1 0x2e44838a110a1a 0x160c12b8731083e 0x1d744ae82530e8a) (w 0x1da418787670b0e 0x27ba46ac4d11542 0x17ec4348217076a 0x27d4548421789a2)) (q (w 0x166c10b875f0746 0xa416481a5064e 0x135426b887b055a 0x146c25488d50aa6) (w 0x2a843b489cd0a5e 0x1d9c226825309a2 0x22aa46ac75d061e 0x10043af88ab88f6))) (q (q (w 0xf3c3b385870e8a 0x27d62688aa10ed2 0x21a2455c5871155 0x22ac3af85fb012e) (w 0x154c26a84d7058e 0x1cc43b389f50b06 0x235412b83cf06be 0x2a843b4852f0e8a)) (q (w 0x13444e6825504a6 0x93c1fb435f8e9a 0x102440982e30766 0x21a605c8a92879f) (w 0x21a43ae83af10bd 0x1d7c5488713101a 0x1cc43b3832b079e 0xd7c12b8315141a))))) (q (q (q (q (w 0x2a84297876904aa 0x146c3a682530e8a 0x17d21afc4d1139a 0x104c5418a610b96) (w 0x1f920edc4d103b6 0x277401f8251040a 0x174c2e58a6102fa 0x252c3a287670b06)) (q (w 0x13444e6825301ee 0x21c3238720879f 0x235c1a188ed09fe 0x22c4433801f0dea) (w 0x176c00483af0792 0x183427e860913de 0x13c412582490736 0x1d042c088a105de))) (q (q (w 0x12a40ed875b04aa 0x21e26889cd0eca 0x23cc2ca8b1f0655 0xc24e82468ba7) (w 0xf3c2e98609010e 0x252c1ec88a10c1a 0x21e268825301ee 0x2244123c6ef0d85)) (q (w 0x91a1e7c7150e2e 0x21c33182478d16 0x1541e78a910ed2 0x76c3ad82550e82) (w 0x13444e6851b0952 0x3dc4a587670eca 0xfac3b3408784a6 0x94c0edc7450eba)))) (q (q (q (w 0x94c07b894b010e 0xf3e12b8730810f 0xd3c1f84087810e 0x8e44af890f074a) (w 0x1d9c26a844d055a 0x16ec14f81bf0a2e 0x2734192832d0a82 0x94c3a280b909a2)) (q (w 0x1543b284fd06ee 0x10243ad82550e82 0x21c3af82570e62 0x8e42b48906837f) (w 0x2d3c22682ad02aa 0xddc3ae8767114a 0x16f20aac7650eb6 0x1d0427e81550bb2))) (q (q (w 0x40a0aac7650eb6 0x1524379862b0266 0x6fc0aa887b09fe 0x2e426889cd0a36) (w 0x94c3a283770eba 0x1d0402a876509fa 0x1cc4204875b04aa 0x6fe043875f04ae)) (q (w 0xd3e2a486891241 0x21ec05b84ff0596 0x6fc0d185390a76 0x9541bb874109fa) (w 0x146c12984090eb6 0x1cc43b284d1139a 0x6fe043875f04ae 0xb2c1bb84fd069d)))))) (q (q (q (q (q (w 0x25405b84ff0eb6 0x68c29c853b10f6 0x1d043b2851b09a2 0xab446b816e869f) (w 0x2b8449088df0062 0x1bb4315864d1122 0xddc02a85490de6 0x2d642e885408063)) (q (w 0x204c171824f07f2 0x13fc130803082df 0x13f43a2887b0352 0x172c10b40318e82) (w 0x145c2a084d509ae 0x1540188155064a 0x1d041a7816f0eb6 0x2e40df82550b06))) (q (q (w 0x94c3a284df0eba 0x1d9426889cd0a36 0x21c3af82570e62 0x2982018c74d06be) (w 0xd3c2a085d3100a 0x10041d68255135a 0x17ec12b87310062 0x1d3412980870ebe)) (q (w 0xc61af84d1139a 0x56419280031641 0x274452688a50382 0xfac3bc408789a2) (w 0x5be202876082ab 0x1d140dfc3eb0eb9 0x5643d381da869f 0x94c4e88a4d0382)))) (q (q (q (w 0x17bc202839c83b7 0x144c195876106bf 0x76e0ed82e913a2 0x160c2e8824f07f1) (w 0x134427684f1053e 0x2dc0b78944853f 0x76c27884ed053e 0x13444e88a4d0382)) (q (w 0xa7e0d18b6683b7 0xe7643e8b690be9 0x166a1f5c2c50655 0x15fc43d81a50fd6) (w 0x2416483b50682 0x9241ce885907d6 0x76c12985fb0b06 0x224277895301e6))) (q (q (w 0x5bc26884ed05d2 0x1c1c2e5874a873b 0x135c43d82170346 0x85e2c1825309a2) (w 0x85c1a08a5f0655 0x3cc1ce816f16b2 0x76e3a6803103b6 0x29842bf80a10259)) (q (w 0x924125836506ce 0x24b42a088d913ba 0x2860d181a50e96 0x94c26885ef16ce) (w 0x252c2fa42178b06 0xd0410b439d8f06 0x85c050887a842f 0x160c268839d0bde))))) (q (q (q (q (w 0x160c1e3825304ae 0x1d2c2f7829e8143 0xb040048b5b073a 0xd8401f82ef0572) (w 0x1344050824f0d1a 0x2862c1825704a6 0xee419083e5010d 0x22943d98327067a)) (q (w 0x56400f800509a2 0x293412989d10382 0x252c2f78782842f 0x10f406580a2853f) (w 0x2419583b713de 0xaf415c82c105be 0xee40028b4e8147 0x6942cd857f14c2))) (q (q (w 0xbbc192832916ce 0x5f412782490146 0x28427784ed0112 0x95c2c1829f042e) (w 0x15fa050c25309a2 0x6941dc859b0492 0xca41648b67000a 0x10645778087064a)) (q (w 0x5f427682530822 0x27ba051c4d109de 0xf245b380cb923a 0x27404383250652) (w 0x9240aa84d10826 0x1d1405080a30bea 0x13bc0be84ed04a6 0xd84577409d89a2)))) (q (q (q (w 0xee412489ee8147 0x2d3c0d2800511b2 0x5e4192832916ce 0x94c26884f1016e) (w 0x2d9a0bcc4190822 0x68c0bec87b0682 0x106404381790e96 0x2743b0825309a2)) (q (w 0x5ca04ec7670142 0x1c0018b4f064e 0x134404488a10146 0x2e42051c4190822) (w 0x199c08141738912 0x13f40c7864b0c52 0x1d043ad812f00aa 0x50426387650e62))) (q (q (w 0x135426b833f0672 0x10642ed88f30a2e 0x5cc19584970bd2 0x28c278815b0496) (w 0x228430687610bd2 0x76c05084d1013a 0x95c3a682530062 0x15c3c1409d8e9a)) (q (w 0x95c4a5875e8143 0x1d3412981db013a 0xc54503830e813b 0x17b42848803105a) (w 0x1d82051c25309a2 0xe8c2b541738822 0x5e63a2875d0ebe 0x5e20edc5990875)))))))) (q (q (q (q (q (q (q (w 0x274427f8761080a 0x5cc051876704a6 0x135c1c783e082f3 0x12fc2aa8b6a842f) (w 0x9262f984050976 0x13c4195824b03b5 0x2dac2c5814f06ca 0xc12984d1098e)) (q (w 0x13bc127812c83b7 0xfac55b852f06c6 0x13444c6859904e2 0xca4577868c849f) (w 0x27bc13b83b90496 0x76c25c814f049e 0xc00282150146 0x2634124850b0592))) (q (q (w 0x17cc10b850d0352 0x101420c895d04a6 0x10bc4f7414f89a2 0x53c23781db8b32) (w 0x143428581a9042a 0x94c20c85f3042e 0x55405184d112ba 0x94c3a2817302f2)) (q (w 0x1d82051c0a30ece 0x274051814f9466 0x1d3412a80310e9a 0xfdc084899a8063) (w 0x22d4171857b07e6 0x15ec0c5409d881a 0xba424686a307f2 0x25844d7881c8147)))) (q (q (q (w 0x42602a89a5019e 0x1c3c548415586ee 0x2e43b4875f1526 0x1ee03d80b682f3) (w 0xd418f85570fad 0x8dc346899903ca 0x21a01ac4d10062 0x1f4451981a302fa)) (q (w 0x134401882370836 0x266419285ce810f 0x5f6268874b0a82 0x2b5c1eb80c704bd) (w 0x4260998108842b 0x85e1d6840107a1 0x25dc10084851281 0x2af2124c5e70a5a))) (q (q (w 0x3c0e9802f0ca2 0x1fd456c8241166e 0x1b14339862b0f6a 0x3640c184df0da2) (w 0x12da007c4d1040e 0x112c3b3800f08aa 0x4cc07b8031043a 0x1c84124876506ee)) (q (w 0x3e471875b0ed2 0x22842ed8b4b0ba5 0x1d1456c829309a2 0x1fea017c03104b2) (w 0x12dc239802f08aa 0x18ac3dc86d1096a 0x3c51e83790c42 0x12a43ad841f0266))))) (q (q (q (q (w 0xc406c80f707b2 0x4143f8400f8ed2 0xc406c800f05ea 0x9045b68224801f) (w 0x364338866515b2 0x2c043a2402f840e 0x3c40282590ece 0x2622007c7690062)) (q (w 0x92624c887d04da 0x92e2c9821913dd 0xb2412589091025 0x93e5a08005076a) (w 0x1de2129c0eb0011 0x1d2c01a40a18142 0x1344018823715d6 0x1fac2c142718b06))) (q (q (w 0xc3e3b0841b04ef 0xc560d1854115d5 0x1ecc07088c51412 0x106c018823709a2) (w 0xce62f9821d0276 0x13445b3823d1689 0x1174231832b00fa 0x17cc01882370672)) (q (w 0xb7c18d4339843a 0x87422e84630656 0xb7c5a6890285bf 0x17cc307821d0672) (w 0xae41858a4c85bf 0x1f440d18b670712 0xc411b825b09a2 0x96c043430b8836)))) (q (q (q (w 0x1b42f982df0616 0x2b4c1f589d080db 0xbb417480090656 0x126c4208ab50922) (w 0x106c09d830f00da 0x1d82036c2930ec2 0x2384398806d1502 0x21e510876880db)) (q (w 0x1692129c2531355 0x1f440d1887b09fe 0x8742ce82370776 0x106c2688031040e) (w 0x56c28d8a8c85bf 0x23140d1892d15d6 0x1da416f875d0f66 0x8dc2688a331442))) (q (q (w 0x167420d806d0062 0x1cc43b088e1043a 0x1b42c3808680db 0x183c39887610836) (w 0x1d8420d8b110e62 0x4e42c2406d8e62 0xaac03d4087825e 0x61c15680e1010e)) (q (w 0x8f41bb84fd0006 0x11ec3ae88e70eb6 0xc411b875f00ae 0x1d9447087410952) (w 0x1ee03689df09a2 0x150419581a31109 0x201424d80e916b2 0x201412d87fd00f6)))))) (q (q (q (q (q (w 0x1d9c26889df0b06 0x26c203dc06d11c2 0x1ec2ce84a90b76 0x96c56e408780da) (w 0xa044cf418789a2 0x1ec12d834e8557 0xb7c15e818685bf 0x61e03d859d11c2)) (q (w 0x86a16fc8a10ed1 0x96c4628007034a 0x13443d989ef1676 0x8dc1958595075e) (w 0xb7c3b4859d0062 0x238403d8087030e 0x81c3e942df8586 0x1b1c30782ff095e))) (q (q (w 0x203426886730d16 0xe8c1de86ab0d4e 0xab416f875d089a 0x13f41bb807b0062) (w 0x1d6c3b288e10e82 0xb7e3af806d030e 0x2cec12d85170995 0x22844e88a4d114a)) (q (w 0xb7c018823709a2 0x1ec2ce88e1030e 0x23220c3c0870ed2 0xc411b809d00ce) (w 0x19e03684a911c2 0x2a24375828f0eb9 0x146c27f83450a92 0x13444ef89d1114a)))) (q (q (q (w 0x1ec2ce860f04b6 0x1d6c27e806d06ee 0x23843a0818700ce 0x126c19540678eca) (w 0x94c07189aa80f7 0x274162807a813b 0x277c2c188a10ba2 0x61c043876900da)) (q (w 0x145c0dc406780ce 0x28e2042c085011a 0x8e437982ad0c9a 0x1c840fa80530a9e) (w 0x13f412d810d010a 0x1d943a0841d0eb6 0x1d74206875f0746 0xc5a78343082e))) (q (q (w 0x2cec1cd851b12ae 0x1da426889df1142 0x15c3b38091089a 0x1d7c3ad875d06ee) (w 0x19c206841d082e 0x238401882370eca 0x1d9a033c06d0952 0x1d1453782071102)) (q (w 0xcfc3b4814104b6 0x142c04c8aa109ae 0x1b4470803109a2 0x25044bb408580ce) (w 0x15c3b380910ed2 0x1f0442d40878062 0x273428d8a910e26 0x183c3b3876909a2))))) (q (q (q (q (w 0x1d7420b88030a1e 0x19c036875b010e 0x15e2043c75f010a 0x96c03689cd0aae) (w 0x19c12288e1010e 0x29943ae409189a2 0x96c3b387450122 0x1d7c043841d1006)) (q (w 0x1ea043c0670062 0x21c26889cd0a5e 0x19e0368067010a 0x5f2036c0e90ced) (w 0xc411b88a10a76 0xc411b8a5480f7 0x19e0338730810b 0x25c2043c41311dd))) (q (q (w 0x2932048c53916ae 0x21cc152409d83b2 0x21612c8084821b 0x242c8821314e1) (w 0xaa442e853b0656 0x13444ef818904e2 0x284402880304b2 0x2862c185ef010a)) (q (w 0x5f6018811700cd 0x23e20c3c75f0eba 0x20343054035806a 0xc416584250d5e) (w 0x1d7401a83a300ce 0x160c3b3875f04b2 0x61c1e387450142 0x2163a280850b06)))) (q (q (q (w 0x2861d8857b0469 0x28417388730639 0x22050c57b0796 0x1f8417382bd0246) (w 0x178404340a18142 0x160c12c80350b06 0xd63a280850142 0x13b2043c2bf0429)) (q (w 0xf5c2bd83af13d2 0x2864a38a8f07a6 0x21c05082e70011 0x8dc042803516e6) (w 0xd63a282590062 0x2dcc00480c7027d 0x16a42a985f4810b 0x8cc4b889ef09ae))) (q (q (w 0x13442c183d3045e 0x14bc42c835c810f 0x15f41e684d28143 0xf5c1198a4c827f) (w 0xa1c09f85b6830f 0x71429b81a90bea 0x2840c383cd0586 0x21c2bb857d075e)) (q (w 0x134447c868d02f6 0x61a050c0850b06 0x28417583af10b2 0x21c277413f810a) (w 0x284020813f09a2 0x8cc3204085810a 0x24b41d781a307a6 0x8d4175804110b2))))))) (q (q (q (q (q (q (w 0x61c5198b7309a2 0x32c320404194a6 0x21e1e98233045e 0x1ac427e81f50325) (w 0x1d043ad87650e42 0x50403a875f01b2 0xf340e282030c82 0x130c09780870afa)) (q (w 0x28b419484f506b6 0x288402080b711f2 0xb0c445887314a6 0xc42688235030e) (w 0x28cc12c8b7300ce 0x10601a8745010a 0x2bac4f781a7134d 0x8dc004823d0426))) (q (q (w 0x2a5203ac4d10062 0x1a8c03a8adf05d6 0x1ecc45283cb10b2 0x8dc2f484bd09a2) (w 0x117451982590062 0x1d62c1846508c6 0x8b44f740858ec2 0x274426b83cb010f)) (q (w 0x28626885ab0b5e 0x14dc1d783450de9 0x13440a9822d0122 0x13f41bb86f68197) (w 0xab43ad876500aa 0x277c22080cb149a 0x25cc04280670266 0x160c05080750bea)))) (q (q (q (w 0x76a042c2590e82 0x273c37a81a9045a 0x272c26885310aa6 0x32e4ef87608143) (w 0x200c2c189730142 0xd40208075010a 0x11cc5c440418e8a 0x29442d98b4e80eb)) (q (w 0x4143ae408589a2 0x19c01880d90ec2 0x1d7a050c75f0082 0x1043ae4105920a) (w 0xee40438a4c827f 0x1edc0038347055a 0x214165823d064e 0x13f4268812514a2))) (q (q (w 0xc411b83a30eca 0x1540508a531442 0x96401a80410e82 0x1d7c09f80670e8a) (w 0xfe2043c0350eb6 0xfac52640a18316 0x2fc4d5813f82ae 0xdec390417b9142)) (q (w 0x8409087410eca 0x13fc0e381bd055a 0x84c26b8a4d0012 0xfbc048897102a6) (w 0x1744050817b05da 0x17a445080890736 0x160c018823704b2 0x2baa010c4d10eb6))))) (q (q (q (q (w 0xed44f7886b068e 0x4fc0048acd0426 0x8dc051858316d2 0x134444582590062) (w 0x166c0d38aea8123 0x84c19389ef068e 0x4942688009169e 0x1462050c031046e)) (q (w 0x4fc26b8327062a 0x2441f780a102ae 0x17d409280a31116 0xc411b84d10042) (w 0x10401a858304b2 0x422010c0870e8a 0x62c5ac40918766 0x4cc44b40a185d2))) (q (q (w 0x2dc5be82cb08e6 0xddc04880a109b6 0x1d944ef805509fa 0x13443ad87610e82) (w 0x21c01085ef100a 0x19c01882370b06 0x8601a874504b2 0xab43ae8b770eb5)) (q (w 0x277c2a989d10e82 0x160c12c8067029e 0x840208745006a 0x1d6c05983008043) (w 0xc43af87410eba 0x1d9c3a2806704b2 0x1d142f982590726 0x8403380f7083e)))) (q (q (q (w 0x106268809c806b 0x27bc51783470249 0xee40208153045a 0x8f40038085064e) (w 0xc411b84d104b2 0x119c11885b8810b 0xcaa043c8bd0a26 0x229c2da853b0b22)) (q (w 0x117c2d68a1e8123 0x274411682310122 0x2a1404382c9149a 0x8f40038003010a) (w 0x9642688031046e 0x2140828a50810b 0x19c07b841f0b02 0xc411b82590042))) (q (q (w 0x8407380350e8a 0x1d7a01ac02102de 0xd2042c761080a 0x1da201ac02102e6) (w 0x189a043c879099e 0x24602a893b048e 0x14b404ec47b0ed1 0x19c01883e70702)) (q (w 0xa4c04340a1806a 0x24ec31080550142 0x19c06c80350266 0x4cc04840878062) (w 0xd4018806701b2 0x27aa043c0870eca 0x1d02048c475088e 0x442043c75f010e)))))) (q (q (q (q (q (w 0x26419581a90422 0x1b0c3b2852f0a62 0x293434586ef02a6 0x1b9408182ad0c4e) (w 0x13444ef875d0166 0x19c099874500aa 0x840438401006a 0xd2043c8e30e82)) (q (w 0x21c01087f102fa 0x21e043875a806b 0x1c642cf8b350b85 0x1d7a04cc5870e16) (w 0xd401080870812 0x20fc2c680988043 0x1da201ac6a10fba 0x9842c681a90a72))) (q (q (w 0x12ca043c51b0062 0x8dc12f409992ca 0x19c07b821d0062 0x10b419540a18042) (w 0x163c2f080cd0b6a 0x874225875e8147 0x39e03380f70042 0x42607384090eb5)) (q (w 0x4462688adb13a1 0x1a340ca84cb02fd 0xc411b83610a76 0x27ba092c021043a) (w 0x1bd209fc3af0b22 0x4fe10d813f12da 0x1a320a7c3b10495 0x16f41f485151212)))) (q (q (q (w 0xbd419388450222 0x134407384010212 0x86c002809f0afa 0xc411b8021043a) (w 0x7a41f4812c800b 0x1fa42a08b7f016e 0x26c002832b0a26 0x87411b809f0436)) (q (w 0x134407380310042 0x22fc3ae400593be 0x27e10386231036 0x1d743b283770d9d) (w 0x144c4e882ad025b 0x19c002887d0656 0x39c08484d10802 0x9fc13d8616800b))) (q (q (w 0x2be444186130512 0x1d9409988e90da2 0x6a40e584410eba 0x42401881831682) (w 0x10040108067000a 0xe4a002c0a101ce 0x42417a85ed12ea 0x1d820b7c0e70802)) (q (w 0x39c202816f000a 0x1504124832a800b 0x8dc43d8aeb0a26 0x1344010821d0062) (w 0x32a0b9c1a7034a 0x134420282490a82 0x39c0b78005034e 0x241da824a8197))))) (q (q (q (q (w 0x32c195804102a2 0x39c00281730b8a 0x29d41e0400582de 0xab409687608197) (w 0xed40048151149a 0x129c276807b0b8a 0x134403380f7080a 0x39c200810905ea)) (q (w 0x5bc0028021043a 0x18a433380fc80f7 0x9040948671025e 0x27bc1fd826d019e) (w 0x6a42c9807b04ea 0x56c0f2836506ce 0x44434684ed0a2a 0x13440028325094e))) (q (q (w 0x84103821d01ee 0x42417a80670062 0x160738401080a 0x1ee338862901fd) (w 0x2162073c0050b05 0x25e10b8009012e 0x97c47285c51256 0xa7c1d684d1135a)) (q (w 0x3dc018823701ce 0x14010821d00ce 0x446230832a8213 0x240c15e82a9024a) (w 0x4a65a0800509a2 0xbbc0d38007027d 0x1e26880b70a82 0x6a40ba814f0011)))) (q (q (q (w 0x8dc003853b04c6 0x200c010821d0062 0x24ac5a084d1000a 0x239404b40078252) (w 0x1c1d689ad0b8a 0x13444ef825f1256 0x8dc08480e70bc2 0x87403380f70062)) (q (w 0x1e3ae80050042 0x56c12082ad0195 0x1a341d080cf149a 0xba44d68b59024a) (w 0x134400380b9040e 0xc411b825f1682 0x3dc0028021043a 0x12ac373409780ce))) (q (q (w 0x20fc2e083c50eb6 0x1974332809f0fba 0x20e42138569074a 0x93c19680410282) (w 0x2e41dd8207055a 0x23c04a87690a36 0x17c0ef8b030012 0x1c4ef8097016e)) (q (w 0x97c2e284d1100a 0x8410e8031046e 0x14401806701ee 0x27bc04d8a5e800f) (w 0x274428985a90656 0x2c0c00483b5000e 0x25c05b81df00be 0x277c26888030b8a))))))))) (q (q (q (q (q (q (q (q (w 0x8dc2c1825f100a 0x14010821d0062 0x112c3af806701ee 0x19c01080f7043a) (w 0x9043dd8ae0800b 0x81c329815d0dfe 0x39c00287ea800f 0x1f5c4da832a800b)) (q (w 0x5c418f855706b6 0x2a2c40987db0332 0xc411b82e314aa 0x11ac21f40418b06) (w 0xcac15e83b7160a 0x28140208005114a 0x134404485d10b96 0x8dc2c1825f1406))) (q (q (w 0x3dc010821d0062 0x2a744e8405f80ce 0x97c0cc805f0572 0x19c07b8031046e) (w 0x142fa8021043a 0x2dc44e8405f8b06 0x8dc12f81990b06 0x3dc010821d0062)) (q (w 0x155c47c408980ce 0x864134408f8612 0x23c08680091686 0x97c0d881ed0112) (w 0x160c02f8a0d05f2 0x87407b823709a2 0x17e03380310042 0x81c3ae8b8d0ebd)))) (q (q (q (w 0x143b380310042 0x1ee43e987f48113 0x81c42387b10cba 0x168427f855e811f) (w 0x1f9414186130e1a 0x19c0108031040e 0x1d9c51087690b0e 0x104044800500be)) (q (w 0xefc19982da8083 0xe8c06e84211072 0x1ee405c82070f8a 0x199441f865d0f6a) (w 0x202c120405f884e 0x1c6c38a8673111a 0x3c28d847b1522 0x81c3bc874313be))) (q (q (w 0x1d9c20984190042 0x19c06c80050082 0x2d943b0400f8062 0x10640338031001e) (w 0x8400280410ece 0x1c344ea83c4801f 0x89c3328613107e 0xc410389070282)) (q (w 0x1ddc26880b9089a 0x1e0c01080670826 0x1043b384090832 0x61402f4089800a) (w 0x1f1c12080ff0ef2 0x106426f80d9001e 0x19743dc80b10826 0x81c3f286650c52))))) (q (q (q (q (w 0xbd400280410ece 0x3e03380310042 0x1ddc04485691729 0x199441f800f0f06) (w 0x10243b380b10fca 0x81c02084190826 0x1403380310042 0x18b41338852801f)) (q (w 0x34406a800d0002 0x40c07e884f023a 0x115433286290c66 0xc410387e50506) (w 0x19c09980210162 0x1402fc7670083 0xab44e985a48113 0x116447b83c50ad2))) (q (q (w 0x199441f80b10eba 0x81c00287670fca 0x25603380310042 0x1a8c2348b1b1371) (w 0x118c43a4097875a 0x1a8c04b84870656 0x1d8404a875f075a 0x10442008782812f)) (q (w 0x160a04ac095012e 0x17c04a40978ff6 0x21444f8405f800a 0x3c3ad40958b42) (w 0x21c14086108137 0x188440d87dd13e2 0x18f418680fd0c46 0xac439816d1172)))) (q (q (q (w 0x56c0e98a9909de 0x81c26f8ad90482 0x3641ec800f0042 0x1344018806700be) (w 0x27e40d87e4810f 0xc410380870cd6 0x21e01080a100ce 0x40404fc09f0c45)) (q (w 0x81c04d808700aa 0xc4033805f01b2 0x3943f240878042 0x81c06c80550162) (w 0x8402f80670062 0x2e4576802e8143 0x1da42f48a6d0eba 0xc4033805f01b2))) (q (q (w 0xa5c215402f8042 0x2d842b9828104fa 0x2e41d18aed011e 0x161c06c820709be) (w 0x2de1418020811f 0x56c0ca887f0481 0x5043fa8a488197 0x79c095864108e6)) (q (w 0x2a6401f803b0346 0x32c346826309de 0x161c047875d016e 0x1d843a0802f0b76) (w 0xf640078005040e 0x17c010803101b2 0x28402084d100ce 0xbe043812f0a8a)))))) (q (q (q (q (q (w 0x10605882830129 0x143b3802f0135 0x21e0028766805f 0x194c57288cf0d75) (w 0x1d6c3a380b501b2 0x81c310865d0c8a 0x17c018800f0042 0x11ec267808700ce)) (q (w 0x17c35c8297052a 0x23e0188067010e 0x11c35d88cf02d9 0x244a04ac0d9009a) (w 0x14ac0ad851b0692 0xb4c38c88ff1522 0x1aec2fe88cd0056 0xf6426f83530ca6))) (q (q (w 0x1ae414b829501b2 0x11ec2c387031716 0x2d405384cf0d8a 0xa040da85a08057) (w 0xac04a80fe8137 0x188423d80d909be 0x26c308863d0ca6 0x161c26787030cba)) (q (w 0x1ae414a8297040e 0xc4010808f0eb6 0xbc02f800f00ce 0x2094526402b810e) (w 0x14bc011807305de 0xe642b1808d0116 0x19c3a187250402 0x29b402f83d9001e)))) (q (q (q (w 0x2c22011c0430be6 0x1ec414a82970502 0x19c43328ad90482 0x11c097802315da) (w 0x137c3a380ff01fa 0x8401880d9040e 0x199c043806700be 0x1da40338021043a)) (q (w 0xc40108207013e 0xac3b0808700ce 0x1d6c01787650ed2 0x3c3124023801e) (w 0x3e02f802307b2 0x1e2c2f48a6d0f0d 0x141038089001e 0xbc018805f07b2))) (q (q (w 0x27f2002c0230042 0x3b41fa400f88ba 0x9bc1904021876a 0x2d52011c2bd164a) (w 0xae1c582b90aba 0xbe20284c51711 0xc6002848915d1 0x2b5202fc4a108d1)) (q (w 0x2002033c56d138a 0xb1c1a640878ad2 0x13405a80fe8113 0xb74205806c809b) (w 0x22e251853480db 0x284a046c4451021 0x1c34485408f8bce 0x18d408f40958d56))))) (q (q (q (q (w 0x32204ac459012a 0x30c3a2409b843a 0x2860638744813f 0xa2a05bc2330e89) (w 0x54c3a240c3843a 0x3260ab8744818f 0x562065c21d04bd 0x1f843a240e5843a)) (q (w 0x3b64c9874481cf 0x2b02084c8330e89 0x4543a2410d843a 0x4960c48744822b) (w 0x286a094c21d14fd 0x48c3a2412d843a 0x4fe11a87448247 0x2b3a0a7c21d032d))) (q (q (w 0x19543a24153843a 0x56610e8a6682af 0x282a0aec0050ef5 0x50c115416d840e) (w 0x14602886be82df 0x13e428e86d7031d 0x5ce598886e82e3 0x208203dc07b0481)) (q (w 0x161c4294175816a 0x57402b878482f7 0xff41d6887682bb 0x4fc2bd886082fb) (w 0xc5c19080370212 0x11ec12e40378246 0x4fe52b86c48213 0x1ffa019c03313ad)))) (q (q (q (w 0x8c4ec83b102a6 0x2dd404040238b9a 0x279c231845d0656 0xc6455987fe82ff) (w 0x12341d682bd10c2 0x100c195826f1322 0x5fc4f3846308ba 0x61e02b876682ff)) (q (w 0x13220c4c28310c9 0x250c195418b891e 0x20fc1e2418f9322 0x206c4068ab88327) (w 0x1fdc36e8b0e832b 0x7d447e41978cde 0x58c0cb86828333 0x1eac20a8242832f))) (q (q (w 0x148433c41a58182 0x8940a181450ade 0x7bc59941a98456 0xa0c22a86148363) (w 0x6e622389da836b 0x135418e833d1401 0xebc2bd8415057a 0x6960d280c10f56)) (q (w 0x10b4219810b024d 0xd5c01f803b0656 0x28a4060800910c2 0x69437d833b082a) (w 0x304004805b063a 0xaf40d284151452 0x304004805b0642 0x69420a8a29057a))))))) (q (q (q (q (q (q (w 0x16e2ac8a828077 0x1a402d819b15f9 0xcac1d78861003a 0xc5c19d83970706) (w 0x16e01d82bd063a 0xffc15e8a410221 0x13742ac88ea80d3 0xaf400e80250642)) (q (w 0x4b41fa401d950e 0xeb4543803b003a 0x150c01580e4803b 0xc8400f8b550a1e) (w 0x10b42368b0d16aa 0x5fc1718069003a 0x2a0a00ec05b057a 0x17b42ad40258be6))) (q (q (w 0xd8401289730a12 0x145af82f30622 0x7615e805b003a 0x174478869b08d9) (w 0x21844f681590af6 0x740018153029e 0x26a001c03b057a 0xf5c2bd83b11202)) (q (w 0xec15e800307a2 0xcac1c181d68007 0xc0918008803b 0xe2c54b4025857a) (w 0x15ec073401d803a 0x74012402b824a 0x76001802b057a 0x160c2ac80b709b9)))) (q (q (q (w 0x48c0158009152e 0xc00e83af10c2 0xfc2f84003857a 0x143406384dc803b) (w 0xe2098002804b 0x2a1c076809f0011 0xfe0af86988057 0x1c34273861302ca)) (q (w 0x161c30a85a30db2 0x181202dc2830a3a 0x2434022ca5b008a 0x210c2a383dc80bb) (w 0x11e428f82d70f6a 0x26e1a98a5c80d3 0xbc204fc5771379 0x2de20286a9092a))) (q (q (w 0x3060e781cd161d 0x2da063c439030d 0xfea05bc0050652 0x2c4a073c3b501de) (w 0x294a076c3c5065e 0x25bc27340ef8806 0x2c405e87348217 0x48e06c87ac8223)) (q (w 0x163c29f810d0b69 0x1f740ea88c2821b 0xa8a093c2970f72 0x2afa07ac0f502ee) (w 0x82c0a281a90df2 0x894115856f0412 0x1f2c1fa414f89f6 0x17a4202848f049a))))) (q (q (q (q (w 0x9345ac89a282b3 0x566002840502b2 0x5de06880d50bf1 0xa6a0cdc5711145) (w 0x1a7a025c0b50096 0x26820d2c37d1376 0x30c0514087810e 0x16fc4c481a3034e)) (q (w 0x28e2f080051632 0x1ec415681930cc9 0x25e449140c389ba 0x2c1c3308b2e8327) (w 0x6220d1c51d09f2 0x38c4e141898b0e 0x1d3a071c40d000a 0x11542d341a78076))) (q (q (w 0x6d436341a98506 0x115409988ac837b 0x126424f832a838b 0x7362f98a6c8397) (w 0x1d8a0e7c5eb14d9 0x101435441d5800a 0x3e208800e83af 0x61a018c5e90061)) (q (w 0x1434841d98b2e 0x77e434818683b7 0x5ca0f2c7a5030d 0x17240c341738bda) (w 0x7a60028a3e83cf 0x6c20f6c4f90a41 0x13ec41d41b189f2 0x3060e880c08403)))) (q (q (q (w 0x2062056c0ad030d 0x103c01141d1828a 0x7ee0fd87408047 0x1d020fec1fd0e81) (w 0x9543a0414b8296 0x5360a687408407 0x1d020a8c1510e81 0x238c3a0406580ca)) (q (w 0x6760ce87408413 0x3920c0c1830301 0x60c03540e58306 0x32e0c180ca80d7) (w 0x39202dc4f900b5 0x60e26a84d90382 0x1d720e0c60f0fce 0x180a105c75b0076))) (q (q (w 0xaca054c0a9163a 0x18b4089842305f6 0x6049802d0002 0x67c258837100dd) (w 0xcd435e800112fa 0x199441f89fb11b6 0x17e42fe87b10c32 0x188c081802d01be)) (q (w 0x24c05c8883032a 0x47c3fc87b08003 0x40c016800101be 0x24c05c81950c46) (w 0x8842b883c28003 0x360088013001a 0x18c440a88070bc5 0x40c0068001023a)))))) (q (q (q (q (q (w 0x605c81950c46 0x1d9c3af886d0eb5 0x1cc0c0400d8eca 0x7a45ac85d68023) (w 0x248a009c4a301d2 0x184c421870d086a 0x15bc48d402d8cba 0x210c59789230a36)) (q (w 0x275a037c1630f72 0xb940194073937e 0xfdc16581a28067 0xeb451580f108e6) (w 0x37e165805a8127 0x4aa03ac2cb00e9 0x1a0a078c3f9111e 0x150c07241138326))) (q (q (w 0x64e15c85d48303 0x2cf2039c3ad00e5 0x1b8c21b419f89ee 0xb642fb85508347) (w 0x52c0ce41e981ae 0x6765c783048297 0x42014c02901c9 0x5d44f1401180ee)) (q (w 0x1de3ce85710752 0x39625182a70bbd 0xfca0d6c1ad036d 0x17742bb8a45136e) (w 0x2fc19541b78bb6 0x2fe205806d01d2 0x2e520f8c3a103e1 0x113440687c1125e)))) (q (q (q (w 0x123c2f2819c8423 0x12616a8048833b 0x2407383131595 0xe2073c06100b2) (w 0x129409587bf0022 0x1ba008c0f301ca 0xfd41fc85770596 0x4615380108073)) (q (w 0x1be2f2818b0a79 0x2b8427480d10555 0x39437f8b2681cb 0x3a401c40e595c2) (w 0x2d640ce412b8ec6 0x18dc4b5418b8a46 0x3ee4ac817701f6 0x24fa0bbc2070c89))) (q (q (w 0x1b842cf419d84fa 0x15416680768427 0x2bdc01e83fa80ef 0x3160628088807b) (w 0x8564c889970655 0x4b40a989e700e5 0x17e02f821680e7 0xaec10a412d8882)) (q (w 0x5340e484dc82a7 0x1efa0e4c1fd0a1a 0x176c5918577007a 0x1415380f3011e) (w 0xa426a403d8bce 0x14243e68575146e 0x25fc01380728053 0x9e00283ad0802))))) (q (q (q (q (w 0xf2014c5ed0051 0xcaa01ec0cb0946 0x27ca039c3870722 0x3d4539408f82a2) (w 0x15dc2be8b29003a 0x13041fa83f904de 0x1014002849101e6 0x1d9c065835f0bde)) (q (w 0x3d65298766803b 0x16c20fec40d14a5 0xd641958513013e 0x11343b3409f86be) (w 0x113c3ae42178ec2 0x85c3ae42198ec2 0x1c8447d81a4842f 0x4b410c41a58eca))) (q (q (w 0x5be140816e825b 0x5f6243848d02f9 0x3d210cc2b1060d 0x1014013875d08b2) (w 0x20aa07ac12d0882 0x137426c84ff099a 0x267419082cb003e 0xb2c426401f8582)) (q (w 0x153c0eb84cd0dd2 0x7c1b4826f10e2 0x1d7200fc4050582 0x75e220845907be) (w 0x75c3b387ed013d 0x3d409684410952 0x26cc00c8426813f 0xe9c13f881b0f72)))) (q (q (q (w 0x3d645789288033 0x4b61d383a5170d 0x188414a82970031 0x1ef432f88a30c46) (w 0x2c409986d301fa 0x21544f84019840e 0x52e032814a83af 0x86e13e82810ca5)) (q (w 0x12cc25b83a51709 0x203436883bf126a 0x2b1210ec6230c56 0x2e40ca80010c46) (w 0x24e439340018266 0x1f04368816f0b3e 0x11f4311862b1036 0x1543d0810308ee))) (q (q (w 0x11f439342218b0e 0x262c25b87df065e 0x1f0436883c50b3e 0x161c311862b101a) (w 0x271416a8ad4845b 0x8be421881509c2 0x86615888b70431 0x195c1e282b10151)) (q (w 0x19743328127107e 0xe9c00342318172 0x20340938175077e 0x2e431186211036) (w 0x19a40724007840e 0x8c421381750886 0x1c5708b5d01a2 0x17fc140827d040e)))))))) (q (q (q (q (q (q (w 0xefa003c5870172 0x1c5440686db00ce 0xcaa033cb070e26 0x206201808116d2) (w 0x14740b181e11585 0x4fc25740e589fa 0x139416786bc824f 0xac4157856d129e)) (q (w 0x199441f83c511b6 0x6540b6866b0db2 0x60209fc0bd040e 0x18e0c98b5500c6) (w 0x39602981f501c9 0x1f040ce84571061 0x11dc596416d901a 0x21c15786cb08fa))) (q (q (w 0x4cc28e86cf096e 0x28ec3b1876506ee 0x1d6c398875d0ed2 0x141ec8111010a) (w 0x60604f859d0802 0x161c0e2c2830389 0x1df43b5877f06ee 0x2e4c3c942318e6a)) (q (w 0x5b45584233906a 0x1f7437780c1035e 0x11f423b82af1086 0x272436386c50d96) (w 0xddc4748087107a 0x8cc09984f70a3a 0x2b8a0b6c00506ee 0x13fc3848141102a)))) (q (q (q (w 0xa0c238885b0452 0x8cc27b816d0e7a 0x5b6002809f06ee 0x205400a88d313f5) (w 0x2541a5847706ea 0x20040e287090452 0x161c42d81330506 0x1ccc3b787730a3a)) (q (w 0x1d94002809f02da 0x60420082310222 0x1c242b6822e82db 0xa0c0c487230e06) (w 0x6be27b851d0172 0x1de43c4878b0f1a 0x27c0b687370eda 0x6042028401000a))) (q (q (w 0xddc0998b9282db 0x1e643ba87810f36 0x6040b6873f0f1e 0x20da0b6c4050802) (w 0x1cd408881818266 0x7bc0af81e08223 0x15408841e18362 0x44639a877d0ed6)) (q (w 0x44405c80550301 0x57c06081908223 0xe9c16a8af28183 0x1b441df89550962) (w 0x189c315880d0d16 0x1b5408182af0c46 0x258a0c0c21900aa 0x210c1df8ad50ada))))) (q (q (q (q (w 0x188c310836b101a 0x1b54081818105ee 0x1a4c1e2418180aa 0x210c2a383be845f) (w 0xbdc3118621101a 0x2552118c6d50206 0x203434583bf025a 0x15411786230c4e)) (q (w 0x18ec0a388be825b 0xefc05481ad0ae2 0x184c40681950dde 0x1b1c365804705fa) (w 0x23a446e82b10da2 0x11e0998377107a 0x1d9404f84010eba 0x2143ad87310162))) (q (q (w 0x8c409640a987b2 0x72c44c851b028f 0x188c0ca8279019a 0x2e402a85e10206) (w 0x1ebc3ae87630266 0x3362008731000a 0x86c00886ff0e99 0x4bc0968aa915c2)) (q (w 0x23740f0894d0ece 0x1d7405c87630432 0x1d941bb85bb00aa 0x1ebc20080cd0e62) (w 0x2a4042875b000a 0x4604f83d902da 0xb2c47289e50c0d 0x33c44889d7142e)))) (q (q (q (w 0xddc47484310d92 0x27c3ae8133075a 0x440ea80b109ee 0x11e05c8046810b) (w 0x26c43b2809f010a 0x21639884a90022 0x2a604280111009 0x336067894d1431)) (q (w 0x90400b8aaf0435 0x184c53d86ef0bfa 0x1b2c05380b50ce6 0x5a421886d10d8e) (w 0x81c066813311d2 0x13dc1bb87670e9a 0x16ec00282030ec6 0x5c023875c802f))) (q (q (w 0x1d940548085013e 0x1d425740178e62 0x18ac34586d11242 0x602023c3770c4e) (w 0x224c25740758266 0x286416584731242 0x2de2042c37713ae 0xab44af84731456)) (q (w 0x3fc052808907aa 0x1540238085019e 0x143d783ad06ee 0x5c39887650222) (w 0x5e3ad8011013e 0x75a023c01104ee 0x2dec0448283014a 0xeb43b48587102e)))))) (q (q (q (q (q (w 0x80c2fa874d010b 0x76a053c7670b06 0x288401389730946 0x27c0088047014e) (w 0x1da40d7875c804f 0x10a43b380050ec6 0x1d940138047013e 0x9c5108760804f)) (q (w 0x9e3ad80170022 0x1fc232817d110d 0xeb43b086fd008f 0x5f4231832a80ff) (w 0x27c04240a7891a 0x1d54058805a810b 0x53a054c7570eb2 0x1b6438681430c26))) (q (q (w 0x161c30a85a310ae 0x2143d180a8816b 0x2dc0538aab0596 0x27c03f87670ec2) (w 0x9c00280170022 0x19cc35a872e80ff 0x168c044870d05c2 0xa0c02d8587014a)) (q (w 0x119406782cb0ece 0x29c2348a191556 0x1439c87370e76 0x1fc39b873f016e) (w 0x9c00b8011013e 0x1fe11b80ca80b7 0x2161b487490461 0x1440978a150e41)))) (q (q (q (w 0x1234042812d0206 0x1d7400e80b9171e 0x14742f7859d00aa 0x1d943b4809f03aa) (w 0x16c3b080050f5e 0x760088017004e 0x21602a81470205 0x1e3a680070eb9)) (q (w 0xa4c1df870f0f91 0x3cc40b80f10742 0x2e4042812f000a 0x5943f140858a3a) (w 0x2c1c033871505aa 0x1d7405c808508e6 0x143b1851d000e 0x1d9400287af0ed2))) (q (q (w 0x27c3b0801d0ece 0x16c01380170022 0x1d82003c75b0e62 0x5640654017802e) (w 0x1424785e9036e 0x440138007002e 0x49a008c7e7000f 0x3a409c80f108e6)) (q (w 0x65c07282930e42 0x1ebc20682570e9a 0x143b1851d06ee 0xb44f840178ed2) (w 0x5e00b8760803b 0x3a4248813b01e1 0x1d8c0cb8293004f 0x1d8c28e840d0232))))) (w 0x143d78769000a 0x27c0038011002e 0x178eca 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,314466089824200510445646684185),(1,16174981321),(2,231),(3,1080982121491922997),(6,68177237819464),(7,123709756711108),(8,1080982121491111976),(9,77380661420845721787752601),(11,9372026971565943496757),(12,2576121064631700641578458630266902),(13,130868728892618215167950853),(14,20771297059781546257299965468358287380),(15,343044507260254054439217055935329712529456),(16,122060287959187),(17,8302025742198798221365),(18,132504305901620),(19,69521536635570077279174809),(20,9335137989765051621417),(21,968391031362994228),(22,6267574083974059259697620790468649),(23,9445746397715669622944),(24,140203840512219),(25,7969961830873889316999),(26,6916616149398299423720199720386615),(27,7969952820925855989812),(28,68626567846555880484360726887426089001),(29,14295834777),(30,77077913299460019139813417),(31,762602196253497328207111815174),(32,4612235516959246426137),(34,123622995624119417853706265),(35,1139534415213011093),(36,99136086636484343516962823),(37,18135842833758628912242693),(38,10330505473188882989061),(40,1261048031395127313),(43,16979255381),(46,58491711198744486430295590488705859609),(47,14765711573),(49,5152328795947664385604558074060841),(50,110510113595432),(52,124825760307802113252712527),(53,7379346223155702169641),(54,118211393167513),(55,631425893449107672498288910496),(56,3579060210201847570464),(57,123709689569425),(58,21103604058729287194569774648600502292),(59,31243255239405766998668744007042783890370411700249),(60,16980516916),(61,16624574865259053319356424),(62,123708950913159),(63,83566575132713),(64,1013428127350202518),(65,7637744768020833730696),(67,314470019017617731374547206164),(68,972895731307413637),(69,1153061708514386092),(70,4612122917624860950560),(71,124258303909928),(72,436899197472735254),(73,35893517131660776345563936933236105257),(74,4612068857383210876940),(75,17114529916),(76,38387453493361539474243616),(77,871543943390403547356719317024),(78,139644487065687),(79,14429167669),(80,117107988668468),(81,1148557009308074037),(86,4685909891720541544480),(87,1261030437799796741),(90,21104030014091578054031654641073463316),(95,1148536116171317401),(96,7748766923128263027132948168384520),(97,4787054738603109892656937627230228),(98,972895731307454597),(99,5839167541),(100,11074052148),(101,100065759109161),(102,118211795206167),(109,1787976884513071108),(110,11437373169107428777991),(111,4036513985679762191994490162847764),(112,10268893316),(113,118210923012243),(115,8191322753160126275721),(118,6896712539471997919559463507009556),(119,139103322169545),(122,2535568623313374490487256109989908),(125,6003850750833714470338859465105429),(130,16980295892),(132,1022576860013929463193937829926),(133,7261652348774667575209982240800791),(134,633902378470248625024443858997),(137,257522661627091298389806456873),(138,140204712902708),(139,436896998315450393),(140,1253430),(144,7674638251220450508936),(145,28412966809694823700963348),(146,124258303909940),(148,9334737104521325355032),(149,68626567866364734538842482290874310697),(159,17282053273581258521293356444437356582),(165,7416383846284553920552),(166,11611185192),(168,11074052136),(169,65894427130821563082932357),(170,35893517124226486169167424648781234201),(171,138546787024920),(174,1139537163924963430),(176,71946229990064425484256049839284043780),(181,7159948112750666827519010422333449),(183,11363757328498583478292),(184,314470925933361357588751745032),(185,139104395755708),(186,11363433067675876794373),(187,11363757329598632009769),(188,628938222100504030028019179545),(189,4686035998005518549017),(191,123709488275657),(193,1017921276784058409),(195,8322211925),(196,1711437685778456629),(197,9408979012007151460502),(199,72845824385093275844419720),(201,1085486271211053192),(202,15384998935372755279892),(204,2292184663456931943279523587686417),(205,27808430027330176501858324),(206,1711436584052023349),(207,314474553079777618542937489446),(208,567488191557648428),(209,119998505633616958197014537),(210,594254744245240782508282552340),(211,959366786456289334),(212,1711436585126076469),(216,13577312601638340780073),(218,1878069770600226836),(219,633902377621617325143594959038),(220,3579087227949844643884),(221,12819341489),(222,1589839394448515092),(223,14228103221),(224,124257968529540),(226,4612235510913610194969),(227,138554573168781),(228,8892285516612787085352),(229,140202699579596),(230,16175079637),(231,140203907621077),(232,6287762396230307252567783200038930),(234,102),(235,37783433282875301598502932),(236,186922815889433),(237,999917329072111816),(238,314470925933343354736255344681),(239,12544222867120810532889),(241,3579078225700204052500),(242,4685909891720541372436),(243,572004987136606233),(244,31133049957863237821300743),(246,13208377720165357707305),(248,841863000687314021320488960004),(252,132503634845841),(253,97318390079528),(254,139103322169497),(255,16175079625),(256,124825391327875845084078121),(257,1499176),(260,426024),(261,10268344392),(262,17114325164),(263,93998668456996079970009126),(264,15385147560759206051860),(265,7707625171273826089460332090474540),(266,65894427130823216108544136),(267,138553499222109),(269,1783494176009527342),(270,5699669093671752791800476451733524),(272,172884213855140942534504188300632705409044),(276,37782326446705681499455508),(278,46691709527483697121267070832501587988),(285,1022571721747150195295640870967),(290,17181614233),(306,15385147558008749203492),(309,279803768724151291762180300820),(311,123709689569481),(313,1148536666665328775),(326,26296424243129542303227924),(328,17181712585),(332,283758665985802284),(333,18135842811238431282331656),(336,1139543211104600252),(340,139103389196489),(346,812186592599899355134134648836),(347,279805582297442758076450619465),(368,118209782145156),(385,1148557009375371469),(386,1153061709319749852),(401,224306412503116),(424,15237582624165011775561),(426,4685981958111276752969),(431,139103322202327),(438,38387564205347329960124424),(450,119860794826897),(469,123625283051928447866822660),(487,1499160),(502,562996688168910901),(515,99135717629532080812924953),(529,12986944727088527310875),(532,327704),(536,29319845686869884097708052),(552,314474553005990655443782287404),(553,1585329197751574560),(560,1139531116745236676),(564,122060556394709),(568,314474553079800153585719410768),(581,442392),(589,14698602649),(592,122609976647877),(628,89464679944432381115809817),(629,59485062437019034444321240645766553604),(633,3800421132487614603289),(642,33853944704252141176717328),(643,4575283472122610548780),(647,17114734808),(648,9445872508950126370961),(658,111225861386506744799559727),(677,25691813727839492241530886),(678,1153061709319430239),(690,8855256880339204448310),(693,563009332754137141),(710,1720444884026351671),(735,1153061709319626942),(739,38387453493361538668937248),(766,218254266122244),(768,213858904293420),(775,1253428),(777,3547445),(781,15089778950056423038980),(782,213861052039244),(783,34155733495824480477560849),(789,3547417),(791,3121433),(794,3547421),(796,3252517),(799,34156250045217882449068076),(804,3481897),(806,3547433),(807,222657145061452),(812,1148536666665402521),(822,3137847),(826,314466089824205014045945143321),(829,3252549),(831,1085491218744074273),(833,11437445230550093045801),(837,3481929),(842,217709342736460),(843,28412966742131483441569812),(847,10330613552982870097937),(850,279805582297442755326731616278),(854,3468402264857574031380),(870,3514721),(881,12618036865012607426579),(887,3481969),(888,9445746394417134698656),(895,1787959290313760772),(896,1837530776884428881),(898,34155954870289456265691158),(904,1585336894333083680),(910,732933046185504256289761730598),(971,14093884498192760496175),(975,12618036870511105556559),(976,240188780772654411993527296020),(980,124826276812127629019258942),(981,110511187443849),(983,1080990367828746281),(986,3383639),(988,3383607),(990,18740379584583234373206036),(992,3416445),(993,37782916796576829731733536),(997,1153061708313116883),(999,31133049917338539434254358),(1002,232759023736076107084845989908),(1004,1265541735216627734),(1006,3383679),(1010,1387177408264028185),(1011,1253416),(1015,1139532216055480524),(1016,14563311688),(1017,119302649348120),(1019,314473646274736963220564008998),(1021,17249067132),(1022,17248010364),(1025,16980517080),(1026,17114833112),(1028,12654934865557425012774),(1030,3416405),(1031,29319919527918515348176916),(1035,123709488251030),(1037,3416373),(1039,9335025395928628043977),(1041,999917878962102407),(1043,17248952444),(1044,14094469967244232998974),(1047,1855536379099480096),(1050,1035911484024823841),(1057,3383655),(1060,9445881507353825247385),(1061,10201341985),(1064,3121461),(1065,4612235510911798231065),(1072,972894631594893460),(1073,1013431976379195542),(1080,1135039062661013700),(1092,972888033719287941),(1098,279805884528888644087987830792),(1099,257520848090832965900962103304),(1101,38387896201690914952200230),(1102,15532626928410053623816),(1103,7261417109033268289162141384499241),(1108,1589839394113216572),(1110,37783433305410893599178784),(1113,12618144956902162448454),(1117,1035911484024725525),(1120,9372026932528314458153),(1123,12618036865013211799574),(1125,37783433354950489835978772),(1126,3514711),(1128,7969930299079092478085),(1138,139103053717710),(1140,12987016787981905764384),(1146,1396163716931960851),(1147,562996688168853554),(1149,131951059410985),(1160,99136086609449551411879944),(1162,257515709381291294091886362632),(1163,8191322747111268819079),(1164,1711498158918287452),(1167,1499188),(1170,14429642806),(1171,274748717414916102),(1176,222105442885678),(1177,141304357945456),(1179,4611924736697107095560),(1180,12987070831176427577376),(1182,1585335794821480473),(1184,17114587340),(1188,1148536116775297207),(1190,14967038078),(1192,10330559509787811454981),(1194,99135754491495030974652441),(1197,999917878962077719),(1200,240188780329932554224498057238),(1203,1932097572630560800),(1204,89464311009554755215458329),(1209,138553499295951),(1213,1824027674583752780),(1214,1783495277937418316),(1216,140203907539157),(1217,14967038156),(1218,140204713017532),(1219,257506036793998641153001570312),(1220,140204712902846),(1223,11437553313092724973609),(1226,972895731106570441),(1236,8191327264457543311495),(1240,1144052859925168344),(1246,123709488251033),(1248,69521204589670402100478086),(1251,14093884491596093440062),(1259,972895731307823254),(1264,1842020078028251140),(1272,1387141674270367764),(1275,1585335794821365785),(1276,10330568524685056933913),(1279,3579060196456274501657),(1287,1153061707439792191),(1292,122060220833942),(1294,972894631594926228),(1296,17114603736),(1297,14130701413602044952646),(1298,1013428677710028948),(1299,9445881507353825247377),(1301,122060220833927),(1304,17181630665),(1306,16175079639),(1309,131956832010345),(1313,1387177410411552821),(1315,123709488177287),(1317,12618036865012607639574),(1319,1585320400316342304),(1321,16980386008),(1323,124826276857168573564903465),(1324,140204713033950),(1325,123622995624112820179902484),(1326,15054128493344745832480),(1327,120411020517526),(1329,15052980062794308763721),(1330,562997787881824309),(1332,314470925933356879279032705049),(1333,38386715538020300621275180),(1334,17181712597),(1339,14020088513049064284205),(1340,14093884491596093415511),(1342,812186592599899358982828531782),(1344,17114603673),(1345,17181614281),(1347,118211795820692),(1357,140203907522761),(1359,8338901211549661692040),(1361,140204713058492),(1362,16980386005),(1363,17114603735),(1364,4612122914324513988633),(1366,1139534415213011092),(1367,13577312602188096593959),(1373,1153061709319733421),(1379,1022632168259496368033604354070),(1380,4686022490505305563183),(1381,999917878961954963),(1384,1783478785128718412),(1395,37783101318059662709833774),(1400,1400666217383387189),(1402,89464347903039054343864345),(1405,314474552969101674194794111049),(1407,84931097580054907558871062),(1408,4612122915423690072089),(1411,14093884498193834369118),(1413,314473646385417427662821318697),(1416,14496530528),(1418,4685981958111478079561),(1419,1012738319093439253095324467204),(1426,123709756711113),(1427,1783487578738401321),(1429,1387137825308483604),(1431,108202919607636518030991401),(1436,1148541614467752086),(1439,103670075013913113367658534),(1443,990909030104375492),(1444,628928550730809070446285496345),(1448,118211795779732),(1449,12986944728737727979552),(1457,1711436585461579821),(1463,257520848090832965900962177049),(1467,3579051196404717658137),(1468,118207634522244),(1469,14429642884),(1473,140203907539145),(1477,114860939934234693262360653),(1478,562997787881807922),(1482,12544348973407935283220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614025 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x10342c785e10025 0x294141801c8027 0x72c4eb8a1d0596 0x3140048a2b01d6) (w 0x152a00ec40d075a 0x6740bb80490362 0x1a1435086e9172a 0x4ac1d087030cba)) (q (w 0x743ae894d0cb2 0x38c20680130ece 0x143b185bb0f5e 0x4e08c876106ee) (w 0x7603781070315 0x123c59c8107005d 0xa0c578402f8bd2 0x1d8c3a6875d0d06))) (q (q (w 0xa4c00e8767005e 0x123c2f481b704ae 0x1d9420680050026 0x44003809f002e) (w 0x239423440078eb6 0xeb440f89951306 0x15ec04740118812 0x62009c40907ea)) (q (w 0x840048013019e 0x1d8c008875d1046 0x21a009c409000a 0x2e400984730266) (w 0x1d8428e80110eba 0x1439887690ec6 0x6244288a428027 0x6620489b0802f)))) (q (q (q (w 0x80c3a640138026 0x1d72009c013003b 0x294c3b3817f002e 0x4c3b4801d0812) (w 0x4e3b28007013e 0x9045b181d30341 0x1624335870d047e 0x1f9442981b50c26)) (q (w 0x3341038a87014a 0x27c21487610ece 0x4c4028aa70b76 0x52a00bc0070812) (w 0xe7c28c815b03f6 0x13fc19e80cf01ea 0xb742bd84dd07ea 0x23c0a882c10642))) (q (q (w 0x8400480651112 0x201455384a304e6 0x10242c187fb0812 0x1d7439880b9040e) (w 0x1c009809f002e 0x1fc009c765003a 0x460088766802f 0x2b2c07381530011)) (q (w 0x4cc04384731352 0x1d740d2892514be 0x1d72017c4090196 0x1474008802f0172) (w 0x1da43b281d509f2 0x167425480188023 0x2c42008c7310022 0x234200cc0110812))))) (q (q (q (q (w 0xb0400f88fb072a 0x2c1a017c4f90812 0xfd416584731446 0x13342bd851d07ee) (w 0xb8404082b90306 0x16742048761005e 0x32c3b2851d09f2 0x4400c876903aa)) (q (w 0x4c003809f002e 0x6fc4a480ca8023 0x4420485830ff6 0x23ea008c0070026) (w 0x10c0c68321071a 0x50436f81710c9a 0x144c26684dd09c6 0xae428e84f90552))) (q (q (w 0x26f42bd81c08027 0xae400985f5005e 0x58c036849b0656 0x102412b85830e9a) (w 0x7543b287690a3a 0xae454f40178fce 0x2fc2bd83b50f56 0x4400b84090cb2)) (q (w 0x9e40004007800e 0x200c200875d0542 0x128450c400187b2 0x10040448b5116f6) (w 0x40bd87668023 0x1d843b4801d040e 0x1c04f8a350e62 0x53413c80c28003)))) (q (q (q (w 0x22c05c81c90a1a 0x2604398801d0eba 0x1c04f80010bce 0x5e141813e8003) (w 0x4cc11080a50021 0x27c20088030ece 0x43b480070a8a 0x1d2008c75b0e62)) (q (w 0x27c008875d0172 0x1d6c00084fb0e62 0x4600287630ed2 0x4400cca350ec1) (w 0x1c000803d000e 0x1d741418aa88003 0x1c2a2800d0006 0x6400082f507b2))) (q (q (w 0x892000c731000e 0x200c3b38283005a 0x4640028763040e 0x260c1658a1d014a) (w 0x10341d68a1913ae 0x1d8c3ad87e709f6 0x1d9a006c0e9000a 0x10340b18803002e)) (q (w 0x143b187e709f6 0x4643ad800d0eba 0x44c2b3889a801b 0x3600680188023) (w 0x1b424d80630655 0x3400287e7081a 0x1c000840d0a1e 0xd445354001813e)))))) (q (q (q (q (q (w 0x104146865d0a06 0x2c4224845b0fca 0x1e14182070b0e 0x193407f821f15e9) (w 0x20ba006c0550c56 0x1da00bc06906de 0x1ed434586d11716 0x189c315881b0f82)) (q (w 0x6627d86230c42 0x5140a1884309d5 0x24dc14d86210ade 0x13ec02a813100a2) (w 0x139200ec2830162 0x15bc36c8613007e 0x76447b81950d56 0xe8c05c828308b2))) (q (q (w 0x108c191402f830e 0x47c2828337023a 0x4cc2b5828314b6 0x20343638635089a) (w 0x184c0b7862b0d3e 0x1e7c05c81870d56 0xe8c0ef86a10f6a 0x1ed45258224807b)) (q (w 0x3fc31186211036 0x12bc45482b6807f 0x58c008404186ee 0x4610382d109f6) (w 0x29f40a282650d0d 0xf6c568867b01b6 0xb4427d88968093 0x1e5c336898e80a3)))) (q (q (q (w 0x14c1bc805080b7 0x18e27e889e80a7 0x19614184551159 0x19e1118927044d) (w 0x1d943b18b150eb5 0x1d7c3b080698ed2 0x2bfa036c0050002 0x5aa037c9f901b2)) (q (w 0x75a03ac8950ace 0x161c14180b1000e 0x1ef414980a2800f 0x1de09480b101b2) (w 0x296428d806f0e61 0x1cc2037c4f705a2 0x1bc23986a501b2 0x1d7c3b2874d00ee))) (q (q (w 0x16fc472406f8002 0x57403bc2a7021a 0x1fe2f08001000a 0x1cc42a68b6f0405) (w 0x1fc27b82d10bc2 0x1bc000875f06ee 0x1dc3be407f80da 0x1784002806f00fe)) (q (w 0x43af805700da 0x24c44ff406f9096 0x90422981670c9e 0x24438287b90da2) (w 0x27e406c86210c56 0x1d3a03fc133040e 0x1ccc3b5807f00ee 0x14037876f0ee2))))) (q (q (q (q (w 0x1d7c02b806d0bc2 0x9140ae406f8002 0x1de00280010bc2 0x2aec338844112cd) (w 0x28c149820d0d06 0x1bc03685e10fce 0x1bc03b874d06ee 0x20a03bc76500da)) (q (w 0x6ec0e189110086 0x19bc47289850d16 0x8343418abb0a2a 0xb443f380a30526) (w 0x1d8c3ae874d0e42 0x1dc09781350eca 0x15c03685e1000a 0x95c000875f00de))) (q (q (w 0x15e3b0875b00de 0x1d9a036c0010ebd 0x7b2037c7311602 0x1b1457387e71086) (w 0x12dc2b3858908f2 0x1943e1808d0082 0xddc3b3828308aa 0x1be03781d505a2)) (q (w 0x43c38480431139 0x27c428080a50352 0x1f3c01680cf0092 0x31c3ae84170fce) (w 0x1d9c14184550082 0x75416884f70e62 0xddc037812f0266 0x1d94103805700da)))) (q (q (q (w 0x27dc03a81c4805b 0x13dc16883770266 0xb43a6404988aa 0x11540de88e8805b) (w 0x1439c87930162 0x1d602a891480df 0x12611b80490ecd 0x210c3778aaf09c5)) (q (w 0x1b2c23c8ae70c7e 0x162428185010d8a 0x1f0c25b80410ace 0xa0c22a8065011a) (w 0xb4427b80490e7a 0xf3a020c37700de 0x1d9402080498266 0x95c02b806d005a))) (q (q (w 0xb63b0875b005a 0x18ac0e986d10135 0x9ec13f86970f7a 0x2c44ff80d913f2) (w 0x12e0a2804a8083 0x42408181850455 0x1b44362862b0c26 0x1f5402589e114ba)) (q (w 0x1d3202bc4f90162 0xec09440658082 0x1be002800102ba 0x26a03bc20b0e61) (w 0x1b1414b82951656 0x1fe52b81dd0cba 0x90405d83ab14b9 0x83c59f807f0d8a))))))) (q (q (q (q (q (q (w 0x13e4103876914ae 0x1bc214807f82c6 0x1cf403f87e680df 0x274002806f0f26) (w 0x1d440d3872e80df 0x1940c382f500de 0x1d94016806d013a 0x23d40e8806680cb)) (q (w 0x197414b829501ba 0x58c52b81dd041e 0x10a43a684f9040e 0x7543b2876908f6) (w 0x19603680650266 0x1ef414989890ecd 0x11cc3a680b101b2 0x104541875080cf))) (q (q (w 0x1060c387fb00ce 0x1df2033c5e11505 0x61c02089331506 0x1be3f980968083) (w 0x106020818705ea 0x194020813300dd 0x1b40c3802d05ea 0x141c0f785248083)) (q (w 0xdd422381b90dde 0x271c2e380990e2e 0x2972032c4f90a3a 0x42431086c514b6) (w 0x9fc032829902be 0x13e402b801704f6 0x2c43b4876308f6 0x8dc00287650406)))) (q (q (q (w 0x1fc404b4017879e 0x12400b818705ea 0x5e036802d0082 0x186a020cb010e99) (w 0xdd438080150366 0x78c04a822906fa 0x115414180bd00e2 0x1d7401d8730802b)) (q (w 0x1d9402080150077 0x560368017005a 0x4cc01d83a307d9 0xa0c036802d002a) (w 0x1b1c02e4015802e 0x1d9410181b50c46 0x5c03683cf0162 0x1d8400a8049002a))) (q (q (w 0x1d742088b10802b 0x12a40368017830e 0x120a01dc015005b 0xf8c36083a90a3e) (w 0x68c463823b000e 0x28ec3b182d1007e 0x1ed414680d90eb6 0xa0c05889f10cba)) (q (w 0x1d943a684a9000a 0x1e00a806d0076 0x5a020ca6d0eb9 0xab400d40178952) (w 0x3c0a2811b0d1e 0x1cc2fe807512aa 0x116c261869506d2 0x2d4239847f0882))))) (q (q (q (q (w 0x34c168835506da 0x2c402a803f01ae 0x289a007c4110506 0x1da42f4803100e6) (w 0x1d7409e8411001e 0x7406b8721005e 0x1d8c02a82d1007e 0x1410187af0eb6)) (q (w 0x2c403680170506 0x1e00a80070eca 0x16342d0848115cd 0x1f743868b0714f2) (w 0x2b24112865d0c26 0x3e2c3851d040e 0x2ac05d829502c1 0x3c0cf8ac90dbe))) (q (q (w 0xb44141858700c6 0x283c597401782c6 0x6e3dc88430d06 0x384087838700d5) (w 0x7609d884900fa 0xd6c16387cb07a9 0x17a420d8849003a 0x294512832b0926)) (q (w 0xc400d865d13e2 0x10a400b87690bd2 0xb440028a3b0506 0x754000875f0eb6) (w 0x5400387310836 0x6e5c6875c802f 0x1d7c3a68207002e 0xf3c00a802d0002)))) (q (q (q (w 0x3a003c0070eca 0x1da403b82830162 0x143b183bb1442 0x1d34103801b0e9a) (w 0x1d9420c80010ebe 0x79c3b4400f85ea 0x1da406f8316802f 0xaf4510826f0882)) (q (w 0x1d8c20c8b250046 0x1dc05880f7000a 0x6e10182f50776 0x106451080170eb9) (w 0x6c03683cf0506 0x540038765001e 0x11453140078076 0x3e02a8051011a))) (q (q (w 0xb4405881330245 0x1d843b1874d08f6 0x56101806d000a 0x2a8c13c89ff00d9) (w 0x1d843b3874d0ed2 0x5600380150406 0x543ad80030eb9 0x1c4138041000e)) (q (w 0x1d34580806c802b 0x5600a82030ec2 0x10200bc0030eb5 0x5600380150be6) (w 0x1b40c38a650e99 0x1fba00ac203002a 0xc0c52c83050a66 0x12b448c85608037)))))) (q (q (q (q (q (w 0x1f04345895506d2 0x168a00ec6af0d66 0x1c344aa8023895a 0x89433186130d16) (w 0x1ea432e8174805b 0xa0410d82990bfa 0x32a016c02d04fa 0x6a018c01501ee)) (q (w 0xa200dc3031282 0xda439084410a22 0x2c45b780530f42 0xb4400a84fb0266) (w 0x11ec00385ed00da 0x8a014c1d500da 0x1a2c0f58955001a 0x1abc359801d0f82))) (q (q (w 0x2022006c3e30d6e 0x15c412888b302b6 0xb2011c2050ade 0x3e406b80d30a52) (w 0x13ec57d8527001e 0x11ec16885870032 0xa740fc801c805b 0xb42b880231166)) (q (w 0x146c11b800d019e 0x13ec57d8527001e 0x11ec16885870032 0x67453b8600801b) (w 0x255415a84ad0cfa 0x1abc35987c10d16 0x7602a83e3009a 0xa4c46687191051)))) (q (q (q (w 0xb42b880231166 0xb4427d8237019e 0x1c84006801d08f6 0x14a4293800f026e) (w 0x1d9c2c38afb0032 0xc4003847b0052 0xb4400a84fb0776 0x1d82006c1d500da)) (q (w 0x5c003800d039a 0x85c33a400d800e 0x75416881050eba 0x12a4000800d00da) (w 0xa04300869c801f 0x2aa4198837f04fa 0x203c09b85290a4e 0x11340bc85871196))) (q (q (w 0x61c1d180b9015a 0x1400087630eba 0x1b423d800d0b76 0x3e0038545001e) (w 0x7a416884fb005d 0x1d7405c83a3002f 0x34036801503aa 0x1d6c0ff8760801b)) (q (w 0x360078007001a 0x1a0430e83a9162d 0x1a2c37182b50cfa 0x189c1b9836b0f6a) (w 0x12c08189150c42 0x13ec02a80b10266 0x1b400a81d505a2 0xab40b98766801f))))) (q (q (q (q (w 0x40c313868b080e 0x5402a806d000e 0x3c13c81330162 0xa0c007401983aa) (w 0x73c3b0400f8032 0x1c3ae800f0ed2 0x2a6c3ae400f801a 0x1c007875b0ed2)) (q (w 0x5c0ea400f801a 0x2e403683a3002a 0xf400a4017801e 0x151400b8763001e) (w 0x3e0368005000e 0x179c00782910ec1 0x1c00b875b0ed2 0x3e214800d801a))) (q (q (w 0x91200ac00d0e61 0x84a00bc007104e 0x16c5c5829508a2 0x161c57d81770022) (w 0x1c0c32e86c5002e 0x5412b874d0402 0x75427d80070a8a 0x43af876908f6)) (q (w 0x6a007c00f0eba 0x105c28740118bce 0x3c003875d002a 0x3c1058014801f) (w 0x1d840e68006801f 0x61a003c75d001e 0x43af800714ca 0x218a000c00d0916)))) (q (q (q (w 0x2d4c32740078922 0x36527871112f6 0x822007c0010c1d 0xcc18e40158002) (w 0x100415e802b05ca 0x28404440178002 0x6e0238aac8033 0x1d6a00ec00f0e61)) (q (w 0x5543b24023802e 0x1ebc1d681330046 0x1400b84011006 0x8c00d87608047) (w 0x6e00a8767003a 0x1d92011c00100f1 0x66438f402994d2 0x11841b483850266))) (q (q (w 0x104c15e803709f2 0x43a785650eae 0x4014847b123e 0x36430f872a8053) (w 0x247c2308755070a 0x1e4420982bd006e 0x1423d80290ede 0x13c4c340298002)) (q (w 0x1ca409881f50057 0x1d4c1c280d902c6 0xaf401b891f08c2 0x1db43c484f90826) (w 0x2a9400280290f16 0xbd403440298002 0x1d4a016c5bb000a 0xb43c484f3123e)))))))) (q (q (q (q (q (q (w 0x1400a80230052 0x2a9400d875f003a 0x1e52011c0010ece 0x443ba891f1692) (w 0x40028003002a 0x1cb427c802a8023 0xe143cc81331182 0xaf401b8461100a)) (q (w 0x58c3ad80010826 0xa600a801101b2 0x104c48f88050eb1 0x247c3a7402b8002) (w 0x1db2015c0010056 0xb6552878f00ce 0xa43b780670f29 0xa6002802b005a))) (q (q (w 0xae00084f30411 0xa4015891f0e99 0x1d7c3b3801d0046 0x452015c0010036) (w 0x36400a896108e6 0x247c1bb8755106a 0xac3ca87890f22 0x7401180110052)) (q (w 0x143af8767154a 0x46000800f0036 0x24f200cc0010031 0x192c366893912fa) (w 0x40c05780fb0dfe 0x13ec0b1813300aa 0x196c0fb401b8002 0x12dc00681ab06f2)))) (q (q (q (w 0x1b4406089690322 0x18ac42187dd0c92 0x4cc02a86210c4e 0x402006c4fb02c6) (w 0x4cc02a800d0036 0x2de44e0400d88aa 0x343b1401b8126 0x1d843b4874d0eb6)) (q (w 0x140088a351302 0x540018545003a 0x6c00640238ebe 0x643ad8005075a) (w 0xa600880170802 0xeb4014801b0f15 0x1400b84010032 0x20d40aa401b8022))) (q (q (w 0x3dc00d87910f12 0x1d6c00287af075a 0x1a00dc0170802 0x6400d800796f6) (w 0x25340ed401b8802 0x1674254805f12e6 0x5e00d8011002e 0x1e2008019000d)) (q (w 0x7400380170ec1 0x1d7c3a680150046 0xdc592826e800f 0x10c200bc001057a) (w 0x21845a380a50882 0xdc1b488710af6 0x4008859d057a 0x663dc8ac68023))))) (q (q (q (q (w 0x543ad84f30ec5 0x1c00e80050006 0x104c09980108007 0x7406c84f30eb6) (w 0x1d8c00a8003000e 0x5c3b04003800a 0x13cc1dd875b0fe2 0xc00a8007003a)) (q (w 0x247c3a680050ec6 0x64c0c740038002 0x8b41428210800f 0x46099844f0c46) (w 0x5e07e819b0fb1 0x1d9a00dc0030eb9 0x1a011c00100f2 0x40c067804314be))) (q (q (w 0x11340598011002e 0x10245c187690266 0x1d8c00d801502c6 0x45c3af4007800a) (w 0x743a6801b000e 0xab45bb40078046 0x1da42f3808b004a 0x54279875f001a)) (q (w 0x143ad875d0ec6 0xc00e80070046 0x1e3b2874d0002 0x22006c1870ebd) (w 0x854008c05900c2 0x11cc067802114be 0x4c0d28087002e 0x13e428e80b3089e)))) (q (q (q (w 0x1d8c09985f502c6 0x142548a310812 0x4e2dd801b0a8a 0x167c238862f01d9) (w 0x11f423b8ae7006a 0x4cc14a8297010e 0x13e428e87f70166 0x8e2c3844d02c6)) (q (w 0x22ec41a81e50f09 0x14009800d0046 0x28c2009c01b01ee 0x7c2011c00d0ffa) (w 0xe41fa89510d42 0x1d7c10e8409129a 0x33c06880d901aa 0x1da409980b3002e))) (q (q (w 0x13e40b1844d05ea 0x6c009802303aa 0x2cc227826a8027 0x6c00981330eb6) (w 0x1d3400e8007002a 0x4e0008148800f 0x492011c0010191 0x448f40258002)) (q (w 0x600081568053 0x28d4015c0070ec1 0x5c33f86ac805b 0x13cc3ad80b308b2) (w 0x3406c801502c6 0xb4001875d0ebe 0x1d940ea801d0056 0x7f4398400d8e9a)))))) (q (q (q (q (w 0x1ea000c02b0002 0x139c2b782cb12b6 0x1cc378401789c6 0x1934081871d025e) (w 0x2cc00b86df0c56 0xd7c20280f70922 0x1d6c02a81630bde 0x1d8c077851d09f2)) (q (w 0xc000875d0ece 0xac00a800d0a8a 0x42c00c4001800a 0x4409088168007) (w 0x23ec2bd81c7072a 0x7c01284dd03d6 0x8400480230582 0x10143ad8491148e))) (q (q (w 0x542a2851d09f2 0xac00680010b3a 0x210c001401183aa 0x2400580128007) (w 0x2c9c09e89170c72 0x25a4274871d03e6 0x9c39880030c86 0xa5420284910042)) (q (w 0x58c28e8b0b0526 0x161c01585450ec6 0x4427e82f50002 0x60028015001a) (w 0x36400c86a103b1 0x147427c800f0e62 0x6c3af81d502c6 0x1da40068001002a)))) (q (w 0x4553802a8003 0x454087308007 0x752002c0070ec2 0xa443af875b09e6) (w 0x1401580010bd2 0xa43a680150006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1227,(R u124 Z2252 124),Z3323⟩,⟨(R Z349 u69 69),Z1518,Z2399,Z3641⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1840 u44 44),Z2767,Z3868⟩,⟨(R Z985 u81 81),Z2042,(R u124 (R u92 Z3097 92) 124),Z4123⟩⟩,⟨⟨(R u65 Z65 65),(R Z1309 u28 28),(R u37 Z2278 37),Z3432⟩,⟨(R u65 Z450 65),(R u79 Z1595 79),(R u79 Z2426 79),Z3707⟩,⟨(R u79 Z755 79),(R Z1870 u116 116),Z2813,(R (R Z3903 u32 32) u96 96)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2064,(R (R Z3180 u58 58) u64 64),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1365 u28 28) u59 59),Z2329,Z3505⟩,⟨Z489,(R u114 Z1754 114),Z2482,Z3753⟩,⟨Z883,(R u101 Z1937 101),(R Z2856 u117 117),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u85 Z1109 85),(R (R Z2141 u44 44) u58 58),(R (R Z3232 u59 59) u64 64),(R u85 Z1109 85)⟩⟩,⟨⟨Z180,Z1447,Z2361,Z3566⟩,⟨(R u79 Z539 79),Z1798,(R Z2615 u59 59),Z3810⟩,⟨Z944,(R u101 Z1996 101),Z2909,(R (R Z4070 u32 32) u96 96)⟩,⟨(R u85 Z1166 85),(R (R Z2194 u44 44) u59 59),(R u124 Z3291 124),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 Z1242 57),(R u124 Z2257 124),Z3331⟩,⟨Z403,Z1544,Z2411,Z3654⟩,⟨(R u92 Z599 92),Z1845,(R u114 Z2790 114),Z3876⟩,⟨Z999,Z2048,(R u57 Z3112 57),Z4134⟩⟩,⟨⟨(R u65 Z71 65),(R Z1313 u58 58),(R u37 Z2296 37),Z3437⟩,⟨Z463,(R u79 Z1599 79),Z2435,Z3713⟩,⟨(R u79 Z774 79),(R u101 Z1895 101),Z2824,Z3909⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2076 57),Z3186,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z151,(R u92 Z1369 92),(R u14 Z2339 14),Z3512⟩,⟨(R Z506 u78 78),(R Z1760 u97 97),Z2486,Z3760⟩,⟨(R (R Z908 u17 17) u50 50),Z1958,(R Z2880 u64 64),Z4040⟩,⟨Z1128,Z2145,(R Z3237 u59 59),Z1128⟩⟩,⟨⟨Z188,(R u85 Z1475 85),Z2372,Z3572⟩,⟨(R u79 Z545 79),Z1808,Z2636,Z3826⟩,⟨Z956,Z2011,(R u57 Z2924 57),(R (R Z4078 u32 32) u96 96)⟩,⟨(R u85 Z1171 85),Z2201,(R u124 Z3296 124),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1268 121),(R u124 Z2261 124),Z3338⟩,⟨(R u1 Z411 1),(R (R Z1552 u78 78) u96 96),(R u79 Z2415 79),Z3661⟩,⟨Z618,Z1851,Z2794,Z3881⟩,⟨(R Z1014 u28 28),Z2052,(R u121 Z3137 121),Z4150⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1325 92),(R u101 Z2310 101),Z3454⟩,⟨(R u14 Z471 14),Z1727,(R Z2457 u44 44),Z3719⟩,⟨(R u14 Z788 14),(R u37 Z1908 37),Z2839,(R (R Z3925 u32 32) u96 96)⟩,⟨(R u21 Z1081 21),(R u121 Z2100 121),(R Z3205 u122 122),(R u21 Z1081 21)⟩⟩,⟨⟨Z159,(R Z1393 u123 123),Z2343,Z3519⟩,⟨Z515,Z1773,(R u121 (R u114 Z2516 114) 121),Z3764⟩,⟨(R u114 Z925 114),(R u37 Z1971 37),(R Z2885 u64 64),Z4054⟩,⟨(R u21 Z1133 21),(R Z2164 u122 122),Z3245,(R u21 Z1133 21)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u85 Z1488 85),(R Z2381 u78 78),Z3578⟩,⟨(R u79 Z556 79),(R Z1814 u97 97),(R (R Z2644 u116 116) u123 123),Z3830⟩,⟨Z969,Z2020,(R u57 Z2928 57),Z4110⟩,⟨Z1194,Z2214,Z3304,Z1194⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1280 121),(R u124 Z2266 124),Z3372⟩,⟨(R u65 Z440 65),(R (R Z1574 u15 15) u32 32),Z2420,Z3670⟩,⟨(R u14 Z681 14),Z1866,(R Z2803 u117 117),Z3885⟩,⟨(R u92 Z1023 92),Z2057,(R u121 Z3150 121),Z4164⟩⟩,⟨⟨(R u65 Z126 65),Z1353,(R u101 Z2317 101),Z3491⟩,⟨Z475,(R u114 Z1750 114),Z2468,Z3735⟩,⟨(R u79 Z808 79),(R u101 Z1932 101),Z2850,Z3933⟩,⟨(R u85 Z1103 85),(R Z2112 u97 97),(R Z3210 u122 122),(R u85 Z1103 85)⟩⟩,⟨⟨Z174,(R u124 (R u92 Z1435 92) 124),(R u14 Z2348 14),Z3525⟩,⟨Z522,Z1785,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3786⟩,⟨(R Z930 u81 81),(R u101 Z1986 101),Z2899,Z4064⟩,⟨(R u85 Z1156 85),Z2170,(R Z3259 u123 123),(R u85 Z1156 85)⟩⟩,⟨⟨(R u79 Z335 79),Z1500,Z2387,Z3613⟩,⟨Z566,Z1822,Z2654,Z3840⟩,⟨Z980,Z2029,(R u121 Z2941 121),Z4115⟩,⟨Z1218,(R Z2221 u123 123),Z3318,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1230 u96 96),Z2254,Z3325⟩,⟨Z400,(R u14 Z1519 14),(R Z2406 u15 15),Z3645⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1842 u44 44),Z2768,Z3873⟩,⟨Z989,Z2043,(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),Z4124⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1310 u28 28) u58 58),(R u37 Z2285 37),Z3433⟩,⟨Z455,(R u79 Z1596 79),(R u79 Z2427 79),Z3708⟩,⟨(R u79 Z759 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2814,Z3906⟩,⟨(R u85 Z1060 85),(R u57 Z2067 57),(R (R Z3181 u58 58) u64 64),(R u85 Z1060 85)⟩⟩,⟨⟨Z141,(R (R Z1366 u28 28) u59 59),Z2330,Z3508⟩,⟨Z495,(R u114 Z1755 114),Z2483,Z3756⟩,⟨Z894,(R u101 Z1938 101),(R Z2858 u117 117),Z4023⟩,⟨(R u85 Z1110 85),(R Z2142 u58 58),(R (R Z3233 u59 59) u64 64),(R u85 Z1110 85)⟩⟩,⟨⟨Z182,(R u21 Z1449 21),Z2366,Z3568⟩,⟨Z542,Z1799,(R Z2616 u59 59),Z3816⟩,⟨Z945,(R u101 Z1997 101),(R Z2910 u116 116),(R (R Z4072 u32 32) u96 96)⟩,⟨(R u85 Z1167 85),(R (R Z2195 u44 44) u59 59),Z3292,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1245 57),Z2258,Z3333⟩,⟨Z404,(R (R Z1547 u78 78) u96 96),(R u79 Z2412 79),Z3656⟩,⟨(R u92 Z603 92),Z1846,(R u114 Z2791 114),Z3878⟩,⟨Z1005,Z2049,(R u57 Z3117 57),Z4137⟩⟩,⟨⟨Z88,(R (R Z1314 u28 28) u58 58),Z2299,Z3439⟩,⟨(R u14 Z465 14),(R Z1601 u96 96),Z2439,Z3715⟩,⟨(R u79 Z775 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2829 u53 53),Z3911⟩,⟨(R u21 Z1077 21),(R u57 Z2080 57),Z3187,(R u21 Z1077 21)⟩⟩,⟨⟨Z155,(R u92 Z1372 92),Z2340,Z3514⟩,⟨(R Z508 u78 78),Z1765,Z2487,Z3761⟩,⟨Z921,(R u37 Z1960 37),(R Z2881 u64 64),Z4049⟩,⟨Z1129,Z2148,Z3239,Z1129⟩⟩,⟨⟨Z190,(R u85 Z1481 85),(R Z2378 u78 78),Z3574⟩,⟨Z547,Z1810,Z2639,Z3827⟩,⟨(R Z957 u17 17),Z2016,(R u57 Z2925 57),Z4103⟩,⟨Z1182,Z2205,Z3298,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1271 121),(R u124 Z2263 124),Z3339⟩,⟨(R u1 Z417 1),Z1553,Z2416,Z3663⟩,⟨(R (R Z644 u5 5) u15 15),Z1853,(R u114 Z2796 114),Z3882⟩,⟨(R Z1015 u28 28),Z2054,(R u121 Z3138 121),Z4152⟩⟩,⟨⟨(R u65 Z116 65),(R u92 Z1328 92),(R u101 Z2311 101),Z3456⟩,⟨(R u14 Z472 14),(R (R Z1735 u33 33) u50 50),(R (R Z2458 u44 44) u64 64),Z3721⟩,⟨(R u14 Z790 14),(R u37 Z1910 37),Z2840,Z3928⟩,⟨(R u21 Z1082 21),(R u121 Z2102 121),(R Z3206 u122 122),(R u21 Z1082 21)⟩⟩,⟨⟨Z160,(R u124 (R u92 Z1424 92) 124),(R u14 Z2344 14),Z3521⟩,⟨Z516,Z1774,(R u114 Z2586 114),Z3769⟩,⟨(R u114 Z927 114),(R u37 Z1974 37),Z2887,Z4056⟩,⟨(R u21 Z1140 21),(R Z2166 u122 122),Z3246,(R u21 Z1140 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u85 Z1490 85),Z2382,Z3579⟩,⟨(R u79 Z557 79),(R Z1817 u97 97),(R (R Z2645 u116 116) u123 123),Z3832⟩,⟨Z971,Z2022,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4112⟩,⟨Z1195,(R Z2217 u123 123),(R u124 Z3307 124),Z1195⟩⟩⟩,⟨⟨⟨Z61,(R Z1282 u81 81),(R u124 Z2268 124),Z3380⟩,⟨(R u65 Z446 65),(R (R Z1577 u15 15) u32 32),(R u79 Z2421 79),Z3680⟩,⟨(R u14 Z686 14),(R Z1867 u116 116),Z2806,Z3886⟩,⟨(R u92 Z1029 92),Z2058,(R Z3155 u117 117),Z4167⟩⟩,⟨⟨(R u65 Z127 65),Z1358,(R u101 Z2320 101),Z3495⟩,⟨(R u14 Z476 14),Z1751,Z2472,Z3737⟩,⟨(R u79 Z810 79),(R u101 Z1933 101),Z2851,Z3936⟩,⟨(R u85 Z1104 85),Z2117,Z3211,(R u85 Z1104 85)⟩⟩,⟨⟨Z176,(R u124 (R u92 Z1436 92) 124),(R u14 Z2349 14),Z3550⟩,⟨Z528,(R Z1788 u33 33),(R (R u114 Z2592 114) u122 122),Z3787⟩,⟨Z936,(R u101 Z1987 101),(R Z2906 u116 116),(R (R Z4067 u32 32) u96 96)⟩,⟨(R u85 Z1157 85),Z2188,(R Z3260 u123 123),(R u85 Z1157 85)⟩⟩,⟨⟨(R u79 Z343 79),(R u14 Z1506 14),Z2388,Z3620⟩,⟨Z567,Z1831,Z2657,Z3854⟩,⟨Z981,Z2030,(R u121 Z2942 121),Z4117⟩,⟨Z1220,(R Z2222 u123 123),Z3319,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1235,(R u124 Z2255 124),Z3327⟩,⟨Z401,(R u14 Z1520 14),(R Z2408 u15 15),Z3652⟩,⟨(R u92 Z594 92),(R Z1843 u44 44),(R (R Z2776 u50 50) u53 53),Z3874⟩,⟨Z992,Z2044,Z3105,Z4126⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1311 u28 28) u58 58),(R u37 Z2287 37),Z3434⟩,⟨Z459,Z1597,(R u79 Z2428 79),Z3710⟩,⟨(R u79 Z771 79),(R u101 Z1889 101),Z2815,Z3907⟩,⟨(R u85 Z1062 85),(R u57 Z2070 57),(R Z3183 u58 58),(R u85 Z1062 85)⟩⟩,⟨⟨Z149,(R Z1367 u59 59),Z2332,Z3509⟩,⟨Z500,(R u114 Z1757 114),Z2484,Z3758⟩,⟨Z897,(R u101 Z1939 101),Z2859,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u85 Z1111 85),(R (R Z2143 u44 44) u58 58),(R (R Z3234 u59 59) u64 64),(R u85 Z1111 85)⟩⟩,⟨⟨Z183,(R u21 Z1456 21),Z2367,Z3569⟩,⟨(R u79 Z543 79),Z1800,(R Z2618 u59 59),Z3823⟩,⟨Z946,(R u101 Z1998 101),(R Z2911 u116 116),(R (R Z4075 u32 32) u96 96)⟩,⟨(R u85 Z1168 85),Z2197,Z3293,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 Z1248 57),(R u124 Z2259 124),Z3335⟩,⟨Z405,(R (R Z1549 u78 78) u96 96),Z2413,Z3658⟩,⟨(R u92 Z610 92),Z1848,(R u114 Z2792 114),Z3879⟩,⟨(R Z1011 u28 28),Z2050,(R u57 Z3118 57),Z4139⟩⟩,⟨⟨(R u1 Z90 1),(R u92 Z1316 92),(R u101 Z2304 101),Z3446⟩,⟨Z469,Z1712,Z2450,Z3716⟩,⟨(R u79 Z776 79),Z1905,Z2837,Z3917⟩,⟨(R u21 Z1078 21),(R u121 Z2093 121),Z3192,(R u21 Z1078 21)⟩⟩,⟨⟨Z156,(R u92 Z1373 92),Z2341,Z3515⟩,⟨(R Z511 u78 78),Z1770,Z2488,Z3762⟩,⟨(R u114 Z922 114),(R u37 Z1961 37),Z2882,(R (R Z4050 u32 32) u96 96)⟩,⟨(R u21 Z1130 21),Z2152,Z3240,(R u21 Z1130 21)⟩⟩,⟨⟨Z191,(R u85 Z1484 85),(R Z2379 u78 78),Z3575⟩,⟨(R u79 Z551 79),Z1811,(R (R Z2641 u116 116) u123 123),Z3828⟩,⟨(R Z959 u17 17),Z2017,(R u57 Z2926 57),Z4105⟩,⟨Z1188,Z2207,(R u124 Z3301 124),Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u121 Z1274 121),Z2264,Z3341⟩,⟨Z429,Z1566,(R u79 Z2417 79),Z3665⟩,⟨(R (R Z669 u69 69) u78 78),Z1855,(R u114 Z2797 114),Z3883⟩,⟨(R u92 Z1017 92),Z2055,(R u121 Z3143 121),Z4153⟩⟩,⟨⟨(R u65 Z117 65),(R Z1339 u122 122),(R u101 Z2313 101),Z3458⟩,⟨Z473,(R (R Z1737 u33 33) u50 50),(R (R Z2460 u44 44) u64 64),Z3722⟩,⟨(R u14 Z792 14),(R u37 Z1912 37),Z2841,Z3929⟩,⟨(R u21 Z1083 21),(R u121 Z2106 121),(R Z3207 u122 122),(R u21 Z1083 21)⟩⟩,⟨⟨Z161,(R u124 (R u92 Z1429 92) 124),(R u14 Z2345 14),Z3522⟩,⟨Z520,Z1775,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3774⟩,⟨(R u114 Z928 114),Z1983,Z2888,Z4058⟩,⟨(R u21 Z1142 21),(R Z2167 u122 122),Z3252,(R u21 Z1142 21)⟩⟩,⟨⟨Z333,(R u85 Z1493 85),Z2383,Z3608⟩,⟨Z558,Z1818,(R Z2646 u123 123),Z3833⟩,⟨Z972,Z2025,(R u121 Z2939 121),Z4113⟩,⟨Z1201,(R Z2219 u123 123),(R Z3314 u96 96),Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1288,(R u124 Z2269 124),Z3403⟩,⟨(R u65 Z447 65),(R u79 Z1591 79),(R u79 Z2424 79),Z3689⟩,⟨(R u14 Z694 14),(R Z1868 u116 116),Z2811,Z3895⟩,⟨(R Z1038 u116 116),Z2060,Z3158,(R Z1038 u116 116)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1363 u28 28) u59 59),(R u101 Z2322 101),Z3500⟩,⟨(R u14 Z478 14),(R u114 Z1752 114),Z2477,Z3739⟩,⟨(R u79 Z812 79),(R u101 Z1934 101),(R Z2853 u117 117),Z3938⟩,⟨(R u85 Z1106 85),(R (R Z2138 u44 44) u58 58),Z3227,(R u85 Z1106 85)⟩⟩,⟨⟨Z177,(R u124 (R u92 Z1440 92) 124),Z2356,Z3563⟩,⟨Z532,Z1796,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3789⟩,⟨Z941,(R u101 Z1988 101),(R Z2907 u116 116),(R (R Z4068 u32 32) u96 96)⟩,⟨(R u85 Z1158 85),(R (R Z2191 u44 44) u59 59),(R Z3262 u123 123),(R u85 Z1158 85)⟩⟩,⟨⟨(R u79 Z344 79),Z1507,Z2390,Z3632⟩,⟨(R (R Z588 u28 28) u44 44),Z1834,Z2666,Z3861⟩,⟨Z982,Z2031,(R u121 Z2944 121),Z4120⟩,⟨Z1221,Z2250,Z3321,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z1239 57),Z2256,Z3328⟩,⟨Z402,Z1533,Z2409,Z3653⟩,⟨(R u92 Z597 92),(R Z1844 u44 44),(R (R Z2778 u50 50) u53 53),Z3875⟩,⟨Z995,Z2046,(R u57 Z3106 57),Z4129⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1312 u28 28) u58 58),(R u37 Z2291 37),Z3436⟩,⟨Z462,(R u79 Z1598 79),Z2429,Z3712⟩,⟨(R u79 Z772 79),(R u101 Z1891 101),Z2823,Z3908⟩,⟨(R u85 Z1066 85),(R u57 Z2074 57),(R (R Z3184 u58 58) u64 64),(R u85 Z1066 85)⟩⟩,⟨⟨Z150,(R u92 Z1368 92),(R u14 Z2333 14),Z3510⟩,⟨Z505,(R u114 Z1758 114),Z2485,Z3759⟩,⟨(R (R Z906 u17 17) u50 50),(R u101 Z1941 101),Z2862,Z4038⟩,⟨(R u85 Z1112 85),Z2144,(R (R Z3236 u59 59) u64 64),(R u85 Z1112 85)⟩⟩,⟨⟨Z185,(R u21 Z1467 21),Z2369,Z3570⟩,⟨(R u79 Z544 79),Z1801,(R Z2619 u59 59),Z3825⟩,⟨Z954,(R u101 Z2000 101),(R u57 Z2923 57),(R (R Z4077 u32 32) u96 96)⟩,⟨(R u85 Z1170 85),Z2198,(R u124 Z3295 124),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1251 57),Z2260,Z3337⟩,⟨Z406,(R (R Z1550 u78 78) u96 96),Z2414,Z3660⟩,⟨Z613,Z1849,Z2793,Z3880⟩,⟨(R Z1013 u28 28),Z2051,(R u121 Z3132 121),Z4140⟩⟩,⟨⟨(R u1 Z102 1),(R u92 Z1317 92),(R u101 Z2307 101),Z3451⟩,⟨(R u14 Z470 14),Z1723,(R (R Z2456 u44 44) u64 64),Z3718⟩,⟨Z777,(R u37 Z1906 37),Z2838,Z3924⟩,⟨(R u21 Z1080 21),(R u121 Z2096 121),Z3198,(R u21 Z1080 21)⟩⟩,⟨⟨Z158,(R u92 Z1375 92),(R u14 Z2342 14),Z3517⟩,⟨Z512,Z1771,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3763⟩,⟨(R u114 Z924 114),(R u37 Z1969 37),(R Z2884 u64 64),Z4053⟩,⟨(R u21 Z1131 21),Z2154,Z3241,(R u21 Z1131 21)⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1487 85),(R Z2380 u78 78),Z3577⟩,⟨Z554,(R Z1813 u97 97),(R (R Z2642 u116 116) u123 123),Z3829⟩,⟨(R Z962 u17 17),Z2019,(R u57 Z2927 57),Z4107⟩,⟨Z1189,Z2211,(R u124 Z3302 124),Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1277 121),(R u124 Z2265 124),Z3351⟩,⟨(R u65 Z434 65),Z1571,(R u79 Z2418 79),Z3668⟩,⟨(R u14 Z677 14),(R Z1865 u116 116),(R u114 Z2798 114),Z3884⟩,⟨(R u92 Z1020 92),Z2056,(R u121 Z3144 121),Z4163⟩⟩,⟨⟨(R u65 Z118 65),Z1341,(R u101 Z2316 101),Z3488⟩,⟨Z474,Z1749,(R (R Z2461 u44 44) u64 64),Z3724⟩,⟨Z795,(R u37 Z1915 37),Z2849,Z3931⟩,⟨(R u21 Z1085 21),(R u121 Z2109 121),(R Z3209 u122 122),(R u21 Z1085 21)⟩⟩,⟨⟨Z163,(R u124 (R u92 Z1430 92) 124),Z2346,Z3524⟩,⟨Z521,Z1782,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3784⟩,⟨(R u114 Z929 114),(R u101 Z1985 101),Z2893,Z4061⟩,⟨(R u21 Z1144 21),(R Z2169 u122 122),(R Z3258 u123 123),(R u21 Z1144 21)⟩⟩,⟨⟨(R u79 Z334 79),Z1496,Z2385,Z3610⟩,⟨Z565,Z1819,Z2653,Z3835⟩,⟨Z979,Z2028,(R u121 Z2940 121),Z4114⟩,⟨(R Z1206 u32 32),(R Z2220 u123 123),Z3317,(R Z1206 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1305,Z2271,Z3427⟩,⟨(R u65 Z449 65),Z1592,Z2425,Z3694⟩,⟨(R u14 Z697 14),(R Z1869 u116 116),Z2812,Z3902⟩,⟨(R u21 Z1046 21),Z2061,(R (R Z3179 u58 58) u64 64),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1364 u28 28) u59 59),Z2325,Z3501⟩,⟨Z479,Z1753,Z2479,Z3752⟩,⟨(R (R Z829 u78 78) u96 96),(R u101 Z1936 101),(R Z2855 u117 117),Z3939⟩,⟨(R u85 Z1107 85),(R (R Z2140 u44 44) u58 58),Z3231,(R u85 Z1107 85)⟩⟩,⟨⟨Z178,(R (R u92 Z1441 92) u96 96),Z2358,Z3564⟩,⟨(R Z538 u15 15),Z1797,Z2594,Z3792⟩,⟨Z943,(R u101 Z1995 101),(R Z2908 u116 116),(R (R Z4069 u32 32) u96 96)⟩,⟨(R u85 Z1159 85),(R (R Z2193 u44 44) u59 59),(R Z3263 u123 123),(R u85 Z1159 85)⟩⟩,⟨⟨(R u79 Z346 79),(R u14 Z1517 14),Z2394,Z3635⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1839 u44 44),Z2753,Z3866⟩,⟨(R Z983 u81 81),Z2034,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4122⟩,⟨Z1224,Z2251,Z3322,Z1224⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
