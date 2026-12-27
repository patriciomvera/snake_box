import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11275165736) (lf 57349) (lf 57349)) (lf 128104984289447) (lf 13758931085) (lf 16040730801)) (node (node (lf 9887797121271134789636) (lf 138552827412566) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040583343) (lf 52232641372183) (lf 8389607532)) (node (lf 1237015) (lf 4094124083) (lf 69825364353055) (lf 3309863)) (node (lf 999886538786652302) (lf 811075) (lf 1908841) (lf 117657408552976))) (node (node (node (lf 2483101701) (lf 138550545711156) (lf 2483101701) (lf 2483101701)) (lf 483363) (lf 14966989007) (lf 2056437)) (node (node (lf 927837190414786694) (lf 15772467302) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879653521) (lf 2040021) (lf 69827176415294)) (node (lf 963857191810515078) (lf 33538661785629) (lf 140202699514015) (lf 3244351)) (node (lf 29139809902597) (lf 125908377182341) (lf 136904835915945) (lf 123155772080156))) (node (node (node (lf 1105927) (lf 14362001475) (lf 1105927) (lf 1105927)) (lf 7315234853) (lf 12396644407632502292496) (lf 16712114357)) (node (lf 1543675923) (lf 29140480991253) (lf 139103053766869) (lf 3293443)) (node (lf 981871590655615122) (lf 139100905971885) (lf 1053968771944571074) (lf 3342667)) (node (lf 125906229436549) (lf 5436399685) (lf 68726792429645) (lf 123155906297886))) (node (node (node (lf 7305658333200028598407) (lf 17047249022) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228259887) (lf 14295916691) (lf 2056315)) (node (lf 10182836931262867980292) (lf 9002857884217955877012) (lf 1826911) (lf 3244315)) (node (lf 990878240020267148) (lf 17114325167) (lf 61029942616135) (lf 3211631)) (node (lf 96218610196615) (lf 1794255) (lf 69826438291503) (lf 15301640227)))) (node (node (node (node (lf 548871) (lf 139649252048936) (lf 548871) (lf 548871)) (lf 128104447385737) (lf 8707854109071898083468) (lf 1071986469257216176)) (node (node (lf 112711552868493) (lf 15033262176) (lf 112711552868493) (lf 112711552868493)) (lf 26941189333009) (lf 51682885550102) (lf 8389492796)) (node (lf 47830836371463) (lf 8254906427) (lf 140202833862875) (lf 3244331)) (node (lf 53328528793629) (lf 1859779) (lf 8121032807) (lf 15771762704))) (node (node (node (lf 4630683653) (lf 14227767350) (lf 4630683653) (lf 4630683653)) (lf 1925293) (lf 16040714439) (lf 2056439)) (node (node (lf 2951695233922430500872) (lf 16643981419) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1466419) (lf 6376087635) (lf 1148555360443678942)) (node (lf 1269787) (lf 11658617006051033448476) (lf 53332689952801) (lf 3350935)) (node (lf 55528894275589) (lf 5839118407) (lf 16712016041) (lf 15771861020))) (node (node (node (lf 2617434119) (lf 15301640259) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 14027432081) (lf 16443547861)) (node (lf 1812127763) (lf 270246767524986900) (lf 139103322218701) (lf 3211529)) (node (lf 1286173) (lf 34638576148511) (lf 486445941139456068) (lf 3211615)) (node (lf 1368103) (lf 57179302821896) (lf 16980484325) (lf 15771877406))) (node (node (node (lf 1140924421) (lf 126458065109076) (lf 1140924421) (lf 1140924421)) (lf 3154436111) (lf 46734814781461) (lf 8523833435)) (node (lf 99516339626131) (lf 30239992635415) (lf 53332690001999) (lf 3178785)) (node (lf 1302559) (lf 1144019321196232862) (lf 495453140528414790) (lf 3252619)) (node (lf 126455515504774) (lf 1053962173398220994) (lf 16040911055) (lf 16643981347)))) (node (node (node (node (lf 1204357) (lf 116560312827956) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 7449747535) (lf 1007715)) (node (node (lf 9961593105864873598982) (lf 139653010145376) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879702697) (lf 14430036119) (lf 1139548160517701820)) (node (lf 10256777031044682629126) (lf 12685107355) (lf 123710025097375) (lf 3178801)) (node (lf 1297089471455674384) (lf 5167947781) (lf 66527500738601) (lf 86871887822876))) (node (node (node (lf 11074084997) (lf 15435874358) (lf 11074084997) (lf 11074084997)) (lf 128655344124076) (lf 16040714383) (lf 2056419)) (node (node (lf 97316511015049) (lf 17046683755) (lf 97316511015049) (lf 97316511015049)) (lf 3959873587) (lf 14967087323) (lf 1148553160883421374)) (node (lf 10404369013426501148690) (lf 16980091067) (lf 53332622835744) (lf 3227975)) (node (lf 99517413531813) (lf 6912794631) (lf 909419) (lf 10603487262))) (node (node (node (lf 10134560903) (lf 1925187) (lf 10134560903) (lf 10134560903)) (lf 11611185293) (lf 5839167571) (lf 16712130791)) (node (lf 1220629) (lf 103915996995749) (lf 121510330736797) (lf 3178773)) (node (lf 33537319477269) (lf 69823216672815) (lf 130307766132901) (lf 3228003)) (node (lf 56628540153895) (lf 745549) (lf 16980484269) (lf 11274616867))) (node (node (node (lf 9731907719) (lf 138552693194836) (lf 9731907719) (lf 9731907719)) (lf 4058562945784431820814) (lf 5704810516) (lf 17114833147)) (node (lf 12147990677) (lf 252231819058266134) (lf 53332689936415) (lf 3178789)) (node (lf 34636831121431) (lf 1556668) (lf 128108608413863) (lf 3342715)) (node (lf 26940786663433) (lf 7315497029) (lf 16040714415) (lf 11274731560)))) (node (node (node (node (lf 1597587) (lf 126455917625396) (lf 1597587) (lf 1597587)) (lf 385069) (lf 7449862223) (lf 811059)) (node (node (lf 113810124972175) (lf 136354743648356) (lf 113810124972175) (lf 113810124972175)) (lf 11879686313) (lf 1843415) (lf 69827243532351)) (node (lf 14429708439) (lf 1548349) (lf 140202699612319) (lf 3277117)) (node (lf 417827) (lf 55531042086981) (lf 136904835916005) (lf 10469425180))) (node (node (node (lf 13221601413) (lf 16912449590) (lf 13221601413) (lf 13221601413)) (lf 3288702989) (lf 53331750412305) (lf 1728691)) (node (node (lf 936845489248256140) (lf 139654889193596) (lf 936845489248256140) (lf 936845489248256140)) (lf 12148170899) (lf 9224371956933029675162) (lf 3195139)) (node (lf 102814874558611) (lf 16980091061) (lf 1859683) (lf 3195211)) (node (lf 125906229469349) (lf 127008023109831) (lf 1958123) (lf 10603749406))) (node (node (node (lf 13355835527) (lf 16644595832) (lf 13355835527) (lf 13355835527)) (lf 15906218125) (lf 5839151123) (lf 16577781975)) (node (lf 29139004465157) (lf 846776247694688404) (lf 8265136760400524181660) (lf 3227927)) (node (lf 103914386186381) (lf 11732696719070832476190) (lf 9003056068993060733092) (lf 3244397)) (node (lf 56628540137479) (lf 1679555) (lf 139104127393965) (lf 1597475))) (node (node (node (lf 11342585993) (lf 126458199326806) (lf 11342585993) (lf 11342585993)) (lf 12819226791) (lf 9003002017000365523092) (lf 17114816699)) (node (lf 99516339626117) (lf 66524279136309) (lf 69825364451359) (lf 3309861)) (node (lf 52228882882575) (lf 1597507) (lf 8781695141208057757862) (lf 98965710602256)) (node (lf 3837174995301750325256) (lf 15906513101) (lf 16040960233) (lf 117659019165736))))) (node (node (node (node (node (lf 155653) (lf 15771959336) (lf 155653) (lf 155653)) (lf 128104447402121) (lf 15906611405) (lf 15906709681)) (node (node (lf 86321394720901) (lf 139652339056726) (lf 86321394720901) (lf 86321394720901)) (lf 16040452239) (lf 51682885648454) (lf 68727664902204)) (node (lf 30238650327059) (lf 4094124059) (lf 105784551419033653416149022) (lf 3326247)) (node (lf 999903581552459926) (lf 1614019) (lf 66527500755045) (lf 123154966773776))) (node (node (node (lf 4630585349) (lf 139650057355316) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318609442) (lf 16040730831) (lf 2007267)) (node (node (lf 927837191354310790) (lf 136354877866086) (lf 927837191354310790) (lf 927837191354310790)) (lf 1450153) (lf 2040033) (lf 69826371108926)) (node (lf 1237129) (lf 68723570810925) (lf 9371954918371161194702) (lf 3277119)) (node (lf 55528894308389) (lf 954875284410613892) (lf 16712016101) (lf 125354795368476))) (node (node (node (lf 1543577607) (lf 14362894422) (lf 1543577607) (lf 1543577607)) (lf 7315365933) (lf 15101206735) (lf 16980549861)) (node (lf 1812111379) (lf 33538930286613) (lf 121510733455517) (lf 3318163)) (node (lf 981886983952629915) (lf 139100905971869) (lf 1876069) (lf 3178833)) (node (lf 810742502202318980) (lf 4765294601) (lf 68726792429613) (lf 125354929586206))) (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (lf 3288719375) (lf 14698602707) (lf 8523849851)) (node (lf 10182981046450943836164) (lf 1098981675319459988) (lf 53332690034775) (lf 3277083)) (node (lf 990895282651873428) (lf 17114325151) (lf 61029808365607) (lf 3244399)) (node (lf 127005338443943) (lf 1925327) (lf 13503516619794991923246) (lf 15435874339)))) (node (node (node (node (lf 286739) (lf 12080037940) (lf 286739) (lf 286739)) (lf 128104984289417) (lf 1695823) (lf 130857723101360)) (node (node (lf 112711552966797) (lf 15772418144) (lf 112711552966797) (lf 112711552966797)) (lf 26941055115281) (lf 14430134471) (lf 1139548161054703836)) (node (lf 47832447049751) (lf 8254873627) (lf 140202833862871) (lf 3260715)) (node (lf 53328528793617) (lf 1613893) (lf 66527500754985) (lf 136349106503696))) (node (node (node (lf 4630814725) (lf 14362001462) (lf 4630814725) (lf 4630814725)) (lf 1532079) (lf 13893165199) (lf 2023651)) (node (node (lf 2951695242168969052172) (lf 16644923512) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 3691421747) (lf 8255168603) (lf 1148555360443678910)) (node (lf 32437673631771) (lf 11658900734477227884572) (lf 6510329936) (lf 3178821)) (node (lf 88253503491431971867082756) (lf 6912860231) (lf 1117020816129425576) (lf 136349911810076))) (node (node (node (lf 4764917767) (lf 15302418532) (lf 4764917767) (lf 4764917767)) (lf 11879686285) (lf 15101206673) (lf 16443547829)) (node (lf 5570224147) (lf 252230719546621972) (lf 123709890863261) (lf 3244301)) (node (lf 18143888236565) (lf 69823216705591) (lf 486445941139456036) (lf 3318163)) (node (lf 30239724216359) (lf 57179973926920) (lf 15906676941) (lf 136350046027806))) (node (node (node (lf 2751537157) (lf 14227955796) (lf 2751537157) (lf 2751537157)) (lf 7449468967) (lf 5704925252) (lf 8523833403)) (node (lf 117108525670547) (lf 34638307581975) (lf 69825498701911) (lf 3211553)) (node (lf 18144022454295) (lf 12819341489) (lf 495453140528414758) (lf 3187075)) (node (lf 1384489) (lf 1679437) (lf 16040911023) (lf 16912449571)))) (node (node (node (node (lf 1597573) (lf 117659824472116) (lf 1597573) (lf 1597573)) (lf 1044928033423917192) (lf 6375989319) (lf 1007699)) (node (node (lf 87420906365063) (lf 126459138850916) (lf 87420906365063) (lf 87420906365063)) (lf 11879702673) (lf 9076798001593970114710) (lf 9335178535360133824700)) (node (lf 10671546515) (lf 12819325083) (lf 140202833862815) (lf 3277107)) (node (lf 1297089471455658000) (lf 6778691653) (lf 7047258153) (lf 10469269532))) (node (node (node (lf 13221568645) (lf 876598) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 8781650092566125265038) (lf 2056403)) (node (node (lf 114908697059465) (lf 17047576702) (lf 114908697059465) (lf 114908697059465)) (lf 3691405331) (lf 14832853203) (lf 9408965512754617893054)) (node (lf 87421711769747) (lf 139100906021045) (lf 6510215200) (lf 3293511)) (node (lf 95119098552453) (lf 56630687948871) (lf 876643) (lf 92369580261406))) (node (node (node (lf 11208302727) (lf 1597547) (lf 11208302727) (lf 11208302727)) (lf 15906218149) (lf 6107603027) (lf 16712130775)) (node (lf 29139004465171) (lf 103915996995733) (lf 139103053717661) (lf 3227925)) (node (lf 270233571774644236) (lf 69823216672799) (lf 9003074085041039229124) (lf 3309923)) (node (lf 56627600613383) (lf 745551) (lf 15906480301) (lf 12080021539))) (node (node (node (lf 11342520455) (lf 139652204838996) (lf 11342520455) (lf 11342520455)) (lf 11879702695) (lf 14832804037) (lf 16980599003)) (node (lf 14295474325) (lf 279253966913847318) (lf 69825498701855) (lf 3195173)) (node (lf 52229017165847) (lf 12752224432) (lf 131407143297191) (lf 85771570872336)) (node (lf 2066251531580122365960) (lf 7315496973) (lf 140203773452495) (lf 11274838056)))) (node (node (node (node (lf 106662426886276) (lf 12080472116) (lf 106662426886276) (lf 106662426886276)) (lf 483373) (lf 7449731087) (lf 679987)) (node (node (lf 96217938911367) (lf 138553766936676) (lf 96217938911367) (lf 96217938911367)) (lf 11879686313) (lf 2040023) (lf 69826438225983)) (node (lf 14429642887) (lf 33539064504349) (lf 140202699579599) (lf 3309885)) (node (lf 811043) (lf 55531042021381) (lf 128108608659625) (lf 13087506460))) (node (node (node (lf 11074183301) (lf 17046683702) (lf 11074183301) (lf 11074183301)) (lf 7315267629) (lf 6510223437) (lf 9224480056518695862450)) (node (lf 936845489248256136) (lf 12550824083) (lf 123709890978005) (lf 3227907)) (node (lf 120407060603027) (lf 12684992669) (lf 6913040483) (lf 3244363)) (node (lf 125905424130181) (lf 127008023044231) (lf 1925347) (lf 13087522846))) (node (node (node (lf 11208417415) (lf 16912449603) (lf 11208417415) (lf 11208417415)) (lf 8707709976289488437388) (lf 6107586579) (lf 1144050661371723990)) (node (lf 46731190509573) (lf 1098981675319574692) (lf 9298167940976811344028) (lf 3277079)) (node (lf 121508719730843) (lf 12819325087) (lf 9003074083391570215076) (lf 3309933)) (node (lf 88858040197222780681601030) (lf 1794253) (lf 9298226494919463764140) (lf 14227767331))) (node (node (node (lf 756683911430455428) (lf 14362173526) (lf 756683911430455428) (lf 756683911430455428)) (lf 11745419407) (lf 1761367) (lf 9372081034554964132026)) (node (lf 117108525670533) (lf 66524279136297) (lf 69825364418639) (lf 3326245)) (node (lf 52231030431767) (lf 565315) (lf 9076843046387410583718) (lf 9664118800)) (node (lf 3837174995301750308872) (lf 14027432077) (lf 16040960209) (lf 123156577386536))))) (node (node (node (node (node (lf 286725) (lf 136350717116456) (lf 286725) (lf 286725)) (lf 97318121808009) (lf 14832738445) (lf 130857723298000)) (node (node (lf 95118293082253) (lf 125359358771296) (lf 95118293082253) (lf 95118293082253)) (lf 8781505959783715618958) (lf 51682885648406) (lf 8389607484)) (node (lf 47832446984211) (lf 8254890043) (lf 105785658228184424664121374) (lf 3162411)) (node (lf 999903581552459918) (lf 1630403) (lf 7047274597) (lf 125353990062096))) (node (node (node (lf 2483134469) (lf 548918) (lf 2483134469) (lf 2483134469)) (lf 1433773) (lf 14027448463) (lf 2007251)) (node (node (lf 1187857) (lf 138553901154406) (lf 1187857) (lf 1187857)) (lf 11879653521) (lf 136354475983060) (lf 572024230268092478)) (node (lf 1220745) (lf 68723570810909) (lf 8265145767599913156766) (lf 3309887)) (node (lf 55528088969221) (lf 1026932878448541828) (lf 15638241449) (lf 126454307012636))) (node (node (node (lf 2617319431) (lf 15033172035) (lf 2617319431) (lf 2617319431)) (lf 7315234829) (lf 14027448465) (lf 16980549845)) (node (lf 3422724115) (lf 33538661720085) (lf 139103053766813) (lf 3326211)) (node (lf 981886983818403986) (lf 9298010295745849426076) (lf 59930430971941) (lf 3227987)) (node (lf 1026915284316102788) (lf 5436383241) (lf 13429720636300764741676) (lf 126454441230366))) (node (node (node (lf 22541129293831) (lf 123159530176596) (lf 22541129293831) (lf 22541129293831)) (lf 7449485359) (lf 14430134419) (lf 8389615707)) (node (lf 10537312403) (lf 34638441930775) (lf 69825498701915) (lf 3293467)) (node (lf 990895282651873420) (lf 140200551866527) (lf 56631493189671) (lf 3285391)) (node (lf 127004935774343) (lf 1794243) (lf 13503584176538449985582) (lf 876579)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080144436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 792726454291169416) (lf 5436465223) (lf 130857454665904)) (node (node (lf 918828891648401540) (lf 136354475212896) (lf 918828891648401540) (lf 918828891648401540)) (lf 1369121227842879504) (lf 14967038151) (lf 1139548161054703804)) (node (lf 47832446984199) (lf 4501284810151336230938) (lf 123710025162911) (lf 3309867)) (node (lf 53328528777233) (lf 5704884293) (lf 7047274537) (lf 138548129792016))) (node (node (node (lf 9463472261) (lf 15033172022) (lf 9463472261) (lf 9463472261)) (lf 1925295) (lf 16040845519) (lf 2023635)) (node (node (lf 79724190736521) (lf 16912449643) (lf 79724190736521) (lf 79724190736521)) (lf 3959857203) (lf 8255135771) (lf 1148555360443547838)) (node (lf 10404224882845128286226) (lf 12685107381) (lf 53332622835744) (lf 3227973)) (node (lf 88255274378863047984037892) (lf 6912925767) (lf 1925227) (lf 138548935098396))) (node (node (node (lf 4765048839) (lf 15435874371) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 1008921229322190992) (lf 16443416757)) (node (lf 12013756563) (lf 270245118056103956) (lf 139103322218653) (lf 3326221)) (node (lf 33537319477275) (lf 69823216705567) (lf 468429893160960036) (lf 3342687)) (node (lf 56628003282983) (lf 57179973910536) (lf 15906676909) (lf 138549069316126))) (node (node (node (lf 2751602697) (lf 15772319828) (lf 2751602697) (lf 2751602697)) (lf 4228243471) (lf 5704925204) (lf 8255135803)) (node (lf 117110136283283) (lf 279253966913945638) (lf 53332690001951) (lf 3244321)) (node (lf 34636831121435) (lf 12752224432) (lf 468430992672604198) (lf 3219847)) (node (lf 26940786663461) (lf 5436448837) (lf 17114718415) (lf 17046683683)))) (node (node (node (node (lf 1204359) (lf 123157382692916) (lf 1204359) (lf 1204359)) (lf 1044931881915957384) (lf 7449731143) (lf 1007667)) (node (node (lf 113809185431687) (lf 15301697636) (lf 113809185431687) (lf 113809185431687)) (lf 1450159) (lf 1761493) (lf 1139544861982818492)) (node (lf 14429642899) (lf 16845889723) (lf 140202699612375) (lf 3178813)) (node (lf 303139) (lf 5704818693) (lf 8121032745) (lf 92369446043676))) (node (node (node (lf 10000375941) (lf 1925174) (lf 10000375941) (lf 10000375941)) (lf 3288703013) (lf 1712209) (lf 2056371)) (node (node (lf 792713258540826760) (lf 138555109113976) (lf 792713258540826760) (lf 792713258540826760)) (lf 92484965266054652776169490) (lf 16846135515) (lf 3162371)) (node (lf 102815008792731) (lf 12685058221) (lf 15101305041) (lf 3342663)) (node (lf 125905692598437) (lf 56630687883271) (lf 1007723) (lf 98966650126366))) (node (node (node (lf 13355786375) (lf 1925315) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 5704933395) (lf 17114783975)) (node (lf 46731190509587) (lf 99517816152213) (lf 139103053652125) (lf 3277077)) (node (lf 270231922305826828) (lf 69823216607263) (lf 9003074085041039229092) (lf 3342691)) (node (lf 56628540203047) (lf 12175328519692063703106) (lf 139104127590605) (lf 442403))) (node (node (node (lf 9731907717) (lf 123159664394326) (lf 9731907717) (lf 9731907717)) (lf 12819243183) (lf 14832803989) (lf 16980598971)) (node (lf 12147925125) (lf 279253416822489110) (lf 69825364451415) (lf 3227941)) (node (lf 52231030448159) (lf 1556656) (lf 9076870068535266394310) (lf 86871082516496)) (node (lf 3837174995301750325284) (lf 14027432133) (lf 140203773452463) (lf 13087604776)))) (node (node (node (node (lf 1089541) (lf 15772057652) (lf 1089541) (lf 1089541)) (lf 385059) (lf 4058707078566841466894) (lf 67076786634802)) (node (node (lf 113810124955783) (lf 139653278580836) (lf 113810124955783) (lf 113810124955783)) (lf 11879686289) (lf 16711950549) (lf 69827176546398)) (node (lf 118208171532435) (lf 68723570860085) (lf 122609976598687) (lf 3162431)) (node (lf 1351717) (lf 97926681115943859833552900) (lf 16712016103) (lf 116558702215196))) (node (node (node (lf 13221666949) (lf 14227767363) (lf 13221666949) (lf 13221666949)) (lf 4094009381) (lf 5436448785) (lf 16980582645)) (node (lf 936845489248239752) (lf 1482805) (lf 139103322218715) (lf 3252619)) (node (lf 102815008776339) (lf 16980091053) (lf 106993846205060452603936802) (lf 3260747)) (node (lf 99517413499013) (lf 963883583311200390) (lf 2056427) (lf 116558836432926))) (node (node (node (lf 13355901063) (lf 16913031292) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 102157552558725185994768402) (lf 2039929)) (node (lf 46732801187861) (lf 1098981675319574676) (lf 9298167940976811278492) (lf 3293463)) (node (lf 103914386137229) (lf 17114325179) (lf 9003074085041038983332) (lf 3342701)) (node (lf 88859811084653856798556166) (lf 1925325) (lf 1957999) (lf 14362001443))) (node (node (node (lf 1155085) (lf 15772336214) (lf 1155085) (lf 1155085)) (lf 16040452263) (lf 52232641470535) (lf 2072701)) (node (lf 117110136348821) (lf 66524279119913) (lf 52232641437727) (lf 3211559)) (node (lf 3468267126628559306766) (lf 581699) (lf 9076870068535266164902) (lf 13087408144)) (node (lf 97318121824421) (lf 14832738501) (lf 16040960177) (lf 125355600674856))))) (node (node (node (node (node (lf 155655) (lf 138549740404776) (lf 155655) (lf 155655)) (lf 128104984289445) (lf 15906480269) (lf 130857723297968)) (node (node (lf 112710479126669) (lf 126458870415456) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 47834259308566) (lf 68727664902204)) (node (lf 30238650327047) (lf 4228341787) (lf 105785658223678075989245982) (lf 3195179)) (node (lf 999903581552427150) (lf 1728707) (lf 57731273498665) (lf 126453501706256))) (node (node (node (lf 2483200005) (lf 1597494) (lf 2483200005) (lf 2483200005)) (lf 1532077) (lf 14966972615) (lf 2007219)) (node (node (lf 2951623176328392572936) (lf 139653412798566) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1450129) (lf 1794139) (lf 140203773386943)) (node (lf 10067542152) (lf 68723570745373) (lf 1843297) (lf 3326271)) (node (lf 55528894341157) (lf 1630279) (lf 136904835899561) (lf 10469859356))) (node (node (node (lf 4764803079) (lf 15033983072) (lf 4764803079) (lf 4764803079)) (lf 11879686309) (lf 15101206733) (lf 16980549813)) (node (lf 5570207763) (lf 270246767524986916) (lf 139103322218709) (lf 3350935)) (node (lf 981886983952621714) (lf 1564735) (lf 59930162274341) (lf 3277139)) (node (lf 1026919682631049348) (lf 57179973926980) (lf 13429788191944845393964) (lf 10604077086))) (node (node (node (lf 2751537159) (lf 125358553464916) (lf 2751537159) (lf 2751537159)) (lf 4228243495) (lf 1744981) (lf 8389615675)) (node (lf 12147925139) (lf 34638307680279) (lf 53332690034719) (lf 3326235)) (node (lf 990895282651824268) (lf 140200551768223) (lf 61029808136231) (lf 3342703)) (node (lf 95668787273862) (lf 1925339) (lf 17114718439) (lf 1925155)))) (node (node (node (node (lf 1106053) (lf 13087703092) (lf 1106053) (lf 1106053)) (lf 1044931881915957412) (lf 6376005711) (lf 129757943038128)) (node (node (lf 918828892453707908) (lf 138553498501216) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702697) (lf 14967038103) (lf 1139548161054572732)) (node (lf 10256632915856606773254) (lf 12819341499) (lf 140202833862863) (lf 3326251)) (node (lf 1297054836638056464) (lf 6778626117) (lf 8121032805) (lf 139647641436176))) (node (node (node (lf 10000343173) (lf 15301640246) (lf 10000343173) (lf 10000343173)) (lf 1925307) (lf 14966972559) (lf 2023603)) (node (node (lf 114908697059469) (lf 16913358972) (lf 114908697059469) (lf 114908697059469)) (lf 3557187603) (lf 549490837693284378) (lf 1148555359906676926)) (node (lf 10404368998033204142098) (lf 12685107357) (lf 6510329888) (lf 3342661)) (node (lf 88255274414894044026257412) (lf 5839052807) (lf 893035) (lf 139648446742556))) (node (node (node (lf 9597689991) (lf 15436636262) (lf 9597689991) (lf 9597689991)) (lf 12684992677) (lf 1728595) (lf 17114800375)) (node (lf 7748434236364146507923) (lf 270246767524872212) (lf 139103053717709) (lf 3244303)) (node (lf 33537051025429) (lf 34638307647519) (lf 486445941139210276) (lf 3162467)) (node (lf 30239321546759) (lf 647245) (lf 16980484301) (lf 139648580960286))) (node (node (node (lf 9740061023700435124228) (lf 136353669906516) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449600047) (lf 46734747664404) (lf 114248139091603012690067514)) (node (lf 10537312389) (lf 279253966913945622) (lf 69825498701903) (lf 3293473)) (node (lf 18144022421519) (lf 12752224432) (lf 495453140528185382) (lf 3309947)) (node (lf 22542605918217) (lf 7315529805) (lf 17114718383) (lf 98967321215016)))) (node (node (node (node (lf 1597575) (lf 125356405981236) (lf 1597575) (lf 1597575)) (lf 1044931881915941000) (lf 5302181903) (lf 811091)) (node (node (lf 96217938927759) (lf 15772450916) (lf 96217938927759) (lf 96217938927759)) (lf 11879702673) (lf 16711950551) (lf 2089087)) (node (lf 10671546503) (lf 9224227824150620029082) (lf 122610245099679) (lf 3244349)) (node (lf 319523) (lf 6778560517) (lf 15638257893) (lf 98966515908636))) (node (node (node (lf 11074117765) (lf 16643981366) (lf 11074117765) (lf 11074117765)) (lf 4094042157) (lf 6510223439) (lf 1859763)) (node (node (lf 936828446616682632) (lf 139654620758136) (lf 936828446616682632) (lf 936828446616682632)) (lf 12550840499) (lf 14832853147) (lf 3187075)) (node (lf 120407194837147) (lf 12685058205) (lf 123709958095056) (lf 3162443)) (node (lf 99517145063557) (lf 98531217821735768159698950) (lf 1941739) (lf 10603642910))) (node (node (node (lf 11208351879) (lf 16643981379) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 6107619411) (lf 17114783959)) (node (lf 46732801122323) (lf 134702322458773) (lf 9298167940976811344076) (lf 3211543)) (node (lf 270233571774595084) (lf 11732696719070832541742) (lf 8707908163813707907236) (lf 3178861)) (node (lf 56628003266567) (lf 1695949) (lf 139104127590573) (lf 548899))) (node (node (node (lf 11342520453) (lf 125358687682646) (lf 11342520453) (lf 11342520453)) (lf 16040468655) (lf 121510330671253) (lf 17114816731)) (node (lf 14295670933) (lf 31339772813353) (lf 52232909938719) (lf 3260709)) (node (lf 34636696870935) (lf 1540272) (lf 9076870068535266394278) (lf 92368640737296)) (node (lf 3837174991453258285064) (lf 14832771277) (lf 9372022478413690945710) (lf 116559507521576)))) (node (node (node (node (lf 1409359877) (lf 136351522422836) (lf 1409359877) (lf 1409359877)) (lf 483375) (lf 14027448519) (lf 2023669)) (node (node (lf 113811198828687) (lf 15435915366) (lf 113811198828687) (lf 113811198828687)) (lf 1450157) (lf 1843413) (lf 69827176546366)) (node (lf 118208171532423) (lf 68723570860061) (lf 140202699579551) (lf 3211583)) (node (lf 29140078370853) (lf 125908377247941) (lf 15638257833) (lf 117658213859356))) (node (node (node (lf 13221798021) (lf 14228676692) (lf 13221798021) (lf 13221798021)) (lf 3020201997) (lf 6510223377) (lf 16712114405)) (node (lf 1204243) (lf 33538661834773) (lf 123709890977949) (lf 3260675)) (node (lf 120407194820755) (lf 16980091037) (lf 15504023779) (lf 3293515)) (node (lf 125906229502117) (lf 1035941177349128326) (lf 1941613) (lf 117658348077086))) (node (node (node (lf 13356032135) (lf 17046683715) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 14430150867) (lf 136905708437736)) (node (lf 46732801122309) (lf 1098977826827436180) (lf 9298167940976408625308) (lf 3326231)) (node (lf 846763051944411276) (lf 12819226783) (lf 1892455) (lf 3162479)) (node (lf 88859811120685952352403462) (lf 1695939) (lf 69826438291535) (lf 15033172003))) (node (node (node (lf 9887797121270329483268) (lf 136353804124246) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226767) (lf 52232641470487) (lf 68727732019261)) (node (lf 7822230220957683957892) (lf 4228358203) (lf 69825364418591) (lf 3227943)) (node (lf 855771350710796430) (lf 680003) (lf 9076870067985174806694) (lf 116557896908816)) (node (lf 97318121824393) (lf 15906480325) (lf 16040927409) (lf 126455112319016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120a337c5b50cdd 0x13a424148bb875a 0x189c17148bd8766 0x3e40db82d985b2) (w 0x230633186a0917f 0x114424248c386a6 0x93c128815e918b 0x1a04309846a918f)) (q (w 0xd741b082309193 0x233630986a09197 0x1a42467c4010119 0xb72348c6950c42) (w 0x18641784695866e 0xeb424448d18ada 0x235627988c291a7 0x155e2ab86230ab9))) (q (q (w 0x88c1a881cb05d9 0x1af43788709035a 0x3435a86bb0d6e 0x7fe0ff836c8abb) (w 0x1aa246bc2830141 0xbba46cc62d0c66 0x237635088db8c2a 0xbba46fc61b0909)) (q (w 0x238e08588e18556 0x239632286710d15 0x1a12473c45108d9 0x45c00d48e98cc6) (w 0x42c24348eb8226 0x1212477c45111db 0x23c6228810b09fe 0x205a479c61f05b9)))) (q (q (q (w 0x219a47ac8210b92 0x22d247bc8710b92 0x1a2a47cc6410c8e 0xd7c11848fb8c52) (w 0x14ec2b448fd86b6 0x2406338868e91ff 0x1ce2481c4510905 0x127c3fd49058eda)) (q (w 0x191c48049078fee 0xd9c11849098672 0x243630b854c9217 0xb2a487c5c90aa5) (w 0xc2c098491185f2 0x184c34e430b895a 0x1a3248ac4831227 0x225c11849178ce2))) (q (q (w 0x43a48cc1b10372 0x3dc3ce410f8dae 0x1b5c088491b8f2e 0x247e14c8230923b) (w 0x248643688cb10e5 0x9b6136826905d9 0x2442491c2a306ed 0x194c44149118556)) (q (w 0x18f441049258c9e 0x3dc43749278c82 0x17243484929903e 0x1b0e36186dc9257) (w 0x21ba36ec6350d19 0x21ca496c63d0c8a 0x1cfa497c82301ee 0x88c1ea870d0e96))))) (q (q (q (q (w 0x16e42f782309263 0x207a499c331067a 0xb7249ac6470c7a 0x24e607689378572) (w 0x105e20b841b1229 0xb6220dc2a306dd 0xd8c1ba49158362 0x88c363870e9277)) (q (w 0x24f61b181868e1f 0x8c249fc6190a99 0x1da436c49418cea 0x3c407988108db3) (w 0x1b1c36f491b9236 0x250e12382308dbf 0x1a4242cc8590035 0x85a4a2c4d50b9e))) (q (q (w 0x16fc34849478546 0x252e228846e9293 0xd7c1ad824d0461 0x253e33486a0929b) (w 0x88a4a8c61b08dd 0x6c410b470d8e1a 0xa8c1ba49538532 0x24f6289893c92ab)) (q (w 0x6a4abc8cd0909 0x46c08a87bb8f76 0x23ac3df49598232 0x181a475c9591086) (w 0xa8c10a495b84a6 0x257e19f837692bb 0x258613c827306d9 0x1d824b1c61b0591)))) (q (q (q (w 0x25962f183d5120a 0x1aea4b3c6710d51 0x3438489698ed2 0xccc1a0823092d7) (w 0x344b4873a8667 0xaac163496987aa 0x25be275848292db 0x25c609b84c50971)) (q (w 0x15524b9c2b70461 0xc6416e45d58baa 0x25de15582ec92eb 0x1b124bcc1a30a99) (w 0xae406746c58d8e 0x11ac30b85488d8f 0xd1c33086a092f7 0x25fe0d181f492fb))) (q (q (w 0x11b24c0c6630d01 0x164c2a6498381ba 0xc641b949858346 0x107c2e983e8930f) (w 0x26261c2860d0c0e 0x262e306824d0c09 0x197c310848d0d51 0x18144c585da931b)) (q (w 0x264633c8230931f 0xddc1ba833b11f9 0x26561c9846a9327 0x1a024cbc6410cbd) (w 0x1aec00649998b7e 0x18fc2a946bb8d7a 0x266e22686048d7b 0x2676165861b08d9)))))) (q (q (q (q (q (w 0x181c30683f90bb5 0x268609a8182933f 0x205a4d1c3190d09 0x16fc30449a58726) (w 0x26a61c9882e934f 0x8c24d5c3f10d01 0x25ac11149ad83c6 0x1c26384822292d7)) (q (w 0x1a024d7c61905d9 0xf524d8c46d0c26 0xcb4118473b8e76 0x26d630986849367) (w 0x254416549b788d6 0x26ee12782dc9373 0x1a824dec5d70aa9 0x1ad400649bf8c2a))) (q (q (w 0x68c44d46b58d6e 0x264235bc63f124e 0x23543df49278b7a 0x270633886aa9323) (w 0xbc24e1c45112dd 0x186c17849c58556 0xe842ac49c7890e 0x272e09981629393)) (q (w 0xb244e6c6150d09 0x27460808186939f 0x274e3fc84eb1011 0x1aca4eac133019d) (w 0x270c45c49d786ca 0x18f435488711102 0xef4213865f0c42 0x126c02f8385074e)))) (q (q (q (w 0x276e03a80b693b3 0x19442b8857313b1 0x277606e88e693b3 0x27624efc101024d) (w 0x1e405d49d98942 0x278e09b816293c3 0xb224f2c13302fd 0x27a619289e781ba)) (q (w 0x14ba4f5c0d108d9 0x18c09349ed8312 0x1d224f8c10113df 0x141c482c3d5120a) (w 0x276e04189da8a0f 0x6024ebc67913ad 0x184c24149f38266 0x26ce19a89b293eb))) (q (q (w 0x27824fbc10b0f79 0x63429749e1854a 0xf5c20f898e93f3 0x18fc24d83bd07c6) (w 0x17c1c286510cbe 0x276433e85730ae2 0x276620f860c931f 0xef24fdc4a31121)) (q (w 0x263431086a9084e 0x17c4fd83850cbe 0x263c2b985710ca2 0x15c630c854a884f) (w 0x42c17a45738596 0xfe4303498d86a6 0x91c1bb49fd8c1a 0x27fe16e803b038a))))) (q (q (q (q (w 0x280624386170ad1 0xdd41b882931365 0xdc42eb88ca9407 0x281633883390d1a) (w 0x1a3431a824705b5 0x6fc47e4a07849a 0x282616d837113fe 0x282e328859d0cbd)) (q (w 0x11ba506c5f50461 0xb62507c393121a 0x22da508c377048e 0x22bc4d94a1389fe) (w 0xcec1184a158672 0xe2c2ad432f865e 0xadc0e282da942f 0x27fc16d4a19844e))) (q (q (w 0x177c2f0893093ff 0x287630b856c9437 0xdd250fc4ff1185 0x26cc47e8a21852a) (w 0x26161c989849447 0xcd45044a258a76 0x4ac1864a0991fa 0x28a61e0846a944f)) (q (w 0x23f2515c5bf0d19 0x28b61b88377053e 0x11ba517c53b0ad9 0x121a518c451134a) (w 0x28d62288a33875a 0x28de41d82f71045 0x15fa51cc10b1189 0x13fc3e64a3b874e)))) (q (q (q (w 0xdd251ec8811172 0x26cc47e8a3f84e6 0xa7447e4a41866a 0xa12521c37106ee) (w 0x290447e8293012e 0xa1652183351366 0x2906347863505b9 0x67431a8a2b0a9d)) (q (w 0x8c2515c2e305ba 0x28742434a45853e 0x292609a8316948f 0xb62525c38b0a99) (w 0x58a017c02f0062 0xbec41a4a4d826a 0xa7c1bb4a4f9156 0x26cc15b823114a3))) (q (q (w 0x17243464a539156 0x295e27f88c094ab 0x296643782fb1051 0x296e43f82fb1055) (w 0x127c24c8a5908a2 0x297627f88d294b3 0x22d252fc1011465 0x20ea530c8b711d2)) (q (w 0x298417d883911d2 0x34416c4a639196 0xcd41bb88e7048e 0x6fc1714a659196) (w 0x11b423580d11352 0xc6427f87b711fa 0x299441d88e91182 0x299e24f8829068e))))))) (q (q (q (q (q (q (w 0xadc18a8a5513fd 0xddc13a8a070462 0x299c41c833913ff 0x250e13a894294cf) (w 0xb7417182b706ee 0x7ac17d8a6694d3 0x29ae18a8a5494cf 0x21bc50488f10f95)) (q (w 0x282645b8837093e 0xb4c1bb82751489 0xb4e0f58a09056e 0xddc1238a5305b5) (w 0xb4c4658361066a 0xddc12382e285a7 0xce45314247866a 0xb4c1238a690632))) (q (q (w 0x26ca123ca4f14ce 0x293c1b88375052a 0x126452d8a59048e 0xce44ff8370848f) (w 0x22d2171c83905a7 0x7ac17182fb05a6 0xb6a169c4a3149e 0x11aa171c6230c6e)) (q (w 0x28261c989ff88a2 0x21bc24c887f1132 0x179c3544a45893e 0x91c3258a4494a7) (w 0x18dc16f4a458946 0x9dc3554a598c46 0x101c0474a5b86ea 0x1b16362800c94c7)))) (q (q (q (w 0xa541ba82810c15 0x165c32c857a94cf 0x1b41e64a6d8a7e 0x28864658a2094df) (w 0x296a538c34706e1 0x26cc474883b14ca 0x20ac24f88290632 0x295c3db4a658932)) (q (w 0xd1c46588fd1076 0x29941b88377053e 0x91c415861f0c42 0x293c52282fb0932) (w 0xbec41c42478946 0x91c169864711f2 0xb4e47488b6848f 0x15ba522c39308e1))) (q (q (w 0x25c0c34a57875a 0x192c0e082de94cb 0x29d62df860a94e7 0xb7a53bc53b0ad5) (w 0x3c09049bb9376 0xeb45174a798022 0x29f649386aa94f7 0x29fe02980570169)) (q (w 0x249a540c8fd06e9 0xcc41184a8384ee 0x12644094a85867a 0x8941158344950f) (w 0x2a2629f8574868b 0x202a545c9dd10dd 0x20da546c81f05f6 0x2a34547c2fd05ee))))) (q (q (q (q (w 0x91e12384a3151b 0x249a548c6630d3d 0x2a4e35886ad0bde 0x19542f389d71216) (w 0x1f3408588389217 0x294619a8a5093af 0x1a2c54ac6310ab5 0x8c41b286ac952f)) (q (w 0x16dc3464a99924e 0xdc416e8a690c6a 0x18a43584a698672 0x42c41846af8d5e) (w 0x250434746b18f8a 0xe4c44d4941940e 0x48615c81209537 0x233a46bc43111ad))) (q (q (w 0x16f433d48cf8072 0x17de2dc85f68cf7 0x15021dfc385077d 0xe141de45418712) (w 0xe8e1c183a2877b 0x176a1d2c3830749 0x18f435b45db8b6e 0x1a5607886948d6f)) (q (w 0x17122e3c5af0b8d 0x18bc47945c58b5e 0x76e0cb81da91e7 0x7720efc19703bd) (w 0x66415a41dd832e 0x11761bf845c856b 0xeda1cec37b0739 0x6540d543b786fa)))) (q (q (q (w 0x17962d885e48357 0x14f22f1c5b10bc5 0x6540d6453d8b66 0x6be0ca81ae835b) (w 0x26f22eac6430ba9 0x19244e449bd8c86 0x29ee2c28a7a9393 0x281a54bc643152d)) (q (w 0x8a44c44a078682 0x105e27d84169313 0x281250dc5b11435 0x191c5154a058c86) (w 0x15760ca855c9457 0x32360c6c10019 0x1afc00646b98d72 0x1afe3828222801b))) (q (q (w 0x88a382c7070445 0x1c4c15a42238e16 0x1c1e39b83d4856b 0xf52385c73907a9) (w 0x1cfc1ea47138e7a 0xf563a083d48e6f 0x117239cc74508b9 0x1d4429e445d8e8e)) (q (w 0x1cfe3aa853c8e7b 0x14f23a0c7530a79 0x1dc4337453d8e9e 0x19be3b7866e8e8b) (w 0x1d7a38ec76b0e39 0x1dac35f47478ed6 0x1c1e3b587068d7f 0x1bca29ec76b0a79)))))) (q (q (q (q (q (w 0x1db435c46f38eda 0x1c163b687048d73 0x1b4a385c76d0e15 0x1da437a46d38ed2) (w 0x1bfe3b486fe8deb 0x1cc2396c7690e59 0x1da439c47318ed2 0x1cf63b4873c8e73)) (q (w 0x3237bc7650ded 0x1d94111400d8eca 0x1c4e3b287128447 0x1bba372c74b0dc9) (w 0x1d2c39946ef8e96 0x1b063a586c08e67 0x1c9a39bc74b0e6d 0x1ca437d47278e52))) (q (q (w 0x1b9e39486e68df7 0x1b32381c7290e05 0x215400d46cd8e52 0xf7e1ef801a8e53) (w 0x6a1c3c3870035 0x1f6400d43838706 0x1d3e429801a8e97 0x6a1bcc3790035)) (q (w 0xe2400d4385870a 0xf661ec801a8713 0x6a1f2c3e50035 0x212c00d47518fea) (w 0x1d5641f801a8ea7 0x6a3afc85d0035 0x210c00d476590c2 0x1dae413801a8ed3)))) (q (q (q (w 0x6a3b6c84f0035 0x203c00d476f908e 0x1df63be801a8ee3 0xfa200dc79b0035) (w 0x4c1f440198032 0x5e00b83e88027 0x1d021f4c19b0e7d 0x66c29e473f8336)) (q (w 0x1cf60cd873c8a7b 0x15ca3a0c647140d 0x68c2a745738346 0x1f6649f82c68f37) (w 0xab44b547f58346 0xc40e2480f855e 0x2162413c2df1376 0x22ac00980170032))) (q (q (w 0x210e17c88e2907f 0xaac164484786a6 0xb7a427c2f91097 0x2062429c1b90572) (w 0x179c3034855875a 0xebc35d485d8b3e 0x2186242848908b2 0x24fe27e84f70e6d)) (q (w 0x2272503c3931139 0x163c3e14a9d8b1e 0x2a862c7882e953f 0x205a551c58f10cd) (w 0x163c44d4aa58b1e 0x2a0e1248a82954f 0x11e2554c36106e9 0x9fc05a4aab8716))))) (q (q (q (q (w 0xec16d4aad84ea 0x286650c82b7155f 0xdc43a082750462 0x1a02558ca6906ee) (w 0x25a2559c54b0c22 0x15324b4c45508a6 0x34430b82d9033a 0x124a55ac47108d6)) (q (w 0x25441644ab789c2 0x7340e9896a9573 0x2af633886ac9577 0x2ac619c86471561) (w 0x286615b8a1905b9 0xa7614e82930461 0x1ef255fc34706d9 0x13944a74ac186a6))) (q (q (w 0x2b16064812e9587 0x14ba563c1d114ed 0x6540fa4ac989ce 0x118c4b84acb832e) (w 0x33a4b8c6730a2e 0xae408ec465023a 0xbba566c0e90266 0x3442374acf8566)) (q (w 0x2b4e272852e95a3 0x2b5632b851f1579 0x1eda56bc6571579 0xbba56cc83b06c6) (w 0x7442b64adb8c36 0xd4c27986a295bb 0x2b86201868e95bf 0x1a3c20184c1107d)))) (q (q (q (w 0x20fa571c671122e 0xbb2572c51d0a2e 0xe4c1e64ae78c2a 0x2bae0e782f095d3) (w 0x22cc00980170ec9 0x2bbe1b1837295db 0x1f821a6c34d0d41 0x2bc60ca819b0a96)) (q (w 0x16bc2da86831159 0x1c5638a832895e7 0x1c8a57ac3050d7e 0x2bde17f83590446) (w 0x1a2434085b515e9 0x2be62da868095eb 0xc7c57dc6670d09 0x2bfe32b86b295fb))) (q (q (w 0x2c0613082650d3d 0x2c0e1bf837b08d5 0x2b5a582c5d1122d 0x2c1e48b85d11196) (w 0x16bc38387570b8d 0x97c5738b009613 0x1afc3884ae784c2 0xa42a74b0b851a)) (q (w 0x1d0e3838742961b 0x2c1e41d8835160d 0xbb2587c5b30a95 0x16bc57c4b1184c2) (w 0x65c0ca81f695f3 0x2c5611b86889627 0x2c5e2e0839912f5 0x229258cc04b0ad9)))))))) (q (q (q (q (q (q (q (w 0x14ec2a54b1b8bce 0x2c7e20c8568963b 0x2c8619c83370f59 0x153258cc0491631) (w 0x147c3e64b238052 0xd1c1764b259172 0x2ca62f3860c964f 0x2c32595c53b0a91)) (q (w 0x643b54b0d834a 0x100c28d8013002e 0x240448b8b070962 0x20ec41a86470672) (w 0x16c434e4b079072 0x179c3574b2d8b6a 0x2cc63268870965f 0x1a72599c51f0f6d))) (q (q (w 0x2cd627785310822 0x20ea587c5af161d 0x10dc1e54b339666 0x2ce62e881c4966f) (w 0x1d4a59dc02703ed 0x2cf60098019002e 0x230258ac23b1629 0x191c5984b3f89e6)) (q (w 0x2d061a386a09663 0x2d0e1f683ef12f5 0x178a5a2c2a70ef5 0xa9c3c74b478ec6) (w 0x16bc2d985489693 0x2d36335869e9697 0xd0632383411609 0x10ca582ca190461)))) (q (q (q (w 0x26422285e90772 0xfbc46444338a3a 0xa7c1b94b4f87da 0x17125a8c3631526) (w 0x90c5a9c7370eb6 0x2d5e3b385e296ab 0x1cc61db87310e75 0x6400980170ed1)) (q (w 0x53c2574b5990fa 0x2d6e229846a829f 0x2a4a582c3331609 0x232c53e4b5d9196) (w 0xf2253ec29f052a 0x7440fb4b5f872e 0x2d8e153837296c3 0x22e25b2c6750d19))) (q (q (w 0x1a325b3c7cd09e6 0x2da611883330ba2 0x179c35486310aed 0x18c42ba4b6b8b3a) (w 0x2dac2f3898f0d52 0xd9c5494b6b8b3a 0x13bc272873696db 0x13bc272873a96df)) (q (w 0x22cc00c8aec96e3 0x21cc28f87bc95db 0x280c14089b296e7 0x8c2142ca43050a) (w 0x22ca5bac29f052a 0x2dde2dc85bd0d52 0x124a1a0c3411195 0xc644db4b79874e))))) (q (q (q (q (w 0x1dfa5becab516f7 0x2dfe43687bd050a 0x1e225c0c2a706ed 0x19943404b83854e) (w 0x2e1e09b815e970b 0x15ec2ba827d03cd 0x15062dd85409713 0x245a557caaf05b9)) (q (w 0x198c34e4ae195c2 0x173c26788e49717 0xa5c04b80b8971b 0x11de23b82e0852f) (w 0x1a345578b3905b5 0x6aa59cc6290c5e 0x19844d14b8f8df6 0x2c7e1d58b1e9723))) (q (q (w 0x2e4e1c785c10a91 0x2322581cb031079 0x8425cac5c10732 0x764178421183d2) (w 0x10442068568972f 0x2e6e3b085e49733 0x2e762cf85e70c11 0x1a225cfc4f10a61)) (q (w 0x17742b54ba18b7e 0x1a1433086110d66 0x15d421385769747 0x136a213c64f0d2e) (w 0xb7226dc4df07b6 0x1d5c2e244df81ee 0x2ec016808e974b 0x9fc050402d8172)))) (q (q (q (w 0x8c25d3c1830302 0xddc13a874114d6 0x29ae32188030672 0x284646583351421) (w 0x1a2a534c64714d1 0x2eae3218ba98b92 0xce45588a6b06e1 0x239c3fc4a6b9006)) (q (w 0xbe406e8805092e 0x13343ca8a6b0fde 0x9d44a044978fe2 0x191c19c837106ee) (w 0x128c40282f90fde 0x241c3f88803092e 0x288c51644978a4e 0x287c3f787b314a2))) (q (q (w 0x250640187f105f2 0x288e32a85e714f9 0x1fc425182f91009 0xdc4535c9b30fde) (w 0x200c14a8b7506ba 0xddc1b08a6a975b 0x29ae4018bad06ea 0x126440289410ff1)) (q (w 0x201c53588090946 0xbe43f74497892e 0x29ae1c9846e9283 0x1fc25d6c3930791) (w 0x12643fc49419282 0xd844d98940975f 0x2506401837506ee 0x23a25d8c0530afd)))))) (q (q (q (q (q (w 0x17f448b4bb3864a 0x27042f78a8506de 0x2ede04b817e976b 0x198c24282e50d41) (w 0x253434642e588a2 0x25364c9833f06e2 0xdc25dcc4ed0909 0x23125ddca511196)) (q (w 0xc645d04bbd89da 0x18dc16c85551743 0x2efe3258a730382 0x2efa5e0c5890ffd) (w 0x23a44034bbf81ea 0x29025e1c3190672 0x19ac35043438686 0x2f16276852a9483))) (q (q (w 0x2d743d9829f1275 0x200c27089d309da 0x193416e4bc78ff2 0x2f2e4d1836c9793) (w 0xdd250eca1d1175 0xa7c4a04bcd96ea 0x126c32b880516ba 0x26cc3f749419006)) (q (w 0x24ec17c8a2d052a 0x13b432787b3100a 0x200c4a087f9178e 0x13843f884970ff6) (w 0x17340df85549283 0x1ecc4018a2c978f 0xbe43f78bc309e6 0x20244e9849b100a)))) (q (q (q (w 0x1fc424b87fb1282 0x2f3e4f687b29283 0x2f325e8c6510cbd 0x20225e6c8031196) (w 0xcb419a8bcd1786 0x24ec51c87b29787 0x14ac21f8777054e 0xcfc4c18794979b)) (q (w 0x2f3440482e5100e 0x12843fc87f708a2 0x1fbc17c88050936 0x1fc424b87fb1786) (w 0x2e043bb42e59282 0x125c3fd852b087e 0x15da172c2e51282 0x155224bc575131e))) (q (q (w 0x168c32f49418a7e 0x3bc03a8126931f 0x3a607487509703 0x2f0e19f84d31201) (w 0x19442cc853f092d 0x19442cc865e979b 0x2f56126836e97a7 0x263a20bc4170839)) (q (w 0x107631f85c911f6 0x153247dc6f50e75 0xa741b64bd78726 0x2f6e263869097b3) (w 0x11b2074c0f901d1 0x66417640f98952 0xc4c4a14bdd832e 0x18725efc37706e2))))) (q (q (q (q (w 0x17bc3574be18cc6 0x1abc141818697c7 0x13b44f64be586c2 0xdfc1be88ec97cf) (w 0x2fa62c8854c91db 0x294a5f5c1b905b1 0x7f42bb4a538caa 0x2fbe325885297db)) (q (w 0x2fa25f8c43f0799 0x2fa61c0837b0346 0x17742f385691099 0x1ee427083630d5e) (w 0x23b4241859510be 0x1254422884112de 0xe041bf837d093e 0x2fd619f869097e7))) (q (q (w 0x257a5f9cbf31605 0xa8c49d4bf78546 0x23b442f87b917f3 0x1254422884112de) (w 0x2fcc3f98b03093e 0x1a3a3dcc37f06fa 0x1ee441248ed867e 0x20965ef82d88f73)) (q (w 0x2f7e2f685210d5d 0x19c45f9c33d0d19 0x49a5fdc5d70c86 0x128442b4bfd80f2) (w 0xb723dccb030f72 0x18fc4c74b038c82 0x2ffe155861c931f 0xa1c600c34706e9)))) (q (q (q (w 0x47e08f84929807 0x17562ea83a30ab1 0x109a5b5c65116d5 0x167432f86230bce) (w 0x1cc10a44278ca2 0x301e47e836c980b 0x49a604c3250591 0x1cc0934c0b81ee)) (q (w 0x303e07b8a68981b 0x302615582f91811 0x248a608c2a30c1d 0x11940674c138672) (w 0x305608a80e70572 0xa44107827906e9 0x2d962e48b64982f 0x156260cc2750c15))) (q (q (w 0xa841bb4c1b8a7e 0x29563218a54983b 0x12e25e1c6451785 0x1aba25cc5090cee) (w 0x2f260fc4210846 0x308e2248c21810e 0x155a612c6d30e2d 0x17c43034c27833a)) (q (w 0x30ae27086ac9853 0xbc2616c2a70179 0x7240fc4c2f8202 0x243e321890e9863) (w 0x2ea2619c0d1024d 0x197a5d4c6430ce2 0x131c4724c358c7a 0x30de2ce8c3491cb))))))) (q (q (q (q (q (q (w 0x192c0dc80e705bd 0x30ee28586a89873 0x15a2128c2510385 0x237c1784c3d8b12) (w 0x4c00c8754987f 0x1d52620c86d002e 0xb6a621c0e501de 0x247a622c1b9056e)) (q (w 0xa4410a491f851e 0x1144243429183c6 0x312632a8574988f 0x312e1a583511261) (w 0x76a626c03f0385 0x76e2b4856d04d6 0x313e06b80df0d89 0x3b623080ed0d8d))) (q (q (w 0xbba628c3130289 0xc3c1184c5391be 0x203e40782c898ab 0x1a12628cc510301) (w 0xc8c3424c57864a 0x10fc0c5853098b3 0xee4217849298b7 0xcfc3464c5d8142)) (q (w 0x6b262fc6230c62 0x1b0437a810d15d6 0x1a22630c70d0e12 0x318e19182c70482) (w 0x434178804d090d 0x7ce0f987d098cb 0x1cc03b88530e95 0x319e3b085e290a7)))) (q (q (q (w 0x15b2634c3a70911 0x66c0cb8c6b875a 0x66c0ca8bd698db 0x39c07a874a98df) (w 0x31c627086ae8e97 0x1212639c4f313d9 0x16543e849139226 0x31de31c82de98eb)) (q (w 0x31e60cc819705e1 0x16545ee8c031595 0x1f42565c7d505f6 0x2b2e3f48acb1826) (w 0xeb44814c038946 0x1f6c63ec4eb18f7 0x194425087ed0fc6 0x1f742d489970c9e))) (q (q (w 0x300e60187df0936 0xddc1b8874111f9 0x2c1263fc3390fce 0x193c3558a0504ee) (w 0xdbc3f687410ce2 0x191c3f3834706a6 0x1f5463f87b10672 0x1ec408582f51806)) (q (w 0x1f540cc819718fe 0x2c1624d87dc85eb 0x19544e042f585ea 0x2b2a63fc5e71807) (w 0x6c44b942f585ea 0x25ce3f382d905ba 0x1f8a565c3f1078d 0x17746384c818b16))))) (q (q (q (q (w 0x320e2d4865e98e3 0x124a642c3ff0745 0x32263598c878c66 0x1872645c64f0cbd) (w 0x32360cd819908a2 0x1f742ce8c6d0fc5 0x1a72647c5810936 0x1f6a648c66309d6)) (q (w 0x1fb433184a1191a 0xbd43f5865f0c9e 0x126c3ee8c8f0c82 0x324e32a86ac991f) (w 0x2df61c9858f16f9 0x214c10981e31365 0x192c2cd8beb0372 0x12543ed8b7d0fc2))) (q (q (w 0x1fa417a87eb0fce 0x32561dd874b191e 0x65c17889f11625 0x1fa43ea82fb0332) (w 0x1f4463a8c97991e 0x1fa41dd874b192a 0x14ac3ef4c75991e 0x11c42708499078a)) (q (w 0x3dc08087db0926 0x325c1788b1301a2 0x6640cb82fb0b2a 0x1f7e3ea8c8f0fd2) (w 0x15542ac85cb0745 0x166c29f81b9177e 0x1f6c63787e10c96 0x1f4424a82f50fd6)))) (q (q (q (w 0x2efe32c8c750fbe 0x794429c74b10a5 0x29b432581b9042e 0x16042c787e10546) (w 0x1fa43ef87d1177e 0x1f7e63a8659191e 0xb7c64b81b90fa1 0x2df43f0846d01a2)) (q (w 0xbd43f58c8f0fd2 0xb7c0f2874a977f 0x1f4415181b9041e 0x1f845df85810b2a) (w 0x113c22f87db16fa 0x1fac3ef86250c72 0xbd664787e905ea 0x117e4d98c450461))) (q (q (w 0x83c2aa81e30b9a 0xa8c325853f0372 0x163c2ca87e10fa2 0x323c3f487e70b02) (w 0x83c0f1845e8e97 0x15543f382a30b9a 0x166c29f864b0372 0x1f7e080849288bf)) (q (w 0x1f541518c0117b9 0x3dc47387da977f 0x1d2c64b8c7581a2 0x2efc3e882f50fba) (w 0x1f9c4d98972977f 0x1fa43ea82fb0fa2 0x17ac3034973991e 0x16fc3ed864d12e6)))))) (q (q (q (q (q (w 0xa8c3a58af118de 0x1f4422f87e10b3e 0x1fa43ea8bbf05f6 0xbd43ee8c75191e) (w 0x192c1968c4485eb 0x192c039885288bf 0x214e1e0852a8e97 0x247c2d2874b042d)) (q (w 0x1d2e3f381b908be 0xbd43f1858b192d 0x11c24b9cc8f0fd2 0x34407b87db0786) (w 0x65c589856d12e6 0x162c3ea82fb0336 0xbd43f1874b0fa2 0x26ca3a5cc8f0fd2))) (q (q (w 0x25ce5dd8a511442 0x153424a83930fb5 0x1f842c1819b032a 0x1fa417a87e30e96) (w 0xeb43ee4a21991e 0x1f842c1856d1442 0x1fa417a87e30e96 0xbd60cd8197191e)) (q (w 0x3cc16683250f25 0x1f4c0ca819901a2 0x167c10a474b85ea 0x24443ea47dd8546) (w 0x288617a87d3032a 0xb0c51084a10fd1 0xbd43e987db0d0a 0xa1c15181f28587)))) (q (q (q (w 0x18c5ee834706da 0x65c63c8101024e 0xb1c18c87d5032a 0x1f6c0ca874b0586) (w 0x7ce0cc82f50fa6 0x1f545ee810b06b1 0x1f52161c221043a 0x1b4438e82c305e2)) (q (w 0x2c002819701c6 0xb1c19282cb0cc6 0xbd43e98199032a 0xbe43ea400583e6) (w 0xbd43e980050017 0x163ed84a10fd2 0xa8c5118c810fa1 0x18fc4ca87e083e7))) (q (q (w 0xb0e00284510cbe 0xb0c3278be10fd9 0x14228819b0332 0x1f8453d87e28587) (w 0x1c760cb85a30b3a 0x7cc57742c38586 0xb1c33183190fda 0x6543f38199191a)) (q (w 0x7ce00282f50fa6 0x1c4c1d48c2b0905 0x11ac32a8723071a 0x31b43f683590fc6) (w 0x323433086630cca 0xd1c08587b103e6 0x1fa417c8bdd05e2 0x8740cc81970586))))) (q (q (q (q (w 0x1f4c3f287d70442 0x1f54002845105ea 0x7ce1508214800b 0x2eac3f0858f18dd) (w 0x11b406e8792843b 0x88617a87d3099a 0x872161c3191291 0x198400287eb0442)) (q (w 0x11440cd81990c3a 0x87623d84a48337 0x1fa40cd822188ce 0x1e4a38ec71d0337) (w 0x26344ee87b1129a 0x197c314864f0fda 0x1f9c0cc81970e3a 0x66c31e82f50fa6))) (q (q (w 0x163ea80050fd6 0x1f6a0cbc63308f1 0xdc2002c0050942 0x1c76163819b8632) (w 0x1c723a5c5ef1509 0xd1c17a87d3032a 0x6563ea819917ba 0x6520ccc6690c39)) (q (w 0x14005c7e90016 0x1658282f50fa6 0x25120cac03f0745 0x14005471d867e) (w 0xdda002c2f50fa6 0xe0439f400b8632 0x1cf61c0873c85eb 0x14f21f4c38107d1)))) (q (q (q (w 0x160c51743818702 0x1cfe2c18a768a7b 0x125a3c9c2a715dd 0x193c35644978ca2) (w 0x1f463218b648f63 0x3112148c59f0521 0x160c58e47d38c96 0x1f5e3388ae08fab)) (q (w 0x2ce23edc64515c5 0x196462e47e18c3e 0x1f963238b688fc7 0x15e62bc862b0af9) (w 0x30e22bec64f131d 0x161c56347e78572 0x1fae0d189108fd3 0xd0a3f6c53b12f1))) (q (q (w 0xd0e32284d301fa 0x1fb24a4c5951781 0x2c644b5494d8b06 0xb1c13082ff0182) (w 0x25dc17881f50596 0x25ae00281d10556 0x25ac0fa8237058d 0xb2a4b5c1d10556)) (q (w 0x1ee4155896b003e 0x7442c3896b83ee 0x16c44bcc1a30a76 0x1d8c2f2498d8fd2) (w 0x28861f4861c8ec7 0xeb408282e70d8a 0x120c24288c1075e 0xe4c1ca80050f72))))))))) (q (q (q (q (q (q (q (q (w 0x28be228846b08a2 0xbc253bc1a90595 0x16a461a4ac783a2 0x2b8e2a0863a95c3) (w 0x652578c3ff0d21 0x154c2aa8b0587fa 0xbb2589c5c9083a 0x15aa59cc2ff0602)) (q (w 0x99413089af935e 0x209c039838696cb 0x15a2413c6390062 0x2eee29d8b69875a) (w 0x2cf25dfc6711925 0x185c2364b3d912e 0x46c08a87649783 0x2f863a4850497bb))) (q (q (w 0x118c2494c2b8e16 0xacc1784c398cae 0x26ac2354c45820a 0x1ad436880e098bb) (w 0x103c1e54c6d800a 0x6ba637c3a91206 0x6342994c75846a 0x22ca640c43f18f3)) (q (w 0xd8c47e88af11d2 0x9f41064c8d8632 0x323e2dc89b3123e 0xce453c8c8d12a9) (w 0x49c0db82d9066a 0x323607b8077092a 0xf941c184dd08f1 0xa8c1064c9387b2)))) (q (q (q (w 0x18e415c8c9300b6 0xcdc19c864d05be 0x325e1d28478992b 0x25cc33d83db096a) (w 0xcb419c864d0b7a 0x326627688d28cf7 0x25cc43e87c91142 0x167c33d863b0cb6)) (q (w 0x13b44414c9b8c9a 0x13ac3e74c9d89e6 0x326a64fcc9d0f7e 0xa444d94c9b85a2) (w 0x301464d85bb0a82 0x125408b805b0546 0x12840918c950202 0x25ca2a0c0f7191a))) (q (q (w 0x326e64e84ed10fa 0x26cc46982910f49 0x27b419b87a90f3e 0x23a43e74c9d9936) (w 0xc6464e87c912e6 0xa4432d8ae2993b 0xce44578a1512e6 0x324c089867b193a)) (q (w 0xce424a864d0a82 0x32541688101066e 0x3dc64684a10246 0x229464d88d285a3) (w 0x167c64e87cd1102 0x45c02d82a3180a 0x32341688461070e 0x48c0808339092a))))) (q (q (q (q (w 0x228464f88d285a3 0xdac48f86ab10fa 0x16c02e820d0afe 0x18e46478c93022e) (w 0xb7c52c862f0c6a 0x48c16887e70372 0x323407b864d0202 0xcdc1968339092a)) (q (w 0x15066068c9285a3 0x1f9c0dc82df0c72 0xce464680f70c9a 0x150232dc2d1066e) (w 0x193416f86390572 0xcdc19c8c8d01ee 0x118441381268a83 0xf9c1d284dd08f2))) (q (q (w 0xce407b864d07ba 0x12dc64b43a5866e 0x1184076814307b6 0x19ee1688c0a8287) (w 0x324a0a1c64d0285 0x209e07b864d104e 0x1cc4138a810285 0x15041d2891f0cf6)) (q (w 0xcb419b82d10cb6 0x323407b83350672 0x13ac5a0836c8287 0x50c49142d18cc6) (w 0x13fc1a989568287 0x247c1bb43a58216 0x3dc32682dd056e 0x22422a0c1431116)))) (q (q (q (w 0x21d41ba88cb143e 0xce44478335092a 0x222c2a0832d123e 0x50c41681430f82) (w 0x247c19a8a808cb7 0x222c2a0865b065a 0x44c3b741438286 0x6343c84541822e)) (q (w 0x62c3b9465b8eea 0x283232dc65b0312 0x19ee32a857f0b72 0x5c00980190ef9) (w 0x43463648278f12 0x142c2494a0d820a 0x132c29b4ae38cae 0x12a422e4c05888e))) (q (q (w 0x9fc12a8c5488bb 0x60c0c0816102c6 0xbb402481108953 0x13d434e4c0d85de) (w 0x13ec4984c558cd2 0xf1a646c00509ea 0x1450d4c8f8b1e 0x2aee0028aba9437)) (q (w 0x3235ac0050d69 0x1435c400d800a 0x25a600289688d73 0x1aea362c0050d89) (w 0x1436046bb800a 0x1c36002870c8d83 0x1c22387c0050e1d 0x1435f4709800a)))))) (q (q (q (q (q (w 0x1c1600287048d7f 0x2182111c0050445 0x1457a4861800a 0x24c6002893095eb) (w 0x2bda585c0051615 0x146254af7800a 0x203e002880e9897 0x3182627c005189d)) (q (w 0x125443f4005800a 0xe3c2a44c618942 0x126c4314c939262 0x3940778858992b) (w 0x1b0438081dc992f 0x3276360870c9937 0x325632e8c611929 0x328643b81a30ff1))) (q (q (w 0xf52651c43f0f19 0x1b0437c4ca5989e 0x193c41d4ca7835a 0x13ac3514ca98cbe) (w 0x193c32888a69957 0x4c00b876e995b 0xf52657c88b0032 0xea41e34cb18d8a)) (q (w 0xcbc1bb4cb3886e 0xbc430c856a996b 0x7541a88976996f 0x2bc61fe8af09973) (w 0x1a34348867309b1 0x32f60d182ca9977 0x83a3a5c74b1381 0x1a2a65fc2150062)))) (q (q (q (w 0x330633889c10c3e 0x329a661c9ad0af1 0x331616382c9004e 0x208a5eac25717a9) (w 0x1a1430a86630592 0x75c2f0856e998f 0x1cec627873d075e 0x120a0ebc93107aa)) (q (w 0x332e27d8cc98752 0xeb41d78c4f07d1 0x43e35c810e999b 0x25a2667c0c118d9) (w 0xe54299846d086e 0x138c39d4cd1871a 0x9942f14cd389d2 0x335e06e89ce99ab))) (q (q (w 0x2bb466cc65716ed 0xe346584cdb8026 0x11ac06d80d519bb 0xebc1d4845111ce) (w 0x16e42ce849699bf 0x128c4454ce18b76 0x3742384ce199c2 0x1a4426687a919c7)) (q (w 0x2e0a672c3930b6e 0xa1c0fd8ce780da 0x33a60d182fd0b1e 0x21f2675c2a31005) (w 0x79c2bf4ced91ce 0x16f4321868c99df 0x30c42bb4cf18b6e 0x1552618c5bb0b72))))) (q (q (q (q (w 0x16dc1ee8553032a 0x7242bf41958b76 0x33d60e4857699e7 0x18142cb8ae91679) (w 0x209c226843f00da 0x16dc2dc8803054e 0xf9c1ee83e3195e 0x16546754ae98546)) (q (w 0x33844558ae919ef 0x33e664f88c095d3 0x22cc67dc4eb1181 0xbe447187c906c6) (w 0x2e0a67ec347106a 0x19143464b83887e 0x230267fc5b70b7a 0x1541de4d0189c2))) (q (q (w 0x2cf46728ae89a07 0x1a343228cf110da 0xf9c1f183dd0b7a 0x30c2574c36b0b6e) (w 0x209c0ca806d0c3e 0xf7414382a70b2e 0x2442618c3e707c6 0x4040f7812701a2)) (q (w 0xbf415582ef12ee 0x30c444b4ce580c6 0xbf467b846719d2 0x338445582a31006) (w 0x21f467e8cae9863 0xf7424a849f19d3 0x15da678c3e707c6 0x68c0fd4cfd8b2e)))) (q (q (q (w 0x30c4678886c9a0b 0x33844558ae9115e 0x30c62cd855495d3 0xaa40fd89f105dd) (w 0xb6416e8803033a 0x193414380f70286 0x207441a8347093e 0x22ac67b836b15d2)) (q (w 0x50c40149f199c2 0x20d424f89f105f6 0x2ba440e8ce11156 0x16e41038bec93e3) (w 0x17c2ba42078b76 0x2fb62dd85b90aee 0x186c0ce89eb05b1 0x200c52782ed03ea))) (q (q (w 0x207414381c90402 0x239a678c8350b02 0x21f40938d0781a2 0x15fc1dd805500ba) (w 0x16ec2dc8bed19e2 0x22ba5f6c86d068e 0x192c3238b3d16fa 0x16f41de848b0c76)) (q (w 0x16ec1f383e307ba 0x122e2dd85b90afe 0x8b424582a303cd 0xdac4f88bed10da) (w 0x33844558ae9103a 0xb74683887c8917 0xdac245861f0cb2 0x27c44368ae9103a))))))) (q (q (q (q (q (q (w 0x8a410381c48917 0x2fb468382d897db 0x317439d873d0a86 0x16b422884f50c3a) (w 0x1064007855f10a2 0x2fb646086630d3e 0x2d6408fc3bb023d 0x23041b484e117da)) (q (w 0xf74117822d0d2e 0x2fb61a383e707c6 0x7944018a4f05d9 0x16e41dd857f0392) (w 0x21f2678c8350b76 0x13843e48cf11472 0x2fb44598b7706c6 0x27c44368ce1068e))) (q (q (w 0x207441a86390552 0x189c34688af15d2 0x18bc2db85bd06d6 0x124467749f18916) (w 0x3d416c8127040e 0xbc2dd822d0b72 0x27c4394836b0c5e 0x2ba440e848b0572)) (q (w 0x33c61de857e97db 0x3d416c820703ce 0xae44f8872917da 0x2ba440e848b0c5e) (w 0x16ec1f1822d0b72 0x74453d420786d6 0x200c4f8c8350917 0xf9c0e08b3d036e)))) (q (q (q (w 0x3d416c83e307ba 0x187c3178aae95d3 0x123c3548368955f 0x2abc5748b590232) (w 0x16f401780f5024e 0xf74117822d0b72 0x7ea557c3e707c6 0xa9c413806d149e)) (q (w 0x156c0dc819d1006 0xa1c5be88970c96 0x16dc1f383e307ba 0x228445585890b76) (w 0x191c3464ae9840e 0x2ba25f6c5b70b7a 0x126c24a886d0746 0x81c4508aaf07ba))) (q (q (w 0x2ba61b58bed115e 0x34407b8ced10d9 0x21b2676c62f05ba 0x1f22684c0f71a0e) (w 0x342e1b184e11472 0x246417682fb1005 0x187434f853b0ac6 0x3436117822d0cc6)) (q (w 0x34344598d0b16ed 0xaa416c8451068e 0x33b4684883505ba 0x2ba443e82071142) (w 0x342e1b58bed115e 0x293c686c1d105d9 0x21b424f81431006 0xb7415488351a16))))) (q (q (q (q (w 0x21f41a388ab1a12 0x81c450836b15d2 0x198c2758a2e9a17 0x2ddc1b185249a1f) (w 0x270c1f383e31166 0x128c4368caf075a 0xf746768d0b0942 0x21f41b583e707c6)) (q (w 0x270e10388a115d2 0x71451a820513bd 0x192c4368d0905b2 0x2ba443e89c30c9a) (w 0x81c4508aaf0452 0x7440fc49c386d6 0x2abe1558d0c946b 0x2aba470c2f911c1))) (q (q (w 0xbdc1654ae985ee 0x2cf40d188350556 0xf7401d803d0aae 0x3442db83e707c6) (w 0x2abc41a4b779006 0x200c450834705fa 0x155c5228b3c99db 0x22ac250886d0746)) (q (w 0x8a45bb81c319da 0x16dc1f383e307ba 0x20d25bbc0d1103a 0x342e1b187c911de) (w 0x125424f8ce9115d 0xa8c5bb4ce999fe 0x33a25bbc9c3040e 0x33a61f383e307ba)))) (q (q (q (w 0xe34082810d1961 0x18c1e48835072a 0x120c08084f5024e 0x342c4598a331996) (w 0x21442d68451075a 0x266a674cce910da 0xf8c1ee85b9054e 0x2d6424c899b8b6e)) (q (w 0xf9c1f183dd19d2 0x207410388a106d6 0x266a5bbcb771386 0x162c6754ce98946) (w 0x33a44558b7719d7 0x2cf25bbc2071142 0x168c436887d1412 0x33b445584a10936))) (q (q (w 0xf9c1f183dd0546 0x2ddc4e1881d040e 0x230427c8a1a840f 0x12740ca49c38d3e) (w 0x127631f85a31336 0x7ec1e6819d142d 0x10fc52785bb0b6e 0xf8c1ee8caf00da)) (q (w 0x74441a499b87ce 0x91c50bc06d03f2 0x209c40182871336 0xf741f383e3054e) (w 0x266e24e88ab19d6 0x285a5bbcc4d0aa9 0x266c325881d05fa 0x209c24e88ab19d6)))))) (q (q (q (q (q (w 0xf8c1ee8287054e 0x127644b880307ce 0x339c4cdc2fb1469 0x200c2c38287106a) (w 0xc743864a17893a 0xf9c24d8b58946b 0x285c45583dd07c6 0x200c4f8849c942f)) (q (w 0x2fb224ec2a3142e 0x27c611688af142a 0x2d5a50bc6550d55 0xf41d14b578e1e) (w 0xf7432582d90ab6 0x32ba5f6c5bb0b6e 0x2282673c4a3092e 0x3412670c49d19c2))) (q (q (w 0x16042cb8b3d00da 0x33a61f383e307ba 0x15dc44b861f0aa9 0x7ec0e4819d0346) (w 0xa1c67b806d03f2 0xbf415388270b6e 0x339c45582a31006 0xf9c2dd849d1142)) (q (w 0x339e2dc83dd07c6 0x33ae2aa8c4d0aa5 0x1872676c0d710d9 0x33a44134cff88b2) (w 0xf8c1ee8287054e 0x209e24e88a107ce 0x209a674c0ef024d 0x2282413c8ab05fa)))) (q (q (q (w 0x209c682c49d0b3a 0x1212413cce71006 0xa8c4134ce7820a 0x342e50b88b2904f) (w 0x34362dc85bd074a 0x344607380f50e51 0x344e02e8059030d 0x51268ac24705c9)) (q (w 0x2c409380f101ce 0x8b40c181870142 0x81c1f383e3045e 0xf8c1de8119091a) (w 0x2c4413881c8163 0x21f468688348163 0x1f2424e88a1040e 0x123624c80b18162))) (q (q (w 0xe1408a80e7024d 0x225c325855b0382 0xf1c031838b0726 0x12344458b830796) (w 0x20741d385bb0b6e 0x33844558cf7104e 0x1254436448d8162 0x2c6058848d1707)) (q (w 0x23bc2708d130f91 0xe9c10388351206 0x228405883bb10fa 0x302c40e448d893a) (w 0x2c402e8055104e 0x49a058c48d10da 0x8040f3805b00a6 0x8b42dc857f0aea))))) (q (q (q (q (w 0x2c424e88a10b76 0x1236413881d01ee 0x302e18c88e91429 0x18bc32a82dd1166) (w 0x207432680f7091a 0x1274450822d104e 0x302c4f582dc891b 0x1964459887d08a2)) (q (w 0x8b430f862f0caa 0x33de1c9889699c3 0x7d40ce847117da 0xa1c2c08d05149e) (w 0x7242ba82011006 0x12344368ce10afe 0x16ec2dc849d1142 0x209c40e80d10162))) (q (q (w 0x34146058d0a9a0b 0x2074103822d0b7a 0x127445085b9104e 0x79c02d8053024e) (w 0x33842bf85750402 0x8b42dc8827103a 0x2c424e88a10b76 0x1a2a058c48d10da)) (q (w 0x8062db85bd0c8a 0x11e2103c9bf05d9 0xb14238448d9496 0x209e28f86b2893b) (w 0x152a525c48105e5 0x49a682c23d0486 0x195c61d4d0b8232 0x25fa61dc5b90b7a)))) (q (q (q (w 0x2aea686c58703a2 0x1fb2689c2ad055e 0x1ae448e4d178726 0x28761d68a1c9a33) (w 0x291e1da810d148d 0x1c2268dc0e50e51 0x42c4694d1d8dea 0x348638787669a3f)) (q (w 0x181a691c6630d05 0x34962db85b90162 0x128443e8a0910d9 0x74450e4d278936) (w 0x349c2d188969a53 0x185c5b44d279a4a 0x13ac2954d2b9176 0x34be0d182c69a5b))) (q (q (w 0x70a02cc059077d 0xc641644d318076 0x34d61d383ca9a67 0xb1a69bc31911d1) (w 0x177c34e4d39855a 0xe4c5ad4d3b89de 0x34fe35f87569a7b 0x1532220c7430881)) (q (w 0x14f23a1c1a50736 0x1aea6a0c1d3076a 0xbc46a1c709039e 0x1a4e32186929a8b) (w 0x351e333831d0d05 0x156a100c4c70401 0x352644b89190c96 0x35226a5c38f078d)))))))) (q (q (q (q (q (q (q (w 0x1c1437e4d498716 0x8435d4d4d83ba 0x31140fa81f9021a 0x178c66a826b05e6) (w 0x16b439d870b0ec2 0x114462e4cd590a2 0x354624c887c9a9f 0x15fa6a9c0b11801)) (q (w 0x127c1de886d19c2 0xf8c11685b903ce 0x1545d84d558b76 0x21b46838ce1024e) (w 0x2ec62dd85b9093e 0xef42bf82030ae9 0x16e45d88ce11aaa 0x49c23d85bb07c6))) (q (q (w 0x80e684849f10da 0x43408283950d89 0x22841d68a330792 0x11446a783d50406) (w 0x49c24f806310da 0x342441a88510b5a 0x2e4c2e189308407 0x225c1bb83190d06)) (q (w 0x1864158826b14e6 0xbbc17987290552 0x80c0808113022e 0x1a7c20c84f51a12) (w 0x287c3e48d531182 0x198c05888510b5a 0x2ec66a889f1106a 0x3542670c4cd17e9)))) (q (q (q (w 0x33843d480dd11ce 0x20742db820110da 0x23a445742019762 0x75a6abc2011aab) (w 0x239c4ca8a2f09ea 0x11446a7861d1996 0x21442d6849f10da 0xc7419182ab0cc6)) (q (w 0x22bc6ab8bb1103a 0x222c6a888350402 0x6dc60582d883af 0x80c08981170e52) (w 0x230434f841909ea 0x20d450f8d530f92 0x27c4331822d1a12 0x20d2100cd151aa2))) (q (q (w 0x80440e820385f2 0x222c0eb8d271156 0x13dc66f848683af 0x114442885ad118a) (w 0x1f24085849f10da 0xcdc3d488351276 0x22cc44580b106ee 0x238c3e4420183ae)) (q (w 0x182a5d8c34706c6 0xbe45d8444b8896 0xdd45d8cd271156 0x2c4100881d106a) (w 0x21f2100c1d71166 0x75c45982011876 0x8d416341d79116 0x222e2c08d248403))))) (q (q (q (q (w 0x34dc55f41d783ae 0x27c40588c3b9182 0x75c45984eb1a13 0x3546308856a9a4b) (w 0x31126abc1a10009 0x4144304d5983a2 0x68c0cf80050e12 0x16b442782c7004e)) (q (w 0x22ac0eb84eb10a2 0xd441a582ab1a4e 0x22cc0588347130e 0x14aa6adcd25103a) (w 0x25bc20a8cd50876 0x23343518ac3155e 0x22cc27588351ab6 0x200c692881d03ae))) (q (q (w 0x22842cf860699ab 0x16e46a988cd1176 0x22cc27580b10b6e 0x207266accd503ae) (w 0x22ac41a82f91a12 0x75c45984eb1a4e 0x1dc6744cd599aa 0xbac634867a99d3)) (q (w 0x16ec11782290392 0x8342cf81e88cf7 0x19ec4504c69842e 0x30fc46f82ef03a2) (w 0x19ee0eb84ed0216 0x293c33d893b0f91 0x349c66a88350162 0x3426058893a8cf7)))) (q (q (q (w 0x1f24692c10b1779 0x200c0a1886d1a12 0x75c293881d0cf6 0x1aea33dc83519aa) (w 0x2bdc3424d09821a 0x24ec29286ae9aa7 0x2c41f383e30b72 0x11ec5d881d70a4e)) (q (w 0x19ee33d883519aa 0x15aa5d8c1d9148d 0x33b266ac26704de 0x214403386bb092a) (w 0x16e42de882699db 0x303400686da904f 0x125401983a29ab7 0x1f226aec3dd024e))) (q (q (w 0x195c359851f0312 0x34dc3d488b30a5e 0x16f41b68a15066e 0x75c058822d0b72) (w 0x1ea2359c67b10fa 0x1c124f2c7c913ca 0x22cc375834b06a2 0x16b40b48827031e)) (q (w 0x5c46a24827868e 0x209c3e48349069e 0x21442d680dd01ae 0x19ec43e8b830556) (w 0x2c2c676899a904f 0x22841a583510e12 0x209c32b86591166 0x349c45588030b5a)))))) (q (q (q (q (q (w 0x209e33d887d103a 0x75c413843f0a55 0x16dc2dc860a904f 0x209c29884350162) (w 0x67c1a386b303ae 0xaac42782c70342 0x22ac41a86b3103a 0x293c40183471a4e)) (q (w 0x26da413cd271006 0xdb450a8b7d1a92 0x8bc116814310da 0x22ac05885bb0b6e) (w 0xd1c0eb85271a4e 0x316c4f24ced904e 0x1e24050872901ba 0x1dc03c807310da))) (q (q (w 0xf8c1168127092a 0x8324f2c0d103ae 0xbc439481c900ee 0x2c4080811b022a) (w 0x213c163819d13ca 0x21f41a388350556 0x33b440e88270cf6 0x20741018d271156)) (q (w 0x80e69388ab19da 0xe4c413c597112d 0x15fc2bb83a70792 0x7240e888a10cb2) (w 0x19ec43e85bb0b72 0x185434289f093cb 0x34440934ced85da 0x18c32c857f0776)))) (q (q (q (w 0x7240e889e51142 0x80c2dd85b919da 0x21f46938a4f106a 0x21f424a886d0cf6) (w 0x170c3864ced8cf6 0x29cc3608683112e 0x72c0e789f1003a 0x1ca415482b10566)) (q (w 0xbbc46d82f31a22 0x33b4080811b022a 0x19ec43e88510b5a 0x349c52788350406) (w 0x291448c48db9006 0x8b40688125041a 0xf3248cc0b1045e 0x1ca421f87e719ee))) (q (q (w 0x1dc03c80730f12 0x1e22676c1d700c6 0x23c2978a7f031a 0x3c468889190f52) (w 0x8a4676812701ea 0x50c43680b107ba 0x1aa2436c1d70a4e 0x4641b48657091e)) (q (w 0x16f435988db10da 0x21f4117822d0b72 0x209c2bb448f8cf6 0x72445081a30cb2) (w 0xaac4bb8aaf058e 0x19ec43e85bb0b72 0x20d469388ab05fa 0x123c40e88030406))))) (q (q (q (q (w 0x303462d87888d67 0x1ae410686d700f2 0x124060819d004e 0x25dc17782c70392) (w 0x20d417c82ab109e 0x19ec0eb80b110a2 0x22ac247881d0406 0xdda101c6b31a4e)) (q (w 0x80e10183190162 0x13641928693115d 0xf9c1ee85bd0f52 0xc640eb85270b6e) (w 0x1a4e55f8976891f 0x1ace0d1853b12d5 0x22ca413cabf05dd 0x18ec3e4865709e6))) (q (q (w 0x16f423282b9159a 0x19ec43e81d70b76 0xe4c486486d8406 0x22be4f281f69143) (w 0x346a46dc6390925 0x154249490d81de 0x21b431786390e52 0xbc0e2864b05ba)) (q (w 0xcdc078812705b2 0x138433d887d0452 0x16f457f486d8406 0x138433d887d0b72) (w 0x302c1b645b98406 0x2c411685b91166 0x344449b87288b7b 0x1ae40c4891c926f)))) (q (q (q (w 0x11541ca8cd105de 0x16b423684710c36 0x24760eb867b10a2 0x3440938063115d) (w 0x70449b8041123a 0x225c3258bed033a 0xd1c23389f116fa 0x1ea441a8a4f0b7a)) (q (w 0x22ca2decd271156 0x21b42de8c0b19b2 0x138433d887d045a 0xdb2116c8030406) (w 0x33944f245bd8162 0x22ac17e834712ee 0xcfc6aa486d9a4e 0x16e42de88b30632))) (q (q (w 0x8b440e880310da 0x123c44b45b9906a 0x37448882c90346 0x20d415585b90f52) (w 0x119c116881d05fa 0x2e0c4018d271156 0x49a116c67b10fa 0x8b407885b999da)) (q (w 0x200e0e489768b7b 0xdb4106886d868e 0xb244888319033a 0x1cc41a82f90556) (w 0x22ac05880d1121a 0x8242ad48af9a4e 0x124c44b861f032a 0xf2c1e683a70726))))))) (q (q (q (q (q (q (w 0x1e24394843f08ca 0x18c03b807900e6 0x20744578d5d024e 0x21f42dd85b70b7a) (w 0x119c10184e10cf6 0x196a0cac22d03ae 0x334402b8a7f0302 0x2c442885ad1232)) (q (w 0x11c4116820309c2 0x344402081d701a2 0x8a41ee80f5011e 0xf9c11780e7028a) (w 0x2c611685b9032a 0xb24238848f19ed 0x349c45582f90556 0x2c440e80dd08ce))) (q (q (w 0x2e0c41a81950f52 0x336a058c67b10fa 0x46c08a872909c2 0x13cc1f383dd07c6) (w 0x4640eb82030f92 0x2c633d887d0162 0x2c20a2c0df0d75 0xbe44e240b19116)) (q (w 0x120c0258cce832b 0x75e3dc8451118a 0x311a101c413090d 0x74c1da81f90086) (w 0x8b61cc846a8453 0x120c117c4151715 0x1994342439989f6 0x7ec12f81de87bb)))) (q (q (q (w 0x1340fb43e383ee 0x123e38f835887cf 0x77a2d6c363177d 0x31d40d781f90432) (w 0xce41bb41df87c6 0x16e6337861c8b6f 0x1b0437e86f903bd 0x31d40fc45bb8d72)) (q (w 0x88c38c45bd83ee 0x19ee11b866f8656 0x1c665a8833b1525 0x13ec3318d4f07a9) (w 0x1144535472989ea 0x1bc438181de8f13 0x32c23d4c38107d2 0x1f323e4c3950752))) (q (q (w 0x20762db88b91276 0x20d60fd828706ed 0x872428c3c303ed 0x2cea10ec4670cba) (w 0x9c0fd487d803e 0x16cc30e488b803e 0xbec41648978b6a 0xe341ea48ab848e)) (q (w 0xa261448708915f 0x22ce47380d114d1 0x7b41f1c3ad07c5 0x151c4c08a9a921b) (w 0x24340fb85bd0a86 0x11ac080812700c6 0x231422884830096 0xc6447489d6921b))))) (q (q (q (q (w 0x18c0fd819d05b2 0x5a44868101024e 0x1ae437e82bd021e 0x120c02586c10df2) (w 0x24363dc88c508a2 0x16f43e482eb129d 0x1b0437c8393071a 0x231422884830096)) (q (w 0x16bc4c088ac9233 0x49c0318918923b 0x114423588c50202 0xa4459890d123a) (w 0x114446280c108d6 0xaf447380d10f72 0x19ac1a6490d9156 0x247633483d4869b))) (q (q (w 0x24de35186a1082a 0x66211dc23b03f5 0xe4c1c687c9199a 0x16ea4a7c0d708a2) (w 0x11ac2ddc0290726 0x1ee40938063075a 0x1144241804b0202 0x25ae46280c101a2)) (q (w 0x114424183c31231 0x30440d87b90052 0x2434473896b118a 0x20ba48cc45108d6) (w 0xcfc3cc49e59256 0x11aa4f2c9e513e3 0x12c59682c1129e 0x293e46284510906)))) (q (q (q (w 0x1bf41f1c3c307c5 0x12c06b80df0d72 0x11ac46284510906 0x1ee44738451149e) (w 0x225c3dc894e949f 0x290253fc4510556 0x67c2ae4a418696 0x29fc2354aff8556)) (q (w 0x120c02588e7149e 0x246648c88c508a2 0x11aa527c1a315fd 0x8dc53fc1fb0786) (w 0xbf440a4aff8656 0x24364868919048e 0x246633582ff0d41 0x197448685270949))) (q (q (w 0x3122486c47b08ce 0x2cee2cb85e70a7e 0xeb45a8c73705e9 0x1cdc2dc4b838752) (w 0xa222dcc3a91706 0x13343d142898516 0xc7469c428b910a 0xeb41e185ba977f)) (q (w 0x99c134817c8b77 0x9840c9817c84d3 0x2a20bec28904c6 0x7e4134819302de) (w 0x12b4336870902fa 0x67c16080810c3a 0x33341c683e30f92 0x37422883c30782)))))) (q (q (q (q (q (w 0x1aec37686cb021e 0x12c06f86b90dfa 0xbf423587b90182 0x231422884831066) (w 0x11aa040c8e71412 0x25ac473416f8052 0x91c41640818102 0x1d12040c08102fb)) (q (w 0x72c0fa4193860a 0x37c0d0891084c7 0x25dc13081f884d3 0xf5433680050396) (w 0x67c23583c3071a 0x12b61d482ab08a2 0x12b4163830515fd 0xc1606e82ab08a2))) (q (q (w 0xc1433288af08d5 0xaac44b8ccd0c3a 0x26541d4871708a2 0x9a435d86c508a2) (w 0xbec082810d11ce 0x12b61f88688860b 0x206a182c7b90609 0x199466f46cb903a)) (q (w 0x25ae184861c903b 0x18740c8830b02a5 0xf042de80a905d2 0x864048846b0786) (w 0x29fc0d7823d047e 0x1aec37686e10d9e 0x2463dc86c10df2 0x8dc11c819102a5)))) (q (q (q (w 0xc2c33687090512 0x16f40e582e90c3a 0x11ac1e1838d0f92 0xbd404882870d96) (w 0x75c08583a9075a 0x1144241830511ce 0x1aec37686e1121a 0x1ee408286c10df2)) (q (w 0x20417d88c5021a 0xf74332814e8123 0x24457c8cdf08a2 0x120c18288e703ae) (w 0x20446287b908a2 0x24630a86808103 0x239c0b78a090101 0xaac419408188a2))) (q (q (w 0x11ac42984828153 0x31fa040c08108a2 0x53e40c87b506c6 0x1e9a0b7ca1505b1) (w 0x1f220c8c889099a 0x313a0ebc38d075e 0x75c1ea84870212 0x13dc06b8451071a)) (q (w 0x11c1f3423989fa 0x313c0848487047f 0x114427e84f707aa 0x12402181f68213) (w 0x245a11fc23f090e 0x20ec32185c913e2 0x239c41c80dd105e 0x317c58c87a485d3))))) (q (q (q (w 0x6742ad85390a7e 0x75c6278487047e 0x64432185c907aa 0x1ee422889e50516) (w 0xe341c580d701ba 0x11b441c845108d6 0xba427584f509f6 0xbf40408a0908a2)) (q (w 0x156c01b82508323 0xa2e03181f884a3 0xba60cf8321059d 0x121a182c2af0d89) (w 0x9bc2f2430b820a 0xbd40e88aaf0ade 0xf4c255861d199a 0xbd63b384510556))) (q (q (w 0xfa430e83090e89 0xc2615589770ade 0xfa416381930c39 0xf2c18481d103de) (w 0x1414209840f0832 0x313c17a874d0556 0x225c11c80d70d82 0x15ba0c9c4510556)) (q (w 0xc260e88aaf0d36 0x64c27a84fb115d 0x313c22882ab112e 0x1a6451041938f72) (w 0xf0617882ef03a2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,9683563503006389360226722564636575695824484450308),(5,1441853),(6,1805979735667294212),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(22,62871669684270893469147278),(23,103366240837765),(44,126457663250575),(64,4464580491881843695657),(72,8389492787),(84,7181082675),(88,235),(116,6678478045741919027240),(118,959366236768223379),(124,52232909922324),(132,9683608115389311934106552096001393974131866984469),(135,19949268407121976427069444),(142,7932901679850289528979),(143,74357461301979076927676551),(144,7896021713497137275014),(161,123159597981865),(162,119989023840511190087385094),(167,9408978987260488089630),(183,815247201072742524),(190,52780383780905),(200,307045703586132277939554132009),(201,760195619444121268073757852546795789671384643444032978948),(202,544965795038674966),(203,9261364524271848161428),(204,572011034853392434),(205,1556541),(213,10773132750418941878276),(214,10773348923201055662084),(215,10773348927599370608644),(235,262470492369558261266127536146),(237,727940178971584252433408524294),(238,10847144907794660253702),(239,3278607011270598256519489436786753319976615940),(249,1044928033423761544),(255,855787294636171401),(256,2213861519564692922413),(257,427889798859579414),(259,4685896367175817945126),(264,574473697957081921931403395206),(270,123153423196245),(272,136354474942549),(273,1806001728584532012),(276,257522661221330479463602135047),(278,55531042127949),(279,572025878461669447),(284,2150170652891814121086016372858901),(285,32947065759492297493610504),(287,31435281412775142526058503),(291,15099961385),(296,604186074244249544311061151885),(305,31434137593040984951037988),(308,4464494902046164852741),(310,252231819058339855),(322,128655008456849),(324,14610298719827592028177),(325,5054876281347210813478),(328,127005338443912),(331,936844940431990924),(334,128655344148625),(346,14757656497436332810258),(353,139102985756733),(360,6936768475076586381399),(361,1144050653183541308),(364,103366241058964),(369,124807187701924),(370,11274756136),(372,2066274051777483743252),(378,2501335042894294408307564214106992652953868221326379261973),(386,15089733919010300411908),(388,2576123542325278554671949927587881),(389,391858252256043027),(407,128655545450653),(409,1139539361270243502),(416,1148557008905429173),(417,139102516584605),(418,1135011022027219100),(422,69825297080351),(444,80273342496835),(448,213861857525859),(449,108311694327940),(450,109411205955716),(451,116008275722372),(452,124804368744580),(460,572025877991931983),(462,11953940565911115702276),(465,116561924366468),(466,69824827285535),(475,12027736550504854511622),(478,117661570228358),(479,126457663250566),(480,67793203898667096151048163705359769622),(490,15053020595190753755202),(492,112709740839044),(494,8389353532),(495,113809252466820),(497,48851238431117465917796240920351637510),(498,120406322233476),(500,224307217989731),(523,38387453479846891496267846),(525,12752224425),(526,139104932896988),(531,17114800359),(537,1040449725315408017),(544,262472305868950137102397882384),(549,1071986468787191953),(558,14757823148216879308818),(559,125906632220841),(571,604181540181999570305777287332),(581,463926292795285545),(582,4949452701291341344343972727504932),(583,14462814841979846115358),(587,9187550532977523703905),(590,382843355815911461),(596,579423041885830131666939723924),(598,68724644683836),(604,9408852908469007302810),(621,1135030266232471708),(623,1098995419684708530),(643,2555846082063747991168796903096350),(670,544992186539229222),(672,1008893737839919200),(683,1062977070777794724),(686,11601851321933478112127283614826985679610540244996),(696,486445941139071012),(697,32644834507256671550906388),(700,1071984270166769830),(702,17114800357),(726,1148557008704356511),(731,16980025520),(732,1405115745175721451360632801553379569284104242),(733,9500730840774808101661964586424974269088373293062),(734,5922721126019670882801484392628228),(738,1639370194458083372),(739,1639378441399271468),(746,626471412913719610253556088964),(749,1135037413527748780),(753,1648378493358686254),(754,1648386740299874350),(763,1144045712428351662),(813,711654512695975969),(823,37480611392548597035008028),(829,37480611392548597236351004),(840,139104060407996),(841,6936768436039225614374),(842,134152566751389),(855,140203706269886),(856,1035914782559625239),(857,2150192940648814773646997491884070),(858,1751936540138848260),(859,1121531005711491109),(860,1769950938648330244),(861,1787965337157812228),(862,9187541525778134745284),(863,1751958533056086060),(864,1823994134176776196),(865,3318039),(866,1842008532686258180),(867,7748447747163028619411),(870,3350797),(873,3252501),(876,3252503),(878,1139544861982556339),(879,3350807),(882,3318043),(883,3350811),(887,3318049),(889,3219749),(890,3252517),(891,3285285),(893,3350821),(895,3252519),(897,3350823),(898,1769972931565568044),(899,14352044320389790793794),(900,1783483730447679532),(901,14499618272979467206722),(902,1819512527466643500),(903,1842030525603495980),(905,14794766178158820032578),(906,14314948152665208881180),(908,9408947485158747136157),(910,16980222109),(915,3350847),(916,1010197460063806521014512951362),(918,3252549),(920,2150187984959095415146879673450502),(921,3318087),(923,14942340130748496445506),(924,14647120165776485146642),(925,14610298737421724516418),(926,218259904036963),(927,544996034964398118),(928,139100369068205),(929,3837377684775725506565),(931,3187055),(933,9408979023553231306941),(935,80273342496875),(936,756685010740740136),(937,1026900988382969956),(938,954843394345042004),(943,1134987379439861884),(945,1783494729120989230),(946,1143994578694602878),(948,963850593599782998),(949,80273342496822),(950,1035908187637710950),(951,1008886589873487968),(952,810728206269186100),(958,657604719426961424),(964,55531176370196),(969,140200350310545),(973,3984965149812410720297),(980,141574414324542747898042865095279531573252),(984,1148555360644874430),(988,67),(989,711649014467035166),(1000,139103590383803),(1001,1031427681311695017),(1002,544994935452770340),(1003,1148557009576632508),(1004,31435797858561011640344612),(1005,77078356169943726322843768),(1006,127004935766152),(1007,9076798001593970114583),(1008,9335165015761937146024),(1009,571993285661066193087746924678),(1010,9335178529859219923118),(1011,125906229469331),(1012,495452590638030889),(1013,4464566959640202780692),(1014,3837386693623106936873),(1018,31435797858561011640344617),(1025,752135226389880885),(1031,17613609731753707957505723450309787652),(1038,309522188201399822099918897181),(1042,1053945679045681300),(1043,6936768436039225589782),(1050,6936444176865115275272),(1055,1117012568181407864),(1057,4464503913093844607007),(1059,4686017978109585170463),(1061,270246767659229204),(1063,544968543952085012),(1064,31434691058417988664606756),(1066,1035926876180766772),(1068,1116972980930379896),(1070,1148547662855143593),(1072,14647138180723541983236),(1078,860279341807231029),(1086,3837174991453258162181),(1093,3837174995301750185989),(1099,7181320242),(1104,468429892288667684),(1109,66526896398377),(1111,123314344715806503187554370),(1113,139100368330837),(1117,56631157776466),(1118,463924093772251215),(1119,846776247090651269),(1120,69827377741886),(1121,572025878461472799),(1122,51682885672982),(1123,779213455781740692),(1124,68726725189700),(1125,140203437580460),(1126,69825297276990),(1127,108313439240333),(1128,31435871654542306642804758),(1129,56631157776406),(1130,572025878662799391),(1131,131401304367238),(1132,140203706269907),(1133,9076798001593164652694),(1134,4685896367175817945110),(1135,51682885394454),(1136,544969643463712790),(1137,3210012722792375951391),(1138,1148557009039925461),(1139,5839167508),(1140,8523849788),(1141,83021986971678),(1142,1139548161054572701),(1143,391859901523484703),(1144,572004987136565279),(1145,135802303979668),(1146,1067452076055625780),(1147,1067469668241670228),(1148,134702322122872),(1149,10810269458237556883522),(1150,128655679651999),(1151,495453140528439366),(1152,1148557009576755388),(1153,51682885673030),(1154,12950091770787864870978),(1155,92365419872296),(1156,140204712886453),(1157,9408893446913168605343),(1159,1139538264443338948),(1160,544965795038658580),(1161,572017632124526614),(1162,846776247359185044),(1163,1148557009576886460),(1164,69825297096763),(1165,81919253839900),(1166,123315119627687931564097602),(1167,128655344148649),(1168,954868135906754644),(1169,1540265),(1170,136905774579798),(1171,140204578291884),(1172,1116974629257904180),(1173,139103590645948),(1174,139104663568468),(1175,1143996227424780340),(1176,262470492037476332793191841836),(1177,140204713042109),(1178,139104663568436),(1179,1010197459362776192571587182654),(1180,1098995419684708499),(1181,17114202271),(1182,1148541610709139598),(1183,122407650373614628820762655),(1184,9003074085041173471396),(1185,1053947328648847525),(1186,139101979771037),(1187,127554691563656),(1188,126455112474729),(1189,47834460618772),(1190,4464575992129231691817),(1191,172881056431560996360063363657586268348422),(1192,46733808001044),(1193,1044934630963486856),(1194,1556649),(1195,572008835561537558),(1196,118207634505758),(1197,1071984266475577509),(1198,127554691580040),(1199,16979984541),(1200,12617900199),(1201,373831758179115028),(1202,274854729019115366590001463342),(1203,1148557009711120606),(1204,262468981064678267941168398340),(1205,441397847687389234),(1206,270246767659229220),(1207,572010484829143110),(1208,1139531116677685405),(1209,17114677429),(1210,1098977826827305021),(1211,279253966913970214),(1212,32040334703961209678766121),(1213,486445941139349572),(1214,138001528119390),(1215,31435797804513967284232230),(1216,8523849836),(1217,46734747541533),(1218,454917444138868777),(1219,12752126013),(1220,8781695134059420057773),(1221,130857454665901),(1222,3800484173536549052457),(1223,16712122597),(1224,64683361092535831728144439),(1225,128654672912541),(1226,6778691666),(1227,136905708339381),(1228,15905824890),(1229,36573843430010865532084232),(1230,382836758209134612),(1231,76171108339870595208839340),(1232,8191210155471250104470),(1233,12684599418),(1234,1026919676791791668),(1235,1071984268623085677),(1236,125350030385206),(1237,68727664648261),(1238,8634116660276118233255),(1239,33249297426074484129325094),(1240,68726725189652),(1241,128655545508014),(1242,8389287996),(1243,68725181546556),(1244,3136252768095167610900),(1245,1098977826827509908),(1246,9335097462319832473764),(1247,69825297104947),(1248,1148557009711120574),(1249,21104030036374498170841165133007650847),(1250,252231819259592726),(1251,3210048751589394792470),(1252,8560320698775009263749),(1253,8117414156583860076691),(1254,8389099571),(1255,562982942528675860),(1256,999903581552361495),(1257,9371909852130196578344),(1258,63475173286816934754680979),(1259,1134993975838171159),(1260,1071984268556165296),(1261,936835043887792261),(1262,47834460495901),(1263,9933226007),(1264,114360551874702),(1265,8117553784115361456276),(1267,3136216739298148761629),(1268,4612068855185597153309),(1269,9999917138),(1270,53332622434333),(1271,10067542025),(1272,139100904931356),(1273,8191070527389523140750),(1274,67626274054214),(1275,7822131103828367826967),(1276,53332622417937),(1277,139654687866976),(1278,130857454641328),(1279,5839167556),(1280,4058752127208035762198),(1281,128655612616849),(1282,1148557008905740469),(1283,1144039658134085701),(1284,6778708053),(1285,16712106215),(1286,215421516141055859897210675204),(1287,468429892288282644),(1288,1148546560659202196),(1289,9372062948129113825311),(1290,103915996954748),(1291,1148555359906750654),(1292,9003038032051945513128),(1293,314470321470415540720478142508),(1294,468430992404308006),(1295,572025877991710751),(1297,140203437908145),(1298,463926292661051433),(1299,36874525164759746403885085),(1300,46734747770951),(1301,76471494881629913486237764),(1302,15705014431),(1303,38388007008273741109698615),(1304,8412525993378942713876),(1305,56630687973398),(1306,122106119944511073196294188),(1307,1144013269854789673),(1308,423386199433338911),(1309,9076870067985174544455),(1310,9372081014208897974367),(1311,12752117927),(1312,69825297080375),(1313,128655478218897),(1314,6778691604),(1315,3837386685925653004295),(1316,75564874335441879278280861),(1317,28715198269105930523566118),(1318,8117414171977157157012),(1319,1416241610797576531044503415009550893200752644),(1320,1482925),(1321,140204511650014),(1322,139105000005820),(1323,495453140528324646),(1324,124806717800596),(1325,1148555360443285679),(1326,572013783363608598),(1327,83020040822866),(1328,1144052860461187132),(1329,1067447680156934276),(1330,8191210148874180280465),(1331,15839396015),(1332,16980025492),(1333,55531042127892),(1334,1040457422433992870),(1335,468418346275381265),(1336,1540159),(1337,1031423832416747653),(1338,130855843790957),(1339,3726494533608875917317),(1340,117658348609669),(1341,56631627538470),(1342,1148553160883519665),(1344,128654673019039),(1345,1148555909729329329),(1346,139103925936302),(1347,123707138424884),(1348,9076870068535266418886),(1349,9150539889657476718621),(1350,136351521906729),(1351,136343267483689),(1352,69827377872958),(1353,1148553159809417388),(1354,9261364533069014925476),(1355,9335115476717939490980),(1356,77078097852481245260644511),(1357,1135032458745126981),(1358,1144039658134380649),(1359,1026907584580100126),(1360,125352446599222),(1361,1026937271394050132),(1362,1026919679208005684),(1363,1135032458745421929),(1364,17114202287),(1365,9003002017000365129797),(1366,860283745827127432),(1367,3800308533151081603113),(1368,1139539363887489192),(1369,563009334029361188),(1370,6936790980428728803396),(1371,9076766473646993752159),(1372,3136252770294392332308),(1373,2150190453584585897409895756611588),(1374,1148557009710989502),(1375,12617908287),(1376,7822131125818600448055),(1377,69825498669118),(1378,10404368998033204142103),(1379,3800281511003225923606),(1380,53332421115935),(1381,490949539357368390),(1382,968373436358566035),(1383,279253966913716243),(1384,81919321194564),(1385,69825498669088),(1386,1148557007630352543),(1387,1148557008100319422),(1388,105011816611870),(1389,373832857690759190),(1390,3837386691973973729321),(1391,572017632325591071),(1392,139104933036201),(1393,9408852905719624155286),(1394,9150589481488032718968),(1395,571987942693019695),(1396,463904850171043881),(1397,2066283061725517496327),(1398,1144034165945630846),(1399,140200350449823),(1400,139101979844796),(1401,16912310332),(1402,4612172435777533607964),(1403,38085074311364760144543774),(1404,1024107),(1405,8389099579),(1406,8389091357),(1408,69827176046639),(1409,1121499673456427156),(1410,121510263562405),(1411,968373434143703094),(1412,37480722203628425615786028),(1413,3910970979345934680080),(1414,3984965149810598518789),(1415,58830852235300),(1416,2066283061726054572070),(1417,76473745668179870453874900),(1418,8389009453),(1419,563007134804648013),(1420,468430992672219143),(1421,1148556459484610662),(1422,486445941273698340),(1423,468430992672809039),(1424,103915996545052),(1425,3837377684772437008389),(1426,9298163434072474353694),(1427,860218318844739622),(1428,1148545463832150192),(1429,486445941273698372),(1430,8523702366),(1431,140203236507838),(1432,134702322122836),(1433,1004420922859765790),(1434,572024229395554336),(1435,468427692862652424),(1436,274752016621166630),(1437,140203236565190),(1438,1026940575633997924),(1439,572025878662856735),(1440,105011884277854),(1441,468429892288651341),(1442,11878711312),(1443,1783486482179801134),(1444,139649856028688),(1445,58830852235332),(1446,69826370846779),(1447,68725181653069),(1448,262474119626695511910847709250),(1449,269902968788186869195566759980),(1450,269902968788186869195566759997),(1451,33551602663459632861003820),(1452,981902380337037398),(1453,6107603012),(1454,1148553160614985900),(1455,468429891281420293),(1456,31435871591491361164263432),(1457,12752224401),(1458,31435871591491361701224486),(1459,9372080983420290474079),(1460,495453140528414807),(1461,1148554809681100897),(1462,9408947485157740609695),(1463,122408425186410819356295234),(1464,119688342092277903713206338),(1465,8228216247351033626654),(1466,15704998065),(1467,4949492321115697447288962570092712),(1468,9076798001593969721415),(1469,103912238129220),(1470,815220260151795797),(1471,954862632442249232),(1472,86321730297989),(1473,262473515126851682402793218114),(1474,8389492827),(1475,8080520668436440973452),(1476,74357498236005667501834374),(1477,69827377872990),(1478,140204712829133),(1479,15089670863666976956420),(1480,16845873277),(1481,563007134804754509),(1482,68726255427661),(1483,3800281511003225767943),(1484,468430992672694351),(1485,1765480330611507246),(1486,9408902454111483855017),(1487,436893149621911583),(1488,15906349181),(1489,5172623582532897679568863211520038),(1490,1747456585514975276),(1491,67102983763327300746215558),(1492,140204712960220),(1493,139105000005852),(1494,468429892288561160),(1495,123706333118504),(1496,468430991934283783),(1497,69827377405981),(1498,9408979023553902756030),(1499,7010550965365929853073),(1500,436896998113927190),(1501,495453140528439383),(1502,436896998315253782),(1503,562982392772861988),(1504,6644473876),(1505,140204712829085),(1506,53332153073695),(1507,9003056068993060610221),(1508,959370086871089300),(1509,104465416822906),(1510,1121527164602982497),(1511,6198817630840156389405),(1512,136905574121703),(1513,136905574113509),(1514,15906357421),(1515,468429893161099300),(1516,1053946779027325073),(1517,1139540463198052540),(1518,1144032512986611838),(1519,140201625632927),(1520,118479379334138030998536222),(1521,140202632265903),(1522,1148539962515513494),(1523,53332152672285),(1524,544991084745760809),(1525,1031427680908943508),(1527,1031423831812767891),(1528,468427692124020744),(1529,1139548161054703789),(1530,139104060407965),(1531,16979927197),(1532,17114144927),(1533,140204712960173),(1534,92918800089233),(1535,549493036112338997),(1536,1441855),(1537,1148557009174192318),(1538,123709957972125),(1539,1053945678710276255),(1540,4612230984222426505236),(1542,688320656035441644330211852306),(1543,16980287669),(1544,129757943038121),(1545,16980025513),(1546,118209647952019),(1547,127555094257828),(1548,1071986467646464175),(1549,9003056070092773687460),(1550,12617851025),(1551,140201759989950),(1552,7674768869354344947848),(1553,923334691171475592),(1554,2597141),(1555,1062977070777794597),(1556,1062977069301235887),(1557,2555846082366163931527589801771038),(1558,114358941221000),(1559,680074333749919782),(1560,73753182900152593737392292),(1561,10067443733),(1562,139104933036264),(1563,139104933036263),(1564,9408839397120100843670),(1565,96765547094110),(1566,544996034964373574),(1567,3468379729814993813526),(1568,981901280825409620),(1569,954849442665644116),(1570,391843957598109715),(1571,47834460635158),(1572,9408911461862038323398),(1573,2576128490155799620174094440783916),(1574,887308094182588581),(1575,15089819494550180372486),(1576,549711270947250233615007760526),(1577,3468379733113595944982),(1578,69826371084375),(1579,68727664451613),(1580,68727664451629),(1581,53332622434321),(1582,563017029335531597),(1583,139104060465309),(1584,14295171158),(1585,562980743304069165),(1586,3210102794784923336711),(1587,1765472083670319150),(1588,6494037633200664150150),(1589,468430992672743462),(1590,19949194611137382822494212),(1591,468422195707240456),(1592,140200484135007),(1593,69825498177565),(1594,10773348927599706152964),(1595,1098994319703179412),(1596,53331682893841),(1597,56631157776469),(1598,572013784035156053),(1599,140204712976574),(1600,6509797393),(1601,136905708437673),(1602,130306356584580),(1603,9261373532570748764310),(1604,631423777755100336306609701014),(1605,140204444647656),(1606,2576128491667288936085707345477676),(1607,544991085618315332),(1608,572025879535558743),(1609,147019596890410258641206522568857549652012),(1610,16710811732),(1611,1116979029250982008),(1612,463924093771833366),(1613,252559716987521837668862312452),(1614,262463237744553761983627837444),(1615,1144031963700273247),(1616,8412679160296561352741),(1617,1134986279256858705),(1618,2150158272886700134584118252052486),(1619,247607956756593339174915981316),(1620,1121530463204130870),(1621,572017632325853246),(1622,136905774579814),(1623,1008926177124515936),(1624,262470492037476332790507159556),(1625,468427693399597124),(1626,128654673035421),(1627,33249297426071185527193622),(1628,4685936896273862271023),(1629,626471413061271037147977580700),(1630,3726494533608876089364),(1631,1044931881915957381),(1632,9408979019155319259326),(1633,589330189420618157237992784041),(1634,16616688734915021052845882554951286790),(1635,9371756706100882636820),(1636,51682885648463),(1637,69824827506767),(1638,247617931981227830882779701269),(1639,19949194611138482535448580),(1641,119687567288493311217205314),(1642,468430992672546863),(1643,4612068857384821760029),(1646,2150158272886700103058918511525892),(1648,139104060448925),(1649,46733808017437),(1651,423386199232012307),(1652,92919269867653),(1653,604186074354943536044875022504),(1655,609138438938087850119192182918),(1656,609138438938087858917432672390),(1657,9076870067985174806567),(1658,9076870068535266394151),(1660,76774685463631068784238654),(1661,572025878663061566),(1662,9076870067985376362662),(1663,549493036447842323),(1664,122604070346814),(1665,117661570228361),(1666,468429893160902701),(1667,9999933525),(1668,119989097627488584571437060),(1669,118208171507848),(1670,31133566349611409837785129),(1671,4686035998007800537143),(1673,2150190453584401461496005454520324),(1674,15100870713),(1675,3837386693624247787561),(1676,25994340227052891329839108),(1678,1319612968828518444),(1679,463922444504588319),(1680,1652879341253935148),(1681,69827377856572),(1682,436896998315450399),(1684,3837386689776091324457),(1685,495453140528382039),(1686,69825498636368),(1687,3726512549656854413353),(1688,810742502202318997),(1689,851211119455780884),(1690,109408386940936),(1691,12684615805),(1693,572024229798355023),(1694,6778740821),(1695,1643872141999194156),(1696,4464575992130506661895),(1697,17613609726801645310645872814238875652),(1699,68726724976693),(1701,468429891953074246),(1702,262474118076930293647676858374),(1703,563017029469773901),(1704,554003234286264358),(1705,311998673333261756619624382494),(1707,79327752216628341638977311250409670047868787263578130),(1708,3800421123141765767187),(1709,14290539747243178506192709895837499396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204473819308d5 0x11441558c6504d2 0x285a0c9c19105fa 0xe3423543e78bce) (w 0x1aec0c98cd30cdb 0x2043dc88e701ae 0xaac632889704d2 0x6460c882fd08a2)) (q (w 0x1a3c3d284cd110d 0x19c4356861f0caa 0x64650481908327 0x121c365c0430795) (w 0x121a367c413081e 0xfc4084810f07c6 0xafc30a86870b5e 0xb0411f86b90dfa))) (q (q (w 0x1ee406b80df08a2 0x239c22882fd08d6 0x3334255861c8213 0x8e4087848703ae) (w 0x225c06b80df0f72 0x179c67e42c188a2 0xb021f1c6550a7e 0x2f82160c8e70212)) (q (w 0x1a22376c70b0472 0x1b3c37647458b8a 0x12b422888970f72 0x8fc16288e907ba) (w 0x239c22881090582 0x1bb604082fd0322 0x138c34483f116a5 0x67c16286ed09d2)))) (q (q (q (w 0x239c3dc82c1047e 0x2040c88109112e 0x1144235845105fa 0x15ba084c451132a) (w 0x1b0417a42c183a2 0x313c394826901ae 0xaac44b8c6511ce 0x1c3217ac2fd08a2)) (q (w 0xb1418e828904c6 0x14cc6318689031e 0xf5428283ed07e2 0x1d3415582fd0f72) (w 0xb1c0cf874484c7 0xa261e782ab05fa 0x72c4bb826103e9 0xa2416283230e1a))) (q (q (w 0xb041f4861d0cce 0xbd413184130832 0x1ca4374846b0472 0x1ad436086bb0eba) (w 0x1ee447380d7189e 0x9a40c889830102 0x11441558c65112e 0x25da131c10905fa)) (q (w 0x1c340e5897f04c2 0x35c18e83230d82 0x98c0d18911058e 0xaac134889718ca) (w 0x114417e81910212 0xf0c0ef41098f72 0x121a0c8c4871466 0xebc03385bd0092))))) (q (q (q (q (w 0x436787370df2 0x13dc27e8cb103bf 0x1be4380819084c7 0x24fc0ef81918182) (w 0xa2627b802904c6 0x114408785bb090d 0x202a17ac0290f72 0x13f6068883914d2)) (q (w 0x77c39b819105e9 0x1ee42288029071a 0x16ee31885528323 0x13f6473810909f9) (w 0x154a376c6990c39 0x41456747018b2e 0x1bb615986ed0e8b 0x1b14015802303ed))) (q (q (w 0xf8c40c474d988a 0x75a3e4c8171046 0xcfc429c79701aa 0x214a486c81b0d1e) (w 0x11ac40d890d099a 0x205c41186430ce2 0x214e3dc8451102a 0x3143a283490b71)) (q (w 0x121c27b84ff04c6 0xdc2131c0290216 0xce4486c0b11422 0x121c5348852927f) (w 0x13fc27b84510216 0x98a429c8e701a2 0x22b422882fb071a 0x1ee4228885308d6)))) (q (q (q (w 0x11c2de426391ce 0x1ae408681cf090e 0x2c9c35748538de6 0xb042b685dd0c32) (w 0x29a43e449e583a2 0x1ad437885bd0392 0x28863dc83af0786 0x64c32a83391031)) (q (w 0x29a44114193957a 0x1d141a3819294ff 0xa42708a2101aa 0x120451980d114fe) (w 0x24fc0a7419388a2 0x29fc270819313ca 0x14fc380414f81a2 0x206447a86430327))) (q (q (w 0x2c44654701902e 0x8c605882309197 0x264a47ec0b111f9 0x2c44cf493f8162) (w 0x267e05889b29327 0x2812197c0b1065d 0x2c451649b38162 0x242e058890a940b)) (q (w 0x290a4a1c0b11285 0x2c45404a218162 0x290e0588a84945b 0x2a62199c0b10665) (w 0x2c45014a818162 0x4e05880129407 0xa72542c0b11561 0x2c400b429d8162)))))) (q (q (q (q (q (w 0x660588018802f 0x1f9253ec0b114f9 0x2c45ae47e58162 0x28460588a109533) (w 0xa12558c0b11769 0x2c45ba42858162 0x25ce0588972959f 0x288a1a0c0b10681)) (q (w 0x2c45ec4a238162 0x2096058882495ff 0x12a248fc0b1123d 0x2c460344a98162) (w 0x2d760588cb4964f 0x26b25bac0b11985 0x2c43a549ad8162 0x34453487008163))) (q (q (w 0x53c235474b8716 0x239c13182fb08a2 0x204084867d09fa 0x2ed6158861c829f) (w 0x424473874b13fd 0x206c457474b8cfa 0x4243dc874d1166 0x2040a784fb09ea)) (q (w 0xbec3a581d1148e 0x1144235867d09fa 0x138c2748cdc829f 0x1ee40148081029e) (w 0x4340eb84868e97 0x13f43dc84510e96 0x2040a784e30cfa 0x22544d988b08e97)))) (q (q (q (w 0x2040a784eb0e96 0x208c2d688188e97 0x25ac2dc45ad8f6a 0x121c44b838d1706) (w 0x1d2c08280c50e8a 0x1ee408484510b5a 0x19f427e82fb09c2 0x53c27184eb09da)) (q (w 0x9bc17645ad8102 0xb042b685e50c32 0x13a445745b983a2 0x1d34040814f09c6) (w 0xbec0e887b9148e 0xb020a7c67d09fa 0x16b40a785b1075a 0x1144235867d09fa))) (q (q (w 0x22e20a7c45108da 0x179641085ad92e6 0x6ba3a5caf91159 0x149c10e474d8482) (w 0x187418082b4915f 0x1d3437886f70702 0x6442558b8507ba 0x1c01484fd15f2)) (q (w 0x20408486cf047e 0xf0c3d442b588a2 0x30406284870c3a 0xa4084845105ea) (w 0x42404081910956 0x3040874381856a 0xe04101874d8f72 0xa44198081056a))))) (q (q (q (q (w 0x10c2de420388a2 0xa261c68288856b 0x1ee422888330406 0x424457817d0102) (w 0x80e4b9883a82fb 0x5f6228817d08d5 0xe0608683af090d 0x90c2e247a988a2)) (q (w 0x204255868107ba 0x1ea4362875d07aa 0x27bc637496b8f72 0x25ac20984870202) (w 0x344040845101aa 0x1a124b5c02902fa 0xfa4393835905fe 0x12ae61584ab0c3a))) (q (q (w 0x23a44c082431895 0x1d140e584ab09ea 0x1ea463680c5188a 0x25ac50684870826) (w 0x1ee4084808108a2 0xa40be82fb115e 0x17d450a44ab95f2 0x1c9e1b186af06e2)) (q (w 0x1cec362873d0dd9 0x13d427d81df07aa 0x22943e687271172 0x114425588ad1042) (w 0x20427087b90212 0xa40be82fb029e 0x12ae089875e83bf 0x267a0efc38d03bd)))) (q (q (q (w 0x9de486837504ee 0xcdc1b846ed8d5e 0x25d2393c6ed0f5e 0x225434382a90c96) (w 0x16bc2da881b112e 0x1d141a387268d0f 0x13843dc81d701aa 0x98c34384f709fe)) (q (w 0x42c24380d10102 0x11440be82fb03be 0x1f22393c109115e 0x75c3938c450392) (w 0x13dc13184870d0e 0x11440ef810b09fe 0x3443dc81090102 0x5f60be82fb115e))) (q (q (w 0x11aa0efc6671769 0x17120bec45102fa 0x18443408685064e 0x1b1451987571632) (w 0x1a22131c3d50e0e 0xfb41f8853302a2 0x13a43dc80d504c6 0x11ac014808109c6)) (q (w 0x80c546426388a2 0x204275865d05f6 0x8a437b8c7489ef 0x38463686d5047e) (w 0x8a63dc810908a2 0xdb40ce828703e9 0x80c40546f785b2 0xa413182291ab2))))))) (q (q (q (q (q (q (w 0x424228846b0d0e 0x204275817d01a2 0x20427585e509ee 0x22ac0a7c14f0212) (w 0x1bdc18c83dc8407 0x74c17a422995b2 0x4240408c2b0452 0x11ac06a80d10f72)) (q (w 0xad4243422988a2 0x1bcc35c83b503a6 0x14141e8822884c7 0x36c13187490102) (w 0x114408487b901aa 0x1b3c3a684868453 0x8a40be42638826 0x80c06d8263029e))) (q (q (w 0x42440584510102 0x2043dc81090512 0x53e228820308d6 0x13fc27a84fb0321) (w 0x204228846b029e 0x1bb20a7c2030212 0x646405883b1422 0x1edc3cc83371409)) (q (w 0x53c0c884ff1016 0x34404084e10212 0xb0420c85b8829f 0x1ca44298761075a) (w 0x1ee443e80810d8a 0x7446228a470212 0x1144101814f02fa 0x11440858a328103)))) (q (q (q (w 0x11443438080829f 0x49a040c0d10212 0x1bc42de806314be 0x311443e8a470d6a) (w 0x20427e82fb03a2 0x42422880d102fa 0x1dc2040c8e70f72 0x192c34a41098026)) (q (w 0x6462f38c4882fb 0x20622889950101 0x1c52101c5e30d3d 0x290c1b842298d7e) (w 0x4c00c876a84c7 0xad600c875e8513 0x4c00c80170ed9 0xf462a18a8485eb))) (q (q (w 0x248a27bc99f06e1 0xbe463244fd866e 0x2fe43da45058556 0x17962828c4e8b73) (w 0x1a1e1518a511459 0xdd41bb83351195 0x1bb646583708d9f 0x1b3c1478299133e)) (q (w 0xddc19d88ca8d9f 0x1c5615186f786ea 0x1c9e22889a508d5 0x42600c80170211) (w 0xdc41bb82991195 0x6d42e685548e93 0x154a3e4c5a50f53 0xcbc57785fd0bfe))))) (q (q (q (q (w 0x1abc30f862b0bde 0x1eca429c3630e32 0x1ee427088530472 0x1fbc06e87950716) (w 0x1ff4236846b12e6 0x282404084511012 0x217403981e88473 0x1734429c217041e)) (q (w 0x205c2d288cb036a 0x214a455c3610546 0x1e8c0da85cd0b4a 0xd84151832f1196) (w 0xddc1ba88ab01ba 0x282411c89730546 0x6d42e6855690a7 0x305c4cf48ab8b4a))) (q (q (w 0x238c3e7496b8372 0x1ebc41d893f05f2 0xd1c4b5882301ba 0xa8c2d2837506ee) (w 0xd7c1ba4975913a 0x282442989749367 0x85a11cc8e70472 0xdb2429c3a300ee)) (q (w 0x247a4bac8fd123e 0x1ed449d87490662 0x28361a0841a93df 0x284600980190ea1) (w 0xcc4465891f06e9 0x2832523c749067a 0x232c1b74a0d8672 0x58c189891e94bf)))) (q (q (q (w 0xcfc266895f06e2 0x34453f80dd0f5e 0xd9c5f14a7f9122 0x274628818686cf) (w 0x11442f2409d822e 0x76e58c81da8bcb 0xfa257cc615058d 0x166c60d4bb58e1e)) (q (w 0x4c00b82b497b3 0x2be657c8684856b 0x2f6632581b917b1 0x2f8607280ef0edd) (w 0x1e625f1ca470f59 0x2045f6c7f10e2a 0x301e1978afe97f3 0x1d32605c3191409))) (q (q (w 0x2043f84c1b81be 0x270421685249857 0x1b3c4054c51957a 0x2f9427b4c2b9856) (w 0x42c3d9851306c6 0x1fec3f788c50202 0x4cc25444f78102 0x30ac36784f68953)) (q (w 0x120a637c239115e 0x1ee42288685103a 0x20843cb87490632 0x13dc6378a470e2a) (w 0x13de45782391856 0x1f0a3a4c665095d 0x3745fc481d932a 0x132c00b48af89ee)))))) (q (q (q (q (q (w 0xa7412580a102ce 0x4d409b83730462 0x60c3578431065e 0x144c1b1893d17ca) (w 0x1872050c7b30f2a 0x26540eb8ccd0cca 0xaac241824b88d6 0x1ee411c8451115e)) (q (w 0x2f8a218c4f701ae 0x40408580a10e2a 0x3742188bed118a 0x13dc11c808101a2) (w 0x2842050c8e7043a 0x5c1444431802e 0x42c34387ce8513 0x8e441188c51076))) (q (q (w 0x132e05080811012 0x92a27bc65d0949 0x120c08282ab10be 0x132c46284511076) (w 0x114423680a10472 0x8f41c98ca68497 0x2444164846f0056 0xbe41558505020a)) (q (w 0x92c45c8a7f1076 0x132c10e8527118a 0x204404823908a2 0x772050c0a110be) (w 0x876622874504ce 0x28cc10e81d708d5 0x1fc41c084f5090e 0x284394870308a2)))) (q (q (q (w 0x75e04082e50fe6 0x1b1403183950791 0x40424080c1024e 0x3443f9872903ae) (w 0x20405087f10702 0x28bc3f841d788a2 0x29a4403866303ae 0x11b4050808101a2)) (q (w 0x75e04084510fde 0x58c11cc13512e9 0x1014150808c8497 0x23f4125815f06da) (w 0x1a1c40e42398472 0x13fc69b845117d6 0x1a1c51e424b8142 0x28434b847b1826))) (q (q (w 0x75c47380d10496 0x1cc08b81268497 0x12a608984a88997 0xacc30e89951705) (w 0x121c3b8801d0d8a 0x132c3dc81010226 0x22be228880b0702 0x2fc35d839508d5)) (q (w 0x22bc09380770ee2 0x1ee4228880b0702 0x1ca46a7873b0996 0x13ec27a87b90cc6) (w 0x2840eb84ff0f6a 0xa6447e47298496 0x28b2457c37106ee 0x22bc19e8331123e))))) (q (q (q (q (w 0x20846838728915f 0x13fc12587b5115e 0xdb2125c1d70142 0x34dc102c2d9040a) (w 0x23141a38101024e 0x75c12580a11182 0x49c47e82048e53 0xb640d8810113ae)) (q (w 0x275a102cc13118a 0x81419c88c50d0e 0x8160eb824b0e52 0x1ca60f080730419) (w 0x15e2102cd070409 0x17741b681ff0416 0x7fe4608b8b068e 0x22bc3da810b1015))) (q (q (w 0x7fe0ff820b9042 0xc6410588e90141 0x120c1d3885503fe 0x11444628101024e) (w 0x81405081d70496 0x23d42d2860683af 0x341c0eb41ff902e 0x8161ca8cdc83af)) (q (w 0xb1a0ccc3e90331 0x110c29b420b8482 0x25d6151893e8497 0x260c3cc84ff0f6e) (w 0x1fc422881d70142 0x190c2dd4a118102 0x16ee5d585a50b92 0x12ba51ec6ff0e75)))) (q (q (q (w 0x81449b861502ee 0x11ac1c68ccb129e 0x120c0258c4f01ae 0x12c60d845108da) (w 0x284405088c50906 0x75c228846d0f72 0x80611b820082ef 0xe4c10286c50331)) (q (w 0x13ec1024199872a 0x141423580a109ea 0x114423680d70f72 0x240a49bc1d702ee) (w 0x11ac2368937129e 0x1ee422885050556 0x2860bb81d70142 0x1f1a0bbcacf06e5))) (q (q (w 0x28440083a50d0e 0x28440d88330102 0x204367880083af 0x2840eb88b11036) (w 0x16d4054861c8103 0x28404085b308a2 0x286639801a8103 0x2a613782430451)) (q (w 0x2f420ebcd030429 0x6d44de49378b42 0x22fc48a8238929f 0x1a1c3e548bf866e) (w 0x1a1e0408837143e 0x22da48ac5eb0aed 0x1a1e040868712e6 0x92a508c097133d)))))))) (q (q (q (q (q (q (q (w 0x17c4305424b8a22 0x29fe03988588be3 0x2043438c131169 0x2e0e1f783c68d0f) (w 0x8c25f1c5a5042d 0xccc3e982e3137a 0x84e109821704e6 0x22ea3e9c8fd06e1)) (q (w 0x193c64149bd89c2 0x1dc039875e97db 0xb7c317865e97f3 0x27ac0dc85a70c82) (w 0x30ae228882f1837 0x190416f862f1905 0x31d6642855498df 0x22146878bed1139))) (q (q (w 0x1a1c6838c6e9907 0x6e42518c8298df 0x1a1c3208c2b18de 0x306c44d4c2b9412) (w 0x1a1c2288a091856 0x23ca615ca691837 0x3443c44c6f8672 0xa143c247899856)) (q (w 0x14bc5f3818d0f86 0x1e8c251888509d6 0x193c44e8c6f01e2 0x306c343878915c2) (w 0x84e0dc82128f13 0x1dc03983890ba9 0x169c0dc87e70426 0x1a1c32084670f12)))) (q (q (q (w 0xf464242139836 0xb7c01ec5590aaa 0x1dc22eac62b0c5e 0x84c39346878226) (w 0x306e12783768f13 0x322c4114c2b945a 0x202c25188151a1e 0x1e2431f85a71042)) (q (w 0x1e260408213103e 0x20410984a3103d 0x31ec49b881898df 0x207c3c4863d09d6) (w 0x84c63788150102 0x31bc5f6882298df 0x20440f87890c7a 0x9ac34f42138426))) (q (q (w 0x31be09b883e8f13 0x2a02641c1bb0745 0x17544cb4a8196da 0xf22eac5a70372) (w 0x17525b6cbeb05c6 0x26b448a45d58c82 0x18c433a8c858462 0x12f426481089917)) (q (w 0xdc42eb88fc996b 0x45c2554cc38d1a 0x33362ee85788957 0x334630f862b0ab1) (w 0x44e08b81130ec9 0x2afa66cc9dd0f41 0x99c57b4cdb8632 0x171266ec2f115ef))))) (q (q (q (q (w 0xd944d04cdf9a7e 0x25d44c187aa86cb 0x13fc51c88369343 0x22dc4d08ce58f96) (w 0x1eaa4d0c08108a2 0x2044d0871513ba 0x4dc0b042138426 0x169c31f865e9343)) (q (w 0x33de251888699db 0x33f611282811325 0x1eba688c9830f41 0xecc6584d1b9306) (w 0x76464e4d27876a 0x33361d38ccc993b 0x60a68ecd1d0359 0x284c3e54c6f98de))) (q (q (w 0xf1a509c8af148e 0xed42434d39886a 0x34fe51c87ca876b 0x20b26a2c23d0cdd) (w 0x14841444d498946 0x3743d74d558a32 0x357663e88309ab3 0x20ba6afc63d126e)) (q (w 0x357c65485a71412 0x1e8a2d3cd490c7a 0x23bc3e74bf797ee 0x23be676864f115e) (w 0x28244578d250f85 0x169c1d68c7d11de 0x1ac45dc87c491df 0x24dc22888ef115e)))) (q (q (q (w 0x53c3e048ef8c7a 0x169c47788af0946 0x23bc31e893719ee 0xbdc1558cbc829f) (w 0x23be0d08a4e8b4f 0xa2e09382870515 0x1fea1dac10d0769 0xc242414a4f8946)) (q (w 0xeb463e8a4f05ee 0x221a184c14f08a2 0x293e31e84a31416 0x1144664819908d5) (w 0x43406b84eb0556 0x13ac47388c50f72 0x20c2184c309149e 0x16744184a4f97a2))) (q (q (w 0x293e184863d149e 0x224a537c43f14dd 0x293a5dcc59d0b46 0xc261848d4918fa) (w 0x29f2527cbfb1195 0x263c44e45ff8bfe 0x257a63eca0917a3 0x32a63d186038c06)) (q (w 0x32a4664cbfb0dd9 0x32a631e865f122e 0xcf452188cb14b5 0x19c45048ca914b7) (w 0x1f3a63ec0dd18fa 0xdc424388fd0216 0xcfc4af868d049a 0x32b43d7883b075a)))))) (q (q (q (q (q (w 0x37463e86290c9e 0x1aa263ec63d08a2 0x240426c84b10bf2 0x19c431e89170fae) (w 0x229c68b8bd08bf3 0x18f432f88090b3a 0x245c30185f897a3 0x17e6251863d0cbe)) (q (w 0xcf431e88cb1561 0x53c5e884670bf2 0x1f3c6998cc28c07 0xaac44e84870216) (w 0x20ec51b83ad1a2e 0x18a43278cad1012 0x18f42288c7d0c06 0xc2618482bd029e))) (q (q (w 0x19c4355842d1579 0x180e1c98a2a885b 0x28ae2ce8bb91032 0xeb4228896f1029) (w 0x197c5158a85146f 0x1b72515c4a30c7a 0x18f416c8b030aa2 0x1b764c78a2a8aa3)) (q (w 0x208c30185511139 0x154631e865f0dba 0x208c51b859d1031 0x128c2a883390dbb) (w 0x23d22a8c63d0cbe 0x23cc34687270a86 0x1544314863d0cfa 0x28de2518a369457)))) (q (q (q (w 0x150c47a8b770d79 0x28dc40c4ab18b46 0x194451583391046 0x1d0447e45518aa2) (w 0x1b72515c5b706e2 0x18f432f898f150a 0x1f8439346dd8946 0x1c9e36e862914aa)) (q (w 0xcf419c8ab11461 0x34436e862b0e4e 0x53c31e867d0aa2 0x193c2fc414f8612) (w 0x193c52d830988ce 0x8120a7c14f0ce2 0xb0c2b9420586f6 0x93446542c3859e))) (q (q (w 0xcfc4af891706e2 0x206c19c8308849b 0xdc41a386a48613 0x16d406e87a7067e) (w 0x29ac44a45518b62 0x13ac2288551131e 0xe4c5684551829e 0x11444c788950c06)) (q (w 0x53c2a8881b0672 0x9344c187a68aa3 0xc240a7863d08a2 0x9360a785511162) (w 0x53c12684a31111 0x22541c98b4a849b 0x18bc4f58b028613 0x20cc5ff881b0672))))) (q (q (q (q (w 0x93422885b50b66 0x1744465414f829e 0x53c2c08c34849b 0x22bc35888c48aa3) (w 0x32b427585930ffe 0x174447e45738ca2 0x180e346836f0bf3 0x15440a785850ae5)) (q (w 0x15cc2c28cf68ae7 0x15ce2a88651029e 0x224c352c63d1625 0x1944315858108ce) (w 0x160435287fc8d63 0x304c4ee88168dbb 0x163436e86a517ee 0x53c2c084670d62))) (q (q (w 0x53e2b985510c56 0x245a2a8c24f0385 0x8c22b9cc7f049a 0xcf457846b18136) (w 0x155401f8c4d0746 0x190c2e485970aa6 0x28143e5403f8a7e 0x260c3d5833f11e2)) (q (w 0x22da36ec14f08a2 0x1eac4af86dd1446 0x20445184511306 0x53c0408837029e) (w 0x1b74542881e8dbb 0x150c0a780810426 0x119c15e803e8dbb 0x84e04082131132)))) (q (q (q (w 0x1b7410988b3103d 0x84e0a780811146 0x179c63f824d0c0d 0x164c44c46dd9446) (w 0x34fa393c805007e 0x20dc39388af1426 0x84c0a78467057a 0xe8a393c14f1146)) (q (w 0x154c459c1c115e2 0x226429f85c90aaa 0x2012462c5810b26 0x119c4628a139246) (w 0x1c9c49a881f0672 0x1c9e109814f1146 0x2212462c5dd0c0d 0xb9249ac7fb0b22))) (q (q (w 0x17d46014a3185fa 0x17d62fa8576946f 0x15542a983391165 0x190c29f85c9007e) (w 0xfe2c089490ffa 0x119c2ca858f1246 0x2dd420f81d69167 0xa8c52185eb0c1a)) (q (w 0x75e198833d135a 0xa041ba4a5b88f6 0x290c2e4860714d7 0x22cc52d88930546) (w 0x119c2ca858f007e 0xfe39382130b02 0x2262109ca0519c9 0x22dc5128371149e))))))) (q (q (q (q (q (q (w 0x53c01f8a130426 0x1f4456785b68427 0x84c40f8a091132 0x1b40fc4213829e) (w 0x1eac4ee881e8e4f 0x53c109833f0672 0x84e2c48080829f 0x28da01fc03f029e)) (q (w 0x53e521833d1196 0x5da459c6431131 0x17ac5214a3791fa 0x1f445674a5b8c0e) (w 0x2af60dc8b6c9563 0x195411889ad0be9 0x179c2f48aec8beb 0x2c4e2e8823095a3))) (q (q (w 0x333258ec5871639 0x165c4a04b4b8392 0x2db612c815e9283 0x33aa5bbc4390a61) (w 0x1d325dcc68b0c62 0x67c1634bd18096 0x300e03381f897ef 0x27c04d828319e1)) (q (w 0x27e0798c428137 0x1fb2141c5151871 0xdfc4b445878b0e 0x25a63dc8c6c8fdb) (w 0x43a4cdc58b1335 0xbdc686410f8f72 0x30e63dc8cce986b 0x2632380c67d0e01)))) (q (q (q (w 0x5404e4c4385ee 0xdf61be8d26813b 0x2af2352c5a30d49 0x9ec04d4abd8c96) (w 0x28be3318a2e8137 0x1c625b2c1d516c9 0x1c10e471986c6 0x23be17b88ee843b)) (q (w 0x2eea0ccc37b0331 0xc9466b437b8b0a 0x2761f0809c9777 0x30da254c0e50951) (w 0x18ac3524c378ca2 0x107c2ba46a5931e 0x1a4433a8b12989b 0xd1c5744b138d1e))) (q (q (w 0x31f609b818298db 0x1e62654c27907c5 0x4cc0af4cad81ba 0x16542c787fc9987) (w 0x20242c588a6999b 0x81c5a586a2999f 0xe8a5a5c4eb12de 0x93c6754cd787ea)) (q (w 0x17d2676c53f1282 0x120a2fac91f1312 0x162444945618ac2 0x340c5ba491f8b1e) (w 0x8ae11585eb0522 0x5c00c80130711 0x1a1e08b86868523 0x10c2161c1a30585))))) (q (q (q (q (w 0x2fd24c4c4c1099e 0xa541b94cf189a6 0x12f42648c4099ef 0x61c21080ba897b) (w 0x94c0e344c98132 0x20fa686c20f197e 0x8c268bc4c1099e 0x14fc6184d2584ea)) (q (w 0x14fc0dd89c89863 0x131c266879c9a4f 0x19a633484ae9a67 0x1c3269fc4f508ae) (w 0xb226afc31b0642 0x3ac4e54d61855a 0x13ac4668b4a9397 0xbc402684889697))) (q (q (w 0x641c1404d821a 0xe7e1d0839f002e 0x244c4308415168d 0x9bc4664b478912) (w 0x2d1e5a38913090a 0xaac0d1819f0009 0x133c08440058f72 0x115c2424d638982)) (q (w 0x2d1c5e884829acb 0x2d1e3dc84f508ae 0x1ee435a86d101c5 0x339a6b3c01f17a3) (w 0x11642424ce788b2 0x34ba6b4cbd10e9a 0x72c4bb4d6b82a2 0x35ac2974d6d86a2)))) (q (q (q (w 0x2da6b5c2ab09d6 0x1dc53f40b78126 0xf04133870e94ff 0x414622874519ce) (w 0xaac3f588ef08b2 0xf06488884f047a 0xf04575c10d15d5 0x15c469743c18556)) (q (w 0x1a2c44285bf0346 0x34455545719756 0x2aae32282c30fea 0x2d1c665823f1961) (w 0x186c1578029071e 0x68c69787f5059e 0x28da11fc5950f72 0x1a3c34886750ba2))) (q (q (w 0x34c06c86c08ceb 0xc6c6af83c1168f 0xc6433a84d30f42 0x211c3e088890c8a) (w 0x35be6b682ab15d6 0x67444285c91281 0x1fec6b782c71a5e 0xaac42387c1115e)) (q (w 0x223432287b9105a 0x35bc17c882c9adf 0x35be24f888d1122 0x12846b7849f1029) (w 0x35c609b8c409adf 0x20a25a3cb471abd 0xfc45787bd108e 0x1c746b881629ae7)))))) (q (q (q (q (q (w 0x2d1c699879d0496 0x58e18c886b01a2 0x219c125c6431281 0x1fac699c19d11ee) (w 0xb1a6b8c67d1222 0x35c40b18d2f1a66 0x35b44238aeb0f7a 0x28c43fb88290556)) (q (w 0x21943dc867d1ae6 0x35bc408886f10e6 0x35bc43284a3007e 0xaac6974163807e) (w 0xddc13c8a429a67 0x7141704d6f86ea 0x35c606c8a7685c3 0xd1c1b188e30f95))) (q (q (w 0x1f6c2168837151a 0x35ce15e8655029e 0x35320a7c14f0ae5 0x9341b74573869e) (w 0x24cc357424d922e 0x10c44c485191202 0xd8c5ef8b8d0c8a 0x29542608b3c9267)) (q (w 0x2e3433886451202 0x35d60d187d49a9b 0x35565218d5506cd 0xa1c5588c351131) (w 0xd4c17b88e2986b 0x35e64028d77906e 0x33b62e4859719d9 0x19d26bdc43f0a59)))) (q (q (q (w 0x33ba6bec64509a6 0x18c4210841f013a 0x1744346860b0c52 0x17a41b988fd06be) (w 0x181c2e48d0c813b 0x2272677c59f135a 0x12041b9853d1562 0x74457482f1068e)) (q (w 0x2024453883b0556 0x347c41b4d0d9462 0x360656783749aff 0x360e19e83311196) (w 0x1dd23c3c43f0f0d 0x10fc3bd4d85887e 0x1e1c6c28d1f1b0f 0x196c35784e10a5a))) (q (q (w 0x232c12682a70bfa 0x19146c189170ba2 0x360e322814f1786 0x138428c8d2905e9) (w 0x2f7c5218d5506ce 0x2c7417a4d5586c6 0x353426085bf0346 0x25246aa8901122e)) (q (w 0xd8c5ef8b8d0c8a 0x36164578d559266 0x20ec6c4c10b0911 0x1f3c23d8c9f075a) (w 0x35fe2758d7e9b17 0x1f2a6a5c43b1a95 0x33bc6bc4d7f9afe 0xcc45218acf0bd6))))) (q (q (q (q (w 0x33be45182bd067a 0x33bc5098d770f95 0x284e45b8d7f0f96 0x123622786170919) (w 0xcc4677c8fd1b01 0xdca6bbca13067a 0x7ea61acc3518da 0x226403681a30b26)) (q (w 0xa1c1538ab10f16 0x345c61a88a3013a 0x2a346bb8d7d0cea 0x19144578805106e) (w 0x202a509ca13057a 0x1ed440c84ed1a3e 0x30d6322814f0672 0x7140b78d1f0f69))) (q (q (w 0x18bc18b81410022 0xa8c14a8acf18a2 0x11ec33e824d1196 0x245c2e8867114aa) (w 0x314447988188023 0x11ec0a788cb0022 0xb82008c9170ba2 0x50648b85d1141a)) (q (w 0x202a008c5270021 0x4c0a0416f91e6 0x13b435787b50bda 0x18bc0b7801109c2) (w 0x11d42e888cb18a2 0x240448b8a550982 0x2f0c3388527186a 0x4623d8645171a)))) (q (q (q (w 0xd1c6bd8b4906e5 0xce417d88df05de 0x149c0a141419046 0x5bc0a0880882df) (w 0xd0c3d781890216 0xbec62941419046 0x8c428c836682df 0xce419e83310212)) (q (w 0x1daa0e2c36317be 0x4c50689330916 0x5c17a81090032 0x7144808d4d0982) (w 0x19145c6814f17be 0x122c40441c586c6 0x93641183390836 0x2872170c1b105b5))) (q (q (w 0x14f452581d10b12 0xb8440482fb03a2 0xd6c1af87e50c6a 0x1914126834711fa) (w 0x156a126c8230672 0xdbc47e81bf08ee 0x295455886310c6a 0x93444e85c91256)) (q (w 0x93641183390c8a 0x180c47e863505c1 0xb8619c82a30836 0x181c26084cf15a1) (w 0x17242cb892b1562 0x93445383d1113a 0x71441182e10672 0x1f84216424d8c8a))))))))) (q (q (q (q (q (q (q (q (w 0x894113836885c3 0xcf446580b0862f 0xd0e17b82e48163 0xf4632284d311d9) (w 0x2eac2dd8673073d 0x22146ba88868837 0x10b640a888d0ff6 0x8c45278c1f14cd)) (q (w 0x23942608331195e 0x2e345fd8ba9122e 0x15c223ac5c90c8a 0x11de3228aab0c66) (w 0x16fc23c838b0f35 0xc6434786910c66 0x191416180d108ee 0x24445758b468587))) (q (q (w 0x20b223bc2ab1ada 0x1f0228cc4ff1a3e 0x2b3c19e8519145a 0x191467688870662) (w 0x14f655883768a33 0x34c423c45198a32 0x2b3c2f845718ab6 0x294a198c3311486)) (q (w 0xb8465745bb8a12 0xce448483410982 0x18d426f42e1971a 0x137e322833914aa) (w 0x42c27f835318a5 0x6941cb854c89ff 0x211c41645f18b26 0x224440a88af0f82)))) (q (q (q (w 0x290c5894603948e 0x50c301888c8c6b 0x1a3e1b18bde8c07 0x1f8626084cf195d) (w 0x1f961518c291485 0x2c22472c8e30f79 0x34bc3ea838f1a0a 0x14ec2c781a30b0e)) (q (w 0x1ace0e886b291db 0x1c32480c2951485 0x24cc6c149098696 0x35546c149338ff6) (w 0x19140a78887141b 0x9ac58f87629497 0x1aec1bd8a7b1176 0xb3c30d80c50052))) (q (q (w 0x16fc48b83191a5e 0x68c6a085870a96 0x31634b8be90a76 0x292c0628a0d1109) (w 0x53c4a48a311266 0xb8440a40c58c8a 0x460e2801085c3 0x2332062c0c505c2)) (q (w 0x287446988bb05d6 0x11ec40489d305c3 0x68c58786b28b0f 0x1acc2c387fa8d67) (w 0x1eca2c1ca310b06 0x1eba359c809108e 0x12145a3848d09a6 0x211c421810b069e))))) (q (q (q (q (w 0x34458787b90c8a 0x33c42df8b0c891b 0x1f3c6b5879117a2 0x68c3f58d2f091a) (w 0x339c02686b30b22 0x28c401f847b193e 0x35f43d2448d8556 0x1fac6978d6b0632)) (q (w 0xaac51887ff114e 0x10dc1ea46b3891a 0x52c69f852b0876 0xb1c01386c50a5e) (w 0x13467387b9109e 0xa9c3bb414b8556 0x2624297809d031a 0x1e540a583190cea))) (q (q (w 0x1d8e4008a310c8a 0x1d8c506c33f1af9 0x1d8e23d880913a6 0x1aec297843b19a5) (w 0x34c06c81510a66 0x292e18c8d7d0f5e 0x19ee5e8867b1115 0x35b423b891919ce)) (q (w 0xaac57587b909d6 0x34bc5758b0f1496 0x1d8c2c881a30fd6 0xfc33e848d0d66) (w 0x12363dc82ab1462 0x160c2468163110d 0x177c476448d857a 0x22ec1bd861b08ae)))) (q (q (q (w 0x19f441d84eb0b07 0x1ace51887f117d2 0x1e641b9897d07a1 0x316c4f68b4513e2) (w 0x20ec23d8c9f0f6e 0x10fc5a2809c8ec7 0x1304267852b0512 0x20c411f83190cea)) (q (w 0x2c3c0b48645141a 0x28c43f885910346 0x1d8c359883b09d6 0xf5418288ec847f) (w 0x160c1f8839709ea 0x221c216894d1a82 0x1f8444881630816 0x22243fd89350586))) (q (q (w 0x19f4246823f108a 0x28c415e80c50cba 0x24641908d56847f 0x28343d1814b08ee) (w 0x211c6b68ce70f86 0x13ac42488950556 0x22143fe889d105e 0x52e51880c5047e)) (q (w 0x93464f81410f9d 0x8fe41d814188f6 0x1ed2126cc0f0fdd 0xa544d942c3950a) (w 0xb2182c6450c6a 0xa9c04c809d067a 0x42421a843f0ef2 0xc1426084cf0a56)))))) (q (q (q (q (q (w 0x13ac3228819141a 0x13fc24582c3150a 0x31411f824d05f6 0x2a1440540c58296) (w 0x2052062c14b018a 0x316062814b150a 0x205a126c43b0a65 0x3160a580c5150a)) (q (w 0x255a0a5cd851b05 0x1cfa161c3530216 0x20220f6cb1d03da 0xeb469c43059266) (w 0xe7c2c0842d8662 0x15c45dc87ff0716 0x19cc19e833919da 0x2eac49586310c66))) (q (q (w 0x1ffa23bc5c90c8a 0x183c04e85810b0e 0xa9c22287f10662 0x6340c487770f66) (w 0x13ac23b89890a5e 0x33c43ca83050d2e 0x27606285c90c8a 0x333c1c5842d073d)) (q (w 0xce46768571114e 0x18c43198673067a 0x19145d48bab1256 0x294c0a543058b92) (w 0x11de2708671085b 0x2ac430785971a19 0x172423b8aed0662 0x11de18284cf0982)))) (q (q (q (w 0x11dc41181c50f69 0x14bc29984ed086a 0x245c676814a838b 0x229a23bc5c90c8a) (w 0x2b44246c37318da 0x1114305883b0662 0x2bb40c6878f1692 0x134c2e484770f5e)) (q (w 0x71418284cf0982 0x7140088822838b 0x8fc15e8010838b 0x290a0e2c1c5057a) (w 0x2ac4305423f94ce 0x2954330869d0bba 0x8fe27585c9047e 0xb605c82550059))) (q (q (w 0x13ac2958435047d 0xce467541c5838a 0x2eac4958631067a 0x71404e423f8b92) (w 0x11d4448409d818a 0x27406284df0a32 0x3166738bd0813b 0x32da0e2c18913e1)) (q (w 0x88c391430583a2 0x11d6293809c8663 0x22c223bc071024d 0x9bc2f144cf965a) (w 0x184c46684df8d3a 0x15c635a872a8a33 0xeb430b81db0911 0x233445d45839176))))) (q (q (q (q (w 0x19d60a588a68b0f 0x167c0c6814b0f1d 0x49c1078bd100f2 0x3440e4819d004e) (w 0xaac4278977058e 0xd1c1bb8319007e 0x1ace23a82a306ea 0x42c35989ef0281)) (q (w 0xd1c6298101021a 0x149c0a1852f06ea 0x1ace23a82a319ce 0x2d2a391c8af0f89) (w 0xb84391859f1802 0x11d415186b30586 0x22bc0a58d8a8d67 0x440a0414b88ea))) (q (q (w 0x5060a586748023 0x14bc0a5c1890f9d 0x5040a787af115e 0x52e0a587ae8283) (w 0xa8c4af86450281 0x22bc3db414188ea 0x43c0c48bd08ec7 0x120c06080270096)) (q (w 0x23344ab82c9058e 0xdd418c8347137e 0xfc0a0852f06ee 0x202c23a82a30d66) (w 0x1acc23a85270286 0xdd413f8a42821f 0x1e40a0c0bb06ee 0x7143b146b38542)))) (q (q (q (w 0x71460e865a838b 0x9c5e841c5915e 0xa8c4af81c48ec7 0xbe41d28010838b) (w 0x22bc3da4011821e 0x149c17c80110286 0x1dea008c10f08ea 0x11d421f84350d66)) (q (w 0x712087c0110a62 0x4608784750022 0x208a087c1051a11 0x227a0e2c14313de) (w 0x2e6a359c5b106f6 0xdec53d870b04d6 0x8c1ce46b38d66 0x10b23f0c3cb078e))) (q (q (w 0x10b6338801109c2 0x10b429384eb0389 0x71623a801109da 0x1b2435c84590615) (w 0xf1c1e5802300de 0x1be3dc83ad1762 0x11ec64f88af08e9 0x22fa008c011038a)) (q (w 0x1f3c3d7882301fa 0x7162c4801081fb 0x19d427582c30e45 0x50c0e284751032) (w 0x20c20e2c4750a4e 0x440e282c38b12 0xa8c0eb8376838b 0x11d4008858108f6))))))) (q (q (q (q (q (q (w 0x163c3d14011838a 0x75e2c488a6838b 0x272185c5891031 0x1974301409d893e) (w 0x4624f809d0022 0x106a04ecadb1465 0x1694263892b0fca 0xbac2b7441b8b92)) (q (w 0x3045e8442d9402 0x201424588a288eb 0x180e25080111132 0x19d665e8b471a5d) (w 0x4430184a1106d 0x207c6b98a128c07 0x303c3018011100a 0x127c2508011111a))) (q (q (w 0x1b2625b84d68c07 0x59c0af83f70a6a 0x68c5874723817a 0x17a454447e5912a) (w 0x16cc2d88c3c91db 0x24ce4b1846c922f 0x1fa4b1c1cb1a85 0xfc42e2497d87e6)) (q (w 0x103c30b84829367 0x17c0f349bf9732 0x29224f7c5770aea 0x2b3a4f8c6290c5e) (w 0x28145168a01865a 0xe542374a1394a2 0x28fe13c8a3e9497 0x1744528c33d0d21)))) (q (q (q (w 0x204401f881294cf 0x4401f8754950b 0x2aae1c98b2a9513 0x6b2214c4290c15) (w 0x164443b4adb8642 0x3102586c7f910fe 0xefa589cb59007e 0x42258ec41f002e)) (q (w 0xee46244b1f888e 0xcf447e45f38be6 0x2cec02f83e29657 0x2e361918bf680bf) (w 0x35a25ccc59f1915 0x2e842ad4b9b818a 0x7041d08a5905b2 0xfc41443a18c9a))) (q (q (w 0x16642ac4a599056 0x2e8619781668b33 0x2ea622b84f51175 0x2ee601f801110c9) (w 0x4225b5cb6b1171 0x2a125efc51b0a2a 0x92a5f4c8130022 0x2414281424b8b92)) (q (w 0x241617588d28a07 0x157c33186650d65 0x35c06f8d5a8d67 0x104c4984bf78556) (w 0x51606b81449803 0x303e0ec83b10add 0x35c60ec45508d9 0x27160e889c4983f))))) (q (q (q (q (w 0x5d629581750a65 0xefa614c65712cd 0x26d423643bf883e 0x30f6278852a986b) (w 0x2d32628c2a706e9 0x147c2494b4d8696 0x12642798cae98a7 0xe141f2849311d6)) (q (w 0x11ec1c383d907be 0x23ac1a9876a98db 0x250c1bb4c8b88f6 0x13846364ceb86e2) (w 0x33c6523875e98db 0x1abc1ba8a8306e1 0xea451e81dc9507 0x19e42fa8c48947b))) (q (q (w 0x179c2cf86310cee 0x184c4ca45f594a6 0x3dc5e446798d02 0x27364e68d2e9793) (w 0x4c40a9843f12f9 0xfbc1ea86e70d9a 0x2bf442f88b10a66 0x2be412086850cca)) (q (w 0x331c06980d90d12 0x13a40b482bd064a 0x1aec282883a9893 0x141642f88b119a6) (w 0x31ae6678abb18d5 0x229c42f88b11012 0x333c03c8be2999f 0x22745a486491282)))) (q (q (q (w 0x184457e85050b82 0x9040ce86850c26 0x36434485bf15f2 0xaf41928cc701a6) (w 0x1416624818d0f1e 0x33140eb8b191465 0x229c0f5885f0a86 0x19242df894097c7)) (q (w 0x312463588a69893 0x22c440481a3113a 0x674342861110be 0x327a624c6890482) (w 0x17041be84830a0a 0x22c44538be3113a 0x184c308861508f6 0x1a2412086850cca))) (q (q (w 0x331c06c80d31892 0x2eec4398af9057a 0x1cea1bec32515fa 0x20ec63286bb1966) (w 0x22c42a285470b82 0x1924618450590be 0x31241be8505113a 0x6742df80d901a6)) (q (w 0x331c30a86130cca 0x1a144398af90d12 0xaf45dd832515fa 0x1416450846a86fb) (w 0x23b22a2c4a110e5 0x151445b485f8772 0xdd412788fc9143 0x21ca476ca210542)))))) (q (q (q (q (q (w 0x29b44534a21892a 0x2f8e1fa860a94db 0xdc45c84d302cd 0x25b40e383190646) (w 0x6743d780fd117e 0xbc457b87cf0466 0xc744b140fd85de 0x30c62ca880889a7)) (q (w 0x20ea624cc9f18b5 0x127c0a1882305f2 0x21ca635c8a110e6 0xc742b94cc7893e) (w 0x234c61f804d0646 0x327c155896d11c6 0x22c4089883b0f9e 0x15ce080888303d6))) (q (q (w 0x25b2667ccdd05dd 0x5a441d82ab01fa 0x4042b981bb14f2 0x1ebc079819d1162) (w 0x22e40a1882306fa 0x3f644888830022 0x231c4b683190471 0x8e60ce81331076)) (q (w 0x1e3c11c8c490f9d 0x49c03980790eca 0x1ebc07980fd19d2 0x22440a1882306fa) (w 0x4445c8c6b198e 0x22844398a211106 0xc740c58b0a81fb 0x7dc12f8af90a5e)))) (q (q (q (w 0x70c1198c3103f6 0x20240ce88b1057a 0x8e600888b90f9e 0x1a542b9c9ed0f5d) (w 0x1c43b280ed019a 0x208c3268c5b0f1e 0x33603187cf0472 0x2024076c2fb1075)) (q (w 0x30c406681269863 0x228443980fd193e 0x1eba066ca211106 0x32045854c31927e) (w 0x97c6188afd162a 0x16540fd81f7050e 0x22e4404819d1162 0x224409380630022))) (q (q (w 0x3f440480cd01da 0x220c450889110e6 0xc409340cd9442 0xdf43d740cd819a) (w 0x22e449780f305fa 0x21cc51088830022 0x30c607e88091142 0x8e46738aeb1acd)) (q (w 0x20ec64f89110556 0x3f4404819d0226 0x220c00888b906fa 0x8e645088731442) (w 0xbbc178816915ed 0xaac4b68a79171a 0x22c411c883b0202 0x22e407e8809033a))))) (q (q (q (q (w 0x21cc51088830022 0x284459342399142 0x32043c78b49016a 0x284650c8ace86fb) (w 0xdf43d7833706da 0x6f41d08a7911fa 0x4445c8031006e 0xdf632688831122)) (q (w 0x1a541b682b7159d 0xd1c2b983a1866e 0x1f3c64f88df05de 0x19341be81131076) (w 0x21cc07e82391046 0x40451088831142 0x3b44488c31019a 0x331c45080fd1012))) (q (q (w 0x3b61f6839c819b 0x190c1258c830325 0x18fc29f859881fb 0x8e6151820e8227) (w 0x2af21bec0f30f5d 0x18f4459457392d6 0x22865a785328b33 0x183a459cb6f0e19)) (q (w 0x1a125a4c5cb0b4a 0x115c33284af029a 0x30c6669873b0a5e 0xebc244810d1015) (w 0x31ae18c87929893 0x54c344824500fd 0x1b9c366813118d6 0x14a41ea87b51046)))) (q (q (q (w 0x312427184ed09d6 0x2bf464087790d76 0x2fa441084371862 0x1fe406881b08f6) (w 0x94373813102a9 0x32cc2a683d5004e 0x294c40c4025872e 0x14ac27084e90d66)) (q (w 0x1fa122c661101a 0x9640d880d004a 0x1fe0ab80c302a5 0x3240aa81890e99) (w 0x1fc294886119ce 0x1e001800712fa 0x1b340038be70049 0x91421b8c3107aa))) (q (q (w 0x184433285c10b86 0x208c57e86850d12 0x203455288e91902 0x422003c8171036) (w 0x96258842107ee 0x1fe08d81150ee1 0x2a12061c2810461 0x326410847b0942)) (q (w 0x3240a9c49b1025 0x55e2218b1e8193 0x183c30682570185 0x1b44cd40c3861e) (w 0x12c62508810848b 0x2f42f6804f0145 0x95c12a860b0172 0xddc1ba88cb06c2)))))))) (q (q (q (q (q (q (q (w 0x28e3bc82a71276 0x12844088a0902a5 0x204a0a9c57d102e 0x1774064849b1922) (w 0x128c40a81531046 0x153646a87b484ab 0x167432f8623092d 0x31ec25844978ca2)) (q (w 0x204c0a9882309d6 0x95424b88190936 0x207c0a9c4a3102a 0x12c6158896284ab) (w 0x264a306c51f0e31 0x197e197833b0bd6 0xcba359c5bf1189 0x1b3649f8a05052a))) (q (q (w 0x2023a6c63f17a5 0x231612a88618b2a 0x1de24bec4991029 0x288c1538819048a) (w 0x1ed2122c255050e 0x14cc3cb818b0c1a 0x10d422487791902 0x3e2542c8230cae)) (q (w 0x1ad418384af0182 0x2d9411a86bf0e0e 0x16f44cd81f70de2 0x206c40683950786) (w 0xc1e1d581d10b2a 0x1cec43e80c10d75 0xbb41838b5b08de 0x186430886170756)))) (q (q (q (w 0x15ac65b856f181e 0x17742f3881903a2 0x203440b85cb0c16 0xc1e1f585951036) (w 0xc1c1c98a6f0145 0x2314409897d150a 0x19745468595048a 0x28e411880b04aa)) (q (w 0x16ac3f486b31555 0xc1e2a181eb1032 0x4242228a750cf1 0x294c4b386771042) (w 0x29bc3bc83070bce 0xc1e2ca865d0726 0xeae2f385970c0d 0x19dc58e87df05e5))) (q (q (w 0x1aa446c860b068e 0xa0a257c6570d5e 0x15bc0848101074e 0x12bc2ee85ed196e) (w 0x17341d5881903a2 0x25f21d5cbdf0b2a 0x2a641d58817060e 0x2a3412280a317be)) (q (w 0x195c12a865d1016 0x28e46288131046 0xc1e14a8a431561 0x217a1d5c2bb019d) (w 0x20440844af8cb2 0x16ae24c849f1026 0x60409f813309b9 0x1d403887710d0e))))) (q (q (q (q (w 0x2ce1fb80250166 0x33c3178d350925 0x125426d84d70276 0x204c03f8465024a) (w 0x1ed412a8595178a 0x1c405987ef0ee2 0x9421a807900ea 0x2ce40a806307ee)) (q (w 0x189409dc5f90d19 0x61c249815b0c66 0x107c01281190302 0x11143bc413f884a) (w 0x136409f87b50316 0x12541f0881507ee 0x16f624c8be8827f 0x61c26c815b0275))) (q (q (w 0xfdc08c84950302 0x94293842507c2 0x4fc5f486290c3e 0x2fa429384350a66) (w 0x14aa09dcbe912fa 0x16f440a843509e6 0x4fc6148822827f 0x4fe0128be90846)) (q (w 0x4ee09f813b0f69 0x124c30f85d11975 0xe2c1c98700827f 0x10d41df83c70abe) (w 0x23f4521813f074e 0x6040c18093012e 0x6343da87790232 0x9421a85330312)))) (q (q (q (w 0x1e5c25984b717d2 0x20441fb8109098a 0x4ec65a88151ac6 0x172407e87ee827f) (w 0x3f61858aa50b2a 0x4ec6b183f7027e 0x33c15d82308277 0xe8c3b888ab01ca)) (q (w 0x165404987ef19d2 0x60413f844d154a 0x46401284b70306 0x23543da8d2d1026) (w 0x202c40a8821086a 0xfdc26b83e10966 0xc2a09fc13b09b6 0x135c25a802514a6))) (q (q (w 0x4fc411813b07ee 0x2cec02f83bc827f 0x16f61858aa50577 0x55a09fc535027d) (w 0x12ee09f81578976 0x1ed4099835b0309 0x208c0f288d50ee2 0x2cec2bc8b751016)) (q (w 0x1374211841f084a 0x20841fb80250212 0x1ea425d88150276 0x1fbc693853f0c92) (w 0x2a94185813f0b2a 0x34b441141858b02 0x10d40c283e10b7a 0x125440984bb102a)))))) (q (q (q (q (q (w 0x258c178413f827e 0x208a0c2c61b08aa 0x3bc1f2435b94a6 0xeec057815f01ca) (w 0x1ed408c84930302 0x23a418c852b09e6 0x205425984b70cb2 0x113421a80251042)) (q (w 0x136c1fb84d707c2 0x12d41ad85350276 0x4ec1fb853509ae 0x294a1adc495004a) (w 0x1c6426e4425896a 0x13ac4118655084a 0x204c5e287b50a56 0xfdc012843506b6))) (q (q (w 0xd6e09d8535102a 0xefc02e80930301 0x3441c6847080bb 0x13bc19787230e16) (w 0x60c411827f015e 0x17437582830302 0x20343da818f0232 0x2941ad80251036)) (q (w 0x129c293813b0166 0x130c4088149096e 0x13cc37b882280bb 0xfdc222810900ba) (w 0x125426d405d854e 0x14ac02e85270276 0x135a02ec4350a66 0x17422683e1092a)))) (q (q (q (w 0x17609d83f70a4e 0x17602e85351029 0xd8c357860106e9 0x55c40a8bc50f6a) (w 0x2044088025086a 0x9609f805d1026 0x208c69681571029 0x204c0408811004a)) (q (w 0x95421a813f00ba 0x2a340e88206804b 0x2be24a8be880bb 0x2942059cb19172d) (w 0x25c016413b8bae 0x146c614402d8526 0x9c237413f8bda 0x12ba0abc1af072a))) (q (q (w 0x10dc295435b8b2e 0x203458483bf89de 0xbec56344258cfa 0x202c1db81ab0222) (w 0x1ae439a86f90dae 0x13cc02386c50d82 0x14ac1e683c7004e 0x2d0c30d845508e2)) (q (w 0x90421283cf045a 0x11ec4068bd70a92 0x207c2c78b5b17d2 0x1a82064c67d0192) (w 0x185c4ca422d89be 0x32640b89a50192 0xf1c1e68047076d 0x1a040548b8a876f))))) (q (q (q (q (w 0x198c46088e905fe 0x205418585aa8153 0x2d72212c1e504aa 0x10d403744af8546) (w 0x32043bc82a10176 0x3fc24a88130616 0x3c00a81eb0292 0x202c0f2881900ae)) (q (w 0x1cc093842504aa 0x12bc3cb405780b6 0x208202bc1e100ae 0x257c1a387b5167e) (w 0x208c1478375127e 0x1be3cb8715095e 0x16ac0f0c58112b9 0x1cc12a806f102a))) (q (q (w 0x1cc0f0406f80ae 0x2c00341e180ae 0x9545f488211026 0x1de415082150b4a) (w 0x1bc02b80731902 0x49c24a80fe800f 0x15e00780150236 0x15c00385ab1029)) (q (w 0x524039825503c2 0x195c54c400780de 0x1be153844a80af 0x268207fc23d0a9d) (w 0x10dc5cf41e18986 0x14fc2cd894e84ab 0xe420083a2884b 0x112e20689be8073)))) (q (q (q (w 0x92618782491a49 0x3482128c2510811 0x2304116891904de 0x102633184f518aa) (w 0x76a0f9c07903e5 0x76e24484830c2e 0x1fe2257c64b178d 0x154a259c7f7007e)) (q (w 0x27a43cf439f873e 0x12d643188131102 0x1fdc40389e90f29 0x207c04088128977) (w 0x19241cf44dd9022 0x21bc01f887e873f 0x10041fd825089bf 0x25ea128c405080e))) (q (q (w 0x114c3a444018726 0x11c02289c6880b 0x14d619c8a2a808b 0xf6e1eb83db0a45) (w 0x17240c98b050495 0x45e08b84768a47 0x185c2c78d050d05 0x1dc223bc6130b86)) (q (w 0xe445c1454988ca 0x286c38686c11302 0x158c17643918bc2 0xe4423f82b103be) (w 0x23043a2809d09ea 0x2ec41d687b90b62 0x22ec22b8390813b 0x2741a5869b19ce))))))) (q (q (q (w 0x1ee42d883ad1762 0x17141cb83c6813b 0x77e2d887370822 0x1c340ef83cf16ad) (w 0x26042d8870f0eba 0x23041a8870d0d82 0x16c4086847f0722 0x2b2a1c8c4590f72)) (q (w 0x1aea1cbc98107de 0x24c40ef84110d96 0x1224241845708b2 0x1c24646875d1716) (w 0x2e2a0efc70d0e1e 0x11fe46083cf84de 0x12f22d5c63d126d 0x193449c44bd898e))) (q (q (w 0x7ce2d481f2898f 0x35b22dec64319d9 0x163c5d645d785ee 0x18f63148b988bf3) (w 0x322a061c2490185 0x16c45ab46798236 0x1a362c582c08d0f 0x1412350c2f71a65)) (w 0x5058726 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,144294180105450492389471091393669242175492),(3,98967389003828),(5,1441853),(6,1805979735667294212),(8,139102516093015),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(18,121510062096436),(22,62871669742819338093822097),(23,103366240837765),(28,14228693133),(30,73753035317191154599231637),(31,16979255381),(34,3209985700642640961543),(38,3468379729814993911815),(43,140202632470700),(44,126457663250575),(46,614072665833368191827880370217),(47,140203236565127),(55,130857723240593),(63,968372886065676340),(64,66527433515093),(72,8389492787),(77,74357461319992923332534415),(78,2576175538225112369901911012728876),(79,86321663098964),(80,47153494017794987361312799),(81,810717207863918633),(84,4686036002956072353820),(87,1139527815793680436),(88,140204713099453),(89,31435871780643096209276935),(91,7674561686727914750087),(97,127557309030589),(98,232759024621528827622867386372),(100,76472970616640665281011764),(102,139649050722388),(116,6678478045741919027240),(118,11953940565911451246596),(124,52232909922324),(126,76472380428945836301164596),(127,3984965149812410785837),(132,981897982156111924),(135,14647106643980540108804),(137,1121523316177797284),(139,87421107708039),(142,7932901679850289528979),(143,74357461301979076927676551),(144,7896021713497137275014),(157,139103590645933),(159,140204712845519),(160,1139525066746372232),(161,123159597981865),(162,14647097636781151133702),(165,9371657643955940237345),(167,140204713083111),(169,16711581748),(171,88255274563533723457126437),(177,9372085527155850346583),(183,36573474423075646063583254),(186,53331683172383),(187,12752224442),(190,125906229543069),(194,144293848305536545959385419355543757307908),(200,1148545463832297670),(201,1099008066954502340),(202,544965795038674966),(203,9261364524271848161428),(204,21103644621068987272914609235778748422),(205,1556541),(213,10773132750418941878276),(214,10773348923201055662084),(215,10773348927599370608644),(226,1026906485068472348),(235,1144040757646008425),(237,727940178971566247381821734952),(238,10847144907794660253702),(239,1416267479403036674224540755152299273803382828),(240,8080633258427125235852),(246,36574064813484140019458089),(249,136900540416145),(255,71937727887663422805671988),(256,252230719546728493),(257,110621398517228526578941998),(258,32039855016569794759639046),(259,4685896367175817945126),(261,4021660454836207239213),(264,574473697957081921931403395206),(265,66527366406229),(270,88859811269310238687559699),(272,136354474942549),(273,1806001728584532012),(276,32038784983802034472189980),(277,70126220897294127646212265),(278,13503588686185123004494),(279,572025878461669447),(280,12483674284),(284,127554691580068),(285,32947065759492297493610504),(287,9335151507164830073000),(290,9408650222835268485161),(291,15099961385),(292,12819341489),(293,139103724937380),(294,6510190624),(296,73752924623204366440267917),(298,53331615809567),(305,16980099246),(308,4464494902046164852741),(310,252231819058339855),(315,1148549309371162772),(321,1148538315932745878),(322,12148007057),(324,119860593524790),(325,53500502207759377060143142),(328,124809201172684),(331,936844940431990924),(334,12483698833),(346,1135026966690889852),(349,1148544913942167758),(352,4058752127206894788649),(353,126451958226998),(360,6936768475076586381399),(361,1144050653183541308),(364,103366241058964),(368,4685941425714630418487),(369,124807187701924),(370,11274756136),(372,2066274051777483743252),(378,1035947774888738918),(386,33249297426071185527218198),(387,16980418737),(388,125351507066965),(389,1035926878462746676),(395,139650795937950),(407,12685000861),(408,1436706559140151340),(409,139100905971886),(416,140204712648885),(417,92362802389045),(418,1135011022027219100),(422,69825297080351),(429,127008962699471),(434,9408839379524156366998),(435,140202632143007),(444,80273342496835),(445,60480052568151),(446,1144031413340717084),(448,47834259185671),(449,108311694327940),(450,109411205955716),(451,116008275722372),(452,124804368744580),(456,1416267479735303073689241578301168080881287191),(459,572025879132741702),(460,572025877991931983),(462,11953940565911115702276),(463,71335183677961896652873934),(464,134153170755741),(465,116561924366468),(466,69824827285535),(469,7748474768760792842387),(474,463918595878346759),(475,98531291680774055686422596),(478,117661570228358),(479,8523620431),(480,172883549119423825795300789949117025820692),(487,572025878461538351),(488,139104999874717),(490,15053020595190753755202),(492,112709740839044),(493,1144037465621446861),(494,8389353532),(495,113809252466820),(497,140203236565158),(498,120406322233476),(499,140204511649982),(500,224307217989731),(512,59380608049237),(514,563001636575420442),(516,2576175536713881254364135654137900),(523,38387453479846891496267846),(525,1139536614907355305),(526,139104932896988),(530,1139537714687090857),(531,17114800359),(532,1062963875161890992),(534,33249297426088228964261943),(536,981897982156013608),(537,1040449725315408017),(544,262472305868950137102397882384),(549,468430991934496847),(558,14757823148216879308818),(559,125906632220841),(570,3099179117818564100100),(571,563016480653467693),(575,69827377741871),(581,463926292795285545),(582,628943060128369495348433297449),(583,14462814841979846115358),(587,136905171460193),(590,382843355815911461),(596,999920074226901139),(597,1134994527406293116),(598,68724644683836),(599,1044961022799421613),(600,2150098842696874520912291057254404),(601,1139528367697362984),(602,623986465153411262163460751410),(604,9408852908469007302810),(605,623985859067079834993579933736),(606,1139534415615606868),(611,117110606307475),(612,62568921720526025079791752),(613,92919404068999),(615,17046528094),(617,170158797070203461017491916287379673071620),(621,1135030266232471708),(622,9150548947440507879476),(623,1139547059529613432),(635,123159665344633),(638,12148088989),(639,572004985190408223),(641,2150173131189928875084353894891550),(642,57181383335972),(643,2555846082063747991168796903096350),(652,13503588675189469765710),(657,9335151506615074267348),(666,16980025503),(670,16980418748),(672,1008893737839919200),(674,139654687866964),(676,7933050310181522538548),(678,54407491625811483742887988),(680,851279296895164548),(683,1062977070777794724),(686,11601851321933478112127283614826985679610540244996),(688,4095650118955552137298),(696,1463706163987136516),(697,1044961021859897513),(700,1071984270166769830),(702,17114800357),(705,88859885128365020432220200),(707,572013783833829438),(716,139104663568484),(723,454893802491289620),(725,139104932913321),(726,138550612836476),(731,16980025520),(732,1148516872367800350),(733,1148555359436939483),(734,9335092958717722132648),(738,1639370194458083372),(739,1639378441399271468),(746,1121522215525195945),(747,571987392802971689),(749,1135037413527748780),(753,1648378493358686254),(754,1012671525351600718481382088725),(760,55531914207237),(761,9408884439714182652111),(762,140203236507817),(763,1144045712428351662),(764,544991085953859592),(767,140204243230897),(769,1139536064345866327),(774,1148553159339401373),(794,139104597278894),(798,1139548709937578153),(813,711654512695975969),(815,76170886965428710171607197),(820,572008835830136858),(822,5704925261),(823,37480611392548597035008028),(826,17614319630945116237413140402324873222),(828,7932780075512048377919),(829,11327819770381442509541805058016730126481459658758),(835,4095636594410358423596),(838,4464607518426269147177),(839,17114456223),(840,139104060407996),(841,6936768436039225614374),(842,134152566751389),(848,454896551404675113),(850,139104932896980),(855,140203706269886),(856,837764099362381959),(858,1751936540138848260),(859,1121531005711491109),(860,1769950938648330244),(861,1787965337157812228),(862,9187541525778134745284),(863,1751958533056086060),(864,1823994134176776196),(865,3318039),(866,1842008532686258180),(867,7748447747163028619411),(868,9298167940976408625307),(870,1302685),(871,17114243241),(873,3252501),(876,3252503),(878,140204712984807),(879,3350807),(882,3318043),(883,3350811),(886,17114300588),(887,3318049),(889,3219749),(890,3252517),(891,17114202269),(893,3350821),(895,3252519),(896,9334935305786890158132),(897,3350823),(898,1769972931565568044),(900,1783483730447679532),(901,14499618272979467206722),(902,1819512527466643500),(903,1842030525603495980),(905,14794766178158820032578),(906,17114144925),(908,1148553159809163421),(910,16980222109),(915,3837174995301750325265),(916,792729753027379335),(918,3252549),(920,2150187984959095415146879673450502),(921,3318087),(923,14942340130748496445506),(924,14647120165776485146642),(925,14610298737421724516418),(926,218259904036963),(927,544996034964398118),(928,139100369068205),(929,3837377684775725506565),(931,3187055),(933,2064491),(934,16711999717),(935,80273342496875),(936,756685010740740136),(937,1026900988382969956),(938,954843394345042004),(943,1134987379439861884),(945,3099219652963989602310),(946,1143994578694602878),(948,963850593599782998),(949,80273342496822),(950,1035908187637710950),(951,1008886589873487968),(958,657604719426961424),(963,1035907085978312785),(964,572024227046481959),(969,140200350310545),(973,3984965149812410720297),(984,1148555360644874430),(988,67),(989,711649014467035166),(996,1099004218327802025),(1000,139103590383803),(1001,12617875615),(1002,544994935452770340),(1003,1148557009576632508),(1004,31435797858561011640344612),(1005,77078356169943726322843768),(1006,127004935766152),(1008,97926828761958442332684358),(1009,571993285661066193087746924678),(1010,1026879545892315177),(1011,125906229469331),(1013,4464566959640202780692),(1014,32039670540121858879045636),(1018,31435797858561011640344617),(1025,752135226389880885),(1031,17613609731753707957505723450309787652),(1038,1026907582163992606),(1042,103366240985236),(1043,6936768436039225589782),(1050,6936444176865115275272),(1055,1117012568181407864),(1057,4464503913093844607007),(1059,4686017978109585170463),(1061,270246767659229204),(1063,544968543952085012),(1064,31434691058417988664606756),(1065,70125519875978382674305188),(1066,1035926876180766772),(1068,1116972980930379896),(1070,1148547662855143593),(1072,66526292647977),(1078,860279341807231029),(1086,3837174991453258162181),(1093,3837174995301750185989),(1099,7181320242),(1104,563003285440143392),(1109,125907236135081),(1111,16979927199),(1113,2576128492272046993798201285656620),(1117,56631157776466),(1118,463924093772251215),(1119,815244451958202516),(1120,69827377741886),(1121,572025878461472799),(1123,779213455781740692),(1124,68726725189700),(1125,17114325164),(1126,69825297276990),(1127,108313439240333),(1128,31435871654542306642804758),(1129,56631157776406),(1130,572025878662799391),(1131,131401304367238),(1132,140203706269907),(1133,9076798001593164652694),(1134,4685896367175817945110),(1135,51682885394454),(1136,544969643463712790),(1137,3210012722792375951391),(1138,524934332436987819692409675829),(1139,5839167508),(1140,8523849788),(1141,83021986971678),(1142,92919806812305),(1143,21103644531929143198848045331077283846),(1144,572004987136565279),(1145,135802303979668),(1146,1067452076055625780),(1147,1067469668241670228),(1148,134702322122872),(1149,10810269458237556883522),(1150,12819202207),(1151,495453140528439366),(1152,16980091057),(1153,51682885673030),(1154,3800452665382124576807),(1155,92365419872296),(1156,122106193731488467680346156),(1157,1148544913472061599),(1158,140200350490772),(1159,1139538264443338948),(1160,544965795038658580),(1161,572017632124526614),(1162,9076843046387410395302),(1163,66527634972742),(1164,69825297096763),(1165,81919253839900),(1166,123315119627687931564097602),(1167,126459139006569),(1168,954868135906754644),(1169,1540265),(1170,136905774579798),(1171,140204578291884),(1172,1116974629257904180),(1173,139103590645948),(1174,139104663568468),(1175,1143996227424780340),(1176,262470492037476332793191841836),(1177,382838957433856020),(1178,8412724196295184293984),(1181,17114202271),(1182,1148541610709139598),(1183,11812462749),(1184,1099008066954502308),(1185,105015844151461),(1186,139101979771037),(1187,127554691563656),(1188,126455112474729),(1189,47834460618772),(1190,4464575992129231691817),(1192,46733808001044),(1193,1044934630963486856),(1194,1556649),(1195,572008835561537558),(1196,118207634505758),(1197,1071984266475577509),(1199,16979984541),(1200,12617900199),(1201,2150098843603716459575852614696964),(1202,274854729019115366590001463342),(1203,1148557009711120606),(1204,1918587496001439842308),(1205,1044961020316393641),(1206,270246767659229220),(1207,572010484829143110),(1208,1139531116677685405),(1209,2089141),(1210,11342700701),(1211,279253966913970214),(1212,32040334703961209678766121),(1213,486445941139349572),(1215,31435797804513967284232230),(1216,8523849836),(1217,46734747541533),(1218,454917444138868777),(1219,12752126013),(1220,9335047913926496157736),(1221,130857454665901),(1222,3800484173536549052457),(1223,16712122597),(1224,64683361092535831728144439),(1225,9298230997419579277484),(1226,6778691666),(1227,136905708339381),(1228,15905824890),(1229,4464575966839121977352),(1230,382836758209134612),(1231,12685058222),(1233,12684599418),(1234,1026919676791791668),(1235,1071984268623085677),(1236,125350030385206),(1237,68727664648261),(1238,1040433780048076967),(1239,33249297426074484129325094),(1240,68726725189652),(1241,1639370194458026028),(1242,8389287996),(1243,68725181546556),(1244,3136252768095167610900),(1245,1098977826827509908),(1246,122602459422802),(1248,1148557009711120574),(1249,21104030036374498170841165133007650847),(1250,3800281511003427250198),(1252,8560320698775009263749),(1253,8117526762517597233299),(1254,4612140914978859687977),(1255,562982942528675860),(1256,999903581552361495),(1257,9371909852130196578344),(1258,63475173286816934754680979),(1259,1134993975838171159),(1260,1071984268556165296),(1261,936835043887792261),(1262,47834460495901),(1263,9933226007),(1264,114360551874702),(1265,8117553784115361456276),(1266,631416519255919228697620963369),(1267,3136216739298148761629),(1269,9999917138),(1270,53332622434333),(1271,74357719601440902301991080),(1272,9113547359708362563741),(1273,8191070527389523140750),(1274,67626274054214),(1275,7822131103828367826967),(1276,53332622417937),(1277,139654687866976),(1278,130857454641328),(1279,5839167556),(1280,12685058225),(1281,12752167057),(1282,1540255),(1283,1144039658134085701),(1284,6778708053),(1285,16712106215),(1286,139102516404381),(1287,468429892288282644),(1288,9003038032051542827176),(1289,1482911),(1290,103915996954748),(1291,1148555359906750654),(1292,9003038032051945513128),(1293,314470321470415540720478142508),(1294,468430992404308006),(1295,572025877991710751),(1296,139652406165588),(1297,17114652849),(1298,463926292661051433),(1299,36874525164759746403885085),(1300,46734747770951),(1302,11812569247),(1303,4686035996358533095479),(1304,92367097372725),(1305,56630687973398),(1306,122106119944511073196294188),(1307,103366576668831),(1308,423386199433338911),(1309,9076870067985174544455),(1310,144296673057056455053546659013461293719558),(1311,1433767),(1312,69825297080375),(1313,16980091054),(1314,6778691604),(1315,17114833065),(1316,75564874335441879278280861),(1317,46734747271173),(1318,8117414171977157157012),(1319,140204712960191),(1321,140204511650014),(1322,139105000005820),(1323,495453140528324646),(1324,139102583947318),(1325,9335115478367945072816),(1326,572013783363608598),(1327,140200350449836),(1328,1144052860461187132),(1329,1067447680156934276),(1330,8191210148874180280465),(1331,16980345005),(1332,16980025492),(1333,16040460463),(1334,76775239122697494245392486),(1335,468427692124217361),(1336,1540159),(1337,1031423832416747653),(1338,130855843790957),(1339,3726494533608875917317),(1340,117658348609669),(1341,56631627538470),(1342,140204243271857),(1343,1116985626119446648),(1344,1148553159809269919),(1345,140204578685118),(1347,123707138424884),(1348,9334710100518767632471),(1349,9150539889657476718621),(1350,136351521906729),(1351,136343267483689),(1352,69827377872958),(1353,1148553159809417388),(1354,9261364533069014925476),(1355,9335115476717939490980),(1356,140204243140780),(1357,1135032458745126981),(1358,1144039658134380649),(1359,1026907584580100126),(1360,125352446599222),(1361,1026937271394050132),(1362,1026919679208005684),(1363,1135032458745421929),(1364,17114202287),(1366,860283745827127432),(1367,3800308533151081603113),(1369,563009334029361188),(1370,6936790980428728803396),(1371,9076766473646993752159),(1372,3136252770294392332308),(1373,2150190453584585897409895756611588),(1374,8560320691076750287017),(1375,12617908287),(1376,7822131125818600448055),(1377,69825498669118),(1378,10404368998033204142103),(1379,3800281511003225923606),(1380,53332421115935),(1382,968373436358566035),(1383,1523889),(1384,1076487319165960318),(1385,69825498669088),(1386,1148557007630352543),(1387,1148557008100319422),(1388,105011816611870),(1389,722987208338893936035987955716),(1390,3837386691973973729321),(1391,572017632325591071),(1392,139104933036201),(1393,9408852905719624155286),(1394,9150589481488032718968),(1395,571987942693019695),(1396,463904850171043881),(1397,3209985700644520271879),(1398,1144034165945630846),(1399,140200350449823),(1400,139101979844796),(1401,16912310332),(1402,4612172435777533607964),(1403,38085074311364760010285086),(1404,562982942528675876),(1405,8389099579),(1406,8389091357),(1407,104466222629009),(1408,69827176046639),(1409,1121499673456427156),(1411,968373434143703094),(1412,37480722203628425615786028),(1413,3910970979345934680080),(1414,9150611998933997396054),(1415,58830852235300),(1416,2066283061726054572070),(1417,9335034403677772824780),(1418,8389009453),(1419,563007134804648013),(1421,1148556459484610662),(1424,103915996545052),(1425,3837377684772437008389),(1426,9298163434072474353694),(1427,103365905580191),(1428,1148545463832150192),(1429,139101040255135),(1430,8523702366),(1431,140203236507838),(1432,134702322122836),(1433,1004420922859765790),(1434,572024229395554336),(1435,468427692862652424),(1436,274752016621166630),(1437,140203236565190),(1438,1026940575633997924),(1439,572025878662856735),(1440,105011884277854),(1441,468429892288651341),(1442,11878711312),(1443,262463237855265752723526688774),(1444,1031438677635891369),(1445,574473998380409084107030986807),(1446,69826370822199),(1447,68725181653069),(1448,262474119626695511910847709250),(1449,269902968788186869195566759980),(1450,269902968788186869195566759997),(1452,981902380337037398),(1453,6107603012),(1454,11812585629),(1455,468429891281420293),(1456,31435871591491361164263432),(1457,12752224401),(1458,3837386668883222863919),(1459,9372080983420290474079),(1460,495453140528414807),(1461,76171514154723913533194337),(1462,8744603462786566275220),(1463,122408425186410819356295234),(1464,119688342092277903713206338),(1465,8228216247351033626654),(1467,436900846203306001),(1468,9076798001593969721415),(1469,103912238129220),(1470,815220260151795797),(1471,954862632442249232),(1472,86321730297989),(1474,8389492827),(1475,8080520668436440973452),(1476,74357498236005667501834374),(1477,69827377872990),(1478,4611938249146934599721),(1479,15089670863666976956420),(1480,16845873277),(1481,563007134804754509),(1482,68726255427661),(1485,232759024621416237632183123972),(1486,9408902454111483855017),(1488,990887586070429836),(1489,5172623582532897679568863211520038),(1490,1747456585514975276),(1491,67102983763327300746215558),(1492,69825901322327),(1493,139105000005852),(1495,123706333118504),(1496,468430991934283783),(1497,69827377405981),(1498,32040297805993102333558828),(1499,7010550965365929853073),(1500,1139533859148005463),(1501,562996686424023069),(1502,436896998315253782),(1503,562982392772861988),(1504,6644473876),(1505,140204712829085),(1508,117110606307506),(1509,104465416822906),(1510,1121527164602982497),(1511,6198817630840156389405),(1512,3099179116718851145732),(1514,15906357421),(1516,1040457421158785193),(1517,1139540463198052540),(1518,1144032512986611838),(1520,1008892638194090080),(1521,1071986467445186736),(1522,1148539962515513494),(1523,53332152672285),(1524,1139528365549494324),(1525,1031427680908943508),(1526,140204444647593),(1527,1031423831812767891),(1528,468427692124020744),(1529,1139548161054703789),(1530,139104060407965),(1531,14290925122930981627859247827312091142),(1532,1135000024628928636),(1533,140204712960173),(1534,92918800089233),(1535,549493036112338997),(1536,2150170653798176453410861072367660),(1537,3837174995301750325255),(1538,123709957972125),(1539,855786195460006033),(1540,4612230984222426505236),(1541,1302589),(1542,688320656035441644330211852306),(1543,495453140528062471),(1544,129757943038121),(1545,16980025513),(1546,118209647952019),(1547,127555094257828),(1548,1071986467646464175),(1549,11812577445),(1550,5704417299),(1551,5704687635),(1552,7674768869354344947848),(1553,923334691171475592),(1554,2597141),(1555,1062977070777794597),(1556,1148557009174118615),(1557,11812511903),(1558,114358941221000),(1559,680074333749919782),(1561,10067443733),(1562,68725181480980),(1563,16980582631),(1564,1918587497101152796676),(1565,96765547094110),(1566,53331683303455),(1567,3468379729814993813526),(1568,981901280825409620),(1569,463926290647785513),(1570,391843957598109715),(1571,47834460635158),(1573,2576128490155799620174094440783916),(1574,74357719601440902302277839),(1575,15089819494550180372486),(1576,1556625),(1577,77078097766906256881344662),(1579,68727664451613),(1580,68727664451629),(1581,53332622434321),(1582,563017029335531597),(1583,139104060465309),(1584,14295171158),(1585,562980743304069165),(1586,3210102794784923336711),(1587,1765472083670319150),(1588,6494037633200664150150),(1590,74356870663850611086188639),(1591,5030587289350263811487800436637816),(1592,140200484135007),(1593,69825498177565),(1594,604184865318429938479120285828),(1595,1098994319703179412),(1596,53331682893841),(1597,56631157776469),(1598,8191340761509711290518),(1599,140204712976574),(1600,6509797393),(1602,74357498236005666696560809),(1603,9261373532570748764310),(1604,631423777755100336306609701014),(1606,2576128491667288936085707345477676),(1607,544991085618315332),(1608,572025879535558743),(1609,147019596890410258641206522568857549652012),(1610,16710811732),(1611,1116979029250982008),(1612,463924093771833366),(1613,252559716987521837668862312452),(1614,17614360195764928077432756408097587204),(1615,1144031963700273247),(1616,8412679160296561352741),(1617,1134986279256858705),(1618,2150158272886700134584118252052486),(1619,247607956756593339174915981316),(1620,1148544913941979311),(1621,572017632325853246),(1622,702608274738290709),(1623,1008926177124515936),(1624,262470492037476332790507159556),(1627,33249297426071185527193622),(1628,4685936896273862271023),(1629,626471413061271037147977580700),(1630,3726494533608876089364),(1631,1044931881915957381),(1632,9408979019155319259326),(1633,6936691930377139413132),(1634,16616688734915021052845882554951286790),(1635,139653077254228),(1636,140204712960188),(1637,69824827506767),(1638,125355600846953),(1639,2555846071786624006220452909531158),(1640,1112516666678870180),(1641,119687567288493311217205314),(1642,468430992672546863),(1643,116562259910788),(1644,8264843959346146222133),(1645,11811676221),(1647,32947139744644019507281964),(1648,139104060448925),(1649,46733808017437),(1650,9150296699128104280149),(1651,51682885427219),(1653,12617990309),(1655,12483657887),(1656,9408600666202239434876),(1657,9076870067985174806567),(1658,9076870068535266394151),(1659,12752224431),(1660,76774685463631068784238654),(1661,572025878663061566),(1662,9298203973620308770991),(1663,549493036447842323),(1664,122604070346814),(1665,117661570228361),(1666,468429893160902701),(1667,9999933525),(1669,118208171507848),(1671,4686035998007800537143),(1672,8264843959346011979829),(1673,2150190453584401461496005454520324),(1674,15100870713),(1676,25994340227052891329839108),(1677,9371648620261259493429),(1678,262473513614020486333089488900),(1679,463922444504588319),(1681,69827377856572),(1684,3837386689776091324457),(1685,495453140528382039),(1686,69825498636368),(1689,3726512549656988655657),(1691,12684615805),(1693,572024229798355023),(1694,6778740821),(1695,69825095983130),(1698,37480611392548597034950684),(1699,68726724976693),(1700,16710893622),(1701,468429893093924934),(1703,563017029469773901),(1704,554003234286264358),(1705,311998673333261756619624382494),(1708,9371648620261259255829),(1710,8486074284391222911030),(1711,14905446626656480772125),(1712,270248416993779732),(1714,51683154124822),(1719,16979984551),(1720,3726494533608875991045),(1725,53332622442513),(1731,79171347423286),(1732,423386198426705951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ea115c2250455 0x37c52544bb85ca 0x1617b80048d67 0x612365c7b917ed) (w 0x1624452418586fe 0x2a9417c8aa086ff 0x30c221822b133e 0x247c151837506ee)) (q (w 0x22aa383cd150b02 0xb0a391c1b510a6 0x8c4115830b05f2 0xc3c22184470e46) (w 0xa8c1ba83770186 0x15cc3838d150b02 0x11ec3838d150b02 0x8e2115c08108ce))) (q (q (w 0x12bc0dc845f135a 0xe1459d42398a7e 0x2bb400c80170026 0x15dc13989ee861f) (w 0x19dc2dd42738c12 0x12be2b08b8a88bf 0x111c187858f1679 0x179c22f898b0886)) (q (w 0x214a187c6970b02 0x22ac0da860f088e 0x252448f829b0b9a 0x2d2214dc581061e) (w 0xbd4187c4470546 0x2044a4891f0426 0xaec51189928427 0x143c28482130bce)))) (q (q (q (w 0xa6c2c0803f08f6 0x249a109c4670102 0x294c3578ccd1952 0xbd2284c5e70bea) (w 0x232c35742f58b12 0x204233829b0426 0x15862c487a48a1f 0x204233829b1195)) (q (w 0x12de25b85368ae7 0x12fc48880dd0ac1 0x154c2fd84b70972 0x6e40dd830b0746) (w 0x247c4a48581033a 0x143c2f682f50586 0x18b4315861f0a12 0x119c14d85731526))) (q (q (w 0x84217ac0810426 0xe8c01985fd001e 0x18ac17a8cd10aaa 0x16042b98a930c3e) (w 0x84c284891f1292 0x17bc04084670536 0xc3c48f40338a1e 0x84c28489490066)) (q (w 0xce04084670536 0x84644b8b510c39 0x192c5ec81b918e9 0x6644a542138a7e) (w 0xaac38185e5043a 0x6662288ccb0f72 0x1fba14dc595100d 0x16543f842f59426))))) (q (q (q (q (w 0x260462c85c4861f 0x12de3318c4f0eba 0x1a1435a82431749 0x198c06d80d51302) (w 0x12e427e87a28973 0x353c66684b7154a 0x2a9c0198a9d0cc6 0x2042c78849007e)) (q (w 0xf5427a822c897f 0x12fc47344fd8ece 0x12fc1c08aa0897f 0x1a1225fc4510102) (w 0x1dc109880b057e 0x11b423380d1024e 0x311c08080810b02 0xe6424184f50422))) (q (q (w 0x150c2af86631a9e 0x2041878451097e 0x11441d783811076 0x1f3a004c0090066) (w 0x2eec47187af12ea 0xa8c1ba8823068e 0x1604404883b0472 0x16541158033097e)) (q (w 0x8e440542138102 0x160447384b7061e 0x353c04087b90a86 0x25d43da430f8cc6) (w 0x239c25c84b70f2e 0x1ee42a185810472 0xc3c50f86631a9e 0x84c25f80090102)))) (q (q (q (w 0x239c25b82f48973 0xc3c50f84b90f66 0x165410986631a9e 0x12fc3dc80090a86) (w 0x247427e40098102 0x3744ba87ac8427 0x664109838d1296 0x22b42af82391042)) (q (w 0x23c43e6859510b6 0xe0401988b91996 0x12fc14d88390456 0x2422880810b02) (w 0x132c3b64009807e 0x344185801d0fce 0x1f1447381990d8a 0x252450f8381043a))) (q (q (w 0x84c381891f0b2a 0x227c3318d4f109a 0xfc1bf84510732 0x2042c4800903ae) (w 0x204161822b0066 0x9044b640098012 0x265a00ec3231a46 0xfc43340338b52)) (q (w 0x8ae58881f48333 0x286c13784110d0d 0xbd64608b8b0a56 0xbba185ca311775) (w 0xb62180c30105fe 0x2a5452a430f81ea 0x9ca1c0c6430b92 0x19640e081b919ae)))))) (q (q (q (q (q (w 0x165c0c989410a7e 0x4443442738c96 0x104c11744b7807e 0x10442078b8a845f) (w 0x7617c801c8973 0x12fe40380110fed 0x132e133826f0add 0x3b61e580ed0791)) (q (w 0x126443880091101 0x2a6c1e644f5893e 0x142615589e689fb 0x744468450f8632) (w 0x2445a45378b16 0x39c3af45738946 0x15cc11045bb81ea 0x223c2f38bcc8443))) (q (q (w 0x226a2f2c2210ae6 0x179640385e50b26 0x17942fac58d1149 0x164c40345e5900e) (w 0x17ec3a6889a8bf7 0x17d640385f50442 0xe8c00783bd1711 0x22e41a5855c8747)) (q (w 0xaac4568ae90afa 0x6840d1889b033e 0xed4563810510b6 0x201c11084510556) (w 0x25b21dac8210686 0xbc41dec9d71816 0xaac1a1880703a2 0x2daa1dac3b51042)))) (q (q (q (w 0x15cc44784e109d6 0xef4242455d8442 0xed4452855d08a2 0xe8a1dec8210686) (w 0x250408985e907fe 0x68c44d8bcd0a7e 0x16741de819d0d6e 0x20841da88a50ca2)) (q (w 0x15cc447846708f6 0x282a089c8070442 0x88432e811311f2 0x17d450e43a3914a) (w 0xe8e40383a303a2 0xe8c1dac4eb0b59 0x20e42b9888f0226 0x30c21a852c8227))) (q (q (w 0x16a4151895506ee 0x223c27582210226 0x275c5de40c38ae6 0x22e4151893b0f9a) (w 0x44c2b9888f0186 0x44c2d482208187 0xe8c47682168747 0x1f343c680790542)) (q (w 0x44c0618189031a 0x1e321d1c573111e 0x1f3451f818b03e6 0x223c151897516ba) (w 0x30c11081130ae6 0x14c2061c3a30f5a 0x1e34651818d076a 0x25c1ed81868227))))) (q (q (q (q (w 0xe943e6802d11fa 0x11ec21a89731172 0x23f4532402d942a 0x14ac27084ed0f9a) (w 0x26ec50a8839005a 0x1c43af82b9098e 0x223c093811300ea 0x30c598887109ea)) (q (w 0x128445a402d8f5a 0x30c438802d03e7 0x1e346518c78805b 0x223c14287ad0443) (w 0x3e007847b0242 0xa7405a809714f1 0xcb401b811308f6 0x3c16e82df142a))) (q (q (w 0x48c3d680c31662 0x3e27a888f005a 0x20e44b983a51171 0xb400784ab0f9a) (w 0x3e061887103e6 0x2442016c0430089 0x11617c896d168e 0x44e03a80710ebd)) (q (w 0x48608d81150ebd 0x22920f9c49f111d 0x7242ee896f1476 0xbb465588cd0b0e) (w 0x22e41d084eb068e 0x18bc154863712e6 0x3c403869505f6 0x149c32680f70286)))) (q (q (q (w 0x220425088b503e6 0xdfa007c839092a 0x7ce2c08aa70472 0x22e211cc62518ed) (w 0x1f9c27e43a18d9e 0x18c03c8bf91946 0x7ce007887103e6 0x1f345b389ed1641)) (q (w 0x1a5c0f981270232 0x21c406188810742 0xb6424c888f001e 0x3c43880c31102) (w 0x4840f981268743 0x3c43880c31102 0x223a0f9c3a1036e 0x22d20f9c1f309ea))) (q (q (w 0x22040f983a18936 0x7ce00788710186 0x81622984550409 0x22e44f58471077e) (w 0x10424c888f12e6 0x34407a80e70ebe 0x30c44088ad03e6 0x11b20f9c00f10e2)) (q (w 0x23f2102c471040a 0x2c840c382d9037e 0x2a6c0c684e116ce 0x328c53785330a56) (w 0x49c089804f0f1a 0x22b41df820501a2 0x22e40f9829b100e 0x220408d8041002a))))))) (q (q (q (q (q (q (w 0x5600788710186 0x54027c499111d 0x3c43880c31102 0x17e42cb889a802b) (w 0x14fc44d43a380c6 0x17741d185f90aee 0x18c06188810cb2 0x49c018875e8747)) (q (w 0x223c5b38119159a 0x1eb459082d90932 0x3c43880c31102 0x8821dac0150b76) (w 0x13c1da8b67050a 0x3c43880c31102 0xed61a988dc8443 0xef608081190f9a))) (q (q (w 0x22941d184150e61 0x7240e881cf0cda 0x2b0c10388cd0747 0x216c456835315be) (w 0x1a8a1edc2fb0186 0x2b0c10388cd0746 0xbec061885b115a 0x7dc11a81f88747)) (q (w 0x55406d86bb039e 0x4c4118829700fa 0x1c4c49886e30466 0x114c334407d8e76) (w 0x2bfc18c807d0252 0x1b1c566813d0f5a 0x10ec08980bf08ca 0xefc29584351946)))) (q (q (q (w 0x1f341d1834706a2 0x49c447806307b6 0x88452083bd09ea 0x30c440885b115a) (w 0x22e414d800f10e2 0x201c17d80150b76 0xe844b9883903e6 0x3c43880c31102)) (q (w 0x7441f188a4801f 0x1d0c3f640158392 0x1f62c986171726 0xf5462586df1819) (w 0x4a630d845308aa 0x4c62e18d051a45 0x14bc474814d0151 0x11fa054c4eb1a7e))) (q (q (w 0x624299413d89d6 0x2be057881e829b 0x17742f3837b1031 0x7ce1d48b3682ab) (w 0x69429c8cf303ed 0x24c2110c5930be2 0xf8426b429b89e2 0x138c29743a187ae)) (q (w 0xf542e28b848747 0x1ac5af43bd8eba 0x1ac1d3822087b7 0x1a5c051422187b6) (w 0xf6e21b85308147 0x11c440b838b1155 0x112c1ea43ff948a 0x97c132856e8897))))) (q (q (q (q (w 0x14ac1f7868088ff 0xf3421d81288957 0x67454b838b08d6 0x16544cd81f7046a) (w 0x944084423583a2 0x1de404b84c9016a 0x23f411a806300da 0x203440d87b50232)) (q (w 0x20443f78a8d1016 0x190c23d8153103e 0x13cc02e40b58276 0x206469d80b506a6) (w 0x18d431886610ce6 0xc1c4958bab0b7a 0x202c06486430b92 0x1fbc40880a31046))) (q (q (w 0x35468c405d82a6 0x81465b887d1872 0x206456f8c0f03a2 0xefc30585230bba) (w 0x9432185c9060e 0x206c2ca805d0192 0x28c411880b101a 0x207c3f78a8d1022)) (q (w 0x1a12012c47b02a6 0x23543da86631816 0x28c411880b1042 0x2e2a02ec8151022) (w 0x9402e40a396de 0x1372012c8150fde 0x207c3f780250b2a 0x1154606402582a6)))) (q (q (q (w 0xac0fd405d8c36 0x339c2b840238046 0x13a43f0802d00d6 0x1a32016c3a903e6) (w 0x1abc40c88550bba 0x1ed434783630576 0x207c40584e109da 0x215205ac81302a6)) (q (w 0xaea09dc3a71676 0x2b743da88190d1e 0x120c24486170216 0x1fbc40580b50276) (w 0x205c24a88131046 0x19844d18aee816b 0x202c1228363142e 0x11dc4b1413b8fde))) (q (q (w 0x30fc2428ce70692 0x1ed408584ed02de 0x206432a82210276 0x204c05a81550916) (w 0x94406881b092a 0x2a344058815103e 0x2d641181530fde 0x12241c881310059)) (q (w 0x332c1d484370c2e 0x29042558d2912ca 0x13ac09e8c910152 0x2d424a86631026) (w 0x2054405880d1036 0x119c0a987ef151a 0x54c057402d804a 0x20842ca802c815f)))))) (q (q (q (q (q (w 0x207c3f78025015e 0xb64aa802582a6 0x150c521828103fd 0x205441080c906ee) (w 0x2692057c0250546 0x10fc1e6838b1156 0x49c5fe80630ef2 0x46447e83ff01a2)) (q (w 0xb405788d50f6a 0x12544088815004a 0xfd45a4402d9016 0x2be15188ab0e46) (w 0x202c05788fd0a99 0x198c5e58025102a 0x941518581092a 0x54c40f802d154a))) (q (q (w 0x1c041fa8c10815f 0x2bc41088f501fa 0xb42c0858f0b12 0x12540128153103e) (w 0x2be4828a1c805b 0x20540168d2d1025 0x32440578965086e 0x230405483510956)) (q (w 0x198c275880d1036 0x207c5f488211016 0x2054016881302a6 0x17744cc8608816b) (w 0xa8c21a86631922 0x204c5f488210b02 0x2d40128815005a 0x204c6968153103e)))) (q (q (q (w 0x1e5a016c815005a 0x2f9c3cb40b58e2a 0x208c01287150b72 0x2d2064c815005a) (w 0x208c012852f0312 0x942dc8815005a 0x9205ac02d1046 0x3f601688230e2a)) (q (w 0x10ac04a85490925 0x138401688230cae 0x324409807f016a 0x3f607e8796812b) (w 0xa0a098c25914c5 0xb4411810900b2 0x15a084c0c91026 0x4c45ce81090112))) (q (q (w 0x13840168823012a 0x204c07e8149016a 0xa9405e89e10192 0x49a044c02500f2) (w 0x1e405e8089006a 0x2ca201ac025054a 0x14ca044c2a30b3e 0x205401a8779087e)) (q (w 0xd421a8532806b 0x6cc6344035902a 0x89401a807f00ee 0x9400382a300ae) (w 0x324409802d1046 0x16e2003c0b509c2 0x205438a87970312 0x1c0168823004a))))) (q (q (q (q (w 0x2a1a012c49f000f 0x207c01288110012 0x7a2003c00702a6 0x96107821700a6) (w 0x312a016c42b00b1 0x233434e83210822 0x184c22983ed109e 0x14ac06e898308e2)) (q (w 0x2ec1fd808e806b 0x14e1128293155a 0x1661b88a0106e9 0x16dc60983071421) (w 0x264a03fc6470672 0x16a40a185d514d6 0x264a047c2a30946 0x25619a82a312d6))) (q (q (w 0x2df4431849f0285 0xa0404a85a510ee 0xcd4047887f06ea 0x1fc0078923133e) (w 0x72c115408f8546 0x2d64b98006812b 0x27ba064c0dd1811 0x19542f3853f0b2e)) (q (w 0x4264cf800681fb 0x1e7c06e849f10c5 0xc6419f884f0263 0x2abc43c413b9056) (w 0x2f6c1b98523068e 0x190c2e483071256 0x54e09d882b05f2 0x556322819707a1)))) (q (q (q (w 0xe2c0aa839310c5 0x133467085bf0f36 0x2c3465e80d10262 0x19743fc815310ee) (w 0x248c41582ab05f2 0x1fc00341318276 0x4ee19c800680ff 0x19ac158834b0619)) (q (w 0x556008819882a7 0xcba0b7c4c313c5 0xcba0acc159176e 0xacc258419786be) (w 0x220406188708333 0x7fe4d984708367 0x312a115ca1b0d0d 0x198c00e88c10956))) (q (q (w 0x7545b28270846b 0x9161a8826d0bc2 0x3272128c31d15f5 0xbe447082f104ce) (w 0x10bc0bf42598556 0xabc67f42938306 0xabe20185da854b 0xac6441800910e5)) (q (w 0x310219cc38b184d 0x21a21c8cb590012 0x1a1a1e8c8790012 0x114c5a943ed845e) (w 0x68c23684711356 0x26c4342899d0486 0xc9461a43f58cc6 0xbd40b6840487f7)))))))) (q (q (q (q (q (q (q (w 0x230448c852f0956 0x2604121866309e6 0x348c12082ce87ff 0xcbc52642cf8646) (w 0xbd2201c295159e 0xc9c18f80a90956 0xc3a054c66311d2 0x16fc4c041bd837a)) (q (w 0xc3e25b887885eb 0x21da18fcbb910e9 0x95c5b6415582aa 0x2eaa208c8c70aaa) (w 0x1096212863d0a46 0x1e7a217c49b1055 0x11ba23bc79d007e 0x20a2258c9850c2e))) (q (q (w 0x1d34417842f1412 0x256c4c9442f8942 0x12c61c984b0896f 0x131e2f483b90af1) (w 0x13262d08651132d 0x11443a689951139 0x16744cb44cd9106 0x1b240af44dd8ca2)) (q (w 0x133624d84cc89eb 0x359212bc2570bb5 0x2f344c944e389c6 0x13f62ce82250bd6) (w 0x1222266c4cd0a89 0x38a1d7c10d075e 0x230c3de421d843a 0x109c26684eb12ea)))) (q (q (q (w 0x21942d5887110c6 0x14e624d842f0946 0x13342648bb3000d 0x21c429c879d084e) (w 0x1e7a264c4a10b56 0x1c27e8b5d1766 0x133468789970546 0x6cc2178651084e)) (q (w 0x168426484670b56 0x14e6251887489fb 0x1c1bb865f1a21 0x128c4cb82a3131e) (w 0x11442d085ab0ca2 0x132627e85390992 0xbbc17680490d95 0x126c26444fd8556))) (q (q (w 0x126c50488748993 0x14e44c788848a73 0x219229cc4a30ca2 0x14e42a2c4a30942) (w 0xbbc0cc82f28a73 0x341464941998f72 0x25457586748a93 0x15360d182ab0f72)) (q (w 0x134e3dc832309a5 0xd0c2a64555858e 0x128461b88708abb 0x15ce06e84b08ae3) (w 0x15c42338c370365 0x264426645718936 0x15cc3cf84270d9a 0x1374003874d10ee))))) (q (q (q (q (w 0x132421787f910c6 0x10be250849b0a72 0x125c26685dd1921 0x15c42178539084e) (w 0x35c06f84d2884f 0x125e5818006885f 0xf52264c3930fed 0x18642f8443d887a)) (q (w 0xbc20ccc2ef0332 0x1a0a266c2ab0aaa 0x1a105c3230416 0x14542184337866e) (w 0x1ff426489fe89bb 0x1fe4250898f0fee 0x1fe229cc49b0c9e 0x31443bb45558936))) (q (q (w 0x23041a3852f031a 0x126c29c880913a6 0x15522b8c7950ff6 0x15562a188070c06) (w 0x201c2aa849b0965 0x108c4c486a48aab 0x1724183860f0c0e 0x15543fe85a3083a)) (q (w 0x23543f8441d900e 0x202436687b30aab 0x1fec20e85710a72 0x147c5e7441d8946) (w 0x15c61a388e08a73 0x1aec66285c10e75 0x199406980d918ca 0x1a1442786890c26)))) (q (q (q (w 0x15ce155832518c6 0x15cc34286131179 0x10344fa4587864a 0x167619285730d0a) (w 0xc2e2f2830b0169 0x14e22c3c5870169 0x119c29384a509c2 0xc2c0404539883a)) (q (w 0x107440287f90966 0x29143fe430b88ce 0xaac25d80dd17f6 0x119c0a48973000e) (w 0xc2e29c830b00ae 0x200417287f30b0d 0xc2c20e8805097e 0x1ffc511893a8977))) (q (q (w 0x1fe45f387b30976 0x202418587f7092a 0x131409f84308617 0x12ee5e184b309aa) (w 0x17442e784dd1531 0xcfc25d8691027e 0x12ce5e184b30cae 0x1e5402b829f0ded)) (q (w 0x10dc65282048977 0x14bc295816b080a 0x41c1f588010fe6 0x5ac24a87f682d7) (w 0x10dc39b416b8862 0x318c0b6870d080a 0x12543fb852f0a56 0x5ac4708349069e)))))) (q (q (q (q (q (w 0x1fcc4b980070556 0x12cc403880105ca 0x10c41f5841d100a 0x13761538c2082d7) (w 0x146c28a816b0f65 0x1e5425d84e10a3e 0x5d40b988e082d7 0x2024185816a8977)) (q (w 0x1fcc68f8a3c82d7 0x184c1a784ab1002 0x138c2448c3f05de 0x42c46f804d090a) (w 0xb94259880709da 0x161e14f8aee8a73 0x29242d0cacf15dd 0xd9c314862f065e))) (q (q (w 0x1ecc1b184e10e32 0x20240b587f90a72 0x29d21b3c30b0f2a 0xc6419786890bde) (w 0x10fc3bb8793054e 0x201c1b3852b086a 0x1fe429c87b30966 0x2024185879502d6)) (q (w 0x119c483816b8fe2 0xd9e0048bae8617 0x201418584b38fee 0x5ae0b587fb083a) (w 0x24c2185c3ff11d1 0xd540b684b9080a 0x14bc29584ab0486 0x198c4c088c10d0a)))) (q (q (q (w 0xdc20b6c4f3069a 0x1a1aac3751202 0x151c23843ff94d2 0x12e4277852a8a73) (w 0x16b624c87fa8b57 0x16e64a4835b1999 0x16ee3fb80810ff1 0xe5c3428b551301)) (q (w 0x16f627784e50cc6 0x20122eac081097d 0x160a2f2c7ff084e 0x160e38589650dfa) (w 0x1aaa2fac41d1009 0x2a022fdc5ef1832 0x13a41ed45fd8a3e 0x3c6078800687b7))) (q (q (w 0x82a15cc2b9000d 0x21c5d0420b8c36 0x594124817e8c07 0x2e4028829d026a) (w 0x3ac3a88093016e 0x21c14b860301f6 0x22b4008886a80a3 0x2de29a81628127)) (q (w 0x1ef4433810b0331 0x232c1b18a4f0466 0x19f40498c7f068e 0x2e617d80810022) (w 0x23340e58ccb0d0d 0x13ac6558a41040e 0x8cc1a382fb0abe 0xe943de835511fa))))) (q (q (q (q (w 0x20400880b910e6 0x21cc1d287bd016e 0x2de04080110172 0x19f405b8a470ba9) (w 0x2dc45785d48173 0x21cc1d287bd0cfa 0x2de04080110172 0x21a424589230ba9)) (q (w 0xcfc67088f7016e 0xfc23d867d08ee 0x3ae2cd8abc8173 0x1a07dc1b1000d) (w 0xb6c00341638d2a 0x66616f800682cb 0x1a0d8c2dd000d 0xcd40034249865a))) (q (q (w 0x3de07b8006853b 0x1a16cc2d9000d 0x3d400340e781ce 0xb6e320800681eb) (w 0x1a16ec647000d 0x192c00342df8c9a 0xb5e16b8006865b 0x1a0dbc1b7000d)) (q (w 0xadc00342d585aa 0x6e60dc8006856f 0x1a0dfc1bf000d 0xaf40e141c18382) (w 0x71e15e81c68387 0x1a19ac953000d 0x1d04003402f805e 0xcce19980068bab)))) (q (q (q (w 0x1a301ca73000d 0xb8c003463d9406 0xd1615e834485c7 0x1a320ca19000d) (w 0x2fbc0034647956a 0x193658380068c97 0x1a328cb7f000d 0xd040034285850a)) (q (w 0x3a607480068683 0x1a32fcbeb000d 0x30540034665904a 0x19ce3f380068cd3) (w 0x1a0a1c143000d 0x16dc003467596fa 0x1a0e48680068b6f 0x1a13bc277000d))) (q (q (w 0x23cc003417d82fa 0x1a5645f80068d23 0x1a35bcbc9000d 0xaf42a846c79426) (w 0x14d629a80068aa3 0x12d2019c033000d 0x9cc00342bd857a 0x3e007800684e7)) (q (w 0x1a11cc239000d 0x23c003405980b2 0x6f60de8006811f 0x29da003c0eb000d) (w 0x21a2075c39b12a2 0x24821cdc86f084e 0x12d643187bd074a 0x1b2643f8ce5116d))))))) (q (q (q (q (q (q (w 0x244408181a109a5 0x1b2e4708977109e 0x1fa07ec0fd10f1 0xbe404741318262) (w 0x2382367cd151056 0x268c1bb46df86a6 0x1c5415886630546 0x6cc04782ab057a)) (q (w 0x1b8e367882b0262 0x210443d867516a5 0x1a7c20c86850486 0x230427c89810cc6) (w 0x1c0643181310366 0x5cc05581f1014d 0x186c17782ed02f2 0x1c045a78c5d07e6))) (q (q (w 0x230437187f91056 0x1a7c2ee806f0f02 0x218c4c085bf0cc6 0x1be09881b30d9e) (w 0xc640378a050f7d 0x4c40d986630d0a 0x25dc21783f480df 0x1a7c460841900de)) (q (w 0x1fe4415884110f6 0x6cc33186850dc6 0x29c436788630262 0x6cc33186850632) (w 0x8bc1e5406f8262 0x6fc37640a78972 0x2ae196853f0ab6 0xe2c055839310ed)))) (q (q (q (w 0x16fc03782b110c6 0x5e606886828157 0x74443c80ab08e2 0x2bf418e8b3915ea) (w 0x4c40d9821b043e 0x1fe436788631056 0xc6403782b10dc6 0x115406d896283e3)) (q (w 0x8a4055846b08e2 0xc64431884110f6 0x21e40e5824303e2 0x1b8c3fc882b03a2) (w 0x1b2c02e846c8157 0x4c40d980ab085e 0x1c3436186cf10c6 0x20ac37187f90396))) (q (q (w 0x1760f8824310f6 0xbb430d817908d9 0x218c415805d12ee 0xc6403782b10d9e) (w 0xbb4217868280bb 0x1744d8809101a2 0x20ac09881b310f6 0x1b8c3fc86cf10c6)) (q (w 0x17618c806f0562 0x1bc048c0b50561 0x36e57d89628157 0x213c06f80d7171a) (w 0x17405582ab12ee 0x4c40d9884110f6 0x1fe436788631056 0x9dc50b405d8dc6))))) (q (q (q (q (w 0x11b40e880d110f2 0x1854330861305e2 0x20ac09881b30d0a 0x1b8c3fc86cf10c6) (w 0x1741a3806f0562 0x2e3406d82f082f3 0xaac42780df01ae 0x6cc420887b02f2)) (q (w 0x1b3c431882b0262 0xd1c0cd86e30ff2 0xa2c1ba40db80ba 0xd241a7870c82f3) (w 0x3436086db0222 0xd9460388d683e3 0x144c49e86af17ca 0x40402081070f7e))) (q (q (w 0x35c065846c84ef 0x32e43180ab01b6 0x9dc065826903e1 0xb9c05582bd171a) (w 0xac402e834701b6 0x20ac37187f900de 0x6cc431884110f6 0x140a02ec6cf0262)) (q (w 0x127c02e406f81f2 0x32e47488828157 0x21d206dc34b11dd 0x128c43f40f98156) (w 0x9de43a80f90263 0xa2e2bb89fd0521 0xa46008803f0f79 0x14aa173c2f90ae5)))) (q (q (q (w 0x16d417384e90b3a 0xc9417c87b90d0a 0x1ef401f87be85cf 0x258c60186c086cb) (w 0x10be33189c287e7 0x2b72274c4a310dd 0xeb4281c2ed0c32 0x1fda2b9c1d10b16)) (q (w 0x2a8c2ca8643084a 0x218c05b88690736 0x2a4205bc39b10d2 0xa9c37b44259896) (w 0x6243bf879d0b3b 0x2dcc432852f0316 0x21cc02b84e10a16 0x19dc28a86a88d07))) (q (q (w 0x42c64c46a98cae 0xe6c4378545192a 0x21bc23d8c948a8b 0x122449d89f68d87) (w 0x1ef2365c7b109c2 0xeb436583630a8a 0x188441486c310c6 0x21cc1cd82a317da)) (q (w 0x22bc148454590de 0x1b0e0088a588523 0x30a365c49510c9 0x18bc0cc40c3807e) (w 0x2cc0f846cf8c3e 0x186c22a82f105da 0x140e0e885028dc7 0x1412376cc5b0f15)))))) (q (q (q (q (q (w 0x41c17847018b26 0x67c11d4703839e 0x1c1e5b7852e8477 0x13cc389c49f10e9) (w 0x2c9c3df83531182 0x8c403f82951102 0x6c40df82b71056 0x220c07b864905b2)) (q (w 0x2d40654723816a 0x1c8c09d88810632 0xd545958a048197 0x1cc64c7887e8e47) (w 0xa8c5ae8cfd12a9 0x9660b80248e83 0x16a43a08ce30f3d 0x19f464a8393011e))) (q (q (w 0x1cc43a0c87f10ee 0x1cc457088808e63 0x32fc0e3473190fe 0x1a9418b8d6f004a) (w 0x12841aa82a30b52 0x193c21388af011e 0x264218bc87f0e62 0x943a081b511fa)) (q (w 0x109c15185a912aa 0x20ac492813110ea 0xc5c440887f0e62 0x21e4574807e804b) (w 0x21fc01287f9084e 0x28144c88882862f 0x4c443a882b016a 0x20aa327c07f1102)))) (q (q (q (w 0x23f444187bf11aa 0x21d402c888106c2 0xa74084807f0262 0xd1c1aa40598c9e) (w 0xc5e41583170c9f 0x20aa398cc9510fd 0x37419289cf0686 0x1d0418b88808e83)) (q (w 0x16601280590e62 0xadc18bcacf06ed 0xb6e16d8163066e 0xa1c15387270f01) (w 0x220a393c1d10b1a 0x257c37b888111aa 0x1efc16d83430e4e 0x109c43c86cd1056))) (q (q (w 0x943fc813110ea 0x9602c879f10fe 0x16618e86670619 0x328216dc35d062d) (w 0xaf44888a4717f6 0xbe4155886301ba 0x16215ec79f004a 0x293c4b188810256)) (q (w 0x40c0228ca10342 0x25dc47087030396 0xd1c420887b0ff2 0xd8c3df88cb0466) (w 0x16601282f90556 0x19742c580fd1619 0x1643cf40fd8ff2 0xd8416d81090676))))) (q (q (q (q (w 0x320443a40599196 0x83403c849f0f02 0xaf402c89770392 0xdac12782f90f3e) (w 0xd8416d81090676 0x16601283471196 0xbe4135826f12ed 0x220c02c89548257)) (q (w 0x6540808178849f 0x21e442781d101a2 0xa54511831901fa 0xbec02c837506e2) (w 0x93c44180250ff2 0x13da02cc883016a 0x32e01280cb00ba 0x3f6415869700b1))) (q (q (w 0x5e63cc83251071 0x12fa127c4eb1225 0x2ecc05442bd8186 0x20040b5849f0ff6) (w 0xb6e15e87950fe6 0xb6a186c0470d89 0x1fec0b584eb0292 0xadc0bb42db893e)) (q (w 0xb6c3ca8163066e 0x5ac27588c1068e 0xb7c24f87fb057a 0x1344224805082c7) (w 0xb6e34b816a80a3 0x25942c480af0b05 0xc5e21f8d2c815f 0xd7624f87fb1012)))) (q (q (q (w 0x5bc0f0810102b1 0x102c1d484310912 0xc0c343415981e6 0x34fc45d8c590d0a) (w 0x1440ac80af08ae 0x32440b187f31002 0xd1c33184ab027a 0xaf424f87fb1182)) (q (w 0x1fec23d89d31012 0xb6c1ae8777093e 0x15540b540518f2a 0x1fec15e80510f66) (w 0x2ecc0b54051893e 0x14615e816300a2 0x1afc5b783cf1585 0xefc3ab875b16a6))) (q (q (w 0x13cc1a640af8b8a 0x14424a87f882b3 0x12642dd40518bea 0x2014028855f1292) (w 0xd43f84163883a 0x2fd449587950276 0x1fdc3f988010b92 0x5be20e880500a2)) (q (w 0x12ac17f8243015d 0x198c46086851302 0x7840b7880683c3 0x20040b1816f8ff6) (w 0x24c20b1c5430fe6 0x58c0b542bd87ba 0x201402884b282c7 0x5bc0b187ff084e))))))))) (q (q (q (q (q (q (q (q (w 0x5ac2a187f31002 0x186c617818682c7 0x1fc459c89310cda 0x200412e835f04f6) (w 0x198c34282430fe6 0x1fdc172816b1302 0x15dc4f781c900a2 0x278c3ca416f8a7e)) (q (w 0xd6c06881510862 0xfac450838d08e2 0x5bc2ee8a911896 0x1a1418c82430fe2) (w 0x139427789810f66 0x201c0b584f30cc6 0x58c27087f31002 0x5be02887f70cb2))) (q (q (w 0x16b40b78643047d 0x19845d5416f8b2e 0x8fe548869f100e 0x178411f83510fe1) (w 0xf1a11fc16f0ffe 0x1fc213dc38d0876 0x374499430389fa 0x1e5418c813b069b)) (q (w 0x1fdc1728bf51256 0x25a21aec5c900a2 0x54400f86c1146a 0x317412683cd08aa) (w 0x8145a9838d0876 0x16f44c083b10486 0x162427284ef0d0a 0x201c2d6835f8cc6)))) (q (q (q (w 0x1074402823f06ba 0x1443fb87f31002 0x5bc3ff81630a86 0x2c0412f8d5082df) (w 0x5be0b7816a847f 0x243fd84eb02d5 0x1fdc0b787f902c6 0x20120b1c5f500a2)) (q (w 0x1443fb841d06ce 0xd76020820482df 0x1fdc40080d101d2 0xe3447d40e980a2) (w 0xd9e01581ad08a6 0x1264bb804911c1 0x11c463e83470605 0xfac1c6811909ae))) (q (q (w 0x2bc27084eb13a6 0x90c18e87b303c2 0x1a5c474898102da 0x1fcc172880102d6) (w 0x58c26d87f70a86 0x5bc3fd867d00a2 0xe41fe84f4815f 0x28dc3d9430389b6)) (q (w 0xb640b682b7037e 0x3c40b5833702fa 0x1fdc3f98801015e 0x19f4028816309b6) (w 0x812057c16f0ff6 0x1243f8436b828a 0x1fcc4008b7106d6 0x131426a84310816))))) (q (q (q (q (w 0x58c29580af100e 0x1443fb82e5100a 0xb6c404816f0ff6 0x159c4bb87f0879f) (w 0x14ac34d83cf04f6 0x5bc3fd88050b72 0x1ffc16d880905ca 0x131426a843106b6)) (q (w 0x30c3fc880702c6 0xf3e02887f7015e 0x276c08c89f30ea1 0x1ecc1b580990082) (w 0x200427084f316e2 0x102c02887f70fe6 0x10fc3bb843b086a 0x10d4183860a87fb))) (q (q (w 0x201c2e485dd079e 0x28a42b443cf815e 0xff434e86110c26 0x2dc21fec0510fee) (w 0x19b423683b1028a 0x12ce30886130ad2 0xa4c0ad813502ed 0x131426a84310232)) (q (w 0xd1c29584f30f66 0xff429584b30d3e 0x200440285b9079e 0x1ffc0b787fb0fe6) (w 0x131426a843106b6 0x30c3fc880702c6 0x202402887f7015e 0xd9a0adc41d05b6)))) (q (q (q (w 0x8f44c18471077e 0x1e5406e899d1266 0x1fcc172880102b6 0x1fdc0b787fb0a86) (w 0x56e16d880900a2 0x1ecc0578723100d 0x20240b787fb18e6 0xffa0b1c79505b6)) (q (w 0x1fec1df815b01d2 0x58c16d880902de 0x3aa057c0af100e 0xb145c740e981be) (w 0x2d6c23883d5004e 0x33342e085c30a0a 0x20144c088e9077e 0x1fcc4008807083a))) (q (q (w 0x1fdc05787fd0992 0x11c35a40eb80a2 0x2d0c13d86f1079a 0x9c22a8b090356) (w 0x14144ca824302b7 0x58e5ad897b077e 0x11c207fc24301fd 0x14120b1c67d02c6)) (q (w 0x58e0b181ab893a 0xd9e2e381450eb1 0x4443f8815304b1 0x1cd436b812f076e) (w 0x51462786b90dc2 0xf34295804709e6 0xefc5848b4304f6 0x35c3ec81a712f6)))))) (q (q (q (q (q (w 0x1fcc40080e91572 0x1ff41728b5b08f6 0x11e02887f7015e 0xefc238815b1329) (w 0x19f4074cb5b12f6 0x11c20085050482 0x5243f98ccd02c6 0x1fdc05787fd0992)) (q (w 0x2024075867d00a2 0x1792023c5f505b6 0x2bc3fe8ccd0b0a 0xf3420685f8825f) (w 0x11e02385ac82b7 0x10744028ccd0b75 0x11e02880af008e 0x291412080dd01d1))) (q (q (w 0x3ac200867d0a0a 0x1fec0b584c9025e 0x1443fb87f302de 0x11c3ca80af0ffa) (w 0x1462ca8c02808f 0x2be233803f00b9 0x1264441803f198d 0xfc057813081d3)) (q (w 0x4be469887e81d7 0x13842888d8906c9 0xa4427f82b08263 0x58e24c805d148e) (w 0x185c158869b1175 0x15cc3468add13ca 0x16240988163008e 0x3ac02e80b7075a)))) (q (q (q (w 0x4c617c849f0932 0x4c424c80eb09d1 0x2bc05b4131893e 0x552057c5890932) (w 0x11c05784990836 0x137a057c5950b1e 0x5ae24c84a3093e 0x36c15840af815e)) (q (w 0x43447b8cc1008a 0x17741378347020a 0x1a3428185370aba 0x21ac0b183ad008e) (w 0x17405c84bd016e 0x19f43dc849901d6 0x5ac17c80af0262 0x3dc25a40af893e))) (q (q (w 0x14d41ff83710baa 0x4ec24c80eb0b6e 0x108c62640af815e 0x2e60db82d8816f) (w 0x238a075c4591465 0x1e244bb41318692 0x343c061416386a2 0x110439687e082d7)) (q (w 0x13ec20b416f8e76 0xc3212cc4b90bbe 0x9be1e683c7003e 0xa461a8801d1211) (w 0xfe439803f1105 0x20aa16dc30302cd 0xb9641688290012 0xc0e1eb83e109b1))))) (q (q (q (q (w 0x20aa186c0af1055 0x23c58643cf80b2 0x23e06580250cba 0x32c43b86750049) (w 0xbb40e8896487c3 0xefc1a384e51522 0xbec04a836d1876 0x20ac1548acf033a)) (q (w 0x170435b864105b2 0x1ee447489810632 0x32c43b808f10f6 0x50c02380f705be) (w 0x941e783e110c6 0x1fc440408f8a4e 0x1254047c277011e 0x9de10b80468197))) (q (q (w 0x24d416fc3930c8d 0xb6405c81c1110a 0x22121f0c0f50276 0xb640e083fd8cea) (w 0xf840078d3701ea 0x126c44680b51122 0xf86065808f10ca 0x2274235815b00f9)) (q (w 0x1f64588595140e 0x56e047849907c1 0x6c21f0c33705b1 0x19a2200c2dd0276) (w 0x12643b780e70cca 0x2242206c08f02b6 0xc6420bc8e9016a 0xae4200800f081a)))) (q (q (q (w 0x56c24c876f01ce 0xbec281415b811e 0x1c44244018b12 0x16542c78887008e) (w 0x18dc0d840078b12 0x105c007440d8c46 0x3a20bc3190276 0xff616e832d07fa)) (q (w 0x11a20bc41706e1 0x2144237441b8546 0x6c40b280d1033a 0xbb4154861b07fa) (w 0x11c17d81d10802 0x126c44683471246 0x49c0318834883b 0x113c23644238236))) (q (q (w 0x6fc11883150c76 0xb5450788850a7e 0x67421180d105ae 0x165c01e41bf8cb2) (w 0x221201ec2e3065a 0x6fc16c803d05be 0x1c20e888705f6 0x219420b849b111a)) (q (w 0x1cc0f287dc807b 0x1074443803d008e 0x126c4468007082e 0x494206403d90ca) (w 0x19641dd857f00c2 0xbec5b041bf8236 0xb560318073008e 0x221416bc1b9008d))))))) (q (q (q (q (q (q (w 0x3441d38a0f0802 0x67416a812700c2 0xbb4154816480c3 0x11c17d81d107fa) (w 0x6fc44380610e52 0x2584140827f04ea 0x105c1a3811b007a 0x219424d888d000e)) (q (w 0x23c065815b105a 0x232c4748890800f 0xc6409d829d001e 0x23c24c8417000e) (w 0x1ef446a8872800f 0x1e3c64087ae807b 0xcdc065c8e900c3 0x56e01780750632))) (q (q (w 0x42457e825d1615 0xcb40be81b10f5e 0xae433a8b15113a 0x4263b288731162) (w 0x74438887470bc5 0x67434f81f7051a 0xc641b682d9068e 0xa1c58a88e9077e)) (q (w 0x42417d8ae70cc6 0x494031807b014a 0x296023849502b6 0x124c31286390361) (w 0x30ec18c84e10d22 0x18bc46d410991d2 0x1ebc295817d09c2 0x1e3c640843f00fa)))) (q (q (q (w 0x1c402a810910e6 0x49409180a50082 0xa1c0238063092a 0x23543ba407d816a) (w 0x1f404740a58f1e 0x23543dd407d800e 0x30d443341098eca 0x9044b1888b034a)) (q (w 0x2bcc34286890cce 0xb640cc8319065a 0x2fc07382b9092a 0x67417d867d0f72) (w 0x59605a8108817f 0x90420783ef0579 0x1a2429785330cce 0xcdc579865b0d0a))) (q (q (w 0x1ee401780750632 0x2fc0b2402f8cfa 0x7ec0fc81cb005e 0xbe023806305f6) (w 0x196424981250471 0x14cc297878709c2 0x66602a80710236 0x6620d2c0f107c1)) (q (w 0x266c01780710cb6 0xbec0fd819d034a 0x56a017c063008e 0x147c065415b816a) (w 0x8e416c84930632 0x49408c81a50d9e 0x1ee0ad807b00aa 0xf8c4a082f50ec9))))) (q (q (q (q (w 0x1d5433a8753065a 0x1c405f84950eda 0x724017815b00f6 0x7ec0fc899b033a) (w 0x18c003808f00fa 0x11c2ca804705f6 0xc6419681b0805f 0x20ec33a88e9105e)) (q (w 0x20a405a80e70572 0x1e6203dc4950ed6 0x1d40d2877b1902 0x20ba018c07b0062) (w 0x18e455b40758cea 0x3c40be852b0d22 0x1ee21f8c810f32 0x1ec64083370f31))) (q (q (w 0x154414877b00ea 0xc408d849500e2 0xbe003808f005e 0x2d4a018c29d0379) (w 0x14ac1f78a45086e 0x1a043ab89b280ab 0xe5430984550d6a 0xc9c238846d148a)) (q (w 0x1ee40208799186a 0x1eea038c0f101a2 0x3d43b540758616 0x4a2038c07101ce) (w 0x1ee3dc830b0b56 0x1b6c08883010309 0x154102800d09e2 0x16bc3dc8041072a)))) (q (q (q (w 0x11b422a845308e2 0x2d43b2400d8486 0xfc42d7807b001a 0x184c342824308e2) (w 0x1c17d89b108da 0x39c07a80d100e2 0x24bc6398650801b 0x3dc48d8c81016a)) (q (w 0x360238007001a 0x1a0a02ac4951051 0x1ef43aa88d50062 0x49c08c81150236) (w 0x2272018c055092a 0x29b202ac7c302da 0xbc447481c903a2 0x180c16c82a90632))) (q (q (w 0x59405a80550382 0xbec3a587b90cea 0x46c248867d008e 0x49c0808119022a) (w 0xc2c3db40558062 0x2d468580719076 0xbc006803100aa 0x36003808f0f72)) (q (w 0x22743d18c730f85 0xc603f800e805f 0x2654439400d801a 0x15647489b5113a) (w 0x2e44a383190b4a 0x149c0a180f5036e 0x2bf41938a1a80fb 0x224c229838d0ad6)))))) (q (q (q (q (q (w 0x11c45e087a3113a 0x30ea05cc67508da 0x1cfc2e085e11166 0x21a44c08afd064e) (w 0x2e4439879d10ce 0x34433e874b0f72 0x72402a831905b2 0x251c106859f0b4a)) (q (w 0x340a180b50546 0xba05cc0070a4e 0xf4414402f8cea 0x15418c8b27005e) (w 0x2e407d81b9005f 0x2d429381430546 0x71201ec007001a 0x9245938a9f18e6))) (q (q (w 0x6e448f8a9d135a 0x160419a8217042a 0x3415180b5007a 0x19d43aa403d800e) (w 0x49c08a811b0ea6 0xf407883370cbe 0x149c0a180b500fa 0xc4047800d000e)) (q (w 0xb6407d802e807b 0x192c29381430546 0xa74017405581ce 0x50c151802f80aa) (w 0x39c02ac64b0a4e 0x1d9403a875480fb 0x176c203816680eb 0x14cc21a8609055e)))) (q (q (q (w 0x3ec10482310502 0xcdc0d2813906da 0x39c334864b00fa 0x50c15187b900ea) (w 0x3401e807700e6 0x1c29380b5011e 0x3c434a407d801e 0xbe325802e8173)) (q (w 0x15605c8055001d 0x2fe00d8c810ef9 0x2e405f80e700a9 0x1cc00380b500fa) (w 0x3401e807900ee 0x2fc073802e80ab 0x149c0a182a30172 0xbe03c807700e6))) (q (q (w 0x1414052818b0f85 0x2cfc3de407180e2 0xd1c48f807110e6 0x67407d8209190a) (w 0x4e4348840d06da 0x19a43258337034a 0xbc03a865b01ce 0xa8c3dc800f00aa)) (q (w 0x1dc03985270286 0x3405a803d00f2 0x3603f808f000e 0x20da017c6530065) (w 0x1f2c007803391aa 0xf601780b900fe 0x3ec16c80d11489 0x21bc63987cb164e))))) (q (q (q (q (w 0xe4c5bd85270286 0x156293814310de 0x6e42d28a7f042d 0x15401840718ce6) (w 0xf43d580711132 0x23c151802f116e 0x250a017c007001a 0xf61bb8371056e)) (q (w 0x1f2a02ac1a502fa 0x1543d58a0518e6 0x1c646a87ca80ab 0x226445b8055000d) (w 0x23a40074007801a 0x22dc02ac3190276 0x2162003c00d000e 0x29ba03ac1150236))) (q (q (w 0x191a03ec5930726 0xe4c023859300aa 0x22dc003849510de 0x126c006808f005e) (w 0x14ba006c0b5011e 0x1ef2017c24d0a0e 0x1f0202ac86509da 0x1ef2047c82d143e)) (q (w 0xac417280a5943e 0x2e6293847b0012 0x11ec05c86c910dd 0x2d424b86b7001a) (w 0x33e205cc3ff001e 0xe9441640bf88f6 0xdb41a380bf0f82 0x125a05fc2b7159e)))) (q (q (q (w 0x2fc066403d807a 0xf425284670d6e 0x11ec03f800f140a 0xf605a82d9001a) (w 0x1fe006808f1121 0x23e3de83a51051 0x1b1c67582b70171 0x1b2201ec2d9007a)) (q (w 0x2d443940b98012 0x1b22047c00d011e 0x128c0478009016a 0x1b1c24f800d08f6) (w 0x2e623d80b8811f 0x14ba052ca2d0149 0xd1c64f88c10296 0x11ec142863d00fe))) (q (q (w 0x4ec0078337001a 0x2fe05a808f007a 0xf4124829d19dd 0x1fc67d80608197) (w 0x3409d800f066e 0x23c05f80cb016a 0x2b3c1ba8347007a 0x297201ec03d0492)) (q (w 0x20a436387bd0216 0xf407b800d0012 0xf407b847b0122 0x128c45b4061801a) (w 0x2e203fc0b500c2 0x3425189290d8e 0x1fc34b8061007a 0x13ac054803080c3)))))))) (q (q (q (q (q (q (w 0x246c3dc80b510e6 0xf407b886510d6 0xf2018c00d00c2 0xc600680311a0e) (w 0x18645b81d70101 0x1292039c073008d 0x3dc006847b011e 0x239c434407f807a)) (q (w 0x3dc018807f084e 0xc6006803d01a2 0x2824449403d93ba 0x1ec203fc4270afa) (w 0x15f440e408f9506 0x23a048c45106c6 0x1fc2288091137a 0x11c1a18ac68123))) (q (q (w 0x13b463d40a98556 0x2a2048c07f0122 0x1f043d0810b0e2a 0x23c1b184a30062) (w 0x1fc048803d137a 0xf60488d4908a2 0xf42138d5d1075 0x327c45d407f9a92)) (q (w 0x5ac453845108f6 0x1b3468d408f884e 0xf4228816b011e 0x27ea047c03100fe) (w 0x336201ec08f007a 0x128c47887c10d9a 0xf4047803100fe 0xf424d8024807b)))) (q (q (q (w 0xd4c574403d8cba 0x126c25081b280ff 0x2462458046811f 0x22bc3de80551b11) (w 0xeb435288670122 0x12841cd8829015e 0x197424d8025011e 0xd1c5ea4025807a)) (q (w 0x177446086071326 0x32544328c9109d6 0x15142d484a30546 0x197401e80250cfa) (w 0x2a601e8c94811f 0xe6c2a1808f0121 0xf405488290cba 0x2462c68d28811f))) (q (q (w 0xa8c05240bf89d6 0x219405f80470f92 0x18fc31588730946 0x23c433898f0afa) (w 0x19741cd80250152 0x1a22012c03d1052 0x1284012403d864a 0x351c16283c0804b)) (q (w 0x250444885bf1a46 0xe9c1d688871676 0x67417c88890f72 0x221a047c1a3110a) (w 0x36c4488b2f13ca 0x3b40f78977068e 0x138408286b50e56 0x19240478483090e))))) (q (q (q (q (w 0x1ee40d081a3110a 0x2bac2ca88651112 0x43a052c2f90556 0x1ee40e88ac710fa) (w 0xaec51189d88153 0x32e2cb8b3b0bce 0x22441cb81df1301 0x210c3e040e79112)) (q (w 0x288c1b98aef068e 0x3d62e0879a81e3 0x11f44d5861d07d2 0x198c1d4822d0426) (w 0x221c078889101ce 0xc6438487670152 0x2544b68bbf0e1e 0x165444487b91222))) (q (q (w 0x2a617c82ab171a 0x25dc06d80cb1121 0x2b74076888703de 0x192435a808f0e56) (w 0x294442861708b2 0x2bac05481a10346 0x1ee423d808110ca 0x165417c82ab1112)) (q (w 0x165c4fe8cae811f 0x40c41340a586b6 0x1b4457780e30f82 0x2efc28283250d7e) (w 0xaac65e81a31112 0x182a054cd330632 0x32bc2ec8a6707ee 0x195c4e0813f1196)))) (q (q (q (w 0x39e2f386a91446 0x88404a8b8d0151 0x22342ca82f90556 0x294a054c1a3084e) (w 0x3c628d85f30c62 0x2242cf83f9195e 0x179c3548a2310ba 0x20b4054800c8113)) (q (w 0x223c23d80470caa 0x288c052888501ce 0x362f386a90112 0x109c44688430061) (w 0x21d41b187c1068e 0x32a044c82d001a 0x42c61f40a5801a 0x182c12b836e8153))) (q (q (w 0xc7c51183d70842 0x342f38089165e 0x296213888d014a 0x288c052893b0a49) (w 0x2243558677165e 0x22600685e70caa 0x28c41c981ab0fe9 0x32ba052c0470b22)) (q (w 0x96a073c51d0a2e 0x17445f940f7853e 0x46e013847481f7 0xa2209dc6c31055) (w 0x8120a1c4d5098a 0x243a0a5c4fd0092 0x2943a9415b8b4a 0x59624a8754814b)))))) (q (q (q (q (w 0x2965448769014a 0x1da20b3c0af0ed5 0x2164008816b892a 0x2d020bec75f004a) (w 0x18a4330817718da 0xf940be8b1301f6 0x89c1ef83d90ebe 0x15440e18cc90eca)) (q (w 0x56c32185c90ab6 0x3ee3af83830712 0x29607d80a50ebd 0xa8c3dd895f0141) (w 0x286052875f115e 0x3ee32b811918a5 0x2940508cf10ec9 0x2840b3876e8143))) (q (q (w 0x126c41f40a18ebe 0xf940be8b130142 0x2861ef83d90ebe 0x39a049c0c30125) (w 0x45433c40a58a1a 0x45622484dc81cf 0x148a0adc36119ed 0x195c2fe41678c86)) (q (w 0x6162d78cde82fb 0x25920ccca2f0185 0x16bc5a941a58b62 0x14e13f80528357) (w 0x8fa0d8c0df14ed 0xbdc4bc41b784ca 0x6f61d982588373 0x272002c1a10009)))) (q (q (q (w 0x1ee40f8409d8b12 0x7061e98408837f 0x11a0efc2f70999 0xa3c02341ef8532) (w 0x826150804683e3 0x11a109c5a5008d 0x167c02342178b36 0x7f60fe80468443)) (q (w 0x11a03cc079008d 0x78c023407780ee 0x7960f2804683c7 0x11a0dac1b5008d) (w 0x83c02341bb8376 0x8361068046841f 0x79a023c215008d 0x7ac0e141e783d6))) (q (w 0x28605080308387 0x14ba0f5c6f70035 0x65410ac17102f6 0x2d4113c1d115d2) (w 0x1dac24c8caf0212 0xf7c1f283d90f76 0x168c42c876d0142 0x5ac2130b2e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2150150837085366486082543937691666),(3,1144050651505541172),(4,123703179010133),(5,1441853),(6,1148544913606631520),(7,16912449588),(8,139102516093015),(9,119860593524869),(10,77078319190838247581622311),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(14,4686036011199792324653),(17,3837233546495422439429),(18,249),(22,15436669071),(23,2555846082668210900976110819082270),(24,52),(25,9150157086440144248863),(26,21103948867120189582466235848754372637),(28,14228693133),(30,68726724927517),(31,1144053407936053374),(34,2454434025279486026121456887504902),(35,1044931881714384936),(36,4464391319804625461255),(38,3468379729814993911815),(39,138552894521440),(40,4464364293807875080199),(41,7047444451863477420164),(42,8265096195010676318292),(43,140202632470700),(44,117656200593463),(46,1013427578130604118),(47,140203236565127),(48,9372063008604333727829),(55,17614218290706688381977924330357768212),(56,74959230559260181256740919),(57,9195020328),(58,1117010915222388856),(59,9195003944),(60,9731907624),(61,172884213733446483099648293320006350331948),(62,454916894382956561),(63,4685936895723972141087),(64,66527433515093),(68,140203236524128),(71,554634920996257779550903509033),(72,463922444504588329),(73,68177841971287),(74,31434137593042084462665764),(77,74357461319992923332534415),(78,2576175541247685173355515883216940),(79,86321663098964),(80,80273342496892),(81,1002769819828112259811612655682),(82,1004420928095117408),(83,572025879132758024),(84,3468379729814993813535),(85,123709420413014),(87,16980385847),(88,140204713099453),(89,31435871780643096209276935),(90,70428378569698699503517828),(91,9076843046387410673871),(92,9372063005857702142037),(95,4685936918815998140457),(97,8322211925),(98,232759024621528827622867386372),(100,4612231000715235336221),(101,140203236565206),(102,139649050722388),(109,21103644531930654356122563617545666566),(115,968356941871964223),(116,139654957113470),(117,56630687481875),(118,97926828761958441661038596),(120,1148545463832207567),(122,37782769240630391422230569),(123,1062952877763625100),(124,117655865131094),(125,1148536116573946015),(126,17114513494),(127,468429891147636781),(135,14647106643980540108804),(137,1134987380178100348),(138,112710479126664),(139,87421107708039),(141,3099219652964123844614),(142,7932901679850289528979),(143,74357461301979076927676551),(144,1135025313731870844),(148,1416241614121194212421805985906661911161045022),(149,544996581498593327),(151,9150548896857805537302),(152,3209999211993493839903),(157,139102583201846),(158,572025878663061551),(159,140204712845519),(160,1139525066746372232),(161,1139532215585316918),(162,14647097636781151133702),(165,20106723584616218963458567813592424478),(166,53331682910237),(167,140204713083111),(169,571990141984759834),(170,1139536064412590180),(171,88255274563533723457126437),(172,69825498406943),(173,17114300591),(177,4686022464666782310447),(178,968354193227153492),(179,1139537714687484116),(181,959346993972412502),(182,38388006936217796204838943),(183,144297005566901784471458764106455837065232),(186,53331683172383),(187,12752224442),(188,1134992872098414645),(190,140202162356383),(194,4021840609816753848364),(200,1148545463832297670),(201,1099008066954502340),(202,544965795038674966),(203,105016045330589),(204,572008835561726007),(205,1556541),(210,33551455035463848864268334),(213,32946918338680239438708780),(214,10773348923201055662084),(215,10773348927599370608644),(216,3726625139647538675717),(217,138552828133500),(218,125905692565544),(219,572014334193311791),(220,3911173669917072728105),(221,125905155432488),(222,572025879065714767),(223,2150148362716445149295238034014212),(224,314474552821518707808121888812),(225,774709854475821097),(226,1026906485068472348),(227,1026915284114505781),(235,1144040757646008425),(237,727940178971566247381821734952),(238,10847144907794660253702),(239,2535563660369472862852026797801476),(240,38388006936219446277816386),(241,127005338427432),(242,127004801294376),(243,95668719894569),(245,9408632191399631028252),(246,36574064813484140019458089),(247,11879686184),(248,11879702568),(249,468427693399597064),(254,97317987590184),(255,13429720633001222963220),(256,252230719546728493),(257,110621398517228526578941998),(258,477428294980108294),(259,4685896367175817945126),(260,11879456808),(261,4612235503215418187821),(262,792724804889280552),(263,1044931881714614312),(264,2474706541639984282934696663859250),(265,15638241320),(266,53330542059543),(267,128108608659496),(270,400217923933899419159358254057230923112452),(272,15638257704),(273,1806001728584532012),(275,36573806509501120684302367),(276,32038784983802034472189980),(277,2576140869556192473976843096408108),(278,13503588686185123004494),(279,69827377619015),(280,12483674284),(282,172884214037704913400008563384017880539189),(285,32947065759496695808598024),(290,38387232159433359519793199),(291,15099961385),(293,139103724937380),(294,6510190624),(295,572017632325853206),(296,8389091381),(298,53331615809567),(305,16980099246),(308,4464494902046164852741),(310,252231819058339855),(311,123616502338688522714783762),(313,71939794170730649237487668),(315,1044931881580167208),(317,468427693265363014),(321,1148538315932745878),(325,609138438975003867262011965606),(328,1000293939749591038855433609269),(329,932349587141902486),(331,936844940431990924),(333,17614238573117500627372516487536672799),(338,549493036447866899),(344,9371959417022582866041),(346,1135026966690889852),(349,1148544913942167758),(352,4058752127206894788649),(353,126451958226998),(359,4686035975465530138644),(360,6936768475076586381399),(361,1144050653183541308),(363,125905154768936),(365,623989487468036877527014342796),(366,16980549684),(368,4685941425714630418487),(370,963886876610789430),(371,309521583406448604964677025821),(372,2066274051777483743252),(385,1008927826794635420),(386,33249297426071185527218198),(387,16980418737),(388,125351507066965),(389,4686035998007666163743),(390,139103322161238),(391,1139537163924217958),(395,69825498636305),(399,1139533865389334624),(406,16443547700),(407,12685000861),(408,1436706559140151340),(409,139100905914420),(412,1062977070776754213),(416,140204712648756),(418,1135011021691519029),(422,382838957433856029),(426,2072766),(429,127008962699471),(430,608044229516181524),(431,172884214037704915213618685269390672805934),(434,1139528367697281054),(435,2515288687473849214646176400449542),(437,119989798689344425724125190),(444,80273342496835),(445,60480052568151),(446,1144031413340717084),(447,1135033558257049705),(448,1139536612960993444),(449,108311694327940),(450,109411205955716),(451,116008275722372),(452,124804368744580),(456,68010121097625910757654649),(459,572025879132741702),(460,572025877991931983),(462,11953940565911115702276),(463,71335183677961896652873934),(464,1135030266232471759),(465,53332421566496),(466,69824827285535),(469,7748474768760792842387),(471,51682885427207),(474,4685896363877215756310),(475,98531291680774055686422596),(478,1010196854899893407954611224620),(479,8523620431),(487,14362329174),(488,8486515701484524347494),(490,15053020595190753755202),(492,112709740839044),(493,53332153065504),(494,8389353532),(495,113809252466820),(497,140203236565158),(498,120406322233476),(499,140204511649982),(502,314474553005986137548154847276),(505,4516045199707328391925210326979078355828228100),(506,21104029996754976821307703500917252116),(509,562996686222499860),(513,990889235472162964),(514,563001636575420442),(520,604184865318429917035959107732),(525,1450024),(530,21104030006664844438919634463823945772),(532,1062963875161890992),(534,33249297426088228964261943),(535,2576175535806227546357594954498079),(537,1040449725315408017),(542,123314344715804304164274193),(549,8275485593014081778220100504617026),(558,14757823148216879308818),(559,140203236532443),(571,1139528367697264668),(575,468430990793383983),(582,628943060128369495348433297449),(583,14462814841979846115358),(596,999920074226901139),(597,563017030140936269),(598,68724644683836),(599,38388006931717495716503634),(600,454910295165706260),(603,9298230997419579277477),(604,69827377635407),(605,299610809463429373498205937695),(611,1044962121573064870),(613,468430990793498671),(615,17046528094),(617,2535563662182935433296210846433284),(623,1139547059529613432),(625,53332421566486),(635,123159665344633),(638,212951378718400715111855800341),(641,31435871654545605244936233),(642,57181383335972),(643,2555846082063747991168796903096350),(644,3136216739298283003933),(647,6973252096620554002461),(652,13503588675189469765710),(668,490947890425143316),(670,16980418748),(672,1008893737839919200),(676,147019596890410258641206522568857751076910),(678,2150192940043835355005619037085725),(683,1062977070777794724),(688,1035913684323213340),(696,860254052972666902),(700,1071984270166769830),(707,140200350425247),(716,139104663568484),(718,17114046609),(720,140200350531743),(723,454893802491289620),(734,2576175536713955081878325837742146),(738,1639370194458083372),(747,571987392802971689),(753,1648378493358686254),(760,55531914207237),(763,1144045712428351662),(765,9408965512754483560623),(767,140204243230897),(774,1148553159339401373),(794,139104597278894),(806,968343197439148084),(807,2072639),(822,5704925261),(823,37480611392548597035008028),(829,11327819770381442509541805058016730126481459658758),(833,968390479660957780),(835,4095636594410358423596),(838,4464607518426269147177),(839,17114456223),(841,6936768436039225614374),(848,454896551404675113),(852,140203706245335),(855,140203706269886),(856,837764099362381959),(857,46734747541509),(858,1751936540138848260),(860,1769950938648330244),(861,1787965337157812228),(862,9187541525778134745284),(863,1751958533056086060),(864,1823994134176776196),(866,1842008532686258180),(869,123159731503188),(870,1302685),(873,3252501),(876,3252503),(878,140204712984807),(879,4686017960517264728086),(881,9683608126280175384375484848817113177695954714628),(882,3318043),(883,3350811),(886,9150233644883486949407),(887,3318049),(889,3219749),(890,3252517),(891,17114202269),(893,3350821),(895,3252519),(896,55531041792036),(897,2066283061725517570055),(898,1769972931565568044),(899,122408425186410818081144864),(900,1783483730447679532),(901,14499618272979467206722),(902,1819512527466643500),(903,1842030525603495980),(905,117662039146582),(908,1148553159809163421),(910,16980222109),(913,2072735),(918,3252549),(921,3318087),(923,14942340130748496445506),(924,14647120165776485146642),(925,14610298737421724516418),(926,218259904036963),(933,2064491),(935,80273342496875),(937,1026900988382969956),(938,954843394345042004),(945,3099219652963989602310),(946,1143994578694602878),(948,963850593599782998),(949,80273342496822),(950,1035908187637710950),(951,1008886589873487968),(958,657604719426961424),(988,67),(989,711649014467035166),(1000,139103590383803),(1001,12617875615),(1002,544994935452770340),(1003,1148557009576632508),(1005,77078356169943726322843768),(1008,97926828761958442332684358),(1009,571993285661066193087746924678),(1010,1026879545892315177),(1013,4464566959640202780692),(1018,31435797858561011640344617),(1025,752135226389880885),(1031,17613609731753707957505723450309787652),(1043,6936768436039225589782),(1055,1117012568181407864),(1057,4464503913093844607007),(1059,4686017978109585170463),(1061,270246767659229204),(1063,544968543952085012),(1064,31434691058417988664606756),(1068,1116972980930379896),(1072,66526292647977),(1078,860279341807231029),(1086,3837174991453258162181),(1093,3837174995301750185989),(1104,563003285440143392),(1117,56631157776466),(1120,69827377741886),(1121,572025878461472799),(1124,68726725189700),(1125,17114325164),(1127,108313439240333),(1128,31435871654542306642804758),(1129,56631157776406),(1130,572025878662799391),(1132,140203706269907),(1136,544969643463712790),(1137,3210012722792375951391),(1138,524934332436987819692409675829),(1140,8523849788),(1141,83021986971678),(1143,21103644531929143198848045331077283846),(1150,12819202207),(1151,495453140528439366),(1153,51682885673030),(1157,1148544913472061599),(1160,544965795038658580),(1162,9076843046387410395302),(1163,66527634972742),(1167,126459139006569),(1173,139103590645948),(1174,139104663568468),(1176,262470492037476332793191841836),(1177,382838957433856020),(1181,17114202271),(1183,11812462749),(1186,139101979771037),(1190,4464575992129231691817),(1195,572008835561537558),(1196,118207634505758),(1199,16979984541),(1201,2150098843603716459575852614696964),(1203,1148557009711120606),(1206,270246767659229220),(1207,572010484829143110),(1208,1139531116677685405),(1211,279253966913970214),(1215,31435797804513967284232230),(1216,8523849836),(1217,46734747541533),(1219,12752126013),(1222,3800484173536549052457),(1230,382836758209134612),(1235,1071984268623085677),(1236,125350030385206),(1237,68727664648261),(1239,33249297426074484129325094),(1240,68726725189652),(1241,1639370194458026028),(1242,8389287996),(1243,68725181546556),(1244,3136252768095167610900),(1250,3800281511003427250198),(1252,8560320698775009263749),(1253,8117526762517597233299),(1254,4612140914978859687977),(1256,999903581552361495),(1258,63475173286816934754680979),(1259,1134993975838171159),(1260,1071984268556165296),(1262,47834460495901),(1263,9933226007),(1266,631416519255919228697620963369),(1270,53332622434333),(1272,9113547359708362563741),(1276,53332622417937),(1278,130857454641328),(1282,1540255),(1286,139102516404381),(1291,1148555359906750654),(1293,314470321470415540720478142508),(1294,468430992404308006),(1295,572025877991710751),(1296,139652406165588),(1297,17114652849),(1298,463926292661051433),(1299,36874525164759746403885085),(1305,56630687973398),(1308,423386199433338911),(1312,69825297080375),(1313,16980091054),(1314,6778691604),(1319,140204712960191),(1321,140204511650014),(1322,139105000005820),(1323,495453140528324646),(1325,9335115478367945072816),(1327,140200350449836),(1328,1144052860461187132),(1331,16980345005),(1335,468427692124217361),(1339,3726494533608875917317),(1341,56631627538470),(1342,140204243271857),(1349,9150539889657476718621),(1351,136343267483689),(1352,69827377872958),(1353,1148553159809417388),(1357,1135032458745126981),(1358,1144039658134380649),(1359,1026907584580100126),(1360,125352446599222),(1361,1026937271394050132),(1363,1135032458745421929),(1364,17114202287),(1366,860283745827127432),(1367,3800308533151081603113),(1369,563009334029361188),(1373,2150190453584585897409895756611588),(1375,12617908287),(1376,7822131125818600448055),(1377,69825498669118),(1378,10404368998033204142103),(1379,3800281511003225923606),(1380,53332421115935),(1383,1523889),(1384,1076487319165960318),(1385,69825498669088),(1386,1148557007630352543),(1387,1148557008100319422),(1388,105011816611870),(1389,722987208338893936035987955716),(1390,3837386691973973729321),(1391,572017632325591071),(1393,9408852905719624155286),(1394,9150589481488032718968),(1396,463904850171043881),(1397,3209985700644520271879),(1399,140200350449823),(1400,139101979844796),(1403,38085074311364760010285086),(1404,562982942528675876),(1406,8389091357),(1413,3910970979345934680080),(1415,58830852235300),(1418,8389009453),(1419,563007134804648013),(1421,1148556459484610662),(1425,3837377684772437008389),(1426,9298163434072474353694),(1427,103365905580191),(1428,1148545463832150192),(1430,8523702366),(1431,140203236507838),(1433,1004420922859765790),(1434,572024229395554336),(1436,274752016621166630),(1437,140203236565190),(1442,11878711312),(1443,262463237855265752723526688774),(1445,574473998380409084107030986807),(1446,69826370822199),(1453,6107603012),(1454,11812585629),(1457,12752224401),(1458,3837386668883222863919),(1459,9372080983420290474079),(1460,495453140528414807),(1463,122408425186410819356295234),(1464,119688342092277903713206338),(1465,8228216247351033626654),(1467,436900846203306001),(1468,9076798001593969721415),(1472,86321730297989),(1474,8389492827),(1475,8080520668436440973452),(1477,69827377872990),(1478,4611938249146934599721),(1480,16845873277),(1481,563007134804754509),(1482,68726255427661),(1485,232759024621416237632183123972),(1489,5172623582532897679568863211520038),(1491,67102983763327300746215558),(1492,69825901322327),(1496,468430991934283783),(1497,69827377405981),(1498,32040297805993102333558828),(1501,562996686424023069),(1503,562982392772861988),(1509,104465416822906),(1512,3099179116718851145732),(1518,1144032512986611838),(1520,1008892638194090080),(1521,1071986467445186736),(1523,53332152672285),(1528,468427692124020744),(1535,549493036112338997),(1536,2150170653798176453410861072367660),(1538,123709957972125),(1540,4612230984222426505236),(1542,688320656035441644330211852306),(1543,495453140528062471),(1549,11812577445),(1550,5704417299),(1551,5704687635),(1553,923334691171475592),(1554,2597141),(1556,1148557009174118615),(1557,11812511903),(1558,114358941221000),(1561,10067443733),(1562,68725181480980),(1565,96765547094110),(1566,53331683303455),(1569,463926290647785513),(1570,391843957598109715),(1573,2576128490155799620174094440783916),(1575,15089819494550180372486),(1579,68727664451613),(1580,68727664451629),(1581,53332622434321),(1583,139104060465309),(1584,14295171158),(1585,562980743304069165),(1587,1765472083670319150),(1590,74356870663850611086188639),(1591,5030587289350263811487800436637816),(1592,140200484135007),(1593,69825498177565),(1598,8191340761509711290518),(1599,140204712976574),(1603,9261373532570748764310),(1604,631423777755100336306609701014),(1606,2576128491667288936085707345477676),(1607,544991085618315332),(1608,572025879535558743),(1611,1116979029250982008),(1613,252559716987521837668862312452),(1615,1144031963700273247),(1617,1134986279256858705),(1618,2150158272886700134584118252052486),(1619,247607956756593339174915981316),(1622,702608274738290709),(1623,1008926177124515936),(1624,262470492037476332790507159556),(1628,4685936896273862271023),(1629,626471413061271037147977580700),(1630,3726494533608876089364),(1633,6936691930377139413132),(1634,16616688734915021052845882554951286790),(1636,140204712960188),(1639,2555846071786624006220452909531158),(1641,119687567288493311217205314),(1642,468430992672546863),(1645,11811676221),(1651,51682885427219),(1658,9076870068535266394151),(1661,572025878663061566),(1664,122604070346814),(1665,117661570228361),(1669,118208171507848),(1673,2150190453584401461496005454520324),(1678,262473513614020486333089488900),(1681,69827377856572),(1685,495453140528382039),(1686,69825498636368),(1693,572024229798355023),(1694,6778740821),(1698,37480611392548597034950684),(1699,68726724976693),(1701,468429893093924934),(1705,311998673333261756619624382494),(1708,9371648620261259255829),(1711,14905446626656480772125),(1712,270248416993779732),(1719,16979984551),(1720,3726494533608875991045),(1725,53332622442513),(1731,79171347423286),(1732,423386198426705951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d940f085d706bd 0x1d3c24c80fb195e 0xe1c1c280a106f2 0x4261ef83e507b2) (w 0xc43b5875510b2 0x1db405a85430426 0x348a05ac5a30b2e 0x2d211cc3230476)) (q (w 0x42400340b5892a 0xe1407d865d08f6 0x150c0b2876b070e 0x9f40f340078f76) (w 0xe2432c857b0aea 0x1db207dc0b5070a 0x1562003c0fb000e 0x1d9207dc32d05ae))) (q (q (w 0x4264c0831914be 0x6d457c8319164d 0x59620d80a1033a 0x16fc2e681090d11) (w 0x3ec20d81650aae 0x2d405083890706 0x59624c876e8213 0x1e3dd80070211)) (q (w 0x1c084c49b10b1 0x70e12981c2800f 0x8ee31f86bd0ab2 0x126465782270ed5) (w 0x1c1ef83e507b2 0x2d4018823b10b2 0x154a11dc3890706 0x2e2a0e1c5590386)))) (q (q (q (w 0x15d43b285dd18da 0x187c11d876d1676 0xe0c1c480310386 0x8ee05a83850142) (w 0x6540e4841b008d 0xe1424981010246 0xe0c05a80fb070e 0x2eec0f541238712)) (q (w 0x82405084950eaa 0x48c2708c5b0efa 0xe241c180fb0cae 0x8ec24c8caf0ed6) (w 0xf7c1f280b5000e 0x1d540b6876507b2 0x1c1bc874f092a 0x1e050849b10b2))) (q (q (w 0xe2407d82f90ed5 0x2d608480b50706 0x2d407dc2fd0061 0x1c0b240b58212) (w 0xe4c5f84007816a 0x125424c8755195e 0x163c1ef83e507b2 0x2d603180070ea6)) (q (w 0x4262f08cd50d3d 0x48e10986490ab1 0xc20b2c1fd1835 0x1a4a0b2c165038e) (w 0xc644b641eb85f2 0x5920f5c2f903d6 0x7240ce81eb05ae 0x21620b2c76b03fa))))) (q (q (q (q (w 0xa920b2c1650942 0x344c55d82c70cfe 0x170c24a876914f6 0x68c2f887d5177e) (w 0x2843a7837905fa 0x2bf438441eb8a76 0x69c08d80c10d76 0xbe44b6884f0352)) (q (w 0x8ee20d86f683fb 0x8fe05083250036 0xde40fe8a3302d5 0xaac05989b50e9e) (w 0x119c2c4853b05f2 0x7542b541fd8142 0x8fc0fe82498256 0x14ec2c481eb0ed6))) (q (q (w 0x4ac6a941eb8062 0x2ba41138b8d0c22 0x16241d68add0d1a 0xf2a113c2f90556) (w 0x1a240504253887e 0x57c189814684af 0x95c18c8b2706da 0x23401e801b01e6)) (q (w 0xf9420d804700f2 0x5940da85bf0b96 0x192410981230aa6 0x23605083890706) (w 0x106c61d84eb02d5 0x48e050823f0eca 0xe240f581910ed9 0x34b43b44147870a)))) (q (q (q (w 0x31b43b441658cb2 0x15d42ee8c910d3a 0x198c1c2838902ca 0x2d413b41658142) (w 0x8940f88769038e 0x1d4c2ee85f706f6 0x348a05ac76d07be 0x16fc5c28d470a92)) (q (w 0x42405a841b0c12 0x5943b6853b1a76 0xde40a387650cc6 0x1d4c2c780a10e9e) (w 0x149c1ec844d011a 0x2d63be843f07be 0x42409181fd0ed5 0x14ec0f587650cc6))) (q (q (w 0x1d4c2c780a10eda 0x71c13b4123811a 0x59421a80bd010a 0x82403c8bb30036) (w 0x8840a380b50eca 0x28404687530246 0x23624f876e8037 0x2dbc116401b8036)) (q (w 0x48e4e680a0816b 0x1d3c3b580bf044d 0x19240e185970eda 0x28400d83890706) (w 0x1daa046c08d02d6 0x6c04687531886 0x51e13c81e6817f 0x1954511857f06e6)))))) (q (q (q (q (q (w 0xe141c4876515a2 0x6920b2c3e507b2 0x70455985c1077e 0x1db40b2813d1922) (w 0x48c18c8323017e 0x1d3c1bc849f0ede 0x5ac2ca82fd0142 0x6c04687530346)) (q (w 0x10c0df401b8062 0x26dc1628a448087 0x163c046c3930a0a 0x1e05080070ea6) (w 0x1c3b4858f0101 0x28600d87550062 0x1d9427581990ed5 0x1d4c2c4876d1676))) (q (q (w 0x1c3b480810142 0xe14018801b0eaa 0x1dbc24c83908143 0xf641f283df0142) (w 0x9442c401b8036 0x2604283401b8036 0x2bc18f40a1970a 0x79c11040bf88f6)) (q (w 0x179c31885750afe 0x11a44ce412394a6 0x1c020b2c1a3129a 0xbe4018416b8346) (w 0xb2401381ac8323 0x1c1418e82ad177e 0x1b7c41641998de6 0x4e41d541ad8202)))) (q (q (q (w 0x70610482768273 0x85c29f81bb1391 0x6b60d687c08377 0x4cc09a86b10035) (w 0x2a420c3c183030e 0x741d6809d085a 0xc7c447882d05f2 0xc4012888d08f6)) (q (w 0x70e012888d0b12 0x12245c684150d0d 0x7f618e868483d7 0x23c41642278cc6) (w 0x223418f888f011f 0x5fa11fc47b004a 0x18bc47e82310136 0x4cc09c80cf0822))) (q (q (w 0x49c039876f08c2 0x15045d987a101e6 0x1f0411f82170376 0xc7c447882d074a) (w 0x14fc012888d08f6 0x219432481c3110e 0x89c5da409b8062 0xc400e816317fe)) (q (w 0x22242a1809b08a2 0x20b40c881c30cc6 0x223423d831f111e 0x3234116409b804a) (w 0x1c3c3b386630b82 0x26c44288890d02 0x21143318163003a 0xc7c44781910386))))) (q (q (q (q (w 0x20b423d8025111a 0x29dc0d48b228377 0x185c244810f0b1e 0x6ec1cc84fb045e) (w 0x26c44288890e12 0x198c0b182ab003a 0x223c41688450322 0x11ec012888d063e)) (q (w 0xc7c447866303fa 0xc4012888d08f6 0x6a603c81268137 0x22420ddc59112fd) (w 0x24420e1c09b0112 0x123a014c02b0052 0xc74002402b8e0a 0x35820fec9111096))) (q (q (w 0x23c0184227863a 0x223423d831f111e 0x31c4244408f804a 0x22441778347085a) (w 0x223415581910136 0x221c1d68031004a 0x106c49d41918386 0x20b40c8810b0f82)) (q (w 0x162404d8891011e 0x70c4438025111a 0x2e2c66a8c00811f 0x14ec50d869f11fe) (w 0x69c2a5409b8cc6 0x3444341918b86 0x23c43a400d9122 0x8fe20f84288387)))) (q (q (q (w 0x2c2a12bc41b12bd 0x258c4bf81f700ca 0xc8418d804501a6 0x1a840d18cbd012a) (w 0x2c2032c2ab1ae2 0xa5455442598cae 0x219406e87a1065e 0xc418c884f092a)) (q (w 0x195c306425b905a 0x68443e891084bb 0x2ba45c68275837e 0x41c17c82ab03a2) (w 0x9743e0823b0206 0x11ec04488871112 0x1e8406486ca84f3 0x106c1b7427984f2))) (q (q (w 0x9e447089c5068e 0xc4044888705f2 0x96e447825b105a 0x1a2c19983f70bf5) (w 0xb7433885cf0fae 0x9f617e893284f3 0x267213fc2591991 0xa160d182fd01ba)) (q (w 0x12c0cf8103037d 0xa1c160830503ea 0x744302860f0bba 0x20ba0dfc2f915d2) (w 0xa2617e8893155e 0xc6c35d82490e11 0x6c40d38933183a 0x14ec15582f91222))))))) (q (q (q (q (q (q (w 0x2f8c2ad41b181ba 0xe5465342498b96 0x24cc2388c1d0642 0x3740d882f91222) (w 0x216c452837f001e 0x20e43d68041115a 0x1aa4263828a8363 0x6c42f3822103ca)) (q (w 0x119c0d986570836 0x226c142800e8363 0x185c4b186e28517 0x6844c18c1d1072) (w 0x9f44ce83210636 0x229401880dd05fa 0x6c42ca828b00be 0x1eb406188ad10b6))) (q (q (w 0xa2e27080908363 0x2cba146c3ad13ca 0x1f34592828f86c6 0x3fc3818366852b) (w 0x68c258854f0fea 0x16542cb889b1536 0x146c15a83eb13fa 0xaac17e885b165e)) (q (w 0x6cc2f386a91446 0x5ac44d429988ce 0xd840f383e3053b 0x20e401882950532) (w 0x1e320f3c4670366 0x67422481f700da 0xad42e582490c16 0x1abc31086310a36)))) (q (q (q (w 0x195c53e86a90d56 0x180435981be8493 0x172c3e683730bfe 0x1eb415a825d065e) (w 0x185c1d389830506 0x17bc2f6856b0ade 0x271408082490bba 0x6e44bb889b068e)) (q (w 0x79c452858b03a2 0x22b401882fd1072 0x119c0d986570186 0x56e1a2815a837f) (w 0x226a0f3c2f912d9 0x6741078213148a 0x37441c81e91222 0x106c37b815b0f5a))) (q (q (w 0xa5619e83768507 0x11c1078077038d 0x59c49541c78392 0xa8e2e48a5b0543) (w 0xc6444e838b0701 0x6744998a4508e2 0xc46ac82f91222 0xaa641d8a2104ae)) (q (w 0xc6419f85090f5d 0xc1c150848c855b 0xc417e82ad08ce 0xab60d185048543) (w 0xa8e18385970545 0x67465d8af10701 0x190c13e899d0632 0xa1406e889d0b92))))) (q (q (q (q (w 0x245213ec2fd08ce 0x26ba157c22103c6 0x6400d42b583a2 0x20a2009c013002e) (w 0x210c3de4017815e 0x27f422180128033 0x117c110841b1652 0x16c57140af8bce)) (q (w 0x236432a81230afe 0x142c52986310bce 0x48e2e9860a80b7 0x16c1dc8013088e) (w 0xade0e4819480b7 0x6e03980770035 0x6a215cc62516f1 0x20441541a981a2))) (q (q (w 0xd3c33742bd9052 0x12ec29942d58692 0xc6406882da85af 0xe2c01c89b708e2) (w 0xb6e21b8c3c85b3 0xd5a16ec2d70a55 0x26400942df8662 0xbd606e83fa85c7)) (q (w 0xec408381d911a1 0x293c522882e83b3 0xc41b78839195a 0x6c414143018dee) (w 0x1bdc018830104b2 0x9fc3d141b18836 0x14243d642838f5a 0xbe41bb831904b2)))) (q (q (q (w 0x106c37b80310362 0xc417a87988363 0x3312180c41b0dee 0x76410280d70016) (w 0x1e443d382db011a 0x2eec63185610f4a 0xc418082ab05f2 0x106c37b87b91276)) (q (w 0x162412d400b8362 0x6c433e800b110e 0x1f3413f87c28017 0x2e24c800a8363) (w 0x32c212cc25906ed 0x30241ee80d901a6 0x93412c8871064a 0x1ef40c481d904aa))) (q (q (w 0x21ac37b893b0f3a 0xbe420d8589107a 0x2c43288691052 0xb0a005c4990062) (w 0x23c37b856105ce 0x3f404080c30836 0x1544f643018016 0x1bdc49d879d0f7a)) (q (w 0xc04431841b10ca 0x6441440558016 0x241ba893b068e 0x2c02a805d0836) (w 0x1454009400b8062 0x156104836c8033 0x244411383231a39 0x4a180c2f9109e)))))) (q (q (q (q (q (w 0x3c62f386a901e2 0x14ac33084e114a5 0x16fc07881b30d02 0x181c4fe86dd086a) (w 0x179c11080891652 0x2c057800b0836 0x9e43548012815f 0x78c0234305827e)) (q (w 0x3c2189c22103e2 0x179c110831593fa 0x339c64d432d8836 0x13b4054834f075e) (w 0x27c4ef433191c6 0x27e0e481e5032a 0x4041d38c870d59 0x2ba44e289e5068e))) (q (q (w 0xce423843338cae 0x51440743358596 0x1aec1288708828b 0x187219bc7b9183e) (w 0x11219cc2b308aa 0xcf617d82ab012a 0x27140e8810304e9 0xaac17d870315d2)) (q (w 0x5e00b887084eb 0xaac5758bd103f9 0x95439b434385fa 0x26e212acac9049a) (w 0xd160d080df0046 0xd5e4478c7f110d 0x2b5a1b3c595015d 0x1e621b8c6971666)))) (q (q (q (w 0x14544f680130e3a 0x3f456b813f09c2 0xde641688390186 0x193407e437b868e) (w 0x20e21c1c6970186 0x30c07e837b06e2 0x335416f4371868e 0x1a1457c8611033e)) (q (w 0xc645b18d8685bf 0x20c4128817505be 0xdca16fc2fd068e 0xdee51183e71722) (w 0x2bc1a3869705be 0xb7e41980af0b2a 0xfc40cf82db0355 0x26dc1ee868915f2))) (q (q (w 0xb7e16f8030870b 0x1edc59987190f31 0x2eec1c3c6570d2e 0xdc416f80af05fa) (w 0x218407e42df8062 0xb7e05782df0713 0x2041c8c25b10e9 0x224443858b072b)) (q (w 0x2bc1b8867d05be 0x229456a87c485bf 0xe6606b896286e3 0x2b5c09f82790031) (w 0x26cc34440198cae 0x5143844279936e 0x1ee41a783490e06 0x9fc44a41458556))))) (q (q (q (q (w 0x9740d84349915a 0xbec28481450506 0x3f41a480af04d2 0x307436041458186) (w 0x1c0c16a870d01ba 0x9a417d87b9069e 0x5f21cdc2ff0556 0xc641cd81b10b0e)) (q (w 0x3f40578349028a 0x2c3c1cc41458186 0x68c3f5897f05fe 0xbec3dc81450d42) (w 0x2bc16f826906ce 0x251400a889a82fb 0x3fa0d8c0af0506 0xc6400981b10726))) (q (q (w 0x7d428d851501ba 0x67c549891103ce 0x2bc17d817d0466 0x3f41b3865705be) (w 0x3a07fc3470186 0x3f407f817d8032 0x10a07fc3470186 0xaac5c68c1f04d2)) (q (w 0x16540fc41b185f6 0x2e344b181950362 0x9a41558251183e 0xbec33e874b0f72) (w 0x1bec0ab80948363 0x199c3ab875d0d7e 0x1a1413c89b50c2a 0x55e17d867d0e96)))) (q (q (q (w 0x1c34114818904a9 0x19f43a587b9069e 0x7fc4d8425585fe 0x7fc06a83f283ff) (w 0x1bd43ae87170652 0x7d40d786f90df6 0x1d2c3dc825515ee 0x55c17f82fb0cfa)) (q (w 0x8c445847082af 0x6be1c989b68047 0x624564829b0a5d 0xbfc3dc834f0452) (w 0x8a629c89b083ff 0x30615980c105e1 0x3861948c2501c1 0x284283854716b5))) (q (q (w 0x5442978533081e 0x7d411480c101c2 0x6bc17f81ff15ee 0x1d2c3dc8157162e) (w 0xbec01181b10cfa 0x3861e281748143 0xf14036818f0a65 0x1ae437780d502a3)) (q (w 0x3841ac871f0e4a 0x9040fa81fb039e 0x1ee461a89b70d12 0x86410d82fb0046) (w 0x1c9437781508047 0x7ec46480e106b2 0x8c11e83270486 0x28410c821b05f6)))))))) (q (q (q (q (q (q (q (w 0x1a5c23d80238b2a 0xe2407f82df015e 0x2c466440a1815e 0x640dc8657110a) (w 0x30c447835710ea 0xe52058c889015e 0x284058867d06ce 0x3f2050c34705be)) (q (w 0x38600480d58932 0xde459940a18142 0x3fe41c8ad70d2e 0x11c430b83c30ad9) (w 0x7e45d182c508da 0xd141288abb03ea 0x1ee441882fd183e 0xc45978833015e))) (q (q (w 0x11c20abc0ff0cae 0x7e41c282c5078a 0x94455d81bb03ea 0x2ccc17e8c1f068a) (w 0x14ac3dc88331062 0xdec057869709c2 0x19f40ab825b0062 0x404644415781fe)) (q (w 0x140c17985dd074e 0x5d632b81d1056a 0x2b5c0ba8b1b0d5d 0x1c744f687a482eb) (w 0x6ee4528371035f 0x6ec63f82991649 0x138434b80af15d2 0x5f428a851b0026)))) (q (q (q (w 0x2bc17d80b102ea 0x94460f896282eb 0x1d2c3dc82fb12ee 0xc413481bb8cfa) (w 0x2bc0ab817503eb 0x50c53341578142 0xa2414280570f32 0x19c409f827f14a6)) (q (w 0x1e620a1c383015e 0x4c56c871d13da 0x1a5c0a184e10a2a 0x20b409fc839027e) (w 0x7ee0ab80a10287 0xd843cc829f16b9 0x2bc17e8bbb00ae 0x29f409141ff8062))) (q (q (w 0x195c29584351196 0x146c00986a709c2 0x19f412d81ff0a2a 0x51a091c15703f6) (w 0xa2202fc3e300be 0x2ba4452827f055a 0xeec0df4147815e 0x179c4b388d90926)) (q (w 0x2bc4708101028e 0x3a0a3c6970cae 0x51c01841bf860a 0x1f140d788a4828f) (w 0xfdc533829c835f 0x232c53e85d30c16 0x195c57481af00be 0x1a9c00981bf015e))))) (q (q (q (q (w 0x138428f851b0a2a 0x7d40a3c657028e 0x48c05781570142 0x6fe5748340835f) (w 0x48c0d7800d04b6 0x284057869702ae 0x3fa091c08101fa 0x4fe04080fd027e)) (q (w 0x67c09f832315f1 0x28401880af05fa 0x5d209fc123105a 0x51e04080fd028e) (w 0xc40abc2ab1719 0xbec09180a1028e 0x620bac13f015e 0x3412d88cb15d2))) (q (q (w 0x8cc07e813f02ea 0x28405786970246 0x20406a40198102 0x6605785950032) (w 0x28613985cb01e1 0xa1c1c389870709 0x1ee405782fd0032 0x11ac162885081ab)) (q (w 0x15ac23f861708da 0x3c6132825f05fa 0x14cc56484390e6d 0x1c34585818b1142) (w 0x20c41c3838501e2 0x2c543dc82f51066 0x2bc17e82510032 0x3fc1a3814281e3)))) (q (q (q (w 0x14ec0b2861c81ff 0x19fc15f82fd1062 0x68c5598af9133a 0xc405782fd01e2) (w 0x3f407f867d04b6 0x227a078c3670102 0x16bc2d8889503da 0x6410081448247)) (q (w 0x3c09fc0af05f6 0x9242ee856b0c32 0x150c13f88a5002a 0x20407e80af05f6) (w 0x50e0788147068e 0xa141b8823705a9 0xaac09f81b90d42 0xd1c05780f10032))) (q (q (w 0xd1c0a1812302fa 0x2bc0788019028e 0x6fa091c08101fa 0x221c058888f068e) (w 0x2c605780f10246 0x9840ca82150055 0x94460f81bb12c6 0x19f43a587b904d2)) (q (w 0x4fe0188123962a 0xe4405780190d2e 0x3c404080b10cfa 0x3f2058c0af0b2a) (w 0x3a078c08101fe 0x31fc3578b250532 0x1a5c0a380fd068e 0x3c404080b10bce)))))) (q (q (q (q (q (w 0x3e0588089015e 0xbd402f854301a9 0x204057800f01fa 0x179c2cb80a10162) (w 0x22604080fd0162 0x224007808d105d 0x2bc34b813f0062 0x21d2007c00f0032)) (q (w 0x1a5c040800f001a 0x2bc2ca80b10abe 0x179c22f805a801b 0x384006400f844a) (w 0x142c0078056801b 0x9d45b98332801f 0x162c07d886b0062 0x1a5c341823308f6))) (q (q (w 0x218a00cc00d015e 0x162c4148019051a 0x3405780fb10d2 0xe9c01483c88033) (w 0x1fac2bf84d3003e 0x1ef40e481030d42 0xd8c4bb88e110ce 0x21c4318834700be)) (q (w 0x21ac6148a530d5e 0x179c32a80af01f6 0x15e00680311052 0x182c62d84490efd) (w 0x2dcc28d80130ba6 0x1aa4511869709c2 0x165402b405b8bce 0x2bc34b868300b6)))) (q (q (q (w 0x15e006801910ca 0x16e1a3836311c9 0x138c133840b1261 0x210c09880a90a4a) (w 0x22627081690216 0xc6435080cb10cd 0x2860188a2315de 0x12ac05080890f79)) (q (w 0x1384330867702ae 0x31fc5978a1710e2 0x20f4435803100b6 0x179c43280af01f6) (w 0x3402b88630032 0x1a8202bc00d1052 0x20a4018805b130e 0x3c065886710c6))) (q (q (w 0x3ec02b80191446 0x1254006c0af001a 0x86c0d58d46801f 0x260462c81aa8033) (w 0x394077876480af 0x2262b1833880b7 0x49a050c2571171 0x1cec1b5804100b6)) (q (w 0x4a054c8b109ce 0x1f3c0178099094e 0x2ec0418bdd0152 0x1e41048c23017a) (w 0x10d421f84370f1e 0x3c458847b0a66 0x3c439852f049a 0x2240ee402f8f72))))) (q (q (q (q (w 0x2ce45a68c0d0092 0xcac625821f0cd6 0xaac488884f047a 0x20e2044c2f90f72) (w 0x52423d808904ae 0x1bfc36c84f309de 0x1ee45b7871b16e2 0x2914236861300ae)) (q (w 0x30b2044c4ef0f72 0x49c3ba89590106 0xe845d340999a16 0x1dd44ac84a90266) (w 0x26403c80770036 0x10412b808901a2 0x1ee42938b7106d6 0x13bc270824d15a6))) (q (q (w 0x13cc299843f086a 0x26612b874a8113 0x213a044c02f0112 0xdda054c9111a8a) (w 0x20c090812702ba 0x95c3c68079185a 0x22429740af8836 0x2c617180ba8113)) (q (w 0x2384562831d02a5 0x58c62586e71262 0x198c17c801d07aa 0x95c4388829049a) (w 0x52427784e509e6 0x49a05dc86b0f72 0xd1c073805502ba 0x20c12b88711182)))) (q (q (q (w 0x1dfc03c8209017a 0x2ec2988435087e 0x2c2017c02f0112 0xcfc5b140899846) (w 0x2ee15488b88163 0x2f600787af05ea 0xbe406ac7230f6d 0x267456d893281c3)) (q (w 0x1e42073c0dd148a 0x38607080e70e46 0x13bc331808d00ad 0xbe441c405789ca) (w 0x13cc07087ad01ce 0x1be41b5800100ae 0x9343dc873716e2 0xbc05e84e509de))) (q (q (w 0xd1c1aa88ac81c3 0x20cc3d3869f0192 0x2f407085b50b62 0x8240a040bd805e) (w 0x2f429740c980f2 0x13cc39187bc817b 0x3c4398bb310e2 0x3243bf40e18f3a)) (q (w 0x3842988435087e 0x3c4398bb310e2 0xbe01780bd0f3a 0x2f600782d71075) (w 0x16e068835d00b5 0x60c099801b1a16 0x20ec17c814b068e 0x11ec05e87cf0232))))))) (q (q (q (q (q (q (w 0x2f600784e11162 0x267202dc8b100b5 0x342c0ce82f901a2 0x84c03182771076) (w 0x104c44e87cf0796 0x106c05e808d05b6 0x28600785290142 0x308c04484450025)) (q (w 0x20c5ee40bd8412 0x16c03c8c2d024e 0x10d421f84370f1e 0x20e00780a10a56) (w 0x3bc1028041000d 0x6a003c0d101ca 0x4ac35140418266 0x95c3e640a186a2))) (q (q (w 0x33c31784928193 0xf2c2328133074e 0x342c08c80630036 0x138429484f30f6e) (w 0x106c61d80ae81c3 0x3842958435087e 0x20c1df8833000e 0x342c020818281c3)) (q (w 0x11a410840418232 0x9bc607838d0726 0xeda072c2ab189e 0xa441af838d0e66) (w 0xd441df8057011a 0x39c02080c881cf 0x14a4279814b068e 0xbe43dc847b09c2)))) (q (q (q (w 0x3292003c3bf000e 0xd4c0548ac30092 0x2ba020c2f90616 0x52c0c786ef0522) (w 0x10d421f843b0082 0x1c2958a410142 0xefc3dc814908f6 0x26407082f90106)) (q (w 0xa435c4007805e 0x303427e86d708e2 0xaac17c87b90092 0x4040d44083983e) (w 0x62c1da80a90efe 0x290417c886b1186 0x21c204cc4f30142 0x6d413b40af84ae))) (q (q (w 0x106c0318213164e 0x26ac2e083cd10ce 0x740b183191262 0x198c474898104a2) (w 0x21ac29484e5015e 0x1ef41df82f9107a 0x1c2a057c1490132 0x1e405e86eb094e)) (q (w 0x10fc21d877f031e 0x2643de80af0a56 0x5240178829077e 0x1c439883d10d6) (w 0x3c41d4007801e 0x62406a88388133 0xbc003879905ea 0xc641a38054815f))))) (q (q (q (q (w 0x63428480830f1e 0x3c23d87af0312 0xd545b3405585f2 0x35639187ac817b) (w 0xc84070c38d0251 0x3744c1850908e2 0x11ec07380bd01aa 0x14a43dc82f9001e)) (q (w 0x2f61a384f309de 0x2f43a587230f8d 0x154279808309e6 0x11ec0178007015e) (w 0x1e4461d80d4817b 0x10dc21d80410836 0xd452080a10a56 0x1ee400780bd099e))) (q (q (w 0xbc00380af00aa 0x2ecc391887080ab 0x21cc3ce81890f7a 0x3c017800700aa) (w 0x3dc01c8556800f 0xbe59385cd036a 0xd1c46084f30f6e 0x20e4157832f06da)) (q (w 0x106c12b86590a7e 0x1c2c08aa10586 0xa8c41c40398132 0xb0c3cc8bb300ab) (w 0x1c01c80991542 0x6c23281388073 0xb6c023836900b6 0x20c08081c902d2)))) (q (q (q (w 0xdb41a388e105da 0x106c29f82af065e 0x11ec0eb8a9d0cb2 0xaac17c8581001e) (w 0x177467a820680b7 0x2862798adf06a6 0x23544748cdb0105 0x106c12b837f015f)) (q (w 0xcbc01780c8817b 0x2a9c29f82af0142 0x2bc20d858104ae 0x16c20d80bd0cb2) (w 0xe417c800708f6 0x1ebc5dd80ba80b7 0x16c01c82f9001e 0xcd42e4837e815f))) (q (q (w 0x247c2b080dd1776 0x59c31a40bb8b02 0x106c66d40bd8c86 0x1eb404185090193) (w 0x14fc15780a1017a 0x31cc54f40d585f2 0x3540e28aa70e46 0xbe415580bb0b02)) (q (w 0x20e064808281ab 0x2bc06a88d511d2 0x16c05d865908f6 0x1c01c82f90556) (w 0xbe197802e8073 0x196429f82af0836 0x2f4438405b90d2 0x1ef402d879d1766)))))) (q (q (q (q (q (w 0xabc41482f90142 0x162443486590a7e 0x160401c88731546 0x2532003c00f000e) (w 0xe6418882f1352 0x20e402dc33f0a79 0x19b430b81088143 0x198c0f0805706be)) (q (w 0x20c401c8a250142 0x20ba01cc7b91066 0x64a02ac055055a 0x13842de81190572) (w 0xb643db882f0b7e 0xc2c046898103c2 0xe432c80550cfa 0x20cc00387b90a4e))) (q (q (w 0x74c0fb40398132 0x9f445c405580ce 0x15e29387af05ea 0xe2c0ce83190701) (w 0x2674499883900cf 0x32b441782f508e2 0xe417e82ad0f32 0xa8445c4039800e)) (q (w 0x48c01181ba811b 0x11ec44e808d02ae 0xbf41568269001e 0xb7421d80408047) (w 0x2ce2020c3bf02b2 0x213c0548205039e 0x3941ea408d85fa 0x14ac272869b0d32)))) (q (q (q (w 0x12c0ca4099877e 0x7842de833709a6 0x1e12050c8e9003a 0xcfc05881770fa2) (w 0x10fc1c68098815f 0x44c044409994de 0x222058c1370266 0x145c197815f015a)) (q (w 0x2c40bf8183012e 0x31f2044c2a70232 0x1124295801309c2 0x4640448435088a) (w 0x26405787cd0f1a 0x23406884fd068e 0xefc1568c1f08f6 0x52401185d70082))) (q (q (w 0x307c13480a105fa 0x22601185d7055a 0x1a7c183833f157d 0x16d42d883090e96) (w 0x1c3dc80230112 0xfc403d40238072 0x11b405482cf1362 0x1ee17e85d708e2)) (q (w 0x5dc00981350525 0x22619f89710e3a 0x11c2020cc730081 0x374174898301c2) (w 0x142046c3bf05fa 0x7440cf80db1616 0xa8c18c87a503ce 0xd1c17e85d716c6))))) (q (q (q (q (w 0x6c2028c7730696 0x1443d6801d1616 0x1e8c1a5807b0132 0x307c020808d055a) (w 0x175c020814b0bae 0x11c2020c2fd077e 0x374284891100ce 0x1043d383090e96)) (q (w 0x1ee4007847b00ae 0x8c003803905fa 0xe611f84928047 0x21ba020c659023d) (w 0x4a028c47b18c2 0x1c2202bc4d10986 0x7e2033c31d0646 0x2ecc45a407b9616))) (q (q (w 0x13cc0c48d7a811b 0x290c01d8052812f 0xd541bb8127041a 0xee20d80791ade) (w 0x83452180371559 0x35bc1aa837700ea 0xde20d80790076 0x1f2c01b80970f15)) (q (w 0xde44687ab0e46 0xdba029c7ab011a 0xfdc30585f70502 0x17244958cbb0606) (w 0x22d203ac599060e 0xd3418c8075064a 0x14c5478a251132 0x1eac34b805108ce)))) (q (q (q (w 0x11ec63040539146 0x25e350889880eb 0x7a204cc41b04b1 0x286107827700e6) (w 0x84c050819d0599 0x28620d88370556 0xc940508a451131 0x37404c88b502b6)) (q (w 0x332445a40998f56 0x22641a68319064a 0x37404c8a8f0b4e 0x14c45b807510de) (w 0x22da029c8370f56 0x22dc046832d006e 0x226201bc7ab065a 0x119c06e82a30962))) (q (q (w 0x21ba028c7ab00a2 0x14445a80751776 0x1eac0298037151e 0x1465d988b6806f) (w 0x60201bc499006d 0x11940998493005a 0x275400d402d8232 0x18bc31681191a16)) (q (w 0x7bc19787d280a7 0x325a03ac93f03e2 0x23645480d106ba 0x14c00d8d010059) (w 0x1254437808d1a16 0x95c45a86631a76 0x2f2a046c8a3006e 0x198c20d808d068e))))))))) (q (q (q (q (q (q (q (q (w 0x23601b8257116a 0x22d404680330f95 0x22da019c03704ae 0xdc20d80330dee) (w 0x18a431980388067 0x172452a8ae5107e 0xcfc38e8971060e 0x2dbc1c68a6e8073)) (q (w 0x23621f852b0b1a 0x61a04ccae518dd 0xdb419d852f09c2 0x1e2c0c782a71702) (w 0x1c1438686eb011a 0x32e457483470696 0x215c15582f7171a 0x22d40b481491152))) (q (q (w 0x228c08c88370e46 0x12544378033006e 0x226402d88b4811b 0x1f2c41b8a2511aa) (w 0x228c24a886f011a 0x14b202dc033006e 0x62c57489c502f6 0x16743c5408d887e)) (q (w 0x1f2c41b8a8f011a 0xcc02d88b704ba 0x2162019c8a3006e 0x223202dc1171702) (w 0x40c35d40338066 0x1264019408d820e 0x325c0f280468067 0x22c57240a1824a)))) (q (q (q (w 0x8c43f1815f0302 0x47431b82af065e 0x4e446a87cb0266 0x6c039807908ca) (w 0x22d441b8659024e 0x28419688b704ae 0xdc01982210836 0x1cc08c807080e7)) (q (w 0x95c19688b5116e 0x22340198837006e 0x10cc03e878a80e3 0x25c401c883f1132) (w 0x46401980370e3a 0x67427e82ca8073 0xb6434085bf0aae 0x1ce2cb86630556))) (q (q (w 0x14aa045c1190131 0x1c3404583eb16de 0x1cc1a383510696 0x10fc03e889906b6) (w 0xcc454885708f6 0x21bc01b8169111a 0x22d403882ab171a 0x21464b8b8680e7)) (q (w 0x118c0cb88fd0082 0x106572883f0116 0xa5c02d832f1985 0x308c2248087024a) (w 0x46421982a70082 0x20dc54780728083 0x21bc01c80410f16 0x1c44468033092a))))) (q (q (q (q (w 0xde01b825d116e 0x21bc151816b1131 0xc5201cc033092a 0x2262020ca230bce) (w 0x1042c08597055a 0x22d401988d5116e 0x125443788370072 0x223403880370f96)) (q (w 0x6dc0fc40338932 0x940194037839a 0xe66028c6e8067 0x24ec1b181f104c5) (w 0x13ac27688b70f96 0x21fc32789570083 0x4bc451405b8066 0x16c45b814f00e3))) (q (q (w 0x16e019887f0082 0x181c2f584730c69 0xc1c2e481930b2e 0x137c46988a3012e) (w 0x13ac41b803310fe 0x2712039c03310fe 0x1f64518837151e 0x16c03988b7029e)) (q (w 0x21fc45a80c3125a 0x24ec169405b8066 0xcec46740738836 0x11844e5847902c2) (w 0x12dc13b40878266 0x106c11085e70196 0x35ec3c5407180e2 0x624028807100f2)))) (q (q (q (w 0x1cc3e584ed0cfa 0xb4a028c03310fe 0x16c02887ab0476 0x13ac14788b680a3) (w 0x7ac127407189c2 0xaac46083510696 0x21fc038807c8117 0x234c04540718066)) (q (w 0x21fc45b8837151e 0x27e43c5407d8066 0x24ec36682a70f56 0x20da038c07100fa) (w 0x1c43e588b7074a 0x4ba03ec03310fe 0x22e019887f09da 0x288c37b8be70f55))) (q (q (w 0x1f2c03e808b1146 0x1c6019887f00e2 0x287203ec033025d 0x1c402840978b1a) (w 0xec376405180b6 0x10439182570f96 0x21fc0288101116a 0x20da020c0730066)) (q (w 0x1f2c019887f0216 0x2982020c0510082 0x21fc08587cb0e46 0xa2c0c1405b8066) (w 0x2b3c51183111146 0x16c49d8363140a 0x21fc080810b0f96 0x10402888370066)))))) (q (q (q (q (q (w 0xc5c0c7852e8083 0x23041a8870d0dde 0xc8c45b84eb1152 0x1c8c45a8325063a) (w 0x22dc02083a50f96 0x14641b803310fe 0x1f2c451810b0115 0x1f6c41b868f029e)) (q (w 0x22d406184df125a 0x10418c803310fe 0x27c438c405b80a2 0x13b43e583630b42) (w 0x244451407189c2 0x209a039caef1446 0x42c03e88a31446 0xaac03880730f96))) (q (q (w 0x1eac11d8837151e 0x21fc028805b064a 0x10602083190066 0x2bbc34780570805) (w 0x16e24f888c80a3 0x2a2a038c23b0171 0x1eac019887f00b6 0x1c443740738082)) (q (w 0x21fc039805b00ea 0x1c6020888d0066 0x2e202dc04100b5 0x22344ee87ab0d9a) (w 0x21fc02d886f0082 0x1a3c01c40738066 0x77a01cc51306c6 0x22640d184b101ae)))) (q (q (q (w 0x22a456388a30196 0x20dc15586b30186 0x1144020888d048e 0xcc43f805b10de) (w 0x1f2a038c07300e2 0x1c4080810b0072 0x21bc41b89dd0f56 0x2234019887f00b6)) (q (w 0xb2a019c0730082 0xca01cc2c7168e 0x1cb40764025804a 0xb243b1896c8067) (w 0xe5c5b740418556 0x94011879c80b7 0x94011887280e3 0x1d618788a480e7))) (q (q (w 0x1f63d680110f3d 0x2302045c30d1101 0x218a048c17102e6 0x2660128865000e) (w 0x21cc44880231105 0x2202050c025001a 0x21a2056c8b9001e 0x21c2057c0250046)) (q (w 0x1092058c0250046 0x2cd411685e309ca 0x146205cc663049a 0x2ee39c845d07a6) (w 0x222205ec0231051 0x2242061c5b11922 0x26a06ac875001e 0x4ec41c40d788b6))))) (q (q (q (q (w 0x1ee55d807a81b7 0x2d2070c24d0e0d 0x94c1e6822f071e 0x244205ac43f0cc6) (w 0x396012884f047a 0xabc1cf84c10c69 0x8841ad853f0b92 0x39e15186450cb2)) (q (w 0x6542b3843b0145 0x28e08883c9079a 0xc00080290042 0x942c488d50f72) (w 0x187406b86c08043 0xc0429d80b31726 0x1c1438686d70042 0xaac3dc8911044e))) (q (q (w 0x162417c86631972 0x7c0514021804a 0x23543dc80030052 0x2e2a00fc0250b12) (w 0x18742b1856500b6 0xaac33180c1018e 0x16e012858905f2 0x16c0718001003d)) (q (w 0x1ee4111870d0daa 0x9417c8bb31972 0xbbc024811a8003 0xbe4155834b177e) (w 0x1b5c000401f804a 0x6010801f0e0a 0x642010c01d0049 0x274212405b8a76)))) (q (q (q (w 0xeb41cb81bd05f2 0x27601285891752 0x9415582f918c5 0x10ec25683c68147) (w 0x198c105896e8167 0x63c03680b48183 0x1c3437587610172 0x1ee42eb88d50e0a)) (q (w 0xbf40d18bbf1766 0x63a05ac0250b2a 0x1bac244806d0122 0x1a1c382822f03e6) (w 0x13ac64882510a5e 0x942ca813d1766 0x4f4128870c8123 0x1b401b8930818f))) (q (q (w 0xe5c17e816f0032 0x26a00cc0250b2a 0x31c00c81a3177e 0x2ea40de83970e6e) (w 0x942ca808105fa 0x2e142254019875a 0x9404081850fc2 0xde387872f075a)) (q (w 0x14ac19284ed02a1 0x10ec05983c70796 0x1ee438686ef006e 0xde1d680250b2a) (w 0x26e52b8c71012d 0x8e4060806d02dd 0x6f41cb801900b6 0x165404082fd1752))))))) (q (q (q (q (q (q (w 0x21d200cc3ad004a 0x5c432405b8116 0x3c07488908117 0x21ea056c0ad00b6) (w 0x4400b40938126 0x5e18f805b0012 0x8aa060c00d10e5 0x2e2c202818f0872)) (q (w 0x1ee45b7852f0a56 0x31e35f86e90e1a 0x2a440cc850118cd 0x38e07c802481af) (w 0x12e464740e98932 0x69454840ed845e 0x34f41c980ed1896 0x58c24a8099172a))) (q (q (w 0x22243dc8663003a 0x9441682f901aa 0xd4c0e3897681db 0x223c39182950f82) (w 0x20b417c841b01da 0x35444388850442 0x38e01280e301d2 0x3a601281190359)) (q (w 0x230a055c0ab0049 0x84331816301ae 0x126405540d786a6 0x2eec01787a08157) (w 0x125406b88650f82 0xabc073841b111e 0x85c44480d50a86 0x196441682f90a7e)))) (q (q (q (w 0x9407181c3110e 0x127c047402f8156 0xbc23d82e50157 0x2ac01740d7804a) (w 0xdd4436820e8157 0x287c20d87bd1856 0xbe405582210116 0xbc047800901ae)) (q (w 0x127c06040ab804a 0x23c05580250012 0x127c1e840ab805e 0xbc23d808f0156) (w 0x46c164408f804a 0x125402c40ab858e 0x35e03c81c08183 0x49c1068101056d))) (q (q (w 0x38e01280790412 0x1e344fc84e1165d 0xcc43e6836301c6 0xb240ce802701a2) (w 0xaac17c87b9058e 0x39e012855f011e 0x24ec1b789d70ae1 0x9407383191446)) (q (w 0x8ec03e40e79172 0x4423d88b901ce 0x872073c0250182 0x2aa076c6d30dfe) (w 0xaac01282f9021a 0x9c02680c481df 0xbe415582c9058e 0x9441ac40c5804a))))) (q (q (q (q (w 0x65413380c509da 0x3b439080ef11c2 0xbe416382c9004e 0x23c01282e70556) (w 0x10fc03483cc81db 0xc6420d837680d3 0x157c23380c101da 0x8ec41d40c181ce)) (q (w 0x5343db40e78182 0x20ec594893b086a 0x157c04782210836 0x30606080e70f32) (w 0xb9c46080c90189 0x2d2a064c02509d6 0xc64110841b157e 0x23c23384eb018a))) (q (q (w 0x157c060802505f2 0x6741a8804481cf 0x1343dc80d71696 0x13ac59682f90556) (w 0x884012855f011e 0x23c27589f90f1a 0x119c06480e70abe 0x442af808f0182)) (q (w 0xb440604045804a 0x13620d855f011e 0x78c2bc89d91a05 0x13419783130bd6) (w 0x884022847b0f32 0x20e40608bb30836 0x1160128011008a 0x26042f480b7134d)))) (q (q (q (w 0x189c31b808700ae 0x1efc09980cf0c5e 0x1e44758461092a 0x11406080770036) (w 0x136079841b0442 0x94026809f008d 0x11e20d822108ce 0x235402384950f3d)) (q (w 0x114060855f011e 0x11e060866318ae 0x13612b84951101 0x114026849500f9) (w 0x1efa026c025008e 0x23c440872318e6 0x114023804d092a 0x114415855f0182))) (q (q (w 0x13dc0124045892a 0x1142af808f0a4e 0x29041f68902808f 0x23c2758c910192) (w 0xbe43318163003a 0x1c023404d804a 0x94022855f011e 0x4ac2658270808b)) (q (w 0xbe40ea826d16ca 0x1e92023c0250556 0x229445382e70476 0x10202bc045004a) (w 0x2ec417c80ef01d6 0x1e42020c0250b12 0xb9c0cd83630476 0x13b46c44077804a)))))) (q (q (q (q (q (w 0x38c034878e80f3 0x43c066837d0052 0x19c03c8ccf00ee 0x245c02380a30082) (w 0xbe43dc8589075a 0x119c00880570556 0x27e2023c02505ce 0x33143c68d4b19a6)) (q (w 0x9c06980e30d76 0x25b402080d1033a 0xbe43dc819b0592 0xd8c0128bb10556) (w 0x22e41d680790f9a 0x63412687e080ef 0x1b14651878d0e5e 0x9c0d380d301c6))) (q (q (w 0x66c4b68041033a 0xd8c03b80e501a2 0x2ec41d680790f9a 0x11c1bf80931172) (w 0x119c02287b900ae 0x9e012801105f2 0x9c020c49f0385 0x200c106402780b2)) (q (w 0x2f9c3db4047868e 0x106c11d893b0f32 0x9e013883b0082 0xf3a02bcbe70385) (w 0x2ea43854027804e 0x177c1cb81db0dfa 0x20cc1618b8b075a 0x9427580c91062)))) (q (q (q (w 0x10402cc0450f72 0xb8203bc02708ce 0x36c020807989d6 0x11403b837f00ea) (w 0x1de0128011004e 0x21ec2338bb30001 0x21e401380211972 0x9402282f900ee)) (q (w 0x1dc41580770e26 0x21e0c680e08003 0xed43c081010075 0x95c3df8c9f18b6) (w 0x9c34b805b0e46 0xbe403b80011102 0x9400080db004a 0x9e03088728003))) (q (q (w 0x36c05f858900f1 0xee01281b300ea 0x20416184af0099 0x94275805908a2) (w 0x21ac04e404d808a 0x70c1728009003a 0x9c01d804d011e 0x400587b90cba)) (q (w 0xd92004c025008a 0x20c342401d8e46 0x1ee402e81c302da 0x220c331887b10c6) (w 0x114000800b0012 0x9e004882b004a 0x4013801d0365 0xd412b8476803b))))) (q (q (q (q (w 0x220c3dc801d09e6 0x11443d88630016 0x24013805b0366 0x9c06d80250002) (w 0x12540034001804a 0x1e82003c0250002 0x1c8c3e040098932 0x223c12b87a08017)) (q (w 0x11c200ec0010932 0x3746af86c10052 0xbbc081801d0a12 0x9143dc835303b2) (w 0x9417c802f0556 0x125424c80991112 0x223c005800108f6 0x11c2005c0010932))) (q (q (w 0x23439c89ab01be 0x1a1418e8067085e 0x16c42b181030c3a 0x2a444bb82ef09f2) (w 0x11ec3dc83531186 0x198c17c82ab048a 0x7601280010042 0xc640ce804706d9)) (q (w 0xaac619884f0596 0x30ea010c02505f2 0x494029802d09c2 0x1e8420d80210036) (w 0x3a43e088651776 0x2c00e8499092a 0xbc01282f9008a 0xbc2c4800108f6)))) (q (q (q (w 0x2e000847b004a 0x1c005849901a9 0x2e012800108f6 0x2c00384991059) (w 0xc6c51340018002 0xcf408188ef0cd6 0xaac1a9870305de 0x9400082fd0f72)) (q (w 0x20b403f87c0800f 0x401280d5110e 0x8c5608ae88017 0x12540008025015e) (w 0x2e23d84990016 0x125424c80b1111d 0x10c1d880328037 0x3640cf88ef0e12))) (q (q (w 0xc64427896d01a6 0xc1c044837300e2 0x21ac43383470696 0x8c4e28ae9131a) (w 0x175c23d87b9015e 0x464012800105fa 0xdcc2878008803b 0x22141a383070112)) (q (w 0x221c4328a2515d2 0x126424a801b003a 0x417e800b0232 0x12540394009804a) (w 0x3c23d8009015a 0x29bc0c74009804a 0x26040c289b3049a 0x1c3435f86ef0eae)))))))) (q (q (q (q (q (w 0x8c128898d10d6 0xbf40ab80af1766 0x6e00085d7004a 0x411785df0581) (w 0xdac1628054803b 0x1c24342801d07ea 0x22244438ae90696 0x126424a801b10ca)) (q (w 0x175c331800b02d2 0xbf400481570f72 0x282004c0250002 0x11ec0048499092a) (w 0x20b405e80248013 0x24005c499092a 0x40c33d80aa8013 0x23540ac80a911c2))) (q (q (w 0xaac00383530e06 0x9400082fd0bae 0x1c40328866800f 0xbf43dc871d0546) (w 0x8c43580090002 0x15fa00dc495004a 0x25dc2e881c918be 0xd1c47e83b90bd2)) (q (w 0x1e744b880890026 0x6c151886700ca 0x196400082fd0f72 0x1c3de81190012) (w 0x8c007807310d6 0x8c4388495004a 0xe7200dc025092a 0x63c0018a6f1356)))) (q (q (q (w 0x1d8430e80b90176 0x88c396873d0dde 0x2d4384870d0e0a 0x157c23d87b904a2) (w 0x1c2eb82ab0012 0x198c0ab802310d6 0x1254039801b1766 0x9400082fd001e)) (q (w 0x126415188848007 0x12540048001055a 0xc045804f0006 0x1c0c19b401b892a) (w 0x22243e085d704d2 0x55c155889110ca 0x1264012800105fa 0x3c24a80030036))) (q (q (w 0x1264432401d804a 0x13f420c806e8043 0xbf43dc88c11522 0x1e0a011c0250002) (w 0x9e031806d022a 0x9c05382ad0779 0xfac011834b0e1e 0x22240ab847b0f72)) (q (w 0x22442eb8bbb0f42 0x9400082fd001e 0x2e9c0428b86801f 0x47c47e819717c2) (w 0x4c231813718fa 0x4e05281190cb2 0x4c1ad82ad1109 0x2eec0b487a1001e))))) (q (q (q (w 0x1254001801d0042 0x417e801b0012 0x16540058499004a 0x1f32001c0250002) (w 0xc01287bf0022 0x10ac4e881948013 0x2cec00a805f0a42 0xc06d80010576)) (q (w 0x119c003400b804a 0x1e01280030126 0x79c48880390cf5 0xd3c002cce7000a) (w 0x1ee4471813109da 0xc049800105fa 0x1c1e782ab004a 0x417e80030e06))) (q (q (w 0x1e1558467004a 0x2bac2758a410009 0xc04982fd0f72 0x42eb82ab004a) (w 0xefc5748202800b 0x1c141a386610ec2 0xc8418d837314aa 0xc1c00085d70632)) (w 0x1f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,434216),(1,1761333),(2,314474250516254307658628522037),(3,64379875155436974773805087),(4,959353590370443294),(5,77078319199903178176823349),(6,17114497145),(7,5132016644649171240815363747127325),(8,139102516093015),(11,1139528361791397984),(12,314474552821523209207316652073),(15,314474552009668293987433414677),(18,983093),(20,544973491754409989),(21,38085074311363110877102110),(24,52),(27,170158797820749188370643529242481009197097),(30,68726724927517),(31,1144053407936053374),(32,14363041888),(33,2150148362716445149295238034038788),(36,4464391319804625461255),(40,9408798847677265846420),(43,1008923970113888285),(46,1013427578130604118),(50,20106723629186895638261836309976129565),(51,14610384314609596538926),(52,468427692124020741),(58,1035945570361876582),(61,9683608126274857904413064577424618274087306854404),(62,7896165816038547464220),(64,66527433515093),(67,122408425186410817409753105),(72,2576175536713881281385731740500009),(73,117656066662507),(74,31434137593042084462665764),(75,463922444504473638),(77,77076031231611611451301926),(78,2576175536713918129826338148098092),(83,572025879132758024),(85,207992062553512160146063810566),(89,4612154446120116338748),(90,21104029996760115604730904104241823785),(97,1008876143908839511),(98,28412966872747968806952988),(99,1416267478904393587073717734740280283431665690),(101,140203236565206),(109,117656066662454),(112,14942434715138039234592),(122,37782769240630391422230569),(135,14647106643980540108804),(152,3209999211993493839903),(170,1139536064412590180),(171,4611938250246647554089),(188,1134992872098414645),(202,544965795038674966),(217,138552828133500),(225,15034138720),(254,170161290184056315065168550072900196139026),(275,562982392772861972),(278,13503588686185123004494),(279,69827377619015),(282,172884214037704913400008563384017880539189),(293,139103724937380),(294,6510190624),(296,8389091381),(308,4464494902046164852741),(317,468427693265363014),(326,77072858387118535607771177),(337,139103724937428),(338,549493036447866899),(342,468429892288421929),(344,9371959417022582866041),(350,963886876610854966),(387,16980418737),(411,309517049491750065000505458692),(417,1393961289187789402338502962178493801658728452),(465,53332421566496),(487,14362329174),(490,15053020595190753755202),(493,53332153065504),(542,123314344715804304164274193),(597,563017030140936269),(625,53332421566486),(644,3136216739298283003933),(678,2150192940043835355005619037085725),(723,454893802491289620),(738,1639370194458083372),(747,571987392802971689),(848,454896551404675113),(855,140203706269886),(858,1751936540138848260),(861,1787965337157812228),(863,1751958533056086060),(866,1842008532686258180),(882,3318043),(887,3318049),(891,17114202269),(898,1769972931565568044),(900,1783483730447679532),(902,1819512527466643500),(903,1842030525603495980),(926,218259904036963),(988,67),(1010,1026879545892315177),(1059,4686017978109585170463),(1063,544968543952085012),(1086,3837174991453258162181),(1093,3837174995301750185989),(1117,56631157776466),(1130,572025878662799391),(1136,544969643463712790),(1137,3210012722792375951391),(1157,1148544913472061599),(1176,262470492037476332793191841836),(1201,2150098843603716459575852614696964),(1206,270246767659229220),(1211,279253966913970214),(1216,8523849836),(1222,3800484173536549052457),(1241,1639370194458026028),(1250,3800281511003427250198),(1254,4612140914978859687977),(1286,139102516404381),(1308,423386199433338911),(1388,105011816611870),(1396,463904850171043881),(1397,3209985700644520271879),(1413,3910970979345934680080),(1442,11878711312),(1460,495453140528414807),(1467,436900846203306001),(1478,4611938249146934599721),(1485,232759024621416237632183123972),(1497,69827377405981),(1501,562996686424023069),(1503,562982392772861988),(1540,4612230984222426505236),(1551,5704687635),(1570,391843957598109715),(1580,68727664451629),(1581,53332622434321),(1606,2576128491667288936085707345477676),(1615,1144031963700273247),(1639,2555846071786624006220452909531158),(1651,51682885427219),(1661,572025878663061566),(1685,495453140528382039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xd2c386808700f5 0x1d44e28ae90086 0x3640ce819f0496 0x3c427896d01a6) (w 0x28343cf806502aa 0x1c00480930f72 0x119c00288810bae 0xc012800105fa)) (q (w 0x314270890a801f 0xa3418c833b00ea 0x119c00082fd00a2 0x3c45c80070012) (w 0xc03e80f31102 0x2c03a4013804a 0x36c00082fd051a 0x22e40018881004a))) (q (q (w 0x2204009854d1136 0x24049800105fa 0x9406d800f000e 0x441e740078006) (w 0xc06d800f000e 0x1e0018041004a 0x2600188d5079d 0x17144d983ef0799)) (q (w 0x63c070400b9302 0x1bbc3ab800b00da 0x1ee4128870d0d7e 0x89a005cbb30002) (w 0x9400082fd003e 0x2c4c680b4801f 0x175c01282fd02ae 0xc004887b0002)))) (q (q (q (w 0x238402480aa8013 0xaac012800105fa 0xc00483ce8017 0x122411782348013) (w 0x1aec43e82eb09c6 0x3c673870903fa 0x2ecc67d84eb0186 0x149c0ab87b90bae)) (q (w 0x417e82ab15d6 0x62c5bb4011804a 0x222c2558b0b1262 0x339c4b1861303fa) (w 0xd3c0ca84e3090a 0x238c085813109da 0x417e81570f72 0x1a45854013804a))) (q (q (w 0x43c0fe80291116 0xc740338ccf020a 0xbf40ab82ab0f72 0xaa00ac0250002) (w 0x55c00a800b04a2 0x44012800105fa 0xe8c1ea400b8026 0x1b40c7824d07b6)) (q (w 0x1ad413086e903f2 0x31144bb81a10d8a 0x1ee400581cb012a 0x417e82ab15d6) (w 0x52005c013004a 0xbf40d186a1012a 0x5615580250002 0xfbc05984810a55))))) (q (q (q (q (w 0x258c3ae81950b8a 0x34c06c82510d8a 0x2c6048325007a 0x2bac0ab87b9002a) (w 0x9400082fd0556 0x119c00480130022 0x2da4065889e8017 0x16c42d988b10fca)) (q (w 0xc00480110016 0x2602084670002 0x29c1e6843d1615 0x115c014806b1116) (w 0xa9430e81fd0686 0x3c384870f0e7a 0x27433185d70556 0x9400082fd02ae))) (q (q (w 0x24003400b8f72 0x316404840098006 0x198c00087b90032 0x2441588330386) (w 0x3e24f80070006 0x94430d8b8d006d 0x34ac45d809704d6 0x20cc003800105fa)) (q (w 0x20c401281c31056 0x3c41d80030196 0x2e32009c009105e 0x177401b8b690c32) (w 0x26c35781cd04a2 0x4c27084ed15b2 0xbf441780cb1062 0x20ac41980070002)))) (q (q (q (w 0x940e1800f1076 0x1e62009c0030012 0x2d14007883b0dee 0x13b462d80570012) (w 0xc00481c31056 0x5e40798050802b 0x543db89cd0632 0x9400082fd0026)) (q (w 0x3c41d80070cfa 0x1e7a003c49f0012 0xdcc18c833f0a12 0xa8c03a8ae9068e) (w 0x9400082fd060e 0x2600188630366 0x218c00482ad02a9 0x6cc01282bd0002))) (q (q (w 0x12004c0070006 0x6cc01f80090102 0x1c0e182bd001a 0x220a002c0250006) (w 0x235464f88731472 0x94006800302d2 0x4b413d80c68013 0xcdc37281950096)) (q (w 0x175c60f870d12c6 0x220c5dd825104d2 0x343dc887b10c6 0x70c002800902ae) (w 0xbf40018007057a 0x21ca004c0250002 0x1400480810022 0x1c15e800d0386)))))) (q (q (q (w 0x6ca002c0250006 0x1c0028527002e 0x12004c003004a 0xc012800700ba) (w 0x21ac5d9800a801f 0xac415e800f0102 0xc0028009001a 0x29a005c025000e)) (q (w 0x45cd822d00d6 0x4601280810cc6 0x44646838f01e9 0x1945df87050ec2) (w 0x2c0d1898d0b4e 0x204575884710d6 0x175c0048157001e 0xbf43dc80050562))) (q (w 0xaf4155800d0002 0x16540128003000e 0x188001004a 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h36 h44 h46 h58 h59 h64 h76 h80 h81 h91 h92 h96 h108 h120 h128 h188
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4028,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1022,(R u101 Z1938 101),(R u120 Z2895 120)⟩,⟨⟨(R Z272 u5 5),Z4131,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1170 85),Z2188,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z512,(R u21 Z1452 21),Z2402,Z3505⟩,⟨(R Z772 u80 80),(R u37 (R u1 Z1678 1) 37),Z2647,Z3908⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4048,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1053 21),(R u101 Z1986 101),(R u121 Z2931 121)⟩,⟨⟨(R Z349 u69 69),Z4149,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1225 96),(R u108 (R u76 Z2265 76) 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z564 u91 91),Z1517,Z2428,Z3609⟩,⟨Z897,Z1758,Z2682,Z3952⟩⟩,⟨⟨⟨Z88,Z4083,Z88,Z88⟩,(R u21 Z1083 21),(R Z2035 u56 56),(R u121 Z2976 121)⟩,⟨(R u1 Z408 1),Z1296,Z2361,Z3325⟩,⟨(R Z666 u69 69),Z1544,(R Z2537 u81 81),Z3670⟩,⟨Z929,(R u36 Z1819 36),Z2770,Z3972⟩⟩,⟨⟨⟨Z139,Z4102,Z139,Z139⟩,(R u21 Z1131 21),(R u121 Z2100 121),Z3105⟩,⟨(R Z480 u12 12),Z1339,Z2382,Z3445⟩,⟨(R Z719 u80 80),(R u96 Z1588 96),Z2600,Z3820⟩,⟨Z968,(R u101 Z1895 101),Z2824,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4033,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1031,Z1957,(R u120 Z2908 120)⟩,⟨⟨Z289,Z4135,Z289,Z289⟩,Z1188,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z530,(R u21 Z1462 21),Z2411,Z3521⟩,⟨Z781,(R u101 (R u65 Z1704 65) 101),(R u36 Z2655 36),Z3913⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4054 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1064 85),(R u101 Z1996 101),(R u121 Z2935 121)⟩,⟨⟨(R Z376 u136 136),Z4156,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1235,(R u37 Z2287 37),(R Z3258 u128 128)⟩,⟨Z618,(R Z1521 u32 32),Z2444,Z3613⟩,⟨Z903,(R u36 Z1770 36),(R u120 Z2691 120),Z3956⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4087,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1104 85),(R u120 Z2053 120),(R u121 Z2980 121)⟩,⟨(R u1 Z417 1),(R (R Z1311 u58 58) u154 154),Z2369,Z3352⟩,⟨Z671,Z1565,(R (R Z2562 u58 58) u178 178),Z3752⟩,⟨Z936,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2790 120),Z3976⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4117,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1141 21),Z2126,(R u57 Z3117 57)⟩,⟨Z491,Z1355,Z2387,Z3469⟩,⟨Z724,(R Z1605 u91 91),(R (R Z2615 u59 59) u179 179),Z3854⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 (R Z1904 u69 69) 101),(R u120 Z2838 120),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4039,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1038,(R u37 Z1961 37),(R u57 Z2923 57)⟩,⟨⟨(R Z326 u5 5),Z4140,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u120 Z1215 120),(R u108 Z2205 108),(R Z3208 u128 128)⟩,⟨(R Z534 u12 12),(R u85 Z1481 85),Z2417,Z3545⟩,⟨(R (R Z802 u12 12) u32 32),(R u36 Z1725 36),Z2662,Z3940⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4058 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z2000 101),(R u121 Z2939 121)⟩,⟨⟨Z385,Z4160,Z385,Z385⟩,(R u57 Z1248 57),(R u101 Z2304 101),(R Z3262 u128 128)⟩,⟨(R Z644 u5 5),(R u96 Z1530 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3645⟩,⟨Z920,(R u36 Z1775 36),(R u37 (R u21 Z2716 21) 37),Z3961⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4092,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1108 85),(R u57 Z2067 57),(R u121 Z3027 121)⟩,⟨Z459,Z1319,Z2373,Z3412⟩,⟨Z683,Z1571,Z2580,Z3769⟩,⟨Z945,(R u37 Z1875 37),(R u120 Z2794 120),Z3981⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4122,(R u76 Z172 76),(R u76 Z172 76)⟩,(R Z1154 u151 151),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u121 Z3132 121)⟩,⟨(R u76 Z497 76),(R (R Z1365 u59 59) u155 155),Z2391,Z3488⟩,⟨Z730,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z2630,Z3872⟩,⟨Z995,(R u37 Z1911 37),(R u120 Z2842 120),(R Z4018 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4043,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1044 21),(R u37 Z1972 37),(R u57 Z2927 57)⟩,⟨⟨Z335,Z4145,Z335,Z335⟩,(R u96 Z1219 96),(R u108 (R u76 Z2256 76) 108),Z3227⟩,⟨(R u76 Z545 76),Z1500,Z2424,Z3602⟩,⟨(R u21 (R u1 Z847 1) 21),Z1729,Z2675,(R Z3945 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4063 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1079 21),Z2020,(R u121 Z2944 121)⟩,⟨⟨(R Z403 u80 80),Z4167,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u121 Z1271 121),Z2325,Z3319⟩,⟨Z650,(R u96 Z1539 96),Z2488,Z3663⟩,⟨Z924,Z1808,(R u101 (R u85 Z2742 85) 101),Z3967⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4098,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1112 85),(R u57 Z2080 57),(R u121 Z3039 121)⟩,⟨Z476,(R Z1335 u92 92),Z2377,Z3425⟩,⟨Z705,(R Z1577 u32 32),Z2591,Z3813⟩,⟨Z956,(R u101 Z1890 101),Z2799,Z3990⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4126,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1166 85),Z2168,(R u121 Z3144 121)⟩,⟨Z502,Z1398,Z2398,Z3495⟩,⟨Z742,Z1659,Z2643,Z3901⟩,⟨(R Z1014 u148 148),(R u101 Z1934 101),(R u120 Z2886 120),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4029,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1025,(R u101 Z1939 101),(R u120 Z2898 120)⟩,⟨⟨Z284,Z4132,Z284,Z284⟩,(R u85 Z1171 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z524,(R u21 Z1455 21),Z2404,Z3506⟩,⟨(R Z773 u80 80),(R u101 (R u65 Z1692 65) 101),Z2649,Z3909⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4049,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),(R u121 Z2932 121)⟩,⟨⟨(R Z352 u69 69),Z4151,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u120 (R u96 Z1226 96) 120),(R u108 (R u76 Z2268 76) 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u108 (R u76 Z600 76) 108),Z1518,Z2429,Z3610⟩,⟨Z898,(R Z1760 u100 100),(R u120 Z2684 120),Z3953⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4084,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1085 21),(R u120 Z2045 120),(R u121 Z2977 121)⟩,⟨(R u1 Z411 1),Z1300,Z2362,Z3326⟩,⟨(R Z668 u69 69),Z1545,Z2541,Z3689⟩,⟨(R Z930 u81 81),(R u36 Z1822 36),Z2771,Z3973⟩⟩,⟨⟨⟨Z141,Z4114,Z141,Z141⟩,(R u21 Z1132 21),(R u121 Z2102 121),(R u57 Z3106 57)⟩,⟨(R Z481 u12 12),(R Z1340 u92 92),Z2383,Z3446⟩,⟨(R Z720 u80 80),(R u96 Z1589 96),Z2607,Z3821⟩,⟨Z969,(R u101 Z1896 101),(R Z2829 u56 56),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4034 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1034,Z1958,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z293,Z4136,Z293,Z293⟩,Z1194,(R u108 Z2198 108),(R Z3205 u128 128)⟩,⟨Z531,(R u21 Z1467 21),Z2414,Z3522⟩,⟨Z786,Z1712,Z2656,Z3915⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4055 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1066 85),(R u101 Z1997 101),(R u121 Z2936 121)⟩,⟨⟨(R Z377 u136 136),Z4157,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u57 Z1239 57),(R u37 Z2290 37),(R Z3259 u128 128)⟩,⟨Z621,(R Z1524 u32 32),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3632⟩,⟨Z904,(R u36 Z1771 36),(R Z2697 u100 100),Z3958⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4088,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1105 85),(R u120 Z2057 120),(R u121 Z2981 121)⟩,⟨(R u1 Z421 1),(R (R Z1312 u58 58) u154 154),Z2370,Z3375⟩,⟨Z672,Z1566,(R (R Z2563 u58 58) u178 178),Z3756⟩,⟨Z941,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u120 Z2791 120),Z3978⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4118,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1142 21),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨Z492,Z1358,Z2388,Z3470⟩,⟨Z725,(R u96 Z1634 96),(R (R Z2616 u59 59) u179 179),Z3866⟩,⟨Z989,Z1905,(R u120 Z2839 120),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4040,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1039 u92 92),(R u37 Z1969 37),(R u57 Z2924 57)⟩,⟨⟨Z331,Z4141,Z331,Z331⟩,(R u96 Z1216 96),Z2222,Z3209⟩,⟨(R u76 Z539 76),(R u85 Z1487 85),Z2418,Z3559⟩,⟨(R (R Z803 u12 12) u32 32),(R u36 Z1726 36),(R u36 Z2663 36),Z3941⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4059 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,Z2009,(R u121 Z2940 121)⟩,⟨⟨Z386,Z4161,Z386,Z386⟩,(R u57 Z1251 57),(R u101 Z2307 101),Z3263⟩,⟨Z645,Z1533,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3649⟩,⟨Z921,Z1782,(R u37 (R u21 Z2719 21) 37),Z3963⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4093,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1109 85),(R u57 Z2070 57),(R u121 Z3028 121)⟩,⟨Z465,Z1320,Z2374,Z3415⟩,⟨(R (R Z695 u46 46) u142 142),Z1572,Z2588,Z3773⟩,⟨Z946,(R u37 Z1879 37),(R u120 Z2795 120),Z3983⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4123,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1156 85),(R u108 Z2154 108),(R u121 Z3137 121)⟩,⟨(R u76 Z498 76),(R (R Z1366 u59 59) u155 155),Z2392,Z3489⟩,⟨Z731,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2639,Z3896⟩,⟨(R Z1010 u148 148),(R u37 Z1915 37),Z2849,Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4044,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1046 21),(R u37 Z1974 37),(R u57 Z2928 57)⟩,⟨⟨Z343,Z4146,Z343,Z343⟩,(R u120 Z1221 120),(R u108 (R u76 Z2259 76) 108),Z3231⟩,⟨(R u76 Z547 76),Z1506,Z2425,Z3603⟩,⟨(R u21 (R u1 Z849 1) 21),Z1732,Z2677,Z3948⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4064 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1080 21),(R u36 Z2022 36),(R u121 Z2945 121)⟩,⟨(R Z404 u80 80),(R u121 Z1280 121),Z2356,Z3321⟩,⟨Z651,(R u96 Z1540 96),(R u57 Z2490 57),Z3665⟩,⟨Z925,Z1811,(R u101 (R u85 Z2745 85) 101),Z3968⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4099,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1128,(R u57 Z2083 57),(R Z3050 u91 91)⟩,⟨Z477,(R Z1336 u92 92),Z2378,Z3427⟩,⟨Z707,(R u96 Z1582 96),Z2592,Z3816⟩,⟨Z957,(R u101 Z1891 101),Z2804,Z3995⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4127,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1167 85),Z2170,Z3155⟩,⟨Z503,Z1403,Z2399,Z3496⟩,⟨Z743,(R u37 (R u1 Z1666 1) 37),Z2644,(R Z3902 u91 91)⟩,⟨(R Z1015 u148 148),(R u101 Z1935 101),(R u120 Z2888 120),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4031,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1027,(R u101 Z1940 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z287,Z4133,Z287,Z287⟩,Z1180,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z528,(R u21 Z1456 21),Z2406,Z3517⟩,⟨(R Z774 u80 80),(R u101 (R u65 Z1698 65) 101),(R u36 Z2650 36),Z3910⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4051 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1060 85),(R u101 Z1988 101),(R u121 Z2933 121)⟩,⟨⟨Z353,Z4152,Z353,Z353⟩,(R u120 Z1227 120),(R u108 (R Z2270 u100 100) 108),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u108 (R u76 Z606 76) 108),Z1519,Z2430,Z3611⟩,⟨Z899,(R Z1761 u100 100),(R u120 Z2686 120),Z3954⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4085,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1086 21),(R u120 Z2047 120),(R u121 Z2978 121)⟩,⟨(R u1 Z414 1),Z1305,Z2365,Z3327⟩,⟨(R Z669 u69 69),Z1551,Z2554,Z3701⟩,⟨(R Z932 u81 81),(R u36 Z1831 36),(R Z2776 u56 56),Z3974⟩⟩,⟨⟨⟨Z147,Z4115,Z147,Z147⟩,(R u21 Z1133 21),(R u121 Z2106 121),(R u57 Z3111 57)⟩,⟨(R u76 Z486 76),Z1347,Z2385,Z3447⟩,⟨(R Z721 u80 80),Z1595,Z2610,Z3823⟩,⟨Z972,(R u101 Z1898 101),(R Z2830 u56 56),Z4005⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4036,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1036 u92 92),(R u37 Z1959 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R Z296 u69 69),Z4138,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1206 u32 32) u56 56),(R u108 Z2201 108),(R Z3206 u128 128)⟩,⟨Z532,(R Z1470 u157 157),Z2415,Z3524⟩,⟨Z792,(R u36 Z1723 36),(R u36 Z2657 36),Z3916⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4056 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1068 85),(R u101 Z1998 101),(R u121 Z2937 121)⟩,⟨⟨Z380,Z4158,Z380,Z380⟩,(R u57 Z1242 57),(R u37 Z2296 37),(R Z3260 u128 128)⟩,⟨(R Z639 u5 5),(R u96 Z1527 96),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3635⟩,⟨Z906,(R u36 Z1773 36),Z2700,Z3959⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4089,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1106 85),(R Z2059 u100 100),(R u121 Z2982 121)⟩,⟨(R u65 Z449 65),(R (R Z1313 u58 58) u154 154),Z2371,Z3380⟩,⟨Z674,Z1569,(R (R Z2565 u58 58) u178 178),Z3757⟩,⟨Z943,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u120 Z2792 120),Z3979⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4119,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1143 21),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u57 Z3124 57)⟩,⟨Z495,(R (R Z1363 u59 59) u155 155),Z2389,Z3471⟩,⟨Z727,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R (R Z2618 u59 59) u179 179),Z3868⟩,⟨Z990,(R u37 Z1906 37),(R u120 Z2840 120),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4041,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1040 u92 92),(R u37 Z1970 37),(R u57 Z2925 57)⟩,⟨⟨Z333,Z4142,Z333,Z333⟩,(R u120 (R u96 Z1217 96) 120),(R u108 (R u76 Z2253 76) 108),(R Z3210 u128 128)⟩,⟨(R u76 Z542 76),(R u85 Z1488 85),Z2420,Z3598⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1727 36),(R u36 Z2667 36),Z3943⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4060 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1077 21),Z2011,(R u121 Z2941 121)⟩,⟨⟨(R Z400 u80 80),Z4165,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1256,(R u101 Z2310 101),Z3317⟩,⟨Z647,(R u96 Z1537 96),(R u108 Z2472 108),Z3651⟩,⟨Z922,Z1785,(R u37 (R u21 Z2720 21) 37),Z3964⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4094,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1110 85),(R u57 Z2074 57),(R u121 Z3036 121)⟩,⟨Z466,Z1322,Z2375,Z3417⟩,⟨(R (R Z696 u46 46) u142 142),Z1573,Z2589,Z3774⟩,⟨Z954,(R u37 (R Z1888 u5 5) 37),Z2796,(R Z3985 u91 91)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4124,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1157 85),(R u108 Z2156 108),(R u121 Z3138 121)⟩,⟨(R u76 Z499 76),(R (R Z1367 u59 59) u155 155),Z2394,Z3491⟩,⟨Z734,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),Z2641,Z3897⟩,⟨(R Z1011 u148 148),(R u101 Z1932 101),Z2850,Z4021⟩⟩⟩,⟨⟨⟨⟨Z35,Z4045,Z35,Z35⟩,(R u21 Z1049 21),(R Z1983 u167 167),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z344,Z4147,Z344,Z344⟩,(R u96 Z1222 96),(R u108 Z2261 108),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z551,Z1507,Z2426,Z3606⟩,⟨Z883,Z1737,(R u120 Z2678 120),Z3950⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4081,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1081 21),(R u36 Z2024 36),(R u121 Z2973 121)⟩,⟨(R Z405 u80 80),Z1288,Z2358,Z3322⟩,⟨Z656,(R u96 Z1541 96),Z2511,Z3666⟩,⟨Z926,(R Z1813 u100 100),(R u101 (R u85 Z2746 85) 101),Z3970⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4100,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,Z2086,Z3052⟩,⟨Z478,(R Z1337 u92 92),Z2379,Z3428⟩,⟨Z714,(R u96 Z1583 96),Z2593,Z3817⟩,⟨Z959,(R u101 Z1892 101),Z2806,Z3997⟩⟩,⟨⟨⟨Z247,Z4128,Z247,Z247⟩,(R u85 Z1168 85),Z2181,Z3158⟩,⟨Z504,Z1409,Z2400,Z3500⟩,⟨(R Z748 u143 143),(R u37 (R u1 Z1672 1) 37),Z2645,Z3905⟩,⟨Z1016,(R u101 Z1936 101),(R u120 Z2889 120),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4032,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1028,(R u101 Z1941 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z288,Z4134,Z288,Z288⟩,Z1182,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨Z529,(R u21 Z1461 21),Z2408,Z3519⟩,⟨(R Z775 u80 80),(R u101 (R u65 Z1703 65) 101),Z2651,Z3911⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4052 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1062 85),(R u101 Z1995 101),(R u121 Z2934 121)⟩,⟨⟨(R Z375 u136 136),Z4153,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u120 (R u96 Z1228 96) 120),Z2276,Z3257⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z1520,Z2435,Z3612⟩,⟨Z901,Z1765,Z2688,Z3955⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4086,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1103 85),(R u120 Z2051 120),(R u121 Z2979 121)⟩,⟨(R u1 Z415 1),(R (R Z1310 u58 58) u154 154),Z2367,Z3328⟩,⟨(R Z670 u69 69),Z1553,Z2560,Z3703⟩,⟨(R Z934 u81 81),(R (R (R u36 Z1839 36) u44 44) u164 164),(R Z2777 u56 56),Z3975⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4116,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1140 21),Z2117,(R u57 Z3112 57)⟩,⟨(R u76 Z488 76),Z1353,Z2386,Z3449⟩,⟨(R Z723 u80 80),Z1599,Z2613,Z3825⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1901 101),(R u120 Z2837 120),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4037,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1037 u92 92),(R u37 Z1960 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z298 u69 69),Z4139,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1213 96),(R u108 Z2203 108),(R Z3207 u128 128)⟩,⟨(R Z533 u12 12),(R u85 Z1475 85),Z2416,Z3525⟩,⟨(R (R Z798 u12 12) u32 32),(R u36 Z1724 36),(R u36 Z2661 36),Z3917⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4057 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1073 85),(R u101 Z1999 101),(R u121 Z2938 121)⟩,⟨⟨Z383,Z4159,Z383,Z383⟩,(R u57 Z1245 57),(R (R Z2299 u46 46) u173 173),(R Z3261 u128 128)⟩,⟨(R Z640 u5 5),(R u96 Z1529 96),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3641⟩,⟨Z908,(R u36 Z1774 36),(R u37 (R u21 Z2710 21) 37),Z3960⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4090,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1107 85),Z2064,(R u121 Z3026 121)⟩,⟨Z455,(R (R Z1314 u58 58) u154 154),Z2372,Z3385⟩,⟨Z677,Z1570,(R (R Z2567 u58 58) u178 178),Z3765⟩,⟨Z944,(R u37 Z1873 37),(R u120 Z2793 120),Z3980⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4121,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1144 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3129⟩,⟨(R u76 Z496 76),(R (R Z1364 u59 59) u155 155),Z2390,Z3473⟩,⟨Z729,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R Z2619 u59 59) u179 179),Z3871⟩,⟨Z992,(R u37 Z1908 37),(R u120 Z2841 120),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4042,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1041 u92 92),(R u37 Z1971 37),(R u57 Z2926 57)⟩,⟨⟨Z334,Z4143,Z334,Z334⟩,(R u120 Z1218 120),(R u108 Z2255 108),Z3211⟩,⟨(R u76 Z543 76),Z1496,Z2421,Z3601⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1728 36),(R u120 Z2674 120),Z3944⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4062 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1078 21),(R u36 Z2016 36),(R u121 Z2943 121)⟩,⟨⟨(R Z401 u80 80),Z4166,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u121 Z1268 121),(R u101 Z2311 101),Z3318⟩,⟨Z648,(R u96 Z1538 96),(R (R Z2485 u80 80) u128 128),Z3661⟩,⟨Z923,Z1791,(R u101 (R u85 Z2736 85) 101),(R Z3965 u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4097,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1111 85),(R u57 Z2076 57),(R u121 Z3037 121)⟩,⟨Z469,Z1334,Z2376,Z3424⟩,⟨(R (R Z697 u46 46) u142 142),(R Z1575 u32 32),Z2590,Z3810⟩,⟨Z955,(R u101 Z1889 101),Z2797,Z3989⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4125,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1159 85),Z2161,(R u121 Z3143 121)⟩,⟨(R u76 Z501 76),Z1396,Z2395,Z3493⟩,⟨Z736,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z2642,Z3900⟩,⟨(R Z1013 u148 148),(R u101 Z1933 101),Z2858,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4047,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1050 21),(R u101 Z1985 101),(R u121 Z2930 121)⟩,⟨⟨Z346,Z4148,Z346,Z346⟩,(R u120 (R u96 Z1223 96) 120),(R u108 (R u76 Z2262 76) 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z556,Z1510,Z2427,Z3608⟩,⟨Z894,Z1755,(R u120 Z2680 120),Z3951⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4082,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1082 21),(R u36 Z2029 36),(R u121 Z2974 121)⟩,⟨Z406,Z1294,Z2359,Z3323⟩,⟨Z657,(R u96 Z1542 96),(R u121 Z2516 121),Z3668⟩,⟨Z927,(R Z1814 u100 100),Z2753,Z3971⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4101,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1130 21),(R u121 Z2093 121),(R (R Z3100 u92 92) u128 128)⟩,⟨Z479,(R Z1338 u92 92),Z2381,Z3430⟩,⟨(R Z718 u80 80),(R u96 Z1587 96),Z2594,Z3818⟩,⟨Z962,(R u101 Z1894 101),Z2823,Z3999⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4130,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1169 85),Z2183,Z3167⟩,⟨Z510,(R u21 Z1449 21),Z2401,Z3501⟩,⟨(R Z771 u80 80),(R u37 (R u1 Z1677 1) 37),Z2646,Z3907⟩,⟨Z1021,(R u101 Z1937 101),(R u120 Z2892 120),Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
