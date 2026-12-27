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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046683702) (lf 57349) (lf 57349)) (lf 1433773) (lf 6510223439) (lf 17114800375)) (node (lf 112710479093893) (lf 3959857203) (lf 8389353557) (lf 3227925)) (node (lf 10671546515) (lf 16980091067) (lf 468429893160960036) (lf 3277139)) (node (lf 55528894341157) (lf 6912860231) (lf 16980484325) (lf 13087522846))) (node (node (node (lf 2483101701) (lf 16912449603) (lf 2483101701) (lf 2483101701)) (lf 11879686285) (lf 5704933395) (lf 16980599003)) (node (lf 97316511015049) (lf 270245118056103956) (lf 69825498701915) (lf 3178789)) (node (lf 10404369013426366930962) (lf 34638307647519) (lf 495453140528414790) (lf 3342701)) (node (lf 1368103) (lf 43985163288584) (lf 16040911023) (lf 14227767331))) (node (node (node (lf 1543577607) (lf 14362173526) (lf 1543577607) (lf 1543577607)) (lf 7449468967) (lf 52232641470535) (lf 139104597409980)) (node (lf 29139004465171) (lf 252231819058266134) (lf 140202833862875) (lf 3326251)) (node (lf 86321998758028) (lf 1144019321196232862) (lf 8121032807) (lf 9664118800)) (node (lf 126455515504774) (lf 1679437) (lf 1007715) (lf 123156577386536))) (node (node (node (lf 22541129293831) (lf 138553766936676) (lf 22541129293831) (lf 22541129293831)) (lf 26941055115281) (lf 16711950549) (lf 3162371)) (node (lf 14295474325) (lf 12819341499) (lf 6510338129) (lf 3350935)) (node (lf 53328528793617) (lf 1859779) (lf 16712016041) (lf 13087506460)) (node (lf 128104447385737) (lf 7449747535) (lf 2056419) (lf 12080472116)))) (node (node (node (node (lf 286727) (lf 14362894422) (lf 286727) (lf 286727)) (lf 1925295) (lf 6510223377) (lf 17114783959)) (node (lf 9961593105863934074886) (lf 92484965266054652776169490) (lf 8389402709) (lf 3211543)) (node (lf 14429642887) (lf 12685058205) (lf 9003074085041039229124) (lf 3342685)) (node (lf 88255274414894044026257412) (lf 6912794631) (lf 16980484269) (lf 125354929586206))) (node (node (node (lf 4630683653) (lf 117661971955796) (lf 4630683653) (lf 4630683653)) (lf 15906218149) (lf 102157552558725185994768402) (lf 9372081034554964132026)) (node (lf 936845489248256136) (lf 846776247694688404) (lf 69825498701903) (lf 3309861)) (node (lf 102814874558611) (lf 11732412989545260630046) (lf 128108608413863) (lf 3309935)) (node (lf 30239321546759) (lf 647245) (lf 140203773452495) (lf 15435874339))) (node (node (node (lf 4764917767) (lf 139652339056726) (lf 4764917767) (lf 4764917767)) (lf 11879702695) (lf 51682885648454) (lf 69827176546398)) (node (lf 46731190509573) (lf 66524279136309) (lf 123710025097375) (lf 3277107)) (node (lf 1302559) (lf 1556668) (lf 66527500738601) (lf 123154966773776)) (node (lf 26940786647049) (lf 630853) (lf 811059) (lf 15771959336))) (node (node (node (lf 2751602697) (lf 136354877866086) (lf 2751602697) (lf 2751602697)) (lf 11879702673) (lf 136354475983060) (lf 3252619)) (node (lf 117110136348821) (lf 9224227824150620029082) (lf 15101313232) (lf 3342661)) (node (lf 1297089471455658000) (lf 6778691653) (lf 909419) (lf 125354795368476)) (node (lf 1044928033423917192) (lf 7449862223) (lf 1859763) (lf 139650057355316)))) (node (node (node (node (lf 1204357) (lf 15302418532) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 15101206733) (lf 136905708437736)) (node (lf 96217938911367) (lf 1482805) (lf 8389402653) (lf 3162395)) (node (lf 1237141) (lf 16980091037) (lf 9003074083391570215076) (lf 3162467)) (node (lf 125906229469349) (lf 127008023109831) (lf 9298226494919463764140) (lf 136350046027806))) (node (node (node (lf 11074084997) (lf 14227955796) (lf 11074084997) (lf 11074084997)) (lf 8707709976289488437388) (lf 14430134419) (lf 8389615677)) (node (lf 3422724115) (lf 1098981675319459988) (lf 52232909938719) (lf 3227943)) (node (lf 1946378261) (lf 11732696719070564040734) (lf 8781695141208057757862) (lf 3219847)) (node (lf 56628540137479) (lf 1679555) (lf 16040927409) (lf 16912449571))) (node (node (node (lf 11208302727) (lf 15772418144) (lf 11208302727) (lf 11208302727)) (lf 12819226791) (lf 14430134471) (lf 572024230268092478)) (node (lf 10182981046450943836164) (lf 4228358203) (lf 140202699612319) (lf 3309885)) (node (lf 52231030431767) (lf 1597507) (lf 136904835916005) (lf 138548129792016)) (node (lf 3837174995301750325256) (lf 15906513101) (lf 2056437) (lf 12080037940))) (node (node (node (lf 9731907717) (lf 16644923512) (lf 9731907717) (lf 9731907717)) (lf 11879686313) (lf 745499) (lf 3326211)) (node (lf 47830836371475) (lf 33538661785629) (lf 15504023779) (lf 3195211)) (node (lf 811043) (lf 55531042021381) (lf 1958123) (lf 136349911810076)) (node (lf 368675) (lf 14027448519) (lf 16712114405) (lf 14362001462)))) (node (node (node (node (lf 1597587) (lf 1597547) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 1008921229322190992) (lf 8523833435)) (node (lf 927837191354310790) (lf 33538661720085) (lf 12839366270349736509468) (lf 3178785)) (node (lf 17044376608787) (lf 1564735) (lf 61029808365639) (lf 3178861)) (node (lf 125906229436549) (lf 5436399685) (lf 13503516619794991923246) (lf 12080021539))) (node (node (node (lf 11074183301) (lf 139652204838996) (lf 11074183301) (lf 11074183301)) (lf 3288719375) (lf 5704818709) (lf 1139548161054703804)) (node (lf 3025491222364862709779) (lf 30239992635415) (lf 69825364418591) (lf 3195179)) (node (lf 4093911069) (lf 17114325167) (lf 1908841) (lf 85771570872336)) (node (lf 96218610196615) (lf 1925327) (lf 130857723297968) (lf 11274838056))) (node (node (node (lf 13355901063) (lf 126459138850916) (lf 13355901063) (lf 13355901063)) (lf 16040583343) (lf 9076798001593970114710) (lf 1148555360443547838)) (node (lf 117108525670547) (lf 4228341787) (lf 140202699514015) (lf 3244351)) (node (lf 999903581552459926) (lf 811075) (lf 136904835915945) (lf 92369446043676)) (node (lf 128104984289447) (lf 15906480269) (lf 2056439) (lf 117659824472116))) (node (node (node (lf 86321394720901) (lf 17047576702) (lf 86321394720901) (lf 86321394720901)) (lf 1450153) (lf 1126021967331868826) (lf 3293453)) (node (lf 47832447049751) (lf 11658900734477227884572) (lf 55531981545509) (lf 3342667)) (node (lf 29139809902597) (lf 954875284410613892) (lf 68726792429645) (lf 92369580261406)) (node (lf 483375) (lf 13893165199) (lf 16980549813) (lf 876598))))) (node (node (node (node (node (lf 155653) (lf 14227767363) (lf 155653) (lf 155653)) (lf 1532077) (lf 53331750412305) (lf 16712130791)) (node (lf 112711552966797) (lf 3557187603) (lf 6107602973) (lf 3277077)) (node (lf 14429642899) (lf 103916399665309) (lf 486445941139210276) (lf 3178845)) (node (lf 55528894275589) (lf 5302181895) (lf 15906676941) (lf 116558836432926))) (node (node (node (lf 4630585349) (lf 16913031292) (lf 4630585349) (lf 4630585349)) (lf 15906250925) (lf 6107619411) (lf 16980598971)) (node (lf 792713258540826760) (lf 270246767524872212) (lf 53332690001999) (lf 3195173)) (node (lf 87421711769747) (lf 69823216672815) (lf 495453140528414758) (lf 3211631)) (node (lf 30239724216359) (lf 57179302821896) (lf 17114718415) (lf 14362001443))) (node (node (node (lf 2617319431) (lf 15772336214) (lf 2617319431) (lf 2617319431)) (lf 4228243471) (lf 52232641470487) (lf 2089087)) (node (lf 46731190509587) (lf 279253966913847318) (lf 140202833862871) (lf 3178801)) (node (lf 103364630364308) (lf 12819341489) (lf 66527500754985) (lf 13087408144)) (node (lf 1384489) (lf 5436448837) (lf 1007699) (lf 125355600674856))) (node (node (node (lf 2751537159) (lf 139653278580836) (lf 2751537159) (lf 2751537159)) (lf 1369121227842879504) (lf 1843413) (lf 3187075)) (node (lf 12147925125) (lf 12685107355) (lf 6510338081) (lf 3178821)) (node (lf 53328528777233) (lf 1613893) (lf 1117020816129425576) (lf 116558702215196)) (node (lf 792726454291169416) (lf 6375989319) (lf 2056403) (lf 15772057652)))) (node (node (node (node (lf 286739) (lf 15033172035) (lf 286739) (lf 286739)) (lf 1925307) (lf 12396644407632502292496) (lf 16577781975)) (node (lf 9961593105864873598982) (lf 12550840499) (lf 6510256157) (lf 3227927)) (node (lf 118208171532435) (lf 16980091061) (lf 9003074085041039229092) (lf 3211615)) (node (lf 99517413531813) (lf 56630687948871) (lf 15906480301) (lf 126454441230366))) (node (node (node (lf 4630814725) (lf 123159530176596) (lf 4630814725) (lf 4630814725)) (lf 12684992653) (lf 14698586323) (lf 2072701)) (node (lf 936845489248239752) (lf 1098981675319574692) (lf 53332689936415) (lf 3326245)) (node (lf 981886983952629915) (lf 11732696719070832541742) (lf 131407143297191) (lf 3342703)) (node (lf 56628540153895) (lf 745551) (lf 140203773452463) (lf 876579))) (node (node (node (lf 4765048839) (lf 125359358771296) (lf 4765048839) (lf 4765048839)) (lf 12819243183) (lf 51682885648406) (lf 69827176546366)) (node (lf 46732801187861) (lf 66524279136297) (lf 140202833862815) (lf 3178813)) (node (lf 34636831121431) (lf 12752224432) (lf 7047258153) (lf 125353990062096)) (node (lf 2066251531580122365960) (lf 893005) (lf 679987) (lf 136350717116456))) (node (node (node (lf 9740061023700435124228) (lf 138553901154406) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1450159) (lf 1794139) (lf 3260675)) (node (lf 117110136283269) (lf 1548349) (lf 1859683) (lf 3211591)) (node (lf 303139) (lf 5704818693) (lf 876643) (lf 126454307012636)) (node (lf 1044931881915957384) (lf 6375989263) (lf 1728691) (lf 548918)))) (node (node (node (node (lf 1597573) (lf 15435874371) (lf 1597573) (lf 1597573)) (lf 4094042157) (lf 123709085556881) (lf 2056315)) (node (lf 113810124955783) (lf 33538661834789) (lf 8389304397) (lf 3244315)) (node (lf 1237129) (lf 103915996946589) (lf 9003074085041038983332) (lf 3228003)) (node (lf 125905424130181) (lf 127008023044231) (lf 1957999) (lf 138549069316126))) (node (node (node (lf 13221568645) (lf 15772319828) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 8043744303020015894674) (lf 8389500989)) (node (lf 5570207763) (lf 34638441930775) (lf 69825364451359) (lf 3309863)) (node (lf 4093878299) (lf 12819325087) (lf 9076843046387410583718) (lf 3277179)) (node (lf 88858040197222780681601030) (lf 1794253) (lf 16040730801) (lf 17046683683))) (node (node (node (lf 13355786375) (lf 136354475212896) (lf 13355786375) (lf 13355786375)) (lf 11745419407) (lf 14967038151) (lf 140203773386943)) (node (lf 10537312403) (lf 4094124083) (lf 140202699579599) (lf 3326269)) (node (lf 3468267126628559306766) (lf 565315) (lf 128108608659625) (lf 139647641436176)) (node (lf 3837174995301750308872) (lf 14027432077) (lf 2007267) (lf 12080144436))) (node (node (node (lf 11342520453) (lf 16912449643) (lf 11342520453) (lf 11342520453)) (lf 11879686289) (lf 6376087635) (lf 3350935)) (node (lf 47832446984211) (lf 68723570810925) (lf 1053968771944571074) (lf 3244363)) (node (lf 1351717) (lf 97926681115943859833552900) (lf 1925347) (lf 138548935098396)) (node (lf 483373) (lf 14966989007) (lf 16712114357) (lf 15033172022)))) (node (node (node (node (lf 106662426886276) (lf 1925315) (lf 106662426886276) (lf 106662426886276)) (lf 7315365933) (lf 1728595) (lf 8523833403)) (node (lf 1187857) (lf 270246767524986916) (lf 12839492374438240419868) (lf 3211553)) (node (lf 32437673631771) (lf 34638576148511) (lf 61029808365607) (lf 3244397)) (node (lf 810742502202318980) (lf 7047012421) (lf 13503584176538449985582) (lf 442403))) (node (node (node (lf 13221666949) (lf 123159664394326) (lf 13221666949) (lf 13221666949)) (lf 7449485359) (lf 46734747664404) (lf 139105000128700)) (node (lf 12013756563) (lf 34638307581975) (lf 69825364353055) (lf 3244331)) (node (lf 103914386186381) (lf 17114325151) (lf 66527500755045) (lf 86871082516496)) (node (lf 127005338443943) (lf 1794243) (lf 130857723101360) (lf 13087604776))) (node (node (node (lf 13356032135) (lf 15301697636) (lf 13356032135) (lf 13356032135)) (lf 16040452239) (lf 1761493) (lf 1148555359906676926)) (node (lf 117110136283283) (lf 8254906427) (lf 9371954918371161194702) (lf 3277119)) (node (lf 999903581552459918) (lf 1614019) (lf 16712016101) (lf 98966515908636)) (node (lf 128104447402121) (lf 1695823) (lf 2023651) (lf 123157382692916))) (node (node (node (lf 95118293082253) (lf 138555109113976) (lf 95118293082253) (lf 95118293082253)) (lf 1450129) (lf 6510305365) (lf 3244303)) (node (lf 47832446984199) (lf 11658900734476825231388) (lf 59930162274341) (lf 3178833)) (node (lf 55528894308389) (lf 1026932878448541828) (lf 68726792429613) (lf 98966650126366)) (node (lf 483363) (lf 14966972559) (lf 16443547861) (lf 1925174))))) (node (node (node (node (node (lf 286725) (lf 14228676692) (lf 286725) (lf 286725)) (lf 1925293) (lf 6510223437) (lf 16712130775)) (node (lf 918828891648401540) (lf 3959873587) (lf 8389353501) (lf 3326229)) (node (lf 10671546503) (lf 139100906021045) (lf 130307766132901) (lf 3244381)) (node (lf 88253503491431971867082756) (lf 6912925767) (lf 15906676909) (lf 117658348077086))) (node (node (node (lf 1409392645) (lf 17046683715) (lf 1409392645) (lf 1409392645)) (lf 12684992677) (lf 5839151123) (lf 17114816731)) (node (lf 936828446616682632) (lf 103915996995749) (lf 69825498701911) (lf 3227941)) (node (lf 102815008792731) (lf 69823216672799) (lf 468430992672604198) (lf 3244399)) (node (lf 25841275035655) (lf 57179973926920) (lf 17114718383) (lf 15033172003))) (node (node (node (lf 4764803079) (lf 136353804124246) (lf 4764803079) (lf 4764803079)) (lf 7449600047) (lf 47834326425623) (lf 69827243532351)) (node (lf 46732801122323) (lf 279253416822489110) (lf 123710025162911) (lf 3244337)) (node (lf 103364630364300) (lf 12752224432) (lf 7047274537) (lf 116557896908816)) (node (lf 26940786663461) (lf 663629) (lf 1007667) (lf 126455112319016))) (node (node (node (lf 1140924421) (lf 15435915366) (lf 1140924421) (lf 1140924421)) (lf 11879702697) (lf 2040021) (lf 3195139)) (node (lf 14295670933) (lf 12819325083) (lf 6510223393) (lf 3227973)) (node (lf 1297054836638056464) (lf 5704884293) (lf 1925227) (lf 117658213859356)) (node (lf 1044931881915957412) (lf 7449731143) (lf 2056371) (lf 136351522422836)))) (node (node (node (node (lf 9518817198302440767492) (lf 15033983072) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128655344124076) (lf 15101206735) (lf 1144050661371723990)) (node (lf 87420906365063) (lf 12148170899) (lf 8389402701) (lf 3277079)) (node (lf 118208171532423) (lf 12684992669) (lf 8707908163813707907236) (lf 3318163)) (node (lf 125905692598437) (lf 56630687883271) (lf 139104127590605) (lf 10604077086))) (node (node (node (lf 9463472261) (lf 125358553464916) (lf 9463472261) (lf 9463472261)) (lf 15906349229) (lf 14295916691) (lf 8389615725)) (node (lf 1204243) (lf 1098981675319574676) (lf 69825498701855) (lf 3162407)) (node (lf 981886983818403986) (lf 11732696719070832541726) (lf 9076870068535266394310) (lf 3252619)) (node (lf 56627600613383) (lf 12175328519692063703106) (lf 16040960209) (lf 1925155))) (node (node (node (lf 9597689991) (lf 126458870415456) (lf 9597689991) (lf 9597689991)) (lf 11879702671) (lf 47834259308566) (lf 69827176415294)) (node (lf 46732801122309) (lf 66524279119913) (lf 140202699612375) (lf 3244349)) (node (lf 52229017165847) (lf 1556656) (lf 8121032745) (lf 15771762704)) (node (lf 3837174995301750325284) (lf 630797) (lf 67076786634802) (lf 138549740404776))) (node (node (node (lf 9731907719) (lf 139653412798566) (lf 9731907719) (lf 9731907719)) (lf 11879702673) (lf 778331) (lf 3293443)) (node (lf 1237015) (lf 33539064504349) (lf 6913040483) (lf 3227975)) (node (lf 319523) (lf 6778560517) (lf 1007723) (lf 10469859356)) (node (lf 1044931881915941000) (lf 7449731087) (lf 9224480056518695862450) (lf 1597494)))) (node (node (node (node (lf 1204359) (lf 15436636262) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 14027432081) (lf 8523849851)) (node (lf 113811198828687) (lf 29140480991253) (lf 5704884253) (lf 3277083)) (node (lf 1220745) (lf 139100905971885) (lf 1892455) (lf 3309923)) (node (lf 99517413499013) (lf 963883583311200390) (lf 69826438291535) (lf 139648580960286))) (node (node (node (lf 11074117765) (lf 136353669906516) (lf 11074117765) (lf 11074117765)) (lf 3288719399) (lf 1744981) (lf 68727664902204)) (node (lf 1812127763) (lf 34638307680295) (lf 69825364418639) (lf 3326247)) (node (lf 33537319477269) (lf 17114325179) (lf 9076870068535266164902) (lf 3309947)) (node (lf 88859811084653856798556166) (lf 1925325) (lf 15906709681) (lf 98967321215016))) (node (node (node (lf 13355835527) (lf 138553498501216) (lf 13355835527) (lf 13355835527)) (lf 16040452263) (lf 14967038103) (lf 1148555360443678942)) (node (lf 12147925139) (lf 8254890043) (lf 122609976598687) (lf 3162431)) (node (lf 855771350710796430) (lf 581699) (lf 16712016103) (lf 86871887822876)) (node (lf 97318121824421) (lf 15906480325) (lf 2007251) (lf 13087703092))) (node (node (node (lf 11342585993) (lf 16913358972) (lf 11342585993) (lf 11342585993)) (lf 1450157) (lf 8255168603) (lf 3178761)) (node (lf 30238650327047) (lf 68723570810909) (lf 1876069) (lf 3260747)) (node (lf 29140078370853) (lf 125908377247941) (lf 2056427) (lf 139648446742556)) (node (lf 876589) (lf 14027448463) (lf 16980549861) (lf 15301640246)))) (node (node (node (node (lf 1089541) (lf 16643981379) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 5839167571) (lf 114248139091603012690067514)) (node (lf 2951623176328392572936) (lf 270246767524986900) (lf 1826911) (lf 3244321)) (node (lf 10404368998033204142098) (lf 69823216705591) (lf 56631493189671) (lf 3260781)) (node (lf 1026915284316102788) (lf 4765294601) (lf 17114718439) (lf 548899))) (node (node (node (lf 13221798021) (lf 125358687682646) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 1098995421161226388) (lf 139105000063164)) (node (lf 7748434236364146507923) (lf 279253966913945638) (lf 105784551419033653416149022) (lf 3260715)) (node (lf 103914386137229) (lf 140200551866527) (lf 7047274597) (lf 92368640737296)) (node (lf 127004935774343) (lf 1925339) (lf 130857454665904) (lf 116559507521576))) (node (node (node (lf 7305658333200028598407) (lf 15772450916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450033) (lf 1843415) (lf 1148553160883421374)) (node (lf 10537312389) (lf 8254873627) (lf 8265145767599913156766) (lf 3309887)) (node (lf 999903581552427150) (lf 1630403) (lf 15638241449) (lf 10469425180)) (node (lf 97318121808009) (lf 5436465223) (lf 2023635) (lf 125356405981236))) (node (node (node (lf 112710479126669) (lf 139654620758136) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 8389402715) (lf 3293455)) (node (lf 10256632915856606773254) (lf 12685107381) (lf 486445941139456068) (lf 3211601)) (node (lf 55528088969221) (lf 1630279) (lf 13429720636300764741676) (lf 10603642910)) (node (lf 876603) (lf 16040714383) (lf 16443547829) (lf 16643981366))))) (node (node (node (node (node (lf 155655) (lf 14362001475) (lf 155655) (lf 155655)) (lf 1532079) (lf 5436448785) (lf 17114783975)) (node (lf 918828892453707908) (lf 3691405331) (lf 6510256205) (lf 3162391)) (node (lf 14429708439) (lf 12685058221) (lf 130307497435301) (lf 3277149)) (node (lf 88255274378863047984037892) (lf 5839052807) (lf 16980484301) (lf 123155906297886))) (node (node (node (lf 2483200005) (lf 17047249022) (lf 2483200005) (lf 2483200005)) (lf 11611185293) (lf 6107586579) (lf 17114816699)) (node (lf 936845489248256140) (lf 103915996995733) (lf 53332690001951) (lf 3260709)) (node (lf 120407194837147) (lf 69823216607263) (lf 495453140528185382) (lf 3285391)) (node (lf 56628003282983) (lf 57179973910536) (lf 16040714415) (lf 15301640227))) (node (node (node (lf 2617434119) (lf 138552827412566) (lf 2617434119) (lf 2617434119)) (lf 4058562945784431820814) (lf 52232641372183) (lf 69826438225983)) (node (lf 29139004465157) (lf 31339772813353) (lf 140202833862863) (lf 3260721)) (node (lf 103364630315148) (lf 12752224432) (lf 8121032805) (lf 117657408552976)) (node (lf 22542605918217) (lf 7315529805) (lf 811091) (lf 11275165736))) (node (node (node (lf 2751537157) (lf 15772467302) (lf 2751537157) (lf 2751537157)) (lf 11879702697) (lf 2040033) (lf 3227907)) (node (lf 117108525670533) (lf 16845889723) (lf 53332622835744) (lf 3293509)) (node (lf 1297089471455674396) (lf 6778626117) (lf 893035) (lf 123155772080156)) (node (lf 8560081976655523119240) (lf 5302181903) (lf 1859795) (lf 138550545711156)))) (node (node (node (node (lf 1106053) (lf 15301640259) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 14027448465) (lf 2039929)) (node (lf 96217938927759) (lf 12550824083) (lf 6510190621) (lf 3293463)) (node (lf 963857191810515078) (lf 16980091053) (lf 9003056068993060733092) (lf 3342687)) (node (lf 99517145063557) (lf 98531217821735768159698950) (lf 139104127590573) (lf 15771877406))) (node (node (node (lf 10000343173) (lf 126458065109076) (lf 10000343173) (lf 10000343173)) (lf 15906218125) (lf 14698602707) (lf 68727732019261)) (node (lf 1543675923) (lf 1098977826827436180) (lf 69825364451415) (lf 3211559)) (node (lf 1286173) (lf 11732696719070832476190) (lf 9076870068535266394278) (lf 3187075)) (node (lf 56628540203047) (lf 1695949) (lf 16040960177) (lf 16643981347))) (node (node (node (lf 10134560903) (lf 15033262176) (lf 10134560903) (lf 10134560903)) (lf 16040468655) (lf 51682885550102) (lf 69826371108926)) (node (lf 10182836931262867980292) (lf 1531963) (lf 122610245099679) (lf 3277117)) (node (lf 52231030431771) (lf 1540272) (lf 15638257893) (lf 136349106503696)) (node (lf 3837174991453258285064) (lf 14027432133) (lf 2023669) (lf 139649252048936))) (node (node (node (lf 11342520455) (lf 16643981419) (lf 11342520455) (lf 11342520455)) (lf 11879686313) (lf 1007707) (lf 3318163)) (node (lf 30238650327059) (lf 68723570860085) (lf 106993846205060452603936802) (lf 3162443)) (node (lf 417827) (lf 55531042086981) (lf 1941739) (lf 15771861020)) (node (lf 385069) (lf 4058707078566841466894) (lf 16980582645) (lf 14227767350)))) (node (node (node (node (lf 1597575) (lf 1925187) (lf 1597575) (lf 1597575)) (lf 4094009381) (lf 15101206673) (lf 8389615675)) (node (lf 927837190414786694) (lf 33538930286613) (lf 8389304349) (lf 3326235)) (node (lf 10067542152) (lf 139100905971869) (lf 61029942616135) (lf 3342691)) (node (lf 125906229502117) (lf 1035941177349128326) (lf 69826438291503) (lf 11274616867))) (node (node (node (lf 13221601413) (lf 138552693194836) (lf 13221601413) (lf 13221601413)) (lf 4228259887) (lf 5704933397) (lf 139105000128748)) (node (lf 3422740499) (lf 34638307680279) (lf 52232641437727) (lf 3162411)) (node (lf 2214830101) (lf 12819226783) (lf 9076870067985174806694) (lf 3342715)) (node (lf 88859811120685952352403462) (lf 1695939) (lf 130857723298000) (lf 11274731560))) (node (node (node (lf 11208417415) (lf 139653010145376) (lf 11208417415) (lf 11208417415)) (lf 12819226767) (lf 14430036119) (lf 1148555360443678910)) (node (lf 99516339626131) (lf 4228341811) (lf 140202699579551) (lf 3211583)) (node (lf 999886538786652302) (lf 680003) (lf 15638257833) (lf 10469269532)) (node (lf 92919941079177) (lf 13758931085) (lf 2007219) (lf 116560312827956))) (node (node (node (lf 9887797121271134789636) (lf 17046683755) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879653521) (lf 14967070875) (lf 3260681)) (node (lf 47830836371463) (lf 11658617006051033448476) (lf 59930162520133) (lf 3293515)) (node (lf 55528357437477) (lf 125908377182341) (lf 1941613) (lf 10603487262)) (node (lf 385059) (lf 14966972615) (lf 16980549845) (lf 15435874358)))) (node (node (node (node (lf 1409359877) (lf 16644595832) (lf 1409359877) (lf 1409359877)) (lf 12685025453) (lf 6107603027) (lf 17114833147)) (node (lf 2951695242168969052172) (lf 252230719546621972) (lf 53332690034775) (lf 3293473)) (node (lf 10404369013426501156891) (lf 69823216705567) (lf 61029808136231) (lf 3309933)) (node (lf 1026919682631049348) (lf 57179973926980) (lf 16040911055) (lf 1597475))) (node (node (node (lf 1105927) (lf 126458199326806) (lf 1105927) (lf 1105927)) (lf 3154436111) (lf 1761367) (lf 1139548161054703804)) (node (lf 1220629) (lf 279253966913945622) (lf 105785658228184424664121374) (lf 3309867)) (node (lf 846763051944411276) (lf 140200551768223) (lf 57731273498665) (lf 98965710602256)) (node (lf 95668787273862) (lf 1053962173398220994) (lf 129757943038128) (lf 117659019165736))) (node (node (node (lf 1122313) (lf 136354743648356) (lf 1122313) (lf 1122313)) (lf 26941189333009) (lf 2040023) (lf 9408965512754617893054)) (node (lf 12147990677) (lf 4501284810151336230938) (lf 1843297) (lf 3326271)) (node (lf 53328528793629) (lf 1728707) (lf 136904835899561) (lf 10469531676)) (node (lf 128104984289445) (lf 6376005711) (lf 2023603) (lf 126455917625396))) (node (node (node (lf 95118293049477) (lf 139654889193596) (lf 95118293049477) (lf 95118293049477)) (lf 3691421747) (lf 6510305309) (lf 3178773)) (node (lf 10256777031044682629126) (lf 12685107357) (lf 486445941139456036) (lf 3227987)) (node (lf 29140078338053) (lf 5839118407) (lf 13429788191944845393964) (lf 10603749406)) (node (lf 10994736881380318609442) (lf 1712209) (lf 16443416757) (lf 16912449590))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112230ec56d0c39 0x175c1584881870a 0x185432642a98552 0x112a442c3251107) (w 0x89c09f4887883a 0xce41064889844a 0x170c326488b866a 0x223e1eb8084911b)) (q (w 0x18f632085d10c79 0xb02320c3090559 0x113a448c5250b92 0x12b44424893870a) (w 0x14342e98512912b 0xc8c0d182bc8a1b 0x1a8435d818703fe 0x198433386630cd2))) (q (q (w 0x96c04b4513801a 0x17742f18654912f 0x19342e282be9133 0x22762e5844a9137) (w 0x3e444fc27f057d 0x17dc30f86369143 0x404082801a9147 0x229e07c844c914b)) (q (w 0x12e422548a9883a 0xab2455c41d01f2 0x16043ee48ad8b9e 0x160441648af8fce) (w 0x17e443d48b1906e 0x176431b48b38be6 0xccc19b820c916b 0x22e62768520916f)))) (q (q (q (w 0x112245dc61f0c75 0x1cc437848bd883a 0x1c76393871c917f 0x23063de84630f81) (w 0x230e18585f91175 0x1402462c33f0419 0x160428448c78b8e 0x232e164829e9193)) (q (w 0x1124466c5c30c91 0x234630f8638919f 0x62c0c8885d0419 0x235634480fc91a7) (w 0x235e3ad80e50ec5 0x20e246cc26f0419 0xaf246dc8331116 0xd3a46ec243047e))) (q (q (w 0x9fc46548df84f2 0x23862bb863e9197 0x238e3de80e50f69 0x23962f985ef0fcd) (w 0x239e3f280e51069 0x1a3a474c5810c79 0x179431c466f8cde 0x17bc2fb88348d1f)) (q (w 0x1afc38686f691d7 0x1f92476c1ff075a 0xab2477c5f90bde 0x233a478c0db051a) (w 0xd1a1f3c3e707da 0x62c15443ed84f2 0x17e4185863a919f 0x23d619d834c91e7))))) (q (q (q (q (w 0x1b060ff86730d81 0x140247bc33b02b9 0x188c10648f98b92 0x1a2e396868a91f7) (w 0x235c06f80e10fad 0x23f610e820c91af 0x18f240fc81f0035 0x17ac21e48ff8b0e)) (q (w 0x240e13c81ec9203 0x10ea482c5770c79 0x88c1064907883a 0x1932484c3370666) (w 0x16042dc490b8c32 0x243e2e5843a921b 0xd3235fc6bf03fd 0x132c47b491184f2))) (q (q (w 0x244e446844a91ef 0x42408187810035 0x22943c24781820e 0xd3a3c0c7811012) (w 0x9241a248a58622 0x11dc26d491584a2 0x11de0ae815507ee 0x245e1d688bf0e45)) (q (w 0x187c32a49198b32 0x247639686669237 0x83248fc00d0d76 0x1bca182c305062a) (w 0x24761d6800d123a 0x1122490c27f0535 0x49c23c4923894a 0x2496145820c88f3)))) (q (q (q (w 0xaf22c6c58d0a15 0x5ec280492784fe 0x19c633986709253 0x1932339c28d0179) (w 0x24b618c892b8c26 0x1402497c17b0399 0xd2a498c17b0a96 0x162c1df493385d6)) (q (w 0xd742de85b907e2 0x16f411185b6926b 0x17442298654926f 0x24dc2c849398c22) (w 0x189c106493b8b6e 0xd3418688b6927b 0x17cc308493f869e 0x19a4333800c9283))) (q (q (w 0x19a62f885088ccf 0x164220cc4190b6d 0x250e2dc85bd07a2 0x1f724a2c12502b1) (w 0xda43fa494786d2 0x252e0dd820c9293 0x7fa48fc91f03fd 0x172415e46bb8d76)) (q (w 0x1bce37983ac929b 0x8324a7c2fd0419 0x11e2181c3130606 0xab2189c62509a2) (w 0x163c2854951844a 0x25562e2864c92a7 0x198633186610019 0x17c4472817b10c1)))))) (q (q (q (q (q (w 0x23962ba893c8cc7 0x195a49ec8950f09 0x107449149578c3e 0x256e245875c92b3) (w 0xb024aec27f0581 0x143a4afc44d0b96 0x48c0a1496186ee 0x1a46397869092c7)) (q (w 0x5724b2c07f028d 0x12943e7496781da 0x48c05e49698f7e 0x25b619e865e92d7) (w 0x20dc423895910fd 0x18442e885ef0caa 0xd741be839507ee 0x14a4295845f00b6))) (q (q (w 0x3b408b496f8c06 0x25be232896e92e3 0x5524b9c1270285 0x32c14e49758246) (w 0x45a4bcc2f512ef 0x1c2a4bdc0ed00be 0x25b245fc3ad117e 0x404096496d8c4e)) (q (w 0x253a0adc15d02b6 0x3e43c1494f860e 0xebc1f8893a92fb 0x17c422f83950772) (w 0x16c1ae86030c22 0x25bc315852b0a52 0x25be1f885bc9277 0xe524bfc46710ad)))) (q (q (q (w 0x24e42e8865507ee 0x16c4bf835d0c22 0x24ec29585290c06 0x14a62e484fe87ef) (w 0x3e4162452b853e 0xf442dc4939864a 0x8740ce49818b7a 0x67410e834e9307)) (q (w 0x14824c2c2ad0072 0x222a4c3c44d0b8e 0xc2c31c83490b1e 0x87415549898c3e) (w 0x262e11186390bca 0x26144c6c197116d 0x18424c7c2ab0692 0x8324c8c6030aaa))) (q (q (w 0x231c21d49938b56 0x87415448c786d2 0x12e443e4995869e 0xc2c43a894e932f) (w 0xbfc186820c9333 0x266e265865885ff 0xaaa4cec3630a21 0x267e101828b033a)) (q (w 0x23b24c2c9850555 0x14924d0c5950b2e 0x12e444249a38b8e 0x269e135834c934b) (w 0xc1c4d4c94f116e 0x26b61b489309357 0xc1c4c749af89da 0x46c16f498f916e))))) (q (q (q (q (w 0xd3c13a88b68237 0x13b429249b18692 0x10744a3843a9367 0x26de1c2844c936b) (w 0xb1c3f449b9883a 0x3e444349bb9002 0x26fe1be8536937b 0x211c43f84b90f25)) (q (w 0x18ec2f282ac9383 0x271621d80bf1387 0x1794470c8e10a05 0x271e15882ad02e6) (w 0x11324e4c2750419 0x49417449cb9346 0x27361b1850085d3 0xbe01780310551))) (q (q (w 0x1fea4e7c1250285 0x1fba4e8c8710596 0xd3a4e9c463092e 0xa2c10689d584ea) (w 0x18e24ebc871129e 0x12e444149d98b02 0x211416587f093b7 0x277e25c889293bb)) (q (w 0x21ea4f0c0ed136d 0x278e41a8771092e 0x1fbc3ae84970ffd 0x26124f1c9e30596) (w 0x83414582e713b2 0xb9e1a7824b1316 0x1d744e987ff0616 0x23f612588fc930b)))) (q (q (q (w 0xac44e9c28b069e 0xc2406f82b1855a 0x26160e182cb130a 0x37c4f2c4970ee1) (w 0x263c455879093cf 0x21f43fe8463106a 0xd3c12589c8931f 0x70c4c7828b054e)) (q (w 0x8744eb82aa854f 0x222c19c8307069e 0xc244f1421d854e 0x261410e82b10616) (w 0x253a10ec9d108c6 0x27441a4834d04d6 0x87622e89dd043a 0xa9e18582e70691))) (q (q (w 0xa9c43d42b18ffe 0x27440e182b10596 0x17a415542a788ce 0x65445b42b18ba6) (w 0x2792173c3490552 0x260c15449858612 0x263e4c2834f1307 0x3c08789ab05cd)) (q (w 0x70c088898f0022 0x446231883508ba 0x45a173c59d0ca9 0x20d42fe811113ce) (w 0x119c4e88463043a 0x174c2f482ae8223 0xd341278656931f 0xd3c01789829357))))))) (q (q (q (q (q (q (w 0x19c6338800c9307 0x13c42a7860b0a65 0x17f44c289829393 0x118c10e8115106a) (w 0x44623381c30222 0x269a10ec069074d 0x125c3ae49839116 0x261623187ef0612)) (q (w 0x22dc40089db0ef9 0xd3c13a83191116 0x11743f889850692 0x119c4e881110596) (w 0x22cc16587fe8223 0x44608882a70bf2 0xda4153c4ed0a01 0x275e1c28526930b))) (q (q (w 0x276e2fe8199055d 0xaba4eec4ed0a45 0x3c087495192a2 0xd40a340118022) (w 0x279e1c289b293c7 0x195a4f4c2290c79 0x22dc1a649eb91ca 0x27be12788e493db)) (q (w 0x27c618783010419 0x255a4f9c45d0fb1 0x14b24fac9f1049e 0x125c41a49f789e2) (w 0x1f9416587d093f3 0xb3416387fc93f7 0x119c4fdc9fb13fb 0x185432541118222)))) (q (q (q (w 0x19642d288e493ff 0x25b44628a018cba 0x1ffa462c6070b3a 0x27524b6c79301f2) (w 0x178428849d5860e 0xcf432c4a038c6e 0x270a502c8e5041a 0x176432e4a078616)) (q (w 0x3e43fb465b8cb6 0x23ec31d465d8f16 0xda44304a099316 0x43e146810e9417) (w 0x283601a82270339 0x223a1fec3fd112d 0x15d4314488f806e 0xe5e1ae83968c53))) (q (q (w 0xe52279c36109e5 0xd7c219439586ba 0xde61ad83788867 0x16421bdc35b06f5) (w 0x17bc33145918ade 0x190606f86408cc7 0x15f22bfc5670afd 0x177c456457d8ace)) (q (w 0x6ce0b681b2912f 0x6d20dbc16d036d 0x5bc14441b582da 0x10a61ab84288513) (w 0xe3a1b9c35306e5 0x5ac0c2438f86aa 0x166e2b4859a830b 0x13ba2ccc5690b31))))) (q (q (q (q (w 0x5ac0c344ef8ad6 0x6260b58188830f 0x254a2c6c5f50b19 0x17ec4b048ad8bea) (w 0x258629e89e692a7 0x262a4f3c5f51405 0x81449a498b862a 0xf9e25a83e6926b)) (q (w 0x26224d0c5691341 0x17e44e249898bea 0x271e2fc89c6938b 0x32289c16b0a25) (w 0x1994006466d8cda 0x36335800c8ccb 0x7fa335c6b703fd 0x1af40ff46b78d72))) (q (q (w 0xa26364828883ff 0xeb235cc6ef0759 0x1bd41d646bd8de2 0x1bbe37b83ac8d93) (w 0x10a21d6c6f90759 0x1c0421446f18dfe 0x1bd638984ee8853 0x13ba37bc71709dd)) (q (w 0x1c4427746f98e2a 0x1bfe399861c89df 0x1872380c7370c39 0x1cbc36a461d8e6a) (w 0x1a1e39786868dab 0x19aa356c72f0d59 0x1cbc35c466b8e5e 0x13be39784ee8d73)))) (q (q (q (w 0x1992351c7310d45 0x1cc435b46658e62 0x1af639886bc8d6f 0x1a92340c72d0d01) (w 0x1cb435846a58e5a 0x1b9639686e48d63 0x1bc2376c72d0dd9 0x1cb437a46f18e5a)) (q (w 0x1a9e39386a68deb 0x1b1a33bc7270ced 0x1c9c00646c78e4e 0x7fe39381fe801b) (w 0x19e2364c7270d91 0x1c3433e46798e1a 0x1a7e386869e8cfb 0x19b2373c70d0dcd))) (q (q (w 0x1c34377466d8e1a 0x1b7e37086de8ddf 0x1a5a355c6e10d55 0x1b8435a46978dc2) (w 0x1a1637086848d6b 0x6a369c6e10da5 0xedc00d46e19036 0xd7e1af801a876f)) (q (w 0x6a1adc35b0035 0x206400d470d8f3e 0xd461a8801a8e23 0x6a1aec35d0035) (w 0xec400d436186c2 0xeee1dd801a8763 0x6a389c7bb0035 0x201400d47159022)))))) (q (q (q (q (q (w 0x1c9e411801a8e2f 0x6a396c8270035 0x1fb400d472f9012 0x1cce40a801a8e63) (w 0x6a39ac80d0035 0x1d0c00d47378faa 0x6e3b0801a8e87 0xefa00cc019077d)) (q (w 0x5c1df40138026 0xefe0b886f6802f 0x13ba37bc1710df1 0x5c437a44ef82e2) (w 0x1be62fc898a8deb 0x14aa3b0c34313e9 0x5ec281452b82f6 0x1eee47c829a8f3f))) (q (q (w 0xa0448f47d582f6 0xc40ce47ed8506 0x207a402c2af12a2 0x21c400980170032) (w 0x203607c82be9013 0xc94408c2c91141 0x206613f829c902b 0xa34157481b8592)) (q (w 0xe143ef48238322 0x155c2ce85b8904f 0x10941c386669317 0x1bba4fac44b089e) (w 0xaba501c4b70962 0x151c4314a0f831e 0x284e2a387889423 0x20b250ac5470fe9)))) (q (q (q (w 0x151c3ee4a178a8e 0x286e2a388609433 0xd324f7c21f13dd 0x27c43b08a1d8672) (w 0x287e1b1843c8ec3 0x288612582570145 0xa2c511c0390555 0x28340a3499f933e)) (q (w 0x107c48e4a258552 0x243c14e441f8842 0x18ec11188fa921f 0x6b448f48fb8c7a) (w 0x187c32c491d834e 0xe4114819c944f 0x18ec2f282ab055a 0x267c1564a298c7a))) (q (q (w 0x9a4106499f8516 0xc641a2427384e6 0x28b619287829457 0x472517c4a11215) (w 0x6ac4ee40b5816a 0x5b40b581cc9463 0x133c21784789467 0x42c05e44798c42)) (q (w 0x35c091828d0862 0x28d614382be8217 0x289a51bc0bf0875 0x289a51cc60909ae) (w 0x7e41984a278c12 0xcec3be432d865a 0x172c15f43319002 0x13de27b85cc9477))))) (q (q (q (q (w 0x21a51ec6230c75 0x6ac2924a3f87ae 0xc94256864e9483 0x29160d482c09487) (w 0x21e400980170e59 0x292619d834a948f 0x1e9a18fc31f0c99 0x292e0b5817109fe)) (q (w 0x159c2b6863510e5 0xcbc0ff86da949b 0x8ec32546db85a2 0x8ec3274a4f846e) (w 0x16244684a51846e 0x1ae438c857e94a7 0x159c10a83c714ab 0x29562b38a54878f))) (q (q (w 0x1b0e131866b0d85 0x1bea52bc0290a05 0x8542bf4a598d72 0x29762b584fe94b7) (w 0x73a52fc2370579 0x1492530c16d02d6 0x16744354a638092 0x299e27684fe94cb)) (q (w 0x29a618583090ee5 0x1402531c04714c5 0x135c3c94a6b8052 0xc6415e4a6d90fe) (w 0x29c62ce85bc94df 0x295a539c4ed09f9 0x10043794a5782fa 0x17e418588d094eb)))) (q (q (q (w 0x29e6461880094ef 0x29ee1e483cb0a05 0x159c52d86c10e41 0x15b42b4864894fb) (w 0x21cc461887694ff 0x2a0e1e584fc9503 0x20da542c59d0cb5 0x15dc31b4a878bfe)) (q (w 0x2a2e2bd85029513 0x12a427383e10c91 0x29762b38a5c951b 0xd6a547c4010749) (w 0x18cc2814a91807a 0x2a5601381ce9527 0x4c00c80170e29 0x2a662568882952f))) (q (q (w 0x1932543c5f9150d 0x9ec3a04a9b8632 0x2a7e3928598953b 0x13f2550c27b0ea5) (w 0x192a551c5670ad6 0xc545294aa58c36 0x267c10643158bf2 0x280413a834a94a7)) (q (w 0x1c7c2be4aa78676 0x1cac2cc4aa98dde 0xe3c37686f29557 0x4c00b872e955b) (w 0x294a557c8430032 0x222c5004a53860a 0x9ac44589ea9563 0xdb41d149eb84ea)))))))) (q (q (q (q (q (q (q (w 0x2ad60d581ce9567 0x18e255bc27b0695 0x12b443f4ab98c46 0x17842974abb8f26) (w 0x2af62aa859d0caa 0x24ec32a85e10a59 0x2af62aa8abd0b3a 0x1bba55fc33f1401)) (q (w 0x1bca560c4a90942 0x291a561c4a90942 0x1e0a523c8790032 0x832562c83909ae) (w 0x21e2563c27504d6 0x2b262b885750caa 0x1ffa18ac3151115 0xc241544acb8912))) (q (q (w 0x2b3e13d874c959b 0x6fa568c127027d 0x14ce299852d04aa 0xab2279c57309e5) (w 0x18543244a239446 0x228e2c388a295a7 0x9b6136808f014d 0x10041cf83e309cd)) (q (w 0xd9c2bc84fc95ab 0x2b661ea837a95af 0xb020f3c1c103cd 0xf742904adb8362) (w 0x12ac2734add87c2 0x14b41fb852e8957 0xab21fbc6010c86 0x1a3407e4adf81ca)))) (q (q (q (w 0xb40434ae1801a 0x25a016c0a70152 0x2b8e0ac815704ae 0x265644583071329) (w 0x1c4a503c5f9140d 0x18da572c101020a 0x2ba62fa8ae78b02 0xd241a7824b1411)) (q (w 0xb243da85f90616 0x1edc3e484670f96 0x27544d489b09413 0xb244d287b50ef2) (w 0x27aa4d4c7c90f6e 0x1f2a575c6070b3a 0x1ed43db84670592 0xcd41a48aed929e))) (q (q (w 0x2bbe3e4826b158e 0xd341a7833915d9 0x1efa576c7c915de 0x119c22e87cb1352) (w 0x28243e68aed0f9e 0x282616487b49353 0xe8a576c3690875 0x28243db4aef86d2)) (q (w 0x2bc622e87be9413 0xd3c19c894f1411 0x14da504c7c9069a 0x15dc27e4af380a2) (w 0xd1c2d788d095eb 0x2bde4ab85a513e2 0x193257cc08f02a9 0x107430a844b0566))))) (q (q (q (q (w 0xd2448486388567 0x112a484c93f0622 0x222c1a44afb894e 0x129c4434afd93aa) (w 0x2c062a087c495ff 0x1d624e1c3171385 0x186c3264b038622 0x1de413a88f4960b)) (q (w 0x12744b484a71562 0xab2583c7bf0f92 0x268c4404b098bfe 0x2ac413a8a089347) (w 0x1f2422f86090f96 0x9ac4a787b49413 0x1f2c47a82c91362 0x2c1c25386010ef2))) (q (q (w 0x1f043e48a090f7e 0x282624e87b71352 0x2c1e2c281970a15 0x12b43bc87c91361) (w 0x2c3624487cc9617 0xb243da8b0b0616 0x116c22f87bd0f96 0x1f0450487cf12d2)) (q (w 0x1842504c7b71352 0x12443e64b0b8c06 0x1f0418487590616 0x1d843e64b0f9352) (w 0x1d863e486010912 0x1f34188848b0eb1 0x1ef43b087cf0566 0x1f2c22f84650f7e)))) (q (q (q (w 0x1f0458787b50592 0xace50487b71352 0x1d8623284890f79 0x10f401e850715b1) (w 0xab42f285eb0c7e 0xa443de88e30552 0x19043ac45078bf2 0x18ec28385e50916)) (q (w 0x274c1a445078bf2 0x238c2ff82a9055a 0x141c3e684890f7a 0x26a43e087c90522) (w 0x1d843e045078566 0x1ed416487cb1352 0x1f3a3b0c7b70a0e 0x88c46886391256))) (q (q (w 0x238e3e485ef041a 0xccc3bc80f90895 0xd3c18c824b11c6 0x10743b087cd0692) (w 0x117c23287bf0f7a 0x141c3da82c90f96 0xace3db8a090566 0xcce296893b0a5d)) (q (w 0x1842283c4f10a15 0xc4445d47618ab6 0x1544278833291c7 0x1544308492b8c06) (w 0x88c1a3493b8c06 0xf9e1f383ee9353 0x17c42c088b50ec1 0x196c12782fe87df)))))) (q (q (q (q (q (w 0x22d649f833b0692 0xd124e9c3690a01 0x230c3e64a0984e6 0x5b40b782bc95b3) (w 0xd2417288fc961f 0x18542e64b11869e 0xab41468a909627 0x1ee2548c43d0552)) (q (w 0x15542b088131482 0x2c561ac83550a72 0x57258bc5a50cb5 0x2c6619c865b04b6) (w 0x13f258dc9231049 0x15dc2c0880f0a8e 0x13a258ec35906a6 0xd544534b1f882e))) (q (q (w 0x152428048a786ae 0x2c8e0c882a89643 0x14ba173c60705cd 0x5ec59041d583aa) (w 0x204a590c35906a6 0x196c2c9859d0a42 0x20943bf849d0676 0x248c45384490a9a)) (q (w 0x118c22d880b100e 0x2c961ac835706aa 0xd5440389710899 0xd4c401843b017e) (w 0xc4431e4b2786ae 0x20843af8b1d1653 0x117440584890916 0x15341d1805f164e)))) (q (q (q (w 0x2c94401835306aa 0x2c961ff84e8963b 0x127408b805f0742 0x11a4226844901da) (w 0xd4c1ab8355100e 0x9e44524b278c1e 0x122c410875f1657 0x2c9c22e880b0912)) (q (w 0xd5c401843b017e 0x1d7e58e87b906a6 0x20943bf827911e9 0x202c4038923114e) (w 0x1ee43af846308b6 0x1d7e1ab8355163a 0x17d43bfc3110c75 0x2c4658882a8914f))) (q (q (w 0x2c762d184d90cb5 0x187c593c30f0c71 0xab2596c58f0bea 0x17c43b04b2f8be6) (w 0x2cc613f85cc8ec3 0x974599c3190699 0x2cde233881c966b 0x143a086c10d08b1)) (q (w 0x2af22c6c58d06f2 0x16741fb4abd8c06 0xd4c49843f78ba6 0xfdc308493186b2) (w 0x7aa1fbc6030aaa 0x22dc1a24b3980de 0x2cf617a829c9677 0x2ce259fc4891041))))) (q (q (q (q (w 0x39408b4b4184f2 0x2d1603781169687 0x2cf25a3c0e5140d 0x13a259ec27f0592) (w 0x9e42df4b498996 0x2d3618588de9697 0x2f23afc75f0fd5 0x40c06a828d0862)) (q (w 0x794128834c969f 0x160455c4b5184ce 0x2d4e13b834e9573 0x10ea4ecc5f513b1) (w 0x17dc4714b558196 0x2cde3af8b3696af 0x17c43e98931101d 0x1fac58a86110be6))) (q (q (w 0x18442f78b3e8fd7 0x200c3f587b90ac2 0x1fae59b880b08ca 0x201c3f586011635) (w 0x202c1ab835508be 0x1f405547eb966e 0x2c562d385b89263 0x207258dc0df0285)) (q (w 0x2aa3afc7eb0ebe 0x6840e847eb84f6 0x23262fa88c8966f 0x2b9a59fc0bf022d) (w 0x13f2573c5f50c3e 0x17bc3084a899512 0xaba5adc55516b3 0x2d762fe819101aa)))) (q (q (q (w 0x66a5afc4c30ca9 0x15042904b61844e 0x2d9644e82c096c7 0x5c00980190e2d) (w 0x37438b4b679066 0xa2c1554b6981a6 0x99446c4b6b8322 0x6ec13381ea91b3)) (q (w 0x2db620e844c84cf 0xeb25b7c6070a59 0x23b25b8c3cb08da 0x66a5b9c31d0646) (w 0x9040d94b75807a 0x19c20d9c5210a4a 0x19ca5bbc0c5019a 0xafa06dc42d01b6))) (q (q (w 0xb841064b79913a 0x9c3388b7096f7 0x2df614d829d0c6a 0x139a3f6c7ed0539) (w 0x2b825bfc40902c2 0xa8c13f82830056 0x18e2570c439053a 0x2e062e985e10622)) (q (w 0x1a9407d8a45030d 0x2e0e35f86bb0cda 0x3ec160804b0899 0x72e0e58796970b) (w 0x1bc03988230e19 0x2e1e39185989047 0x14925c4c37d089d 0x2e2e0b8816d070a))))))) (q (q (q (q (q (q (w 0x3ae2ff80eb141d 0x283e0b8816b13a5 0x1c322eac5d50179 0x196a386c0d501c6) (w 0x23342254b8d893a 0x5bc0b682c0919b 0x2c3c59a8a32971f 0x28ce3cd82cb0a9a)) (q (w 0x1ebc5198b4d0f2d 0x22f259ac4671467 0x2e4e2528b91870a 0x11943d987a90f42) (w 0x15844a086010c06 0x2cd43d2845f0f46 0x2e560cb88ac966b 0xd3c1a486f9116d))) (q (q (w 0x294a5cbc30b0f5a 0x180432b8989049e 0xd1c3d986f90c3e 0x17e43d68319064a) (w 0x1e6c5cb87770616 0x1ddc07c82c5166a 0x1e6c0b7816d172e 0x262622f87a2858b)) (q (w 0x181c4ab42c5858a 0x28ca59ac59d14a7 0x62c49242c5858a 0x24963d682a9055a) (w 0x1842519c5931719 0xf541bc4b8d8ac2 0x2e662f18458972f 0x18043084b9b8cbe)))) (q (q (q (w 0x5bc20e85cc973b 0x2e2c3d44b9f82e2 0x14e422f87a30aaa 0x185425286489717) (w 0x11945cf87a09743 0x184430087b30c2a 0x2e2c2f982c50f62 0x19625c5c45f0f46)) (q (w 0x12243d04ba38c0e 0x1ec422e87a508b6 0x25ec5304ba5858a 0xb2c0b7816d0582) (w 0x29865c587af0f36 0x37c3d084970ead 0x29865308ba781ca 0x1ebc16287b10a9a))) (q (q (w 0x1c344114ba99716 0x253c5b5820c8e1b 0x142c0dd85851047 0x17f4278819103ca) (w 0x15343d3879704f2 0x1ebc3d685390a8e 0x6ec4114bab9716 0x1eb413c858503ca)) (q (w 0x13c42fe81910a16 0x3b422c48238aa6 0x9e45998b0e975b 0x2eac5304baf8f36) (w 0x1ec2530c2c50f62 0x1e5a162c2c5174e 0x2492530cbaf14c2 0xb2c3cb87ad129e))))) (q (q (q (q (w 0x24965c587af0f36 0x17fc49285a10b71 0x292c50785770f42 0x1e9c2ab82791756) (w 0x298416587971046 0xb145c587af0f36 0x17f417e8b6a858b 0x17f4037870c9047)) (q (w 0x208c46c855d03da 0x1e5a386c7ad0322 0x253a386c70d1752 0x1e5e57e89d51306) (w 0x1e8a48bc9170b35 0x14ec2928ba5070a 0xb143d4870d0f4e 0x5c40b68b8b0f5e))) (q (q (w 0xa8417a8756858b 0x5ac0b780bf01c2 0x1aa386c2c50f32 0xe9427380fd02c2) (w 0x2c0048005089e 0x242a3857c8013 0x19dc20084a306fe 0x1a0c34386b90e3a)) (q (w 0x1e9424880d10cfe 0xb3431a83cb08c6 0xa8423287af0592 0x7c40b5800b000a) (w 0x108c3d087ab0f3a 0x5c416287990b9a 0x155c0f5400982de 0x232c3cd41f184f2)))) (q (q (q (w 0xa86162879902d6 0xa5c15084650f5d 0xb143cc87a10012 0x97413c81ca8013) (w 0x17c5878319068a 0x5b45c780ed022e 0xa6c175879b02d6 0x1e840b5870d0012)) (q (w 0x260b782c50f32 0x1e6c58780f9065d 0x1e6a0e5c1fb03ee 0x19fc36a81cb0582) (w 0x2c002816d01a2 0xa6c17a829f0c2a 0xb143cc816f02d6 0xb243cd40058012))) (q (q (w 0xb143cc80050013 0x163d084650f5e 0x119c3d2400b8912 0x25843d4400b8016) (w 0x5b42ad85550f4e 0x2e7c318829a8397 0x5bc00587af0592 0x14162879902d6)) (q (w 0x151c50740058f36 0x2412005cae90f4e 0x2c3d841f785d6 0x5bc2e68613000a) (w 0x11a2005c41d02e2 0x7ee21a8171887e 0x72c005c00b0f5d 0x1ddc48487568397)))))) (q (q (q (q (q (w 0x119c3d289390916 0x18442ec86010f66 0x1eb40b7816d0396 0x143d8800b0bde) (w 0x178c21e40058f36 0x1423287a08017 0x5b61758348800b 0x16944f841cb8536)) (q (w 0x1e640b581ca852f 0x5bc5878319058a 0x18642e6416b8f36 0x1ebc004816a82df) (w 0xb143cc80050013 0xf41bc40059312 0x72e12e88a482d7 0x22150c31111fd))) (q (q (w 0x161628799000a 0x1bd2004c3590ded 0xd641df42c586b2 0x13be1ac84ee877f) (w 0x277233bc53b1365 0x180c19946878a76 0x1b5630086588667 0x99a37ac5f51571)) (q (w 0xc2458d42678aae 0x1c362b38b708def 0x299a38ec5fd16d5 0x17dc45d47578a76) (w 0x1e662fc8a288eef 0x14d23cdc5ff1521 0x1d82298c5310bb6 0xa345ae45358c02)))) (q (q (q (w 0x1e8629f8a308f3b 0xeb23d1c17b1195 0x24a23d2c47b090e 0x3a44e147a789da) (w 0x153458047a98bee 0x1eb629d87a68f57 0x1ebe3ea81f70f3d 0x247a3d8c547059a)) (q (w 0x8dc16880af14c6 0xb040e6829f0536 0x140d5827f124e 0x734109829a8f67) (w 0x1ece0d5827f0f66 0x9fc3d9801f053d 0x14fc3d9c1cf0ebe 0x24160bd84ed0356))) (q (q (w 0x1732484c7a10ad2 0x60c14f491f877e 0x24a60d582c0924b 0x17b249cc56116b1) (w 0xf5431e498389e6 0xb4416982bc9313 0x25364a6852285a7 0xd7a4d9c23b046e)) (q (w 0x17ac018880500de 0x270e1c28520900b 0x187c5d149dd89da 0x28a642e8a96941f) (w 0x28c635e870b097d 0x292e304842f08b1 0x298607982870581 0x14330867f019d))))) (q (q (q (q (w 0x22f41ef83a49523 0x8440c44a9786fe 0x986130840a9573 0x213422d89611075) (w 0x23640f181a10376 0x1cc428884b129e 0x3940c782a90516 0x12443b740eb81d6)) (q (w 0x2c0645b887515fb 0x253c46c825503c5 0x2c0448842558ae2 0xc1c18583090022) (w 0x254a580c18f0552 0x2c0408b4b0f8aba 0x263c22d8b0f01d6 0x3ae0728073031e))) (q (q (w 0x78a580c35b0879 0xa34580805704f2 0x2c3e2ff82af0bd6 0x2c6e1d9837b0879) (w 0x17fc2ba87970c52 0x224a314c2fd0616 0x1e3c4338b5d894e 0x17b430687971086)) (q (w 0x2dae2ff85570c52 0x2dc625684a71091 0x2dc43c284a50f29 0x2dae1528b6a9717) (w 0x15cc2798267129d 0x15c13c8b3916d6 0x2c3c076845b020a 0x39407584650226)))) (q (q (q (w 0x129c421879689e7 0x99c3b54b6b96e2 0x1dbc3b2894f1126 0x2dc65b584910612) (w 0xc245b884910ea9 0x99c306898296e3 0xc2c43a89990f2e 0x2c04080862916e2)) (q (w 0x3b422d85ff09e6 0x11940898b0f054a 0x224a152c0e501d6 0x1e4c423886b16d6) (w 0x9e459c855716e2 0x10b41af810500ae 0xc2c22d80eb054a 0x224a152c11301da))) (q (q (w 0x195c42188671716 0x78c29b834311b2 0x2c04082805700b2 0x177c2f285eb04aa) (w 0x1e740c882af131e 0x17fc0768113054a 0xbf422d80eb01ca 0xa965a28b0084ab)) (q (w 0x1e740c882af0bd6 0x95407580e50bfe 0x17ac14682a489e7 0x3ac07285ff055e) (w 0x10b44028116854b 0x17fc1da837b087a 0x2c6c095437b81ca 0x2d0a095c42d01b6))))))))) (q (q (q (q (q (q (q (q (w 0x17fc095460d84aa 0x17fc4028b008257 0x27b4095462981ca 0x2364306806f0c52) (w 0x95427982a506f6 0x39418382fd0612 0x2a6c1a240eb81d6 0x237a095c615094a)) (q (w 0xc9448940eb81d6 0xd3a12ac0f90972 0x17fc156828b11b2 0xa96075885101ca) (w 0xd3444589a510ad 0x2154183845b1076 0xa9417e88d90616 0x1fcc075878710a2))) (q (q (w 0xc1c4f6437b81d6 0xa941bd82fd11b2 0x1cd2075c0eb10a2 0x1d52152c1050202) (w 0x1ce21bdc73b02c6 0xdee1bd815f02c2 0x181c29b85711325 0x13f410c857e89e7)) (q (w 0x1d0a306c5c70a02 0x1d3400b80130032 0x3cc07d8a908c53 0x182426184588e77) (w 0x201620884e88e87 0x10a24c1c33b1335 0x8ac5bd442988e6 0x55c0a0814304ae)))) (q (q (q (w 0x11c07f447382b2 0x19224c7c2bf057a 0x23b24c9c619095e 0x266e00284af096a) (w 0x139a580c547073d 0x144d04b0f878a 0x2476002891c9343 0x32330c0050cc1)) (q (w 0x14332400d800a 0x107e002841e8ccb 0x199a338c0050ce1 0x143364667800a) (w 0x1afe00286be8cdb 0x1aea360c0050d81 0x1433546bb800a 0x1ade00286b68cd7))) (q (q (w 0x27d20ffc00503fd 0x1447649f5800a 0x1b0e00286c291db 0x1b6a53ec00514f9) (w 0x145b946db800a 0x2b860028ae09637 0x2df23f6c0050fd9 0x145bb4b39800a)) (q (w 0x160028b82968b 0x21125b5c40111d9 0x20a25b8c46508b6 0x1acc0da4b7388be) (w 0x199c3924b778cda 0x248c1f283870b32 0x2240a947259102 0x183c5b88b728113))))) (q (q (q (q (w 0x20f40bd87be96e7 0x2df6204875096f7 0x1aa25c1cb450759 0x20025c7c1870cda) (w 0x193a5cfc6110c02 0x180c4364ba3894a 0x5c39a4ba58c02 0x2e9e42880190026)) (q (w 0xd3a5d4c6710759 0x17242914bab85fe 0xc8c4934baf8582 0x5ec14f4bb1835e) (w 0xa5e14b89569767 0x2ed60f5803103c9 0x187c4ab85cf0c6d 0x8bc1168146976f))) (q (q (w 0x2eee4a585309773 0xa6c14e8027171d 0x26a611689a8977b 0x23b44ff8241124d) (w 0xbbc24984811636 0xa642814bbf85e6 0x2f061b485470876 0x12d45e1c37f0891)) (q (w 0xe1c5a283be978b 0x199446a4bc7870a 0x2f260c0829a91ab 0x1bca5e5c0af1521) (w 0x16625e6c4a3093e 0x18245644bcf8476 0x2ea25e8c013148e 0x15541994bd386ca)))) (q (q (q (w 0x21425eac5730ae2 0x2f565ea8bd788ce 0x2b3a5ecc56f0c79 0x9740e98bdb80d2) (w 0x2f760bd82cd0a8e 0x14da5efc2790f91 0x17d431c4be1837e 0x15c459b852e97c7)) (q (w 0x5ac2854b378ae6 0x15cc2b783b50a12 0x2f960d0853682d7 0x2f7a5f3c1a10a5d) (w 0x18f443a4be98a9a 0x220a5f5c56f0912 0x12944414bed9716 0x1e3c19d887917df))) (q (q (w 0xc643fd82c91142 0x2b3e2048ace97e3 0x2f625f9c0530729 0x173c59b4bd98686) (w 0x153c314816b00d2 0xee41da825d04f6 0x2fc4654b37877a 0x249c07681c7022e)) (q (w 0x17c166827f057e 0x2f7459b885c97eb 0x1f241668be9086a 0x2cde5ea887104f2) (w 0x118c4218bf1174d 0xef41dc83b508b6 0x2fc62a7852e97bb 0x20ca5fbc17b03a5)))))) (q (q (q (q (q (w 0x2f6443a8b3717ba 0xafa59bcbd510e2 0x5cc13e81d312f6 0x3ac15482ad0f92) (w 0x118c2ff825d01ca 0x2cdc3f187fb0632 0x2f544388be90686 0xb2c07587c897b3)) (q (w 0x21c43fd846317b2 0x2f6659b87e317aa 0x15cc2b881df03a9 0x14bc02d852c83ab) (w 0x18d20efc5730ae2 0x5dc24b84fb05ee 0x1b3451488750876 0x199c2fe85f9017e))) (q (q (w 0x5cc01082ab0552 0x17142e58285050e 0x274415e81cd03a2 0x9740d081d90f92) (w 0x205c1de83b9076a 0xbde3fd85390fc6 0x17e43b7849710e9 0x10cc08b85ed01be)) (q (w 0x14dc1c9805300b2 0x5401f81df05ee 0x15cc1de85710aea 0x77e41987e30632) (w 0x12244288b25073d 0x17e4514887506d2 0x114c22885ed0bfa 0xee41da8575072a)))) (q (q (q (w 0xdf429c8573077a 0x15cc2b8852f0a6e 0x125c06f876e85ef 0xbdc13c81be8867) (w 0x2f640ef88330412 0x2f5459b87e30686 0xab4219887483bf 0x15d40ef85cf0c72)) (q (w 0x2cdc3f183430ade 0x6720efcbd91066 0xaa217bc20503aa 0xb1427a82f70866) (w 0x12bc2e684930de6 0x145440b8565083a 0x185432583e9001e 0xe4c08642f79106))) (q (q (w 0x127417b8aaf021b 0x82432188830682 0xef41dc83b50416 0x274415e42f78632) (w 0x14dc0d081bd0f92 0x1fec2b985710726 0x11444de884288a3 0x2b2419d849d0f1e)) (q (w 0x2f5418c82f710f2 0x17ac13e8bd91066 0x21d459b87e30ff6 0x15d41a185d70c72) (w 0xbde0ef85df0ade 0x45c0ea845717c1 0x8242b880e30552 0xd0c2ef802f0ae6))))) (q (q (q (q (w 0x77c14682f70dc2 0x14da228cb370fc6 0x7540df8457872a 0x1b8422880e30552) (w 0x77c2ef828d05ee 0x8242b88b370fc6 0x7561a185730772 0x1fec0efc1ab12c1)) (q (w 0x28a40c787c905ef 0xee41da83bd0332 0x288a228c0e30552 0xd0227dc5cf0bbe) (w 0x2abc08384550caa 0x38c08b84fb08a2 0x8242b88575005e 0xef41dc83b50416))) (q (q (w 0x11561a18bea88a3 0x15bc2ba85f90c71 0x20cc22a8ba689f7 0xee41da845b08ba) (w 0x125c4194455877a 0xab43b780e50b8b 0x20ca511c5df0c82 0x1e3a592c0e50866)) (q (w 0x2cde19d849d137a 0x234c15e82cb0f91 0x173432584ed0a36 0x234e10582090c2a) (w 0x234c43c8b371591 0x9f4154841d0632 0x288c59287fb055a 0x115442181d510ce)))) (q (q (q (w 0x234e1a184fb10ea 0x274459bc1ab0579 0x20cc23180eb0f92 0xab413e87fb11a6) (w 0x21d418c8871164a 0x754433834309f6 0x2b2419d84dc91a7 0x25641de83b910f2)) (q (w 0x119c4198ba7070a 0xed451188d308ca 0x13ec43a83bd0772 0x219c22a88430686) (w 0x7744b848d383aa 0x2c94154819d1372 0x234c2ff85fd1066 0x114410284551086))) (q (q (w 0x13ec43a81d510ce 0x6ac0e844518686 0x234e13f8b3688ab 0x234a44fc2c9113d) (w 0x234c3fd4959858e 0x1f244338319059a 0x20cc5f58ba69373 0x26e4438846508ce)) (q (w 0x1f8c1de83b9076a 0x11440ea834304f2 0x15c413d841883ab 0xd0e2b783b9076a) (w 0x268220cc54317bd 0x114632588830966 0x156c1a1846102d5 0x5cc4ce43438be2))))))) (q (q (q (q (q (q (w 0x15cc2b781d3074e 0x2e9c034840913a2 0x11861de83b9076a 0x1a40e881ab0ff5) (w 0x9742308111133b 0xee413d86290f92 0x21c420c83b5077a 0x2dd428544618686)) (q (w 0x1f8c166899c9373 0x21c420c84610bfa 0x97413d86290686 0x1f241de83b9076a) (w 0xb2c22a434390ba 0x9743fd8bdb0833 0x11561a187c90a7e 0xee41de845f155d))) (q (q (w 0x115622a8871076a 0x11543e482f70685 0x266427d42f784f2 0x195a1a1c20910ea) (w 0x1b0455544558c0e 0x119c1998ba688c3 0x15d42f7863689f7 0x2f54433499d8ade)) (q (w 0x1a45fb4a2385ee 0xed429c854f1452 0x142a555c3bd0772 0x5ec297885d0b9e) (w 0x7440e981a102e6 0x15bc12e8be900d2 0x1f24166827b0c52 0x219c27d887104f2)))) (q (q (q (w 0xee41de857305ee 0x142227dc571076a 0x20ca564c50b16ea 0x10942e64b37818a) (w 0x9ec555862897ab 0xef41dc83b504ba 0x45a555c2f710ce 0xb345554bd981ba)) (q (w 0x15544334aab90e2 0x13ec3e48aab05ee 0x2aae079844a89f7 0x21e227dc27909f5) (w 0x15c42ba825508aa 0x16402a815c97b7 0x2f7e08882b297bb 0x45c06f80d50259))) (q (q (w 0x5640ae80970142 0xef41dc820b0412 0xe54083845303aa 0x13ec3f140a18772) (w 0x2f6c3fd40a18142 0xbdc43381d51086 0x1174050c0a10f1e 0x40c06a8116825b)) (q (w 0x17f4288819906ba 0x17c1b1836910ba 0x214456783a5073e 0xdf42b9856f025a) (w 0x21c45f484fb0fc6 0x20ca096c0a11446 0x284096845388b6 0x12745ee878e8143))))) (q (q (q (q (w 0x7543fd88bd1152 0x2841c9884306fa 0x1f8a096c2f710ce 0x16402984fb1686) (w 0x16609688330142 0x6fc02b8051022d 0x15c429b852d03b2 0xbdc43385730412)) (q (w 0x13ec3f180e500b2 0x124423188508143 0xab432089990ede 0x17fc07280a10bbe) (w 0x28610484fb0fc6 0x21d2096c4971331 0x1dbc09684970c7e 0x15d42e785df0c82))) (q (q (w 0x21720eac56f0412 0x125c1a14a2386d2 0x37c3b780a11066 0x14408b84fb0fc6) (w 0x14b40ec81bf00ae 0x13ec3f181d50a6e 0x219c2b982090ae2 0x284419805905ee)) (q (w 0x15d42fb863680b3 0x255415e40a18ade 0xbde4e6843c83b3 0xb0a27dc4d70cbd) (w 0x61232fc677088e 0x86c27f4185804e 0x41c08b4677842e 0x15d43048b5e939b)))) (q (q (q (w 0x267443a4acf8ae2 0x14fc0d5892e933b 0xa04141891c9687 0x2f6e1b487a696bf) (w 0x272a4d1c3851345 0x26724e5c38d01f6 0x34c370499d8912 0x2f8635286ba97bb)) (q (w 0x18d25f4c0f91125 0x1642dc4beb8c2a 0xa8a5fbc56f0ae2 0x26744194bf982e6) (w 0x268a4cecbd708ca 0x171c4e14bd78356 0x5ec14d4bfb9102 0x2ffe02a839697fb))) (q (q (w 0xa72600c0390335 0xc2457e4c0385d6 0x3016140829a95fb 0x301e25485950c91) (w 0x140252cca590815 0x199a604c17d06e2 0xb04605c6bb0352 0x185c1778634981b)) (q (w 0xa74175863c981f 0x304e1b3839e9823 0x1aba08fc2d9023d 0x4b43b742d98d6e) (w 0xb640da412d8612 0x3ec010866685b3 0xb0c53081cd03a2 0x1c8c2cc8bcf0482)))))) (q (q (q (q (q (w 0x205c2b286f30d7a 0x305e22e8842982b 0x14da60cc0591665 0x118c1ca883303aa) (w 0xee41048571037e 0x14c5794c1b8ae6 0x20cc21981d5022e 0x10ce2b9857108c6)) (q (w 0xe5429b81db0a59 0x15c421981d51836 0x45c21f85730772 0x75659284631066) (w 0x3cc0edc36b0ce1 0xe144db83a301f6 0x124c1d681d510ce 0x118c02f8833083a))) (q (q (w 0x1fec40b8565022e 0x15ec47641d5964a 0xd3c175863515ae 0xa1412089db10ba) (w 0xb0c370827d0b92 0x3b40808105057e 0xfa42578b2503aa 0x1e3c60c88830c96)) (q (w 0x16440b8565134a 0x305c1a187fb0c2a 0x9fc2b78c108867 0x1fec594876f0196) (w 0x1f8c2b780a11066 0x2e145d440a18866 0x107424080c5178a 0x205c2b284631066)))) (q (q (q (w 0xa6c1e5802704fe 0x9fc30a881b0c6a 0x267443880a110ea 0x2bce3fd84330fc6) (w 0x20cc20e8bc5177d 0x1f8c40b856508c6 0x28443a8af30866 0x2864288c170ff6)) (q (w 0x118c154812d1065 0x40408286e1031e 0x192c1f484af03aa 0x269460c878f1106) (w 0x18541048b250ff6 0x4b65ef8c170686 0x1f8c0eac2c90ff5 0x2844ce8871025a))) (q (q (w 0x118c2e240a190a2 0xd3c184876f0686 0x1e3a096c85100b2 0xb2418c833b1142) (w 0xd34219c99d10e2 0x16409687e30ff6 0x210a096c0a110f2 0x28443c812d159e)) (q (w 0x84414d40a190a2 0x84629c8bf6825b 0x2bf451540a18142 0xd0c05080591106) (w 0x28443c84a50b8b 0x2b3e1b487d490a3 0x12579c5c10a45 0x3cc4fa4afd82f2))))) (q (q (q (q (w 0x5ec0ba80050d76 0x159440d829b004e 0x21c405084a5102e 0xc8c18e827f133a) (w 0x21e402c83191266 0x2172592c8510fc6 0x1c942a7817914f6 0xdf41f28531182a)) (q (w 0x68c491886701e6 0x28bc46982bf0342 0x2c94493888d0c9e 0x205c2b887fb04fe) (w 0x1f8c0508879094a 0x16e2392c7c910a2 0x223444088670aae 0x1642b785711832))) (q (q (w 0x1c940508879094a 0xb242e287e28e4b 0x12944ce88710ff6 0x171639280a110f2) (w 0x13ca392c07317b1 0x8140d082bb1712 0x6ac43385730416 0x3e45b2889d057e)) (q (w 0x1e3a105c0a1094e 0x1644e8820b11ea 0x82e4ce85c50ff6 0x2bfa279c05911e9) (w 0x13cc3c7885181f2 0x82c3e480eb1066 0x171405084df0fc6 0x3ec333420b8ff6)))) (q (q (q (w 0x2c9636d8b3889e7 0x15c447a84dd0cb5 0x137c02c83bd0772 0x171421f84330142) (w 0x272a105c20b0ff6 0x91429144338362 0x116c59b45c5847a 0x2cde40b80630cce)) (q (w 0x13ee2b8857509f5 0x2e264c7800d0d19 0x45c22d803306f1 0x122c3b74bbf876a) (w 0xd1422d83091066 0x82c42180a100b2 0x1e3c4ba876e97b3 0xc7419186b692eb))) (q (q (w 0x13ec0b288790d36 0x13ee18c85650292 0xc6c190814b1819 0x32c06284fb0f1e) (w 0x114c13f88170aca 0x106227dc20b1086 0xc8c35d86c3166e 0x182c43c8867063a)) (q (w 0x1f242b284fb0c12 0x210c3f1899d10e2 0x17ec41944fb8416 0xe9c1b184390a22) (w 0x15bc27d840900d2 0x13ee3e480a10ae6 0x1642b785710b75 0x28427d84e707fe)))))))) (q (q (q (q (q (q (q (w 0x5d442e831917b2 0xa6c0b9817902f6 0x2f643f1827f1036 0xc644ce88710ff6) (w 0x26743e489d10f92 0xd14244899889f7 0x16410480eb1066 0x13ec18c80a109be)) (q (w 0x32c5bf89748acb 0x20cc3a680970dc2 0x116c039807500de 0x2841dc8209022e) (w 0x1cc0f14209817e 0x40c16086e10342 0x82402c80ed0212 0x9fc40d829b02e6))) (q (q (w 0x82c42183190ff6 0x21c42b287e309f6 0x15943f181d5133a 0x21720eac99d10e2) (w 0xe8c1b482098a9e 0x182c29b852f06fa 0x15c40d081ab10ce 0x13ee10588430ae6)) (q (w 0x20cc05084890685 0xd0e105884308b6 0x10243ce8a23074d 0x1d4037874d0dc2) (w 0x1596050805f00e6 0x5ec30582090a5d 0x234c14d81a110ce 0x15cc2b8827f124e)))) (q (q (q (w 0x21c4166820b1086 0x1f240ea87fb133a 0x1d32104c3430fc6 0x1a2403a898f16fe) (w 0x5cc013866503c6 0xa6c0d08047015e 0x9fc40d8927057e 0x16440b87fb0592)) (q (w 0x1f8c0ea820b0142 0x8244ce88710686 0xbac02c834e83ab 0x2f8c43a41d583aa) (w 0x15bc2ba876f05ea 0x13b43d9420985d6 0x28ac15f434382f6 0x182425688788ae3))) (q (q (w 0xa3408585ed0f1e 0x2842b985750862 0x15d60ea820b1086 0x11622f6c0dd17b9) (w 0x177c2f586e100a6 0x6742fe82ad0aea 0x37c08b82a9005e 0x82c42182050612)) (q (w 0x282017c1d5093a 0xbc0cec76f0916 0x81602c8344805f 0xc644938bf509f5) (w 0x13ee4ce8871059a 0x814188848910e9 0x1f8c05087c909f6 0x2172102c7fb005e))))) (q (q (q (q (w 0x232c14e817b0412 0x9fc102876f0196 0xbc3f182cd0ff6 0x114c3e4899d10e2) (w 0x45a017c20b1086 0x81601780df0aca 0xc64104c1a1124d 0x5cc1a281e309f7)) (q (w 0x9fc14e88cb05d6 0x17b403787fb0592 0x26744388059017e 0x5ac0f0851080b3) (w 0xda422c885d0b9e 0x10c41d283a706fa 0x1bc3a686e10812 0x45c02f807300ea))) (q (q (w 0x8143f18059177e 0x82c42185730ade 0x28421a81d5093a 0x210c229819d005e) (w 0x12745e8402f8416 0xee408481030dc2 0x1e3c25683bd076a 0xbc08380a103aa)) (q (w 0x199a017c20b1086 0x8440174059819a 0x286164895c805f 0x221c22480491795) (w 0x74a0b5c75f083a 0x11320cec01f02fa 0xdbc54141d587c6 0x7f414485cc840b)))) (q (q (q (w 0x11bc2e641fd8ada 0x8461f28ad28417 0x126a144c4b50892 0x126a1dac6c90e0e) (w 0x15ac0fe43b98756 0x8142e0864a83fb 0xef639583ad179e 0x1c8c2e482050d79)) (q (w 0x2a9430d859905be 0xef434b86c1023a 0x12041d6411d9462 0x6da1dec671040b) (w 0x114e0e781d3046a 0x73a2b2c3e30d71 0x1b5c197456f8096 0x15d618587988ae7))) (q (q (w 0xaa45068b11027d 0x17b601784f50612 0x18d236bc33b141d 0x7bc0db46e18c2e) (w 0x114c55c818903a2 0x1c1e185834e83df 0xf941d686b508a5 0xb7a3a6c5690a3e)) (q (w 0x187c3ba476f816a 0x1e3e4748ae9062e 0x7ba30ec61d0b99 0x199433686af0d52) (w 0x73c55c81d08f67 0xd2c2d7865a8f93 0x218419d85f911a2 0x1f8e534878910c6)))))) (q (q (q (q (q (w 0x1b3a197c245065d 0x84c367c2f903fe 0x29fc1f288ec8ff7 0x280240bc35515a6) (w 0xeb2419caa7061a 0x210e25784b50926 0xfa4357852108a5 0x74c11a88ed0d6e)) (q (w 0x91440b485d839e 0x282a40bcad31106 0xc2451248678aea 0x21d63b3887181be) (w 0x7ba43cc41d15d9 0x1ae437986a10d62 0x173415c87c892eb 0x1a8435a81ee933b))) (q (q (w 0x25d24e8c4ef077e 0x2dc4e885cd08de 0x11bc4ce47b38f66 0x2ea24bac3bf0d52) (w 0x23a24cec36b06fe 0xdfc3d949d18616 0x1241e4841d06d6 0x10742248b91073a)) (q (w 0x19b44ba47b3910e 0x10741b5899d0ce2 0x1240798385073a 0x107422487b30792) (w 0x23d43c947b3910e 0x1eca4bac70710fe 0xc2458847b38ebe 0xbc3ae80df0dee)))) (q (q (q (w 0x1ecc21d4a0d8fa2 0x23f23d9c879083a 0x1c1c15583490c46 0x21cc507c30b11e6) (w 0x9f4320876d092e 0x1f8442d85cd0bfa 0x21e43d9856d0ad6 0x23b23d9c02f083a)) (q (w 0x1732511c38b034e 0x21c43b94a2585aa 0x1dcc46187749507 0x187c4534aa790e2) (w 0x229e3f487dd0eb6 0x27ea55cc39d039d 0x183c0b84b37954e 0x1ecc0888171886a))) (q (q (w 0x18ec49683488f67 0x120c24a8ba8977f 0x7c54a4bcb8192 0x7c01381d2952b) (w 0x15b42b585cc97a3 0x271618589c497b3 0x1d345694bdd883a 0x1d7c3ff84930902)) (q (w 0x7c01381cf0092 0x112414887b302d6 0xd123a6c887083a 0x25b41548871131a) (w 0xaec4418a690ee6 0x73c12e8bdd0e9a 0x5ac00f802717a2 0x221c3d98439017e))))) (q (q (q (q (w 0x27123a6c02f0522 0x2f2a4c6c41d0872 0x263443989c586fe 0x1124024874d092e) (w 0x1d7c20e8887015e 0x1fca3a6c2910f66 0x1d344c6c1110596 0x2f761b283ac8e9b)) (q (w 0x114a5f1c0bf140d 0x84c1514bf5870a 0x186c18f4bf782ea 0x2fdc52886ba863f) (w 0x303630c83ac94a3 0x3046327864d07ca 0x1aec0ba839d03a5 0xc7c5288c11064e))) (q (q (w 0x294610a81d2864f 0x144c4ce831d1215 0x3cc465817b02ea 0x221c224804904fe) (w 0x242e20e843b0792 0x140c3ea821b05f1 0x26745e3816e982b 0x31420e836906ca)) (q (w 0x1d6c0e58bd0982f 0x1d7c1bf8bcb02d6 0x1f8420e84490092 0x1d343d98887015e) (w 0x306610d857e8397 0x232c485c1791215 0x10ec1e483269837 0x112402486710cce)))) (q (q (q (w 0x1d7c46a8887083a 0x221c20e84490092 0x307647487f4864f 0xa740bd8c1f85d6) (w 0x29fc1938283053e 0xdc460f82a29843 0x107421d8c2102f2 0x232c5ec890a983f)) (q (w 0x1d7c20e8c1f04fe 0x147c4c983ac9217 0x17c22981cf0716 0x5ec3d7836f022e) (w 0x307e188875c86df 0xdbc60ec0cb183a 0x33433286af14fe 0x12405f8b45018a))) (q (q (w 0x221c076841d0892 0x1ec21b7c75f1216 0xc7458247b186d2 0x9fc0ba8512960b) (w 0x1d2c45b8ab69843 0x184c31d85f50f12 0x6ac1df85cd00d2 0x83c10981d3039a)) (q (w 0x308414d82eb05f2 0x9fc5ec87b1160a 0x199c366836f137a 0x32c06680c5168a) (w 0x1124024875f1216 0x72c3158887083a 0x5ec61041cb805e 0xaec54a83bc86df))))))) (q (q (q (q (q (q (w 0x2b4c24983e50fa2 0x1f843f380af1106 0x1243a6875f0f66 0x72c443841d0892) (w 0x12041778816877b 0x1124141829d0ffe 0x205e20e843b0792 0x242e2b48ad310e5)) (q (w 0x288c569848305f1 0x1ac436584530a3e 0x8d45fb86bb0cd6 0xa8c0e781d30502) (w 0x1240bc8023053e 0x10ec1e488870892 0x5d440b4bf7883a 0x2fdc1938283053e))) (q (q (w 0x1bca193c90b0ebe 0xe9c2e683c50c32 0x17c1bf8c17178e 0x199c05f841d022e) (w 0xa543af80cd018a 0x12448580ed02f6 0x10744438449064e 0x45c02f8bf48c33)) (q (w 0x31433286af0c32 0x1d7c19380bf019a 0x1074224804901da 0xc8c35d4327910e) (w 0x17230cc88305e6 0x48c03c8727011a 0x1a43a88143028e 0x74c0e6805f0342)))) (q (q (q (w 0x1e4c3b982f90426 0xdbc14d82eb0c32 0x33433386cd160a 0x3cc60d80bf0196) (w 0x242c19389bd04fe 0xdf402481cb077a 0x107444380ed0892 0xb343ed41cb8ebe)) (q (w 0x72e3a681cb0222 0x1aec51186b108a5 0xb443264327839e 0x137c23443bd8c36) (w 0x10fc21a860f0396 0x200457389488397 0x16742788b6e8c33 0x5c04b474d8a9e))) (q (q (w 0x57420684170822 0x1ffa04bc02f09d2 0x1d7c4ce84810c32 0x1124024843b0792) (w 0x1ae230cc887083a 0xf2424d870306fe 0x1b2c1c284ee902f 0x11bc24085cd05f2)) (q (w 0x1bbc00444ef883a 0x242e1bf83850d97 0x205c3188a238b9a 0x98c0e84bf58792) (w 0x22c0b381b7013a 0x1a7c36286b500ee 0xb141df86790cfa 0xe141ce83990012))))) (q (q (q (q (w 0x11bc27785cd03f2 0x1d7c20e8bf50756 0x1bbc30e40778792 0xbb41ccc37f1216) (w 0x5d403b84970906 0x3c414f829d02f6 0x1d7c30c80030506 0x1124024843b0792)) (q (w 0x1fe41668887083a 0x1bca03bc1cb0f66 0x222277c4930902 0xbbc602461982d2) (w 0xee61d483b88c3b 0xf141d380690c31 0xb7424d81f905b6 0xb76384846f0e02))) (q (q (w 0x8fe11e823f02a5 0x73411c823702a5 0xcac0444153847e 0x11c4090408982a6) (w 0x114c03481690112 0xb742e68281052a 0xdfc1c28bc709de 0x1b645a2841d0892)) (q (w 0x199c34e86930cf6 0x1d7c06686650d5e 0xb3421c80cb0ff2 0x1d7c05780cd11aa) (w 0x221c20e84490092 0x7e416886188113 0x126c60a806908e2 0x2b3c277845314f6)))) (q (q (q (w 0x1d7c1bf838506d2 0x5ec366869d0cf6 0x1c2435787f90112 0x2d1446a86670cca) (w 0x1d7c16680cb019a 0x12403b80af0396 0x226443841d0892 0x5ac00681fd1389)) (q (w 0x112402480af0ebe 0x6da090c887083a 0xdfc1c283ad0d6a 0x4840648a0c82a7) (w 0x1fca03bc08900ee 0x2410540898222 0x10ec0bd83c9133a 0x107413f8bd91196))) (q (q (w 0x71c1d34121870a 0xb543804169924e 0x232a105c46f03fb 0x48211cc0cd02f2) (w 0x5a211fc2390cda 0x126c38083c505b6 0x32c384843908de 0x5a4105829a82d3)) (q (w 0x2f1c2e684ef04fe 0xdfc20e827f17b2 0x13bc53d8c1882d3 0x5ec1b48acf0f3e) (w 0x9fc5ec837f02d2 0x199c3388721083a 0x3cc07d823f0472 0x90c045423f8596)))))) (q (q (q (q (q (w 0x8fe3af823e8117 0x21643c484cb1189 0x2f2a121c02f10c6 0xb560e682b917b2) (w 0x2f2a16ec9750fc1 0x2152195c3691546 0x11be42b87db1186 0x186615e82db0b99)) (q (w 0x19e63ed870710a9 0xb540c481f51795 0x6263af866d0d52 0x62412e82dd1795) (w 0x1ecc0b580f906fe 0x72c20e8449047e 0x221c07d875f01e6 0x1f820c4c0770596))) (q (q (w 0x125c0c441f59502 0x112411f87b302d6 0x1dc44381cb083a 0x6241bf832a8313) (w 0x3ec079875f02d6 0x1074224823f0f66 0x6260e58077110e 0x25d43f48b490ef5)) (q (w 0x2f4412e80f90cf2 0x112411f87b30312 0x1dc16581cb110e 0x98436042d5883a) (w 0x1af42e686fd0c2e 0x13bc24082c5075a 0xe9c1ff83c505aa 0xa45e8875f06fe)))) (q (q (q (w 0xae45ec81ab0346 0x624013801f039e 0x72c224823f0f66 0x107403b82cb110e) (w 0xb7617d82de85ab 0xf1c39084710da6 0xbee10a857f14fa 0x18cc47686970edd)) (q (w 0xe9c17d8481040a 0x29ec2e0821506fe 0x2f6416a8c0914ae 0x73c0d182bb0572) (w 0xa40138bd10192 0x8fc3d98189003e 0xb2c44380f90892 0x72c3af841d00ee))) (q (q (w 0xe64512829c80ef 0x1074485899d0506 0x8fe13f87f88313 0x62421d42d597b2) (w 0x11ec24387a5168a 0x1d7c16a837f083a 0xb3444384490092 0x1dc0e58489083a)) (q (w 0x1f7457387e685ab 0x29a41a742fb8fd2 0x9c0e9825d05f6 0xb543d9816b003e) (w 0x72c03b848b0912 0x1ffc53c88a68657 0x1224245832b0596 0xb5616a80770396))))) (q (w 0xbe2195c8f305f5 0xa0c14086670d9a 0xa8c24483710436 0x1d7c21d852b053e) (w 0xe660bd848b059a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,9683563503006389360226722564636575695824484450308),(4,222108194734179),(5,1130537661184376980),(6,1805979735667294212),(8,117658348609669),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(22,62871669684270893469147278),(23,235),(44,119989023840511190087385094),(59,415984427043286279477340577833),(68,52780383780905),(69,9961593115210722435078),(75,68010268689580802167791766),(80,544965795038674966),(90,10404368998033204142103),(109,959366236768223379),(117,123159597981865),(133,968373436358566035),(134,74357461301979076927676551),(135,7896021713497137275014),(136,15099961385),(141,36874525164759746403885085),(142,2926690972311310702631997023846178085645053279140053717419155304824930322),(143,10404369016175280226331),(144,4504915241225854243591236758128105143620747270),(149,6936768475076586381399),(150,2213861519564692922413),(169,17614096576439003012277370320161398790),(173,67103426624814251014062222),(180,2501329056583587900929377324178796555538540818418505162773),(181,28412966877247168575610884),(182,1556541),(183,572011034853392434),(184,123153423196245),(194,10773132750418941878293),(195,10773348923201055662084),(196,772470550095922356070345351667916586854501381444865261574),(206,31435797804511218035236869),(217,727940178971584252433408524294),(218,10847144907794660253702),(219,10847144912193109417990),(229,415986241059241028724246356009),(234,427889798859579414),(236,4685896367175817945126),(237,15089819496200320204806),(239,463926292795285545),(243,574473697957081921931403395206),(247,3278607011270598256519489436786753319976615940),(248,127004935766152),(250,69277554925620),(251,16979435581),(253,136354474942549),(254,15053110685878018850877),(255,1806001728584532012),(258,123315045764138898188501058),(260,752135226389880885),(261,1837537925522219069),(264,572025878461669447),(270,468418346275381265),(284,4464494902046164852741),(287,7181082675),(289,68917073527555444242677790),(298,69824827285535),(304,831924723608170158329017245737),(307,127005338443912),(310,936844940431990924),(313,128655344148625),(324,572025877991931983),(331,9408979023553231306941),(336,16980222109),(338,1008893737839919200),(339,468430992873914404),(340,103366241058964),(344,124807187701924),(345,11274756136),(354,218259904036963),(361,274752016621166630),(362,415984427043304293875850059817),(364,262474118076930293647676858374),(366,52507021154371139899619777536921403418),(371,140204511650014),(372,75564874335441879278280861),(379,604179122219459154038571679780),(381,810717210481557556),(383,128655545450653),(385,1053946228801650845),(386,1139539361270243502),(393,1148538315596882077),(394,1148557008905429173),(399,69825297080351),(403,5323619857106848708383788462363634827474636063214617493569542),(405,9335178470481430609972),(406,1432213954964668446),(407,11732696745459447185438),(408,105011816611870),(409,9187550532977523703905),(417,2150192940648814773646997491884070),(424,80273342496835),(429,108311694327940),(430,109411205955716),(431,116008275722372),(432,124804368744580),(439,1416241610797576531044503415009550893200752644),(441,11953940565911115702276),(444,116561924366468),(445,711654512695975969),(455,12027736550504854511622),(458,117661570228358),(459,126457663250566),(460,20106683056938839874482459427861594118),(470,15053020595190753755202),(472,112709740839044),(474,307041169819174324852864073756),(475,113809252466820),(476,1567320846488952860),(477,120406322233476),(478,69825297096763),(479,224307217989731),(499,38387453479846891496267846),(502,12752224425),(503,16980582629),(507,17114800359),(510,131401304367238),(524,36573843430010865532084232),(527,262468981064678267941168398340),(532,14757823148216879308818),(537,468430991934283783),(552,21104030036374498170841165133007650847),(553,5963285945831437142463892603076614),(554,1148555359906750654),(555,609138438938087858917432672390),(560,33551602663459632861003820),(567,1008875594085826612),(569,70730351517983196511912084),(571,628941247698974383220349649038),(572,1139531116677685405),(597,436893149621911583),(631,14610384314611207356482),(633,119989097627488584571437060),(635,4501496501875354673202),(637,860279341807231029),(643,9003074085041173471396),(646,1062977070777794724),(649,11601851321933478112127283614826985679610540244996),(660,486445941139071012),(661,32644834507256671550906388),(664,1071984270166769830),(665,74357498236005667501834374),(666,17114800357),(690,117571947095157761389420610),(695,31434690999862946835791879),(696,6936768436039225589782),(697,14462814841979846115358),(698,139103523217576),(702,1639370194458083372),(703,1639378441399271468),(710,626471412913719610253556088964),(712,1135037413527748780),(716,1648378493358686254),(717,1648386740299874350),(738,468430992672546863),(746,9039706321523815121043),(758,815243902068097125),(774,110016824845891427021455428),(780,29621708112329671178600486),(782,562982392772861988),(788,981897982155816976),(798,16980476092),(800,134152566751389),(813,140203706269886),(814,1035914782559625239),(815,2454426608218827128124894301577254),(816,1751936540138848260),(817,1121531005711491109),(818,1769950938648330244),(819,1787965337157812228),(820,9187541525778134745284),(821,1751958533056086060),(822,1823994134176776196),(823,3318039),(824,1842008532686258180),(825,7748447747163028619411),(827,468429893160902701),(832,3252501),(834,3350805),(835,544996034964398118),(837,3252503),(839,1139544861982556339),(840,3186971),(843,3350811),(847,3318049),(849,3219749),(850,3252517),(851,3285285),(853,3350821),(854,3186983),(856,3252519),(858,3350823),(859,1769972931565568044),(860,14352044320389790793794),(861,1783483730447679532),(862,14499618272979467206722),(863,1819512527466643500),(864,1842030525603495980),(865,3910970979345934680080),(867,3285297),(868,14794766178158820032578),(869,262474119626695511910847709250),(871,37480611392548597035008028),(873,3350845),(874,1148555360644874430),(875,1148557008704356511),(877,38085074311364760144543774),(879,3350847),(880,68726724984891),(882,3252549),(883,3318085),(886,3252551),(887,14942340130748496445506),(888,14647120165776485146642),(889,14610298737421724516418),(890,139103590383803),(891,12147990682),(892,139100369068205),(895,14757962780698666025018),(896,15053110685878018850874),(899,16980025520),(902,1837528577726857282),(904,80273342496875),(905,756685010740740136),(906,1026900988382969956),(907,954843394345042004),(910,1031427681311695017),(914,92919269867653),(915,1134987379439861884),(918,1143994578694602878),(919,963850593599782998),(920,80273342496822),(921,1035908187637710950),(922,1008886589873487968),(923,810728206269186100),(925,215421516141055859897210675204),(929,9408852905719624155286),(934,140203236565190),(939,544994935452770340),(943,67),(944,16712122597),(955,140204712829116),(959,139105000128669),(960,83021986971678),(967,1139536611953852444),(971,17114677429),(972,1139536062668251304),(973,7859258834688257720454),(974,125906229469331),(975,3984965149812410720297),(976,495452590638030889),(977,4464566959640202780692),(978,15053020599039514230850),(979,3837386693623106936873),(980,139102516584605),(981,126455112474729),(982,4464575992129231691817),(983,76468395468293576405196841),(984,9334597492382986838057),(985,299612925046751752641841537044),(989,31435797858561011640344612),(996,5922721126019670882801484392628228),(1002,31435797858561011640344617),(1009,564567759975410893685535260700),(1013,114358941221000),(1014,17613609731753707957505723450309787652),(1021,37480611392548597236351004),(1026,15101313229),(1028,1117012568181407864),(1030,3210012722792375926815),(1032,4464503913093844607007),(1034,4686017978109585170463),(1035,2515281263158676109724310561112092),(1036,270246767659229204),(1037,544968543952085012),(1039,1116972980930379896),(1041,125906632220841),(1043,1035926876180766772),(1049,9408947485158747136157),(1057,1010197460063806521014512951362),(1064,436896998315450399),(1070,5323619863093890321821854968614072626368249868451012749099014),(1075,8412530541511408525381),(1080,125356473647261),(1082,8412724203445163917340),(1084,55531176370196),(1088,56631157776466),(1089,69827377741886),(1090,572025878461472799),(1091,51682885672982),(1092,779213455781740692),(1093,140203437580460),(1094,69825297276990),(1095,108313439240333),(1096,31435871654542306642804758),(1097,56631157776406),(1098,572025878662799391),(1099,135802303979668),(1100,140203706269907),(1101,4685896367175817945110),(1102,51682885394454),(1103,544969643463712790),(1104,3210012722792375951391),(1105,140204712829133),(1106,16979984541),(1108,391859901523484703),(1109,572004987136565279),(1110,9335097462319832473764),(1111,1067452076055625780),(1112,1067469668241670228),(1113,134702322122872),(1114,1148546562739396765),(1115,128655679651999),(1116,495453140528439366),(1117,140204713083068),(1118,51682885673030),(1119,12950091770787864870978),(1120,92365419872296),(1122,9408893446913168605343),(1123,468429892288282644),(1124,1139538264443338948),(1125,544965795038658580),(1126,572017632124526614),(1127,846776247359185044),(1128,1148557009576886460),(1129,3800308533151081603113),(1130,19949268407121976427069444),(1131,81919253839900),(1132,128655344148649),(1133,954868135906754644),(1134,252231819058339855),(1135,1540265),(1136,626473226744986175303966031908),(1137,140204713083037),(1138,140204578291884),(1139,1116974629257904180),(1140,16980418748),(1141,139104663568468),(1142,262470492037476332793191841836),(1143,139104663568436),(1144,1098995419684708499),(1145,16980590773),(1146,17114202271),(1147,1148541610709139598),(1148,468429891147554852),(1149,9335151508261589885102),(1150,1053947328648847525),(1151,16980222140),(1152,1098995420221563028),(1153,127554691563656),(1154,32040334703961209678766121),(1155,47834460618772),(1156,3800484173536549052457),(1157,262473515126851682402793218114),(1158,1139541563179573424),(1159,3136252770294392332308),(1160,1556649),(1161,572008835561537558),(1162,12617900199),(1163,311994441502525245713119985710),(1164,274854729019115366590001463342),(1165,1148557009711120606),(1166,2150190453584585897409895756611588),(1167,15053092659383337893938),(1168,270246767659229220),(1169,572010484829143110),(1170,3726494533608875917317),(1171,279253966913970214),(1172,3800281511003225923606),(1173,1121527164602982497),(1174,138001528119390),(1175,31435797804513967284232230),(1176,7674768869354344947848),(1177,12752126013),(1178,8781695134059420057773),(1179,130857454665901),(1180,139104933036201),(1181,136905574113509),(1182,64683361092535831728144439),(1183,128654672912541),(1184,136905708339381),(1185,76171108339870595208839340),(1186,8191210155471250104470),(1187,1026919676791791668),(1188,125350030385206),(1189,8634116660276118233255),(1190,33249297426074484129325094),(1191,128655545508014),(1192,1098977826827509908),(1193,8560320698775009263749),(1194,69825297104947),(1195,1148557009711120574),(1196,463904850171043881),(1197,85768417222710),(1198,252231819259592726),(1199,3210048751589394792470),(1200,56631627538470),(1201,846764151657365651),(1202,846771848238760069),(1203,999903581552361495),(1204,9371909852130196578344),(1205,63475173286816934754680979),(1206,1134993975838171159),(1207,1071984268556165296),(1208,9933226007),(1209,986391683158745236),(1210,815248298034036766),(1211,3136216739298148761629),(1212,4612068855185597153309),(1213,9932300297),(1214,7822131103828367826967),(1215,139654687866976),(1216,130857454641328),(1217,1148555360443572383),(1218,468430992874053668),(1219,4058752127208035762198),(1220,139101979844796),(1221,1148547662855143593),(1222,66526896398377),(1223,688320656035441644330211852306),(1224,16712106215),(1225,69826371084375),(1226,1148546560659202196),(1227,9372062948129113825311),(1228,103915996954748),(1229,2576128491667288936085707345477676),(1230,17614096576441723279861470218716069894),(1231,9003038032051945513128),(1232,314470321470415540720478142508),(1233,468430992404308006),(1234,572025877991710751),(1235,1556655),(1236,15906357421),(1237,1148555360443285679),(1238,454917444138868777),(1239,463926292661051433),(1240,15705014431),(1241,31435871591491361701224486),(1242,8412525993378942713876),(1243,56630687973398),(1244,4949492321115697447288962570092712),(1245,1144013269854789673),(1246,423386199433338911),(1247,9076870067985174544455),(1248,9372081014208897974367),(1249,495453140528414807),(1251,76471494881629913486237764),(1252,1040457422433992870),(1253,3837386685925653004295),(1254,118208171507848),(1255,846779544954445972),(1256,16980418741),(1257,468429893161099300),(1258,1482925),(1259,495453140528324646),(1260,139105000005820),(1261,1031423832416747653),(1262,495453140528439383),(1263,572013783363608598),(1264,83020040822866),(1265,846767450192248965),(1266,1116978477884440661),(1267,1139540463466348708),(1268,139100838797477),(1269,1148553160883519665),(1270,128654673019039),(1271,1148555909729329329),(1272,139103925936302),(1273,123707138424884),(1274,14647138180723541983236),(1275,9076870068535266418886),(1276,1117009264210018333),(1277,136351521906729),(1278,136343267483689),(1279,69827377872958),(1280,1148553159809417388),(1281,122407650373614628820762655),(1282,77078097852481245260644511),(1283,16980025492),(1284,1053946779027325073),(1285,1135032458745126981),(1286,3624304668),(1287,1139544861848281266),(1288,1144039658134380649),(1289,1026907584580100126),(1290,125352446599222),(1291,1026937271394050132),(1292,1026919679208005684),(1293,1135032458745421929),(1294,17114202287),(1295,1098995421160833093),(1296,860283745827127432),(1297,20272877118753166036968185995280793650),(1299,1148557008100319422),(1300,1026940575633997924),(1301,12617908287),(1302,7822131125818600448055),(1303,69825498669118),(1304,2555846082366163931527589801771038),(1305,140200484135007),(1306,279253966913716243),(1307,81919321194564),(1308,1148557007630352543),(1309,373832857690759190),(1310,139104597016763),(1311,887303695062114436),(1312,3837386691973973729321),(1313,572017632325591071),(1314,2066283061725517496327),(1315,1144034165945630846),(1316,140200350449823),(1317,9408839397120100843670),(1318,16912310332),(1319,69827176046639),(1320,32947065759492297493610504),(1321,1148557009174192318),(1322,37480722203628425615786028),(1323,3984965149810598518789),(1324,262472305868950137102397882384),(1325,1639378441399271473),(1326,58830852235300),(1327,2066283061726054572070),(1328,391843957598109715),(1329,468430992672219143),(1330,1148556459484610662),(1331,486445941273698340),(1332,103915996545052),(1333,3837377684772437008389),(1334,9298163434072474353694),(1335,860218318844739622),(1336,1148545463832150192),(1337,486445941273698372),(1338,119687567288490562035482690),(1339,140204713017525),(1341,57181383270436),(1342,37480722140567033904218156),(1343,8523702366),(1345,9298185933381732106268),(1346,140203236507838),(1347,134702322122836),(1348,76473782561597640537817156),(1349,4612154448318535409700),(1350,572024229395554336),(1351,468427692862652424),(1352,19949194611137382822494212),(1353,4612154448318535540772),(1354,3837174991453258162181),(1355,468422195707240456),(1356,572025878662856735),(1357,105011884277854),(1358,11878711312),(1359,1783486482179801134),(1360,139649856028688),(1361,58830852235332),(1362,69826370846779),(1363,8412530541511543062556),(1364,269902968788186869195566759980),(1365,423386199232012307),(1366,2150187984959095415146879673450502),(1367,981902380337037398),(1368,1148553160614985900),(1369,468429891281420293),(1370,31435871591491361164263432),(1371,12752224401),(1372,31434691058417988664606756),(1373,9372080983420290474079),(1374,1148554809681100897),(1375,9408947485157740609695),(1376,122408425186410819356295234),(1377,119688342092277903713206338),(1378,8228216247351033626654),(1379,15704998065),(1380,604186074354943536044875022504),(1381,138544975355958),(1382,99516809453716),(1384,8080520668436440973452),(1385,69827377872990),(1386,468427692862636064),(1387,563007134804754509),(1388,1148517422057095208),(1389,3800281511003225767943),(1390,468430992672694351),(1391,1098995419684708530),(1392,1724175671985303253674397171638278),(1393,67102983763327300746215558),(1394,756692158707171368),(1395,17114833125),(1396,16980590821),(1397,140203437908145),(1398,55531042127892),(1399,468429892288561160),(1400,123706333118504),(1401,554003234286264358),(1402,1067410293070250052),(1403,9408979023553902756030),(1404,7010550965365929853073),(1405,436896998113927190),(1406,79327752216628341638977311250409670047868787263578130),(1407,436896998315253782),(1408,544991085618315332),(1409,1139514620848177180),(1410,69825297080375),(1411,9003056068993060610221),(1412,959370086871089300),(1413,136905574121703),(1414,1134999471584354344),(1415,53332622811168),(1416,1053945679045681300),(1417,572025878730129458),(1418,1062977069301235887),(1419,140202632265903),(1420,1148539962515513494),(1421,2576128490155799620174094440783916),(1422,140201625632927),(1423,15101313169),(1424,544991084745760809),(1425,1031427680908943508),(1426,6328084888341128936352068022707799424267341047888807217741830),(1427,1139548161054703789),(1428,16980476061),(1429,16979927197),(1430,140204712960173),(1431,1121499673456427156),(1432,549493036112338997),(1433,1441855),(1434,140204712976574),(1435,614087174455940180705928355868),(1436,1393962650317419330517230361919151664936402950),(1437,1053945678710276255),(1438,4612230984222426505236),(1439,10067443733),(1440,127554691580039),(1441,31133566349611409837785129),(1442,15089819494550180372486),(1443,16980287669),(1445,129757943038121),(1446,16980025513),(1447,118209647952019),(1448,127555094257828),(1449,12617851025),(1450,382851052867067933),(1451,140204712829085),(1452,139104933036264),(1453,139104933036263),(1454,463924093771833366),(1455,2150190453584401461496005454520324),(1456,810740302977540228),(1457,544996034964373574),(1458,3468379729814993813526),(1459,981901280825409620),(1460,954849442665644116),(1461,2150175605558518084890695901233196),(1462,47834460635158),(1463,9408911461862038323398),(1464,14295171158),(1465,16710811732),(1466,887308094182588581),(1467,252559716987521837668862312452),(1468,3468379733113595944982),(1469,8412679160296561352741),(1470,1134986279256858705),(1471,53332622434321),(1472,139104060465309),(1473,2150158272886700134584118252052486),(1474,3210102794784923336711),(1475,1765472083670319150),(1476,14290539747243178506192709895837499396),(1477,1144031963700273247),(1478,136905708437673),(1479,247607956756593339174915981316),(1480,56631157776469),(1481,572013784035156053),(1482,9335097462319832539309),(1483,130306356584580),(1484,9261373532570748764310),(1485,631423777755100336306609701014),(1486,140204444647656),(1487,1121530463204130870),(1488,572025879535558743),(1489,572017632325853246),(1490,136905774579814),(1491,1008926177124515936),(1492,262470492037476332790507159556),(1493,128654673035421),(1494,9076798001593970114583),(1495,33249297426071185527193622),(1496,4685936896273862271023),(1497,3726494533608876089364),(1498,1044931881915957381),(1499,1148557009174233278),(1500,130303739011220),(1501,589330189420618157237992784041),(1502,16616688734915021052845882554951286790),(1503,1139544858760831070),(1504,36573990994972750910038069),(1505,51682885648463),(1506,69824827506767),(1507,247617931981227830882779701269),(1508,3726512549656854413357),(1509,262468980880156758167001382918),(1510,119687567288493311217205314),(1511,1648378493358686257),(1512,3837174995301750185989),(1513,2150158272886700103058918511525892),(1514,549493036447842323),(1515,3837386689776091324457),(1516,7181320242),(1517,3837386693624247787561),(1518,123314344715806503187554370),(1519,15100870713),(1520,1319612968828518444),(1521,16980025365),(1522,9076870067985174806567),(1523,9076870068535266394151),(1524,463922444504588319),(1525,69827377856572),(1526,76774685463631068784238654),(1527,572025878663061566),(1528,9076870067985376362662),(1529,117661570228361),(1530,1182075624421452983596449978183886702633173020),(1532,743126927623495700),(1533,495453140528382039),(1534,3726512549656854413353),(1535,126457663250575),(1536,810742502202318997),(1537,851211119455780884),(1539,572024229798355023),(1540,3837377684775725506565),(1541,17613609726801645310645872814238875652),(1542,123315119627687931564097602),(1543,68726724976693),(1544,1010197459362776192571587182654),(1545,468429891953074246),(1548,1639378441399271485),(1550,9334502907992638660629),(1551,139100904931356)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e43cf8c190fa9 0x1d7c5a28721090e 0x112444380490732 0xb5403b82cd083a) (w 0xb721ccc0770912 0x6dc07c82bb016a 0x1c8434886ad0da6 0x12452d8a7d0e32)) (q (w 0x17042768215046a 0x302452b81cf0b92 0x5ac00f8027033a 0x1dc23d84870916) (w 0x221c1cc87b305aa 0x1dc244841d0892 0x183c2458b3682d7 0xb5427a80770396))) (q (q (w 0x1de03b848902d6 0x279a0b5c3870311 0x160447482eb17f2 0xd941c3899c8313) (w 0x113407b8b44836f 0x10741b281b7075a 0x72e25b84b1018a 0x113416ac0450add)) (q (w 0x12c41d68b4501ee 0x1eba16ec41d096e 0x20c0a3439986d2 0xe661668398878f) (w 0x11340238041039d 0x188431442d585aa 0x13a43a5840d15d2 0x6243fa4471963e)))) (q (q (q (w 0x15be21d83630ffe 0x1ffa314c31111d1 0x15be20e856f183a 0xb342b783990ffd) (w 0x15be01a8b608733 0x19c233cc05f03a1 0xa7c1b8870d0506 0x19f60bd843b0a56)) (q (w 0x1a4e25b88d50899 0x19f41b8828307c6 0x1d7c20e843b053e 0x3cc330437182f6) (w 0x126c40b8703089a 0x3cc05c467d8792 0xfa429380088d5b 0x4841d681a30b9a))) (q (q (w 0x19c41b780050dfe 0x4cc356800d0cda 0x2e145ec823905da 0xf2413f829d08da) (w 0x232c0ba841d0876 0x3cc2264121859a 0x12945e6866702d6 0x11b41e481210cfa)) (q (w 0x2e145ec82390876 0x486166841d04fe 0x234c29382450b35 0x17345e380090356) (w 0x107413f83ab08ea 0xb6c380416b8e56 0x249c29383bf0b9a 0x7f42e642db84fe))))) (q (q (q (q (w 0x6ac0e383bf0536 0xf7c1f483a505b6 0x1c3c13f84bf07c6 0x19b45a2816b03fb) (w 0x9fc5ec81cb018a 0x191c293416b883a 0x2f720e5c1ab11a6 0x2f640b584af096a)) (q (w 0x1d7c5a2841d04fe 0x3e40b4844c82d7 0x199c5a2841d03fa 0x191448f4169818a) (w 0x7f616082bf0356 0x5a40fe8447073d 0x5ac236849b078a 0x4845a287090196))) (q (q (w 0x9fc5c2823900ee 0x1d7c1cc82cd083a 0x5ae25187a482d3 0x1d7c0908b4502d2) (w 0x9fc5c28bd900ee 0x4861cc82cd083a 0x5ec53d846d0935 0x1d7c5a287090196)) (q (w 0x5ec4658b4502d6 0x9fc5ec8b850242 0x1dc3af841d0732 0x1a4c1d64121859a) (w 0xa0c33887f9133a 0x149a0b4c75f083a 0x3c40d384bf1342 0x23b433882c50e16)))) (q (q (q (w 0x5ae1d686f30d7a 0xefc29381c70749 0x7240e3824685b7 0x1b7c360832d074a) (w 0xfa425a84b705b6 0x11340b583df07d6 0xbbc3188bf50b9a 0x2f6414f829d02ea)) (q (w 0x124c244849702d2 0x1d7c166843b08da 0x97c2054169883a 0x1bf40d283a503a2) (w 0x1af4476838700c6 0x7263158a4c834b 0xf7c22680410749 0x694196c3e304bf))) (q (q (w 0x1d7c14082930392 0x72616682d502ea 0xbbc5fa825f0349 0x5d40e48bd9053a) (w 0x122424b816905aa 0xb3421d846d0926 0x21720b4c41d0ebe 0xbcc11a87f9064e)) (q (w 0x73c0e985c90502 0x5e4011829f0546 0x11b424981690002 0x1074166875f0876) (w 0x13bc46a81d482d3 0x107416a866705ba 0x124c3af80c5019a 0xb3414a87f9034b)))))) (q (q (q (q (q (w 0x16745f841c982d2 0x5a20eac60709e2 0x97e03b81210872 0x12dc07ec0fd0899) (w 0x341d6868d07c6 0x3343af841d168a 0x18c1d14293818a 0x124c14982dd870e)) (q (w 0x7245ec825f08da 0x1074090807702d2 0xb540d2837082d3 0x10740b4817b14ba) (w 0x5a609082cd00ee 0xf7c1f4867105b5 0x1734226816b01e6 0x5d4177863117ea))) (q (q (w 0x11b414e84890926 0x8e424b843b1196 0x107413f8b8517b2 0x6ac293416b859a) (w 0xf8c1ef839e834b 0x2f6421c84ef0393 0x2e140b580c50cce 0x8e43af841d04fe)) (q (w 0x5a40908077059a 0x24bc11b892682d7 0xbcc33686bf0346 0x232c14d80c505de) (w 0x2f645c2816b02f6 0x4840b4827f0472 0x4863af841d059a 0x2e608c80f10171)))) (q (q (q (w 0x18c3e480470899 0x1bbc35483870233 0x1fd20b4c001065a 0x4843ff87d113a2) (w 0x30c16e8bca82d7 0x2ea212fc439076a 0xa4e25884b702d2 0x2fc3ff8a070fa1)) (q (w 0xc9e2f0850885b7 0x2e2196c0c31795 0x69205cc293050e 0x196c3ef88270b26) (w 0x187c4c1833b0c0e 0xe6632285cc86e3 0xa1c22682bf1216 0x12d41d6867101e6))) (q (q (w 0x2e43bd83710fd2 0x1f840b4836b0cfa 0x11b424e875f0fb6 0xb2c20e843b0792) (w 0xed41b580b886e3 0x11b425c84b703ea 0xb2c20e843b0792 0x8b457482428173)) (q (w 0x17e430f863b0c6e 0x90c574884a8487 0x153c28442438c3e 0x21b427885810817) (w 0x90e2fc824310c6 0x28d2238c80508e1 0x694121447581e6 0x7d451883e307d2))))) (q (q (q (q (w 0xe6423a42438ebe 0x240ed8399850e 0x8c0e741db883a 0x126e53086710056) (w 0x76e24d81ab03b5 0x5a433ec6ef075a 0x1a4e25a875f083a 0x1a4c5ec827d141d)) (q (w 0x11b41b885f90486 0x107421d83c906c6 0xbc3af80b90596 0xd2412689988487) (w 0x3b44ba833b11ee 0x21fc51883e3089a 0x93642a879310e6 0x5a412684b50cf9))) (q (q (w 0x2e412188730fce 0x107421d846d0792 0x1f7a05cc2cb0ebe 0x90e3ee87e903aa) (w 0x1d6a1b8c01f074d 0x18ec24a867d8622 0x1fa42fa861f04be 0x1a4e3af87e10fba)) (q (w 0x1aa601789950691 0x12dc2588a070d25 0x1a4e05c80bf0972 0x97c24a8a690d51) (w 0x1a4c43987e71382 0x10fc0a484b70962 0x97e05c80bf0ebe 0x6a422680450f91)))) (q (q (q (w 0x12c6351866501f6 0x164c2e48a6f0cb5 0x1a4e0d581a50a4a 0x102a362ca070fd1) (w 0x1f7c45785f509e2 0xbc445440b8fba 0x836017820c8d9b 0x24fa36cc02f116d)) (q (w 0xbc4a146fd805e 0xc0e01783028dff 0xbfa381c02f129d 0xbc4d842ff805e) (w 0x1d2e01788c48e17 0x27b23b7c02f11f9 0xbc4f847af805e 0xc1601783048f67))) (q (q (w 0x4a40bc02f1409 0xbc47d4013805e 0x9ce017827290bb 0x6200bc02f002d) (w 0xbc4f54019805e 0x229e0178ab09117 0x2bda45bc02f1329 0xbc56348c3805e)) (q (w 0x1e5e0178796918b 0x2baa18ac02f0629 0xbc50448fb805e 0x247e0178b1091fb) (w 0x236245ac02f1169 0xbc23948d9805e 0x24fe0178b3a88e7 0x2eea4a1c02f1755))))))) (q (q (q (q (q (q (w 0xbc4a5494f805e 0xbe01782969297 0xd8c05f8a070815 0x1b1430f832a852f) (w 0x18ac0b580b9017e 0xcae0e180770242 0x17321b8c3c506e1 0xdc4548440b850a)) (q (w 0x1d7c16e832d076a 0x5ac5f180b886e3 0x70c03b81210c56 0xffc10e847092eb) (w 0x12744ba87db09d2 0xa5c0e180770242 0x18ac090816b0172 0x1f8214bc1c300ee))) (q (q (w 0x2a54548832d140e 0xa5c0d58a611396 0x2e405f832b096a 0xb2c3af812100ee) (w 0xa5e0e1862b02d6 0x1f7a195c2850c31 0x11c63bd87e90dae 0x166c2e482450579)) (q (w 0x14960d581a50a4a 0x166e315878f0fc5 0x18665308a95019d 0x166e0d5859b08e1) (w 0x7d435c867f0c32 0x1d7c090848b090e 0x18ac0b582cb093a 0x127c25284a3094e)))) (q (q (q (w 0x1b5e0e18077052e 0x5a43d2859b0935 0x10ec245848703ea 0x1d7c090841d0dae) (w 0x18ac0b582cb093a 0x127c25284a3094e 0x7d60e18077052e 0x1f9c14bc79710fd)) (q (w 0x166e26f81708937 0x1b5e3af80af11a9 0x1ae435383e30231 0x33c3fc867f0d06) (w 0x4663af80070002 0xf8c4858b131461 0x1b5c548844d0162 0xf8c07e40b18ebe))) (q (q (w 0x1abc35986bd0cde 0xc00f802708a6 0x1fe408c875f0162 0x1e5c40040b18112) (w 0x19be58f873e81fb 0x7bc03480fd0fb6 0x9c22940fd8112 0x1a9435880fd003e)) (q (w 0x12e425b87f909de 0x11b424981190162 0x10740b58089092e 0x1dc24e875f0242) (w 0x1132044c59b0386 0x3f607d80b1870e 0x196c1a485ab1331 0x40439341198676))))) (q (q (q (q (w 0xd34127870283df 0xd22127c65b0d52 0xc6412787750612 0x46443f445388ea) (w 0x124c3f3886b0f26 0x11b424e875f1462 0x2f445e7864a8233 0xe642e68a91056a)) (q (w 0x1bbc16281a90e52 0x124c27786850c32 0x10744218615092e 0x11b4165875f0242) (w 0xdc215ac1c300ee 0x1d7c09083b50186 0x30e0e1807708da 0x89c0428273127d))) (q (q (w 0x51c1548125006a 0x1dcc3f38a690dee 0x1e4c06183c1092a 0x48403b8119056a) (w 0x166c05f81f50386 0xe7a061c0890872 0x30c1f183df0872 0x114a061c1c300ee)) (q (w 0x185c2054119817e 0x2f4413083a6844f 0x4641214261803e 0x89c35f8261019e) (w 0x1bec30c81a10346 0x280c35c8681058a 0x97c24b849309de 0x48406184b9096e)))) (q (q (q (w 0x11b42cd849d0ebe 0x107404482cb0872 0x1db2044c1c300ee 0x9f42fe84970c82) (w 0x2f6442d88730187 0x48420e80890fc2 0x126a044c1f50386 0x48403b84a50912)) (q (w 0x4664c681f50386 0x2004121c8b7049d 0xc24385424f8fa2 0x97e3e8877d0eba) (w 0x48424b824f0972 0x2fc0e18077093a 0x6941f48524849f 0x210c2588723070a))) (q (q (w 0x1d7c54a80770ce2 0x29844e581c30242 0x46412780890356 0x3e44db4119883a) (w 0x30c42d424f883a 0x107408c87e117b2 0x45a061c1c30242 0x1a843e4805f13c2)) (q (w 0x298454a89cb0cc2 0x30c0b582cb0356 0x48420e80bf0112 0x2832044c1c30ebe) (w 0x30e0e18121092e 0x46608b805f0749 0x46406f87970ee9 0xf8c1ef844d01da)))))) (q (q (q (q (q (w 0x1dc236875f1462 0x70c20e84890926 0x22d43c64119892e 0x127408c88770eda) (w 0x46624b81c300ee 0xa1c356814f08e9 0x9863af81b6829f 0x1db4121c0df0485)) (q (w 0x11340a7826110ee 0x10ec24e811901f2 0x125c0e1807708da 0x22420e80c30596) (w 0x98600987368233 0x104c04681270246 0x3b439f88f702b2 0x2a5c19d844d00d2))) (q (q (w 0x28c43bd83db07c6 0x1dc24e875f083a 0x4843f487e10fb6 0x53c14942b58386) (w 0x1d6c274836b056a 0x124c08c87db0fc2 0xb2c21d846d092e 0x48420e84890186)) (q (w 0x70c03b849d0ebe 0x29a41a441198112 0x129c3c9833b0916 0x5ac3f3887f0172) (w 0x70c09080770232 0x76a08cc08903ea 0x107442186ef02d2 0x12d4257875f0242)))) (q (q (q (w 0xb2c24981c300ee 0x5a62fe8640829f 0x216c3b6827d0fc2 0x10ec12f814f17b2) (w 0x224090841d092e 0x70c03b81190972 0x53c05c816a829f 0x1dc0448119094a)) (q (w 0x2dba044c1c30242 0x21d43ed40b98b3a 0x53e31684f68233 0x29720b5c3690111) (w 0x37c18482a902e6 0x76c24b876c83b7 0xc6c51841db8fc2 0x2a2a0facb1b11da))) (q (q (w 0xf8c1b481f502ee 0x298423a844d0346 0xb2c3af841d01e6 0x122404480c30926) (w 0x97e0e1807708da 0x1dc0fa880d0239 0x124c16581c30ebe 0x27208ec0890186)) (q (w 0x1b0c34f809d82ce 0x27413142938d7e 0x1a5434886c70d32 0xaec14982df016a) (w 0xf7c1f584b7089a 0x2a540d1811d07c6 0x2a4400f8025033a 0x15ec31985c909da))))) (q (q (q (q (w 0x140c28082d50c5a 0x1224165875f0242 0x97c0e1807708da 0x30c20e816b0876) (w 0x159433f40258112 0x9c39d80cf089a 0x97c0b5843b004a 0x48403b841d08da)) (q (w 0x30c24981c30ebe 0x70c09081db092e 0x11c43f340258112 0xcac197865e813b) (w 0xb2c27687a10356 0x5dc191899a8187 0x6a416a82850586 0x10ea08ec0fb170a))) (q (q (w 0x10743e8886705b6 0x48404484f5004a 0x1ecc1a4416b8386 0x30c553809c82ef) (w 0x129424587a50dbe 0x48420e84a70946 0x9427a849d0ebe 0x2240b581c300ee)) (q (w 0x30e196843a813b 0x12dc2268a0b070e 0x12542ba824d01f2 0x13d43af841d154e) (w 0x2240b5807708da 0x6760e18025013a 0xffc4a3821d0cdd 0x1dc24e819d09d2)))) (q (q (q (w 0x274237808909ea 0x6760e18121004a 0x219c21d811d0659 0x10744388773092a) (w 0xb2c01284f50ebe 0x67425a808902d6 0x13d42ba81c300ee 0x29ea08ec1c30112)) (q (w 0xcb453083b5038e 0xb741d389b506e2 0x1f6c27483ff128e 0x12743af8121023a) (w 0xb2c236802509ea 0x12d404e808902d6 0x1de0e18077033a 0x1cca04ec0190e4d))) (q (q (w 0x4760098019002e 0x2240b5c4f50ae9 0x21cc0e181210fc2 0xd22012c02500ee) (w 0xc2446f40778e06 0x9fc1648b848113 0x1eba0cecb450243 0x1b320edc27913aa)) (q (w 0x9361a6834f060e 0x1c0c12fc6cd0691 0x936126826504de 0xd341a7830d0d99) (w 0x1d9c149c27904c7 0x6400b8260856b 0xd3c13786cc84c3 0x161428542db8692)))))))) (q (q (q (q (q (q (q (w 0x143216ec55d031a 0xcae2ae818d0b0a 0xcbe0c88b510e05 0x7b21b8c3370699) (w 0xd121ccc37900e6 0x23621f5c6d911b2 0x1dec47a82db0602 0x4c00c87128817)) (q (w 0x1b3446c834c8827 0xb6e16d830f0602 0xd240a182e511b1 0x32c3ba8311114a) (w 0x2c5a229c0bf0d8a 0x10740ce433f867e 0x6ce53181b2833b 0x272237c6c1077d))) (q (q (w 0x6d204ec013002e 0x9f42e644718a3a 0x9415a87c08937 0x941218758856b) (w 0x90e1268497093a 0x90c126802515b1 0x9414987b48487 0x12c612184970eb6)) (q (w 0x1ed425882db0fcd 0x7d2121c243004a 0x228440d832105e6 0x7d61d682c9033a) (w 0x12c606980dd0e69 0xad624484970569 0x199c23a811f0d59 0x67414f843b0056)))) (q (q (q (w 0x1074164812104fe 0xb6c3db411f8d2e 0xad427bc0250ffe 0x1e9424386f3023e) (w 0x129c245875f0946 0x1dca292c24308da 0x2d1421d456585b6 0x28c425f83c90e1e)) (q (w 0x47c38244bf88da 0x11b425f83b90e12 0x215208fc41d0242 0xad429287c105b6) (w 0x1a840c342b5804a 0x1edc149875c8773 0x12fa30cc0250a4b 0x7241d3839f008a))) (q (q (w 0x2c607b80b08393 0x12fe30c849709ed 0x232c33082f30771 0x10e41b4836b15c2) (w 0x28c41ef82c90392 0x3cc249846d0ebe 0x72651883e3089a 0x48426f846d004a)) (q (w 0x12fc3af8493083a 0x7d21dcc2b50486 0x124c3af846d096e 0xad426f83b903eb) (w 0x17321dcc243097e 0x1c04357847188e2 0x334062819d0cca 0xc8418d83c90876))))) (q (q (q (q (w 0x22841da82c1089a 0xee408f84b701f2 0xad426f846d004a 0x9fc20e81210592) (w 0xad612184bf0ebe 0x1a842e684f9030d 0x1ab433886610e02 0xac176813305e2)) (q (w 0x125c465829d0876 0x9fc3af82b50196 0x90c25f82c90242 0x4ce2368025083a) (w 0xbfc47e42439002 0x1bdc184891e856b 0x7d40e443b981be 0x10741dc87e90242))) (q (q (w 0x1224249802508da 0x209412184970eea 0x2d343e741c98266 0x4cc0e4887f004a) (w 0x114c601834883eb 0xee613f88a10632 0xa7425bc2eb0e15 0xee43ca811f0196)) (q (w 0x7d43f482c904fe 0x72443f82430b36 0x9409987cf104a 0x4ce01287b6823f) (w 0x19c427c820b0b99 0x10ec14f829d124a 0x4cc12687d08393 0xcec58c80768267)))) (q (q (q (w 0x3b407c87790996 0x943e087b5110e 0x7d6091847280ef 0x166c099824d00ed) (w 0x125c3ad420b823e 0x82c16d82930fce 0x166c08f813300ee 0x1bc091873680ef)) (q (w 0x4ce08b847300e6 0x10741bf81b70185 0x13e45fa40c38906 0x112431884810b9a) (w 0x232c14e84970876 0x1dc06586188417 0x83411081468487 0x56417f81250696))) (q (q (w 0x1d64265833b1632 0xdfc27742218ef2 0x90c09086670892 0x3143af811f083a) (w 0x1592121c077019a 0x3b407c82210526 0x32c1218525110e 0x1dc08f8025017e)) (q (w 0x125c30c417182e2 0xb2413f820a8443 0x166c08f841d0442 0x82e0b8875f00ee) (w 0xac10b81c9171d 0x3cc465829d0876 0xb2413f8121110e 0x10740b8820b09ee)))))) (q (q (q (q (q (w 0x1d7c03b811f004a 0x5c600b841280ef 0x1e520e4c48b0ee9 0x221c40080f903b6) (w 0x943e7811f0fd2 0x183c234420b80ee 0x33433384ee8443 0x3cc09088250487)) (q (w 0x1074400844906fe 0x1dc08f820b110e 0x10ec24081b68773 0x200407984490772) (w 0x47c4438825083a 0xda45c743b980ee 0xa7421d802b042e 0x9fc09080f31196))) (q (q (w 0x21fc22988010592 0x107410588870772 0x209401287cf023e 0x8f40da407780ee) (w 0x126a08fca6108ea 0x21c42f681691216 0x47c33880c90eb2 0x12bc05f844d136e)) (q (w 0x124c20e87b701fa 0x1dc42186b50c2a 0x82e01282b30f72 0x19c402f836b0745) (w 0x3b422380af022e 0x2fc3dc88430416 0x9403b87b701fa 0x17b4485420b883a)))) (q (q (q (w 0xcb424085cd0eb2 0x112402487b7056e 0x82c249864d110e 0x2fc50387cd0c2a) (w 0x9420e8bc50f72 0x26dc08f420b80ee 0x1edc07e867101e6 0x12bc37783ad0d66)) (q (w 0x281a196c2b30f72 0x12043ac87cd01be 0x1edc07981b70186 0xcb444384490092) (w 0x82c21d83c906d6 0x10743dc87b5178a 0xfaa105c077004a 0x11c2196c143024a))) (q (q (w 0xafc16086450646 0x173428c80088773 0xef437082d7029e 0x6da004c6150c92) (w 0x1b74122832901e2 0x19241f283530dde 0x6da0a7c41d0892 0x1bbc004814f01e6)) (q (w 0x1124324835307ca 0x221c24984810876 0x1dc20e86151106 0x125c04487548013) (w 0x53e03b84b903b6 0x10fc5a681db1381 0x53e0a780770c86 0x3cc1438a230899))))) (q (q (q (q (w 0xb5e1b583690ce2 0x45a0a7c14f0415 0x7d2194c06f020a 0x259419641f58202) (w 0x40439b84970eb6 0x4cc3ad43eb8652 0x199c1b5843b0192 0x45c0398737015a)) (q (w 0x10743e880fd07d6 0x1eba056c3290ebe 0x1d6c17f830d04ca 0x124c37980ad092e) (w 0x12d4257849d0ebe 0x1dc10584b90ef6 0x9bc36c40ad829e 0x1eba064c349069e))) (q (q (w 0x324187830111b2 0xfc16b87d08193 0x10ec06e80d30e6e 0x125c42184930eb6) (w 0x1f9c30a80ad017e 0x12bc0a7877b0192 0x82c03b841d0972 0x7741a240ad8ebe)) (q (w 0xe1448c40dd8552 0x2b4c1f282450902 0x107444184930892 0x2b4099c75f00ee) (w 0x45c36c80dc829f 0xaa40c580ed12da 0x25b206ecb4d110e 0x374185888703b6)))) (q (q (q (w 0x37610580ad029e 0x120c0db80f30ffd 0x10ec224875f0ee6 0x7765a6841d110e) (w 0x6e60dc806f03c5 0x2fc06f800903b9 0x26056820b01ba 0x3243bd80f90fa1)) (q (w 0x2b4443814f0fce 0x6d2004c0090416 0x7c1d140ad8482 0x2f4a06ec36b0876) (w 0x1204511414f86d6 0x7761aa841d0c2a 0x1ffa0b7c3bf02dd 0x86414d420b8192))) (q (q (w 0xfae20684e885af 0xd4c0db828303b9 0x9e437e41dd86d2 0x1d7425c877d0827) (w 0x1df41058077092e 0x943db80770972 0x10ec06282428417 0x124c24081dc8487)) (q (w 0x82c09941dd8486 0xf645dc80848267 0x1d460f8b29028e 0x32c3ae811700e6) (w 0x221c076843b017e 0x1ffc1058009083a 0x17d419342438266 0xc9e574855d0b02))))))) (q (q (q (q (q (q (w 0x3c407b80c3183d 0x3243be8449177e 0x82c03b841d110e 0x90c4a485f506a6) (w 0x1bca099c1330ffe 0x2f140ee420b8d62 0x4cc3db41dd883a 0x2f045e44133804a)) (q (w 0x1adc38685cd077e 0x1ad411e8645063a 0xee416082bf0d5e 0xb2420e8447070a) (w 0x90e25a875f04fe 0xeb41dcc3c5073d 0x3740798671029e 0x4840128243089a))) (q (q (w 0x24099875f083a 0x37603b84b5095e 0x30444c983230b31 0x90e395875f076a) (w 0x2b649380ad0c9d 0x27c096c2130259 0xc8c18e808b0d76 0xf341d3806b015a)) (q (w 0x1abc0b38243078a 0x199433d869d0cea 0x3340ce86670cc2 0x205413f80250876) (w 0x1dc0ee8385178a 0x107409088bd0186 0x24164888701e6 0x5ba035c1330ebe)))) (q (q (q (w 0xdac1b4814f0ce2 0x2f141c2806b0117 0x1074090827f00ee 0x221c07988bd0ebe) (w 0x137c06e81330012 0x183c21f843508d2 0x1ae462834a8013 0x1f1c12a81db0f19)) (q (w 0x1f843fc80250012 0x9343e340778012 0x1dc43b87e1004a 0x8fc2e640258012) (w 0x942b5841d0ada 0x17c45ce40098012 0x122c00d40258abe 0x27e23387da80ef))) (q (q (w 0x2c2a056cbf303d5 0x63445640c38ab2 0x404082881e81bb 0xc24467832c8267) (w 0x26940ed879082cf 0x14ba0b7c0090ffa 0x175415641db8b42 0x35e14680d70246)) (q (w 0x240b7879710f9 0x77626483ea82df 0x21ea11fc5a70b75 0x5be004816f169a) (w 0x90e2c0855d0a15 0x1c7415888ad0419 0x7a40f68249060a 0xed606f8acc849b))))) (q (q (q (q (w 0x5ba1e2c6d90691 0x12243f943cd88ce 0x22021ecc3cd0ffe 0x21340fa83eb893a) (w 0x75c2ee85e703b6 0x35c08b86730606 0xca439a81010246 0x63c06f841d0f0e)) (q (w 0x1cd4080811703c2 0x37c24487870652 0xf341da818f134a 0x18045c640d787b2) (w 0x12242f9885703af 0x35e1e6816f01ae 0x12240f0c4970ecd 0x1c9a06bc3cd01ae))) (q (q (w 0x7ac1ecc07300de 0xa2c146894b11b2 0x261443585590c82 0x17cc1da81730316) (w 0x111e2458772876b 0xf3406b8855076a 0xc0c15443b582de 0x122c42a430381be)) (q (w 0xc0c3b98467079b 0xf640f681e90492 0x21842af81910f3a 0x35e0b783b501ae) (w 0xc2c44b41e9940e 0x7a405f88788493 0x119c245884a83d3 0x24e412480df0ed2)))) (q (q (q (w 0x7a606b816f03d2 0x1632124c1910499 0x924039806f06c2 0x7a42af81910f3a) (w 0x35c0b785f3086a 0x142c01d8b9681af 0x27c3f2403b8a1e 0x27e06b84890012)) (q (w 0x5be3d78225069d 0x27e06b809f0fcd 0x2406b84670fc9 0x2e4406187de83d3) (w 0x1f9404f85ef094a 0x35c0f487db0012 0x7a40eb87e883d3 0x243f2809f0bde))) (q (q (w 0x904325409f81ae 0x7a6093880881af 0xd82126cabf102d 0x924121807300de) (w 0x90e0c8879d0aba 0x92659182b10075 0x188c106894b03b5 0x163c36c43b58bc2)) (q (w 0x1402229c6390692 0xa562e6843b052a 0x14c20f7c10503dd 0xe1c5d444718b26) (w 0x173c2ed850e88e7 0x414080872c8937 0x124c24088ec8203 0x12fe1758a2a820b)))))) (q (q (q (q (q (w 0xb04264c23d0db5 0xcf619e894489ef 0x1ff227cc41313c9 0x1e4425c8519937a) (w 0x2443e84f90a4b 0x13e414989e489f3 0x13e6004887b0012 0x18422b2c1270281)) (q (w 0x21322c6c55f0be2 0x96437f458f88ce 0xd341a7830d05fe 0x158427a827903c2) (w 0x166e24484f908ce 0x212a2d3c6b11799 0x22a43c345d588ce 0x21341c281e10dfa))) (q (q (w 0x30c13c84670fe6 0x13e424485d50be2 0x250c223459b8b36 0x30c2e983330b42) (w 0x158413c8b9110d6 0x13e42338855094a 0x2d543b944478b36 0x107401282931416)) (q (w 0x27c2cd844710fe 0xdf4238402589f2 0x11c65f08186888f 0x1e420f4c1e902b1) (w 0x13e606482db132e 0x11322cdc3ff073d 0xbac0a3438d871a 0x32428c87908bcf)))) (q (q (q (w 0x96004802509f2 0x1b3a28cc9bd0f21 0x119c3f945ed842e 0xa543098a888c33) (w 0xa5620e84ed06d2 0x2e4c3fb462d8bde 0x197e2f780c30c8b 0x1fdc3fa8295013d)) (q (w 0x30c32f8b9f0abe 0x1da22afc6190bde 0x22a43ca465f9656 0x16362c686010192) (w 0x18b406488510f11 0x27c1c28b930b1a 0x2bec3c5458d8abe 0x10742c680c90cba))) (q (q (w 0x1e1a2c6c5ef0186 0x16340648467049e 0x17bc061858f0abe 0x9fc5d9424f8b1a) (w 0x5e41b7455f858e 0x45c12e867886df 0xe3607d838c8b1b 0x1122332c4670f81)) (q (w 0x2e4c33282c70396 0x72e127841d070a 0x17bc23389911099 0x11ec0db84488ccb) (w 0x107425280f30876 0x1e920dbc4a5110e 0x2d14252841d1786 0x6dc443875f01f6))))) (q (q (q (q (w 0x72c3af8665094a 0x72e2bb879e836f 0x1fda02ac0550729 0x15543fb46659616) (w 0x19960db85ef0cca 0x2162337c4090439 0x1992339c5550ab6 0x6de0db86191726)) (q (w 0x1996276817b09fd 0x222a33acb2d0d99 0x1d8443145b18b62 0x155443682950cf3) (w 0x234214ac5ef0c22 0x195a0e5c3690396 0x1dac3d986cd0b56 0x19ee30f830f0622))) (q (q (w 0x19ca342c3f70f89 0x19ec2f786850396 0x22920e5c5ef0c22 0x97a2dac7690b6a) (w 0x23442da825f965a 0x26aa2dac5ef0c22 0x19ee18787b30d9a 0x187c0e5862d0b6a)) (q (w 0x72e12780cb052a 0x113436c80f90f29 0x229431c82230692 0x1dd440083850622) (w 0x72c2ec8601174a 0x72e2f7841d0196 0x19e2111c5ef1175 0x1f3c2aa886d17b6)))) (q (q (q (w 0x230a14ac5ef0c22 0x88c18785ef0d9a 0xa5612782950b6b 0x3e43ca8c0308a5) (w 0x2f6c13f8863089a 0x1f3c40089bb070a 0xa542ec8601174a 0x93c2f7841d0396)) (q (w 0x271a0dbc1b70522 0x19cc3ef81cb86d2 0x248c3ed42958aaa 0x15d4229c385083a) (w 0x119c2f78611052a 0x2cbc282868e852b 0xa52282c5ef0552 0x141443142958ec2))) (q (q (w 0x184414a87e90396 0x15543ef42958bde 0xc2c282c7e908a6 0x17bc3088467052a) (w 0x17642f7863a852b 0x114a339c2950c5b 0x26e4334445388ce 0x156e2ad84f5115e)) (q (w 0xc2c3f484530fbd 0xa5614a86030ce6 0x1c1c1a486f90db1 0x1d842ba850488a7) (w 0x141623385ef0c22 0x156c4da462d8c5a 0x176c316830f0616 0x18ac14a80bf0a0a))))))))) (q (q (q (q (q (q (q (q (w 0x6de0db824f0bde 0x187c300867b0445 0xd4c0a741b7836e 0xa8c0fb852a829f) (w 0xd2418c865083ef 0x15b4065876d0622 0x2bb442d42238ad2 0x129420e82230ec2)) (q (w 0xda451b4223836e 0x10743b0885b0396 0x6dc11187e10616 0x238c245876c8397) (w 0x72c43b81b70bde 0x119c42741cb836e 0x2a8a0e5c1b70396 0x1f82111c85b06d2))) (q (q (w 0x15ac3fc8b3111e6 0x72c2ec841d0ada 0x162436641b7836e 0x6dc29c8b588397) (w 0x32432e8886849f 0x2e94252854b0f8a 0x162436c42958c06 0xa52282c639068e)) (q (w 0xa5612781b70a7a 0x6dc14a853d0b1d 0x216214ac24f0c06 0x1f0a2adc60307de) (w 0x122c32f458f87de 0x156c2a2858f07de 0x6de14a824f036e 0xa540db83ef0ba9)))) (q (q (q (w 0x93e112819a836f 0xa5659a81cb11a1 0x26222adc0910419 0xf45ba8379061e) (w 0x16042a785090a16 0x1dc201ec4f10bea 0xb9446245d58916 0xc4445283490286)) (q (w 0x2bb405f80cb0ee2 0x107427a85750fca 0xb960db8009004a 0x217c21a82910079) (w 0x2172316c009004a 0xc2c38383490496 0x17d431687e50c73 0x2443482e510be))) (q (q (w 0x72c2dc42e5836e 0x72e47d859d166a 0x1f2c01e854b10bd 0x32427c85188c5b) (w 0x10d414887fd0c5a 0x6dc43482e5036e 0x6644c4837889f3 0x160428585090a33)) (q (w 0x14e42a5885f09e2 0x194646f87ca8c5b 0x1f9418584350c5a 0x6dc43484f911de) (w 0x164c2dc44f985ca 0x1f042a4884a8c5b 0x197e16682b28cbb 0x14ba334c5ab14a5))))) (q (q (q (q (w 0xc2c28c45ab8b56 0x160401e850b0a12 0x1eac3e185f509e2 0x151c46f803d8a72) (w 0x2b228cc4350a9a 0x16842de894f07e2 0xc3c4a582790f66 0x19ce21f80ad8602)) (q (w 0x16042dc82590699 0x19cc42c82790f66 0x15342a3803d0a32 0x13e41728539086a) (w 0xb963858524807b 0x1b643c888a10ff9 0x19d442f44f98632 0xb9443e89af0692))) (q (q (w 0xb960db803d0ca2 0x14660e184f50f31 0x217c37a88c50e0d 0x90c42f45198a32) (w 0x14643e5809f0a7a 0xf417288ef0fca 0x13e44d34243836e 0x70c245885317be)) (q (w 0x13e603481d085cb 0x2432172c2e50fc9 0x14f41a6885f04b2 0x1f2c01288d90a72) (w 0xc2c3d9877105ca 0x90c18783010622 0x22012c1b7007a 0xf401281b78a82)))) (q (q (q (w 0xc3c3668668804b 0x1b64035403d8f66 0xb9659887e08487 0x14662dc85a10f65) (w 0x922334c6f51189 0x252c2d542498322 0x291a2d5c607041a 0x832339c59d0b3e)) (q (w 0x20c40446798b12 0x20e0a18147024e 0x111a33dc53f14cd 0x153c28346858342) (w 0x4fe117813e8a0f 0x1b5a117c40309cd 0x5d414d44038092 0x24412d84568d1f))) (q (q (w 0xdc51f4095812a 0x115e0708b6884b7 0x1e9a348c4cd1495 0xd5c20f46958a7e) (w 0x1a8610a8a7c883f 0x235220cc5430831 0xb1c48446a58ebe 0xd661ac890a8d4f)) (q (w 0x252124c5fd0491 0x6bc4d9409584a6 0x1ab619d883284a7 0x199208fc007023d) (w 0xe1c0a9453f8a7e 0xdbe163836e82a7 0x2772045c3530115 0x15ac1ac453d8a7a)))))) (q (q (q (q (q (w 0x34e06981f486b3 0x2d6a0a9c35502a5 0x188c33c41f58c06 0x15fa332c63b0c7a) (w 0x49c0ac46798e42 0x1b1e12881d48d8b 0x1b762a685470f85 0x1b7e3e7854310d9)) (q (w 0x248c0ec86850c9d 0x8945644685894a 0x16aa370c4f10a0e 0x11222d5c8d9126a) (w 0x28f410645178a2e 0x216237dc5f9060a 0x253a380c5470a82 0x81c2d0826717e6))) (q (q (w 0x7de0bd81f6840f 0x67a133c5490a55 0x14ae0f28bb50452 0x254a382c24b0419) (w 0x1afa386c4f10326 0x23e2387c2ed05e2 0x1c760c1892506da 0x258a394c2810539)) (q (w 0x2234342473781b2 0x12c2274685894a 0xd6a025c0fb0582 0xddc1ba80170032) (w 0xe941b3847286eb 0xd5c2244473874e 0xf9454f435586aa 0xd5e22788cd13ea)))) (q (q (q (w 0x233422582451119 0x5d4002435786ae 0x1cee3af827f02f6 0x11223c6c4230895) (w 0x12bc21183570806 0x19fc06844038ebe 0x27d23c7c75f0cc2 0x2aaa07bc66701ee)) (q (w 0x11fc53a4799884a 0x112a3d3cb0f09ce 0x1b5e3c786d7084a 0x249a09ac13517f9) (w 0x1e9a3f1c3230346 0xd5c07d8667026a 0x304063827f094a 0x29604680a4826b))) (q (q (w 0x1e640fe823d0d81 0x10940798a6108ea 0x85c13f87a306de 0x29120fec8cb1036) (w 0x9fc0fe835781f6 0x5ec2948bfc83fb 0x2ba431b884b0aee 0x1f5405f8a1e8a53)) (q (w 0x2ea2406c5f703ee 0xd9c2018bc505aa 0xa8c2e582830052 0x1d7c0bd8bfd0faa) (w 0x162412144038a9a 0x90e31d863d0c46 0x205e06080c70cd9 0x17dc419c2eb0485))))) (q (q (q (q (w 0x214640a87871087 0x5cc42585810a0d 0x1f04428829b17fa 0x9fc40a87870192) (w 0x214642985f70fe6 0x215c42882c90fe5 0x1f6a428c46310a6 0x2146232885108c6)) (q (w 0x1c3a42ec12716cd 0x20543f74817902e 0x219e01280c90f06 0x774150885d0285) (w 0x20c405f88170ec6 0x17d428341dd85d6 0x5cc458882d10bb 0x18ac46587a310eb))) (q (q (w 0x2ff443a829a90f3 0xd5c3c1887903ba 0x1fbc13f87e3102a 0x18ac433865f0f7a) (w 0x20d441c882b0ebe 0x119c01288510fae 0x77601288511056 0x1eca428c27f17f9)) (q (w 0x219e1a6834f04a2 0x1dda43ac0c71249 0x6ac5b24879807a 0xf601e8294910f) (w 0x228214ac32105b1 0xb663fe8325058e 0x153c37048978f96 0x11fc23946e18b02)))) (q (q (q (w 0x19bc1d2836d06fe 0x11ce2a580690812 0x221a454c5f70485 0x1604295488781f2) (w 0x14ae2ab894b0b72 0xd32456cbe90ff9 0xc0436688af918a 0x22d62fb88bb061e)) (q (w 0x200445bc0f9089d 0x1e5421f8b8b070a 0x22b625288ac9187 0x1e42466c4051825) (w 0x14ac44b48ad915a 0xc043d988c50b42 0x14ae4348291061e 0x14ac32882d90f21))) (q (q (w 0xb6643e88ad0f22 0xbde20d85c705ed 0xc04295c6d9115d 0x17dc12182d9061e) (w 0x2fa43e8424385b2 0xc2c3bd87df094e 0x17dc45d85f7007a 0x1946165888685b3)) (q (w 0x194632880eb0f9d 0xc642398aa10695 0xb2c44e8799057e 0x1dd4185882510ee) (w 0x3aa239c7e90f52 0x168410647a989be 0x19a437a85b9172a 0x218c2c084f10a9e))))))) (q (q (q (q (q (q (w 0x21b43d487cf08e6 0xc2c26f80f90ca2 0xb2c5bc44738fd2 0x834268833e8ca3) (w 0xc2c187830104c2 0x228c45d833b163a 0x62c155433f8bee 0x1bd647488628317)) (q (w 0x141436c85e50315 0x62e185827907da 0x62c185816b0de9 0x5ae2fb833f0fd2) (w 0x62e10082030681 0xbe18786cd005d 0x1dfa1a0c2c70565 0x18841ba43ed8bee))) (q (q (w 0x14a2193cae9064e 0x14162fb880d0bc6 0x15dc21e83630f3d 0xbac31d863d0bc6) (w 0x17dc0fb80bf0a0a 0x232c1ab88168a0b 0x1fca294c27f0fc6 0x1e1a31dc4b917d2)) (q (w 0x2314187863b0f5e 0x17dc370884d0602 0x2fc0c4463b91d2 0x10f20c4c5f7087a) (w 0x8fa3bfc5111802 0x8fe18087b3118a 0x2b7a180c4c105cd 0x17dc18589d90bca)))) (q (q (q (w 0x12e41928b788f53 0xdb4280480d81f2 0x1fca412c54b02fa 0x1f6c0648787102a) (w 0x1992443c2db10ae 0x221c42946658f66 0xcec58e488781d6 0x9e458a87b2912f)) (q (w 0x22b651989869147 0x1e0a457c5dd0879 0x19dc52a48bb9142 0x1a545fe875706ce) (w 0x1a56276854702f6 0x1eca1a1c1ab0685 0xcfc16c48cf84d6 0x220415d888c85b3))) (q (q (w 0x25a419fc9a31126 0xd0a468c43f0f9e 0x1f021a1c17b14ba 0x197c29d834311a2) (w 0x1f3c40a87788687 0x3e417b844a8a77 0x295a17bc0bf0bee 0x1d543c78b290aee)) (q (w 0x297417b8795026a 0x14ec2a4817b0f46 0x10fc5c587990096 0x1d7c13f865f004a) (w 0xbde4218bfc826b 0x9c33381370f4d 0x1e643af881b0536 0x20cc29dc27f0096))))) (q (q (q (q (w 0x1f1c32f85f70eb2 0x22a618888a89087 0x210e21f89691086 0x1fee3c787fb17a1) (w 0x197c09a82f71085 0x774426413584fe 0x4d61488343026a 0x172c21185950d29)) (q (w 0x200425288810a7a 0x197c3db8b210c56 0x30406380f685ef 0x7de0af87a703ee) (w 0x1d741a5892d07d9 0x2dfc0fb8a9d183e 0x200421f8b8b0efa 0x297421f8b8b06aa))) (q (q (w 0x197c3db854902f6 0x17dc419840283ef 0x15240bd8a5d0292 0xbdc400865f0f6e) (w 0x197428241f783ee 0x22d409a81f70f82 0xbc457e41358cbe 0x1da429d8529077a)) (q (w 0x1f8c3cc87891152 0x203c42d827f102a 0x1f0c43187f5094a 0x197c45a81351096) (w 0x2e2c2398794826b 0x20040b5c43f02d6 0xbde5a387b483ef 0xdc21a1c5750ef5)))) (q (q (q (w 0xd0c2fb866504d6 0x7dc17b82cb101a 0x1f420fbc135116a 0x7de09a81f70aea) (w 0x7dc09a85750fb5 0xc9407c8912826b 0x19ec0e2868683ef 0x8fc1c2859a838b)) (q (w 0x21b436f836306ea 0xc3c18586e10efe 0x23a42f085e30c42 0x16042fb8ae715d2) (w 0x139c0ad837a85ef 0xffc1fa840f07e6 0x6241ba8b29047e 0x188431185e30b02))) (q (q (w 0x184c326831911d2 0x56e17b84a515d2 0xd8c2dd88270b35 0xc3c370877f118a) (w 0x23a42c085f70616 0x2ba431185e30bc2 0x184c324859302b6 0x56e17b84a515d2)) (q (w 0xb6053822b0059 0x1784187830b1591 0x14e42c08ae911d2 0x56e09a85f702b6) (w 0xacc307830b13f5 0x2b7c4fd82b28313 0x17dc0c489d90bca 0x56e09a815b0c1e)))))) (q (q (q (q (q (w 0x1ea431d8ae710ad 0x19f209ac15b026a 0x1e643c7415b8616 0x8fe0af8c1e8313) (w 0x10f217bc1ab175d 0x3c407b434381ca 0x137c09a40f193ea 0xd5653f887681ef)) (q (w 0xdc632482450b31 0x1b8a1dec5c3111a 0x6cc22743f58cc2 0x100e44083850b8e) (w 0x245a207c88d1101 0x171c21189c30ad2 0x11ce4d18881035e 0x1992282c8b510d9))) (q (q (w 0x14ee2de85298b42 0x11cc28282790aae 0x139c58783ff0802 0x1d4a239c0f70bee) (w 0x1e3c03a8163116a 0xa6c05f8027022e 0xbac012827f1036 0x15d607b8279069e)) (q (w 0x3e42ba840b02d5 0xc645bc80ed01f6 0x3ac3af8473069a 0x3dc13c879909be) (w 0x11ce064878a8817 0x14ee27383ff0a75 0x11cc2ab8b330d09 0x9e420581f7067e)))) (q (q (q (w 0x22d4461440b81ee 0x5aa2bac0f70192 0x15d4282416b85b2 0x14ec0af879485b3) (w 0x155c01e87750192 0x4dc40d42d985b2 0x31c38e41378272 0x22942fb82d88273)) (q (w 0x1df216cc0f704f2 0x4e4078853b8192 0x29fc3af87a70fea 0x3c613c88a50eba) (w 0x124352815f0f1d 0xa6c22480af004e 0x25544468913053a 0xd3c1a682eb0632))) (q (q (w 0x102c01282d901e2 0x3ac3e880f704f2 0x3c620580f709be 0xd3c1a682570f65) (w 0x9dc03a81398152 0x8fe11f853a85b3 0x32411f8b5306f5 0x14ee013878e847f)) (q (w 0x157427383ff1695 0x229411f45758b02 0x102c2ba823f84f2 0x5aa078c0f701e2) (w 0x5ae07882c904aa 0x5ac07580c90ef5 0x3c407b84df0592 0xffc16c874081e3))))) (q (q (q (q (w 0x3c427380f70812 0x3dc078823e82d7 0x3cc27940f182d6 0xe7c011837282d7) (w 0x1b945e6423f874a 0x32407b42d9847e 0x3c445a843f1716 0x1fa4074816681e3)) (q (w 0x140a074c7950eea 0x3c2011c0210046 0x7dc239440b8a82 0x102c07b8505094a) (w 0x102e2a087f683ef 0xd3a0fbc0f103ee 0x14e421f8279015a 0x2b60fb80f701e2))) (q (q (w 0x21b2078c5470ed1 0x15043ef40f78a82 0x4d6231813483ef 0x221a189c42b0625) (w 0x118c09a80ad0c1e 0x4d651d89b6815b 0x157447488a3064d 0xaec29343278b02)) (q (w 0x27a437d442b930e 0x2bc3c74305860a 0xddc48089da88e7 0x1f2c0ef886889e7) (w 0x141623280ad10be 0x15d65d9881717f9 0x2b428284650ff9 0x10240b184e68a0b)))) (q (q (q (w 0x1f9443c82428b37 0x214c5a38505015a 0x90e2318465015a 0x141642d817b14b9) (w 0x27da290c5430a41 0x15a45b146218b3e 0x68c60546238ad6 0x13bc242878e8c77)) (q (w 0x12163af86670de6 0x2b741ef85c70891 0x14b402d81be8cf7 0x177c174467d8a5e) (w 0xbf446242e98bb2 0x1a1e4ea870b0f5e 0x18f234ac36b0875 0x1f62352c589061e))) (q (q (w 0x1c5a36fc7d7004a 0x29ca370c0ad004a 0x152441e46fb86d2 0x2d9a2a4c7bf108a) (w 0xe5a38ecaaf004a 0x2dba1cbc3f1002e 0x11221f8c5a90722 0x235a223cad3088e)) (q (w 0x1b6204fc7d9013e 0x16c0ea45a9861e 0xbcc347405b8e9a 0xed62ab83b48d1f) (w 0x13ca36bc1890dad 0x11f41d644f38bfe 0x1fc401287ee8e83 0x15462a8850e8eff)))))))) (q (q (q (q (q (q (q (w 0x22023d3c2ff028d 0x20aa3d4c423095e 0x21fa421c025015a 0x13341304863957a) (w 0x2b436f487989a6 0x160442e48878fb2 0xee61e483b890bb 0x224a25ec8bf0979)) (q (w 0x3345c448a38576 0x23b245ac27f018a 0x31402c48bf87c6 0x6c41c4852680b3) (w 0x23460d5895c9187 0x2a9246ac6091235 0x197c13348d9863a 0x11742568ba684cf))) (q (q (w 0xd741dd84590f02 0x10fc1af83b1076e 0x1e0419287308cbf 0x1dbc1a748e3887e) (w 0x127432f48ef8692 0xd344f783488cbf 0x82c0da48f38cb6 0x11b422448f986fe)) (q (w 0x118c5d348fd8846 0x17fc1a1490188fa 0x189c2d58b6e8687 0x16742ab85e10c4a) (w 0x170c22645ab85ce 0x242e0728b088c4f 0x169e08f85a70f31 0x2436012848910fd)))) (q (q (q (w 0x188248bc4651071 0x245c43e46218722 0x24d622d8838925b 0x278a1e7c3cf0b75) (w 0x59c490819f05d6 0x83c0b9877501d2 0xafc16084c90f2a 0x2516177863a81d3)) (q (w 0x2dfa4a7c54d0f9d 0xb2440049559716 0x20e423180eb0fd2 0x118c41c495d925a) (w 0xbcc177829492c7 0x22844498b650096 0x1e545c5827f1242 0x70c43b81011002))) (q (q (w 0xafa14ac0ed1092 0x3a449044f789ee 0x440a4880104fe 0x21dc07682950326) (w 0x12443ba80e102e6 0x2b443f80eb0fd2 0xcb2074c8571092 0x2004444892105d6)) (q (w 0x1e5214ac1730246 0x1cb43a9829512aa 0x1c9408b806f00ea 0x12443ba80e101d2) (w 0x258c42b80eb0fd2 0x2124056887f12ba 0x3a64968839126a 0x66c3ba8225028d))))) (q (q (q (q (w 0x21fc14884910ade 0x12443ba4225815a 0x36c05d8641052b 0x2dfc3a9806d0e5a) (w 0x21fc11287e90bfe 0x200205dc795015a 0x2ec08b40db8596 0x24b441c80e91716)) (q (w 0x1dd205dc9351092 0x74c12e84910dfa 0x21fc3e781730a9a 0x215c08b805f015a) (w 0x3a43e780bb01b6 0x212449688571072 0xc408b40bb926a 0x38414a40bb8176))) (q (q (w 0x24d442480ad10fe 0x892196c92d1072 0x24d4424832d01d2 0x1322112c92d1072) (w 0x1a3c15f82c10292 0x3b413f89210022 0x5cc43b82251002 0x2b443f80e90f9e)) (q (w 0x24b441c89351092 0xd144cf88c4844b 0x1b6424887750612 0x21fc0ca84f30022) (w 0x17fc4248857015a 0xd1414588c48993 0xa54279c3090c82 0x2e2c44e82bf0632)))) (q (q (q (w 0x17fc26481011002 0x21fc07482250fd2 0x21244968839015a 0xcb405d80ed126a) (w 0x3a43e780db10ae 0xdca05dc963125a 0x13c42a840db8786 0x9e40f240e98be2)) (q (w 0x89607087748203 0x16fa196c32f0491 0x832197c5830aba 0x119436f43c384b2) (w 0x1f62264c7e7087e 0xf0a264c4c908be 0xb842df85bd045a 0x106603484188787))) (q (q (w 0x2ac2d1804d0131 0x8b411585bb014e 0xd3c1a686cd0672 0x13639f827b11ea) (w 0x132423284890fad 0xcca04cc4670fb6 0x180c2aa86110ba6 0xcce04c87e48457)) (q (w 0x1ab22a8c2850c75 0x168437f456f89ae 0x18b22dec2ff061a 0x9ac17f46118aee) (w 0x2ada316c6fd0e16 0x17c449d46df85d6 0x24ee2a68008925b 0x11743ed49558666)))))) (q (q (q (q (q (w 0x1f7c20c873e92bb 0xccc12e88fb04f6 0xda424482fa8833 0x153420a873f0cde) (w 0x1aac3d242fb8666 0x1f4c1b5839d0f92 0xe040d5854d0fc2 0x2a540578666873b)) (q (w 0xe7423d843b0de6 0x149c46185c70702 0x1f7c0d58523175e 0x160c2dd85930b3a) (w 0x15343f087d30fba 0x19bc026439d8782 0x257417d839d06d2 0x153420c89550fb2))) (q (q (w 0x1f44199860f13f6 0x184437d404d8fd2 0x70c3ef85630f42 0x12243f342fb89ea) (w 0xbec2ce891b073b 0x16e217dc54d0c1e 0xb0a2b1c59d0a9e 0xc643128397175a)) (q (w 0x196c32a88990b76 0xdf434843978c12 0x2ebc293826101da 0x6ac1cb85930b46) (w 0x15342c285630fbe 0xbec4ae439790f2 0x21e445383970fba 0x1f444fd8419009a)))) (q (q (q (w 0x1fa430483330c1e 0x19a2026c9550fb2 0x45a17dc26b0f66 0xa3c05e409f813e) (w 0xcce3058620851f 0xe5e3a6805b0729 0x221a2b1c2730145 0x298c56d461188b6)) (q (w 0x9a4047802c8c43 0x1836306843a805b 0x19a62d184d311a9 0x1d6a199c54f0665) (w 0x13f42bb848b1652 0x18ac26487e50a8e 0xdc61b8864c8e7f 0x1c1c7839f09c2))) (q (q (w 0x19fc3768723019e 0x1e35c86f30d7a 0x1924067c3e5073d 0xe8a3d0c4a90802) (w 0x1bb4000801f071e 0x122c3d086f3000e 0x171c276848715da 0x251c23d873f0b82)) (q (w 0x221c21f87e10fa6 0x13243f287dd0a8e 0x1141c740078c56 0x229a264c39f074e) (w 0x85c281473f8c12 0x230e17f834490f3 0x372255c4010955 0xde206ec4f10aa6))))) (q (q (q (q (w 0x19ea01bc03707ae 0x87c38243d787ba 0x171c0d9421f85c2 0x2c1a0d9c44f0892) (w 0x943df467b8bfa 0x25e43b247058f7a 0x251e41487d9108e 0x255641a80251089)) (q (w 0x10e022804312bd 0x136a229c30b08a5 0xe9a4aec3af0766 0x18d2011c36d0046) (w 0x15ec2e385470cee 0x11f45b5495f8b86 0x26824b2cb0f09ce 0x146c15e49758772))) (q (q (w 0x25d42218285044e 0x1d7c4418135095e 0x108c4ba4135870a 0x4d418e86471102) (w 0xe7a09ac75f070a 0x1bbc1f0857d06da 0xea423046478ad2 0x1b0439086bf0c8e)) (q (w 0x8c11f43a98ad2 0xea41dc86ef07c2 0xc8c35f86e70cda 0x3ec22189751106) (w 0x1094004875f0ad2 0x220c1228ad28047 0x30e2f780c28753 0x23c2221c5530e19)))) (q (q (q (w 0xb1c3f145ef8bfe 0x1c362a38aee8c8f 0xf0a1dac5d90769 0x42447143c3843e) (w 0x11862b484608e43 0x21423f1c5430349 0x80410348e3858e 0x1a560668694840f)) (q (w 0x22d239dc2c70e75 0x150443548b58ebe 0x28641648a1491e3 0xf0c20682070e06) (w 0x1c0413c834d069e 0xcaa4bacbdf0a72 0x102a4bcc18d0732 0x83410381f70592))) (q (q (w 0xb84206841112f2 0x9e41a6834f0786 0xcb44ba8bdf0a72 0x10fc4ba8bdf0a72) (w 0x1fe2170c009086a 0xb962b6856b05ca 0x644411894b0201 0x1d32080c4f10cf6)) (q (w 0x6400b801306ba 0x1894180432d948e 0xf0e28b8ad28603 0x104419685471451) (w 0x16741808937081a 0xe62196c6430a72 0xcac0c685bf0822 0x1eac38082710b0a))))))) (q (w 0xcba138c539065a 0x474195c41104f2 0x243d58701036e 0xe5c47d86fe823b) (w 0x131c260811d0b3a 0x9c429c8025087e 0x8ec4350012 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,9683563503006389360226722564636575695824484450308),(3,76472970616640665281011764),(4,66527433515093),(5,1130537661184376980),(6,1805979735667294212),(8,117658348609669),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(17,11602063207604060814957280650131531269330048483351),(18,16979255381),(22,62871669742819338093822097),(23,140204713099453),(27,14228693133),(29,73753035317191154599231637),(30,140204713083111),(33,3209985700642640961543),(37,3468379729814993911815),(38,810717207863918633),(42,117661570228367),(44,14647097636781151133702),(45,140203236565127),(53,12752224442),(59,5756041750219114422357),(65,614080526102013751624501198968),(68,12148088989),(69,21103644621068987272914609235778748422),(74,74357461319992923332534415),(75,68010268689580802167791766),(76,16711581748),(78,1135026966690889852),(79,529892744711700527601391403036),(80,544965795038674966),(82,7674561686727914750087),(86,139102516093015),(88,47834258989063),(90,10404368998033204142103),(92,1148545463832297670),(93,139649050722388),(97,139104932913321),(100,16979927199),(103,499956738612125764),(105,122056462278803),(107,572024227046481959),(109,11953940565911451246596),(110,1139537714687090857),(116,1121523316177797284),(117,123159597981865),(120,1026906485068472348),(123,1144040757646008425),(126,47834259185671),(128,1044962122512375977),(130,309517049491862665987245850668),(133,968373436358566035),(134,74357461301979076927676551),(135,7896021713497137275014),(136,15099961385),(140,8412724196293506138140),(141,36874525164759746403885085),(142,9408852910111697068117),(143,88859811269310238687559699),(144,4464503924088960884743),(149,6936768475076586381399),(150,252230719546728493),(153,1116980128896811128),(154,2576175538225112369901911012728876),(155,544965795038634013),(156,1139525066746372232),(159,8744603462786566275220),(167,32039855016569794759639046),(169,262470492369517728868474404903),(173,139100904914972),(179,815244451958202516),(180,125906229543069),(181,14647106643980540108804),(182,1556541),(183,11812511903),(184,981897982156013608),(187,16980099246),(194,10773132750418941878293),(195,10773348923201055662084),(196,232759024621528827622867386372),(197,139650795937950),(206,1012671525351600718481382088725),(210,4058752127206894788649),(217,727940178971566247381821734952),(218,10847144907794660253702),(220,792729753027379335),(226,36574064813484140019458089),(228,1144000075715584085),(229,140204712984807),(234,140203236565158),(235,140204444647593),(236,4685896367175817945126),(237,9076843046387410395302),(238,9372085527155850346583),(239,463926292795285545),(240,1008892086827352149),(243,574473697957081921931403395206),(244,5030587289350263811487800436637816),(247,1134994527406293116),(248,127004935766152),(250,16980582631),(251,1035926878462746676),(253,136354474942549),(254,172883549119423825795300789949117025820692),(255,1806001728584532012),(258,123315045764138898188501058),(259,8560329699376724566185),(260,752135226389880885),(261,10884056434532395089986),(262,12483674284),(264,572025878461669447),(270,468418346275381265),(271,12819341489),(272,123159665344633),(273,125351507066965),(274,1144031413340717084),(275,563003834994483255),(277,136905171460193),(279,436900846203306001),(284,4464494902046164852741),(287,97926828761958442332684358),(289,1139536064345866327),(292,8560320691076750287017),(294,1148553159809269919),(295,851279296895164548),(297,3837386668883222863919),(298,69824827285535),(301,108313439338637),(303,140204712960188),(304,981897982156111924),(305,17114202269),(307,50779349022324551699472404),(310,936844940431990924),(312,9408852904067873054825),(313,12483698833),(324,572025877991931983),(327,7748474768760792842387),(329,17114144925),(330,1144000075715813473),(331,138550612836476),(336,16980222109),(338,1008893737839919200),(339,468430992873914404),(340,103366241058964),(344,124807187701924),(345,11274756136),(346,855786195460006033),(354,218259904036963),(361,274752016621166630),(362,31435281412775142526058503),(363,4021660454836207239213),(364,144297005566904261862805316873531551170626),(365,17114833065),(366,1099004218327802025),(368,1013376442451009593),(370,12080472146),(371,140204511650014),(372,9113547359708362563741),(379,33249297426071185527218198),(381,16980418737),(383,12685000861),(384,140203236532443),(385,99517480599709),(386,139100369043621),(393,1148538315798208669),(394,140204712648885),(399,69825297080351),(403,139103590588585),(404,92919404068999),(405,125909182554281),(408,105011816611870),(409,127008962699471),(414,9408839379524156366998),(415,4685941425714630418487),(416,92362802389045),(417,117112082825397),(424,80273342496835),(426,17046528094),(427,3209985700644520271879),(428,3689794720588882346055),(429,108311694327940),(430,109411205955716),(431,116008275722372),(432,124804368744580),(439,21103644531929143198848045331077283846),(440,13503588686185123004494),(441,11953940565911115702276),(442,1031444175731146949),(444,116561924366468),(445,711654512695975969),(454,463918595878346759),(455,12027736550504854511622),(458,117661570228358),(459,1148544913942167758),(462,1135006068654121012),(468,69827377741871),(470,15053020595190753755202),(472,112709740839044),(474,1139548709937578153),(475,113809252466820),(476,6979952710),(477,120406322233476),(478,13503588675189469765710),(479,224307217989731),(481,38388006931717495716503634),(482,12617875615),(483,923341289315082388),(486,1135030259721871389),(487,1071986467445186736),(491,468430991934496847),(492,1135000024628928636),(499,38387453479846891496267846),(501,122602459422802),(502,139104999874717),(503,16980582629),(504,9408884439714182652111),(506,1463706163987136516),(507,17114800359),(510,131401304367238),(513,88859885128365020432220200),(517,126451958226998),(519,572013783833829438),(521,11342700701),(524,9408650222835268485161),(527,32039670540121858879045636),(532,14757823148216879308818),(533,33249297426088228964261943),(537,468430991934283783),(545,1040457422299537541),(547,574473999819390250738065793106),(552,21104030036374498170841165133007650847),(553,16980025503),(554,1148555359906750654),(555,86321663098964),(560,4095636594410358423596),(567,32040297805993102333558828),(568,262473513614020486333089488900),(569,3099179117818564100100),(570,391847256200241171),(571,628941247698974383220349649038),(572,1139531116677685405),(578,309517049233599217014361079812),(589,1112516666678870180),(597,53331615809567),(600,1008892638194090080),(603,1302589),(606,2150173131189928875084353894891550),(607,11811676221),(612,98531291680774055686422596),(631,14610384314611207356482),(633,134153170755741),(635,2555846071786624006220452909531158),(636,3837174995301750325265),(637,860279341807231029),(642,1026879545892315177),(643,1099008066954502308),(646,1062977070777794724),(649,11601851321933478112127283614826985679610540244996),(652,9335115478367945072816),(656,4464607518428148318249),(658,9150296699128104280149),(660,139104597434599),(661,12483657887),(664,1071984270166769830),(665,74357498236005667501834374),(666,17114800357),(669,3099219652963989602310),(670,60480052568151),(671,486445391383273513),(676,9150611998933997396054),(680,2150098842696874520912291057254404),(685,837764099362381959),(687,454893802491289620),(689,837749254814531720),(690,986375740105851020),(695,1148553159339401373),(696,6936768436039225589782),(697,14462814841979846115358),(698,17614319630945116237413140402324873222),(702,1639370194458083372),(703,1639378441399271468),(710,53500502207759377060143142),(711,1139547606197501992),(712,1135037413527748780),(716,1648378493358686254),(717,53332622417937),(723,17614339990116372348501445252600889363),(724,139101040255135),(725,140203236507817),(728,140204243230897),(730,140204713124086),(734,76170886965428710171607197),(738,468430992672546863),(746,1116978477548707925),(755,86321596039229),(758,37480611392548597034950684),(759,117110606307475),(774,901257829137542571259274493972),(776,1139527815793680436),(780,16710893622),(782,562982392772861988),(784,31435871780643096209276935),(785,66527634972742),(787,67625804152854),(788,16980418717),(790,1302685),(796,16980541621),(797,2150098843603716459575852614696964),(798,16980476092),(800,134152566751389),(802,8486074284391222911030),(803,571987392802971689),(808,36573474423075646063583254),(813,140203706269886),(814,8412724196295184293984),(815,74356870663850611086188639),(816,1751936540138848260),(817,1121531005711491109),(818,16980541614),(819,1787965337157812228),(820,140204712845519),(821,1751958533056086060),(822,1823994134176776196),(823,468427692124217361),(824,1842008532686258180),(825,1076487319165960318),(826,140204712960191),(827,468429893160902701),(828,1837536825003573292),(830,74357719601440902301991080),(832,3252501),(834,574473998380409084107030986807),(835,1482911),(837,3252503),(839,4611938249146934599721),(840,1148538315932745878),(841,631416519255919228697620963369),(842,46734747541509),(843,3350811),(847,3318049),(848,4575283464424686755886),(849,3219749),(850,2072749),(851,463926290647785513),(852,140200350490772),(853,3350821),(854,1148553159809163421),(856,3252519),(858,3350823),(859,1769972931565568044),(860,14352044320389790793794),(861,1783483730447679532),(862,14499618272979467206722),(863,1819512527466643500),(864,1842030525603495980),(865,3910970979345934680080),(866,8191340761509711290518),(867,1148544913941979311),(868,14794766178158820032578),(869,262474119626695511910847709250),(870,17114325164),(871,37480611392548597035008028),(873,3350845),(874,1148555360644874430),(875,232759024621416237632183123972),(876,12819202207),(877,38085074311364760144543774),(878,125355600846953),(879,12751872061),(880,9334710100518767632471),(882,3252549),(883,3318085),(886,3252551),(887,14942340130748496445506),(888,14647120165776485146642),(889,14610298737421724516418),(890,1144053406190518372),(891,12147990682),(892,139100369068205),(893,486445941273698389),(894,11812462749),(895,9298230997419579277484),(896,126459139006569),(897,12685058222),(898,1139528367697362984),(899,16980025520),(901,1540255),(902,544991085953859592),(903,14905446626656480772125),(904,80273342496875),(905,756685010740740136),(906,1026900988382969956),(907,954843394345042004),(910,9335034403677772824780),(912,7932780075512048377919),(914,92919269867653),(915,1134987379439861884),(916,270248416993779732),(918,1143994578694602878),(919,963850593599782998),(920,80273342496822),(921,1035908187637710950),(922,1008886589873487968),(923,959370085394522259),(925,17614035657403322253988199937570127876),(927,140202632470700),(928,123315045764145495258267714),(929,9408852905719624155286),(933,1148544913472061599),(934,140203236565190),(939,544994935452770340),(943,67),(944,16712122597),(951,105015844151461),(955,140204712829116),(959,139102583947318),(960,83021986971678),(966,51683154124822),(967,3099179116718851145732),(971,2089141),(972,51682885427219),(973,7859258834688257720454),(974,125906229469331),(975,3984965149812410720297),(976,4686022491057880162372),(977,4464566959640202780692),(978,15053020599039514230850),(979,95668048920716),(980,69825901322327),(981,126455112474729),(982,4464575992129231691817),(983,11812569247),(984,9334597492382986838057),(985,16980091054),(989,31435797858561011640344612),(996,5922721126019670882801484392628228),(1002,31435797858561011640344617),(1009,4464607518426269147177),(1013,114358941221000),(1014,17613609731753707957505723450309787652),(1021,11327819770381442509541805058016730126481459658758),(1026,15101313229),(1028,1117012568181407864),(1030,572004985190408223),(1032,4464503913093844607007),(1034,4686017978109585170463),(1035,262463237855265752723526688774),(1036,270246767659229204),(1037,544968543952085012),(1039,1116972980930379896),(1042,55531914207237),(1043,1035926876180766772),(1049,139104596779069),(1057,1139533859148005463),(1064,3726512549656988655657),(1070,139103724937380),(1073,76171514154723913533194337),(1075,16979984551),(1080,125356473647261),(1082,3726494533608875991045),(1084,3984965149812410785837),(1088,56631157776466),(1089,69827377741886),(1090,572025878461472799),(1091,1139528365549494324),(1092,779213455781740692),(1093,140204243271857),(1094,69825297276990),(1095,108313439240333),(1096,31435871654542306642804758),(1097,56631157776406),(1098,572025878662799391),(1099,17114456223),(1100,140203706269907),(1101,4685896367175817945110),(1102,51682885394454),(1103,544969643463712790),(1104,3210012722792375951391),(1105,3800452665382124576807),(1106,16979984541),(1107,140204243140780),(1108,139102516404381),(1109,572004987136565279),(1110,631406847849362325410199158806),(1111,1112523262674894996),(1112,1067469668241670228),(1113,134702322122872),(1114,1744497694461138658196322716393478),(1115,423386198426705951),(1116,495453140528439366),(1117,524934332436987819692409675829),(1118,51682885673030),(1119,2150170653798176453410861072367660),(1120,92365419872296),(1121,104465417224349),(1122,1523889),(1123,468429892288282644),(1124,1139538264443338948),(1125,544965795038658580),(1126,468429893093924934),(1127,16980091057),(1128,3800281511003427250198),(1129,3800308533151081603113),(1130,1148557009174118615),(1131,81919253839900),(1132,69826370822199),(1133,954868135906754644),(1134,252231819058339855),(1135,1540265),(1136,626473226744986175303966031908),(1137,454896551404675113),(1138,140204578291884),(1139,1116974629257904180),(1140,16980418748),(1141,139104663568468),(1142,262470492037476332793191841836),(1143,12617990309),(1144,1135033558257049705),(1145,140204578685118),(1146,17114202271),(1147,1148541610709139598),(1148,144296673057056455053546659013461293719558),(1149,17114652849),(1150,6107619398),(1151,16980222140),(1152,8043739796121383313499),(1153,127554691563656),(1154,32040334703961209678766121),(1155,47834460618772),(1156,3800484173536549052457),(1157,117110606307506),(1158,1143983581094928469),(1159,3136252770294392332308),(1160,1556649),(1161,572008835561537558),(1162,12617900199),(1163,139654687866964),(1164,274854729019115366590001463342),(1165,1148557009711120606),(1166,2150190453584585897409895756611588),(1167,103366240985236),(1168,270246767659229220),(1169,572010484829143110),(1170,3726494533608875917317),(1171,279253966913970214),(1172,3800281511003225923606),(1173,1121527164602982497),(1174,16711999717),(1175,31435797804513967284232230),(1176,7674768869354344947848),(1177,12752126013),(1178,139652406165588),(1180,139104933036201),(1181,66526292647977),(1182,64683361092535831728144439),(1183,103365905580191),(1184,136905708339381),(1185,11812585629),(1186,170158797070203461017491916287379673071620),(1187,623986465153411262163460751410),(1188,125350030385206),(1190,33249297426074484129325094),(1191,1144006672785547369),(1192,1098977826827509908),(1193,8560320698775009263749),(1194,1139547059529613432),(1195,1148557009711120574),(1196,463904850171043881),(1197,85768417222710),(1198,1144037465621446861),(1199,563016480653467693),(1200,56631627538470),(1201,139653077254228),(1202,2535563673064706714421764238442528),(1203,999903581552361495),(1204,9371909852130196578344),(1205,63475173286816934754680979),(1206,1134993975838171159),(1207,1071984268556165296),(1208,9933226007),(1209,986391683158745236),(1211,3136216739298148761629),(1213,9932300297),(1214,7822131103828367826967),(1215,139654687866976),(1216,130857454641328),(1221,1148547662855143593),(1223,688320656035441644330211852306),(1224,16712106215),(1228,103915996954748),(1229,2576128491667288936085707345477676),(1232,314470321470415540720478142508),(1233,468430992404308006),(1234,572025877991710751),(1236,15906357421),(1238,454917444138868777),(1239,463926292661051433),(1243,56630687973398),(1247,9076870067985174544455),(1249,495453140528414807),(1252,1040457422433992870),(1254,118208171507848),(1255,846779544954445972),(1257,468429893161099300),(1259,495453140528324646),(1260,139105000005820),(1263,572013783363608598),(1273,123707138424884),(1276,1117009264210018333),(1277,136351521906729),(1278,136343267483689),(1279,69827377872958),(1280,1148553159809417388),(1283,16980025492),(1285,1135032458745126981),(1288,1144039658134380649),(1289,1026907584580100126),(1290,125352446599222),(1291,1026937271394050132),(1292,1026919679208005684),(1293,1135032458745421929),(1294,17114202287),(1296,860283745827127432),(1299,1148557008100319422),(1301,12617908287),(1302,7822131125818600448055),(1303,69825498669118),(1305,140200484135007),(1308,1148557007630352543),(1312,3837386691973973729321),(1313,572017632325591071),(1316,140200350449823),(1318,16912310332),(1319,69827176046639),(1320,32947065759492297493610504),(1322,37480722203628425615786028),(1323,3984965149810598518789),(1324,262472305868950137102397882384),(1326,58830852235300),(1327,2066283061726054572070),(1328,391843957598109715),(1330,1148556459484610662),(1332,103915996545052),(1333,3837377684772437008389),(1334,9298163434072474353694),(1336,1148545463832150192),(1339,140204713017525),(1341,57181383270436),(1343,8523702366),(1345,9298185933381732106268),(1346,140203236507838),(1347,134702322122836),(1350,572024229395554336),(1351,468427692862652424),(1353,4612154448318535540772),(1354,3837174991453258162181),(1356,572025878662856735),(1357,105011884277854),(1358,11878711312),(1364,269902968788186869195566759980),(1366,2150187984959095415146879673450502),(1367,981902380337037398),(1369,468429891281420293),(1370,31435871591491361164263432),(1372,31434691058417988664606756),(1373,9372080983420290474079),(1376,122408425186410819356295234),(1377,119688342092277903713206338),(1378,8228216247351033626654),(1381,138544975355958),(1384,8080520668436440973452),(1385,69827377872990),(1386,468427692862636064),(1387,563007134804754509),(1393,67102983763327300746215558),(1394,756692158707171368),(1396,16980590821),(1398,55531042127892),(1400,123706333118504),(1401,554003234286264358),(1402,1067410293070250052),(1404,7010550965365929853073),(1407,436896998315253782),(1408,544991085618315332),(1409,1139514620848177180),(1410,69825297080375),(1414,1134999471584354344),(1415,53332622811168),(1420,1148539962515513494),(1421,2576128490155799620174094440783916),(1426,6328084888341128936352068022707799424267341047888807217741830),(1427,1139548161054703789),(1428,16980476061),(1430,140204712960173),(1431,1121499673456427156),(1432,549493036112338997),(1434,140204712976574),(1436,1393962650317419330517230361919151664936402950),(1438,4612230984222426505236),(1439,10067443733),(1440,127554691580039),(1441,31133566349611409837785129),(1442,15089819494550180372486),(1447,118209647952019),(1448,127555094257828),(1451,140204712829085),(1454,463924093771833366),(1455,2150190453584401461496005454520324),(1458,3468379729814993813526),(1459,981901280825409620),(1462,47834460635158),(1464,14295171158),(1465,16710811732),(1467,252559716987521837668862312452),(1469,8412679160296561352741),(1470,1134986279256858705),(1471,53332622434321),(1472,139104060465309),(1473,2150158272886700134584118252052486),(1475,1765472083670319150),(1477,1144031963700273247),(1484,9261373532570748764310),(1485,631423777755100336306609701014),(1488,572025879535558743),(1489,572017632325853246),(1491,1008926177124515936),(1492,262470492037476332790507159556),(1496,4685936896273862271023),(1497,3726494533608876089364),(1498,1044931881915957381),(1499,1148557009174233278),(1502,16616688734915021052845882554951286790),(1506,69824827506767),(1510,119687567288493311217205314),(1512,3837174995301750185989),(1514,549493036447842323),(1515,3837386689776091324457),(1516,7181320242),(1519,15100870713),(1522,9076870067985174806567),(1523,9076870068535266394151),(1524,463922444504588319),(1525,69827377856572),(1526,76774685463631068784238654),(1527,572025878663061566),(1529,117661570228361),(1533,495453140528382039),(1534,3726512549656854413353),(1535,126457663250575),(1539,572024229798355023),(1542,123315119627687931564097602),(1543,68726724976693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196c36e86c711c9 0x6de2ce85ab05ce 0x9c408e86cd0cb5 0x1daa196c009086a) (w 0x9c4366432f8a82 0x13a21ccc009086a 0x64c1bc85090b5a 0xcb438087ab0a72)) (q (w 0x28042ed85cf036e 0x47421a82710732 0x3c0f344c18012 0x142c1bc80330b5e) (w 0x173c2ed84c10936 0x1eac29c83991402 0x9c408e81b70e02 0xcb42d28009086a))) (q (q (w 0xcc19587008067 0x9c408e81b70f56 0x1732019c009086a 0x241a08ecbd90d96) (w 0x1ad40ce811f0116 0x10745e2875f04fe 0x14e40de8b408117 0x15343e6419d8012)) (q (w 0x79e34387b4836f 0x47413f893b0ef2 0x145429c8447095e 0xa2430a849309ea) (w 0x6dc3af89a5083a 0x9c60048025033a 0x9c40288057167d 0x24ec3e3814e84e3)))) (q (q (q (w 0x241c240811d050e 0xfc28a875f04e2 0xa2430a849309ea 0x24012819d036e) (w 0x15343db4271883a 0x240ce82710657 0xcc004819d129e 0x241c05f8328833b)) (q (w 0x47450a8287029e 0x14542a3885b101e 0xa2430a8493007e 0x111c25c8a13095e) (w 0x9450d8539083a 0xcc50886dd037a 0x12120cec19d0012 0x1da2138c0cd018a))) (q (q (w 0x9c450c84970112 0x284414484930dba 0x10740128a1b0066 0x226004854710b6) (w 0x2db408e80b7029d 0x1074483839b0902 0x2de00485470926 0x1cac1d684af06e1)) (q (w 0x203c04480b6829f 0x1074144854710b6 0x28440128a1b0c2a 0x22601985150012) (w 0x2404480fd1429 0x34c3984089883a 0x1df424b875d0e4a 0x12745b680ed033a))))) (q (q (q (q (w 0x24195841d0892 0x10741c380fd0162 0x241c1a980b68163 0x2de20e82890c2a) (w 0x22843ba84130f29 0xd343f48319092e 0x1f3c400810104f2 0xb8401980890a72)) (q (w 0x1f420cec0090a9a 0x2dc138832b0202 0x2428a85390ff2 0xcae249841d0512) (w 0x9c43ad84130ef5 0x40417280b7092e 0x107414485150a72 0x2419589a50926))) (q (q (w 0xb960ce80890162 0x1de405b827103cd 0xcac4d282e50f8e 0x15340ce82890926) (w 0x2240588515083a 0x30340a740b18012 0x32c2098772829f 0x22c0a78365120e)) (q (w 0x21cc28a81010fce 0x22ac3c9854d1042 0x3f4019887f178a 0x2240db87ff05c2) (w 0x2c420e80090a72 0xca43994089804a 0x2fc0fb801d0f3a 0x1e2c05b808b0ce2)))) (q (q (q (w 0x1eac4d280fd023e 0x53c35a87010a9a 0xa2443284931026 0x3dc01288f1083a) (w 0xcc00485410112 0x224004840b05c2 0x2fac10c89208067 0x15844a0408985e6)) (q (w 0x2c6012882c8117 0xaa205bca5f0399 0x2b441740fd81c6 0xf8c108419d804a) (w 0xf841ef8ad283cf 0x22616480888423 0x9c63e680ad0f79 0xb8611e82450a4d))) (q (q (w 0x36e1d280db0745 0x117441b8033108d 0x282c1d342e588c6 0xcae13f89768653) (w 0x6ac448432d85d6 0xcc43d43538a86 0x1bf43c9436588ce 0x13ca1ccc8ab0ee6)) (q (w 0x354393439b8bfa 0xd940fd43df81c6 0xf862a2886a83f7 0x21821f1c54b0f99) (w 0xf840fd83e3125a 0xe5429943e18f9a 0xde61bc800f072b 0x14d443f831d0a25)))))) (q (q (q (q (q (w 0x5d413f887312b2 0x20840bc817b10c2 0x9fc1c6892901e6 0xd043e681fb083a) (w 0x12dc490438d8fce 0x6ac16083e392da 0x1f9c13f83410f9a 0x1294431438d871a)) (q (w 0x7ec1b28855093a 0x10741f1844a888f 0xd041c6886b088e 0xf541bc43e38fce) (w 0x13c428380e90b3e 0x198c0bd88611256 0x180c2aa83e302e6 0x10fc3f3838d10d6))) (q (q (w 0x7ec1b28855086a 0x22cc4c840e98f9a 0x21ac0fd860f01d2 0xde62458a8283f7) (w 0x7ec0d583e11345 0x129414b41fb8f9a 0x215407481fb052f 0x1962074c7ff06ca)) (q (w 0xe620fdc62509a2 0xd9442a82790916 0x2bfa1c6c7ff01d2 0x9e447a879312da) (w 0xd9442a838d10fe 0x119c07540e981d2 0x21ea1b2c0e9106e 0x3a441b80eb05ca)))) (q (q (q (w 0xa5c273436586ca 0xa5e3a88b7d02c6 0x1b64047895d02b9 0x21fc12a8793005a) (w 0x266421f83ff0f2e 0xe9c1b18342805b 0x17bc4a887ff005a 0x1b4393842d051a)) (q (w 0x45c02f829700e2 0x20dc1728855036e 0xd943b980e9150e 0xd0e232887a805b) (w 0xb60748837005a 0x25433785630ea1 0x2664183836304b6 0x24a4435879b087a))) (q (q (w 0xa2c08787ff0596 0x177c13e85e90bd6 0x3a45438837087e 0x21540db80ed0f9a) (w 0x23c008410f801e 0xa5c21f82730146 0xabc4cc82fd006a 0x3a4543810f055a)) (q (w 0xb408983650ee6 0x21fa008c2e510aa 0x1e4c3ff879704aa 0xd0c016801103de) (w 0x10a008c0e9106e 0x205c465402d8082 0x1c9a01ac2c91242 0x1c9a021c07100da))))) (q (q (q (q (w 0x2152036c1090206 0x26fc435407188c6 0x103c0d085931246 0xc6415e8ba3111a) (w 0x1e5c43f84f3094a 0xb2c2ef827d0bd2 0x3ac00887cd0c82 0x1c426f85ff01ca)) (q (w 0x116c423846510f6 0x40447840118ffe 0xca2038c5391436 0x1d41ec8b7d0f3a) (w 0x4441b807100be 0x20dc2458a6880e3 0xaa422e88550022 0x4441b80e9108e))) (q (q (w 0x1b40388116811f 0x4441b80e9108e 0x2152038c08f031e 0x21ea038c07105ca) (w 0x211c038808f88be 0x1c6008883701d2 0x37c3b9845d0799 0x3a442380710147)) (q (w 0x2152038c011106e 0x28c08b410f88ba 0x4441b80e9108e 0xe044e4886a8147) (w 0xe3c0d587c88227 0x1e9437986ab0dda 0x282c1b4836b0226 0x121c5be866f074a)))) (q (q (q (w 0x211c410887308f6 0x43c165875101d2 0x10c02980510ffe 0x1f3414880a300be) (w 0xfc00a8071036e 0x20dc07488470212 0x153c43040158022 0x2182021c05f0e1a)) (q (w 0x10c386852f09e2 0x3a4423860b0b26 0xc4393404380be 0x2aec083810b022e) (w 0x29a4154845d10aa 0x20dc07488470ee6 0xc600a83df0022 0x44029c48b106d))) (q (q (w 0x3a4423810f0062 0x226a018c011106e 0x41c3c980a3864a 0xf94556410b81da) (w 0x6a4243886b0086 0x76432781a10356 0x3a44108873145e 0xe6c3b940438596)) (q (w 0x4441b848b06f2 0x10c18c885500e2 0x42c172811710aa 0x20dc07488470062) (w 0x541ef887f0022 0x1ffc03887cd0596 0x3a4423808f0f2e 0x21aa008c011106e))))))) (q (q (q (q (q (q (w 0x560d081ab03aa 0xc6240849314b1 0x10e2bd867717d5 0x1f92038c4a50751) (w 0x14f43ef408f8c22 0x2a3a085c5930b3a 0x2f940e7411386fe 0x152c412817d09d6)) (q (w 0x7be2e384fe836f 0x6da12dc0671565 0x6de12d806706fa 0x139a026c6430099) (w 0xf5c1d6425b8802 0x23a4245815a852f 0x1f5c02687e9000e 0xe743eb404d8f6a))) (q (q (w 0x2b04569415b8fb6 0x1f6c026815a855f 0x172c210898e809b 0x19c3cc83f482b7) (w 0x44c251823f005a 0x164c3f142e586fe 0xe5c32d87df104e 0x129c3bd88970676)) (q (w 0x2643f287d1093a 0x1d3441343298fb2 0x225c1cb434386fa 0x3e4520877b0fbe) (w 0xd0c224844f0b8e 0x1fa43da87d10652 0xca63ee845b0fb2 0x235c2bb83cf0879)))) (q (q (q (w 0x292417584910c6a 0x17442f18613086a 0xcec0fd845504c2 0x1f6c20c804d112e) (w 0x7ee30387b50fa2 0x1e6418d895f0c75 0x129c3288b650896 0x6dc0fd877b01f2)) (q (w 0x42c0ef87df0c0e 0x1f8422d87d90652 0x1f6c3f2804d0fa6 0x2643da89fb0fa2) (w 0x10c172410b8fd2 0x10042e3844f0046 0x2f5c48c8bc506fe 0x2e8423e8b05091a))) (q (q (w 0x116c3ec84a500e2 0x1f443e987e10216 0x1ed44fd87e50fb6 0x8e02684350132) (w 0x8a047c099011d 0x13404787e70a9a 0x8e04c87e50f6a 0x12243f38581000d)) (q (w 0x122c3ad87e71652 0x116c3ed87d70912 0x13645189a2800f 0x44c02f8491013d) (w 0xdfc22780ed0046 0x123423e804d1232 0x1f4c44183231742 0x221c3f387d10fc2))))) (q (q (q (q (w 0x1f6c00387d9094a 0x113a047c0990fca 0x2fbc3f3409f92f6 0x1f6404c87e5110e) (w 0xbfa085c7db000e 0xf6c13c893f040e 0x11f424889190eb6 0xc8c3bd848d1742)) (q (w 0x13c416e810b064a 0x28640fb85410bf6 0x12243eb808f0a72 0x1c3ec88870fce) (w 0x1f6c3e887d30fc2 0x1e01180990fca 0x19c421289b70b4d 0x151c1b9408f82d6))) (q (q (w 0xe1c01683a48217 0xa4c3ad41f7811e 0x1fa401187db0922 0x10fc44387e7000e) (w 0xe720fdc0990fca 0x1c3f4802305b6 0x1f6422d87db0fae 0x155c538400783f6)) (q (w 0x118c003402384f2 0x1f5c01989f283f7 0x1c04c87e503f6 0x7b402881c0800f) (w 0xfe45ff409983ca 0x2a41e980868383 0x21e10082691442 0x20a406f84970ec9)))) (q (q (q (w 0x17e431c40a981ca 0x7ec054801083f7 0x20a423180ea8153 0x237c1848765092e) (w 0x2da103c1fb0022 0x1e5c00340b78346 0x9a60658b3c84c3 0x1674278854f0cf9)) (q (w 0x1c0c00342e58c0e 0x32c23188288653 0xc4440d83438eca 0x23a41b2c7f105d6) (w 0x17dc00583ec86d7 0x2c1b488288017 0x2ca42bb879f06c6 0x15245d980bf0686))) (q (q (w 0x183c3df836b107a 0x237c3f8827f0592 0x7ec003400b86ca 0xc2e185800683f7) (w 0x1b6438181970551 0xc7416f4343866e 0x2c2142c61b050a 0x2be417f40b1815a)) (q (w 0xcdc17f413b8276 0xcde143855085bf 0xd8e42380e9106d 0x224441848d1635) (w 0x6bc129824686cb 0xdae19188dd0b2e 0x5521bcc0270dad 0x2f521c6c15907f6)))))) (q (q (q (q (q (w 0xcc41c438f8506 0xcc3b143999092 0xcc5b3439b8eca 0xcc417439d955e) (w 0x79c23043a9907e 0x231417f89ce879b 0x65407e43d584d6 0x656248876281fb)) (q (w 0x67441f43d78912 0xf66421883a833b 0x4fa058c0b11079 0x4fe444850b045a) (w 0x37606e83b515d1 0x21521dac45f0fe1 0x9441d43df88ce 0x1d8c012876487c3))) (q (q (w 0x26b42e3843a87c7 0x186424487ee87cb 0x11943bf43ed88ca 0xed41f687ff087e) (w 0xf961b483e4876b 0x2124233890d10ad 0x180c2aa894087db 0xfb622f83ec87eb)) (q (w 0x1e32116c22d0b21 0xfb448b43fb893e 0x3ec1c3844e87db 0x106608f80d0881f) (w 0x129420988850f05 0x20dc41483f707da 0xed4233882b0186 0x30c41b819508be)))) (q (q (q (w 0x104e23284671056 0x30c223c48906c5 0x782225c413086a 0x9e43b0834f0b7a) (w 0x1564061860308ce 0x10d406183630826 0x22d2061c44b0826 0x9fc15f82bd008e)) (q (w 0x30e22f80c28827 0x22ac3b3862d0f0d 0xfdc1f6844b892e 0x119c22f883b076a) (w 0x119c232882a8937 0x20aa24dc49b093f 0x1194233845f07c2 0xb0a1efc49b07be))) (q (q (w 0xcde3af82bf066e 0x1d7c05b83570ae9 0x25121f0c17b04fe 0xa6c24dc75f05e6) (w 0x12de1a083e0895f 0x12e623281f5106d 0xd8a260c0cb07c9 0x117c25c843503ea)) (q (w 0x18b449e83ec83eb 0x20f4260876507ee 0x20a41fa8007125a 0xf7c06183b50f7e) (w 0x2e82061c46508be 0xfdc11583ed0b26 0x30e0fa80c307be 0x7d606280cd0935))))) (q (q (q (q (w 0x1ef2115cb2f000d 0x101c1d643b586d2 0xcdc2e4882487bf 0x110c1ca4337857e) (w 0xb02007c4f1001e 0x18d21cac27f095e 0x3a216bc2f305ae 0x1a1f6c025092e)) (q (w 0x13340b843f58612 0x119c24487c087ef 0x16d423287cd0f7a 0x117c3df44078c02) (w 0x1d6424887c08887 0x1f341218442895f 0x117c382424389ea 0x1f342c787cd0486))) (q (q (w 0x110e44a87b68487 0x101c3e7862d0ef2 0x119c3e08243095e 0x122c581863c8487) (w 0x12be18c889e880f 0x90c3e5849104e1 0x1ef422d87bf0916 0xfdc45344b98916)) (q (w 0x18f433485890b0e 0x2d5c38286090622 0x122422d87bc87ef 0x24c2260c3f70f9a) (w 0x13043ac44c784f6 0x23e2260c7cf0972 0x12343e387b917d2 0x113c5b282bf0642)))) (q (q (q (w 0x3e444e804b07f6 0xacc1fb87cd094e 0x13ae13a8a4889a3 0xa6a279c8c51491) (w 0x1c13f881b06f2 0xf52184c2eb0612 0xc241bcca4901c2 0x103c3de84d10ef2)) (q (w 0x90c3e582b30eb2 0x1f3424484c10f7e 0x1f3c25c875907ee 0x7dc08583a08613) (w 0x1b94000802d070e 0x8341e38170805b 0xcf4048809305fe 0x743898ae502ba))) (q (q (w 0x384069802d011e 0x128c2708bcd075a 0x1ef41898309093a 0xcec23e8489091a) (w 0x13043df84d10ef2 0x12e43ac83f70f9a 0x1f2c3e382b30f72 0x44a00ec7cf0486)) (q (w 0x1eda016c37f013e 0x10d4460801d803a 0x2460198af0811f 0x1f2c04780938f7a) (w 0x7600e87c10486 0x23e1a688cf0691 0x21204fca07000d 0xecc4b98565061a)))))))) (q (q (q (q (q (q (q (w 0x34e22e87c0810b 0x42e3de80090f7d 0x138435e872306e1 0x2413841f78802) (w 0x246435784028613 0x90c3e543138d7a 0x93626b824c870f 0x1a1d0c4a304b5)) (q (w 0xa3400340df81be 0xece2e582d6851b 0x5521e3c07d0f4d 0x9cc0928145043e) (w 0x23405280a7009e 0xf1c07380d90e26 0x20c2027c07d04da 0x77203ec873015a))) (q (q (w 0x3e419b40a588a6 0x19d41078783105a 0x2cd418c86cd0676 0x24056862b00fa) (w 0x2f1423040a78596 0x2c140ec888d0346 0xb2c28a84a51746 0x23c36c820f0632)) (q (w 0x29c41c82550f06 0x1e0c0528009015a 0x2b4053883904aa 0xb6c18440a58012) (w 0xc22053c62b014a 0x1e0c31580a50192 0x2b4053883904aa 0x237c18440a58012)))) (q (q (q (w 0x22c4052882f03be 0x18ac1f183111652 0x922053c025087e 0x190400340e78aa6) (w 0x7761558006828b 0x1a10fc2ad000d 0xc1c003424985fa 0x396072800684db)) (q (w 0x1a139c2a9000d 0x38c00340d581aa 0xaa62f9800681c7 0x1a155c5f9000d) (w 0x63c00342ad8bfa 0xa2e1458006831f 0x1a0c8c191000d 0x6640034197832e))) (q (q (w 0x66e148819a8333 0x1a0cfc291033d 0x1be400342fd862e 0xac61588006860f) (w 0x1a184c315000d 0x2d3c0034315923e 0xcde37b8006862f 0x1a075c0eb000d)) (q (w 0x1aa400343c78e0e 0x100e438800687ef 0x1a0b4c169000d 0xc0c003416782ce) (w 0x12e648580068607 0x1a182c305000d 0xa4412744c18d0e 0x114e2298006849f))))) (q (q (q (q (w 0x1a080c101000d 0xa444a3408b8116 0x4600880068523 0x1a054c0a9000d) (w 0xd0c0034207840e 0x3f607e80068687 0x1a268ca77000d 0x30c417400781ce)) (q (w 0x95446d40e7906a 0x21f2285c8290f06 0x126a289c8450a4a 0x206c46580ef02f2) (w 0x20fa28bc89f124e 0x2c0fd42e585ca 0x1fc416482068017 0xc9444f452597be))) (q (q (w 0x3d41f48b388a5f 0x192c44182eb01de 0xc641a78785113e 0x185448882790c5a) (w 0x9fc14882930732 0xd8c4038841040e 0x14ce29287f10016 0x192c44183e90979)) (q (w 0x13043c2453d8c2a 0x1d1a2a8c7f1064a 0x1a421c87ed0dbe 0xe941cf806700c6) (w 0x149440388410a9a 0x79c41485330f7e 0x154404481050422 0x210418c8323063a)))) (q (q (q (w 0x2c1b187f1100e 0xc5419b45519052 0x10e428b83f50152 0x105c3a3854d043a) (w 0x14f424e84e907fe 0x124c1cd85511106 0x210426f84970902 0x1fc40058363100e)) (q (w 0x14cc3df85251052 0x8440f383a48153 0xcde06f83f6843b 0xefc344815b0b99) (w 0x99c36086b70a2e 0xcdc16b82ef03ea 0xe6429288410572 0x18cc31882eb0152))) (q (q (w 0x2c1b184970736 0x1efc0d181ab1052 0xcda0adc7f10a66 0xe643f8815b113e) (w 0x125c1cd82eb0152 0x56e414800b06c6 0xe6c0ad8927066d 0x2c1b182eb092e)) (q (w 0xe6429288290fe2 0x9841cc415b8152 0x89a133c0a903eb 0x19c431d83bf086e) (w 0x31434788510352 0x249c4ac881b019a 0x21040ad826704fe 0x1fc40058363100e)))))) (q (q (q (q (q (w 0x14cc3df85251052 0xefc21b85cc82b7 0x6a40d58617168a 0x1a3c42882c10c76) (w 0x9fc40d80cd018a 0xd8c403884104ce 0x149441487f10016 0xc640b685330f7e)) (q (w 0x16341a6422782b6 0xc6c19086be8573 0x34336868d01fe 0xcf415a83fc866f) (w 0x132c47b865b1632 0x3b401f80f50f0a 0x1b141198096856b 0x206c3c286db0996))) (q (q (w 0x3b442080c501de 0xa443df83630d1e 0x99c0058227056e 0x2a41cc815b0632) (w 0x20a429287f10a66 0x25c11c8336812f 0x99c148868f056a 0x56c18c8227056e)) (q (w 0x14cc3df80a90732 0x20a440388410fe2 0x2e292800b06c6 0x2a04bc46d0979) (w 0xc741b740a988c6 0x89e054883a82b7 0x89c119c4671089 0x943c142679076)))) (q (q (q (w 0x185422842b5815a 0xaf42e48a40856f 0x153406e87bc867b 0x29441780e7142e) (w 0x376073882f1052 0x98a1cdcb1b13fd 0xf5c5bf874504f6 0x8dc16786a087ef)) (q (w 0x2d0c10689590a7e 0x20bc2d284d1105a 0xbc4ab858713b2 0xf0441b861f166a) (w 0x134c4158b6707ee 0x12742618ac5099a 0x1824165873f11b6 0x133432a42cf9072))) (q (q (w 0x2d721fbc6090c4a 0x20d424f8b7301f2 0x10fc5b943fd81ce 0x23d44be4417906a) (w 0x10de36a849d089e 0x10dc19d83fd0f05 0x1fbc20b8829070a 0x39c13c81d70ba2)) (q (w 0x2faa0ebc8351072 0x5d417981cd042a 0x32415a4215859a 0xff6056877e856b) (w 0x3a220bc45b1055 0x6ac19e40e9804a 0x10de2018770867b 0xb02228cb7f0e9d))))) (q (q (q (q (w 0x2942236c1a901ea 0xda4549449f82ea 0x13461e5857c897b 0x20ea274cac112c9) (w 0x145e21a84890016 0x12b4292c4631075 0x24fc3c283251106 0x8340fd826b108e)) (q (w 0x87c0cb828b0fe2 0x212407285fb04e6 0x1244292419784c2 0x211c1fa87650a67) (w 0x1c2a0cbc1970616 0x26229ec08f0b52 0x5cc4e9409996a2 0x20ec2448b728a7f))) (q (q (w 0x211a2a8c8450466 0x155642285511272 0x219c04c8bb5033d 0x9e42b083ef0316) (w 0x30c0648207011e 0x26642285550c02 0x26604c8551108d 0x21120c5c319011d)) (q (w 0x8cc41d848b16e6 0x1546462834e840f 0xaa40a283f50516 0x9ec27c8746828b) (w 0x9ee0d5854504ba 0x98c42388951091 0x5141a0827b114a 0x20fc31687f10f0a)))) (q (q (q (w 0x1efc119883b0186 0x81c3b288450132 0x51619a85508133 0x232c16d8b2d16f5) (w 0x9fc41480cb0522 0x81e3b280990592 0x183c2a182e50a91 0x14cc423427b8f7e)) (q (w 0xc343d98765040e 0x1b3419c81450652 0x9041228926828b 0x51448842078592) (w 0x3b415c42919092 0x206c0d580bf0142 0x23ec175827b107e 0x5141a6834904d6))) (q (q (w 0x212404c87bf0596 0x51642482610522 0x2640cb800b0441 0x303c0bd84d0832f) (w 0x51213dc1f30c3a 0x1ffa148c7f10c86 0x9c2154c75d05ea 0x114338427181d2)) (q (w 0x13e20a804e808b 0xc4a15cc6430039 0x13648c8541009a 0x10f41ba83770109) (w 0x106c01686dd0bf6 0x11f402683db178a 0x3843dc87c70136 0x123444180711742))))))) (q (q (q (q (q (q (w 0x1f0421f89690f9e 0x4ea016c27108c6 0x113c4b9856501da 0x3841ed837f02e2) (w 0x26c23e804c8137 0x2e843dc87c7009e 0x220c18c848d00e2 0x1f3c13884630f82)) (q (w 0x118c3e0843f12d2 0x1d6415c802d0e7a 0x1de4221801c805b 0x118c3e08271005a) (w 0x118c3e082710922 0xb6256831e803b 0xe1c00e845b0f7d 0x1eac22e810a803b))) (q (q (w 0x90c3e5801d0a2a 0x1ef42c08406809b 0x1f0424487cd003a 0x743de804d009f) (w 0x1f2c00e8092809b 0x13c02687c50186 0x1322026c01d0f7a 0x8d4579404f8dd6)) (q (w 0x2443e54093949e 0x24600e87bd0486 0x11e4938047113d 0x1ef2027c6bd009d) (w 0x140a04dc01d161a 0x1e9452a86ab030a 0x2bd431f4171890e 0x21e20c2c6130b82)))) (q (q (q (w 0x1c64306421b8436 0x6143d086b902e2 0xbac23d862b090e 0x1e820b8c2ab0436) (w 0x140c2808a550b82 0x1e8452a84fc846b 0xa6421d85c30b8e 0x86c0b88487046a)) (q (w 0x13220b8c47b0c56 0x13f437585c103ee 0x121c52a86bd0df6 0x15fc02c871a846b) (w 0xe7c27e838304e3 0x8d43d084010b82 0x1eec0c082e5890e 0x10fc3dc87c7121e))) (q (q (w 0x1343e182b308f6 0x1e82159c01d0f7a 0x11ec3158235030a 0x7dc02741858556) (w 0x1704243804f8f42 0x7de23d86fb09fa 0x13a0c2c2190309 0x14041538a7b0b82)) (q (w 0xacc17e81f7030a 0x1f1c36e847b02e2 0x1f0c1da843f0f72 0x18ac00e87bd009a) (w 0xe1c15c87cf0136 0xe9c1ee870c809f 0x13e02780d28137 0x90c3e586dd0215))))) (q (q (q (q (w 0x13600e804d009e 0x1ef4048848b0f81 0x760268759003a 0x13621a80250015) (w 0x1174424802512c5 0x940268232809f 0x34e44988448123 0xb6c15a880d0731)) (q (w 0x372085c45d0016 0x1362a0845d009a 0x13422e83270161 0x1362a68547003a) (w 0x1174233846312a9 0xe62026c04d02e3 0x22c45db803502b6 0x91418c80f301f6))) (q (q (w 0xcf41a984b70b26 0x42c1c2801d0fc6 0x2c05380dd1062 0x18ac3af845d0122) (w 0x118c0b882c9009a 0xc1c072850a809b 0xf1c229809f0692 0x134185845d0122)) (q (w 0x2460c78272809b 0x2282053c425136d 0x35c49340dd8636 0x122407440d78646) (w 0x2964372823e8217 0x12d41f341718de6 0x1120c2c2110b2a 0x1161d3839f003e)))) (q (q (q (w 0x31c09882850009 0x22406b88191242 0x1617a827f0c2a 0x1dca0c7cacb0fdd) (w 0x1fba029c3d700a6 0x9442441f792b6 0xcc3f840259072 0x1fc210cc7f30fde)) (q (w 0x5143f84233809a 0x12442018764846b 0x122441480eb032e 0x7ec423419789be) (w 0x116c0cbc267032e 0x7b60f6801c8487 0x212c32e836911c1 0x2442f281730332))) (q (q (w 0xaac185821f04e6 0x125c08c424581c6 0x38c13980910332 0x4661fa81e08123) (w 0x214c12280110122 0x90c0cb882b08be 0x1c52048c19708ba 0x151c399801d0202)) (q (w 0x40629c85410a9a 0x87a0ccc3f504e5 0xc5a122c2ab0616 0x117439a80d5062a) (w 0x4408c81970122 0x1cd406a828d048a 0x65c048845d1056 0xb2c19e40918486)))))) (q (q (q (q (q (w 0x1c42541198a82 0x15342a3884d003a 0x17a410f40078a82 0x78400842458ba6) (w 0x420f0c30b07ea 0xd22133c2ab092e 0x72146c82b03c2 0x2ae421d42a784f2)) (q (w 0x87c0ee80bf02e6 0x14fc425421f84ce 0x87c3b381690606 0xaf413e85c90b96) (w 0x7416581ab0232 0x117c429831911be 0x74c12e8942843f 0xc0c08b817300be))) (q (q (w 0x42159c10901be 0xacc3b38497060a 0xab42a7803a856b 0x71c04d403b8562) (w 0x5f424a82bd083e 0xda457688c70b96 0x9cc05f803b1096 0xb2c1598767056a)) (q (w 0x213418c884f007e 0x117c4298007043e 0x7c201dc82b051a 0xec00e806f037a) (w 0x1c146821f109a 0xee415845f10a6 0x14dc02e81150489 0x26e084860b0726)))) (q (q (q (w 0x1bc00e82cb1569 0x64400e417d80be 0xdf446381191096 0x5f408b805d017e) (w 0x9f40ee405d82e6 0xb2c0d58267057a 0x6e406f801d0ece 0x26c426805d04e6)) (q (w 0x245412c82570496 0xa3418c81090076 0x20ac22f8853000e 0x65c12180910fe6) (w 0x1174121882b03c2 0x122441c4007832e 0x100c1a183448077 0x1224029878307ea))) (q (q (w 0x45401d862b112a 0x65c130825d08b6 0x116c1eb403b800e 0x24606f819880bb) (w 0xb2c0e9817300ba 0x65c01d805f003a 0xee00e854d000e 0x176315845b031d)) (q (w 0x17204dc4910eb9 0xee00381970076 0xf5a02ec26d01f9 0x3f600380df01ca) (w 0xb3a08cc45b0fdd 0x1e0c38b889500ba 0x45c08381030212 0x122400e811908b6))))) (q (q (q (q (w 0x1c0cb803b01fa 0x1760fd80108077 0x37c0b3403b8076 0xd1418c8a9881fb) (w 0xfd407e88390f06 0x7ec00880530912 0x137c01d80eb04f2 0x22a01dc261000e)) (q (w 0x22543fe408b8c0a 0x3f40fd87910022 0x122c41a40fd8116 0x3f43b884df01d6) (w 0xec0cb808b10fa 0xa2c3b7408b800e 0x5a4075c34f0692 0x116c41a85d50122))) (q (q (w 0xec42f8007032e 0x3f624887708123 0x244185801107ea 0x10da048c03b000e) (w 0x20d400384f50916 0x65c045809108b6 0x9840cb845f0076 0x20ac2538782800f)) (q (w 0x1fcc4d287868077 0x2464d287828117 0x10fc01983990432 0x144c41a410989be) (w 0x12e4003843f0212 0x27c00882610456 0x42621f8bec813f 0x4243c382550fe5)))) (q (q (q (w 0xa2c46283450632 0x3ae075822a8213 0x10d425c81090175 0x4438580eb08d2) (w 0x9cc003843f03f6 0x22c42b40eb84c2 0x9543f7408b800e 0xa2c04f41098f06)) (q (w 0x9cc07584c111de 0x3ae0198512813f 0x1c08482611071 0xcc13085128213) (w 0x1c21f84670212 0x3aa084c4c108c6 0x1ebc04840eb887e 0x924136852a8123))) (q (q (w 0x2fbc14a4119813e 0xc2c00883f50116 0x42408c8261000e 0x23141a68319013e) (w 0x277a045c09f0492 0x1fbc260878301f2 0x22c07280070066 0x22c072843f03ea)) (q (w 0x119c43e409f800e 0x3aa084c261013e 0x1c23388e70982 0x424321809f0116) (w 0x235c248805c813f 0x27c04580e51056 0x4261eb80e880bb 0x37c08483ed0ecd))))))))) (q (q (q (q (q (q (q (q (w 0x174084c08b01ca 0x2202ec007013e 0x216204fc87d01ee 0x240c0f58191037a) (w 0x74037805d04f2 0x38c2a3854d0202 0x35629c808b01aa 0x38e00380330211)) (q (w 0x1dc2037c06f0039 0x22c06f80e307da 0x26941cc40e3800e 0x10fc26082610f06) (w 0x1fbc06a80a50022 0x38c41780e7000e 0x11a402e808b01ca 0x22c0728007087e))) (q (q (w 0x20bc1f6876a814b 0x39402e80a50186 0x176003808b01be 0x30c23384891099) (w 0x29647986d48117 0x9fc00e83411251 0x1e1c3b380f90526 0x29419d846700ba)) (q (w 0x22c244849707d6 0x22e2448619083a 0x22c06186451001 0x22c4bf40a58c32) (w 0x119c225408b8216 0x22e045810b014a 0x22c052c45f0131 0xc944ac408b8c1e)))) (q (q (q (w 0x22c07480a481ab 0x11941b1408b8c1e 0x77c00e40a588be 0x1e0c01d88b681bf) (w 0xfbc41680df0192 0x39c3f7804d070a 0x117c04c80a508ca 0x26a204cc08b0c1e)) (q (w 0x220c2dc86ff0632 0x20ac5d084a50b26 0x1584233827916e6 0x22c04c862b03ae) (w 0x22c5b940a58c1e 0x13d405280de8193 0x3243f7860f01ce 0x15145eb40a58116))) (q (q (w 0x242071c4a501bf 0x38c00e82dd04f2 0x176c41c84671056 0x20b43b085350be2) (w 0x39c04c80c9014a 0x119404587ef0c1e 0x303c14c81fc8117 0x141c42b857717d6)) (q (w 0xdf41c2884d0e9a 0x5cc164884f0ebe 0x2132048c17b1096 0x56c42b8a850d26) (w 0x36c0e389270632 0x127407986610dc6 0x17ec0488449089a 0x1d7c0bc817b1096))))) (q (q (q (q (w 0xd5c2a6882b109e 0x5aa04cc2c904fe 0x1d7c0d58929152a 0xe5c47d896e814b) (w 0x3262a7874d0b3a 0x241dc88fd0931 0x39642786c10e12 0x292418c88110f0d)) (q (w 0x1e7a073c8fb0696 0x17341df80f78af2 0xdc40a784410792 0x215c072861506fe) (w 0x1cac052884d01ce 0xd436082eb0d76 0x232c05b89210c3a 0xd5c2a6884f0ebe))) (q (q (w 0x296164827f0d1e 0x249c0ad80c910ad 0x290406d884d038e 0x17ec33080910dc6) (w 0x26442585c7084a 0xd5c052817902f6 0x1d7c21f80091056 0x1534164827f109e)) (q (w 0x153c4c08ba68123 0x3bc2b840998666 0x19fc52480d10f0e 0x187425e82f50cd6) (w 0x9fc5d9817b109e 0x1b32052c85105d6 0x167430489570d4a 0x2dc34780a481cb)))) (q (q (q (w 0x1534164827f036e 0x2960bd80c310a6 0x134c1f885e105cd 0x155c1e88ba701cf) (w 0xfdc47d898b0046 0x29400340238b3a 0x10fc00e86070fe6 0x26442580e510aa)) (q (w 0x16741fb802311f6 0x214c408805c800f 0xcec3c383190186 0x8e3f980071076) (w 0x2d9204cc0070191 0x8b41a340a581f2 0x23ec1d783f30b76 0x16740118a8507b2))) (q (q (w 0x30c4298099000e 0x26447a84dc8133 0x195c3128a8511f6 0x1c2ce86070046) (w 0x2663d8801c8047 0x30e26a84cf174d 0x2c9a072c2750461 0x9c23941018b12)) (q (w 0x4661fe87f08213 0x1c520a7c55d1191 0x116c38b40998132 0x266370872f0132) (w 0x1cba0adc04d0e61 0x207c056816788b6 0x2a6a0b4c7270116 0x1764309806b0cbe)))))) (q (q (q (q (q (w 0xeec0b4871d0202 0x80c1db83b10e4e 0x93c0cd825f0e5a 0x53c2fa85810a22) (w 0x406393835b06c2 0x26608080990e4d 0x1c5c13c88a500ed 0x1de04c872702d2)) (q (w 0x1c9c03b815b0e69 0x1dc22f880880ef 0x1c9c1dd81690e3a 0x1f203bc3b70762) (w 0x1314061407d81d2 0x30e08187208133 0x932080c415098d 0x15a448c41038c12))) (q (q (w 0x56e2b38aa8829f 0x4ea043c257010d 0x8ec049413b85be 0x5a616389048127) (w 0xc20bec46b1201 0xe2c0c240318912 0x6460bc873a830b 0xcda09ac5410269)) (q (w 0xb1c1ca41978ebe 0x6de137801c8333 0x720dcc2650039 0x154c00e41c784ee) (w 0x75e2ab801c83a7 0x7203ac0750039 0x6ec00e407380e6 0x6f60de801c8377)))) (q (q (q (w 0x720c6c18d0039 0x79400e41938326 0x77e0f1801c83bb 0x6fa00ec1eb0039) (w 0x70c0cd41bf8386 0x1de03b805c8337 0xc6c0a8832112c9 0x2564050868f0296)) (q (w 0x5460d582cb04fe 0x70e179849f17d5 0x66a0f0c48900ed 0x66e28785090452) (w 0x1720f1c2a70039 0x171432541e5859a 0x18bc1c741eb8b2e 0x25845af891d0536))) (q (q (w 0x18742bd845b0e5e 0xb340bd88250eae 0x13b403b871106a2 0x206c248810883e3) (w 0x98a0fac2c91242 0xbd400d81fb854e 0x26dc0b341fd80ee 0x87e248878e8407)) (q (w 0x7d410142298166 0x206c49081830452 0x13b4164827f0c42 0x7d603b84350a82) (w 0x1cd40f8873103fa 0x128c59241f180ba 0x1a3c2e08a61040e 0x1f8c06f895902a2))))) (q (q (q (q (w 0x10cc1c28a410356 0x546164827f0a82 0x10f20fec4090749 0x1cd4248801b01c2) (w 0xd6c2fd835f08c6 0x2e4399420380ee 0x2e61ae836103e2 0x8a61ad85cf0879)) (q (w 0x2e84324865f0e5d 0xd84114852d0b26 0x1dc30a835d06be 0xbbc0be88ec8453) (w 0xedc1d8871106a2 0x151c56b81eb0086 0x1dc30a8c0709da 0x80c38a81f10e5a))) (q (q (w 0x7d4398404389be 0x80c38a87330086 0x6c07082288087 0x75c05c872d0922) (w 0x137c10187150086 0x118c39a401b80ee 0xdc200dc01b0087 0x87c39a40b99582)) (q (w 0xa0c231802905aa 0x2ff43ea82a30b96 0x5f621a807702f6 0xd4439880e302a1) (w 0x66c2a787330e22 0x6c1b0835b0bf6 0x10e021816700ee 0x10c38a86a70e61)))) (q (q (q (w 0x9440df41518036 0x23ec29b834b03d7 0xd8439686730c0e 0x7c61dd83b106ba) (w 0x118431981ef1789 0x1ccc0f880711742 0x187417582f302a2 0x1dc231873502fa)) (q (w 0x5ec0b3854d059a 0x17400d80430e2a 0x10602081968037 0x10e00d81e10e2d) (w 0x10c39a845d0739 0x6c1d883bb076e 0x6c045881e8037 0x10fc02683d88037))) (q (q (w 0x14dc0df81d68087 0xb9c2ce85e10a5a 0x5460dc820c80ef 0x152c1b485e70fa9) (w 0x1fc444987f682cf 0x786164805c82fb 0x187414e8027030d 0x1a8c35b82ef0502)) (q (w 0x7be0668b76830f 0x7c6076852f0fe5 0xa3a0fac2eb0285 0x71c0f641298252) (w 0x13c40c9895283db 0x7c43c3419383a6 0x80e2ca810483e3 0x48c092855b0035))))))) (q (q (q (q (q (q (w 0x27fa0aec15902ba 0x2241c281350856 0xf6442a87f30592 0x1740458853087e) (w 0x87e04588530a82 0xc7417784751671 0x8a613f8615160a 0x2154048c0910fe5)) (q (w 0x10fc045885307b2 0x83404a81548457 0x2f409f85df0db2 0x1cd421681230252) (w 0x1d9c070811700de 0xa94357811f000a 0x8ac0e98193030e 0x213c405808901ae))) (q (q (w 0x78412a87870c2a 0x10fc1ec88550fe6 0x13c427a808b10a6 0x20ac2fd821f109a) (w 0x8a4237400580ba 0x22406b81211662 0x1420e828900ba 0x1854427880b09ea)) (q (w 0x21543f981e1043e 0x22c429843f07b2 0x60c1b68502800b 0x14425811f0cda) (w 0x1ac435f821f1016 0x18540f080d70d76 0x21543f98089109e 0x10fc045885307b2)))) (q (q (q (w 0x29ec4cd86d6812b 0x2543d1817b14ae 0x35c2a38beb05ea 0x202c044884f0c2a) (w 0x78412a80051096 0x1fcc21f83d910aa 0xdc204ac08b10a6 0x1cac30a85791336)) (q (w 0x5441a2411f8d82 0x1cd418c812500fe 0x38439b81f5028e 0x1d9c01f804706ae) (w 0xbac17a882b012a 0x213c08f8beb020a 0x224002884b0f0e 0x202c30a80d704fe))) (q (q (w 0x21540f08255043e 0x10fc045885307b2 0x60c535403f8fe6 0x113c0b58547124a) (w 0xa2425a81e70b8e 0x212c42786bb007e 0x35c13f8089000a 0x1fcc40581e10c2a)) (q (w 0x22c42983d910aa 0x11c59c4005887e 0xc7417784b508ea 0x202c13f8005160a) (w 0x1fcc0f08615109e 0x214c21f83d910aa 0x45a002c05d0116 0x8c42b403f80ea))))) (q (q (q (q (w 0xa4465407f800a 0x1adc2b940298056 0x206417781908057 0xbbc39440959196) (w 0x2154048805c823f 0x22c429843f07b2 0x10ac519844e8123 0x1442b82bf0632)) (q (w 0x22c429827f03c2 0x1fc426838500ba 0x1e1c15388f48243 0x2443f9812101f2) (w 0x214c2a0800510ae 0x1603f884d0116 0x22e456985c5117d 0x185427689a10c96))) (q (q (w 0x15ec0c084fe80ff 0x215c003884c8123 0x486002883a800f 0x1b0a094c2a71149) (w 0x18ec49781cf00c2 0xbc417680350182 0x238c0bd8bb3016e 0xba030c27f10ea)) (q (w 0x9ac50e413f8c12 0x20ac065876705fe 0x174175881b08b6 0x18242b740cb8fe6) (w 0x5e454a88ca82a3 0x25643478183832e 0x3d4164827f0356 0x5443c381fb01de)))) (q (q (q (w 0x10fc011884d109e 0x1d9c13484168327 0xa9c1a341938326 0x64c44f88d10632) (w 0x174011884d0592 0x32e42a80cb0fe6 0xaac30f85870c6d 0x78609f825e8327)) (q (w 0x1240ba80ef032d 0x9740d282f7039a 0x6ac2db85bf0b26 0x1fd2024c2c912b2) (w 0x65e166885911a6 0x7d62c183cf0a21 0x1a4c106c49d01bd 0xcec542421f870a))) (q (q (w 0x9c2114c79314da 0x140c3ea821b08da 0x2184505817b07ca 0xf044c0854d0a9e) (w 0x208454284d3013a 0xfdc47d827f059a 0x8ae21a83630b3a 0x19c428183cb0cf1)) (q (w 0x249c06680c50352 0x282c50d817b07ca 0x83c0df81d510c2 0x8ac18c86cd0672) (w 0x17416688210452 0x6fe21a83630ffe 0x10540e780690ea1 0x160c0fa85bb02e6)))))) (q (q (q (q (q (w 0x17442f084d3013a 0x222c1fb86570cb6 0x1a5402441f58c12 0x1e4c1a585b10b66) (w 0x2740a882ff0b06 0xdf424586910ee6 0x168c29185270b8e 0x3b40fa85930b4a)) (q (w 0x249c430831911a2 0x21ac2a181ab02d2 0x17416687ff037e 0xd8c30480e910e6) (w 0xb244904049886a 0x6fe187834e813b 0x740ee8073033d 0x1464474419f8342))) (q (q (w 0x4a40e442298b02 0xcac3ba422d926a 0x8a2118c2eb0622 0x76a114c2fb0a9e) (w 0x25320edc1d70376 0x6400d423b8356 0x1fba009c013002e 0x20443c14017809a)) (q (w 0x260420680128033 0xc040eb82a714e2 0x15c3a142438b3a 0x226430380770a6e) (w 0x130c17385e10b3a 0x10442c585ba80af 0x15e02b83910026 0x6a03bc1a10141)))) (q (q (q (w 0xfa037c06f00e6 0x243f8403f817e 0x10e402242458fde 0xc843674045818a) (w 0x6c444842498636 0x7da0d8c38901ea 0x92e3f982a704c6 0x9363b981e10ed1)) (q (w 0xbac09f832b0ee5 0x17412582c9069e 0x1224125c2a704c6 0x21342a080ca849f) (w 0x92e125862b049e 0x93e3c981e10f11 0xd3a125c45d0495 0x3045d4413f827e))) (q (q (w 0x20dc59e847d018e 0x6c4255848f027e 0x23d43b1878302be 0x1504401883104c6) (w 0x20bc3f782c9054e 0x117402e824b1056 0x98c248832e827f 0x2407482a7000a)) (q (w 0x82a125c13f0522 0x22dc0d98b0f0846 0xec0af84ab1102 0x98c47a87630f06) (w 0xe1441588031062 0x20bc41482a70a82 0x1fba01dc13f0496 0xd3447a83190032))))) (q (q (q (q (w 0xec00582a70066 0x4a00cc05d027e 0x71c1a2403b899a 0x47c1798470827f) (w 0x82e164881b1196 0x16741fb80e70025 0x8c4c081cb088e 0x64153859d03ae)) (q (w 0x4a073c0190486 0x92e334819307ee 0x75c0dc81bb0039 0x103c3cc8b7684a3) (w 0x228425380a50642 0x28422b897084af 0x20da0dec1a1037a 0xa9c0e58263032a))) (q (q (w 0x39c00c81d71056 0x1962073c0190486 0xc64076837d1732 0x18244ac88d10d26) (w 0x72e02c87ec832b 0x59e0b380bf07c9 0x17320e7c063039d 0xd2121c2870842)) (q (w 0x966165827f016e 0x23440d580ef0305 0x9fc165846d12b2 0x5e00b88368307) (w 0x9fc1ab878f0129 0x2cd4426425d859a 0x1534073426190aa 0x4c150875c84cb)))) (q (q (q (w 0x19a4133c4cd0916 0x1ffc0748291144e 0x9b618c826b8fe6 0x32c41d426f8912) (w 0x150c139c00904e3 0x18ac1378023109a 0x1e2a136c0e704da 0x18ea137c86b1472)) (q (w 0x64c01d4275818a 0x1aea01dca270cd2 0xc8418d846d0396 0x216a0c9c27f0ebe) (w 0x93a0e5c87303c2 0xcac0c9824d02a2 0x72c07382390596 0x9220a8c0e90522))) (q (q (w 0x13ac08141938916 0x5441758193049e 0x40e07482910396 0x24bc1688a5d04e9) (w 0x40c471817b0f46 0x8e413282cb0ebe 0x21820a8c0e704da 0x64e07388ff002a)) (q (w 0x4c0c983690435 0x73426984cd05d6 0x83c0ba8a01013a 0x9b407382cb02a2) (w 0x3a414882650c12 0xec00841518632 0x3a414881510327 0x2bc16041518632)))))))) (q (q (q (q (q (q (w 0x12240a840af850e 0x212c017825e82a3 0x20ec01d81690c12 0x39c074885504c2) (w 0x994139402f909e 0x9b40a8802f0c56 0x1174148403b8632 0xec0e5c03302a3)) (q (w 0x18ac24480ca8077 0x2e6a126c26b039b 0xb0c2c9837d01da 0x18240d5823b067a) (w 0x6ac532865a8357 0x122c3b541ab944e 0x29b211dc86b0542 0x256411d8b350456))) (q (q (w 0x134c009864301ce 0xbc0d58193099a 0x1a0d5c0e70596 0x93e02e89590912) (w 0x39c321824d0356 0x1a9439f424d8076 0x97e3ff866904ce 0x7360e682618fe6)) (q (w 0x16e0ea805b03d5 0x21ac0f087b1032d 0x1220cbc0e712b2 0x246c44c84590726) (w 0x227c07681970b3a 0x126321860901ce 0x1720cbc24b0021 0x59c43040498092)))) (q (q (q (w 0xf4c273837b0d4a 0x162c2dd83ff082a 0x8ec02d86cd1116 0x39c165860912b2) (w 0x13343298013032e 0x12424e84d709a6 0xec321824f0093 0x59e0e680e7049a)) (q (w 0x32c0cbc9590611 0x9340e68167000e 0xa4401d80e70c86 0x97c148403b8012) (w 0x32e3f984890012 0x2414880490355 0x59e13f868e8093 0x153401d800902a1))) (q (q (w 0x994065403b81ce 0x216c0e288648197 0x40a0a8c5670ad2 0x39c165803b025a) (w 0x148c2e480110207 0x21ac00a81f50b26 0x39c16584f503c2 0x12418c80090522)) (q (w 0x84c124412d8196 0x5a4471848b04de 0x32c01d827f0206 0x5440c9831901ce) (w 0xec0248319025a 0x2414880e70196 0x215418c81968077 0x32c01d884d005e))))) (q (q (q (q (w 0x1224138402f81ce 0x1534004802f0c56 0x984148402f81ce 0x8ac008403b8012) (w 0xc6459a865b14da 0x167432180490522 0x39c01d8009005e 0x46244802f0046)) (q (w 0x2400880071075 0x153401785150c86 0xc0402b400781ce 0x1a008c2010b3a) (w 0x4439f40078396 0x2b140ca40118986 0x794418805d0306 0xb3c107843f0a86))) (q (q (w 0x8e00380e70c86 0x1fbc011821f1051 0x39c0f2882f0a86 0xa41d14023800e) (w 0x14dc24d801f06fa 0x68407788e30f46 0x249c44f882d0f06 0x178418c805b0676)) (q (w 0x2354173865b106e 0x181c07381e51062 0x1c02e87ef0b3a 0x2dfc20a8744805f) (w 0x134c009858b0b76 0x23ec321849d158a 0xba01dc59d07ee 0x1fbc167803b0a9a)))) (q (q (q (w 0x8c41580e70c86 0xcec45d402f800e 0xf6c476403b8632 0x29426e83fb047a) (w 0x52407c881101ba 0x3244164049893a 0x23ec52482eb11c6 0x1243c1405780ba)) (q (w 0x18940b3848d00ae 0x2cd45428455106e 0x200c418805d0076 0x167441580e703ca) (w 0x1c01788290046 0x238a017c0070fde 0x1fbc02e803b1266 0x44064882d1052))) (q (q (w 0x794017802311f6 0x116c003c0e7000e 0x7cc0ad8c0e8023 0xbe0e488388047) (w 0x21fa01dc51b0485 0x12600884890252 0x6d202bc0111072 0x23644c780470076)) (q (w 0x2c6c0fc861b05a6 0x232c40d821705f2 0xee164875f04fe 0x11401d81290ffd) (w 0xeb434586b10da2 0x4bc21f8ac31582 0x12a4243847b0ebe 0x21ca052c489095a)))))) (q (q (q (q (q (w 0x138424480a50252 0x17b440d40a580ae 0x4f41a740cb9196 0x1fac03c806d022e) (w 0xa9c094875100ea 0x100401884e707fe 0x2941aa84e70812 0xa12036c75f0022)) (q (w 0x23b444f80b505de 0xeb406b8b1b0d2e 0x123430a82c90112 0x12b409488370fde) (w 0x1d7c09784a90942 0x4f408b40a59062 0x220c18c80c3027e 0x2ac03c8129106e))) (q (q (w 0x10243a28075038e 0x1b405284e707fe 0x8b443f405780ae 0x1b60088775092e) (w 0xf5c245803b0eb9 0x1acc1d684ad008a 0x1b2434686ef0da2 0x121c3af84a10952)) (q (w 0x1e629e877c8077 0x1b421f84e10075 0x23c439403b80ae 0x1db432582690632) (w 0xec2b685690ff2 0x4e201dc05700da 0x1dcc036c075038e 0x102420080310e72)))) (q (q (q (w 0xd54273848b07fe 0x15c008875f0076 0x12b429e87828063 0x4441c8491106e) (w 0x1b43a2403b8ec6 0xec27383ff0812 0xc43b18491106e 0x48c037403180ae)) (q (w 0xbe201dc9cd0286 0x11440d88cb042e 0x81c32740458da6 0x1b606580578646) (w 0x32a052c129031d 0x76402380ef03de 0xc9405182070b2a 0x2ae58282c91486))) (q (q (w 0x3fa05ac1290f25 0x2ddc00680a10d1a 0x10e41cf83810706 0x15c06580c5019a) (w 0x2c1402287a50156 0x138c2448355014a 0x4bc008843f09ca 0x3601880490ebe)) (q (w 0x32c51780471705 0x2961648489064a 0x138c2448b0500d9 0x1d14076803e80db) (w 0x22140b080a30196 0x15c58282c91062 0xc4405f803a807f 0x20c409788370196))))) (w 0x77 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,15033172055),(3,17114497145),(4,66527433515093),(5,1013427578130604118),(6,4361242998816569142752942339039272),(7,609136625549371947773022814341),(8,17114521721),(9,14631420108),(10,77078319190838247581622311),(11,123709286219860),(12,1148544363044741160),(13,9798992004),(14,1044931881714384936),(17,309515236287600690278674423861),(18,1144053407936053374),(20,544973491754409989),(21,38085074311363110877102110),(22,69825498406943),(23,1144030864054665313),(24,532378294425733587081711910944),(25,123703179010133),(26,2454434025279486026121456887504902),(27,14228693133),(29,2397618694710782005110785790328420152096702504),(30,140204713083111),(31,2364051874593182952478749178146466102453198876),(32,2150148362716445149295238034038788),(33,1139477232621379639),(34,556722557771019071684759790294731988574236),(35,4464391319804625461255),(36,64985555649445542952083496),(37,3468379729814993911815),(38,16980385847),(39,139654957113470),(41,138552693456993),(42,117661570228367),(43,4686017981957875867695),(44,14647097636781151133702),(45,1148544913941979177),(46,52),(48,20106723629186895638261836309976129565),(53,12752224442),(54,21103948867120189250289727384859148308),(55,9799016488),(56,572025878663061551),(57,9195003944),(58,9731907624),(59,752167661915774998),(60,16978984990),(62,68177841971287),(63,172884213733463819398723349341585698930732),(65,614080526102013751624501198968),(66,8080390062947131588740),(67,7047444451863477420164),(68,4686036011199792324653),(69,249),(71,2072766),(72,4612154448320548741165),(73,572014334193311791),(74,170161290184056315065168550072900196139026),(75,262472306053440095837630251038),(76,1004420928095117408),(77,85770296369206),(78,544968543952085028),(79,9372063008604333727829),(80,544965795038674966),(81,4685896363877215756310),(82,95043736254008485511713339904959229125990928634601500),(83,56630687481875),(84,123709420413014),(85,95044010452833326204365864959950179240778787465715740),(86,139102516093015),(87,252231818252820499),(88,1139536064412590180),(90,711655061109145630),(91,31434137593042084462665764),(92,67299590962999948704284397254835011650),(93,139649050722388),(100,140203236565206),(101,2515318404380988484423327835979796),(103,499956738612125764),(105,9150548896857805537302),(106,4685936895723972141087),(107,4686022464666782310447),(109,97926828761958441661038596),(110,3209999211993493839903),(111,463922444504588329),(113,4685936918815998140457),(114,1062952877763625100),(116,8322211925),(117,9372063005857702142037),(120,1026906485068472348),(123,37782769240630391422230569),(126,1116978477884440673),(128,112710479126664),(130,309517049491862665987245850668),(132,3099219652964123844614),(133,6510272597),(134,74357461301979076927676551),(135,138552894521440),(136,15099961385),(137,468427693399597064),(140,139102583201846),(141,36874525164759746403885085),(142,2474706541639984282934696663859250),(143,562982392772861972),(144,15034138720),(148,16979828776),(149,6936768475076586381399),(153,1116980128896811128),(154,2576175541247685173355515883216940),(155,544965795038634013),(157,6973585418524692717709),(162,117656200593463),(167,33551455035463848864268334),(169,262470492369517728868474404903),(173,32946918338680239438708780),(174,67102393526066486445260932),(179,4611938250246647554089),(181,14647106643980540108804),(182,1556541),(183,11812511903),(184,144297005566901784471458764106455837065232),(187,16980099246),(190,1035945568348061718),(194,572025879065714767),(195,7971296491285151642513128854749224),(196,232759024621528827622867386372),(197,2072639),(198,125905692565544),(200,2150150837085366486082543937691666),(204,2535563660369472862852026797801476),(205,604184865318429929678664278057),(206,1139537163924217958),(207,70126110045674199662788647),(210,4058752127206894788649),(216,3837386668883222716423),(217,727940178971566247381821734952),(219,11879686184),(220,11879702568),(221,127005338427432),(222,4685650137872013664187613551435816),(223,16979984557),(224,15436669071),(225,314474552747524545036884975624),(227,11879456808),(231,3837174991453258285063),(233,128108608659496),(235,15638257704),(236,4685896367175817945126),(237,1108012517094187048),(238,1044931881714614312),(239,792724804889280552),(241,127554490007592),(243,69827377619015),(244,5030587289350263811487800436637816),(246,1044925283235332136),(248,67705675749659896844124213),(251,116558702321718),(253,17114046504),(254,468427692258238472),(255,1806001728584532012),(257,21104030009140724997137260629367046188),(258,123315045764138898188501058),(259,544996581498593327),(260,752135226389880885),(261,20771641868174865869614831122021253124),(262,1004359347591372841),(264,69827377635407),(266,314474553374930016325123514406),(268,963886876610789430),(269,468429891147636781),(270,572025879132758024),(271,77072858387118535607771177),(272,123159665344633),(273,125351507066965),(274,1144031413340717084),(275,117655865131094),(276,16980435173),(279,436900846203306001),(280,628950011488500565092317192245),(281,139103322161238),(282,14362329174),(284,4464494902046164852741),(287,97926828761958442332684358),(290,963886876610854966),(296,127005338173480),(297,3837386668883222863919),(298,69824827285535),(299,16949624555410747769517535490497306628),(300,20106723629176317131498320186482860038),(301,53332622827552),(302,1393961289187789402338502962178493801658728452),(305,17114202269),(317,13429792668053326438441),(322,571990141984759834),(331,8275485593014081778220100504617026),(336,16980222109),(339,1450024),(340,1134992872098414645),(343,1002769819828112259811612655682),(347,2576175535806227546357594954498079),(354,218259904036963),(362,31435281412775142526058503),(363,4612235488371809861677),(364,144297005566904261862805316873531551170626),(367,105016045330589),(368,468430990793498671),(370,95044010285575015621125681393510190735189087783059477),(372,9113547359708362563741),(381,16980418737),(383,12685000861),(405,3136216739298283003933),(406,6973252096620554002461),(407,1035913684323213340),(408,105011816611870),(409,127008962699471),(415,4685941425714630418487),(427,3209985700644520271879),(428,3689794720588882346055),(433,138552828133500),(434,172884214037704913400008563384017880539189),(437,38387232159433359519793199),(439,21103644531929143198848045331077283846),(440,13503588686185123004494),(441,11953940565911115702276),(442,1031444175731146949),(444,1148535015585603741),(454,932349587141902486),(455,549493036447866899),(459,1148544913942167758),(460,9371959417022582866041),(461,21104030006664844438919634463823945772),(464,53332153065504),(468,8486515701484524347494),(473,4612235503215418187821),(476,6979952710),(478,13503588675189469765710),(481,38388006931717495716503634),(482,12617875615),(486,314474553005986137548154847276),(490,97317450653844),(491,116558702551137),(492,1139533865389334624),(495,123314344715804304164274193),(496,2150192940043835355005619037085725),(497,1139528367697264668),(498,454910295165706260),(509,53332421566486),(517,126451958226998),(521,212951378718400715111855800341),(524,400217923933899419159358254057230923112452),(527,32039670540121858879045636),(532,14757823148216879308818),(537,468430991934283783),(552,9150233644883486949407),(560,4095636594410358423596),(566,2066283061725517570055),(571,628941247698974383220349649038),(572,1139531116677685405),(578,309517049233599217014361079812),(597,53331615809567),(599,860254052972666902),(600,1008892638194090080),(606,4612154448319676391460),(607,11811676221),(628,551278538441917069414191843611657147613216),(631,14610384314611207356482),(633,140200350531743),(635,2555846071786624006220452909531158),(637,860279341807231029),(642,1026879545892315177),(646,1062977070777794724),(651,963839047854899285),(656,4464607518428148318249),(658,117662039146582),(660,139104597434599),(664,1071984270166769830),(669,3099219652963989602310),(670,2072735),(687,454893802491289620),(696,6936768436039225589782),(716,1648378493358686254),(717,53332622417937),(746,1116978477548707925),(782,562982392772861988),(784,31435871780643096209276935),(785,66527634972742),(787,67625804152854),(788,16980418717),(790,1302685),(797,2150098843603716459575852614696964),(803,571987392802971689),(813,140203706269886),(816,1751936540138848260),(818,16980541614),(819,1787965337157812228),(822,1823994134176776196),(823,468427692124217361),(824,1842008532686258180),(832,3252501),(834,574473998380409084107030986807),(839,4611938249146934599721),(842,46734747541509),(847,3318049),(854,1148553159809163421),(856,3252519),(859,1769972931565568044),(861,1783483730447679532),(862,14499618272979467206722),(863,1819512527466643500),(864,1842030525603495980),(865,3910970979345934680080),(866,8191340761509711290518),(875,232759024621416237632183123972),(876,12819202207),(882,3252549),(883,3318085),(887,14942340130748496445506),(888,14647120165776485146642),(890,1144053406190518372),(894,11812462749),(901,1540255),(903,14905446626656480772125),(923,959370085394522259),(928,123315045764145495258267714),(933,1148544913472061599),(934,140203236565190),(943,67),(955,140204712829116),(960,83021986971678),(967,3099179116718851145732),(972,51682885427219),(976,4686022491057880162372),(978,15053020599039514230850),(980,69825901322327),(982,4464575992129231691817),(984,9334597492382986838057),(985,16980091054),(1002,31435797858561011640344617),(1021,11327819770381442509541805058016730126481459658758),(1026,15101313229),(1028,1117012568181407864),(1034,4686017978109585170463),(1035,262463237855265752723526688774),(1037,544968543952085012),(1049,139104596779069),(1070,139103724937380),(1075,16979984551),(1088,56631157776466),(1089,69827377741886),(1090,572025878461472799),(1095,108313439240333),(1097,56631157776406),(1098,572025878662799391),(1099,17114456223),(1103,544969643463712790),(1104,3210012722792375951391),(1108,139102516404381),(1110,631406847849362325410199158806),(1111,1112523262674894996),(1115,423386198426705951),(1118,51682885673030),(1121,104465417224349),(1122,1523889),(1125,544965795038658580),(1126,468429893093924934),(1128,3800281511003427250198),(1134,252231819058339855),(1137,454896551404675113),(1140,16980418748),(1141,139104663568468),(1142,262470492037476332793191841836),(1144,1135033558257049705),(1146,17114202271),(1149,17114652849),(1150,6107619398),(1156,3800484173536549052457),(1161,572008835561537558),(1166,2150190453584585897409895756611588),(1168,270246767659229220),(1169,572010484829143110),(1171,279253966913970214),(1172,3800281511003225923606),(1183,103365905580191),(1188,125350030385206),(1194,1139547059529613432),(1196,463904850171043881),(1202,2535563673064706714421764238442528),(1203,999903581552361495),(1205,63475173286816934754680979),(1206,1134993975838171159),(1207,1071984268556165296),(1209,986391683158745236),(1229,2576128491667288936085707345477676),(1232,314470321470415540720478142508),(1233,468430992404308006),(1234,572025877991710751),(1239,463926292661051433),(1249,495453140528414807),(1254,118208171507848),(1259,495453140528324646),(1276,1117009264210018333),(1278,136343267483689),(1279,69827377872958),(1290,125352446599222),(1291,1026937271394050132),(1293,1135032458745421929),(1301,12617908287),(1302,7822131125818600448055),(1303,69825498669118),(1305,140200484135007),(1313,572017632325591071),(1316,140200350449823),(1318,16912310332),(1328,391843957598109715),(1343,8523702366),(1346,140203236507838),(1350,572024229395554336),(1354,3837174991453258162181),(1357,105011884277854),(1358,11878711312),(1376,122408425186410819356295234),(1384,8080520668436440973452),(1385,69827377872990),(1386,468427692862636064),(1387,563007134804754509),(1393,67102983763327300746215558),(1408,544991085618315332),(1410,69825297080375),(1421,2576128490155799620174094440783916),(1428,16980476061),(1436,1393962650317419330517230361919151664936402950),(1438,4612230984222426505236),(1439,10067443733),(1464,14295171158),(1470,1134986279256858705),(1471,53332622434321),(1472,139104060465309),(1475,1765472083670319150),(1477,1144031963700273247),(1488,572025879535558743),(1496,4685936896273862271023),(1502,16616688734915021052845882554951286790),(1510,119687567288493311217205314),(1512,3837174995301750185989),(1523,9076870068535266394151),(1527,572025878663061566),(1529,117661570228361),(1533,495453140528382039),(1534,3726512549656854413353),(1539,572024229798355023),(1543,68726724976693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x17c0eb81bd03c5 0x2b4c4d083a5105e 0x11f41b281e70112 0xfc3c1803b091a) (w 0x13942718b0500ae 0x20e44018831025e 0x3401887ef0022 0xee0088800801b)) (q (w 0x125c0af80790ffd 0xfe018800d0eba 0x1d5202bc011005d 0xe9c055805f139a) (w 0x11405f84390f4a 0xf5c3b68b0500da 0x1d7c09b84e509c6 0xc4006803f00ae))) (q (q (w 0x124429e8836807f 0xfc3b1815f0f06 0x1432006c031001a 0x16140c680e5006e) (w 0x12b43be8031927e 0xbfc1a283191106 0x182c27887ff03b6 0x285420582a70252)) (q (w 0xde01d800d0a72 0x124401fc2290ffd 0xdc50a840b0eba 0x2f9c0ec4037801a) (w 0x12b452183250b26 0x4a424488f0808b 0xbfc01880b480af 0x286c27881db008a)))) (q (q (q (w 0x122415385390252 0x3402480570c16 0xcba01bc0370592 0x17d433240498916) (w 0x1e615384be80af 0x13c40ed805700a5 0x14c24580f080a7 0xdc024860b0092)) (q (w 0xbfc0184037801a 0x13c40ed82a70063 0x20da024c82f0c16 0x1243b1849100ae) (w 0x1fbc16480450f06 0x20bc30584f103b6 0xdc41c8a170a82 0x36008800d0a72))) (q (q (w 0x1fdc3fa89490f59 0x122431487fe806f 0x1ec43fa4037806e 0xdc24487ff007e) (w 0x17042904037801a 0xfe60385950702 0xf94172821b0fa9 0x11623d848906d2)) (q (w 0x33a01bc03703ed 0x32c05284390802 0x121c2448a43005a 0x11c20f811c8093) (w 0x186c18e8a8d12b2 0x8e413f80cb00da 0x191c243847b0912 0x8c437a4053859a))))) (q (q (q (q (w 0x15e166887f0f62 0x5d433881a9039d 0x121c23d8b1b0f4a 0x18c02c869c80db) (w 0x100456a83a702ca 0x104c21c866f00da 0x1140248053018a 0x11616686470472)) (q (w 0x114111862910e5 0x4421f848900ae 0x4bc01b800d0ebe 0x4c092838c8093) (w 0xc4423c82a100d6 0x122c3b6804480a7 0x1d7c008843f005e 0xbe024800d006e))) (q (q (w 0x56c37383730f41 0x18745fe871f02f2 0xa0460782ef04f6 0x11f4246861503e6) (w 0x1cdc09d8140806f 0x1ff2022c0d90246 0x2dc441a4049809a 0x175402bc43f009b)) (q (w 0x122c02640598252 0x10fc47483110ee2 0x152c1b4850280c7 0x1dc4594857702f6) (w 0x18c42f80570916 0x15e429887b00b2 0x214c02b84890099 0x136045845d087e)))) (q (q (q (w 0x1aea02bc0450035 0x74202cc2ef05e6 0xe404340638d86 0xd3c08b81df0f66) (w 0xa9c03a8867011e 0x1ae471885e8073 0x48c22c81c102ad 0x1ba036c1070862)) (q (w 0x177408389cd12d6 0xbfc1e240878bbe 0x23e37e81b9036e 0x29607a80ef0ccd) (w 0x24e0d3809303a1 0x5da055c80503d1 0x1e4447a833b0372 0x2d625284a710fa))) (q (q (w 0x15623b83f900a9 0x21140c580b51225 0x34c43440c3809a 0x2d4061887d007a) (w 0x16e2061c04d108a 0xbec2c0854f0a52 0x2114449886900d6 0x211425287fd009a)) (q (w 0x27f446840cd809a 0x21f401e88690ffa 0x3a447580c3019a 0xf6026884510f6) (w 0x10f40a0830d111d 0x175c091842d0e6e 0x3f205ec123017a 0x9543fe40c38c5a)))))) (q (q (q (q (q (w 0x2114061879110fa 0x129c06940cd809a 0x3f2067c04d108a 0x33c43488fb04c6) (w 0x30e0618791019a 0x268a066c04d01a5 0x30c01e40cf8a8a 0x1e4401c8450807b)) (q (w 0x21ec05a853d0252 0x134422803d01da 0x1d421680bc816b 0x1dc4070811700de) (w 0x2d42448491106a 0x1ff205ac03d01da 0x1e44026884501f2 0x173205ac03d016a))) (q (q (w 0x9fc1d2844506b2 0x11f403488e30c2a 0x53c5d040c38812 0x20741ed864d0646) (w 0x18540268845094a 0xddc457800e81a7 0x2141ba400f8bf6 0x13c42fd800f0336)) (q (w 0x2340938154810b 0x3c0cd801b06ea 0x3e43c880ed01a6 0x42c41a85fb01c2) (w 0x1ff4026884510fa 0x1ac434854f09e2 0x15c042401b8ffa 0x14c442f8051001e)))) (q (q (q (w 0x3b429c854b01a6 0x38c43480f90f22 0x2114085883501c2 0x11400d400f809a) (w 0x168400780c30e9e 0x38c43480551186 0xf54246847d09be 0x12443b880e1022e)) (q (w 0x42c41a853d10f6 0x3e43c880ed10fa 0x129454d804d108a 0x1e4429e887b0c2a) (w 0x134422887d01f2 0x21a41068158801f 0x1c2c46288fb05c6 0x1e4400788f50676))) (q (q (w 0x13442280ed01f2 0x3e05a803d0ffa 0x2024040813302b9 0x2c6c1ed84db0106) (w 0x21f4437881d0632 0x11f42468883028e 0x3844b982f3094a 0x20d417582f50ee2)) (q (w 0x137c12a87910216 0x21ec026884510fa 0x3c12a87910a7a 0x1ff4026884510fa) (w 0x21ec3bb89548037 0x6c00782eb009a 0x13cc17486ac807b 0x127425387910676))))) (q (q (q (q (w 0x23ec06f8868808b 0x23ec2b840519492 0x1e4407c80cd10d2 0x27f413f804500a2) (w 0xbd43b881fb0ffa 0x134422801b007a 0x2922007c00f05d6 0x118c429401b87aa)) (q (w 0x1160fd80ea807b 0x1dc443d803d13f1 0x12600788530092 0xf404780451069) (w 0x214c02688450092 0x3c01e4045801e 0x1dc431680ea807b 0x3a40078853092e))) (q (q (w 0x134422803d106a 0xcec44b80aa8093 0x3140cc40518996 0x32442f817b07ca) (w 0x3a4437892910d2 0x4443fe827f0d2a 0x20d420e800f10a6 0x1140268845007a)) (q (w 0x1443c840458092 0x1dc402280ed01f2 0x20d407487fd092e 0x214c0268845007a) (w 0xa7a007c049001e 0x3a01ec29b102e 0x1b9406d400f8116 0xa7429d8920808b)))) (q (q (q (w 0x138416c404984fe 0x1461dc8ac0809b 0x156007802f0ec5 0x15e007802f1071) (w 0x1d92035c19d10d5 0x224a040c773015a 0x211a041c385115a 0x53444140858466)) (q (w 0x34414408b8296 0x2122046c00f1056 0x1c41c8857005e 0xec3f8408f801e) (w 0x21fc00888468077 0x3c017882e8157 0x3c0178836816b 0x1664250839a8187))) (q (q (w 0x18542468a8d06e2 0x10a41d583bc818b 0xbc3f740cd8de2 0x15a45d0884e81a7) (w 0x20ec008885681b3 0x37e213807e81b7 0x18a071c1190ffd 0x96c3774063923a)) (q (w 0x396247847f1582 0xe9c0f383670171 0x2e6204861503fa 0x3c40d82171195) (w 0x147c20282ae81cf 0x3fc1d183a70142 0x4014802101d3 0x150444a875f0006))))))) (q (q (q (q (q (q (w 0x37c33640eb801e 0x13b43108ad70b9a 0x1afc34480eb0416 0x1d7c465811f0d6e) (w 0xb2430a8bb104fe 0x3a206fc00f0a82 0x1d7c0018029003e 0x7e0078541112a)) (q (w 0x146c28e805115a5 0x185405780b30b9a 0x3c2a082c904fe 0x344000801e80a3) (w 0x7fc35f868300a2 0xb242488bb10ebe 0x11c0844001801e 0x9fc18e861d057e))) (q (q (w 0x200fc00f0592 0x37c00f86b70d12 0x146044800e8003 0xe6a048c4ed0121) (w 0xee40c282c9026a 0x3c2a087a9070a 0x270c1f48880815f 0xee42e085c3090a)) (q (w 0x27407982d702fe 0x9fc164843301ce 0xbcc0078541070a 0x18541d989228167) (w 0x2cc31382d681a3 0x2e2059c38504fe 0x1c8c062816500d2 0x225435b86bf0d36)))) (q (q (q (w 0x1874248875f0c8e 0x3c2a682cd02f6 0x153416680368173 0x22c0b24037801e) (w 0x44c34d844f00d2 0x259423086b703ce 0x12442528ba1006e 0x1534004875f00e2)) (q (w 0xdc35f408b801e 0x3c2a6800900e2 0x1a404988ec81bf 0xee416681710046) (w 0x1fa049c00f0a9a 0x37c049817b0c3a 0x1ea40c283b90dde 0x3c2a68009059a))) (q (q (w 0x23f414b407f870a 0xe140078009047e 0x1d7c24686c10dd2 0x268a049c00f0a9a) (w 0x12440268109035a 0x1d7c08f861d091a 0x3c2a68009059a 0x28cc067404d870a)) (q (w 0x1a40b840df93ae 0x1fc04881c301a2 0xb343d481850772 0xe14007854d0012) (w 0x216042883a80ff 0x215a048c0171055 0x2ac0428011009e 0x1f603e8840809f))))) (q (q (q (q (w 0x21401980ad002d 0x1c41c401787b2 0x3a624687408157 0x27fc0c384bb170d) (w 0x3c6113800e81d7 0x84458040f588ba 0x53c4ff40fd83ce 0x12041b480fd1636)) (q (w 0x35c22d808d0926 0x213c3af86150112 0x3c3f982c901b6 0xc940cf892681fb) (w 0x215429e81bf0f0e 0x1fcc16482a701fa 0x36c426884b03ae 0x3c600780f101ea))) (q (q (w 0x3d6007810703e1 0x2212054c0a9001d 0x14430a80d701d6 0x117405440eb864a) (w 0x125c01887668153 0x116c075882b0f0e 0x76c11482a710aa 0x74c42780db09ea)) (q (w 0x182c3f982c909e2 0x3c0788121109a 0x118c00240318152 0xc421f82190153) (w 0x2a401840eb801e 0xd3427d81dc8153 0x2694153878302de 0xb2405481d70122)))) (q (q (q (w 0xc4002803301d6 0x118c05540a9801e 0x14054800f0066 0x118c1d440a98062) (w 0xc421f80050152 0x42414e4005801e 0x116c0a240a98536 0x3ae03a81ec8157)) (q (w 0x45c0ef80ed00ed 0x1de0078075038e 0x1d442cd849d1509 0x95c3c9833b00ee) (w 0xa740b98027017e 0x9fc164875f0536 0x3c60078515000a 0x23d41a3896d095d))) (q (q (w 0x3c07882eb11f6 0x7ec04040f190fe 0x2b421f887f01e2 0x1062078c00f0156) (w 0x2a207ec6810d62 0x9fc00782c901f6 0x9c025818881f7 0xb2413f829d0536)) (q (w 0x12345e640ff801e 0x293401380fd01fe 0xb243af829b053a 0x14007849104fe) (w 0x102403283a681fb 0xbac153834e80cb 0x2ac00780ad01fa 0x2ae0788515086a)))))) (q (q (q (q (q (w 0x26c05581fb1001 0x1ffc28a80050156 0xec055800f015a 0x3fa01dc00f0156) (w 0x1294248888300f2 0xa9c515868480f3 0x129407f82eb03ae 0x3c1648005086a)) (q (w 0xd2055c5150076 0x3ac34281730646 0xb2413f804b0ebe 0x145400284a514fe) (w 0x166c3a881d7001e 0x2ac28a8005094a 0x1401d843500f2 0xd600780ad0a2a))) (q (q (w 0x1454002812b0075 0x25bc5f9404b854e 0x9442d081bb0a62 0x10fc3ae804b05fe) (w 0x124415381d7006a 0xd43ff8515000a 0x1e1201ac00f015a 0x1e04216845b017a)) (q (w 0xd4039806f00ea 0x6f400e404b81c2 0x75c21a800f0096 0x116c3b2401d854e) (w 0x14540028895003a 0x1424880350076 0x116c423401d8a2a 0x116c040404b8252)))) (q (q (q (w 0x3c00e80350096 0x12ac120814e8097 0x57c4938a2f091e 0x14f43c283251486) (w 0xb24002875f108e 0x74025845b001e 0x1fc428a803b006a 0x3a00ec45b006a)) (q (w 0x145400284df0442 0xf3445e4035803a 0x12945d08079160a 0x185406b8089000a) (w 0xd201dc00f0592 0x7428a8005001a 0xb84123401d801e 0x6bc46e8253040e))) (q (q (w 0xd6007827f0592 0x21b424881fb0ed5 0x122025c01d10d6 0x10cc16480fb014e) (w 0x1d52024c00f0a82 0x12440b6833b03f6 0x1d625388b680e7 0xa403b80650ea5)) (q (w 0x1cc0b580bb044a 0x12402c807509ee 0xe1431180350166 0x9fc164875f0a82) (w 0x124421a80ad0096 0x2f342cd4035801e 0x199c5de8751119a 0x5cc01380c100ee))))) (q (q (q (q (w 0xa744908049017e 0x9fc164875f02da 0x1e4c19d800f0866 0x1ce43f838500ea) (w 0x2df4374848f047d 0x60406080770ce2 0x24840248173004e 0x1cc07380bf02da)) (q (w 0xe1403a87930676 0x23c403e887f0866 0x743af804b006a 0x3c05682c9086a) (w 0xd62318120804f 0x77a013c145004e 0x26a024c3190412 0x9c400803503f6))) (q (q (w 0x9e007802701c6 0x1af2025c4910241 0xee40d986af0f52 0x102c56983850b2a) (w 0x129403c87f70ff2 0x1ce00e875f001e 0x1d60138435006a 0xd403bc4a5067d)) (q (w 0x1d4478806b01c6 0x3c0568027003a 0x10d4248800080eb 0x9c0288bb11082) (w 0x741648075107e 0x1fc403a8525001e 0x58c072400180ea 0x1d1c076803880f3)))) (q (q (q (w 0x1e145c58b7f0146 0x190c042853d0252 0x1d40008847004e 0x4071800f0592) (w 0x27c41c4001801e 0x10c2a08076804f 0x3c1b1806b01c6 0x102c1e1803a8073)) (q (w 0x1294039841d0012 0x2ba01dc01d001e 0x86401980891062 0xe401d80050242) (w 0x643af860f004e 0x16007801d0002 0x400285171051 0x4a41f14019801e))) (q (q (w 0x2141b188290916 0x600080050032 0x3c000845b0019 0x3622e8766800b) (w 0x1d9a00cc53d0f0d 0x422e88550252 0x12541ee86ee804f 0x841d383a30906)) (q (w 0xcac387866d0052 0xafc0778027007a 0xdac3af83250362 0x3c164803104fe) (w 0x116c22e808d109e 0x215400c8001087e 0x1bc200cc00108ba 0xbbc02c82b70926)))))))) (q (q (q (q (q (q (q (w 0x146c07785cd1672 0x11c25d84b30ad2 0x22144ff8927057e 0xdac21f875f064a) (w 0x14430a82c904fe 0xd12010c00f0002 0xa7c17581730092 0xb2413f8b3f1036)) (q (w 0x2c141014027801e 0x21c036849d15a6 0xa9c013806f022a 0x1e1c41584970ece) (w 0x117422d884f01ea 0xdac00c80510042 0x3c164801d0ebe 0x421f803104fe))) (q (q (w 0x10fc00780310a82 0x117406d40198002 0x421f80050032 0x11743f94019801e) (w 0x60008019000a 0xdbc30d82ed0235 0x11b415f825901de 0xb343af827f064a)) (q (w 0x1e1a002c00f0002 0x36c42687f301aa 0x256200cc001001e 0x3c05a802f145a) (w 0x117400c845b0002 0x30c42a4019887e 0x11200ec45b08ba 0xdbc35d80410712)))) (q (q (q (w 0x248406080c702ea 0xd2c02a82eb1036 0xc6418e82fb00a6 0x25644848831105a) (w 0x1d7c05a802f11a2 0x41668647087e 0x32010c107001e 0xbec029834b065a)) (q (w 0x26bc4ac884b0632 0x74010884d1056 0x64083845d08b6 0x360078001059a) (w 0x34027845b00ad 0x360078011087e 0xdc41886c101d1 0x1d7c05a802f007e))) (q (q (w 0x191c00782cd02ce 0x16540d240198002 0xc74082800103ce 0x20ac427884d12b2) (w 0x191c22e845b0032 0xb3400681670ebe 0x23a006c00f0002 0x10fc006845d08b6)) (q (w 0x1fcc069800e801b 0x3400cc45d08b6 0x3bc3fd80a8801b 0x225401680cb113e) (w 0x9fc002832508da 0x3c00082cd0c8e 0x154030882c800b 0xb343af82a10452))))) (q (q (q (q (w 0xbc418800d0002 0x14da00ec45b001e 0x249c2c481a11702 0xc6436c83910b3e) (w 0x1d8c23c80530026 0x74114882d00c2 0x182c00082cd0ebe 0x143c18107001a)) (q (w 0xbc00880571062 0xbc41b845b001e 0xdca00ec00f08b6 0x594001866f0792) (w 0x1c8c2e680c5019a 0x7fc37282c50d3e 0x2e435d86bf0d6e 0x145421f875f006e))) (q (q (w 0x14323827f001a 0x18540b3802f1062 0x116c02b801d0922 0x3c00082cd0022) (w 0x1174114884a8007 0x3400780010f62 0xc048810f0006 0x294277401d88b6)) (q (w 0xc94442889f0976 0x20ac42787870472 0x3c000875f10ae 0x116c001801d08ba) (w 0x20aa010c00f0022 0xfa404b402788ba 0xb63af888313fe 0x17c03481010e91)))) (q (q (q (w 0xbc10e8204805f 0xf04016831d0d82 0x213c0b3843f0ebe 0x215c32384970ece) (w 0x3c00082cd0022 0x2b8c03d8ad08023 0x43436c82df0962 0x4c21781270d8a)) (q (w 0x4e04c81070c16 0x212c0bd84bd11c5 0x1d9c00880130666 0x8401384970292) (w 0x74006845b0006 0x153400c845d0002 0x1e4a001c00f0002 0xc0078785015a))) (q (q (w 0xfe44b380a0801b 0x1d3400a805b09b2 0xc0718001072e 0x10d40024011801e) (w 0x16007800300fa 0x274465803d0ff5 0xc84009c7990322 0x1d7c45080dd094e)) (q (w 0xc03e8001059a 0x1411a827f001e 0x4166800308da 0x1613f8435001e) (w 0xd5c2528b050025 0xc03e82cd0ebe 0x4323827f001e 0x1afc03c80628027)))))) (q (q (q (q (q (w 0x23444ac8041063a 0x5cc0ba885d00d6 0x206c49080c1018e 0x1d9403080b11066) (w 0x3403e875f1152 0x211c2fb8647000a 0x416684350026 0x1d2a00ac003001e)) (q (w 0xc3403580ff093a 0xb3400d821f05d6 0x1400684350002 0x384423801510fe) (w 0x6600780030102 0xb3410f801100d5 0x211c00780e30002 0xf84430887f0006))) (q (q (w 0x416688470032 0x54002800d00fa 0x16001800f01c6 0x5400280ad0469) (w 0xd4007800301c6 0xb543c740058006 0xa8c2e5828306da 0xb340bd8bfd0faa)) (q (w 0x8d2006c00f0002 0x3a2008c003112a 0x13a200ac75f043a 0x540348165091a) (w 0xdc35f86c10d3e 0x5624880010ebe 0x4166801f023d 0x59c00a4019801e)))) (q (q (q (w 0x4323800f059a 0xc0088841086a 0x227c02380a88023 0x9fc0078001059a) (w 0xc0088234802b 0x113c0f383648023 0x199c54a82bb07f6 0x643cc86bb012a)) (q (w 0x12445f784a501b2 0x137c0b3875f0c8e 0x4166827f06ae 0x584117401b801e) (w 0x2f4424686c311da 0xfec3cc863b012a 0x37425383210142 0x59c3af88a101f2))) (q (q (w 0x760078001059a 0xa45e880650d85 0x13dc079816b012a 0x9fc3af82ef00b2) (w 0x3c00082cd02ce 0x128c2468022803f 0x5407f83fb0056 0x59c3af801f01f6)) (q (w 0x6c0078001059a 0xe843a04015803a 0x7440348165091a 0x19c433082370d32) (w 0x2dc530892702f2 0xd5c3af80150346 0x3c00082cd04fe 0x2dc00f4015803a))))) (q (q (q (q (w 0x4166817b11c6 0x5200fc27f001e 0x7400d801f0922 0x219200ac4350022) (w 0x21dc28289c30192 0x6c00a85690ad6 0x10d400080030022 0xf7c3614011806a)) (q (w 0x19c5e8821d074e 0x25412e84230052 0x1b04162838f0b9a 0x191c13f80190d76) (w 0xb340b380af0c2a 0x563af800f0002 0x4600180110009 0x34410a847d02a5))) (q (q (w 0xb343af807f0116 0x123400780710002 0x443f887f90242 0x6623180050006) (w 0x1342e5868f0125 0x5f444080cf0482 0x1400082cd17f6 0x3c09087f10ff2)) (q (w 0x200400180c90fee 0x7600887f50032 0x24c4e185c90d1d 0x196c0d3804d0b26) (w 0x129c19880df0106 0x3243fb801d093a 0x1400082cd0fea 0x6440087f10ff2)))) (q (q (q (w 0xc008800f0242 0x2004131875c803b 0x12c0088a9d0032 0x1fc400284a716fe) (w 0x7e00180110242 0x8617583790551 0x1df401084910019 0x10d4090801d003e)) (q (w 0xc3f880050c56 0x118c00880191002 0xc441958764800b 0x256418c834b05d6) (w 0xb3417d822900d6 0x20a41b1800f0002 0x1ec4058400d8006 0x9140008829001a))) (q (q (w 0x140018363001e 0x340048012801b 0x9140038363004a 0x3c00180050242) (w 0x342448828801b 0x4600180050242 0x44004801b1071 0x9140038121001a)) (q (w 0x360078003000a 0x3426f801706c5 0x46001800f000a 0x3c002800b0019) (w 0x4c4142400b8006 0xbd412c80c106de 0xd5c3af8015167a 0x2c004883104fe))))))) (q (q (w 0xe6400082cd048a 0xc0068011000e 0x872009c00f000a 0x436b837100ce) (w 0x5600780090c2a 0x544cd836701ed 0x18430e86b70e46 0x4c0bd89090abe)) (q (w 0x241ab88151062 0x191c00881670016 0xb343af800d0732 0x91413f80070002) (w 0x15340078003000a 0x2e8001001e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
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
  have u110 := (R u46 Z2329 46)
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
  have u137 := (R Z3401 u205 205)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4064 u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1060 85),(R u36 Z2016 36),(R u121 Z3026 121)⟩,⟨Z291,(R u57 Z1242 57),(R u46 Z2335 46),Z3415⟩,⟨(R u76 Z539 76),(R u96 Z1530 96),(R (R Z2565 u58 58) u178 178),Z3703⟩,⟨Z901,(R u36 Z1771 36),(R u120 Z2790 120),Z3968⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4099,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1105 85),(R u57 Z2074 57),(R u121 Z3137 121)⟩,⟨Z385,(R (R Z1313 u58 58) u154 154),Z2385,Z3488⟩,⟨(R Z643 u5 5),Z1570,(R (R Z2615 u59 59) u179 179),Z3817⟩,⟨Z936,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u120 Z2839 120),Z3995⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4127,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1142 21),Z2181,(R (R Z3210 u110 110) u128 128)⟩,⟨Z465,(R (R Z1365 u59 59) u155 155),Z2411,Z3525⟩,⟨(R (R Z719 u80 80) u110 110),(R Z1605 u91 91),(R u36 Z2655 36),(R Z3902 u91 91)⟩,⟨(R (R Z988 u81 81) u91 91),Z1905,(R u57 Z2923 57),Z4025⟩⟩,⟨⟨⟨Z147,Z4146,Z147,Z147⟩,Z1194,(R u108 Z2261 108),Z3317⟩,⟨(R u76 Z498 76),(R u85 Z1475 85),(R u46 Z2437 46),Z3613⟩,⟨Z786,(R u101 (R u65 Z1704 65) 101),(R u120 Z2691 120),Z3948⟩,⟨Z1031,(R u37 Z1961 37),(R u121 Z2939 121),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4084,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1068 85),(R u36 Z2029 36),(R u121 Z3037 121)⟩,⟨(R Z323 u5 5),Z1256,(R u46 Z2341 46),Z3424⟩,⟨(R u76 Z547 76),(R u96 Z1538 96),Z2588,Z3749⟩,⟨Z908,(R u36 Z1775 36),(R u120 Z2794 120),Z3973⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4114,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1109 85),Z2086,Z3155⟩,⟨(R Z404 u80 80),(R Z1335 u92 92),Z2390,Z3495⟩,⟨Z650,(R Z1574 u32 32),Z2630,Z3824⟩,⟨Z944,(R u37 Z1873 37),Z2849,Z4003⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4132,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1156 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z477,Z1398,Z2417,Z3559⟩,⟨Z724,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z2662,Z3909⟩,⟨Z1001,(R u46 (R u37 Z1910 37) 46),(R u57 Z2927 57),Z4029⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4151,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u96 Z1216 96),(R u108 (R Z2270 u100 100) 108),Z3322⟩,⟨Z504,Z1496,(R (R (R Z2485 u80 80) u110 110) u128 128),Z3641⟩,⟨(R (R Z803 u12 12) u32 32),(R u36 Z1726 36),(R u37 (R u21 Z2716 21) 37),Z3953⟩,⟨(R Z1039 u92 92),(R u37 Z1972 37),(R u121 Z2943 121),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4088,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1077 21),(R u120 Z2051 120),(R (R Z3100 u92 92) u128 128)⟩,⟨Z343,Z1288,(R u46 Z2345 46),Z3441⟩,⟨(R u108 (R u76 Z595 76) 108),(R u96 Z1542 96),Z2592,Z3765⟩,⟨Z924,Z1808,Z2804,Z3978⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4118,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1128,(R u121 Z2106 121),(R u46 Z3168 46)⟩,⟨(R u1 Z414 1),(R Z1340 u92 92),Z2395,Z3501⟩,⟨(R u46 Z678 46),(R Z1578 u32 32),Z2643,Z3868⟩,⟨Z956,(R u101 Z1890 101),(R u120 Z2892 120),Z4013⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4136,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1166 85),(R u108 Z2198 108),(R (R Z3237 u59 59) u191 191)⟩,⟨(R Z481 u12 12),(R u21 Z1449 21),Z2424,Z3603⟩,⟨Z743,Z1659,Z2675,Z3916⟩,⟨(R Z1014 u148 148),(R u101 Z1934 101),(R u121 Z2931 121),(R Z4034 u91 91)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4157,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u120 Z1221 120),(R u46 (R u37 Z2285 37) 46),Z3327⟩,⟨Z525,Z1517,(R u121 Z2516 121),Z3663⟩,⟨(R u21 (R u1 Z849 1) 21),Z1732,(R u101 (R u85 Z2742 85) 101),Z3958⟩,⟨(R u21 Z1045 21),(R u101 Z1985 101),(R u121 Z2974 121),(R Z4055 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4093,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1083 21),(R Z2059 u100 100),(R u57 Z3117 57)⟩,⟨(R Z352 u69 69),Z1305,(R u46 Z2351 46),Z3469⟩,⟨Z619,Z1553,Z2606,Z3810⟩,⟨Z929,(R u36 Z1819 36),(R Z2829 u56 56),Z3983⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4123,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1132 21),(R u46 Z2135 46),(R Z3206 u128 128)⟩,⟨(R Z429 u137 137),Z1355,Z2401,Z3519⟩,⟨(R u46 Z687 46),(R u96 Z1588 96),Z2647,Z3896⟩,⟨Z968,(R u101 Z1896 101),(R (R u120 Z2907 120) u128 128),Z4020⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4141,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1170 85),Z2222,(R Z3260 u128 128)⟩,⟨Z492,(R u21 Z1461 21),Z2428,Z3609⟩,⟨(R Z773 u80 80),(R u37 (R u1 Z1678 1) 37),Z2682,Z3943⟩,⟨Z1022,(R u101 Z1941 101),(R u121 Z2935 121),Z4040⟩⟩,⟨⟨⟨Z284,Z4161,Z284,Z284⟩,(R u120 (R u96 Z1226 96) 120),(R Z2325 u110 110),Z3378⟩,⟨Z531,(R Z1524 u32 32),Z2551,Z3670⟩,⟨Z897,(R Z1760 u100 100),Z2770,Z3963⟩,⟨(R u21 Z1050 21),(R u101 Z1997 101),(R u121 Z2979 121),(R Z4059 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4081,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1062 85),Z2020,(R u121 Z3027 121)⟩,⟨Z293,(R u57 Z1245 57),(R u46 Z2336 46),Z3417⟩,⟨(R u76 Z542 76),Z1532,(R (R Z2567 u58 58) u178 178),Z3742⟩,⟨Z903,(R u36 Z1772 36),(R u120 Z2791 120),Z3970⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4100,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1106 85),(R u57 Z2076 57),(R u121 Z3138 121)⟩,⟨(R Z400 u80 80),(R (R Z1314 u58 58) u154 154),Z2387,Z3489⟩,⟨Z645,Z1571,(R (R Z2616 u59 59) u179 179),Z3820⟩,⟨Z941,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2840 120),Z3997⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4128,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1143 21),Z2183,Z3211⟩,⟨Z466,(R (R Z1366 u59 59) u155 155),Z2414,Z3545⟩,⟨(R (R Z720 u80 80) u110 110),(R u96 Z1634 96),Z2656,Z3905⟩,⟨Z989,(R u37 Z1906 37),(R u57 Z2924 57),Z4026⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4147,(R u36 Z151 36),(R u36 Z151 36)⟩,(R (R Z1206 u32 32) u56 56),(R u108 (R u76 Z2262 76) 108),Z3318⟩,⟨(R u76 Z499 76),(R u85 Z1481 85),(R u46 Z2439 46),Z3632⟩,⟨Z792,Z1712,(R Z2697 u100 100),Z3950⟩,⟨(R Z1036 u92 92),(R u37 Z1969 37),(R u121 Z2940 121),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4085,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1073 85),(R Z2035 u56 56),(R u121 Z3039 121)⟩,⟨(R Z326 u5 5),(R u121 Z1268 121),(R u46 Z2342 46),Z3425⟩,⟨Z551,(R u96 Z1539 96),Z2589,Z3752⟩,⟨Z920,Z1782,(R u120 Z2795 120),Z3974⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4115,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1110 85),(R u121 Z2096 121),Z3158⟩,⟨(R Z405 u80 80),(R Z1336 u92 92),Z2391,Z3496⟩,⟨(R Z668 u69 69),(R Z1575 u32 32),Z2639,Z3825⟩,⟨Z945,(R u37 Z1879 37),Z2850,Z4005⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4133,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1157 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z478,Z1403,Z2418,Z3598⟩,⟨Z730,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R u36 Z2663 36),Z3910⟩,⟨(R Z1010 u148 148),(R u46 (R u37 Z1913 37) 46),(R u57 Z2928 57),Z4031⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4152,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u120 (R u96 Z1217 96) 120),Z2276,Z3323⟩,⟨Z505,Z1500,Z2488,Z3644⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1727 36),(R u37 (R u21 Z2719 21) 37),Z3954⟩,⟨(R Z1040 u92 92),(R u37 Z1973 37),(R u121 Z2944 121),(R Z4051 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4089,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1078 21),Z2052,Z3105⟩,⟨Z344,Z1293,(R u46 Z2346 46),Z3445⟩,⟨(R u108 (R u76 Z600 76) 108),Z1543,Z2593,Z3769⟩,⟨Z925,Z1811,Z2806,Z3979⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4119,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,Z2112,(R u46 Z3178 46)⟩,⟨(R u1 Z415 1),Z1347,Z2398,Z3505⟩,⟨(R u46 Z681 46),(R u96 Z1582 96),Z2644,Z3870⟩,⟨Z957,(R u101 Z1891 101),(R u120 Z2895 120),Z4015⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4138,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1167 85),(R u108 Z2201 108),Z3257⟩,⟨(R u76 Z486 76),(R u21 Z1452 21),Z2425,Z3604⟩,⟨(R Z748 u143 143),(R u37 (R u1 Z1666 1) 37),Z2677,Z3917⟩,⟨(R Z1015 u148 148),(R u101 Z1935 101),(R u121 Z2932 121),Z4036⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4158,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u96 Z1222 96),(R u37 Z2287 37),Z3328⟩,⟨Z528,Z1518,(R Z2537 u81 81),Z3665⟩,⟨Z883,Z1737,(R u101 (R u85 Z2745 85) 101),Z3959⟩,⟨(R u21 Z1046 21),(R u101 Z1986 101),(R u121 Z2976 121),(R Z4056 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4094,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1085 21),Z2064,(R u57 Z3118 57)⟩,⟨Z353,(R (R Z1310 u58 58) u154 154),(R u46 Z2353 46),Z3470⟩,⟨Z621,Z1565,Z2607,Z3813⟩,⟨(R Z930 u81 81),(R u36 Z1821 36),(R Z2830 u56 56),(R Z3985 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4124,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1133 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3207 u110 110) u128 128)⟩,⟨(R u65 Z449 65),Z1358,Z2402,Z3521⟩,⟨Z705,(R u96 Z1589 96),Z2649,Z3897⟩,⟨Z969,(R u101 Z1898 101),(R (R u120 Z2909 120) u128 128),Z4021⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4142,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1171 85),(R u108 (R u76 Z2253 76) 108),(R Z3261 u128 128)⟩,⟨Z495,(R u21 Z1462 21),Z2429,Z3610⟩,⟨(R Z774 u80 80),(R u101 (R u65 Z1692 65) 101),(R u120 Z2684 120),Z3944⟩,⟨Z1025,Z1958,(R u121 Z2936 121),Z4041⟩⟩,⟨⟨⟨Z287,Z4165,Z287,Z287⟩,(R u120 (R u96 Z1228 96) 120),(R u46 Z2330 46),Z3385⟩,⟨Z532,(R Z1526 u32 32),Z2560,Z3689⟩,⟨Z898,(R Z1761 u100 100),Z2771,Z3964⟩,⟨(R u21 Z1053 21),(R u101 Z1999 101),(R u121 Z2980 121),(R Z4060 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4082,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1064 85),(R u36 Z2022 36),(R u121 Z3028 121)⟩,⟨(R Z296 u69 69),(R u57 Z1248 57),(R u46 Z2339 46),Z3420⟩,⟨(R u76 Z543 76),Z1533,Z2580,Z3745⟩,⟨Z904,(R u36 Z1773 36),(R u120 Z2792 120),Z3971⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4101,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1107 85),(R u57 Z2080 57),(R u121 Z3143 121)⟩,⟨(R Z401 u80 80),Z1319,Z2388,Z3491⟩,⟨Z647,Z1572,(R (R Z2618 u59 59) u179 179),Z3821⟩,⟨Z942,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u120 Z2841 120),Z3999⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4130,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1144 21),Z2185,Z3227⟩,⟨Z469,(R (R Z1367 u59 59) u155 155),Z2415,Z3547⟩,⟨(R (R Z721 u80 80) u110 110),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u36 Z2657 36),Z3907⟩,⟨Z990,(R u46 (R u37 Z1907 37) 46),(R u57 Z2925 57),Z4027⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4148,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u96 Z1213 96),(R u108 (R u76 Z2265 76) 108),Z3319⟩,⟨(R u76 Z501 76),(R u85 Z1487 85),(R u46 Z2450 46),Z3635⟩,⟨(R (R Z798 u12 12) u32 32),(R u36 Z1723 36),Z2700,Z3951⟩,⟨(R Z1037 u92 92),(R u37 Z1970 37),(R u121 Z2941 121),Z4047⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4086,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u120 Z2045 120),(R Z3050 u91 91)⟩,⟨Z331,(R u121 Z1271 121),(R u46 Z2343 46),Z3427⟩,⟨Z556,(R u96 Z1540 96),Z2590,Z3756⟩,⟨Z922,Z1785,Z2796,Z3975⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4116,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1111 85),(R u121 Z2100 121),(R u46 Z3166 46)⟩,⟨Z406,(R Z1337 u92 92),Z2392,Z3498⟩,⟨(R Z669 u69 69),(R Z1576 u32 32),Z2641,Z3854⟩,⟨Z946,(R u37 (R Z1888 u5 5) 37),(R u120 Z2888 120),Z4006⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4134,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1158 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z479,Z1409,Z2420,Z3601⟩,⟨Z731,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R u36 Z2667 36),Z3913⟩,⟨(R Z1011 u148 148),(R u46 (R u37 Z1914 37) 46),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4032⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4153,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u120 Z1218 120),(R u46 (R u37 Z2278 37) 46),Z3325⟩,⟨Z512,Z1506,(R u57 Z2490 57),Z3645⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1728 36),(R u37 (R u21 Z2720 21) 37),Z3955⟩,⟨(R Z1041 u92 92),(R u37 Z1974 37),(R u121 Z2945 121),(R Z4052 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4090,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1080 21),(R u120 Z2053 120),(R u57 Z3106 57)⟩,⟨Z346,Z1296,(R u46 Z2347 46),Z3446⟩,⟨(R u108 (R u76 Z606 76) 108),Z1544,Z2594,Z3773⟩,⟨Z926,(R Z1813 u100 100),Z2823,Z3980⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4121,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1130 21),Z2117,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z417 1),Z1352,Z2399,Z3506⟩,⟨Z683,(R u96 Z1583 96),Z2645,Z3871⟩,⟨Z959,(R u101 Z1892 101),(R u120 Z2898 120),Z4017⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4139,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1168 85),(R u108 Z2203 108),(R Z3258 u128 128)⟩,⟨(R u76 Z488 76),(R u21 Z1456 21),Z2426,Z3606⟩,⟨(R Z771 u80 80),(R u37 (R u1 Z1672 1) 37),(R u120 Z2678 120),Z3940⟩,⟨Z1016,(R u101 Z1937 101),(R u121 Z2933 121),Z4037⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4159,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u120 (R u96 Z1223 96) 120),(R u37 Z2290 37),Z3351⟩,⟨Z529,Z1519,Z2541,Z3666⟩,⟨Z894,Z1755,(R u101 (R u85 Z2746 85) 101),Z3960⟩,⟨(R u21 Z1048 21),(R u101 Z1988 101),(R u121 Z2977 121),(R Z4057 u91 91)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4097,Z35,Z35⟩,(R u85 Z1103 85),(R u57 Z2067 57),Z3129⟩,⟨(R Z375 u136 136),(R (R Z1311 u58 58) u154 154),Z2382,Z3471⟩,⟨(R Z640 u5 5),Z1566,Z2610,Z3814⟩,⟨(R Z932 u81 81),(R u36 Z1822 36),(R u120 Z2837 120),Z3989⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4125,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1140 21),(R Z2168 u110 110),(R (R Z3208 u110 110) u128 128)⟩,⟨Z455,(R (R Z1363 u59 59) u155 155),Z2404,Z3522⟩,⟨Z714,Z1595,(R u36 Z2650 36),Z3900⟩,⟨Z972,(R u101 Z1901 101),(R (R u120 Z2910 120) u128 128),Z4023⟩⟩,⟨⟨⟨Z139,Z4143,Z139,Z139⟩,Z1182,(R u108 (R u76 Z2256 76) 108),(R Z3262 u128 128)⟩,⟨(R u76 Z496 76),(R u21 Z1467 21),Z2430,Z3611⟩,⟨(R Z775 u80 80),(R u101 (R u65 Z1698 65) 101),(R u120 Z2686 120),(R Z3945 u91 91)⟩,⟨Z1027,(R u37 Z1959 37),(R u121 Z2937 121),Z4042⟩⟩,⟨⟨⟨Z288,Z4166,Z288,Z288⟩,Z1235,(R u46 Z2332 46),Z3388⟩,⟨(R Z533 u12 12),(R u96 Z1527 96),(R (R Z2562 u58 58) u178 178),Z3690⟩,⟨Z899,Z1765,(R Z2776 u56 56),(R Z3965 u91 91)⟩,⟨(R u21 Z1057 21),(R u101 Z2000 101),(R u121 Z2981 121),(R Z4062 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4083,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1066 85),(R u36 Z2024 36),(R u121 Z3036 121)⟩,⟨(R Z298 u69 69),(R u57 Z1251 57),(R u46 Z2340 46),Z3422⟩,⟨(R u76 Z545 76),(R u96 Z1537 96),Z2586,Z3746⟩,⟨Z906,(R u36 Z1774 36),(R u120 Z2793 120),Z3972⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4102,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1108 85),(R u57 Z2083 57),(R u121 Z3144 121)⟩,⟨(R Z403 u80 80),Z1320,Z2389,Z3493⟩,⟨Z648,Z1573,(R (R Z2619 u59 59) u179 179),Z3823⟩,⟨Z943,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u120 Z2842 120),Z4001⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4131,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1154 u151 151),Z2188,Z3231⟩,⟨Z476,Z1396,Z2416,Z3548⟩,⟨(R (R Z723 u80 80) u110 110),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R u36 Z2661 36),Z3908⟩,⟨Z992,(R u37 Z1908 37),(R u57 Z2926 57),Z4028⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4149,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u120 Z1215 120),(R u108 (R u76 Z2268 76) 108),Z3321⟩,⟨Z503,(R u85 Z1488 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3639⟩,⟨(R (R Z800 u12 12) u32 32),(R u36 Z1724 36),(R u37 (R u21 Z2710 21) 37),Z3952⟩,⟨Z1038,(R u37 Z1971 37),(R u121 Z2942 121),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4087,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,(R u120 Z2047 120),Z3052⟩,⟨Z334,(R u121 Z1280 121),(R u46 Z2344 46),Z3428⟩,⟨(R Z564 u91 91),(R u96 Z1541 96),Z2591,Z3757⟩,⟨Z923,Z1791,Z2797,Z3976⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4117,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1112 85),(R u121 Z2102 121),Z3167⟩,⟨(R u1 Z408 1),(R Z1338 u92 92),Z2394,Z3500⟩,⟨Z671,(R Z1577 u32 32),Z2642,Z3866⟩,⟨Z954,(R u101 Z1889 101),(R u120 Z2889 120),Z4011⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4135,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1159 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z480 u12 12),Z1447,Z2421,Z3602⟩,⟨Z740,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R u120 Z2674 120),Z3915⟩,⟨(R Z1013 u148 148),(R u101 Z1932 101),(R u121 Z2930 121),Z4033⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4156,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u96 Z1219 96),(R u46 (R u37 Z2284 37) 46),Z3326⟩,⟨Z524,Z1507,Z2511,Z3661⟩,⟨(R u21 (R u1 Z847 1) 21),Z1729,(R u101 (R u85 Z2736 85) 101),Z3956⟩,⟨(R u21 Z1044 21),(R Z1983 u167 167),(R u121 Z2973 121),(R Z4054 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4092,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1081 21),(R u120 Z2057 120),(R u57 Z3112 57)⟩,⟨(R Z349 u69 69),Z1300,(R u46 Z2348 46),Z3449⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z1545,Z2600,Z3774⟩,⟨Z927,(R Z1814 u100 100),Z2824,Z3981⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4122,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1131 21),(R u46 Z2124 46),(R (R Z3205 u110 110) u128 128)⟩,⟨(R u1 Z420 1),Z1353,Z2400,Z3517⟩,⟨(R u46 Z684 46),(R u96 Z1587 96),Z2646,Z3872⟩,⟨Z962,(R u101 Z1894 101),(R (R u120 Z2906 120) u128 128),(R Z4018 u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4140,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1169 85),(R u108 Z2205 108),(R Z3259 u128 128)⟩,⟨Z491,(R u21 Z1458 21),Z2427,Z3608⟩,⟨(R Z772 u80 80),(R u37 (R u1 Z1677 1) 37),(R u120 Z2680 120),Z3941⟩,⟨Z1018,(R u101 Z1938 101),(R u121 Z2934 121),Z4039⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4160,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u96 Z1225 96),(R u101 Z2317 101),Z3355⟩,⟨Z530,(R Z1521 u32 32),Z2547,Z3668⟩,⟨Z896,Z1758,Z2753,Z3961⟩,⟨(R u21 Z1049 21),(R u101 Z1995 101),(R u121 Z2978 121),(R Z4058 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4098,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1104 85),(R u57 Z2070 57),(R u121 Z3132 121)⟩,⟨(R Z377 u136 136),(R (R Z1312 u58 58) u154 154),Z2383,Z3473⟩,⟨(R Z642 u5 5),Z1569,Z2613,Z3816⟩,⟨(R Z934 u81 81),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u120 Z2838 120),Z3990⟩⟩,⟨⟨⟨Z88,Z4126,Z88,Z88⟩,(R u21 Z1141 21),Z2170,(R Z3209 u110 110)⟩,⟨Z459,(R (R Z1364 u59 59) u155 155),Z2406,Z3524⟩,⟨(R Z718 u80 80),Z1599,Z2651,Z3901⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 (R Z1904 u69 69) 101),(R (R u120 Z2911 120) u128 128),Z4024⟩⟩,⟨⟨⟨Z141,Z4145,Z141,Z141⟩,Z1188,(R u108 (R u76 Z2259 76) 108),Z3263⟩,⟨(R u76 Z497 76),(R Z1470 u157 157),Z2435,Z3612⟩,⟨Z781,(R u101 (R u65 Z1703 65) 101),Z2688,Z3947⟩,⟨Z1028,(R u37 Z1960 37),(R u121 Z2938 121),Z4043⟩⟩,⟨⟨⟨Z290,Z4167,Z290,Z290⟩,(R u57 Z1239 57),(R u46 Z2333 46),Z3412⟩,⟨(R Z534 u12 12),(R u96 Z1529 96),(R (R Z2563 u58 58) u178 178),Z3701⟩,⟨Z900,(R u36 Z1770 36),(R Z2777 u56 56),Z3967⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2011,(R u121 Z2982 121),(R Z4063 u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
