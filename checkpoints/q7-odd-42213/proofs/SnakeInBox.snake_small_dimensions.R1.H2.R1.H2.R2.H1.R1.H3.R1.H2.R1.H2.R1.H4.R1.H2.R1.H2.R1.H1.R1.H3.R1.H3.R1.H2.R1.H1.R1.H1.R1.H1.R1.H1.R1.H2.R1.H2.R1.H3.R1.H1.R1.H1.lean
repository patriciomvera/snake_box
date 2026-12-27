import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2613628 : Store4 := (node (node (node (node (node (lf 57349) (lf 12684992653) (lf 6375989319) (lf 16712130775)) (node (lf 112161729912964) (lf 9002857884217955877012) (lf 135804653068487) (lf 141304358772929)) (node (lf 118209782145159) (lf 69823216705591) (lf 15101321431) (lf 3227973)) (node (lf 30239724216359) (lf 56630687883271) (lf 16712016103) (lf 139649252048936))) (node (node (lf 13221568645) (lf 11879702671) (lf 1712209) (lf 8523849851)) (node (lf 7674638256168252850312) (lf 1107986125593821334) (lf 16846135515) (lf 3260675)) (node (lf 6241624091) (lf 17114325179) (lf 53332622934096) (lf 3211601)) (node (lf 127004935774343) (lf 1646665) (lf 1957999) (lf 1490998))) (node (node (lf 10134560903) (lf 11215908654132681342992) (lf 1728595) (lf 68727664771132)) (node (lf 3556941829) (lf 35738222026805) (lf 6510321749) (lf 3277083)) (node (lf 1318945) (lf 106115557105825) (lf 15637979301) (lf 3309935)) (node (lf 128104447402121) (lf 1044949476249731208) (lf 811091) (lf 126457259802696))) (node (node (lf 9731907719) (lf 11289668611578937106450) (lf 46734747664404) (lf 69827176546366)) (node (lf 1252047976952643590) (lf 106115557187765) (lf 1135030266232520908) (lf 3244331)) (node (lf 29140078370853) (lf 13758963909) (lf 468430992672604198) (lf 123154966773776)) (node (lf 3288703013) (lf 7315628109) (lf 1859795) (lf 139652339056726)))) (node (node (node (lf 1106053) (lf 1433647) (lf 7449731087) (lf 17114783927)) (node (lf 11745239183) (lf 34638307680279) (lf 1108003719927611542) (lf 141303956119745)) (node (lf 87970997764232) (lf 11732696719070832541742) (lf 140202699612375) (lf 3211591)) (node (lf 56628540153895) (lf 127007486189767) (lf 16712016073) (lf 117659824472116))) (node (node (lf 11074183301) (lf 16040452263) (lf 53331750363153) (lf 8523833403)) (node (lf 3422724115) (lf 4228358203) (lf 14698569883) (lf 3350935)) (node (lf 6241296397) (lf 17114325167) (lf 53332488618016) (lf 3318163)) (node (lf 819750800968704134) (lf 44535120437257) (lf 1648378493358686254) (lf 109964048269376))) (node (node (lf 13355835527) (lf 106114751766697) (lf 6107619411) (lf 141304224522429)) (node (lf 12147925139) (lf 68723570860085) (lf 68725718556749) (lf 3195173)) (node (lf 53330676293649) (lf 1153027620231151792) (lf 1062977070576468132) (lf 3187075)) (node (lf 1044931881915957412) (lf 181425459019852) (lf 2023669) (lf 117661971955796))) (node (node (lf 92918464454789) (lf 12550856883) (lf 990909030104334484) (lf 141304358756543)) (node (lf 1237127) (lf 139101174472885) (lf 53332690001999) (lf 3178801)) (node (lf 1315079681447600132) (lf 13490495621) (lf 131407143297191) (lf 138548129792016)) (node (lf 4094009381) (lf 14027432077) (lf 16980582645) (lf 138553498501216)))) (node (node (node (lf 1089541) (lf 4228243495) (lf 16040730831) (lf 2039929)) (node (lf 26940249612297) (lf 34088551858198) (lf 6376104027) (lf 1157564758855778496)) (node (lf 10738630792) (lf 106115691372719) (lf 14967038159) (lf 3342663)) (node (lf 10846928735012546469894) (lf 127007083520135) (lf 1117020816129196200) (lf 138550545711156))) (node (node (lf 1105927) (lf 8781505959783715618958) (lf 114912858284177) (lf 16980599003)) (node (lf 10403094675) (lf 4228341787) (lf 53332555817045) (lf 3293453)) (node (lf 10805797015) (lf 35738356162593) (lf 9445746397716005126304) (lf 3228003)) (node (lf 26940786663461) (lf 468418346611146760) (lf 131407143362735) (lf 126456722931776))) (node (node (lf 7305658333200028598407) (lf 797232803100295312) (lf 14295916691) (lf 9445872513900345000124)) (node (lf 14295408773) (lf 68723839311925) (lf 123709890978005) (lf 3326245)) (node (lf 1843361) (lf 1153027620096835744) (lf 1892455) (lf 3309947)) (node (lf 385069) (lf 14631420108) (lf 2007219) (lf 136353669906516))) (node (node (lf 11342585993) (lf 32988906012692) (lf 1098999269653250196) (lf 9445881521099197104318)) (node (lf 14429642887) (lf 1135012671898730668) (lf 69825364418639) (lf 3309875)) (node (lf 99517145063557) (lf 14295801989) (lf 9076843046387410583718) (lf 105564391079976)) (node (lf 3984766962290204639244) (lf 15906611405) (lf 2072821) (lf 138553901154406)))) (node (node (node (lf 4630683653) (lf 7449600047) (lf 16040845519) (lf 136905708437736)) (node (lf 114910844690577) (lf 105015642742935) (lf 6376087579) (lf 3195139)) (node (lf 14698373275) (lf 140200686117039) (lf 1843297) (lf 3260747)) (node (lf 96218610196615) (lf 127008023044231) (lf 16980484269) (lf 116560447045686))) (node (node (lf 2617434119) (lf 35737416605737) (lf 123709085524113) (lf 2072701)) (node (lf 1220629) (lf 12685107355) (lf 6241869909) (lf 3277079)) (node (lf 999887088542466190) (lf 35738289045536) (lf 23757373539) (lf 3309933)) (node (lf 468396903785332744) (lf 1044949476249747652) (lf 139654017433774) (lf 139650862661696))) (node (node (lf 40134925950981) (lf 3959857203) (lf 1744981) (lf 2089087)) (node (lf 1237015) (lf 4094074925) (lf 139103322218709) (lf 3309863)) (node (lf 12953329809) (lf 46734143692805) (lf 56631493189671) (lf 105562780467216)) (node (lf 1433773) (lf 7315529805) (lf 2023603) (lf 126458199326806))) (node (node (lf 7379454313395251101828) (lf 846776247694688404) (lf 51682885648454) (lf 141304359002337)) (node (lf 118209782145171) (lf 69823350956091) (lf 140202833862875) (lf 3309887)) (node (lf 11611185285) (lf 56630151028807) (lf 66527500755017) (lf 126455112319016)) (node (lf 15906250925) (lf 1695823) (lf 2007221) (lf 2080894))))) (node (node (node (node (lf 155653) (lf 15906349229) (lf 7449731143) (lf 16712130743)) (node (lf 1216014783430647814) (lf 1098981675319459988) (lf 1108007568553951430) (lf 141304224751841)) (node (lf 10805764245) (lf 69823216672815) (lf 140202833862863) (lf 3293509)) (node (lf 25841275035655) (lf 12027664488512367419398) (lf 15638257865) (lf 100067638165556))) (node (node (lf 10000375941) (lf 16040468655) (lf 53331750412361) (lf 8389615707)) (node (lf 7674638256168252833928) (lf 1107989974220062870) (lf 14832853147) (lf 3293443)) (node (lf 4093911061) (lf 12819292335) (lf 436900847076114464) (lf 3293521)) (node (lf 127005875364007) (lf 44535120453701) (lf 69826438291535) (lf 136351656640566))) (node (node (lf 11208302727) (lf 106114751783081) (lf 5839167571) (lf 68726725247036)) (node (lf 5704425477) (lf 4362575931) (lf 68725987057741) (lf 3211553)) (node (lf 4362346513) (lf 141300197728433) (lf 15906414757) (lf 3342703)) (node (lf 128104447385737) (lf 647245) (lf 811059) (lf 1638472))) (node (node (lf 11342520455) (lf 12282405043) (lf 50583239688212) (lf 69827176415294)) (node (lf 1237139) (lf 139101174472891) (lf 1826911) (lf 3260715)) (node (lf 29139809902597) (lf 112713432342661) (lf 495453140528185382) (lf 126453501706256)) (node (lf 4094042157) (lf 14027432133) (lf 1859763) (lf 126458870415456)))) (node (node (node (lf 1204357) (lf 3288719399) (lf 4058707078566841466894) (lf 16577781975)) (node (lf 13892722831) (lf 30239992635415) (lf 1108007568553853078) (lf 1157564759124410592)) (node (lf 10738647188) (lf 106115691405495) (lf 14967070935) (lf 3227975)) (node (lf 56627600613383) (lf 113812943986823) (lf 16712016041) (lf 123157382692916))) (node (node (lf 13221666949) (lf 12819226767) (lf 12396576851988690042896) (lf 8255135803)) (node (lf 3422740499) (lf 4094124083) (lf 16846119067) (lf 3178761)) (node (lf 6241624085) (lf 1581121) (lf 1153045214564942032) (lf 3342687)) (node (lf 1035923583082487942) (lf 468418346611163204) (lf 1648386740299874350) (lf 116561118134336))) (node (node (lf 11208417415) (lf 97318390276241) (lf 5839151123) (lf 139104127525053)) (node (lf 14295408787) (lf 8389107771) (lf 6241820749) (lf 3227941)) (node (lf 1297089473536073744) (lf 1153027620231151776) (lf 1099005867595432100) (lf 3195259)) (node (lf 1044928033423917192) (lf 1695949) (lf 2056437) (lf 123159530176596))) (node (node (lf 11342520453) (lf 12282388627) (lf 1098999269653364884) (lf 9445881521099734106334)) (node (lf 1499287) (lf 139101174472877) (lf 69825498701911) (lf 3211569)) (node (lf 99517413531813) (lf 14295867589) (lf 9076870068535266394310) (lf 139647641436176)) (node (lf 3020201997) (lf 14832738501) (lf 2040053) (lf 139653010145376)))) (node (node (node (lf 1409359877) (lf 3154436111) (lf 14966972615) (lf 1153058410315284712)) (node (lf 44533509529617) (lf 30239925518358) (lf 8255152219) (lf 1157563659344150720)) (node (lf 1269787) (lf 12953575607) (lf 17114587351) (lf 3162443)) (node (lf 10847144907794660253702) (lf 127008023109831) (lf 1941613) (lf 139650057355316))) (node (node (lf 1543577607) (lf 1450033) (lf 123709085573265) (lf 16980598971)) (node (lf 12013707411) (lf 8254906427) (lf 68725987057755) (lf 3211535)) (node (lf 12819112087) (lf 292768064666468384) (lf 1153045214564843680) (lf 3309923)) (node (lf 22542605918217) (lf 114912455614661) (lf 140203773255855) (lf 1572928))) (node (node (lf 1122313) (lf 864788446912544912) (lf 14698602707) (lf 9445872513899808129212)) (node (lf 14295670933) (lf 4362575917) (lf 139103322218715) (lf 3162407)) (node (lf 12953329809) (lf 1613893) (lf 61029942616135) (lf 3342715)) (node (lf 483373) (lf 1679437) (lf 2056439) (lf 138552693194836))) (node (node (lf 13490069641) (lf 29140413874196) (lf 1761367) (lf 9445881518900173848766)) (node (lf 14429905047) (lf 1135011022429913260) (lf 12913288357932669026382) (lf 3162431)) (node (lf 12148088997) (lf 954875284611965060) (lf 9076870068535266164902) (lf 109962437656616)) (node (lf 11879686309) (lf 14832738445) (lf 16980549845) (lf 139653412798566)))) (node (node (node (lf 4630814725) (lf 4058562945784431820814) (lf 14966972559) (lf 140754200477928)) (node (lf 6493974569610265067656) (lf 855784546461073558) (lf 8255135771) (lf 3219847)) (node (lf 119859250946194) (lf 17114341567) (lf 53332690051153) (lf 3293515)) (node (lf 127005338443943) (lf 963883583378350214) (lf 15906480301) (lf 117659958689846))) (node (node (lf 4764917767) (lf 26941055115281) (lf 1008921229322191048) (lf 68726792364093)) (node (lf 3556941843) (lf 12819325083) (lf 8389369947) (lf 3293463)) (node (lf 999903581619568790) (lf 35738154827808) (lf 1892579) (lf 3342701)) (node (lf 468400752277372936) (lf 936859236700815496) (lf 1007715) (lf 116561655005256))) (node (node (lf 40134926016521) (lf 3557187603) (lf 51132995510293) (lf 69827243532351)) (node (lf 47832446984211) (lf 68723570810925) (lf 139103322218701) (lf 3326247)) (node (lf 15100813457) (lf 1459208065542299652) (lf 61029808136231) (lf 109960827043856)) (node (lf 1532077) (lf 6241755205) (lf 2056419) (lf 1753174))) (node (node (lf 9887797121270329483268) (lf 1098981675319574692) (lf 51682885648406) (lf 141304359002305)) (node (lf 12282159239) (lf 35738356211759) (lf 15101321435) (lf 3326271)) (node (lf 12148056197) (lf 56630687899719) (lf 66527500754985) (lf 1376296)) (node (lf 12684992677) (lf 5436465223) (lf 16443416757) (lf 138555109113976))))) (node (node (node (node (lf 155655) (lf 15906218125) (lf 5302181903) (lf 17114783975)) (node (lf 9731956871) (lf 1499191) (lf 999917328870719638) (lf 141304224751809)) (node (lf 10805764233) (lf 11732417495893935570990) (lf 15101321423) (lf 3342661)) (node (lf 56628003282983) (lf 12027736546106405347334) (lf 15638257833) (lf 105565196386356))) (node (node (lf 11074117765) (lf 12819226791) (lf 53331750395977) (lf 8389615675)) (node (lf 1204243) (lf 9076653868811560468630) (lf 16846151899) (lf 3318163)) (node (lf 6241394709) (lf 140200551833775) (lf 53332622934048) (lf 3211615)) (node (lf 127005338427527) (lf 40136939708425) (lf 69826438291503) (lf 138550679928886))) (node (node (lf 13355786375) (lf 97318524493969) (lf 6107603027) (lf 141304224653533)) (node (lf 5704687637) (lf 68723839311931) (lf 6510321741) (lf 3244321)) (node (lf 6509830161) (lf 141300197728417) (lf 1099008067021586628) (lf 3252619)) (node (lf 128104984289417) (lf 745549) (lf 679987) (lf 138551887888456))) (node (node (lf 13490004103) (lf 12550840499) (lf 121510330785941) (lf 69826371108926)) (node (lf 12282159251) (lf 139100906021045) (lf 53332690034775) (lf 3309867)) (node (lf 29140078338053) (lf 14295834821) (lf 131407277777095) (lf 1179664)) (node (lf 3288702989) (lf 14832771277) (lf 1728691) (lf 1835104)))) (node (node (node (lf 1204359) (lf 4228259887) (lf 14027448519) (lf 16577781943)) (node (lf 13892706439) (lf 34638307581975) (lf 9076798001593970114710) (lf 1157564759124410560)) (node (lf 10067542152) (lf 12953575611) (lf 17114587355) (lf 3260743)) (node (lf 56628540203047) (lf 127008023060679) (lf 15638012073) (lf 126455917625396))) (node (node (lf 13221798021) (lf 16040583343) (lf 12396644407632502292496) (lf 13946306041455445753914)) (node (lf 3025491222364862709779) (lf 8254890043) (lf 9224371956933029675162) (lf 3211529)) (node (lf 270233571573268492) (lf 35738356260913) (lf 1013431976714698912) (lf 3162467)) (node (lf 1035927981531652230) (lf 468414498119122952) (lf 140203773452495) (lf 117660629778496))) (node (node (lf 13355901063) (lf 106114751766673) (lf 14430150867) (lf 9445872513900345131228)) (node (lf 117110136283283) (lf 35738221977645) (lf 8389369941) (lf 3260709)) (node (lf 1319057) (lf 9445602264933595480224) (lf 1099008066618687652) (lf 3219847)) (node (lf 1044931881915957384) (lf 1794253) (lf 2007267) (lf 126458065109076))) (node (node (lf 13490004101) (lf 1482805) (lf 1098995421161226388) (lf 9445881521099734106302)) (node (lf 1761431) (lf 139100905971885) (lf 69825498701903) (lf 3227955)) (node (lf 95119098552453) (lf 117111747289221) (lf 9076870068535266394278) (lf 98967321215016)) (node (lf 7315234853) (lf 15906480325) (lf 16712114389) (lf 1884262)))) (node (node (node (lf 4630585349) (lf 7449468967) (lf 16040714439) (lf 1153058410315284712)) (node (lf 2951695233922430500872) (lf 34088551759894) (lf 6376087635) (lf 3162371)) (node (lf 1270064576834265106) (lf 140200686117047) (lf 17114587343) (lf 3195211)) (node (lf 10847144912193109417990) (lf 118211393151111) (lf 200118431744044) (lf 105565330604086))) (node (node (lf 2617319431) (lf 35737416622121) (lf 123709085556937) (lf 17114816731)) (node (lf 12013723795) (lf 8254873627) (lf 6510321755) (lf 3244303)) (node (lf 14966841505) (lf 35738289143856) (lf 1153045214430625952) (lf 3342691)) (node (lf 26940786663433) (lf 128107132035271) (lf 139654017630414) (lf 136352327729216))) (node (node (lf 40133315338247) (lf 1466419) (lf 14430134419) (lf 9335178535360133824700)) (node (lf 117110136283269) (lf 68723839311917) (lf 139103053766869) (lf 3211559)) (node (lf 15100813457) (lf 46734412161093) (lf 61029808365639) (lf 98965710602256)) (node (lf 483375) (lf 5436448837) (lf 2023651) (lf 139652204838996))) (node (node (lf 110512261177481) (lf 32988905898004) (lf 52232641470487) (lf 9408965512754617893054)) (node (lf 12282159251) (lf 1564735) (lf 12913288357382577635406) (lf 3211583)) (node (lf 11342749829) (lf 1630279) (lf 9076870067985174806694) (lf 117659019165736)) (node (lf 12685025453) (lf 15906480269) (lf 16980549813) (lf 2031736)))) (node (node (node (lf 10000343173) (lf 11879702695) (lf 16040714383) (lf 140754200461544)) (node (lf 7674566190327676371080) (lf 1107989974220161190) (lf 4501428942933745877018) (lf 3227907)) (node (lf 4093911067) (lf 12819325111) (lf 53332690051105) (lf 3342667)) (node (lf 100616656707719) (lf 1035941177416278150) (lf 139104127393965) (lf 123157516910646))) (node (node (lf 4765048839) (lf 35737416605713) (lf 941365585509941392) (lf 68727664902236)) (node (lf 5704425491) (lf 9224227824150620029082) (lf 53332555767885) (lf 3326231)) (node (lf 999903581619536014) (lf 106115691421873) (lf 15906709701) (lf 3211631)) (node (lf 468400752277356552) (lf 1044945627757707400) (lf 1007699) (lf 117661166649416))) (node (node (lf 9740061023700435124228) (lf 3959873587) (lf 50583239802948) (lf 69826438225983)) (node (lf 47832446984199) (lf 8389107765) (lf 139103053717709) (lf 3162411)) (node (lf 15101075617) (lf 1459212463857246212) (lf 495453140528414790) (lf 116557896908816)) (node (lf 1532079) (lf 7315497029) (lf 2056403) (lf 136353804124246))) (node (node (lf 95117487743109) (lf 1098981675319574676) (lf 47834259308566) (lf 141304358969569)) (node (lf 14429642887) (lf 69823350956087) (lf 123710025162959) (lf 3350935)) (node (lf 810742502202318980) (lf 47833655336967) (lf 57731273269289) (lf 136350717116456)) (node (lf 11611185293) (lf 6376005711) (lf 17114800375) (lf 139654620758136))))) (node (node (node (node (lf 141838207991812) (lf 8707709976289488437388) (lf 7449862223) (lf 17114783959)) (node (lf 96216999387271) (lf 34638307680295) (lf 1108007568553951382) (lf 141304224555201)) (node (lf 87970997764232) (lf 11732696719620923932718) (lf 17114603743) (lf 3162439)) (node (lf 30239321546759) (lf 118211393167559) (lf 128108608430249) (lf 109963242962996))) (node (node (lf 13221601413) (lf 11745419407) (lf 53331750395921) (lf 8523833435)) (node (lf 1543675923) (lf 1531963) (lf 14967070875) (lf 3326211)) (node (lf 6241624097) (lf 17114325175) (lf 53332622835744) (lf 3277151)) (node (lf 127005875298439) (lf 57729796874311) (lf 1648386740300070990) (lf 139650191573046))) (node (node (lf 11208351879) (lf 106114751783057) (lf 5704933395) (lf 141304224653501)) (node (lf 46732801122309) (lf 4094124085) (lf 8389402717) (lf 3178789)) (node (lf 6510092321) (lf 869299194305052832) (lf 1099008067021586596) (lf 3162491)) (node (lf 792726454291169416) (lf 745551) (lf 67076786634802) (lf 139651399532616))) (node (node (lf 9731907717) (lf 12148170899) (lf 1098999269653364932) (lf 141304358887647)) (node (lf 14429642899) (lf 106115557138605) (lf 69825498701915) (lf 3326251)) (node (lf 1315075283132653572) (lf 117111478853765) (lf 128108608413863) (lf 136349106503696)) (node (lf 7315267629) (lf 15906513101) (lf 9224480056518695862450) (lf 136354475212896)))) (node (node (node (lf 9798992004) (lf 7449485359) (lf 14966989007) (lf 16577650871)) (node (lf 927837190414786694) (lf 34088551858214) (lf 1794139) (lf 1157564759124213952)) (node (lf 10738647176) (lf 140200686117051) (lf 140202699579599) (lf 3293511)) (node (lf 56628540137479) (lf 118210990497927) (lf 136904835670185) (lf 1474612))) (node (node (lf 7231862348606289805445) (lf 16040452239) (lf 123709085573321) (lf 17114833147)) (node (lf 10134659219) (lf 4228341811) (lf 1810525) (lf 3326217)) (node (lf 414364153214615564) (lf 35738356260897) (lf 1153045214564941984) (lf 3195235)) (node (lf 1384489) (lf 468418346611163144) (lf 140203773452463) (lf 123158187999296))) (node (node (lf 13356032135) (lf 106114751733905) (lf 14698586323) (lf 9445872513900345131196)) (node (lf 12147925125) (lf 4362575925) (lf 8389369933) (lf 3309861)) (node (lf 1581217) (lf 1153027620231053472) (lf 1099008067021340836) (lf 3277179)) (node (lf 1044931881915941000) (lf 1794255) (lf 2007251) (lf 1736788))) (node (node (lf 110512261111941) (lf 32988906012708) (lf 9003002017000365523092) (lf 9445881521099733975230)) (node (lf 12282159239) (lf 864795044787683500) (lf 69825364451415) (lf 3277107)) (node (lf 11611218085) (lf 13758931077) (lf 8781695141208057757862) (lf 100066832859176)) (node (lf 7315365933) (lf 13758931085) (lf 16712114357) (lf 136354877866086)))) (node (node (node (lf 2483200005) (lf 4228243471) (lf 13893165199) (lf 140754200477940)) (node (lf 2951695242168969052172) (lf 100617327796375) (lf 8255168603) (lf 3187075)) (node (lf 14698111123) (lf 12953575599) (lf 9371954918371161194702) (lf 3244363)) (node (lf 100617059377319) (lf 127007486173319) (lf 16980484301) (lf 109963377180726))) (node (node (lf 4764803079) (lf 26941189333009) (lf 123709085556881) (lf 17114816699)) (node (lf 14161240211) (lf 12819341499) (lf 68725718605909) (lf 3211543)) (node (lf 855771900466610318) (lf 35738289143840) (lf 1859683) (lf 3178861)) (node (lf 468400752277372964) (lf 128106595147913) (lf 131407076245678) (lf 138551351017536))) (node (node (lf 40134925950983) (lf 3691421747) (lf 981902380739747986) (lf 9445872510601273245884)) (node (lf 954862087049461892) (lf 8389140541) (lf 123709890928845) (lf 3227943)) (node (lf 15101075617) (lf 42336097181701) (lf 61029808365607) (lf 100065222246416)) (node (lf 163831125229612) (lf 6241787981) (lf 2023635) (lf 123159664394326))) (node (node (lf 13490266249) (lf 103915996881045) (lf 52232641372183) (lf 141304359002361)) (node (lf 14429642899) (lf 35738356244535) (lf 123710025195735) (lf 3277119)) (node (lf 12148121765) (lf 47834058006599) (lf 1908841) (lf 123156577386536)) (node (lf 11879686285) (lf 8707854109071898083468) (lf 2007253) (lf 2064508)))) (node (node (node (lf 11074084997) (lf 12819243183) (lf 8781650092566125265038) (lf 2056315)) (node (lf 7674638256168252850316) (lf 1107989974220161174) (lf 14967087323) (lf 3252619)) (node (lf 4093861909) (lf 140200551866551) (lf 53332689952801) (lf 3178833)) (node (lf 127005875314855) (lf 1035945575865442438) (lf 138554371571884) (lf 126456051843126))) (node (node (lf 9597689991) (lf 35737416572945) (lf 1008921229322190992) (lf 68727664902204)) (node (lf 46732801122323) (lf 1548349) (lf 68725987057749) (lf 3244315)) (node (lf 999903581216882830) (lf 141300197744829) (lf 15906709669) (lf 3285391)) (node (lf 97318121824393) (lf 1044949476249747592) (lf 1007667) (lf 123158724870216))) (node (node (lf 9740205138888510980100) (lf 3691405331) (lf 50583239802900) (lf 69827176546398)) (node (lf 1252030384766599174) (lf 8389107757) (lf 1008927827197329612) (lf 3195179)) (node (lf 1351717) (lf 117111747322053) (lf 495453140528414758) (lf 117657408552976)) (node (lf 12483674284) (lf 5167947789) (lf 2056371) (lf 138552827412566))) (node (node (lf 112711552868493) (lf 1098977826827436180) (lf 51682885550102) (lf 141304358969537)) (node (lf 14429905047) (lf 69823350956079) (lf 140202833862871) (lf 3178821)) (node (lf 1368103) (lf 56630687948871) (lf 66527500509225) (lf 138549740404776)) (node (lf 15906218149) (lf 7449747535) (lf 16712130791) (lf 139654889193596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa8a400c37b08f1 0xa0a14dc29b0bb2 0xa7a13cc2790ba2 0x188433142a384c6) (w 0x2016221847a9007 0x201e31e85bd08b9 0xc3e187831903bd 0x194a404c5bd0cc5)) (q (w 0x120a329c6570b96 0xa4a32bc6070a1e 0x11fa405c5610b86 0x17342a7480d86f6) (w 0x60414745498a92 0x1b840b381d70606 0x1a7434b869f0d8e 0x23a2a7c0070d2a))) (q (q (w 0x178c2b6480f845e 0x177433548118bb2 0x16fc14848138bae 0x205e27d83d0902b) (w 0x171423d48198a0a 0x11c42e784689037 0x11c612b829088d3 0x20762f9862f0c99)) (q (w 0x121a40fc44308bd 0x208e07688218c0e 0x38c412c0e9001d 0x12142eb848a904f) (w 0x122e27e8387090b 0x46a414c36708d9 0x1eba415c26b04d2 0x1eda416c6850d06)))) (q (q (q (w 0x20b641687e90d12 0x20be3f481570f6d 0x77a418c151021d 0x43a186c30d062e) (w 0x19ec3284317829e 0x34c23548338c5e 0x20de2218478906b 0x186e30e85c90c35)) (q (w 0x194230ec74d0e29 0x17d441948398c5e 0x1a04297483b85d2 0x20fe0ab8507107b) (w 0x19e431782ed0ca1 0x54418b87ae9083 0xe3c0284843821e 0x211e193829a908b))) (q (q (w 0x21263048327053d 0x212e3b8858b0f69 0x21363b8858d0f51 0x15c2427c58d0a89) (w 0xad408a4851871a 0x183c14f42b58936 0x214e1c684888937 0x121a42ac5e90c2d)) (q (w 0x16f432f48578a02 0x119a42dc47910b3 0x18bc327485d86be 0x20d62fd883490bf) (w 0x198a430c38f0909 0x19e441c486385fa 0x219635b80de9073 0x382433c5d904f9))))) (q (q (q (q (w 0x9240ef48698d6e 0x85c109828e90d7 0x85e12b82728427 0x16fc12c865f0611) (w 0x1eec069878690db 0x1e0c069879890df 0x1a9635286ba90e3 0x1aee2f485f30fa1)) (q (w 0x21ce3c980d30fa9 0x21d63c780d30f9d 0xf2437287290e35 0x180430b487783ae) (w 0x21ee301861690f3 0x1026202840910b5 0x3a2c7c58f0c31 0xba4328487d871e))) (q (q (w 0xd3a440c5f510ff 0x1942441c14f0636 0x1b9a442c4af057e 0x11aa373c1d70d52) (w 0x182414f4887889a 0x222e0ce829a9113 0xc3c1a4488d8626 0x77a1a4c2e902d6)) (q (w 0x144c411488f8c66 0x2246131827c9047 0x224e1de83e3077d 0x77a35ec6a90d79) (w 0xc7c0ef489583e6 0x1e2c0ae8784863f 0x22662218460912f 0x198a44dc5010909)))) (q (q (q (w 0x1794150489d8c4e 0x18c4256489f8bae 0x228e0a781069143 0x1182452c6090541) (w 0x1b940eb48a78b8a 0x22a62fe86168dcb 0x22ae0a885070a65 0x3a456c60f0541)) (q (w 0x22c607788af81ca 0x131c459c2dd0c81 0x22de1b2846c916b 0x190245cc0730211) (w 0x188432048bb895e 0x22fe1f38544917b 0x1862460c2fd051d 0xb4445e48c38bd6))) (q (q (w 0x231e12b826e918b 0x145a464c3ed0b3d 0x16fc32044a7894e 0x23362e282709197) (w 0x1cf2467c4eb08f1 0x16a4468c3c90c3a 0x23560af81b691a7 0x218a46bc3530755)) (q (w 0x236627588c10b7e 0xa3a46dc2cf0675 0x18bc33548dd84ae 0x1b843a2869c91bf) (w 0xd4c2a248e1800e 0x1a5c37f835c91c7 0x167a472c3c90e26 0x239e2a2854b03fe)))))) (q (q (q (q (q (w 0x11ba474c2ed03bd 0x9fc13c85e50c92 0xb9617288e891d7 0x6e2474c3750755) (w 0x1a6c43248ed8036 0xa3a34dc0070d32 0x131c294486585ea 0x4fe08d813e91df)) (q (w 0x1172478c443119d 0x165c2a248f386a6 0x23de2cb854691eb 0x1a9a47cc17704f5) (w 0x7e446446a78d52 0x5cc2a381cf0a96 0x23ee05c84628d53 0x9f418e81fb03bd))) (q (q (w 0x23f613182a304fe 0xa7a47fc2690bcd 0x238c22e49018626 0x1a5c37f835a91c7) (w 0x24161e487131207 0x18f2483c26903bd 0xbf446e49098c42 0x243627184789217)) (q (w 0x1304487c0c508bd 0x244e2df828e9223 0x77a48ac4290a51 0x95c14949178c6e) (w 0x1a7c34e80069233 0x9cc2e2845e8d3b 0x164c1a988068d3f 0x1d0a48dc5470a96)))) (q (q (q (w 0xf7431e491d8dce 0x1a5c39b8594923f 0xa7a490c3c90e26 0x24960d18923920e) (w 0x77a493c26304f5 0x23840eb49298336 0x24ae0bb892691c3 0x9c2496c5bf04e1)) (q (w 0x24c6168892f84ae 0xa3a370c6e103ad 0x1c5c1e449338b86 0x24d617081de8e2f) (w 0x117449bc5bd0c81 0x24ee2cd85469273 0x9f249ec02904f9 0x166432a493f83f6))) (q (q (w 0x250e2cc85469283 0x11724a2c5bf0cc5 0x1a540034947897a 0x130422f46978d2e) (w 0x1c48186949293 0x240e260881e8d2b 0xc124a5c4c10a49 0x1c543a6894d8dea)) (q (w 0x110c23e494f8792 0x254e317866c92a3 0x24724aac4431221 0x198c10c85a905f2) (w 0x12bc235491d8cbe 0xdc42a549578172 0x256e193867492b3 0x9c24aec6211169))))) (q (q (q (q (w 0x95413848cb9196 0x258606c829292bf 0xa7a4b1c2dd04e1 0xdc4234496584aa) (w 0x25a61b2846692cf 0x25ae3ba84eb0f01 0x25b6228826b0bcd 0x159e2b385ff1185)) (q (w 0x2024b7c5ed0c31 0x534050809f00ce 0x25c605c810a813f 0x25ce16e80c504e1) (w 0xeba4bac0b10271 0x1134243497780a6 0x25ee11f833a92f3 0x1c924bec0d908f9))) (q (q (w 0x13d627a83c90c3a 0x44230ec227011d 0x17bc30c497f80ee 0x24d617389349303) (w 0x9fa0fdc1fb05e1 0x774178498382f6 0x57c13a498583b2 0x140429649878a96)) (q (w 0x262e206852c9313 0x24624c6c44d08d9 0x3ac14f498f82fe 0xb7426686409323) (w 0x2656266881e9327 0x162430d4997818a 0x11f42e0855c9333 0xd2c12389349337)))) (q (q (q (w 0x14fc13d499d869e 0x185c2e985d90c9e 0x9ea29fc5ef0c36 0x7e432785df03e6) (w 0x2686266845e933f 0x185a4d1c0890141 0x16bc0ef49a58bda 0x88c0fa8250934f)) (q (w 0x249a4d4c34f0696 0x120a49ec263127a 0x12224d5c45309ee 0x26b630780f908aa) (w 0x26be1a881f304f1 0x26c632086210ff9 0x160430a49b38d02 0x26de283866e936b))) (q (q (w 0x1e5a4dac5ff1369 0x13c15049b98b12 0x10542dc49bb809a 0x168c2d28876937b) (w 0x27062e08560937f 0x6aa4e1c53b0ad9 0x6242b149c5844a 0xa7c4dd89c4938f)) (q (w 0x271607984890542 0x33c088801f04fd 0x272e30188c29393 0x136c4e6c4350a69) (w 0x2746310865e939f 0x11b24e9c5010a65 0xdd42ba45418a82 0x42a4ebc5a113ab))))))) (q (q (q (q (q (q (w 0x11aa4ecc10f003a 0x12bc23449db81a2 0x17fc2c088c293bb 0x9f415b81fa93bf) (w 0x8741a741fb84fe 0xb9c49a830d13c3 0xd44126830c93c7 0x22411849e58696)) (q (w 0x24d44f1830d048e 0x9f24f1c9e505ce 0x12bc05c86510bbe 0xa724f3c45d08c2) (w 0x270423e49e98346 0x27b626688bc93d7 0xa724f7c3750ac1 0x9e24f8c609062a))) (q (q (w 0x1f024f9c01d003e 0x15324fac57f0af6 0x12c0d449f78b26 0x1f620d4c2250532) (w 0x225214cc7cd0886 0x1142b84895843e 0xa0c132889493f3 0x11b2141c35104fa)) (q (w 0x178c13d49fb81a6 0x178c13f49fd8b9a 0x11344fd49ff8b9a 0xf9c29a4a018bf6) (w 0x1a9e35380069407 0xec2502c4ff0909 0x69c15043b180b6 0x260e2fc8982940f)))) (q (q (q (w 0xc7a504c37b08f9 0x8a414e431f864a 0x182431783250cda 0xa8c11282a09417) (w 0x18344f44a0d84c6 0x283e30682a293d3 0x144508c37508f1 0x284e1c883be80a3)) (q (w 0x208249fc93f04fd 0x8fc3b24a1589fe 0x28660678982942f 0x4f250dc37b0f61) (w 0x2876191829b044e 0xa8a50fc21d0535 0x283447e4a21863e 0x28863048a2091fb))) (q (q (w 0x288e18a86090545 0x282e1318a0b05c9 0xd3a512c68910f5 0x28a60ab8a27861a) (w 0x11aa515c04b0539 0xb8c0ef4a2d89b2 0x3144d04a2f85d6 0x7640ee82f29463)) (q (w 0x28bc111895285e7 0xc4450f834e9467 0x28d6010846c943f 0x175c2e480d10222) (w 0x28e6189829a946f 0x198251dc0eb0215 0xb5c3d24a3d8c42 0x290616b87c4947f))))) (q (q (q (q (w 0x2122521c57f0f85 0x1532522c26301d6 0xc843374a478bb6 0xd2a524c91703be) (w 0x19ca141c2e90506 0x203a338c6710ba6 0x11c30e4673883a 0x203e30182a28c3b)) (q (w 0x2102525c60112dd 0x3ec44648418bea 0x23de2f888f6911b 0x26424a1c5f11285) (w 0x17dc4ac49918c06 0x27ee2fd89fa92b3 0x23aa4cfc2ed133d 0x183449248eb8bea))) (q (q (w 0x27960a989e4924b 0x26ca204c4f10811 0xd0c51949b38d12 0x278e0a989e29467) (w 0x21b2354c5ef0d51 0x17d44f3486d84ae 0x1a8e351800693cf 0x1a34cc699000d)) (q (w 0x1b740eb40078d42 0x1b7636f81d68d43 0x9820ebc6e303ad 0x1bbc13046df8dda) (w 0x98637882608dc7 0xf22376c7130791 0x1c641e446ef8e2a 0x1c4e38d83c88de3)))) (q (q (q (w 0x14e21e4c71d0791 0x1cd429c47158e62 0x1c6e39785388e33 0x14e238ec7330a71) (w 0x1d3c31645398e5a 0x1cbe3a9862c8e5b 0x18b2398c74b0c59 0x1d1c31647338ea2)) (q (w 0x1bce3a486f28c5b 0x1c1a369c7490da5 0x1d2435047078e92 0x1bb63a486ec8d43) (w 0x18b229cc7490a71 0x1d34364462d8e92 0x1a663a686988d93 0x1bba36ec74d0db9))) (q (q (w 0x1d3438d46ef8e9a 0x1cc63a687308e37 0x1b5a365c7450d95 0x1d1438046d78e8a) (w 0x1c2e3a2870a8e03 0x1c5236fc7450dbd 0x1cfc36647158e8a 0x1c3639f870c8d9b)) (q (w 0x75a003c73f000d 0x1cfc37841d78e7e 0x1ac639486b08de3 0x1c3a381c7290e05) (w 0x1ca4391470f8e52 0x1a8e39486a28e47 0x1bea389c7290e25 0x1bf436846fb8dfa)))))) (q (q (q (q (q (w 0x1b6e37e86da8da3 0x24f2357c6fd0d5d 0x17d44cf46fd8bde 0x1cd6492829a8e53) (w 0x1aa219ec33d1465 0x183c4e246a98b16 0x17844fb86428e7f 0x17dc234846d095e)) (q (w 0x96c12c88e08e8b 0x1d1e13a827102c6 0x67c3a4c60d0ae1 0x13e428183d08e97) (w 0x1d3e10186508e9b 0x1d460b9826704fd 0x11823a9c31f1111 0x3440074925818a))) (q (q (w 0x1e324cfc0cb127b 0x1a724e2c78706f6 0x11fc2258a3386fa 0x5c413f4a4d88f6) (w 0x20d4228800e949f 0xcf418c834e94a3 0xc441a7433d945e 0xcf619e834a94a7)) (q (w 0x9c252ac02904f5 0x7e44474a57914e 0x2382447c6530ca2 0x19ba52cc1850316) (w 0x91c0ef4a5b8c5e 0xbd41a34247849a 0x2976273889c849b 0x122252fc5df0ca9)))) (q (q (q (w 0x97c1484a618bba 0x98c07f890094c7 0x12c422e49018c1e 0x299e273852494cb) (w 0x6540db4a698962 0x29b63038a5a94d7 0x29be189831b0f4d 0xa42538c50907a1)) (q (w 0xc6c5364a738b8a 0x299a53ac67b0a26 0x6242b04a67896a 0x29e61c583ba94ef) (w 0x217253dc3f10ca1 0x142c1e8485d89ba 0x61c1494a7d8a22 0x2a0633d8a5a94ff))) (q (q (w 0x2182541c4af08bd 0x75c37b486181fa 0x1bde15481d7860e 0x1212542c25d0b8d) (w 0x18943204a878a22 0x19d2545c2cb1513 0x3f40074a8d8c0e 0x1982548c0f7151f)) (q (w 0x217a549c20d041e 0x244c5494a958cf6 0x1ba2489c20d0416 0x1c7a374c2410d42) (w 0x2a5e215871f8dda 0x2a6612e8301051d 0x158254dc32714b5 0x82c14a4a9d8b86))))) (q (q (q (q (w 0x8341474a9f841a 0x2a8e0f186429543 0x1582552c2c51511 0xba41404aa78076) (w 0x2aae203855c9553 0x22462fa82e91121 0xc1a553c039154d 0xb9414043078566)) (q (w 0x18a43314aad8bea 0x1eca558c2f9155f 0x1fdc3fc8ab38cf6 0x2ade1c6856a956b) (w 0x13b429383ff0cbd 0x2aee17c83369573 0x6e255ec02d001d 0xf741e44abf802e))) (q (q (w 0x2a8e0f38aa29583 0x121a561c2f50cc5 0x18a43304ac58bca 0xf541ec8806958f) (w 0x1d0e3a185a8900f 0x2aea564c6230c81 0x8e43724abb858a 0xbfc19c4acb846a)) (q (w 0x17ec06688b6959b 0x47e08f849c959f 0x1212568c44508b9 0x1212569ca9114fa) (w 0x2b5e06c8ad586ea 0xeb256cc3cf09c1 0x60c0dd4adb86a6 0x2b7626385248307)))) (q (q (q (w 0x2b7e26382d70c81 0x1c4a4f7c9ef0919 0x2992273c4ed09ce 0x12bc2924a65888a) (w 0x2b8e2d0866495c3 0x217a572c0ff1091 0x105433a4ae78cee 0x2674116893495d3)) (q (w 0x26760a989e513c6 0x9fa4f1c4270a51 0xdd42464aeb8bbe 0x12fc3d24aed81b2) (w 0x2bc61c383d095df 0xee2579c38d0909 0x11b257ac3bf0042 0x295413e4af7819a))) (q (q (w 0x2be611685b694ab 0x2b9a536ca6d11be 0x11540074a7b94f6 0x2aae1bc8aaa95cf) (w 0x16541ad87030e71 0x117c0f7801915f7 0xbec0c6828e95fb 0x2c060c7829295ff)) (q (w 0x2c0e1ff83fb0ab9 0x157a582c5090905 0x187c2dd86750b42 0x159c2b64b078c82) (w 0xb4431f45678ad6 0x159420a839c9613 0x2c2e21485268acb 0xa6a586c1471295)))))))) (q (q (q (q (q (q (q (w 0x10bc2994b0f81b2 0x23a589c5051623 0x8ae09d81390456 0x22a242ac68310a9) (w 0xfcc040467d8cfa 0x27405081f70046 0x2762f6846c8047 0x3240fbc065001d)) (q (w 0x4421f9c10b021e 0x26ba58ac06d019e 0x26be340830f05ce 0x1a1c141c5f50505) (w 0x2c663018854962f 0x1e258dc4d908d1 0xd2a58ec0d7001a 0xc4c50f8b1f945e))) (q (q (w 0x182419e4b2181d6 0x1834503433d862a 0x2c8e15c811a940f 0x13f4592c0450739) (w 0x215a593c4870912 0x164c2a4485781da 0x27e602189f89653 0x22a2595c5eb0cf9)) (q (w 0x10c08648a98cfe 0x3cc2434b2d8542 0x2cc62cc864e965f 0x254a19ec67b0679) (w 0x19c0884b338cf6 0x17a43428616966b 0x3cc44f8488966f 0x2ce62c488c2913f)))) (q (q (q (w 0x2cee24384130739 0x180459ec4550912 0x2d06074810e967f 0x3a5a1c061029a) (w 0x3c40874b4581c6 0x1040884b4780c2 0x27fc2a54b498216 0x19ce33986749697)) (q (w 0x2d36113860d0355 0x152a5a7c4030709 0x4f25a8c5c90baa 0x177c339408f811e) (w 0x2d4e2fd827c8ce7 0x5fc4e0c9c11001 0x203417a80d90536 0xdec2bc880316ab))) (q (q (w 0x2d662ff861496af 0x179432a854308dd 0xc8c4c84b5b8bbe 0x2d7e221880096bb) (w 0x12225b0c067020d 0xd942344b63889a 0x180c515880e96cb 0x5fc14d480f84c6)) (q (w 0x160429d85669457 0x102420545678bfe 0x102e22684668813 0x23e25b3c5fd14b5) (w 0x91c1a348f985ce 0xc2c44a415382a6 0x4045b14b69924e 0x12cc272852496d7))))) (q (q (q (q (w 0xb54551833a96db 0x124424a845e96df 0x2dc629d85e6892b 0xbc25b9c5ed13b5) (w 0x15dc2a54b758406 0x2de60c4829296ef 0x2af25bdc2d713d9 0x2af613c827d04ce)) (q (w 0x16243094b7d88de 0x2e060a8852e96ff 0x159e33285a10acd 0x2c325c1c2d71179) (w 0x8bc09e4b8589d6 0xc640a78b878ce2 0x2e262fb846a8633 0x18142d683890ad5))) (q (q (w 0x2e2e0b982788713 0x208a5c6c2ad1509 0x13f44c54b8f889a 0x2e4616782709317) (w 0x2e5612b8b93818a 0xeb25cbc3690775 0x1d425ccc10900a6 0x53c0854b9b8bf2)) (q (w 0x2e7e3058488973b 0x1d125d0c1ff02f9 0x3645ce4ba386ca 0x2e9e03b810c974b) (w 0x19c2429c60b10a5 0xbac3274ba98a0e 0x2eae2cc85f10c5e 0x28b25d6c6cb02cd)))) (q (q (q (w 0xca44db4a2d8be6 0x2ebe34185fd0c5e 0xd2a5d8c58b0c35 0x104c2444bb3829e) (w 0x5740854bb5890e 0x2ee63008486976f 0x41a45cc14d1171 0x2ef60a68bbb80e2)) (q (w 0xcda5b3c67716cd 0xfac2364bbf85fa 0x8fc19c4bc188d6 0x2f1631088629787) (w 0x11a25e3c4af1701 0x1342434bc989ae 0xe542424bcb8906 0x11345e540fd81fa))) (q (q (w 0x5cc13f43958c02 0x2be43374bcd8bb2 0x2f3e2fe8af98cd6 0x2f1246cc18911b1) (w 0x2e43a24bd189d6 0x2f4e137827102be 0x22da5eac2571721 0x17cc42e48b78bee)) (q (w 0x46a5ebc44d10bb 0xd1a255c6330956 0xe3c4494bd9861a 0x12a4251846a97b7) (w 0x2f7e0a1833897bb 0x14ba501ca030ca5 0x2f525f0c68702ba 0x14044304be38172)))))) (q (q (q (q (q (w 0x2f96074810890c3 0x2d024b1c25712c5 0x2e444c4b4180ca 0x2fa60698b6497cf) (w 0x2fae0e48225069d 0x4225f6c1430675 0x8142cf4bef8172 0x2fce22888b697e3)) (q (w 0x14b25fac53b0a95 0x13dc4504bf78a0a 0x21fe343887e9143 0x12b25fcc2fd0669) (w 0x19c2256c4f90c6a 0x2e5a5fdc40f0822 0x17743264b9780da 0x17cc1f183e708ce))) (q (q (w 0x2ffe03683ba97fb 0x25ca600c15d0a65 0xbf41484c0384ae 0x80c2cf4c0584ae) (w 0x17fc2c08980980f 0x302e17a813a9813 0x230a606c5fd1185 0x11544294c0f8c02)) (q (w 0x304e05c892e9823 0xeea60ac147066d 0x3c42428065081e 0x306625f845c982f) (w 0x2506172894103bd 0x102a60dc0d3110d 0x142c2434c1d86ca 0xbd41524c1f88a6)))) (q (q (q (w 0x308e22984869843 0x1d462fc80c90ea1 0x1512612c26b0541 0x173c2f0854b1742) (w 0x309e16783369743 0x43a5f9c0cb17e5 0x30ae0778c2980ca 0x1582596c0ef1659)) (q (w 0x183c1524c2d82fe 0x256e304895a985f 0x30c62f486770c2d 0x119a619c3150535) (w 0x207261ac4d90be6 0xa8261bc4d90cf2 0x17ec13f4c39833e 0x5440854c3b81a6))) (q (q (w 0x84015810c987b 0x10c022889e987f 0x183c4bc489f8c1e 0x5743438b209883) (w 0x310e3018b389643 0x311613185f904fd 0x5f2623c077021d 0x5cc62241fd83fa)) (q (w 0x324067800e9893 0x121c1cc8ae69897 0x2382573c60b090a 0x2bfc14982f7014e) (w 0x88c2dc4c4d851e 0x5cc132827a989f 0x21ae121886a98a3 0x15aa629c60d0539))))) (q (q (q (q (w 0x183447f4c558c0a 0xc04181887691ff 0x158410a819098af 0x14ec3a541918aba) (w 0x2fc06386a698b3 0x25d6057897498b7 0x228626984531141 0x2506191831d1281)) (q (w 0xf4215dc2bb0235 0x1fb262ec42f086a 0xadc0ef4c5f8af2 0x3186328864d0406) (w 0x3072631c0eb0535 0x114c5824c1d8bee 0xaec09c4b058c0e 0x319e16d864098cb))) (q (q (w 0x95c12d801b0d35 0x31a622d827104ea 0x3162635c0f30909 0x29fc0b34c598b0a) (w 0x1b8435186cb01ba 0x7b43214c6d8dca 0x8bc20e85b698df 0xb6c637826e845f)) (q (w 0xa4c01e847c98df 0xfec1c24c7181ba 0x31d60a6810698e7 0x22f263bc0b9103d) (w 0x3545274c79895e 0x13fc63540d58bf6 0x270e0d189c298f7 0x43a42cc85908f5)))) (q (q (q (w 0x136460d4c7d913e 0x179413f4c7f8bea 0x320e02983169903 0x22da642c1771285) (w 0x14ec55b4c87889a 0x32261ee83aa956f 0xdca645c5ef10f1 0x17742464c8d87da)) (q (w 0x176461d4c8f8cea 0x10a4477496f92de 0x324625f881e91df 0x2b9a649c6050cdd) (w 0x32560a880ed13b2 0x2b3a429c0ed10a5 0x53c5ec4acf88a2 0x17e41708c5097b3))) (q (q (w 0x32661d18520992f 0xe6a64dc8d10b55 0x41a64ec56d082a 0x1d2a64fc0ef00c6) (w 0xdd44be474b993a 0x141c297497d8882 0x9144d14c9d82a2 0x268e03b8108848b)) (q (w 0x233a650c40f0a69 0x2ae655c83fb0b7a 0x149a4e1c60d1385 0x275c42c4ca38842) (w 0xa7406c85e308fe 0x275e275860d0536 0x3042652c06b0221 0x11344144c1181ce))))))) (q (q (q (q (q (q (w 0x280e26d8a029053 0x28b256acad50ac1 0xfd45f84ca7889a 0x221e2f6888687eb) (w 0x2eaa5dcc44d1771 0x17f46184bab8cf6 0x306e2fd8c1a97e3 0x2ff24b4c5f712d1)) (q (w 0x183c5b54bfd87ca 0x21fe2fa887e96d7 0x2cfa618c5f918a1 0x18bc53d4b3f801a) (w 0xd2633d834894f7 0x2df2536c60714d9 0x90c5f54b7d8bf6 0x2b661e58ad897d7))) (q (q (w 0x15be2b785d50ae5 0x201a2b9c67714f5 0x13ac40048078992 0x12c425e83c894f7) (w 0x32a638c85c698a3 0xdec06d82890d4e 0x11e423d880306fa 0x110c22e844306b2)) (q (w 0x32b633c88de9957 0x2a6a066c0cd1735 0xaac1474a9b8c12 0x24cc2af4caf8552) (w 0x1572499c20f041a 0x19ec6494cb186f6 0x170422f4c938c5e 0x1e9452287fe9967)))) (q (q (q (w 0x39c0074cb58f22 0x3400480d6996f 0x1bbc39284f29973 0xf2425b845c9977) (w 0xa4a65ec6a70d2a 0x117265fc0db04be 0xeba48fc4c9123e 0x33061bb883707fa)) (q (w 0x2cd2661c1e102d1 0x3240854b35819e 0x5740884cc581ce 0x332626388bc998f) (w 0xdc42a683f5005d 0x5c413c89ff05d2 0xfd606985fb00d6 0x332e1fa87511049))) (q (q (w 0x1d4400780631145 0xfd666583f501a6 0x15d2665c5af0ce9 0x1f0a666c605134e) (w 0x32842974ccf8852 0x334633b88de9943 0x382669c31b136d 0x386148828f0072)) (q (w 0x3356025804f0909 0x335e02080450909 0x2c28080f715cd 0x182c1c689aa99b3) (w 0x189c277865e99b7 0x337e0aa813899bb 0xe12670c8150cc1 0x13c443b4ce38e22))))) (q (q (q (q (w 0x10cc1e84ce589de 0x19e454d4437886e 0x33a62cc864c99cf 0x33ae29383d70a49) (w 0x11ea676c5a30fd9 0x160c55b4cef81b2 0x67c2c2856c956f 0x10a43b44cf18a76)) (q (w 0x1a5c3554cf38f8a 0x59c35186ce99eb 0x33e6278866499ef 0xf2267dc4eb0cc9) (w 0xbdc5654cfd8d4e 0x2b7267fc3370676 0x170c2af4d01828e 0x3e42434d038526))) (q (q (w 0x27da682c4550c1e 0x46a4fbc5e30ba2 0x422683c0b70952 0x2112684c0f119ae) (w 0x21160788cd519ae 0x17942eb80f3053d 0x31060798c409a17 0x3436573839d0909)) (q (w 0x9bc138801719ed 0x34460bc85489a1f 0x344e278837708f1 0x345627484e50e2d) (w 0x241a68bc20f0b51 0x241e14d8753032e 0x346626680c51195 0x33f268dc31f0ce9)))) (q (q (q (w 0x30c05e8d1d86aa 0xddc221899508ba 0x183461c4d1f86fa 0xd9c06884689873) (w 0x348e06c810a9a43 0x349e4028d258172 0x33c2694c0d9021d 0x1141cd4d2b8c1a)) (q (w 0x1c5c38583849a5b 0x34be38a87168e17 0xa3a698c0f30541 0x62414745578aae) (w 0x18842758caa9a67 0x34de0c481ba9a6b 0x442699c2571a65 0x14a269cc10f015e))) (q (q (w 0x34f60a28d3b8982 0x2ce269fc1450a51 0x62448c4b398c02 0x350e221890e9a83) (w 0x1b46a2c0d1198d 0x35263428bb09a8f 0x352e482801b04e9 0x171a671c6a719c5)) (q (w 0x36c23d4d4d8cb6 0x2cce3028b329a9f 0x354606480e30215 0x4326a9c0cb0215) (w 0x43a6aac0e70196 0x25141474d5781e6 0x356e2268c349ab3 0x1dc6aec0eb1061)))))) (q (q (q (q (q (w 0x358623b82949abf 0x1b9a6b1c0f30535 0x20026b2c2c1059a 0x2a744604d679012) (w 0x183c42b4d698312 0x1a9c3884d6b889a 0x21a634c88689adb 0x27026b7c1630379)) (q (w 0x33d402f49c186f6 0xe0406e89ea99eb 0x35c636586e093d7 0x35ce31184b70c79) (w 0x2a760c48a9d051d 0x201422f80d917dd 0x3b42424bef8886 0x17242ec827a9aeb))) (q (q (w 0x35e62718d589aef 0x35ee2448b250211 0x2c3a6bec0bf0d35 0x35846ac4b0f85ea) (w 0x35860c482fd1ad2 0x6fe02181bf0355 0x9ba6bfc04f0739 0x188431f4d8182be)) (q (w 0x20042e08cb09b07 0x361e1a989dc9b0b 0x9c26c4c0490739 0x13ac5ab4d8b857e) (w 0x363612c826e96af 0x363e27685a30cbd 0x15826c8c6a10e6d 0x1c7c2164d9394b2)))) (q (q (q (w 0x365617c8ac68e3f 0x1a726cbc4390a59 0x2ada6ccc6e1030e 0x124431e4ab78c16) (w 0xb2431f4d9b8c46 0x12f42944d9d8c4a 0x368617a83369b3f 0xd4c1fe84010755)) (q (w 0xbfc17c86e49b47 0x369e221891e9b4b 0xf226d4c02108d1 0x1a044414dab8806) (w 0x36be0f0826e9b5b 0x157a6d8c23f11b5 0x2e44bf4db38b76 0x278e26189e29b6b))) (q (q (w 0x1b826dbc0dd0d39 0x63c4f54db9975a 0x84410c855e9b77 0x36f6068810c8abf) (w 0xcd446e81b104dd 0x38400386b88363 0x2b6e0298ada9b7f 0x19026e0c1410215)) (q (w 0xb5c60a4dc3897e 0x2f0e0a48bc29b8b 0x371e5c985c51221 0xe1401b803d0375) (w 0xcec1698da49b93 0x339e2838ce69b97 0x373619c81230669 0x31ca6e7c40108f9))))) (q (q (q (q (w 0x3743534d6d9ada 0x374e33c8a5a9ba3 0x2b426eac38108f9 0x1c141e4835b0922) (w 0xabc15583349baf 0x124c2e3426184c2 0x376e20189d09bb3 0x2b1a639cc7308f1)) (q (w 0x37766d284f11a2e 0x12dc5644ddf8dc2 0x378639384f29593 0x20cc3f98a0f0f4d) (w 0x339c3dc4de394de 0x378a6f2c7af0f2a 0x378e2fa8de505d2 0x379630683130545))) (q (q (w 0x6e40de820b0329 0x37a601e81b89bcf 0x2292649c31b1925 0x1e943ff88a584c6) (w 0x37b6312863e9bd7 0x5a40dd81d10329 0xcca6f7cde71986 0x74c0e881e90612)) (q (w 0x1e92184ccc302d2 0xf5429443339472 0x18a42ad86609be3 0x330c56583310372) (w 0x196c19a4df38d9e 0x15640b485c703d2 0x37cc0dd81bd04c2 0x10043518ce30d9e)))) (q (q (q (w 0x155415585c684c3 0x36943148ac7066e 0x171a6f9c2391596 0x1b3c6f74df58e66) (w 0x37de34c86a30daa 0xf246fcc35519c5 0xbf46b08295030e 0x110c23e840109de)) (q (w 0x34dc66181b89bf7 0x1a8c67186cf0312 0x1e9441d87a69bfb 0x6e466181ba9bff) (w 0x541d286949c03 0x372e6e583389c07 0x381e5588e059596 0x1e443c58ce70f25))) (q (q (w 0x156c3324e098f06 0x274420188769c17 0x383e1bf88769c1b 0x13c43108da70791) (w 0xf5434a4e1189de 0x19942498daa9c27 0x36ae3518da50cc6 0x274440182191c19)) (q (w 0x253e10c894e9c1b 0x54458a8c2b001d 0x385605280db0f2a 0x385e3ce8a450fd5) (w 0x1ee464ec6791939 0x386e52287969c33 0x33741c285550b8d 0x17a70ec3c70926))))))))) (q (q (q (q (q (q (q (q (w 0xdfc7038def0286 0x1b443578e1d120a 0x1c1438186d30e0e 0x1a541ad80ab0dfe) (w 0x381e23c803b07b6 0x1c5c36386d71bdd 0x36c6f74e1f8dda 0xf2436886db0d4e)) (q (w 0xddc1d2837b1c43 0x1a5470a87a89c47 0x171c1458e009c2b 0xdec25c8e209c4b) (w 0x1e1470a8377074a 0x37ba70ac03b07b6 0x14e438c86c70db6 0xe941bd85c71c43))) (q (q (w 0x218c34d8e070156 0x381a431c4790076 0xec1ed869501b6 0x218c2498e2308f2) (w 0x218e23c803b07b6 0x218c703ce150f5d 0x218e2218479100a 0xbd43068e0b0f61)) (q (w 0x5fc131829b0542 0x160c571856e9c17 0x1e5414681890f62 0x3643c287a91c16) (w 0x5fc221847906ea 0x65470e8e0e95c7 0x1b7436a86e10dbe 0x35845a78664832b)))) (q (q (q (w 0x2b2c387819505fa 0x82c5718ab10472 0x5400d81bd0372 0xf6c431800306b2) (w 0x201422184790076 0x38040298830832b 0x241424985c70ab2 0x1c14368844306fe)) (q (w 0x29aa36fc3db06b6 0x50c316830903aa 0xf1c02f85c7047e 0x1b7c1c28def0e3a) (w 0x1c0c05580d90886 0x1bcc01d869501b6 0x1b4437f87070da6 0xf6c1ad87050d5e))) (q (q (w 0x1a5406d8e091c2e 0x387a0eac03b07b6 0x2ac71085c70926 0x124c71243099bee) (w 0xf24357c7190d9e 0xc2406d86a70d46 0x7541bb83a506f6 0xec1ed84431c0e)) (q (w 0x1ebc70c87b683ab 0x1a9635280de8de7 0xe142e3870f0e39 0x22aa1e3c3c70926) (w 0x19e43e18a170872 0x1bcc3f287f90fee 0xd6400a801b037a 0x11e4257880503aa))))) (q (q (q (q (w 0x6da0cac1950886 0x23b434a41d582d2 0x10e6701837b0312 0x1bce1ac837719f9) (w 0x117c23089950329 0x156470041958886 0x124c38285c70da2 0x1a54482835b0156)) (q (w 0x1e92431c03b07b6 0xd441748935143e 0x22ac34387f69157 0x8cc3c787e502ba) (w 0x218c455c01b037a 0xdfc1bd880501b2 0x3372431c44308f2 0x2ac24985c70aaa))) (q (q (w 0x218c00a8e03120a 0xec1ed837b06fe 0x124e402844308f2 0x1c1436986d11bdd) (w 0x1b4e455835b0dfe 0x1b4c1ac83770611 0xec1ed80d90886 0x11e406c84931906)) (q (w 0x33e2184c8050886 0xa2c1e3870b0806 0x1a5400d81b9051a 0xec06d84391c06) (w 0x1a8c35743c787b6 0x110c1ac86f30d4e 0xec06d84391c06 0xc241e3843987b6)))) (q (q (q (w 0xc26402844308f2 0x1fac3ff85d310fd 0x37fc1318a230542 0x1e4c6198782878f) (w 0xdec6f143c7878e 0x1c0c1ad8cb51c12 0x6e400d8cc30d9e 0x1faa249c0d90376)) (q (w 0x382441d8de30dbe 0xe9470180ab196a 0xf1c0bf8493002a 0xec1ed84af01b2) (w 0x1a1c1a840ab8656 0x36b43ff43c785d2 0x1faa249c15d078e 0x1abe24987e91076))) (q (q (w 0x1e443c9850717c1 0x6f411986af0f16 0x10e470186950036 0x12bc18480ab01b6) (w 0x110c23c803b07b6 0x11840ca8995100a 0x36aa055c44308be 0x61443b41958d4e)) (q (w 0x29143d0430986fe 0x1abe18a829e8873 0x110c22f84c10155 0x1b4e0d385708157) (w 0x174c30f8ac3053d 0xc2c18881de8dbf 0x33f243fc29f10c7 0x22ae06184b90996)))))) (q (q (q (q (q (w 0x1a6a476c013157d 0x5c0de4a6b8186 0x100c4554abf8026 0xec05382fd0cca) (w 0x2b0e402844308f2 0x2b2a5a7c4cd0f6d 0xec0538abf0d4a 0x2ac456186a58d36)) (q (w 0xec05580a70f66 0x320e402844308f2 0x2d3c3d784af1c31 0xec0538a6a99bb) (w 0x29ae402844308f2 0x1a8c095812519fd 0x11e401d80a70186 0x337453588050886))) (q (q (w 0x1f92641c0ab1906 0x116c17489e70d0e 0x2edc3f449e78886 0x320c06c84cd13ce) (w 0x9b405580b9100a 0x11e401d869a93cf 0x2fbe0298bee9b57 0xd542e386270de5)) (q (w 0x624571828b0e32 0x1a9c22e8cc30372 0x11e401d86a30d9e 0x5445f788050886) (w 0x1bcc1ad4ae38f5e 0x6405386a70e0a 0x11e401d89e708ba 0x9b405588050886)))) (q (q (q (w 0x36b41e18df89b5b 0x6ec69b828d113a 0x1ebc0a88bef15c6 0x6423c803b1b56) (w 0x201405389e708ba 0x2b8e221826d0156 0x2ac417e8acb1b99 0x36b61aa83c897df)) (q (w 0x1a8c6d58bef15c5 0x279c22e8019014e 0x201422184790076 0x36aa4f3c26d0156) (w 0x2c5a571c8050886 0x2fbe448879d02ba 0x302a11bc2370dc1 0x994133828f0236))) (q (q (w 0x6dc0af828104aa 0xf1e0ae83c68237 0x9b405580b91739 0x279e4f3880501b2) (w 0x3804379828d1139 0xec35186cf06aa 0x36ae402844308f2 0x378e0b082cd04e9)) (q (w 0x9d40de832d1289 0xcb600a801b04e6 0x6526bec0c71af9 0x11846f183db065a) (w 0x29c01d86a4832b 0x14c6d5432d9562 0x100c00c810719c6 0x2b0c332845d02a2))))) (q (q (q (q (w 0x29c19682fd1ac2 0x2ac3c587850172 0x11e401d80d913ce 0x9d2196c8050886) (w 0xf22352c16103c6 0x199433184030c4e 0x37e60f381bc9587 0x2b8c12d8b930f65)) (q (w 0x1bcc180889c9bff 0x85c0b086950a9e 0x11e401d825701b6 0x117c23083db100a) (w 0x37fe6ff889d8886 0x37fc00181950f65 0x110c23c803b08be 0x3141964dff900a))) (q (q (w 0x37da196c32d1bfe 0xe946d54df78032 0x349a6d5c44308f2 0xcb4055832b112e) (w 0x58c44e49e793ce 0x177c43f489d842e 0x166432887a10ba6 0x194e34386530be2)) (q (w 0x194a693c3130695 0x96c1388653857e 0x12bc40280d915c6 0x9d26ffc44308be) (w 0x3646ff81630ca6 0x110c22f84af100a 0xdec6f34653913a 0x31c34d4dff874a)))) (q (q (q (w 0x25c67a4e038076 0x2aba703c1bd012f 0x5842a74e0b8602 0x3143294e0f84ae) (w 0xcb63f289e7065a 0x3832329cb930f6d 0x194c70ac4b70592 0x584571825b04e2)) (q (w 0x11841ed847902c6 0x3832329c44308be 0x6543db84b705b6 0x9cc13a825b04b2) (w 0x201423c803b0ca6 0x110c22f846107b6 0x6ec029810e832b 0xd1c14d823302fe))) (q (q (w 0xcac3d2882f0626 0x96c13882bf1c2a 0xf6c23c880501b2 0x654221845f08c2) (w 0x379c25c8308832b 0x82c35286e10dae 0x6e40de82590613 0xec0b1801504e6)) (q (w 0x11841ed880508f2 0x652329c44308be 0x2b8c12d827302c2 0x11e401d8d7d0ca6) (w 0x22720cac8050886 0xcb44f38195018a 0x14846d58e12832b 0x11e401d84c108ba))))))) (q (q (q (q (q (q (w 0x29ac40280a70886 0x1c4c3a08d16865b 0x62425e86650806 0x6e422e8a65051a) (w 0x4c00c8017157e 0x20140558a6b065a 0xcb60ca844308f2 0x194e31482a90cc5)) (q (w 0x65422189110659 0xcb66ff8694832b 0x1bca352c6090d5d 0xf6c0b186950972) (w 0x1a6436a832c8d5f 0xec22f846107b6 0xcb6402844308f2 0x540dc83090379))) (q (q (w 0x1abc1398259065a 0xec22f846107b6 0xc26402844308f2 0x1fe4196c6790fc9) (w 0xddc1bd8d2e8d5f 0x1b5c3898df48daf 0x1c742e3489d86ee 0x1bfc381837f0c5a)) (q (w 0xb1c44e835b120a 0x96c1388a310972 0x11841ed83090006 0x2ac221847908be) (w 0x12dc38b4309832a 0x8ec11b462d8992 0x82c67a81b8846f 0x8ee34e86e1046e)))) (q (q (q (w 0x37da4f3c2c91b19 0x9f2571c37b074a 0x380a505c2631416 0x25c0dd4d2f814e) (w 0x36366978478812f 0x1a6a6d5c8ab08b9 0x29ac1844df5814e 0x1bcc38e8dd88613)) (q (w 0x95c22f846107b6 0x1a526ecc37b0886 0x37de22f846107b6 0x15326ffc1891899) (w 0x85a701c5f10c96 0x37da706c0c702c6 0x383435184431bb2 0x384e06d80dd018a))) (q (q (w 0x190a6d6cdad08b9 0x32f422e8e1587ba 0x380a70bc69d0c5a 0xe946d54e198a76) (w 0x188c68f4dab837a 0x25c0a081069c3b 0x14c22e869507aa 0x37f404188ab0312)) (q (w 0x110c23c80d919c6 0x36c34e86b50172 0x334a70fc80501ba 0xacc2e34e238c0a) (w 0x1eba713c28f1c4b 0xad40974e29973a 0xa2c19a85c70296 0xe8c7008095051a))))) (q (q (q (q (w 0x20c455845d074a 0x5a40f481eb03a2 0x1b1435f86b51b56 0x1ad635186cf0d3a) (w 0x171c565862b0de5 0xe941aa8e010516 0x1b3c1958c8308ba 0x1a8c1bd871d0d6a)) (q (w 0x11e470980ab06ee 0xc2440280db01ba 0x52c0974dab8886 0x8dc0f181e51c57) (w 0x171c15a862b0dc2 0x1bcc70081810516 0x22ac22e83a506aa 0xdec38e86b51b56))) (q (q (w 0x11e470980ab06ee 0x1a7436286bf0886 0x37406d86a30d9e 0x7520f2c309100a) (w 0x338c70f818903a2 0x11e434a83c307be 0x36c35186cf0886 0x1cba0e8c80501ba)) (q (w 0xa2c0b485c703a6 0xdfc04b8e070e3a 0x49445583fb080a 0x74422e81290972) (w 0x1b3c353844308f2 0x201406e80db0d46 0x11741e18694812f 0x8fc67a8c831bfa)))) (q (q (q (w 0x25c06e80db0656 0x11e470980ab03ca 0x65418488050886 0xa3c158812e8253) (w 0x24411b825d195e 0x338c6fe818919ea 0x116c34a83c307be 0x1a0471140918d3a)) (q (w 0x1e4c3c687910c5e 0x3374455849306fe 0x4a4714809108ba 0x3640f280970466) (w 0x2ac05c80dd01b6 0x201422184791c26 0x47a04bc309032a 0x13342218ac90c46))) (q (q (w 0x62416f81d4823f 0x2441e18dc91c2e 0x117408f8d1f0d2a 0x384c0558097099a) (w 0x1a9c388844308f2 0x37406d86a30d9e 0x2ac0618309100a 0xc2440284791c26)) (q (w 0x25e4aa80918886 0x37d2094c4c10121 0x1eca0cac03b0032 0x74655a878f1102) (w 0x37f4291814519e9 0x326434a83c307aa 0x11e400c803b032a 0x110c40280a708ba)))))) (q (q (q (q (q (w 0x4a404b80ab0122 0x1e1455687b68123 0x182418f8a5a812f 0x18bc32687a10b32) (w 0x138c19680ab8be2 0x2b2a094c7f7095e 0x4a422f419584b2 0x4a622189110886)) (q (w 0x1fe20eac3af06b5 0xdf437941298252 0x31409441e586aa 0xdc6f441298122) (w 0xe401981b88563 0xcd2158c2b108fa 0x36941678b93032a 0x11846f183db0e26))) (q (q (w 0x13bc27880c508be 0x4a622181290122 0x2ae3fb80ab0ff1 0x138c221845f095e) (w 0x1e820cac0c5156a 0x1fdc3f287b31642 0x244094819509d6 0x153401281fc8253)) (q (w 0x182418a8a80804b 0x7f634387ea832b 0xc2633d86790f5d 0x7f618481fd0f71) (w 0x10160b082d904e9 0x2b2249c59914bd 0x158c38e40ad81b6 0xf240c085c7080e)))) (q (q (q (w 0x383c636872d1bb2 0x1c3518df70d4e 0x38341638121015a 0x95c138849518e2) (w 0x110c22f846107b6 0x11f2291c21702c2 0x624671462b81b6 0x17c42a546b58526)) (q (w 0x34cc32e85628d7f 0x196c65446c58312 0x1ad623b86b48de7 0x4a404880c50a45) (w 0x15c56581828253 0x60e482871310ee 0x6ec39b82350d41 0x11f401980390b2a))) (q (q (w 0x19ba0c1c1830802 0x60a291c609062a 0x2a94564864307ba 0x37c23e41838886) (w 0x1c1e486b90802 0x2fc063844318b6 0xdf402b83ac8e5b 0x110c51881289103)) (q (w 0x28241d28dee8253 0x1abc0554a5f88fa 0x2ae25784e3196a 0x4f466f84ab1281) (w 0x372a255c5f5010a 0x285c3b286af8286 0x3ac50c800f0956 0x12ae3d0826302a2))))) (q (q (q (q (w 0x2b1a357c23f0d5d 0x8e4565855b1b4a 0x379c0de81b908fa 0xc00d801501be) (w 0x2d0c00740038db2 0x1d840a68b351283 0x4a4271878f0956 0x1a9c05286af095e)) (q (w 0x1c4c37786b70006 0x24427883c90886 0x4a405587f707b6 0x117c2308091092a) (w 0x1c0c36740038886 0xe41d78e0106b6 0x10041fe847d0066 0xe423e40ab8002))) (q (q (w 0x1b3c1be80571c02 0x40558713120a 0xd2c5b483508957 0x17d43d982e9029e) (w 0x2b1e34387b2955b 0x1e3c3d08aad0fca 0x2c860238b4c955b 0x3ac09e83330546)) (q (w 0x1e943db882f0626 0xc2718aad0f22 0x125422f83db0956 0x110c048812908c2) (w 0x22c451040039206 0x17e41318983127e 0x28863c887a50ffe 0x29c36786d914bd)))) (q (q (q (w 0xcb42fa8a0a94bf 0x2b8c23e4a0b8f42 0x2ab600c84430d36 0x2e45108a0b1c11) (w 0x2ab434a4a0b8ff2 0x1c4c52f8aac95c7 0x110c00c83550956 0x2d3600c890514bf)) (q (w 0x6f22edc5db0a89 0x17c1c282611be6 0x1aac38486af08fa 0x1a5c34c86a30d36) (w 0x9fc05e815f0562 0x110c13184f10172 0x13c400c8a5f0bea 0x30f202fc7a109de))) (q (q (w 0x2f4455426181d6 0x9fc0af82b10d57 0x98c2fa80b90886 0x17c3d0844308ba) (w 0x17e3c78a0b09e2 0x2e43c188971475 0x1e5413087ae8d5f 0x17c05c86af17de)) (q (w 0x1e9413087e880bf 0x4a404880b900be 0x51c294405f8006 0x2d34505c3d50d5f) (w 0x28ee22d84e509d2 0x28ec52fc4c108b9 0x29143dc4a3b8886 0xd2a5f7c89116d3)))))))) (q (q (q (q (q (q (q (w 0x29bc174814f0cf6 0x28ec5f787950f4e 0x32d427580b90f1e 0x244001805f09d6) (w 0x49c19c40038252 0x16844e3405f97f2 0x1814338878d138a 0x1a1c3178cd30636)) (q (w 0x2fbe5f087849477 0xb9430285af1959 0x18bc32887ed1907 0x326619687e50bea) (w 0x101c4e38ca98ff2 0x32d62718401195f 0x36c5314cd39976 0x8e46ee8aca94c7))) (q (q (w 0x1a9c00d8015037a 0x12ac38983c90e82 0xbf46b08a6309e2 0x320c3d84cd399a6) (w 0x320e2fa883b1072 0x33766418be10f71 0x33743f5883b0f5d 0x32ec2008407138e)) (q (w 0x35345314cdd89c6 0x540dc4cdf84be 0x353665f86a70036 0x8cc3f283c70f65) (w 0x6c00a81bd1b57 0x62438e8cdf0d4e 0x12ac38983c91a9a 0x334c66e84f10886)))) (q (q (q (w 0xf6c25784950f1e 0x1fdc221845f08c2 0x640f28ce299a7 0x1ee40ae828299bb) (w 0xd2a6e5c1fd0fd6 0x2a024d7c15d135e 0xba4187827d0bb2 0x2a062fa87af1756)) (q (w 0x38024d7c2e9135d 0x37660c38037806e 0x3740c3803708f9 0x5f201bc6c90d32) (w 0x4a43c7417d8b32 0x379e5048c989bbb 0x353438381890709 0xd6c36886ff1bb2))) (q (q (w 0x1fb2383c3c51bae 0x6f40af82811c32 0x171c12a825d1596 0x2e435386a30e32) (w 0x2f400c83530bea 0x110c504837d1bce 0x11dc38387f9074a 0x375e24b801909c6)) (q (w 0x16842e188650ce1 0x379e0c489c70ac2 0x15342a4853b0b21 0x6dc0af82810c96) (w 0x95412e828b1596 0x379c38c8c990b8e 0x17d405c86110cf2 0x29c35186a706a6))))) (q (q (q (q (w 0xcb46f34de98032 0x2b2c46a854c865b 0x14ec12e828b0b2e 0x32643f185c709be) (w 0x11646f4832d0e32 0xd4c2fa809109c6 0x37405386a30d4e 0xe8400c844308fa)) (q (w 0x46c04482e4865b 0x1dac17a8239027a 0x170c02d828f1bfe 0x2e40c485611c02) (w 0x57c70148d58bea 0xa2c56581b70236 0x32a429d85c704ba 0x54446a87f30e32))) (q (q (w 0x1a54363832d0fd6 0x37435386970d46 0x375c23e80d9014e 0x110c1e2848f092e) (w 0x2e4094809109c6 0x46e00c83530bea 0x32ec196c3550709 0x36c65f847d0312)) (q (w 0x1c9c01b870d000a 0x110c08d84f30e4a 0x46e00c81290122 0x235626d84d307a1) (w 0x235463acc750ec1 0x1a54660805300b6 0x32d423e80d9014e 0xfe41e184010156)))) (q (q (q (w 0x2e422180190236 0x244094800319a6 0x132c65d411b9bba 0xda64cc4910802) (w 0x124427987250186 0x117464c847d014e 0x32646578cd30886 0x110c08d845d095e)) (q (w 0x244094800309c6 0x61c353411b9bba 0xbf45318dfb052a 0x8d411c8dde9933) (w 0x37434e86a31b9a 0x6401b873d1932 0x358417e8a630886 0x4ac09283369933))) (q (q (w 0xbf464c845d0257 0x1fda657ccd30886 0x4a40018caf0236 0x16b41e8411b8122) (w 0x1ec2657c605195a 0x136c4d7ccaf135e 0x1e3c6548dcb1502 0x1c94279848f03fa)) (q (w 0x2a062718443006e 0x2a02654cdcb0f25 0x2a0605c8019017a 0x32fc00387071bc1) (w 0x2a040c483811412 0x2a0600c844308ee 0x74426d89af0f1d 0x14c02d8c750c5e)))))) (q (q (q (q (q (w 0x1a542e3828b1c02 0x13cc1e2848f092e 0x1a5c39287190d8e 0x29c06e80370d4e) (w 0x2a0423e8de701b2 0x7f400c84e30886 0x1e124d7c0b91952 0x23546414a3b9476)) (q (w 0x14c02d8c751476 0x29c34a83a11982 0x2ac23e8de701b2 0x26bc1fc83c30802) (w 0x138c22181fd1952 0x1ba24d7c0190172 0x1b2c54f823703c2 0xac46ec8dc904ba))) (q (q (w 0x1c2466e81e518e2 0x28ee00c8443006e 0x1c74387832d0e25 0x110c51d800519be) (w 0x26bc23b84f109de 0x12bc0e8432d99a6 0x32a44d7862f08ba 0x334c05c811b0886)) (q (w 0x24409486390006 0x2fbc3c541d1835e 0x29c06e88aa935f 0x13c40948cd308fa) (w 0xc22e809103a2 0x22ae22181af0c72 0x2afa540c8810d55 0x7843704abf9b56)))) (q (q (q (w 0x372412e86cb153e 0x1c2463882b11bb2 0x2a0455f803719c6 0x110c22e81d109e2) (w 0x334c08d88ab08ee 0x24409486390006 0x4a466980bd035e 0x6bc04886390006)) (q (w 0x110c22e84af135e 0x18e408d812909c6 0x8da455c1af0122 0x1a7467a81b51532) (w 0x8dc0f18e2a836b 0x171c31482b50476 0x330c0da8e010516 0x1b1c00386c10d3a))) (q (q (w 0x48c0f841e38d2e 0x6cc04186e51c0e 0x18a432d828f0302 0x1eca0f8c6a30b8e) (w 0xa2c0db815f1552 0x52a11dc5f504aa 0x7a4041812f012a 0x6f40dd854f0302)) (q (w 0x171c0f88629056a 0xf741ef81e30476 0x2e41e483d506aa 0x1c36086a708b6) (w 0x1c643c78019014e 0xdc35386b30d86 0xcb423e80a701ba 0x334c22188ab0032))))) (q (q (q (q (w 0x18e408d81290006 0x2440e884f109de 0x19744e34083835e 0xa0412a86b5051e) (w 0x6dc0af87b305d2 0x17d41e48355036a 0x13c427780b90236 0x1b1c7008d4d03a2)) (q (w 0x62465f89eb0d2e 0x4a466980190106 0x6bc31c80030122 0x117204ac1290f1e) (w 0x6244f580950d56 0x334c0e884f10106 0xc09480910886 0x389a041c1af0c72))) (q (q (w 0x8ec2e3409584ba 0x33d404a872f046e 0x1a7435386391c02 0x6f204ac6970d8e) (w 0x4bc0a28cf50482 0xad40e982ad02d2 0x60414585c70e5e 0x1b043538639012a)) (q (w 0xf7c34b86c7000e 0x1c641e4847d06aa 0x13ac27486a719ba 0x2e4048808309ca) (w 0x6401b86eb08b6 0x6bc09486390006 0x28ec23e40078886 0x4a4221800701ba)))) (q (q (q (w 0x139427486390006 0x1e0d780910106 0x1e143c98c930f19 0x52e18385c6812b) (w 0x1c24388871b0df6 0x1b5c712889c836b 0x6040da838506aa 0x2a465f8a6308fa)) (q (w 0x254003800501b6 0xc27181290886 0x139427584e90c72 0x1e0d780910106) (w 0x16ac2e18219051d 0x2560c489c70ac2 0xf541aa8d3f19e9 0x20c27284e90792))) (q (q (w 0x38046a6845b0122 0x32fc4f586970d8e 0xc00c81890252 0x297c00381af0c72) (w 0x110c4a480830886 0x37c41e440078106 0x6d600c86a7028e 0xd5429483311b91)) (q (w 0x12ac23e829507aa 0x1c240da80dd030e 0xc0948443006e 0x24427284e90c72) (w 0x116c0418007035e 0x1cc42e341d18032 0xd5444e41e38e36 0xbdc0f18709070a))))))) (q (q (q (q (q (q (w 0x36c0548a6308fa 0xc22181d1000a 0x139427584e90c72 0x1c0d780910106) (w 0xce414385c683a3 0x78e5c68acb0e66 0x20c22181d114bd 0x33fc0f18d4c83a3)) (q (w 0x314438984ab0e3a 0x117c230851d097a 0xc094844303a2 0x139427584e90c72) (w 0x20c00381af0122 0xf541d4869483a3 0x1b1c22e85291c02 0x23b434b84c1028e))) (q (q (w 0x12f46a683c883c7 0x27ac0f1845f08c2 0x1c0e88189197e 0xc04184e909ca) (w 0x4a404884430c72 0x160c4734007835e 0xd4c1e983550f8a 0x298a041c53b0bf2)) (q (w 0x1a9c0c080a90296 0x52e37d80191a9a 0xf2468a87150956 0x74627284eb09d2) (w 0x20e3c880830fe1 0x78e32181230a51 0x4a41ea83dd0106 0x110c0e8845b000e)))) (q (q (q (w 0x78a041c1290122 0x2d340e8c3d507ba 0x13a409480830006 0x116c0d7809109ca) (w 0x5a60f681688107 0x20e221808314bd 0x14e42e382ab0dc5 0x2b240b486c70d9a)) (q (w 0xc5a684971b36 0x2ac15880050032 0x110c0d780910252 0x171c1d28e20800b) (w 0x2ab405380a908fa 0x78e00c81290886 0x2a437f85390b8d 0x125c0f18cbd06b6))) (q (q (w 0x4a40488443169a 0x1400c81af0006 0x2a46fa8dce8153 0x110c00c8091000a) (w 0x2a60198e00800b 0x330c6e4847d0072 0xe1423e41e38562 0x1b2438681e31bea)) (q (w 0x242427987250e4e 0xf0c1e2835507ba 0x4a40488443000a 0x6422d81af0006) (w 0x133422e40058106 0x110c001800503e3 0xdf43834005835e 0x110c06e84ab08fa))))) (q (q (q (q (w 0x165211bc1290122 0x125c31e8ac903de 0x1a9c39d83c90122 0x228c3d94237846e) (w 0x1a5406c8cc100a6 0x8dc20080ab08fa 0x2440948443017a 0x6422d80050172)) (q (w 0xd2c2d78934846f 0x8ee340831b0ce2 0x1c5c353871519bd 0x13bc27884ab0792) (w 0x1fa4417823b0ffe 0x8dc3c887b70fe2 0x24427181290886 0x640028083000e))) (q (q (w 0x1c340f1814a846f 0x1c9c39586c90e36 0x52e00c84f30e4a 0x2d240f1cb450215) (w 0x1f14120cb150477 0x52c4848791105e 0xf0c1e2835507ba 0x4a40488443046e)) (q (w 0x1404180b9000e 0x1fdc22181f108b6 0x18945424005800e 0x190416f85948107) (w 0x1cdc55385bb0c7a 0x241437686a71412 0x13a405e81d10792 0x6425f809109ca)))) (q (q (q (w 0x6da0a5c4431832 0x9e41a3815f0466 0x1fdc0a5800483a3 0x2da43ca414b800e) (w 0x74415f8ac8846f 0x2b8a0e8c14f14de 0x24465d81d10316 0x30c05e80b90252)) (q (w 0x74622184cd08ba 0xe040c580a908f9 0x742054c6c90d32 0x1c9404884f3078a) (w 0x4a405e80c30152 0x37d423e40a98886 0x2ae1e184010156 0x52c00280a9046d))) (q (q (w 0x30c266845d0156 0x2a622180910252 0x19c4055c22f0279 0x3ac19386810317) (w 0x1e0c3c288970f26 0x138c09480a90f16 0x52c00285510122 0x18846d38b4c8153)) (q (w 0x117405484ef09e2 0x4a40488443099a 0x271c20380948153 0xdec38384f2812b) (w 0x1c940a580950802 0x1a9c70880370e7a 0x23b4266845d0122 0x62465f89eb0252)))))) (q (q (q (q (q (w 0x25622180a9000a 0x1b1c70080530221 0x32fc47689eb0d2e 0x254001882f0312) (w 0x4a405c80050296 0x2654002c007035e 0x25651581b8800f 0x1c001894919a5)) (q (w 0x6bc09480910886 0x2c8409e4003800a 0x3ac189829b053e 0x2dbc0c1400584c6) (w 0x2f40a382d7036a 0x12fc04884e509d2 0x110c60c80190006 0xf742558ae2800f))) (q (q (w 0xb5c22e8ac90c86 0x110c05e80c3099a 0x2a600181290122 0x5a46e6828d036d) (w 0x1a8c23e86c71596 0x13cc63884010d2e 0x190432187250b7e 0x2a2c16b80371592)) (q (w 0x110c05e80c3099a 0x1c00181290122 0x32640f840078152 0x24422180070152) (w 0x1b92003c0030252 0x1c4ca403785f6 0x2f425581b4800f 0x14a422f845d07aa)))) (q (q (q (w 0x4a422181470982 0x46c04884e509d2 0xe00181af000e 0x1e10a82111479) (w 0xd2a048c6ab08c1 0xb8443540a9926a 0xc6c340834f0696 0x4a634087e48237)) (q (w 0x316c0a5c25718e1 0xd44173830e82d3 0xc3c1a54183869e 0x60c1218249126a) (w 0x9fc4fb86428307 0x2e2c0b985f9057e 0x8de2fc8b4a83a3 0xc3a145cc490f4d))) (q (q (w 0xaae1a583510492 0x1db2156c0030ef5 0x1ac00742b1818a 0x42c0e380e9056b) (w 0x19bc33a83450452 0x24d42ec85df061e 0x2e2c435827f05ce 0x1d4464b81730bf2)) (q (w 0x1e3a183c0b909c6 0x31bc687432d818a 0xab4183832c8703 0xcb60628792860f) (w 0x1ffc22e835303a2 0xab422180b9060e 0xc9c4834307903e 0x1e121efc0eb074b))))) (q (q (q (q (w 0x19ba24bc1d1018a 0x3ac19388490bbe 0x19cc09e44ab8c12 0x3ac1938849177a) (w 0x125a279c609193e 0x2e4221845d06a6 0xc1c00187710f6e 0x9944354307903e)) (q (w 0xba413c827d0692 0xb8c43543498bea 0x14e644182ab092f 0xd3a2a7c67b029e) (w 0x19ec29c462990d6 0xac2339c8970a73 0x53c22f80b90506 0x153c33d80030886))) (q (q (w 0x5c400742b1860e 0x42c13c826701d2 0x17d41748c7704fa 0x1a5e0a780030f02) (w 0x1ace5ec816f039d 0x1a5e40f86970659 0x21aa35acc9710d5 0xc2e1a8834b0616)) (q (w 0xb8c517886b14a5 0xac434b46c38616 0x21341de42b1860e 0x1a5e19481de860f) (w 0x296a158c2b10f65 0xb942fa8329179a 0xc7c33746c99716 0x319409e46cd8c12)))) (q (q (q (w 0x217a046c0e9011a 0x172443346e38b32 0x5a622181688dd7 0xce434e80dd153d) (w 0x1b9237dc2fb14c6 0x95c1c0470796de 0xe06168814b017e 0x1522383caa50e0d)) (q (w 0x19042c985bf1b02 0x1c5637d87068e1b 0x64238cc77f0ede 0x18443494191954e) (w 0x1c6e158832b0a32 0x34541378c6f1759 0x190c32083dd0b7e 0x1c963bf876d05a2))) (q (q (w 0x1c1c19d820d066d 0x1e94395c2d10e4f 0x1c1c3c8472f8f06 0x6439781690df6) (w 0x1bee40f844308ba 0x5fc0cf8b070f19 0x3ac193884705ae 0x371c383c6090f22)) (q (w 0x34541e487130df6 0x13a427183d50a3e 0x207c00c872509ca 0x1bee001844308ba) (w 0x1e94397c2d10c85 0xcbc40a47318f06 0x1c62399cda70c86 0x13a468a8713028e)))))))))) (q (q (q (w 0x12ac505801909ca 0x110c22e84e30006 0x1c6638d82b1103e 0x117400c87150fed) (w 0x1e840a3881f0886 0x13942748d150e26 0x7443d247158562 0x11741ee87328e37)) (q (w 0x163411b47338886 0x1ccc11bc7c502e6 0x50408580d90e36 0x1c541ea83550a52) (w 0x11741a9881f0172 0x312438c84430562 0x1c5640f80b90e32 0x1aba38cc5bf04dd))) (q (q (w 0x1abe15887150df6 0x11741a980b903a1 0x7463ff87810886 0x1e4c0b48ac10e5d) (w 0x1abc3ff87a703a2 0x110c22e881f0006 0x5a615884e909ca 0xc3578c490f01)) (q (w 0x7460b4881f0172 0x1cac5de81490ed5 0x1abc3ff879301d6 0x74439281690172) (w 0x110c22e881f0032 0xb4c0030562 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,544992735355641897),(2,8191223664072585445536),(3,69827377356839),(17,66800826099900788803485832),(18,73753182877616450571665549),(27,14905261980171605827628),(40,411041433000469680566739591250),(47,4685891865225860669488),(65,563003834994483255),(70,8191336267255999774855),(71,549707644132965457773498335366),(72,3431477248763514880006),(74,57430728615622984956411912),(75,475422778704764485921533329460),(78,1121513419298078868),(79,7674764365755724210318),(84,9445602264933125701792),(85,8818579617206003564694),(86,26297162090371741957390355),(102,117110136447123),(106,959366238378991749),(112,10256777048639016419346),(126,122060220784775),(141,9408852893623049855136),(143,4612109406825978961941),(148,141304358510688),(149,51131653275669),(159,67103426624814250410000526),(165,391858251249393671),(169,869299194305134737),(180,67131125266355835545907931787014365269),(190,9335119953376042066052),(193,9445881489759290073248),(197,77380661330763831890411670),(200,727940178971584252433408524311),(202,1148557008100139191),(212,105014636109975),(216,19647332235249081842548777),(218,1967621539725149485282229760442374),(223,1035925232752582793),(232,41874353295360574692135497386846511189),(234,802216580480057762345920823300),(235,4648867771589467684908),(241,87970863431812),(242,27204041057644087159070738),(248,68725181661252),(251,110510717608068),(253,76171329511625752231428244),(254,1157564200911634496),(265,30239925592079),(267,30240126828564),(277,67102983767830900373586054),(279,16040902799),(283,76169558574642983370457160),(285,10738630788),(288,110513066606740),(290,7674633757517434462344),(291,106115355779217),(294,869298093987987519),(304,15100993684),(316,103366241058964),(321,9445872482560035258516),(325,9371761233895671971894),(332,1035945576267300947),(333,104465886920854),(337,1107989974220185750),(341,9445881489759759835296),(342,756671264831758421),(344,311997463743309831686675144768),(346,92918531563654),(349,119859586490514),(370,139100905971886),(377,138551150149807),(387,497711744852782237447818313768),(388,1157565308946088000),(389,9445602263833748250784),(390,12953575596),(391,140200686117036),(395,12953239688),(396,9445881505703014031510),(399,140200551833772),(406,1144013269855019029),(409,9298028299147228971062),(414,1148557006153900192),(420,9408978994412616229012),(448,20771053631250106002682759470681227285),(452,9408884439714182586569),(458,1121518367436087431),(466,1148518521837527190),(472,3837283095438514528273),(483,1139534413736353968),(484,224306412503116),(495,140200014872745),(505,905323041642430596),(506,117110941851817),(514,29140078370836),(516,38387453479846891496267846),(517,1098999269787607236),(539,123709689569425),(540,17114243126),(564,120960574849172),(568,34088551882774),(578,122060220711062),(581,1013428127551529110),(585,9335151500565008507053),(586,52232909922324),(587,1139516821281841321),(589,968378385771675798),(595,9371954918370892693659),(597,140754602934455),(598,9408852908469007302810),(627,1824027674583752780),(633,9408839377325804224660),(634,4649007398023202455628),(657,9445881521098123124919),(668,1148557006153785504),(671,1153060609539408053),(672,9003060563795521085588),(676,129757942939812),(679,140204712665257),(683,4095641109555126394930),(687,468430992672546863),(690,1076488417469587590),(691,1121523309331857470),(695,1071984270166769830),(697,9408979025203169960124),(711,1121531563521679529),(749,1130537662728175812),(781,17181909224),(782,113260906021007),(788,9445602264933461205152),(789,391858252256043027),(790,1783494178157273166),(809,69825297096763),(811,1148536116574019782),(824,1153061708313116862),(825,631425891714888518793842655284),(830,140204444647649),(842,2804229396311381688324),(843,140200551858348),(844,216055242866692),(845,243207025469734916),(846,218254266122244),(847,414377898519330836),(848,213858904293420),(849,222652312633348),(850,1148524020133937302),(851,224851335888900),(852,9298280533713791295624),(853,418881499824300038),(855,42374253844861777413074525289292947541),(856,3318029),(857,8560158548295220011144),(858,106115020234921),(861,139104663568468),(862,3350807),(863,1139538264241766564),(865,9445872482560169549984),(866,314468205850253729818286137385),(868,77380661434346622716027028),(869,3252517),(870,9445881521098123042988),(872,3350821),(873,74357498236005667501957255),(875,3652860698394811244615),(877,3350823),(878,216057927548972),(879,9261089781600605954142),(880,217707194990636),(881,9445881522748866920621),(882,222105241501740),(883,224854020571180),(884,2361444477154332344336),(885,135802303979668),(886,213861052039244),(887,216060075294796),(888,220458121805900),(889,123315119533106292343693362),(891,4648867771589669011500),(894,1121499673590669445),(896,3252549),(897,3318085),(899,42374254082565006110300928146957410356),(901,30830929165428868883472390),(902,70124929224335269256724533),(903,3318087),(905,222657145061452),(907,217709342736460),(908,67623992074276),(909,623981023880422862660215472182),(910,27112816739),(911,3542180230654153293840),(913,3318097),(915,14905532212092636463136),(916,1153060604975915181),(918,1927051767851252924138447939215366),(919,563009333223759925),(920,76169042061271781012414518),(922,1040435979809554582),(927,8486470663287281696936),(929,1837529677708247086),(930,7859195771097120219196),(931,18135842856281025699545094),(932,8560329705973257527462),(933,40878466961410820634091620507504132230),(934,140202833862860),(935,77380587633871627382128813),(936,12148088979),(937,1148518522240204950),(1024,463922444504809545),(1025,69827377741886),(1026,51682885672982),(1027,68725181653069),(1028,69825297276990),(1029,3837386676579804168214),(1030,463922444504735766),(1031,1121500773102297223),(1032,1071984270166614182),(1033,1153061708313116883),(1035,123710025089228),(1036,15101321420),(1037,51682885394454),(1038,9445881522748330311893),(1039,50583374045204),(1040,1148539965200285846),(1041,17114521810),(1042,10134634628),(1043,1237124),(1044,9002979499001624297605),(1045,119859049816219),(1046,1157562001754161216),(1048,15100723336),(1049,9408979022452780179644),(1050,120960574963893),(1051,51682885673030),(1052,9408979022453115945148),(1053,1148557007965921461),(1054,9408852909568585900192),(1055,140202833838273),(1056,9408979012007419617453),(1057,82472499675200),(1058,999917328266281095),(1059,140200014823574),(1060,140200014921878),(1061,1049444274347180072),(1063,9003074081740625051817),(1064,74357498236005668642955430),(1065,127008023134409),(1066,139104933036257),(1067,135255031472338),(1068,572017632124526614),(1069,572017632124526662),(1070,1139527817807634633),(1071,9445881522748867313852),(1072,123709488177287),(1073,106115691372716),(1074,105007051849766),(1076,387322213545590788),(1077,106115355779241),(1078,96113661366432238636785710),(1079,900801844728102964),(1080,819737051435286580),(1081,1143996227424780340),(1082,9999908916),(1083,3320765255823988736044),(1084,140754200461527),(1085,140754200461495),(1086,968384434159108228),(1087,9076667379610442629270),(1088,3837314620635906121735),(1089,140754602696880),(1090,9445872513900343959613),(1091,1121517267924459668),(1092,1148522370866495638),(1093,855784545856962695),(1094,106115154387079),(1095,77380587606836832189685934),(1096,1139516820879220884),(1097,1044947826982305928),(1098,105015844151461),(1099,810736450055700532),(1100,47834460618772),(1101,123709488152726),(1103,118209782030471),(1104,1139534415481462938),(1106,1148518522441482390),(1107,46733808001044),(1108,140204444647617),(1110,968374537145335958),(1111,100615448477828),(1112,12282159236),(1113,68727664771125),(1114,68727664812085),(1115,117112082866324),(1116,110510986133649),(1117,121504424476732),(1118,69827377725500),(1119,9003056067342652514500),(1120,571992890495352870),(1121,16712122600),(1122,572025878327337013),(1123,32989040255012),(1124,138554371514540),(1125,563000534983155732),(1126,45633759518740),(1127,572010484829143110),(1128,201766424133708),(1129,4095636601008770613294),(1130,139103322218702),(1131,887266306565939270),(1132,38387195238940657437827113),(1133,35737685065760),(1134,34088551882790),(1135,9445881522749001547998),(1136,2140029502323630850052),(1137,73753182904654535104045138),(1138,3320792278522472734724),(1139,9298258019017209512132),(1140,896273505820680260),(1141,77682818922115706425475220),(1143,563003284634468369),(1144,572010484829167686),(1145,108308070047826),(1146,9335151507164628623556),(1147,1139538264241840292),(1148,1098984424098644141),(1149,81919790981188),(1150,9076897063191639670932),(1151,75566866777478066511241399),(1152,118210453495989),(1153,53332153114644),(1154,3320765255824928448516),(1156,69827377856604),(1157,571992890495377446),(1158,122601385640006),(1159,50583239802933),(1160,53332018872373),(1161,69822679752751),(1162,436899746289025041),(1163,140204578291884),(1164,30240126844950),(1165,73753035303646265017598037),(1166,38387896237737305700835372),(1167,563017029335531597),(1168,490941842641748012),(1169,9076653868811292082326),(1170,46734747664437),(1171,1098981675453816996),(1172,1040433780048076967),(1173,1098981675453817005),(1174,67623992074260),(1175,32989040254996),(1176,562985691240636436),(1177,3837386668333064380454),(1178,106115557138606),(1179,68725651431484),(1180,563000536661000252),(1181,9003056067342383816868),(1182,117107988775046),(1183,1098977826827509908),(1184,9799082116),(1185,1139538264241578148),(1186,69825297104947),(1187,436895898602676292),(1188,53332018872340),(1189,53332622876704),(1190,14462535618802949210158),(1191,274849892430330134443007098934),(1192,47834460635158),(1193,9445881522749001547966),(1194,53332153114677),(1195,1098995421160382485),(1196,1044959372659425413),(1197,1148555359906676919),(1198,69827377766453),(1199,98410317651988),(1200,83016819294246),(1201,68723168157716),(1202,1107989974219931699),(1203,120960574455941),(1204,120960574963913),(1205,9371909852130196578344),(1206,75566940623001156706558099),(1207,1121523864859746468),(1208,10738647061),(1209,68725181423666),(1210,999887088206897294),(1211,617050328923709510),(1212,1108007568553975958),(1213,292766963879641105),(1214,116011832631383),(1215,110512261300372),(1216,136905708339381),(1217,99517748904069),(1218,138551351550127),(1219,73753035303663852841246740),(1220,1013430876867526816),(1221,8302025743298712887456),(1222,1098996520874180756),(1223,91812912341014),(1224,136901949841586),(1225,68727664713781),(1226,68725315903508),(1227,68725315903541),(1228,17181909193),(1229,4058752127208035762198),(1230,140750441848977),(1231,14295408774),(1232,68725181661204),(1233,905316444572663956),(1234,140754200477909),(1235,1148549312122667180),(1236,77380070868302693309612176),(1237,1108009218089869510),(1238,118210789040275),(1240,9372062950879570657340),(1241,77681785814336549386158140),(1242,140754200461543),(1243,9445881521099733999806),(1244,1121524412534292534),(1245,1107994922022486151),(1246,139654017376430),(1247,38387490413869084560539692),(1248,3837386689776091471910),(1249,1071984270166646959),(1250,8486403092793753395252),(1251,4058752127206894788649),(1252,1098977826827403397),(1253,16712007863),(1254,9445746396615486808224),(1255,9445872500153832251552),(1256,69827377872990),(1257,1153045214095081632),(1258,9076870067985174544455),(1259,69822476669742844266422359),(1260,10738647173),(1261,1098999269653364869),(1262,117111142907997),(1263,2040039),(1264,9445602264932722991264),(1265,563003284902903825),(1266,140750441906321),(1267,68723436593188),(1268,1040435979809603759),(1270,69827377668156),(1271,4990022472863264745527480802885670),(1272,1148524020133937318),(1273,103366240837765),(1274,1035937873579024425),(1276,9076843046387410083975),(1277,117112082825397),(1278,124807187701924),(1279,124806717800596),(1280,118211795779765),(1281,9445872500153832145056),(1282,1148541614467629206),(1283,1040432131183132807),(1284,463918595878494230),(1286,1107986125795221654),(1287,1040435979809628310),(1288,109407715909714),(1289,8560329696077853819015),(1290,1148541614467727510),(1291,79169199677481),(1292,12148162693),(1293,8486367012868504215616),(1294,999899734335553686),(1295,9445602261084432236694),(1296,9297825615172019339316),(1297,1148524020133961878),(1298,1121530462734917815),(1299,1153027619291496608),(1300,1153045212618424492),(1302,1139534415078768788),(1303,139101174472878),(1304,68725181661237),(1305,14647106647829904506884),(1306,9002970490149545255045),(1307,135803981529221),(1308,106115154362518),(1310,69827377872958),(1311,1135007166018068534),(1312,1135017062092513341),(1313,109959283810345),(1314,17114259637),(1315,1130537662727880868),(1316,9445881518899099713708),(1317,136904768676053),(1318,14647138180724011745284),(1319,9002826357370692731013),(1320,990909028157669508),(1322,1098981675319574661),(1323,382843355748802580),(1324,31131979875570177766735876),(1325,9445881522749001416894),(1326,69825498669118),(1328,1130538760830238870),(1329,47832917008403),(1330,53332421550148),(1331,69825498669088),(1332,572010485097603104),(1333,423386199433330709),(1334,77380661434351023514378446),(1335,106115690905654),(1336,1148540514956067020),(1337,45633893752854),(1338,140204712845505),(1339,3837386691973973729321),(1340,7674777890300112208007),(1341,4685936918815998361673),(1342,14967038156),(1343,247725470047715335),(1345,121501739794452),(1347,118211393142934),(1348,68725651243067),(1349,8389361723),(1350,9408965508355497582782),(1351,118207634620548),(1352,14429642884),(1353,69827176046639),(1354,9408979022453853921468),(1355,3320778767723590647824),(1357,1153061709319749815),(1358,3837386676580274069545),(1359,30239858483222),(1360,247725470584791078),(1361,68725651152941),(1362,68725651284027),(1363,468430992672219143),(1365,3837386691975651647561),(1367,69825297104955),(1368,69825297129531),(1369,141304359002176),(1370,141295700901952),(1371,130857387614409),(1372,4685909891720273322016),(1373,572025876515348512),(1374,9002898420463094104198),(1377,15053115172981817532478),(1378,1108007568553697430),(1379,141304224555072),(1380,68725584339004),(1381,1819489987478298665),(1382,571992890025566240),(1383,117111478722707),(1384,50583642480708),(1385,118211191816324),(1386,67103315764160739926622246),(1387,122060219670551),(1388,138553499295951),(1389,887284450118410310),(1390,68725987065888),(1391,68727664812097),(1392,121502545199136),(1394,140202162446514),(1395,1040453574142902404),(1396,77078245480477032680317118),(1397,1130537659036631188),(1398,9076798001593969074199),(1399,9297978721614351212598),(1400,981902929958609095),(1401,1040453574143320214),(1402,1044949476249747589),(1403,9002970490152766840979),(1404,77380661420849021262217422),(1405,4021732521227411881988),(1406,269898736994379865885369737277),(1407,463906499438460975),(1408,463901001544548359),(1409,468430992672694351),(1410,140202431144134),(1412,563017030878896181),(1413,436900845800652817),(1414,53332622876737),(1415,100616454529047),(1416,9445746397715132653728),(1417,1153045213558153376),(1418,110513066606725),(1419,9335065917328211574932),(1420,139104932864183),(1421,1139534415078654100),(1422,524947029589566521212081873028),(1423,9445872482560639352992),(1425,119859452272786),(1426,1035941177416278153),(1427,609136020865038158979241525385),(1428,127556503502957),(1429,17114800353),(1430,1107986125593673863),(1431,1108007568553951415),(1432,9445872513900344737965),(1433,9408979019154983493822),(1434,99516540919941),(1435,139104933036225),(1436,16711868617),(1437,609136020496080754009288392838),(1438,74357424376957481753141382),(1439,9187514494832574906515),(1440,13490192519),(1441,1187975),(1442,10134536324),(1443,118208238592135),(1444,10738630791),(1447,1135012665455452224),(1448,135805256892580),(1449,959370086871089300),(1450,453117490250211826354417614911),(1451,453124442385452955703035224137),(1452,1153058410180968679),(1453,626471412470925673997553410196),(1454,136901480038575),(1455,463922444504834121),(1456,720658413684662405),(1457,1108003720128938134),(1458,120960574890132),(1459,1148557009912316094),(1461,968391031162069127),(1462,563003285842878496),(1463,563000535318634528),(1464,9224480056519031406770),(1465,1121517267790217349),(1466,1135037411111706810),(1467,1099002567047020649),(1468,463901001544704022),(1469,69827377668161),(1470,66498779337639292866560134),(1471,1153058410315284681),(1472,140752589668572),(1473,69827377725505),(1474,572010484829167681),(1475,77380661294717441678770326),(1476,120960574963860),(1477,103366241099924),(1479,17114521813),(1480,35737685082132),(1481,46733606690866),(1482,46733606707253),(1483,114362699792517),(1484,48362567474397204208730180),(1485,99517144924307),(1486,12953239700),(1487,1040449725517054102),(1488,8560239617486827618436),(1489,7859218289095257071676),(1490,12953223191),(1491,110512261218452),(1492,1153061708313141438),(1493,140204712665261),(1495,1148557009912340655),(1496,17181909161),(1497,140750441922748),(1498,1108003719927685270),(1499,123708011364500),(1500,1121518367436087446),(1501,761196308023378065),(1502,92918800089233),(1503,571992890830938144),(1504,1098995421161300116),(1505,436884902143926289),(1506,572025878461554743),(1507,140752589668445),(1508,1013427027905642644),(1509,1108007568553951367),(1511,77380661420850670529659086),(1512,4686035998007800373303),(1513,7859195749650737307698),(1514,35737819324436),(1515,1139528917520589001),(1516,106115489988780),(1517,8560257636834548449415),(1518,1098998719897100436),(1519,35738289045521),(1520,1139534415682830529),(1521,81917978796085),(1522,87970863448199),(1523,81919455436868),(1524,120960574890165),(1525,77379812613877415105822880),(1526,35738154827793),(1528,17114833145),(1529,14295834771),(1530,1099005867930976420),(1531,1013430876397756576),(1532,571992890830938160),(1533,1153061706366836926),(1534,1153060607123661005),(1535,936859236700815493),(1536,1153045214564843713),(1537,68725181440053),(1538,571992890495377430),(1539,138554371571901),(1540,16711999669),(1541,999887088542466111),(1542,17114800360),(1543,16712007895),(1544,127008023060627),(1545,81917643251765),(1546,53330676531260),(1547,7933032307332180639879),(1549,120960709206197),(1550,120960709206217),(1551,135254628819094),(1552,9076622340864584368191),(1553,1108007568822427798),(1554,1107986124788383891),(1555,35738289086496),(1556,110511657238663),(1557,110513200824455),(1558,752158319288533062),(1559,7932955736241568268438),(1560,103366643851433),(1561,1148524020133838998),(1562,1139534415078768836),(1563,1148557009039925461),(1564,1040432131183288470),(1565,117110136520868),(1566,15100723348),(1567,13221675141),(1568,122060220833975),(1569,16711753911),(1570,100617461989524),(1571,110512261300374),(1572,100617462030484),(1573,12147925126),(1574,2089249138005804045390101610545156),(1575,139654017433777),(1577,1040435979809603750),(1578,9408911461862038323398),(1579,38386715538020300621275180),(1580,127006882062505),(1581,1842018980395655174),(1582,123709689569481),(1583,126451958227017),(1584,77380587633871626241040558),(1585,12752183462),(1586,67103426629303556386209934),(1587,563017029805056045),(1588,28110661563314022130049030),(1589,122060220711095),(1590,1764713253186827332293595865694212),(1591,563000534513369133),(1592,391858251249369095),(1593,807167736690847856388574085126),(1596,121504558719036),(1597,1148541614467629239),(1598,968374535937245319),(1599,1139534415213011125),(1600,1098994319703179412),(1601,631425892895669318738854592576),(1602,1139538264241643693),(1603,118211795820692),(1604,4021858626415561875526),(1605,140754200223925),(1606,1067469673342738564),(1607,631423777755100336306609701014),(1608,563003285574426644),(1610,127008694321367),(1611,106115422920873),(1613,4649079455616703496238),(1614,140204712927452),(1616,1153045214430617760),(1617,114905475432480),(1618,92919471177861),(1619,1139534415213011092),(1621,2576175541549289389421073097367607),(1622,9408979023553500029150),(1624,4058752127208774099017),(1625,54432000286740),(1627,118207634522244),(1628,116560313360519),(1629,4649011904371877331020),(1631,47832447107091),(1632,3837314627233714348040),(1634,118209648001171),(1635,123708011348104),(1636,69827377766460),(1637,77078245480481981489201327),(1638,77077544414117043620905126),(1639,109957673000977),(1640,9408979025203304448222),(1642,122060220457095),(1643,122060220211335),(1644,127008694263955),(1645,1040455223679312073),(1648,572017629976780822),(1649,30830486416546749686530052),(1650,38386900045993434027507756),(1651,140204712927415),(1652,9445872513900345000109),(1653,53332622811168),(1654,126452360929359),(1655,83019436843090),(1656,1108016365720494249),(1657,9298059812248247607377),(1658,2656412220204165152772),(1659,1623493642813708484612),(1660,572017631654699070),(1661,572017632325853246),(1662,3320765255821304053764),(1663,14905261978522136944672),(1664,68725987065921),(1665,4058752127205888016406),(1666,122060220588179),(1667,14161494171),(1668,999917325514866823),(1669,118211661512887),(1670,67103316016415098771914884),(1671,18135842874295424141901830),(1672,1062977068563013765),(1673,572004986935435337),(1674,1783478785128718412),(1675,1648378493358686257),(1676,68725181481013),(1677,77078245480485829779841196),(1678,222854899623056136557652131844),(1679,37782326469238525191069767),(1680,120960574890117),(1681,10738630679),(1682,10737606677),(1683,1153027620096893088),(1684,10738532375),(1685,130857387352233),(1686,963883583378350217),(1687,3136266277794537988117),(1688,1108003718115508390),(1689,463904850171043881),(1690,314474552489432276285918879799),(1691,3837386668332997222408),(1692,10738622600),(1693,53332018855968),(1694,53332018855953),(1696,463901001746030614),(1697,50583374045237),(1698,1013427027099844741),(1699,1013427027637182597),(1700,139104932602025),(1701,222852783929080331064949776404),(1703,423386199232012307),(1704,12148015251),(1705,117108727005331),(1706,118211795378312),(1707,118209782218888),(1708,572008833883758630),(1709,1139534415213011140),(1710,15100993672),(1711,123708548505769),(1712,38387232159450402621153321),(1713,118210252169382),(1714,1842007985816510510),(1715,4685936917166730846270),(1716,38387232159441056772317225),(1717,123709488275639),(1718,30830597097011191943839748),(1719,3837161484502867968005),(1720,161082346160172),(1721,68726725238869),(1722,14899929286),(1723,135802303979684),(1724,1004372540053184550),(1725,4990042279903893563866238705385620),(1726,3136189716049103593478),(1727,1035941177416278183),(1729,69827377856572),(1730,4058752127208505663561),(1731,117107921231941),(1732,1035941177416278159),(1733,103907406004244),(1734,232759024658543927256024277013),(1735,572024229798355023),(1736,200664764760108),(1737,2109625644049131898388847865774084),(1738,69826370871355),(1739,8302034753246343725201),(1740,143617668984422448746939432964),(1741,68726725271643),(1742,68726724976693),(1743,436895898468458528),(1744,105007723020320),(1745,887266307572621385),(1746,1819524072808636460),(1747,563017029469773901),(1748,990909025943101573),(1750,123313828206972439588618313),(1751,270245118056210477),(1752,292763115588943889),(1753,554003234286264358),(1754,110512261300245),(1755,14647106637931078631428),(1756,2140029502325107499012),(1757,468430991934283783),(1758,117108055801989),(1759,25994192765705135744663556),(1760,10067542049),(1761,563017030140862524),(1762,68725986828350),(1763,53332018733109),(1766,35738289045525),(1768,15089828495700107870212),(1769,9408979023552627589310),(1770,463918595878076423),(1773,572025878461669447),(1777,292763115857453076),(1778,1040437629077069974),(1781,76169005104756330836492342),(1782,68726724984891),(1786,243207025671061508),(1787,25692699257109127823933444),(1788,4021858607171692167176),(1792,88255421988844984502124548),(1793,9335070436322008604836),(1794,14905541204448014311456),(1797,69825297080375),(1798,382836208453361669),(1799,2576009637333004807194080471728132),(1800,15053115190025522962517),(1802,563000536124137532),(1805,1148527868289548342),(1806,37783470176378294438010951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613628,get4 s2613628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4c38983dd0e5d 0x74435781690ffe 0x110c27484e508ba 0x1c6c3b741698562) (w 0xd4c40f80b90006 0x1c9a0e8c44308ba 0x37416b86a31b82 0x100423e80d9014e)) (q (w 0x110c22e80190172 0xb5c56446af903e 0x74435786fb9976 0x1f120e8c1690562) (w 0x41c4bf80531982 0x100423e80d902a2 0x1abe001877f0886 0x9fc2a6826516e9))) (q (q (w 0x5cc5c585f913fe 0xcac00181d10efe 0x11741a980b90562 0x190a0e8c81f0886) (w 0x110c22e83dd05ae 0xd4c05c82370e2b 0x8de221845d06aa 0x74411b87150efd)) (q (w 0x74640f82b10006 0x1e7a11bc58517e9 0x101c2a4855d0b0a 0x9bc0af8cbb0802) (w 0x190456485bf0b76 0x1e0c39882d10b26 0xd4c0b480030ede 0x110c15881d108ba)))) (q (q (q (w 0x110c1c0845e8e37 0x50c5dd87548703 0x54416b86a30e4e 0x11f406c80a701ba) (w 0x1db405c84430802 0xe043c586fb0006 0x640b480030e36 0x744221845f08ba)) (q (w 0xe0615887150562 0x9bc68781e10669 0x1c562ac81928df7 0x1c6e16082cd0dc9) (w 0x117c1c080c50f21 0x1d4a0e8c44303a2 0x31144c181771162 0x207c05c80030f02))) (q (q (w 0x2e462481d104c6 0x19021c0c1d1103e 0xebc3b947198e32 0x152401987790b06) (w 0x101c0af847d0aba 0x32ec137840107fa 0x2b2439685bf0b76 0xb442c983dd0c82)) (q (w 0xd4c142876d0e5e 0x207c221845d0702 0xc158816903a2 0x138c38387928e4b) (w 0x74439282b10702 0xcc38181d48e0f 0xff40b3847d0d9e 0x32ec637826f0802))))) (q (q (q (q (w 0x1904564872d0b7e 0x1c1c39782d107ba 0x110c40f845d0032 0xa140b482b10006) (w 0x243c3c8416983a2 0x5a622181690702 0x24140e8c37d08f9 0x14a40da83d501ba)) (q (w 0x643d08147017a 0x13a4272881f08ba 0x20c20dac2b10886 0xca452d41d580ee) (w 0xac613f82e50bb2 0x77c30283210315 0xca45c3418b9492 0xb94598818a8703))) (q (q (w 0x18bc2fa81510702 0xca433846cf8cf2 0x27fc323854c8e0f 0x17d40b98b8b0d92) (w 0x41c21089768d93 0xdec0a880d90a62 0x191c3e387f31412 0x380c2a6858d0b0a)) (q (w 0x5cc5c589ff0a96 0x110c15686c90fd6 0xd4c05c85f509c6 0x110c0da845f08ba) (w 0x29143c041b582d2 0x65c1918c628a63 0x2e413e82e50a62 0x98c2fa8003103e)))) (q (q (q (w 0x332a0b4c169036a 0x62a0dac6050652 0x3740e8418b8702 0x3140b4878e83a3) (w 0x249a0b4c44308be 0x13040b4453182e6 0x1dfc4bf87c48c8f 0x1c9603188308d93)) (q (w 0x1944393c38105c9 0x1cae31785f50cf2 0x1cac357472d8efe 0x110c200847d01b2) (w 0x1c9400746af89c6 0x11f406c872d0e4b 0x32400184e30802 0x54422186af019e))) (q (q (w 0x13342658cbb0fca 0x191c0b48491095e 0x8de0b982368d5f 0x1cb61a9872b8bf2) (w 0x5a2398c0d912a1 0x13043c54733899a 0x2e0240ac6af02d2 0x138c39987910cf2)) (q (w 0x1abc40a8169095e 0xc942f88c608d5f 0x20be077888a902b 0x1dfc3db888d001d) (w 0x16dc1e7813e909b 0x67c135813f845e 0x212433a81d903b6 0x3ac19383df108e)))))) (q (q (q (q (q (w 0x219e3ce86090c5e 0x1fa4001877709c6 0x1eba445c7330c8e 0x222c12b8b930a9e) (w 0x1ccc32387770fd2 0x59a323c6af0006 0x311c3d446c78d8e 0xbcc12489168e67)) (q (w 0xc541858523069e 0x2e44af42f38d02 0x13ce07584f31092 0x1dba445c1510c8d) (w 0x1e9244ec77f19ce 0x1dc2451c7950a72 0x6563bf876f032a 0x296a179c2f30f6d))) (q (q (w 0xbcc3178679102a 0xc0ca88a30c12 0x191c13684af09c6 0x222c0b484cd0d5e) (w 0xbce001889c832b 0xb3c17984f30f41 0x138c266888b032a 0x65632386af02d2)) (q (w 0x33da179c7150b8d 0x6c09082d9015a 0x31410b827108c2 0x1abc0ca814b04ae) (w 0x2b60b480030886 0x77a090c5f90a61 0x1fca0b4c323063a 0x574361419598b2)))) (q (q (q (w 0x13ce19182e4863b 0x7563f581d50f8d 0x2012056c0ad0ff1 0x1054335453181b2) (w 0x2e46e085248c8f 0x19ae40280d9103e 0x1b0e05686af8982 0xf4238ac01b1bed)) (q (w 0x1e2a40ac50d0a2a 0x2b4402488b9892 0xc6c1c080a8913b 0x57434080d90a0e) (w 0x1ddc3b8876d100a 0x25c440f40a98006 0x1cb450d48ab829e 0x110c22e88ed88f2))) (q (q (w 0x22ac3d781510e66 0x46a455c80501b2 0x13343f4411b82ba 0x46e257883b0236) (w 0x11e41bd8c83169d 0x1ccc28384af0886 0x1ebc44e80d902a2 0x1b0c05488ab0236)) (q (w 0x38743c3411b815a 0x2e44bf864108f2 0xafc2668443103e 0x19cc34087910556) (w 0x46c44b87850f16 0x2a636180ad0152 0x347c08dc3dd0d29 0x30c16b811f0c86))))) (q (q (q (q (w 0xec22f845d014e 0x47e402844308f2 0x18c0358751001d 0x47e266811e8557) (w 0x1b3a339c5850a95 0x1fda367c77f0a0e 0x19cc3f8489d8cf2 0x17e40b9837b13fe)) (q (w 0x2e2a339c3530f8a 0x19e428381510e4e 0x1b3c5d386730e4f 0x117c22e84790172) (w 0x110c3f2880501b2 0x1b0c054811f0006 0x271423c46cf815a 0x17c42cc854d0a76))) (q (q (w 0x110c22e835302de 0x29243c880030eda 0xe044d189c50c0a 0x11e428381510172) (w 0x19e440280d908be 0x1b3c3b6878b0f22 0x2a408f80030886 0xa8a1c0c0ad0d86)) (q (w 0x19e406c8a0d18c2 0x2014304862f0bea 0x1b3e001876f0efe 0x2882455c19d001d) (w 0x36425786cf0e4e 0x47c1c087e5100a 0x1c9e05686c30152 0x22ae3d288ab1bd5)))) (q (q (q (w 0x6640e3822100a1 0x9dc172800f00c6 0x33c45585f51072 0x201406c87270192) (w 0x1f9425784430d9e 0x1b0c054811f0702 0x5440c54051815a 0x1dfc33c88410a0e)) (q (w 0x11841bb86aa8443 0x110c5d386730d92 0xc25780d90442 0x33c39246cf82a2) (w 0x36411086cf0192 0x11e464e8003095e 0x1f94028880501ba 0x1b0c054811f0886))) (q (q (w 0x1461c084af015a 0x110c1bb81e50121 0x32743c840918972 0xe0425780510f16) (w 0x1b0c05680a9023e 0x14e451887e880a3 0x1ddc22187af029e 0x7946fb40a98006)) (q (w 0x167432a411f8036 0x145415f85d107a2 0x219c63488490a1a 0x1e7406c83a50c5e) (w 0x1c541394221895e 0x884230438188c2 0x265c3f48d7d08be 0x1ddc22184790076))))))) (q (q (q (q (q (q (w 0x14436188050006 0x1b0c0548b95015a 0x31402840a980a2 0xc54124834e8443) (w 0x8844ca450d8d02 0x1dfc0ae833c8b3b 0x33a2367c7710ede 0x1c9622f84af0be2)) (q (w 0x18bc1848531074a 0x110c0ae87950f6e 0x1c92298c0030d9e 0x14343db862f0612) (w 0x228c40280d9074a 0xc22186cf0a62 0x6c0f48cf68a1b 0x36c10b827108c2))) (q (q (w 0x143412b814b100a 0xc22182210b3a 0x2a402886c3015a 0x143638a82748153) (w 0x12e412d811f04e9 0x117c01d8b93059e 0x1f1208fc44308c2 0x47c23c4531988e)) (q (w 0x110c11080ad100a 0x19aa028c0510152 0x2e44ca40a9897e 0xdd41bd8194823f) (w 0xc2c50f8a2e832b 0x54415581068443 0x2a440287eb01b2 0xc0288781015a)))) (q (q (q (w 0x1abc0ea40a98172 0x201406c80030f02 0x8da0eac051015a 0x1ffc2fa845d06a6) (w 0x7541bd87f30152 0x110c23c80030f02 0xddc3558051015a 0x201406e847903aa)) (q (w 0x2e414580ad0886 0x2a600180510f02 0x7541bd872b0fe5 0x110c230847906a6) (w 0xc0288781015a 0x14419680a98152 0xa2e06d8380846f 0x265c0af86bf0ffd))) (q (q (w 0x1e9c2c2853b042e 0x7541bd81950fe6 0x11e411b846106a6 0x1443c080a90f26) (w 0x1460018443015a 0x13ac054cba51009 0x57412040ad8172 0x1db405c80ad0eee)) (q (w 0x26543bf40ad8006 0x110c22f84af17c2 0x3641f941958006 0x2c540ca84e3100a) (w 0x2b4481877702ba 0x252a056c0030eda 0x201406c810b0282 0x8440c9419589d6))))) (q (q (q (q (w 0x1a9a0eaccbf14c6 0x74450481d50186 0x57427180050ede 0x14470886db0886) (w 0xd641d642378006 0x29c08386a700a6 0x384411b80d908ee 0x143b781d10172)) (q (w 0xc0ae84e300a2 0x1b5c2e342378886 0x32ac14484b70617 0xdec3bc8a0f0ede) (w 0x201423c82f501b2 0x188411b8da70cc6 0x1ddc0ae8b170efe 0x110c3b980b9032a))) (q (q (w 0x7520cac0510006 0x74435380db1412 0xf2400286d90ede 0x138c277814f0e26) (w 0xdec6f28778800b 0x1dbc06d809083ab 0x11e406c803b03aa 0xf6c1ac8005100a)) (q (w 0x344c0ca846108be 0x1dc43b680ad0ee6 0x1602880030886 0x2463ce88910fd1) (w 0x98c43f80f51099 0x5ac0b88b170f4a 0x2132056c2790dd6 0xa7407a85c9149e)))) (q (q (q (w 0xc440cb82630666 0x2b417489350f4a 0x2c409d40918122 0x20bc00780af015b) (w 0x249c52a816b02d2 0xc0c17940f584c6 0x65614882930cb6 0xabc2e385550e39)) (q (w 0x1c2a0eac6210cbe 0x8de0f285c70aaa 0x11e432f8403129d 0xa2411b42af8886) (w 0x1c4c0ea82af01b6 0x11e432f803b0806 0x201426484b708c2 0x110c3108803103e))) (q (q (w 0x1a1c18e423780a2 0xabe15f89ec8513 0x36b2179c0511716 0x74418ec6ab0d4e) (w 0xba436480c3017a 0x2e417980911716 0x13c427780030886 0xcb602884eb029e)) (q (w 0xcce03180e91085 0x1a9a1bbc32d1329 0x7441ac86730c56 0x207c26583c908c2) (w 0x24417486c912fe 0x13bc00184431716 0x144275814f09e2 0x73a048c377065a)))))) (q (q (q (q (q (w 0x5cc64b858d10d6 0x13ac199800e865b 0x24406780c900a2 0x18c5f24091800a) (w 0xbce08f82f28667 0xc7606180bd0639 0x1d441bbcca5001d 0x1ebc0a883f38666)) (q (w 0x20ba2aac05109d6 0x3c2fa80f509e6 0x282207ac0c9019e 0x1cb435387b101b6) (w 0x132c1e4846106b2 0x13c42778443103e 0x1ccc07a879500a2 0x33c007803101d2))) (q (q (w 0x1edc2aa80b90192 0x2443d7815105e6 0x14427584e3000a 0x65c0cf81be8123) (w 0x3ac6318347020e 0x97c18540f58626 0x11f400780110d4e 0x74419980d901c6)) (q (w 0x6fe22180f50f06 0x1a741ac80c308c1 0x41c035800f014a 0x3d43c181d1037e) (w 0x1c5c15783330886 0x13bc3108e111b4e 0x25fc3c3878509e2 0x1442758897000a)))) (q (q (q (w 0x92418640f58122 0x28a20dfcbb306a2 0x6fc17582e310d6 0x47c07a41d18d0e) (w 0x225c3c281d10f22 0x14427580910f16 0x348c4024091800a 0x2a604880a881eb)) (q (w 0x3c0318d291009 0x66403181c6823f 0x324067811e855f 0x244002814f0152) (w 0x54435787ae8153 0xfcc08fc0a90122 0x23b423042f3800a 0x110c40280d90e66))) (q (q (w 0x2a408f82f30172 0x225a054c091000a 0x24407a811f8d5e 0x1abc3c540f58152) (w 0x1e440e880a90122 0x47c07a80b9046e 0x1404880a90f0a 0x64c36d8742800b)) (q (w 0x156c10a803d0123 0x110c23e8ce1052a 0x118400983ac8153 0xd6468e401386b2) (w 0x156c10a809081eb 0xbf43328d590806 0x110c23c803b0006 0x2a2048c051100a))))) (q (q (q (q (w 0x14417e84f10006 0xab462487a08153 0x71c0fa8168823f 0x484031882f033a) (w 0x5a20c9c00f02e6 0xb94417892702d6 0x3240678192846f 0x6842c281ca8327)) (q (w 0x64e0c987a085e7 0xc2e3f481510a61 0x20bc19185f5046d 0x8de075830b001e) (w 0x47e1568193023d 0x110c07a831d08c1 0x1402882fd14c6 0x370419b431d81ba))) (q (q (w 0xab406c8b8b057e 0x47c00280a905fa 0x14dc61643f380a2 0xbcc2a581cb0fc6) (w 0x20c42fc81730b1a 0xd4c00780630f86 0x2e406480cf08c2 0x36423b831d07e6)) (q (w 0x13bc278811f0152 0x144002844309d6 0x47e53580a9855a 0xad608383330569) (w 0xad2179c88b0f39 0x36434d80a502a2 0x149a15ac03b05e6 0xd641d182b51b82)))) (q (q (q (w 0x110c23c811f08c2 0xab4054880501b2 0x1e5a08fc2ad0326 0x3641568c49174e) (w 0x64e0548805023e 0x1e740a88c470f2d 0x201406c84cd046e 0x324067881f170a)) (q (w 0xab408f81930172 0x24402880050152 0x163c780050152 0x183462c89bd19e1) (w 0x1422189248123 0x1ec414487f08153 0x64e0e88794823f 0x1cca0e8c15103a1))) (q (q (w 0x7b413742378512 0x198468b8334855b 0x50c21683ae856b 0x7ac23e812d0066) (w 0x59c07a81e5022a 0x2e4c13a825b04b2 0x140018443059e 0x1bbc390845b09d6)) (q (w 0xf2436886f10d82 0x14427884ef07b6 0xa243d9403386b2 0x316408f41158fee) (w 0x45208fc37506f6 0x45605484cd0066 0x14096c2cf1a95 0xc2c11b83db08b6)))))))) (q (q (q (q (q (q (q (w 0x5440758115099a 0x13bc05484f109d6 0x2a4c19a411580a2 0x4546a1800483cb) (w 0x7ae4cb8004822b 0xc4c03580ad01ad 0x1ebc4218b9d029e 0x1413684590066)) (q (w 0x14427580eb09c6 0x3c008835a815b 0x1ebc189813b0162 0x32e437686ff025a) (w 0x9b422c80eb0216 0x4b43d74237800a 0xf6c0568237029e 0x13bc271800508b6))) (q (q (w 0x350c02884eb09e2 0x1e840548005022a 0x4560a88192815b 0x9d40f6801b02cd) (w 0xd6a096c2d10c7e 0xcc16782750036 0x1bb437f845b000a 0x14427784f107b6)) (q (w 0xc4c3438b1e8067 0x3ac0a88771143a 0xcc48741938ede 0x1ddc0f5877f0326) (w 0x138c27580a9015a 0x1402880030886 0x31c34e862c8067 0x2a6230845d017e)))) (q (q (q (w 0x1bd40ea812d0609 0x18b437787130d96 0x18846d3845b096e 0x274420180a90432) (w 0x2a622184790076 0x194c05f80c711c1 0x2a445e845f18ce 0x11e44e8803b0432)) (q (w 0x110c3108803100a 0xcc00280510006 0x14c411087328153 0x20146c68460815b) (w 0x4b601980050886 0x11e401d82cf18d1 0x1a1c39941938886 0xc1a056c531015a))) (q (q (w 0x2b40ae87a900ee 0x11e41ba8193023e 0xc221880501b2 0xd4c0548033000a) (w 0x64c40240ad825a 0x253208fc0050066 0x18c00741938dba 0x110c48887e483ab)) (q (w 0x2b6056800503d7 0x1e94096811f0229 0x1e72054c0a9015a 0x2a605680a90982) (w 0x117c0198d8d1009 0x1dec00280a90886 0x1b6c37940338006 0x11dc1bd81950522))))) (q (q (q (q (w 0xeaa054c2570886 0x3d41e480ad87ae 0x11f400980db0d4e 0x110c0a580030152) (w 0x13c427780050066 0x15641c2401380a2 0x1b6432d870f0b8e 0x11dc0ca82930522)) (q (w 0x6c67e40a989e2 0x314230827307b6 0x4c054847d01b6 0x95c00184ef09e2) (w 0x1402884430296 0xc0c56140038066 0x7a4353869d0dc2 0x31a413986530036))) (q (q (w 0x36c492845b07b6 0x95c0018837100a 0x1402884430296 0x14221890f0066) (w 0x1607588fc8007 0x3a009c9bd0ad9 0xb940fd40338192 0x5bc4a1405184fa)) (q (w 0x4560a489148153 0x1fd208fc3d90755 0x12bc40f412d8006 0x325c43583c6832b) (w 0x27f44a181de8443 0x73c10e82e51862 0x1dc2c682378396 0xac413c427382e6)))) (q (q (q (w 0xac625f8d348513 0x2322179c06b03a9 0x27fc2a585470406 0x5cc2c585ef1716) (w 0x152c6468546860b 0x11642c589810baa 0x4b418280cf0bde 0x1754354430582e6)) (q (w 0x17bc182858f00ee 0x313c2b54305825a 0x8de0b98236860f 0x162c185c75105e6) (w 0x338a182c305025a 0xac646431d807a 0x9fc015c54b0a8e 0x77a1c2c5d50bb2))) (q (q (w 0x9f413c826502d6 0x151c1b08c06878f 0xc16182878e87af 0x23a21f9c5b30ce9) (w 0x181465644cb8842 0x127c26f44f38b5a 0x1f9433e87f88a63 0x15661c583d08aab)) (q (w 0x193c1a585990619 0x79617f81e48b1f 0x1676168892d1611 0xef41e0840d073d) (w 0x196e2d0856e8c5b 0x1fec335c9970609 0x16b41cd46738006 0x4f411786748d53)))))) (q (q (q (q (q (w 0x272c5ca87a4845f 0x1182355c58b060a 0x19ac355446181ea 0x100418e46ab8ce6) (w 0x110c23e88050526 0x1abe25f88c4863b 0x6b2360c9bb001d 0x162c46141ad843a)) (q (w 0x19ac41687fa8d87 0x932335c6ab0006 0x2554182424d857e 0x1bda335c66b060b) (w 0x1652355c2930422 0x12fc6a146c99b22 0x1b5e63985208d9f 0xf4236cc3230549))) (q (q (w 0x19ac5d846dd89f2 0xc9c4c8466b8ce6 0x1bb60c788e08ce7 0x1e8a32dc3750cb5) (w 0x269c40846f3980a 0xa2a37acc5304d2 0xbdc01b428b81ba 0xb8c1868628806f)) (q (w 0x18a60a781bf05d6 0x1932286c50d14ad 0x17c42cb83610bb6 0x1d603a81ce8bb7) (w 0x4b433586830fc9 0x2c643f14305860a 0x2ec4096466b8f3e 0xa2c60246f7860a)))) (q (q (q (w 0x2ebc63089b68517 0x1c3e44282708dff 0x18a238ac30d0695 0x212c30d4725860a) (w 0xc1430881af0e4a 0x1c960b18e0e860b 0x2c72393c0dd1ba9 0xbac1718a29048e)) (q (w 0x1c3e387881e8e5b 0x2cda362c6c508f1 0xafc25786510ba6 0x1cce2f4827108be) (w 0x2c723b6c21f111d 0x1f8a396c72d13ca 0x110c3994777936a 0xe02399c0c504ae))) (q (q (w 0xdec362438184ae 0x17a44da87b08d8b 0x32fc36283808ef3 0x1de43938189018a) (w 0xc1422187330ee2 0x2d64301879e8703 0x10a41d846c58c2a 0x240c2c0866a8763)) (q (w 0xe042f486c5018a 0x2cdc30189b88b03 0x1cb408746c58c36 0x282406c8bb713b2) (w 0x110c22c879d02ba 0x1c9e36283a104da 0x3ac1898a1d163d 0x1c9c41b84e3029e))))) (q (q (q (q (w 0x16044aa86c506f6 0x1e52182c381060a 0x17a41c0830510f6 0xe065d5830e860b) (w 0x243452d45818cde 0x26643e346c5861e 0x2f3a393cb370bfa 0x20cc26f83cf093e)) (q (w 0x15ce31785e90ae6 0x2154396c9550fd5 0x17a448887768e67 0x15ca3b8c8550886) (w 0x110c362457390aa 0x15442b9837b05d6 0x1c9c399877108b2 0x53c6c5858e8ae7))) (q (q (w 0x17f430187a704ae 0x17a406285730ba6 0x106452d4573860a 0x1942362c62f0cda) (w 0x24443d747279506 0xc142b987b90cfa 0x1e1a182c5e90886 0x14fc3c345739332)) (q (w 0xba42b9467d9332 0x1e2a2b9c3050cfa 0x1e3a33ec78d14f6 0x5742c7473385d2) (w 0x110c29f87930cfa 0x2cdc2ff85d30bd2 0xc1618285730e66 0x1ecc18285fd166d)))) (q (q (q (w 0xc1434287b2860b 0x15ce12b870e860b 0x1d1a2c7c2290535 0xb94495467d880a) (w 0x1b8c524470f82d2 0x1b8e52d832905ca 0x1a1418285770c35 0x53c69343058f66)) (q (w 0x1dde0758a1e8ee3 0x152a096c3050259 0x5f62f8854502fa 0x152a182c3050fe9) (w 0x1c423bcc36902f6 0x110c22f86d718b6 0x17242e683068daf 0x187c0a08651069a))) (q (q (w 0x33e432f852705ea 0x1c2c1fc840307f6 0x1b5c25784bd0962 0x233c40283750076) (w 0xc1e32c844309d6 0xf4431884d30ca1 0x17c43f289cf1626 0x12c65218772869b)) (q (w 0x15dc183814f0699 0xc1e09683050962 0x261a1a6c92f0f41 0x314258c89906a6) (w 0x17c429d8307057e 0x1fb4314812d0aee 0x1b1424f83d0860f 0x217c1f8838114b6))))))) (q (q (q (q (q (q (w 0x17c43fc86051066 0x28bc2d78b32897b 0x12f43fc85cd8702 0x1b5e2d7856c897b) (w 0xc1e18384bd0fd9 0x53c29d8c850e29 0xc1c096878f0aee 0x722183c3070e66)) (q (w 0x5cc054886b1252 0x1fb225ec53b192e 0x18a43bd4307860e 0x4b4183857f0e17) (w 0x1a1c0f54307860a 0x30c01d8d6c8e23 0x233c4028521014e 0x1304275844308be))) (q (q (w 0x19ec3fc86870fca 0x25543c740a7860e 0x317c3bd87e5097a 0xc1c34380a70afe) (w 0x29e0968577060a 0x1dec13987110f1d 0xc2bd870b0f86 0x1e8a096c0a7060a)) (q (w 0x53c3bb4307925e 0x1c2e062892e897b 0x4b418285790005 0x88c4e140a7814e) (w 0x4e0098570825b 0x4f409b84fb1055 0x12bc32288e2860b 0x1c562cb885e8e23)))) (q (q (q (w 0x1eca3b9c2090cf9 0x24a436b40a7814e 0x23d236bc60503be 0x5fc32d477786c2) (w 0xc8619086968cb7 0x2a6a2dbc5b712a5 0x1414295469789c6 0x5a439a477f885e)) (q (w 0x1e16075810e8f03 0x2dfa3c5c8151535 0x17f42b987a70c06 0x17a42c486130ba6) (w 0x207c25786fe8ae7 0x1efc3e3862f0bfa 0x15ce2f489030ae6 0x19de34186770e59))) (q (q (w 0x34ca2b9c0c50ae6 0x1cb63f686ff85fa 0x110c286803b119d 0x110c15f87268077) (w 0x143401d847a8a1b 0xee27585e90886 0x9c4286c5e90a19 0x184c2e9803b04b6)) (q (w 0xee3e185890bd2 0x1432393c2ff0e8d 0x184c301834d0ba6 0xa2a286c5e90b12) (w 0x2c643cb828b84ae 0x29c221850d0f7e 0x9ba01dc5730076 0x31401d450d8e4a))))) (q (q (q (q (w 0x184e5c280a68077 0x1e723c6cc430f7d 0x110c309878d0516 0xec0628683014e) (w 0x273c40c403b8ae6 0xa2e58988d50a5e 0xec3c7457382a2 0x1e3617a8d328077)) (q (w 0x26d23c8c25910ed 0x2f1c40f48118bd2 0x25543f58b5f09c6 0x205606288110fe6) (w 0xf2c1e784df18c1 0x33445b38bcf045a 0x1f8c1bd847909c6 0x18bc2f4844308b2))) (q (q (w 0x1b142db482b8bfa 0x19ae5ca866a8b6f 0x20b605384431002 0x33a4420c2b705dd) (w 0x2d9c0ca862f1072 0xcac415882d09c6 0x205406280a70bd2 0x1a8a40ac9551022)) (q (w 0x184c3f2482b86b2 0x1b6240ac815105b 0x138c5c046d98346 0x207c257866b1002) (w 0x110c40a85191022 0x1f92335c0c5014e 0x1a0c4164811970a 0xec3c7866b0cee)))) (q (q (q (w 0x3ac055895a8077 0x58413740ab864e 0x19de30686d88cd7 0xaf405b84a908ad) (w 0x2e4a05bc26911fe 0x15c0dd42bd84aa 0x12a601d87f488af 0x286236cc60110a9)) (q (w 0x56c6cb481584c6 0x17ae2f58b7e903f 0x34da3bcc5f90ef1 0x182468d484b8af6) (w 0x219e2808c94909b 0x6fa006c00d0119 0x17241c2408d829e 0xe160c68932837f))) (q (q (w 0x186a36fc5df0dbd 0x19342eb84670a7a 0x17a44d285d309b2 0xb7468c453d8d06) (w 0x361e7800c90ff 0x205a442c9030fd5 0x1934650852f0b2e 0x21542e98151032a)) (q (w 0x2fc42f488850d06 0x205e28386e2832b 0x2042442c1511625 0x65405389990d06) (w 0x2d7438748118f86 0x1c3e2f482631322 0x29c3878b850f39 0x3a445cb190e1f)))))) (q (q (q (q (q (w 0x42c1e880c9001a 0x14bc41384d309b6 0x200427181511392 0x21542ec85ff0f3e) (w 0x110c38786831116 0x23643f645ff8bd2 0x42a445c0a70e1f 0x11f406c8b430066)) (q (w 0x1fb40ad8b3506f6 0x14fc15f8bf9142e 0x17fc41686831812 0x20443bd80a70886) (w 0x1bda019c03b032a 0x2d0c21f453f8aee 0xc2e29f830a8bff 0x186a0cac82d0329))) (q (q (w 0xcc2c581950d06 0x5cc0df86188067 0x177c15241958bd2 0x1341d246198ba6) (w 0x77c31980b6874b 0x1fd205bc2e502d2 0x51c5df40338066 0x1bde0a6810a8c67)) (q (w 0x2e42f486030009 0x222a002c0330076 0x13ac3d082fd0ace 0x1f943fc877b014e) (w 0x184c3fe4005800a 0x165f880050fce 0xfce28a832907e5 0x8ea002c0050fe9)))) (q (q (q (w 0x17644c1856782a2 0x1401980b910aa 0x2c2a002c7f50076 0x9cc0ca40338292) (w 0x12a400284590a7e 0xee17283c6800b 0x1dea002c0050fe9 0x290c3bd41958af6)) (q (w 0x356432d8664878f 0x12c2254c4eb119e 0xc2bb80c5059e 0xf5427289048963) (w 0x14a44a5801907fa 0x13040a3845d08be 0xf1c1d080a70886 0x1f9433c88168a7f))) (q (q (w 0x134c27d852e8c27 0x15ce2b983c689f7 0x2f7a32dc5f10e21 0x207a388c765142e) (w 0x2fda388c7111032 0x1c443bd4811885e 0xa7a2b9c5730cb6 0x29a32dc5d50bc6)) (q (w 0x1fb429d85f10962 0x1e3c0028003032a 0xdd439887348963 0x68c4e18571045a) (w 0x14ec00185770c1a 0x205e1c8800e8e23 0x14fe002853f0005 0x1fb43fc86050c26))))) (q (q (q (q (w 0x1400185f1032a 0x1c4405b46138962 0x32142f8845908e6 0x6543f6853b0962) (w 0x2de00280030aee 0x2dc3d082fd0ae5 0x1ddc309853f0fca 0xf1c2f887ed0a76)) (q (w 0x15dc0538443032a 0x196a05bc0050006 0x154c23c44b181d6 0xee2fa803a8a7f) (w 0x314c2f182690dad 0x2422a9c19f063e 0x5a41524573845a 0x1c442a980908c27))) (q (q (w 0x14ec05480030aee 0x2dc00280030aee 0x74c1608d0e8123 0x7ae0f5878e8aa7) (w 0x7ac05b8d5f0f85 0x14001809118be 0x7ae5ca87a08123 0x24605380910f1e)) (q (w 0x2da053c0770f85 0x1f0a048c0910616 0xf4205bcc5f04e6 0x13ec29a8ca117fa) (w 0xc2e5fe881884e7 0xf42219c4330a59 0x1b1227dc4d509ba 0x173441946d7862a)))) (q (q (q (w 0xa601484688e23 0x207234bc6970ff1 0x1d3e2f9862f0e9e 0x1dce15f8773145d) (w 0xc9c3dc8c270f25 0xbd44b2481985ea 0xb3c40fc33704e2 0x20ce55c8526905b)) (q (w 0x218c0d182550549 0xafc1758a2f04e2 0x8d456642eb8c1a 0x222e2cc878090ab) (w 0x4f2447c1630d45 0x103c05048918116 0xd4244bc08b027a 0x77a3b6c34b0eda))) (q (q (w 0x10d41e0421f843e 0x67c306874a9133 0x13742cb881c8e97 0x14ec0ba89589147) (w 0x15ce2b98d2a9157 0x231616182d30dc9 0x13bc22486270939 0xb1c16c86e4893b)) (q (w 0x236612c82709193 0xbd42ba85e318a5 0x216440483750b42 0x2166306847b08fe) (w 0x20242d089d508f1 0x78419d46658cca 0x12a2470c2cd04ea 0x11fa254c4eb1012))))))))) (q (q (q (q (q (q (q (q (w 0xf606e8293007a 0x34ac1ba85a110b5 0xdac1e8485b98b2 0x23a61b8800e91c7) (w 0x2b2a476c16118d9 0xbe619d833705f2 0x23b247ac44f11c5 0x17843bb48ed84ae)) (q (w 0xae615c82ee920f 0x353a486c01704dd 0x60446e49158896 0x1c9c19a49258606) (w 0x21418247279bc6 0x9540758c38860b 0x16fc0f2492984e2 0xc4496c2710cfa))) (q (q (w 0x24a43fc877b001e 0x34406580b9059e 0x236c50b877a9253 0x1f92499c14102b6) (w 0x1db2494c92904c2 0x1ecc0ae868705d6 0x3ac05c84d90be6 0x183459642eb9252)) (q (w 0x24a461f800e9253 0x2c6c51684510bca 0xbae3f282eb01d6 0x2c6c516845111d1) (w 0xbae175878e9253 0x2e44a1cbd50f41 0x26a4a6c2eb187a 0x1a1c3b64087810e)))) (q (q (q (w 0x24bc15f87b30edb 0x1e543b9876c929f 0x43c031894f0ede 0x17cc00781510062) (w 0x2e44a684d905d6 0x14d2175c0d10196 0x30f2185cbe10616 0x2092175c78f05d6)) (q (w 0x1dce065876f81a2 0x10441e848259252 0x20921f1c3e31253 0x29fa175c2eb01d2) (w 0xbac3f2482581ba 0x1d0e373874285d7 0x1a8a4a6c8630e69 0x253e46480bb0182))) (q (q (w 0x1b5a4a9c0910f9d 0x113c23346d78c12 0xf424aac5f309aa 0x3640c585151146) (w 0x1e8412b81890526 0xd944aa814f067a 0x32c00748a39756 0x4dc20d851692cb)) (q (w 0x170423c441b8276 0x4dc253813c8a2f 0x62a253c089112e 0x62468180d9029e) (w 0x77c64b877b032a 0x16842d987ed1756 0x1b143d086710c0a 0x13741e8878b0a2a))))) (q (q (q (q (w 0xc6c3c7883b09aa 0x53c0698282912f 0x25c616787948507 0x25de317832918c1) (w 0x253a118c17f0461 0x95c4928217104a 0x2646069827c930f 0x165c26c86dd17c1)) (q (w 0x20d415c46dd986e 0x136441c844f095a 0x18404342b98be6 0x5746504087801e) (w 0x20d442044ad89b2 0x14ac2088bfb1026 0xe5c2ba48418a06 0x1f0a0d2c5b1034a))) (q (q (w 0x140c279439798be 0x2004146880889e7 0x1bba2d8c9c1101a 0x231467f49a3884a) (w 0x10942628528934b 0xbec11a8338934f 0x1c4c70249a5934a 0x200448e49af94ce)) (q (w 0x1432313c4490c4e 0x95c41289150602 0x209455787248a1b 0x95c48a850d04de) (w 0x247650883ba8a1b 0x6244e088a30f85 0xc62451c7ed0f42 0x228c14984e301b2)))) (q (q (q (w 0x1fb43d082570312 0x1e3c3f68195097a 0x1fe451782e90b9a 0x340a18cc77b0f66) (w 0x4f40ca818901b2 0x168420e87ed029e 0xe0436286710c0a 0x1b343d983d10f42)) (q (w 0x1b36317852509c6 0x95c3f680d916f1 0x1e8430285150316 0xf441c086d70d8a) (w 0x1dec36681410f66 0x12bc42f85970b32 0x17cc317865109aa 0x225c3d943198632))) (q (q (w 0x28ba18cc7f90632 0xafc28687a1097a 0xba43bd878f09d6 0x68e0d189d6897b) (w 0xc62362c0eb1471 0x110467744bd897a 0x12f625e87b28d9b 0x261a0d3c1a718a5)) (q (w 0xf448a86530e4a 0x1436275850d04ae 0xa0c3c746538ef6 0xc643b887a10ca6) (w 0x9ba141c7b3097a 0x245412b803d111e 0x1e2c3d04319806e 0xcec11c83370632)))))) (q (q (q (q (q (w 0x10e218cc81d0b2e 0x12d4211871319fe 0x1f0c292852719d6 0xa0c18c878f17d2) (w 0xc66570877b057e 0x285c06c814d0315 0x6540c4833b1a06 0x19c430285a10fda)) (q (w 0x17cc3a789770cde 0x23b20c5c62f0ef6 0xbdc25ec0bb0182 0x8d419b894304de) (w 0x194e3d082570676 0x1e3c17285b30e0d 0x135426e83d10ca6 0x138c34b87a10316))) (q (q (w 0x1dec15f82830632 0x62e14181470ff2 0x1c8c38986270855 0x149c6758da51572) (w 0xcec11c823f066e 0xc663bd82bf09d6 0xc62215c061001d 0x62e141818b028e)) (q (w 0x8cc50b808b013d 0x175c45b87c2813f 0xbec43b86e3084a 0xb4c161878f10ea) (w 0x27c19d88db0672 0xfe40a385f30122 0x139434b87a10842 0x1dec294852509c6)))) (q (q (q (w 0x13541e884af0b32 0x19440a3885f0b2e 0x27e2f987f90c5e 0x2ae46758ab1135d) (w 0x27c3bd84eb0a4e 0xa0c0a382830316 0x68c517409f8fca 0x8c088418b867e)) (q (w 0x19540ff8bd88347 0x76c0a94283848e 0x16ce03081068633 0xf2313c9151ba1) (w 0x245435386271036 0x1a5e21c878e8ca7 0x8e616982390675 0xd945f48d2102f9))) (q (q (w 0x5f629d85450c8a 0x232434e890d0cf9 0x61401c85c50896 0xb4e4e08801101a) (w 0x202423f8b0f0f41 0x20041bd817f0312 0x151655a84eb1382 0x202432f82190b51)) (q (w 0x222c32a45a98b7a 0x16a423d80d90dbe 0xb4c3d087ed0316 0x18e455a87b30a1a) (w 0x994141827885a7 0x21d417489910bbe 0x10a43b282d30f1e 0xa0e3d985f30122))))) (q (q (q (q (w 0x3c22080651239 0x34845f982d388ce 0x1cf414187c306ca 0x20cc37787170e26) (w 0x12bc2f98639156a 0x149c2108525096a 0x15662ac83ba8c8b 0x191436bc4eb1569)) (q (w 0x1dec28c809f0c72 0x191436b8cea8c8b 0x191628c809f0c72 0xf1c3f6836502f9) (w 0x15ec0bec5770be6 0x146404f877b0c8a 0x54e13281528c8b 0xbd43c782e91322))) (q (q (w 0x17cc2e2880904e2 0x1e3c28687a08dbf 0x18e455a82e90316 0x17940308b7c8317) (w 0x1e3c43a8991020e 0x9c412d80de8dc7 0x1ae40c586e30a1a 0x1bc41be87ed01b2)) (q (w 0x344c23c880108f6 0x49c09284c50dbe 0x5042f98091096a 0x5143b28639156a) (w 0x1c5c3a0828281bf 0x62e21184250e26 0xbd408980d90835 0x112452e849d08f6)))) (q (q (q (w 0x37c290818b091e 0x19ec0a0851908e6 0x16a206fc639156a 0x112438987410a8a) (w 0x99c2154113956a 0x21d40088991020e 0x62e28686530f1e 0x96e18983190e69)) (q (w 0x2b0c4c882f502a5 0x1e84286818b0f1e 0x11ec3f680d904b6 0x108c08984791002) (w 0x12bc3248521084a 0x2440a2876501be 0x18e455a81410be6 0x146404f877b0c8a))) (q (q (w 0x146404f86390dae 0x34844a040df8f66 0x22c0d1411397e6 0x137429083d10842) (w 0x1d940398113095e 0x2ad42758141028a 0x1f0c1b289550c72 0x37c3228519013e)) (q (w 0x27c0ca817c81bf 0x37e06f81538a32 0x17042ae81850b55 0x5f6400837b1382) (w 0xdc40c5c031001d 0x3042378a4d1bea 0x171c13884410172 0x8d4565886d0566))))))) (q (q (q (q (q (q (w 0xb3c46d896d066e 0x18144d286970f42 0x1fb438e85a70a76 0x1c5c37c874102fa) (w 0x1964317877b0e26 0x149425a89a70be6 0x5f6293842301be 0xdec2e0819108fd)) (q (w 0x5f434841a39002 0xcac28c809f0c22 0x23a4237417d81be 0x21468380b912da) (w 0x4f409d82710a76 0x53415382590156 0x3ac3048a171596 0x1e8416788db1032))) (q (q (w 0x1c4c4d286970872 0xcac2f9862f0ef6 0x13ac27189a701be 0x1a440be84e509d2) (w 0xcac28c809f0c22 0x3ac09e417d81be 0x269421c87a11032 0x1d94389808b029a)) (q (w 0x96e195877b07a2 0xcdc19c82351189 0x1e9c075813d05ea 0x1c4c045814d134a) (w 0x96c4b583d10ed6 0x108c27184eb09ca 0x137429485250852 0x269c0be84af09aa)))) (q (q (q (w 0x14920bec0df08e6 0x1f0a141c4e5096a 0x7dc1dd417d82fa 0x108469082d2854f) (w 0xd942928527095e 0x8d43a342b397e6 0xb3c169c8db11c2 0x3c3c780b90062)) (q (w 0xd946908be908d2 0x236c34b431997e6 0x96c389823f134a 0x25f4236425b8ef6) (w 0x22c01183bb1172 0x109c3b28073029a 0x14a41e8842104b6 0x1dec18c84af09ba))) (q (q (w 0x138c1b289550506 0x5f415984e909d6 0x1a420bec5f301be 0x27c308817d0656) (w 0x1fb204fc0df0a32 0x51c04f417d836a 0x18a404fc15301be 0x49c092892e81bf)) (q (w 0x18e455a80de824f 0x28bc1a340df8656 0xc4c1278071094e 0x5143b2815381d6) (w 0x96e0a085190f42 0x25fc159c773021d 0x5043cb837d80ee 0x109e0a682448837))))) (q (q (q (q (w 0x24f221cce1b0f0d 0x1dc4bf8c2b1a72 0xea237c7a90f2a 0x43201dc78f10ea) (w 0x21d46908a5101d2 0x123e05387c30f1e 0x1dc23586cd0219 0x1d6c0758bbc894f)) (q (w 0x1ea2253c4a70f2e 0x1ea403b82b312fe 0x1fb2159c141028e 0x28bc2d886b30b0a) (w 0x1c40ac84c5848a 0x1ecc3b280df049e 0x27c29384290842 0xb3c060892e81bf))) (q (q (w 0x194c122803b0a1b 0x1d941e48071029a 0x108c21484b501be 0x149c2928ceb0842) (w 0x1fe206fc09f0122 0x93c0388421098a 0x49c3b285210a72 0x28ba122c1450282)) (q (w 0x131635981cd0336 0x27c1fa82450f1d 0x37c0a387b301be 0x2a41d287f881bf) (w 0x161442d8c590e96 0x1b6c0d187ed0a76 0x108c25a87a10792 0x11cc293852519d6)))) (q (q (q (w 0x96a0d1c3a1035e 0x5043d087b3067a 0x27c23981a3028e 0x16341e040df81be) (w 0x29c3e183650347 0xd9403b81a2814f 0x108406f80a68347 0x1d52122c09f0a4e)) (q (w 0x12bc09387870226 0x148421080a68227 0x51415983f50226 0x44e06f809f048a) (w 0x3c1678da1105d 0x129c446899e84b7 0x1d6a159c46f0be6 0x148421081a302a6))) (q (q (w 0x106c19e82b3095e 0x11bc28c8473028a 0x44c12281470282 0x312206fc09f01be) (w 0x44e3d0878f10ea 0x1614038824f0989 0x9160a0837c82a7 0x18a2159c0db1b6d)) (q (w 0xcda19ec639156a 0x269c1678713006e 0x95c46d82cf1b5e 0xcf619e87b286fb) (w 0xebc1d5801506b9 0x106e275833c874b 0x106c27284e906f9 0x235a20dc09f01be)))))) (q (q (q (q (q (w 0xa243f688eb06f6 0x21d401d8173036a 0x18bc2f980910f1e 0x27c06f84e30836) (w 0x1d9415584268513 0x1084214878f0076 0xaac14487f88557 0x13ac04f80910836)) (q (w 0x1c0468a428981be 0x25b447442ab874a 0x166441784b10a9a 0xf7c193860902de) (w 0xa2431785f30f42 0x13ac3fc4289813e 0xa2606f828907bf 0x1ab434c844b0c55))) (q (q (w 0xcf404f405d80ba 0x106e06f833d89d6 0x172144c289028e 0x36ec1d583af002a) (w 0x784636401586f6 0x9bc05d82fb05ee 0x1434167892f066e 0x51c12b841b11b6)) (q (w 0x176406a405d8836 0x38c07483f3001e 0x135426e810d07a2 0x1e3c24788750076) (w 0x2443e180770c5e 0xee02e8289013e 0xc5c69c876f12fd 0x1fe202ec077029e)))) (q (q (q (w 0xee06f84eb0076 0x12c44b6893d0219 0xc9c30480eb105e 0x153c3d4879500ee) (w 0x59a071c62f0be6 0xa243e1426f802e 0x106e05c881e87e7 0x1e8430480eb021a)) (q (w 0x38c1f98077059e 0xfce04f82890076 0x21c40078327105d 0x352213c0d10196) (w 0xd9c3c189fb0bca 0x109c086882701d6 0x51c1f9843900ee 0xa2404f809101c6))) (q (q (w 0x96c43940d58076 0x91408680d10196 0x1dc02e80eb0f72 0xec06a87c70f4e) (w 0x24406f84eb0512 0x163411b403b813e 0x3563c8827080bb 0x27c2bc8ca3014d)) (q (w 0x27a06fc33d0076 0x54c3b240e38a9e 0x1084053842902a7 0x37c04f87ed0a4e) (w 0xd9440b83bc81bf 0x916455807717e6 0x1ecc07183df01bd 0x12bc05c8b6481bf))))) (q (q (q (q (w 0x29c21085291286 0x15442bc878f072e 0x38e06f803b013e 0x112406086530791) (w 0xe9c21184791286 0x27c210803b014e 0x1e8406f852719d6 0x9141be87c2814f)) (q (w 0x29c27484e50f42 0x37c01d8577013e 0x29e07187ed0f1e 0x2de04f80b70075) (w 0x15dc3a881d5046d 0x15dc04f80b71156 0x2172053c0a70076 0xef420683d1120e))) (q (q (w 0x17cc03b81a312aa 0x37e1cb80b786ca 0x38e01d8577013e 0x38c3d9814502a5) (w 0x37a0a9c0a7013e 0x51c0a940df8aee 0x15e43d440a7814e 0x15e43e341538f62)) (q (w 0xc7c2b942378fe6 0x2a4122839b105e 0x34ac62c853b082a 0xec2bb80a701c6) (w 0x1a6a01dc473013e 0x27e400880d0896 0x10b41ae823f1add 0x1bbc38b87210e02)))) (q (q (q (w 0x29e1d683af07aa 0x29a054c4f109de 0x20042e084491606 0xec3f240a78152) (w 0xd4c2208c348153 0x108427183ab1002 0x13640ae85350a5e 0x12b436e40e386f6)) (q (w 0xf1c07187c2848b 0x210415c83d084b7 0x20e43a785970513 0xae626c85f3186e) (w 0xc2a12dc25b0f65 0x1ec4185c4d902ba 0x2a456380a904b6 0x13640a8827284b7))) (q (q (w 0x339c05387f884e7 0xdec048878f0f42 0x9ce13980a8814f 0x42461a80d11741) (w 0xebc1d5805306a6 0x15c271809e867b 0x1084053852d00b2 0xdec26c803b067a)) (q (w 0x15e0a887a101d6 0x1e8402b80d304c1 0x19e43bd87f91ac2 0x164413987c3078e) (w 0x1fb412d80a90c22 0x1ecc343830a80af 0x27e12282b880b3 0x19342cb877f07a1)))))))) (q (q (q (q (q (q (q (w 0x17741b289550be6 0x15c05484d912d2 0x1c9c1988944814f 0x14b4271831904e2) (w 0xc462e82cf1266 0x21d43fc8d21001e 0x2d9405c896908a2 0x13641b289550122)) (q (w 0x2a4053867900b2 0x282202bc0570ef6 0xacc580405994e6 0xbdc01b86e10d46) (w 0x43c06581d4806f 0x29e075826113b2 0x125c1a7424582a2 0x27c3dc815d0eda))) (q (q (w 0x7f42f980a909b2 0xe043f5425b8076 0x7443dc42738f5e 0x7f412d8273013e) (w 0x163405b41fd8076 0x238c271800c816f 0x113c1b88801001e 0x28b458d844108a2)) (q (w 0x96e167892f0172 0x17cc41c86790511 0x30dc2cc859709b2 0x91612287a684e7) (w 0x96a144c32b04e5 0x2dc3e3824502a2 0x15c0fe80a90512 0x266c146856283fb)))) (q (q (q (w 0x7460e887a8848b 0x7443d9868701c5 0x38e0548057016e 0x33941d583570d45) (w 0x138c29684210e36 0x95c57f837b1ace 0xb3417e8a631b76 0x54437d85530f86)) (q (w 0xbf412b8dbb14c6 0x96e4ec896483a3 0x1e8441780eb04c2 0x96c085428985ea) (w 0x11046948a0884b7 0xeac0298353186a 0x138c2968421075e 0xae626c837b1ace))) (q (q (w 0xa2415c80a70f2d 0x13640d781d102a2 0x2a407181fd016e 0x8843d940a780ae) (w 0x2a406f80a70f1e 0x5cc64040e380ae 0x17cc4398793145a 0x36443a8c3c83a3)) (q (w 0x20d20fec2fd00b2 0x1e1c43781731902 0x8840fe81128443 0x38c195827303a2) (w 0x29c2f98091016e 0x15c05484d901be 0x2d6c13c40578fda 0x29e17485f31322))))) (q (q (q (q (w 0x2de32a85430501 0xec1758309013d 0x150c32a409f80ae 0xf440d282e5012e) (w 0x113c1b58371001e 0x175c2ee85e508a2 0x34c41a80a71636 0x136429d85f30c72)) (q (w 0x15c054809f04da 0x27e1b8854c812f 0x15c01d827305d5 0x3c0d282e48077) (w 0x113c1b888e3016e 0x175c2ee85e508a2 0x17cc06988351636 0x27a053c4d90a76))) (q (q (w 0x29c01d409f82f6 0x2a402b80970656 0x42c0338b448077 0x15e5a1899f0222) (w 0x13fc2414097829a 0x2a66bf829a814f 0x157205bc06d1b79 0x115459340df8af6)) (q (w 0x44e2e7848281c7 0x117a0d2c8e308cd 0x6046cc41d1919a 0x1a7425d871683fb) (w 0x9ce28284328443 0xa2658183fd0a2d 0xae624485110739 0x29b2112c22513c1)))) (q (q (q (w 0x1de400742e98cf2 0x10f2175c861076a 0x25a4184c3cd079e 0xbac177430b89a6) (w 0x17242ea865119d2 0x45c08c8c23090a 0x55c31888a10262 0xbae269852b0a5e)) (q (w 0xc663e8844f0615 0x2443ee82eb0879 0x14ac1e683cf0632 0xbae269852f02aa) (w 0xc242f586010fb5 0x175c18587ce8633 0xc6400283090bd6 0x14bc0aa852b05d6))) (q (q (w 0xec3e7400589a6 0x5ec00742eb8122 0xecc1da8c2316a2 0xbac3ed8861090a) (w 0x4c408b852b000a 0x14bc0ab811905de 0x134c328864d0406 0xf341e7843d0c62)) (q (w 0x134c295852f02aa 0x45c45087da822f 0x162f8800505d6 0x1eb208bcbcb0739) (w 0x36c208cc7ab0076 0x13c15241318286 0x80e27c852282af 0x1f6a152cca107a1)))))) (q (q (q (q (q (w 0x254c3e482ef8122 0x120c2f085748613 0x181c656430b8c16 0xcc620683d08633) (w 0x57434385331aea 0xf4219ec4db09a6 0x134c26d833d09fa 0xd3e2f48878867b)) (q (w 0x57419e85010a5d 0x2d2465b433d8d0e 0x1724089437d8216 0x29e30380a68227) (w 0x31521c0c5d314c1 0x374a1d3c5ad0726 0x126a1d9c60709fe 0x77412843b58626))) (q (q (w 0xb6c33541db83b6 0x17442f28bc084a3 0xf7e0a28adc879b 0x120a1f9c4b30791) (w 0x1e62213c5d90bca 0x1eb2214c79b0122 0x46608c842d8006 0x2002219c95d0fa9)) (q (w 0x1f2a21cc44909de 0x71a237c0910076 0x143c538448f8d6a 0x126e30086c2892f) (w 0xc62056c3db0159 0xae4620431989fe 0xae6226860f01e6 0x36fa253c5970a99)))) (q (q (q (w 0x12c612b80bf018e 0x181c20b841d191d 0x111c22f44b5827a 0x4e226ac0bf098b) (w 0x8ae242822b082e 0x2732286c1451615 0x24dc22f451789ae 0x150e07f8c2e8a47)) (q (w 0x14ba2a2c4ff12f1 0x1334291454f87ca 0x15ce076889a8aa7 0x185a2bac0b913b9) (w 0x366c23c45a78d12 0x54400645a98892 0x13dc5e545058a0a 0x174e0ae883c8b8f))) (q (q (w 0x122f4c5bd08f9 0x22fc47340058cf2 0x34423643b98772 0x18a60698b528bd7) (w 0x229a215c0670855 0x25ea315cb93018a 0x28c43ff41498292 0xa2322c0910886)) (q (w 0xd945d04029805a 0x194e16e8718805b 0x22da335c14f1691 0xb44463402d805a) (w 0x1a760af82168d37 0x122424f841311c5 0x1ab6305844d15ce 0x182c2b584190905))))) (q (q (q (q (w 0x105420c84848ad7 0x1ace2fd8af68833 0x1ad60f781e70675 0x1aca35cc53b0e91) (w 0x1aac14846b388a2 0x1b0e0a288ee8d57 0x14c0d989610211 0x1b361ea835c8367)) (q (w 0x308a36bc2d717d9 0x142c47146db89ee 0xd9e1b385ea8dbb 0x162445b85e10a95) (w 0xb5c5df45eb86ca 0x1b8e2808d0c8dbf 0x14a2378c53d0fed 0x122237cc4bf100e))) (q (q (w 0x103c21f46fb81ce 0x1c760578c868e0f 0x2ea2390c36b1791 0x26a433647238b42) (w 0x1c961f283c08cdb 0x2daa393ca9115cd 0x9740fe47358732 0x1d1e5fd85328e83)) (q (w 0x179a36ec5110db9 0x2bc0598487094a 0x1ab405a85e68167 0x2cc235846d0942) (w 0x14ec30585f7089a 0x183c246400b8016 0x183c59740b381fe 0x11b61f284e0816b)))) (q (q (q (w 0xf941e8842f09c1 0x4e60428138885f 0x104420688130cad 0x129659486428943) (w 0x2c02356c7010749 0x644824749954e 0x1d3e07683168e97 0x160633d86070b01)) (q (w 0xa5e2f282970919 0x170424183750ab9 0x8a42b8455d8882 0x182c1c6853b0b06) (w 0xba2114c5b50b72 0x1b40fb42e989fe 0x16d61aa894683ef 0x108c32f84030755))) (q (q (w 0x108c290440389da 0x80404045b989da 0x8061cc8b9e8103 0x183c13580f90541) (w 0x1db60688a348eab 0x121a3b7c0d11b51 0x2bc00747738c16 0xf42057c3951772)) (q (w 0x1b341d6477989ae 0x18d457c46cd875e 0x318411688de8eff 0x221a116c62f0cde) (w 0x2be2268b73015e 0xdca3c1c2fd1785 0xa22013c02707de 0x7d410f428987f6))))))) (q (q (q (w 0xedc592421f856e 0xfda15bcbb50912 0x17040c84025804a 0x2ba20c8c47f08f2) (w 0x1b4a1b9c39b0826 0x1eaa1cdc60d0722 0xe6436943b785ae 0xdbc25343998c1a)) (q (w 0xdbe2fc817b07a2 0x24aa1f7c4dd0ca9 0xfde2fc8863126a 0x11fe13180ef140d) (w 0x11fe23f8815001d 0x17e430680e511f9 0xb5c29144a788fe 0x32423f4523899a))) (q (q (w 0x9c2a6447f894e 0x129e43f87b6804f 0x1f243c489730fbd 0x1fdc4cb87da8cab) (w 0xf1c3fa46d38f9e 0x101c24888d2878f 0xcd43318661041e 0x22f43108b0907c2)) (q (w 0x9a444a466385a2 0x1b5e11f86d68f0f 0x190c10683d910ed 0x2dbc552833b066e) (w 0xad41f088d08f13 0x124431088bd0c7e 0x200c20386210c82 0x2b5947a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,1148557008301703387),(3,69827377356839),(5,1040451924875976851),(6,122059683528839),(9,76775866388575340004229286),(10,257522661221307970811783872528),(17,66800826099900788803485832),(18,4949492319301976595413297863753896),(19,73753182877625248006832269),(20,120960574595205),(21,73753035303672658330419349),(22,70125556755946384825417860),(25,436900845800923153),(27,17115575176317557277088818839498670084),(29,139102516093015),(30,423386197420032007),(40,73751559406503730701779092),(43,14295498897),(44,3800421132488084480022),(46,1139521218791415944),(47,4685891865225860669488),(58,8560194570494699405457),(64,112162870763652),(65,563003834994483255),(67,53199193144125696490176644),(70,140750441906345),(71,549707644132965457773498335366),(72,16979255381),(74,57430728615622984956411912),(75,1745041),(78,1121513419298078868),(79,9003074081741430235269),(83,1148541614467727558),(84,69520835587228885514117270),(85,9408965503957450809504),(86,468425493705203782),(87,1121518367771648213),(89,999917328870719671),(90,122060220809399),(91,117111478468741),(102,117110136447123),(106,222852783929026279072388710420),(111,4464607518428148318249),(112,10256777048639016419346),(113,609136020865038153478327918729),(122,27203967239142594794635270),(126,122060220784775),(137,134705074331846),(138,436899746289295377),(139,609136020754357694537387278535),(140,9335016377178527694912),(141,4021714505176212094980),(143,4021858624766025973828),(144,103366375415977),(147,51130982113313),(148,141304358510688),(149,51131653275669),(150,1044962119425335471),(152,35737685008401),(156,8191075029339883053191),(159,591804860204249767501827850386),(164,436884902009708561),(165,391858251249393671),(169,8486403099393105141824),(171,74356280566225577106915463),(180,12819292332),(190,1148555358832549990),(193,9445881489759290073248),(197,9798975495),(200,727940178971566247381821734952),(201,2361467000100808409132),(202,92367097765991),(209,117111948648617),(210,9003002019749346033870),(211,1040435979809603719),(212,105014636109975),(214,1035927981732978822),(216,19647332235249081842548777),(217,48362493268556455063363593),(218,1148555359436914863),(223,9113736524087724253348),(232,414377898989232148),(234,92918531563652),(235,4648867771589467684908),(237,102816216842384),(241,87970863431812),(242,572024227247915055),(245,100061262913589),(248,68725181661252),(251,13490077833),(253,76171329511625752231428244),(254,17531453724441157293981700),(256,1040449725516660871),(257,77380661420837475651690679),(265,30239925592079),(267,30240126828564),(271,12819341489),(272,37782363308677425270931460),(274,1153027619224346784),(276,1144045711421718729),(277,67103315809224227145515142),(278,77380661434359821083853020),(279,631424986976103888759909777558),(280,8781505959783715422247),(283,9371981927318366920809),(284,35737148137504),(285,10738630788),(288,110513066606740),(290,33249297426088228964261943),(291,106115355779217),(294,869291495843684413),(296,562979093835259945),(301,117108727005318),(304,15100993684),(311,1315075283132653589),(313,1013430876330262673),(316,103366241058964),(321,53332421566496),(324,468430991934496847),(325,1153060607928901792),(331,74357129229051205103542439),(332,1035945576267300947),(333,104465886920854),(337,1107989974220185750),(338,9445746396616359248032),(339,7674750867053080625284),(341,2109610787862593415526467190202438),(342,490925348289396781),(343,792729753027379335),(344,38388006895679902000422967),(345,1787976884513071108),(346,4686036000755103023164),(347,74357535124984168784773257),(348,8486470664937690030214),(349,119859586490514),(350,98411995471925),(361,19647258416739891621822470),(370,139100905971886),(372,9408979014756534509774),(373,16979533911),(375,16980295765),(377,11342594185),(380,14905541204448148529184),(386,557130448407167381872397394055),(387,9150404781666843664404),(388,16980295892),(389,8781690632659889864870),(390,12953575596),(391,140200686117036),(395,12953239688),(396,1148557009174143191),(398,2069021206831636285093404989341700),(399,140200551833772),(400,17114325164),(406,905329640121639048),(408,119860794851527),(409,92919471177863),(414,139103322169537),(420,9408978994412616229012),(422,100059585093652),(423,140754468937943),(435,1098995421161267333),(439,9335070434673412186245),(441,631424986976031819071848169606),(443,761196307889143942),(446,118208238616708),(448,138003139313814),(450,468430989786751023),(452,9408884439714182586569),(458,1121518367436087431),(459,126457259958377),(460,8560329705974398378119),(461,8560329705973458854023),(466,97926828689898649003040838),(467,9408884439714182652111),(472,3837359656632179826705),(473,1148557008301646014),(474,968380035039117462),(475,954868682508107837),(476,76171329691788980122075332),(483,136352864993385),(484,224306412503116),(486,117111747141780),(491,623995532835135325159973953700),(495,68725987065873),(497,131406270963909),(503,76473782561670215822319804),(505,15053106167432971141196),(506,117110941851817),(507,869299743725363374),(513,38387896246746154290192452),(514,29140078370836),(516,38387453479846891496267846),(517,1098999269787607236),(524,131406069620886),(525,609121813219348758730610483232),(531,122060220711091),(532,1139528367697477686),(533,9799082121),(534,7896071221203576725568),(535,1135028616763678921),(537,9371900821291441750069),(539,123709689569425),(540,572013783632502857),(555,3837251556495415623687),(560,222854899770652609344622968838),(564,120960574849172),(566,1135030266232520913),(567,1139533859148005463),(568,34088551882774),(575,15503646901),(578,122060220711062),(581,1013428127551529110),(583,7121258456904314945672),(585,9335151500565008507053),(586,52232909922324),(587,140202699579596),(589,16711868585),(590,572007736318550042),(592,9445881505704490705103),(594,8560172045896539406396),(595,1135012664918409269),(596,70126220505421030774784055),(597,140754602934455),(598,9445872500154369171649),(600,25995041347460474903633926),(602,77077212323189069018562710),(606,215419098289421144135301373973),(610,50583239294995),(613,941361730507317316),(618,50583239565331),(627,1824027674583752780),(633,1148557008704381135),(634,4649007398023202455628),(637,139103053717710),(642,15101190279),(646,53332622778385),(651,9445746392767196111008),(657,68725181521940),(664,1008928926910283980),(668,1148557006153785504),(670,139104932864213),(671,4095650118955552137298),(672,9003060563795521085588),(673,968378385771675814),(674,9408947486809692741782),(676,129757942939812),(679,9445746397715266904224),(681,68725181480980),(682,136905573253216),(683,4095641109555126394930),(684,65894131933376791251583111),(686,74357129229002821289697363),(687,468430992672546863),(690,1076488417469587590),(691,15100706948),(693,70126220951342273326080198),(695,1071984270166769830),(697,15101255878),(698,117111142457365),(704,9408979025751449460929),(711,1076464776828543126),(718,563009331411722260),(723,1121531563521876161),(724,563009333156831302),(728,38387232159454252388393015),(729,720658413684662407),(730,436895898602676297),(731,77380661434359820144066734),(732,572010485164662857),(739,9076811514592211124359),(742,1148557008704118973),(745,1148541614937571521),(749,9445872504003129614537),(756,67625804152854),(757,9187577544127913689236),(767,1008921229322190983),(777,9076622340864987152534),(780,1130507972356915350),(781,17181909224),(782,113260906021007),(787,15089860038491833032708),(788,117110606307506),(789,46733808115765),(790,70126184003803232857030790),(793,572010483352567863),(802,1143983580423823413),(803,77380661420849020725223623),(809,68725651185700),(810,9298122900030184144946),(811,1148536116574019782),(813,124807321936022),(817,4686036000755103023157),(818,609136323133165828765366542398),(821,12953223303),(822,5192928283521803565768476363849872),(824,1153061708313116862),(825,140204444147890),(827,1040432131183337622),(830,2213848004916915896326),(842,2804229396311381688324),(843,17113202740),(844,216055242866692),(845,562985691240636452),(846,90713400713236),(847,414377898519330836),(848,213858904293420),(849,222652312633348),(850,1148524020133937302),(851,224851335888900),(852,77077839584549018143350918),(853,38083524775852071021019158),(854,119989724897865631441428550),(855,4686035998007666155573),(856,3318029),(857,117111143178387),(858,59927746158624),(860,1044962120432017574),(861,139104663568468),(862,3350807),(863,1139538264241766564),(864,9076694401208206639236),(865,68725986893841),(866,12953510054),(867,1747420847360221188),(868,490934144717930540),(869,3252517),(870,97926828689894800309157892),(871,563003285574426677),(872,3350821),(873,138552828133429),(875,68723839148049),(876,139104932864215),(877,1108009218089869462),(878,122609976647877),(879,572025876515315744),(880,217707194990636),(881,68010010381126070652944516),(882,222105241501740),(883,224854020571180),(884,2361444477154332344336),(885,135802303979668),(886,255033179546521786635035754500),(887,216060075294796),(888,136904298897532),(889,74960116002972966844801046),(890,77077581330118790929023142),(891,10067542161),(892,563003285440143392),(893,1108003719927611539),(894,1121499673590669445),(895,4685936901221664596009),(896,3252549),(897,3318085),(899,1008928926104912016),(901,46733271162933),(902,70124929224335269256724533),(903,69517920537732896744988713),(904,9408979022453518598337),(905,222657145061452),(906,9445881522748867059900),(907,217709342736460),(908,563000534983155748),(909,1819489987679658030),(910,968391031363133587),(911,3542180230654153293840),(912,123709353992340),(913,1153061707440439407),(914,8560284658432313163912),(915,127008492937348),(916,1153060604975915181),(917,127006747828393),(918,8486074266796889120809),(919,563009333223759925),(920,83018967064646),(921,139101174472756),(922,1040449725718257799),(927,8486470663287281696936),(928,16624611785777595736539140),(929,4095636594410358423596),(930,7859195771097120219196),(931,77380661308245834894655648),(932,3837386691972967055367),(933,3320765255824928448533),(934,140202833862860),(935,14429986952),(936,12148088979),(937,1148518522240204950),(938,118209782268051),(950,1098995421160743045),(951,120960574365829),(952,140750441906359),(953,1040453574143393942),(955,9335151507164628623561),(956,1013431426824708302),(959,77380661402825826122817742),(960,127005875339414),(961,4685909879623900274705),(962,12282232968),(963,860288146155643045),(964,309512818435974972918651650080),(966,860244157368016937),(1024,463922444504809545),(1025,69827377741886),(1026,51682885672982),(1027,68725181653069),(1028,69825297276990),(1029,3837386676579804168214),(1030,463922444504735766),(1031,1121500773102297223),(1032,1013430876330598560),(1034,12282404997),(1040,1148539965200285846),(1041,17114521810),(1042,391843407506776071),(1043,1237124),(1044,9002979499001624297605),(1045,14942245545809868374022),(1046,74355690090206353730830356),(1048,15100723336),(1050,120960574963893),(1051,51682885673030),(1053,1148557007965921461),(1055,140202833838273),(1057,82472499675200),(1058,999917328266281095),(1059,140200014823574),(1060,140200014921878),(1061,4464575966839121977352),(1062,9408965508355497320620),(1063,9003074081740625051817),(1064,74357498236005668642955430),(1065,127008023134409),(1066,571992889958408224),(1067,135255031472338),(1068,69822218338743175975985174),(1072,123709488177287),(1074,105007051849766),(1075,15503990999),(1076,387322213545590788),(1077,106115355779241),(1082,9999908916),(1083,3320765255823988736044),(1085,140754200461495),(1086,968384434159108228),(1087,8389304373),(1088,3837314620635906121735),(1089,140754602696880),(1090,140752589545673),(1092,1148522370866495638),(1096,8191286718314249896081),(1097,1044947826982305928),(1100,8560302672830822645896),(1102,141304358772860),(1103,118209782030471),(1106,1148518522441482390),(1108,140204444647617),(1110,968374537145335958),(1111,100615448477828),(1112,12282159236),(1113,68727664771125),(1114,68727664812085),(1115,117112082866324),(1116,110510986133649),(1117,121504424476732),(1118,69827377725500),(1120,571992890495352870),(1121,16712122600),(1122,222105711386670),(1123,32989040255012),(1124,222105442885678),(1125,563000534983155732),(1127,572010484829143110),(1130,139103322218702),(1131,887266306565939270),(1132,32989308690452),(1134,34088551882790),(1135,9445881522749001547998),(1136,292763115857379348),(1137,119861063303365),(1138,3320792278522472734724),(1139,9298258019017209512132),(1142,1764713253186938012756388855562244),(1144,572010484829167686),(1145,108308070047826),(1146,117112150016197),(1147,1139538264241840292),(1148,1098984424098644141),(1149,81919790981188),(1150,9076897063191639670932),(1151,75566866777478066511241399),(1152,118210453495989),(1153,53332153114644),(1154,3320765255824928448516),(1156,69827377856604),(1157,571992890495377446),(1159,50583239802933),(1160,53332018872373),(1161,69822679752751),(1162,51682885427219),(1163,140204578291884),(1164,30240126844950),(1165,73753035303646265017598037),(1167,563017029335531597),(1168,490941842641748012),(1169,9076653868811292082326),(1170,571987392802971689),(1171,1098981675453816996),(1172,131406270963916),(1174,38385793119739175990624262),(1175,32989040254996),(1176,562985691240636436),(1178,106115557138606),(1179,68725651431484),(1180,563000536661000252),(1181,9003056067342383816868),(1183,1098977826827509908),(1184,9799082116),(1186,69825297104947),(1188,53332018872340),(1189,53332622876704),(1190,1040437629076996246),(1191,274748717414916102),(1192,47834460635158),(1194,139102919499972),(1195,1098995421160382485),(1196,1044959372659425413),(1197,1148555359906676919),(1198,69827377766453),(1199,98410317651988),(1201,68723168157716),(1202,117107988676740),(1203,120960574455941),(1204,120960574963913),(1207,1121523864859746468),(1208,864791188107345973),(1210,999887088206897294),(1216,136905708339381),(1217,99517748904069),(1218,138551351550127),(1220,1013430876867526816),(1221,8302025743298712887456),(1222,1098996520874180756),(1223,91812912341014),(1225,68727664713781),(1226,68725315903508),(1228,17181909193),(1230,140750441848977),(1231,14295408774),(1232,68725181661204),(1233,14499577740583022215241),(1234,1819489987276906528),(1235,53331481927712),(1237,1108009218089869510),(1238,118210789040275),(1240,9372062950879570657340),(1241,77681785814336549386158140),(1247,38387490413869084560539692),(1248,3837386689776091471910),(1251,4058752127206894788649),(1252,1098977826827403397),(1256,69827377872990),(1257,1153045214095081632),(1260,10738647173),(1261,1098999269653364869),(1263,2040039),(1265,563003284902903825),(1267,68723436593188),(1268,1040435979809603759),(1271,4990022472863264745527480802885670),(1272,1148524020133937318),(1273,103366240837765),(1274,1035937873579024425),(1276,9076843046387410083975),(1277,117112082825397),(1278,124807187701924),(1279,124806717800596),(1280,118211795779765),(1281,9445872500153832145056),(1282,1148541614467629206),(1284,463918595878494230),(1286,1107986125795221654),(1289,8560329696077853819015),(1290,1148541614467727510),(1291,79169199677481),(1295,9445602261084432236694),(1297,1148524020133961878),(1298,1121530462734917815),(1299,1153027619291496608),(1300,1153045212618424492),(1302,1139534415078768788),(1303,139101174472878),(1304,68725181661237),(1305,14647106647829904506884),(1307,135803981529221),(1310,69827377872958),(1311,1135007166018068534),(1312,1135017062092513341),(1313,109959283810345),(1314,17114259637),(1315,1130537662727880868),(1317,136904768676053),(1320,990909028157669508),(1324,31131979875570177766735876),(1326,69825498669118),(1329,47832917008403),(1330,53332421550148),(1331,69825498669088),(1332,572010485097603104),(1335,106115690905654),(1338,140204712845505),(1339,3837386691973973729321),(1340,7674777890300112208007),(1342,14967038156),(1345,121501739794452),(1347,118211393142934),(1348,68725651243067),(1349,8389361723),(1350,9408965508355497582782),(1351,118207634620548),(1352,14429642884),(1353,69827176046639),(1354,9408979022453853921468),(1355,3320778767723590647824),(1358,3837386676580274069545),(1359,30239858483222),(1360,247725470584791078),(1361,68725651152941),(1363,468430992672219143),(1365,3837386691975651647561),(1369,141304359002176),(1370,141295700901952),(1371,130857387614409),(1373,572025876515348512),(1374,9002898420463094104198),(1378,1108007568553697430),(1380,68725584339004),(1383,117111478722707),(1384,50583642480708),(1385,118211191816324),(1386,67103315764160739926622246),(1387,122060219670551),(1388,138553499295951),(1389,887284450118410310),(1390,68725987065888),(1391,68727664812097),(1394,140202162446514),(1397,1130537659036631188),(1398,9076798001593969074199),(1399,9297978721614351212598),(1400,981902929958609095),(1401,1040453574143320214),(1402,1044949476249747589),(1405,4021732521227411881988),(1406,269898736994379865885369737277),(1407,463906499438460975),(1410,140202431144134),(1414,53332622876737),(1416,9445746397715132653728),(1418,110513066606725),(1421,1139534415078654100),(1425,119859452272786),(1429,17114800353),(1430,1107986125593673863),(1434,99516540919941),(1435,139104933036225),(1436,16711868617),(1437,609136020496080754009288392838),(1438,74357424376957481753141382),(1439,9187514494832574906515),(1440,13490192519),(1441,1187975),(1442,10134536324),(1443,118208238592135),(1444,10738630791),(1448,135805256892580),(1450,453117490250211826354417614911),(1451,453124442385452955703035224137),(1455,463922444504834121),(1456,720658413684662405),(1457,1108003720128938134),(1458,120960574890132),(1462,563003285842878496),(1464,9224480056519031406770),(1467,1099002567047020649),(1468,463901001544704022),(1469,69827377668161),(1473,69827377725505),(1476,120960574963860),(1479,17114521813),(1480,35737685082132),(1482,46733606707253),(1483,114362699792517),(1484,48362567474397204208730180),(1485,99517144924307),(1486,12953239700),(1489,7859218289095257071676),(1491,110512261218452),(1492,1153061708313141438),(1498,1108003719927685270),(1502,92918800089233),(1504,1098995421161300116),(1506,572025878461554743),(1509,1108007568553951367),(1512,4686035998007800373303),(1513,7859195749650737307698),(1514,35737819324436),(1515,1139528917520589001),(1516,106115489988780),(1517,8560257636834548449415),(1518,1098998719897100436),(1521,81917978796085),(1523,81919455436868),(1524,120960574890165),(1525,77379812613877415105822880),(1528,17114833145),(1529,14295834771),(1532,571992890830938160),(1534,1153060607123661005),(1535,936859236700815493),(1536,1153045214564843713),(1537,68725181440053),(1538,571992890495377430),(1539,138554371571901),(1541,999887088542466111),(1542,17114800360),(1543,16712007895),(1544,127008023060627),(1545,81917643251765),(1546,53330676531260),(1547,7933032307332180639879),(1549,120960709206197),(1550,120960709206217),(1551,135254628819094),(1552,9076622340864584368191),(1553,1108007568822427798),(1554,1107986124788383891),(1555,35738289086496),(1556,110511657238663),(1557,110513200824455),(1559,7932955736241568268438),(1561,1148524020133838998),(1565,117110136520868),(1568,122060220833975),(1569,16711753911),(1570,100617461989524),(1571,110512261300374),(1573,12147925126),(1574,2089249138005804045390101610545156),(1575,139654017433777),(1579,38386715538020300621275180),(1582,123709689569481),(1584,77380587633871626241040558),(1585,12752183462),(1586,67103426629303556386209934),(1587,563017029805056045),(1589,122060220711095),(1591,563000534513369133),(1592,391858251249369095),(1596,121504558719036),(1597,1148541614467629239),(1598,968374535937245319),(1599,1139534415213011125),(1600,1098994319703179412),(1602,1139538264241643693),(1603,118211795820692),(1604,4021858626415561875526),(1605,140754200223925),(1608,563003285574426644),(1611,106115422920873),(1613,4649079455616703496238),(1616,1153045214430617760),(1618,92919471177861),(1619,1139534415213011092),(1622,9408979023553500029150),(1624,4058752127208774099017),(1625,54432000286740),(1628,116560313360519),(1629,4649011904371877331020),(1634,118209648001171),(1635,123708011348104),(1636,69827377766460),(1638,77077544414117043620905126),(1639,109957673000977),(1642,122060220457095),(1643,122060220211335),(1644,127008694263955),(1645,1040455223679312073),(1651,140204712927415),(1654,126452360929359),(1657,9298059812248247607377),(1658,2656412220204165152772),(1661,572017632325853246),(1664,68725987065921),(1666,122060220588179),(1667,14161494171),(1668,999917325514866823),(1669,118211661512887),(1671,18135842874295424141901830),(1672,1062977068563013765),(1674,1783478785128718412),(1676,68725181481013),(1681,10738630679),(1682,10737606677),(1685,130857387352233),(1686,963883583378350217),(1687,3136266277794537988117),(1688,1108003718115508390),(1689,463904850171043881),(1691,3837386668332997222408),(1693,53332018855968),(1694,53332018855953),(1696,463901001746030614),(1698,1013427027099844741),(1699,1013427027637182597),(1700,139104932602025),(1704,12148015251),(1705,117108727005331),(1706,118211795378312),(1707,118209782218888),(1708,572008833883758630),(1709,1139534415213011140),(1710,15100993672),(1713,118210252169382),(1714,1842007985816510510),(1715,4685936917166730846270),(1716,38387232159441056772317225),(1717,123709488275639),(1720,161082346160172),(1721,68726725238869),(1722,14899929286),(1723,135802303979684),(1724,1004372540053184550),(1725,4990042279903893563866238705385620),(1727,1035941177416278183),(1729,69827377856572),(1730,4058752127208505663561),(1731,117107921231941),(1732,1035941177416278159),(1735,572024229798355023),(1737,2109625644049131898388847865774084),(1738,69826370871355),(1742,68726724976693),(1743,436895898468458528),(1744,105007723020320),(1745,887266307572621385),(1746,1819524072808636460),(1753,554003234286264358),(1754,110512261300245),(1756,2140029502325107499012),(1757,468430991934283783),(1759,25994192765705135744663556),(1761,563017030140862524),(1762,68725986828350),(1763,53332018733109),(1766,35738289045525),(1773,572025878461669447),(1777,292763115857453076),(1782,68726724984891),(1788,4021858607171692167176),(1792,88255421988844984502124548),(1797,69825297080375),(1798,382836208453361669),(1802,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613628 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15123c5c5f716e1 0xe7424445458c0e 0x1e4e36d84368f23 0x1a8c4848357023d) (w 0x16944df86e5015a 0xcd40f3863e823f 0x155c04141e785aa 0x13bc08f847504ba)) (q (w 0xdec4018a6300b2 0x112408f40599b76 0xc0432e89151002 0x1661bd8dbb00b2) (w 0x2424041c3d91911 0x8644e8411f815a 0xcd223ac80306af 0x1fb219ac2fd05ae))) (q (q (w 0x17b443d4195832a 0xd3e342834e89df 0x122abc6011301 0x17c43bb400589f2) (w 0xcce0a7833289f3 0x80a04fc5f9013d 0x3fc1da42038c6a 0x171e22985c6876b)) (q (w 0x17aa32ec4550df5 0x143c25045eb8bda 0xfbe2f983ee8943 0x1e121fbc31107ed) (w 0x145425a46fb829e 0x15ae1c9856a896b 0xc123bbc0ef18f9 0x2ed46bd40fb81f6)))) (q (q (q (w 0x1f142bc87f0860b 0x1e5c2bc879e8f93 0x204e43f87f68fbb 0x42a40bc0910f1e) (w 0xe4400780c90e62 0xe46001819506ea 0x35440078be71691 0x17e41c883b906a6)) (q (w 0x15dc04881950a76 0x1dc19643918006 0x205c58a8391065b 0xd4c0f8439182ba) (w 0x2444a883750772 0x7c600185770886 0x133422e811b0c85 0x36c06e82d70186))) (q (q (w 0x1fdc1d0844303e2 0x17e41c887b30122 0x1e3c23f87a10a76 0x110c4d08003032a) (w 0x1cba061c0910fee 0xb441a9845b0e1a 0x1fdc51880c281bb 0x2652061c0910886)) (q (w 0x30c04887f71b6a 0x1d2c22f40c382a2 0x2bf456841f188ba 0xf1425b8ac91ae6) (w 0x14fc4e843918886 0x1e3c479872a8773 0xe5c30883c710fe 0x24422187f7099a))))) (q (q (q (q (w 0x231a1e2c0030186 0xf1e16d8d8303da 0x116e31184910c81 0x1eb2248c4251b3d) (w 0x12de3da87ab078a 0x329229fcaa1036d 0xffc3a1470d819e 0x274429089bf0432)) (q (w 0x160c428472b9006 0x9e2398c60b0a76 0x13fc5e5474b819e 0x153c4e948178c0e) (w 0x114371454f8a02 0x15cc0a889d9021e 0xec3e646e381da 0x10046ed48198122))) (q (q (w 0x48c09288bc9037 0xffc1fe89d0903b 0x5cc1278074903f 0x158a03ac577032a) (w 0x2ba0cac2110432 0x128429945638a02 0x45e08b81128a67 0x153e2a7833113a5)) (q (w 0x15ec405c1891015 0x113c2688968905f 0x20e61ea89049067 0x1e3a01bcaff006d) (w 0x53c3db447f88fe 0x1db42f289c8907b 0x231c4a782169083 0x113c268883490a3)))) (q (q (q (w 0x217617a8c1490b7 0x34c3b6801f1901 0x2d546b3476d8bf6 0x1b0242fc37b09d6) (w 0x1b0613180cf0192 0x3202431c5cb15d5 0x111c07a486d8b9e 0x3d6231845f088a)) (q (w 0x21be087850119ad 0x22b2438c0f11851 0x13043e9487384c6 0x21c4662800e90f3) (w 0x115450a487b962a 0x1af4070488781ce 0x111422383c918ae 0x47445e46bd8b8a))) (q (q (w 0x13ac259849d0a4a 0x11d62758474823b 0x242224ec1850ac1 0xdb4234488b895e) (w 0x45e2e7811686db 0x149a446c5891819 0x16546b944238846 0x31aa447c73b0792)) (q (w 0x148244ac39309fa 0x1a0410148978982 0x77c48b88fe8407 0x3ee0ad80fa9137) (w 0x15a624685690ce9 0xf22450c62f0d25 0x1e2429448a38512 0x18f23c4c4c705ae)))))) (q (q (q (q (q (w 0x18f6261852107b2 0x223a155c51b0555 0x2bb42b0451b8dce 0x171422085c10526) (w 0x22ae17d86a0914f 0x1cc23c4c1470f11 0x2b5c14a48ad82fe 0xbf40c4857b1ad2)) (q (w 0x1e2e302878a917f 0x36223bfc3cf0efd 0xffc62b48cd882e 0x24bc404865f05b2) (w 0x118c2de844507aa 0x130429080c51222 0x10ec207800c87ab 0x184050809b07d2))) (q (q (w 0x60429f400d810a 0xfa649a878e8137 0x19ba1ffcc970f1d 0x23f221dc6050c6a) (w 0xdb229fc5cf0bae 0x3c4100436d89ae 0x17ec08288408c6b 0x1d0612f8740820b)) (q (w 0x1f0a420c2631875 0x25743fb488d911a 0x266434486850fca 0x223644687f90f86) (w 0x1f0a468cb411689 0x234408548d39682 0x234c00780c911b7 0x1f0c446878f162a)))) (q (q (q (w 0x2c441e8488d829e 0x14243bf48d38e9a 0x634489821a8eff 0x23a618182130b4a) (w 0x321a475c2c91511 0xf7457d48ef933e 0x31c22e8c6f0c86 0x12fc6e188cb0b7a)) (q (w 0x2e45d143dd84ae 0x1f3c463827102be 0x1fdc12b87c307ba 0xa9a1eec7f705ba) (w 0x214a153cc11071a 0x1bb2429c9110882 0x95c23882930422 0x138c1ea87f88423))) (q (q (w 0x110424484850c0e 0x363c43b46ed9222 0x29d43fc48f391d2 0x111442987ed11e6) (w 0x7a416389110b7a 0xf4c0628217125e 0x23ce17587db04ae 0x1dfe3038ab30efd)) (q (w 0x1d242e485d516ed 0x232427186a31846 0x1dfc3fc88e907aa 0x84406c86ed15e2) (w 0x214c1a9801b0fda 0x111c0af81e9058e 0x85c49784630b82 0x95c06284c11222))))) (q (q (q (q (w 0xcac47982eb0fb6 0x267c414800e8423 0xf42223c0f101ce 0xd944aa83bb081e) (w 0x267c032838f090a 0x17cc5eb8447190e 0x1f6c10887cf081f 0x22343fa83dd05d6)) (q (w 0x23bc3e742118f86 0xcf41c787f71806 0x22ec40843dd8fca 0x304c234444782ba) (w 0x111c1e884d706be 0x1fe431082dd1066 0xbac3fb80c30f9e 0x234c26885d2888f))) (q (q (w 0x111c09485170e9a 0xf743ed80c30f9e 0x1f6a1eec7e502ba 0x1f3c223c0c30ae6) (w 0xf7422345d39066 0x145c46944478fca 0x22ca094c7e50252 0x1fdc0ae8811095e)) (q (w 0x221434387f70c42 0x11a4032899e8a2f 0x10d426b835f0776 0x4a43fc851707a2) (w 0xf742e984470f9e 0x1fd410887e502ba 0x3a094c7c3111a 0x1f3c43a8acf1692)))) (q (q (q (w 0x2c5443d87db0186 0x1f0c094878f02ba 0x2a5a061c88d0fea 0x20dc40383fb028a) (w 0x12fc1c885210a4a 0xc72108c2eb0fee 0x370c03a85bf0aa2 0x51405e81230eca)) (q (w 0xc094878f0f86 0x110c22e8c910032 0x1f9417587f7097e 0x349444687f50186) (w 0xbac3fb814f1922 0x1fd406187e50fb6 0x1be40f84075911a 0xe4410884e900ea))) (q (q (w 0x1fdc06187e5097e 0x110c44687f505d6 0x53c12040758fb6 0x1e3c3e1807510ea) (w 0x53c43d40758252 0x4a43c787c30187 0x2af44c6407580ea 0x21fc3e741238bf6)) (q (w 0x7c6135800e8253 0x9ac60884550e7d 0x21c462389d9001e 0xfdc1a5421181e6) (w 0xbac3458a1f126a 0x288c3fa887b0fb6 0x96e615825a8483 0xbac3c787f70252))))))) (q (q (q (q (q (q (w 0x84407587db0482 0x22343d087f5029e 0xeea120c0750f86 0x22ba18ec04f0086) (w 0xf143e7825b1a8e 0x57461582110fb6 0x1f0c03a87a10482 0x360a03ac88d0fea)) (q (w 0x10414d421185ba 0xf143e6425b8086 0x24043c7435f8fb2 0x7b60f6827487bb) (w 0x1caa13ac2db1b06 0xb7c165811d0c7a 0x4762638621117a 0x936401824d1179))) (q (q (w 0x1f62165c01d001d 0x11bc3eb43f79032 0x10d6026813c87f7 0xbe642a871b05f1) (w 0x222206ec0dd1271 0x111e458800f04d6 0x14b2234c2d50dcd 0x11be28080ff0f26)) (q (w 0x1d9228bc5ed1449 0x19143f0452d812e 0xb7426386428ba7 0x1bb62f6840a8c8b) (w 0xef42b783e3077d 0xb4406e88ca87c7 0xe425840dd897e 0x12c612b8291051e)))) (q (q (q (w 0x1f3c3f285ed0b4d 0xa443a082948adf 0x185e2f786168b4f 0xb440d8c2570361) (w 0x1c6e5a3800e8df3 0x4da091c1230f1d 0x3314591800f007e 0x53c07689d90e9e)) (q (w 0x1cfe0768a868e57 0x284a3a0c2fd0df1 0x2cd40f1477f93f2 0x1d720f1c14d1686) (w 0x297443b47838f06 0x201e62e8af48f27 0x106020804b07c5 0xf8e3d580910f59))) (q (q (w 0x315a408cccf0ec9 0xab431f481986aa 0x191c08b42ad85b6 0x13fc08bc5cb0226) (w 0x22f409282708c8f 0x20a616b82570dbe 0x3de22a80f7090d 0xb241bc2f71155)) (q (w 0x7dc4c0862d0012 0x16244ef809d0bae 0x1fda016cbf306ca 0x26aa04ec091132a) (w 0x7e4688462d8c02 0x2be36e80ae90a7 0x143c32b841511bd 0xdc44c646578c0e))))) (q (q (q (q (w 0x2ec6388d0e90e3 0x31bc320892f0b7a 0x21d6263825705ba 0x2242442c0ed1739) (w 0xe1c39f45158a2a 0x22ce05c89629157 0x1e3a1c3c387182d 0x13a421148bb9916)) (q (w 0x234e16888ca9193 0x1e3a46fc14d16c1 0x238406a426784ce 0x35619b833b041a) (w 0x1e3a474c5c50559 0x172c52346fd8dfa 0xdb6068836c91df 0x33ec404855b119d))) (q (q (w 0x5ae0b5878e9013 0x1e3a13dc27b0f1d 0xa8c3c7427f84fe 0x9f613e878e8547) (w 0x1e3a170c2e10f1d 0x34c3c742e785ce 0xa06140878e81a7 0x1e3a13cc2790f1d)) (q (w 0x9b406b45f98bf2 0x326064878e81af 0x1e3a067c0cf0f1d 0x17d43c745ef8bde) (w 0x17ee2fd878e8beb 0x1e3a0b8c1710f1d 0x9943c7426384c6 0x5ce0b9878e84cb)))) (q (q (q (w 0x1e3a0bbc1770f1d 0x9dc3c7417b82f6 0xbb6176878e84ef 0x1e3a41ac8350f1d) (w 0x23f43c748f3924e 0x23fe4c0878e91fb 0x1e3a480c9f30f1d 0x27ec3c74907948a)) (q (w 0x244e500878e921b 0x1e3a394c7290f1d 0x7ec3c74915927e 0xb96172878e83f7) (w 0x1e3a48bca0d0f1d 0x260c3c7491d9392 0x24ae4fe878e924f 0x1e3a499c9ff0f1d))) (q (q (w 0x2e6c3c7493594a2 0x20ee41d878e927b 0x1e3a49fc99d0f1d 0x2c543c7480f901e) (w 0x251e5f4878e9287 0x1e3a4a7cc7f0f1d 0x31143c749519896 0x255660d878e92a7)) (q (w 0x1e3a3a8c7510f1d 0xfd43c7496192de 0x25ae662878e87eb 0x1e3a4b6cb350f1d) (w 0x9b465c40cd819a 0x25ce6bb878e92df 0x1e3a40ac8150f1d 0x1443c748a5914a)))))) (q (q (q (q (q (w 0x486090878e80a3 0x1e3a0c1c1830f1d 0xd243c746eb8dd6 0x6fe0df878e8693) (w 0x1e3a4bbcc850f1d 0x1743c746298c52 0x27e04f878e80bb 0x1e3a247c48f0f1d)) (q (w 0x1acc3c745578aae 0xdbe1b7878e8d67 0x1952012c26d0049 0x216c3c7426d84da) (w 0x1c36386878e8cab 0x1e3a42dc8730f1d 0x21b43c7486390c6 0x1d2e3a5878e90db))) (q (q (w 0x1e3a360c6c10f1d 0x21043c7476d8eda 0x21ce43d878e9083 0x1e3a061c0c30f1d) (w 0x4143c7453f8a7e 0xcb6196878e820b 0x1e3a30bc6170f1d 0x78c3c7472b8e56)) (q (w 0x1e3e47c878e83c7 0xd1c43dc3ff10d5 0x207c40d83ae91f3 0xc54340874692f3) (w 0x280c15247478a06 0x228433842a58d0e 0x179a450c6050cea 0x6922f3c63704ca)))) (q (q (q (w 0x77a4bdc44d0bee 0xb14234497d84ca 0xe345ff82a688d3 0x25fe2898d74854f) (w 0x161c18581a90ce9 0x177424283890b5a 0xe3430584830bc2 0xc2e0ae89428353)) (q (w 0x36921c4c0d112cd 0x51c3898c150472 0x232e16e88ca8907 0x13441e8871d0915) (w 0xb2a245cc1d09ae 0xd9445b83bb19ae 0x1d43d942cb889a 0x2bc427e82ca8e3b))) (q (q (w 0x135c26883d118ba 0x2bc2165c48b183a 0xa2a245c4d309b6 0x2443fb428b829e) (w 0x44c213827e89a7 0x2d4079853e8227 0x136e0ad896c884f 0x259e2e485d904fd)) (q (w 0x278a299c4ff0a65 0x5846fc4981828a 0x261e076848c9307 0x17ae05c815f0bd5) (w 0x3a4c8c3e10b29 0x259c30b466b8cd6 0x1b1e41b86c6932b 0x265400f858900f1))))) (q (q (q (q (w 0x20de30d81111692 0x85610a821911b9 0x190463786251b71 0x218c4b3866c8433) (w 0x192e325859e8cdb 0x36724cac26704f9 0x4424c8c1d31322 0xba099c10d0266)) (q (w 0xbe0bc854d040a 0x1e6a099c1330ce9 0x5e601d83f71016 0x1ed2102c3a100e9) (w 0x1fbc3d1877d0dfe 0xec0bc87748efb 0x54456c87f90efa 0x81405b811101b2))) (q (q (w 0x4cc5b283750aee 0xe2c209899f001e 0xf042c48583082a 0x7dc0d183650776) (w 0x175c2ee844d17e6 0x57c38c87f68267 0x17dc01d859f0a9a 0xb3c3d641798fb6)) (q (w 0xb3c32987b68eeb 0xec2cf854d02be 0x12bc2fb81790eea 0xbc5b283cb0fea) (w 0x267c00785f70bc2 0xeec1e085890716 0x11345f981f706ca 0x2fcc0fb81330df6)))) (q (q (q (w 0x27c32582808267 0x2d94017813302f6 0xf2c1c5899f001e 0xeec2f085e50bee) (w 0x27e1b28bf303ee 0xe7c02680d30219 0xf042c1844d013e 0x2fcc0fb83650776)) (q (w 0x134232810c8267 0xf042c1844d073e 0x27c0fb83650776 0x134309417997e6) (w 0x2e4167834d073e 0x184e2df863e88cb 0x18fe49782710f4a 0xa8431f82dd1079))) (q (q (w 0x17942eb810f0172 0x164c2cd859708ca 0x4cc0bc8b65004a 0xf441cf831d009a) (w 0xf041dd8583013e 0x175c1b285f70346 0x113422785e10bca 0x232a012cbf303ee)) (q (w 0x10bc012409f898e 0x27c3f24133889e 0x2d9405c81798fee 0x113c0128c5d0266) (w 0xef41f383308267 0xd942fb858d109e 0x2fcc0fb844f0bc2 0x13e419841a3804a)))))))) (q (q (q (q (q (q (q (w 0x1f6a18ec5e1077a 0x11343fa83318076 0xd94099831d0b12 0x2fcc227802503ee) (w 0x1f6c01d846c8267 0x251c069802d0fea 0x9462e81a30266 0x2b62012c44f089a)) (q (w 0xb61f2843f0662 0xeec1c584fb02f1 0x31742ac402d805a 0x25a41b2883309ae) (w 0xd9c5f9800f00ca 0x29e2099c5f7004a 0x12401141798862 0x3a409c40498776))) (q (q (w 0x124236849f0946 0xb40bc84fb029a 0x11b2016c0650172 0x12141dd84fb093e) (w 0x194078838f070e 0x4cc45b890d005a 0x17dc1b38bf3001e 0xb61b2802512d2)) (q (w 0x3c099840d0bfd 0xf942fb836717e6 0x1fd2024c02512d2 0x19402483bd0b12) (w 0xd9c5f9800f005a 0x1261b280250bee 0x13ec3fd80b9013d 0xeec2c4838b0fce)))) (q (q (q (w 0x4cc01680490782 0x24345f9800f00ca 0x22dc2fb836706ca 0xf42012c02512d2) (w 0x1340ab402d889e 0x3a6275811c8093 0x297208ec5f71781 0x248435084e706ae)) (q (w 0x16542dc87370e72 0xd4c4c641338c76 0xdd42e48053075a 0x7bc09941398212) (w 0x1e241fe8d008267 0x55e32086230a52 0x31742954179898e 0x7be30188fe8347))) (q (q (w 0x4ca160c2c111b1 0x12fc484863d0552 0x4ce31088031b86 0x19e430384ff0459) (w 0x17c413e42a98be2 0x5ec3a5431d8e66 0x18b42e3839c86af 0x3140e843658c02)) (q (w 0x1b242038d9486cf 0x82c6d943879242 0x2dec269438b9526 0x277c1e78364871f) (w 0xe7e2d28a3c86cb 0x183c22a80f90919 0x237401c847081f3 0x1b4439d85948073))))) (q (q (q (q (w 0x1c642da872f02ce 0x31c1688dc30b7a 0x16fc637416791a6 0xb446e181670777) (w 0x31416781d082cf 0xf9e6d28c1487cb 0x3a206c8fb0501 0x140d1442f972e)) (q (w 0x115a0d1c4ff0cf2 0x1a1c14544318afe 0x10fe34384ac8517 0x10fc227c33d0611) (w 0x194431882a4887f 0x1f3c0ae86870be6 0x10fc19e82ef11aa 0x28b40658086854b))) (q (q (w 0x10f4040802d048e 0x113c29a838917fa 0x235415282e3145e 0xa2c343843f02ba) (w 0x2060b88278805b 0xdc146844b1411 0xa4458853e806f 0xa642080d3106a)) (q (w 0x134a006c14d0019 0x1c7c35640878562 0x13c4204428b8e2e 0xf22146c81f0b46) (w 0x299c4d384e70846 0x1dea152c6e50dce 0x255c32042b19a56 0x486090877a85c7)))) (q (q (q (w 0x1602204c2fd0cc5 0x2bbc3cc443d8a62 0x112e2638878887f 0x113e3ea80910fc1) (w 0x115e2b686a90ae1 0x1e743cc83c50f35 0x29e1c680a688cb 0x11b63ae80910ebd)) (q (w 0x137a238c1730ef5 0x19321e5c3cb079e 0x2242251c62f0cf2 0x1ccc27044ad829a) (w 0x335c5b1849f0dd6 0x2d24086815d008a 0x244c1f580d301e2 0x19fc45d43eb92aa))) (q (q (w 0x73e0e7877a893f 0x9e2270c0cf1109 0x13843ed44f182f6 0x14ae4b5800e89f3) (w 0x14d62bf893d0ef5 0x32413385f904f9 0x1f6c27c852a8a7f 0x247c28d44f9829e)) (q (w 0x176032805c8a37 0x1ccc41d83f11529 0x57443743f18bea 0x1f6c27c80f10fca) (w 0x934049876a89f3 0x18426385250a42 0x254444240938466 0x138400740938126)))))) (q (q (q (q (q (w 0x25ac04984e319ae 0x1f1c361876a8127 0xafc26388bd0a57 0x9f22acc90100ce) (w 0x24a13ec5cf0bca 0x173c4104093829e 0xd1c1a8827b0cd2 0x9542df8641057e)) (q (w 0x6e414780d902be 0x14c105820d153e 0x1b0c374420b8466 0x166e551832b1516) (w 0x82e0a787c30416 0x82c25789550895 0x30c3bd80930c72 0x9fa049c4f90fb6))) (q (q (w 0x57c06482670bf2 0x144c0da822e8417 0xb9c1f4830d0ab2 0x33c480896710c6) (w 0x1d0a0dac0ed029e 0x382c45e881f05be 0x138c295852113a2 0x114263848512fe)) (q (w 0xb7e0da80ed00f2 0xb7c030820b001d 0x57c0c080c3036a 0x24c0de81bb1096) (w 0x1dec02984f90fb6 0x324133827e8127 0x24c2bf871c836b 0x1e82049c77b0656)))) (q (q (q (w 0x24e3ed809307ba 0x24e049874f0fb5 0x225a0decd3d0eb5 0x41c022848d09c6) (w 0x99c0bd800f01e2 0xc7413c86eb0bca 0x1daa105c8110e66 0x14a407a81450b72)) (q (w 0xc440881bd0982 0x2e406780c9001e 0x50469d41bd89f2 0x1fdc40881bd0416) (w 0x6f63ed84f90126 0x82e06482670639 0x82c39983570e35 0x1f6c04987f702b2))) (q (q (w 0xfac3e741bd837a 0x3a0dec7db037a 0x1ccc0de895109e2 0x6f604987f70416) (w 0xb7e06983eb0245 0x30e3ed80c30379 0x20ec31783f10879 0x1fdc39982df0186)) (q (w 0x13e428c87db0126 0xf442988c228127 0x20ec1f881030796 0x181c1fa83490a72) (w 0x39c07883768187 0x1ac49e800e837b 0x6f60de810700c6 0xfa413b8343055d))))) (q (q (q (q (w 0x324007831b11f2 0x6f60c181bd019e 0x50413bc8110a51 0x131c0de8159065a) (w 0x13e428c80c30fee 0x2f62061c7db0126 0x5cc435827b0926 0x12bc39985f507fe)) (q (w 0x2e9a0dec3f50896 0x3a040c081151e 0x1ccc04080cf00ba 0x9c103405d8416) (w 0x2f640b585991256 0x9e43d87330bea 0x9da02ec3f500ba 0x2061a8814102b2))) (q (q (w 0x1a2c45e893f0a55 0x20415f86110a32 0x146434581bd10f6 0xcb402e87f70c22) (w 0x13e43ed80930186 0x23411283e880bb 0x1a2c179848f029e 0x18e43a881730936)) (q (w 0x2063ed84f90a32 0x2043fb83f5004d 0x1743fa4027865a 0x23606489948103) (w 0xafc3998cc90fed 0x30e07989168127 0x5ae2e785e504f5 0x5644b5896d0e35)))) (q (q (q (w 0x2f640ed8d06837b 0x1e3c186872b026e 0xfc15b85e508a6 0x25ac00780f1021e) (w 0x17bc2ab8601029e 0x20427081bd13be 0x1e42013c7db004e 0x43400f806d10da)) (q (w 0x1fd201fc0cf0012 0x1f6c02e8027093e 0x11413e8488804f 0x149202ec0f1021a) (w 0x19aa040c49109ea 0x236a09bc3570a7e 0x20da0dec15d0616 0x76e0ae8689127e))) (q (q (w 0x331c3b68b4900f1 0x2ea44d8420782ba 0xfa41868a290446 0xb9c15f83c5099a) (w 0x1fdc0f182070f9e 0x76c0de81370e66 0x13344d941db804e 0x9c10387cf078a)) (q (w 0x4dc39987f7057e 0x6f60f181bd03b6 0x331c066876d03a9 0x1f3c1e287f4819b) (w 0x6f40138689019a 0x7565f583e8819b 0x5cc0ea81c5144d 0x3340ae82e70222))))))) (q (q (q (q (q (q (w 0x60a066c137037a 0x7c03c4173829e 0x91c5a481110cda 0xb9c18788830682) (w 0x8140b9813705c2 0x1fe407487e480f3 0x4dc39987f7004e 0x4da03cc079019a)) (q (w 0x1c345a240938126 0x4dc03c8345173a 0x8c40dd41738666 0x41c09e80530cce) (w 0x2824271817c8307 0x166c0c180d908f6 0x19043b2861f0112 0x9042bf89370d86))) (q (q (w 0xd1419f8343019a 0x1dec1f48209098e 0x1ccc3fb807902e6 0x5ce0138137057e) (w 0x1ccc03c80cd0d15 0x4de3fa8173026e 0x24c09b867f0ff1 0x1e606687e500f2)) (q (w 0x1f3a049c80f115d 0x2743e740cd878a 0x1e406980b9004e 0x1e60a78b40804f) (w 0xa04ec57b0005 0x1dea09bc7fd046e 0x21fc013406380c6 0x277c0738b3e82e7)))) (q (q (q (w 0x60e1a787f682fb 0x5ce0b984d30fb6 0x277c07682b70e9d 0x6f62268a4b0c02) (w 0x27020e2c0250f89 0x1f943fc818909d6 0x1f6c4ef888d0fda 0x17f437881830ef6)) (q (w 0x1a1430d8577166e 0x35243fb41838fee 0x7540c187a083ab 0x1f3c3fb868509de) (w 0x5cc3e7418382e6 0x24ba0dec1bd03ab 0x943cb41db85c6 0x8263bb82b8840f))) (q (q (w 0x60c04b83df0ec9 0x6f43ed84eb03aa 0x57451b823a837b 0x6f43f281730ade) (w 0x145c1a6417383aa 0x60c0de87e505ba 0x7540b980b9004e 0x60e2c5877a82e7)) (q (w 0x17b445481730ff1 0x96c007417383aa 0x72e0e5877a837b 0x1d0a0eacc11001d) (w 0xdc43a2420b880e 0x1d9c1e2875c8447 0x14406981430ebe 0xc8c15085c90c06))))) (q (q (q (q (w 0x98c030825b0086 0x50461586e301d6 0x1466ae85050656 0x24540af81690129) (w 0x25613185f912a6 0x146028895104c1 0x5a415085c91229 0x896131825b0086)) (q (w 0x19c0a381430ec1 0x1440a080cf020e 0x14d404a423181d6 0x1dec112800f00a6) (w 0x17bc30188fc812b 0x1cc3df80950fce 0x50c3b08107177a 0x1440a080eb0462))) (q (q (w 0x2540648940812b 0x8c402881430ec2 0xec2144051828e 0xe407a40958f36) (w 0xdd454e42258962 0x8ee3078c208463 0xa5a07ec51101f9 0x55413942418bb2)) (q (w 0x6a628781a882ab 0x2cb2123c62f0b01 0xe4426942738c06 0x45e2e4811684fb) (w 0xe2a14bc6070c8d 0x277c450420f841e 0xade3028456855f 0x79216fc6050ad1)))) (q (q (q (w 0x183c23741e58c42 0xa361bf828c85c3 0x162171c16311d9 0x9243bd40598af2) (w 0x92e125877a8493 0x1dea0b6c16d0ef5 0x93c3bd42438486 0xb9e2c2877a849f)) (q (w 0x1dea179c58d0ef5 0x1c43bd430b8b0e 0x1de03b877a80e3 0x1dea035c06b0ef5) (w 0x5c43bd406980d2 0x7060e0877a82e3 0x1dea0cbc1970ef5 0x66c3bd41998332))) (q (q (w 0x6860d0877a8337 0x1dea0cfc19f0ef5 0x5d43bd416f82de 0x1be037877a82eb) (w 0x1dea0e1c1c30ef5 0x7243bd419d833a 0x71e0e3877a8393 0x6aa0e6c1cd0ef5)) (q (w 0x6bc2c841ab835e 0xb6c4c18d82835f 0xc3e0cf8570861b 0x198218ec0770779) (w 0x1eaa191c5a50abe 0xcce3d4832d804a 0x18a219fc19d001d 0x1834187434184c6)))))) (q (q (q (q (q (w 0xd0e2fb854c861f 0xd160358755001d 0x34c21a4c0770395 0x1a4051434d8c1e) (w 0xb7a034c07d0496 0x342c61986a50bbe 0xca42d782ae80fb 0x17744668986855f)) (q (w 0xb7e289822f027a 0x18c0e08c25001d 0x67c4f841c180d6 0xd3e04281aa8653) (w 0x354a1a8c06b1a89 0x6f43c2435781ca 0xbd42f18664837b 0x216406c829b0542))) (q (q (w 0x3a1bbc60d033e 0x7221bfc78500c6 0x5b40e3438b82ea 0xe46031874e82db) (w 0xef60ce81010535 0x11345b18bb50151 0x2bd400740a98c1e 0x14ec11484110efe)) (q (w 0xe343058ab70b06 0xf2e45687e28453 0x2a21eec183181d 0x9cc00740a981e6) (w 0xa72139c5e508a2 0x7ec14ec9850356 0x18241318341165a 0x7ee2fd80d3004e)))) (q (q (q (w 0x2a321efc2cf1a31 0x29dc2d085c310ca 0x30321f4c189138e 0xdc448943eb8306) (w 0xbd415e829e87e3 0x30ca15ec607066e 0x2d8a1fac0ef033a 0x5d44ac43ff9676)) (q (w 0x1eba208c2e70a76 0x3044114443d8e9e 0x11be03b884288af 0x4f2246c89f0e9d) (w 0x22fa247c485119a 0x33c49344939af2 0x104e2098d7e8937 0x9e224fc47112c1))) (q (q (w 0x1502270c0cf02e2 0x17bc069884104e6 0x11c413f41ef83de 0x13c622a887c84e7) (w 0xd121ffc44d07fd 0x17ec47e44f5833e 0x17ec133827289f3 0x7be40a81ee84e7)) (q (w 0x72a24fc183093d 0x7320d6c1cf035a 0x143e14d82a10f0e 0x9a414d819703bd) (w 0x28f228bc753063e 0x1661bd8059048a 0x1b12295c47112a5 0x9ac3524531833e))))) (q (q (q (q (w 0x924035816c8a6b 0x1794135889b001e 0xfd40cf85d10bc6 0x6410b416d8652) (w 0xb2446c401b8036 0x11f4200847a8a73 0x15b418583728803 0x16bc2ef85e3199a)) (q (w 0xfd40cf81d903ba 0xc54302816d0652 0x776072853482db 0x1ac0e181b5001d) (w 0xa1c01b41c380c6 0xa1e6d18cba806f 0xca60cf82e70d71 0xe7a1b9c50f0395))) (q (q (w 0xf0c1c142ff85fe 0x296434a87090ac2 0x118c26286990b82 0xb1c34f81631222) (w 0x15ec06281d105b2 0xe7e01287c88707 0xf0e4d684131a09 0x104e22a8845085d)) (q (w 0x109a217c23f1095 0xb43d544278d82 0x195c250841288f7 0x13fc18c88d5083a) (w 0x24ea0d1c1a30916 0xf442d781df02de 0x10ec33885cb0c6e 0xf42209c53b0cde)))) (q (q (q (w 0x7743a381bd06da 0x80e101831502ba 0xdfa1a7c089069d 0xd5e0ae835706a2) (w 0x1e743ca8dc70f31 0x19a40bf89ee86db 0x178429b865b069a 0xd3607986070bc6)) (q (w 0x17c42cc816f0a8d 0x18c035800e82df 0x7e40ff81ce883b 0xef42b2824083f3) (w 0xc9c4238ae512b6 0x1844349862f0a26 0xe5c1a6816f01e6 0x3cc28b86110d26))) (q (q (w 0x43a0ffc36d0fda 0x371c3e741c18382 0x7fc1fd81190483 0x4663088693072e) (w 0x7fe07280c911f9 0xd36131891d06fd 0x23f445280cf067d 0x9fa19fc60903fe)) (q (w 0x3bc081800f02e2 0x18240ff834d067e 0x4642fa87a104c6 0x8ba077c6110d26) (w 0x4663048513064e 0x4060ce810110b5 0x145c0ec83270b6d 0x181c3d080f302e3))))))))) (q (q (q (q (q (q (q (q (w 0x3ac0b8436d81de 0x3bc1b680950c12 0x1e9421f816682e3 0xdb63ca87970f32) (w 0xdb41bfc5130955 0x1e721b6c17101de 0x3be077836d06fe 0xc25f81670f79)) (q (w 0x1eaa0b3c3970f9e 0x59c3fb436d885a 0x3bc3f2839706da 0x17e419f40ef82e2) (w 0x59e07787a101e6 0x5c63cc80030f35 0xe5c0778167120e 0x59e12087b281df))) (q (q (w 0x59c3e58b950f5d 0x130413b40ef81de 0x181c117814d02cf 0x59a117c51301da) (w 0x1384046800f001a 0xc8419c82ed0466 0x17d4317822f05ea 0x148a046c7f7028e)) (q (w 0x1c40a681070172 0x12fc08a876501da 0xe5c00187db011a 0x1ecc07787cf0f86) (w 0x187c6e1408d8fca 0x3be17a832f0cde 0x59e16884bf02ad 0xcfc0ff81030699)))) (q (q (q (w 0x7fe30485f90a56 0x51c26383b702ad 0xcdc079897082af 0x14cc17a84190282) (w 0x19e417483b30632 0x50417a8c26845f 0x3cc2f2810f1112 0x107427f87a5016a)) (q (w 0x8be1178277910e 0x8bc2328ce70fed 0x8be5ca808d0a32 0x195c2578441121d) (w 0x19e41748117045a 0x12dc3db84ff0c0e 0x21fc0468611045e 0x11c40818112822f))) (q (q (w 0xc6429984150832 0x13fc3fb867905d2 0x2341e287db0207 0x1ac4134113822e) (w 0x8be05c81110216 0x44c16b855302a2 0x24cc2a64113811a 0x190c05c83530b26)) (q (w 0x17e426685531272 0x5aa081c10308e2 0x1384007881708e2 0x12dc08182bf110e) (w 0x45c04686110226 0x2354116408d8f9e 0xbd439182448207 0xc6c07682de8227))))) (q (q (q (q (w 0x2360468607029e 0xe5c08bc0030fb5 0x1e72046c7cf011a 0x2d20b5c7951b8e) (w 0x24444a5844109c6 0xba60a087af05bf 0x3cc17482cf0579 0x23403b8d570282)) (q (w 0x1974007416b82d6 0x5ac5ca87b2857b 0x68e33c81a282d7 0x2e540d1887f04ed) (w 0x262213bc08d02d6 0x68c25342e998ba 0x5ae13b808d02d6 0x1f3a13bc69306fd))) (q (q (w 0x1b242ce416b82d6 0x371c3eb42ed8a72 0x37426943198006 0xc642bb87e50fb6) (w 0xd4c315431982d6 0x204c0028c5d0782 0xc6404682f300ee 0x141f18812800b)) (q (w 0x55c3d5400582d6 0x1600287ce82af 0x25fc411803f09e1 0xfe30388ab01da) (w 0x13fc303842718f5 0xd4c2f1840c82d7 0x164c2fc85490a8e 0x234002803e8633)))) (q (q (q (w 0x129208bc117007f 0xb5c197c93906a6 0x11c417787f7099a 0xfc08b8577000a) (w 0x25dc4be403f8f66 0xb5c495827b0fa6 0x8cc0cc833b057e 0x7fc0e781cb035a)) (q (w 0x1dc17984710bf2 0x1f2c0a38005011a 0xa0a01fc03f0f56 0x12c4184117828e) (w 0xbcc23881cb035a 0xfc046800500ee 0x6b2002c00503fe 0x1d3a01fc1cb009e))) (q (q (w 0x814046404f80ee 0xf143ed4005800a 0x7fe15f8318811b 0xdca0f5c1eb0f65) (w 0xe640cf80f309ea 0x1814102c2e70a76 0xdca141c00503d6 0x1ae415b89f9009a)) (q (w 0x67c302853b05ce 0x140f58283009b 0xc741b481d483d7 0x1cc40d0838d0616) (w 0xa0e6e387e48343 0x2fe05f80c70235 0x7340f9831f0de9 0x67c18580770692)))))) (q (q (q (q (q (w 0x46e14187b2818f 0x201c22a8041001d 0x336c1c680a7140a 0x31c5ca84648083) (w 0xc2c08d80410a32 0x10425b800503d6 0x18440f5830b0236 0xb9c0024041800a)) (q (w 0x10453a87f6814f 0x1c5428484de818f 0x17342f882470e22 0x21fc063411b8cf6) (w 0x7ae26987da818f 0x1f6c481814f045d 0x31e02080c70fca 0x14ec1d3831b0825))) (q (q (w 0x234302868109fe 0x29c0028041018e 0xfb460382788083 0x17e42a3854b0056) (w 0x29e29d82e708e2 0x14ec23885f91235 0x7ce132827a818f 0x114c2f382af03bd)) (q (w 0xe9c47b83d10a12 0x181429d847102de 0x1402082e70bea 0xb9c063416f8fee) (w 0x31a117c4bf018f 0x31e0208005099a 0x1411781eb02de 0x10401387e50082)))) (q (q (q (w 0x17d4279810282df 0x40e27f86050cf2 0x128c11685970e99 0x19e42fa84f311aa) (w 0x5bc02080050c0a 0x10406387f68083 0x358c0b640418f9e 0x2132063c315033e)) (q (w 0x5b60ec83250b1e 0x2443ed8a750f65 0xd3c30e416f8506 0x46425a813d0c32) (w 0xdd41f4411981fe 0x181c24384850bba 0x5be0b78812845f 0x8b42ae80c51505))) (q (q (w 0x32b40d182970b42 0x68e27f86070cf2 0x1e940a883270231 0x1042bd81a309fe) (w 0x8ba08cc87f02de 0x13fc08c8d4101b2 0x1fb4020857b02de 0x68e11381aa8233)) (q (w 0x2360b781190119 0x9dc079831500f9 0xb243128dc280fb 0x59c34980ee8233) (w 0x3be31c86110656 0x2aca08dc11b0f65 0x1fdc3f2837f1b8e 0x2e5408d87f682cf))))) (q (q (q (q (w 0x46e04681670f42 0x10c203ec51300f9 0x3bc0eb8869041a 0x31bc0fe88dd1232) (w 0x1e8412b8e0d0232 0x2bcc3e184d500fa 0x1964308851301da 0x11cc04686050082)) (q (w 0x1f9408d84bf0c72 0x1f4433808c80fb 0x15fc06e871c80fb 0xc26987e50aee) (w 0x10403e87db078a 0x236076822e80fb 0x1a5a015c92b0055 0x138c04640ef80fa))) (q (q (w 0x1f943f6857b161a 0x8d46b841198f66 0x61c21882c31c02 0x2f403d86a3025e) (w 0x125424c83590752 0x333c248808114ca 0x2c341fe82390f86 0x269435884c10a52)) (q (w 0xd8c1e8407b828e 0x6a41538727160a 0x290c03d4081871a 0x14a427184210102) (w 0x4642608147161a 0x1f94239807d0cb2 0x9c02087b301de 0x1f40b5807b80fa)))) (q (q (q (w 0x15ec27f808c8103 0x3b446f408d8fda 0x1c9c06786d70eca 0x23408187f709fe) (w 0x1ec04087a100fa 0x1f401387b30082 0x1004313870480f7 0xf4c482835b09d2)) (q (w 0xd4c48188e70032 0x11fc3d0827d08ba 0x12fc3f685f90a76 0x1f942bb857b0afe) (w 0xc26984430122 0x1f403d87db078a 0x26c42840198082 0x643e7404184ae))) (q (q (w 0x1ee4ec81bc8033 0x68a03eccf50375 0x2ac30c8047808e 0x372040c0eb027a) (w 0x9c3ca408d8aee 0x2ae07982a28137 0x48a05ec25704a1 0x2554069864900ba)) (q (w 0x24bc15f83ee80bb 0x2f0423380b907da 0x6206ec5f309ba 0xe1446240ef971e) (w 0x12246aa887c8207 0x11340798077016e 0x46616b8178816f 0xe7208dc39d0165))))))) (q (q (q (q (q (q (w 0x73a091c8cd086a 0x1be03782f302ea 0x367208cc1470231 0x21c2097c1d31242) (w 0x1ea20b3c0d10bee 0x34c5e0416b8232 0xf420b7c5fb089a 0x371c3ea411d823a)) (q (w 0x13043ea41798f72 0x63c05987a0830f 0xe8c0188561073a 0x118c07a8cb309c6) (w 0x3144a585290b72 0x1f3c3fc87ed0982 0x68e0778453079e 0x6a60cf83131ac5))) (q (q (w 0x17c43d0869d0a95 0xd4c10282e70a76 0x31443f87f708c6 0x68c30587cf0982) (w 0xebc1ba80f88347 0x1fe207cc053083a 0x93c05041ab81de 0x1c40a6808b0f66)) (q (w 0x171421088111722 0x130406289110a52 0x1f0c0d183d10f9e 0x6f618983bc8347) (w 0x1fc0448a2f17b1 0x1ecc12780a30142 0x20445c88071029a 0x14a43fb85c50842)))) (q (q (q (w 0x1304062887f1222 0x41a03fc1a30f9e 0x8143d8408981e6 0x22607c80888143) (w 0x1adc231801b0d31 0x95c01c80e10962 0x65c51740a389aa 0x29bc1278d63068e)) (q (w 0x5143ff87b90ed6 0x3bc3d3887f028e 0x183c05040e18282 0x1d8c256839c8143) (w 0x158405081a90626 0xdd41d78055006a 0x117c07a84410166 0x22405c896f1966))) (q (q (w 0x13b4271814101fe 0x51c28e851f0f42 0x46a01ac07f01c2 0x6f43ad8441095a) (w 0x244407681a90626 0x1e8401a87a9028a 0xd603f814709c6 0x9341a38a2f19e5)) (q (w 0x3c0ef824900d2 0x358c1358269032e 0x1ecc18983b5037a 0x50426085210842) (w 0x3840a380350f42 0x93c1a3403580fe 0x28c3b582bf05ea 0x61c0bc81450e16))))) (q (q (q (q (w 0x1560a080ef08e6 0x1a603f81270069 0x118c22282d91031 0x314488870b044a) (w 0x2861aa86bc8113 0x1f0c27684730111 0x1fc01a805500d2 0x1fc01a805507aa)) (q (w 0x8141cb40358f9e 0x15601a87a10c1e 0x1fdc1a9815f0d7d 0x31443f8463042e) (w 0x15dc1cb853b0982 0xd63e7803500aa 0x1abc3d987710f41 0x15625f88bd057e))) (q (q (w 0xb1c1aa832310ed 0x118c65985bd088a 0x101448885b903a2 0x1fe43f684c1018a) (w 0x1a607780350f86 0x1fe12a823b1289 0x184431c868b00a9 0x16644a640558a32)) (q (w 0x57c29d80ff0a9a 0x1a7c3d985f106a6 0x3146e387f708c6 0x1fe43d080550982) (w 0x37a02ac06901de 0x363c2d183790b76 0x2444050846280d3 0x1fe42dc80c5080a)))) (q (q (q (w 0x15407784730982 0x100a02ac7c3006a 0x58c490870306ba 0x36744c889e70e72) (w 0x12cc261862103a6 0x32c31a800e8113 0xf743fa40a1889a 0x37e17385468147)) (q (w 0x12bc057c0af0dd9 0x3e60b4892281c3 0x13043fa80e10f9d 0x3fe05787ca81c3) (w 0x3fe07f85630f9d 0x133408dc6d90fed 0x38425780ff0fca 0x36407986f281ff))) (q (q (w 0x31465387d0824f 0x262c37141698172 0x183c36d815105d2 0x1214167892f0f46) (w 0x12bc0b48501024e 0x49e07080ff0fce 0x14bc3d181410dbd 0x1f4434685011882)) (q (w 0x196409387fb099a 0x3fc3f3832b095e 0xe24548412781c2 0x1fec26687d10a8a) (w 0x1f9c09387fd0552 0x38625780e101fe 0x3fe3f884bf0f99 0x49e27b84fd12f5)))))) (q (q (q (q (q (w 0xe4c0078c4f0715 0xc3c1cc87550ada 0xb9c307853b033e 0x276c1c8896482d3) (w 0x1f4435d844d08d6 0x3843da87fb0982 0x48a0bcc7e7095e 0x3f436e8ad30f1a)) (q (w 0x12343d187ef029e 0x284007836b004a 0x11ac4ed84670196 0x12bc3e886bb089a) (w 0x13043fd80e10f6a 0x107207ec7e702f2 0x39e088810b01ce 0x3f63f384c701f9))) (q (q (w 0x5e61c8835112c9 0x3440508209060d 0xb2c16e815d0172 0xcf43fd84cd0fa2) (w 0x2e2407e80e10f6a 0x12bc26687d1089a 0x3843da833d0ff6 0x2bc3d540a181fa)) (q (w 0x3843d784af0982 0x1eaa057c0a102e6 0x46c25784cd0ac6 0x38405080af02e6) (w 0x2be60f83d08143 0x2cc2f28047185d 0x214c2cf4047919a 0x2ce179806f0a92)))) (q (q (q (w 0x2ed460f84fb0349 0x1b7423340d1889a 0x113439f848509f6 0x11c09e40e181da) (w 0x32e065841c808f 0x3f60768317110a 0x46e1b087250bb5 0x46a0d1c2cf0c65)) (q (w 0x3194023411b85e6 0x183c07986db02a2 0x11e63588cd1a0a 0x3046df41a58a02) (w 0x6ea0d4c2570176 0x49a0dec185041e 0x2ed2093c4fd0ef2 0x48a0e9c00f01e2))) (q (q (w 0x48e0a68485095a 0x81627780d10d1d 0x1a0c0a8854f0ae5 0x49c620420986ca) (w 0x6964ef81a4841f 0x5cc3d989df0e59 0x5cc1f287b2844b 0x1f3c2f68204844f)) (q (w 0x8943d080f3044e 0x8160b987f90c02 0x1ecc10487410fed 0x1fd43fc80a302e6) (w 0x8240d287a08413 0x28c3fa80a1040a 0x2e3c1b387ce8147 0x1ecc5f887f705a2))))) (q (q (q (q (w 0x1fd405080a302e6 0x1eda050c7f51672 0x1bc0f840a392ba 0x4c188824313d2) (w 0x67c185853b0736 0x17dc06f406f8c1a 0x37e0af85930a76 0x3409e824b0641)) (q (w 0x256a006c14d010a 0x9ac13485df027e 0x67c3048327053e 0x2160758847032e) (w 0x1b820cbc99f0221 0x32c3c241a58566 0x10720f8c15104c2 0x1dc6ae40e581ca))) (q (q (w 0x5d444c80b2840b 0x1d12059c2f306d2 0x304c08540218042 0x8262be8d3682eb) (w 0x1b7a07dc0fb034d 0x204429341438286 0x1f7c4ae87e0834f 0x13ac56e87f6844b)) (q (w 0x8963fc80a1044a 0x13ac3e78097034d 0x1fe405087db0122 0x1fd40b987b3028e) (w 0x1f943d98147044a 0x2fc404bc7f502e6 0x2843ed41a78fea 0xbdc06081a4844b)))) (q (q (q (w 0x237449780bd05f6 0x1ecc1f5818916f2 0x1fb43fb82dd02e6 0x69c112809704ae) (w 0x6963d087f513be 0x9ac33a816d027d 0xc9c07585df04d2 0x1ecc68084e30ce6)) (q (w 0x277c0d281730fee 0x69c3fa80970bfa 0x17ac5ea40978fca 0x1e843e782cf118e) (w 0x134c04b83a10e3a 0x1fd209fc7f5044a 0x4fe04b813f1886 0x1b4a0b6c8bd0ff1))) (q (q (w 0x18e404b80a1004a 0xb43d94097827e 0x5ce0b987b2827f 0x257c15041a58fea) (w 0x3ac05c899f0086 0x180c16782611aba 0x134c29e87ce8087 0x14b20d3c7f50fee)) (q (w 0x1b4c2f685550286 0x69c31c87f50a32 0x25c0d280a10fb6 0x1e8402181288287) (w 0x6943ed81a70286 0x10e04b87f50142 0x1f0a04bc3df0f31 0x68c3cf40a1804a)))))))) (q (q (q (q (q (q (q (w 0x10c02a87d48253 0x10c02a87ce8287 0x69e1fb87f0834b 0x89629c857511d5) (w 0x1f4a113c02d0f59 0x89c3ef422d88f6 0x1c5c51983ac844f 0xc6c5d4422f91ca)) (q (w 0x184c138423b8d02 0x200c1058a3c8487 0x65451e42478326 0x47c13a89bf10ee) (w 0xdec2bc828d0872 0x1f82124c0430a72 0x643ea87eb00aa 0x3bc3d3424b8086))) (q (q (w 0x3bc3ef424d8f36 0x1543e642518ffe 0x1c0dd42618086 0x1eb2003c6211526) (w 0x1faa0ddc7b901de 0x1e92134c7d701de 0x7b41214095812a 0x108c38941ed85b6)) (q (w 0x90e4d38a6709ce 0x7a649781e9042d 0xf9c10bc1470485 0x168c4474275859e) (w 0x10c2bc805884ef 0x32c4203880080b3 0x2b42dd85bd0442 0x36c63782ad02ca)))) (q (q (q (w 0xdec12b8dbb118e 0x2b616d80430af2 0x9243898da50255 0xa3408f8439117a) (w 0xb44021857906f6 0x130c70a83aa81b7 0x23a44674165884a 0x207412442218c42)) (q (w 0x2b42f482ac8493 0x23aa056c37b04ae 0x1b94021857f0112 0x10c2bf800308ea) (w 0x16c0de88768113 0x15fc08f828b025e 0x47c38980890086 0x15fc0018439051a))) (q (q (w 0x228a044c37b0086 0xc36483a50b52 0x1b9c382837b0086 0x9ec16e816484f7) (w 0x9ee1bd80430afe 0xc34110805b0515 0x10e4146811f0112 0xdec021857f0006)) (q (w 0x231c137892e8113 0x96416382708443 0x89e11387d684b3 0x1faa116c22d0f95) (w 0x94411380ef005a 0x69c64387cc844f 0x6ac3ed426f8f82 0x10c02a87ba8357))))) (q (q (q (q (w 0x1ef426987ba84fb 0x89e11381ba8507 0x1f1c3f582cb0fa9 0x36cc32f428b81de) (w 0x1f1a0c2c5a5030a 0x1f52146c7bd01de 0x130c1f942978032 0xa8e1dd8c66853f)) (q (w 0x1e62114ccd90451 0xbb2153c79b0596 0x110c1dc41ed83da 0x95c0d48b908553) (w 0x1e5201cc2fd0072 0xdf20d4c7a5067a 0x5e60ae817906a2 0x1f6c156c8670fd9))) (q (q (w 0xbd40cf8c62855f 0x1f6420486630f36 0xabe15787e48567 0x11ba15bc2dd18f1) (w 0x4b40e642c391a2 0xca400984151a5a 0xb9c306819f0562 0xb740ed412d8a76)) (q (w 0x4b6026812c839b 0x32e08580cb021d 0x10440a881db904e 0x2cc16142b18fca) (w 0xac43e740b380ee 0x10c15787e5078a 0x11cc0f8835e8563 0x10c15782b10fca)))) (q (q (q (w 0xb1e1b885668587 0x95c4988bd30172 0x69c16882c30f3e 0x11cc02182b106be) (w 0x76a161c2af0fca 0xb660ae81db86a2 0xac41af82c30f62 0x10c15784730fca)) (q (w 0xac637b8756855f 0x267c0058bc107a1 0x11342b58635001e 0x104429d82e70fb6) (w 0x46404a400b8bee 0x4b40218551055e 0x2172005c00b08e6 0x4b6075829b059e))) (q (q (w 0x1fda005c0250015 0x1544157800b10ea 0x10a161c0430076 0xb0e16182db8356) (w 0xaba174c44d0ee5 0xb0c00585510346 0x191406f87188017 0x154415784c705ba)) (q (w 0x1c412781ce81bf 0x71c06c898e8587 0x1c6038824f020e 0x10c16d803b0fed) (w 0x154415782db10ea 0x1ee40268794820f 0x136239800b020e 0x41c02685310f41)))))) (q (q (q (q (q (w 0x5a43f0404d804a 0x13412681bb018e 0x1360058043020e 0xabc01d88750f6d) (w 0xc0c42840c78086 0xf416184a902be 0x154415784eb04ae 0x13ac286876905ce)) (q (w 0x65a01ec551055e 0xf43e2807700f2 0x2c0638875029e 0xec2a882af009a) (w 0xddc3d2403d8086 0xec275803d01be 0x10c0268551055e 0x13ec0768bb4807b))) (q (q (w 0x182c31a899f08d6 0x1edc3d685f3089a 0x2e06f803d0016 0x2c07e803d0fb5) (w 0xf6298879a8017 0xd2026c2b30f59 0x174c3ea40798342 0x31e00580430032)) (q (w 0x9b42a88875055d 0x37e00582570c72 0x37c3fb82eb0fb5 0x154415780790086) (w 0x1fda06fc0430016 0x1ee43f08003011a 0x10c00c87d5089e 0x1e543578798811b)))) (q (q (q (w 0x13ac00580df06ee 0x234083c551055e 0x1342a882af0016 0x1544157800b011a) (w 0x4540a6846c811b 0x318400984af0382 0x1a442ef85d10bc6 0x1e0414d82a103b2)) (q (w 0xf8c0cf860d01d6 0x2343fb8283012a 0x146400c80df0c22 0x10c0058551055e) (w 0x183407583728027 0x643d3808d833e 0x1dc021800b01be 0x1fda0b4c0130616))) (q (q (w 0x1fdc0268169020e 0x10a2026c1690aa2 0x1dc185804d011a 0x4e00580df0026) (w 0xddc3cc81330f2d 0xabc06384eb01be 0x13600587f70aa2 0x37c00585310f31)) (q (w 0x244026408d8026 0x64037404d811a 0x2012037c0430016 0x23c427589031a5e) (w 0x1340378799011b 0x37c0058551055e 0x4c01e80c70026 0x22ac057401381be))))) (q (q (q (q (w 0x1e4009403d81da 0x10c2a882af0016 0xcec0f082208017 0xf243658d65118e) (w 0x2bfc28f84251a2a 0x4e27284e904ae 0xeac08a83db0555 0x4e1bd8013002a)) (q (w 0x5414484251935 0x20046c280330892 0x1edc3e28aff0026 0x2c43a87c9034e) (w 0x10c01d825708b2 0x8540ca821a8027 0x95c0c68213070a 0x36400d8b98802b))) (q (q (w 0x1b941488a630d46 0xa1a019c25703ae 0x23ac112845b07c2 0x54401982c91bda) (w 0x540568dbb1166 0x2b6c112404d86f6 0x3640a880330212 0xdec00a804d101a)) (q (w 0x22cc3d48dbb015a 0x4aa00ac04302a6 0x36ec6268219006e 0x95c57f8579015a) (w 0x1a6c498801705a2 0x2c00a87c30086 0x348c1484015855e 0x2274089403384ae)))) (q (q (q (w 0x2f8c1bd81510066 0x1f243db87ff0f8a 0x10c01d800b002a 0x4e00987e5055e) (w 0x5600588750fe1 0xcac15f8ab50695 0x9c405d8d0e806f 0x53c6dd8257006e)) (q (w 0xe92026c7ff0636 0x1da43828145134e 0x2ec03886a719e6 0xdc463815f002e) (w 0xc6c02681e90172 0x1f146dd837b029e 0x5443a87c90ffe 0x10c01d84590016))) (q (q (w 0xb643f240158026 0x4e0098015006f 0x231c00b86c71829 0x5612b82cf04e2) (w 0x231c0f081470675 0xb6a00ac015059a 0x32a009c0250026 0xaba00bc78501ca)) (q (w 0x4643d9404d8232 0x1f940f887a080df 0x212038c01300de 0x4b40bf89c109c6) (w 0x1e6021803b0ffe 0x1e4042c1f10fc9 0x69c04a87b70f8a 0x4c00580710f92))))))) (q (q (q (q (q (w 0x1c601280430076 0xba009c0130f41 0x145c32d85d106e2 0x107400780eb0d4a) (w 0xfd40ee8315133e 0xb6c03880130ff2 0x162017c95d0027 0x1c63ca87a9015a)) (q (w 0x1ad203cc2af1052 0x2b66c180db0492 0x1c416880790f2e 0xbe009802f055e) (w 0x13ac3f281510065 0x1f145f182fd1ace 0xbc0d380950f6e 0x10c01d80130016))) (q (q (w 0x1b5421c86ee805f 0xdec2d1811f0322 0x1e7c3ee879713a2 0x2c02184eb10ea) (w 0xbc00980370067 0x1c627585b0806f 0x53c03881db0fc9 0x1f240d380950f8a)) (q (w 0x4c005802f006e 0xbe01280430076 0xde005804d0f61 0x2140218b5702d5) (w 0x940178013006e 0x5c0a08adc806f 0xdc1ab87e509d6 0x21200bc02f0026)))) (q (q (q (w 0x69c017801310be 0x2c01d8017073e 0xec00b81c50086 0x1f52009c7db0086) (w 0xbac3fb4017826e 0x1643dd402f8086 0x1f9423283c5078e 0x5c0178033055e)) (q (w 0x2c00980050c22 0x143fc40178086 0x16021800b0026 0x20a425b403392ba) (w 0x184401987e508ca 0xce02180050026 0xbf427588091ab1 0x13605c8b90806f))) (q (q (w 0x95c60280d90216 0x10c01b83fb02a2 0x1fdc0d3809507c6 0x4c021800b0066) (w 0x2fc4844033800a 0x3fc648814b08ba 0x2c3cf87cd0532 0x1400b83a10026)) (q (w 0xaa40b840378c72 0x13ac01b88750f32 0xde00280130086 0xdc3f2815d0165) (w 0xcc19580170c72 0xce26987ce802f 0x1f3200bc013002e 0xaa41b64037811a))))) (q (q (q (q (w 0x16627580430f56 0x1641688dc302ad 0xa14009800b006e 0x1660028621002e) (w 0x81416880ad0f75 0xabc3f283c5096e 0x4c021861100b2 0x217a02cc005002e)) (q (w 0x16401740718af2 0x2c01b82ae805f 0x1400b82850026 0x5c5ab8074806f) (w 0xbc01b80050086 0xdc06687e4806f 0x1d201bc0130086 0x69c269822d00e2))) (q (q (w 0x14017832b006e 0x10c0058013002e 0x540dd40058fb6 0x10c0028473049a) (w 0x54409c88568027 0x9a4145857301da 0x24bc05c84590026 0x93422681bb059e)) (q (w 0x4e021800508e6 0x11cc00980390f65 0x2e41584015800a 0x81a00bc8e1047a) (w 0x51c19d801704ea 0x1ecc00a80ed12e2 0x73200ac013000a 0x113442b86210b92)))) (q (q (w 0x5442658988802f 0x13646ad83530ae6 0xb2c3d480170f6e 0x102a00bc7950f5e) (w 0xdd42e4842111ae 0x15cc0a888571312 0x12bc017c797089a 0xb443ce88bd054e)) (w 0x1423984591052 0x6f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,14361731112),(3,4686036001853406519304),(5,15502581800),(6,631417128072697530557955891240),(9,64382384263927716414660648),(10,64382384263915621316993064),(11,4361245485276999241505130439770165),(12,17114497145),(13,37936842579973),(16,64381351093143250609872956),(17,66800826099900788803485832),(18,1745097),(19,1581108),(20,120960574742580),(21,604184864691123533186329649204),(22,16980385985),(23,557139516531559256688329293878),(25,14228095063),(26,64987585124560023427915816),(27,4320603894140112605930873657139240),(28,572004436038574133),(29,139102516093015),(30,135254360293577),(31,70126183936238790938525736),(32,3837170494450902007814),(33,983093),(35,69521536662591675043340329),(36,9076694405056833142919),(38,81917978779698),(39,118210990448680),(40,100609676443681),(42,532378297340395715772730220597),(43,14295498897),(46,9482765999846794633268),(47,4685891865225860669488),(49,9195020328),(52,38387859348754407243718697),(53,9195003944),(55,12885925985),(58,1581128),(59,13490004008),(61,855784545252982930),(62,2109548876654053458386376405860356),(63,64986515060297305875529779),(64,77077507502610099444383785),(65,490949539156009030),(67,4685909891720541708343),(68,38388006922701498959175721),(71,549707644132965457773498335366),(72,16979255381),(73,9187334333252005560372),(75,7822239211108870570037),(77,100059853537332),(78,544992185599828009),(79,68725986730004),(80,1744968),(81,9298023774103567597621),(83,9298199461225191342120),(84,8486470664937690087607),(85,1108003718585311284),(90,122060220809399),(91,9076766475296462790696),(94,562980193548214313),(97,1108003718115483700),(100,10000425012),(101,117108727005224),(102,123709286195287),(103,10000310324),(104,9335160520960214999190),(105,14295408692),(106,222852783929048800919285923860),(107,954845044417790005),(110,76473782422044333184573493),(112,1139544860573475014),(113,609136020865038153478327918729),(115,118208238616616),(116,69827377766487),(119,17114521721),(122,3394583758416736583686),(123,135254830145683),(124,1107986125325435030),(125,8523409176435857956999),(126,118211795755048),(128,968374534258720808),(129,122105345167751378073215025),(130,959349742952816692),(138,436899746289295377),(139,53332421566529),(140,8389402689),(141,9445872489158447005736),(142,981901830849675412),(143,4686036001855420047430),(144,103366374359080),(145,69521425950593788385869969),(147,1013432526336352469),(148,69519949814697242101555253),(149,51131653275669),(151,4612091385279905488949),(152,35737685008401),(159,16980385856),(161,628938527542097742421432213557),(164,436884902009708561),(170,123709823770769),(178,37782769222615993248432188),(179,14430150789),(182,139646366089276),(183,118211795853364),(185,2039872),(186,720658407778345013),(187,11611185204),(188,1013428127954116648),(189,11074052148),(190,136903627702419),(193,16712015912),(194,4685941425714630090793),(195,1144030862041161821),(197,9798975495),(201,2361467000100808409132),(204,96218475716648),(205,127005338427432),(206,100616522227752),(208,127008023060520),(209,572010483352526901),(210,7933054824774252634165),(212,8302003207153063034934),(213,8456708182),(214,70126183859667699789512744),(215,1117020816129196073),(216,2398355985748178935849),(217,48362493268556455063363593),(218,134151425646644),(221,864760405808562240),(222,4685941425711475925000),(223,9113736524087724113972),(225,1099006411377377320),(226,138552760303688),(227,792724804889280552),(228,1044931881714614312),(229,1044926384022028328),(231,1044931881580167208),(232,414377898989232148),(233,9076766473647597699204),(234,1040449724912550020),(241,9933299764),(242,572025876515356719),(243,563017027993190445),(245,14362312789),(246,4612028327736753111060),(247,136903493345332),(249,1098981675722113076),(251,13490077833),(252,1067480666646577192),(253,77078319195390784066453545),(254,17531453724441157293981700),(255,70123748560647611488903220),(256,1040449725516660871),(257,1148541614333370551),(259,117110202761270),(260,3800358072196757004296),(261,4095636603756207259692),(263,1013429777355940023),(264,69827377856565),(267,1824027674583572545),(271,12819341489),(273,7859051647111944708156),(275,4649138019455497584704),(276,1144041314046369993),(277,67103315809224227145515142),(279,17281789577495192153990111285129314308),(280,7342272572326658105385),(283,9371981927318366920809),(284,35737148137504),(285,140203706294465),(288,116554742636597),(289,1824027674583572512),(290,33249297426088228964261943),(291,314474552673773600288448823340),(293,67707668218695688320106549),(294,819724409534857270),(296,1134976383652405334),(300,3959857172),(301,104465886683271),(304,569517405656399477131512127541),(305,12282388532),(306,12550823988),(307,12013690932),(308,1008875593884500054),(311,69518695422599876666097736),(313,959348094355800104),(314,4685909884022617972780),(315,1010197460063829043410562023468),(316,103365100077108),(317,20771276762515151087601916078870331433),(318,64987585124550677579235381),(319,1098976176620339252),(320,9002857882567748780084),(326,900789202827526216),(331,116556689252436),(334,41875671909497801828624671033093308457),(335,1837537373954220110),(337,68725651185709),(338,38386973769909437672554528),(339,8301940156755729874998),(342,15101255782),(346,4686036000755103023164),(347,121504558719029),(348,8486470664937690030214),(349,119859586490514),(350,1108003719121780868),(352,35738087759892),(355,123709353926804),(361,19647258416739891621822470),(367,7932924163758934630432),(368,8302025743297101955217),(369,215419098289421144135301373970),(370,139100905914420),(371,15638257704),(372,1040453574143418518),(373,16979533911),(377,15638011944),(380,14905541204447678767136),(383,572025879065534511),(386,609136020496080754006671147156),(388,16980295892),(390,38388006927186405009727496),(406,110513804181568),(407,8560027909265772159036),(408,139102583955577),(409,105558754000960),(410,572025876515315760),(414,139103322169537),(416,117110606323764),(417,1062973771169169572),(418,7932924201695576113192),(434,1121520016971981000),(435,50583239622709),(439,9335070434673411792948),(448,138003139313814),(449,20106662764624204788161484387416088582),(451,314469716712357828226470756396),(452,14765695109),(455,69824827531329),(456,118210453102632),(458,1121518367436087431),(459,126457259958377),(472,3837359656632179826705),(474,118210453495986),(481,8486470657789723467923),(482,123703179010133),(484,224306412503116),(485,8265109729449528262695),(486,117111747141780),(491,623995532835135325159973953700),(494,16711868456),(498,50583239663669),(504,118211795263540),(511,74357424376964631934189702),(514,29140078370836),(517,1098999269787607236),(519,139102651064521),(525,609121813219348758730610483232),(526,9799016488),(533,9799082121),(535,36573806365385931802943496),(537,9371900821291441750069),(539,123709689569425),(542,1008924523158569024),(547,1148522370866135172),(549,138552692973661),(555,139653480636617),(560,222854899770652609344622968838),(564,1842040971433844782),(568,11073388584),(575,15503646772),(577,314466089750377500406322790441),(578,122060220711062),(583,69521425950593788385951894),(585,4361032538128893993128264437407782),(587,140202699579596),(589,11946467380),(590,3837386691973973663785),(591,136903492272168),(606,215419098289421144135301373973),(610,50583239294995),(617,8322211925),(621,123704789999668),(624,103363018915880),(636,9076757451601110794292),(637,139103053717710),(642,15101190279),(650,9408771827179080302737),(653,309521885195159145499523924012),(673,968378385771675814),(682,136905573253216),(683,136904768675892),(697,15101255878),(723,2287643987311497232388),(729,720658413684662407),(764,2007092),(779,140754200477748),(781,17181909224),(782,113260906021007),(793,572010483352567863),(794,127008023134343),(802,68726725287989),(809,68725651185700),(810,123709756710964),(827,1040432131183337622),(830,2213848004916915896326),(847,414377898519330836),(851,224851335888900),(853,38083524775852071021019158),(857,117111142899764),(865,68725986893841),(868,490934144717930540),(870,97926828689894800309157892),(871,563003285574426677),(875,68723839148049),(876,139104932864215),(877,1108009218089869462),(882,222105241501740),(883,224854020571180),(891,10067542161),(892,4611978786491718869033),(894,1121499673590276148),(895,4685936901221664596009),(896,3252549),(897,3318085),(899,1008928926104912016),(903,69517920537732896744988713),(907,217709342736460),(910,589888),(912,123709353992340),(915,127008492937348),(916,1153060604707446836),(922,1040449725718257799),(927,14430101702),(932,3837386691972967055367),(951,120960574365829),(961,524930102672417253277450035241),(962,12282232968),(965,9408965504506602864818),(969,314466089307646627740987539500),(1025,69827377741886),(1034,12282011700),(1037,69827377619015),(1042,391843407506776071),(1043,1237124),(1045,14942245545809868374022),(1046,74355690090206353730830356),(1047,4464575975085928947734),(1048,15100723336),(1050,120960574963764),(1052,3320778767723322187780),(1055,140202833838273),(1057,82472499675200),(1060,140200014921878),(1066,571992889958408224),(1072,123709488177287),(1075,15503990999),(1078,116009483796532),(1081,118210990178356),(1087,8389304373),(1088,3837314620635906121735),(1090,14429986964),(1093,121504558719084),(1094,16711688264),(1095,15053106160834894725164),(1097,1044947826982305928),(1098,1040455223410811063),(1103,118209782030471),(1107,609133602643964089856338354214),(1112,12282159236),(1113,81922005327925),(1114,68727664812085),(1116,110510986133649),(1117,140754200223796),(1118,69827377725500),(1120,571992890495352870),(1121,16712122600),(1122,222105711386670),(1123,32989040255012),(1124,436896997912944672),(1126,126457260597391),(1130,139103322218702),(1134,34088551882790),(1137,119861063303365),(1139,9298258019017209512132),(1141,68725651234869),(1143,138004548583588),(1145,1098981675453677620),(1146,117112150016197),(1151,136905708339252),(1155,17114259508),(1156,69827377856604),(1157,571992890495377446),(1158,117112082825268),(1161,118211795779636),(1164,30240126844950),(1167,563017029335531597),(1170,571987392802971689),(1172,131406270963916),(1173,124807187562548),(1174,38385793119739175990624262),(1175,32989040254996),(1176,562985691240636436),(1178,990909025003536436),(1179,68725651431484),(1184,9799082116),(1185,110511657099316),(1188,53332018872340),(1189,53332622876704),(1191,1139534415213010996),(1194,120960709206068),(1198,69827377766453),(1201,68723168157716),(1203,135800693096500),(1207,116558232870965),(1209,135802303840308),(1210,999887088206897294),(1212,4686036001855554265096),(1216,68725986926609),(1225,68727664713781),(1231,14295408774),(1233,14499577740583022215241),(1234,1819489987276906528),(1235,53331481927712),(1256,69827377872990),(1260,10738647173),(1263,2040039),(1274,1035937873579024425),(1291,79169199677481),(1302,1139534415078768788),(1310,69827377872958),(1311,1135007166018068534),(1312,1135017062092513341),(1313,109959283810345),(1331,69825498669088),(1332,572010485097603104),(1339,3837386691973973729321),(1342,14967038156),(1363,468430992672219143),(1365,3837386691975651647561),(1373,572025876515348512),(1378,1108007568553697430),(1380,68725584339004),(1386,67103315764160739926622246),(1389,887284450118410310),(1391,68727664812097),(1421,1139534415078654100),(1429,17114800353),(1436,16711868617),(1438,74357424376957481753141382),(1440,13490192519),(1448,135805256892580),(1455,463922444504834121),(1457,1108003720128938134),(1462,563003285842878496),(1473,69827377725505),(1480,35737685082132),(1482,46733606707253),(1498,1108003719927685270),(1504,1098995421161300116),(1506,572025878461554743),(1512,4686035998007800373303),(1513,7859195749650737307698),(1514,35737819324436),(1517,8560257636834548449415),(1518,1098998719897100436),(1528,17114833145),(1532,571992890830938160),(1536,1153045214564843713),(1541,999887088542466111),(1544,127008023060627),(1551,135254628819094),(1568,122060220833975),(1596,121504558719036),(1616,1153045214430617760),(1629,4649011904371877331020),(1642,122060220457095),(1654,126452360929359),(1664,68725987065921),(1666,122060220588179),(1668,999917325514866823),(1689,463904850171043881),(1696,463901001746030614),(1707,118209782218888),(1708,572008833883758630),(1716,38387232159441056772317225),(1717,123709488275639),(1727,1035941177416278183),(1729,69827377856572),(1731,117107921231941),(1735,572024229798355023),(1737,2109625644049131898388847865774084),(1744,105007723020320),(1762,68725986828350),(1763,53332018733109),(1766,35738289045525),(1777,292763115857453076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613628 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1402cc4730071 0x1364153802e80e3 0xdc03887a50f3a 0x142398015002e) (w 0x1e82009c01308b2 0x6ea00ac7b300e2 0x543ea824d172a 0x11cc009804301de)) (q (w 0x2e543ea4013800a 0x9340dd8237004a 0x11cc0058013002a 0x4e021800501de) (w 0xd200ac04f0009 0x4c002801501fa 0x21fc12840178086 0x23344ba841c805f))) (q (q (w 0x221407685011062 0x1400587e90ae6 0xcf43f24037829e 0x54002803700e3) (w 0x258c05c80e6802b 0x5c00a814f000a 0x5e400940158026 0x1400a80170f3a)) (q (w 0xdc4c98798806f 0x5c3ce81a90c42 0x4c19580150f4e 0x4e021800501de) (w 0x4c30780b70f9d 0x11044a44015800a 0x544a584e3016a 0x43405c8d570282)))) (q (q (q (w 0x1400980f300ee 0x544168842802b 0x355c08681410172 0x4c079860f00ee) (w 0x4d46204015800a 0x2c01a80cb0152 0x1400980f30086 0x2c071841c802f)) (q (w 0x1400980f30c1e 0x4340a0841a806f 0x4c079860f1aae 0x2cf420e4079800a) (w 0x1ebc1678079113e 0x4c079860f0016 0x21600a8017000a 0xdc42182cf00f1))) (q (q (w 0x1400980f3010a 0xae200bc015002e 0x10c00a80350722 0x5c00980050016) (w 0x14195843c802b 0xf0c1a24035802e 0x13c01a889f083a 0x14009800b002a)) (q (w 0x1dc01b400b802e 0x4c002815d1aae 0x1eaa002c00b002e 0x1eaa005c7990f06) (w 0x20e2009c7990346 0x118c27687950036 0x252c6e38a690a52 0xe8401280130982))))) (q (q (q (q (w 0x43405c810f0282 0x9345ea81ba802b 0x43405c8473002a 0x1d5a00ac0ed0086) (w 0x140d182cf0292 0x5c20787b6802f 0x1d241c1401792ba 0x1ec43ca85c50b82)) (q (w 0x3146e389490982 0x1423980170016 0x304403983a10086 0x540368065001e) (w 0x6ec217876a8017 0x304400587f3049a 0x1cc0368065001e 0x3bc239801500a6))) (q (q (w 0xf2a005c043000a 0x9a43d7890b0dfe 0x14239800b0f3a 0xb3c33e400b8086) (w 0xa9200ac00510aa 0x543ca87a9124a 0x267c018840504b2 0x43c08681410172)) (q (w 0x1bfc3d54015800a 0x1413080550f32 0x8e413a40178086 0x1643cb801b828e) (w 0x37453e4035800a 0x257424283810f6e 0x1b9438186cd06ea 0x6e4180816102c6)))) (q (q (q (w 0x1ea40de81891a66 0x14c01a87b10f2a 0x5c22c844d002a 0x1e5a00ac00501da) (w 0x50417c80590486 0x113431a899f0216 0xeb200bc0ed000a 0x14c0a085251b0e)) (q (w 0x43408584e306ea 0x267c30582e916c6 0x1ea4076844d0c6a 0x560058015002e) (w 0x10c00a80550025 0x3b437b400b8016 0x24bc0a480b90ed6 0x2c12681bb059e))) (q (q (w 0x10c00280ef08e6 0xbf416781b08017 0x11cc3ce82690f5e 0x2e0058043000a) (w 0xc141e681350091 0xf441ff8b631882 0x3cc2268bb5183e 0x1fc02680138c1e)) (q (w 0x11345da8b631afe 0x3104271860f01e6 0x307c08e4015804a 0x2ed400a8735133e) (w 0x2c30780f3089a 0x5e22c832c802b 0x101412c81930f25 0x29f400983d30172)))))) (q (q (q (q (q (w 0xa143d8818500d2 0x31042718043000a 0x5400b87a90016 0x2f042f980a28027) (w 0x4c39a899f14fa 0x2c2268c41002a 0xb7a00ac2410027 0x3cc45c8759028a)) (q (w 0x23bc348864e802f 0xd4c15f85f10b2e 0x1a7c23181d102be 0x2e44ae84c10f6e) (w 0x543d5803d002e 0x2c30780ef0c22 0x1200ac0130086 0x15413e87ab0036))) (q (q (w 0x1f940218013002a 0x1f540c383668027 0x1f540c381d0802b 0x6e5da811c802f) (w 0x54079860f089a 0x307c07787eb059e 0x4c02184730376 0x2e005860f01e6)) (q (w 0x144cf803105a5 0xb3c00b82cf0172 0x1fac00580b9028e 0x3bc23980130376) (w 0x24b4002400b8086 0x1844346852e8027 0x56280804301de 0x1e9200bc1310009)))) (q (q (q (w 0x11401c899f012e 0x15cc23988310216 0xc6005815101da 0x12bc45e83e50fa5) (w 0xb3c0188d6b002a 0x364a00ac00b02a2 0x1e7c05280010b86 0x4c1608de31722)) (q (w 0x2e41678039001e 0x20c408589d9008a 0xdd40a880ed10ce 0x11cc002800b0ae6) (w 0x225433b808e8003 0x7dc11580470576 0x140848d090856 0x183c36d8d0502a2))) (q (q (w 0x140405a85e501da 0x150c20b861c8027 0x341411582bb027a 0x8c04588d48063) (w 0x7401882e1086e 0x4c4b780d7006b 0x341405a86db0bca 0x54000860f1ad6)) (q (w 0x14040a880ed0ae6 0x5d412640018016 0x235401740158086 0xb8421b80230116) (w 0x25bc06b8031003a 0x4c36d87d50bca 0x183c6b58d05016a 0x140400082cf002a))))) (q (q (q (q (w 0x11cc2b980ed02a2 0x6005804301de 0x443f820f0f55 0x2c079860f0db6) (w 0x34cc0588c0a802b 0x27643d88045001e 0x1e5443388310216 0x3b42b980050002)) (q (w 0x76005850102a2 0x1edc00785e50069 0x341405a86db12de 0x183c6b58013002a) (w 0x3b40a88501003a 0x600580010ae6 0x1402180651485 0x80401289f48017))) (q (q (w 0x3c40028043089a 0x3c4005810d12de 0x1f8c09487f28027 0x75200ac04301de) (w 0x68c3cb401d80da 0xf2011c7bf051a 0x54305838d1126 0x14021857b0aee)) (q (w 0xbc00e8014805f 0x4c00280430af6 0x142bf84730046 0x42bd82ad0086) (w 0x2f6a009c0050086 0x1fb2005c5770016 0x5600280430af6 0x5400e838d1125)))) (q (q (q (w 0x183c2bb803d0016 0x10c00280011486 0x1d4000c7b30026 0xf4c364400b8742) (w 0x142c14f83d11212 0xc0424786e70a22 0x2c6998d8f05ea 0x18840028925017a)) (q (w 0x4e000814f01da 0x17dc23386c91115 0x142c53e88e307a6 0xbd4180848f0a22) (w 0x249405e800b1a66 0x40a780ed000a 0xf4c13b4015889a 0x140453e89d10f96))) (q (q (w 0xc0424786e709c6 0x2f40058d3305ea 0x53c0768005124a 0xb745e9401d8002) (w 0x1444285824b11c6 0x2c239848f0a02 0x102a011c001029e 0xf440d284dd06d6)) (q (w 0xcf4288850b0fca 0xbd43fb848f0be2 0x3b4002800b1a66 0xbe3f68001029e) (w 0x1fb400980150039 0x12040684013805e 0x50c2f880e1091e 0x3bc239822704a2))))))) (q (q (q (q (q (q (w 0x53c005832b0086 0x36417a80230002 0x4c3f98d411a66 0x10c00280ef04ae) (w 0x307c00d40138f42 0x113431a899f01da 0x6e00980158c16 0x69200ec3930e7d)) (q (w 0x2011c01b0016 0xbe3fb802300e2 0xbc43f88670f95 0x4e009801b0046) (w 0xc4c1da826b00f5 0x4c0798001029e 0x10c002800b1486 0x2e19887f68003))) (q (q (w 0x1bc009c0430002 0xb441638bd28037 0x95c00087ad1166 0xbdc25e88c68047) (w 0x1be4168893105f6 0xadc3b7402f800a 0x5440858111104e 0x1aac00f80208063)) (q (w 0x42c08880d9104e 0xbc459803102a2 0x1412b80bd0046 0x7e00d87e50026) (w 0x5c3ab815b00ad 0x6c3f2801f0f2a 0x600087da8037 0x1654106898100f9)))) (q (q (q (w 0x1a9c0fe873b11ba 0x2ec06088eb05c6 0x258c26386450082 0x95c0008825017a) (w 0x11dc290401f800a 0x24642ca83d902ca 0x23ac35381fd0e76 0xb7432280bb0182)) (q (w 0x2f400f8963098e 0x40028257104a 0x133c4bc822e803f 0x30445e81b30976) (w 0xb7402080b90176 0x1412b882512c6 0x1f940ae845900ea 0x3002010c001003e))) (q (q (w 0x1a0426b84d11252 0x1fe441f85070476 0x6c010801f0fca 0x1f3a00dc7a10026) (w 0x10c00d80010006 0x2c6c47a8a2c8037 0xec08c81c4803f 0x1f9438e80430002)) (q (w 0x1a9c1ae88808043 0x35438080c10176 0x269c46483c90e2e 0xc08b82cf028e) (w 0x10c00087e5000a 0x127413d40238042 0x8c3d9402f86f6 0x1401780008047))))) (q (q (q (q (w 0x22c42d98446805f 0x56418a834306e2 0x1fb43b287f90a76 0x257400d8023005e) (w 0x23ac15180210d86 0x19142c9809f0172 0x194c0af88b50b76 0x8600987e5098e)) (q (w 0x49411c8abb0d91 0x22f40f284cf03da 0x8e16e80050422 0x267c3908bdd07a1) (w 0x141c040813b01f6 0x56c07583270a2a 0x5c01187650ff2 0x4c01085f70036))) (q (q (w 0x4bc1234017800a 0x1c4bc84bb099e 0x14c04488bd061a 0x80c0ae87850ff2) (w 0x4c16e80170f66 0x84002801b050a 0xc3e780010142 0x290a003c0430002)) (q (w 0x140218007004a 0x1fdc1758000800b 0x6421980078086 0x43678043000a) (w 0x3340004007800e 0x10c00280070fca 0xbf40c484928003 0x35a41ba873e800b)))) (q (q (q (w 0x34c22c820704de 0x43fb895509f6 0x85c4628482800f 0x14a4212885514ce) (w 0xfe42578147000e 0x27d43fb895509f6 0x259c0e940078002 0x1134069847104e6)) (q (w 0xaf2009c00107e2 0x5e30586350726 0x1ecc07780070ff1 0x943f28001004e) (w 0x13ec00b8013129e 0x11341f887f712aa 0x3cc27c40078002 0x34c003860f0027))) (q (q (w 0x180402e40078002 0x1c3fa80011176 0x141400f40078fee 0x2a00bc389126a) (w 0x424f400b800e 0x40f7401b8fea 0x277c38787a1003f 0x1fe200dc01b0fea)) (q (w 0x1f6c00d87f517e2 0x1f9426c80168037 0x5e00080d30036 0x2c00b81730f69) (w 0x401387f7000e 0x18cc0818338800f 0x12c086400b842e 0x7d40078063038e)))))) (q (q (q (q (q (w 0x243413282f106e2 0x9e4436827f036a 0x1c31c85f901a6 0x151a00bc00108e2) (w 0x9c00b401b9256 0x188456f40178002 0xbd41184021800e 0x123c24287b10047)) (q (w 0x1d6453e814d0e4e 0xfc41a983b101da 0x1eb42bf891302de 0x116401087b50666) (w 0x860008025002e 0x1c4aa84af1705 0x123a017c7db0002 0x3b424281510046))) (q (q (w 0x5432a81270f62 0xccc3d687af0afe 0x1164010802f0f6a 0x560008025002e) (w 0x1a010c0e9000d 0x54465084af1706 0x1c32c86390d1a 0x34c390865507a2)) (q (w 0x1ecc00080210fca 0x560008027002a 0x9c3d98119000d 0x2b6c08440218002) (w 0x20bc29b80d911ce 0xdec0d7815114ee 0x42bf85f90aa2 0x11e40418cba8047)))) (q (q (q (w 0x190432183750c46 0x22c257841f126e 0x1b5c3b2843702aa 0x15fc1fc800705ae) (w 0x1c841e885ad0a06 0x43f2865501a6 0x18e401187ed0ff2 0x1c0698721004a)) (q (w 0x6ac01087e50142 0x1ecc0008015002e 0x82200ac001004e 0x14a2010c05b047e) (w 0x9142d5873d1346 0x8e1bd8b6d0afa 0x31e200ac0150fe9 0x26c1268835147e))) (q (q (w 0x113400380010c72 0x34c009402f8fb6 0x1f6c01780010c1e 0x4643f24013802a) (w 0x400380150136 0xdec3c5879e805f 0xd4c3d3861f075a 0x99c35988bd0c82)) (q (w 0x24d400784af08a2 0x1c029806100ce 0x5ec11140318002 0x56c0188109104e) (w 0xbc51f86d70eae 0x81c04d80d30afe 0x5400b80070c72 0x5b2009c0010026))))) (q (q (q (q (w 0xafc01481fb095e 0x11fc00086390682 0x400b80070026 0x72c10f825a8027) (w 0x1fd200ac19d0392 0x1a3c30b40138026 0x125c1ca40298002 0x40be816f001e)) (q (w 0xc60b98012805f 0x1c31c802f0051 0xcac012860102ce 0x3a014c0130062) (w 0xd94093839501ee 0x59c30080250052 0x209a014c0130fb6 0x5440858111020a))) (q (q (w 0x1c5e880d30fca 0x1d6a014c0010052 0x34c16b81e30292 0x78c3b2402f8002) (w 0x401080d30002 0x5c0038025005e 0x4c2fc8554800f 0x1fb401480070002)) (q (w 0xc43d0801313be 0x2122003c013003e 0x413183270126 0xcbc0ff89088027) (w 0x3c03581ac802f 0x8604c8706803f 0x73c07883bf090a 0x21cc08d801f007e)))) (q (q (q (w 0x6d40d082f300ee 0x9600084710bf2 0x66417281f303bd 0x18c0e781cb0e52) (w 0x66c17240298002 0x7c03584e10396 0x40da8029001e 0x1fb40a3800a8053)) (q (w 0x1e843e1800b85fa 0xa42bb82e70ff2 0x11c42fc87f7004a 0x146419586910fb6) (w 0x224c01040258002 0x72c01f8cd5077e 0x1dc439801f039e 0x17e40da81a105e6))) (q (q (w 0x5a010c00108e2 0x131c3e787f90002 0x5e0008471000e 0x22f451f800b1481) (w 0x15dc26387f90c72 0x9431c80a7002e 0x14643ed8021000e 0x643fa400b8002)) (q (w 0x2692005c0070016 0x1fb200bc147042e 0x1c00c8457000a 0x2c00380190ff2) (w 0x5c3e140218fb6 0x643fc800b0042 0x2e3fa87a1000e 0x33c064818b01e9)))))))) (q (q (q (q (q (q (w 0x1eca010c0010172 0x40058025804e 0xa60cc81ca8017 0xca017c4eb1a01) (w 0x643fc802f000e 0x8a005c00b000e 0x134c25f8b5f09d2 0x7d40fc801a8047)) (q (w 0x423881cf0bf2 0x2e00587f48037 0x2e00580010049 0x1fdc0038b390611) (w 0x1f3c2ab81ea804b 0xbe00080070306 0x1fe2018c0070f9d 0x5cc3e18bf1002e))) (q (q (w 0x2c012802f0fee 0x17f447f40178f42 0x1624446861b0d1e 0x18e400585190742) (w 0x8a012c001002e 0x8e0a38dc505f6 0x94c00684e31a01 0x73c00d81cb043a)) (q (w 0x24031868f104e 0x6d40df801f0c2a 0x14642fc84710306 0x5c0b9832b0c72) (w 0x1c012800b13be 0x21c011400d8002 0x3b428981228037 0x22ec3478dc505ea)))) (q (q (q (w 0x4543b2801b0fb6 0x1f0c225832b001a 0x5cc3d087cf0fda 0x1c00b8639004a) (w 0x400589df0a32 0x17e401582788017 0x126a006c001000e 0x3c4149800f04aa)) (q (w 0xa0200bc00101b2 0x4064401b8002 0x9600080ce8047 0x98a015c0010bf1) (w 0x40bb40338002 0xde00088f2806b 0x241a01cc0010df9 0x4172403b8002))) (q (q (w 0xfe0008942807b 0x2052020c00112e5 0x40df40438002 0x11e000836e808b) (w 0x136a024c00108fd 0x44b3404b8002 0x13e0008470809b 0x142013c001004d)) (q (w 0x406140518002 0x15600081b480a7 0x48202bc0010385 0x408040598002) (w 0x17600080a680b7 0x7a000c0010155 0xac02a82f310c2 0x18c0144061809e))))) (q (q (q (q (w 0x154006801f007a 0x17a006c04f0056 0x2a9c230401f85fa 0x170c2e2825f1556) (w 0x5fc14a828f1ab2 0x4ac00f8233038e 0x118a00fc2fd0972 0x373446284c51056)) (q (w 0x63c0e3823317f2 0xa617e817f031a 0x5c2e184e315a9 0x7c014828f1ab2) (w 0x13c015805505fa 0xe5c0068057027e 0x1f943fa80610f86 0x2c015802f0fb6))) (q (q (w 0xc426987f70aa2 0x1436c87f4801b 0x1f943ed802d0f66 0x134c3fb800b001a) (w 0x2cac3fa40058062 0x143f281ab0ff2 0x16018800b09a6 0x79c2e2825d0a35)) (q (w 0xbf446082ff1036 0x15ec31081891ad2 0x15f41bd8d68801b 0x360c5648386802f) (w 0x229a00fc88f08d2 0x247c010855b009a 0x79c00f84c9023e 0x28f427185a519da)))) (q (q (q (w 0x6ac31082fd1006 0x1843fa87c3072e 0x1f942a8847307ba 0x13c01387b30016) (w 0x1041eb8b50803f 0x60c46185d5008a 0x8602780070056 0x1fd41e2801f0fb5)) (q (w 0x1431c80310042 0x1fe200fc00b0fca 0x1ecc0038019001a 0x12c4a0400d804e) (w 0x2ce40be8335142e 0x2c01585550fca 0x42a010c0270f66 0xfc413800f0046))) (q (q (w 0x5c3e140239682 0x843ed81510046 0x7c00687f50aaa 0x143f280270f66) (w 0x16018800b0056 0x82a005c00b0fc9 0x200c51e82c505aa 0x57c00d400d856a)) (q (w 0x8d40c082bf036e 0x3617e800d056a 0x140436d80470e4d 0x74305853b01da) (w 0xc400583c50fb6 0x143f689df0fea 0x6e003805c802f 0x169c00680d91589)))))) (q (q (q (q (w 0x44012801b1486 0x2f140f384e30e4e 0x8a400b87f70c42 0x6ac17e87db0c16) (w 0x1fd43d98019078a 0x2c3f689df004e 0x1c0158031000a 0xa5c3e840058f42)) (q (w 0x10c02a800e8017 0x36002804f0056 0x32007c00500b6 0xc2bb800d802a) (w 0x1f6c0028059009e 0x1fd40c1800c8007 0x13c018800f0006 0x3e2001c00500b2))) (q (q (w 0x14c01e8037006a 0x183c01580431162 0xb5c6d0400d800a 0x630780510002) (w 0x12006c00d0fed 0x1ff2000c00d0002 0x1402487f3013a 0x1e003800b0006)) (q (w 0x1a000c0010fb5 0x14018838f0076 0xe3c01840078002 0xa7401c400b8002) (w 0x1fe400983270012 0x180c01880910016 0x1240198001000e 0x1ecc1958003000a)))) (w 0x4e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h56 h58 h59 h64 h76 h78 h79 h92 h108 h114 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u14 := (R (R (R Z3957 u56 56) u78 78) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613628 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1110 85),(R u37 Z1969 37),(R u121 Z3028 121)⟩,⟨(R (R Z298 u69 69) u78 78),Z1339,Z2213,Z3300⟩,⟨Z558,Z1566,(R u79 Z2415 79),Z3635⟩,⟨Z941,Z1785,(R u114 Z2675 114),Z4033⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1158 85),Z2011,(R u57 Z3106 57)⟩,⟨Z404,(R Z1391 u92 92),(R u101 Z2310 101),Z3323⟩,⟨(R u14 Z681 14),(R u79 Z1595 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3690⟩,⟨Z972,Z1818,Z2806,(R (R Z4061 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1206 u56 56),Z2064,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z476 14),Z1501,(R u14 Z2342 14),Z3446⟩,⟨Z777,Z1646,(R u114 Z2583 114),Z3824⟩,⟨Z1025,(R Z1870 u108 108),(R u57 Z2926 57),Z4107⟩⟩,⟨⟨(R u76 Z172 76),(R Z1256 u17 17),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z534 u12 12) u15 15),Z1527,(R Z2379 u78 78),Z3521⟩,⟨Z894,(R u114 Z1750 114),(R (R Z2618 u59 59) u179 179),Z3909⟩,⟨(R u21 Z1077 21),(R u37 Z1913 37),(R u121 Z2942 121),Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1129,(R u37 Z1974 37),(R u121 Z3038 121)⟩,⟨(R u79 Z334 79),Z1353,(R Z2220 u108 108),Z3309⟩,⟨(R (R u76 Z613 76) u108 108),(R Z1579 u15 15),Z2420,Z3644⟩,⟨Z945,Z1797,(R u114 Z2687 114),Z4040⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1168 85),Z2029,(R u57 Z3118 57)⟩,⟨(R u1 Z414 1),(R u21 Z1449 21),(R u101 Z2320 101),Z3328⟩,⟨(R u14 Z689 14),(R u79 Z1599 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3756⟩,⟨(R Z983 u81 81),Z1831,(R (R Z2829 u53 53) u56 56),Z4067⟩⟩,⟨⟨(R u65 Z127 65),Z1219,(R u57 Z2076 57),Z3200⟩,⟨(R u76 Z488 76),Z1507,Z2346,Z3489⟩,⟨Z797,(R Z1654 u92 92),(R u114 Z2590 114),Z3866⟩,⟨(R Z1037 u92 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2930 121),Z4114⟩⟩,⟨⟨Z179,(R u121 Z1274 121),(R Z2165 u108 108),Z3247⟩,⟨(R u79 (R u76 Z543 76) 79),Z1539,Z2387,Z3545⟩,⟨(R (R Z908 u17 17) u50 50),(R u114 Z1754 114),Z2639,Z3916⟩,⟨(R u21 Z1081 21),(R u101 Z1935 101),(R u121 Z2973 121),Z4139⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1140 21),(R u101 Z1987 101),Z3052⟩,⟨Z370,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2278 37),(R Z3315 u120 120)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1584,(R u79 Z2426 79),Z3651⟩,⟨(R Z957 u17 17),Z1801,(R Z2698 u120 120),Z4048⟩⟩,⟨⟨Z88,Z1180,Z2044,(R u121 Z3137 121)⟩,⟨(R u65 Z437 65),(R u21 Z1461 21),Z2330,Z3378⟩,⟨(R u79 Z751 79),Z1614,Z2485,Z3769⟩,⟨Z990,(R (R Z1844 u44 44) u164 164),Z2851,Z4072⟩⟩,⟨⟨Z139,(R Z1231 u120 120),(R u121 Z2100 121),Z3207⟩,⟨(R u76 Z500 76),Z1513,Z2356,Z3496⟩,⟨(R u79 (R u76 Z810 76) 79),(R Z1658 u92 92),Z2594,Z3871⟩,⟨(R u21 Z1044 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2934 121),Z4121⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2169 u108 108),Z3261⟩,⟨(R u76 Z547 76),(R Z1550 u78 78),Z2399,Z3560⟩,⟨Z923,(R u114 Z1758 114),Z2644,Z4019⟩,⟨(R Z1102 u150 150),(R u101 Z1939 101),(R u121 (R u114 Z2977 114) 121),Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1144 21),(R u101 Z1998 101),(R (R Z3102 u92 92) u108 108)⟩,⟨Z399,Z1384,(R u37 Z2291 37),Z3319⟩,⟨(R u79 Z660 79),Z1588,Z2435,Z3666⟩,⟨Z968,Z1811,(R u114 Z2797 114),Z4054⟩⟩,⟨⟨(R u1 Z102 1),Z1193,Z2055,Z3158⟩,⟨Z459,(R u85 Z1481 85),(R u14 Z2336 14),Z3427⟩,⟨(R u79 Z772 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3816⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z1865 u108 108),(R (R Z2856 u117 117) u120 120),Z4078⟩⟩,⟨⟨Z157,(R u57 Z1242 57),Z2117,Z3211⟩,⟨Z512,(R u14 Z1517 14),Z2367,Z3505⟩,⟨(R u76 Z820 76),Z1727,Z2610,Z3903⟩,⟨(R u85 Z1060 85),(R u37 Z1908 37),(R u121 Z2938 121),Z4126⟩⟩,⟨⟨Z190,(R Z1335 u92 92),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3293⟩,⟨Z554,Z1557,Z2411,Z3611⟩,⟨(R u114 Z928 114),Z1771,Z2655,Z4027⟩,⟨(R u85 Z1106 85),Z1958,(R u121 (R u114 Z2981 114) 121),(R (R Z4164 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1111 85),(R u37 Z1970 37),(R u121 Z3029 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R Z1340 u92 92),(R Z2217 u108 108),Z3302⟩,⟨(R u76 Z592 76),Z1571,Z2416,Z3639⟩,⟨Z942,(R Z1787 u33 33),(R u114 Z2676 114),Z4034⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1159 85),Z2016,(R u57 Z3111 57)⟩,⟨Z405,(R Z1392 u92 92),(R u101 Z2311 101),Z3325⟩,⟨(R u14 Z683 14),(R u79 Z1596 79),(R (R Z2457 u44 44) u176 176),Z3694⟩,⟨Z980,Z1819,Z2823,Z4062⟩⟩,⟨⟨(R u65 Z117 65),Z1213,(R u57 Z2067 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z477 14),(R u14 Z1503 14),Z2343,Z3470⟩,⟨(R u14 Z791 14),Z1647,(R u114 Z2586 114),Z3825⟩,⟨Z1031,(R u37 Z1873 37),(R u57 Z2927 57),(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨(R u76 Z175 76),(R u121 Z1265 121),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 (R u76 Z539 76) 79),Z1530,Z2382,Z3522⟩,⟨Z897,Z1751,(R (R Z2619 u59 59) u179 179),Z3911⟩,⟨(R u21 Z1078 21),(R u101 Z1932 101),(R u121 Z2943 121),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1130 21),(R Z1983 u167 167),(R u121 Z3039 121)⟩,⟨(R u79 Z335 79),Z1355,(R Z2221 u108 108),(R Z3311 u120 120)⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z1580,(R u79 Z2421 79),Z3645⟩,⟨Z946,Z1798,(R u114 Z2688 114),Z4041⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1169 85),(R Z2034 u56 56),(R u57 Z3124 57)⟩,⟨(R u1 Z420 1),(R u21 Z1452 21),(R u101 Z2322 101),Z3351⟩,⟨(R u14 Z690 14),Z1606,(R Z2482 u108 108),Z3757⟩,⟨(R Z985 u81 81),(R (R Z1839 u44 44) u164 164),(R (R Z2830 u53 53) u56 56),Z4068⟩⟩,⟨⟨(R u65 Z128 65),Z1220,(R u57 Z2080 57),Z3204⟩,⟨(R u76 Z489 76),(R u14 Z1510 14),(R u14 Z2347 14),Z3491⟩,⟨(R (R Z802 u12 12) u15 15),(R Z1655 u92 92),(R u114 Z2591 114),Z3867⟩,⟨(R Z1039 u92 92),(R u101 Z1889 101),(R u121 Z2931 121),Z4115⟩⟩,⟨⟨(R u76 Z181 76),(R u121 Z1277 121),(R Z2166 u108 108),Z3258⟩,⟨(R u79 (R u76 Z544 76) 79),Z1541,Z2388,Z3546⟩,⟨Z920,(R u114 Z1755 114),Z2641,Z3917⟩,⟨(R u21 Z1082 21),(R u101 Z1936 101),(R u121 (R u114 Z2974 114) 121),Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1141 21),(R u101 Z1995 101),(R Z3099 u108 108)⟩,⟨Z373,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2284 37),(R Z3316 u120 120)⟩,⟨Z618,(R u79 Z1585 79),(R u79 Z2427 79),Z3661⟩,⟨(R Z959 u17 17),Z1808,Z2753,Z4049⟩⟩,⟨⟨(R u1 Z90 1),Z1182,Z2046,(R u121 Z3138 121)⟩,⟨(R u65 Z440 65),(R u21 Z1462 21),Z2332,Z3384⟩,⟨(R u79 Z756 79),(R (R Z1627 u28 28) u160 160),(R Z2486 u108 108),Z3773⟩,⟨Z992,Z1845,Z2852,(R (R Z4075 u56 56) u120 120)⟩⟩,⟨⟨Z141,(R Z1232 u120 120),(R u121 Z2102 121),Z3208⟩,⟨(R u76 Z501 76),(R u14 Z1514 14),Z2358,Z3498⟩,⟨(R u79 Z811 79),Z1712,Z2600,Z3872⟩,⟨(R u21 Z1046 21),Z1905,(R u121 Z2935 121),Z4122⟩⟩,⟨⟨(R u76 Z185 76),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2170,Z3262⟩,⟨(R u76 Z548 76),(R Z1551 u78 78),(R Z2406 u15 15),Z3606⟩,⟨(R u114 Z924 114),(R Z1760 u97 97),Z2645,Z4022⟩,⟨(R u85 Z1103 85),(R u101 Z1940 101),(R u121 Z2978 121),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1154 u151 151),(R u101 Z1999 101),(R (R Z3103 u92 92) u108 108)⟩,⟨Z400,(R Z1388 u92 92),(R u37 Z2296 37),Z3320⟩,⟨(R (R Z669 u69 69) u78 78),(R u79 Z1589 79),Z2437,Z3668⟩,⟨Z969,(R Z1813 u97 97),(R u114 Z2798 114),Z4055⟩⟩,⟨⟨(R u1 Z103 1),Z1194,(R Z2058 u120 120),Z3178⟩,⟨(R u14 Z465 14),(R u85 Z1487 85),(R u14 Z2339 14),Z3428⟩,⟨(R u79 Z773 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 (R u114 Z2516 114) 121),Z3817⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z1866 u108 108),(R u57 Z2923 57),Z4103⟩⟩,⟨⟨Z160,(R u57 Z1245 57),Z2135,Z3227⟩,⟨Z528,Z1518,Z2369,Z3506⟩,⟨(R u76 Z821 76),(R (R Z1735 u33 33) u50 50),Z2613,Z3906⟩,⟨(R u85 Z1062 85),(R u37 Z1910 37),(R u121 Z2939 121),(R (R Z4129 u56 56) u120 120)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1336 u92 92),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3294⟩,⟨(R u79 Z555 79),Z1558,(R u79 Z2412 79),Z3612⟩,⟨(R u114 Z929 114),Z1773,Z2656,(R (R Z4030 u56 56) u120 120)⟩,⟨(R u85 Z1107 85),(R u37 Z1959 37),(R u121 Z2982 121),Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1112 85),(R u37 Z1971 37),(R u121 Z3036 121)⟩,⟨(R u79 Z331 79),Z1341,(R Z2218 u108 108),Z3303⟩,⟨(R u76 Z596 76),(R Z1574 u15 15),(R u79 Z2417 79),Z3641⟩,⟨Z943,(R Z1788 u33 33),(R u114 Z2677 114),Z4035⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1166 85),Z2022,(R u57 Z3112 57)⟩,⟨Z406,Z1393,(R u101 Z2316 101),Z3326⟩,⟨(R u14 Z684 14),Z1597,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3752⟩,⟨Z981,Z1822,Z2824,Z4063⟩⟩,⟨⟨(R u65 Z118 65),Z1214,(R u57 Z2070 57),Z3198⟩,⟨(R u14 Z478 14),Z1504,(R u14 Z2344 14),Z3471⟩,⟨(R u14 Z792 14),Z1648,(R u114 Z2588 114),Z3854⟩,⟨Z1034,(R u37 Z1875 37),(R u57 Z2928 57),Z4112⟩⟩,⟨⟨(R u76 Z176 76),(R u121 Z1268 121),Z2150,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z541 76),Z1533,Z2383,Z3524⟩,⟨Z900,(R u114 Z1752 114),Z2626,(R (R Z3914 u56 56) u120 120)⟩,⟨(R u21 Z1079 21),(R u101 Z1933 101),(R u121 Z2944 121),(R (R Z4137 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1131 21),(R u101 Z1985 101),(R u121 Z3040 121)⟩,⟨(R u79 Z344 79),Z1358,Z2222,(R Z3312 u120 120)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u79 Z1582 79),(R u79 Z2424 79),Z3647⟩,⟨Z954,Z1799,(R u114 Z2689 114),Z4043⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1170 85),(R Z2035 u56 56),(R Z3129 u53 53)⟩,⟨(R Z429 u137 137),(R u21 Z1456 21),Z2325,Z3352⟩,⟨(R (R u14 Z692 14) u142 142),Z1608,(R Z2483 u108 108),Z3765⟩,⟨(R Z988 u81 81),(R (R Z1842 u44 44) u164 164),Z2849,Z4069⟩⟩,⟨⟨(R u65 Z129 65),Z1222,(R u121 Z2093 121),Z3205⟩,⟨Z495,Z1511,(R u14 Z2348 14),Z3493⟩,⟨(R u79 (R u76 Z808 76) 79),Z1656,(R u114 Z2592 114),Z3868⟩,⟨(R Z1040 u92 92),(R u101 Z1891 101),(R u121 Z2932 121),Z4117⟩⟩,⟨⟨(R u76 Z182 76),Z1288,(R Z2167 u108 108),Z3259⟩,⟨(R u79 (R u76 Z545 76) 79),Z1544,Z2390,Z3557⟩,⟨Z921,Z1756,Z2642,Z4017⟩,⟨(R u21 Z1083 21),(R u101 Z1937 101),(R u121 Z2975 121),(R (R Z4150 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1142 21),(R u101 Z1996 101),(R Z3100 u92 92)⟩,⟨(R Z376 u136 136),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2287 37),Z3317⟩,⟨(R (R Z644 u5 5) u15 15),Z1586,(R u79 Z2428 79),Z3663⟩,⟨(R Z962 u17 17),Z1809,(R (R (R Z2776 u50 50) u53 53) u56 56),Z4050⟩⟩,⟨⟨(R u1 Z91 1),Z1187,Z2048,(R u121 Z3143 121)⟩,⟨(R u65 Z446 65),(R u21 Z1467 21),(R u14 Z2333 14),Z3385⟩,⟨(R u79 Z760 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2487 u108 108),Z3774⟩,⟨Z995,Z1850,(R (R Z2853 u117 117) u120 120),Z4076⟩⟩,⟨⟨Z148,Z1235,(R u121 Z2106 121),Z3209⟩,⟨Z505,Z1515,Z2361,Z3500⟩,⟨(R u79 Z812 79),Z1723,Z2606,Z3901⟩,⟨(R u21 Z1050 21),(R u37 Z1906 37),(R u121 Z2936 121),Z4123⟩⟩,⟨⟨Z186,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2183,Z3263⟩,⟨(R u79 Z550 79),Z1553,(R Z2408 u15 15),Z3608⟩,⟨(R u114 Z925 114),Z1765,Z2646,Z4024⟩,⟨(R u85 Z1104 85),(R u101 Z1941 101),(R u121 Z2979 121),(R (R Z4162 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1156 85),(R u101 Z2000 101),(R (R Z3104 u92 92) u108 108)⟩,⟨Z401,(R Z1389 u92 92),(R Z2299 u173 173),Z3321⟩,⟨(R u14 Z674 14),(R u79 Z1591 79),Z2439,Z3670⟩,⟨Z970,(R Z1814 u97 97),Z2799,Z4056⟩⟩,⟨⟨(R u1 Z104 1),Z1196,(R Z2060 u120 120),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z466 14),Z1496,Z2340,Z3430⟩,⟨(R u79 Z775 79),Z1634,(R u114 Z2579 114),Z3820⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z1868 u108 108),(R u57 Z2924 57),Z4104⟩⟩,⟨⟨(R Z162 u12 12),(R u57 Z1248 57),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3231⟩,⟨Z532,(R u14 Z1519 14),Z2372,Z3517⟩,⟨(R u76 Z822 76),(R (R Z1737 u33 33) u50 50),(R (R Z2615 u59 59) u179 179),Z3907⟩,⟨(R u85 Z1066 85),(R u37 Z1911 37),(R u121 Z2940 121),Z4130⟩⟩,⟨⟨Z285,(R Z1337 u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3296⟩,⟨(R u79 Z556 79),Z1560,Z2413,Z3613⟩,⟨(R Z930 u81 81),Z1774,Z2657,Z4031⟩,⟨(R u85 Z1108 85),(R u37 Z1960 37),(R u121 Z3026 121),Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1128,(R u37 Z1972 37),(R u121 Z3037 121)⟩,⟨Z332,Z1352,(R Z2219 u108 108),Z3306⟩,⟨(R (R u76 Z612 76) u92 92),(R Z1577 u15 15),(R u79 Z2418 79),Z3642⟩,⟨Z944,Z1796,Z2683,Z4038⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1167 85),Z2026,(R u57 Z3117 57)⟩,⟨(R u1 Z408 1),Z1447,(R u101 Z2317 101),Z3327⟩,⟨(R u14 Z687 14),(R u79 Z1598 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3754⟩,⟨Z982,Z1824,(R (R Z2827 u53 53) u56 56),Z4064⟩⟩,⟨⟨(R u65 Z126 65),Z1216,(R u57 Z2074 57),Z3199⟩,⟨Z479,(R u14 Z1506 14),(R u14 Z2345 14),Z3488⟩,⟨(R u14 Z793 14),(R Z1653 u92 92),(R u114 Z2589 114),Z3865⟩,⟨(R Z1036 u92 92),(R u37 Z1879 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4113⟩⟩,⟨⟨(R u76 Z178 76),(R u121 Z1271 121),(R Z2164 u108 108),Z3245⟩,⟨(R u76 Z542 76),Z1537,Z2385,Z3525⟩,⟨(R (R Z906 u17 17) u50 50),Z1753,Z2630,Z3915⟩,⟨(R u21 Z1080 21),(R u101 Z1934 101),(R u121 Z2945 121),Z4138⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1133 21),(R u101 Z1986 101),(R u121 Z3041 121)⟩,⟨(R Z349 u69 69),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2276,(R Z3314 u120 120)⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1583,Z2425,Z3649⟩,⟨Z956,Z1800,Z2693,(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨Z87,(R u85 Z1171 85),Z2042,(R u121 Z3132 121)⟩,⟨(R u65 Z434 65),(R u21 Z1458 21),Z2329,Z3359⟩,⟨(R (R u14 Z695 14) u142 142),Z1609,(R Z2484 u108 108),Z3767⟩,⟨Z989,(R (R Z1843 u44 44) u164 164),Z2850,Z4070⟩⟩,⟨⟨(R u65 Z130 65),Z1225,(R u121 Z2096 121),Z3206⟩,⟨(R u76 Z499 76),(R u14 Z1512 14),(R u14 Z2349 14),Z3495⟩,⟨(R u79 (R u76 Z809 76) 79),(R Z1657 u92 92),(R u114 Z2593 114),Z3870⟩,⟨(R Z1041 u92 92),(R u101 Z1895 101),(R u121 Z2933 121),(R (R Z4120 u56 56) u120 120)⟩⟩,⟨⟨Z183,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2168,Z3260⟩,⟨(R u76 Z546 76),(R Z1547 u78 78),Z2394,Z3559⟩,⟨(R u114 Z922 114),(R u114 Z1757 114),Z2643,Z4018⟩,⟨(R u21 Z1085 21),(R u101 Z1938 101),(R u121 Z2976 121),Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1143 21),(R u101 Z1997 101),(R (R Z3101 u92 92) u108 108)⟩,⟨(R Z377 u136 136),Z1381,(R u37 Z2290 37),Z3318⟩,⟨(R u79 Z657 79),(R u79 Z1587 79),Z2429,Z3665⟩,⟨Z967,Z1810,(R u114 Z2796 114),Z4053⟩⟩,⟨⟨(R u1 Z92 1),Z1188,Z2052,(R u121 Z3144 121)⟩,⟨(R u65 Z450 65),(R u85 Z1475 85),Z2335,Z3424⟩,⟨(R u79 Z771 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2488,Z3810⟩,⟨(R (R Z1011 u28 28) u148 148),Z1854,(R (R Z2855 u117 117) u120 120),Z4077⟩⟩,⟨⟨Z151,(R u57 Z1239 57),(R Z2112 u97 97),Z3210⟩,⟨(R Z510 u78 78),(R u14 Z1516 14),Z2366,Z3501⟩,⟨(R u79 Z813 79),Z1725,Z2607,Z3902⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1907 37),(R u121 Z2937 121),Z4124⟩⟩,⟨⟨(R u76 Z187 76),Z1331,Z2188,Z3291⟩,⟨(R u79 Z551 79),Z1554,Z2409,Z3610⟩,⟨(R u114 Z927 114),Z1770,Z2647,Z4025⟩,⟨(R u85 Z1105 85),Z1957,(R u121 (R u114 Z2980 114) 121),(R (R Z4163 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1157 85),Z2009,Z3105⟩,⟨Z403,(R Z1390 u92 92),(R u101 Z2304 101),Z3322⟩,⟨(R u14 Z677 14),Z1592,Z2444,Z3689⟩,⟨Z971,(R Z1817 u97 97),(R (R Z2803 u117 117) u120 120),Z4058⟩⟩,⟨⟨(R u65 Z115 65),Z1199,(R Z2061 u120 120),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z469,Z1500,Z2341,Z3445⟩,⟨(R u79 Z776 79),Z1636,(R u114 Z2580 114),Z3823⟩,⟨Z1021,(R Z1869 u108 108),(R u57 Z2925 57),Z4105⟩⟩,⟨⟨(R Z163 u12 12),(R u57 Z1251 57),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z533 u12 12) u15 15),(R u14 Z1520 14),(R Z2377 u78 78),Z3519⟩,⟨Z883,Z1749,(R (R Z2616 u59 59) u179 179),Z3908⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1912 37),(R u121 Z2941 121),Z4131⟩⟩,⟨⟨Z289,(R Z1338 u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3297⟩,⟨(R u79 Z557 79),Z1562,Z2414,Z3632⟩,⟨Z936,Z1782,Z2667,Z4032⟩,⟨(R u85 Z1109 85),(R u37 Z1961 37),(R u121 Z3027 121),Z4167⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
