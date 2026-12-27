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
private def s2613628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 57349) (lf 57349)) (lf 12684992677) (lf 181425459019852) (lf 1957999)) (node (node (lf 1207006484530044932) (lf 136351656640566) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 12550824083) (lf 123709085556881) (lf 16577781975)) (node (lf 14429905047) (lf 106115557138605) (lf 68725987057749) (lf 141304358969537)) (node (lf 30239724216359) (lf 1459208065542299652) (lf 1892579) (lf 3162411))) (node (node (node (lf 11074084997) (lf 98965710602256) (lf 11074084997) (lf 11074084997)) (lf 4058562945784431820814) (lf 15906513101) (lf 7449976913)) (node (node (lf 2951695242168969052172) (lf 138551887888456) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1098981675319459988) (lf 14698569875) (lf 8255135803)) (node (lf 155035032051730) (lf 11732696719620923932718) (lf 1135028616763703500) (lf 3252619)) (node (lf 127004935774343) (lf 43435608825863) (lf 56631493189671) (lf 3211583))) (node (node (node (lf 9597689991) (lf 1736788) (lf 9597689991) (lf 9597689991)) (lf 4362477615) (lf 7449862223) (lf 2056437)) (node (node (lf 10403094675) (lf 136354877866086) (lf 10403094675) (lf 10403094675)) (lf 1107989974220062870) (lf 47834326425623) (lf 68726725247036)) (node (lf 53330676293649) (lf 140200551833775) (lf 140202833862871) (lf 3227925)) (node (lf 468400752277356552) (lf 127008023109831) (lf 1908841) (lf 3293511))) (node (node (node (lf 9740205138888510980100) (lf 138549740404776) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 106114751766673) (lf 5436465225) (lf 2040053)) (node (lf 14295670933) (lf 1548349) (lf 8255152219) (lf 69827176546366)) (node (lf 29139809902597) (lf 141300197744817) (lf 53332689952801) (lf 3244321)) (node (lf 1532079) (lf 468414498119122952) (lf 128108608430249) (lf 3211615)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (lf 15906349229) (lf 14631420108) (lf 8523735119)) (node (node (lf 9731956871) (lf 116561118134336) (lf 9731956871) (lf 9731956871)) (lf 33538661720085) (lf 1008921229322190992) (lf 1153058410315284712)) (node (lf 14429642887) (lf 864795044787683500) (lf 12839492374438441861196) (lf 141304224555201)) (node (lf 56628540153895) (lf 112713432342661) (lf 15637979301) (lf 3309867))) (node (node (node (lf 13221601413) (lf 116557896908816) (lf 13221601413) (lf 13221601413)) (lf 16040468655) (lf 13758931085) (lf 60480388137008)) (node (node (lf 7674638256168252850316) (lf 126458065109076) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 30239992635415) (lf 50583239802900) (lf 16980598971)) (node (lf 14698373275) (lf 12953575611) (lf 53332690001999) (lf 3326211)) (node (lf 127005875298439) (lf 56630687948871) (lf 468430992672604198) (lf 3326271))) (node (node (node (lf 11208351879) (lf 2031736) (lf 11208351879) (lf 11208351879)) (lf 3288703017) (lf 14027448519) (lf 2056439)) (node (node (lf 14161240211) (lf 139654620758136) (lf 14161240211) (lf 14161240211)) (lf 4094124083) (lf 47834259308566) (lf 139104127525053)) (node (lf 1319057) (lf 1581121) (lf 17114603743) (lf 3211543)) (node (lf 792726454291169416) (lf 1035945575865450695) (lf 66527500755017) (lf 3244363))) (node (node (node (lf 13490004103) (lf 109963242962996) (lf 13490004103) (lf 13490004103)) (lf 1466419) (lf 5436448841) (lf 16980549845)) (node (lf 47832446984211) (lf 35738221977645) (lf 14967087323) (lf 141304358887615)) (node (lf 1315079681447600132) (lf 141300197728417) (lf 53332622835744) (lf 3178789)) (node (lf 4094042157) (lf 128107132035271) (lf 136904835670185) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (lf 3288719399) (lf 7315529805) (lf 13503584176538181550126)) (node (node (lf 11745222791) (lf 136352327729216) (lf 11745222791) (lf 11745222791)) (lf 32988905898004) (lf 5704933395) (lf 140754200477928)) (node (lf 10805764233) (lf 69823350956091) (lf 139103322218715) (lf 1157564759124213952)) (node (lf 10846928735012546469894) (lf 14295867589) (lf 1062977070576468132) (lf 3277107))) (node (node (node (lf 7231862348606289805445) (lf 136349106503696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226767) (lf 8707854109071898083468) (lf 1007715)) (node (node (lf 1543675923) (lf 123159664394326) (lf 1543675923) (lf 1543675923)) (lf 30239925518358) (lf 1098999269653364932) (lf 68727732019293)) (node (lf 14966841505) (lf 140200686117047) (lf 69825364418639) (lf 3293449)) (node (lf 1384489) (lf 12027736546106405347334) (lf 128108608413863) (lf 3227973))) (node (node (node (lf 13356032135) (lf 100066832859176) (lf 13356032135) (lf 13356032135)) (lf 4362477609) (lf 14966972615) (lf 2056419)) (node (lf 46732801122309) (lf 8254906427) (lf 999917328870719638) (lf 9445872513899808129212)) (node (lf 15100813457) (lf 35738221944865) (lf 140202699579599) (lf 3326231)) (node (lf 1044931881915957384) (lf 1035945575865442438) (lf 8121032745) (lf 3178833))) (node (node (node (lf 110510650499205) (lf 138550545711156) (lf 110510650499205) (lf 110510650499205)) (lf 3959873587) (lf 5436416017) (lf 16443416757)) (node (lf 1237139) (lf 11658630518499585720364) (lf 14967070875) (lf 9445881521099733975230)) (node (lf 99517145063557) (lf 9445602264933595480224) (lf 1153045214564942032) (lf 3309861)) (node (lf 7315234853) (lf 936859236700815496) (lf 8389500973) (lf 3228003)))) (node (node (node (node (lf 2483200005) (lf 3309947) (lf 2483200005) (lf 2483200005)) (lf 3154436111) (lf 7315628109) (lf 140203773255855)) (node (node (lf 26940249612297) (lf 117661166649416) (lf 26940249612297) (lf 26940249612297)) (lf 1098981675319574692) (lf 14698586323) (lf 8389615707)) (node (lf 10738647188) (lf 69823216705591) (lf 139103322218701) (lf 3187075)) (node (lf 96218610196615) (lf 954875284611965060) (lf 1892455) (lf 3244349))) (node (node (node (lf 4764803079) (lf 1474612) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 7449747535) (lf 811059)) (node (node (lf 3422740499) (lf 126458870415456) (lf 3422740499) (lf 3422740499)) (lf 855784546461073558) (lf 9003002017000365523092) (lf 68727664902236)) (node (lf 999903581619568782) (lf 12819325111) (lf 123710025195735) (lf 3211535)) (node (lf 26940786647049) (lf 113812943986823) (lf 8781695141208057757862) (lf 3162439))) (node (node (node (lf 40134925950983) (lf 117659019165736) (lf 40134925950983) (lf 40134925950983)) (lf 106114751783081) (lf 16040714383) (lf 1859763)) (node (lf 14295408787) (lf 12685107355) (lf 9076798001593970114710) (lf 69827243663455)) (node (lf 15101075617) (lf 35738289045536) (lf 9371954918371161194702) (lf 3293467)) (node (lf 483375) (lf 44535120453641) (lf 15638257865) (lf 3244381))) (node (node (node (lf 11342585993) (lf 116560447045686) (lf 11342585993) (lf 11342585993)) (lf 12550840499) (lf 114912858284177) (lf 16712130743)) (node (lf 1499287) (lf 11658900736126696718380) (lf 53332555817045) (lf 141304359002361)) (node (lf 11611185285) (lf 46734412161093) (lf 1153045214564843680) (lf 3227943)) (node (lf 11879686309) (lf 1044949476249731208) (lf 16980484269) (lf 3195245))))) (node (node (node (node (node (lf 155653) (lf 3162479) (lf 155653) (lf 155653)) (lf 11611185293) (lf 1695949) (lf 8523735143)) (node (node (lf 95117487743109) (lf 138550679928886) (lf 95117487743109) (lf 95117487743109)) (lf 1482805) (lf 123709085524113) (lf 16577781943)) (node (lf 14429642899) (lf 139101174472885) (lf 68725987057741) (lf 141304358772929)) (node (lf 25841275035655) (lf 1459212463857246212) (lf 15235326117) (lf 3195179))) (node (node (node (lf 13221568645) (lf 100065222246416) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 14027432077) (lf 7449976881)) (node (node (lf 114910844690577) (lf 139651399532616) (lf 114910844690577) (lf 114910844690577)) (lf 1499191) (lf 1744981) (lf 13946306041455445753914)) (node (lf 155037179535378) (lf 11732696719620923899950) (lf 1826911) (lf 3260675)) (node (lf 100617059360903) (lf 56630687899719) (lf 61029808136231) (lf 3244351))) (node (node (node (lf 10134560903) (lf 1753174) (lf 10134560903) (lf 10134560903)) (lf 3288719377) (lf 6375989263) (lf 2007267)) (node (node (lf 12013707411) (lf 138553901154406) (lf 12013707411) (lf 12013707411)) (lf 9076653868811560468630) (lf 52232641372183) (lf 141304224653533)) (node (lf 158333969637392) (lf 17114325175) (lf 15101321431) (lf 3277077)) (node (lf 128104447402121) (lf 118211393151111) (lf 8121032807) (lf 3342663))) (node (node (node (lf 9740205152082650513412) (lf 139649252048936) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 106114751733905) (lf 6510223439) (lf 16712114389)) (node (lf 117110136283269) (lf 35738222026805) (lf 6376087635) (lf 69827176415294)) (node (lf 29140078338053) (lf 141300197744801) (lf 53332555735073) (lf 3277089)) (node (lf 12483674284) (lf 468418346611163144) (lf 16712016073) (lf 3244383)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (lf 15906218125) (lf 1679437) (lf 8523735087)) (node (node (lf 96216999387271) (lf 117660629778496) (lf 96216999387271) (lf 96216999387271)) (lf 32988906012708) (lf 1728595) (lf 1153058410315284712)) (node (lf 14429905047) (lf 1135012671898730668) (lf 12839492372788973043788) (lf 141303956119745)) (node (lf 56627600613383) (lf 14295834821) (lf 15906414757) (lf 3326251))) (node (node (node (lf 11074183301) (lf 117657408552976) (lf 11074183301) (lf 11074183301)) (lf 12819226791) (lf 15906611405) (lf 495455339618631728)) (node (node (lf 7674638256168252850312) (lf 136353669906516) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 34638307581975) (lf 46734747664404) (lf 17114816731)) (node (lf 119859250946194) (lf 140200686117051) (lf 69825498701911) (lf 3350935)) (node (lf 819750800968704134) (lf 56630151012359) (lf 495453140528185382) (lf 3350935))) (node (node (node (lf 13355835527) (lf 2064508) (lf 13355835527) (lf 13355835527)) (lf 35737416605713) (lf 14966989007) (lf 2023651)) (node (node (lf 7748434236364146507923) (lf 139654889193596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8254890043) (lf 51682885550102) (lf 9445872513900345131228)) (node (lf 1581217) (lf 35738356260913) (lf 140202699612375) (lf 3227927)) (node (lf 1044931881915957412) (lf 963883583378350214) (lf 66527500754985) (lf 3260747))) (node (node (node (lf 110512261111943) (lf 123157382692916) (lf 110512261111943) (lf 110512261111943)) (lf 3691421747) (lf 6510223437) (lf 16980549813)) (node (lf 47832446984199) (lf 68723839311925) (lf 16846135515) (lf 141304358756543)) (node (lf 99517413531813) (lf 869299194305052832) (lf 53332488618016) (lf 3195173)) (node (lf 7315267629) (lf 128106595147913) (lf 1117020816129196200) (lf 3342687)))) (node (node (node (node (lf 1409359877) (lf 3195259) (lf 1409359877) (lf 1409359877)) (lf 4228259887) (lf 6241755205) (lf 140203773452495)) (node (node (lf 13892706439) (lf 138551351017536) (lf 13892706439) (lf 13892706439)) (lf 103915996995749) (lf 6107619411) (lf 140754200461544)) (node (lf 10805747849) (lf 35738356211759) (lf 139103053766869) (lf 1157564758855778496)) (node (lf 10847144907794660253702) (lf 117111747289221) (lf 1099005867595432100) (lf 3309875))) (node (node (node (lf 1105927) (lf 138548129792016) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 1695823) (lf 1007699)) (node (node (lf 3422724115) (lf 126458199326806) (lf 3422724115) (lf 3422724115)) (lf 34088551759894) (lf 990909030104334484) (lf 68727732019261)) (node (lf 855771900466610318) (lf 12953575599) (lf 12913153249393756520526) (lf 3326217)) (node (lf 26940786663461) (lf 12027736550504854511622) (lf 131407143297191) (lf 3260741))) (node (node (node (lf 7305658333200028598407) (lf 105564391079976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288670225) (lf 16040714439) (lf 2056403)) (node (lf 1243022085866012676) (lf 4501284810151336230938) (lf 1108007568553951382) (lf 9335178535360133824700)) (node (lf 15101075617) (lf 35738289143856) (lf 14967038159) (lf 3162395)) (node (lf 1044931881915941000) (lf 1646665) (lf 7047028777) (lf 3211601))) (node (node (node (lf 11342520453) (lf 139650057355316) (lf 11342520453) (lf 11342520453)) (lf 3691405331) (lf 6510223377) (lf 17114800375)) (node (lf 12282159251) (lf 11658900736126696767540) (lf 14698569883) (lf 9445881521099197104318)) (node (lf 12148088997) (lf 1153027620231053472) (lf 1013431976714698912) (lf 3326245)) (node (lf 4094009357) (lf 8560226109437932765320) (lf 7315497005) (lf 3309923)))) (node (node (node (node (lf 4630683653) (lf 3342715) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 6241755149) (lf 139654017630414)) (node (node (lf 44532435656713) (lf 123158724870216) (lf 44532435656713) (lf 44532435656713)) (lf 1098981675319574676) (lf 14295916691) (lf 8389615675)) (node (lf 10067542152) (lf 69823216672815) (lf 139103053717709) (lf 3195139)) (node (lf 127005338443943) (lf 1630279) (lf 61029942616135) (lf 3277117))) (node (node (node (lf 2617434119) (lf 1490998) (lf 2617434119) (lf 2617434119)) (lf 35737416622121) (lf 6375989319) (lf 679987)) (node (node (lf 5570224147) (lf 136354475212896) (lf 5570224147) (lf 5570224147)) (lf 1107989974220161190) (lf 1098999269653250196) (lf 68727664902204)) (node (lf 999903581619536014) (lf 140200551866551) (lf 140202833862875) (lf 3244303)) (node (lf 468400752277372964) (lf 127008023060679) (lf 9076843046387410583718) (lf 3211591))) (node (node (node (lf 40134925950981) (lf 123156577386536) (lf 40134925950981) (lf 40134925950981)) (lf 106114751783057) (lf 8781650092566125265038) (lf 1728691)) (node (lf 117110136283283) (lf 12819325083) (lf 1794139) (lf 69827243532351)) (node (lf 123708011454609) (lf 35738154827808) (lf 1843297) (lf 3326235)) (node (lf 163831125229612) (lf 44535120437257) (lf 15638257833) (lf 3277149))) (node (node (node (lf 13490069641) (lf 117659958689846) (lf 13490069641) (lf 13490069641)) (lf 12148170899) (lf 123709085573265) (lf 17114783975)) (node (lf 1761431) (lf 106115557187765) (lf 68725987057755) (lf 141304359002337)) (node (lf 12148056197) (lf 42336097181701) (lf 1153045214430625952) (lf 3260711)) (node (lf 12685025453) (lf 647245) (lf 15906480301) (lf 3244397))))) (node (node (node (node (node (lf 155655) (lf 3211631) (lf 155655) (lf 155655)) (lf 15906218149) (lf 1794253) (lf 7449927759)) (node (node (lf 112161729912964) (lf 139650191573046) (lf 112161729912964) (lf 112161729912964)) (lf 33538661834773) (lf 1008921229322191048) (lf 16577650871)) (node (lf 118209782145171) (lf 139101174472877) (lf 68725718556749) (lf 141304224751841)) (node (lf 56628003282983) (lf 117111747322053) (lf 15906709701) (lf 3244331))) (node (node (node (lf 10000375941) (lf 105562780467216) (lf 10000375941) (lf 10000375941)) (lf 12819243183) (lf 14832738501) (lf 7315529777)) (node (node (lf 6493974569610265067656) (lf 117661971955796) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 34638307680295) (lf 51132995510293) (lf 17114833147)) (node (lf 155037179789339) (lf 11732696719070832541742) (lf 53332690034775) (lf 3293443)) (node (lf 127005875364007) (lf 47833655336967) (lf 495453140528414790) (lf 3277119))) (node (node (node (lf 11208302727) (lf 1835104) (lf 11208302727) (lf 11208302727)) (lf 35737416605737) (lf 7449731087) (lf 2007251)) (node (node (lf 14161191059) (lf 139653412798566) (lf 14161191059) (lf 14161191059)) (lf 1531963) (lf 51682885648454) (lf 141304224653501)) (node (lf 158336117121040) (lf 17114325167) (lf 140202833862863) (lf 3293461)) (node (lf 128104447385737) (lf 127007486173319) (lf 7047274569) (lf 3162443))) (node (node (node (lf 9731907719) (lf 100067638165556) (lf 9731907719) (lf 9731907719)) (lf 864788446912544936) (lf 53331750412305) (lf 16712114357)) (node (lf 954862087049461892) (lf 68723839311931) (lf 8255168603) (lf 69826371108926)) (node (lf 1315075283132653572) (lf 106115557105825) (lf 53332622934096) (lf 3293473)) (node (lf 1417261) (lf 468418346611146760) (lf 16712016041) (lf 3277151)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (lf 8707709976289488437388) (lf 5436448837) (lf 69826438291535)) (node (node (lf 11745239183) (lf 123158187999296) (lf 11745239183) (lf 11745239183)) (lf 32988906012692) (lf 5839167571) (lf 140754200477940)) (node (lf 118209782145159) (lf 1564735) (lf 12839492374438441812044) (lf 1157564759124410592)) (node (lf 56628540203047) (lf 117111478853765) (lf 1099008067021586628) (lf 3178801))) (node (node (node (lf 13221666949) (lf 123154966773776) (lf 13221666949) (lf 13221666949)) (lf 11745419407) (lf 14832738445) (lf 60480119504944)) (node (node (lf 7674638256168252833928) (lf 138552693194836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34088551858214) (lf 50583239688212) (lf 17114816699)) (node (lf 10805797015) (lf 106115691372719) (lf 69825498701903) (lf 3178761)) (node (lf 1035923583082487942) (lf 56630687883271) (lf 131407277777095) (lf 3178821))) (node (node (node (lf 11208417415) (lf 2080894) (lf 11208417415) (lf 11208417415)) (lf 4362477613) (lf 16040730831) (lf 2023635)) (node (lf 1220629) (lf 4228341811) (lf 423386199232135190) (lf 9445872513900345131196)) (node (lf 1843361) (lf 35738356260897) (lf 14967070935) (lf 3277079)) (node (lf 8560081976655523119240) (lf 1035941177416278150) (lf 57731273269289) (lf 3293515))) (node (node (node (lf 9731907717) (lf 126455917625396) (lf 9731907717) (lf 9731907717)) (lf 3959857203) (lf 6510223433) (lf 2007253)) (node (lf 1252030384766599174) (lf 68723839311917) (lf 14832853147) (lf 9445881521099734106334)) (node (lf 95119098552453) (lf 1153027620231151792) (lf 141302345490593) (lf 3227941)) (node (lf 4094009381) (lf 128106595131529) (lf 1941613) (lf 3162467)))) (node (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (lf 7449485359) (lf 7315497029) (lf 140203773452463)) (node (node (lf 927837190414786694) (lf 139650862661696) (lf 927837190414786694) (lf 927837190414786694)) (lf 103915996881045) (lf 5839151123) (lf 2056315)) (node (lf 87970997764232) (lf 69823350956087) (lf 123709890928845) (lf 1157563659344150720)) (node (lf 10847144912193109417990) (lf 13758931077) (lf 1099008066618687652) (lf 3178813))) (node (node (node (lf 1543577607) (lf 139647641436176) (lf 1543577607) (lf 1543577607)) (lf 16040452239) (lf 5436465223) (lf 1007667)) (node (node (lf 5570207763) (lf 136353804124246) (lf 5570207763) (lf 5570207763)) (lf 100617327796375) (lf 1098999269653364884) (lf 68727731888189)) (node (lf 999887088542466190) (lf 140200686117039) (lf 12913288357932669026382) (lf 3178765)) (node (lf 22542605918217) (lf 118211393167559) (lf 9076870068535266394310) (lf 3293509))) (node (node (node (lf 1122313) (lf 109962437656616) (lf 1122313) (lf 1122313)) (lf 4362477585) (lf 13893165199) (lf 2056371)) (node (lf 1243039678052057092) (lf 12819341499) (lf 1108003719927611542) (lf 9445872510601273245884)) (node (lf 12953329809) (lf 35738289143840) (lf 17114587351) (lf 3244315)) (node (lf 385069) (lf 44535120453701) (lf 66527500509225) (lf 3342673))) (node (node (node (lf 13490004101) (lf 105565330604086) (lf 13490004101) (lf 13490004101)) (lf 11289668611578937106450) (lf 101553310987325458780586000) (lf 16712130791)) (node (lf 14429642899) (lf 11658900736126696767532) (lf 9224371956933029675162) (lf 9445881518900173848766)) (node (lf 11342749829) (lf 1153027620096835744) (lf 1153045214564941984) (lf 3162407)) (node (lf 7315365933) (lf 1044945627757707400) (lf 1639378441399271468) (lf 3342691)))) (node (node (node (node (lf 4630814725) (lf 1179664) (lf 4630814725) (lf 4630814725)) (lf 4228243471) (lf 14027432133) (lf 131407076245678)) (node (node (lf 44533509529617) (lf 126457259802696) (lf 44533509529617) (lf 44533509529617)) (lf 1098977826827436180) (lf 14698602707) (lf 8523833435)) (node (lf 10738647176) (lf 11732417495893935570990) (lf 1008927827197329612) (lf 3219847)) (node (lf 100616656707719) (lf 47834058006599) (lf 61029808365639) (lf 3326269))) (node (node (node (lf 4764917767) (lf 1572928) (lf 4764917767) (lf 4764917767)) (lf 26941189333009) (lf 7449731143) (lf 67076786634802)) (node (node (lf 3025491222364862709779) (lf 138553498501216) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1107989974220161174) (lf 1761367) (lf 68727664771132)) (node (lf 999903581216882830) (lf 17114325179) (lf 15101321435) (lf 3178773)) (node (lf 468396903785332744) (lf 118210990497927) (lf 9076870068535266164902) (lf 3227975))) (node (node (node (lf 40134926016521) (lf 126455112319016) (lf 40134926016521) (lf 40134926016521)) (lf 106114751766697) (lf 1712209) (lf 9224480056518695862450)) (node (lf 12147925125) (lf 12550824091) (lf 6376104027) (lf 69826438225983)) (node (lf 1351717) (lf 106115691421873) (lf 53332690051153) (lf 3178785)) (node (lf 1433773) (lf 468418346611163204) (lf 136904835915977) (lf 3293533))) (node (node (node (lf 13490266249) (lf 123157516910646) (lf 13490266249) (lf 13490266249)) (lf 12550856883) (lf 123709085556937) (lf 17114783959)) (node (lf 12282159239) (lf 139101174472891) (lf 68725718605909) (lf 141304359002305)) (node (lf 810742502202318980) (lf 46734143692805) (lf 1859683) (lf 3309863)) (node (lf 11879686285) (lf 745549) (lf 139104127393965) (lf 3260781))))) (node (node (node (node (node (lf 141838207991812) (lf 3244399) (lf 141838207991812) (lf 141838207991812)) (lf 12684992653) (lf 1794255) (lf 7449927727)) (node (node (lf 1216014783430647814) (lf 109964048269376) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 29140480991253) (lf 941365585509941392) (lf 2039929)) (node (lf 12282159239) (lf 139100905971885) (lf 12839366271999406669900) (lf 141304224751809)) (node (lf 30239321546759) (lf 13758963909) (lf 15906709669) (lf 3260715))) (node (node (node (lf 11074117765) (lf 109960827043856) (lf 11074117765) (lf 11074117765)) (lf 11879702671) (lf 15906480325) (lf 60480388137040)) (node (node (lf 7674566190327676371080) (lf 123159530176596) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 34638307680279) (lf 50583239802948) (lf 16980599003)) (node (lf 14698111123) (lf 106115691405495) (lf 69825498701915) (lf 3318163)) (node (lf 127005338427527) (lf 56629748359175) (lf 495453140528414758) (lf 3309887))) (node (node (node (lf 13355786375) (lf 1884262) (lf 13355786375) (lf 13355786375)) (lf 26941055115281) (lf 4058707078566841466894) (lf 2007219)) (node (node (lf 12013723795) (lf 138555109113976) (lf 12013723795) (lf 12013723795)) (lf 4228358203) (lf 51682885648406) (lf 141304224522429)) (node (lf 158336117375009) (lf 9371810785588751548590) (lf 15101321423) (lf 3326229)) (node (lf 128104984289417) (lf 127008023044231) (lf 7047274537) (lf 3195211))) (node (node (node (lf 11342520455) (lf 105565196386356) (lf 11342520455) (lf 11342520455)) (lf 797232803100295312) (lf 53331750395977) (lf 2072821)) (node (lf 1237015) (lf 68723570860085) (lf 4501428942933745877018) (lf 141304358985919)) (node (lf 1315079681179164676) (lf 141300197728433) (lf 53332622934048) (lf 3326241)) (node (lf 3288703013) (lf 114912455614661) (lf 15638012073) (lf 3293535)))) (node (node (node (node (lf 9798992004) (lf 3252619) (lf 9798992004) (lf 9798992004)) (lf 1433647) (lf 6241787981) (lf 69826438291503)) (node (node (lf 13892722831) (lf 126456722931776) (lf 13892722831) (lf 13892722831)) (lf 29140413874196) (lf 6107603027) (lf 136905708437736)) (node (lf 10805764245) (lf 35738356244535) (lf 123709890978005) (lf 1157564759124410560)) (node (lf 56628540137479) (lf 13490495621) (lf 1099008067021586596) (lf 3227955))) (node (node (node (lf 13221798021) (lf 126453501706256) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 15906480269) (lf 59380607877168)) (node (node (lf 1204243) (lf 139652204838996) (lf 1204243) (lf 1204243)) (lf 34088551858198) (lf 121510330785941) (lf 2072701)) (node (lf 12819112087) (lf 12953575607) (lf 69825364451415) (lf 3211529)) (node (lf 1035927981531652230) (lf 12027664488512367419398) (lf 131407277777063) (lf 3195205))) (node (node (node (lf 13355901063) (lf 98967321215016) (lf 13355901063) (lf 13355901063)) (lf 35737416572945) (lf 14027448463) (lf 2023603)) (node (lf 46732801122323) (lf 4228341787) (lf 1108007568553951430) (lf 9445872513900345000124)) (node (lf 12953329809) (lf 35738356162593) (lf 17114587355) (lf 3293463)) (node (lf 1044928033423917192) (lf 1035945575462789254) (lf 8121032777) (lf 3342667))) (node (node (node (lf 92918464454789) (lf 136351522422836) (lf 92918464454789) (lf 92918464454789)) (lf 3557187603) (lf 53331750363153) (lf 2007221)) (node (lf 1252047976952643590) (lf 68723570810925) (lf 16846151899) (lf 9445881521099734106302)) (node (lf 11611218085) (lf 1153027620231151776) (lf 141302345474209) (lf 3260709)) (node (lf 3020201997) (lf 1044949476249747652) (lf 8389501005) (lf 3195235)))) (node (node (node (node (lf 4630585349) (lf 3277179) (lf 4630585349) (lf 4630585349)) (lf 4228243495) (lf 5167947789) (lf 131407143362735)) (node (node (lf 1187857) (lf 116561655005256) (lf 1187857) (lf 1187857)) (lf 846776247694688404) (lf 14430150867) (lf 8523849851)) (node (lf 87970997764232) (lf 69823350956079) (lf 139103322218709) (lf 3162371)) (node (lf 100617059377319) (lf 14295801989) (lf 1099008067021340836) (lf 3195197))) (node (node (node (lf 2617319431) (lf 1376296) (lf 2617319431) (lf 2617319431)) (lf 8781505959783715618958) (lf 6376005711) (lf 811091)) (node (node (lf 1812127763) (lf 139652339056726) (lf 1812127763) (lf 1812127763)) (lf 105015642742935) (lf 1098995421161226388) (lf 68726792364093)) (node (lf 999903581619568790) (lf 17114341567) (lf 12913288357382577635406) (lf 3244301)) (node (lf 26940786663433) (lf 127007486189767) (lf 9076870068535266394278) (lf 3342661))) (node (node (node (lf 40133315338247) (lf 116559507521576) (lf 40133315338247) (lf 40133315338247)) (lf 91880723694654925561987088) (lf 16040845519) (lf 1859795)) (node (lf 12147925139) (lf 12685107379) (lf 1108007568553853078) (lf 2089087)) (node (lf 15100813457) (lf 292768064666468384) (lf 17114587343) (lf 3277083)) (node (lf 483373) (lf 40136939708425) (lf 16712016103) (lf 3178845))) (node (node (node (lf 110512261111941) (lf 109963377180726) (lf 110512261111941) (lf 110512261111941)) (lf 12282405043) (lf 123709085573321) (lf 16712130775)) (node (lf 1237127) (lf 11658900734477227950124) (lf 1810525) (lf 9408965512754617893054)) (node (lf 12148121765) (lf 1613893) (lf 9445746397716005126304) (lf 3211559)) (node (lf 3984766962290204639244) (lf 1044949476249747592) (lf 16980484301) (lf 3178861)))) (node (node (node (node (lf 10000343173) (lf 92368640737296) (lf 10000343173) (lf 10000343173)) (lf 7449600047) (lf 14832771277) (lf 139654017433774)) (node (node (lf 2951695233922430500872) (lf 136352864600136) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 9002857884217955877012) (lf 14430134419) (lf 8523833403)) (node (lf 10738630792) (lf 11732696719620923932726) (lf 1135030266232520908) (lf 3227907)) (node (lf 127005875314855) (lf 56630151028807) (lf 61029808365607) (lf 3162431))) (node (node (node (lf 4765048839) (lf 1638472) (lf 4765048839) (lf 4765048839)) (lf 3288719401) (lf 5302181903) (lf 2023669)) (node (node (lf 10134659219) (lf 139653010145376) (lf 10134659219) (lf 10134659219)) (lf 1107986125593821334) (lf 52232641470487) (lf 563017030879117372)) (node (lf 1318945) (lf 12819292335) (lf 123710025162959) (lf 3195157)) (node (lf 468400752277372936) (lf 127007083520135) (lf 9076870067985174806694) (lf 3260743))) (node (node (node (lf 9740061023700435124228) (lf 136350717116456) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 97318390276241) (lf 53331750412361) (lf 16980582645)) (node (lf 14295408773) (lf 16845856923) (lf 6241869907) (lf 69827176546398)) (node (lf 29140078370853) (lf 141300197744829) (lf 53332690051105) (lf 3211553)) (node (lf 1532077) (lf 3837283095438648967176) (lf 136904835915945) (lf 3342685))) (node (node (node (lf 7379454313395251101828) (lf 126456051843126) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12282388627) (lf 114912724066449) (lf 17114783927)) (node (lf 14429642887) (lf 139100906021045) (lf 53332555767885) (lf 141304358969569)) (node (lf 1368103) (lf 46734412128261) (lf 23757373539) (lf 3326247)) (node (lf 15906250925) (lf 745551) (lf 138554371571884) (lf 3309933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1312466c3a30989 0x21fa467c3a90a52 0x193c16048d18b86 0x191c15042b98572) (w 0x9dc15e4297852e 0x234e34b86e28583 0x129a46ac48d098d 0x78a46bc6b90c66)) (q (w 0x1b8a195c32b066a 0x1c0c2bd48d98c66 0x1b5432086d091b7 0x19f42a884ce8da3) (w 0x16a431c82b08dab 0x237e1d184ca91bb 0x16462c886430b2d 0x76c18d81810559))) (q (q (w 0x1c843b4878502ca 0x1c38b871f0e32 0x238611a80948b2f 0x238e32786590b6d) (w 0x1bb2472c6030dc1 0xaba473c64d0ca6 0x14f420448e98c6a 0x18ec26348eb8a8e)) (q (w 0x12ec32284b291db 0x1b2c32984b48967 0x9ac15744bb8cd2 0x23c635286ca91df) (w 0x123425448f38cd2 0x23de33e84d291eb 0x3dc00748f981f6 0x135a47ec0f111f7)))) (q (q (q (w 0x4aa268c4d10c9a 0x1dea47fc27f04fa 0x1be4478477b9012 0x54c44948f18cbe) (w 0x53408e4901917a 0xca419981e29207 0xcce0a5811c8653 0x241635286fd0d9d)) (q (w 0x1a4a483c0e10969 0x21c438285e90cbe 0x21bc434886b109e 0x242e24684c49213) (w 0x243638086f91125 0x243446587071129 0x1a4c31f8690921b 0x1a4e40a87c68d23))) (q (q (w 0x1b3a3fec8090ff9 0x19ac482490f8d4a 0x1c0c2ba49118606 0x1b3a489c1530a92) (w 0x245637d86a5060e 0x18b248bc6f90d11 0xccc44649198b86 0x14a48dc11d029a)) (q (w 0x1bf4448491d877a 0x231e48688c71192 0xaf248fc3430571 0x2242490c67f0686) (w 0x1632491c8530bca 0xeec2dd49258bce 0x24a634282bc924f 0x24ae44a892110e9))))) (q (q (q (q (w 0x1a32496c3bb09a9 0x150c269492f8cbe 0x24ce31986de9263 0xe142584935898a) (w 0x24de35286cc870b 0x19f42aa83bd09ad 0x241e338890689af 0x1b8a49cc3bd09a1)) (q (w 0x1bec487493b862a 0x24fe199883c927b 0x21024a0c74901d9 0xa6a4a1c83901c2) (w 0x1d2407749458c9e 0x252612e81e2928f 0x86610e82190559 0x22da4a5c26b051d))) (q (q (w 0x213a4a6c6730cee 0x21a24a7c85701c2 0x1a3a4a8c89701c2 0x1c9c3a749538cf2) (w 0x197c33488aa8e4f 0x21cc07088ae8e9f 0x255e301891892ab 0x10043c487e90f99)) (q (w 0x19dc346495983b6 0x257633c868c92b7 0x111621f84451269 0x3a4afc5e90d1d) (w 0xc0c3674961877a 0x52c19b837292c7 0x76c395878a92cb 0x259e24b84b48f17)))) (q (q (q (w 0xae24b4c67f0579 0xcdc09d496b833a 0x5ac195836c92db 0x1aa40f1496f8606) (w 0x23e62aa88f892e3 0xa6a3a5c80f0e95 0x10741fb497384ee 0x1cac3a8497587ea)) (q (w 0x25de0fc81e28ea3 0x245a19dc33b03c5 0x56443349178ce6 0x564444497990d6) (w 0x1234255497b914e 0x25fe2a184d092fb 0xafa4c0c69d0dc5 0x13d24c1c64d0cb6))) (q (q (w 0x30409949858d4e 0x26260a58114930f 0x12aa4c5c67f057d 0x1e240ed498d8c76) (w 0x263e339868c8f13 0x26460a685490af1 0x25b60a9854912d9 0x3f44c9c0f3001d)) (q (w 0x265e0158592932b 0x45a4ccc38b096d 0x9441ac499b80f6 0x267e09f835a933b) (w 0x1af24d0c07b0239 0xc541ac49a38d2e 0x269e18a82ac934b 0x268a4d4c6610d1d)))))) (q (q (q (q (q (w 0x9ac14549ab85d6 0x26be21385fe935b 0x4cc22884f10ab1 0xe2c2c945598276) (w 0x26ce31a86bc9363 0x13124dac63b0519 0x11b42b449b78a56 0x26ee0ae81ba9373)) (q (w 0x14ac4d386351275 0x26fe13582ac937b 0x15a24e0c6a50dd9 0x203c38f49c3827e) (w 0x271e0038785138b 0x1f1438c87ad0705 0x8142ff49c98802 0x74a4e5c58d0b26))) (q (q (w 0x27362ff81ff040a 0x12e24e7c30703c5 0xa7414b865b0d8e 0x274e2f6862e93a3) (w 0xa6c4e7c2ff139d 0x1c4e287c893ab 0x17b435d49c58802 0x276600e81bc93af)) (q (w 0x1c38d871d1281 0x250618682ac8e3b 0xac209ec12b0279 0x12344db49db82fe) (w 0x277e2fb858c93bb 0xa624f0c5f70b1d 0xb6c1a349e382ee 0x1ca21a3c13b026a)))) (q (q (q (w 0x9ec06547298e56 0x164c0ff89ae8197 0x5cc395c58f03a6 0x279e06684ac93cb) (w 0xa6c19c820103c5 0x27a613b82c1053a 0xaf24f5c27d0cb9 0x1eb41c049ed865e)) (q (w 0x10043e289ef8e32 0xc3434a86e293e3 0x27d613e81e293e7 0x26fa4fbc6970d71) (w 0x11b42b249f9862a 0x27f629184c493f7 0x15aa4ffc6350559 0x9441ad4a0188de))) (q (q (w 0x281633086889407 0xd52503c46d0ad5 0xbac1ad4a0985d6 0x283635681e29417) (w 0x283e2e98251037d 0x28462e9846d07c5 0x1aea509c26b0561 0x188c35d4a158be2)) (q (w 0x28662398568942f 0x1c7e390871f000d 0x12a2390c6610b19 0x235a50dc28f0c76) (w 0x163c2c985ed06ee 0x287e20a86b8943b 0x694510c9f50579 0x289613b82989447))))) (q (q (q (q (w 0x76a513c19b03c5 0x5dc51249c7938e 0x28ae31a828c9453 0xbac516c26b0519) (w 0x28c6140865c945f 0x28ce23685010ad5 0xab23c2c78503b5 0x18cc35c4a358c72)) (q (w 0x1f242004a378952 0x28e617d81e28f93 0x129c51dc6330d79 0x28fe2fd858e947b) (w 0xa6a520c02b0535 0x11cc4134a438402 0x17e43694a4588da 0x29262fc858e948f))) (q (q (w 0x1b8a525c3770955 0x13fc2534a4d8c6a 0x1c6438b8006949f 0x1c4f787168e33) (w 0x27be52585928e2f 0x1bda525c0e70995 0x1e8418e4a518a9e 0x295637c884c94a7)) (q (w 0x1bba52bc48d0991 0xc341594a598d4a 0x297624589b694b7 0x297e06684f70969) (w 0x27560d5827713a9 0x1322530c3970b25 0x14ac2b34a638c76 0x299e12981be94cb)))) (q (q (q (w 0xaf2534c3430ded 0x26cc1464a6b8c8e 0x29b6134828c9367 0xac23a9c8110ea5) (w 0xe6c5254a6f81ce 0x29c61cb84b29497 0x1bda539c38b0961 0x19d44d44a75867a)) (q (w 0x3e408a4a778b62 0x29ee331868e94f3 0x21253ec65f0d1d 0x2a605580a900da) (w 0x1745334a7f8292 0x1ec0a4811c94cf 0x2a0e06681189503 0xf8a542c0c10269))) (q (q (w 0x125c2694a8780aa 0xb7c16e865c9513 0x17c417786ba85bb 0x2a2e127835a85bf) (w 0x1f82546c0550229 0x14dc349c4010d26 0x29d63568a748a6f 0x47a547c22d0129)) (q (w 0x50440e4a9180fa 0xd5e12a83569527 0x159254ac4731039 0x9541ad4a9788e6) (w 0x4e4078812a9533 0x2a6e332868e8273 0xc2a51cc3011471 0x5ec14e4a9d8402))))))) (q (q (q (q (q (q (w 0x7740f0830a953f 0x2a8e30586de9543 0x15ca552c5430ae5 0x11c43174aa78892) (w 0x2aae24b84b69553 0x1a42556c0f90579 0x18dc2d24aaf8bc6 0x28e2559c4c91563)) (q (w 0x2ad61b9836f04b6 0x193c36685870531 0x1994348868d0c92 0xdd4130832a8b0f) (w 0x7e414c4ab786de 0x2ae60ff86cd0caa 0x1b7a55dc1770651 0x198c3464abd8c06))) (q (q (w 0x175c2c085ba957f 0x18540f14ac18cea 0x8a40fd82669587 0x2892562c37306de) (w 0x133a520c2771482 0xa5a563c49d0a72 0x1a2a564c37503f2 0x15243784acb8bae)) (q (w 0x2b3e2388820959b 0x2b2a3d7c8150f5d 0x178c43b4acb8cea 0x13c02882be95a3) (w 0x2b56229861e95a7 0x2b5e306860f12b1 0x1a3256cc6370b51 0x16042db4adb8cc2)))) (q (q (q (w 0x2b7e0c485aa95bb 0x11408e4ae18c06 0x47c010829c95c7 0x19e44d44ae581ba) (w 0x2ba631885a495cf 0x15ea575c53d0255 0x228a576c51908fa 0x1a5c36f4aef8bc6)) (q (w 0x2bce2a1857895e3 0x16fa57ac589096d 0x2be63008af78736 0x2bee08e801f0231) (w 0x12ca57ec0df0969 0x175c4d44aff89ee 0xb5454e4b018cea 0xf9254ec29d0536))) (q (q (w 0x2c1602e8b0388e2 0xca4583c22306e5 0xca2584c3011472 0x2c2e1b7837504c2) (w 0xca412d808d046d 0x2c2c1808a391612 0x1b3c32a829a846f 0x129c25584f7019a)) (q (w 0x2c360d282ba9613 0x16a2587cad90991 0xc9c0f14b118736 0x19fc19882ba9627) (w 0x7c0108296962b 0x17542e5889c962f 0x2c6e2f685949633 0x8ac15b804d0355))))) (q (q (q (q (w 0x22a424688b2856f 0x25de1128976963b 0x25da58fc0470b75 0xdd414d82a104f2) (w 0x2c8607084b68543 0x17aa591c60315e1 0x196414c4b258b7e 0x19ec2dd4b278c86)) (q (w 0x190c32c829c9653 0x19c424b8b209657 0x2cbe210857a965b 0x1342394c729000d) (w 0x1741f24b318a82 0xcb458382ba9667 0x2cde0d482be966b 0x2a7a59cc2531069))) (q (q (w 0xe8c2644a9f8cde 0x2cf61d185aa9677 0xaea19dc3410675 0xd043778b3f845e) (w 0xafa5a0c67f0d4a 0x2d0e13b82c10456 0x11c45a2c6030c59 0x2c363418b0c968f)) (q (w 0x13125a4c6830581 0xefc1fb4b4b8736 0x290e521829c969b 0xae25a7c54111ed) (w 0x18a25a8c17f061a 0x180437b4b538c06 0x2d5e06e8a9e96ab 0x2d6615c822d0275)))) (q (q (q (w 0x88c15c4b5b867e 0x2d7e19d82c096bb 0x2d7a4f4cb4313d1 0x19fc1604b5f8cfe) (w 0x23c22d4b618662 0x2d963018b3c96c7 0x2d0613b8b41139d 0x2925b3c2531051)) (q (w 0xdca5b4c0450092 0x2db60a98b6b8652 0x16aa5b7c04d0575 0x145c25a4b718c06) (w 0x2dd61148a0c96e7 0x2dde18282fd03c5 0x2de62f6845d0c5d 0x2dee5bb822914b1))) (q (q (w 0x2d761968b5d06e5 0x12da5bec6010b7d 0x37c08f8b7f8046 0xae25c0c64d0c7e) (w 0x94c4124b83865e 0x2e1e07c8118970b 0x256a5c4c6970dc1 0x17bc4f84b8b8cc2)) (q (w 0x9dc07c8920971b 0x78c19e86f0971f 0xa841b74b91941a 0x192437a42a18606) (w 0x116447046f38de6 0x23860248a8e8deb 0xb02547c6651449 0x19dc53d4b938cf2)))))) (q (q (q (q (q (w 0x24563358914972b 0x278226bc10909ad 0x19b44d849e18cce 0x29263338a489363) (w 0x2982556c6791559 0x19e45354a618cda 0x2c863388b2094d7 0x274255cc3071571)) (q (w 0x1a0c51149d18cd6 0x2c2e0a78b0a9447 0x2752222c5310889 0xd9c5bd49d58cd6) (w 0x2e5e2e28b6496f7 0x279211bc14f046d 0x17145a349e58cca 0x2c263358b08968f))) (q (q (w 0x1a570c5c715c1 0x1c6c00347258e4a 0x1e39180068e37 0x76a391c78103b5) (w 0x1e1c0ed47818f06 0x1e0e3c7827483b7 0x9d23c3c79104e9 0x1f1420042758f26)) (q (w 0x1e463e384008f1f 0x10023c9c7cb0801 0x1f3c20047c58f9a 0x1f1e3f8857e8803) (w 0x15fa3e5c7f50afd 0x1fcc2bf47cd8fde 0x15fe3f6857e8f9f 0x1a8a3f6c8170d45)))) (q (q (q (w 0x204c35147ef9036 0x1a8e40c86a28fe3 0x1dd23cfc8110f3d 0x20443dc47759022) (w 0x1fce40888028f73 0x1e3a391c8110e45 0x20442bf478f9022 0x1cfe40a873e8aff)) (q (w 0x1e5a3b5c8150ed5 0x20543fc4797902a 0x1c6e40a871a8feb 0x1e423c0c8150f01) (w 0x20543e64791902a 0x1fc640a87f08f9b 0x1db23a0c80f0e81 0x203c3bc476d901e))) (q (q (w 0x1ec640787b08ef3 0x1e0a3dec80f0f79 0x203c3e34783901e 0x1dbe404876e8f8f) (w 0x1efa3d9c8090f65 0x202400347bf9012 0x76e40481da800f 0x1cc23c9c8090f25)) (q (w 0x1fa43a247318fd2 0x1d663f487588e8b 0x1ed23b2c7e90ec9 0x1fa43e047b58fd2) (w 0x1f763f487dc8f83 0x1c923f3c7e90fcd 0x1fa43e247258fd2 0x1ea63d587a88f8b))))) (q (q (q (q (w 0x1d6a3b9c7ab0ee5 0x1eac3bf475b8f56 0x1cce3d587328eff 0x1e723a3c7ab0e8d) (w 0x1eac3b3479d8f56 0x1eae3328a408ecf 0xae23f4c66b1571 0x174c58247f99446)) (q (w 0xd761ae8b7a9007 0x1b02404c5e513c9 0x12dc27b86571636 0x3a407c66d0966) (w 0x12d4259849b071a 0x212a408c6690a2e 0x9b44e3481385d6 0xa340b0881584de))) (q (q (w 0x1a0c2dd48178522 0x1b3a40dc19f1033 0x9ec14e49e58412 0xcec4b44a2382e6) (w 0x36406f800e9483 0x21a41d1886c9573 0x2dee301886c960b 0xa725ccc25506b1)) (q (w 0x2e6e335827702e2 0x3a5cec2eb1071 0x126c0074b9f833a 0x2aa25d1c9071743) (w 0x7ec5ba4aa98b9e 0xd7419a837296eb 0x984589433596ee 0xd761ba836f04b6)))) (q (q (q (w 0x96c589c32d06e5 0x12e21aec35d16ee 0xcd41b74ba586ee 0x4345b482be866b) (w 0x18043704ba78d0a 0x2ea632886950b7e 0x27125d5c02b0531 0xf925d6c491091e)) (q (w 0x148c26c4baf88da 0x26364c6828c9763 0x1b4436781ff12e1 0x6140c589c692e3) (w 0x2ed635286f09767 0x986130825b03c5 0x26025dbc30d06d5 0x11ac2004bb98a4e))) (q (q (w 0x2dc0914bbb88c6 0x2ef632a86d2816f 0x17d25dfc2ab037d 0xaba5e0c7c50ffe) (w 0x42c4f64bc384e6 0x129a4f6c68504ee 0x149c2b34bc589f2 0x6540dd4bc789f2)) (q (w 0x2f2e33e8bb49793 0xc7e18f81d90645 0xc8e19783371109 0xaba5e6c54b0811) (w 0x1540e04bcf8c76 0x76c3cd4bd182ba 0x2f2a17bc2f717a7 0x2f5637e8555066e)))))))) (q (q (q (q (q (q (q (w 0xfc25ebc1890b51 0x10ac3674bd98772 0xe1628d838497b7 0x2ed25eec1870561) (w 0x17b43134bdf8dfa 0x2f8e19b837097c3 0x15aa5f2c6030b49 0x180c3134be788d6)) (q (w 0x24e6084893897d3 0x2fae391879505e1 0x76c3d24bed8596 0x2fc61638bef8642) (w 0x2fb63608bed0d71 0x18f25f9c30d06e1 0x154c2684bf584e2 0x2fe634d86bc97ef))) (q (q (w 0x3a5fdc67d0ded 0x2ffe0818bfd8212 0x300610982150dc1 0x300e10982150dc9) (w 0x3002602c6fd126d 0x27fe109821113fe 0x273a603c3431769 0x18e42d44c09845e)) (q (w 0x84c10882b29817 0x303e10982ac981b 0x2fe2608c1e90d81 0x155444a4c1385ca) (w 0x305e01e85a8982b 0x306621d84410b49 0x25ca60dc3031095 0x305a60ec66b0606)))) (q (q (q (w 0x15544654c178076 0x30861688320983f 0x308e33589cf053d 0x309633583031449) (w 0xc44613c69f0dc5 0x30ae1dd85b49853 0x1b7a616c5ed0d95 0x30be29685690872)) (q (w 0x6f2618c02f001d 0x10542004c338032 0x30460f58c10986b 0x234a61bc4971259) (w 0xc343714c398a46 0x30f608582c29877 0x30fe1cd852309a1 0x1a7c3704c4181ce))) (q (q (w 0x103420888d69887 0x311e34c86bc988b 0x312611d82450f11 0xc92625c31706b1) (w 0xb844d14c4d8f4a 0x314624784a6989f 0x1b7a629c33903c5 0xe6c2684c558c02)) (q (w 0x147a62cc0e718af 0xddc1f04c5b880e 0x317e0c181be98bb 0x1f12588cb1109b1) (w 0x1f22630c52d0a4e 0x2f12631c52d0a4e 0x15544514bc5891e 0x319e30086e498cb))))) (q (q (q (q (w 0x31a62a685530811 0x24da635c10b1241 0x18443144c6d8df2 0x31c622986f698df) (w 0x8dc55a82331471 0xa7211bc14f1616 0xe6c26c4c738caa 0x14044414c7581ce)) (q (w 0x31e6153863c98ef 0x1022071c0e3001d 0xbb41ad4c7b876a 0x31fe1dd84d098fb) (w 0x6aa071c0db01c5 0x6ae2dd85b5045e 0x32061fb802307dd 0x18725d5cbab0535))) (q (q (w 0x2f2c4e08c838466 0x2f6e5ed8c6c9797 0x1c41c4847f07e1 0xe2624f800e80e3) (w 0x117c1ee843b0ad1 0x32162aa86f698db 0xeba60ccc190ad1 0x63415643af807e)) (q (w 0x63c1584c878626 0x10e421a85a49913 0x152c2674c199832 0x1bdc30085a69917) (w 0x323635e86950c62 0x29de2da8a770b6d 0xf32647c2eb0d75 0x15a22d6c5ad08a6)))) (q (q (q (w 0x3ac0c94c9188de 0x325607382b89927 0x11dc2bc4c9782fe 0x8c404a4c998a8e) (w 0x14f4118c137026a 0x1c144974c9b880e 0x327637f898e925f 0x7f4012842d0109)) (q (w 0x12da012c0a70156 0x1a4007442d8cc6 0x46408e80d7193f 0x1d406e811e9943) (w 0xcac1808ac89947 0x19ac1504ac98e06 0x2962652c7090543 0x19e44974ca78cfe))) (q (q (w 0x32ae28b84b29953 0x32b6072800d00fd 0x19fc19a4caf823a 0x1a0c59b43358662) (w 0x32c616c812a966f 0x24c2659c0470799 0x1c2c5c5493181f6 0x2c7e0228b1e996b)) (q (w 0x263a65bc6611939 0x11408d498f8e02 0x4042694cb9857e 0xcd637e83349977) (w 0x47a65ec6fd14b1 0x1c1c3464cbf80da 0x148c2b24cc18cbe 0x33162f189a89987)))))) (q (q (q (q (q (w 0xf32663c3771635 0x1354664c4d308a2 0x333633b849f1997 0x524667c0f70239) (w 0x178c4a94cd180ca 0x18141cf85a499a7 0x335e30186e499ab 0x47266cc0f1001d)) (q (w 0x217266dc06501fe 0x47a66ec8550b92 0x164a66fc1190086 0x1bd437b4ce19656) (w 0x8b434181ac8deb 0x339621e83b099c7 0x339e31f864b0b25 0x10f4305869f12b1))) (q (q (w 0x33a626286e50dc6 0x1bd204ac0950275 0x19c414d46f58caa 0x2b6656c88cc99d7) (w 0xc3407382b902fe 0x17244698ced91be 0x180453a4cef8746 0x33ce33a868a99e3)) (q (w 0x196c369858b0971 0xcfc5564cf58caa 0x33e61d189dc99ef 0x45267dc48d1199) (w 0x8cc59f4cfd80da 0x33fe24b84d4967f 0x2b02680c38b0965 0x2dbc5c94d038352)))) (q (q (q (w 0x6b25b7c2770cf2 0x5fc15c4d05809a 0x342611c86289a0f 0x19d42eb858114ed) (w 0x342e30486de94ef 0xe74223c445088d 0xddc2584d0d8c12 0x344624b84b09a1f)) (q (w 0x1bcc3788b3f1419 0xc044f14d138676 0x53c130836a93c7 0x345e38086f09a2b) (w 0x33fa0adc15b06b9 0x30441ad435d821a 0x138c2544d1985da 0x160432e4d1b89ba))) (q (q (w 0x347e34b863c9a3b 0x2bf2690c70b0ae9 0x8241854afd8cc6 0x34960c482b09a47) (w 0x30c2690c1591a41 0x30c614b829b04f6 0x1a22693c3151731 0x5342ba4d298bc6)) (q (w 0x285e50b86e09a57 0x29da696c26b0c79 0x4ea697c6e50c02 0x1b3a698c6f3046a) (w 0x76c3f64d338cce 0x184c1db85b49a6b 0x5cc14b4d378cf6 0x34ee1658bf49a73))))) (q (q (q (q (w 0x2a9a69ec49711f1 0xe3c1f84aa78a7e 0x15e4227813a9a7f 0x35063378a22889f) (w 0x2bea6a1c14b0231 0x1a0426a4d4581f6 0x3526102817c9a8f 0x46a6a5c0e71a85)) (q (w 0x1a044964d4d80fa 0x353e2ab86f2925b 0x199c35283050d99 0x1db40b24d518bf2) (w 0x35563348b729aa7 0xdba6abc5e50d21 0x114426a4d598296 0x56408c4d5b89a6))) (q (q (w 0x357e33b84d29abb 0x4524cdc1491335 0x33ca6b0c14900f2 0x197c5b94d638bba) (w 0x12d421284b696e7 0x359e12783589acb 0x1a426b4c6971275 0x13dc2b94d6b8e16)) (q (w 0x35be18a88e49adb 0x134a6b8c5150965 0x13426b9c4cf009e 0x35ca1e1c1090786) (w 0x13626bac677092e 0x1a5c6b741098212 0x193c0b9829c9aef 0x19342c286889af3)))) (q (q (q (w 0x12ee5b984bb1956 0x2dce3768c830de1 0x6244de4c838ce6 0x35a62958d68937b) (w 0xa340ae80cd101d 0x3341464d7b8516 0x266633689989afb 0xdaa1c2c6690709)) (q (w 0xefc1fa4d7f8652 0x16040d08b289b03 0x194c6b94d83877e 0x2cbc3684d858c92) (w 0x1c240ac8574965f 0x36262a189389b0f 0x333a6c5c0f7022d 0x180c5c44d8d80d2))) (q (q (w 0x36460708d009b1f 0x364e0e5822b06e5 0x26626cac20b0bfd 0x16042c94d978936) (w 0x366e29c89849b33 0xd4a4b1c70912c5 0x1aac27a4d9d862a 0x113437944f58a76)) (q (w 0x1d469f4d9f8896 0x12c432986ca9a7f 0x3686334841d0842 0xaba50ac2ed1429) (w 0x36961358da3862a 0x369e12a84710c59 0x35ca6d4c2090bfd 0x177c3474dab893a))))))) (q (q (q (q (q (q (w 0x36be128862c9b5b 0x26a26d8c2eb0515 0x19dc4d44db38ce6 0x24b624f892c9b6b) (w 0xd526dbc5230dc9 0x3345164db985c2 0x1a422583f09b77 0x133a6dec0ff09a2)) (q (w 0x14042534dbf879a 0x370e07089669b83 0x371624e854d09a5 0x134a6e3c30d0585) (w 0x5045cc4dc9893a 0x19bc06b8a229b97 0x373613f82be9447 0x195c2c98d490b19))) (q (q (w 0x3646cb4d498c8a 0x373e034811c9b2f 0x3f465c4dd181fa 0x374e0bf85a89973) (w 0xb0a6eac9d30da5 0x19fc5344dd78d0a 0x197c37c868c94d3 0x376e19882b89bb3)) (q (w 0x377628b86690961 0x377e28b86fb11e5 0xa726f0c19f057d 0x4626f1c0e10ce2) (w 0xb408d4de5829a 0x1a145444de78046 0x37a629185729513 0xa726f5c6791989)))) (q (q (q (w 0x4726f6c2770cde 0x80c0be4def80fa 0x37ce0b98dec9be3 0x3a476c8ed0561) (w 0xe226fac0d701ba 0x1a0426884d3078e 0xc3c05889c68713 0x37de1568c870562)) (q (w 0xa626fcc2290c3d 0x25226fdc17304f2 0x1a0c15d494984b2 0x29f633a8a7c9bfb) (w 0x10026ffc67b0b69 0x30da700c41909ba 0x1a0c4f54c378d02 0xc6418d895893d7))) (q (q (w 0x3816017817c9c07 0x16942d4821b0321 0x38262c0881a9c0f 0x33525b1c47916c5) (w 0x3443944cd58b8a 0x140451e4e0b819e 0x126c06d80ca9c1b 0x383e17585f48197)) (q (w 0x366a542c0bf1509 0x4aa6cdc511093a 0x11f420442db85b6 0xcec6534e1188ee) (w 0x82416a81e2994f 0xae2709c6cf0d96 0x385e4708e1581f2 0x322a40ac8150519))))) (q (q (q (q (w 0x4d2645c67d093a 0xbbc35e4e1985b6 0x9bc00e871c9c37 0x1294146829104d6) (w 0x387e08084d09c3b 0x592704c5db1c11 0x1c943b680eb17ba 0x1fba710c7890f0a)) (q (w 0xa3446a8e0b09ca 0x388e24685a10c7a 0x1414712c1f10d81 0x382c39284010f12) (w 0xa3414580d1019e 0x18f4272843b1c46 0x23542468a570b42 0xba41758d349c47))) (q (q (w 0x168431e84e51c46 0x34d646a8a57091a 0x388e11a84590c39 0x38961778e250515) (w 0x3ac158803f0991 0x38a621a83b09c4f 0x2352715c1490229 0x14ac55e4e2d8a56)) (q (w 0x378c2c48b209c5f 0x38ce27b89a29c63 0x131a71ac5411c3d 0x2b7271bc6f70a46) (w 0x24cc2634add834a 0x19ac28b8dc29267 0x38ee32d829c9c73 0x2b3271ec0550665)))) (q (q (q (w 0x5dc5244e3f8cf6 0x1cce39980609c83 0x13dc2f682e10da5 0x390e2b5862f06b6) (w 0x391612a84730282 0xf72615c5811855 0x19944ad4e47882a 0x180429186f29c93)) (q (w 0x393621383989c97 0x1bdc727c65309b1 0x19cc37f868a9ca3 0x3956180832a9ca7) (w 0x378a717c6971c5d 0x1b7a72bca7b0c9e 0x23d272cc6970a56 0x2bec1c44e5b8a02))) (q (q (w 0x27ea72ec14d01f6 0x52c6bf4e5f8a02 0x19bc17d8dfa9aff 0x398e1ea85649cc3) (w 0x39962db84530795 0x399e07e80670229 0x15a2734c5e51ad5 0x13fc5f34e6b8286)) (q (w 0xe043d9879a97cf 0x15242ba4e6d85ea 0x1f408b4e6f829a 0x39ce225857a9ce3) (w 0x142a73ac69d0c79 0x18cc4db4e77881e 0x2b7273ccc2f086a 0x11742b44add8d06)))))) (q (q (q (q (q (w 0x39f61cd83f49cf7 0x24b273fc073023d 0x1464597492d81ea 0x3a0602a83e4965f) (w 0x259a217c42f1b29 0x125c6af49678cc6 0x354637e8d509abf 0x370a6cac6731bb1)) (q (w 0x19b45394dc38ce2 0x368620f8da09bb3 0xd7268bc6731a2d 0x19ac4b1435d8d0a) (w 0x17762ee8a7c92c7 0x333253ec66f1bf5 0x1a945ed4ccd801a 0x25be37e896e97b7))) (q (q (w 0x364a5e5c67d1795 0x1c240ad4d9384b2 0x37ee0f68e0e82b7 0x316a5d4c6491751) (w 0x93463e4c5b8806 0x34362988d0c98fb 0x16f2689c67f1a25 0x2f6a2dcc5b90c96)) (q (w 0x141462245bd8df2 0x311629588cc97b7 0x1002686c4611a19 0x3372707c4f909fe) (w 0x42c43a4cdd9632 0x3a163e5863c9d07 0xe8c07482a70e52 0x131426388d3074a)))) (q (q (q (w 0x129c246837d054f 0x1bec4e04e87891a 0x19343278e309d13 0x36c6a04e318d1a) (w 0x301e33f8c0681b7 0x3a2e16382c90559 0x84c51aca350b4d 0xe8c2d24e8d842a)) (q (w 0xf742458ba49d1f 0x19fc32e4e91898a 0xec2d54e938d4a 0xe9430184c91d2b) (w 0x10043e287290f9e 0x12a274bc6371a1a 0x2e3c4654e998c6e 0x73a74dc8711106))) (q (q (w 0x3a74ec067033a 0x240724e9f81ea 0x1f8429a4ea1801a 0x13f42534ea38f22) (w 0x1ca438b8ea58802 0x3aa613982b09d4f 0x287c2534eab81d2 0x86c3084a1f8a0a)) (q (w 0x1c6439e80d29d5b 0x242c21b83e29d5f 0x79c0b44eb1873a 0x3ad63b481689d67) (w 0x46265fc0dd197d 0x47a75bc0f501ae 0x10bc0184eb982b2 0x2cac18183970b2a))))) (q (q (q (q (w 0x19c40398171052e 0x288c47d4ebb81c2 0x19c4c44ebd9d76 0x3aec0708a23001e) (w 0x185437b49899d7a 0x19ec56185be9d77 0x39ce73985749d7b 0x3aba75fc6f91381)) (q (w 0x18b2760c0e901d6 0x342a761c2110436 0xcdc5664d0b8c66 0x18b40f58bc09d8b) (w 0xbb435e4ec78c4e 0xab401d80ee9d93 0x1442684ecb855e 0x11c2684ecd809a))) (q (q (w 0x40c1c44ecf8086 0x2b1a768c00b0a86 0x1b7a769c6810776 0x1b8276ac69d0a5e) (w 0x1f0c1d84ed791d2 0x14bc29889589db3 0x120423d84089db7 0x3b7637d8c068903)) (q (w 0x12e276fc5f90d95 0x159a770c6430cae 0x254a771c569081e 0x6740e84ee58bca) (w 0x19d443f4ee780ce 0x20ba774c9530d1e 0x39c2634eeb80f2 0x1c943be81929ddb)))) (q (q (q (w 0x3bc63c987da9ddf 0x17646154e779cee 0x3bce6f5889c9857 0x16040cf85db0b6d) (w 0x228423788329deb 0x3be670584009def 0x1dc277dc7190e59 0x64277ec1650e4a)) (q (w 0x1b9277fc7850ef2 0x17a44a94f018a62 0x3c16236862c9e07 0x18f43f6852b0dc9) (w 0x3c1e033811c8fdb 0xd541ad830f1891 0x117c1ce83dc9e13 0x3c3623689f09e17))) (q (q (w 0x62415886390b4d 0x1a1408284d29e1f 0x191c58d4f11893e 0x17842db4b1b8cb2) (w 0x4aa789c6590c9e 0x45a064c0c909e6 0x2472095c0ff1d9e 0x13ce07f8ecd1d9e)) (q (w 0x196c32681010579 0x2a260808a88923b 0x3c563c787d70a0d 0x3c5e1c483cd09a1) (w 0xa2c14680191df9 0x3c6e0bc85909e33 0x182436f84370c4d 0x14c41ce84c49e3b))))))))) (q (q (q (q (q (q (q (q (w 0xe9470587ca9e3f 0x7841844f218746 0x76c6264f2383ba 0x3c960588eae989b) (w 0x3c9e29485250f91 0xaf44fac19713e9 0x2902794c6790572 0x1bda4fac2b913ea)) (q (w 0xde44e24f2b8676 0x37863418de09e5b 0x3cbe1c680df0965 0x462798c17f15ed) (w 0x23540668f3381ce 0x3cde073811c9e6b 0x12a279cc6831de9 0x14ac4694f3b8a02))) (q (q (w 0x3cfe02383ca9e7b 0x3d063e487bd0761 0x4227a1c7c70f91 0x40415f4109878e) (w 0x167e2cf82ac9e8b 0x3a1a7a3c1890559 0x6fa743c6970a56 0x9ac7a34f498312)) (q (w 0x47405f811e9e8f 0x3d3633b8cc49e97 0x256262bcc570b55 0x6245094f4f8be2) (w 0xaec68282bc9ea3 0x3d4e06f8eb89a0b 0xf727aac7071aad 0x19ec3774f578746)))) (q (q (q (w 0x3d6e3948ed89eb3 0x1a0c2df8a4b0585 0x163c702858c9497 0x3d7624a863c9c0b) (w 0x18f27afc7c70c79 0x3a42634f618db6 0x32f633d8cbc9ec7 0x472571c04d15c5)) (q (w 0x29341564f658202 0x3da64c184d29ecf 0x3dae3bb81ed0f01 0x38527b6c0f91205) (w 0xc4c4ac4f6f861a 0x3dce26182b29ee3 0xae27bac0fb0229 0xbac1a94f778202))) (q (q (w 0x3dee1a18e149ef3 0x3df617182e90f15 0x23644664f7f9c1e 0x62460589a69f03) (w 0x125c34289309f07 0x3e1e39487c29f0b 0x7024a3c71b128d 0xe8c56c4f8982c2)) (q (w 0x3bee77d806095b3 0x2c3e1d680eb161d 0x1ae27c5c76d0f09 0xab27c6c69909fa) (w 0x1342605c1891816 0x193c14c4f8f81f6 0x148c7b34f918c7e 0x135465981169f27))))) (q (q (q (q (w 0x3e5e067871c9f2b 0x3d9a64ac30d1929 0x62418a8f831ee6 0x3e663c5880c9ee7) (w 0xa2a7cdc0510799 0x181c4ac4f9d82ba 0x3e8634b86ba9f3f 0x23da7d1c48b0951)) (q (w 0x191432389690dd6 0x3e9624684a691ef 0x2d927d3c4fb15ad 0x6245cb4fa98312) (w 0x3eae0c48b3c972f 0x3eb646686371d1d 0x3ebe767852315e1 0x3ec6236852b0ac9))) (q (q (w 0x4727d9c2e106a5 0xddc57f4fb580ca 0x3ee602583cc9f6f 0x16527ddc25106a5) (w 0xac0be4fbd82ba 0x3f0627d85649f7f 0xa2a677c52b19dd 0x9c41564fc384da)) (q (w 0x14b430686de9f8b 0x1ca43db83829f8f 0x3f2e27e8c509f93 0x310a7e6c5a30379) (w 0x342c2624fcf8622 0x9cc31e4d0b886a 0x3f4e24185729fa3 0x1c7a7eac217037d)))) (q (q (q (w 0x30aa7ebc785030e 0x137435c4c2b8d02 0xb9c35d4fd98d32 0x10442fa4fdb8d36) (w 0x3f7e30587849fbb 0xd4a7f0c1e912b1 0x189a7f1c2ed049a 0x3f9e3168fe583d6)) (q (w 0xb4a7f4c37712f9 0x13fc2b54feb8246 0x3fbe16781249fdb 0x18b27f8c7810eed) (w 0x103c3174ff3869e 0x3fde18683549feb 0x1ae47fcc40f0c4d 0x1c0c3794ffb8bde))) (q (q (w 0x10dc21d83dc9ffb 0x3fc67f881929fff 0x400618b83110f11 0x400e3018ae911c9) (w 0x100250fc48d143d 0x5fc2d55005887a 0x2592804c2b9200f 0x79c145500b8e06)) (q (w 0x403e31885a6a01b 0x404e3019011957a 0x18b280ac1891d55 0x3ac38f5017843e) (w 0x406e1878784a033 0x2c3a80ecd530f09 0x87c2d3501f831e 0x37c08d5021842e)))))) (q (q (q (q (q (w 0x26fc0d9828aa047 0x1d32813c353204b 0x3172814cecb000e 0x4fc08c4c5d80aa) (w 0x40b628086bca057 0x18ba817c37d0959 0x1f4199503183ea 0x359e0a08d66a067)) (q (w 0x252a81ac6670b1d 0x34438f503782ca 0xe401f81bea073 0x10dc316503b8762) (w 0xf4792503d8882 0x123446a84c5207f 0x3b762a48edca083 0x1322821c01d0381))) (q (q (w 0x1bec5da50458876 0x412638b84a6a08f 0x3142825c3ad0991 0x1edc200838109ba) (w 0x6fc01a8a56a09b 0x3c02827c18b075a 0x27c43da9051a002 0xe0475250538702)) (q (w 0x138431e4ea58f6e 0x415e21e8af0a0ab 0x1e4e3c987db0a11 0x131282cc3ff0a11) (w 0x13f4623505b9c52 0x41763f28534988f 0x159c21a84f90f91 0x12342b484c51dc6)))) (q (q (q (w 0x1c243718894a0bf 0x418e181883ca0c3 0x213441d8b611079 0x23145a48884a0cb) (w 0x22525a4c323120a 0x419e44688751dba 0x19ac83383031691 0x41a616682749693)) (q (w 0x224c341832f0581 0x652835c8c31106 0x41b60de81c10422 0x2d22837c53120cd) (w 0x10ec29884c901ce 0x41ce01f81bca0e3 0x41d60b481d704e9 0x1b4c83bc6950dbd))) (q (q (w 0x41ee13b898aa0f3 0x5a40df81d50329 0x41b283ed06d1d66 0x168c21e84010efe) (w 0x420605b82d2a0ff 0x4192841c6031d8d 0x8e41b850858692 0x422620a84a6a10f)) (q (w 0x422e34f85a30dc1 0x2132846c3150dc1 0x1a8c31e508f8d4a 0x1ddc3b8907ca123) (w 0x3d6a849c71b0e4a 0xacc0c3840106f2 0x10ec29783151ee6 0xe0284ac48d0992))))) (q (q (q (q (w 0x24444425097881a 0x3acc0df50999106 0x30445f6509b837a 0x1c5a5f6c62f047e) (w 0xaca84ec01707ae 0x14d418a8ed70b46 0x10ec38d8f5b0fc2 0x428612a862ea13f)) (q (w 0x21c44358edd10e5 0x2f4c17a50a390ca 0x1b92852c1e917a7 0x168c83650a78b46) (w 0x2bc421e8958a153 0x42b61d48958a157 0x14c434b8a1f0801 0x169483650af8a5e))) (q (q (w 0x25643c084410eee 0x42c60de81c10422 0x1004763877f2151 0x138480250a9837a) (w 0x1c9480086e30dca 0x234c10f90aaa00b 0xd1452c50ab95e2 0x22fa859c67b0c2a)) (q (w 0x20ea85ac87d171e 0x39c426891516be 0x1bec73750b789ee 0x167431e4e6f912a) (w 0xffc2708ed50762 0x1ee43ec85092173 0xe0405c87ad0f62 0x131401e84130e2e)))) (q (q (q (w 0x1da43bc907ca177 0x41f285ec78f0f92 0x1dcc3bf872901d2 0xe741eb83a30802) (w 0xe8c153907ca17f 0x1dcc34b89f107ae 0x3d02153c4010efe 0xdf400b801d1f9a)) (q (w 0x13f4578843d054e 0x18f4154909aa183 0x1da43bf907ca187 0x18f4862c57f0f96) (w 0x42ec05c83d70746 0x131401e893b0e3a 0x138485f90baa18f 0x131401e8413218e))) (q (q (w 0x42ee24688d5107a 0xc3434190a7111d 0x5fc13b82b9057e 0x176463385b8a14f) (w 0x21d41558189111e 0x39c4338887214e 0x5fc24684c50736 0x65485c90ac98cf)) (q (w 0x1e043bb87850f06 0x3dcc67286e48f07 0x31243e08783062a 0x8446338c29048a) (w 0x5c00e81c1037a 0x104c85d800306fa 0x235424684c5007a 0x131401e84132182))))))) (q (q (q (q (q (q (w 0x240a3c1c8d5091a 0x168484d8c6780aa 0xea44f884e10c7a 0xe043db8773091a) (w 0x42dc8514ce58826 0xf438b80e91d36 0x2e3c43e50a78826 0x428c85390b4a15b)) (q (w 0xf4209871701d2 0x18f427090bca14f 0x42d684980b9218a 0x1f2c3b884e12185) (w 0x1ca43928401216f 0xf5c1d190b501d2 0x104c24690a7073a 0x39bc44950a7807a))) (q (q (w 0x1c9c0764e6f911a 0x18f43e087cea173 0x42ee1ff84e10762 0x740e082511cdd) (w 0x13dc46a90a7002e 0x429e3c1848d098a 0x6ea832d06510cd 0xc940ea821702d2)) (q (w 0x1a6c35a8c4906a6 0x1e7c2bf87730c7a 0x2e43d687b70f6a 0x27c438b83810752) (w 0x70285ec03d0826 0x42fe00b801d04a2 0xe741eb83a32169 0x123483290bf217a)))) (q (q (q (w 0x13f401e841301ce 0x6244ec8716a0cb 0x27124ecd09d0746 0x20f285ec37d073a) (w 0x3d0421a843d1b5e 0x419407489d9217a 0x104c3c190a709fa 0x131401e84a90956)) (q (w 0x426a3c1c8d5091a 0x1edc31e87730b42 0x27c41c080b909c2 0x419601e84130e2e) (w 0x42a4853c25308e9 0x3b543c787d10382 0x419400e81bd0b46 0xe8c46a803d0826))) (q (q (w 0x1f4624684c50752 0x138431e859d1da9 0x5c84e89f10172 0x104c1d183a90fa2) (w 0x235424684c5007a 0x1dd43b9907c8fa3 0x1dd61c087ad0f6e 0x10f412485f50c4d)) (q (w 0x1fd43e083b11c52 0x70483687770efa 0x42d2832c775003a 0x1234832837d073a) (w 0x1f4471e803d0826 0x235424684c501ce 0x3d0421e8f008fa3 0x6f415582a92176))))) (q (q (q (q (w 0x276484e8717003a 0x38f6209803d01d2 0x42f43948725216d 0x276484e848d06fa) (w 0x4196209803d01d2 0x123426287d11c7a 0x19244b147d191aa 0x2d8415f88bf1196)) (q (w 0x21924b1d09904ee 0x258e4b188731bb6 0x3a6c85183a31691 0x3acc3b887b50702) (w 0x39c0df81bd003a 0x2d2467288be9c7b 0x2e474d90a31222 0x38f400b83d7213a))) (q (q (w 0x13dc073896302fe 0x2d261a4803d0826 0x3396181870906e9 0x564672900b1195) (w 0x22f448888be9c7b 0x15246c34e3d9c7a 0x38f4435887110e6 0x1c5c00e81c10472)) (q (w 0x2d240749065213a 0xf420984f70fa2 0x1f4646a848d098a 0xdf400e8fcd0761) (w 0x10f43e482a70f7a 0x1234262803d15e2 0x421441c42a791aa 0xdd472a83729693)))) (q (q (q (w 0x56442687031f9b 0x17642c08b28a017 0x402c44d88bf1172 0x20e424684c50736) (w 0x6f411c817f2017 0x276438b801d0382 0xa9c5a480e920ca 0x131401e841301ce)) (q (w 0x1f4427e88d5091a 0x10f45788b48854f 0xf5c84e89f101d2 0x1f4427e82a7002e) (w 0x12ac20980e70f06 0x1234262803d0952 0x1ca480242a791aa 0xea40c289588f07))) (q (q (w 0x4016165863c8fa3 0x27c43a8800301d9 0x419485a50999c1e 0x23341be839d07ae) (w 0x419601e8413091a 0x10f40de82ab1e01 0x427438b8f41003a 0x42a601e80e913b2)) (q (w 0x426627c84132131 0xe043ba87330f6d 0x1dd600b90428e67 0x20ec821cb8f1099) (w 0x10d421e8daea16b 0x426400189d8a16f 0x20f485b89f11e82 0x131401e841320ca)))))) (q (q (q (q (q (w 0x42de27c88d5091a 0x99a860c3310579 0xdac18e81ff041e 0x4fc18682d120f2) (w 0x3c0436f80970cd6 0x1e7c399906b0ad2 0x1eb44678435087a 0xf4073838113e2)) (q (w 0x25e26290a90692 0x3d02399c2b91075 0xc34372843d0b46 0x740de817f0e66) (w 0x39c60d8097002e 0x20e4262803d2152 0x17d43fe8762812f 0x924399c6270286))) (q (q (w 0x10f40e0856904a6 0x1c5c7a0801d086a 0x421407489d9213a 0x131401e841301ce) (w 0x140427c88d5091a 0x419404b88390692 0x123426288d5216e 0x140427c841309ee)) (q (w 0x123425484ab054e 0x404c5a88cd6812f 0x1d8e0d485ba854f 0x1ff636789f306dd) (w 0x27ce193832d03c5 0x7025a8c0131865 0x944619c0130032 0x3122832d0411e03)))) (q (q (q (w 0x419441e506ba172 0x2df445c5085812e 0x1c2432786590dca 0xaac0c48b090536) (w 0x19ac1818c1d1076 0x5fc24684c50736 0x220c33789729613 0x41fc5784b7d9836)) (q (w 0x3345be850509fa 0x4c00c81bd007a 0x131414180972082 0xdaa83fc8d5091a) (w 0x306c48082971576 0x2c2483f82ab11a6 0x6461981bd0472 0x129406690410026))) (q (q (w 0x42141a488d5012e 0xf438e4abb8506 0x100283fc4c51613 0x6c792508586f2) (w 0x131401e8abb094e 0xa0c04b88d5091a 0x2354246907e9577 0x21f40ac8ca4a0ff)) (q (w 0x8f43c24ca5983a 0x33960ac8ce4847b 0xa42854c0cd1a85 0x293285bc15f05d2) (w 0xa3c14881c10696 0x3e5a85cc017003a 0x42e43c150c381a2 0x1e0e25590b70826))))) (q (q (q (q (w 0x1e1462482e91b39 0x219a85cc71f0e4a 0x431e55d809720ca 0x43260af81e90521) (w 0x1b8c21e869d0801 0x3b544f850cb8dca 0x43361d183a90c06 0x1fe4629c33f18a5)) (q (w 0x16042ca85f9219f 0x21d433390cd111e 0x1e2c86550d186ee 0x1e4a1a5c23b0696) (w 0x1b8c372869d087a 0xe8c0ca81bea1a7 0x1ed43bc838107ae 0x434c18b90010f0a))) (q (q (w 0x43440cacc290696 0xa3c146815d02be 0xf4073907f04de 0x104c35788d5098a) (w 0xd2e24684a90956 0x165c85e83191301 0x3a44a5815f0e2e 0x2354262803d04d6)) (q (w 0x123425484ab0826 0x41b21a5c34b1303 0x8443c28779157a 0x6f431a826d03d2) (w 0x434614782910382 0xd2c0b080171296 0x1234262803d0956 0xf47cb434b91aa)))) (q (q (q (w 0x34446a848d098a 0x42f47908e749f2f 0x4356067848d06f2 0x30a44fc81812171) (w 0x1234262803d107a 0x431c06780d111aa 0xf4863834b2186 0xd2e46a848d098a)) (q (w 0x3cd2849c01b2125 0xd2c04b834912f2 0x5844c04f359576 0xcbc1b749819296) (w 0x1f1c1638784a173 0x1a5431e8aa30dc6 0xb8486686670d9e 0x9bc147828d02be))) (q (q (w 0x13dc38484c520fe 0x123425484ab0826 0x58400b90d09547 0x2354262803d1546) (w 0x2a8e4c0848d0956 0x41b2866c60b0dc9 0x1c72868c3d70746 0x2a8a86bc03d01a2)) (q (w 0x28477d50d99f2e 0x7a40f981c121b7 0x21c0af828b21bb 0x3d1c18d83190f0a) (w 0xe041fd840d1eb6 0x1cec70587b721aa 0x9ac06780d10e3e 0x438618c8c26a1bf)))))))) (q (q (q (q (q (q (q (w 0x438e135815f0b2d 0x1f2c31e86951a65 0xbd40f481bb0312 0x4384871828b05c2) (w 0x51c86f84a709ee 0x1d843cc90d904d6 0x3440678e0b0e3e 0x131401e87091546)) (q (w 0xd2435788d5091a 0x16521a5cf350696 0xd2c4224aa38bf2 0x431c0ac8a828697) (w 0x39c55d809710d6 0x6544494abb91aa 0x104c46a84c5007a 0xa3424684a90956))) (q (q (w 0x13f417390aa832b 0x9bc14681951a67 0x13140b0815f20fe 0x123425484ab0826) (w 0x13f417790aa832b 0x9bc13687831126 0xf40ca828f0522 0x12ac20988d5098a)) (q (w 0x4720cac48d0952 0x8e40bf81bf00aa 0x2404197836b0572 0x34cc79ac3491106) (w 0x39c137828d05c2 0x12ac20984c511aa 0x34ce0ca848d0952 0x41b42d18af105e9)))) (q (q (q (w 0x1e1439187790f2a 0x70413682112192 0x5c1478291037a 0x2354262803d02c2) (w 0x34ca855c48d0956 0x41fc137828f02be 0x430c0ca83492156 0x235424684c5007a)) (q (w 0xbbc18d8784832b 0xa2c4258d3391a6 0x34438f90e121c6 0x65413580e91302) (w 0x131401e834b1576 0x41b20cac48d11aa 0x1d343c8877b119e 0x1de4836434b8e92))) (q (q (w 0x1f460de87850fa2 0x2f1427f834b01d9 0x4c00d8019094e 0x1234262803d2082) (w 0x1e2a1a5c8d50162 0x432c34f8abb8492 0x300c15584ff0dc6 0x6461981bd094e)) (q (w 0xd2c82080130036 0x123426288d5012e 0x23344f8434b832a 0xb1c37150c7919e) (w 0x86c37250d98d3e 0x300c17a81bf2002 0x1f144ac879d07ae 0x13fc27c8e0f1e82))))) (q (q (q (q (w 0x39b2601d0d90a02 0x300c21e839d20a6 0x9bc14690c721b2 0xf40b0815f20fe) (w 0x13e425588d5098a 0x1234254850109fe 0x1e0c855907e9807 0x12a4601828f04de)) (q (w 0x235424684c5007a 0x1234262803d2186 0x7a40dd478391aa 0x300e18a82ab05ea) (w 0x10f427f8fb11eb5 0x300c7a386e52196 0x4384871828b1a66 0x344705871f0f32))) (q (q (w 0x1e0c13580e91302 0x1234262803d0696 0x21c20cac19511aa 0x86c315434b96fa) (w 0x1c5a3c1c23f037e 0x58438e4981a1a2 0x41ac0e04b7d807a 0xa3c1368b09002e)) (q (w 0x4302584c03d16fa 0x1e0c3c24b7d8cfe 0x13f431e85f504da 0x42f41ea87cf09c2) (w 0x427438b88010746 0x57c394871f0e4a 0x300e209848d02c2 0x104c38d87771301)))) (q (q (q (w 0x131401e84a90956 0xbd24c0c8d5091a 0x1c8c3e8879509fa 0x6f40e090c90422) (w 0xa441368981002e 0x104c5848c03051e 0x131401e84a90956 0x18a24c0c8d5091a)) (q (w 0x3b0c0df4c038b3a 0x18a2699c3d707aa 0x16743da87ff1bf6 0x18f469990bb0702) (w 0x8ec209848d09c2 0x1ecc1ce83809a67 0x14243eb87db0f1e 0xe8c1c047db8826))) (q (q (w 0x1e143e387b11bf7 0x1f6c2708d330c7a 0x104c24682e305d6 0x1ecc6fd4d3382be) (w 0xbd43ca879b0afe 0x123427084fd0c7a 0xe8c7a1479b8826 0xea42bf4dfb873a)) (q (w 0x37ec1c089f10f5a 0x104c3ed86b50c7a 0x17d430886269cdb 0xf543e387fb100e) (w 0x41845b647fb8746 0x165448285f9117e 0x224a403d0670cce 0x18a411c88071e6a)))))) (q (q (q (q (q (w 0x16743da87ff0bea 0x15f43fd90bb0702 0x1e6c31e81d9058e 0x39b41ff84e109fa) (w 0x104c1bb84f7091a 0x1f1484841d985c2 0x18f23cdc39d1bf6 0x34cc0ec47fb8f9e)) (q (w 0xa3c146815d02be 0x39c4c0800304de 0x131401e84a90956 0x65404b88d5091a) (w 0x1ffe33f82c283b3 0x201e124823f0f09 0x1f224c0c4190be9 0x8f2699c50509fa))) (q (q (w 0x3bec0de423d848e 0x1c7c3c2823d0422 0x3cd61738fc2848f 0x424a7e1c33b0571) (w 0xa6a829c3a307ae 0x4162830c2771682 0x2c486b505987f6 0x41ae8538626a0cf)) (q (w 0x6ea83fd0db037d 0x6ea5d9cbb3048e 0x1fbc0f4863d0b42 0x1e645d982ef05ea) (w 0x419c26250938e3e 0x3e5e7cb81d8a14f 0x762855c0b10e39 0x20f20eccf9720ca)))) (q (q (q (w 0x235407381951692 0x41520ecc1d91f2e 0x12ac20990bd0f9e 0xe8c246826b0952) (w 0x26fc0da83e49693 0x1424187840f1f2f 0x3c8431e84e10fde 0x12943ef826b091a)) (q (w 0x42ee0c08784a0ab 0x104c38b50c18376 0x37da86bc4a90956 0x416482450db8312) (w 0xb2c3f7504987f6 0x1652873c4e121cb 0x6ea874c6670d92 0x6ea875ce8b100e))) (q (q (w 0x5844a550ed8302 0x2d2486b50ef81a2 0x2d268778725091a 0x129c1a983d7177d) (w 0x1234144905504a2 0x3ac5a490ef0e52 0x31248604bbf81d2 0x9ac14582e905c6)) (q (w 0x1b048448400a0ab 0xa245df8c471a66 0x1c7c394848d20aa 0x3ac5a490ef0e4a) (w 0x26fa5dfc39d01d2 0xb447cb5089836a 0x138428487ef081e 0x6fa270c7df094a))))) (q (q (q (q (w 0x38840c089bf0426 0xf5c1bc84010d42 0x12340af84e1094e 0x702270c39d04d6) (w 0xbd425381e907ae 0x138414582cb21ce 0x129a270c26b091a 0x13846998699210a)) (q (w 0x12341358f210c7a 0x1ca45df839d0f32 0x3ac5a490ef0e3e 0x1f7c82444e181d2) (w 0x87c31446a18e52 0xb44601863c8f33 0x1e667ad87991c42 0x18f42ce8ff920d5))) (q (q (w 0x1e647468e2105a2 0x1ca440087d51302 0x21a3cccf5b0312 0x1674313421d843a) (w 0x3a3471082d10c7a 0x103420a841720fe 0x51c3cc84a70e2e 0x1d84135815f21b6)) (q (w 0x3d6c7a3821d0312 0x1c7c39d848d0d42 0x7a474582468f33 0x6243cc81bb0516) (w 0x123413586a11eb6 0xb4418987848f33 0x1f3c127863d06a6 0x57c78490db028a)))) (q (q (q (w 0x1d84135905505d6 0x1a6c85d907e8fab 0xfec21f863d0102 0x1c947ad8e290f9e) (w 0x1c7c39b87290f86 0x300e20a86c0977f 0x1c7c6998ea7094e 0x26fc10987849f2f)) (q (w 0x2efc31e81b30d36 0xa247cb83a90f9e 0x1c7c246826b02be 0x2ecc5df4ff98e4a) (w 0xa2c17382ef048e 0x9ac3ea81471ff2 0x1c7c3b08725091a 0x43bc5a484e10f32))) (q (q (w 0x3b12123c0eb01d2 0x1386435886d0cf6 0x22fc43589111179 0x2ece168863c8f33) (w 0x25a5dfcd431119 0x123426282472082 0x3fe60ec88d5032a 0x3fe2824c6350d71)) (q (w 0x131412380971e02 0x12340ec819511aa 0x38f446d8872a0d7 0x41ac41e8bbf0296) (w 0x30cc11c80cd01ce 0x3fe400d84a709ee 0x23542628247012e 0x236e24681d9032a))))))) (q (q (q (q (q (q (w 0x100431e869b1575 0x236c69984fd0f8e 0xe741f2845d081e 0x60400d84a71866) (w 0x4c0de82a90312 0x91c04b8ff90032 0x76446a8195098a 0x402c41e48db891a)) (q (w 0x30cc11c88db20ca 0x4c0de818902fe 0x91c04b8ff90032 0x7640ca88d5098a) (w 0x398c25341d9891a 0x1e6c802828c848f 0x12346fd90bd04de 0x383c70584ab11b7))) (q (q (w 0xe7424684f909fe 0x131401e82471577 0x91a5dfc48d11aa 0x12342628bbf0a02) (w 0xd342bf87ec848f 0x15a43d687b305c6 0x10d421e8381051a 0x4264001826f119e)) (q (w 0x1234262803d1612 0x129427f84f911aa 0xf40748b488f67 0x123426288d50f66) (w 0x3e223d9c4a5048e 0x1f3a3f6c717213a 0xbd4165863d218e 0x1edc3da815f0f3a)))) (q (q (q (w 0x9bc1c0828d051e 0x8443e84b098006 0x432414781bd04da 0x42743f6816121de) (w 0x12943d98b090e2e 0x235424684c5007a 0x1ece27f84f9048e 0x6fc14482ab06a5)) (q (w 0x50438e8efb20aa 0x344392871f20be 0x1234262803d0162 0x12ac123825111aa) (w 0x39aa3f6c48d0f66 0x26fc04081b5013e 0x439c16881d70516 0x42ac135863d0fde))) (q (q (w 0x233c21a843f0f9e 0x1c7c3b087370e4a 0x1cde262803d0162 0x1fbc87382d12049) (w 0x1f3c855826b0c7a 0x1fb470788cf0e6e 0x2c40688e0b0e4a 0x13e427f87b30956)) (q (w 0x235424684c5007a 0x1c5c20685648e6f 0x12a425380b101a2 0x1234262803d0e6e) (w 0x6540ec824711aa 0x10d42068ea48e6f 0x129c2b280d11c16 0x91c39b85010952))))) (q (q (q (q (w 0x123446a84c5007a 0x25a123c1d9032a 0x213239bc24720ca 0x35447e147b39222) (w 0xd2c3d9887310ca 0x1ccc2b4434b907a 0x2ebc7a08435087a 0xd2c0c4824904a6)) (q (w 0x7040de84c502fe 0x39c00080130032 0x33424688d52082 0x25c25284ff09f2) (w 0x140427b8737048e 0x41020cac19503b2 0x25c24684a70036 0xb4a04bc195048e))) (q (q (w 0x308c449419585f2 0xe9446d41d990ce 0xbe61f18380848f 0xd2e1bc83a52179) (w 0x41ca399cc0710f9 0xd40de47378072 0x1cde39b84c90076 0xd4c1aa824f0289)) (q (w 0x1ece0af82892002 0x1e4a3f6c67f1075 0x104c5e0862f0aba 0x12a42558d1b216e) (w 0x18ba46dc251207a 0x27c42068b09882a 0x1e4c20c8ff49693 0x1cce39988be977f)))) (q (q (q (w 0x2134611cedd1075 0x9c6f847338e66 0x1bec4264df18b2a 0x1cce2918733108a) (w 0x2efe81e84dd177d 0x1002399c7331095 0x2f02584cbbb1612 0xd6c2b0862f082a)) (q (w 0x382c39b815f0512 0x236c128903d1612 0x1cda731c525091a 0x157c705835b0512) (w 0x40f473184a71c1e 0x398e24688db04a2 0x10545e082e906a5 0x40f46d7862f0dba))) (q (q (w 0x1ecc39b4e6b84a2 0x10043e287671c16 0x129c2978e6b081a 0x236c7318bbf0e66) (w 0x25c2468251207a 0x19fc1988bde8e67 0x39ae38488be91b7 0x22323f6c7ed17bd)) (q (w 0x2252752c6fd0df6 0x21d2735cea51cd6 0x3e2635286fd14d2 0x1fb27e1cc0710e9) (w 0x20f23f6cfc30646 0x6fa7e1c7ed0dfa 0x3f0c4264ff580aa 0x1ccc04b884b0a46)))))) (q (q (q (q (q (w 0x3fe602c83e29f87 0x12ac802c4130f25 0x14bc298848d0952 0x17e45de500b8a56) (w 0x3f0c8058096977b 0x20ec0a58b869f87 0x1ccc7e180cd107a 0x3f0e38e84c88e67)) (q (w 0x1f5c26480e90e31 0x402e20985090fb6 0x1322812c0e90179 0x1c7c123904181d2) (w 0x14a42958f2713e2 0x12ac68d84132016 0x9ac71390ef0952 0x42241f14247891a))) (q (q (w 0x10ec21b86a1061e 0x13943f585350fde 0x436c3e5863d0f66 0x1c94705905502be) (w 0x33c38c875d0e3e 0x12341358e27048e 0xb443f747b3a1de 0x26fc2d587cb0c7a)) (q (w 0x439431e42d184d6 0x6240da87cb0516 0x110435083e305a2 0x9ac29a843b086e) (w 0x199c2c942d18fd6 0x224c7fe88bc8d43 0xa2c0ae86a11196 0x180430383211d16)))) (q (q (q (w 0x3d1c2f585ab061a 0x15f43e785990312 0x413431e83d31e42 0xb441ff83fd09ca) (w 0x1e943928e0b0a46 0x9ac1bb80cf000e 0x1a7c16946a1891a 0x57c14485970632)) (q (w 0x1b742d542d384d6 0x43723d2c1891e8e 0xb2c17a81d5010e 0x21e3d287cb0c7a) (w 0xde420682d30516 0x14bc29881230802 0x9ac0a386a121be 0x1e543ae8e0b091a))) (q (q (w 0x1ce400387570e32 0xb42165c0cf0e36 0xb460678e0b091a 0x624350c6db1d09) (w 0x21a7fec2b1055e 0xa2c7fe84c307ba 0xb440a3812305a6 0x13742849059081e)) (q (w 0x1a1c3d982cb094e 0x1e543ae8e0b0fbe 0x1ce400387570e32 0x25c12380cf0e36) (w 0x12341358e2721de 0x94c0a140878e66 0x10547318be70c5e 0x3c9c70784a7081a))))) (q (q (q (q (w 0x1c7c3ae80870a52 0x91c0678e0b0e32 0x9ac71390ef012e 0x211a043c733091a) (w 0x1a9437881238cf6 0xb2e81e8400848f 0x42dc40b87290476 0xa34137829102c2)) (q (w 0x1646248c5e85a3 0xb4e4f887c512b2 0x1cce21b84411b5d 0x58413682d105a6) (w 0xbac85b8291051a 0x1c5c85e8fc285a3 0x16aa169c48d04de 0x1f840c2853515ae))) (q (q (w 0x1f243c889590f8e 0x16ac0da83e28e73 0x1d5e3db87cb0702 0x1ece0dc81b50441) (w 0x1eb42bf81850b55 0xc7c3d983e30702 0x14c43ab87a90f16 0x1ce421b84430882)) (q (w 0xb9c35a8e6d0c7a 0xb4c147828d02be 0x12a428282d10a02 0xb4624684ab1a36) (w 0x1640c1823f037d 0x201a0c1c9f112b2 0xf8c0df83810f62 0x10dc26480350076)))) (q (q (q (w 0x57c13681830876 0x1ed43e742d38e6e 0xec1f185ab0702 0x132421b8441006a) (w 0x1ad473681830c7a 0x57c169828d05ce 0x141428082d10e6e 0x12342558d1b0952)) (q (w 0x8443e890b08307 0x70431c826d05de 0x5c1478291037a 0x14140c1800102c2) (w 0x123425484ab1a36 0x1c7486884c88307 0x129435f84150e2e 0x1c6c3bb82850c6a))) (q (q (w 0x34424682870e6e 0x1c748224285819e 0x123439b871f1a66 0x129c168c0cf01a2) (w 0x60c2468287050a 0x1b0420a82ca850b 0xbac6098c49188e 0xb2e272863c850f)) (q (w 0x1c74264834b1e42 0xb4e24680cf01a2 0x1afe33f83310de1 0xa2417390931eb5) (w 0xff438e8f970992 0xa1c169838107f6 0x382c39287b7215e 0x123414280cf01a2)))))))))) (q (q (q (q (q (w 0x201a169c183094a 0x1ec42bf863d0d36 0x6fc2d583810f5a 0x132401a803b07c6) (w 0x3a8c21d84370882 0x311c601848d01a2 0xb4c39b82891346 0x60c2468285094a)) (q (w 0x28423d9c097010e 0x27c41d287d180b2 0x14a429286c1082a 0xb4c39b82890f66) (w 0x21c0c180d1094a 0x1322169c48d012e 0x1d343d9c43b01da 0x123470580070802))) (q (q (w 0xf8262fc0cf01a2 0x14d2731c3a500b2 0x1f8412883532002 0x137428087c50f22) (w 0x3f0e3998f978a0a 0x1f1c0c583ad16e1 0x1f8429a86970c7a 0x14042468d330f22)) (q (w 0x3faa0c5c50509ba 0x1e8c3aa8785063e 0x8fc358863d0f8e 0xec0df85ab0c4e) (w 0x110429884c9006a 0x3f0c0c5843b086e 0xb440af828918be 0xb4c25384dd0a0a)))) (q (q (q (w 0x25c0c180cf050a 0x1d5a0c1c48d010e 0x3a421b84410e52 0x39b431e84c90e72) (w 0x14140af82e70d6a 0x252c68d828d0a02 0x389c87784a90956 0x41fa0c5c48d04d6)) (q (w 0x38840c089bf0426 0x1cd4135815f0102 0x1ad414540818e32 0x1f2c31e869b0102) (w 0xf743ea814715be 0x10ec21b84430882 0x140425285051a66 0x1d7438f87251c16))) (q (q (w 0x389c0c580cf0e32 0x206877848d04d6 0x311c0c4828921d5 0x1c7c272863d0f96) (w 0x62c70590ef019e 0xa16246826b1c4e 0xb9c11e90ed0f11 0x389436081430512)) (q (w 0x14d420684150ad6 0x8f63f5826b0802 0x9ac14581b92079 0x26fc10981ba85a3) (w 0xa2417787890302 0x1f2c31e869b05a2 0x11041c083e315be 0x8f41fd843b086e))))) (q (q (q (q (w 0x2042538287050a 0x1c7c3db90af0eba 0x33c70587190e4a 0x43bc04380970316) (w 0x60c246826b1c4e 0x2cec1eb907c8103 0x1ca405c80878992 0x422c26441838702)) (q (w 0x1f843a480ed0a6a 0x1f143be906d0f22 0x168c763418b837a 0x62c84c855d0992) (w 0x9d483481bd20da 0xc00e837d002e 0x1dc43be87ad0306 0x346c3e2878f0802))) (q (q (w 0x123425484ab0826 0x5c3bd906c8317 0x3b438e874d003a 0x110426485a50172) (w 0x12ac31c818b0876 0x1dc483a418b891a 0x10ec21b8ff8847b 0x8f43da87c50702)) (q (w 0x62c00280010e6e 0x12a42558d1b0826 0x62e0408097091a 0x2efa11ec4131d45) (w 0x1ccc11e427584a2 0x168c8008c42847b 0x6f426482451892 0x5c076906d0382)))) (q (q (w 0x3b63be8003003a 0xa1636c86030ff5 0x2f04143c1f10381 0xa146d7862907b6) (w 0x3b44f887c504a2 0x14c43e287910e92 0x25c68d818b047a 0x123425484ab0826)) (q (w 0xe043da877081db 0xd401d83e32136 0x421d84370992 0x426c01d84c88317) (w 0x27c43b883a500b2 0x8f6000818b0f8a 0x12ac68d90050951 0x2d1891a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(18,66800826099900788803485832),(56,923348437818286213),(64,50779349004302458756177961),(67,26858348636326248249874282378046683946199619256324),(74,549707644132965457773498335366),(75,6198574434810541547561),(84,62871669684270893737582734),(91,155037179535383),(100,14161494171),(101,959366236768223379),(109,117110136447123),(113,117110136283270),(118,1873431396837248173923295335710807985559339014),(132,9076838537839242788999),(145,17114783846),(149,999917325514866823),(156,67103426624814251081130126),(158,67103426624814250410000526),(173,1139534413736370321),(193,2507405177298556357423798959169145481440218120577909571588),(197,17281890989542605986325909657476210695),(202,52507021154371744473241575591072071706),(213,609136625549358428175966994566),(236,475422778704764485921533329460),(237,220455974060076),(268,30239925592079),(270,1216014784571498502),(280,67102983767830900373586054),(283,140750441848977),(286,17281890996971757489993174035596648455),(291,9445881522747390541926),(304,106115355779217),(314,37480537763218633274171433),(322,14905541229739265114162),(323,4021858608821228085256),(331,103366241058964),(336,9445872482560035258516),(339,6752183940747769995358),(347,105014636109975),(348,104465886920854),(352,1107989974220185750),(357,441404996392206386),(360,37480242610805455710699540),(365,119859586490514),(366,9076897086833086128283),(367,68727664451629),(379,4575067281746565644332),(380,802216580480057762345920823300),(401,106115690905654),(404,12953575596),(405,140200686117036),(409,12953239688),(410,1148557006153900192),(413,140200551833772),(419,628940642424331266672850813070),(421,27204041057644087159070738),(427,292768064666337297),(430,968391031162069127),(450,1139527817807634633),(452,1040453574142902404),(471,12027664488512367419431),(481,122060220784775),(512,224306412503116),(534,1121513419298078868),(535,16913375373),(546,69824827482127),(547,38387453479846891496267846),(551,77379554490082365961142422),(576,123709689569425),(601,120960574849172),(605,633901773859782876769910694036),(616,122060220711062),(619,140202162593927),(624,633902378359356463903989825588),(633,999917328266281095),(634,9408852908469007302810),(667,4649007398023202455628),(684,628941247698974383220416757902),(703,26106183779),(707,1153060609539408053),(712,129757942939812),(715,2576009637332894140240437096529924),(719,4095641109555126394930),(726,1076488417469587590),(732,1071984270166769830),(734,9408979025203169960124),(750,139104932913353),(840,17181909224),(841,192970331111500),(848,123315119533106292343693362),(849,14905536733288342437946),(863,9445881521098123124919),(872,1153060608667254972),(874,1148536116574019782),(889,1153061708313116862),(890,631423777164660390964994629766),(907,2804229396311381688324),(908,213856219611140),(909,216055242866692),(910,243207025469734916),(911,218254266122244),(912,1121526065158439108),(913,213858904293420),(914,222652312633348),(915,3318039),(916,224851335888900),(917,76171329691788977974313096),(920,3318025),(921,468426593350983721),(923,3837314625581896466439),(924,141573915782904796896424579971867103035433),(927,3219733),(928,3252501),(930,3318037),(931,3350805),(933,3252503),(935,139104663568468),(936,3350807),(937,3186971),(940,3318043),(941,3350811),(945,74357498236005667501957255),(946,3318049),(947,3350817),(949,3219749),(950,3252517),(951,3285285),(953,3350821),(954,468412297619251205),(956,3252519),(957,3285287),(959,3350823),(960,216057927548972),(961,3984965138266129244168),(962,217707194990636),(963,14757656497436332810258),(964,222105241501740),(965,224854020571180),(967,213861052039244),(968,216060075294796),(969,4575224926977527496780),(971,3219773),(972,67707963335075671623598132),(973,20937856175258782038920940121953353778),(974,3350845),(975,3187007),(978,314468205850253729818286137385),(980,3350847),(981,1121499673590669445),(983,3219781),(984,3252549),(985,688323377040990087716052025350),(986,3318085),(988,3187015),(990,3252551),(991,3285319),(992,3318087),(994,222657145061452),(995,26643054691),(996,217709342736460),(997,27381252195),(998,26374619235),(999,27112816739),(1000,436889300727308295),(1005,307038147393944828785136803844),(1006,3318109),(1011,3318111),(1012,1153060604975915181),(1014,77380661434346619024179254),(1015,15053110685878018850874),(1016,14499708363666732302394),(1017,3187055),(1018,3219821),(1020,1040435979809554582),(1022,5192923329947298464132500059840606),(1023,9408695262138332397718),(1025,40136738152465),(1027,217707195015209),(1028,9298280533713791295624),(1031,7859195771097120219196),(1032,9335065928324669931654),(1033,138542827675701),(1034,18135842856281024290144260),(1035,18135842856281025699545094),(1036,8560329705973257527462),(1037,8560329705973257527465),(1123,1157494381789249600),(1126,463922444504809545),(1127,463924093772251215),(1128,1035927977974374454),(1129,69827377741886),(1130,51682885672982),(1131,563009333223923780),(1132,69825297276990),(1133,1148557008100139191),(1134,3837386676579804168214),(1135,463922444504735766),(1136,113260906021007),(1137,1071984270166614182),(1138,69827176489022),(1139,1153061708313116883),(1140,67624126308374),(1141,15101321420),(1142,423386197419933718),(1143,34088551882774),(1144,1148557009912430812),(1145,9445881522748330311893),(1146,50583374045204),(1147,9482775006496293314710),(1148,17114521810),(1149,10134634628),(1150,1237124),(1151,119859049816219),(1152,1134995625105686592),(1153,15100723336),(1154,9408979022452780179644),(1155,120960574963893),(1156,54406237215673329505435688),(1157,51682885673030),(1158,1157562001888608320),(1159,9445881522748867182780),(1160,1148557007965921461),(1161,140202833838273),(1162,9408979012007419617453),(1163,1148557009912496360),(1164,544996034964226096),(1165,82472499675200),(1166,118211661512887),(1167,140200014823574),(1168,140200014921878),(1169,1049444274347180072),(1170,9003074081740625051817),(1171,74357498236005668642955430),(1172,968378385771675798),(1173,7084351447509968093238),(1174,127008023060627),(1175,139104933036257),(1176,135255031472338),(1177,572017632124526614),(1178,572017632124526662),(1179,9445881522748867313852),(1180,122060220735623),(1181,572024229194113079),(1182,9408979022453115945148),(1183,10067443776),(1184,105007051849766),(1185,9999908916),(1186,1112523260997050516),(1187,387322213545590788),(1188,106115355779241),(1189,30240126828564),(1190,136905774579798),(1191,756686656652083240),(1192,900801844728102964),(1193,136905574121655),(1194,1143996227424780340),(1195,572023680042401840),(1196,3320765255823988736044),(1197,140754200461527),(1198,140754200461495),(1199,1121531563521679529),(1200,968384434159108228),(1201,4462608007834487754805459173163060),(1202,140754602696880),(1203,1121517267924459668),(1204,1148522370866495638),(1205,855784545856962695),(1206,1148541612990840974),(1207,77078355922228152618000549),(1208,77380587606836832189685934),(1209,1098981675453816980),(1210,1044947826982305928),(1211,105015844151461),(1212,810736450055700532),(1213,954851638131720256),(1214,47834460618772),(1215,123709488152726),(1216,1639378441399410732),(1217,116010759012502),(1218,9335052421375286984858),(1219,7010483406423381401742),(1220,117110941851817),(1221,1148518522240155798),(1222,382843355748802580),(1223,140204444647617),(1224,140754602959056),(1225,100615448477828),(1226,12282159236),(1227,9003056067341779640453),(1228,117112082866324),(1229,110510986133649),(1230,35738288988192),(1231,88515048603696),(1232,110511657238673),(1233,69827377725500),(1234,571992890495336480),(1235,571992890495352870),(1236,16712122600),(1237,572025878327337013),(1238,32989040255012),(1239,138554371514540),(1240,1044959372659728548),(1241,563000534983155732),(1242,45633759518740),(1243,572010484829143110),(1244,53332622778400),(1245,743151116342337574),(1246,38387195238940657437827113),(1247,34088551882790),(1248,9445881522749001547998),(1249,88517196365904),(1250,3320765255821304053764),(1251,2140029502323630850052),(1252,3320792278522472734724),(1253,9298258019017209512132),(1254,9298226493818341236872),(1255,139100905971886),(1256,77682818922115706425475220),(1257,130299107868720),(1258,76471236595698683505442950),(1259,130300517498940),(1260,17282053248817621515780441217660239878),(1261,91812912316438),(1262,572010484829167686),(1263,9335151507164628623556),(1264,1139538264241840292),(1265,1098984424098644141),(1266,77380587633871627382128813),(1267,81919790981188),(1268,9076897063191639670932),(1269,75566866777478066511241399),(1270,118210453495989),(1271,73753035303646262333161492),(1272,3320765255824928448516),(1273,106115691372716),(1274,9408695262137929769110),(1275,69827377856604),(1276,571992890495377446),(1277,53332622934089),(1278,122601385640006),(1279,69822679752751),(1280,436899746289025041),(1281,35738154770464),(1282,140754200477928),(1283,53332488560672),(1284,562985691710398496),(1285,562985691106377760),(1286,140204578291884),(1287,328798509677723656),(1288,436889300727308296),(1289,30240126844950),(1290,68727664549933),(1291,4686036011750017957937),(1292,53332622442513),(1293,414377898519330836),(1294,73753035303646265017598037),(1295,563017029469773901),(1296,9076653868811292082326),(1297,12148088979),(1298,1098981675453816996),(1299,1040433780048076967),(1300,1098981675453817005),(1301,67623992074260),(1302,32989040254996),(1303,562985691240636436),(1304,75566940623001156505264275),(1305,563003285440110624),(1306,4058752127206357917734),(1307,563009333223923732),(1308,106115557138606),(1309,68725651431484),(1310,563000536661000252),(1311,9003056067342383816868),(1312,1148518522240204950),(1313,1098977826827509908),(1314,109960827248721),(1315,9335178535359059820717),(1316,1139538264241578148),(1317,4827785482278566801817606686490711),(1318,69825297104947),(1319,436895898602676292),(1320,9408965512754617868478),(1321,14462535618802949210158),(1322,141304224751742),(1323,47834460635158),(1324,9445881522749001547966),(1325,105007051751446),(1326,950329346873811014),(1327,1098995421160382485),(1328,1044959372659425413),(1329,47833453846550),(1330,572010485164728352),(1331,468414496172720145),(1332,1148555359906676919),(1333,1121531010141839510),(1334,98410317651988),(1335,83016819294246),(1336,120960574455941),(1337,1098999269653364937),(1338,1148553160883421371),(1339,16712057063),(1340,100616052572296),(1341,136905708339413),(1342,103366643851433),(1343,7674764365755724210318),(1344,13490110609),(1345,10738647061),(1346,999887088206897294),(1347,617050328923709510),(1348,122060220833975),(1349,292766963879641105),(1350,87970997764105),(1351,1121499673590669476),(1352,110512261300372),(1353,79171347292193),(1354,9664471121),(1355,53332622934033),(1356,35738154696721),(1357,136905708339381),(1358,76171329511625752231428244),(1359,99517748904069),(1360,138551351550127),(1361,9335151503864080212132),(1362,1013430876867526816),(1363,8302025743298712887456),(1364,544994933439070225),(1365,1098996520874180756),(1366,136901949841586),(1367,17181909193),(1368,495453140528291910),(1369,4058752127208035762198),(1370,9445602264933125587089),(1371,9445881489759759761553),(1372,14295408774),(1373,20937856192591756162153659048044961798),(1374,69827176489054),(1375,140754200477909),(1376,136904701427878),(1377,1148549312122667180),(1378,77380070868302693309612176),(1379,1108009218089869510),(1380,77077322904565522776719508),(1381,140754200461543),(1382,9445881521099733999806),(1383,810727103200305204),(1384,1121524412534292534),(1385,1107994922022486151),(1386,139654017376430),(1387,38387490413869084560539692),(1388,3837386689776091471910),(1389,17181909238),(1390,1071984270166646959),(1391,4058752127206894788649),(1392,572013782222954537),(1393,11208491143),(1394,1098977826827403397),(1395,16712007863),(1396,554003234286264390),(1397,1013432524188377234),(1398,9445872500153832251552),(1399,1144051210187161672),(1400,69827377872990),(1401,1153045214095081632),(1402,9003060563795521085588),(1403,9076870067985174544455),(1404,9076838540034976899143),(1405,10738647173),(1406,1121517267790217349),(1407,117111142907997),(1408,2040039),(1409,468414497984487432),(1410,8486403092793753395252),(1411,9445602264932722991264),(1412,123314270960358154520010800),(1413,140750441906321),(1414,1040435979809603759),(1415,3837386685925653004295),(1416,4990022472863264745527480802885670),(1417,9445602261084499468448),(1418,1148524020133937318),(1419,103366240837765),(1420,1035937873579024425),(1421,107764153352301),(1422,1035945576267300947),(1423,9076843046387410083975),(1424,117112082825397),(1425,69827377815646),(1426,5030646720144626139966433471561894),(1427,124807187701924),(1428,9408884439714182512806),(1429,124806717800596),(1430,118211795779765),(1431,9445872500153832145056),(1432,1148541614467629206),(1433,3837283095438514528273),(1434,77380329122715877623849120),(1435,1040432131183132807),(1436,1143993478645424169),(1437,463918595878494230),(1438,4058752127208035786790),(1439,1108016912255041711),(1440,9445881522745175892149),(1441,1107986125795221654),(1442,572014334193565744),(1443,572013782424223761),(1444,31435392075233984246054916),(1445,109407715909714),(1446,8560329696077853819015),(1447,1148541614467727510),(1448,468396903785209861),(1449,572016533284118576),(1450,9408965512753543889007),(1451,12148162693),(1452,8191210153273300615318),(1453,999899734335553686),(1454,9445602261084432236694),(1455,1148518522441531542),(1456,1148524020133961878),(1457,8781650092015966797969),(1458,4685941425714160541734),(1459,954842291477291049),(1460,6494006103054195196039),(1461,1153027619291496608),(1462,1153045212618424492),(1463,1121500773102297223),(1465,77380661420849021262217422),(1466,1148555909729329329),(1467,139101174472878),(1468,130306154496048),(1469,1035926878865449012),(1470,1148524020133937302),(1471,9002970490149545255045),(1472,135803981529221),(1473,106115154362518),(1474,864770297587703849),(1475,12282232980),(1476,69827377872958),(1477,17181909207),(1478,37782953658532082641051652),(1479,17114259637),(1480,9445881518899099713708),(1481,1121500773102297238),(1482,136904768676053),(1483,4685936913317500477481),(1484,35738288914449),(1485,9334876759545986842757),(1486,98964435640381),(1487,824251651749724292),(1488,117112149426308),(1489,990909028157669508),(1490,9003002017000365129797),(1491,532369531816794499237045960839),(1492,9261305965378909757502),(1493,1098981675319574661),(1494,3136320334185749331972),(1495,468427692459982856),(1496,9076766473646993752159),(1497,441397847687389234),(1498,9445881522749001416894),(1499,869298093987987519),(1500,69825498669118),(1501,224306882363473),(1502,9335151500565008507053),(1503,4575260957424149569584),(1504,4575283472122610548780),(1505,34088551628819),(1506,53332421550148),(1507,572010485097603104),(1508,5963285945831363328468749115490310),(1509,77380661434351023514378446),(1510,1148540514956067020),(1511,45633893752854),(1512,743169262042349609),(1513,4575080794195117850668),(1514,140204712845505),(1515,3837386691973973729321),(1516,7674777890300112208007),(1517,68725181653069),(1518,247725470047715335),(1519,9408979023552426025150),(1520,130299510718544),(1521,9445881489759759892640),(1522,572014334193713222),(1523,53332018831392),(1524,572016533284118608),(1525,2361457992901419450412),(1526,309517654655811806194563448873),(1527,4648867771589467684908),(1528,4648867771589669011500),(1529,9445602263833278414911),(1530,549493036112371767),(1531,118211393142934),(1532,68725651243067),(1533,9408965508355497582782),(1534,118207634620548),(1535,14429642884),(1536,69827176046639),(1537,563000536124137532),(1538,9408979022453853921468),(1539,1153061709319749815),(1540,1139542110049312935),(1541,3837386676580274069545),(1542,30239858483222),(1543,247725470584791078),(1544,68725651152941),(1545,68725651284027),(1546,1004420927289540672),(1547,468430992672219143),(1548,3837386691975785865248),(1549,106115557138556),(1550,1139516820879220884),(1551,1135029716073300092),(1552,11732696752056584101934),(1553,140204712927286),(1554,1139516820879220900),(1555,69825297104955),(1556,69825297129531),(1557,130857387614409),(1558,9445872513900345000045),(1559,572024229395554336),(1560,9002898420463094104198),(1561,468400752277233669),(1562,1837528577391312965),(1563,1040449725718405270),(1564,122604070346814),(1565,105011884277854),(1566,9076766462650871070886),(1567,118207567093831),(1568,118203875909655),(1569,69826370846779),(1570,4685936918815998361673),(1571,68725584339004),(1572,1819489987478298665),(1573,571992890025566240),(1574,4648863265240792809516),(1575,103912372674652),(1576,50583642480708),(1577,12819292332),(1578,131400163344478),(1579,67103315764164038528655398),(1580,122060219670551),(1581,138553499295951),(1582,887284450118410310),(1583,1927051767851252924138447939215366),(1584,1824027674583752780),(1585,1783495277937418316),(1586,1004420927826411592),(1587,15100723209),(1588,14967038156),(1589,140202162446514),(1590,3837359659931050475552),(1591,906210193905181372407999758382),(1592,77078245480477032680317118),(1593,1130537659036631188),(1594,9076798001593969074199),(1595,9297978721614351212598),(1596,4501446951832817950743),(1597,981902929958609095),(1598,68723839180832),(1599,1040453574143320214),(1600,1044949476249747589),(1601,77380661420850670529659086),(1602,9408965512754617835710),(1603,463906499438460975),(1604,463901001544548359),(1605,140202431144134),(1606,42374132388109497791028127430919815206),(1607,563017030878896181),(1608,436900845800652817),(1609,727939573918184966781059522583),(1610,100616454529047),(1611,104465885880343),(1612,1153045213558153376),(1613,68010157747887788702957702),(1614,140204444647649),(1615,110510717608068),(1616,905323041642430596),(1617,110513066606725),(1618,9334921795540850835510),(1619,9445881522748464226476),(1620,139104932864183),(1621,1139534415078654100),(1622,524947029589566521212081873028),(1623,4300366066397728991312269945208964),(1624,119859452272786),(1625,1035941177416278153),(1626,136904298913985),(1627,17114800353),(1628,1107986125593673863),(1629,1108007568553951415),(1630,9408979019154983493822),(1631,99516540919941),(1632,139104933036225),(1633,122602056810576),(1634,16712122569),(1635,1099002564899086405),(1636,609136020496080754009288392838),(1637,74357424376962982666748038),(1638,9187514494832574906515),(1639,10738532487),(1640,1187975),(1641,136905573867703),(1642,56631426146377),(1643,69825901346878),(1644,10134536324),(1645,118208238592135),(1646,1035937876733272169),(1647,10738630791),(1648,9003056050848098713748),(1649,9113515823514512384134),(1650,1139534413736353968),(1651,135805256892580),(1652,314465183056053325130361192492),(1653,959370086871089300),(1654,453117490250211826354417614911),(1655,453124442385452955703035224137),(1656,1148553159809392751),(1657,1153058410180968679),(1658,626471412470925673997553410196),(1659,136901480038575),(1660,4685936918815998386249),(1661,463922444504834121),(1662,720658413684662405),(1663,1108003720128938134),(1664,120960574890132),(1665,1121523314097315975),(1666,74357424264358147099312296),(1667,104465886789671),(1668,97314161918056),(1669,572008835561693263),(1670,69824827482185),(1671,1098999269653364805),(1672,1098999269787607236),(1673,9445881505702342967468),(1674,869299194305134737),(1675,9408965514402811355326),(1676,563000535318634528),(1677,52232909922324),(1678,9224480056519031406770),(1679,572025878730129458),(1680,1121520017173348545),(1681,1135037411111706810),(1682,463901001544704022),(1683,571992890495205393),(1684,1153058410315284681),(1685,140752589668572),(1686,549493036112338997),(1687,1121523309331857470),(1688,77380661294717441678770326),(1689,1783494178157273166),(1690,1405087158299679304490704158393970906173194246),(1691,9408884439714182586569),(1692,103366241099924),(1693,441397847553171511),(1694,17114521813),(1695,114362699792517),(1696,99517144924307),(1697,12953239700),(1698,14429716613),(1699,1040449725517054102),(1700,8560239617486827618436),(1701,12953223191),(1702,110512261218452),(1703,1153061708312993982),(1704,140204712665261),(1705,1787953244006555652),(1706,1139534415078768788),(1707,17181909161),(1708,140750441922748),(1709,1108003719927685270),(1710,123708011364500),(1711,1121518367436087446),(1712,92918800089233),(1713,1153058410180960457),(1714,1098995421161300116),(1715,436884902143926289),(1716,4686035998007800373303),(1717,136904768757953),(1718,1013431975908999261),(1719,572024229798092855),(1720,1013427027905642644),(1721,1108007568553951367),(1722,1121518367436087431),(1723,572025879065534519),(1724,1112523260527190164),(1725,7859195749650737307698),(1726,81917643235378),(1727,106115489988780),(1728,8560329692229227577479),(1729,9408884439712504553607),(1730,138003609215111),(1731,1139534415682830529),(1732,123709488177287),(1733,87970863448199),(1734,13490192519),(1735,69827377815614),(1736,120960574890165),(1737,77379812613877415105822880),(1738,17114833145),(1739,14295834771),(1740,1099005867930976420),(1741,1139534415481462938),(1742,571992890830938160),(1743,1153061706366836926),(1744,1153060607123661005),(1745,571992890495352854),(1746,571992890495377430),(1747,495453138514878481),(1748,138554371571901),(1749,1108007568822427783),(1750,1121531563521925289),(1751,495453138984640553),(1752,562985691106394148),(1753,17114800360),(1754,16712007895),(1755,122604070223934),(1756,103908211408928),(1757,81917643251765),(1758,7933032307332180639879),(1759,609136020754357694537387278470),(1760,563003285440184388),(1761,120960709206197),(1762,135254628819094),(1763,9076622340864584368191),(1764,1108007568822427798),(1765,53330676531217),(1766,1107986124788383891),(1767,110511657238663),(1768,110513200824455),(1769,752158319288533062),(1770,626473226745130336671731679280),(1771,7932955736241568268438),(1772,120960574963913),(1773,1148524020133838998),(1774,1139534415078768836),(1775,1148557009039925461),(1776,1040432131183288470),(1777,117110136520868),(1778,15100723348),(1779,13221675141),(1780,1013430876397371487),(1781,16711753911),(1782,100617461989524),(1783,110512261300374),(1784,73753182877616450571665549),(1785,100617462030484),(1786,12147925126),(1787,2089249138005804045390101610545156),(1788,139654017433777),(1789,3652860698394811244615),(1790,1040435979809603750),(1791,9408911461862038323398),(1792,1837528577726980174),(1793,38386715538020300621275180),(1794,73753182904654541010337960),(1795,727940178971584252433408524294),(1796,127006882062505),(1797,1842018980395655174),(1798,563003285440069692),(1799,1837521980522930254),(1800,123709689569481),(1801,77380587633871626241040558),(1802,12752183462),(1803,927845989125062799),(1804,67103426629303556386209934),(1805,563017029805056045),(1806,28110661563314022130049030),(1807,122060220711095),(1808,1764713253186827332293595865694212),(1809,16040902799),(1810,563000534513369133),(1811,391858251249369095),(1812,12027736547755672788998),(1813,82473305383048),(1814,572010484829167638),(1815,572025879065796695),(1816,9445854496202562379957),(1817,121504558719036),(1818,1148541614467629239),(1819,631424986976139899957829845014),(1820,1139534415213011125),(1821,1098994319703179412),(1822,66498041337265354529800288),(1823,9445881521098727366846),(1824,1139538264241643693),(1825,5132068673491827663548964063805472),(1826,76473782561597640269111313),(1827,4021858626415561875526),(1828,140754200223925),(1829,1153061705090981983),(1830,1067469673342738564),(1831,9261373532570748764310),(1832,631423777755100336306609701014),(1833,1148554810553598177),(1834,1148524020670898357),(1835,1121523864859746468),(1836,572025879535558743),(1837,563003285574426644),(1838,127008694321367),(1839,563003286044188745),(1840,106115422920873),(1841,3837314620635906121735),(1842,4990047236500344315685013342699654),(1843,824251651279978631),(1844,136904298733737),(1845,1157564200911634496),(1846,15952622436367634313726001083280932868),(1847,8117432152838212681792),(1848,905316444572663956),(1849,1153045214430617760),(1850,572011034853392434),(1851,37480131907821365780660300),(1852,4685909891720273322016),(1853,114905475432480),(1854,1044945627622998087),(1855,92919471177861),(1856,617050328923709508),(1857,968379483134885942),(1858,1837535725022232626),(1859,314474552489432276285918879799),(1860,9408979023553500029150),(1861,33539064520742),(1862,3837386668333064380454),(1863,4058752127208774099017),(1864,40545916528959928319303275651009159238),(1865,77078356151936474907336882),(1866,4058752127206894526471),(1867,2576123541116168344188773646614532),(1868,54432000286740),(1869,1134976383651856436),(1870,1044935730206638215),(1871,118207634522244),(1872,116560313360519),(1873,4649011904371877331020),(1874,1157565308946088000),(1875,2535511675048994654128691340165124),(1876,30239120080915),(1877,47832447107091),(1878,13503584176538181550119),(1879,234198726703366148),(1880,3837314627233714348040),(1881,1315079681783144452),(1882,1747425245675167748),(1883,118209648001171),(1884,123708011348104),(1885,77078245480481981489201327),(1886,77077544414117043620905126),(1887,9408979025203304448222),(1888,3209981195393813356548),(1889,57179973738535),(1890,9445881521099733999809),(1891,37480759160173565156376652),(1892,563017029805154349),(1893,10256777048639016419346),(1894,122060220457095),(1895,122060220211335),(1896,127008694263955),(1897,1040455223679312073),(1898,69826371084375),(1899,572017629976780822),(1900,15053002574194771812358),(1901,38386900045993434027507756),(1902,140204712927415),(1903,9445872513900345000109),(1904,1022438075987951764),(1905,53332622811168),(1906,136905573720233),(1907,1044935730676441223),(1908,1121530463203934262),(1909,1035920832222511120),(1910,83019436843090),(1911,30829305680793252013326340),(1912,191870819483724),(1913,1121522763334205512),(1914,1108016365720494249),(1915,9298059812248247607377),(1916,27203967239144242988359686),(1917,2656412220204165152772),(1918,1623493642813708484612),(1919,17531416839961858464342022),(1920,468410098126069765),(1921,1121530461124223145),(1922,495453140125556784),(1923,92919471194247),(1924,14905261978522136944672),(1925,3837359664329499680836),(1926,29319771904422481077248004),(1927,4058752127205888040982),(1928,122060220588179),(1929,8781690621112601616550),(1930,3542193746401240399948),(1931,67103316016415098771914884),(1932,18135842874295424141901830),(1933,1062977068563013765),(1934,572024230133956687),(1935,572004986935435337),(1936,29924124151777002802028565),(1937,105565801316527),(1938,234199826416320516),(1939,1783478785128718412),(1940,9187334333253415149718),(1941,77078245480485829779841196),(1942,222854899623056136557652131844),(1943,120960574890117),(1944,9076870067985173766183),(1945,10738630679),(1946,68723436593188),(1947,10738532375),(1948,130857387352233),(1949,563003285440184340),(1950,572025878663061566),(1951,963883583378350217),(1952,30830929165428868883472390),(1953,459421593857802316),(1954,1108003718115508390),(1955,463904850171043881),(1956,3837386668332997222408),(1957,10738622600),(1958,16711868617),(1959,37782953658532082909397038),(1960,463901001746030614),(1961,1013427027099844741),(1962,139104932602025),(1963,3837386685927331012676),(1964,9445881521099197178046),(1965,30830486416546749686530052),(1966,549493036447842323),(1967,1787996129121157170),(1968,4685914399718014181426),(1969,423386199232012307),(1970,118209782218888),(1971,572008833883758630),(1972,9076798001592157913238),(1973,1328595429071634469),(1974,15100993672),(1975,12282282047),(1976,222852783929048802568889098284),(1977,38387232159450402621153321),(1978,118208238616712),(1979,118210252169382),(1980,562985691710398512),(1981,17114259622),(1982,1842007985816510510),(1983,240188478282967622498522669102),(1984,4685936917166730846270),(1985,38387232159441056772317225),(1986,123709488275639),(1987,179771359150084),(1988,77682892889259078853328950),(1989,161082346160172),(1990,68726725238869),(1991,14899929286),(1992,135802303979684),(1993,1004372540053184550),(1994,4990042279903893563866238705385620),(1995,2535536437174584629094805269741609),(1996,201764276387884),(1997,1035941177416278183),(1998,90713736257586),(1999,33551491928951996283306028),(2000,69827377856572),(2001,116004651442196),(2002,50583374045252),(2003,2576175538225075449395465706487852),(2004,38387232159450403158024233),(2005,33249297426088229165522985),(2006,4058752127208505663561),(2007,7932717019069615677550),(2008,572010485164728393),(2009,103908211408944),(2010,87970997739655),(2011,117107921231941),(2012,1035941177416278159),(2013,35738289143849),(2014,1099008066618687525),(2015,810742502202318997),(2016,563003286044237904),(2018,34088820334630),(2019,572024229798355023),(2020,3099395315889243996164),(2021,68725584339012),(2022,9445881489759290130592),(2023,69826370871355),(2024,549493036112338963),(2025,8302034753246343725201),(2026,3837206520499544596488),(2027,143617668984422448746939432964),(2028,68726725271643),(2029,68726724976693),(2030,1639378441399312428),(2031,1783495278876639276),(2032,27203708975711765798461486),(2033,68723839320109),(2034,495453138984509485),(2035,60480119504941),(2036,108307734503444),(2038,436895898468458528),(2039,155037179830299),(2040,30829748429675369062522886),(2041,4058752114562175590433),(2042,617050326775963686),(2043,105007723020320),(2045,563017031013433421),(2046,1010197458956893768208167018518),(2047,468426593351049284),(2048,1819524072808636460),(2049,572014334193483838),(2050,4575224926977527496773),(2051,752161617890566214),(2052,57430728615626287719702598),(2054,270245118056210477),(2055,554003234286264358),(2056,4685968447862754492454),(2057,572014334193680422),(2058,463918594066292755),(2059,468418345939894319),(2060,14647106637931078631428),(2061,14610114074992051601452),(2062,2140029502325107499012),(2063,468430991934283783),(2064,468430992672546863),(2065,117108055801989),(2066,26297162090371741957390355),(2067,19647332235249081842548777),(2068,25994192765705135744663556),(2069,10067542049),(2070,563017030140862524),(2071,414377899861377029),(2072,468418345805676589),(2073,110513871986838),(2074,1139540463667921060),(2075,88253614212431009995194372),(2076,14647097629632178044934),(2077,807168341448865030987638505513),(2078,57180980633648),(2079,319784162389303300),(2080,391858252256043027),(2081,12282404990),(2082,427889798859579414),(2083,9408979023552627589310),(2084,68726725247027),(2085,463918595878076423),(2086,123313938864915035015675908),(2087,31435871731119442756968455),(2088,122106193749516061940129836),(2089,141571921474356271168995001462617060556806),(2091,572025878461669447),(2092,1567320846489067599),(2093,807167736690847856388574085126),(2094,14757962765303624187982),(2095,14610258207224705490976),(2096,77380661434358717478248596),(2097,139100905971776),(2099,3136266277794537988117),(2102,727940178934492589958258294790),(2103,626455691859946673250234794038),(2104,344402312765242517258131465708996911431734),(2107,137997233012830),(2108,626471413061253009550160543838),(2109,1148518522441482390),(2112,698235057715145910666859528215),(2113,314474250516281330905391939660),(2115,9445602264933595349041),(2118,572024230267854903),(2119,16980598910),(2120,1000293637481139055464473378866),(2122,37269707990831382095103903609872653905238503342084),(2123,1459210814321369092),(2124,1967624014094070795037493210308614),(2125,88255421988844984502124548),(2127,130684215305685465001065637476803345956868),(2128,486445939729899537),(2129,6641395388264651079732),(2130,4575080794195117875246),(2131,232759024658543927256024277013),(2132,12953239573),(2133,243207025671061508),(2134,1148541062429278262),(2135,15053115190025522962517),(2137,1153061709319823535),(2138,12147736630),(2139,292763115857453076),(2140,1153027620096893088),(2142,1825632291587963895034968969199622),(2143,468412298760101893),(2145,3136189716049103593478),(2146,2109623168470694459698347409195012),(2149,15053115172981817532478),(2150,69825297104943),(2151,127005875339414),(2153,314474250221092894978391728190),(2154,21103259213192929372145870189560504326),(2155,25692699257109127823933444),(2156,69825297096763),(2160,69825297080375),(2161,2576009637333004807194080471728132),(2164,9335070436322008604836),(2167,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613628,get4 s2613628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25a169c04919c5 0x5fc4b142d185a2 0x39c838906f0b56 0x14c426490a31d36) (w 0x3b4168843b0882 0x346c27b8413047a 0x25c24684a90956 0xd0c5aa40ed8102)) (q (w 0x1a9433f82d19d8e 0x390a18fc87310ca 0x3e243f6444384a2 0x1a9476386010886) (w 0x13fc18f866b109a 0x1234254855d0abe 0x3a6c29285290a46 0x20404b80ed0a56))) (q (q (w 0x290c4ca8b5e81db 0x232c3378277153e 0x21a18fc8711106 0x21e05887710efa) (w 0x123438e90530991 0x308c85646b58036 0x37b45e881148e6b 0x221445f814d01f2)) (q (w 0xc7c85182510e6a 0x1a9435f4735819a 0x1d36439886510ce 0x329443a90611129) (w 0x1cd4735874d0cd6 0x1cd60668523063e 0x8f43e280870d69 0x21e246801b06f2)))) (q (q (q (w 0x129a3a6cc331692 0x1d56128874d177e 0x1d5e00d808713e1 0x37923d1c6510b19) (w 0x12343aa47d581f2 0x1cd639a85310a5e 0x1d564328979170d 0x1f5444647ed819a)) (q (w 0x3343f68ca510ea 0x1f5445e47358e6a 0x33439a87ed9106 0x1cd60768081012e) (w 0x9442ae874d094d 0x1bdc43386011b5e 0x1a9433f834317be 0x148c246887310ca))) (q (q (w 0x1fee292852b0a52 0x149429482510e99 0x213435284428e9b 0x1d34253855d0abe) (w 0x1fec335852b091a 0x1d365c788948887 0x1bf41b74963983a 0x221419183030296)) (q (w 0x1fec221896310ea 0x14ac74d852b019a 0x20404b80ed0e6a 0x15dc5bc86ca81db) (w 0x21cc35286fb04a2 0x1e4a221c66710d6 0x53422187358a62 0x346c43584f70a46))))) (q (q (q (q (w 0x123425484ab0826 0x1fee3008ade8887 0x19ec379886d160a 0x1c243528ec5066e) (w 0x110c6c3886692c7 0x12a427b852310d6 0x18547444443891a 0x3a8a5a4c9cf0cf6)) (q (w 0x3a45e14b5f8e66 0x100485f872896e3 0xc545b88531047a 0x2d244474b7996be) (w 0x2d263358911127a 0x2f0e5a48d871129 0x2f0c45f89111119 0x3a8c21d844115be))) (q (q (w 0x3d845b84bc38a46 0xaa42644bd184e6 0xdf400b81bd0762 0x2f4431e8729003a) (w 0x2f7e298848d0f9e 0x1ca400e80170379 0x9240e04c1d9d56 0x1ca476d801d002e)) (q (w 0x1f3c5ef8bd10d3e 0x1eec60e81810312 0x8f43e287910802 0x2de45e18531091a) (w 0x104c27b8d1b0886 0x110e24684a90956 0x25b41b782271471 0x224c3818e3d066e)))) (q (q (q (w 0x110426480e71b5e 0x232c751843b086e 0x1cd4113c8bd029a 0x13dc209844310e2) (w 0x123425484ab1a36 0x9446198eae8887 0x6c1a58f5a8e6b 0x2f0e00983e496f3)) (q (w 0x22fc44a81590541 0x2b241b74c239cd6 0xe484d4ca582b2 0x132271ec18719c7) (w 0x1c6c075818719c6 0x17e40be4ce38ed6 0x3a6e04088389c87 0x3b1615981870e69))) (q (q (w 0x18ba7b0cf330991 0x6241d84f8984a2 0x1eb471e8c1d0f72 0xff482683810ee6) (w 0x211c1868e3e9f87 0x1a9437d873516e2 0x38fe2468b3b074a 0x18bc0e085ed1f79)) (q (w 0x3fae2c08fbd84a2 0x3fac45c4ff9918a 0x2cec1eb8ff91c7e 0x12342618fc307aa) (w 0x38fe00d83770cd6 0x1bca7f5c0b10e69 0x16a430086391282 0x17aa7fcc18915be)))))) (q (q (q (q (q (w 0x402e2ca85910b02 0x132407580811fd5 0x20404b8e3f091a 0x3a8c1bc83b09c7f) (w 0x3a475584c90312 0x1f9467187bf000a 0x123471f85350fc2 0x38fe00d8081012e)) (q (w 0x38fa715ce2b1059 0x20407684430e66 0x129a71fce9b012e 0x38fc246827584ea) (w 0x61c3944e3f812e 0xc545b890950566 0x1cd607587349d37 0xc545b8801b1d36))) (q (q (w 0x1cd418a8ec49d37 0x1cd6221831516e2 0x3f0c1ea83d71f79 0x123467187e10a6a) (w 0x16041bb88710cde 0x36bc1ea88a09d8b 0x16ec2df85d90c02 0x16047628eab02fe)) (q (w 0x3b161cd88cb0cf6 0x2cec7558fc3213d 0x3b144618189075a 0x3faa762c48d0986) (w 0x123476284c901d6 0x110c00d87351c7e 0x1ccc04b808101da 0x25c2468275012e)))) (q (q (q (w 0x201c143862a84eb 0x9c40c08ead0f0a 0x1f2c3b4863d2136 0xf5c394871f0e32) (w 0x13947e183a507aa 0x338c3f088050a6a 0x308c4394287891a 0x2dc418682468c57)) (q (w 0x39ac00d8523050e 0x4172123c0cd0c56 0x2cec75580071f86 0x130c1238189075a) (w 0x1322003c01b091a 0x123400382479d82 0x258c43340078036 0x144428c8408850f))) (q (q (w 0x38ac1438b49075b 0xf4c758805500ba 0x3fe407380b10e2e 0xfec21d818b0992) (w 0x39ac31580070866 0x6c0668523091a 0x9c43b68806800f 0x1eec7138e3d2076)) (q (w 0x338c5bc834b050f 0x18a2399c01b091a 0x1e1440387c50be6 0x1b7418c87cf0f8e) (w 0x3aac5b88bd10302 0x14c4297848d0e66 0x138239ac443000e 0x1a947358e6f1222))))) (q (q (q (q (w 0x129c27b80cd0c56 0x2042218275000e 0x6c435780ed012e 0x1e0c19044e1891a) (w 0x1fac13880130f52 0xac47578419081e 0x130c75185350566 0x3fe47558b0f0876)) (q (w 0x129c26e84e10312 0x1234735862b000e 0x110c06682750a46 0x25c04086af01da) (w 0x103c5e140078362 0x1e740ca878a89c3 0x18f43ac87cb016e 0x189c12486d9050a))) (q (q (w 0x6f40c082ab0552 0x103c00980191866 0x13243c98ec10832 0x14bc040844304ea) (w 0x129c04b80070a62 0x12340d886af01da 0x1f3434f8bf4816f 0x9243dd87c10f12)) (q (w 0x461983b1181a 0x338c1438f5a832b 0x13847574195832a 0x14bc0ca8e630f26) (w 0x123425380070a62 0x3b422180b70986 0x6c404b80810d5e 0x6dc0da81f6832b)))) (q (q (q (w 0x1f0417983b107ca 0x1064207879d0f16 0x60418c87cf0836 0x2dc45e887931ffa) (w 0x65400280b31d56 0x14bc040844304ea 0x3b425380070a62 0x2dc261848d0d5e)) (q (w 0x201a05bc1b1012e 0x189c317828504e2 0x1ca4200840d082a 0x2c407587250e3e) (w 0x2dc00d87350992 0x2040768443091a 0x14c429786af04ea 0x1e0d88097000e))) (q (q (w 0x2c3c05bcb511d5d 0x1c0cac1891d56 0x3b404080970886 0x1842003c1b10d5e) (w 0x1054313862f042a 0x14a43948401081a 0x25c00385250a56 0x3b400d8ce3100a)) (q (w 0x12340d880810d5e 0x3ac39984c8842b 0x3b4040848d042a 0x1c29285290d5e) (w 0x18f210ac1b1012e 0x1f343d482879842 0x1e6a179c7bb0f86 0xec41bc8dfb1766))))))) (q (q (q (q (q (q (w 0x2dc4264818105e6 0x1407480b31d56 0x1abc076848d042a 0x1c292852b0a52) (w 0x3aba179c1b1012e 0x6240408eab161e 0x6c435780ed0036 0x1abc76342f385e6)) (q (w 0x3aac5a880d289c3 0x62475684e08e67 0x202c39e873309c3 0x157427f87c50f1e) (w 0x20424682f3094e 0x14ac29486af01da 0x6c404b80070a4a 0x202c2708c1c85e7))) (q (q (w 0x13fc3e2823d1c1e 0xbcc25484ab0aba 0x1abc0768081091a 0x1c292852b0a52) (w 0x3aba179c1b1012e 0x1fc431e44e18036 0xde43cd47358f9a 0xc3c39a87bb0762)) (q (w 0x3a40598b710992 0x3b42468215000a 0x149429585290d5e 0xbcc0d88097000e) (w 0xd64152863c842b 0x1a8e69d8c490d46 0x1d1c3e78f090e66 0x157c27f8e0f0f8a)))) (q (q (q (w 0x2042468215094e 0x14ac17985250a52 0x25c35780ed000e 0x1a8c60e42158362) (w 0x1f1411e87cf1e12 0x12ac2af84ff1c1e 0x20424682150952 0x14ac29486af01da)) (q (w 0xbcc0d880970a4a 0x30742004215800e 0x2dc25484ab09fe 0x8540c48eab161e) (w 0x3b400385290a4a 0x20404b848d0d5e 0x17644e540078362 0xddc20583791142))) (q (q (w 0x2dc210ac5810cde 0x1ca40c080b3050e 0xa1e3d4801b183a 0x100479387c7047a) (w 0xbce292852b0a52 0x85643882151185 0x3b041438ed90991 0x287c31a86311c4e)) (q (w 0x2042468379042a 0x25c2958529000e 0x1234179801b0362 0x8560d88081012e) (w 0x3044179c1ed1791 0x1e5c3bf82f103aa 0x13241d887bb0f86 0x1dbc0b442f19e4a))))) (q (q (q (q (w 0x34c0f686a38e86 0x1a6c17880050e6e 0x1d5c20a8a1f0d82 0x123410a80ed010e) (w 0x25c29285290102 0x85600d84a50362 0x212a178c1f102d1 0x1c24682151b82)) (q (w 0x18f41648786842b 0xbc43b4876f0afe 0x1d5c2728fd9188e 0x1cdc002801b01da) (w 0x6c404b80810316 0xf5c8624735891a 0x2c405984c90c7a 0x6c4040848d0d6a))) (q (q (w 0x15fc31e46b58036 0x3a9c1c080b30f5a 0x12343ab84e50d6a 0x6c40768081012e) (w 0x41122bfc7350036 0x25c39a857f2156 0x15fe24681b10036 0x132401d80352135)) (q (w 0x1cdc759903b0d6b 0x42ac1d884c88e6b 0x1f943b587bf0e6a 0x10544fb85350fc2) (w 0x15fc1fd83fd06f2 0x3b40408097091a 0x15fe00d84a50362 0x10ec35a4783842a)))) (q (q (q (w 0x1cf43a1878f0ede 0x1ad6002800101a6 0x3d046fd8d1f1d45 0x3abc26480b30876) (w 0x1c9c3d94787a156 0x41b43bb877d0f22 0x1e1c00180130032 0x8fc31747878d6a)) (q (w 0x1e1a3cbc6270c22 0x1e0c25384dd0a0a 0x25c040848d01da 0x3f0a3c1c2150362) (w 0x3ac11e84c9074a 0x6c40408097091a 0xc8416386bc8f3b 0x139431e87cb0f52))) (q (q (w 0x7d470143219d46 0xc8429789a313ee 0x2cc7558b710302 0x132421d879d1d5e) (w 0x20404b848d1d82 0x12943c182150362 0x185451c43218036 0x1c0c19b86f306de)) (q (w 0x1ca43e38bd08f3b 0x14c411e84010f92 0x24043ce88cb0a5e 0x21c444988c3117a) (w 0x148c040848d0642 0x85400381b1012e 0xa1a190c01b0f06 0x1dac3e687bf0e6a)))))) (q (q (q (q (q (w 0x14d43f087e50fd6 0x336408c42878036 0x328c3d9ccdf0e6b 0x27dc43889011142) (w 0xff41bc8415050e 0x25c246832107f6 0x33400381b10102 0xa1e2528783042a)) (q (w 0x32941b982291471 0x232a190c70302b2 0x230c45e89010f3a 0x3a8c28288711126) (w 0x3b6a3cec4dd0a46 0x3abc1388c330492 0x61c0c08bd10c7a 0x34cc3a387330f8e))) (q (q (w 0x123485786970a0a 0x1efe0d880970102 0x20404b879d1096 0x129c10a80070362) (w 0x1e762468783050e 0x1f2c3ad90810f15 0x189c35886b70c7a 0x60415482ab0492)) (q (w 0x2047608c3316a2 0xa1c22084a709ba 0x1e7421d84c9086e 0x12343c181b1012e) (w 0xaa411388708553 0x2043ce83fb0a62 0x137427b8215000e 0x25c2468287094e)))) (q (q (q (w 0x1a6c5fa42158362 0x2cec05880d2844f 0x6c20089f10e8e 0x413c3b78eb2850f) (w 0x34c75787430e6e 0xaa60d88081091a 0xa1c206841517d9 0x20424685011b82)) (q (w 0x25c2928529042a 0x65407646b18362 0x8540d880810d62 0x1ac63a68874832b) (w 0x10ec0c590ab0991 0x388c09d418b87f6 0x1c0c3c1c6f30e9b 0x25e443980f90686))) (q (q (w 0x1e76435886510ce 0x19fc1988b351a09 0x56442247f184ee 0x2b2419086f292c7) (w 0x2134422870312c6 0x2d62190c79d107a 0x20ec4b98a3901f2 0x52c3378d8f061a)) (q (w 0x2041908755107a 0x3340d880970a46 0xc860ca82150b32 0x2da3aac0e71675) (w 0x3aac58781b10102 0x2de19082150312 0x1da484d8055023d 0x3aac5a88b0f0e32))))) (q (q (q (q (w 0x2dc07689010312 0x2040668215032a 0x6f2003c0070362 0x6245ef40b79a0e) (w 0x4620cacc1d0f7a 0xc04133421592c6 0x259411b836f0122 0x3c381833712da)) (q (w 0x37406b8845109a 0x10ec26480e7042a 0x141404b8d1b1d46 0x12342548e5b12c6) (w 0x856003883d0362 0x8f41a589d91e81 0x6c40408097091a 0x20410a88388643))) (q (q (w 0x3ab476342158362 0x30743cec80b0312 0x13fc707823d0f8a 0x149425484ab0aba) (w 0x85407684430a52 0x6c40408097091a 0xb4c09d4215800e 0x3e419782b9057a)) (q (w 0x52c0d8883b04ee 0x8f40ca42d39072 0x12348578d330f8a 0x25c298852f0102) (w 0x65628286970362 0x123447a84ab05a6 0x20f400385230102 0xb4e0d88097042a)))) (q (q (q (w 0x14ac169844301d9 0x20404b8007042a 0x61481d40078362 0x1cb43c087b9042b) (w 0x42ac03084c90e5e 0xb4e39b81bb0382 0x1842648215037d 0x1d1406980050162)) (q (w 0x1dc43dc87230e62 0xd4416981690ed2 0x15ac360814105da 0x1d5c043840d082a) (w 0x25c29285290102 0x1c0d885011826 0x1862468dc10036 0x1382043d0150551))) (q (q (w 0x8565b882b3030e 0xbb40e082f10d81 0x25643b68c4907ae 0x14a479387c513e2) (w 0x1b02169cc130a4a 0x103420a856b069a 0x132410a831305a6 0x370400d80611d82)) (q (w 0x20404b848d0a02 0x6ea030c0070362 0xbb43c08169030a 0x10543b58c490d82) (w 0x14d475187e10fce 0x18404080970afe 0x1c253801b1826 0x34a0b4c48d0362)))))))) (q (q (q (q (q (q (q (w 0xb4e00287370d46 0x1e2c178823b0375 0x18f482685a10ee6 0x2cc76484c91676) (w 0xff42728fd90162 0x25c2bf81690552 0x6c60980610102 0x12340d88007094e)) (q (w 0x1234253801b0316 0x5a60d88081012e 0x62e264843b1d45 0x184040848d1e4a) (w 0x14140d8809709ba 0x137428286b51e02 0x20404b848d02d2 0x6ea0b4c0070362))) (q (q (w 0xb2c29a43d78556 0x76c3c287e50f8e 0x3abc0598eab0302 0x3b04264843b05a6) (w 0x1b0420a8ea283b7 0x1840ed82ed188e 0x132421d80871826 0x204253801b1d82)) (q (w 0x25c246800702d2 0x3b040c540878362 0x5a40308081091a 0x14140d8809709ba) (w 0x3d7c3c24087810e 0x1c780808682d3 0x2e2450a9000810f 0x2cc264863d0b3a)))) (q (q (q (w 0x1f1435a82a91e4a 0x1a5c50f87870a62 0x1234040852f00c2 0x6c40038097010e) (w 0x129a030c0071e02 0x18474d8f730f7e 0x25c24680870a62 0x18600381b10102)) (q (w 0x2d7a043c14506b5 0x141472d80971a36 0x1c24680610952 0x42fc255418b8362) (w 0x76e246800700c2 0xaa617282ed0e71 0xd6c0e0805d0289 0x3e5c35d824503e2))) (q (q (w 0x60c31e8dfb0552 0x1dcc3bf87670f62 0x1a5c85787c913e2 0x8f40ed818b0a62) (w 0x25c68d84ab0102 0x18425485051cb6 0x60e0d88007091a 0x2d7a0c5c3130f11)) (q (w 0x396c68d84ab032a 0x60c24684a90a0a 0x6c404b8061000e 0xc84059879a80c3) (w 0xc3c264852b13e2 0x129c00d8ec1042a 0x1494294848d0952 0x3b40408275012e))))) (q (q (q (q (w 0x60e00381b100c2 0x60c20684151f11 0x60e003848d094e 0x30720cac7c50f39) (w 0x65439984ab047a 0x157427f8e0f0e8e 0x14a429585250306 0x1c03080ed04ea)) (q (w 0x6c40408097091a 0x18601a81be800f 0x1e6444640818076 0x1bec48a8d12812f) (w 0x9ac71340ed84ee 0xdba0cace0b0307 0x96412e8a390656 0x2f9c78641db9f9a))) (q (q (w 0x2c6c36042158ad6 0x5cc33782e1053a 0x19bc670423d9a72 0xdd412e832a84eb) (w 0x1c41b42a986de 0xb4e02b83e28597 0x3a190ce251e31 0x47c66f80f100e6)) (q (w 0x4fc06684438232 0x90e12181428aff 0x382c78c81e71611 0x123413581830516) (w 0x852351c0cf000e 0x1494253801b0afe 0x856165848d0a52 0x15fe15487031089)))) (q (q (q (w 0x1054751843b1ec1 0x129c35e86c109ca 0x212c246857f05c2 0xb2c066821512c6) (w 0x27d210ac8f5109a 0x1ad607c857f8686 0xd0c49086550de1 0x1e12398c67f01f2)) (q (w 0x4ea121c7610486 0xd0c4908d610dea 0x1bd633f8e6701f2 0x1f3c0c686070b55) (w 0x85441e47339e42 0xfec1fe8534842b 0x25bc13c89488e6f 0x19ac18182970536))) (q (q (w 0x1d5e17e89488e73 0x52c154c9650552 0x25241b947878dfa 0xaa637e82a88f33) (w 0x85610a87870595 0x25223cece611291 0x1ee61ba836f064e 0xbf45bb89491625)) (q (w 0x85442647b98f72 0x1efe1a281e2842b 0x2ed210ac2151079 0x273c33583451af2) (w 0xcec378480b9a72 0x386409d49018cfe 0x2512049c0f70126 0x12340ca49158c7e)))))) (q (q (q (q (q (w 0x1c7c0758c0c832b 0x25161898b7106b2 0xc824b6cd190f11 0xbac0c180cf04d6) (w 0x25b6609896c8643 0x17b431a8f9d0b21 0x25144b6496f8d7a 0x276660b8e0692f3)) (q (w 0x3aac18982870325 0x1de4069800516e2 0x14942948f270e82 0x1a1c38a49f58036) (w 0x2b2610a83490ab6 0x3c9c1458e251aa5 0x1b0435e84150c6a 0x2c3e430884f05d6))) (q (q (w 0x25b41ad821306a9 0x21944418b1385d6 0x25144b688709637 0x129c00d8b1b032a) (w 0x21b24a2c8f5091a 0x2e740bf819f191a 0x21c407c8343123e 0x2c4c425496d8cfe)) (q (w 0x10043e2894512da 0x148c20685611e4e 0x6c58785250a52 0x1c24684a711ea) (w 0x20ec0ca89f4928b 0x129c29285290802 0xbac3604b1b891a 0x2d264328883166b)))) (q (q (q (w 0x287c360834d11d1 0x6c4388ec116b3 0x21c624684a7082a 0x1b041a68ec111d1) (w 0x103420a8a1f0ad6 0x2184398885113ea 0x129c00d8523000e 0x2b2410a88f5091a)) (q (w 0x1c4fa90b491d3 0x85447a848d094e 0x8f444149f58506 0x129c20a8b5896bf) (w 0x179c13a4b59891a 0x2d6413ac8a102e6 0x4fc08c80e716be 0x27d420683790ad6))) (q (q (w 0x129c1bb88f5019a 0xa0c474848d042a 0x33414188e91be6 0x18d414548e991ea) (w 0xc4c1878d3493eb 0x132447782b116f2 0x2cd44198d6101ce 0x21c4067818304d6)) (q (w 0x50458d84151692 0x149429489450ad6 0x6c4748b0f019a 0x85424684a711ea) (w 0x2b242918731000e 0x2c241a886a290e3 0x33411e46a3832a 0x218c24684a706ee))))) (q (q (q (q (w 0x30d459a423d9196 0x221411e8873032a 0x23d400388711196 0x14a4292848d094e) (w 0x37cc431423d842a 0x23d4066800710e2 0x50441a48e9847a 0x21cc07c8b131ac2)) (q (w 0x8f406688711196 0x23d400d88e9161e 0x1c10a848d094e 0x1f1420a8b34847b) (w 0x21c411e88cb10e6 0x14a429284a711d2 0x214211ec215091a 0x23d4066800716be))) (q (q (w 0x21c624684a706ee 0x23a60038de510b5 0x25165488079104d 0xa0c123c43b048d) (w 0x23d424684a70036 0x1c8c18982b29593 0x34c757873d007e 0x2c3e3c587ca9613)) (q (w 0x3aac31e83130b42 0x132458480b316e2 0x3a8c2728ec91d82 0x304c4388ac91627) (w 0x6c141823d042a 0x21c647a848d094e 0xa742ca82791a45 0x5cc69c866f1656)))) (q (q (q (w 0xd24003887110c2 0x129c1bb80cd042a 0x25e2438c8f5091a 0x14d45ac87e30fce) (w 0xff41fd801b1d82 0x9d43f1c48d094e 0xddc066828316be 0x9d624684a706f2)) (q (w 0x9d443087e310a1 0x85400388710506 0x366213ac8f5047a 0x176c43f48718bb6) (w 0x10ec22085910b4a 0x18c4145815d1d46 0x17b435e8c470c6a 0x21444328b4905d6))) (q (q (w 0x129c1bb823d000e 0x25e6246821504ea 0xc8624683210951 0xc84589848d048d) (w 0x6c11e800712f2 0x304c24684a9094e 0x2cd43f14247842a 0x8f412384151692)) (q (w 0x85413a84a70952 0x79c1a94247891a 0x64a13ac28b1e32 0xac418987e38b42) (w 0x5124bcc4c3055e 0x79c0f8835b1552 0x2b26135828b1e32 0x2c4e17182e90f11))))))) (q (q (q (q (q (q (w 0x2902123c2471095 0x37b454f8177132a 0x23d4066800710c6 0x3346f9824704ee) (w 0x1af258dc24711ea 0xf8c42a4b4993ea 0x164401a885d0bb2 0x11040ae84c90b4a)) (q (w 0x3a8c145843b086e 0x311c62f86350c62 0xbac2f684150d7a 0xddc151884f166a) (w 0x23d424684a71636 0x1c10a823d048e 0x148c4b6887296b3 0x91c5ac82151636))) (q (q (w 0xd43da82f892db 0x10dc0b284c90ee2 0x3a8c712828b0876 0x1af46238c5f0c6a) (w 0x25b459a82eb082a 0x123447a84a70036 0xa8c11e8215000e 0x424211ec84b048e)) (q (w 0x2dc42648979061e 0x34c76080050166 0xbe61d284c8848f 0x18ba3cdc79b13e1) (w 0x103420a856b069e 0x2cc5b8830f0f36 0xa0c76084c90d5e 0x123447a84a70036)))) (q (q (q (w 0xb841a781f68f37 0x59c14d8b090ad6 0xacc2068415082e 0x27c43b7826904e2) (w 0xd2c3a18e27007e 0x13243cd80d309c2 0x19ac14180071d82 0x1234253801b019a)) (q (w 0x14a4292883b11ea 0x2a420b3c23d042a 0x2ed20fbc83f029a 0xa744e7864f068a) (w 0x19ec19e878289c3 0x34c23a1cb9103c6 0xd14379476f868a 0x2cac36285948f07))) (q (q (w 0x19ac0b98d391016 0x45422e8a868f37 0xe8c0a680e70aee 0x1b1445188c51676) (w 0x43a42ca85e70bb6 0x5cc69c8b2b0b26 0x1234165879b117e 0xddc066866b0a46)) (q (w 0x12340b384a9094e 0x2e3c4314167847a 0x65c19f8e149017 0x33414d89cf1016) (w 0x9dc335800711ea 0x3aea0b3c23d02ce 0x1efa405c67b068a 0x91a4b6c6f714ea))))) (q (q (q (q (w 0x10043a08779032a 0x14a42468f270f8a 0x1a8c2b549798a4a 0x20ec41c8979081a) (w 0x1abc00385290a4a 0x12a4253801b047a 0x1a8e246821502ce 0x40f4758825500bd)) (q (w 0x1dbc3a14979800e 0xbe607582f88e87 0x21120b3c1671071 0xba43c249f1829a) (w 0x18f43998ac905c6 0x1c4bc8ea309ca 0x6543f587370e3e 0x1c643ae872d04d6))) (q (q (w 0x33c24681830e4a 0x33c3f587370e2e 0x20ec0b381950306 0x12a4253801b0d46) (w 0x20720b3c48d042a 0x15ac23982158292 0x1bd441b44e5827e 0x23d427280cd0a46)) (q (w 0x27c437a44e5800e 0x334291800710b6 0x55c5cc881c8d47 0x3b743514733827e) (w 0x59c11e84e511ea 0x34e44294167909a 0x85211ec91120c6 0x8f433586a51c8a)))) (q (q (q (w 0x3dc008800e89cb 0x20ec08c824701e2 0x334425823d09ca 0x140427b8007091a) (w 0x1dfc27f84dd0f8a 0x14a40b38e0f0e8e 0x1396488883c847b 0xddc425879b106d)) (q (w 0x148c280848d0956 0x722351c00702ce 0x1b4c0b5820b16d2 0xd644e781e30472) (w 0x4ec1868345067a 0x391410a881d0112 0x37400780f700ce 0x139441b86a301ae))) (q (q (w 0x8f442586a50cd6 0x140427b8523000e 0x289211ec1670abe 0x410c11e46a382e6) (w 0x1396272884a847b 0x20dc39bc1f71089 0x334123801307ca 0x1cfc3bd84e50956)) (q (w 0x104c3f087e50fce 0x3a8c29a8505081e 0x137427b8007091a 0x91e11e883b02ce) (w 0x7dc08a80551d61 0x3c033890289cb 0x139439fc0d701ba 0x295c0738837108a)))))) (q (q (q (q (q (w 0x91c21d89f1000e 0x8f44224247847a 0x1dee0738a5689cb 0x137475189210876) (w 0x8f40b3850504ee 0x6744c5423d848e 0x3b4430479b81fa 0xa8c18f47e1800e)) (q (w 0x3743cd800e863f 0x1f84076831f01ae 0x91c13b84e5047a 0x20e40b384f70a46) (w 0x8f6333893c81db 0x384a123cacf07c9 0x1bec37883410cce 0x3f44b5431f8d4a))) (q (q (w 0x59c280884489cb 0x2dc47f790248f37 0xa3c255801d0e3e 0x12340c1826b032a) (w 0x1f2441d875b8eb6 0x13742948e0f09fe 0x20f23f0c0ed02ce 0x1f9e42587e58f0e)) (q (w 0x19fc42586a505a1 0x14a42ae84ff0fc2 0x1e6c0b384dd0a46 0x1874203813c85a3) (w 0x67c13f813d9c46 0x248437b81dd03be 0x3e41a186b5123e 0x148c43e867f0d4a)))) (q (q (q (w 0xb4445e800710b6 0x382c25546b58f36 0x14d420987eb0fc3 0x1f6229ac4dd1d46) (w 0x14d482c87df0eb6 0x1f66246818309ba 0x59c3cd82d10d6a 0x1da40b242d181da)) (q (w 0x20f438187308d6b 0x56441e479b9076 0x1fae704888e8fbf 0x1e6e16885230f35) (w 0xf941ee80390a69 0x33453645359ffe 0xbac07c86f51242 0x20dc41d814d0a46))) (q (q (w 0xc7c42546f5800e 0x1e6c41d867f0dea 0x3b40b384f70a46 0x3b74428431f85a2) (w 0xaa444146f590c2 0x1c37a479b90ea 0x12ac00e87168deb 0xf4c73880cd1296)) (q (w 0x1c6417786b492d7 0x12941be8e1d1296 0x137475184370a6a 0x3a44b5883f0a0a) (w 0x3a8c21d84c901ce 0x60c2ad84dd000e 0xc7c3ef8505091a 0xb2c168816701da))))) (q (q (q (q (w 0x7bc0f3809e8a6b 0x25e6738883e92d7 0x3347ff89f111d2 0x13245168e1d01ce) (w 0x3a8c29a843b05d6 0x156c0b384dd0a0a 0xc7c246818305a2 0x1f8c31e453581da)) (q (w 0x59c29a87d88fc7 0x3b418f82d10ab6 0x59e33786a281db 0x2132168ce091189) (w 0xcfc4e740ed81da 0x14d607388d4863f 0x1bb2351c5e707e9 0x40ac2b346ed88a6))) (q (q (w 0x235407388f5019a 0x55454a85688fb3 0x20dc42582a9027e 0x1f64280883d000e) (w 0x7486b48e981da 0x153c2ab84089317 0x2a1e2808aba94db 0x2a56255898b1295)) (q (w 0x14e0cc809100a5 0x85440e80790239 0x20dc41c866b1c8a 0x39c003884b0d4a) (w 0x23a43ec850111aa 0x64c4df409181da 0x2aee3168241069e 0x429a564c1411431)))) (q (q (q (w 0x179c1f94acf891a 0x42621f9c56908ba 0x38741a8862d087a 0xfcc255803d0ac6) (w 0xe6c56784ab06ee 0xf4543883f00fa 0x24424684c511aa 0xb2c07688e90fb2)) (q (w 0x10d421e8aba87e7 0x383c82f8777119e 0x344705871f0e36 0x2a1c1f980e9152a) (w 0x131401e87d90122 0x1c24688e911aa 0x37cc435409181da 0x1cc511800e87e7))) (q (q (w 0x39c08a87d980ce 0x27c407382cb0e7e 0x24441c88d5108a 0x19c029473f81da) (w 0x1a8e03e86a280a7 0x131400e84fd1cd9 0x252c14684a90956 0x741a590d691d3)) (q (w 0xa3414884ab04de 0x21a543cc47091a 0x18c0f781e7013e 0x10d421f839d1e32) (w 0x9ac190828b1a66 0x1c7c397875f2186 0x2a1c05880d10e36 0x7be01e800705d6))))))))) (q (q (q (q (q (q (q (q (w 0xc86255898b051d 0x8f221fc0911089 0x3824461423d85c2 0xe8c70488469317) (w 0x2a4441f84c50736 0x1c246883b106e 0x10fc3ef80cd01da 0x3c8434c863c950f)) (q (w 0xe7469984a70696 0x131441b8e71107e 0x60c46a871f01ce 0x1c2468a8704d6) (w 0x34406780cd01da 0x2a1e21f873f0fbe 0x1c54387e7106d 0xcc412e83728fcf))) (q (q (w 0x15fc41e8a878e06 0x1f7c41d88370a6a 0x2a5621f80ed000e 0x123454a826b11d1) (w 0x1f9c39f809101da 0x21840ac833491d3 0x3b7a54ac85310a2 0x2aee25484f70cce)) (q (w 0x1a9475285350afe 0x12340ac88751126 0x2aea29ac007152a 0x2a1c44986a51d4a) (w 0x1e6c46a80e70afe 0x1c2468a950a6a 0x740f68efc8a6b 0x3a44a5828d0956)))) (q (q (q (w 0x14d4135818311aa 0x1c24687e711d2 0x10fc39f809101da 0x3ab418989be8a6b) (w 0xc3c4df457f8c22 0xd623f3c1930f12 0x26fc3f381450422 0x2e4418681e51b4e)) (q (w 0x211c2bf867b159a 0x15241d1839d0ede 0x212c41f86a50df6 0x419c4f888371ce2) (w 0x1c94406875f0eee 0x33c0688e0b0e36 0xf40738007019a 0x235424684c503de))) (q (q (w 0x1cfc21f853501da 0x7bc37a42118122 0x3b446a848d098a 0x24439f843f0a6a) (w 0x1bd66f788a08aff 0x39c3b7cdef107d 0x23a64c588828fcf 0x23a427b823d1c39)) (q (w 0xf41cd87e70746 0x15fc24684ab0952 0x235426281ef13e2 0x844048843f01da) (w 0x24639f8535091a 0xa3400e82e91df9 0x24413580e91296 0x131401e82110956))))) (q (q (q (q (w 0x123439f853511aa 0x24642680ed000e 0x3782076c6070c59 0x9041ac41ef84ee) (w 0x196440d42118626 0xc8211ec5e11bc2 0x352c46a443f81d2 0x15fe10b81928a6b)) (q (w 0x18f239fceab16e2 0x275a3f3c4fd1bf6 0xae2474c58f05c2 0x65c19f898b932a) (w 0x19ac5cd8973139e 0x2fc060813692e7 0x5ac62984e5001e 0x275e13b8a251756))) (q (q (w 0xac436d831b0fc5 0x16743e747e3855e 0x1a5c36f82cd0c7a 0x2a1e0bf90128b3b) (w 0x3b6c6c787cf044d 0x1aec10785f11c06 0x123469c82e11472 0x14bc34b8a1f0f8a)) (q (w 0x2446f9883b0a62 0x2aee60d8d38952b 0x19c566c0f71235 0x35c06e8acf801e) (w 0x2aec048852b152a 0x179c4a481d2952b 0x2b3a55dc1731cc2 0x37406b80910a56)))) (q (q (q (w 0x362a54ac2cb152a 0x39fc0074acf80ce 0x275c18f84e49613 0x35c06e800f0cd6) (w 0x20e454a883c863f 0xdd412e832893af 0x25245b64a959ab2 0x1c2454a830505fa)) (q (w 0x2d66783800e9637 0x235229ac9d70a69 0x2d7e00780671e6e 0x2da60cc80670391) (w 0x14d406b80dd16bd 0x20f44eb82cb0296 0x86c0c945359072 0x129c1268bbe93af))) (q (q (w 0x1c6c3c090af06fe 0x64c3bb877f0f22 0x168c10d8271007e 0x132476b82af0566) (w 0x4c1f04b5f891a 0x3cb25bcc37d0956 0x11a45e14b9186fa 0x1f041bf83b10956)) (q (w 0x1ddc3be87910e36 0x10f42d1821b0326 0x3a43728f670d3a 0xf400383151276) (w 0x24446a848d098a 0x14ac0038b5e86ff 0xc545b885310a5e 0x2cac4744b5f8122)))))) (q (q (q (q (q (w 0x1b82474c66f052e 0x2a4443b4b998c16 0x23a25cecdf31737 0x37cc43f81730bb6) (w 0x27c45ce848d1676 0x14ac34b89f11e66 0x20ea474c2cb0122 0xf9402a811501f2)) (q (w 0x27c43c9840f0e6e 0x132401a83e08e6f 0x5345cd4b9d874a 0x129439b4bab90fa) (w 0x244298852f0a56 0x3b1a39bc8e90596 0x132431e83d50db2 0x1cf406980b10166))) (q (q (w 0x1f143c782870f9e 0x23a4298852f06f2 0x24439b84a70036 0x2e1c5cd40b3891a) (w 0x24429589f10166 0x1d5443f40b38596 0x164c03985db022a 0x5cc5118b2b001e)) (q (w 0x21f40a68acf0cde 0x34e1bb848d1be6 0x2eaa143cc531c29 0x12ac06987ed12e6) (w 0x14ac24688e90166 0x211a059c2cb0122 0x13940f7830d1b1e 0x24441d800f01f2)))) (q (q (q (w 0x7240fd8c5281a7 0x59c03384e5033a 0x314a0f7c00f02e6 0x273c2728a2502d6) (w 0x3a3c31888e487ab 0x35c06e81ee8db3 0x6842ed81ce83df 0x239418b81908e6f)) (q (w 0x381c30186310b56 0x19c39b887f0746 0x7bc00781730066 0x1d5606e80d7000e) (w 0x1bd645e814d0de9 0x139419f866b07a9 0xf5607c86f5001e 0x3c0a6807d199d))) (q (q (w 0x1d541ea887d10ee 0x104c3e2877d01a6 0x35c06e88f50956 0x14d424680b3019a) (w 0x244298852f0a56 0x3b0425540b38596 0x2dc42468b9116f2 0x3ac29a8091062a)) (q (w 0xb84815835481a7 0xc5416580e71a72 0x244059853516be 0x1bd64f8876e87ab) (w 0x5cc39b90031139 0x22e42be8dd28eab 0x179c39b8593039e 0x1d54481866f02e6))))) (q (q (q (q (w 0x12ac1bb800f00ce 0xf5406680d701ba 0x2d7c07384c301a6 0x14bc29880b3062a) (w 0x24429a848d0a56 0x1f6408d40b38596 0xb2c05988d501ce 0x123434b87e681a7)) (q (w 0xfce1f9887c87ab 0xb2c06981ef1075 0x7be3e58e7481a7 0x14d4059837f01a5) (w 0x2b5477a40b39072 0x29e2069c6831c12 0x27c420783e500aa 0x2e7425580cd18be))) (q (q (w 0x14bc29580b3091a 0x2c6c43a45358122 0x14d629a883a8e6f 0x129a3aac14d1635) (w 0x7da29ac48d0a6a 0x123425581f7819a 0x27c408a476f8a6a 0x3e425587cf819a)) (q (w 0x12343b7889b00fa 0x1dbe29a80910a56 0xd4a3ecc1f10515 0x40043f3c6e10c46) (w 0x1a5c17586bb05be 0x12ac0668b9a8fdb 0x14d43b7887d029a 0x20dc048852b091a)))) (q (q (q (w 0x7c40b24535800e 0x1dbe17582910d76 0x5fc0cf8b65108d 0x1a5c3b7883d1706) (w 0x12940598091000e 0x14ac3c9837d01f2 0x14bc20984010ee6 0x1dbe29a80910a62)) (q (w 0x14ac3b780f90de9 0xc3480446f58122 0x305c0698eea8edf 0x13241f18e9708e2) (w 0x1f3c705834b00aa 0x1b5c24688f5019e 0x3e45ad80b30122 0x10041bc837d029a))) (q (q (w 0x1bd4295852306f2 0x24429785310a6a 0x14d40fb88f48a6b 0x24429588450dea) (w 0x14d64f8811883ef 0x9bc1ea46f5819a 0x7dc41d434b8696 0xf560a6873683ef)) (q (w 0xa440f8801d02c9 0x18a239bc2eb0d76 0x7dc41b48e98c16 0x2ddc1b741f7800e) (w 0x34438f8d3294f3 0x2c6e25584a7019e 0x1e842ce87370639 0x34cc3c887c50eda))))))) (q (q (q (q (q (q (w 0x1a5c50f84a509fa 0x2bc421e8b1b043e 0x167624684c5007a 0x436406780d1138d) (w 0x16744d184a91c36 0x1314578803d043e 0x123434b88d311aa 0x7dc0598091000e)) (q (w 0x1cde0f787928b3b 0x123446a90a70955 0x5a23d0c1f70166 0x387438e82e904de) (w 0x434c3ed83170d3a 0x30a401e8413091a 0x18ba0b4c3a306fa 0x2d7e14887db83e2))) (q (q (w 0x123426281690121 0x5a605981f711aa 0xa3a529c78114a5 0x1dcc174826f02ca) (w 0x5a47078e1d0e3a 0xf425280b3000e 0x24478f837d11aa 0x5a60fb848d098a)) (q (w 0x2d623b9c067001d 0x1c740a580af15f6 0xe8c0b487eb01ce 0xe6c3d0859d06fa) (w 0x235424684c5007a 0x8f4423416983ee 0x5a4153839b107e 0x123446a80e7098a)))) (q (q (q (w 0x5a641d81f70122 0x12a40fb90a711a9 0x5a60598169091a 0x287c58d84fd0695) (w 0x7de2468f1f0d2e 0x5920b4c1690595 0x1dfc350434b83da 0x130c1d187e3055e)) (q (w 0xf722cec26b091a 0x2e4420086a1881e 0x13245bc80e90e52 0x12340c180070b3a) (w 0x14c429780b302d2 0x16841d8459d8122 0x1df436d87c10c7a 0x130c3f182b1055e))) (q (q (w 0x27c44bc45a18a62 0x1c762ad86db819a 0xa3c209801d1389 0x3a438e87a18956) (w 0x16742d084c901ce 0x9ac003852f0a62 0x2cc048848d0306 0x9ac39b471d82d2)) (q (w 0x26fc4eb86e48e6f 0x2840f4900c8fc7 0xc6c18c821d0f0a 0x106c1f2805f0fc6) (w 0x1ddc0a38737081e 0x1c6c39d87610e5a 0x3440ca871f0e32 0xdfc13580070956))))) (q (q (q (q (w 0x2440fb83a31e3e 0x3a424681831216 0x2860b480b311aa 0xdf45c8872903dd) (w 0x24478f83a30142 0x242c246818304d6 0x5a405988d501d2 0x156c36d84aa8143)) (q (w 0x1e1418d90ca828f 0x740f687290e3e 0x387414781efa1b2 0x2840a384a50826) (w 0x242c46a80e701d2 0x12340c1826b0e3a 0x156c0b480b30122 0x1f43e787a0828f))) (q (q (w 0x168426480e701d2 0x14bc298859d1136 0x60c13580070a56 0x5a40598091091a) (w 0x1d6c3e44147828e 0x28470784ff09f2 0x2cc048848d1e3e 0x104c0f740a182d2)) (q (w 0x9ac255828f051a 0x7cc0f4809e83df 0x7cc4b5828a83e7 0xc642b487850286) (w 0x432c21a84450636 0x242c13584ff1c1e 0x18c29a81f38ec2 0x65438f87190e5a)))) (q (q (q (w 0x2840f780cd01a2 0xdfc46a80e701d2 0x60c00381471216 0x5a40598091091a) (w 0x132407385348143 0x14bc2988b910b42 0x24413580070a56 0x33c0c180cd094e)) (q (w 0x5a424680a10952 0x425c2b240078166 0x235486a80e70dea 0x6543db80071216) (w 0x28425384a901a2 0x244246818304d6 0x1e16581690166 0x16ea048c0f913d1))) (q (q (w 0x16da050c5df1cca 0x6c5d740b395aa 0x8cc56a41478026 0x378478982b902d3) (w 0x2faa0fbc19f047a 0x148c5aa421d83ea 0xb2e2808a64847b 0xdfe2468f3b1089)) (q (w 0x106e14d89cf1539 0x243a222c0071091 0x5a440d45358df2 0x196415c85df11c6) (w 0x33ca0b4c679057e 0x5bc524459d8bbe 0x177e0a08a008b43 0x1b6e0a68ca311f9)))))) (q (q (q (q (q (w 0x326a38ec5470811 0x153c2044737824e 0x1d6e20883dc8e77 0x33923d0c60315d1) (w 0x78a3f5ce611292 0x273c53e8b271492 0x206e0e781d30446 0x243e0b9807d0bce)) (q (w 0x3a1a270c4e1052d 0x1cc3b9496b8a02 0x163c10489ae92f3 0x199469c8b2b0b26) (w 0x163a4d7c1730bca 0x2a6c32585931c9a 0x37433284a30bca 0x26be0b98445135e))) (q (q (w 0x257c03e864b1011 0x20262228665135e 0xa5c59586c50b1d 0x206e0b9881a935f) (w 0x17944ebca2312f2 0x3d6a404c809088a 0x19d46d64a01807e 0x163c0168e4c943f)) (q (w 0x193c14e8a658b26 0x5ac0f14a7d8c96 0x2ba614d829704f2 0x2c6e2c783871b51) (w 0x2cea5aac5ef1e9d 0x202441c4b59891a 0x148c19b8d169013 0x2de63828d5696cb)))) (q (q (q (w 0x335a48bc65f122d 0x86c3704b9b862a 0x2eae7618eee973b 0x2ece31784390c51) (w 0x13125dfc6190ded 0x3a225e1c3a90a62 0x14725e4c6130cf6 0xee42044bd189d2)) (q (w 0xdbc2fc832897bf 0x28ac6474bed8d9a 0x9044744bf585d6 0xfe422483d091d3) (w 0x18042dc4c1187ea 0x5a60cf81689837 0x30760e883b71bf1 0x1bda610c6130795))) (q (q (w 0xae2611c13b1c46 0x1ba60cf8f390dd2 0x179c0ba838f0b21 0x3ac0748274986b) (w 0x9ac17583151b4a 0x16040cf80a098bf 0x198477240a18cf2 0x382402780a0991b)) (q (w 0x263600e898c8143 0x20ea64dce952185 0x213440481b118be 0x212c22286ff191a) (w 0x5d41c78ce698bf 0xac421d8a00991b 0x280624684c911aa 0x329662f83490e29))))) (q (q (q (q (w 0x3a667c5011355 0xc3c7b84ce195a6 0x1f3e02a87ce99c7 0x2732672c3490e21) (w 0x163c007842700e6 0x3a7432c827f0b26 0x341e11181ae9a0b 0x1a3a689c1d3039e)) (q (w 0x179462f8ce50ce6 0x20f262fcca50cc2 0x329622288450e16 0x3292395c5810e55) (w 0x17944d44ca598be 0x2ede1708bb699cb 0x345e158821717e1 0x344a68fcc5f1079))) (q (q (w 0x1cae33081750e56 0x24fa689c6011679 0x251408a4d2380fa 0x8042f28d04928b) (w 0x3ca415e825d06d6 0x19e4197814b14d6 0x341607c84451a3e 0x3c03985e50e55)) (q (w 0x111468280f701e2 0x3416295884c8e57 0x14047d84d318e02 0x33454b89449a6b) (w 0x34d472d814b0a02 0x37bc4fd88a2952f 0x1c046988a970296 0x329428084451a3e)))) (q (q (q (w 0xd8c5354a978e56 0x31144508def12be 0x1c0433c81691186 0x383c85e87e086c7) (w 0xe7424684ff09f2 0x131417c80e90aca 0x14ac246846d11aa 0xbe481988a085f3)) (q (w 0x231c39583631106 0x2024003848d152e 0x111468f8ca518be 0xd8e82d856485f3) (w 0x355a395c33f0585 0x2ab217cc44505f2 0x179450247e18686 0x113464148c78ce6))) (q (q (w 0x29ae0c789c6940b 0x239254bc39b1835 0x16ac318817f1ede 0x97c0e44c1b9d1e) (w 0xa1e03c828702de 0x317e297869d1579 0x3ac07484ab1722 0x32962468bc31676)) (q (w 0xd8627283611dcd 0x37f413e8ac311c5 0x347e2f38d829587 0x13e409287530ed1) (w 0x2f417482e302ca 0xa3c254800301d2 0x12341358321051a 0x1ddc18a87e2817b)))))))) (q (q (q (q (q (q (w 0xba40b241258e36 0x10fa3a9c28d051e 0x168c3f14d3181d6 0x168e4fc89dd0dca) (w 0x41423f1c76b0e5d 0x401428486090fba 0xc3c18989c68a13 0x62e187818a9a6b)) (q (w 0xc1417e83290f31 0x1d4a3ccc14b152a 0x34ee1be87250ee2 0x16042ed815d13dd) (w 0x1e8c36549ef9296 0x1e8e33385f7070e 0x21125e9c1ed17a5 0x352e22282f90e0a))) (q (q (w 0xbe4222852b14a9 0x356646a8d539a96 0xbe437c8169108d 0x233441f4d79888a) (w 0x257c6a9848d1af2 0x111433c82f90cbe 0x257e6ac80e71076 0x3a42468c450249)) (q (w 0x352c6a98d5901d6 0x202406881b112be 0x85407380cd128a 0x35646a583151b96) (w 0x251624684ab12be 0x31144a2837d0249 0x354c6a581b1091a 0x257c6ac80e901d6)))) (q (q (q (w 0x8546f7883f1012 0x352c6ac80e71b96 0x21c2092c95f062a 0x49441e480986ee) (w 0x213422282f90e0e 0x49622282f90df2 0x1e4a17cc15d1011 0x33e4423479388d2)) (q (w 0x9ac24683209013 0x2f24a2c0e901d6 0x355c222495f8362 0x34c46d24d4b824a) (w 0x16762ce88c49a63 0x1e626a9c32906dd 0x248c3484d59824a 0x49434381b11ab2))) (q (q (w 0x21342f48916824b 0x64a491c83f0bd3 0x5848714d599ed6 0x39c85489449af3) (w 0x360e246852b098e 0xac26c5caaf10a9 0x25160c4826b128a 0x4626ccc0eb2095)) (q (w 0x2514066896314de 0x4946c18d8b0312 0x984656494584d6 0x258e18282fd16da) (w 0x246c6ae8afb17da 0x19240ac865f01ce 0x180c559885b125e 0xe8c1e982830946))))) (q (q (q (q (w 0x1e963d284c494df 0x29ba5b6c22512e1 0x25141d18cf90f4a 0x24ba4a2c125091a) (w 0x2c2c6564a6f8cea 0x2b2c45c496392c6 0x197c56588469617 0x1e924a2c945195b)) (q (w 0x11641a34d838746 0x2b021a3c61708ae 0x8bc11982350ab2 0x251441e42358c3e) (w 0x131c07382a68ab3 0x11be2378b32928b 0x362e34885e3107d 0x36b6656848d188a))) (q (q (w 0x1a44660867915a1 0x2bec4b1811c95a3 0x56459d80e71aba 0xa0c24684a310fa) (w 0x29e24b1cad107a6 0x52c07c832f16b6 0xe8c4b1890b0a46 0x4946568dad15a2)) (q (w 0x175c447490b8ab2 0x21d24b1c88719f2 0x197c2ac890b12ba 0x242e6a8832a8ab3) (w 0x27f45da4a798de2 0x2abc4514ad18656 0x1bba5adccc10ce6 0x211c5bb832b0c2a)))) (q (q (q (w 0x2ed267cc6a5060a 0x354428e832b09d2 0x24bc32f85bd120a 0x36b41828ad09b5b) (w 0x128c4268cad0746 0x2132568cb5b091a 0x320a568cad10ce6 0x2d6e28e840709d2)) (q (w 0x2ed22acc55915a1 0x2b4635286ef08ae 0x21a22acc5591079 0x161c4344cad955e) (w 0xc0c6564dad955e 0x21aa656c5591b5a 0x21926d6c86d188a 0x213c439886d172e))) (q (q (w 0x5645f64dc18606 0x12342c388731b5a 0x330433a86490cbe 0x330433a86791b82) (w 0x2fb62ac8125195a 0x21b2656c6731981 0x32b45f64dc1919a 0x197c4b1868a97db)) (q (w 0x1b3a4b1c92f111a 0x1a9432f85bd16b6 0x1fec37745bd8bae 0x21d41a283a30d4a) (w 0x223c2de89cf1682 0x24bc4b188950bae 0x214c32f84a30d16 0x3ea443a45bd910e)))))) (q (q (w 0x19d433c8895111e 0x2abc44385bd0ce6 0x15645f6885310ce 0xd1c11a4125824a) (w 0x328c47e8ca0846b 0x494383883c868f 0x156611782b8824b 0x16f662989cf1451)) (w 0x3fdc1531aa5 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(18,66800826099900788803485832),(41,891808944829415559),(48,3837138962656239214599),(56,923348437818286213),(64,468400752277250055),(67,10625756967759084126224),(72,1108019661034135700),(73,8191336267255999774855),(74,549707644132965457773498335366),(75,67707963033333395198836788),(80,75264155630653003640676503),(84,62871669684270893737582734),(89,628947897455209185316324098214),(91,57430728615622984956411912),(94,16118654228999192395877710776246632454),(100,14161494171),(101,959366236768223379),(105,1144041311227461801),(109,117110136447123),(113,117110136283270),(118,468430991464464431),(132,9076838537839242788999),(145,17114783846),(146,9335173954784692183104),(149,999917325514866823),(156,67103426624814251081130126),(158,591804860204249767501827850386),(163,468427692459597829),(173,1139534413736370321),(179,103366375415977),(180,9372067512757542789270),(193,391858251249393671),(197,1819489987813892140),(202,15089828512194930057237),(213,609136625549358428175966994566),(236,475422778704764485921533329460),(237,9445881489759290073248),(247,172879062711261779932783771867606509830150),(249,4549891048872911946977344328451339424591421448),(251,9371986431471575703702),(264,35737819275296),(266,1318928),(268,30239925592079),(270,4021678471983831351342),(275,563003834994483255),(280,67102983767830900373586054),(282,42208039777967550740231174173559619734),(283,140750441848977),(286,9408965512751395758175),(289,14610109568643242491937),(291,54406975013366039197417480),(304,106115355779217),(314,160950945671151469604966121478),(322,14905541229739265114162),(323,100616656699537),(331,103366241058964),(336,9445872482560035258516),(339,6752183940747769995358),(340,1148557006153785504),(347,105014636109975),(348,104465886920854),(352,1107989974220185750),(357,4686035998007800537120),(360,9371837802787327950950),(361,3837283095438648549383),(365,119859586490514),(366,9076897086833086128283),(367,68727664451629),(376,1315111018065862660),(377,48851238468252644228370257188305051654),(379,4575067281746565644332),(380,1099005314013372453),(399,76472749269252271294906517),(400,210474592314386611514491682822),(401,106115690905654),(404,12953575596),(405,140200686117036),(409,12953239688),(410,1148557006153900192),(413,140200551833772),(419,13490364576),(421,1315084628981489668),(427,292768064666337297),(430,968391031162069127),(432,9482671395115413872775),(433,6612318099878378303702498200322054),(447,1008875041846894612),(450,1139527817807634633),(452,1040453574142902404),(470,139103322218702),(471,12027664488512367419431),(481,122060220784775),(490,9335065911280091529270),(491,31434395847458016482066455),(505,8264902534729208086580),(512,224306412503116),(525,73751559406503730701779092),(534,1121513419298078868),(535,16913375373),(543,14457078662021199646750932083144818694),(545,11342708884),(546,136346421878869),(547,38387453479846891496267846),(551,77379554490082365961142422),(567,3837359656632179826705),(576,123709689569425),(601,120960574849172),(605,633901773859782876769910694036),(616,122060220711062),(619,140202162593927),(624,633902378470266635022289371284),(626,104465886945415),(633,999917328266281095),(634,9408852908469007302810),(644,21104009689588990678385347671427129388),(666,9408979025203170083004),(667,4649007398023202455628),(684,1076464776828543126),(703,10847144917140509089798),(707,1153060609539408053),(712,129757942939812),(715,2576009637332894140240437096529924),(718,77380624522856170609688678),(719,4095641109555126394930),(720,1139538264241578153),(721,3278382423745193649367297104037357828826267654),(726,1076488417469587590),(732,1071984270166769830),(734,9335151484621754376366),(750,139104932913353),(751,436899746289295377),(756,1139547608412659838),(789,76776124264632270153318452),(840,17181909224),(841,192970331111500),(848,3837341644433029382212),(849,110514207752361),(856,864790642713690166),(858,1747420847360221188),(863,9445881521098123124919),(872,1153060608667254972),(874,1148536116574019782),(876,38387453524891684332707902),(877,123708548489367),(884,9482774998797564321942),(886,77380661420849020725223623),(889,1153061708313116862),(890,10067116053),(907,2804229396311381688324),(908,213856219611140),(909,216055242866692),(910,123710025187532),(911,218254266122244),(912,1121526065158439108),(913,213858904293420),(914,222652312633348),(915,3318039),(916,224851335888900),(917,9076622340865188479126),(920,140754602934455),(921,123705863184446),(922,87970863431812),(923,68010157747885589478375558),(924,9408978994412616229012),(925,140202699505868),(927,88859811269309687924940806),(928,3252501),(929,9445881505701604622486),(930,3318037),(931,3350805),(933,3252503),(934,8818579617206003564694),(935,139104663568468),(936,3350807),(937,88253983147315782721110020),(938,139103321989289),(939,1139516821281841321),(940,3318043),(941,4021858624766025973828),(945,74357498236005667501957255),(946,3318049),(947,3350817),(949,3219749),(950,3252517),(951,55313890766044538136477759),(953,92918531563652),(954,468412297619251205),(956,3252519),(957,83018967064646),(959,3350823),(960,216057927548972),(961,1153061708313116847),(962,217707194990636),(963,140204712665257),(964,222105241501740),(965,224854020571180),(967,213861052039244),(968,216060075294796),(969,37480242601799905454964809),(971,906210193905181372408134221865),(972,140754468479145),(973,77075736376471746442166326),(974,106115020234921),(975,3187007),(976,572024779621326918),(977,9445872504003129614537),(978,2576123542324983460817662684602409),(980,3350847),(981,1121499673590669445),(983,3219781),(984,3252549),(985,10738630788),(986,3318085),(988,9445872482560169549984),(990,3252551),(991,140200551858348),(992,3318087),(994,222657145061452),(995,26643054691),(996,217709342736460),(997,27381252195),(998,26374619235),(999,82469814706185),(1000,436889300727308295),(1002,15100993684),(1004,490925348289396781),(1005,468418344933236773),(1006,3318109),(1007,15100813376),(1008,140204444147890),(1009,2400521),(1010,140204712468544),(1011,4686022493804511608892),(1012,1153060604975915181),(1013,1139534413736353961),(1014,1819524076835184693),(1015,15053110685878018850874),(1016,633902377621486702610177392800),(1017,3187055),(1018,3219821),(1020,1040435979809554582),(1021,1153045212618522796),(1022,5192923329947298464132500059840606),(1023,9408695262138332397718),(1025,40136738152465),(1027,217707195015209),(1028,8486074284391222911049),(1029,1148555359436914863),(1031,7859195771097120219196),(1032,9335065928324669931654),(1033,138542827675701),(1034,18135842856281024290144260),(1035,18135842856281025699545094),(1036,8560329705973257527462),(1037,1139538261221646472),(1080,1099005315826131108),(1123,140754603155625),(1126,463922444504809545),(1127,463924093772251215),(1128,1035927977974374454),(1129,69827377741886),(1130,51682885672982),(1131,563009333223923780),(1132,69825297276990),(1133,1148557008100139191),(1134,3837386676579804168214),(1135,463922444504735766),(1136,113260906021007),(1137,1071984270166614182),(1138,69827176489022),(1139,1153061708313116883),(1140,572016533283807279),(1141,15101321420),(1142,423386197419933718),(1143,34088551882774),(1144,1148557009912430812),(1145,9445881522748330311893),(1146,50583374045204),(1147,9482775006496293314710),(1148,17114521810),(1149,10134634628),(1150,1237124),(1151,119859049816219),(1152,9445881521098123042988),(1153,15100723336),(1154,9408979022452780179644),(1155,120960574963893),(1156,54406237215673329505435688),(1157,140204712665279),(1158,1157562001888608320),(1159,139101711278249),(1160,1148557007965921461),(1161,140202833838273),(1162,135802303979668),(1163,140204713124072),(1164,544996034964226096),(1165,82472499675200),(1166,118211661512887),(1167,140200014823574),(1168,140200014921878),(1169,1139547606264823880),(1170,9003074081740625051817),(1171,74357498236005668642955430),(1172,968378385771675798),(1173,7084351447509968093238),(1174,127008023060627),(1175,139104933036257),(1176,135255031472338),(1177,572017632124526614),(1178,572017632124526662),(1179,9445881522748867313852),(1180,122060220735623),(1181,572024229194113079),(1182,9408979022453115945148),(1183,10067443776),(1184,105007051849766),(1185,9999908916),(1186,55313042188794999373226066),(1187,387322213545590788),(1188,106115355779241),(1189,30240126828564),(1190,136905774579798),(1191,756686656652083240),(1192,900801844728102964),(1193,136905574121655),(1194,1143996227424780340),(1195,572023680042401840),(1196,3320765255823988736044),(1197,140754200461527),(1198,140754200461495),(1199,28081909020115161193070936564288356358),(1200,968384434159108228),(1202,140754602696880),(1203,1121517267924459668),(1204,1148522370866495638),(1205,38388006895679902000422967),(1206,9408965512754617893036),(1207,70124929224335269256724533),(1208,77380587606836832189685934),(1209,1139511323186765972),(1210,1044947826982305928),(1211,105015844151461),(1212,11342594185),(1213,954851638131720256),(1214,47834460618772),(1215,123709488152726),(1216,1639378441399410732),(1217,116010759012502),(1218,9335052421375286984858),(1219,7010483406423381401742),(1220,117110941851817),(1221,104465886920836),(1222,3136216737647807332357),(1223,140204444647617),(1224,140754602959056),(1225,100615448477828),(1226,12282159236),(1227,9003056067341779640453),(1228,117112082866324),(1229,110510986133649),(1230,35738288988192),(1231,88515048603696),(1232,110511657238673),(1233,69827377725500),(1234,571992890495336480),(1235,571992890495352870),(1236,16712122600),(1237,572025878327337013),(1238,32989040255012),(1239,77682819061747086083260564),(1240,1044959372659728548),(1241,563000534983155732),(1242,45633759518740),(1243,572010484829143110),(1244,53332622778400),(1245,743151116342337574),(1246,38387195238940657437827113),(1247,34088551882790),(1248,9445881522749001547998),(1249,88517196365904),(1250,3320765255821304053764),(1251,2140029502323630850052),(1252,3320792278522472734724),(1253,9298258019017209512132),(1254,9298226493818341236872),(1255,139100905971886),(1256,77682818922115706425475220),(1257,130299107868720),(1258,76471236595698683505442950),(1259,139103791653033),(1260,727940178971584252433408524311),(1261,91812912316438),(1262,572010484829167686),(1263,9335151507164628623556),(1264,1139538264241840292),(1265,1098984424098644141),(1266,77380587633871627382128813),(1267,81919790981188),(1268,9076897063191639670932),(1269,75566866777478066511241399),(1270,118210453495989),(1271,604184560872730666951435001876),(1272,1319008),(1273,106115691372716),(1274,67623992074276),(1275,69827377856604),(1276,571992890495377446),(1277,53332622934089),(1278,122601385640006),(1279,69822679752751),(1280,2069021206831636285093404989341700),(1281,35738154770464),(1282,633902378359608697927306559697),(1283,53332488560672),(1284,562985691710398496),(1285,562985691106377760),(1286,140204578291884),(1287,328798509677723656),(1288,436889300727308296),(1289,30240126844950),(1290,68727664549933),(1291,4686036011750017957937),(1292,53332622442513),(1293,414377898519330836),(1294,73753035303646265017598037),(1295,136905574113449),(1296,9076653868811292082326),(1297,12148088979),(1298,1098981675453816996),(1299,1040433780048076967),(1301,67623992074260),(1302,32989040254996),(1303,562985691240636436),(1304,75566940623001156505264275),(1305,563003285440110624),(1306,4058752127206357917734),(1307,563009333223923732),(1308,106115557138606),(1309,68725651431484),(1310,563000536661000252),(1311,9003056067342383816868),(1312,1148518522240204950),(1313,1098977826827509908),(1314,109960827248721),(1315,9335178535359059820717),(1316,1139538264241578148),(1317,4827785482278566801817606686490711),(1318,69825297104947),(1319,436895898602676292),(1320,9408965512754617868478),(1321,2361467000100808409132),(1322,141304224751742),(1323,47834460635158),(1324,9445881522749001547966),(1325,105007051751446),(1326,950329346873811014),(1327,1098995421160382485),(1328,1044959372659425413),(1329,47833453846550),(1330,73753035303672658330419349),(1331,468414496172720145),(1332,1148555359906676919),(1333,255033179546521786635035754500),(1334,17114587340),(1335,139104932913377),(1336,120960574455941),(1337,1098999269653364937),(1338,1148553160883421371),(1339,16712057063),(1340,77380661434362020241326273),(1341,136905708339413),(1342,74660172417262997005050020),(1343,7674764365755724210318),(1344,13490110609),(1345,10738647061),(1346,999887088206897294),(1347,752170963739402334),(1348,122060220833975),(1349,292766963879641105),(1350,87970997764105),(1351,1121499673590669476),(1352,110512261300372),(1353,79171347292193),(1354,1153027620096778400),(1355,1044962118283944007),(1356,35738154696721),(1357,136905708339381),(1358,76171329511625752231428244),(1359,99517748904069),(1360,138551351550127),(1361,9335151503864080212132),(1362,1013430876867526816),(1363,8302025743298712887456),(1364,544994933439070225),(1365,1098996520874180756),(1366,136901949841586),(1367,17181909193),(1368,495453140528291910),(1369,4058752127208035762198),(1370,9445602264933125587089),(1371,9445881489759759761553),(1372,14295408774),(1373,905329640121639048),(1374,69827176489054),(1375,140754200477909),(1376,136904701427878),(1377,77077581330118790929023142),(1378,77380070868302693309612176),(1379,1108009218089869510),(1380,53332622712849),(1381,140754200461543),(1382,74775851171904),(1383,92919471177863),(1384,9445881522749001294014),(1385,1107994922022486151),(1386,139654017376430),(1387,38387490413869084560539692),(1388,3837386689776091471910),(1389,17181909238),(1390,1071984270166646959),(1391,4058752127206894788649),(1392,572013782222954537),(1393,11208491143),(1394,1098977826827403397),(1395,16712007863),(1396,9002857884217687482516),(1397,1013432524188377234),(1398,9445872500153832251552),(1399,1144051210187161672),(1400,69827377872990),(1401,1153045214095081632),(1402,9003060563795521085588),(1403,9076870067985174544455),(1404,9076838540034976899143),(1405,10738647173),(1406,1121517267790217349),(1407,117111142907997),(1408,2040039),(1409,468414497984487432),(1410,8486403092793753395252),(1411,9445602264932722991264),(1412,761196307889143942),(1413,9445854496201957490784),(1414,1040435979809603759),(1415,459421591710056492),(1416,4990022472863264745527480802885670),(1417,1819489987679658030),(1418,1148524020133937318),(1419,103366240837765),(1420,1035937873579024425),(1421,623995532835135325159973953700),(1422,1035945576267300947),(1423,9076843046387410083975),(1424,117112082825397),(1425,69827377815646),(1426,5030646720144626139966433471561894),(1427,124807187701924),(1428,9408884439714182512806),(1429,124806717800596),(1430,118211795779765),(1431,9445872500153832145056),(1432,1148541614467629206),(1433,3837283095438514528273),(1434,563009333223759925),(1435,1040432131183132807),(1436,1143993478645424169),(1437,463918595878494230),(1438,4058752127208035786790),(1439,1108016912255041711),(1441,1107986125795221654),(1442,572014334193565744),(1443,572013782424223761),(1444,563000534983155748),(1445,109407715909714),(1446,8560329696077853819015),(1447,1148541614467727510),(1448,468396903785209861),(1449,572016533284118576),(1450,4612176960270029504558),(1451,12148162693),(1452,463918596079820822),(1454,9445602261084432236694),(1455,31435023059277269992579092),(1456,1148524020133961878),(1457,8781650092015966797969),(1458,1148555360644636767),(1459,954842291477291049),(1460,792729753027379335),(1461,1153027619291496608),(1462,77380587606836832391102641),(1463,1121500773102297223),(1464,47832917008403),(1465,77380661420849021262217422),(1466,1148555909729329329),(1467,139101174472878),(1468,139104932864169),(1469,1035926878865449012),(1470,1148524020133937302),(1471,9002970490149545255045),(1472,135803981529221),(1473,106115154362518),(1474,864770297587703849),(1475,12282232980),(1476,69827377872958),(1477,17181909207),(1478,37782953658532082641051652),(1479,17114259637),(1480,27203967239142594794635270),(1481,1121500773102297238),(1482,136904768676053),(1483,4685936913317500477481),(1484,69827176153135),(1485,572013783833649207),(1486,572024227046481959),(1487,824251651749724292),(1488,117112149426308),(1489,990909028157669508),(1490,9003002017000365129797),(1491,532369531816794499237045960839),(1492,9261305965378909757502),(1493,257522358731418487443280674820),(1494,3136320334185749331972),(1495,468427692459982856),(1496,9076766473646993752159),(1497,59380607868976),(1498,9445881522749001416894),(1499,869291495843684413),(1500,69825498669118),(1501,224306882363473),(1502,9335151500565008507053),(1503,77078245480477032680243375),(1504,4575283472122610548780),(1505,572013783364026447),(1506,53332421550148),(1507,572010485097603104),(1508,9408979015306290381007),(1509,77380661434351023514378446),(1510,1148540514956067020),(1511,45633893752854),(1512,1008928926910283980),(1513,4575080794195117850661),(1514,140204712845505),(1515,3837386691973973729321),(1516,7674777890300112208007),(1517,68725181653069),(1518,247725470047715335),(1519,981896882443313287),(1520,130299510718544),(1521,9445881489759759892640),(1522,572014334193713222),(1523,53332018831392),(1524,572016533284118608),(1525,2361457992901419450412),(1527,4648867771589467684908),(1528,4648867771589669011500),(1529,9445602263833278414911),(1530,563009331411722260),(1531,118211393142934),(1532,68725651243067),(1533,9408965508355497582782),(1534,118207634620548),(1535,14429642884),(1536,69827176046639),(1537,563000536124137532),(1538,9408979022453853921468),(1539,1153061709319749815),(1540,1139542110049312935),(1541,3837386676580274069545),(1542,30239858483222),(1543,247725470584791078),(1544,70126184003803232857030790),(1545,68725651284027),(1546,1004420927289540672),(1547,468430992672219143),(1548,3837386691975785865248),(1549,453124441831974072297412173894),(1550,5152323844792523538197487405023368),(1551,1135029716073300092),(1552,77077839584549018143350918),(1553,631424986976103888759909777558),(1554,1139516820879220900),(1555,69825297104955),(1556,69825297129531),(1557,130857387614409),(1558,9445872513900345000045),(1559,572024229395554336),(1560,9002898420463094104198),(1561,468400752277233669),(1562,129755862343813),(1563,1040449725718405270),(1564,122604070346814),(1565,105011884277854),(1566,9076766462650871070886),(1567,118207567093831),(1568,118203875909655),(1569,69826370846779),(1570,4685936918815998361673),(1571,68725584339004),(1572,1819489987478298665),(1573,571992890025566240),(1574,4648863265240792809516),(1575,103912372674652),(1576,50583642480708),(1577,12819292332),(1578,131400163344478),(1579,67103315764164038528655398),(1580,122060219670551),(1581,138553499295951),(1582,887284450118410310),(1583,69825901322327),(1584,1824027674583752780),(1585,1783495277937418316),(1586,1004420927826411592),(1587,15100723209),(1588,14967038156),(1589,140202162446514),(1590,3837359659931050475552),(1591,906210193905181372407999758382),(1592,77078245480477032680317118),(1593,1130537659036631188),(1594,9076798001593969074199),(1595,9297978721614351212598),(1596,4501446951832817950743),(1597,981902929958609095),(1598,68723839180832),(1599,1040453574143320214),(1600,1044949476249747589),(1601,77380661420850670529659086),(1602,9408965512754617835710),(1603,463906499438460975),(1604,463901001544548359),(1605,140202431144134),(1606,1112516664799600773),(1607,563017030878896181),(1608,436900845800652817),(1609,727939573918184966781059522583),(1610,100616454529047),(1611,104465885880343),(1612,1153045213558153376),(1613,2231322579062831222582272818602005),(1614,140204444647649),(1615,110510717608068),(1617,110513066606725),(1618,38387195193903562189365268),(1619,9445881522748464226476),(1620,139104932864183),(1621,1139534415078654100),(1623,4300366066397728991312269945208964),(1624,119859452272786),(1625,1035941177416278153),(1626,136904298913985),(1627,17114800353),(1628,1107986125593673863),(1629,1108007568553951415),(1630,9408979019154983493822),(1631,99516540919941),(1632,139104933036225),(1633,122602056810576),(1634,16712122569),(1635,1099002564899086405),(1636,609136020496080754009288392838),(1637,74357424376962982666748038),(1638,9187514494832574906515),(1639,4686035998007666155573),(1640,1187975),(1641,136905573867703),(1642,56631426146377),(1643,69825901346878),(1644,10134536324),(1645,118208238592135),(1646,1035937876733272169),(1647,10738630791),(1648,9076694401208206639236),(1649,27203708975713965157310508),(1650,16712122537),(1651,135805256892580),(1652,314465183056053325130361192492),(1653,959370086871089300),(1654,453117490250211826354417614911),(1655,453124442385452955703035224137),(1656,1148553159809392751),(1657,1153058410180968679),(1658,626471412470925673997553410196),(1659,136901480038575),(1660,77380661434359817661030502),(1661,463922444504834121),(1662,720658413684662405),(1663,1108003720128938134),(1664,120960574890132),(1665,1121523314097315975),(1666,139644487065687),(1667,1035927981732978822),(1668,97314161918056),(1669,572008835561693263),(1670,69824827482185),(1671,1098999269653364805),(1672,1098999269787607236),(1673,8818012098225100103718),(1674,869299194305134737),(1675,311980235037594166445973274646),(1676,563000535318634528),(1677,52232909922324),(1678,9224480056519031406770),(1679,1148544912062750855),(1680,1121520017173348545),(1681,110512261218368),(1682,463901001544704022),(1683,571992890495205393),(1684,1153058410315284681),(1685,140752589668572),(1686,549493036112338997),(1687,1121523309331857470),(1688,21103259213195649492115477953826406420),(1689,1783494178157273166),(1690,19647369106213181461676036),(1691,9408884439714182586569),(1692,103366241099924),(1693,14124528241971170143075187611146534918),(1694,17114521813),(1695,114362699792517),(1696,99517144924307),(1697,12953239700),(1698,14429716613),(1699,1040449725517054102),(1700,8560239617486827618436),(1701,92915712581717),(1702,110512261218452),(1703,1153061708312993982),(1704,140204712665261),(1706,1139534415078768788),(1707,17181909161),(1708,252558206272996199300352745478),(1709,1108003719927685270),(1710,123708011364500),(1711,1121518367436087446),(1712,92918800089233),(1713,1153058410180960457),(1714,1098995421161300116),(1715,436884902143926289),(1716,4686035998007800373303),(1717,136904768757953),(1718,1013431975908999261),(1719,572024229798092855),(1720,1013427027905642644),(1721,1108007568553951367),(1722,1121518367436087431),(1723,572025879065534519),(1724,314454301432251563378183651334),(1725,7859195749650737307698),(1726,81917643235378),(1727,106115489988780),(1728,8560329692229227577479),(1729,2576123542324983460819311952044073),(1730,138003609215111),(1731,1139534415682830529),(1732,123709488177287),(1733,17181909064),(1734,13490192519),(1735,69827377815614),(1736,120960574890165),(1737,77379812613877415105822880),(1738,17114833145),(1739,14295834771),(1740,463918595878346759),(1741,1139534415481462938),(1742,571992890830938160),(1743,1153061706366836926),(1744,1153060607123661005),(1745,571992890495352854),(1746,571992890495377430),(1747,495453138514878481),(1748,138554371571901),(1749,1108007568822427783),(1750,569520124558573217209754656820),(1751,495453138984640553),(1752,562985691106394148),(1753,17114800360),(1754,16712007895),(1755,122604070223934),(1756,103908211408928),(1757,81917643251765),(1758,7933032307332180639879),(1759,609136020754357694537387278470),(1760,69519875879093912216346676),(1761,120960709206197),(1762,135254628819094),(1763,9076622340864584368191),(1764,1108007568822427798),(1765,53330676531217),(1766,1107986124788383891),(1767,110511657238663),(1768,110513200824455),(1770,626473226745130336671731679280),(1771,7932955736241568268438),(1772,120960574963913),(1773,1148524020133838998),(1774,1139534415078768836),(1775,1148557009039925461),(1777,117110136520868),(1778,15100723348),(1779,13221675141),(1780,1013430876397371487),(1781,16711753911),(1782,100617461989524),(1784,73753182877616450571665549),(1785,100617462030484),(1786,12147925126),(1787,2089249138005804045390101610545156),(1788,139654017433777),(1789,3652860698394811244615),(1790,1040435979809603750),(1791,9408911461862038323398),(1792,1837528577726980174),(1793,38386715538020300621275180),(1794,73753182904654541010337960),(1796,127006882062505),(1797,1842018980395655174),(1798,563003285440069692),(1799,1837521980522930254),(1800,123709689569481),(1801,77380587633871626241040558),(1802,12752183462),(1803,927845989125062799),(1804,67103426629303556386209934),(1805,563017029805056045),(1807,122060220711095),(1808,1764713253186827332293595865694212),(1809,16040902799),(1810,563000534513369133),(1811,391858251249369095),(1812,12027736547755672788998),(1814,572010484829167638),(1815,572025879065796695),(1816,9445854496202562379957),(1817,121504558719036),(1818,1148541614467629239),(1819,631424986976139899957829845014),(1820,1139534415213011125),(1821,1098994319703179412),(1824,1139538264241643693),(1825,9335119953376042066052),(1826,76473782561597640269111313),(1827,4021858626415561875526),(1828,140754200223925),(1829,1153061705090981983),(1831,9261373532570748764310),(1832,631423777755100336306609701014),(1833,1148554810553598177),(1834,1148524020670898357),(1835,1121523864859746468),(1836,572025879535558743),(1837,563003285574426644),(1838,127008694321367),(1839,563003286044188745),(1840,106115422920873),(1841,3837314620635906121735),(1844,136904298733737),(1845,1157564200911634496),(1848,905316444572663956),(1849,1153045214430617760),(1851,37480131907821365780660300),(1852,4685909891720273322016),(1853,114905475432480),(1854,1044945627622998087),(1855,92919471177861),(1856,617050328923709508),(1857,968379483134885942),(1858,1837535725022232626),(1860,9408979023553500029150),(1861,33539064520742),(1862,3837386668333064380454),(1863,4058752127208774099017),(1864,40545916528959928319303275651009159238),(1865,77078356151936474907336882),(1868,54432000286740),(1871,118207634522244),(1872,116560313360519),(1873,4649011904371877331020),(1874,1157565308946088000),(1876,30239120080915),(1877,47832447107091),(1878,13503584176538181550119),(1879,234198726703366148),(1882,1747425245675167748),(1883,118209648001171),(1884,123708011348104),(1886,77077544414117043620905126),(1887,9408979025203304448222),(1889,57179973738535),(1891,37480759160173565156376652),(1893,10256777048639016419346),(1894,122060220457095),(1895,122060220211335),(1896,127008694263955),(1897,1040455223679312073),(1898,69826371084375),(1899,572017629976780822),(1901,38386900045993434027507756),(1903,9445872513900345000109),(1904,1022438075987951764),(1905,53332622811168),(1908,1121530463203934262),(1909,1035920832222511120),(1910,83019436843090),(1911,30829305680793252013326340),(1912,191870819483724),(1913,1121522763334205512),(1915,9298059812248247607377),(1916,27203967239144242988359686),(1917,2656412220204165152772),(1919,17531416839961858464342022),(1921,1121530461124223145),(1922,495453140125556784),(1925,3837359664329499680836),(1927,4058752127205888040982),(1928,122060220588179),(1930,3542193746401240399948),(1931,67103316016415098771914884),(1932,18135842874295424141901830),(1933,1062977068563013765),(1934,572024230133956687),(1937,105565801316527),(1938,234199826416320516),(1939,1783478785128718412),(1941,77078245480485829779841196),(1943,120960574890117),(1944,9076870067985173766183),(1945,10738630679),(1946,68723436593188),(1947,10738532375),(1948,130857387352233),(1949,563003285440184340),(1950,572025878663061566),(1951,963883583378350217),(1952,30830929165428868883472390),(1953,459421593857802316),(1954,1108003718115508390),(1955,463904850171043881),(1956,3837386668332997222408),(1957,10738622600),(1958,16711868617),(1960,463901001746030614),(1961,1013427027099844741),(1962,139104932602025),(1963,3837386685927331012676),(1964,9445881521099197178046),(1965,30830486416546749686530052),(1966,549493036447842323),(1967,1787996129121157170),(1969,423386199232012307),(1970,118209782218888),(1971,572008833883758630),(1972,9076798001592157913238),(1974,15100993672),(1977,38387232159450402621153321),(1978,118208238616712),(1979,118210252169382),(1980,562985691710398512),(1981,17114259622),(1982,1842007985816510510),(1983,240188478282967622498522669102),(1984,4685936917166730846270),(1985,38387232159441056772317225),(1986,123709488275639),(1987,179771359150084),(1988,486445939729899561),(1989,161082346160172),(1990,68726725238869),(1991,14899929286),(1992,135802303979684),(1993,1004372540053184550),(1994,4990042279903893563866238705385620),(1996,201764276387884),(1997,1035941177416278183),(1999,33551491928951996283306028),(2000,69827377856572),(2001,116004651442196),(2002,50583374045252),(2003,2576175538225075449395465706487852),(2005,33249297426088229165522985),(2006,4058752127208505663561),(2007,7932717019069615677550),(2008,572010485164728393),(2009,103908211408944),(2010,87970997739655),(2011,117107921231941),(2012,1035941177416278159),(2013,35738289143849),(2015,810742502202318997),(2016,563003286044237904),(2018,34088820334630),(2019,572024229798355023),(2020,3099395315889243996164),(2021,68725584339012),(2023,69826370871355),(2024,549493036112338963),(2025,8302034753246343725201),(2026,3837206520499544596488),(2027,143617668984422448746939432964),(2028,68726725271643),(2029,68726724976693),(2030,1639378441399312428),(2031,1783495278876639276),(2032,27203708975711765798461486),(2033,68723839320109),(2034,495453138984509485),(2035,60480119504941),(2036,108307734503444),(2038,436895898468458528),(2040,30829748429675369062522886),(2041,4058752114562175590433),(2042,617050326775963686),(2043,105007723020320),(2044,633902377325937933076073472041),(2045,563017031013433421),(2046,1010197458956893768208167018518),(2047,468426593351049284),(2048,1819524072808636460),(2049,572014334193483838),(2051,752161617890566214),(2053,74962403890174455469899940),(2055,554003234286264358),(2056,4685968447862754492454),(2057,572014334193680422),(2059,468418345939894319),(2060,14647106637931078631428),(2061,14610114074992051601452),(2062,2140029502325107499012),(2063,468430991934283783),(2064,468430992672546863),(2065,117108055801989),(2067,19647332235249081842548777),(2068,25994192765705135744663556),(2070,563017030140862524),(2071,414377899861377029),(2072,468418345805676589),(2074,1139540463667921060),(2075,88253614212431009995194372),(2076,14647097629632178044934),(2077,807168341448865030987638505513),(2078,57180980633648),(2079,319784162389303300),(2080,391858252256043027),(2083,9408979023552627589310),(2084,68726725247027),(2091,572025878461669447),(2097,139100905971776),(2099,3136266277794537988117),(2107,137997233012830),(2108,626471413061253009550160543838),(2109,1148518522441482390),(2113,314474250516281330905391939660),(2115,9445602264933595349041),(2118,572024230267854903),(2119,16980598910),(2128,486445939729899537),(2130,4575080794195117875246),(2133,243207025671061508),(2137,1153061709319823535),(2138,12147736630),(2139,292763115857453076),(2140,1153027620096893088),(2145,3136189716049103593478),(2149,15053115172981817532478),(2150,69825297104943),(2151,127005875339414),(2156,69825297096763),(2160,69825297080375),(2167,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613628 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170432f87070d15 0x1a424b1c83d024a 0x28a638381250b82 0x221a0bec20102f9) (w 0x23f46914b418b8a 0x171c4298b41191a 0x19d444781250b82 0x1114092c9631452)) (q (w 0x28a607584c692c7 0x2d725a0c14b2171 0x4944244b5b81f2 0x1634721859297db) (w 0x5ec2c94c8d8cce 0x382c3e14ca1871e 0x32b624684a906c6 0x20da691c5d110a9))) (q (q (w 0x2fb44b18d538ba2 0x21726f0c7991ba7 0x17444314def8ba2 0x2ddc30a8cbc9c0f) (w 0x18542db4e0b9216 0x252451381ca9c3b 0x160473081730b42 0x27cc07987f89c57)) (q (w 0xe3c0ba88709c7b 0x3a454181ee9c7f 0x26dc46a8cad01ce 0x14ac246826b1c4e) (w 0x7be38488450296 0x20ec1b08e3d001d 0x16843338e3f03de 0x20e441f85c10b02)))) (q (q (q (w 0x378471586fd109a 0x211c4b185c11ba6 0x7be4b18bed0b9e 0x1a1b0c1892025) (w 0x7bc5f689638b86 0x2a0e0a58b5a83df 0x16ea5adc22915b9 0x14f447f40b38166)) (q (w 0x24da47fc13b0266 0x151c2274bed8bee 0xd8c03181f2889f 0x1c7c3e1852b0e5e) (w 0x33c0ca86f50e36 0x7ce246818301a2 0xbe64be82f91295 0x199c71f88fd03e6))) (q (q (w 0x214c43385c3111e 0x49444880070ba2 0x3ce20f9c1ef110e 0x223c0cf8e09183a) (w 0x1f40f988750b86 0x1c2e888530b82 0x221c36b81251122 0x224400385cf03de)) (q (w 0x38720f9c1ef024a 0xd8e33d81e3144e 0x102437ac38713bd 0xd8c140865d0942) (w 0x38fc00785a11a6e 0x199c68f867b0b02 0x225435285c3111e 0x214c2e7888703e6))))) (q (q (q (q (w 0x224400385c10ba2 0x214a0f9c12503de 0x17442e78887121e 0x7bc448800703e6) (w 0x1d464f4125824a 0x7ce100858e83df 0x2b5a100c17f152d 0xa0637186df0622)) (q (w 0x1b3a19ec33d0f7d 0x39c4cd47bfa0ee 0x187630e8a58921f 0x2c4a4efc0f90239) (w 0x266c40f4a278e4a 0xc547168dcb01ce 0x197c6944a5990a2 0x2134339883f152f))) (q (q (w 0xc547a34c1d94aa 0x1b2c3288e049ba7 0x38162e38b529bc3 0x10fa40bc317102d) (w 0x9ac698443f9452 0x38768668b129a63 0x211a52ccdeb14b1 0x20ec713c3151e8e)) (q (w 0x178c344867919e6 0xa2a679c1250cbe 0x33cc41b4e2b9af2 0x29da679cc1d107e) (w 0x37ac41d4235846a 0x9ac21f8e2c9c7b 0x20fc295848d1c7a 0x390e6f5889a887f)))) (q (q (q (w 0x21f2726c4111781 0x123421f8e431a62 0x20fa21fc705024a 0x1c9470e4d319bd6) (w 0x387629580cf01a2 0x38742958a291075 0x9441a98125091a 0x21fa514cd31024a)) (q (w 0x3876300860314ee 0x49451483151075 0x296442a4a299a62 0x10fc06681251452) (w 0x2c4c0c089f89453 0xe6c0d54a598e4a 0x22e426485810cea 0x21f40198d9901d6))) (q (q (w 0x19d452c83528ceb 0x37ac2f1887d062a 0x28a442d889b04a2 0x1c1421f80d1019e) (w 0x4942468c1d19e6 0x19cc54b8868887f 0x219233ac43f10e6 0x25744368a299736)) (q (w 0x494434865f1ac6 0x2bb44754a598a56 0x2a5e64c83ad0aea 0x19d452c886b029a) (w 0x8d233ac43f10d2 0x277c5144a598292 0x2b24410807b0292 0x49443485dd10da)))))) (q (q (q (q (q (w 0x21cc382886b0a56 0x10fe21f86750df2 0x29dc33ac6011b5d 0x28a6092846d0ba6) (w 0x2bb65148cfb108d 0x19cc33ac6751d7d 0x11b42e98523109a 0x2562576caed024a)) (q (w 0x2bb441b4c1d84da 0x326632f8aca95db 0xc2230ecad10c39 0x281475f4cf385aa) (w 0x2114502c5491322 0x326442686a50ce6 0x31144234aed95da 0x2c2a622c48d1932))) (q (q (w 0xb5c5564b0b8b32 0x1b3c2fc830918a6 0x239216bc65f0d96 0x195434a8aad061a) (w 0x21f447a84f705ae 0x311458588b9194a 0x494576865f0692 0x1cae0d2872a85af)) (q (w 0x2334585c5231a55 0x326447a84f7108e 0x2d6216bc48d05ae 0xe8c2e982a31936) (w 0x1e9443e4b598c06 0x202445c83a316b2 0x2bb42468c990ba6 0x360c41d42d785ae)))) (q (q (q (w 0x326465485d3108e 0x20dc576848d05ae 0x398c7858ef885af 0x1e9625284ff09f2) (w 0x3c12404d00106a5 0x2d661288aed8ba6 0x2c4c85b87c51011 0x2d6430586090f8a)) (q (w 0x94447a84ff09f2 0x1c1452a8845024a 0x174c3d28fb09013 0x1c1452a8809108a) (w 0x90458942d785ae 0xb5e16b88368f4b 0x174c6e085230ce9 0x28a423688730ce6))) (q (q (w 0x281233ac125091a 0x21cc33986f90d4a 0x197c33a8acb10d6 0xb5c43986f9109e) (w 0x18047824675887e 0x36b4092825114ee 0x202624685d30ab6 0x213c4048a6f10d5)) (q (w 0x2b7c4324a0585ae 0x2dec4368b051952 0x19d4404886b140a 0xf4c16b884f0ba6) (w 0x18147cf42d7887e 0x3e43a68a68887f 0x57c14546758686 0xe3c4cb81168e9b))))) (q (q (q (q (w 0x1a0c395480980ea 0x265e7fa81168e57 0x29a2502c059037d 0x19dc4974a298c02) (w 0x2c1613b8b569597 0x34a25abc1571fa5 0x19bc6504c458cc2 0x2d4e2e18b529937)) (q (w 0x3d22650c6631c61 0x19fc7954ca58b96 0x34a63428f6899f7 0x33e239bc00d0e6d) (w 0x150c72e4cf98dfa 0xf561ea88509a57 0x2a52049c00d0125 0x18fc53e4a958296))) (q (q (w 0x34c60c68e8c94fb 0x342a002c0050e7d 0xc7c4b9473f886e 0x12c42c28690863f) (w 0x192428b86cb0c9a 0x1616382865f157e 0x3e42049c4070125 0x365442649739376)) (q (w 0x27ac062800e9a17 0x30240f187ab0d52 0x2b546818ac113aa 0x160453b8e41167e) (w 0x19e436b865f0bae 0x31616b8d0b04ee 0x14ac77985c71289 0x334c44d45d7891a)))) (q (q (q (w 0x19e406285d7125e 0x335a062cd0b0cbe 0x2a0441745d78a56 0x22e47168dcb01ce) (w 0x3ecc4b949d5862a 0x62454d85c704a2 0x178c557870513aa 0x49441d83150bba)) (q (w 0x25ce16b8d0b018a 0x15e453bc45d1b5d 0x335c44d8523029a 0x22742e386030bae) (w 0x20ec09283151932 0x2b064b98d0b018a 0x1b5c1a484bd0469 0x209c0a48e2d01ce))) (q (q (w 0x1c1444d83151b96 0x175c44e4ad5824a 0x2b04382889b15aa 0x31441d831512e6) (w 0x2142062cd0b024a 0x2a0440f45d79bd6 0x216c7168dcb01ce 0x175c18a8aaf0e0a)) (q (w 0x342c09280c510aa 0x2ab467b85bc818b 0x16f641d865f04ee 0x11a42ebc05b1389) (w 0x27162958d2e92e7 0x2112540ce4d0c59 0x4942de8315138a 0x4944de8846938b))))))) (q (q (q (q (q (q (w 0x2b045cb88b89583 0x36724e2c5bd138a 0x1c142c382e104a2 0x20dc09285bd138a) (w 0x372c52c881e8b0f 0x342c2c380c48b7b 0x17046a540c585ae 0x248e49180c48b0f)) (q (w 0x20ec41f865f1e05 0x3ac4af49c5818a 0x12224afc1251c5a 0x17dc1e88a5999a2) (w 0xfd41fc87210892 0x226c03e84ab06ee 0x1a4434787050c96 0x123425e895f143e))) (q (q (w 0x248c4e285870cbe 0x2dec3724721818a 0x21a448485dd0a56 0x248c4e283150e42) (w 0x3140d881250d5e 0x24262c389d68e43 0x5a2390c0c50e42 0x245c42640a18142)) (q (w 0x3ba20b4c0c50bca 0x352c2f2865f0b8a 0x3a469d84aa9247 0x123413588d501d6) (w 0x21b24afc52b0362 0xc54295895f1a5e 0x21ac4f788b892bf 0x197c24685c512be)))) (q (q (q (w 0x1c840b481251246 0x5a60628d4b018a 0x17940b487050d21 0x29f43474169818a) (w 0x17940b4865f02e6 0x128c062872107a6 0x192432a82c2818b 0x316062884882d3)) (q (w 0x1c8630486031eb5 0xf82491c1f50c51 0x257e2e983dd12e6 0x4724b9cf990c21) (w 0x16541f6838f132a 0x17e436686511492 0xdbc19389f312ee 0x26ba193c66706ea))) (q (q (w 0x171c5778aaf1376 0x221446282510312 0xf4c32f80cd10c6 0x27521f6c5dd024a) (w 0x52408c46cd937a 0x38b46e580e7103e 0xfb441d83150d9a 0xfb609285dd019a)) (q (w 0x177608c813f1349 0x1d41c785e307e9 0x3c4264800f0736 0x9442ee80e701ee) (w 0xfb442d88bf10fa 0x334246812505ae 0x2421f6cdeb018a 0xb5c066865f0cf2))))) (q (q (q (q (w 0x38745ac4091818a 0x2b022eec12510ee 0x14ac2ee83151a5e 0x16f442e45dd824a) (w 0x38b4466831501ce 0x14ac2ee885510a2 0xd2424684bd109a 0xfb40488845024a)) (q (w 0x2efa048cd951092 0x21221f6c557068a 0x5343d940918122 0x177612881ba8b7b) (w 0x24bc3278a9f0b79 0xb5c04880c5019a 0xb5e11286f28123 0x1022048c0911091))) (q (q (w 0x17a404846cd8a76 0x17a471689f08bd3 0x1f408d80e71522 0x17a606280cd0122) (w 0x161e2c389171145 0x197c2ce85c51a95 0x24452a88c70b0e 0x17a441f45878bd2)) (q (w 0x12f4050883a8b3b 0x161c36b85e90122 0x352c2ce85c5108e 0x50464840a18122) (w 0x45411a8eea8b3b 0x38b46e580e7042a 0xa8c36b8349097a 0x4942e28845062a)))) (q (q (q (w 0x352c06280cd0122 0x2442c380a1107e 0x21240488b790bd2 0x934120878a8123) (w 0x3164e78ae88143 0x348a11ac5d110b5 0xd3451545878b9e 0x1b7c37290c30bd3)) (q (w 0xf421a843d0ad2 0x123429584c7136e 0x13fc27c8f40886b 0x1234263803d195a) (w 0x123429589b7086a 0x3d9c10086e4886b 0xc54463c52b136e 0x192c32c82bc922f))) (q (q (w 0x26966a98006925f 0x245c21a49af8122 0x10d600385c1091a 0x8cc1cd877b0ff1) (w 0x1a0c0d28add0b76 0x6962c080070b82 0x21aa3bdc3bf001d 0x1312432c865122e)) (q (w 0x60c13a459b8b36 0x31213ac31504d6 0x60c05e40c58cd6 0xddc73e40bd891a) (w 0x1c2e0897d14ae 0x196413e83629377 0x27160cf833b1bfa 0x28044f880e71ce1)))))) (q (q (q (q (q (w 0xb0a4eac55b07a6 0x170c42349d798a6 0x28062e1886c93df 0x17040d289c501a5) (w 0x17042c085a1000e 0x27bc4d78091000e 0x22e2069c091000e 0x128400741a58b86)) (q (w 0x34dc68f865d0812 0x10d444286a50cf6 0xa3c13485cf10ee 0x5742cc81251296) (w 0x17dc4d7887102ea 0x16044be83770b1a 0x24400385c10cce 0x28c24e2c0d31072))) (q (q (w 0x347c204800f0942 0x19ec69b83630943 0x38fc37a88850d4a 0x4942e78877086a) (w 0x16042d085990cce 0x24400385c1135e 0x75c1718f18886b 0x13e41c08c50943f)) (q (w 0x287c515c7ef07fa 0x1edc3e58d2d0b9e 0x245c1358183032a 0x1abc06780d1086a) (w 0x6c400385c1091a 0x24409280d3135e 0x128221ac9c50b32 0xd8c71f86f51a6e)))) (q (q (q (w 0x21cc43486a50cf6 0x199c24688650b9e 0x16042d0812501a6 0x24400385c1135e) (w 0xd8c21a884486c7 0x1fbc2be8d2c86c7 0x1c5c0ae83fd0b26 0x129c13a828b06ee)) (q (w 0x233c6438e0f1626 0x287c00385c1091a 0x33c068872504d6 0x14ac2d14275817a) (w 0x1f2c6968a2b062a 0x1c6c3db877704ea 0x33c0688195143e 0x12341358183017a))) (q (q (w 0x173c50088d1034a 0x1c35780d306c6 0x26bc0d88091024a 0x1f041d840bd8cce) (w 0x1314526803d2002 0x14241ff852f11aa 0xb84174893d110a 0x173c0ae8291051e)) (q (w 0xddc27b841310e2 0x1abc4be82f90952 0x156c4d78007091a 0x199c0698599017a) (w 0x20fa0cac091024a 0x2f441d826b13aa 0x33406989af0b32 0x173c0ca80d1019e))))) (q (q (q (q (w 0x1cda0cac091000e 0x120c0078409029a 0xfe41df83b701ce 0xddc03e86a31376) (w 0x38fc00385c112fa 0x53447e8e70834b 0x1bd40d280cd10d2 0x6542e788691c7e)) (q (w 0x26bc00385c10b02 0x65604880bd0cce 0x2dc41c087b50315 0xc8400e82e90826) (w 0x25f44a58a2d0952 0x696246826b0306 0x3442e189d51139 0x9ac0d280cd019e))) (q (q (w 0x6542e78a0111a2 0x34c05e89af000e 0x26ba05ec091024a 0x227205ec0bd1212) (w 0x137c26240d38b86 0x4963e087c51c52 0x1b2a0cacda111d5 0xac65541a58d4e)) (q (w 0x17641c589b1191a 0x11ec2b942758b02 0x144c28d840885f3 0xd8e1988ad08643) (w 0x12ca1d8ce0b1209 0x96c4b843fd8056 0x2794479425b86e2 0x15a221ac6690d4a)))) (q (q (q (w 0x1c8449944839cf2 0x41e2250c52b0996 0x312a284c5ed0c42 0x1e941ac423b8476) (w 0x20fa2d0d00106aa 0x58439245a384ea 0x1c86047813a8d47 0x17644d847378a8e)) (q (w 0xe442ca47a58b02 0x18ba3dac6690bee 0xdd23f7c1f103ce 0x78a432c36f16da) (w 0x11f41fc4225844a 0x23ae126900090e3 0x24262c0817514c1 0x23ae1aa88eb06b5))) (q (q (w 0x245e249869d09cd 0x48448b49718a5e 0x1f743e28edb0a1a 0x18bc58984690eb2) (w 0xd4436985ed11d2 0x1abc17082e905c6 0x754589450d817a 0x4922d0c5a111d6)) (q (w 0x1f7629585a108c6 0x23ae17083511ba9 0x37f248bc26d0519 0x180418685bf0cb2) (w 0x132c49988d90736 0x13124bec683098e 0x1b9446c860115ee 0x8061008932935f)))))))) (q (q (q (q (q (q (q (w 0xba414881e706b5 0x182c76182209377 0x1c8c18d821913fe 0x173c23682f50f2a) (w 0x231a17ac52b21b2 0x132a3cac52b11b2 0x231e07582b1007e 0x27166d28c9313f1)) (q (w 0x292a4eac5cf0c4d 0x194432a869518aa 0x24d24f2c6951876 0x382479c839b0c02) (w 0x28061c88408926b 0x312250fc15f1c41 0x28ae1ad83550622 0x287a518c4991401))) (q (q (w 0x195c37a4a1f84d6 0x292e16c83089493 0x3bba52ac38307c1 0x27e407582510482) (w 0xb4a52bcda51b3a 0x124c26342d388e2 0x2712560c52f1523 0x3524e2c7850ef2)) (q (w 0x3f7a39ec7190e7a 0x11a4317862d0be6 0xa2a403c7c9100e 0x128256ac73d0032) (w 0x12547b144a1a156 0x132c01d8a0e95bb 0x131a574c3a500b2 0x2bbe39e90ab092a)))) (q (q (q (w 0x2bba57bc5d31865 0x94457b852b15d2 0xc6c0c089be95d3 0x1cce186873295ef) (w 0x3f403384e5023a 0x1a9c205840896b3 0xd6458988eb0f8a 0x36bc36e860b06a6)) (q (w 0x27c42b9809308ba 0x2db612885230a5e 0x15ec2f6845d1f11 0x1a746744b798d96) (w 0xd3423486e311b2 0xd4a5bdc5cf11d6 0x23fa40bd0b7102e 0x2aa4161881d0112))) (q (q (w 0xd642f6830d13e2 0x205c1708b7b0da6 0x94485b8b6d13ca 0x173c6868b59106e) (w 0x212401980fd0352 0x145c341884d001e 0x37c06c80cd0cd2 0x3f40fb85a2902f)) (q (w 0x211440b800f107e 0x207a2d1c0d901be 0x211240bc25104aa 0x21922d1c5a30faa) (w 0x3f43848b5d16ee 0x37c3ef800f107a 0x168c334851701b2 0x27963418cb891ff))))) (q (q (q (q (w 0x196c4f28de7001d 0x3e46558d550936 0x94c41648ff91fe 0x46c0aa8055037e) (w 0x216c11a8ab90232 0x2e0c0bf819f0352 0x23fc45d888d01f2 0x19412345a38b46)) (q (w 0x37741bb890300aa 0x6a443785cf1306 0x6a606c80df001e 0x6a443481f704e9) (w 0x126c1cb800e8353 0x32e40fbccab1aaa 0x1a0c0d48d550cb6 0x6a607c85a310d6))) (q (q (w 0x2dc45d4850d06b1 0x28b44268d0d062a 0x161c40b883f1076 0x2b8c0338069008e) (w 0x3c0a68cd11206 0x33406c80df1092 0x6a46f285170cd2 0x22e04580a4848f)) (q (w 0x20f413ac70910c9 0x53441d8a2d05c2 0x91c28b81a90cd2 0x6542bd41a9819a) (w 0x6a46f241959b0e 0x6a405e89428353 0x37c47d41a99bca 0x7de0fb824781b2)))) (q (q (q (w 0x107620e844d0811 0x6a60d480f703ed 0x28b4145801914ad 0x7de6d280e904d6) (w 0x2b747fe82170f15 0x12540748eab16e2 0x28b40f6826b1af2 0x3ac5ee450d9296)) (q (w 0x1436135850d0b47 0x61c25f87250509 0x310c86c82af16e2 0x58428683191d16) (w 0xa12286c26b1296 0x310c15786e3097e 0x35e439283190d3e 0x2112142c26b0b46))) (q (q (w 0x1cac0f141a98352 0x23fe4f987f890df 0x27961358ad51459 0x6a60d48a6f1089) (w 0x21ba52bc0bd1082 0x1b3c2fc86550d52 0x17641fa46a98da2 0x20fc1c5807b076e)) (q (w 0x1aa427b83211f62 0x1aa6334881d01f2 0x11b47d889811f11 0x1e943c5883f1002) (w 0x12823d2c15d02be 0x9bc5748c33006e 0xa2c14881c10376 0xd8a250c2510ba2)))))) (q (q (q (q (q (w 0x328434843638cfe 0x144c24c84b090df 0x3841504a6f8cd2 0x2ba631d88cc95ab) (w 0x12c24edc9db0b75 0x3efc25c4b598ca6 0x38414d4b5d8b2a 0x18145d2895e96db)) (q (w 0x28b456f8eab019a 0xe8c13581890b46 0x148c3008fac96f7 0x2dec43e88db194e) (w 0x241417083b11172 0x29ba5bdc669111a 0x35445bd889b0716 0x102424c84db111a))) (q (q (w 0xc8404b88f30bee 0x25e42d88bf0d5e 0x39c0a585570e85 0x2dee0c4826b0562) (w 0x2db25d2c6011a9d 0x19a45bd886b0606 0x2b4433d88b90c9e 0x25c1b1887d10b6)) (q (w 0x22fc6a8890b046a 0x1e644464097911a 0x1b346c34097812e 0x8d66ef85f70a2e) (w 0x126427a89071495 0x13d63348517127a 0x22e00780650115 0x145c366c1591ce5)))) (q (q (q (w 0x239c4838cf28f33 0x15142b8844d1b3e 0x69c1e285be90b7 0x173c06941a78c2e) (w 0x145c33484ba81a7 0x174c2e3889c878b 0x292e2a28bc88977 0x23625bdc3190f11)) (q (w 0x2b6446f88cd0556 0x1cf48528c329753 0x2bdc86c8add177f 0x2f2613585a30a56) (w 0x12d408b849b193d 0x2f7679788fd1e5e 0x155c4268c071075 0x38aa61dc321109a))) (q (q (w 0x9ac2d18add0632 0x168c6138d789893 0x9ac56e8c490516 0x312616c8132984f) (w 0x2ddc19586190de5 0x29b43c14c4b860a 0x4fc5f146198c32 0x96e0aa825a8f07)) (q (w 0x2f8e19b814b06e1 0x1ec2458b4b07e1 0xc3c4284b4b870a 0x9342358c0712b2) (w 0xbca628c21310c6 0x1f7409282f70efa 0x29b44804125807a 0x3aac39e42f390ea))))) (q (q (q (q (w 0x1df613585a30312 0x48e41e812319f1 0x6245168b510ef9 0x1f7683188388efb) (w 0xb8405e877d0245 0x2b7439e41238ba2 0x24041b1873a8efb 0xbcc21a86a51076)) (q (w 0x17dc21a86a50246 0x48e42687dd11e6 0x20f419085571895 0x48e41b8123109a) (w 0x53c3008d0906e1 0x11cc291881f0de6 0x18a20a7c56b0ace 0x1e0c179c239174a))) (q (q (w 0x19ec42e85c3029e 0x17b427b832115a2 0x218c4858937120a 0x2f8a0a7c66910a6) (w 0x1bcc30086290472 0x17442b38523066e 0x23c1328a7e86c7 0xd8c20488250c32)) (q (w 0xd8e2b5845d08e6 0xc8448582f306e1 0x1a9436789370bda 0x174441e813f0cd2) (w 0x17e42f6814f06c6 0x144c27b89370bee 0x48c33486a50d9e 0x2a0c5bb4123909a)))) (q (q (q (w 0x2ddc541883a829f 0xd8e07c8b8285e7 0xb842958c2705e5 0xdc634a8c2c85e7) (w 0x48c41b82f30fb9 0xfc45ef800e85e7 0x365c5a58f2f14de 0x251230cc38b00f6)) (q (w 0x20f239dcabd0c66 0x122c77642f385e6 0x2af431988cc8f07 0x24165ac86ce9203) (w 0x17446138bc90a19 0x96c413450d8a56 0x19a4367865314e6 0x1b3c34a86e3061a))) (q (q (w 0x26e42b38a1909ee 0xbcc091852b0cd2 0x2516129862e84b7 0x17e43178329210d) (w 0x3ec427b86d10bda 0x241250cc5cf08da 0x29744cc49058cd2 0x23c1f880250736)) (q (w 0x11cc40f8a5d80f6 0x13dc190856508ba 0x286442a838b120a 0x2fca40fc13f0a56) (w 0x1a5431786e30472 0x13dc36886cf0bda 0x2866295846d1f62 0x11742398a5d1045))))))) (q (q (q (q (q (q (w 0x13dc28d85650812 0x21dc1c58a6f120a 0x2d04482c13f0a56 0x207c2e8850d1432) (w 0x4fc33480bd0d5e 0x213c4a782a08a1b 0x1ff633487fc8543 0x1024410838b14b9)) (q (w 0x144c09f8ad510d2 0x1594239845d0a36 0x28643fe852b09ee 0x2f428682a10ba2) (w 0x48c09f852b0cd2 0x48e41e825b05e6 0x9ac46386a30515 0xfc212dc18b15ba))) (q (q (w 0x117430c42a197be 0x159c2b4885509ee 0x2f8447942f39372 0x15ac42e84f70b86) (w 0x1bcc628867b0c02 0x148c29485250de2 0x205c1aa830d05e6 0x48c43186a506b6)) (q (w 0xbcc40b450d85c2 0xb842958a0306b6 0xb840918a030a1a 0x96c135874c85e7) (w 0x180453686f284b7 0x23cc2f685f70c52 0x96c61d8251109a 0x9442e88353061a)))) (q (q (q (w 0x1bcc426425b9072 0x148c2b08daf0c02 0x17441a9830d04b6 0x1f6a12dc2e104a2) (w 0x1c7c77d878508da 0x407c0dd8eab002a 0xc3c4238189194a 0x78c85a820f2166)) (q (w 0x96c18382ff109a 0x94417083530282 0x3f74316425b8ba2 0x211a17fc60316a6) (w 0x1e2c40082ff0f4a 0x2f435784a102be 0xc5c6ce852b1852 0x9442e8835304b6))) (q (q (w 0x48c17082f3106e 0x2a1c42342ff9072 0x9dc07c872b0572 0xc3417f883b139e) (w 0x96c6ce852b06a6 0xbcc41b82510ba2 0xb5a12dc12305c2 0x159a16bc2650452)) (q (w 0x17b427b86291c96 0x213435289370d9e 0xbce3348251061a 0xd6217fc21f1899) (w 0x1b3a179c25105e6 0x2a2250c669211e 0x17e416b8f8908ba 0x23c49b85570bda))))) (q (q (q (q (w 0x146c190881d109a 0x50425083490cd2 0x48c41b82f3027e 0x34dc19040a984b6) (w 0x1a946f786cf0b02 0x170470385c30b0e 0x2a612d86690152 0x124c26381250989)) (q (w 0x118c2848e7716a6 0x3b8c2b4831509ee 0x8ec4dc83590ace 0x94405e86af1406) (w 0x49629585d11852 0x11b448286a9108d 0x1a543018f891276 0x1b4436787bf0bda))) (q (q (w 0x49429585d11592 0x1e0c4cc42d78cd2 0x23c03d8025022e 0x20747d8883f08f2) (w 0x4fc16b84f70642 0x14ac41b8ac9024a 0x19a4091825b0152 0x48e07084b88153)) (q (w 0x49655e837116a5 0x194c2f5838b16b9 0x17b43658de10ca2 0x1a1c334859916a6) (w 0xb5e59e889a84b7 0x2112179c6031e1d 0x9340c540a98152 0x142a1b8c35b06aa)))) (q (q (q (w 0x77c68a44a19de2 0x36447978c8c8a13 0x16042c686c30716 0xf7402d83828a1b) (w 0x2f02289c46d1422 0xe8c3cb861103aa 0x1e443d688050a26 0x144e2368ec70f1e)) (q (w 0x20f430cc6fd1099 0x1aa62ec88468d47 0x2af441f838b07de 0x1a74262839b1372) (w 0x1a8c2418e770926 0x1abc2b3856908ba 0xfbe2ad80a9017a 0x120e41e852b0c31))) (q (q (w 0xfbe2ad80a907de 0x2a41f784831dc5 0xe2c28643ef8ab6 0x170433485871bde) (w 0xcbc28487f88907 0x1c7c3b081428a13 0x398c5d7880300b6 0x124c24a84a10826)) (q (w 0x16c12481be8a1b 0x50a30cc71b0f02 0xc6430c875f14ce 0x18f230ccadd0556) (w 0x1f343cf831d059a 0xb360a1875f0eba 0xddc2f6815d2015 0x174599862f0382)))))) (q (q (q (q (q (w 0x3d9a351c3d304a6 0x250c08a47838c32 0x1d7c3c090d90522 0x16c3c181432156) (w 0x9240dc81b700aa 0x189c3178baf0c16 0x4fc25084190826 0x131c07384c5074a)) (q (w 0x11b42b28d0d0a1a 0xb320dcc6af017a 0x2ee476a821f0c32 0xe9435181b90d3a) (w 0x240428684c5098e 0x11b42b2884d1a1a 0x1a1c33480bd0d5e 0x2a437e883707de))) (q (q (w 0x2a437e8d050ab6 0x1d740a141b98ab6 0x33c40f142cd8f1e 0x19ec2f685f90c4e) (w 0x20f2286c6a51016 0x343c1f041b98372 0x186646683a30916 0x26823c1c4790811)) (q (w 0x122c263881d01ce 0x18cc55e479f94e6 0x17641cd8847136e 0x1ec23c83f907e2) (w 0x19a43cf881d0642 0x1aa46a4479f8716 0x180c7978a731b22 0x94c2b2862d09ee)))) (q (q (q (w 0x20fc1c5879f08e6 0xfbc41b813f0cd2 0x156c05486fd109a 0x1bf4426852b0372) (w 0x16520dcc55b0152 0x6e441e43ef8cae 0x2a42e184828373 0x6e60dc84838ab6)) (q (w 0x13141cd8c9f07e1 0x11747978a730916 0xe2c2b3856909ee 0x26e441f46a99b2e) (w 0x10647c488368f3f 0x1abc236856b0942 0x14a4292883f017a 0x3a3cfc1b90f3e))) (q (q (w 0x365c797881d19a2 0x9c1f784b68f4b 0x1ec00780a7004a 0x207423c8093011e) (w 0x8543d286c30642 0x14ac42686a51c8a 0xe2c6cb86a90a46 0x156c05486690f3e)) (q (w 0x16438c40278372 0x13141f18017092a 0x142c1ce8f0b0fae 0xf5c19243ef8942) (w 0x1ea44c081d703e2 0x1844402880d0fea 0x124c10f84c7119a 0x23ac1f7835307fe))))) (q (q (q (q (w 0x15947c484f70832 0x2f4357846d1e0a 0x1e9441f41d784a2 0x1b5c35281d70282) (w 0x2a434383490e26 0x6e401388370ab6 0x19341f643258cd2 0x29c4cc81fd04ca)) (q (w 0x11e403d80250156 0xc8440e883f011e 0x1b5c35281d7064a 0x1a1c33488370e26) (w 0x4fc1a4855b0152 0x75e0dc80270282 0x16fc37b817f14b5 0xe8c42385810cf6))) (q (q (w 0xf7441d839b0986 0x144c300841514d2 0x148c41b8daf1f12 0x1abc29285290a56) (w 0x158438986a5017a 0x6e41a4802703ae 0x9962ad80a90d0e 0x32940c48eab1df5)) (q (w 0x20ec0088847203e 0x29a4049800f076e 0x1e94300832116c6 0x20741288daf1b2e) (w 0x9943528837107e 0x156c05486870e26 0x6e40a0813f0692 0x9c0eb85610a46)))) (q (q (q (w 0x86c4e240278906 0x27e418a82e90dca 0x3582054cc2913ca 0x51c39e41b981f2) (w 0x20ec0dc881c828f 0x7b417a884c8373 0x1e1c0a38a2d1296 0x9c56e80bd0d5e)) (q (w 0x75e41e826b118e 0x250c3ee8d391071 0x75e01380bd03ae 0x1a942f687130da1) (w 0xb841a888eb0c5e 0x51c2b28a2d09ee 0x2f413588c708da 0x2b742ad86870cd2))) (q (q (w 0x51e4dc81d70692 0x211c03c85db1035 0xe8c132c81d1072 0x159427b8e9105eb) (w 0x5040a3894308da 0x19a405e89b903ae 0x24d44234147804e 0x20f419a884d1202)) (q (w 0xb4444241d79076 0x26e409f81d685a3 0x2e7a0ebc027028e 0x6e414380df01b2) (w 0x504192c83b103a 0x51c4dc81d7076f 0x179c1fc4147804e 0x20fc0ebc38b00fa))))))))) (q (q (q (q (q (q (q (q (w 0x9c2b483d788ba 0x3cbc47d833287df 0xffe41f8d9700fa 0xf5e27b83d70ac9) (w 0x75c23f8a6f0f05 0x120e41f881d0716 0xf5c1ff883d0282 0x51e0a3802707de)) (q (w 0x21ca1ebc0e92031 0xe0a1f7c9890f0e 0xffe1f183dd002e 0x130c1d18ead0561) (w 0x1ec44028ec707fe 0x14a42958f270f22 0x2ca2285c46d0a4a 0x223c0bf85810bb6))) (q (q (w 0xe6c26183a30562 0x142c209878707ba 0x2f4357846d0ad6 0x1e02289c52b109a) (w 0x18444778805061e 0x90412684c30746 0x104c313862f07ba 0x14a4295850b0832)) (q (w 0x1abc236856b04d6 0x51c1358513017a 0x23f40294513804e 0xfb41cb800f0792) (w 0x31432789d11016 0x288c352829d09c2 0x219c44a817301c2 0xbd41ee40538cd2)))) (q (q (q (w 0x2f435784a10826 0x14c3348e450ad6 0x14ac1e9851307de 0x14a429284bd0a46) (w 0x21343528027028e 0xbd60a3852b08da 0xf261ff87b11e4d 0xc92250c3dd0826)) (q (w 0x1a9433487e51c8a 0x15aa192c02705ea 0xe8c16844a18942 0x11b425042d18736) (w 0xc9429582d1017a 0xb460a3802705ea 0x410217ac787111d 0x407c39e8325892a))) (q (q (w 0xc9438d44a18746 0x264192c05f0e5e 0x5c28584150c5e 0xe8c80f83dd07c6) (w 0x9c0d880bd0d5e 0x9ac0a382d10ac2 0xe6c26189da8a17 0xddc286858c8a27)) (q (w 0x176c33d851307ba 0x142c17a850d8b02 0x158429180270cd2 0xbd6135814705a2) (w 0x128402f87e30ea5 0x407c1ee83e3002e 0x211a02fc26b0746 0xbd40a0805f0a1a))))) (q (q (q (q (w 0x6c433480bd04d6 0xb442b08523004e 0x5c192405f828e 0xe8c80f83dd07c6) (w 0x14c0a08265002f 0x6c425e805f07de 0xf4c2958523004e 0x21340a382d10ac2)) (q (w 0x1ba2029c1470a56 0x1e6c33a8c0701f2 0x51c29180270d5e 0x1a9402982d1027e) (w 0x14c1688027076e 0x14e0a3852b109a 0x120a02fc7e5004d 0x14c01386691c8a))) (q (q (w 0xdc2029c05f0d4a 0x213202fc7c51626 0x14e0a3852b00a6 0x206a0a3c01902c9) (w 0x307414642658bce 0xbd62f389b085a3 0x365c1c5877b07e9 0x20fa192c90900fa)) (q (w 0x29241c243718b9e 0x29bc1fa84490812 0xe2c334807d03ae 0x9c1dbc0d3070b) (w 0xdc21f7c0530b82 0x170401383ef064a 0x17041db402780a6 0x23142e488a280a7)))) (q (q (q (w 0xede2e1888e864b 0xcbc5598c970b55 0x120e013884487df 0x23341bb848b1bb9) (w 0x15d422e852307ba 0xe8c28b81590af6 0x8d63cc82348943 0x189c20485ed0349)) (q (w 0x1b342bd845d1b42 0x1284451860302b2 0x8d428b85870cd2 0x216c27a8408834b) (w 0x24f421a85f709eb 0x10d628b86691bbe 0x2254285cb0b1201 0x6944438517086a))) (q (q (w 0x145c0ac8194834b 0x120c0d2888f032b 0x2b7c60d8874834b 0x223c44386030746) (w 0x6943848e6b10a6 0x6962418587004e 0x145c21a850b10c5 0xb844cf450b8692)) (q (w 0x944352893d16f2 0x144e0f28e4c8a1b 0x96c5a98daf1daa 0x143442686031a1a) (w 0x145c33486af04a2 0x14c4289450b8a16 0x96c5a98daf1daa 0x14344518603024a)))))) (q (q (q (q (q (w 0x1abc285885504a2 0x120c28b85870cd2 0x5347394125834a 0x241c65584991402) (w 0x120c092851701c2 0x18b42088790824b 0x644126877716a6 0xc4418b83151dfe)) (q (w 0x3b54318803b11ca 0x180c7478ab30b56 0x96e1d188631a1a 0x11740ab8de91199) (w 0x3a3c6d788350c6e 0x195c6ee450b9b4e 0xf742f683770b1a 0x175a286c6691f12))) (q (q (w 0x18dc2498495182e 0x148c46688df0c32 0x11c441a81570ae6 0x1814286845d08d2) (w 0xe8c28b86690a16 0x143606f8d488a17 0x2f043b381f5010d 0x3b546d784110802)) (q (w 0x34343018b531b4e 0x1abc12d850b04a2 0x21e37d8587004e 0x11d41ad809b0381) (w 0x2f043e981f503e2 0x36bc208873f0f22 0x180c1288ed516a6 0x1bec04388551146)))) (q (q (q (w 0x161c01386af024a 0x69424186870bd6 0x18e48104087908e 0x49611a84348137) (w 0x17dc3da817d0da5 0x38441f883b90812 0x3cbc6c8800f00d2 0x194c1c58a6f0cd2)) (q (w 0x145c6ec849b0cae 0x2cea043c0870906 0xf5c64441a5979e 0xc3c0c587850e4a) (w 0x18c426185a4846b 0x47406c877284b7 0x10d607c87d515f6 0x39ac04b4475829a))) (q (q (w 0x1d5c1b94097804e 0x49444a815904ea 0x39ac33480970a2e 0x242c45f4097804e) (w 0x1d5444a4275911a 0x39ac04b8275024a 0x11a452a4097804e 0x130e2f3838484eb)) (q (w 0x19a449e86fb09e9 0x377c2fc85f70a2e 0x120c426834909eb 0x16aa04bc087012e) (w 0x180c285cab30556 0xe8c30183ee8a27 0x1b621f7c0271136 0x21f428985d78c06))))) (q (q (q (q (w 0x130c44d83a307de 0x25c0438027111a 0x18463aa888687df 0x130c30883a30a25) (w 0x144e1f78097010e 0x3852250c7090941 0x21d430185ab02fe 0x130c30883a30942)) (q (w 0x25c1868513010e 0x3a3c30844a187de 0x184630186e10c62 0xfbc25080870986) (w 0xc5443e43ef812e 0x18c40bf88e5050e 0x369c74785ab105a 0x130c44d83a30c06))) (q (q (w 0xfbc04b8087004e 0x239412d8cd6850f 0x96e18a8da50c06 0x3bfc22e824d0c59) (w 0x16ac291803b0ae6 0xc4430189011566 0x12860d883a3062e 0x46457d80d9001d)) (q (w 0x21dc07c84e50c33 0x2cea250c30d0942 0xddc6ee848b1e6e 0x11741f183dd00aa) (w 0xe8c7c085230ae6 0x10d443b44e58a2e 0x96c0a684a109ca 0xfbc04b84c30a2e)))) (q (q (q (w 0x2d4a04bc087050e 0x1ddc12687910be6 0x16ac01d81911dfe 0x3b541d18d0d1566) (w 0x64618b83110c06 0x1bdc007822916d1 0x102425c854f072e 0x19a41a283ed0642)) (q (w 0x180c18a86d884b7 0x196c12d88bf050f 0xa74062864f0caa 0x2cac3da888d07e6) (w 0x5cc4c480e11136 0x19a44358a230986 0x9c0438053012e 0x4944aa862a818b))) (q (q (w 0x96e01380bd1cd6 0x184404380530a25 0x25c062825b0986 0x221a1f7c08700a6) (w 0x219a1f9c8690fd6 0x361c0a683d5063e 0xfcc48083ef0a46 0x14c04b81b104b6)) (q (w 0x21c26180c50a2e 0x35540b98e3a84b7 0xc7e334895510e6 0x25440b98e3b120d) (w 0x6442eb43d590d2 0x13d418f83d5050e 0x2f4261825b0692 0x14c04b81b10cd2))))))) (q (q (q (q (q (q (w 0x14e04380c50a2e 0x25e6ec865705e9 0x93417487d916a5 0x90454088e8818b) (w 0x38441fc419183aa 0x223c384819483ab 0x65602980271172 0x64212dc47510fd)) (q (w 0x2a44e2852f0c16 0xec07482e305d2 0x96c4fc8da503ee 0x6c405e86af1a1a) (w 0x9c45c84f5118a 0x130c44e81950692 0x378a054c053010e 0x21b40b989070cb6))) (q (q (w 0x22e428b80870152 0x752054c02700a6 0x126c0ba800f00d6 0xe2c6ec809714de) (w 0x145c05485c101a6 0x9c04380531172 0x21e058873c80a7 0x19a45b68cf5052d)) (q (w 0x162c14f40978606 0x3a9409240a98da6 0x49602980270352 0x273c0ec858b0da5) (w 0xe5c0078409034e 0x196c24d84990722 0x25c655864d0ca6 0x19a435780e1120e)))) (q (q (q (w 0x49414185170b02 0x165204bc0530906 0x13d40d44125872e 0x273a013c053004e) (w 0x2804054800f034e 0x196c24d8499072e 0x241c655864d0ca6 0x145c2c0866901c2)) (q (w 0x4960bd81248153 0x25c1a480a9004d 0x1e32013c48300a6 0x150426740538e46) (w 0x2a67cd82b8812f 0x36da0c8c0752045 0x65615c8d29061a 0x12c20d3c645099d))) (q (q (w 0x26d425441a99402 0x766128885083ab 0x1cf20fbc1811fad 0x15ca12dc71f1a66) (w 0x12c2143c53d0a1e 0xbe217ac4b30a1a 0xdf425542f98a8e 0xf561158b06863f)) (q (w 0x3a1f7c6fb1795 0xfce6c483e91936 0x10d62028407090d 0xc2223ac5111bb2) (w 0x192c3678edf07e6 0x4a46e484d10c7e 0x1a9c6cd812d024e 0x14442b8857502a6))))) (q (q (q (q (w 0x22ac24c847487e7 0x22d41f984868907 0x10142038483017a 0x14442ba81510ae2) (w 0x20ac693887a87e7 0x19dc33c894d1116 0xd5a241c435188a 0x222441488af062a)) (q (w 0x193433c847510f2 0x10d46b18c83188a 0x1b3c17084830122 0x1a9c20383f30cbe) (w 0x5440a98571027e 0x21021abc5110aea 0x3a1f9c0bd004e 0x3724673843582f6))) (q (q (w 0x362426883e707d2 0x222c54c882a87cf 0xd5c1f983e708eb 0xb842b88151027e) (w 0x4a4184812d024e 0x1b2c104857502a6 0x121c35385110d9e 0x15d40a88405080e)) (q (w 0x11d2094c5110ae2 0x1b3c17081291b36 0x54c1ab83f30d4e 0x14442ba8151027e) (w 0x35cc1e641298cce 0x2224013888a825b 0xb0e02882c282a7 0x24645a80910e9d)))) (q (q (q (w 0xdba184c53b0d7d 0x3094181817713e6 0xf9e80786e086af 0x10161cd86011649) (w 0xc9a23acc81001d 0xc9e0ac8709029e 0x32a442c85d11169 0x128673984088907)) (q (w 0x15ec243814f165d 0xc9c0ac87091ce6 0x199c351414f82b6 0x120c415889908e2) (w 0xc9c65480bd10b2 0x56438487b902b6 0x56438483568907 0x295c5a388a886af))) (q (q (w 0x225c42b8b671052 0x2292261c0bd115e 0x56c1ab84c30906 0x53c28b87090f72) (w 0x156c0ac8335064e 0x46457d8cae866b 0x56c1ab83350202 0xc9c0a785170f72)) (q (w 0x16fa0a7c70902b2 0x56e34084cf0cae 0x1022193c67d1d11 0x15e47c783358892) (w 0x146428881590e12 0xd5c29f840886af 0x256a1abc5110a32 0x150c2ba44838cbe)))))) (q (q (q (q (q (w 0xd5e384815906ae 0x25a0d3c63f034d 0x182437240978cfa 0x17147ab44c38a5a) (w 0x184c1e08dfe89cb 0x3464609878489eb 0x19f42a090468a1b 0x1b4c35287128a27)) (q (w 0xcbc494458b8da2 0x77c0f082668be7 0x99e177874c83bf 0x1846323865b1ac9) (w 0x131a315c77d15dd 0x1e1426f87c718f2 0x4384304821f16aa 0x1a5c57888d3157a))) (q (q (w 0x12fc15744df8be2 0x1f1c3c48271044e 0x1f243e28b991b1e 0x137c29884dd1c06) (w 0x137e2f884190d2e 0x133a354c4fb0801 0x21e235fc64f0cb6 0x222a361c87b017a)) (q (w 0x54e0a986cb800e 0x17d2366c4710d45 0xa6a2fac78b1002 0x1b6614182e11286) (w 0x2d52374c52b1201 0x2572397c69b0d32 0x114007473f8cc2 0x23323a6cafb0572)))) (q (q (q (w 0x229a3a7c4930a5e 0x7223aac0bd004e 0x15445e647578f3a 0x1dee1c385fe8ecf) (w 0x1a823bec67719c9 0x106478a46a18826 0x14ce34985328f0f 0x3b5a193c541064d)) (q (w 0x17dc2ca4693862a 0x33c06890288f1b 0x1164728479b84d6 0x1e7609d867d08aa) (w 0x12a23cfc0cf2071 0x1ea606787a58922 0x134411884550269 0x1ee622483cc8463))) (q (q (w 0x180c6c78c951565 0x1f3651d84a88f7f 0x95a3e9c10b1bad 0xc64621405380a6) (w 0xde42f788d684af 0x1f8e21585948fbb 0x15d23f2c41f0ae9 0x285c6ce47eb8a1e)) (q (w 0x25fa3fac697062a 0x17bc35c47fd81f6 0x1f7628287dc9003 0xd82401c0cd1519) (w 0x2dd41b743618b8e 0x35aa1b9c6f306e6 0x33457f48058bc6 0x13dc07184b8902f))))) (q (q (q (q (w 0x85c76d40e38ce2 0x206e2d58d8f1ff6 0x11b440fc5250ac9 0x48e33881229043) (w 0x20b62a3814d0125 0x1322427c5391ae5 0x1bec09448518c66 0x40f43048af08253)) (q (w 0x4004866878890ab 0x217606f84b690b7 0x9dc5b0804d1629 0x21a60708cea90cf) (w 0x21ae0368065001d 0x21b614b85890859 0x232a439c1411515 0x23a605e88d78a02))) (q (q (w 0x2bd2475c5890d1d 0xe743e248f38c9a 0x119c281856a91f7 0x6242e385dc920b) (w 0xff601783fc8bbb 0x24264cc838b1a91 0x3de2494c2eb1359 0x92c0c5493584a2)) (q (w 0x13a42288a008497 0x1a0424b838909aa 0x16d422b84ce926f 0x115c268493b8d02) (w 0x7ac1ad445788a6 0x160440c493d83ea 0x253617381f69033 0xdba4a7cd17055d)))) (q (q (q (w 0x10341c149558e1a 0x1e4e2308792881b 0x28024bfc5391b91 0xe3442e454d8a9a) (w 0xfe423e89cc871b 0x3c5a42ec38f186a 0x1614425499f8a86 0x26d64098dba9363)) (q (w 0x26de2808bdb0ad5 0x12224e2c0f509a9 0x250c25a49cd8896 0x35c24e8c4a309ee) (w 0x1d7c0a249db8722 0x2b143774a178f02 0x286620f83f88ddf 0xd621c4cbff0711))) (q (q (w 0x15da524c6e50abe 0x5fc3df4a559c66 0xe6c3fe47bf8b56 0xf1c1ae4a5b95be) (w 0x297613881f686bb 0xdca533cd9f0af1 0x148c5b283370296 0x15362a9854c86e7)) (q (w 0x9262e982490c5d 0x30c26984ef0cb9 0x31c32e40c3817e 0x12d425b84eb126e) (w 0x1a0433684970186 0xf32005c00b0b02 0x1362061cc8b1b56 0x32ea063c10b0d0a)))))))) (q (q (q (q (q (q (q (w 0x107c28f44eb8d0a 0x102423b851e89df 0x22409a4477883e 0x112447386d48aa7) (w 0x1ec41ff48e7889a 0x29be60b8c88926f 0x29e2539c0fb0665 0x266a53cc6fd0cfa)) (q (w 0x136253fc0cd01f6 0x16ea15ac65b056a 0xeec2c085d9045e 0x8be30d861f0d02) (w 0x293a1f7c54107dd 0xe41d9461b86f2 0x159230fc3dd07ca 0x212527c52d08be))) (q (q (w 0x23f408e4207840e 0x2a0e1e38d469503 0x1a1413f8105057d 0x2a2e06f8b7e950f) (w 0x3a546c68109a5 0x2fe6ba8d5f017e 0xc7254cc5150811 0x87c86c895905da)) (q (w 0x1e9c34b86e315e2 0x9d41f1431d8f8a 0x1e9e3558b7284eb 0x1bc470982331381) (w 0x2fc4b342338d4a 0x359a4b3c49715fa 0x180c1f34ab3862a 0xe62562c31507cf)))) (q (q (q (w 0x892014c0290852 0x32ca112c2d503f6 0xb566ad84d507d6 0xfae249849512bd) (w 0x10a650a863504cd 0x30f2218cdf10861 0x134432d839b200e 0x2762564c10b09a6)) (q (w 0x276626584c50c6e 0x2b461e5845118e1 0xefe34183bf0ec5 0x10d621a8a61001d) (w 0xf1e34183c70ec5 0x5ec20483950f19 0x146c36947638cde 0x9dc07e8b368a37))) (q (q (w 0x1e34582800e8f1b 0x1a0c07989e88f1b 0x1e3256ac78d0cde 0x16523c6cad501ae) (w 0x5dc55140298052 0x9445c24aa38cde 0x2bbe409883c95ab 0x161c42f85d3113d)) (q (w 0x22ac05e88b48b0f 0x1a5c3f38c8e95fb 0x9f44bb47e785d6 0xa1e0a6828695ff) (w 0x1b04109841112b1 0x3464609835b06aa 0x876163821c960f 0xac2585c66d1a39))))) (q (q (q (q (w 0x13522bfc2af0afe 0x25fc2404b25879a 0x27dc1bd875a9653 0x2b5c3c486a10e4a) (w 0x7ac35d437b8c1e 0x89a3adc2ed06a6 0xdec25f82710b3e 0x234c5b881a50a5e)) (q (w 0xdea0d2d01f0746 0x1b7456e88cd0926 0xe8c80f81a50632 0x27dc2088e46834b) (w 0x87c57842718d42 0x197c048437b91a6 0x12fe2e18dee8123 0x120a2cfc66312b9))) (q (q (w 0x19dc54d44838e0e 0x4a629d8128966f 0x1cda37ac6670de9 0x52c567473782a2) (w 0xf1638283c4959f 0xc22092c66f0249 0x42c2f943098d56 0x213e24e884e8be7)) (q (w 0x239a4e2c49f1389 0x19a428d48e78aa2 0x2cf60a589de8a37 0x24ea3cec5570f39) (w 0x17142eb493b8782 0x142607c85088baf 0xbd2270c66b09c1 0x356c7ca42f58cda)))) (q (q (q (w 0xbce2e382f29683 0x217218fc0d1063d 0x174c403485d80ee 0x1b360d886cc900f) (w 0x230a351c5d30d45 0x21fa5a3c8a10b92 0xfd25a5c8770b92 0x1704007804f1fd2)) (q (w 0x47c42e80cd000e 0x2f403e811d1e96 0x2aea42ec0070b82 0x105438b4abb80fa) (w 0x12944b78b3496b3 0x26924b7c2eb06ee 0x2bc242ec14d10ba 0x88c2db459b8b36))) (q (q (w 0x194633d8651141a 0xdc24d2c5cf1141 0x25c242ec00710ba 0x3d0c31e41218242) (w 0x2d761b8800692e3 0xbbc7d081f11359 0x2d5428389f696c7 0x1af2283c78f0fae)) (q (w 0x3fb23ebc69909ba 0x21744454b6588ce 0x6ea5b6c8911112 0x37473f4b75981e) (w 0xb2416382ae96f3 0x16042ec89268593 0x37414b49278d02 0x19f42a08d7296ff)))))) (q (q (q (q (q (w 0x150c3f28af29707 0x474023899e8fcb 0x3ec3fe814d15f6 0x2f401388a8933f) (w 0x14ce68d8532970b 0x3614267847d0799 0x194c32484030ae2 0x2e7e21d905688fb)) (q (w 0x2bc2400c4131001 0x215a21cc439086e 0x16aa42bc861004e 0x1faa2d5c217043e) (w 0x239c2bc453d8a7a 0x15d420f85788fd7 0x4b609681a690c3 0x367a5d2c81306a9))) (q (q (w 0xcd45794bc9861a 0x62456247e58fca 0x23725e5c5c7158b 0x2f362e588dd8312) (w 0x2f3e24c850f1bb1 0x404a556c27f1559 0x321c11a4bdf8a56 0x1aac2a786f0846b)) (q (w 0x2f8e85b8bc08a9f 0x1c423c6c78d1071 0x196c5724bf38ce6 0x143c4834ae59516) (w 0x8471d4c078932 0x2a2e33880e11516 0xe8c2958ced1f01 0x305e3208c72981f)))) (q (q (q (w 0x2e4260dc6451c75 0x12b4254848f0922 0x4742a18ece983b 0x309e07f8dce984b) (w 0x3a616c0fb0231 0x30d66518c271d6e 0x30ee07a849f169d 0x100470187511d95)) (q (w 0x1d4631d848f0922 0x18b261ec52b06f5 0x268211ec565047a 0x6142d349a182aa) (w 0x298c1574c458c0e 0xe4e1c984b294c7 0x1af2096c6450259 0x87634b89f7043a))) (q (q (w 0x312e1e0853f1c3d 0x1bda523c667148d 0x27f6329848b13fa 0x27aa184c7030611) (w 0x1e3a4f5c1e3141a 0x31467c6862708c2 0x315626c85b30ded 0x15aa638c6a50e29)) (q (w 0x104435c4b07960e 0xf22639c5030aca 0x148c59143c98aba 0xac463a85a898f3) (w 0x31d631d848b0c6e 0xe02644c3130e45 0x9221c0cd1b0036 0x18cc30d4c8d8be2))))) (q (q (q (q (w 0x324e2938b549923 0x325623185290ac9 0xaca64bc17f124d 0x6242e58f8318b2) (w 0x101c3d34c59862a 0x18b40f580528f4f 0x3646a140538c4e 0x326622a8fb883d7)) (q (w 0x108c242844b0125 0x22403280ab014a 0xfd421083348127 0x2dd2492c5e7124a) (w 0x28e441c4b758302 0x327e21d85a49473 0x20e2650ce611071 0x1aac37843038606))) (q (q (w 0x19344f446ab8cf6 0xc4c80d4ca78c8a 0x1db43a280d516e2 0x1d1600c81650ee2) (w 0x18b2463c8c70c55 0x2af257cc3dd15f2 0x14541c947a18f42 0x2a0e07f8a828727)) (q (w 0x446338811115c9 0x378a52ec27314b9 0x363466c4ae584ee 0x212a657c119195b) (w 0x6ba659c0bd1cb6 0x31cc70141af8456 0x32ee34b8b6311a6 0x183c0c68d310441)))) (q (q (q (w 0x882669c31b0432 0x183c0c689ff93fe 0x2fe2674c31b0432 0x85c5354bf985ce) (w 0x29ae13588ef0562 0x33ae33e854b1b91 0x2aaa676ccdf001d 0x3a618c6711862)) (q (w 0x9bc7ae4cf184fe 0x14402283f084df 0x22dc42e88ae99eb 0x210c42e884099f3) (w 0x11402182b89a07 0x22cc42e88a89a0b 0x7ce10481f29a13 0x2102104c9ed1071))) (q (q (w 0x2edc4d149ed8a02 0x2e144594bb791a6 0x1d563aa88b09a1f 0x234a68bc5031f4d) (w 0x2c4c5154a5394a6 0x25bc51e4a2b8476 0x1216226848492df 0x16821cac3950811)) (q (w 0x108c24245a198c2 0xbb6176878a8847 0x150c0858b290ae5 0x28f605e8842890b) (w 0xcb45864d199082 0x3cc036800e9a3b 0x347e08c811f19be 0x348e03d814913bd))))))) (q (q (q (q (q (w 0x2a425edcbdb12b1 0x198c6884a918a4a 0x16e420e83f69a23 0x25bc4d9441d87ea) (w 0x1e6a2dcc50105d6 0x27e4147896f8076 0x349e13583151b4a 0x9ac157896f0559)) (q (w 0xc54189897292df 0xabc52e82b29a53 0x34be332868c94bb 0xf7a69cc26b204d) (w 0xbac69c43b38766 0x336e66d800e87bf 0x2532618cc311071 0x104099494d85de))) (q (q (w 0x29cc75b8cb1001e 0x32c60a580fb15f6 0x2ad25fbc0fb17ed 0x2d3255acab71caa) (w 0x32fc39a4ab7963e 0x8ca39ac14919a2 0x38446404b4d8df2 0x10c026841c9903)) (q (w 0x107612981c08087 0x2ac05381fd0109 0x222405e888a810b 0x7f62928fc0814f) (w 0xabc52e85f12091 0x351e3048b549a77 0x1aea6a4c52d1839 0x4b23ecc2ef0fb2)))) (q (q (q (w 0x1bb632081a70dda 0x18a4317840f087d 0x20e436d8902881f 0x352e4d5884a8db7) (w 0x40e24f810309a5 0x1a2632f87050d11 0x2422644c30f1911 0x7bc54d8c110012)) (q (w 0x178c580842d0c9a 0x2b1a216cd970716 0x7fc78d49098cee 0x19cc29d87a6958f) (w 0x3004316453b9602 0xdce38083728f4f 0x20e2608c2391e09 0x15344b3486f90de))) (q (q (w 0x1b5422989c092cf 0x2aaa36ac67d0aa2 0x3ec6a149c1872e 0x38e07188389557) (w 0x1c82606cc0d202d 0xed45fb45578aae 0x30d661a88389a9f 0x380c18e4d518296)) (q (w 0x14b42b2431d91a6 0x374430c4d538872 0xc6c283461981f2 0x2e2412b8ffb0a62) (w 0x357e34b8ed515e2 0x215a1dac3b51b79 0xe2c17a4857800e 0x3586724883885eb))))) (q (q (q (w 0x20e26b1c2eb1365 0x52467e4b939726 0x101c2a580c299fb 0x9ee13d88388187) (w 0x193425988eb1835 0xb42475c663096a 0xd541ad82131376 0x1eae3d5883885a3)) (q (w 0x1e9a1c9c0df0725 0x79c4fa47a78c16 0xba449e835b191e 0x26ee2368c8c927b) (w 0xf92283c9590a0e 0x1322400c80108d2 0x16ac1f589710172 0x3fec1ec83db0e3e))) (w 0x182c5cc87a7100e 0x16468686970baa 0x3db80b6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,10847144930335655264275),(3,66527433515093),(5,1040451924875976851),(11,257522661221307970811783872528),(18,66800826099900788803485832),(19,139102516093015),(20,73753182877625248006832269),(33,70126220915305778919956615),(41,272378243665860954894954201104),(47,222852783929048798170506969120),(48,3837138962656239214599),(56,923348437818286213),(64,468400752277250055),(66,62871669612198455084646532),(67,378315014492176388),(69,53199193144125696490176644),(72,139104664338552),(73,8265042161715115073671),(74,549707644132965457773498335366),(75,1148541614467727558),(77,468430990323638319),(80,224854490431537),(83,1139528367697559616),(84,69520835587228885514117270),(89,76775866388575340004229286),(91,57430728615622984956411912),(94,16979255381),(95,9187478466036428349572),(97,9408947489558740263112),(98,38387859348736813312655405),(99,999917328870719671),(100,14161494171),(101,959366236768223379),(105,126457259958377),(109,117110136447123),(113,7859258839083149664308),(118,468430991464464431),(129,135254830145683),(132,9076838537839242788999),(136,959366236566790277),(144,85233956170207278378991634),(145,990909030104334517),(146,1062973771169046661),(148,140204712927451),(149,999917325514866823),(150,74357977846845786440712392),(156,67103426624814251081130126),(158,591804860204249767501827850386),(163,1315075283132653589),(167,139103321989303),(169,9335016377178527694912),(173,8781690632659889864870),(179,103366375415977),(180,1130507972356915350),(190,851279296895164548),(193,391858251249393671),(197,1819489987813892140),(200,117111478468741),(202,7932924201696448471150),(210,2576175538225112369901912153579564),(211,134705074331846),(212,9003002019749346033870),(213,609136625549358428175966994566),(215,1035932929870848134),(220,92918665101328),(234,414377898989232148),(235,117111948648617),(236,819747495520682033),(237,9445881489759290073248),(239,102816216842384),(245,117110941597843),(247,13490077833),(249,1099005867595374765),(251,17531453724441157293981700),(254,563003285842878544),(256,574473998380395573308752715798),(259,112162870763652),(260,118210453495860),(264,35737819275296),(266,1318928),(268,30239925592079),(270,38388006873149258003284014),(274,12819341489),(275,563003834994483255),(279,1144045711421718729),(280,67103315809224227145515142),(281,77380661434359821083853020),(282,2089303610390326816050881071562756),(283,140750441848977),(285,571992889958408224),(286,5172633493306766785719396249239600),(289,14610109568643242491937),(291,14295425173),(292,486432745120440361),(293,14905261980171404451857),(299,69826370822199),(301,37782363308647188701167620),(304,106115355779217),(306,1139521218791415944),(307,562979093835259945),(311,549493036447866899),(312,4686036001855420047430),(314,97926828689894800309157892),(317,12013690932),(320,314473646016437503046470606892),(322,314463066144443769439700271108),(323,123709756711120),(331,103366241058964),(336,65894131933376791251583111),(339,6752183940747769995358),(340,1148557006153785504),(346,74357129229051205103542439),(347,105014636109975),(348,104465886920854),(352,1107989974220185750),(353,74356280566225577106915463),(356,33539064520726),(357,4686035998007800537120),(358,3320765255824391282704),(360,222852783929048800919285923860),(361,468414498118705159),(362,74357535124984168784773257),(363,554657587949583221822182842406),(365,119859586490514),(366,9076897086833086128283),(367,68727664451629),(374,15089999637986056552494),(376,1315111018065862660),(377,572013781216206870),(378,8560280159230732173480),(379,4575067281746565644332),(380,1013430876330262673),(383,4649079440771954163756),(385,139101174472756),(388,1148541614736023735),(398,314474552378742799696000426028),(399,382851053202612229),(400,139103053717710),(401,106115690905654),(402,9371981927318366920809),(403,1148557009174143191),(404,12953575596),(405,140200686117036),(409,12953239688),(410,119860794851527),(413,140200551833772),(414,17114325164),(419,13490364576),(421,1315084628981489668),(427,139103322169537),(430,1040449725718257799),(432,572013783833567273),(433,12953510054),(440,13422764137),(441,140204444229727),(445,69827377741871),(447,1008875041846894612),(448,97926496680033268401766469),(450,1139538263369392297),(452,127008492937348),(454,1098995421161267333),(457,123709353992325),(458,119860593467525),(470,139103322218702),(471,12027664488512367419431),(472,9408979022453518598337),(473,54168150451399864465723891528436350982),(474,968387732828618887),(475,1035933475532513344),(479,8560329705973458854023),(481,122060220784775),(482,1139547610023633044),(483,8560329705974398378119),(484,2109610787862814789968349610188870),(490,1153027619224346784),(491,1787976884513071108),(493,21104030033894689489216549657631858697),(495,4611978786491718869033),(499,572014334193418278),(502,1148555360443424943),(503,9408979014756534509774),(505,16979533911),(510,120960574595205),(511,97926828689898649003040838),(512,224306412503116),(514,5030646718633210493919930423828551),(518,1459212464192790532),(519,267426484357400283168182239276),(525,73751559406503730701779092),(526,468396903650959368),(529,1076483470271250573),(532,562985691106353193),(534,9187442436139092607124),(535,16913375373),(536,4949492319301976595413297863753896),(538,8560307180827153940614),(540,69827377635407),(543,4095641104608263618604),(545,11342708884),(546,136346421878869),(547,38387453479846891496267846),(551,9445746389467654258838),(555,131406069620886),(567,3837359656632179826705),(570,8560226109437932355718),(571,1135028616763678921),(574,633901168695811224612172914893),(576,123709689569425),(577,139104932782273),(578,74357239932042991346385041),(592,9445746396616359248032),(601,120960574849172),(605,126457259827241),(607,126455112474729),(609,69825498570814),(616,122060220711062),(619,140202162593927),(623,4686036004605272973367),(624,77380661434346622715986068),(626,463918595744276548),(629,122060220809399),(631,1135030266232520913),(633,999917328266281095),(634,9408884439714182652111),(643,21104029957140593332765676389309726761),(644,1040437629412630673),(645,33249297426088228964261943),(646,14610384306913283522592),(649,1148557008301646014),(653,9335178530960543686844),(665,29017724939481407440912404),(666,9408979025203170083004),(667,4649007398023202455628),(669,1153061709051338971),(670,1153045214363558048),(678,122609976647877),(679,1153061708849963198),(681,8191075029339883053191),(683,9408771827179080302737),(684,1076464776828543126),(703,88859811125191751070040070),(706,139104932864213),(707,136352864993385),(709,626472622282292606750177099964),(712,129757942939812),(715,2576009637332894140240437096529924),(717,38388006931717495716503634),(718,436900845800923153),(719,140754200207543),(720,38386973868998526354497568),(721,391843407506776071),(725,468430990793498671),(726,1076488417469587590),(732,8559852253486671994933),(734,15100706948),(747,572013783363952702),(750,463906499438387236),(751,436899746289295377),(756,4538191810746502094868),(761,118210453495986),(762,4575283464424686731308),(776,117111747141780),(780,117111478739104),(781,436895898602676297),(782,77380661434359820144066734),(783,807168341448901064183173947460),(789,3468379745205874638852),(808,77078282337941882249027756),(826,9408965503957450809504),(836,1139547611433074913),(840,17181909224),(841,572017630178107414),(848,468425493705203782),(849,74962403583863701855608849),(852,15053106167432971141196),(853,9445881510652762874046),(856,864790642713690166),(858,1747420847360221188),(863,122060220711091),(865,1139528367697477686),(869,7896071221203576725568),(870,9150683996048519929873),(872,1153060608667254972),(874,9445881522746920943823),(876,1098977826826780733),(877,123708548120628),(884,572013784035156041),(886,633902378212016725990781411528),(887,5192928283521803565768476363849872),(889,1153061708313116862),(890,1139538264241840329),(907,2804229396311381688324),(908,213856219611140),(909,216055242866692),(910,123710025187532),(911,218254266122244),(912,8191286718314249896081),(913,213858904293420),(914,222652312633348),(915,3318039),(916,224851335888900),(917,1040432131183337622),(919,563017580701925422),(920,140754602934455),(921,123707877236801),(922,12147916945),(923,1013423728363749521),(924,9408978994412616229012),(925,6752080345311889571927),(926,378313914779222020),(927,17181909175),(928,3252501),(929,9445881505701604622486),(930,215426956676192526798804000789),(931,3350805),(933,3252503),(934,7010586994712436162697),(935,572013783632502857),(936,314462765019928638537383469100),(937,88253983147315782721110020),(938,1139533865389334624),(939,7121258456904314945672),(940,3318043),(941,563017027993190445),(945,9335070434673412186245),(946,3318049),(947,140202699579596),(949,3219749),(950,3252517),(951,55313890766044538136477759),(953,92918531563652),(954,468412297619251205),(956,3252519),(957,1135037411715752108),(958,16711868585),(959,3350823),(960,216057927548972),(961,981899631423725713),(962,217707194990636),(963,4021822604766240997454),(964,222105241501740),(965,224854020571180),(966,15503646772),(967,213861052039244),(968,216060075294796),(969,4575224926977527521353),(970,70126220505421030774784055),(971,906210193905181372408134221865),(972,9445872500154369171649),(973,25995041347460474903633926),(974,9408807865323961450646),(975,1787975784867209222),(976,572014334193680454),(977,9445872504003129614537),(978,50583239294995),(979,572024229865324591),(980,50583239565331),(981,1121499673590276148),(983,3219781),(984,3252549),(985,10738630788),(986,1139534964834541732),(988,1035942826683719814),(990,3252551),(991,453124442385403416657292615750),(992,3318087),(994,222657145061452),(995,26643054691),(996,217709342736460),(997,27381252195),(998,563000536660934676),(999,82469814706185),(1000,436889300727308295),(1001,968378385771675814),(1002,15100993684),(1003,68725852823612),(1004,563017027187785773),(1005,468418344933236773),(1006,68725181620297),(1007,15100813376),(1008,140204444147890),(1009,9003029042995840712868),(1010,9445746395516646252704),(1011,572025876515373109),(1012,1153060604975915181),(1013,77380661308245835431665824),(1014,1819524076835184693),(1015,57179973722149),(1016,633902377621486702610177392800),(1017,3187055),(1018,572025876515356727),(1020,1040435979809554582),(1021,1153045212618522796),(1022,15101255878),(1023,9408695262138332397718),(1024,4612235514761699729416),(1025,87970996723721),(1026,136904298799297),(1027,119688342020209862838272041),(1028,73753035303666608331997317),(1029,1148555359436914863),(1031,7859195771097120219196),(1032,9335065928324669931654),(1033,138542827675701),(1034,18135842856281024290144260),(1035,117111142457365),(1036,1044962120432017574),(1037,172884214057997228639926765092038360121388),(1039,436899747497435216),(1040,436899747497435209),(1046,15101190279),(1063,1108009218089869447),(1064,67625804152854),(1066,572025879132758064),(1067,6198664521647636799528),(1069,14905541220391402815532),(1070,123703179010133),(1072,1153045214564819104),(1074,77380587606836832525320352),(1075,1148524020133961863),(1076,117110606307506),(1077,9799082121),(1078,75264229413131196745293972),(1079,140754200207412),(1080,8560302672830822645896),(1081,436884902009708561),(1123,28412966872745219692077060),(1126,463922444504809545),(1127,463924093772251215),(1128,1035927977974374454),(1129,69827377741886),(1130,51682885672982),(1131,9372080965826292457557),(1132,69825297276990),(1133,1148557008100139191),(1134,3837386676579804192790),(1135,463922444504735766),(1136,113260906021007),(1137,1071984270166614182),(1138,69827176489022),(1139,1153061706769506511),(1140,9371513496330056687701),(1141,1121517267789979796),(1142,423386197419933718),(1143,34088551882774),(1144,1148557009912430812),(1145,9113790578828997075092),(1146,50583374045204),(1147,9482775006496293314710),(1148,17114521810),(1149,14942268071505056833607),(1150,1237124),(1151,1040437629076996246),(1152,572013783833829449),(1153,15100723336),(1154,563003284903239712),(1155,120960574963893),(1156,1121520016971980998),(1157,140204712665279),(1158,1157562001888608320),(1159,110510851891223),(1160,1148557007965921461),(1161,140202833838273),(1162,135802303979668),(1163,32989308690452),(1164,544996034964226096),(1165,82472499675200),(1166,118211661512887),(1167,140200014823574),(1168,140200014921878),(1169,495453137709432877),(1170,604183051523795579672701771912),(1171,127008023060646),(1172,562985691240636452),(1173,7084351447509968093238),(1174,127008023060627),(1175,124807321936022),(1176,135255031472338),(1177,572017632124526614),(1178,562985691710398505),(1179,119989724897865631441428550),(1180,122060220735623),(1181,8560329705974398599375),(1182,562985691106353184),(1183,10067443776),(1184,105007051849766),(1185,9999908916),(1186,486445939729702929),(1187,387322213545590788),(1188,106115355779241),(1189,30240126828564),(1190,309503447969474753250602401796),(1191,38083524775852071021019158),(1192,900801844728102964),(1193,136905574121655),(1194,628949711434202874278854492320),(1195,572023680042401840),(1196,3320765255823988736044),(1197,140754200461527),(1198,140754200461495),(1199,222852783818390858872406556678),(1200,968384434159108228),(1201,66527366406229),(1202,140754602696880),(1203,1121517267924459717),(1204,1148522370866495638),(1205,38388006895679902000422967),(1206,9408965512754617893036),(1207,3173222820734921252885),(1208,36876001039406278252265522),(1209,38085258954455229361668140),(1210,1044947826982305928),(1211,105015844151461),(1212,11342594185),(1213,954851638131720256),(1214,69822218338743175975985174),(1215,1108009218089869462),(1216,1639378441399410732),(1217,116010759012502),(1218,9335052421375286984858),(1219,7010483406423381401742),(1220,117110941851817),(1221,104465886920836),(1222,3136216737647807332357),(1223,140204444647617),(1224,140754602959056),(1225,100615448477828),(1226,12282159236),(1227,48362567474397202530770982),(1228,117112082866324),(1229,110510986133649),(1230,35738288988192),(1231,123709488218312),(1232,110513871831185),(1233,69827377725500),(1234,1135017065582633065),(1235,571992890495352870),(1236,16712122600),(1237,572025878327337013),(1238,32989040255012),(1239,609136323133165828765366542398),(1240,136904298897532),(1241,563000534983155732),(1242,1134989024076161077),(1243,563003285440143392),(1244,53332622778400),(1245,563003284634574889),(1246,38387195238940657437827113),(1247,34088551882790),(1248,1098996520873787525),(1249,88517196365904),(1250,135254360244371),(1251,2140029502323630850052),(1252,3320792278522472734724),(1253,9298258019017209512132),(1254,1008928926104912016),(1255,139100905971886),(1256,1098995421160382516),(1257,130299107868720),(1258,544996035299770441),(1259,9076622340864987152534),(1260,727940178971566247381821734952),(1261,123709353992340),(1262,572010484829167686),(1263,12282232968),(1264,1139538264241840292),(1265,1098984424098644141),(1266,3099323250600973582342),(1267,81919790981188),(1268,9076897063191639670932),(1269,631423173033954123608812273836),(1270,116556621946973),(1271,15436030057),(1272,1319008),(1273,106115691372716),(1275,69827377856604),(1276,571992890495377446),(1277,53332622934089),(1278,77078097870489597529219142),(1279,38387453335714109019439118),(1280,119861063303365),(1281,35738154770464),(1282,3837251556495415623687),(1283,53332488560672),(1284,562985691710398496),(1285,562985691106377760),(1286,140204578291884),(1287,328798509677723656),(1288,436889300727308296),(1289,30240126844950),(1290,68727664549933),(1291,3542036096222341898256),(1292,8560284658432313163912),(1293,414377898519330836),(1294,73753035303646265017598037),(1295,1764713253186938012756388855562244),(1296,9076653868811292082326),(1297,12148088979),(1298,1098981675453816996),(1299,19647295310230786880356356),(1300,1148555358832615535),(1301,14905541204447678767136),(1302,32989040254996),(1303,562985691240636436),(1304,117112150016197),(1305,563003285440110624),(1306,4058752127206357917734),(1307,563009333223923732),(1308,106115557081140),(1309,68725651431484),(1310,16980295765),(1311,9003056067342383816868),(1312,1148518522240204950),(1313,1098977826827509908),(1314,109960827248721),(1315,1139548159443697837),(1316,38387453493360987906490416),(1317,1148557008704381135),(1318,69825297104947),(1319,572010485164662857),(1320,9408965512754617868478),(1321,314474552378625695109095997484),(1322,633893310382759229058416877628),(1323,9372085527155850346583),(1324,1008921229322190983),(1325,68010009948727726712479785),(1326,2287643987311497232388),(1327,1098995421160382485),(1328,1044959372659425413),(1329,391851654649405462),(1330,73753035303672658330419349),(1331,77380661308245834894655648),(1332,1148555359906676919),(1333,255033179546553311831286497284),(1334,17114587340),(1335,3837386691972967055367),(1336,120960574455941),(1337,14429986952),(1338,1148553160883421371),(1339,941312802239815721),(1340,9408979025751449460929),(1341,136905708339413),(1342,9113736524087724253348),(1343,118210990055445),(1344,10738532484),(1345,127008023134343),(1346,999887088206897294),(1347,118209782268051),(1348,122060220833975),(1349,117110136184965),(1350,1040453574143393942),(1351,1121499673590669476),(1352,53332421566486),(1353,79171347292193),(1354,140750441906345),(1355,1153060607928901792),(1356,1013431426824708302),(1357,136905708339381),(1358,76171329511625752231428244),(1359,99517748904069),(1360,138551351550127),(1361,1139534963693494445),(1362,1013430876867526816),(1363,8302025743298712887456),(1364,544994933439070225),(1365,14429986964),(1366,136901949841555),(1367,17181909193),(1368,495453140528291910),(1369,4685909879623900274705),(1370,9445881489759289999505),(1371,74357498236005668173193351),(1372,14295408774),(1373,110513872085161),(1374,69827176489054),(1375,140754200477909),(1376,69825095983126),(1377,77077581330118790929023142),(1378,4685941425712683999273),(1379,1044942877569163397),(1380,609133602644351443406569668711),(1381,139104932864215),(1382,74775851171904),(1383,106114214690951),(1384,631424986976031819071848169606),(1385,1107994922022486151),(1386,105562780344361),(1387,38387490413869084560539692),(1388,3837386689776091471910),(1389,17181909238),(1390,51682885427219),(1391,4058752127206894788649),(1392,572013782222954537),(1393,11208491143),(1394,117110270763172),(1395,16712007863),(1396,463922444504735795),(1397,1013432524188377234),(1398,495449290224042025),(1399,138551350501429),(1400,69827377872990),(1401,1153045214095081632),(1402,9003060563795521085588),(1403,571987392802971689),(1404,4990044759106894365655393764933680),(1405,10738647173),(1406,1139547059529613432),(1407,860288146155643045),(1408,2040039),(1409,468414497984487432),(1410,12282404997),(1411,309514329667076999896604573728),(1412,761196307889143942),(1413,9224480049370997866674),(1414,1040435979809603759),(1415,459421591710056492),(1416,4990022472863264745527480802885670),(1417,1819489987679658030),(1418,1148524020133937318),(1419,103366240837765),(1420,1035937873579024425),(1421,623995532835135325159973953700),(1422,1035945576267300947),(1423,9076843046387410083975),(1424,117112082825397),(1425,69827377815646),(1426,609136020496080757307890385030),(1427,124807187701924),(1428,9076811512392784724113),(1429,124806717800596),(1430,118211795779765),(1431,9445872500153832145056),(1432,1148541614467629206),(1433,3837283095438514528273),(1434,563009333223759925),(1435,136904768676021),(1436,1143993478645424169),(1437,463918595878494230),(1438,12953510024),(1439,1108016912255041711),(1440,609136020496080754006671147156),(1441,1107986125795221654),(1442,572014334193565744),(1443,9298194951023394496617),(1444,563000534983155748),(1445,8486403093895547002934),(1446,77078356174465470442488028),(1447,1148541614467727510),(1448,468396903785209861),(1449,572023680378134576),(1450,4612176960270029504558),(1451,1013431976714641553),(1452,4021714505176212094980),(1453,1044962119425335471),(1454,109959283662933),(1455,31435023059277269992579092),(1456,1148524020133961878),(1457,572025875844210733),(1458,436895898267099168),(1459,954842291477291049),(1460,792729753027379335),(1461,1153027619291496608),(1462,9150598488138068787264),(1463,1121500773102297223),(1464,47832917008403),(1465,77380661420849021262217422),(1466,3837170492802037260324),(1467,139101174472878),(1468,99517145022597),(1469,14905541203348301398060),(1470,1148524020133937302),(1471,103366241058949),(1472,135803981529221),(1473,1148541614467727495),(1474,1139537157682937943),(1475,12282232980),(1476,69827377872958),(1477,17181909207),(1478,37782953658532082641051652),(1479,17114259637),(1480,27203967239142594794635270),(1481,1121500773102043188),(1482,136904768676053),(1483,4685936913317500477481),(1484,69827176153135),(1485,572013783833649207),(1486,572024227046481959),(1487,69827377619015),(1488,117112149426308),(1489,990909028157669508),(1490,1134942844386451488),(1491,532369531816794499237045960839),(1492,38387232159454252388393015),(1493,257522358731418487443280674820),(1494,3136320334185749331972),(1495,468427692459982856),(1496,9076766473646993752159),(1497,59380607868976),(1498,9445881522749001416894),(1499,58337164770965571198763100),(1500,69825498669118),(1501,224306882363473),(1502,9335151500565008507053),(1503,168797335660611563254209177688466352390150),(1504,4575283472122610548780),(1505,572013783364026447),(1506,53332421550148),(1507,572010485097603104),(1508,1153061706366836799),(1509,572013781887410217),(1510,4464575975085928947734),(1511,123709756711113),(1512,1008928926910283980),(1513,4575080794195117850661),(1514,140204712845505),(1515,3837386691973973729321),(1516,7674777890300112208007),(1517,309512213788597724866498904108),(1518,9003002016999761248404),(1519,4685941425714831745062),(1520,130299510718544),(1521,2515288688985080321183351654653972),(1522,572014334193713222),(1523,53332018831392),(1524,572016533284118608),(1525,2361457992901419450412),(1526,9445881522748867059900),(1527,4648867771589467684908),(1528,4648867771589669011500),(1529,9482761497898582278336),(1530,563009331411722260),(1531,14430101702),(1532,68725651234869),(1533,9408965508355497582782),(1534,118207634620548),(1535,14429642884),(1536,69827176046639),(1537,563000536124137532),(1538,9408979022453853921468),(1539,123709756711093),(1540,1139542110049312935),(1541,3837386676580274069545),(1542,3837283089940084023318),(1543,55313042188794999574552649),(1544,797197614164222025),(1545,68725651284027),(1546,1004420927289540672),(1547,138000857333908),(1548,3837386691975785865248),(1549,116010624778388),(1550,3394583758416736583686),(1551,1135029716073300092),(1552,77077839584549018143350918),(1553,631424986976103888759909777558),(1554,1013428124396994695),(1555,118210990178439),(1556,69825297129531),(1557,130857387614409),(1558,14429716628),(1559,572024229395554336),(1560,7933059321779763331124),(1561,468400752277233669),(1562,118210990178356),(1563,1040449725718405270),(1564,122604070346814),(1565,140202833797267),(1566,572025878663061551),(1567,118207567093831),(1568,118203875909655),(1569,69826370846779),(1570,468430992672415785),(1571,68725584339004),(1572,7010614031154278482062),(1573,1040455223410811063),(1574,4648863265240792809516),(1575,103912372674652),(1576,963155133554658953189395103817),(1577,12819292332),(1578,42374213577181429352227435052864430230),(1579,67103315764164038528655398),(1580,549710361891531115279700910121),(1581,138553499295951),(1582,887284450118410310),(1583,69825901322327),(1584,1824027674583752780),(1585,1783495277937418316),(1586,1004420927826411592),(1587,15100723209),(1588,14967038156),(1589,140202162446514),(1590,3837359659931050475552),(1591,906210193905181372407999758382),(1592,9482775009797043126464),(1593,563017030140936269),(1594,609133602643964089856338354214),(1595,9297978721614351212598),(1596,122604070346855),(1597,981902929958609095),(1598,68723839180832),(1599,1040453574143320214),(1600,8560302679977648242821),(1601,77380661420850670529659086),(1602,9408965512754617835710),(1603,463906499438460975),(1604,1751935993403334700),(1605,140202431144134),(1606,562993938785738793),(1608,553996086185402441),(1609,314474552932176656450661597230),(1610,53332488675407),(1611,127008023060519),(1612,126457260597391),(1613,1044959371854258309),(1614,140204444647649),(1615,4058752127208774164559),(1616,106115422822452),(1617,110513066606725),(1618,4464575966839121977352),(1619,950360138837049492),(1620,139104932864183),(1621,1139534415078654100),(1622,110511657246852),(1623,110511657222276),(1624,8043748796172873474229),(1625,53332153114644),(1626,136904298913985),(1627,17114800353),(1628,1107986125593673863),(1629,314474552489441285133971152949),(1630,9408979019154983493822),(1631,99516540919941),(1632,139104933036225),(1633,122602056810576),(1634,16712122569),(1635,1099002564899086405),(1636,609136020496080754009288392838),(1637,74357424376962982666748038),(1638,9187514494832574906515),(1639,4686035998007666155573),(1640,1187975),(1641,4685941425712012869679),(1642,56631426146377),(1643,69825901346878),(1644,10134536324),(1645,968361890613960836),(1646,1035937876733272169),(1647,10738630791),(1648,9076694401208206639236),(1649,27203708975713965157310508),(1650,16712122537),(1651,135805256892580),(1652,572013781216280623),(1653,140202431144086),(1654,87970863530116),(1655,453124442385452955703035224137),(1656,100617327526020),(1657,864796144500637868),(1658,936859236566360199),(1659,136901480038575),(1660,9371959417022582866041),(1661,9408965508355497320620),(1662,82473305383045),(1663,1108003720128938134),(1664,120960574890132),(1665,123709421158521),(1666,104465886683271),(1667,1035927981732978822),(1668,8486515701484524347494),(1669,16980582526),(1670,69824827482185),(1671,1139537163924217958),(1672,1121517267924459716),(1673,8818012098225100103718),(1674,869299194305134737),(1675,314474553005990655443782287404),(1676,16980295892),(1677,52232909922324),(1678,1040437629077045423),(1679,100616052572305),(1680,1121520017173348545),(1681,13490380945),(1682,463901001544704022),(1683,38386567995586860485615652),(1684,274853519207739438184538759212),(1685,15503990999),(1686,549493036112338997),(1687,140754200477877),(1688,468430989786751023),(1689,1783494178157273166),(1690,19647369106213181461676036),(1691,9408884439714182586569),(1692,2398355985748178935849),(1693,37782326343120140485443588),(1694,17114521813),(1695,114362699792517),(1696,99517144924307),(1697,12953239700),(1698,14429716613),(1699,38388006958742391746936878),(1700,314466089934907996486540361734),(1701,1134976931260276789),(1702,110512261218452),(1703,14430101705),(1704,118210990448692),(1705,572025878663102543),(1706,1139534415078768788),(1707,17181909161),(1708,252558206272996199300352745478),(1709,1108003719927685270),(1710,123708011364500),(1711,314474552969101670345832300599),(1712,140754200223796),(1713,563000535318700052),(1714,1098995421161300116),(1716,4686035998007800373303),(1717,136904768757953),(1718,1013431975908999261),(1719,572024229798092855),(1722,1121518367436087431),(1723,572025879065534519),(1725,7859195749650737307698),(1726,81917643235378),(1727,106115489988780),(1728,8560329692229227577479),(1730,138003609215111),(1732,123709488177287),(1733,17181909064),(1735,69827377815614),(1736,120960574890165),(1737,77379812613877415105822880),(1738,17114833145),(1739,14295834771),(1740,463918595878346759),(1742,571992890830938160),(1743,1153061706366836926),(1744,1153060607123661005),(1745,571992890495352854),(1746,571992890495377430),(1748,138554371571901),(1751,495453138984640553),(1752,562985691106394148),(1753,17114800360),(1754,16712007895),(1756,103908211408928),(1759,609136020754357694537387278470),(1761,120960709206197),(1762,135254628819094),(1763,9076622340864584368191),(1764,1108007568822427798),(1765,53330676531217),(1766,1107986124788383891),(1768,110513200824455),(1769,4685936901221664596009),(1771,7932955736241568268438),(1772,120960574963913),(1773,1148524020133838998),(1777,117110136520868),(1779,13221675141),(1781,16711753911),(1782,100617461989524),(1785,100617462030484),(1786,12147925126),(1787,2089249138005804045390101610545156),(1788,139654017433777),(1789,3652860698394811244615),(1792,1837528577726980174),(1793,38386715538020300621275180),(1794,572016533216559145),(1797,1148557008704118973),(1798,563003285440069692),(1799,1837521980522930254),(1800,123709689569481),(1801,77380587633871626241040558),(1802,12752183462),(1803,927845989125062799),(1804,67103426629303556386209934),(1805,563017029805056045),(1807,122060220711095),(1809,16040902799),(1810,563000534513369133),(1811,8486074266796889120809),(1815,572025879065796695),(1818,1148541614467629239),(1819,631424986976139899957829845014),(1820,1139534415213011125),(1822,16711753782),(1824,1139538264241643693),(1826,76473782561597640269111313),(1831,9261373532570748764310),(1833,1148554810553598177),(1835,1121523864859746468),(1836,572025879535558743),(1837,563003285574426644),(1839,563003286044188745),(1844,136904298733737),(1849,1153045214430617760),(1853,114905475432480),(1856,617050328923709508),(1857,968379483134885942),(1858,1837535725022232626),(1861,33539064520742),(1863,4058752127208774099017),(1864,40545916528959928319303275651009159238),(1865,77078356151936474907336882),(1868,54432000286740),(1871,118207634522244),(1872,116560313360519),(1873,4649011904371877331020),(1876,30239120080915),(1877,47832447107091),(1879,234198726703366148),(1882,1747425245675167748),(1883,118209648001171),(1884,123708011348104),(1886,77077544414117043620905126),(1889,57179973738535),(1891,37480759160173565156376652),(1893,10256777048639016419346),(1894,122060220457095),(1895,122060220211335),(1896,127008694263955),(1897,1040455223679312073),(1901,38386900045993434027507756),(1904,1022438075987951764),(1911,30829305680793252013326340),(1915,9298059812248247607377),(1916,27203967239144242988359686),(1919,17531416839961858464342022),(1922,495453140125556784),(1925,3837359664329499680836),(1927,4058752127205888040982),(1928,122060220588179),(1930,3542193746401240399948),(1932,18135842874295424141901830),(1934,572024230133956687),(1937,105565801316527),(1938,234199826416320516),(1939,1783478785128718412),(1943,120960574890117),(1944,9076870067985173766183),(1945,10738630679),(1946,68723436593188),(1948,130857387352233),(1949,563003285440184340),(1950,572025878663061566),(1951,963883583378350217),(1954,1108003718115508390),(1955,463904850171043881),(1956,3837386668332997222408),(1958,16711868617),(1960,463901001746030614),(1961,1013427027099844741),(1962,139104932602025),(1964,9445881521099197178046),(1965,30830486416546749686530052),(1967,1787996129121157170),(1970,118209782218888),(1971,572008833883758630),(1974,15100993672),(1977,38387232159450402621153321),(1978,118208238616712),(1979,118210252169382),(1980,562985691710398512),(1981,17114259622),(1982,1842007985816510510),(1983,240188478282967622498522669102),(1984,4685936917166730846270),(1986,123709488275639),(1987,179771359150084),(1988,486445939729899561),(1989,161082346160172),(1990,68726725238869),(1991,14899929286),(1992,135802303979684),(1993,1004372540053184550),(1997,1035941177416278183),(2000,69827377856572),(2001,116004651442196),(2002,50583374045252),(2005,33249297426088229165522985),(2007,7932717019069615677550),(2008,572010485164728393),(2010,87970997739655),(2011,117107921231941),(2013,35738289143849),(2016,563003286044237904),(2018,34088820334630),(2019,572024229798355023),(2020,3099395315889243996164),(2021,68725584339012),(2023,69826370871355),(2024,549493036112338963),(2026,3837206520499544596488),(2028,68726725271643),(2029,68726724976693),(2032,27203708975711765798461486),(2033,68723839320109),(2034,495453138984509485),(2035,60480119504941),(2040,30829748429675369062522886),(2041,4058752114562175590433),(2043,105007723020320),(2044,633902377325937933076073472041),(2045,563017031013433421),(2047,468426593351049284),(2049,572014334193483838),(2055,554003234286264358),(2056,4685968447862754492454),(2062,2140029502325107499012),(2063,468430991934283783),(2064,468430992672546863),(2070,563017030140862524),(2071,414377899861377029),(2072,468418345805676589),(2074,1139540463667921060),(2075,88253614212431009995194372),(2077,807168341448865030987638505513),(2078,57180980633648),(2079,319784162389303300),(2084,68726725247027),(2099,3136266277794537988117),(2109,1148518522441482390),(2113,314474250516281330905391939660),(2118,572024230267854903),(2128,486445939729899537),(2133,243207025671061508),(2138,12147736630),(2139,292763115857453076),(2149,15053115172981817532478),(2150,69825297104943),(2151,127005875339414),(2160,69825297080375),(2167,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613628 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fac3c587cb04dd 0x11a430182491f12 0x201c283871f1ff6 0x17541ed8b551f42) (w 0x16c02c8d0d0d2e 0x1c9405c8f5e8493 0xf6464687890f0a 0x1314480837b098e)) (q (w 0x1a5c12484930a5e 0x20e205cc05b00b2 0xa6441c416b82d6 0x9be14e88388493) (w 0x20e214cc2c11071 0xbec41c429b8536 0xb061808838853b 0x20e2070c0e11071))) (q (q (w 0xa5c41c429f853e 0xbee3378838852f 0x20e2072c28301c9 0x37441c40d781ae) (w 0xc06332883881bb 0x20e21bdc66b1071 0x5c441c43db8ce2 0x9de13b883882e3)) (q (w 0x20e2149c2931071 0x5cc41c427984f2 0x5de0bb883882e7 0x20e20bdc17b1071) (w 0xc1c41c4295852a 0xfae4838838860f 0x20e2283ca251071 0x27a441c4665951e)))) (q (q (q (w 0x19be54d88388cd7 0x20e2338cb611071 0x2e3c41c4807962e 0x27a65908838920f) (w 0x20e24facb2d1071 0x290c41c47e98fd2 0x290e54e8838944b 0x20e24e7c9cf1071)) (q (w 0x2a7c41c4a8f9686 0x2a7659388389537 0x20e254fcb2b1071 0x350441c4b179746) (w 0x244648888389643 0x20e2593cc091071 0x2dbc41c4237846e 0x2cb665188389657))) (q (q (w 0x20e25a1cd911071 0x37d441c4b619c72 0x2e3e6f1883896df 0x20e2065c0cb1071) (w 0x37b441c4ba39be6 0x30266e1883897d7 0x20e2511ca231071 0x262441c4c8f9cae)) (q (w 0x328e75b88389313 0x20e265fccbf1071 0xa0c75040db81b6 0x359e7c888389a83) (w 0x3c8a582cb051071 0x41ec41c4d718506 0x1ac635888389ae7 0x20e23f8c7f11071))))) (q (q (q (q (w 0x59c41c441b8836 0x76e0ed883882cf 0x20e26bcd0b51071 0x1ce441c4915922a) (w 0x29f653e88388e73 0x20e2270c4e11071 0x390441c4347868e 0x326e64d88389b07)) (q (w 0x33ca434c8691071 0xa0c52b4cf38506 0x996132883894af 0x20e2092c1251071) (w 0x1d5c41c46d98db2 0x2cde59b88388eaf 0x20e2436c86d1071 0xa0c0be41238246))) (q (q (w 0x219e433883882fb 0x20e221ac4351071 0xa0c21847638ec6 0x2a8e55188388863) (w 0x20e2603cc071071 0x305c41c4b7996f2 0x306e60d8838982f 0x20e25bfcb7f1071)) (q (w 0x2b9441c4a8b9516 0x329e653883895cb 0x20e2088c1111071 0x34bc41c4abb9576) (w 0x32c665888389a5f 0x20e255acab51071 0x278c41c47358e6a 0xa0e14182f493c7)))) (q (q (q (w 0x22a217ac8eb1071 0x107241cc8ab1602 0x350466f441d8ba2 0x361e650894891d7) (w 0x1dd45c64d8d86d6 0x3444c682909b23 0x5fc2028590931b 0x17b431683e30c86)) (q (w 0x1b340df837702ba 0x2c0c20e8aa908e2 0xf4c343825300ba 0xf8a202c1b10b9e) (w 0x3802321c1bf1e62 0x1c0c5334aa99efa 0x3f82533c5450662 0x18a47ec82c71802))) (q (q (w 0x2bc45c48fa11e3a 0x6b2163c6971ff6 0x47415f8ae30386 0x1c2459784a095c7) (w 0x1bdc63886f28943 0x2f44594b2f8cf6 0x9e432e4c019072 0x19b40d4465d8d5a)) (q (w 0x1f8c25c41a9892e 0xa4e1c8865b0526 0x3e3a176c2e505d9 0xadc37b44b98aaa) (w 0x34dc30985e102b6 0x133c32b865309a2 0x1c920adc3bb0d02 0xbc215bc1f7140a)))))) (q (q (q (q (q (w 0x2cb2178c5f11f16 0x5f42ca47e382b2 0x12c4259865701be 0x12ce06f8a7082fb) (w 0x1446288851918f5 0x80647682010995 0x39646af45198dba 0x29c60a58a9691db)) (q (w 0x20e641c83f31149 0x340a54bc0bd1095 0x1afc1374b2d86ae 0x193c13741a7834e) (w 0x15043f54c718c7e 0xac453789468fd7 0x212231dc63b0922 0x11245794a6f9a06))) (q (q (w 0x101c2908e729a6f 0x3ec26c4d5f8806 0x12b420a87509b37 0x1a1c3664da78952) (w 0x14d632f85349b57 0x34ba649c7a71925 0x1a444798dad98e2 0x2cd2479c0e1157e)) (q (w 0x322435a4db78a02 0x3444b789ad0d6b 0x11b43018dae9b77 0x842f1807e9b7b) (w 0x1a4408f8cdf1b5a 0x18de31b863a9b5b 0x87e10d821f137d 0x1af4712869b2039)))) (q (q (q (w 0x8fc10f862c8c77 0x31c43774dc18ba2 0x1b242ff46ef982e 0x370e13d829a8d93) (w 0x216201847b0109 0x4be08d812f023d 0x5e42ca820b0061 0x4be09786f682f3)) (q (w 0x9c68788dd10f5 0x284c0c488468417 0x3cd470d881a9b9f 0x220c26686030d2e) (w 0x122c6e7887b10fe 0x56428f44cd892e 0x213426680e7022e 0x12642ff859502ba))) (q (q (w 0x19b432b817909ee 0x206e0138842899b 0x22ec6e7c18917bd 0x22d446088811192) (w 0x20dc26688111036 0x125c097839b0b82 0x3c680864d0ca6 0x114c22883b91572)) (q (w 0x178c2ec840307e2 0x365c0f781d707f2 0x374c44844cd8716 0x2046460888110be) (w 0x2044013820b10b1 0x39c0a68c5b109a 0x17042668191023e 0x3c0978d010736))))) (q (q (q (q (w 0x114c1dc84511572 0xfc41fc85e30bb2 0x365c0f781d70716 0x6463268653092e) (w 0x214c43189ab10ad 0x18e45f2420b90b2 0x5745a4828b1186 0x19b401385ff0b2a)) (q (w 0x104406285f4899b 0x3f3c31c8b53062e 0x9447dd89a31b5e 0x22cc44586030b4a) (w 0x9c57740c5899a 0x213427b80c51086 0x170442484f70416 0x4bc68084030736))) (q (q (w 0x3c336865702f2 0x114c1dc84511572 0xfc41fc85e30bb2 0x365c0f781d70716) (w 0x2cf43268653092e 0x3166cb81ef0322 0x5ec09286c9053d 0x3c6808179018a)) (q (w 0x19b420183b91572 0x7bc1f886570cb6 0x46a062c38b1b2e 0x3141e8804f01c2) (w 0xfc41fc85d9092e 0x4966cb81ef0716 0xf4402784af0235 0xfc41fc85d9092e)))) (q (q (q (w 0x365c06281ef0716 0xf4402789d68323 0x28b40ec835a8417 0x204c105811d027e) (w 0x24fc06683d1009e 0x340421885fb0bee 0x33d402781250322 0x1764062840907a2)) (q (w 0x19b40eb83f907e2 0x195c32d864d0716 0x365c0f784970932 0x49624c8477018b) (w 0x58431c8c451029 0x646148828d02be 0x2d52076c23f01d9 0x1e0a0ecc6b7103e))) (q (q (w 0x94c4ac881d0816 0x3b40ec862f03fa 0xb9c1778843119e 0x20dc22e848b0322) (w 0xcc4258845108e 0x3c06685c10bb2 0x4947978d010506 0x12640628e11092e)) (q (w 0x19b449241259b2e 0x7bc24c86570716 0xcd20c8c0c51b2e 0x7f632b83f50dea) (w 0xc84210817d0a35 0x1264329866d0812 0x19b40be86d28417 0x2d1409788c882fb))))))) (q (q (q (q (q (q (w 0x217c460883104a6 0x12bc24b864d1036 0x2d12097c65302fa 0x217c460883104a6) (w 0x21644a2882a82fb 0x25144184283804e 0x4bc2f6828310be 0x82c22684790896)) (q (w 0x7f42e085e30bb2 0x7bc24b838b024a 0x365c24c80c508ba 0x25b446441258322) (w 0x11742778aa302fa 0x210c01384ee825f 0xfd42e085d9025e 0x113423c84490896))) (q (q (w 0x38420f842d0812 0x38440c881251686 0x126424b81ef018a 0xe2c32686530cae) (w 0x206c62d40c59b2e 0x18ba092c41f0912 0x11cc12980ed03b2 0x211c41b881d192a)) (q (w 0x211442589b305ce 0xfc41dc83211086 0xa82092c4f7024a 0xe2c5e785151c22) (w 0x365c00780691bb2 0x4be33680c5071a 0x920bec47917b1 0x154a025c3f10096)))) (q (q (q (w 0x13bc27484ed01ee 0x5f419081490096 0x12e03480cd024a 0x13ba092c5d91b01) (w 0x13441f8832109d2 0x1a407f83bd076a 0x5f425f804a82fb 0x47405181d08097)) (q (w 0x107c02780510912 0xe140eb83f518b6 0x26644f4804b0bce 0x3c0978069024a) (w 0x3764336838d1b2e 0x2962025c38b018a 0x365c007812f0892 0x376420f866d071a))) (q (q (w 0x178c4244125818a 0x1a409283f5025f 0xe346cb800f0096 0x4961c580c50cda) (w 0x12c092812f07f1 0xe2c6cb800f00d2 0x12e062866d071a 0xb0a062c4990811)) (q (w 0x2ac42624125809e 0x4be29486050752 0x5f629586031265 0x33720c8cb55058d) (w 0x18fc09641d78096 0x76601c8728825b 0x15c20fec66d1ac9 0x19cc5a6420b9c22))))) (q (q (q (q (w 0xa4633c866e8507 0x93414581f10c51 0x11b476142a185d2 0xb1e01f8efe8587) (w 0x273c0f181770cc9 0xb8c48b4385951e 0x18a40fa83528717 0xc5c86641f5849a)) (q (w 0xd4e0f389ac849b 0x189a1c6c46d13a9 0x199c14d43b588c2 0x5ec5bf43b98606) (w 0xf462488fd0877b 0x19dc484884f0799 0xde423383dc87f3 0x15c423e8334883f))) (q (q (w 0x2b2219ac653099e 0xebc80744218d0a 0x1e0437090030f76 0x3f9481e43af9886) (w 0x101c1fc442d886e 0x41426c43f99602 0x23ba218c685093e 0x36ea224c9bf0076)) (q (w 0xbac6b1826b1c4a 0x1594120903c8897 0x1da4391878f08be 0x2d2430d85c102ca) (w 0x18cc34c869b0b72 0x358c06882eb205a 0x11de31a8e2488a3 0x1146175902d08a2)))) (q (q (q (w 0x124401c80d11f0d 0x107c2568baf0c3e 0x11e623683790c36 0x2cda23ec79f1839) (w 0x279c14f44898bc6 0x178c33b86888923 0x12be69f800e8933 0x1e4a25fc0cd053d)) (q (w 0x4a410544c588da 0x2812094c5410df6 0x1c24538420b8baa 0x133e3848798899b) (w 0x2b7c41b44ed965a 0x170445786031aae 0x20e46b583a3193a 0x210c0488afd112e))) (q (q (w 0x1c242768357147a 0x2192267c4cf099a 0xd5c0ac87090122 0x1b3c35384a08123) (w 0x2cb40ac87090cd2 0x24626783ad0122 0x22a250c3571a31 0x3141308d5501b2)) (q (w 0x12cc6d08487040e 0xbf45bb84a10af6 0x133c0ac83ad0122 0xa5a045c4cd0e12) (w 0xadc3c4409182e2 0xade24a8b3a840f 0x329a11ac2350556 0x3841f583fd132a)))))) (q (q (q (q (q (w 0x52404942fd95ca 0x18746b886ce87fb 0x2e744df44a18d4a 0x25ac54b44cd8636) (w 0x1a8c31f8404899f 0x3b6a276c1b10d0e 0x2c8c7fd8fcf062e 0x1a5c50a86031b1e)) (q (w 0x1834298844689df 0xcfc6eb44478872 0x20da0d1c10d0346 0x297c35e451b9e72) (w 0x59e0b388368aa7 0x403c3cf803f0b49 0x1af44d987850c62 0x76201fc2eb1826))) (q (q (w 0x7661f283dd0026 0x1f9a2bdc501146d 0x2d8c5bd45f7862a 0x31dc43c45fb8636) (w 0x19964f6884a8c53 0x19a645780bd116d 0x19be2db8c210b75 0x1a8e45785b91129)) (q (w 0x21f443c885d10f5 0x25e1dd80968d4f 0x1b2641480bd1055 0x1472367c173106d) (w 0x4282203c403080e 0x524390447188e2 0x2454181851e8deb 0x11c7678cff09d2)))) (q (q (q (w 0x3fc66f811b02b2 0x30244fa842501c2 0x13a63808d60884b 0x2aaa0e9c1d3106d) (w 0x1c26421851f81ba 0xa6a390cca3001d 0x1e0e06b827b05f6 0x52c42187090e41)) (q (w 0x3fc7d7811c8e13 0x99603482648e43 0xc0c488842b1809 0x1724605442b86f6) (w 0x21140ac8c248f27 0x1c26421870901fe 0x15945db809d1069 0x109403289ed0ace))) (q (q (w 0x374007409d8472 0x328c04e87999556 0x148c7678798813b 0x213204ecca3013a) (w 0xb844f687999346 0x196c14d47bb900e 0x52c04e429b8c8a 0x3d424f8bb0813b)) (q (w 0x284400785650736 0x154032806d08da 0x94c40e48118cfa 0x1992408c83f1022) (w 0x1abc40884f71812 0x210c6a88837013a 0xbec137409d8e12 0x20460ae80d704f6))))) (q (q (q (q (w 0x1eec2aa880b1845 0xb0451c89f50652 0x201c0118c71182e 0x1eee07d814b01ba) (w 0x13442918a450ac9 0x1fc212804713da 0x3a212c7bb01f6 0x1eec21280651022)) (q (w 0x2740e0815d1aa2 0x20dc02a87091086 0x35c13d826e80cb 0x20dc2e88064813b) (w 0x194539884280cb 0x7066a9875080cb 0x2072212c14b1ee9 0x291441b883f09da))) (q (q (w 0x17420e47518e12 0x9ec1dc405d903a 0xef466d43b981ae 0x212c0aa83b90606) (w 0x35443a8884300ca 0x2f446e440659086 0x10ac08784070812 0x262439c82a91222)) (q (w 0x3fc58442a98cfa 0x2c84007440781ea 0x101c08a806700e6 0xa541b38b68880f) (w 0x3c19b8d8d1472 0x76c20380dd01ae 0x101e522856a852b 0xa540aa8abb027e)))) (q (q (q (w 0x2624154884b13da 0x210c03287090ab6 0x9245de8d7e852b 0xdec65081731292) (w 0x262433284f70606 0x2445fe8d4c8553 0x374132800e8123 0x2461dc83030122)) (q (w 0x17e454e80290419 0xc0c1bd8d7f02d6 0x262404880299b0e 0x4fc0aa84068123) (w 0xb843cc416b86ea 0x1c341548d8702d6 0x24442586870ab6 0x210c03282951576))) (q (q (w 0xf5451c40658e12 0x25e43ab814b152a 0x288c0b9877d0e1a 0x210c384855b0d5e) (w 0x212c4c480288123 0x2122014cabb0122 0x35c6e1409180ca 0x8360808a8e82d7)) (q (w 0x5546518cbf19b5 0x35fc0ef80c884cb 0x278c1948cb10266 0x10416a865b093a) (w 0x328c00780ff023a 0xc0459b86770296 0x24428f82651602 0x2c92014c8430052)))))))) (q (q (q (q (q (q (q (w 0x46c01080751836 0x2dca048c0dd0012 0x19f41e183891b0a 0x5560aa8fb483bf) (w 0x19401484e91091 0xa6c26a40299086 0x11e07f811b008e 0xef43c1814b19d9)) (q (w 0x996672883680cb 0x337c08f8021001d 0x5643f18cae852b 0x1c2c11b8dac8537) (w 0x337c03f42a982b2 0x29bc0ac8eb91516 0x12f4154829b0e6a 0x137c4d1429b8052))) (q (q (w 0x2a2c3b942a99f42 0x1c2c5378eb901b6 0x36e14d8029097a 0x2daa1bacd931471) (w 0x47c0b98375038e 0xa6c06d81590582 0x52c0ed40db80ca 0x1bbc010807e82e7)) (q (w 0xd941308cdf023e 0xa74160832b12ca 0x263a010c17300ca 0x19447ac41738602) (w 0x171c46089650c2a 0xcac51c85c10ba2 0x2aec41b84450582 0x194010802902e6)))) (q (q (q (w 0x5ce025883e8043 0x20dc437884900ba 0x9841b286ef02ba 0xcac4b2829d1292) (w 0x8442080650582 0x3f046a38fa08043 0x3cf42398af10632 0x213440e883b0a56)) (q (w 0xc0c42582e10052 0x21f20e3ca39041e 0xa40e388bf0552 0x71e181884b05c2) (w 0x71a130c5d1000d 0x8dc03280db0042 0xc0c343870c8043 0x1b5c032802101b6))) (q (q (w 0x13dc17a89ec838f 0x2124181884b189e 0x33620e3c065038e 0x841b48d4316f2) (w 0x1eca11bcacf00ca 0x171c46085811936 0xda42e085870ba2 0x8dc41b80650042)) (q (w 0xa6e4208029088a 0x1af43608c950e5d 0x211c04981aa8553 0xf74272881d0736) (w 0x306c09183771666 0x6ae41f883718e2 0x4ec09184f11401 0x3c424d80cb0aae))))) (q (q (q (q (w 0x1740468093086a 0x20dc2e881ab02ba 0x1761ed8bdd107e 0x16240bd8ba101c5) (w 0x294414984088197 0x32c60b8b8f07da 0x19ec30a881d0126 0x11b402e85eb09da)) (q (w 0xaa427b8bdd107e 0xf6c170820f106e 0x3b842c18a9e80bb 0x213415484f700ba) (w 0x36c181884b05c2 0x841b4835f06ce 0x83c01481c7046e 0x2124032829b1472))) (q (q (w 0x174380884c80bb 0x36c4228021038e 0x14c421c8e908043 0x24e595899280bb) (w 0x27cc58288491726 0x32e01080650582 0x210206dcba30041 0x32c06d883704c2)) (q (w 0x2cfc71b40cb8052 0x1a54338867f01ce 0x268c51d86bd109a 0x24dc3e440db84ee) (w 0x20fc097846d0746 0x140c27d8b43108e 0x128c17080db09ee 0x212c01482c113e6)))) (q (q (q (w 0x34744c481d70606 0x9dc03280cb1472 0x264c33840db8042 0x180c3df40e390ce) (w 0x226c1d180e3117e 0x75c0148b050096 0x28e468e88b91312 0x36c01082770196)) (q (w 0x212403283031096 0xda4079829481b7 0x27cc572886f1726 0x8403282c10196) (w 0x76c3f8406581b6 0x265408c40cb8e06 0x840328159160a 0x180c1d187be8043))) (q (q (w 0x22bc4a880d300cb 0x53c0658dd11096 0x2dbc0ac859901c2 0x32e010802910ba) (w 0x95c298831b0321 0x1a5c55e8c5f1b1e 0x212c06dc6030b86 0x217406588790116)) (q (w 0x38e01080e10052 0x2d9c65280551501 0x1c0c0ed8ab5106e 0x32c43c80e319f2) (w 0x38406e84bd10ba 0x21240ac80290042 0x4cc14e8aea8197 0x278c19487fb0276)))))) (q (q (q (q (q (w 0x56407b811d0082 0x8406e80d7001e 0x1c2c180868d0c9e 0x172c00340418196) (w 0x38e4a180208197 0x38c0668cb31089 0x10601080410052 0x38e4648325000d)) (q (w 0x2a5c01080cd06fd 0x20da014c02910ba 0xa442440f780ce 0x211a010c0211286) (w 0x10401080299602 0x1063808d8a8043 0xa424683731199 0x349441b40418082))) (q (q (w 0x1cfc41d412384d6 0x20fc374884c8267 0x38bc4264191908e 0x1c2c42388450357) (w 0x4ce58080410266 0x2c0442380410355 0x106020884c8357 0x71e0d58e691089)) (q (w 0x23d20d5c1ab1089 0x35740668bc31a66 0x211c09180e707ae 0xc7c0d580411602) (w 0x842468133038e 0x6ac402883e8083 0x3d3442140418082 0x1c0456d41338082)))) (q (q (q (w 0x19dc09988a30357 0x3a099c0411086 0x29cc6668afb1f5e 0x2274301814b01f6) (w 0x210c0998f4d1602 0x6ac42641338082 0x6ae02088430cee 0x3d658080f51999)) (q (w 0x1a3c16a80cd1f45 0x198407d8a731556 0x10442186771602 0x32d445c41c78a02) (w 0x351400741d79602 0x75c301814b0e42 0xf4c0d580f5038e 0x10602088430266))) (q (q (w 0x210c099c4831095 0x29ca020c041152e 0x19dc58080fb05aa 0x22820d5c497172a) (w 0x3eac44d41c78096 0x20dc42186031b9e 0x212c38386910b82 0x19cc42681331362)) (q (w 0x2c04423884b1982 0x76e7aa884a83af 0x21f4107c6e910fd 0x76c0eb8877110a) (w 0x26c409988431602 0x330433987070b3e 0x104420804b1096 0x10602088408267))))) (q (q (q (q (w 0x210c0338e591599 0x36406f80bf001e 0x2fe02081330692 0x148c05f814b0885) (w 0x2fe09986031646 0x2e1c4ef8d051571 0x23f422741d790fa 0x21845c0850f0812)) (q (w 0x75c3858abf1a42 0x2c8c18685230296 0x75e02081331b1e 0xb5a0d5c1ab0081) (w 0x6242e386030096 0x19342a98a2c83b7 0x1c2c55f836f05c2 0x52c0d5884303b6))) (q (q (w 0x840eb8f47061a 0x4cc34b80410cc6 0x21da05fc0bf106e 0x396442141d78096) (w 0x4cc30180bf0356 0x20da05fcb01108e 0x341400741338bca 0x277c556874c8357)) (q (w 0x2214191814b01f2 0x2fc0208663131e 0x3c0aa8b3883b7 0x46402a80d9037e) (w 0x6242e3833315f6 0x2c0405f88c503b6 0x20dc0208663131e 0x39c09141558296)))) (q (q (q (w 0x8458088c502aa 0x104331898f017e 0x91c19940bf83b6 0x48e0a58041023e) (w 0x1cc00788fd03d5 0x10405f812300ce 0x19e0e788368083 0x257a05fc92d001d)) (q (w 0x284c230840d0982 0x1c644a68dc10f5a 0x9ac2d18161143e 0x48e1738493092a) (w 0x6c40088fb07c1 0x2dd439e878900b6 0x279417381231296 0x175431984950926))) (q (q (w 0x48e13582670b46 0x11a431e86990f89 0xf841f287cb073a 0x16c5a8801b0312) (w 0x1f14234879682ab 0x3a1434b86990d66 0x2b742648b3b0876 0x20340aa871f07ae)) (q (w 0x3cd43c287890f16 0x17544a58b75135a 0x55613582670b46 0x18f434b872f18dd) (w 0x3aac3e3880d0366 0x9ac50f87850f16 0x13746fd41cf82c2 0x28b435e862b0bde))))))) (q (q (q (q (q (q (w 0xb9c34d8fdb044e 0x6fa0edc26b0b46 0x37040c0823f07b2 0x17541d181db039e) (w 0x584091826b04ce 0xc44122878a83b7 0x8ec7be835506b6 0x89e20885f483d7)) (q (w 0x21a11bc5ef17d1 0x91622480878032 0x91e2e285cf1181 0x20a2149c397101d) (w 0xa56415883110ba 0x19e420d80e114dd 0x11419f82bf0c7e 0x267c07c82771a0a))) (q (q (w 0x20b41a4813f1ba2 0x314c05b40459eda 0xbec5f58a2502ba 0x1f5205bc5d504ee) (w 0x2112022c04516de 0x37408a806d1526 0x1b607c8045027e 0xa6e18086790cd5)) (q (w 0x2112101c203174d 0x25dc1014045808a 0x273c62983390a0e 0x346434281a30532) (w 0x234a0d1c27706f6 0xa6441f830d1a92 0xcc0668685184e 0x32cc42140339286)))) (q (q (q (w 0x19944a180cd0066 0x213400781a31096 0x4fc07080d71526 0xce03680f9120e) (w 0x20dc41f80b71091 0xa8c54981b900f6 0x4fc08a80550282 0x3e402280330536)) (q (w 0x1162c28d188067 0x2e2202ec39d00b9 0x13dc1a689f70c42 0x4fc22e857714aa) (w 0x21ec01386c280db 0x68e1cd8c0a816f 0x14ea0dcc6851b8d 0x343c60042038dfe))) (q (q (w 0xa7632782b48537 0x30a154c2cb152d 0x54417c40c38cfa 0x56e2a8815a82a3) (w 0x112141c65f0505 0x2c0464140459596 0xb063528a78856b 0x3b2165c6791971)) (q (w 0xbac36c40ed8b8e 0xb5e1ed89d085ab 0x2cba17ac63f0dd9 0x182c6a342f99602) (w 0xc7e33d866e8607 0x27f2192c67b18a9 0x1a1424243298c9a 0xcfe1d484468657))))) (q (q (q (q (w 0x1cea1aac161143d 0x17240d2435f8b86 0xcd63248334834b 0x20da12ec25d106d) (w 0x5b441b425f84be 0x96612c883682db 0x20da131c263106d 0x179c41b43658bb6)) (q (w 0xda62f0883686cf 0x20da03cc079106d 0x1cc41b407d80fa 0x1be037883680e7) (w 0x20da035c06b106d 0x70c41b417182e2 0x65e0cb88368387 0x20da0ccc199106d))) (q (q (w 0x68441b419b8336 0x67e0cf88368343 0x20da0b7c16f106d 0x1dc41b417582ea) (w 0x7160e2883680ef 0x20da0cec19d106d 0x72441b41cb8396 0x7460e888368393)) (q (w 0x6b20e6c1cd106d 0x6c42f541ad8362 0x1fe0d8807e86df 0x12fa0d8c00711d9) (w 0x1b3c2c9437382ba 0x67c2dd437585f6 0xea603e83f486ff 0xee6443804b1111)))) (q (q (q (w 0x74a1dec19d001d 0x2d439e41138226 0xf0e13b8868816b 0x2c1a1bfc68306fd) (w 0xf562b584370fae 0xfb60398a87001d 0x19a1fac07d03a1 0x1a147a2440780fa)) (q (w 0x97c03780ac881b 0x1954192406f8106 0x20e48e8ddb16fa 0xd0c3ff865b09d5) (w 0x1bdc2d98e1e815b 0x195415e43258d06 0x1a0c1a180ad064a 0xd1430a82f8815b))) (q (q (w 0x15743d38958864b 0xd1634b85030a5a 0x106e5808041111d 0x3bc3b4800302c9) (w 0xb8c17487270e46 0x63c146828f1626 0x9ac156896f055e 0x194c64c8d9a81df)) (q (w 0xa3e2aa8c230276 0xac44df803d1a69 0x70c6e6800e855b 0x2c520e1c07301ee) (w 0x13c3fc441d833e 0xf2e1bf89f30796 0xed2044c0890359 0x6744c543b58c0a)))))) (q (q (q (q (q (w 0x10d60398f528857 0x26ba0d5c1ab13bd 0xae415f830d0cb2 0x1a0c0cf897d01ce) (w 0x3cd40a3828c8873 0x1dac3c082e704da 0x72e0ba81ca84db 0xae20b6c16d0391)) (q (w 0x2a2086c19d021a 0x1a1424b8cff1ab6 0x113455b84748153 0x30ac2ec8581045e) (w 0x22e2117c3bb0d02 0xd040d64443992e 0x24b413f8a8712d2 0x1d403e8069001e))) (q (q (w 0x1a32222c1010236 0x2b4c15c86470dd6 0x13ac26a83cd1f36 0x356c3398b010202) (w 0x1bac76681ac888f 0xafc4b481330682 0x2c04080895d12a6 0x4cc6da444d8ce6)) (q (w 0x11d63298c22889f 0xb8416a865b10d9 0x40405442d58cc6 0x126c165800e8153) (w 0x6b415d42cb8cb6 0x32e452182bb9542 0x8433f82770786 0x25d2241c3db01c2)))) (q (q (q (w 0x25045fd44858bb2 0x2b7c5eb86010c72 0x4cc6d9449b8312 0x137e1cb89f4897f) (w 0x3f607e819d1bb5 0x2982272ccc919fd 0x13a61b2858102ea 0x8ba278cc791ae9)) (q (w 0x1f448d451f925a 0x148c0bf8c568a77 0x65630182a7032a 0x15462688c990275) (w 0x154e66b8c3f2005 0x2a6a2aecf9318b1 0x1b3c647457781ba 0x16160998ae68b07))) (q (q (w 0x5c606e8171052d 0x38457282cb15e9 0x9ba148c2910602 0x127c4b042cb8d9e) (w 0x139624b84e48603 0x19aa1f6c19f07d9 0x9ec165458787b6 0x8ac0d642cb87b6)) (q (w 0x9fc0828a87057a 0x8ae5828290820b 0x19a148c1330b05 0x7422c1c1d31a0e) (w 0x162615c82bf15fe 0x9f415c819703c5 0x1a2a2cfca410676 0x4fc50145b38266))))) (q (q (q (q (w 0x180c3b790028b77 0x142c5c445c581f2 0x2cf22edc3a3034a 0x67c1b145e180fa) (w 0x179e13f8b7c8bcb 0x3c12e807302d9 0x196432d827f13d6 0x107407e819f0c8e)) (q (w 0x7400d894a82db 0x55609181548037 0x252c51682e706a9 0x188617389168bd7) (w 0x10ee264843b098d 0x3af42db836915a1 0x78430a86550cb2 0x107407e819f03ba))) (q (q (w 0x5b6198867b02da 0x3a0f0c0f30bcd 0x3dc03981c5013a 0x8d61528234838b) (w 0xa960cf83651031 0x19a20ec2e5142d 0x67403584c78b12 0x16260258b4680d7)) (q (w 0x12ba2f3c1891469 0x3292257c49f09e6 0x53c43c424f849e 0x12ba0a7c8890116) (w 0xeb422c86d511ce 0x4a42888541064e 0x15045c18dbe8253 0x5bc51f44598cfa)))) (q (q (q (w 0x1ab4204861503c6 0x1bc435586f30c82 0xe4c20444af8b02 0x5640f08a670356) (w 0x222184c3090662 0x14f438e4089811a 0x15d42878e10811b 0x2921c9c5490af2)) (q (w 0x246411c80ab0846 0x2c42052c6011c46 0x24bc20686eb02fe 0x19f432c86570afa) (w 0x5bc2c740ab8202 0x3a4a206c6670bf2 0x3a211c27f093e 0x74a279c0f700e6))) (q (q (w 0xa720ffc1ff040a 0x31ac534810d0b5a 0x1a942aa8343123e 0x103408086870e2a) (w 0x1a1c38a80d30156 0x20ec42381010b3e 0x70e0e1811c821b 0x248408e827f09e5)) (q (w 0x191c722420581f2 0x3e40a489210d92 0x1d540a980b7040a 0x1c5435280d3021a) (w 0x35c335410d8d0e 0x3741de40d781e6 0x19fc06b866b1ae6 0x15541a18c2281e7))))))))) (q (q (q (q (q (q (q (q (w 0xd0c30e41538cfe 0x404102c59f03ba 0xa76086867d1076 0x2dc33f80f90409) (w 0x1142102c10d053a 0x21dc43c88830c52 0x1554398429d90ea 0x814086829d077b)) (q (w 0x143c1de887c8a1f 0x114444c450f821a 0x270a228c0070a02 0x3e4398811d0a46) (w 0xe8c23683e300aa 0x114444b88a9114a 0x1b2c44445ad81a6 0x212c2d6829c8c2b))) (q (q (w 0x143c42280d30c2a 0x3ca086c10d040a 0x43441d810105f6 0x21e4003887a81e7) (w 0x4340798907040b 0x28420040f381a6 0x17d41718a2c8143 0x18141da842d094a)) (q (w 0x15ac26e805f18da 0x321c5b2846d1372 0xd34077405f84d6 0x17a086c26b190e) (w 0xa76423883f01a6 0x9ac1dacc8701dd 0x143c1618ff08a1f 0xb0c1da889c8587)))) (q (q (q (w 0x25bc0f28a2d05c6 0xc3419e89bf0892 0x155414e813f1846 0x19f425e826b01f6) (w 0x210435286af01a6 0x33c25281d883cb 0xa760f4903083b3 0x79607981e51079)) (q (w 0x212c161c5010895 0x199431d43b5897a 0xbac5178c870032 0xed445688a91252) (w 0x3cc0f2883d04d6 0x123c26283e483cb 0x252c25684ab002a 0x21121dac0d10036))) (q (q (w 0x1f6c53541e583ca 0x33c073830f069e 0x26b4516811912de 0x11b409f810d1afa) (w 0x22cc44c805f076a 0x1854135800708a2 0x2aa41ad405f81a6 0x9542ce84710bbe)) (q (w 0x321c23680170282 0x225c45488a5025e 0x34c30a826b00be 0x17e07981e5108a) (w 0x36e2086c6cf0391 0x17b42fa858b061e 0x14dc220842d0c4e 0x8442b584dd09ee))))) (q (q (q (q (w 0x1c3438b651372 0x1804642414188da 0x19f4186834f1e0a 0xff440e41e58d4a) (w 0xc1c0b8816b001e 0x3ec2aa8c23067a 0x5ae1bd86a50cfa 0x308c19e825f1525)) (q (w 0x4fc07d855502d6 0x34c36b8e450282 0x212c1bd86a50cfa 0x4341fe81ae82d7) (w 0x1e4052825f0de6 0x3ec3a188471526 0x397c2b58523027e 0x1abc38a850108da))) (q (q (w 0x210c151868702d6 0x29641f80d3000e 0x2102086c9ed0ad5 0x20f4079805f014a) (w 0x1a54816405f908a 0x296186834d0de2 0xbac28083d50acd 0x282449e86b481e7)) (q (w 0xc345d2416b9252 0x196c08e8969027e 0x150444184eb0202 0x1faa0d7cc3b09e6) (w 0x1bec1f785130e66 0x20f402f8d031096 0x4fc21982d0869f 0x46c08e8f9b019a)))) (q (q (q (w 0x38d408084eb1306 0xbac623883b0fba 0xb4661d84f30a82 0x3340b5813f1ee9) (w 0x30ec27982d1145e 0x17c68182eb131a 0x1f7c7b242d1869e 0x28b40668f74876b)) (q (w 0x31443b443d589e6 0x1adc00d8165087e 0x12a4255894b09fa 0x2d3c08b848b019a) (w 0xbbc3ee8c3b09e6 0x1e7c81b416585ce 0x4439187850ed2 0x23bc0078217031e))) (q (q (w 0x59407380ff1426 0x1f7c1ea82ef05ce 0x30ec27983b510ea 0xd3c1688b6d111e) (w 0x46069805f0d0e 0x10fa0b2c3ab0b49 0x20fa01fc03f0bde 0x43c0d340118022)) (q (w 0x1fac22984570d9e 0x212c37d83ef064e 0x17c42e88430a82 0x1ee42b9410f8022) (w 0x27c43fe899f105a 0x306c22c418f8ab6 0x14843e68403019a 0x1abc367818f09ee)))))) (q (q (q (q (q (w 0x4720d3c5410186 0x3fc07b81df0ade 0xb840b8818f001e 0x442a08c3b034e) (w 0x2174421805f021e 0x3fdc15e401180be 0x13ac7b2865b027e 0x44420405f8202)) (q (w 0x30ec279805e8023 0x102202fc67d0a82 0xeb4119410f90c2 0xcdc07d828e831f) (w 0x46008867d0296 0x2fea0d3cbd51141 0x9647828a0d0c02 0x77e1b5823904ba))) (q (q (w 0x2ebc00a80131295 0x1c42140138036 0x210400880d30467 0xa3e3228e448023) (w 0xac12f83670225 0x108c72280e5103a 0x167c22280ab11ee 0x3cc42586a50202)) (q (w 0xef403e8f65027e 0x20f44228011108e 0x2714007402b9076 0xe1c1c78c7b0157) (w 0x7fc33e816f0b22 0x404035859f19d6 0x19f401585c11076 0x1ba015c01100fa)))) (q (q (q (w 0xcf4072823108fe 0x308c63d849f05b6 0x12e447c811919d6 0x1a9426b80fb0aaa) (w 0x19f425e82c31096 0x1a94147406b8022 0xb0c425821511f2 0xac25e883d00d6)) (q (w 0x4a2015c9ef108a 0x17c41d406b8df6 0x17e03581af05d6 0x1be03588131459) (w 0x30b2079c06b1095 0x344079816b027e 0xac02f806f019a 0x3844552402b8022))) (q (q (w 0xae015883c80bf 0x2102037c7150779 0x16e4461402b8056 0x17042e188b90536) (w 0xac681802b0466 0x157c712402b907a 0xac42040f3927a 0xa3404d8c4c8057)) (q (w 0x3cc463409b8c42 0x24a400c826b0e8a 0x24418040f3945e 0x353c07d84b911f2) (w 0xe047e540918cfa 0x143421b87b112b2 0x2f9c2b38c7d0ad6 0x44e2808c130422))))) (q (q (q (q (w 0x3e345d98bdb0c5d 0xddc32c84908253 0x5ae17d85910b1e 0x8cc008802b0121) (w 0x140451d8f3a8057 0x21044f7802a8123 0x19c02885828057 0x6be03e8a7280a3)) (q (w 0x258c42180110056 0x258c4584011908e 0x18140b2402b9172 0x17bc5c686310e2e) (w 0x383462386c10d7a 0x4442041658a02 0x1884177901c8023 0x17d2108ca2d1296))) (q (q (w 0x3c14313861b0482 0xb74300848b0542 0x4fc09b82f9058a 0x10340a0833d03c6) (w 0x9ac33d86d70cce 0x11b42dc83250b02 0x8ce2dc884a826f 0x20f41198137107d)) (q (w 0xd9441d80fb0aaa 0x4de42283710022 0x16e4119ca971085 0x4dc008836504bf) (w 0x173c30a428f908a 0x4dc14782a1910e 0x4041f684c6826f 0xd942c083c7033e)))) (q (q (q (w 0x4409b867b051f 0x2c7c02784c68587 0x16041b28819063e 0xb0c027c19f0cf6) (w 0x164a09bc011026e 0x2d3c6758645072a 0x15041c4817501f6 0x16041b284f5026e)) (q (w 0x340c09b42c38022 0xe3c05f41378586 0x6841dd83690752 0x25d420440bf924e) (w 0xda403e8c8b02b6 0x4409b81a18776 0x441b4825e8587 0x97e1618137108a))) (q (q (w 0xb4606780d116b1 0x7440fc833b1585 0x67c1b4807d080e 0x50c121809e83f3) (w 0x11ac20b80630432 0x1cb4173878917ce 0x3c6439287170ec2 0x32cc067879f0e32)) (q (w 0x60c2538e250036 0xf4c0fc887504d6 0x222c4498501091a 0xb0c12f888d014e) (w 0x3a031c011026e 0x2cc4640849f0086 0x10e76983bb012e 0x4dc1b480631a06))))))) (q (q (q (q (q (q (w 0x67c7bb40638022 0x18c008883b0662 0xdb43008c10812f 0x27e37e8e0b197a) (w 0x4de009846d1755 0x27a0fcc3650021 0x18c42585cf1216 0x152c28e409f8022)) (q (w 0x199c16083b117da 0x69a12fc6fd1c16 0x8f204fc063013e 0x1a544b7863b0426) (w 0xb848168091135a 0x4c13584bd03be 0x15ac09f8e5f0a46 0x24628085cf08da))) (q (q (w 0x11243cd87a5026d 0x2420d3c5cf137e 0x19ec2cc81a7061a 0x140425e80630022) (w 0x211441f809f012e 0x13ca048c0110342 0x33408c811f01e2 0x21144218cb30296)) (q (w 0x10a048c0630122 0xcdc257404386d2 0x1c0c2a0858109ea 0x18c0488d030cf6) (w 0xa5a031c1f90022 0x164c53284271b52 0xd9436782fb0b1e 0xbec50e40918b02)))) (q (q (q (w 0x92204bc5810d9e 0xc940f1409f84f2 0x10242a5849d0cba 0x1b3c20684f513c2) (w 0xd941bd867b0b02 0x3c6425801100c6 0x4404bc365012d 0x25a0d0c50100c6)) (q (w 0x68407841a78a02 0x440d38233108a 0x18c010884500c6 0x150437d818e81e3) (w 0xdec525818e8343 0x63e2a0867b0df6 0x3c40c780430121 0x3c2031c01100c6))) (q (q (w 0x18e42080631a06 0xcc40cf8f7702d9 0x63e1d282d281e3 0x69e4828f271371) (w 0x252c51687710695 0x77e56e862b0e4a 0x23bc06a8c0d0421 0x1d043bc83d7000a)) (q (w 0xd042ac8cfa83f3 0x1804210421383ba 0x1a941a1855517f6 0x211c03185d11076) (w 0x20ea119c0bd1086 0xd243438715077a 0x22cc8108c4c847b 0x1a6c2e88261126a))))) (q (q (q (q (w 0x2d2435e815f0c62 0x8f4425850105d6 0x8f611980630dae 0x8f443e83bd0055) (w 0xd2434382330e2a 0x17d41fd89728057 0x13e44c0840e8467 0x1e143cf87a50fee)) (q (w 0x58401a82ad1912 0x329424d830f02be 0x321c7a38f510bba 0x1a94357826b0312) (w 0x155442385d104a2 0x211468c80630056 0xe6c72786f0847b 0x3d447fc830d01ce))) (q (q (w 0x280a124c67d1e8e 0x230c1758935014a 0xac33e85550492 0xd24343823d0e2a) (w 0xfa124c0630ba2 0x311c6db8c871826 0x22cc28082eb04ce 0x174413082491096)) (q (w 0x8f4031802b04d6 0x39c3e78ca4807f 0x22f47a88251145e 0xac11e803f1172) (w 0xe9c3e8402b80c6 0x2f54015883c807f 0x21d211ec0bd1086 0xac343888b00de)))) (q (q (q (w 0x9260318261047a 0x52c07d847511f1 0x155436b83230cfa 0x5a404488e0855b) (w 0x42c0a9879d0276 0x210c15682488113 0x126a124c06304c2 0x134c26886530736)) (q (w 0x39c2aa82ad8cfa 0x92403185d11ea2 0x4c4a342c1908e 0xb0e2e88f51007e) (w 0x252c79d81610c6d 0x16ac5f842d38312 0x3444a38165007a 0x99c13082c305a6))) (q (q (w 0x1ea47a88f4704d6 0x212c45985d10a02 0x1b5c13082490582 0x211411e802b00c6) (w 0x2261a180888057 0x13ac080865302a5 0x15042ad89f11076 0x39c15641538056)) (q (w 0xac2a081531ea2 0x54e42380630b96 0xaa0b2c22d0359 0x2112015c1531a06) (w 0xc3417c860115da 0x2bb20a9c2511f76 0x18c12886a51452 0x20f441f883b108a)))))) (q (q (q (q (q (w 0xac63f883b11b6 0x6b62aa883b0202 0x2b2041c3310105 0x1b5c0d68c1f0202) (w 0x20a056c83b0056 0x1abc343806f0202 0x1641d083e280df 0x1554037408388c2)) (q (w 0x1be015883b015a 0xb8c6e082331f11 0x54c2368aed05d2 0x1bc01585990dae) (w 0x18c2e882510692 0x3ec0158c7f107e 0x29442240ad908a 0x1abc49a8a0b0e2a))) (q (q (w 0xac33d8687015a 0x155403182510692 0xac12f883c815b 0x40b20a9c84b015a) (w 0x1820d6c2e70d36 0x284c5f78947047e 0x1ea40d681f7137e 0x1b5c0a982670a02)) (q (w 0x2b413585d1097a 0x186031806f21de 0x1ea438f8bf90f09 0x186030884480df) (w 0x210c0308d2b0055 0x210a015c06304c2 0x1b5c6bc406184c2 0xc3461140ad8056)))) (q (q (q (w 0x54e5018fbb027e 0x308c0a08149104d 0x1a9436b830d069a 0x291c27b816a83ef) (w 0x308c19e81770bf2 0xb840fb8359027e 0xdbc2aa80fb02a6 0x2b4010867d0d0e)) (q (w 0x18c2e88e4504a2 0xac42586a506f6 0x127c3b1800e82a7 0x23e449c8ceb0cae) (w 0x54c2aa80fb1a9e 0xab20a9c02b1096 0x7de2aa816b81f6 0x174405681531172))) (q (q (w 0x3c9460e415380c6 0x5fc02d80590566 0x2be2116c5bf0c86 0x360c11683770b62) (w 0x159481e85811546 0x29d436981e309ee 0x3e2430081e50bda 0x1b5c2368f050282)) (q (w 0x9441bd86a50cfa 0x155419289cf0ba2 0x18c0a980ad0042 0x20fa0a0c02b1096) (w 0x5042aa80fb18fe 0x10220a0c84502a6 0xe240ad8c8b00e2 0x50441e41538776))))) (q (q (q (q (w 0x346a0a0c02b0042 0x313410b81bb06e6 0x190432a81130a6e 0x148c21b846d0de2) (w 0x159c2b582e1061a 0x31f44db8a0306b2 0x94433e84bd0dae 0x44e28085d11826)) (q (w 0x181c00a82f10251 0x9442f385dd194a 0x20ec42385d11fc6 0xcc05285011826) (w 0xd2438a81130cfa 0xac0a086af0d0e 0x1ac2094c55500c6 0x3aa20adc0210dae))) (q (q (w 0x41220ddceaf1e4a 0x3c3c1588ca50c46 0x2d440dd803d0072 0x6247fc8c751e76) (w 0x84447871502b6 0x174433e802b0d0e 0x50428086af00c6 0x209201cc5550252)) (q (w 0x11b4239888702a6 0x8438a81130ad6 0x1abc031802b0d0e 0xf601c81410a02) (w 0x15ec25686251b21 0x44e2e8846d0a02 0x21d2094c0331075 0x4a601081290f1a)))) (q (q (q (w 0x6fc15980351e49 0x14dc0c08d1b16a2 0x159422089730bde 0x9442808daf1f12) (w 0x3cec247811282a7 0x204792411388c6 0x54c0898c331a76 0x94460980a51fc6)) (q (w 0x174433e84bd0dae 0x331c7c640818a02 0x331c31340a59f96 0x29429b84411ffe) (w 0x1f742c082fb02ee 0x3ec3a18c7f110e 0x4fc25e86d70aca 0x20428085d10042))) (q (q (w 0x29fc41240a58b32 0x11b42398113110e 0x1c540948081014a 0x18c01586870042) (w 0xe42cc81410d5e 0xe64228555007a 0x211a01ec0590379 0x174407d8541055a)) (q (w 0x2960b5888e8103 0x127416d880b0129 0x33f411883c10ca6 0x3743fe893101f6) (w 0x18c04083890012 0x2b461d85410cfa 0xe40a6802b0072 0xe654e8a648057)))))))) (q (q (q (q (q (q (q (w 0x182040c0fb19f9 0x40ba015c0630056 0xac42040619866 0xc9c22b81a08057) (w 0x2bec0d540638cfa 0x168c39e85ea815b 0x1240b2411384d6 0x4ec33a81690253)) (q (w 0x17042dc414181f2 0x56e010887482a7 0x3ad20b2c1010531 0x9ac13341699912) (w 0x1b1c0238c308343 0xaa023cc0901c2 0x5d40e941ab9a7a 0x270203bc07706ce))) (q (q (w 0x1eda06fc0df0cda 0x3846b241bb8e8e 0x10220dec3db092e 0xbac41e41e583fa) (w 0x2d942d0883c83fb 0x2d948418846845b 0x2134296884108da 0x11b408682339372)) (q (w 0x2132086c4db0356 0x5d4532423d8356 0x10941b285810cce 0x92633289b9045a) (w 0x97e0cf832f1eed 0x318c3d8824907fd 0x13cc007839b0d42 0x3ec084812709b2)))) (q (q (q (w 0x148c27b8665130a 0x11b411e89b90ad6 0x4260868681093a 0x13cc1f1839b0861) (w 0xd942da410d80aa 0x136476386570c02 0x11b428084ff01f6 0x49e26e85230d02)) (q (w 0x252c516837d0695 0x9262b581d90c3e 0x26e421981271081 0x8cc1e0846d0ad6) (w 0x26e42b584dd13da 0x42420481ab08da 0x97c41d4109907e 0x11b42cc822d0492))) (q (q (w 0x49e4dc852d097a 0x97c41d80130705 0x166430f81271112 0x1db43d887bd0466) (w 0x318c29389ed0802 0x26e42b5852d0b42 0x8f40d584bd08da 0x42641f81090816)) (q (w 0x28b2093c1010229 0x1d4a116c94b17a6 0x1b42119c71f0162 0x926170835113a6) (w 0x3342528e810849 0x2845af885a8533 0x28b2050c7c50492 0x25bc287821f1ab2))))) (q (q (q (q (w 0x27e418a803b0dca 0x30a41358da31a4e 0xab6147888e8077 0x8b418d821f0dc9) (w 0x43608681268563 0x380c04c8379175d 0xc6c7f3862d00a6 0x6c38d40538632)) (q (w 0x3b2c4b78749095a 0x2663d4826b0892 0x157c28090e10561 0x2ec3bf8e848563) (w 0x95c30181370326 0x2ee761826b0d3e 0xa3c3708ad7108d 0x7b4171863306f2))) (q (q (w 0x12a42568a1b069a 0x1a142af852703aa 0x2a4c03c8127019a 0x18247f94137827e) (w 0x1a1c38980a10986 0x28661483490ab6 0x64e36f85e90dc9 0x158c27c84ff0141)) (q (w 0x286667884b09ee 0x754254834d11b1 0x49c06681370142 0x2a4c41f883b00f2) (w 0x28611e813f0356 0xf32093c6850559 0x97c197882f0dea 0x15c01b85a9024e)))) (q (q (q (w 0x122c063839b07c6 0x350474c84a9183a 0x4fc085810d019a 0x158441d852d0a46) (w 0x42411e80a10abe 0xa3c4234037907e 0x20ec3428101054e 0x26201bc23d006e)) (q (w 0x213418a803b0abe 0xdc08481ab097a 0x20f414c82b08077 0x8f401d883f0ac6) (w 0x14a02bc109006e 0x1b74293852d0ac2 0x8f402b8099107e 0x12f408480370076))) (q (q (w 0x1594236883e806f 0xdc44208057006e 0x129c0ec84aa806f 0xe7c02d8bad0802) (w 0x2f141ee83e50816 0x163401783770732 0x13e4273402f8b1e 0x1a7c62182cf0a4e)) (q (w 0xdf42fa8bc1175a 0x169c0db83e506f2 0x17b4017857d19aa 0x3b4576838d1fce) (w 0xbe236803f0c06 0x1a5c2368c931cbd 0x6b44fb8a4f0077 0x199c017403f8a02)))))) (q (q (q (q (q (w 0xfc425402f8d5e 0x1a1c1b78847005e 0x6ac01b883f109a 0x36bc17f8934805f) (w 0x9a40dc8a4c80a7 0x50c128864280af 0x11f4300875d00b2 0x149c6318ec70f1e)) (q (w 0x293c2b5856508f2 0x28623685810b32 0x13e427f81d917c5 0x36bc30480a11c1e) (w 0xfc202846d1f12 0x28625e8681107a 0x23fc42583050a11 0x101440e80a10202))) (q (q (w 0x213401f883b0d02 0x20fc0d58037005e 0x157c0f58e0e805f 0x57c103403f8a5a) (w 0x28b44d6830f019e 0x17b436882e11f76 0x11b4128862f1b82 0x140427b90ef1196)) (q (w 0x156c34383490e26 0x432c2b183e28143 0x6d40d98f7d06b2 0x27e401f8d271a72) (w 0x12f40508af7062a 0x2f02050c4ff0356 0x2844576862f087a 0xa7474581b50366)))) (q (q (q (w 0x3704516894b045a 0x2eb44b8410988da 0xc646178f470892 0x9ac11682b10d3e) (w 0x13fc27c850121de 0x61c01e410d95ee 0x380c707815f0e52 0x1d8201ec4ff09f2)) (q (w 0xf940a180590f3e 0x11bc01e845f18da 0x434067896f094a 0xde4084403da1de) (w 0x11b42b284ad1a36 0x3b1c16184788213 0x1ea4084896f0dba 0x11b42b28527149e))) (q (q (w 0x27dc5fc803a8213 0x289a01dca4f0212 0x2bdc18a8d390892 0x2134050803c8213) (w 0xdc01781ab097a 0x1ea4084803a807b 0x12f401e884d21de 0x20fc01b802f0356)) (q (w 0x182c11f8aec805f 0xe00182328077 0x1d9c25085fd19e5 0x23c414185350df2) (w 0xf632f86771602 0x3442050c44f1091 0x16ca086c4f712ce 0x314c51041278cc2))))) (q (q (q (q (w 0x57e0148848826f 0x436424810d1081 0x111a0c3c5c71b79 0x37ac080844d0cb6) (w 0x20fa0dbc6610cee 0x21340c38dd31c7a 0x4342518665007a 0x2124050834909ee)) (q (w 0xcd415a403d82be 0x80c2a0857111ce 0x29dc2b8410d8dfe 0x2c04006810482bf) (w 0x1554044400d8cee 0x416580810c8113 0x652086cdd31075 0x374c43e81878202))) (q (q (w 0x180c2a1815e8373 0x19dc38286890b82 0x344f880ac82bf 0x4346c78101061a) (w 0x211427b815f1096 0x4144268b01108e 0xf422784f7108a 0x1404449403d9092)) (q (w 0x22a2082c889111a 0x22ba0afc8c30a02 0x741c141d591ae 0x14e429f81a8803b) (w 0x3c6fc81ca8353 0xf1c54385b70782 0x1a142c0819f06fe 0xf441e41cb86ca)))) (q (q (q (w 0x27fa01ec8490082 0x76618d82191d86 0x7ae17382ef0f09 0x375a116cdc50811) (w 0x3264063865b0252 0x164456385fe818f 0x2bb2094c36700ee 0x153425842338c06)) (q (w 0x31c09d425f8642 0x36606c84f2818f 0x9a607d83331556 0xa0e1c38a190f45) (w 0xa0a147cafb001d 0x5bc2c8428386ce 0x3864063416f83fe 0x1a14080897f029a))) (q (q (w 0x31e70f8c991e22 0x94c11942998a86 0x94e24085788467 0x6a2093c6ff024d) (w 0x15420d4c53f1532 0x330c2a842a7861a 0xc3441280fb0292 0x356a119cf470466)) (q (w 0x8ca156c00f01fe 0x21d2119c88f08da 0x223c1198187830e 0x10458084bb112a) (w 0xa46de884c8467 0x8ce58084bb0466 0x22e444681b9117d 0x2c0425d80410466))))))) (q (q (q (w 0x150c0a685508373 0xac6186823381f6 0x61c44782b39e8e 0x61e0208b01111e) (w 0x225215ac7e50ff9 0x2c0425d8041030e 0x1c140a682b4830f 0x2c041598028856b)) (q (w 0xad2159c8490142 0x2a2215acd4b07f2 0x2c0414c42c18352 0xb0e17585ba8533) (w 0xb0416188eb051d 0x22140808ca91096 0xfe407a82b3056a 0x212405081b9030e))) (w 0x30540524187807a 0x10458086d70976 0x14b 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,8052839589279655969199110295281670),(2,10847144930335655264275),(3,66527433515093),(5,1040451924875976851),(6,1121514516997365801),(8,1148544363044741160),(9,3837359656631307509765),(11,257522661221307970811783872528),(13,37936842579973),(14,1459212463857246245),(16,1581108),(18,66800826099900788803485832),(19,139102516093015),(20,2039910),(21,17114497145),(23,532378297340395715772730220597),(25,100609676443681),(27,64987585124560023427915816),(28,604184864691123533186329649204),(29,572010483889332265),(30,118205553811509),(31,314466089934912500085631131689),(32,2040001),(33,9408879932815282085928),(34,16980582625),(35,9482765999846794633268),(37,1745097),(39,9408879926766961352744),(40,70126183936238790938525736),(41,20937876492328590543127312419338420265),(43,64986515060297305875529779),(46,40545916528959929167993123976415666249),(47,8302025744948517216416),(48,31435465893736024822325253),(49,9408979022453115904150),(50,55313042283371141907800137),(51,1044926384022028328),(53,1148557008301646025),(54,633893310382394418244058882081),(55,309512818251381413798393987076),(56,923348437818286213),(57,9195003944),(59,110512730841128),(60,9731907624),(62,13490004008),(63,7379346223155702169641),(64,118207433285765),(65,468417796855111687),(66,68009715026025071334457476),(67,378322711207911430),(68,9408875423715948757033),(69,139103321989175),(70,9445746398265291145376),(72,9298199461225191342120),(73,9187334333252005560372),(74,549707644132965457773498335366),(75,8522958762590473715752),(76,3394588265863916740661),(77,20937876492335541792812127441509515284),(78,134151425646644),(79,1098981675722113076),(80,14429388840),(82,77078208447365192587075625),(83,1139528367697559616),(84,8486470664937690087607),(85,1108003719121780868),(86,855784545252982930),(89,76775866388575340004229286),(90,378347999841009668),(91,1139528365683712054),(92,2576175541246799644063888457408521),(93,1416238893689845902305795387627835753958137862),(94,16979255381),(95,127008023060520),(97,1148544363515273416),(98,117112150016204),(99,69521536662591675043340329),(100,14161494171),(101,544992185599828009),(105,126457259958377),(107,1108019661033857076),(108,117107988701224),(109,4686036011203013828663),(110,10000310324),(111,14430150789),(112,14295408692),(113,76775940166527386445865045),(114,954845044417790005),(118,56630217924649),(119,2089301140554951161867718759923752),(120,1148544911525994536),(121,309514329482582530414248108072),(122,136903627702419),(123,9195020328),(126,1148524020133584936),(129,135254830145683),(130,9298167936027263213632),(132,38385793097221177853755396),(134,6715186856612164182057),(135,9445746397715870892192),(136,959349742952816692),(137,2535516627412766051632631347560452),(144,85233956170207278378991634),(145,2535600808243201868481404690931753),(146,9076694405056833142919),(147,1148554810687758376),(148,76169853812634999751483432),(149,999917325514866823),(150,9039940546092196282568),(151,468430992605634639),(153,16712015912),(155,1107986125325435030),(156,67103426624814251081130126),(158,591804860204249767501827850386),(160,77077507502610099444383785),(163,1315075283132653589),(167,1139534415010627648),(168,123709823770769),(169,4612158949720280539189),(170,2535600808243201823435512678260772),(173,100059853537332),(175,9298194957618987671645),(178,1108003718585311284),(179,103366374359080),(180,19647369106217581253271556),(181,77077212323132438330400809),(182,9408879926766491590696),(183,1044942877300424744),(184,103363018915880),(185,1744968),(186,11074052136),(187,11611185204),(188,73752813807614341028053125),(189,11074052148),(190,572013784035155990),(193,391858251249393671),(195,9371914373323553316917),(197,1819489987813892140),(199,468422194901426183),(200,1144040762611867735),(201,38387453479834795056046100),(202,7932924192898811756647),(203,100617059360808),(204,96218475716648),(205,127005338427432),(206,100616522227752),(207,127005875298344),(208,562980193548214313),(209,7342272572326658105385),(210,2576175541247685173355517024067628),(211,14610384309663539208224),(212,1013432526336352469),(213,17114521721),(214,563003285439995957),(215,118210990448680),(216,38388007003778938716217399),(219,140204444410039),(221,2662677),(222,118211795853364),(224,21104029974474172029588672571012210732),(225,9076847523594329309224),(226,1099006411377377320),(227,138552760303688),(228,792724804889280552),(229,1144041313375019048),(230,8560081975006121230376),(231,11419141319247665362417425343140066602664186945573),(232,1044931881714384936),(233,1044931881580167208),(234,9372081013107238641757),(235,117110202761270),(236,38387453524879037801316399),(237,170161289798683111605307271473108932173861),(239,232759024621528841368037801988),(240,140200686051475),(242,981901830849675412),(245,1783494176009527342),(247,13490077833),(249,1099005867595374765),(250,495453137977983021),(251,9408807808693273288745),(252,540389169967507584135376930194336426295300),(254,105561505374261),(255,1067480666646577192),(256,70126220505419381507285014),(257,140204444491995),(258,7896161326732369788982),(259,17281444704722641977908873823422398468),(260,118210453495860),(261,4464440855001540378631),(262,1108003718115483700),(263,69519949814694492651462710),(264,37780961243521341462839300),(265,9408965499556786987158),(266,1318928),(268,30239925592079),(270,38388006873149258003284014),(271,61026586763311),(274,12819341489),(275,4575283467173465800748),(277,136903493345332),(278,1108003719659225238),(279,1144041313375166610),(280,67103315809224227145515142),(281,1035951623783383230),(282,2089303612808252278287980057387012),(283,4686036001857164935245),(285,571992889958408224),(286,14429438073),(289,14610109568643242491937),(290,25389729855899471699959829),(291,136354877743177),(292,633901772789241136821928697889),(293,14905261980171404451857),(294,69825297129519),(295,36573806365385931802943496),(297,9445746397715870515345),(299,69826370822199),(300,106114751782952),(301,37782363308647188701167620),(302,106114751766568),(303,76473561106154194260869326),(304,66526292647977),(305,106114751537192),(306,16712122408),(307,562979093835259945),(308,118211795755048),(310,14499703821029274386472),(311,1098976176620339252),(312,4686036001855420047430),(314,97926828689894800309157892),(315,12282388532),(316,12550823988),(317,12013690932),(320,314473646016437503046470606892),(321,9445872489158447005736),(322,314463066144443769439700271108),(323,123709756711120),(327,87970997747846),(328,136903492272168),(329,7859051647111944708156),(330,9150598488138068394000),(331,103365100077108),(332,9187491976834438324265),(333,1139537163924963430),(334,57179973853229),(335,9002857882567748780084),(336,7896161336632739307584),(338,127006882062376),(339,69521425950593786372603967),(340,572010484829167648),(342,9076766473647597699204),(344,1035951623783383103),(347,463918595274096659),(348,104465886920854),(349,41875671909497801828624671033093308457),(355,21460573363691889757585447),(356,33539064520726),(357,959348094355800104),(358,3320765255824391282704),(360,32946364855288285513293830),(362,5050896935748333616491927414743092),(363,117112081981492),(365,119859586490514),(367,68727664451629),(374,1842040971433844782),(376,37782953514402599168942084),(377,572013781216206870),(378,77380661398322226495414472),(379,4575067281746565644332),(381,2007092),(382,120960574742580),(385,4686036005705858367546),(387,139100905906228),(388,1148541614333370551),(398,314474552378742799696000426028),(400,139103053717710),(404,9408911450314413629510),(405,8302025743297101955217),(414,17114325164),(415,572025879065714767),(418,2576175536109233895133781820915756),(419,13490192436),(425,270246217769164845),(426,215419098289421144135301373970),(427,139103322169537),(430,1040449725718257799),(431,6752080354657738408023),(432,572013783833567273),(433,12953510054),(434,15638257704),(435,15638011944),(436,128108608430120),(439,1117020816129196073),(442,1044959371517657128),(450,76473745677161777853546548),(452,127008492937348),(453,35738087759892),(457,9445881507353623863456),(470,139103322218702),(471,21103725755664602350500046195415957548),(473,54168150451399864465723891528436350982),(475,1035933475532513344),(476,105558754000960),(479,8560329705973458854023),(481,117110606323764),(482,1139547610023633044),(484,2109610787862814789968349610188870),(485,38552297673994586739378987887391768616),(488,549493036313665555),(491,1787976884513071108),(495,4611978786491718869033),(499,572014334193418278),(501,120960574963764),(505,16979533911),(506,1044945626281066536),(508,1121520016971981000),(511,97926828689898649003040838),(512,224306412503116),(525,16710942784),(526,309514026439367294276205813776),(527,3837359663229853835334),(532,562985691106353193),(533,855784543575113768),(535,16913375373),(538,1013427027099820072),(540,8523219990610918957096),(541,47834259382294),(545,8265109729449528262695),(548,34088551882759),(551,16711868456),(567,3837359656632179826705),(568,486445939260137489),(571,563017579560869933),(576,123709689569425),(577,77078319195390784066453545),(578,1040444227354935432),(580,136903627710516),(588,1139547610023649481),(601,14765695109),(604,17114521798),(605,126457259827241),(607,17114800168),(609,69825498570814),(611,74357498019799896817729576),(614,572024226576769071),(615,4685909891720541708343),(616,122060220711062),(623,118211795263540),(624,77380661434346621575004212),(626,74357424376964631934189702),(628,127007888285736),(629,122060220809399),(630,544979540276224017),(631,4686036001857164992577),(632,75263565330303307421294695),(633,9799016488),(643,1098981675453677620),(645,33249297426088228964261943),(648,9335065932723656401095),(652,574473998380472134501881274390),(653,130857387352104),(655,139653480636617),(665,29017724939481407440912404),(667,4649007398023202455628),(669,905305994916528168),(670,1153045214363558048),(679,1153061708849963198),(680,69521425950593788385951894),(681,7932775561465181298750),(683,9408771827179080302737),(686,4361032538128893993128264437407782),(699,11946467380),(703,88859811125191751070040070),(705,70126183859667699789512744),(706,16711606312),(707,9076757451601110794292),(708,9298194958170220077161),(715,2576009637332894140240437096529924),(717,38388006931717495716503634),(718,436900845800923153),(719,1148518521837371432),(721,391843407506776071),(725,468430990793498671),(734,15100706948),(738,824228557777330246),(747,572013783363952702),(749,2576175541247426918938485090345004),(750,463906499438387236),(751,436899746289295377),(752,110513872101416),(754,127006546518056),(755,4058752127206357917737),(757,309511305987302251089151295506),(761,118210453495986),(763,572025876515315765),(765,14905541237433698803765),(776,117111747141780),(778,7896161332229927927872),(780,117111478739104),(783,807168341448901064183173947460),(784,68723436593172),(788,9298113876332685008950),(818,138552692973661),(820,1144053407936053374),(841,572017630178107414),(848,468425493705203782),(849,628943665476795075799815036981),(851,7896161326732369723446),(852,15053106167432971141196),(863,122060220711091),(865,1139528367697477686),(868,1139528367697166352),(870,9150683996048519929873),(871,11073388584),(877,123708548120628),(884,572013784035156041),(911,218254266122244),(913,213858904293420),(914,222652312633348),(915,3318039),(917,1040432131183337622),(922,9933299764),(923,1013423728363749521),(930,215426956676192526798804000789),(933,3252503),(935,572013783632502857),(938,1139533865389334624),(940,3318043),(941,563017027993190445),(945,9335070434673411792948),(946,3318049),(947,140202699579596),(950,3252517),(954,468412297619251205),(956,3252519),(957,1135037411715752108),(962,217707194990636),(963,4021822604766240997454),(964,222105241501740),(965,224854020571180),(966,15503646772),(968,216060075294796),(969,36573806401422976568713257),(970,70126220505421030774784055),(971,906210193905181372408134221865),(972,139646366089276),(976,572014334193680454),(980,50583239565331),(981,1121499673590276148),(983,3219781),(984,3252549),(986,1139534964834541732),(990,3252551),(992,3318087),(994,222657145061452),(995,26643054691),(996,217709342736460),(997,27381252195),(1001,968378385771675814),(1002,15100993684),(1004,563017027187785773),(1006,68725181620297),(1007,15100813376),(1008,140204444147890),(1011,572025876515373109),(1012,1153060604707446836),(1014,1819524076835184693),(1015,57179973722149),(1017,3187055),(1018,572025876515356727),(1022,15101255878),(1024,4612235514761699729416),(1025,87970996723721),(1028,73753035303666608331997317),(1029,1148555359436914863),(1031,7859195771097120219196),(1033,138542827675701),(1035,117111142457365),(1037,139102583955577),(1040,436899747497435209),(1046,15101190279),(1064,67625804152854),(1066,572025879132758064),(1070,123703179010133),(1077,9799082121),(1080,8560302672830822645896),(1081,436884902009708561),(1123,28412966872745219692077060),(1126,463922444504809545),(1128,1035927977974374454),(1129,69827377741886),(1130,51682885672982),(1134,3837386676579804192790),(1135,463922444504735766),(1136,113260906021007),(1137,1071984270166614182),(1138,69827176489022),(1140,9371513496330056687701),(1143,34088551882774),(1145,1153058410180812852),(1148,17114521810),(1150,1237124),(1152,572013783833829449),(1153,15100723336),(1154,563003284903239712),(1155,17114259508),(1158,1157562001888608320),(1159,110510851891223),(1161,140202833838273),(1164,544996034964226096),(1165,82472499675200),(1167,140200014823574),(1168,140200014921878),(1169,495453137709432877),(1172,562985691240636452),(1173,7084351447509968093238),(1174,127008023060627),(1175,124807321936022),(1176,135255031472338),(1178,562985691710398505),(1181,8560329705974398599375),(1189,30240126828564),(1191,38083524775852071021019158),(1194,628949711434202874278854492320),(1195,572023680042401840),(1196,3320765255823988736044),(1197,140754200461527),(1198,140754200461495),(1201,66527366406229),(1207,3173222820734921252885),(1208,36876001039406278252265522),(1209,38085258954455229361668140),(1210,1044947826982305928),(1213,954851638131720256),(1215,1108009218089869462),(1216,1639378441399410732),(1219,7010483406423381401742),(1223,140204444647617),(1224,140754602959056),(1226,12282159236),(1227,48362567474397202530770982),(1229,110510986133649),(1230,35738288988192),(1231,123709488218312),(1232,110513871831185),(1233,69827377725500),(1234,1135017065582633065),(1235,571992890495352870),(1236,16712122600),(1238,32989040255012),(1241,563000534983155732),(1242,1134989024076161077),(1244,53332622778400),(1245,563003284634574889),(1246,38387195238940657437827113),(1247,34088551882790),(1251,2140029502323630850052),(1252,3320792278522472734724),(1253,9298258019017209512132),(1254,1008928926104912016),(1255,139100905914420),(1260,727940178971566247381821734952),(1261,123709353992340),(1262,572010484829167686),(1263,12282232968),(1266,3099323250600973582342),(1268,117112082825268),(1269,631423173033954123608812273836),(1270,116556621946973),(1272,1319008),(1274,118211795779636),(1275,69827377856604),(1276,571992890495377446),(1277,53332622934089),(1280,119861063303365),(1281,35738154770464),(1283,53332488560672),(1284,562985691710398496),(1287,328798509677723656),(1289,30240126844950),(1290,68727664549933),(1301,14905541204447678767136),(1302,32989040254996),(1303,562985691240636436),(1304,117112150016197),(1305,563003285440110624),(1309,68725651431484),(1314,109960827248721),(1316,38387453493360987906490416),(1321,314474552378625695109095997484),(1323,9372085527150213128245),(1325,68010009948727726712479785),(1326,2287643987311497232388),(1329,391851654649405462),(1332,1148555359906676919),(1334,17114587340),(1335,136354543091924),(1338,1148553160883421371),(1341,136905708339413),(1342,9113736524087724113972),(1345,127008023134343),(1346,999887088206897294),(1348,122060220833975),(1350,1040453574143393942),(1352,53332421566486),(1353,79171347292193),(1355,8322211925),(1358,124807187562548),(1359,124805576818740),(1362,1013430876867526816),(1363,8302025743298712887456),(1365,14429986964),(1367,17181909193),(1369,4685909879623900274705),(1372,14295408774),(1374,69827176489054),(1376,69825095983126),(1378,4685941425712683999273),(1381,139104932864215),(1386,105562780344361),(1387,38387490413869084560539692),(1388,3837386689776091471910),(1390,51682885427219),(1391,4058752127206894788649),(1392,572013782222954537),(1393,609136927743726177906211422358),(1395,16712007863),(1396,463922444504735795),(1398,495449290224042025),(1400,69827377872990),(1401,1153045214095081632),(1403,571987392802971689),(1405,10738647173),(1406,1139547059529613432),(1408,2040039),(1409,468414497984487432),(1410,12282011700),(1413,9224480049370997866674),(1414,1040435979809603759),(1415,459421591710056492),(1417,1819489987679658030),(1419,990909025003536436),(1420,1035937873579024425),(1421,623995532835135325159973953700),(1422,1035945576267300947),(1425,69827377815646),(1427,1139542110049198132),(1428,9076811512392784724113),(1434,563009333223759925),(1437,463918595878494230),(1440,609136020496080754006671147156),(1442,572014334193565744),(1443,9298194951023394496617),(1444,563000534983155748),(1445,8486403093895547002934),(1448,468396903785209861),(1450,4612176960270029504558),(1451,1013431976714641553),(1453,1044962119425335471),(1454,109959283662933),(1456,1139534415213010996),(1457,572025875844210733),(1462,9150598488138068787264),(1464,47832917008403),(1470,1148524020133937302),(1474,1139537157682937943),(1476,69827377872958),(1477,17181909207),(1480,27203967239142594794635270),(1481,1121500773102043188),(1483,4685936913317500477481),(1484,69827176153135),(1485,572013783833649207),(1487,69827377619015),(1492,38387232159454252388393015),(1495,468427692459982856),(1498,9445881522749001416894),(1500,69825498669118),(1501,224306882363473),(1503,168797335660611563254209177688466352390150),(1504,4575283472122610548780),(1507,572010485097603104),(1508,1153061706366836799),(1509,572013781887410217),(1510,4464575975085928947734),(1515,3837386691973973729321),(1519,4685941425714831745062),(1520,130299510718544),(1525,100616321007668),(1529,9482761497898582278336),(1530,563009331411722260),(1531,14430101702),(1532,68725651234869),(1535,14429642884),(1537,563000536124137532),(1539,123709756710964),(1540,120960709206068),(1543,55313042188794999574552649),(1545,68725651284027),(1547,137999716352052),(1548,3837386691975785865248),(1549,116009483796532),(1561,468400752277233669),(1562,118210990178356),(1563,1040449725718405270),(1564,122604070346814),(1565,140202833797267),(1566,572025878663061551),(1568,118203875909655),(1572,7010614031154278482062),(1573,1040455223410811063),(1574,4648863265240792809516),(1580,549710361891531115279700910121),(1582,887284450118410310),(1584,1824027674583752780),(1585,1783495277937418316),(1586,1004420927826411592),(1587,15100723209),(1588,14967038156),(1589,140202162446514),(1592,135800693096500),(1593,563017030140936269),(1599,1040453574143320214),(1603,463906499438460975),(1606,562993938785738793),(1608,553996086185402441),(1610,53332488675407),(1612,126457260597391),(1615,4058752127208774164559),(1618,4464575966839121977352),(1621,1139534415078654100),(1622,110511657246852),(1625,53332153114644),(1626,136904298913985),(1627,17114800353),(1629,314474552489441285133971152949),(1634,16712122569),(1637,74357424376962982666748038),(1639,4686035998007666155573),(1640,1187975),(1641,4685941425712012869679),(1643,69825901346878),(1647,10738630791),(1648,9076694401208206639236),(1649,27203708975713965157310508),(1651,135805256892580),(1652,572013781216280623),(1655,453124442385452955703035224137),(1656,100617327526020),(1659,136901480038575),(1660,9371959417022582866041),(1662,82473305383045),(1663,1108003720128938134),(1665,123709421158521),(1666,104465886683271),(1668,8486515701484524347494),(1669,16980582526),(1670,69824827482185),(1671,1139537163924217958),(1673,8818012098225100103718),(1674,869299194305134737),(1675,314474553005990655443782287404),(1676,16980295892),(1677,52232909922324),(1679,100616052572305),(1681,13490380945),(1682,463901001544704022),(1683,38386567995586860485615652),(1684,274853519207739438184538759212),(1685,15503990999),(1686,549493036112338997),(1687,140754200477748),(1688,468430989786751023),(1691,9445746393866841940128),(1693,37782326343120140485443588),(1696,116558232870965),(1703,14430101705),(1706,1139534415078768788),(1709,1108003719927685270),(1711,9445867996554674692256),(1712,140754200223796),(1713,563000535318700052),(1714,1098995421161300116),(1715,135802303840308),(1716,4686035998007800373303),(1718,1013431975908999261),(1719,572024229798092855),(1722,1121518367436087431),(1723,572025879065534519),(1725,7859195749650737307698),(1730,138003609215111),(1732,123709488177287),(1735,69827377815614),(1738,17114833145),(1740,463918595878346759),(1742,571992890830938160),(1743,1153061706366836926),(1746,571992890495377430),(1747,2576135918400793430707230954848276),(1749,9002556100704676945937),(1752,562985691106394148),(1758,38387232159455900716245033),(1760,4464472384048028049449),(1762,135254628819094),(1765,53330676531217),(1769,4685936901221664596009),(1779,13221675141),(1781,16711753911),(1787,2089249138005804045390101610545156),(1788,139654017433777),(1793,38386715538020300621275180),(1794,572016533216559145),(1801,77380587633871626241040558),(1802,12752183462),(1803,927845989125062799),(1804,67103426629303556386209934),(1805,563017029805056045),(1807,122060220711095),(1810,563000534513369133),(1811,8486074266796889120809),(1815,572025879065796695),(1822,16711753782),(1833,1148554810553598177),(1836,572025879535558743),(1837,563003285574426644),(1839,563003286044188745),(1853,114905475432480),(1857,968379483134885942),(1863,4058752127208774099017),(1864,40545916528959928319303275651009159238),(1871,118207634522244),(1873,4649011904371877331020),(1891,37480759160173565156376652),(1893,10256777048639016419346),(1894,122060220457095),(1895,122060220211335),(1896,127008694263955),(1901,38386900045993434027507756),(1911,30829305680793252013326340),(1915,9298059812248247607377),(1916,27203967239144242988359686),(1925,3837359664329499680836),(1928,122060220588179),(1930,3542193746401240399948),(1932,18135842874295424141901830),(1938,234199826416320516),(1939,1783478785128718412),(1945,10738630679),(1946,68723436593188),(1950,572025878663061566),(1951,963883583378350217),(1956,3837386668332997222408),(1958,16711868617),(1960,463901001746030614),(1965,30830486416546749686530052),(1971,572008833883758630),(1974,15100993672),(1977,38387232159450402621153321),(1980,562985691710398512),(1981,17114259622),(1982,1842007985816510510),(1983,240188478282967622498522669102),(1984,4685936917166730846270),(1986,123709488275639),(1988,486445939729899561),(1997,1035941177416278183),(2000,69827377856572),(2002,50583374045252),(2008,572010485164728393),(2011,117107921231941),(2013,35738289143849),(2018,34088820334630),(2019,572024229798355023),(2020,3099395315889243996164),(2023,69826370871355),(2026,3837206520499544596488),(2033,68723839320109),(2040,30829748429675369062522886),(2049,572014334193483838),(2056,4685968447862754492454),(2063,468430991934283783),(2070,563017030140862524),(2074,1139540463667921060),(2077,807168341448865030987638505513),(2079,319784162389303300),(2099,3136266277794537988117),(2118,572024230267854903),(2133,243207025671061508),(2139,292763115857453076),(2151,127005875339414),(2160,69825297080375),(2167,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613628 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10405281b710e9 0x211c25d81f6814b 0x22441d41b99602 0x2940dc85df042a) (w 0x6dc43e40899602 0x256a044c1b90112 0x2242a086ff05ea 0x212401e81871602)) (q (w 0x3344147403d8142 0x226a044ca450292 0x4045a280890532 0x3d44518dd310ee) (w 0x944580889d0976 0x5aa044c041110e 0x2c0444e84bb18ca 0x2240db88770dae))) (q (q (w 0xf642480a1007a 0x149c6308bbb046d 0x21247a6803c8113 0x3ec0ca884c807b) (w 0x77430b83ca8143 0x1a0c0cf80b30b6e 0x33c2052c58106ca 0xcb412c8b0d00ee)) (q (w 0xda42c083bf0166 0x1aea03bc683033e 0x5ae34b89a30f0e 0x195409ec13d14d1) (w 0xd0c15e827f04fa 0x247c0cb819f0cfe 0xf5c52e418781f2 0x2824125835a832b)))) (q (q (q (w 0x14a429287c505d6 0x334455c811e8373 0x8de381839283ef 0x5343ea80d913bd) (w 0x5be1b3816e8497 0x4a2147c07d1ed9 0xd9c1c7817510e2 0x8e011880e8253)) (q (w 0x12d214cc5cd1e91 0x261c05640c5818a 0x3e419781191c2e 0x210c0c888448567) (w 0x646424803d1602 0x7da15ac8491b2a 0x85440e81f780f2 0x212c33285030372))) (q (q (w 0x281c2b48041107a 0x212c0fe8a0308da 0x3be20dcc041107a 0x14942948d9906f2) (w 0x27ec2468fa51ac6 0x28b215ec9ed1082 0x349414c80e71006 0x2a4c15e81f704a2)) (q (w 0x211c13581b9027e 0x1040fe883d1602 0x84c09e41b99096 0x3e432a827d04fe) (w 0x2c0429187e10686 0x347c6688ab8827b 0x19944dc813f1526 0x6e441d813d13f6))))) (q (q (q (q (w 0xf44218041107a 0x20fc15a81911092 0xaac66b413d908a 0x22520bec17d17be) (w 0x12c42041918082 0x6e601e8843152e 0x20f46bb84bf1099 0x7de58088470082)) (q (w 0x20f40dc82eb1406 0x212471e88490082 0x243c7a841fd827a 0xbac0fb8a2d019a) (w 0x2a4c691883b0372 0x211c0fe8041107a 0x211409e88491602 0x6e60208848827b))) (q (q (w 0x121a093c673024d 0x1041dc41f78902 0x11442540418946 0x2132022c13d1092) (w 0x2c044238d77024e 0x6e441e85851076 0x357c08741279092 0x80c37f814d0a92)) (q (w 0x49c022410f909a 0x2f2449a4127827a 0x3344ed89910812 0x213451786ff0406) (w 0x2c04423883b021a 0x1140dc8127107a 0x1f520fec849027a 0xc344ef8d051572)))) (q (q (q (w 0x21345018d8f027e 0x211c41e82eb196e 0x4f40dc81fd1602 0x7f64248127008a) (w 0x2c04423810d021d 0x14bc5aa8e04821f 0x363c18b83111a1a 0x2572101c2511202)) (q (w 0x43c101884d0dfe 0x43e3578b01108e 0x394c4268deb0219 0x7f4087883f0bc6) (w 0x20f402281270cc2 0x4f442188470372 0xf64248b01007a 0x1a5c2828edb1579))) (q (q (w 0xabc5488ce2808b 0x9ac10f81d8821b 0x49e2248ff0821f 0x2c8a09ec1e91245) (w 0x14b436f40898112 0x72c05241b98c12 0xbe0178840814b 0x3f545cc41d9807a)) (q (w 0x7479a41e9847e 0x1ec43de87890c3e 0x318c630852b0a02 0x11b448289b90ad6) (w 0x7f668788c2803b 0x2fe2101c81b1095 0x8fe3108213902e 0x18ba15ac4931d45)))))) (q (q (q (q (q (w 0x2fe471285ef0486 0x63c0ef855f1e4e 0x4c0fc87610286 0x26b20efc46d04d6) (w 0x10ec264894f03b6 0x3704089812301d2 0x11b4646826b0026 0x13ec4104113807a)) (q (w 0x1e5c2f7879083b7 0x90e3ae87f30ebe 0x90c1fd839d07fd 0x22b2121c75f0f5e) (w 0xb1c2d342bd829e 0x3de412086230b4a 0xa342f886390136 0x15fc26083e08137))) (q (q (w 0x400d80150c7a 0x252c13582110f8e 0x84651681eb0ef2 0x3b2c24780831c05) (w 0x1f1c1e8863d0b2e 0x252c31081eb0e96 0x9ac34b82df145a 0x90687787dd15ee)) (q (w 0x252c3108123039d 0xf457b8d0d0342 0x3a456089708247 0x17bc0b08285092a) (w 0x1a5c1358fa1135a 0xf41448154839f 0x48e6868123039e 0x20040f48edb14a5)))) (q (q (q (w 0xf434b82df0172 0x1fb43b281448173 0x132415a84ca828b 0x6fc10583d92156) (w 0x31342308469042e 0x30cc49a842900a6 0x22920aac03d04a2 0x6fe01e88a7006e)) (q (w 0x73e46281ab1165 0x7a643d81ab1109 0x85e44a81ab1115 0xa1645881ab117d) (w 0x220a144c23d1085 0x7b44a540b7816e 0xc544b741ed945a 0xba41a98d9c856b))) (q (q (w 0x3cd412282ae8583 0x3b2a122c26b0632 0x21a001c76d0006 0x28bc4d68449056a) (w 0xad617583151b4a 0xb0e01e85c90bb5 0x96c74784411199 0x1f640b186310c66)) (q (w 0x7b44d680e91c4a 0xf42e4826b203e 0x1a841e4416385de 0xe8c46f8b3b1476) (w 0x7b601e85c9000e 0xa3412dc3c915d1 0x172400383a31366 0x96c5a442c7807a))))) (q (q (q (q (w 0x1c1d180871e32 0xb1c058803d0b92 0x300c1ee42cf83da 0x5aa169c4670a06) (w 0x1724003833f0e9e 0x1f620b5c2eb007a 0xe8c135816310a2 0x26b40a38a2c82c7)) (q (w 0x26fc2248eee828f 0xb9e15e88a685bb 0x49e18a812713f1 0xba61b285812069) (w 0x225a177c2a510f1 0x19a217ac899152e 0x18c464f42f98056 0xc5484683af0dca))) (q (q (w 0x183c0c2901085ff 0xc0c1a289f6830b 0xc065c488d31772 0xc1644c81ab1145) (w 0x22218fc02b115d 0x1aa2044c03d0b86 0x11dc70d43238a06 0x8be768822e864b)) (q (w 0xbac5fa838b0135 0xb7a04dc03d0b86 0xbfa133c2670c6a 0x12342cd42df8582) (w 0x2a5c193c00705ff 0x3d446208ade865b 0x67c70a433386c2 0x17dc3f3887b061a)))) (q (q (q (w 0x34ac42143359166 0x14ea19dc845108e 0x2d6c0e8433f995a 0xa9405984531e7e) (w 0xd94341819f0a36 0x4720e8c04f0b02 0x23f406cc11901b2 0x2114274814d054b)) (q (w 0x7446fc83f48683 0xbbc0cf851b08a6 0xf401583650d4e 0x295c3f3884a85df) (w 0xbbc01588af062a 0x211401e885d0682 0xcfa1a2c33b097a 0x3f22094c07d0252))) (q (q (w 0xa54581818f0036 0x1a1c02a80791002 0xac4578697097a 0x63e01e85cf10ba) (w 0x454073851911dd 0x8440d880cd031e 0x9b43bb80050b9e 0x4a444b8b63099a)) (q (w 0x53c173897b0d2e 0xac45782ef068a 0x217425e83650682 0x1601e833b108a) (w 0x211425e824b1a11 0x45601e833b000a 0x35ec06683970b79 0x45443f826b145e))))))) (q (q (q (q (q (q (w 0x1468481fd05d6 0xcec42284bd007a 0x53e21a82a4822b 0x454447818f82b2) (w 0x12f442280051a12 0x1022002c03d0676 0x3c55c800b1aca 0x210c24b893b1506)) (q (w 0x19b4274858106ca 0x12f40e8883a8017 0x3dec426400b8016 0x2e025800a822b) (w 0x269423687ef0e89 0xa3414580f31142 0x128c409803d04d6 0x9c2cc80050016))) (q (q (w 0x3cc00241b1807a 0xf40d8828883a3 0xa2c043828c8363 0x9b6101803c8423) (w 0x9b414ac4971519 0x49c10d86e50a46 0x269c224821105c6 0x166447780e70582)) (q (w 0x2c18a826b0946 0x12c0d8800b0bee 0x6c6144803c8017 0x6c4136c4bd0405) (w 0x7e40d342a5807a 0x142e7846d03be 0x3ac10841a7807a 0x6446341df84d6)))) (q (q (q (w 0x7e6135828d0516 0x140d385cf0025 0x2c0d8883f007a 0x12c15285990946) (w 0x22540278874834f 0x13e25e800b034e 0x13c41d816d1099 0x13e02584bd034e)) (q (w 0x85c07881cb116d 0xf40d3804f03d2 0xb844aa404f8016 0x234c0fc814b061a) (w 0x14ac36b855b0d0e 0x128c13680f1807a 0x20f401e8027000a 0x5b62cc800b009e))) (q (q (w 0x13c295843910e9 0x2c0b68599000a 0x1b5c052883a834f 0x12c0d3816d009e) (w 0x2e005883c809f 0x2c02782691085 0x13e2f2887a8017 0x35a444484cf110d)) (q (w 0xf401586a3014b 0x69e19a888a82db 0x14015816d116e 0xd9401e800b0b32) (w 0x4c12682dc82db 0x142958b710b9e 0x25620e5c315007a 0x130c05d84ff021e))))) (q (q (q (q (w 0x6fc04c85cf08da 0x269c2248bb90396 0x19a418a82c11b4a 0xa840b6884b05ea) (w 0x142ad826b0056 0x2ee01e800b0b32 0x43e01e802b0d45 0x1ea40c180d11eb5)) (q (w 0x222c24689dd1966 0x17dc0dc8889020a 0x156c357810f0d2e 0x8e410d8a48820b) (w 0x5741c581cd024e 0x2294693896f0132 0xb044d3879502fe 0x212c0538669062a))) (q (q (w 0xf4c03e8369020a 0xac2cc80050176 0x2ee01e826b0016 0x2ec082c0bf006d) (w 0xf40058599000a 0x43e015884c8177 0x3c2093c00b007a 0xf42cc800516ba)) (q (w 0x49c42186af0176 0x6fe68c884a82db 0x1ba0b6c00b02da 0x3ac659850101a2) (w 0x2ec29580f10402 0x2d8c357816d06d2 0x16640028697099a 0x2c0df8843024e)))) (q (q (q (w 0x2c2cc8005020a 0x54c425406f807a 0x19a444a88b7000e 0x2ee01e802b115e) (w 0x21d4068cccf10f1 0x14ac005806f0872 0x2ec075c599000a 0x69c2cc80050016)) (q (w 0x1664002800b0176 0x177c0a486c88177 0x384c05984f70386 0x1c4c32a86470cb2) (w 0x433c15c82bf03ba 0x29c0cf868301f2 0x2ec42582f5016e 0x156c015806f0d0e))) (q (q (w 0xf40058599000a 0x1a0c07c84c68167 0xac44280bb833e 0x1f401e800b00de) (w 0x212a0a9c0b306d2 0x212c0d3815301d6 0x1b0a075c1530b32 0x1f41b480eb0176)) (q (w 0x2ce005806f0166 0x10e443b86291f61 0x14093852b00de 0x21e205dc00b0b32) (w 0x2cc037800b0bca 0x3ac05e80ba81d7 0x2c01580768177 0x419c46a4077807a)))))) (q (q (q (q (q (w 0x3ae4ee852b1966 0x1405d807710f2 0x2cc037800b0b32 0x1bc059804f024e) (w 0x3ec6a7822c809f 0x2c082804e80df 0x2e01e8599000a 0x13e25180f31079)) (q (w 0x26b41ad81e7028d 0x3c9c200876d1efa 0x9ac643856108ce 0xf2203bc5250a52) (w 0x5c1ee85df0826 0x5a03bc3a300ee 0x228403b859d08da 0x13c5a381fd1126))) (q (q (w 0xf401384a30016 0x87c2d58220802f 0x9ac0c682191a62 0x128c0b18744809f) (w 0x20f441f8929145e 0x3ccc1574077800a 0x8d46fb40b384d6 0x23c1cb80848177)) (q (w 0xa1c25b840900f2 0x117433689db1066 0x2ec0f887ef08e2 0xc3428586010652) (w 0xa344d680190166 0x407c1d1814d1026 0x224c46588a1136a 0x9ac0058077168e)))) (q (q (q (w 0x2114002803d004e 0x2c4234017802e 0x6c52283dc8033 0x253c1b583d704c6) (w 0xd2413582e103d6 0xadc4f2401b8296 0xf42e4901f03be 0x213419b801a80ef)) (q (w 0xe8c027816300ee 0xf425180190b92 0xb144e3401b907e 0x96412e81e30026) (w 0xb844a7836b01d2 0x407c03b834904d6 0xe8c19b814b009e 0x3bdc14e40139196))) (q (q (w 0x1dc170836b04c6 0x22840a583370026 0x6400d8b471196 0xf401384a30016) (w 0x63c4224013802e 0xa2400b80130037 0x7444474013807a 0x4a00bc00b1186)) (q (w 0x5d414940138096 0x9d40dd80d4809f 0xd60588001006a 0xb3c108825b0649) (w 0x7b416982c7006a 0x128c41f80358746 0xf400580d305d6 0x23f203bc83d0032))))) (q (q (q (q (w 0x26c0668119009e 0x1dc422814d05d6 0x13e009883d0032 0x5fc56c8523030d) (w 0xf401388cb022a 0x1e6125884480ef 0x7f405b80771141 0x4c005804f168e)) (q (w 0x13e025803d004e 0x5e2009c0131075 0x167c4978647072e 0x13cc00780f916fa) (w 0x3f40f083311572 0xa240278013109a 0x2d8c0d24013807a 0x39644478875110e))) (q (q (w 0xd443b404f807a 0x35a417580191696 0xf4251800b009e 0x58c16140358026) (w 0x3c5203bc875110e 0x234c20c85310a5e 0xc541758fa11346 0x1403b84a3010b)) (q (w 0x26c0b588768137 0x4c01a800500ee 0x21140a680b2806b 0x26d418a8f810a56) (w 0x7f405b88931142 0x9c009800b006a 0x1d3c3c84035807a 0x183413889d90eee)))) (q (q (q (w 0x2d2c43b8af10746 0xf429580f110fe 0x128c00d809b8016 0xd401e80270026) (w 0x2c62958ba88037 0x52c058814f1089 0x2d1c0fe80b71142 0x4c00580350036)) (q (w 0x48200dc03d004e 0x3f1c68b831d0eb2 0x2b740fc90e10bf6 0x1b8c72c801716c6) (w 0x6a00bc52b0d2e 0x33bc41f401b8096 0x4c00c8079007a 0x1e200cc04b0036))) (q (q (w 0x7f400d8013181e 0x2c01380190b12 0x9c00c81c7007a 0x22ba009c843007a) (w 0x35a4068401981c6 0xbac0ef401b809e 0x1a9c03b885d1b4a 0x6400d8005108a)) (q (w 0x2c00986870022 0xfcc425401b807a 0x34c0034035807a 0x1abc005803d0136) (w 0x2d8c1618896809f 0x1442286a710ba 0x6401a801b009e 0x2c00980110d0e)))))))) (q (q (q (q (q (q (q (w 0x258c4624019807a 0x2c0098011115e 0x17dc4474011807a 0x5c43c401b90fe) (w 0x14ac639801b065a 0x1abc01e80130016 0x2db200bc0110d2e 0x2114353885d010a)) (q (w 0x440098687002e 0x5e00981bf007a 0x60c25382d113ed 0x22a458e815f1cb6) (w 0xf4c009800b10fe 0x6e35780110032 0xf4357832701e1 0xbfc10240358a56))) (q (q (w 0x14ac00d803510f2 0x4400b8013007a 0x21140ac81288037 0xd2400c86af0036) (w 0x170c0be4019802e 0x2a5c05b82e70a56 0x5c1a4801903fa 0x4c005803d0022)) (q (w 0x6607588a8802f 0xf444482ff0c29 0x40b4420401b8a56 0x2c00c801b05d6) (w 0x1a5c00b82a30026 0x5ac44b401b8022 0x211442e8b6d051e 0xf4343801b000a)))) (q (q (q (w 0x6e00880170026 0x5c01ac52b06bd 0x2c0fe8011009f 0x171203bc03d0036) (w 0x2a5c44b83a30b92 0x4400b800b03fa 0xa3c009801b007a 0x6c42580770eaa)) (q (w 0x1200dc017007a 0xa8c009800b0032 0xf2002c011002e 0x660028011009e) (w 0x4400b85c900c9 0x225a002c03d000a 0x5c00980050bc2 0x64422885d0036))) (q (q (w 0xd41734005807a 0xd2400281fd152e 0x4c00b80110036 0x16421803d0016) (w 0xa008c03d047a 0x33a458987850e4e 0x112410882e3108e 0x9ac18a82c11b4a)) (q (w 0x44005883d0946 0xe41d8005097a 0x25bc04c8f7f1459 0x33a416f860d1082) (w 0x12f4135803707a6 0x211c01e8005062a 0xa2441d800b0006 0x20f401e8005097a))))) (q (q (q (q (w 0x334c07788408027 0xcec001826b062a 0x5e00284bd0026 0x208c22e825512ad) (w 0x150c2888b570ae6 0xcec01e87fd029a 0x66002887d097a 0x150c2a8830d0aa5)) (q (w 0x21f400c80fb029a 0xcec00580171106 0x5e00284bd0026 0xfa431f864b1011) (w 0x2a94060897f001e 0x4645ab823100be 0x53407d8d890a22 0x2f8200cc7fd0a86))) (q (q (w 0x11746c286d30c06 0x2a9c2b983cd025a 0x26451684f705c2 0x642a8830d12de) (w 0x1ff407d814d0a86 0x222443a888d1126 0xcec001800b002e 0xa2400284bd0026)) (q (w 0xe00284bd007a 0x1425e82b51075 0x12f41448003107a 0xf2001c03d000a) (w 0x3ba009c00b01a6 0x4c025884119d2 0x1425e831504d6 0x4e001800b108e)))) (q (q (q (w 0x234200bc5c30675 0xc005803d0026 0xc01e800b076e 0x6bc00240038022) (w 0x4413480368023 0x4e01e8003000a 0x6642283571095 0x240c64c8a8509e5)) (q (w 0x1ff455580fb0a86 0x52c002800b108a 0xe00180130022 0x6ac00580a1108d) (w 0x460028003007a 0x36405481311511 0x40401e800b006e 0x5ba005c0050006))) (q (q (w 0x65c09b806f070e 0x1a14005807d098e 0x170400280030202 0x12f401e80170022) (w 0x20f2001c011000a 0x16001883b1c4e 0x2e01e84bd0512 0x3946f38e7b07e1)) (q (w 0x30dc08e813f0236 0x31fc29183bb125a 0x12005c0fb0016 0x1d4034800f125a) (w 0x93c41a40118016 0x4446281e9042e 0x1d4034800f125a 0x12f4005805500f6)))))) (q (q (q (q (q (w 0x2e01e80030356 0x22344fc8dd30885 0x12f4005887d050a 0x852005c03d0006) (w 0x852008c0031566 0x148c00888770b3a 0x2a0c55c82950232 0xf82008c0fb092e)) (q (w 0x15409f85671f6e 0x46c08c85230736 0x2ae4340829519fe 0x221c07d84971506) (w 0xbc00580050022 0x6ac426800b007a 0x492005c845007a 0x2a245a086110262))) (q (q (w 0x371420484e519fe 0x1a1408084971ab6 0x204c336825e8023 0x15c00880cd051a) (w 0x125c6ad8cff1f36 0x2a2429186850202 0x37140f240118096 0x356c008835d1572)) (q (w 0x2c3428101092e 0x119440e4011907a 0x21045e385690f8a 0x266c5498a2b18c2) (w 0x1bc20580030202 0x1e8442340138d0a 0x13ac26a85230736 0x306200bc1010d0a)))) (q (q (q (w 0x2b5c4ac86310326 0xfc27c81850502 0x122c42084a9108e 0x3341c590b7002e) (w 0x1a14037840b0026 0x5e00880030016 0x1c41f88a931cf5 0x1bc00980e5005a)) (q (w 0xeec63f81ef0a46 0x4043428017125a 0x76441e80110016 0x792005c8450022) (w 0x8f401e40119ab6 0x15d2005c00b0027 0xf40d586870e1e 0x34ac00240178a86))) (q (q (w 0x268c42540058016 0x534409801709ee 0x1cac04a40178016 0x8c406382db1896) (w 0x45c095886b03de 0x25fc788814d0006 0x13ac32d80fb0d0a 0x1154470401b8a86)) (q (w 0x8c416d813b0fa6 0x23c1d6402d9e22 0xb41958481004a 0x6c6a080e5003e) (w 0x3c44275897f0cb6 0x5c00286851f0a 0x150c0a680fb0ffa 0xf425e82890016))))) (q (q (q (q (w 0xc01e85d1107a 0x180c1998002800b 0x2e009883b108e 0xeec49681ef0909) (w 0x4e005868100de 0x5e01e85d10005 0x5c00989a10565 0x1407d814b1a9e)) (q (w 0x3ec6e280108027 0x1a0424b8a831572 0x2fda00bc00b0023 0x4c0ec401b8782) (w 0x64002401f802e 0x123c7014019803e 0x1c943e380831a5a 0x33c18c85fb0f0a))) (q (q (w 0x25bc2208532804b 0x1022016c8d31712 0x3ec3408dc50036 0xd669588a6805f) (w 0x1f7412080250059 0x226c57b869721de 0x166400984bd117e 0x7c00c81a1006a)) (q (w 0x6ac001800b002e 0xc645874013807a 0x2bdc34b802d1a5a 0xbc245840b0512) (w 0x68401a80131262 0x12f400b801f0032 0x1a042cc803d0006 0x2b2005c83b0016)))) (q (q (q (w 0x52c19785f304fe 0x17440058101000a 0x80c002c03d0006 0x2efc4a5400b807a) (w 0x438456e8355135a 0x2bdc13585a30a56 0x367c0fb40138006 0xcdc4c8853d0a2a)) (q (w 0x5e38182371226 0x6600282b51115 0x2c00c8d691079 0x40ec20a83e48033) (w 0x6d42648b350822 0x2d4191810d0366 0x1f042948f511426 0x7e404381610f16))) (q (q (w 0x36c4189830f0316 0x6841ef82eb145e 0x7e001826b0b46 0x6c400f81130771) (w 0x2c00184a30032 0xc4427d83028033 0x3cf472c89a31f42 0x6441d401f85d6)) (q (w 0x9600288428033 0x337c08f8023001d 0x5741aa80af13e2 0x26d4189830f135a) (w 0x1abc00183df05d6 0x640058025107a 0x50c00e40199076 0x1e243c587650112))))))) (q (q (q (q (q (q (w 0xb612286208047 0x6e423684ed0045 0x1a5c016804b1132 0xc0d084a315ee) (w 0xd240d88005007a 0x132c5cf8cba8047 0x1c7c5a882ab1522 0xb456e87850bd6)) (q (w 0x68457b8f3d0a56 0xb6001826b0b46 0xb4001811302e5 0x8e25183490046) (w 0x128c0b982c30245 0xbe01280030342 0xbc0ac80171099 0x2c00c8023108a))) (q (q (w 0x31cc166801c802f 0x30f42958e2f0372 0xc0ed82670d2e 0x90c09787908033) (w 0x26e428181430ebe 0x76c236800313f6 0x5e00b883a803b 0x13dc1c881510189)) (q (w 0x18845fc823f019a 0x140df40238cda 0x704696402f802e 0x27dc04487cb0bde) (w 0x14040d687890f16 0x2bdc01781a10d2e 0xac00188a5116e 0x1400b8845040a)))) (q (q (q (w 0x30cc4a5402f807a 0x4c1aa82510212 0x14ac01690e115ba 0xbc13088af15ee) (w 0x8140158003108a 0x340c01e8005002e 0x4e01e8005002e 0x5e6558a311aa9)) (q (w 0x2c17588731039 0xe2a016c003108a 0x11b450080530426 0x19fc2a780f90aae) (w 0x7c025884d107e 0x99c01680130546 0xd2401386870e2a 0x280c09f8935061a))) (q (q (w 0xc01e8025108a 0x26ca00fc00b05d6 0x5542a4845d1ada 0x514011884d00a6) (w 0x19b441f86cd103a 0x99c501813f0096 0x2c175801f0ab6 0xc00982a30d0e)) (q (w 0xa005c03d004a 0x9200fc03d1b56 0x16bc0f940198032 0x1bdc40589eb1a2a) (w 0x195432d827d0282 0xd8c4908523125e 0x19fc198801d01f2 0x7c40e8019109a))))) (q (q (q (q (w 0x4c10180070cda 0xc01281730296 0x20f40028845007a 0x8c05c40198016) (w 0x213433686cd103a 0x20f430c883f0612 0x2c00c87df0406 0x4c15180050d0e)) (q (w 0xf40018025000e 0x940038840800b 0xf42e8803d000a 0x6242ae40038006) (w 0x20ec002c847062a 0xb2c63882ac800f 0x137c24b80e10d9e 0xf04055400b8006))) (q (q (w 0xa22009c6811506 0xa9a003c4bd000e 0x39c2f38523027e 0xbcc30185650ad6) (w 0x221c44a888f08da 0x302427b800710ea 0xc0108b190356 0x22fc5e588b8800f)) (q (w 0x84003888d10fa 0x4c0058b610096 0x137c4258c090642 0x1e00181ab092e) (w 0x1c34281010b0d 0x211a003c00301c2 0x2e25d883f1b7a 0xc6b08677008d)))) (q (q (q (w 0x1e42580071092 0x12cc58b882d002d 0x5e00382028027 0xa4200cc265113d) (w 0x66c471401d8006 0x1b94460860106ca 0x7e29586e9062a 0x8a42c781c50391)) (q (w 0x2ed437b86c5164e 0x1b3c17d833d14da 0x232400189cf060e 0x7e00189cf003e) (w 0x7c45d851707d5 0x1ed400c801d1102 0xa5c6388a9f182e 0x1b3c5f58c1b04de))) (q (q (w 0xc02580e105f6 0x372c39a882e8033 0x760018315137a 0x75a00fc0030455) (w 0x2c0400e801f041e 0xc00c80e11092 0x6468588488033 0x145c00940199086)) (q (w 0xc0708019108a 0x2114374890c8027 0x221c1e288f30836 0x5c42180131122) (w 0x84425804b000e 0x1e00182fb01c2 0xc5434980e70aa5 0x13408d40138c06)))))) (q (q (q (q (q (w 0x7ec00780f70392 0x27a413c830b072e 0xa5c60d826f013a 0x1c35782fb01c2) (w 0x163a00bc0030d9e 0x8400b4019953a 0xb9418140178006 0x2e244fb89a30a4e)) (q (w 0x125c16b831511a6 0x764218003000e 0x223c011c30d0345 0x5241c4855109a2) (w 0x11bc07d882518d2 0x27d40de84df06ee 0x22441dc888b0baa 0x12c00b84a3003a))) (q (q (w 0x3164423401d8006 0x212418a88d30a46 0x5c42180070022 0x5340118550804b) (w 0x6a444780fb09a2 0x22342ea8011180e 0x9444883b91116 0x12c00b84a3003a)) (q (w 0x35a400340118006 0x1744dd8958803b 0x31cc10e84f709f6 0x175479e83190636) (w 0x14ac00e88910772 0x1c34b84a305f6 0x18ba00ec00301c2 0x367403682e516aa)))) (q (q (q (w 0x14bc305825106b2 0x17444698b890a46 0x10cc36b86af0e1e 0x3844ed8c070812) (w 0xc54003801d108a 0x2092011c8490006 0x1c3c2bc86cd08f6 0xee42ea814d0a8e)) (q (w 0x276c20480231122 0x4400e8845180e 0x1abc25182fb01c2 0xc00b86d7000e) (w 0x3f12008c0030042 0x329400a82f102d2 0x9440c485dd01da 0x62c0ca40158006))) (q (q (w 0x2ebc3e487c500b6 0x13dc748401d9e16 0x27242948c95073a 0x3e242f7801d0eea) (w 0x94423681db191a 0x175407084a305f6 0x4400b828902e6 0x20f200ec003000e)) (q (w 0x74011c0030042 0x9609c8736803b 0x39c4e58c5d022d 0x5345eb8bcd0afa) (w 0xbec2cc83a306de 0x20d2013c0030baa 0x1b340a6808d04a6 0x1c35782fb0e1e))))) (q (q (q (q (w 0x3844ed8c070042 0x6044cb402d8006 0xd64531841d01ce 0x5341288fe31f76) (w 0xc34012402f908a 0x23c22d839b005e 0x2074422814d0902 0x19ec30986cd14ea)) (q (w 0x9c423802d0a8a 0x102402586af05f6 0x175460380e113b6 0x744228173000e) (w 0xc00880170512 0x624689845a804b 0x9e25e888f079e 0x1b9c064827b1615))) (q (q (w 0x33f42ab8135001e 0x19ec53a808f01c2 0x27a2016c0030c26 0x23f426483970916) (w 0x116c1cd802d01ce 0x23c41680270c26 0x20940ab84810af2 0x9444a85450d9a)) (q (w 0x276c20481730baa 0xa2400e8845180e 0x84070801105f6 0x212400180170096) (w 0x13dc3cc40119076 0xf0c17082fd0906 0x443c680030d5e 0x460018017000e)))) (q (q (q (w 0x7600187111a5d 0x6f400787671ae9 0x332a012c00301ea 0x125c58084f11d3e) (w 0x940c8841b0cee 0x4402580df000e 0x1abc012801c804f 0x12c33b80df000e)) (q (w 0x7600880270692 0x6a46ba8103001d 0x19dc025801d07f2 0x76008884301be) (w 0x46408f811111f9 0x35a40708845029a 0x96001801d000e 0xb5439a8873104d))) (q (q (w 0x228c070867314f6 0x2372013c0030946 0x154507402d8746 0xc0c480e10236) (w 0x12ec013802d01ce 0x2c0400e80070096 0x1e01280170022 0x21140088cb71099)) (q (w 0x2c044238025000e 0x42003c83b0022 0x15414c40258082 0x38439a811b15aa) (w 0x39c001841b131e 0x943748191005a 0xbec20d80170b8e 0xc0038011003a))))))))) (q (q (q (q (q (q (q (w 0x32dc5708190804f 0x44012841b0746 0x740138845002e 0xc003815b000e) (w 0x2482003c011003e 0xc13b83430126 0x3c03985828023 0x7605189cc802f)) (q (w 0x74c07f83f709a2 0x30d4141801700a2 0x27405f836700fa 0x7e00186cf05f6) (w 0x6644e7809f03c5 0x3dc0e980670fd2 0x66c4e740258006 0x5c039817100ce))) (q (q (w 0xc04e8025001e 0x23946488ec6804b 0x211c23684c30c06 0x20ec18a8bb9107e) (w 0xd9442680071082 0x212c00f80250b82 0x1c4c42186cf05f6 0x7e001855b0692)) (q (w 0x3b341fb89750039 0x5c0e9806700a2 0x2fc1b3807d186a 0xc36782fb013a) (w 0x268c3fa8628803b 0x35bc42340278d5e 0x213434b883b005f 0x1c00f86af0122)))) (q (q (q (w 0xc2ad8843003a 0x740158848803b 0x147c002401d800e 0xac42680070056) (w 0x7e421801d000e 0x9c3ad82e50601 0x174442583150d2e 0x82c7924027800e)) (q (w 0x25cc69481811a76 0x323429b80151a36 0x1f7403084411f12 0x2bb4609846d1cbe) (w 0x22bc0ea830504a2 0x1744015884b004e 0x210200ac003000e 0x40fc6d34027800e))) (q (q (w 0x13dc20f82c900c2 0xa741248bc105ee 0x1abc236803b1f12 0x130c1ac800304a2) (w 0x9c41f82511f76 0x2ee400a855b0e26 0x7400f85d1062a 0x2134003802b0692)) (q (w 0x5641d80070056 0x1b5c28f8bcb1181 0x8c00a8848803b 0x7e0cc8066802b) (w 0x20ea01ac0211121 0x1e545c240379ad2 0x210201dc3151ee6 0xde01b8007152e))))) (q (q (q (q (w 0x212c4b180971189 0xdc17c88af11d2 0xc003802b097a 0x11b414e82f6806f) (w 0x176417a8d9d21c2 0x2e147b3803b0302 0x212c5cd85d104a2 0x12f40038d69062a)) (q (w 0x21e201dc0030a56 0x984457403d84c2 0x5401b803d0076 0x6201bc0070056) (w 0x74c17d81fb03fe 0x2e4200cc0030d9e 0x14a4292805901d2 0x233414c802d1f4a))) (q (q (w 0x174c54b8501091a 0xde01b8848805b 0xdd42c780190ef5 0x9842c086cf00fa) (w 0x2a5c2e080a5076e 0x22240538615112a 0xac25e82fb0042 0x56c00a8003000e)) (q (w 0xdc01a8003006e 0xe414b40158006 0xd6001800705f6 0x267454b844f1085) (w 0x342c00a8027062a 0x331201bc0151096 0x156c01ccaaf17e6 0x5401b86af0692)))) (q (q (q (w 0xec519883e8077 0x210a01bc027006e 0xee0018a970912 0x156c01d86af0071) (w 0xe61a48027002a 0x113c6ca800b1099 0xd2005c0151602 0xee00186cf0266)) (q (w 0x212c54b800b1085 0x78a005c039004e 0x88c024804d1892 0x74c00c8067044a) (w 0xec04e801701ee 0x2c0417d86cf0266 0x660018015027e 0x2bec4358ecf00fd))) (q (q (w 0x1c4407d8555023a 0xd242ad895b01ea 0xb441f403b827e 0x94401d8843108e) (w 0x5458082fb0032 0x2c3578039006e 0x20ec0118003004e 0x56001829e8017)) (q (w 0xbea00cc00301b9 0xc13b40238006 0xde0018176805b 0x141a01cc00302f5) (w 0xc5c9403b8006 0xfe00187aa807b 0x273a020c003120d 0xc6b340478006)))))) (q (q (q (q (q (w 0x12e0018b048093 0x1382026c00314f9 0xc1a3404f8006 0x14e001876280a3) (w 0x82202ac0030f19 0xc1c240578006 0x17600186ce80b3 0xca010c0030041)) (q (w 0xc10640338006 0x186001809c80bf 0x59a033c0030389 0xc06b40698006) (w 0x1c600186da80df 0x242039c0030aed 0xc0b240758006 0xd9c6c480168007))) (q (q (w 0x1de02e802300c2 0x5c02380f7003d 0x1740118061006a 0x12458d8ce6802f) (w 0x4cc4d4864b009a 0x7e02e80070046 0xd9401286c50069 0x96011805d05d2)) (q (w 0x150c4bf80530711 0x6c340858101f6 0xd600380748037 0x2b12024c00b1089) (w 0x34c00940538ba6 0x22ac02488a900ee 0x9203ac007089e 0xaf403a8025845e)))) (q (q (q (w 0x212c02486d7000e 0x1e603b804880eb 0x129a009c013110d 0xde43fb86271302) (w 0x6344ac872308d2 0xf9c319869d073e 0xc540fa88e52006 0x246a03dc60304ae)) (q (w 0x1ec00b806701f6 0x12404580230026 0x1d4425807901a6 0x1b5c01288470016) (w 0x3a009c0491096 0x134435f80ff00e6 0x148c31885a50736 0x19e3018cd70dc2))) (q (q (w 0x8c00b80610b82 0x2b2c03b88c100ba 0x2b2c4488315004a 0x1b5c425808b0026) (w 0x34dc4cf40138092 0x8438787fd029a 0x1a1c35780490dae 0x19a00bc0790026)) (q (w 0x230444f8315048e 0x8422780611122 0x1e400b805d0046 0x5c1178034802f) (w 0x12436b80130d5e 0x296a002c0050027 0x9644780178c06 0x22c00985d1000a))))) (q (q (q (q (w 0x72002c0491096 0x2b2c460401d8932 0x14c00e883e80cf 0x7642580130092) (w 0x19c00e8acb1121 0x14024884b0116 0x1642580490036 0x6e423822f107d)) (q (w 0x402d87750765 0x18f4139801b040e 0x1f2c7c4830309c6 0xb94176806d0f86) (w 0x148c7dd8fe306b2 0x1c3c46988550c16 0x1b5c34385d11712 0xd243578049097a))) (q (q (w 0x4c6b78251062a 0xba000c0050d2e 0x212200dc0050d2e 0x6000801b1602) (w 0x174400080210049 0x221a00dc0490026 0x6c11780010042 0x2ca200ec0490dae)) (q (w 0x1c3c4128af301f6 0x1a1c3408021029a 0x7436686d70d5e 0x8c34385d10036) (w 0x400280490026 0x847a68890800b 0x32d4460401b907e 0x1400d401d911e)))) (q (q (q (w 0x84448401b8002 0x12400b801c804b 0x6c2e980050002 0x401240138026) (w 0x600280131602 0x29ba002c07d00e1 0x4e0248001000e 0x5e34b8d6f0052)) (q (w 0x20fc024814d00a1 0x36c01a8d088037 0x12400383f31096 0x4421801b07a6) (w 0x230418a85d6803b 0x2bf401080351122 0x40038843003a 0x26a200ec01b07a6))) (q (q (w 0x17400e8133009a 0x7600d83d3000e 0x2a5c15e80530535 0x4c4218b011096) (w 0x124000801b003a 0x106a00bc017000e 0x4c4218017172e 0x6000801b003a)) (q (w 0x1da009c31f1155 0x1c0158305045e 0xa1445d40179086 0x232402180768037) (w 0x6c4218017113e 0x22fa00bc0010016 0x227a00ec02b10ba 0x5c00e88bb000a))))))) (q (q (q (q (q (w 0x1c00080130016 0x4003810e800b 0x13c00c8bfe802f 0x962a086fb00c6) (w 0x3ec0a68c991c31 0xf4c06184b90466 0xd4014cc3b0a82 0xf4c02e8023004a)) (q (w 0x22d4005801b000a 0x1600080171192 0x22ec00bc4bd14dd 0x2c0098005003a) (w 0x7a002c001000e 0x113c4228e530cd2 0x4cc00580070046 0x319a002c001000a))) (q (q (w 0x8bc0e78ca501f6 0x1c000802b060a 0x23e200dc00504a2 0xc421785950cae) (w 0x3c00c8039071e 0x30ec0358d8903de 0x8c00d88c9113e 0xac43c9401b8002)) (q (w 0x1ff41cd83d30b32 0xe2400c8080803b 0x20d42a1801d118a 0x4011802b0d9a) (w 0x1400d85d3000e 0x21142cc8028800b 0x7600088c90016 0x8c400a82d90191)))) (q (q (q (w 0x3ec0a680810cb6 0x2400c803911f2 0x150400e88c10712 0x8c00d80051192) (w 0x160058001108a 0x33e2004c2171121 0x2400288b50056 0x4010800b108a)) (q (w 0x2c4228017000e 0x44264005800e 0x140058845196e 0x3b6c57840019076) (w 0x3a002c6b90bde 0x174011804b00c2 0x8940e440098002 0x2407b819d0856))) (q (q (w 0x4034805d0096 0xec01b81368013 0x12c4ca805f008e 0x2e00086850046) (w 0x2464702813d044d 0xcc501823b1f9e 0x2400085c704a2 0x2c425400f8c06)) (q (w 0x12c6708e1e8017 0x560008685005a 0xc037830d1872 0xa2400086850046) (w 0xe424800b097a 0x2e0db87111715 0xf4342833900b1 0xd24085800b0002))))) (q (q (q (q (w 0x2b8a005c0010006 0x265402f80150ada 0x1a1402a802d0096 0x2c4ad8ae70002) (w 0x4001800d0046 0x32c46440038012 0x240008055118a 0x210a005c0070026)) (q (w 0x10400540038006 0x33dc0a68ae28017 0x3602589a9132a 0x3a00ac2bb007d) (w 0x4c00485c709de 0x15400388a91156 0x12007c0030002 0xc5c1888a15008a))) (q (q (w 0xcc301869706b2 0x9844608a9704a2 0x402a8003001e 0x4001800b0012) (w 0x154016800c800b 0x2114005c0010cf2 0xc01380050552 0x228a006c0010066)) (q (w 0xcc6f58041140e 0x14040068001000a 0xe0018027152e 0x441a181070029) (w 0x2c0018844801b 0x172c30a4003800a 0x12f4010888f1122 0x240008055000e)))) (q (q (q (w 0x15c41e40058006 0xc00080051086 0xce402c8710800b 0x3a0c01e8b8b0016) (w 0x1433c82a30dae 0x2e001888b0002 0x222c0058c6b1129 0x2e0008003005a)) (q (w 0x171c6628065110d 0x2a5c00286790012 0x223c00580071112 0x3e00080550006) (w 0x3c44a800d1255 0x1c444800b017a 0x2402a802d0546 0x400286790006))) (w 0x42 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h56 h58 h59 h64 h76 h78 h79 h92 h108 h114 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1107 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2806⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4062,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u121 Z1280 121),Z2052,(R u121 Z3039 121)⟩,⟨(R u76 Z548 76),Z1537,Z2341,Z3297⟩,⟨Z941,(R (R Z1735 u33 33) u50 50),(R u121 (R u114 Z2516 114) 121),Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3901,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1154 u151 151),(R u101 Z1934 101),(R u56 Z2862 56)⟩,⟨⟨(R Z377 u136 136),Z4112,(R Z377 u136 136),(R Z377 u136 136)⟩,(R Z1340 u92 92),(R u121 Z2109 121),(R u57 Z3124 57)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1577 u15 15),(R Z2380 u78 78),Z3322⟩,⟨Z972,Z1772,Z2610,Z3608⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3950 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u56 Z1191 56),(R u37 Z1972 37),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z437 65),Z4151,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1392 u92 92),Z2185,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z797,Z1597,Z2414,Z3415⟩,⟨(R (R Z1015 u28 28) u148 148),Z1808,Z2647,Z3649⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4032,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1222,(R u56 Z2017 56),(R u121 (R u114 Z2974 114) 121)⟩,⟨(R u76 Z501 76),Z1500,(R u37 Z2284 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z897,Z1641,Z2444,Z3471⟩,⟨(R u85 Z1066 85),(R (R Z1842 u44 44) u164 164),Z2683,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1111 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u56 Z2814 56)⟩,⟨⟨(R u79 Z331 79),Z4068,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1305,(R Z2061 u120 120),(R Z3099 u108 108)⟩,⟨(R u79 Z556 79),(R Z1547 u78 78),(R Z2353 u14 14),Z3306⟩,⟨Z945,Z1751,(R u114 Z2583 114),Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3907,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1159 85),(R u101 Z1938 101),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨Z403,Z4117,Z403,Z403⟩,Z1355,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨(R u79 Z660 79),(R u79 Z1582 79),Z2387,Z3327⟩,⟨Z982,Z1782,(R (R Z2618 u59 59) u179 179),Z3612⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3958 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u56 Z1195 56),(R u101 Z1985 101),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z450 65),Z4166,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1452 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3204⟩,⟨(R u79 (R u76 Z808 76) 79),Z1606,(R u79 Z2418 79),Z3424⟩,⟨(R Z1036 u92 92),(R Z1812 u97 97),Z2655,Z3665⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4038,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1235,(R u56 Z2023 56),(R u121 Z2978 121)⟩,⟨Z528,Z1511,(R u101 Z2304 101),Z3246⟩,⟨(R (R Z908 u17 17) u50 50),Z1648,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3488⟩,⟨(R u21 Z1078 21),Z1850,Z2693,Z3756⟩⟩⟩,⟨⟨⟨⟨Z35,Z3866,Z35,Z35⟩,(R u21 Z1130 21),(R u37 Z1908 37),(R Z2832 u53 53)⟩,⟨⟨(R u79 Z343 79),Z4076,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2074 57),(R (R Z3103 u92 92) u108 108)⟩,⟨(R u76 Z596 76),Z1557,Z2358,(R Z3314 u120 120)⟩,⟨(R Z957 u17 17),(R u114 Z1755 114),(R u114 Z2590 114),Z3559⟩⟩,⟨⟨⟨Z87,Z3915,Z87,Z87⟩,(R u85 Z1169 85),Z1957,(R u57 Z2923 57)⟩,⟨⟨(R u1 Z408 1),Z4124,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2164 u108 108),Z3166⟩,⟨(R u79 Z760 79),Z1586,Z2399,Z3357⟩,⟨Z989,(R Z1788 u33 33),Z2630,Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4018,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u56 Z1200 56),(R u101 Z1995 101),(R u121 Z2939 121)⟩,⟨Z479,(R u21 Z1462 21),(R Z2218 u108 108),Z3208⟩,⟨(R u79 Z812 79),Z1620,Z2425,Z3430⟩,⟨(R Z1040 u92 92),(R Z1817 u97 97),(R u56 Z2665 56),Z3689⟩⟩,⟨⟨⟨Z180,Z4048,Z180,Z180⟩,(R u57 Z1248 57),(R u56 Z2030 56),(R u121 Z2982 121)⟩,⟨(R u79 (R u76 Z539 76) 79),(R Z1521 u14 14),(R u101 Z2317 101),Z3260⟩,⟨Z923,Z1656,(R Z2482 u108 108),Z3495⟩,⟨(R u21 Z1083 21),(R Z1866 u108 108),(R u56 Z2768 56),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3871,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1141 21),(R u37 Z1913 37),Z2852⟩,⟨⟨Z370,Z4104,Z370,Z370⟩,(R Z1336 u92 92),(R u121 Z2096 121),(R u57 Z3111 57)⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z1566,Z2369,Z3318⟩,⟨Z968,(R Z1760 u97 97),Z2594,Z3601⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3944 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,(R u37 Z1961 37),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z420 1),Z4134,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1388 u92 92),Z2168,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z774 79),(R u79 Z1591 79),Z2409,Z3384⟩,⟨Z1001,Z1798,Z2643,Z3642⟩⟩,⟨⟨⟨Z151,Z4024,Z151,Z151⟩,Z1213,(R u101 Z2000 101),(R u121 Z2943 121)⟩,⟨(R u76 Z489 76),(R u85 Z1481 85),Z2222,Z3225⟩,⟨(R u76 Z822 76),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2429,Z3447⟩,⟨(R u21 Z1050 21),Z1825,(R u114 Z2676 114),Z3745⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4054,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u121 Z1268 121),Z2044,(R u121 Z3029 121)⟩,⟨(R u79 (R u76 Z544 76) 79),(R Z1526 u14 14),Z2330,Z3291⟩,⟨(R u114 Z928 114),Z1723,(R Z2486 u108 108),Z3501⟩,⟨(R u85 Z1103 85),(R Z1870 u108 108),(R u114 Z2797 114),Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3818,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1108 85),(R u101 Z1889 101),(R u56 Z2811 56)⟩,⟨⟨Z285,Z4063,Z285,Z285⟩,Z1288,Z2055,(R u121 Z3040 121)⟩,⟨(R u79 Z551 79),Z1539,Z2343,Z3300⟩,⟨Z942,(R (R Z1737 u33 33) u50 50),(R u114 Z2577 114),Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3902,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),(R u101 Z1935 101),(R u56 Z2863 56)⟩,⟨⟨Z399,Z4113,Z399,Z399⟩,Z1341,Z2117,(R Z3129 u53 53)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1578 u15 15),Z2382,Z3323⟩,⟨Z979,Z1773,Z2613,Z3609⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3951 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u56 Z1192 56),(R u37 Z1973 37),(R u121 Z2932 121)⟩,⟨⟨(R u65 Z440 65),Z4152,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1393,Z2188,Z3198⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),(R u79 Z1598 79),(R u79 Z2415 79),Z3417⟩,⟨Z1025,Z1809,(R u56 Z2652 56),Z3651⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4033,(R Z165 u12 12),(R Z165 u12 12)⟩,Z1225,(R u56 Z2019 56),(R u121 Z2975 121)⟩,⟨Z505,Z1501,(R u37 Z2287 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z900,Z1642,Z2450,Z3472⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z1843 u44 44) u164 164),(R u114 Z2687 114),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1112 85),Z1905,(R u56 Z2815 56)⟩,⟨⟨Z332,Z4069,Z332,Z332⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2064,(R Z3100 u92 92)⟩,⟨(R u79 Z557 79),(R Z1550 u78 78),(R Z2354 u14 14),Z3309⟩,⟨Z946,(R u114 Z1752 114),(R u114 Z2586 114),Z3525⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3908,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1166 85),(R u101 Z1939 101),(R (R u56 Z2882 56) u184 184)⟩,⟨⟨Z404,Z4121,Z404,Z404⟩,Z1358,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨(R (R Z669 u69 69) u78 78),Z1583,Z2388,Z3328⟩,⟨(R Z983 u81 81),Z1784,(R (R Z2619 u59 59) u179 179),Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3959 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1196,(R u101 Z1986 101),(R u121 Z2936 121)⟩,⟨⟨Z455,Z4167,Z455,Z455⟩,(R u21 Z1456 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3205⟩,⟨(R u79 (R u76 Z809 76) 79),Z1608,Z2420,Z3425⟩,⟨(R Z1037 u92 92),(R Z1813 u97 97),Z2656,Z3666⟩⟩,⟨⟨⟨Z177,Z4041,Z177,Z177⟩,(R u57 Z1239 57),(R u56 Z2025 56),(R u121 Z2979 121)⟩,⟨Z532,Z1513,(R u101 Z2310 101),Z3247⟩,⟨Z920,(R Z1653 u92 92),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3489⟩,⟨(R u21 Z1080 21),Z1854,(R Z2698 u120 120),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3867,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1131 21),(R u37 Z1910 37),Z2849⟩,⟨⟨(R u79 Z344 79),Z4077,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1319,(R u57 Z2076 57),(R (R Z3104 u92 92) u108 108)⟩,⟨(R u76 Z602 76),Z1558,Z2361,(R Z3315 u120 120)⟩,⟨(R Z959 u17 17),Z1756,(R u114 Z2591 114),Z3560⟩⟩,⟨⟨⟨Z88,Z3916,Z88,Z88⟩,(R u85 Z1170 85),Z1958,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z414 1),Z4126,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2165 u108 108),Z3167⟩,⟨(R u79 Z771 79),(R u79 Z1587 79),(R Z2404 u15 15),Z3359⟩,⟨Z990,(R Z1791 u33 33),Z2639,Z3637⟩⟩,⟨⟨⟨Z139,Z4019,Z139,Z139⟩,(R u56 Z1201 56),(R u101 Z1996 101),(R u121 Z2940 121)⟩,⟨(R (R Z480 u12 12) u14 14),(R Z1470 u157 157),(R Z2219 u108 108),Z3209⟩,⟨(R u79 Z813 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u79 Z2426 79),Z3441⟩,⟨(R Z1041 u92 92),Z1818,(R u56 Z2666 56),Z3690⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4049,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u57 Z1251 57),(R u56 Z2031 56),(R u121 Z3026 121)⟩,⟨(R u76 Z541 76),(R Z1523 u14 14),(R u101 Z2320 101),Z3261⟩,⟨(R u114 Z924 114),(R Z1657 u92 92),(R Z2483 u108 108),Z3496⟩,⟨(R u21 Z1084 21),Z1867,(R u56 Z2769 56),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3872,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1142 21),(R u37 Z1914 37),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z371,Z4105,Z371,Z371⟩,(R Z1337 u92 92),(R u121 Z2100 121),(R u57 Z3112 57)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1571,Z2372,Z3319⟩,⟨Z969,Z1765,Z2600,Z3602⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3945 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1187,(R u37 Z1969 37),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z421 1),Z4138,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1389 u92 92),(R Z2169 u108 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z775 79),Z1592,Z2411,Z3385⟩,⟨(R (R Z1011 u28 28) u148 148),Z1799,Z2644,Z3644⟩⟩,⟨⟨⟨Z157,Z4025,Z157,Z157⟩,Z1216,Z2009,(R u121 Z2944 121)⟩,⟨Z495,(R u85 Z1487 85),Z2276,Z3227⟩,⟨Z823,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2435,Z3449⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1831,(R u114 Z2677 114),Z3746⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4055,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u121 Z1271 121),Z2046,(R u121 Z3036 121)⟩,⟨(R u79 (R u76 Z545 76) 79),Z1527,Z2332,Z3293⟩,⟨(R u114 Z929 114),Z1725,(R Z2487 u108 108),Z3503⟩,⟨(R u85 Z1104 85),(R u37 Z1873 37),(R u114 Z2798 114),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3820,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1109 85),(R u101 Z1891 101),(R u56 Z2812 56)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4064,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1294,(R Z2058 u120 120),(R u121 Z3041 121)⟩,⟨Z554,Z1541,Z2346,Z3302⟩,⟨Z943,Z1749,(R u114 Z2579 114),Z3521⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3903,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1157 85),(R u101 Z1936 101),(R u56 Z2875 56)⟩,⟨⟨Z400,Z4114,Z400,Z400⟩,Z1352,Z2135,(R u121 Z3132 121)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1579 u15 15),Z2383,Z3325⟩,⟨Z980,Z1774,(R (R Z2615 u59 59) u179 179),Z3610⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3952 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1193,(R u37 Z1974 37),(R u121 Z2933 121)⟩,⟨⟨(R u65 Z441 65),Z4153,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1447,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3199⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u79 Z1599 79),Z2416,Z3418⟩,⟨Z1031,Z1810,(R u56 Z2653 56),Z3661⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4034,(R u76 Z172 76),(R u76 Z172 76)⟩,(R Z1230 u120 120),Z2020,(R u121 Z2976 121)⟩,⟨(R Z510 u78 78),Z1504,(R u37 Z2290 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z906 u17 17) u50 50),Z1646,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3473⟩,⟨Z1076,(R (R Z1844 u44 44) u164 164),(R u114 Z2688 114),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1128,(R u37 Z1906 37),Z2823⟩,⟨⟨(R u79 Z334 79),Z4070,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2067 57),(R (R Z3101 u92 92) u108 108)⟩,⟨Z558,Z1553,(R Z2355 u14 14),(R Z3311 u120 120)⟩,⟨Z954,Z1753,(R u114 Z2588 114),Z3545⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3909,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1167 85),(R u101 Z1940 101),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨Z405,Z4122,Z405,Z405⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨(R u79 Z751 79),Z1584,Z2390,Z3351⟩,⟨(R Z985 u81 81),Z1785,Z2626,Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3960 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u56 Z1197 56),(R u101 Z1987 101),(R u121 Z2937 121)⟩,⟨Z459,(R u21 Z1458 21),(R (R Z2196 u59 59) u171 171),Z3206⟩,⟨(R u79 (R u76 Z810 76) 79),Z1609,(R u79 Z2421 79),Z3427⟩,⟨Z1038,(R Z1814 u97 97),Z2657,Z3668⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4043,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u57 Z1242 57),(R u56 Z2028 56),(R u121 (R u114 Z2980 114) 121)⟩,⟨(R (R Z533 u12 12) u15 15),Z1515,(R u101 Z2311 101),Z3258⟩,⟨Z921,(R Z1654 u92 92),Z2471,Z3491⟩,⟨(R u21 Z1081 21),Z1860,Z2753,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1133 21),(R u37 Z1911 37),Z2850⟩,⟨⟨(R Z349 u69 69),Z4078,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1331,(R u57 Z2080 57),Z3105⟩,⟨(R (R u76 Z612 76) u92 92),Z1560,Z2366,(R Z3316 u120 120)⟩,⟨(R Z962 u17 17),(R u114 Z1757 114),(R u114 Z2592 114),Z3598⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3917,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1171 85),(R u37 Z1959 37),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z415 1),Z4130,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1381,(R Z2166 u108 108),Z3168⟩,⟨(R u79 Z772 79),Z1588,(R Z2406 u15 15),Z3372⟩,⟨Z992,Z1796,Z2641,Z3639⟩⟩,⟨⟨⟨Z141,Z4022,Z141,Z141⟩,(R u56 Z1202 56),(R u101 Z1997 101),(R u121 Z2941 121)⟩,⟨(R (R Z481 u12 12) u14 14),(R u85 Z1475 85),(R Z2220 u108 108),Z3210⟩,⟨(R u76 Z820 76),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u79 Z2427 79),Z3445⟩,⟨(R u21 Z1044 21),Z1819,Z2667,Z3696⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4050,(R u76 Z182 76),(R u76 Z182 76)⟩,(R Z1256 u17 17),Z2033,(R u121 Z3027 121)⟩,⟨(R u76 Z542 76),(R Z1524 u14 14),Z2325,Z3262⟩,⟨(R u114 Z925 114),(R Z1658 u92 92),(R Z2484 u108 108),Z3498⟩,⟨(R u21 Z1085 21),(R Z1868 u108 108),(R (R Z2778 u50 50) u53 53),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z3896 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1143 21),(R u101 Z1932 101),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z373,Z4107,Z373,Z373⟩,(R Z1338 u92 92),(R u121 Z2102 121),(R u57 Z3117 57)⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R Z1574 u15 15),(R Z2377 u78 78),Z3320⟩,⟨Z970,Z1770,Z2606,Z3604⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3946 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1188,(R u37 Z1970 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z429 u137 137),Z4139,(R Z429 u137 137),(R Z429 u137 137)⟩,(R Z1390 u92 92),Z2170,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z776 79),(R u79 Z1595 79),(R u79 Z2412 79),Z3412⟩,⟨(R (R Z1013 u28 28) u148 148),Z1800,Z2645,Z3645⟩⟩,⟨⟨⟨Z160,Z4027,Z160,Z160⟩,Z1219,Z2011,(R u121 Z2945 121)⟩,⟨(R u76 Z499 76),(R u85 Z1490 85),(R u37 Z2278 37),Z3231⟩,⟨Z883,Z1634,Z2437,Z3469⟩,⟨(R u85 Z1060 85),(R (R Z1839 u44 44) u164 164),Z2681,Z3747⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4056,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u121 Z1274 121),Z2048,(R u121 Z3037 121)⟩,⟨(R u76 Z546 76),Z1530,Z2335,Z3294⟩,⟨(R Z930 u81 81),Z1727,Z2488,Z3505⟩,⟨(R u85 Z1105 85),(R u37 Z1875 37),Z2799,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3821,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1110 85),(R u101 Z1895 101),(R u56 Z2813 56)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4067,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1296,(R Z2060 u120 120),Z3052⟩,⟨(R u79 Z555 79),Z1544,(R Z2351 u14 14),Z3303⟩,⟨Z944,(R u114 Z1750 114),(R u114 Z2580 114),Z3522⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3906,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1158 85),(R u101 Z1937 101),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨Z401,Z4115,Z401,Z401⟩,Z1353,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨(R u79 Z657 79),Z1580,Z2385,Z3326⟩,⟨Z981,Z1775,(R (R Z2616 u59 59) u179 179),Z3611⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3954 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1194,(R Z1983 u167 167),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z446 65),Z4165,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1449 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3200⟩,⟨(R (R (R Z800 u12 12) u14 14) u15 15),Z1601,(R u79 Z2417 79),Z3420⟩,⟨Z1034,Z1811,(R u56 Z2654 56),Z3663⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4035,(R u76 Z175 76),(R u76 Z175 76)⟩,(R Z1231 u120 120),Z2022,(R u121 (R u114 Z2977 114) 121)⟩,⟨Z512,Z1507,(R Z2299 u173 173),Z3241⟩,⟨(R (R Z907 u17 17) u50 50),Z1647,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3475⟩,⟨(R u21 Z1077 21),Z1845,(R u114 Z2689 114),Z3755⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3854,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1129,(R u37 Z1907 37),Z2824⟩,⟨⟨(R u79 Z335 79),Z4072,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2070 57),(R (R Z3102 u92 92) u108 108)⟩,⟨(R u76 Z592 76),Z1554,Z2356,(R Z3312 u120 120)⟩,⟨Z956,(R u114 Z1754 114),(R u114 Z2589 114),Z3557⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3911,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),(R u101 Z1941 101),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨Z406,Z4123,Z406,Z406⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2150,Z3158⟩,⟨(R u79 Z756 79),(R u79 Z1585 79),Z2394,Z3352⟩,⟨(R Z988 u81 81),(R Z1787 u33 33),Z2627,Z3633⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4017,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1199,(R u101 Z1988 101),(R u121 Z2938 121)⟩,⟨Z469,(R u21 Z1461 21),(R Z2217 u108 108),Z3207⟩,⟨(R u79 Z811 79),Z1614,(R u79 Z2424 79),Z3428⟩,⟨(R Z1039 u92 92),(R Z1815 u97 97),(R u56 Z2664 56),Z3670⟩⟩,⟨⟨⟨Z179,Z4047,Z179,Z179⟩,(R u57 Z1245 57),Z2029,(R u121 (R u114 Z2981 114) 121)⟩,⟨(R (R Z534 u12 12) u15 15),Z1518,(R u101 Z2316 101),Z3259⟩,⟨(R u114 Z922 114),(R Z1655 u92 92),Z2477,Z3493⟩,⟨(R u21 Z1082 21),(R Z1865 u108 108),(R u56 Z2767 56),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3870,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1140 21),(R u37 Z1912 37),Z2851⟩,⟨⟨Z353,Z4103,Z353,Z353⟩,(R Z1335 u92 92),(R u121 Z2093 121),(R u57 Z3106 57)⟩,⟨(R (R u76 Z613 76) u108 108),Z1562,Z2367,Z3317⟩,⟨Z967,(R u114 Z1758 114),(R u114 Z2593 114),Z3599⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3943 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1180,(R u37 Z1960 37),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z417 1),Z4132,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1384,(R Z2167 u108 108),Z3178⟩,⟨(R u79 Z773 79),(R u79 Z1589 79),(R Z2408 u15 15),Z3375⟩,⟨Z995,Z1797,Z2642,Z3641⟩⟩,⟨⟨⟨Z148,Z4023,Z148,Z148⟩,Z1203,(R u101 Z1998 101),(R u121 Z2942 121)⟩,⟨(R u76 Z488 76),(R u85 Z1478 85),(R Z2221 u108 108),Z3211⟩,⟨(R u76 Z821 76),(R (R Z1630 u64 64) u160 160),(R u79 Z2428 79),Z3446⟩,⟨(R u21 Z1046 21),Z1822,(R u114 Z2675 114),Z3742⟩⟩,⟨⟨⟨Z183,Z4053,Z183,Z183⟩,(R u121 Z1265 121),Z2042,(R u121 Z3028 121)⟩,⟨(R u79 (R u76 Z543 76) 79),(R Z1525 u14 14),Z2329,Z3263⟩,⟨(R u114 Z927 114),Z1712,Z2485,Z3500⟩,⟨(R Z1102 u150 150),(R Z1869 u108 108),(R u114 Z2796 114),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3900,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1144 21),(R u101 Z1933 101),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R Z376 u136 136),Z4111,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1339,(R u121 Z2106 121),(R u57 Z3118 57)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R Z1576 u15 15),(R Z2379 u78 78),Z3321⟩,⟨Z971,Z1771,Z2607,Z3606⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3949 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u56 Z1189 56),(R u37 Z1971 37),(R u121 Z2930 121)⟩,⟨⟨(R u65 Z434 65),Z4140,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1391 u92 92),Z2183,(R (R Z3183 u58 58) u190 190)⟩,⟨Z777,(R u79 Z1596 79),Z2413,Z3413⟩,⟨(R (R Z1014 u28 28) u148 148),Z1801,Z2646,Z3647⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4031,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1220,Z2016,(R u121 Z2973 121)⟩,⟨(R u76 Z500 76),(R u85 Z1493 85),(R u37 Z2281 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z894,Z1636,Z2439,Z3470⟩,⟨(R u85 Z1062 85),(R Z1841 u164 164),Z2682,Z3749⟩⟩,⟨⟨⟨Z190,Z4058,Z190,Z190⟩,(R u121 Z1277 121),Z2050,(R u121 Z3038 121)⟩,⟨(R u76 Z547 76),Z1533,Z2340,Z3296⟩,⟨Z936,Z1730,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3506⟩,⟨(R u85 Z1106 85),(R u37 Z1879 37),(R (R Z2803 u117 117) u120 120),Z3816⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
