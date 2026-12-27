import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2595293 : Store4 := (node (node (node (node (node (lf 57349) (lf 12148048020) (lf 9445818464106941382832) (lf 57349)) (node (lf 1543675923) (lf 116561924366468) (lf 3506473) (lf 1543675923)) (node (lf 855771900466610318) (lf 745555) (lf 3539297) (lf 855771900466610318)) (node (lf 7315267629) (lf 1585320401457348688) (lf 7315267629) (lf 7315267629))) (node (node (lf 2617319431) (lf 68723839311925) (lf 140754468831452) (lf 2617319431)) (node (lf 12147957909) (lf 7315497029) (lf 3522871) (lf 12147957909)) (node (lf 10805780625) (lf 22952001558) (lf 3187075) (lf 10805780625)) (node (lf 4228243471) (lf 15839592612) (lf 4228243471) (lf 4228243471))) (node (node (lf 84122371432583) (lf 16980091061) (lf 3162371) (lf 84122371432583)) (node (lf 83573018345606) (lf 7449862223) (lf 3490121) (lf 83573018345606)) (node (lf 95119098552453) (lf 68725987057741) (lf 1835104) (lf 95119098552453)) (node (lf 62126769446953) (lf 68727060930637) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 9731956871) (lf 1441187619047604256) (lf 3178773) (lf 9731956871)) (node (lf 1794203) (lf 7583965201) (lf 3408215) (lf 1794203)) (node (lf 10920940892388331929608) (lf 16980353229) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 132504104607913) (lf 62129856700463) (lf 132504104607913) (lf 132504104607913)))) (node (node (node (lf 1089541) (lf 170428463464470) (lf 1007667) (lf 1089541)) (node (lf 29138736029715) (lf 180326886932488) (lf 3260715) (lf 29138736029715)) (node (lf 999903581619536014) (lf 1531274456545771588) (lf 3539303) (lf 999903581619536014)) (node (lf 11879686309) (lf 123710025179345) (lf 11879686309) (lf 11879686309))) (node (node (lf 10134610055) (lf 12953559227) (lf 1153060608667254972) (lf 10134610055)) (node (lf 14295408773) (lf 15906513101) (lf 3408193) (lf 14295408773)) (node (lf 15100813457) (lf 15034163352) (lf 3416479) (lf 15100813457)) (node (lf 16040468655) (lf 196819964199010) (lf 16040468655) (lf 16040468655))) (node (node (lf 92918464454789) (lf 4362592315) (lf 3252619) (lf 92918464454789)) (node (lf 1261021641035644936) (lf 14027448463) (lf 3244363) (lf 1261021641035644936)) (node (lf 12148056197) (lf 15101305051) (lf 12148056197) (lf 12148056197)) (node (lf 97318524493969) (lf 16980517101) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 11745222791) (lf 1153027620231151776) (lf 3408153) (lf 11745222791)) (node (lf 12684845205) (lf 132505178595473) (lf 3178845) (lf 12684845205)) (node (lf 8560081976655523119240) (lf 6510338127) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 434227) (lf 16040714415) (lf 434227) (lf 434227)))) (node (node (node (lf 4630683653) (lf 12819341499) (lf 8389615707) (lf 4630683653)) (node (lf 46730922074117) (lf 181425459019852) (lf 3391797) (lf 46730922074117)) (node (lf 53328528744465) (lf 1531274456545656852) (lf 3408241) (lf 53328528744465)) (node (lf 12684992653) (lf 141302345441489) (lf 12684992653) (lf 12684992653))) (node (node (lf 1677795335) (lf 16980091067) (lf 17249050849) (lf 1677795335)) (node (lf 1677910035) (lf 13758931085) (lf 3522881) (lf 1677910035)) (node (lf 15100813465) (lf 14967070875) (lf 3539325) (lf 15100813465)) (node (lf 1450033) (lf 1908841) (lf 1450033) (lf 1450033))) (node (node (lf 95117487743109) (lf 12953575599) (lf 3416479) (lf 95117487743109)) (node (lf 119307280507017) (lf 6510223439) (lf 3440975) (lf 119307280507017)) (node (lf 335911) (lf 123709890928845) (lf 335911) (lf 335911)) (node (lf 132503030849681) (lf 139104396091565) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 82209907429036952849072136) (lf 1613893) (lf 3522841) (lf 82209907429036952849072136)) (node (lf 846764701211852940) (lf 132506252353681) (lf 3293535) (lf 846764701211852940)) (node (lf 483373) (lf 15101321423) (lf 483373) (lf 483373)) (node (lf 417811) (lf 13577312605488510992464) (lf 417811) (lf 417811)))) (node (node (node (lf 11074183301) (lf 35738222026805) (lf 1711436586065690716) (lf 11074183301)) (node (lf 10268876947) (lf 1679437) (lf 3522869) (lf 10268876947)) (node (lf 1319065) (lf 990910679573102740) (lf 3506545) (lf 1319065)) (node (lf 3288719399) (lf 9445746397716005126304) (lf 3288719399) (lf 3288719399))) (node (node (lf 1677860873) (lf 139101174472877) (lf 17248821441) (lf 1677860873)) (node (lf 188435) (lf 8707854109071898083468) (lf 3375433) (lf 188435)) (node (lf 1351717) (lf 68725987057755) (lf 1376296) (lf 1351717)) (node (lf 62125695672361) (lf 7584161833) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 13758472325) (lf 1581121) (lf 3547567) (lf 13758472325)) (node (lf 972865490711134344) (lf 7583965261) (lf 3473749) (lf 972865490711134344)) (node (lf 1384489) (lf 16980386013) (lf 1384489) (lf 1384489)) (node (lf 106114751766673) (lf 1135039063399170220) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 7674566190327676371080) (lf 14295867589) (lf 3309861) (lf 7674566190327676371080)) (node (lf 990895282853150860) (lf 1080987069898653840) (lf 3440993) (lf 990895282853150860)) (node (lf 12483674284) (lf 1827023) (lf 12483674284) (lf 12483674284)) (node (lf 1387137825643986964) (lf 13577312604388730732592) (lf 1387137825643986964) (lf 1387137825643986964))))) (node (node (node (node (lf 141838207991812) (lf 103366241058964) (lf 9445818463007429755056) (lf 141838207991812)) (node (lf 10403111059) (lf 1630342) (lf 3522857) (lf 10403111059)) (node (lf 999887088542466190) (lf 679955) (lf 3359079) (lf 999887088542466190)) (node (lf 4094009381) (lf 1585320401457348640) (lf 4094009381) (lf 4094009381))) (node (node (lf 2617434119) (lf 68723839311917) (lf 140754468831420) (lf 2617434119)) (node (lf 14295441557) (lf 7315628109) (lf 3178813) (lf 14295441557)) (node (lf 12953329817) (lf 123709622493337) (lf 3219847) (lf 12953329817)) (node (lf 11879702695) (lf 15570862244) (lf 11879702695) (lf 11879702695))) (node (node (lf 92918464454791) (lf 16980091053) (lf 3187075) (lf 92918464454791)) (node (lf 1253401) (lf 12322920488879407095822) (lf 3539273) (lf 1253401)) (node (lf 11611218085) (lf 68725718556749) (lf 1966192) (lf 11611218085)) (node (lf 62125695639569) (lf 68727060930605) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 113809185431687) (lf 1441187618913386528) (lf 3227925) (lf 113809185431687)) (node (lf 14698111123) (lf 62128917192721) (lf 3473751) (lf 14698111123)) (node (lf 10920940892388331913224) (lf 9298167940976811344076) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 132503030800529) (lf 16175194319) (lf 132503030800529) (lf 132503030800529)))) (node (node (node (lf 1409359877) (lf 170427658059798) (lf 811091) (lf 1409359877)) (node (lf 46730922074131) (lf 1477237857751433224) (lf 3309867) (lf 46730922074131)) (node (lf 999903581216882830) (lf 12544200348022960848916) (lf 3309933) (lf 999903581216882830)) (node (lf 12685025453) (lf 141302345490649) (lf 12685025453) (lf 12685025453))) (node (node (lf 13355901063) (lf 139101174472891) (lf 17248805055) (lf 13355901063)) (node (lf 14295670933) (lf 14027432077) (lf 3440961) (lf 14295670933)) (node (lf 15101075617) (lf 6376104027) (lf 3441021) (lf 15101075617)) (node (lf 12819226767) (lf 1612349146718289958) (lf 12819226767) (lf 12819226767))) (node (node (lf 92919001325701) (lf 4362592303) (lf 3293443) (lf 92919001325701)) (node (lf 1261025489527685128) (lf 16040714383) (lf 3260747) (lf 1261025489527685128)) (node (lf 1368103) (lf 139103053766869) (lf 1368103) (lf 1368103)) (node (lf 132503030849705) (lf 16175177933) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 13892706439) (lf 9445602264933595480224) (lf 3424537) (lf 13892706439)) (node (lf 14832328853) (lf 132506252353741) (lf 3277149) (lf 14832328853)) (node (lf 1044928033423917192) (lf 1576312652513886286) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 3959857203) (lf 131957436039342) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 10000343173) (lf 12685107355) (lf 8389615675) (lf 10000343173)) (node (lf 46732801155093) (lf 1695949) (lf 3424565) (lf 46732801155093)) (node (lf 53330676293657) (lf 120960776315028) (lf 3441009) (lf 53330676293657)) (node (lf 15906349229) (lf 123709622460577) (lf 15906349229) (lf 15906349229))) (node (node (lf 2751537159) (lf 12953559221) (lf 17249050817) (lf 2751537159)) (node (lf 1677910023) (lf 15906611405) (lf 3547567) (lf 1677910023)) (node (lf 12953329809) (lf 122060556427418) (lf 3383707) (lf 12953329809)) (node (lf 35737416622121) (lf 925801) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 11611021453) (lf 1581247) (lf 3449251) (lf 11611021453)) (node (lf 720660063086346376) (lf 7583965263) (lf 3375445) (lf 720660063086346376)) (node (lf 385063) (lf 139103322218709) (lf 385063) (lf 385063)) (node (lf 106114751766697) (lf 16980484301) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 79724190736521) (lf 5704884293) (lf 3244321) (lf 79724190736521)) (node (lf 990879889287708812) (lf 1080987069898670284) (lf 3318163) (lf 990879889287708812)) (node (lf 163831125229612) (lf 15101321423) (lf 163831125229612) (lf 163831125229612)) (node (lf 1482805) (lf 13577312605488510992432) (lf 1482805) (lf 1482805)))) (node (node (node (lf 13221666949) (lf 68723839311931) (lf 1711436586065690684) (lf 13221666949)) (node (lf 12147925139) (lf 5436448837) (lf 3359031) (lf 12147925139)) (node (lf 1319057) (lf 22952001618) (lf 3539313) (lf 1319057)) (node (lf 4228243495) (lf 9445746397715736690848) (lf 4228243495) (lf 4228243495))) (node (node (lf 2751602697) (lf 16980123837) (lf 141304224686305) (lf 2751602697)) (node (lf 188423) (lf 1695823) (lf 3408201) (lf 188423)) (node (lf 29140078370853) (lf 68725718605909) (lf 1474612) (lf 29140078370853)) (node (lf 35737416605713) (lf 16175145129) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 13758734477) (lf 35738356260897) (lf 3383707) (lf 13758734477)) (node (lf 972865490711117960) (lf 62128917192781) (lf 3490133) (lf 972865490711117960)) (node (lf 26940786663461) (lf 139103053717709) (lf 26940786663461) (lf 26940786663461)) (node (lf 132504104607917) (lf 1957999) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 7674638256168252850316) (lf 117111747289221) (lf 3375401) (lf 7674638256168252850316)) (node (lf 10403111055) (lf 696403) (lf 3473761) (lf 10403111055)) (node (lf 1417261) (lf 1843297) (lf 1417261) (lf 1417261)) (node (lf 1387141674136010772) (lf 9445818464107210014928) (lf 1387141674136010772) (lf 1387141674136010772))))) (node (node (node (node (lf 1106053) (lf 103366241058964) (lf 1007715) (lf 1106053)) (node (lf 84672462880915) (lf 180326886932548) (lf 3162411) (lf 84672462880915)) (node (lf 999903581619568790) (lf 1744981) (lf 3408231) (lf 999903581619568790)) (node (lf 7315234853) (lf 1585320401457250336) (lf 7315234853) (lf 7315234853))) (node (node (lf 10134560903) (lf 68723570810925) (lf 140754468700348) (lf 10134560903)) (node (lf 117110136316053) (lf 14027432133) (lf 3277119) (lf 117110136316053)) (node (lf 15100813465) (lf 15034163412) (lf 3375485) (lf 15100813465)) (node (lf 12819243183) (lf 15839297700) (lf 12819243183) (lf 12819243183))) (node (node (lf 92919001325703) (lf 9298023808194401697964) (lf 3195139) (lf 92919001325703)) (node (lf 18143619751945) (lf 14966989007) (lf 3162443) (lf 18143619751945)) (node (lf 12148088997) (lf 12839366271999406669900) (lf 2064508) (lf 12148088997)) (node (lf 62126769446929) (lf 68726792233005) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 11745239183) (lf 869299194305052832) (lf 3293461) (lf 11745239183)) (node (lf 10805797013) (lf 132506252353743) (lf 3490135) (lf 10805797013)) (node (lf 792726454291169416) (lf 1826911) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 132504104607889) (lf 16175194287) (lf 132504104607889) (lf 132504104607889)))) (node (node (node (lf 4630585349) (lf 170428463366166) (lf 811059) (lf 4630585349)) (node (lf 46732801122323) (lf 647245) (lf 3326251) (lf 46732801122323)) (node (lf 1318945) (lf 1531274456545771540) (lf 3285391) (lf 1318945)) (node (lf 15906250925) (lf 123709890961617) (lf 15906250925) (lf 15906250925))) (node (node (lf 1122313) (lf 12685107381) (lf 140753462083774) (lf 1122313)) (node (lf 1237015) (lf 14832738501) (lf 3473729) (lf 1237015)) (node (lf 10805780625) (lf 8255152219) (lf 3473789) (lf 10805780625)) (node (lf 16040452239) (lf 196819561496614) (lf 16040452239) (lf 16040452239))) (node (node (lf 92919001391241) (lf 1432179870104240174) (lf 3326211) (lf 92919001391241)) (node (lf 1261025489527668744) (lf 8781650092566125265038) (lf 3293515) (lf 1261025489527668744)) (node (lf 3154452519) (lf 14832853205) (lf 3154452519) (lf 3154452519)) (node (lf 106114751783057) (lf 16175177901) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 13892968591) (lf 1153027620231053472) (lf 3473689) (lf 13892968591)) (node (lf 12684845197) (lf 123709085556881) (lf 3342685) (lf 12684845197)) (node (lf 1044931881915941000) (lf 15101321435) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 3557187603) (lf 1974385) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 11074084997) (lf 104466222637210) (lf 2072701) (lf 11074084997)) (node (lf 46732801122309) (lf 1794253) (lf 3473717) (lf 46732801122309)) (node (lf 53330676293649) (lf 118761551593620) (lf 3457393) (lf 53330676293649)) (node (lf 15906218125) (lf 8302034753247350751392) (lf 15906218125) (lf 15906218125))) (node (node (lf 1677795333) (lf 139101174472885) (lf 17248952545) (lf 1677795333)) (node (lf 1677910023) (lf 14832738445) (lf 3227973) (lf 1677910023)) (node (lf 15100813457) (lf 1810525) (lf 1179664) (lf 15100813457)) (node (lf 62126769446959) (lf 7584161833) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 13758505101) (lf 1564859) (lf 3482023) (lf 13758505101)) (node (lf 7969714099905612644488) (lf 62128917192783) (lf 3391829) (lf 7969714099905612644488)) (node (lf 319495) (lf 15101305045) (lf 319495) (lf 319495)) (node (lf 97318390276241) (lf 16980484269) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 97316511015053) (lf 5704818693) (lf 3178789) (lf 97316511015053)) (node (lf 990895282853200020) (lf 1080978823360118928) (lf 3375457) (lf 990895282853200020)) (node (lf 1433773) (lf 1843423) (lf 1433773) (lf 1433773)) (node (lf 1387141674136125476) (lf 13577312605488510795824) (lf 1387141674136125476) (lf 1387141674136125476)))) (node (node (node (lf 7231862348606289805445) (lf 68723570860085) (lf 1711436586065559612) (lf 7231862348606289805445)) (node (lf 14295408787) (lf 6241787981) (lf 3408183) (lf 14295408787)) (node (lf 1581217) (lf 188022797254678) (lf 3252619) (lf 1581217)) (node (lf 3154436111) (lf 9445746396616225063072) (lf 3154436111) (lf 3154436111))) (node (node (lf 2751668233) (lf 12685058221) (lf 141303419248833) (lf 2751668233)) (node (lf 10268893331) (lf 6376005711) (lf 3424585) (lf 10268893331)) (node (lf 29139809902597) (lf 53332555767885) (lf 1572928) (lf 29139809902597)) (node (lf 62126769446957) (lf 16108036264) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 918828891648401540) (lf 1441187619047702576) (lf 3211529) (lf 918828891648401540)) (node (lf 1269907) (lf 7584096337) (lf 3539285) (lf 1269907)) (node (lf 10920940892388331929636) (lf 14832804045) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 132503030833297) (lf 7584211023) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 7674638256168252850312) (lf 13758931077) (lf 3424553) (lf 7674638256168252850312)) (node (lf 14966546575) (lf 6107603027) (lf 3490145) (lf 14966546575)) (node (lf 3288703013) (lf 53332690051105) (lf 3288703013) (lf 3288703013)) (node (lf 12617949348) (lf 9445818464107210014896) (lf 12617949348) (lf 12617949348))))) (node (node (node (node (lf 9798992004) (lf 170428463464486) (lf 1007699) (lf 9798992004)) (node (lf 1220629) (lf 180326886834184) (lf 3244331) (lf 1220629)) (node (lf 999903581619568782) (lf 51132995510293) (lf 3457383) (lf 999903581619568782)) (node (lf 7315365933) (lf 1585320401323032608) (lf 7315365933) (lf 7315365933))) (node (node (lf 11208302727) (lf 11658900736126696767532) (lf 139104060407996) (lf 11208302727)) (node (lf 12147925125) (lf 14832771277) (lf 3375425) (lf 12147925125)) (node (lf 12953329809) (lf 14564360344) (lf 3391869) (lf 12953329809)) (node (lf 11879702671) (lf 129757942939812) (lf 11879702671) (lf 11879702671))) (node (node (lf 84122371432581) (lf 1564735) (lf 3227907) (lf 84122371432581)) (node (lf 1261025489527685140) (lf 16040730831) (lf 3195211) (lf 1261025489527685140)) (node (lf 11342749829) (lf 12839492372788973043788) (lf 11342749829) (lf 11342749829)) (node (lf 106114751783081) (lf 1639378441399271468) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 13892722831) (lf 1153027620231151792) (lf 3375385) (lf 13892722831)) (node (lf 10403094669) (lf 123709085573265) (lf 3539287) (lf 10403094669)) (node (lf 1044931881915957412) (lf 6510338139) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8855234388183685070992) (lf 132507191861423) (lf 8855234388183685070992) (lf 8855234388183685070992)))) (node (node (node (lf 2483200005) (lf 4228358203) (lf 679987) (lf 2483200005)) (node (lf 29138736029701) (lf 745549) (lf 3375413) (lf 29138736029701)) (node (lf 35736342700049) (lf 1531270608053633044) (lf 3375473) (lf 35736342700049)) (node (lf 12684992677) (lf 141302345474265) (lf 12684992677) (lf 12684992677))) (node (node (lf 22541666164743) (lf 139100906021045) (lf 17249050865) (lf 22541666164743)) (node (lf 1677910035) (lf 15906480325) (lf 3506497) (lf 1677910035)) (node (lf 12953329817) (lf 14832853147) (lf 3506557) (lf 12953329817)) (node (lf 8781505959783715618958) (lf 196819964198950) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 9731940485) (lf 12953575611) (lf 3350935) (lf 9731940485)) (node (lf 119307280507029) (lf 1712209) (lf 3342667) (lf 119307280507029)) (node (lf 2751782919) (lf 16980353243) (lf 2751782919) (lf 2751782919)) (node (lf 132504104607919) (lf 139104396091597) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 26940249612297) (lf 1153027620096835744) (lf 3490073) (lf 26940249612297)) (node (lf 14832607381) (lf 132505178579089) (lf 3211615) (lf 14832607381)) (node (lf 385069) (lf 15101321435) (lf 385069) (lf 385069)) (node (lf 483379) (lf 62129856946257) (lf 483379) (lf 483379)))) (node (node (node (lf 13221601413) (lf 1548349) (lf 68726792364093) (lf 13221601413)) (node (lf 10182981044251920580612) (lf 14631420108) (lf 3506485) (lf 10182981044251920580612)) (node (lf 1297089471455625232) (lf 120960574849172) (lf 3482023) (lf 1297089471455625232)) (node (lf 8707709976289488437388) (lf 9445746397716005191840) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 2751537157) (lf 12953559213) (lf 17248952513) (lf 2751537157)) (node (lf 204823) (lf 15906480269) (lf 3342661) (lf 204823)) (node (lf 123708011454617) (lf 53332555817045) (lf 1245208) (lf 123708011454617)) (node (lf 35737416605737) (lf 860201) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 11610988677) (lf 1564847) (lf 3514795) (lf 11610988677)) (node (lf 972865490711134356) (lf 6510223437) (lf 3424597) (lf 972865490711134356)) (node (lf 11678310534) (lf 15101305037) (lf 11678310534) (lf 11678310534)) (node (lf 132503030833321) (lf 15906480301) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 6493974569610265067656) (lf 1459212463857246212) (lf 3227941) (lf 6493974569610265067656)) (node (lf 990895282853200012) (lf 1080987069898670224) (lf 3408225) (lf 990895282853200012)) (node (lf 1532077) (lf 1827035) (lf 1532077) (lf 1532077)) (node (lf 1387141674136125460) (lf 13577312605488242360368) (lf 1387141674136125460) (lf 1387141674136125460)))) (node (node (node (lf 1105927) (lf 35738221977645) (lf 1711436585126035516) (lf 1105927)) (node (lf 10268876933) (lf 6241755205) (lf 3506487) (lf 10268876933)) (node (lf 1843361) (lf 22951903254) (lf 3449251) (lf 1843361)) (node (lf 7449468967) (lf 15839592644) (lf 7449468967) (lf 7449468967))) (node (node (lf 79790579942186610048679940) (lf 139100905971885) (lf 1157563658807279808) (lf 79790579942186610048679940)) (node (lf 10268893319) (lf 7449747535) (lf 3457353) (lf 10268893319)) (node (lf 1315075283132653572) (lf 68725987057749) (lf 1736788) (lf 1315075283132653572)) (node (lf 35737416572945) (lf 1941613) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 1171471) (lf 1441187619047702560) (lf 3522833) (lf 1171471)) (node (lf 1532059) (lf 6510223377) (lf 3359063) (lf 1532059)) (node (lf 10920940888539839889416) (lf 16980353237) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 106114751733905) (lf 7584210991) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 7674638256168252833928) (lf 14295801989) (lf 3457321) (lf 7674638256168252833928)) (node (lf 12819030159) (lf 5704933395) (lf 3514795) (lf 12819030159)) (node (lf 4094042157) (lf 53332689952801) (lf 4094042157) (lf 4094042157)) (node (lf 12617949332) (lf 9445818464107209818288) (lf 12617949332) (lf 12617949332))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109a2a3c3690635 0x152e10b854986be 0x13e6235851f09f1 0x5e22a6c2fb0639) (w 0xb32127c24f04a2 0x6a41b981090056 0x137c190402b834a 0x32c23381a588b6)) (q (w 0x153e158805c84a3 0x15460f4809303ed 0x12e42a9c53309bd 0xeb4206820a8aab) (w 0x115422b8507093e 0x54419084e309ca 0x14cc24d4455876e 0x31c10484670aaf))) (q (q (w 0x149a2acc09303d2 0x157627b855b8a52 0x10822afc0b7018d 0x154c23345618792) (w 0x159617d830c8ac7 0x159e06e809b01e1 0x134a2b4c4330849 0x14f22b5c4df0a66)) (q (w 0x12a22b6c5410256 0x14cc27a456f8a52 0x15ce28f84928ae3 0x15142bac4330a79) (w 0x141c28b84e28aef 0x15ee29484d48af3 0x15c426f457d89ee 0x13f22b8c31b09bf)))) (q (q (q (w 0x15fe25784fd89fe 0x15bc2484581870a 0xc2e17d830a8b07 0x129a2c2c4310849) (w 0x46408045878aae 0x162e0e981788b13 0x6760d0819d040d 0x7e20d0c1190205)) (q (w 0xefc213458d83d2 0x13cc266458f866a 0x16460b982910916 0x9b2133c1e104cd) (w 0x1656091859384a6 0x12360b9844f0919 0x10922cbc2530211 0x46406a45998482))) (q (q (w 0x16761af83128b37 0x125a2cfc5290921 0x168e26d85a189fe 0x98a0fcc30f03f2) (w 0x13fc26d45a58b06 0x168e2d1830e8b4f 0x5ca281c5330a05 0xcbc1cb448b8916)) (q (w 0x16661ac85988b53 0x165e09583750b2d 0x14aa2c3c58704bd 0x7da2d5c41d0ae6) (w 0x15bc29345838b06 0x16b604f80da8adf 0x12f22d7c5ab03e9 0x147422345b18a3e))))) (q (q (q (q (w 0x5e22d9c003090e 0x147c23e45b5847e 0x8be11785b488fb 0x16d622885270839) (w 0xe1c2dbc55d0839 0x116c24d820a8b73 0x16ee0f481f488b7 0x12ea2dec51d0991)) (q (w 0xa142dfc4d50a52 0xcce07083328b83 0x5e22e1c1e9040d 0x11322e2c2310486) (w 0x154c292444d889e 0x139627f84e4889f 0x26c0ff45c7893e 0x172e2ae83868b93))) (q (q (w 0x9aa2e6c5710705 0xbec18d45cf842e 0x174e16e83868ba3 0xfea2eac5b70705) (w 0x82a1fdc401031a 0xf0c20d45c78b8e 0x130627f84c08baf 0x58414484818902)) (q (w 0x11c622c84708bb3 0xc322c9c11d0b25 0x14ac26d841d080e 0x124c24b845308ae) (w 0x1124223800288af 0x114c26b830c888f 0x10740fb852b081e 0x4e41d3444988ae)))) (q (q (q (w 0x4441c34453877e 0x135e06f81048927 0x136e04982210891 0x1282241c4590905) (w 0xee414444a188b2 0x37c07b45db85ba 0x1636049858c8bbb 0x5ca24cc4590931)) (q (w 0xefc20c45b38b66 0x124e16e84928bbf 0x1786204845703ed 0x136e26d82210126) (w 0xa42243c48702e5 0x8b40bc44c98992 0x15bc20f422d847a 0xc24203841c847b))) (q (q (w 0x135622884d50a4e 0x13ec28ac5170a29 0xcca2b7c38707f2 0x14a423445e386ee) (w 0x116428d45298922 0x7fa22cc4b107f2 0x145c25f45e5831e 0x1da2f3c46d097f)) (q (w 0x13c07c40fd81fa 0x17ae25582608bd3 0x11a22f6c271061d 0x110400145ef8af6) (w 0x37408244418886 0x11fe28b847e8887 0x31a2e3c5c7063d 0xc222f7c30d0bde)))))) (q (q (q (q (q (w 0x2cc06545f184e2 0x11ae28f846a8be7 0x17de06385f58956 0xc7a2fcc27f0745) (w 0x161c2e145fb881e 0x17f606e80f48b0f 0x149c0fb84090839 0x161a228c4510922)) (q (w 0x16840fb44918442 0x137c1c2452788de 0x179c06545878642 0x179e0ee807a8b43) (w 0xe1a042c0dd0109 0xb742c345ff8afe 0x180e02380788c03 0x11ee24d853308f5))) (q (q (w 0x35a24dc0dd0201 0x137c1c04533810e 0x180e02786028c0b 0x98a122c2130489) (w 0x5241004607837e 0x17de2fb82628c13 0x182e18f840b0751 0x1f2306c2e10511)) (q (w 0x14c07c460f80ca 0x184e2df828a8c23 0x18562a6856b0619 0x185e114823702f1) (w 0xebc30cc579063d 0x186e20583ac875f 0xc7a28fc51f0a25 0xbec2b5c5650ad6)))) (q (q (q (w 0x9bc0ed824e8c3b 0x145c283461f84d2 0xfe428f84bc8a0f 0x12f601d82e10516) (w 0x85228bc61b063d 0x54102421581be 0x37c07a40138026 0x147e1e48422802b)) (q (w 0xa2a226c44d0005 0x179410046218076 0x12c625984b08bcb 0x188e11c822b02f1) (w 0xa2230ac2fb0c29 0x16f425a45558aaa 0x5c2a745bd8522 0x180e09686028a9f))) (q (q (w 0xaa25ec1c30979 0x112c001402b834e 0xe2228002834f 0x5ca222c48502e5) (w 0x131414841738912 0x121626382908897 0xa42244c4cb0521 0x133c14844c5899a)) (q (w 0xb0e26882c28523 0x117a237c4ff08dd 0x1484222445f8966 0x112e290844a888b) (w 0x1212001c5230005 0x147423144858a46 0x11de28e847688c7 0x5ca259c51d0969))))) (q (q (q (q (w 0x143424441738a1a 0x119627984648913 0x69a25ac4f309e1 0x13cc26241a789e6) (w 0x12f61dc84bc898b 0x4f40f681eb0b65 0x8220f5c1fb03ee 0x51410041ed8942)) (q (w 0x132e2d281f4898f 0xa2a266c1130ba5 0x1784224428b85ba 0x7640e681788893) (w 0x13460578446899f 0x13c616a82db0521 0x13ce1c3858f07f1 0x13fe1358215099d))) (q (q (w 0x14d2286c1c104c5 0x142c1e3451d899e 0x7c410443c7898a 0x148603081088a17) (w 0xc4a291c1510759 0xd2c14b45a58156 0xace21184250566 0x9aa2f0c14f0415)) (q (w 0xb6c1c3462584a6 0x134605984d085b7 0x1292313c33f070d 0x5ce107824d02e6) (w 0x1892126c4130839 0x5fc20f44a5886e 0x93610d824c82ff 0x17ca312c11d0949)))) (q (q (q (w 0x6040bf402f805e 0x8fc1e8842282ff 0x19c174807a847f 0x6cc0db848a87a3) (w 0x6de2fa80cc8367 0x17ce1b0834f052d 0x19c174811b00f1 0x18a625085088beb)) (q (w 0x5e2315c33f0705 0x93a0edc1db039e 0x13e41c2423f847e 0x8cc102462d819a) (w 0x129c2ab8208840b 0xf0c11e82628c5f 0x11ac2f5423d8446 0x18c602a80f88bd7))) (q (q (w 0xf3e1e7835b0841 0x1da319c06500f5 0x54c103463580c2 0x55410542078496) (w 0x122c24381a709a2 0x18e6110841a8c6f 0xc7231dc2dd0701 0x137c18e463d880e)) (q (w 0xf5421144df8706 0x48405f80d88c7f 0xf741d446418082 0x79e0d481e68c87) (w 0x19162ea840709bd 0x107a323c4370b29 0x14c03f45cb8b96 0x186e30d831a8c93))))))) (q (q (q (q (q (q (w 0x192e04f804701a5 0x15a611d835f0ad1 0x185a2bcc5790759 0x94c134842d0352) (w 0x18220d4c593023a 0x133c1324609814e 0x140c305464d824e 0x12e4144460b8aa6)) (q (w 0xd9c18084de8c9f 0x157420f44df8672 0x15761a083c10ba6 0x88c0bfc17f04c5) (w 0x194e05b831e8ca3 0x16b232ac1e903ed 0x44c06345ad8096 0x19661f2842c8caf))) (q (q (w 0x196e21681ad0211 0x80a32ec2f10731 0x1b4084465f8292 0xf8c1b8842c8cc3) (w 0x199609180d68cc7 0x10b2330c3730cc1 0xde4216466786ea 0x8e4211466987c6)) (q (w 0x7b4273442387aa 0x19ae1e9842683db 0x9a22c2c3590b09 0x18bc12f466d8246) (w 0x982338c2210cdf 0x4a41cd4673837e 0x19de1e483a08ceb 0x32a33cc11f072d)))) (q (q (q (w 0x17c084467b8072 0x2fc069405f848e 0xcc619885a88cfb 0xf622d4c3750731) (w 0xb1c21643d9832a 0x88c2eb42c7858a 0xd5c08f83948baf 0x19d61ba86748cff)) (q (w 0x1a060e282e107ed 0x1fa341c5b10955 0x1a1e177868580aa 0xff2344c2410a3d) (w 0xf8c20043e787ce 0x100609880d687fb 0x1a2e1e4842f0841 0x97a346c4310841))) (q (q (w 0x24c2af468f8442 0x1a4e12a82148d23 0x74434ac179045a 0x71c2c5469783ba) (w 0xa8c19582908b17 0x190e1d986428547 0x1a6604680950899 0x5e234dc33f09a9)) (q (w 0x113415142118422 0x10740fb841b001e 0x2fc2cd42a383ea 0x1a7619280d68b37) (w 0x11dc05d85e1027d 0x1a7e2458487034e 0xfaa0c2c185083d 0x7d20d6c1ad0596))))) (q (q (q (q (w 0x156c2cf8225030a 0x1a8613883a6830b 0xa02351c2dd07ed 0xcfc2b242af855e) (w 0x1a9616f83868acb 0xe72353c33d05b5 0x21c2ce42c5858a 0xade15b83d88b3b)) (q (w 0x1a221ecc4330845 0x10dc11f4423885e 0x8f60de823c847f 0xbda27fc11d09fd) (w 0x13fa17bc2f90526 0xcf414842f98476 0x184c18444ff866e 0x197621a865c8c27))) (q (q (w 0x1a2618180b1063d 0x1532354c327072d 0x3222b1c0c70ac6 0x13bc1b546ab816e) (w 0xaf41444485890a 0xb141cb46ad8ba2 0xbac1ab8398858b 0x6640cf83f68d5f)) (q (w 0x67e317825c8333 0x3d40d581910421 0x64608281a101e6 0x1a0d5c3d50841) (w 0x27c00342118132 0x1224275462f8132 0x4fc0d384788913 0x1ac605b856289d7)))) (q (q (q (w 0x6ca359c44d0521 0x1ad612f82630492 0x64e0ca819301f1 0x65622584e90689) (w 0x7d40fb800f09d5 0xda41b384c88897 0x13ae13986b289d3 0x1ade0f480b70411)) (q (w 0x58235cc21d0b21 0x11ee0a885c308f6 0xea235dc3c30b21 0x28c06943a9881a) (w 0x82c20786528d7b 0x1b0604f80d28d7f 0xe62361c0b90639 0xcfc26d46c586aa))) (q (q (w 0x145e05d85168d8f 0x682364c11304c1 0x34c07381010856 0x39e03080bf00f2) (w 0x4062a985030c35 0xc7a1efc3df0b21 0x6dc131442b8aa6 0x186e0448636836f)) (q (w 0x18de243814f088d 0xe0c1c2833909e1 0x2c405a844c8d97 0x88c0de825c8d9b) (w 0xfdc0c083f08d9f 0x1b46089868e8303 0x1afe05b80210d7d 0x1a7a2cdc0410b35)))))) (q (q (q (q (q (w 0x28434e46d38496 0xeae20283aa8dab 0x89e22284a3044d 0x1b02080c1510201) (w 0x2ec22344a38096 0x1b5e12484868d83 0x7d228bc1550a2d 0x126412e85c302b6)) (q (w 0x19ca0adc4b10942 0x2542234673822a 0xb0415e83f68db3 0x1b6e1ba865c857b) (w 0xfe236ec2fb063d 0xb1c17a46df838a 0x10b40f3826a8dc3 0x10cc21183d905f2))) (q (q (w 0x79e08e82530466 0x58a17cc4310b31 0x1b6a211c00b001e 0x87c0fd4599826a) (w 0xcec26441fb8276 0xa841fc46db8686 0x13ca150c4f10522 0x2e428544f3842e)) (q (w 0x1b8e0e083f88a17 0x185a372c24b0915 0x784216862507ca 0x93a373c253086e) (w 0x112a374c26f03a6 0xf341d346eb830a 0xdaa376c3bb0286 0x99a146c28d051e)))) (q (q (q (w 0x162c136423f847e 0x10cc11f4267849e 0x95c32c4235846a 0x5e2136c22f047f) (w 0x13c00e428f84ae 0x1bbe110841e8cb3 0x972378c40903e9 0x5f60fa844b02fa)) (q (w 0x86610c821f0915 0x422378c6f10839 0x5e412a842d035a 0x196e12b865a8de7) (w 0x196c117863f0de5 0x147a117c431024a 0xf6c216426d84da 0x1bce32d86f28deb))) (q (q (w 0x109237bc0bb063d 0x72403b46f98b8a 0x3cc07c80fb0b8a 0xc942d640fb809e) (w 0x1bf603280768df7 0x5e237fc4310df1 0x5e20e5c1cb03ae 0x3e407a805301be)) (q (w 0x11d409f40f58b8a 0x1b5608c86d488eb 0x6422c4c0650b11 0x196c37f470181ba) (w 0x37c2c5826a8e07 0xd6438147058c2e 0x1c1e218870386ea 0x562e2801502f1))))) (q (q (q (q (w 0x1c2608380290209 0x1c0233ec0450cf9 0x1ba43364701817a 0x13ae13a84ea8cdb) (w 0x1b6a374c2e50731 0xc240468095088e 0xa74142470b861e 0x1c3e08c869c8e1b)) (q (w 0x1a388c1ad020d 0xa5a389c0bd017e 0xe5c35782e50692 0xbb414b47158736) (w 0x1a4c0bc42e785ce 0x1a9608a86a48d27 0x194a38bc1df0a69 0x71c34945798af2))) (q (q (w 0x94c08e826503a6 0xdcc14b46938466 0x1c6e1bb82968e33 0x1a38ec1110a69) (w 0x26c05380e90e12 0x47c12b8375098e 0x1b72053c541045a 0x131e24f80e989ca)) (q (w 0x29e0a280a703f9 0x19f4069804b000d 0x1bee37d87128cfb 0xdec18286d50232) (w 0x17bc04382008e13 0xbec38485370226 0x14da384c33f028a 0x1c2405680b70daa)))) (q (q (q (w 0x29e18280a706f6 0x29e05386930a79 0x5142a2824103f9 0x2e427540a7814e) (w 0x145e28b844c83fb 0xc7c142836703f9 0xbec37b831b0a8e 0xe8400d82ae8a8f)) (q (w 0x157a00dc2010746 0x1afc06542af8bd6 0xda416a85868abf 0x1a4e06e81068bd7) (w 0xa5a35dc3c10d75 0x14ea35fc34906ae 0x38414b40a7814e 0xfe415f83f28dab))) (q (q (w 0xfce2f18296857f 0x1552384c1b504c1 0xd6433c45558062 0x1c860f085428e3f) (w 0x1c6a38cc36d0e31 0xea4104471b86f2 0x139c27184a10a0e 0x1b3414843a9863e)) (q (w 0x1c8e08785348d9b 0xfbc3858021075d 0xc1c142828705a6 0x15ec1108639083a) (w 0x138c25f84e10ab6 0x13aa1d7c2fb063e 0x37400343ef8c86 0xe3c1c587008e4b)))))))) (q (q (q (q (q (q (q (w 0xe2e08f80d70cfa 0x15ec28386430e15 0x1384271840502aa 0xbec18f83af0b8e) (w 0x141c1f7467d83d2 0x138c202841102aa 0xc7c1d7867d0b8e 0xebe04681e905f6)) (q (w 0x29a1f7c59f0dd5 0x10ac24743af875e 0x19f617d81f70a0f 0x29c0f48221075e) (w 0x14da375c0ad075f 0xe2e04380930716 0xb0422e8681007d 0x13ac00185d10d5a))) (q (q (w 0x14542d3830f04ea 0x2e401fc553097e 0x125424b80b70176 0x7dc33e833b091e) (w 0x150c375838b0892 0x8840f482fb086a 0x1b4a1c5c159014e 0x61410481f5049a)) (q (w 0x138425084990ab6 0x11760f4822109ce 0x19f6258849902f9 0x112c2e881bd0579) (w 0x130424c85530a32 0xb4c14284c30972 0x56434c83070522 0x125a2e8c0a703d2)))) (q (q (q (w 0x7dc2478495007e 0xbec1a1833b0ba2 0x29c0f4822102b2 0x123c2a986dc807f) (w 0xe2c2a246818aa2 0x1a0605b86808717 0x25422ec45d063d 0xbec0568449011a)) (q (w 0x1c3a34cc33f0442 0x1a642248087060a 0x1b1c110833f0a6e 0xe2c05385450a82) (w 0x5ac0d181568717 0x17ac2c841a382da 0x7dc124821f04b6 0x54c25084990412))) (q (q (w 0x7a418f85c709ce 0x154c25f85468d33 0x1ab624784950a8f 0x134e269854709b1) (w 0x151e1c584390a79 0x1b4e1a1833b0b21 0x1c4a2a3c5470a81 0xc1419281230b5a)) (q (w 0x14f429b86dd86f6 0x5ca393c5470716 0x1cae10587298336 0x894250872d8d6e) (w 0x24c186844909ba 0xcfc17d81e90e4e 0x29c2a380ad0a8a 0x21c2b547278716))))) (q (q (q (q (w 0xbec18281230d3a 0x14f42b5c33f06f6 0xe2c39385470a8a 0x13ac143472f8a6e) (w 0x3641b48367005a 0xc1416e83250702 0x13dc05c80bb06f6 0xc3426c857b097e)) (q (w 0xc14091869d010e 0x151419f837b05f6 0x14dc21b85430e5e 0xe2c29e85470e4e) (w 0x8940cc81728e4f 0x1a442a8820b06fe 0x128430a81e90d6e 0x145426e849908e2))) (q (q (w 0xbec049830d09b2 0x10dc2a18545067e 0x14f405385470e4e 0x5ce39380b70716) (w 0xdfe16e86050635 0xd9c27585c10e15 0x1c4a1c5c2fb06d2 0xa043764547813e)) (q (w 0xeec0a381a28b83 0x68e38980bf0096 0x15140d186eb0a85 0x135a0d1c5370a7a) (w 0x128c2e044d784aa 0x150409886af060a 0xf8c1e683fe8947 0x135c251817887ff)))) (q (q (q (w 0x150409883750cb6 0xaf41f082c28947 0x13240da819d05a6 0x111c13984110916) (w 0xc2420e824d034e 0x14442d38531012a 0x12642b98457093a 0x112c01f83ef092e)) (q (w 0x150c1d780b90176 0x135c0bc817b0946 0x5cc0ac83750cb6 0x14f409881e90442) (w 0x150417d80a70a8a 0x117201fc1a30a6e 0x1c4c0048449011a 0x29c11082fb015a))) (q (q (w 0x21c387419d867e 0x884182819d0892 0xcfc1bd8537014e 0xfe2a2853d007e) (w 0x43c01c81c5036d 0xbb42a18535033b 0xb141b7829705d6 0x30c193839d072e)) (q (w 0xc1426d8335023e 0x150405380930442 0x14f401f854502e6 0x29c29e803f0d8e) (w 0x7842c9403f8a8a 0x162c114866c8347 0xfc29b81370b26 0x15f41c0413782e6)))))) (q (q (q (q (q (w 0x2e405d838b061a 0xbec332856b010e 0x1b7416e833f014e 0xc1409b8541064a) (w 0xfc0d185430a6e 0xe7209bc1730a8a 0xdcc14b86bf05d6 0xc9c095871506de)) (q (w 0x15420d1c3050186 0x78425281b7842e 0xc3426e8499023a 0x150419f82fb0126) (w 0x15140b980a70346 0x1c420d1c137007e 0xa9c16382970662 0x10b409583970736))) (q (q (w 0x41a114c25306ea 0xc9c11442bd8e0a 0x30c01f8173060a 0x9aa161c1a3026e) (w 0x94c0ef8127036e 0x126427b84930a6a 0xcfc18684dd0af6 0x68c2a182c30a82)) (q (w 0xbec01f81370126 0xfe2a28173014e 0x3ca09bc3750cf1 0x894394417381c2) (w 0x1a7402282108347 0x4642d6871301b2 0x8601082888423 0xc1421883250421)))) (q (q (q (w 0x982108c537007e 0x82161c115038a 0x1bdc27185c7097e 0xbec269830e8043) (w 0xb141398698858b 0xd9c16e80a705f6 0xcf419b85d0858b 0x8241c2838104b6)) (q (w 0x139c2a984a109ea 0x7a417d854d0042 0x86053808d05ba 0xb0a0f6c1ed0a99) (w 0xb0e17181150b02 0xa1c16c80350d99 0xc3c26c84bf050a 0x2c605882fb09d6))) (q (q (w 0xcc601f84310a81 0x84405380930589 0xcc421785430aea 0x2d405842c5807e) (w 0xd9c2178543058a 0x24c01f833106d2 0x158a058c0a70422 0x10542bb80930226)) (q (w 0x8440588331016e 0x171a058c03f014e 0x92c2d940b582aa 0x92437242118492) (w 0x8e41158266858b 0x1b82115c1230cda 0x1bfc07d83d304ae 0x27c1cc85610842))))) (q (q (q (q (w 0xdd4389804b06b2 0x49438140fb824a 0xfc29b80b101f6 0xfa41f940fb8a82) (w 0xf4c2e28257085a 0x1bea092c421084a 0x14dc08c837b060a 0x18fc0bc423981f6)) (q (w 0x99e32d84d70b8a 0xfc1b281190472 0xf9a11cc5370162 0x147c11885c50396) (w 0x1c6a0e5c3bb0792 0x496092842107a6 0x2b42a180210c29 0x1c6c14b82670396))) (q (q (w 0x49419a8361069e 0x2c401f82390232 0x14f2010c0fb0a6e 0xfc29b80210456) (w 0xc9c38f40218162 0x1504061830506ca 0x139c24c855081f7 0x1ac42a681ed04b6)) (q (w 0x8ae05b81e90126 0x87c2a840fb81f6 0x924125859f091a 0x15642f7846909fe) (w 0x3ec089865706d2 0xfc17d80b70456 0x29c01080930162 0x30c18286a881f7)))) (q (q (q (w 0x8ae2a0812b06ca 0x8aa118c2470b9d 0x89a115c54106b2 0x16340cd820f0306) (w 0x128424c820b0aa2 0x8ac2a681ed09ce 0xfc20a81e9016e 0x14f405380210162)) (q (w 0x71c15e419b81f6 0x8ec373826b035a 0xd94129842d023a 0x91c38b826a841f) (w 0x1ac40f6810d0222 0x7a405b823b041e 0x24c07d853d0336 0xfc05380b10042))) (q (q (w 0x109424c81b68043 0x185418e833509ce 0xa0201fc09305f6 0x2ec05a40a7800a) (w 0x2d60a785c68163 0x7da088c03b0bb5 0x82a0a7c1e90d5a 0x66e05b81e9098e)) (q (w 0x184a034c06902f1 0xec17083350d42 0x6240c6851d0852 0x150c1de824f02ee) (w 0x4bc134826f0c3e 0x5de1db815905f6 0x8413783b30e41 0x14dc09181770a72))))))) (q (q (q (q (q (q (w 0x5de20a85770476 0x79a0c4c1510335 0x2dc01f418d86ca 0x62429d403f841e) (w 0x6de1d985428337 0x14ec0cd803f0a71 0x2dc0c68454807f 0x150a0c6c03f02b2)) (q (w 0x14e401083b3046a 0x10542bb803f031a 0x183a01fc53d02ee 0x954147417783a2) (w 0x49407780d6831b 0x171c29b80ad0232 0x85c0f4868102a2 0x14ec29c82fb0a3e))) (q (q (w 0x3be2178305064a 0x66e21d83590ac1 0xf431640ef81de 0x12640fd403d8226) (w 0xcf419b84e7078e 0x10541bf831b07ba 0xc3a0f3c03f05f6 0x134c05885c703fa)) (q (w 0x7b617d81e902a2 0xfe20fdc3bf0dc5 0x138c28a86a303ce 0x7041dc82fb0636) (w 0xa2a0f3c2dd007e 0x2e00584230902 0xf7a107c3590df1 0x1604131422787ba)))) (q (q (q (w 0x7d211ac1150457 0x27c2f442398276 0x9562c285408477 0x150421883590249) (w 0xda41b381ec824b 0x150c1dc82dd03ce 0x53a0f3c21704aa 0x4942a183b905ba)) (q (w 0x14ec29c80ef03ce 0x496020800681df 0x1a7205ac0bb0169 0x171c05681190e0e) (w 0xbec18281e902a2 0x24c29b80870a72 0x8a20a7c53b01de 0x4640c841e78872))) (q (q (w 0x39e08d80e68323 0x7fa0f6c375045d 0x1c02114c2410156 0x104073422f8132) (w 0xb6401b86b281cf 0x43c01c80cc806f 0x96e1f4829684ab 0x17ca133c23f0df1)) (q (w 0x72e345842f0396 0xfc07780fb036e 0x9be31483ac81df 0xee41428037050d) (w 0xc3419a868a806f 0xbec18d84e10af6 0xa2c1b2826c8517 0x9b60778543085e))))) (q (q (q (q (w 0x60c0a883b502b9 0x11fc28086a70b22 0x11b423882490496 0x44c32b82af0bee) (w 0xbe42a0415d8382 0xa2e22d84668307 0xb7417d85710709 0x1cc38d81a0851f)) (q (w 0x1c2b380dd00aa 0x28406a8041008e 0x43408a85350482 0x13ec279826280e7) (w 0x130425f84b10a32 0xd9c27580370986 0xc94039828f06d2 0xee4182837b05ba))) (q (q (w 0x2e4056803f0382 0xde05b85370176 0x14dc01b81ed0a81 0xfb407780ad016e) (w 0xd9c0ae403784da 0xf616e803d06d2 0x1b8c1c082410b1d 0x138c2a9851509ea)) (q (w 0xfc1dc82fb063a 0x92c246415d85ba 0xc2c15081870492 0x15ec28a826304c2) (w 0x140427b84fb0962 0x143a0c3c3870ade 0x109c1df83f90856 0xb7417d83350482)))) (q (q (q (w 0x904050865e8343 0x6840c380730e26 0x14dc0ae836906ce 0xdec16e8325007a) (w 0x7041dc80ef060a 0x14e401b826d007e 0x3ea01bc0ef0306 0xfc13680370766)) (q (w 0xf60708104806f 0x2dc2bc840d0b8d 0x21c12081fe807f 0x35201bc14f006e) (w 0xbac38c4073808e 0x157a077c39d072e 0x12ac2ab855308d6 0x72c01b40fb894e))) (q (q (w 0x8601b8021036e 0x3e201bc4f9018d 0x4220a7c04f0152 0x60e1b9815d80ce) (w 0x61e1a5835b052d 0x17f20d0c3d30841 0x9e414b409d813a 0x72e1af8332836f)) (q (w 0x19ea0f6c13b0d3d 0x7a40f64241821e 0x1104230809683db 0xa3e18186c284db) (w 0x2a07ac11b01e9 0x9b2005c3b90022 0x70411540818102 0x18403c422b85ba)))))) (q (q (q (q (q (w 0xc8c05184008543 0xaf605d85e0855f 0x682136c00f04d9 0x61e1bc871b030e) (w 0x68606385290ca9 0x14d2063c527018d 0x168414440398072 0x82c205826e85b3)) (q (w 0xfc207826f8b8e 0xbe61298668807f 0xfa141c2830599 0xb360a8803f816e) (w 0xc2e30582470de9 0x5e2166c3b70599 0x6f416241d183a2 0xd1a12fc26304be))) (q (q (w 0x10406943318912 0xefc09c83a48667 0x18841fc816304e2 0x1b0219bc1c30076) (w 0x3413b433d8172 0x13a21a3c289050a 0x97a1a5c3470966 0x113210cc4c50432)) (q (w 0x99a1a7c08f0112 0x441434267885e 0xcbe197836286b3 0x7d21adc14d0c6d) (w 0x7a4250849903da 0xd8e1dc86a283eb 0x6a21b7c1150709 0x9d40fc41a986ea)))) (q (q (q (w 0x3418841f9827a 0x14042388091019a 0x178a006c4f70af6 0xecc1424373869a) (w 0xe2e1e1844a850b 0x121a1cbc155007d 0x67a1cec651049a 0x89411c419f858a)) (q (w 0xcde17083368473 0xeb620984110d75 0x1ae212ec22104b9 0xbb433f43af844a) (w 0xed614f870c85db 0x1b621b0c3610cd5 0x43c13143c7811a 0x4ac2d443c9838a))) (q (q (w 0xcec20e412b8872 0x97c11182c487bf 0xf9e0f4867087c3 0x2460458091034d) (w 0x3c21f7c33f0701 0x101c18f43f380a6 0xc242df82848803 0x224001440b85f6)) (q (w 0x10862ad841e8007 0x1bc2212c1150c0d 0x1072214c59f0ab6 0xd041c3442b880a) (w 0x1da220c2d70877 0x13da164c07f0592 0x17fc21244558852 0x544137445785be))))) (q (q (q (q (w 0x116e0e0825c84df 0x10620ddc1bb0589 0xb442c344198802 0xa2c06542d186d2) (w 0xd6a145c03102aa 0x374079445d843a 0x8be08c822e88c3 0x916079824501f1)) (q (w 0xc4a14dc29b04ed 0x9fc32c446b869a 0xc4e1aa831288db 0xd6a23fc5b70701) (w 0x384083435b83de 0x187c0e786168903 0xfe20e7c593023a 0x3c20dcc3b90372))) (q (q (w 0xdc1c3448981be 0xd40188446806f 0x16602c82b8888f 0x5ca150c0410541) (w 0xa6c1434173869a 0x18403d429b8512 0x133c30b85dc80f7 0x10bc1e741cd839a)) (q (w 0xaac15a8394879f 0x5c1588280856b 0xe0478002802f 0x14fa140c1b7073d) (w 0x2fc19942b18042 0x10be09a865c8667 0xbe2246c0df020d 0x4b411d42f9886e)))) (q (q (q (w 0x60e09481828477 0x732054c0a908d9 0xedc13741cd8266 0x7e604a81f888db) (w 0x115a059c0b30515 0x114c214428b822a 0x156c13883070dde 0x64c12243078442)) (q (w 0xcac20e4453856e 0x63c00e44578822 0xa9c152824501f2 0x124e2a98652831f) (w 0xf2251c5c50a91 0xcca01ec3770232 0xbfc27543338242 0xbf6188830d05fa))) (q (q (w 0xd9c14884f10875 0x189a17fc6cb06d2 0x7bc337430d8226 0x2dc07d421b8436) (w 0x154c2fd820881f7 0x7740e8443b8aae 0x122e048848a83a3 0x69c1ce83e10e11)) (q (w 0x32c0458031088e 0x12c4238855b0cae 0x22e2e9850109ee 0x103420786190a45) (w 0xbec184439d88da 0x101c2da43e1867e 0x92c364440d89ee 0x22c2688487036a))))))))) (q (q (q (q (q (q (q (q (w 0x1404258823d001a 0x174c27b855b049a 0xc042e6408b8226 0x14c2f341b586ce) (w 0x1ce04f8072881f 0xe7c1d281470779 0x11161258444873f 0x19320dcc3c30371)) (q (w 0x1ba2252c0f101be 0x92c36b437186e2 0x11dc23280970a16 0x4fe007813f08f2) (w 0x73630b81cd0df9 0x133c0ec824f0919 0x7c60f8835a83b3 0x2dc35b82250e55))) (q (q (w 0x126425081e90caa 0xd6e049856509ba 0xe0a183c30709a9 0x9f414b445588aa) (w 0x1026204863884fb 0x7da232c11f0489 0x8b407c44098812 0xd6e363835a88ef)) (q (w 0x19ba197c32f01e1 0x2ac1024479858a 0x6cc36442058a76 0x82c0d181f68367) (w 0x2dc24f84970d6e 0x88432a41a383d2 0x156c257817e8417 0x5fe111846908de)))) (q (q (q (w 0x8d210dc2490435 0x2ec1904235838a 0xce4208847e88df 0x130600781a688ff) (w 0xcfc11083070891 0x8240f8820c860f 0x56e0f4815a83e3 0xa82106c22508b9)) (q (w 0x7fc29d41218242 0x56c15e821083ff 0x41a108c1e90942 0xfca150c06504ae) (w 0x3741508695045a 0x14c34a409b8136 0x22a078c2a101e2 0x13c17a408b867e))) (q (q (w 0x14ea17ac6d501e6 0x4c41cd42298452 0xfce12484448737 0xd1a119c2330a75) (w 0xda41c044458782 0x79434242d585aa 0x76c312445d8266 0x5761bc815c898f)) (q (w 0x133e01a808f0191 0x5560a981550915 0x6d2245c0ab0a75 0x9e418c41b58672) (w 0x28429d431986ba 0x134611084488143 0x39608580e50211 0x42e20883390ba9))))) (q (q (q (q (w 0x60c08282ed0da9 0x2ae05584768307 0x14ea100c2010a75 0x80c29d40a5814a) (w 0x5160a2853a8407 0x14ea0a4c1490a75 0x4c29d422d845a 0xce62f2853a8027)) (q (w 0x14ea23bc6090a75 0x1a5429d44d38d2e 0x13662e4853a89ab 0x91200dc01b0a75) (w 0x7cc0c7424583e6 0x114e0f98452831f 0x14ea0f9c1f308c9 0x3c429d409b8136))) (q (q (w 0x11962d2853a81e3 0x832055c0ab0a75 0x27c32c420d827a 0xd341ae829689e3) (w 0x100c15283a6869b 0x184426a44f38796 0x47c34944f9845a 0xc4e191831289ff)) (q (w 0x3c607882a10459 0x17e038805f04c1 0x1c61b68349085d 0x8b62cf855b0811) (w 0x1512130c11f0d5d 0xfcc23a42a18042 0xfce05b81a086db 0xdba204c4350cc5)))) (q (q (q (w 0x13c1e8436f85be 0x11c0c7442f89a6 0xb741f7418f80aa 0xfc616983f087df) (w 0xcba0ccc1990755 0xac2156c017055a 0x28c158432f8ad2 0x11d611780068757)) (q (w 0xac41af827f062d 0x1a1d5c7130756 0x147629c80490086 0x3e21efc41107bd) (w 0x51429c42ad855a 0x147e04980c6828b 0x14e2293c2e10dbd 0xf84150416d82da))) (q (q (w 0x134c32484d487c3 0x1c4c290417782ee 0x8cc0ff4521800e 0x116022853883ff) (w 0x17620ffc0a103fd 0x28c189453b82a2 0x5ae0b585388627 0x2022a4c0610e49)) (q (w 0xa9400e4081801e 0x1536096864a854b 0xdc2039c12d00e5 0xbbc22e4371886a) (w 0x117602384f085df 0x6a2278c62b0541 0xedc08041a98872 0x76608e81d88203)))))) (q (q (q (q (q (w 0x732116c2210459 0xb8c11a4127824e 0x3c608d80f0839b 0x7b211ac11b09f1) (w 0x46c25241ed827a 0x67e0f4819e85c7 0x14e20e9c1d30a71 0x75c29c41d583aa)) (q (w 0x5060a0853883af 0x14e20e3c1c70a71 0x78429c41df83be 0xeee1dd853883c3) (w 0x14e20f1c1e30a71 0x13429c41c98392 0x12e0258538809b 0x14e2024c0490a71))) (q (q (w 0x50c29c40438086 0x51e0a385388287 0x14e20b3c1670a71 0x5a429c416582ca) (w 0x5660ac83bc82d3 0xb5c1a083c50b95 0xb5e0d38291058a 0x5a60eb814302d1)) (q (w 0x1440ea804900fd 0x109c16e81fa877b 0x97a0fdc5410a86 0x14bc37844278b06) (w 0x129626e85a70932 0xecc2a183cb0501 0x137614a82930762 0x78421e83bb0805)))) (q (q (q (w 0x14d401c860c89f3 0xd44155812a8a73 0x157e154812a8ab3 0x1bcc1ed80ad0c15) (w 0xae41c883890cce 0xdec2b6824f0abe 0xe92127c3ed04b2 0x12e412783d70286)) (q (w 0xf2c27c424f8a72 0x156415c42eb85d6 0x93a27cc27906a2 0xa5427c82e70556) (w 0x9e4191853709ba 0x157c175854306a2 0xc8c29b82cd06a2 0xbae1668536849f))) (q (q (w 0xeec14044f98646 0x13e414a82930796 0x14e434183c88503 0x88402a82938a6a) (w 0x13741d28537028a 0x150c27c853d0646 0x151412782790502 0x12c422f805e874b)) (q (w 0x71416c84c3015a 0x14d401c8539021e 0xb3c1c9838905ce 0xae434683a480bf) (w 0x14f4140854300be 0x9e41918537049e 0xe2614a84dd06a2 0xc5a1c9c3dd07e1))))) (q (q (q (q (w 0xe9620886390916 0xc041d284930a49 0xa6a1d2c3230a6e 0x12cc22380cd06b2) (w 0x145434483930992 0x14b423885530b62 0xd6629885250a56 0x132425b82d3068d)) (q (w 0xd40188447089a 0x85c24580f88063 0x65401ac41f0dde 0x4d4018828905a6) (w 0xf26182837b0a72 0x14d40ca81350069 0xc141bd85270726 0x16c434483c8806b))) (q (q (w 0xd428785130aa6 0xc141d28359006b 0x151429e83230a6e 0xa6c00886aa86b3) (w 0xe4c14384c90966 0x16c428a86890062 0x14ac29684710aa6 0xc1401a85310a4a)) (q (w 0x2ac0e486328023 0x194c270855b0c72 0x14d400884110602 0x15141ac810d021e) (w 0xe241df83d3056e 0x137414a829900be 0x13e429e83230a6e 0xd4413c82810a86)))) (q (q (q (w 0x6a429e4011849e 0x131419e819e8063 0x10441e084c9006b 0x17e110841d083e) (w 0x140c298842b0a45 0x592055c48f0932 0x168c10541658362 0x37c0348006849f)) (q (w 0x1a6082810901ba 0xa7424240df831a 0x82c04085ba84f3 0x5ae0a3816a8503) (w 0x18d214ac0810ca9 0x75c201429b8086 0xe6a0ebc3bb079a 0xb941ff429d85ca))) (q (q (w 0x114025800686a3 0x12e3438296808b 0xc4410b80870559 0x15ec13880170d36) (w 0x18c14b42ad867e 0xb9c03d807d00aa 0xc46033829680c7 0x13cc14b82e507f9)) (q (w 0xb9621a83bb028a 0x9940e981c709a9 0xd661198253023a 0xe2621b81e10b29) (w 0xf7c26483c1083d 0x52c0b2439b8db6 0x65c15482f282cb 0x65e029807f0592))))))) (q (q (q (q (q (q (w 0x46c02981d500fd 0x1940e481ae8553 0xe960968630835f 0xb6a1e4c3d30d19) (w 0x38407842db8682 0x9e418e40f186ee 0x104437182bf083e 0x88c2eb83c3080e)) (q (w 0x19c35f42238382 0x421181ea84f3 0x7ae0f482388003 0x69c04880af0cad) (w 0x2be11085ae8123 0x12e21780470095 0x3ca0adc22102b5 0x15402180490e4a))) (q (q (w 0x10e0f1868706ba 0x1a1a11cc0a30749 0xc4403e412d825a 0x78c03ec11b0d0e) (w 0xba414b42bf809a 0x78c343807d0623 0x41406e804480fb 0x13c02980de863b)) (q (w 0x1f608d807c81bf 0x9540668535005a 0xb7c15f8534819b 0x14a40664255859e) (w 0x3c30d40cd8416 0x16ec1058249037a 0x12643688263040e 0x7a411084b10942)))) (q (q (q (w 0x13ec28a81fa837b 0xdec1158385042e 0x7ee2a182dd0772 0x14740038019032d) (w 0x3d407b829b01ba 0x75412181750236 0x13c003401980a6 0x147409a82c900c6)) (q (w 0x1fc02a829681ef 0x147409a82e701ee 0x10d4130829680ff 0x1bf207bc11f06e2) (w 0x12409341358392 0x12608e814f009e 0x49e01682ef0071 0x16420a7c43d039d))) (q (q (w 0x145432182270332 0x104420983c30a06 0x172c27a84fb080a 0xb742e9855d0b72) (w 0x65e2d5865482eb 0x1120ccc3d1052d 0x26606c80d70132 0x1a0e7c6410c5d)) (q (w 0x5e2121c3330a9a 0xafe09a85c50912 0xbcc0c782a708e9 0x75406f82a90592) (w 0x145419b418f8c5e 0x60628a8180854f 0x1bba177c55b0735 0x14c41038643075a))))) (q (q (q (q (w 0x1264202849d0a0a 0x7a4105819708a2 0x4414b42078442 0x14f41978544866f) (w 0x22422382d8865f 0xb741be84e907e6 0x6942474371816e 0xd3a0d2c0b70caa)) (q (w 0x13b419081a50aaa 0x2dc0ca834505a6 0x2dc0f4872c832b 0x6a60d48540834b) (w 0xdc2008c0110631 0xda41b38341075e 0x68c27284008633 0x12ea0cbc0b7032e))) (q (q (w 0xa4414483c10842 0x5d40cb834f018a 0x5d616e83b3072e 0x127c2ad84e50831) (w 0x8940d286bb093a 0xda418c8175043a 0xfc0a980b706ce 0x3b414d41758766)) (q (w 0x20c060826b0a72 0x165c08381c70972 0xf6c0d683eb0c16 0x94c0958667058e) (w 0x2dc2a183b30ada 0x150421c8537059a 0x15041b283550a7a 0x14dc2a1832f02ea)))) (q (q (q (w 0xa2406281a28107 0x2dc1d982dd0c02 0xed4196819481db 0x2241c5841f0836) (w 0x10e413582170caa 0x77c09980ed0a82 0x12fc35b8539048e 0x139425084990ab6)) (q (w 0xc8427384e109c6 0x7a4197853d0106 0x14dc1cb82cd016e 0x20e18285430766) (w 0x89420b83930da5 0x1a0430e8519043a 0x20c29f809301d2 0x14dc05b803f02a6))) (q (q (w 0x20e2a183b3065e 0x16e02d83d70571 0x130c238859d0cad 0xa8405b8331076a) (w 0x3d41ed81ae81db 0xdc27a80870c16 0x640c680ed099a 0xfc01c814b06be)) (q (w 0x180423682d906ce 0x7a41bd832905ba 0x20c08980b70bd6 0x151415883b30a6e) (w 0x145c17f40378a86 0x142404780890766 0x6f40d084e70a02 0x150c05b80370442)))))) (q (q (q (q (q (w 0xde29b80830226 0x8f4298821106d9 0x10441958457015e 0x4414b82bb090a) (w 0x4611081e90a82 0x12d400180fb04bd 0xa3400840af89de 0x224047808707ce)) (q (w 0x7a405b80c7015e 0xdcc12d40118442 0x634333820f0792 0x2be21883530356) (w 0x69c27384b104bd 0x4404780890642 0x88405b81e9018e 0xc7a008c3b3072e))) (q (q (w 0x31e1808457089e 0x81c11684bb0769 0x121427783c10006 0x88405b80c706d6) (w 0xed413b4003872e 0xd3c0c28287096e 0x19542dd836d018a 0x126425f86b7099e)) (q (w 0x138427184a108e2 0xaec001832109ce 0x14d41738395066e 0xc141668011021e) (w 0xecc1cb80b703d2 0x88408f83550a86 0xdd41b985410a8a 0x15040418537015e)))) (q (q (q (w 0x1fc29a4003806e 0x462a181b1038a 0xb9a03fc45904c5 0x6741ca85350bc6) (w 0x8840498543064e 0x136c08f8375066a 0x14fc15080830a6e 0xe01b85410006)) (q (w 0x167c21d82310ca9 0xde064846908ce 0x150412880430e39 0xdc3338365010e) (w 0x185c09383e5047e 0x4741b98625052e 0x10dc29b82cd03c2 0x14f4129800305f2))) (q (q (w 0x10f40f08230806f 0x15b40c486b70aa2 0xd6c24f84970a82 0x14dc29e800301d2) (w 0x2dc01b853f0542 0x1c6c13340378a6e 0xac4021c35f079e 0xb5a049c5450107)) (q (w 0x23c044834f05a2 0x33405b83e70166 0xdcc110800303d2 0x1b1c29f8113036a) (w 0xe2044c537006e 0x24a01cc02d00fa 0xbac2a080030112 0xc0cd85448113))))) (q (q (q (q (w 0xdcc07b408f8112 0x147c29f809386aa 0x14dc00181e9016e 0xdc04782210112) (w 0x19d43628326811f 0x2be178811f086a 0xdd40578723011d 0x22401b80030a6e)) (q (w 0x71c31182688007 0x10cc2ca812304a6 0x151429e8003006f 0x23e0f4846c8113) (w 0xdc2a240af8112 0x2ce0f4826e806f 0x9fc00e82b7073d 0x28c0698713028e))) (q (q (w 0x110a062c4150006 0x2f60018045017a 0x94c0918365018a 0x31629e80af0006) (w 0x2f406c854701b5 0x48c1b2837b064a 0x14f406282530006 0x11141ee85bc817b)) (q (w 0x1c4a062c3f907ee 0x31403785350092 0xcd41a080a301a6 0x13d41448381005a) (w 0x138c2a984bf0a2a 0xecc3008321021a 0x150c16e847f0006 0x18f420e4049860a)))) (q (q (q (w 0x13dc27a855b0aa6 0x14fc19f806f8c76 0x2bc29e80bd0092 0x8dc2a740498a86) (w 0x37404e831701e6 0x7843238002813b 0x2ca024c53d0092 0x122057c5430772)) (q (w 0x11435e4049811e 0x41404c80dd064a 0x94c001812306ca 0x10341bf409986f6) (w 0x272059c2dd0702 0x28c0698045009a 0x48c19a833f0a7e 0x264059409d8006))) (q (q (w 0x2b40448543013a 0xc1c480490a7a 0xf5402e40898a7a 0x61c379405d87a6) (w 0x7b204cc43307b2 0x58c151814d0826 0x120c24c855b02c2 0x44426184bb0942)) (q (w 0x2ec05c81e906d2 0x2760e1803b0772 0xe8c00380e3036d 0x2ac2dd81390bf2) (w 0x2ae2a183b902b2 0xec1db81010c9d 0xb541cd40bd85be 0x1a6c2d384f70a5e)))))))) (q (q (q (q (q (q (q (w 0x262062c33f07c2 0x2b429e80030246 0x31e2a282b10092 0x120c24c829502bd) (w 0x2ec0a882890986 0x14fc05180d3005a 0xb7405680c3067e 0x150c00181230772)) (q (w 0x1840ae80aa8193 0x27408281090a6a 0x150c05680b306ca 0x4f421484ba80c3) (w 0x13a4259833d068e 0xc0918060813b 0x1122030c0c904a6 0x18429f83250a66))) (q (q (w 0x14f400181230192 0xdec0448049015a 0xd9405e4061818e 0x76c29a8213020a) (w 0x191c129861f03ca 0x2b40018123086e 0x224024853d00c2 0x18638980688093)) (q (w 0x48c04c80ad015d 0xc01b82b10006 0xacc17c853d0a8a 0x14f42a285770562) (w 0x5e201bc049042e 0x9940e381d3042a 0x124097821704a6 0x1482044c0030a7a)))) (q (q (q (w 0x152204cc22f0476 0x1ce084810500e6 0x120c0b0820d02c5 0xec0e181110986) (w 0xd3411c40ab8772 0x2be05780888167 0xa403a862f05c5 0x99432681d909ae)) (q (w 0x2aa03ac12f04a6 0x2242a180af0172 0xdc1b280750a6a 0xc29e8049042e) (w 0x22405e8534806f 0xc940e74037806e 0xde402a80b305c6 0x94c01b80750e36))) (q (q (w 0x14f4024821706f6 0x85426340378006 0x14f401b807584a6 0x109201bc049042e) (w 0x492024c36f0afe 0x17d41a64089808e 0x77434381988157 0xc0518173048a)) (q (w 0x2f61af80f4815f 0xdc12c80ab015d 0x7413d82f28157 0xef402881410592) (w 0x167c225405183aa 0xa5c1d5815c815f 0x13140e282990a6a 0x31e08c825f04c6))))) (q (q (q (q (w 0xe1c198829f0509 0x12ac25785b109fa 0xda41b3854305ba 0x1b41f482828193) (w 0xa5c17b8015000a 0xd8404c819300ba 0x31c10b854b01f2 0xd9c08c837b0192)) (q (w 0xd7c010841506d2 0x150c01b83650396 0x1600182b10146 0x63412b81930945) (w 0xac41af80a3000a 0x862002c0030232 0x92c25384f505b6 0x424056866f0c16))) (q (q (w 0x4640f483b3035a 0xd9c1b280030a86 0xf6c01b822106d2 0xdec21f8365085a) (w 0x5601b854504b2 0x12a401180b9015d 0x1a3c24883e702f6 0x88400a8247031a)) (q (w 0xdc0f480050a8a 0x28c06f82be800b 0xac41af83ab0032 0x5e2010c04d0232) (w 0x1c4c028804f026a 0x13408c848d0212 0x10fc21681ad0146 0x138437b83c68047)))) (q (q (q (w 0x117413882ad018a 0x13440398713028e 0x8c29f832505f6 0x1514110811904b2) (w 0xc1bd85430042 0x3fc0c74051806e 0x14c0ea829b00ee 0x840288053831a)) (q (w 0x4541be8535009a 0x9641bd8365000a 0x1600180370232 0x3e40d3800900b9) (w 0x85c10f854b058a 0x46429a81cd0586 0x11bc1478543006e 0xc15880a306be))) (q (q (w 0x1c6c02a82be80bb 0x134010801900db 0xac41af80a300ba 0x14001811906f6) (w 0x16ec260825e80bb 0x1742a282210416 0x12642a9828f08de 0xe1428084f50962)) (q (w 0x1401b854305ba 0x64051806c80bb 0x464158835f0042 0xcfc29f4019809a) (w 0x151412c802300a2 0x17408a85350032 0x14c001837b006e 0x64026811904b2)))))) (q (q (q (q (q (w 0xdc02e81150a6a 0x3f2010c00306f6 0x2cc07982450316 0x15408c80a306ba) (w 0x126405d844a8047 0x13dc0378185011a 0xfbc19f84d10a02 0x1c6c1bc80230a7e)) (q (w 0x642a282210042 0x17408a8535009a 0x96400181e9000a 0x162a1837b006e) (w 0x8642b7829f0979 0x19cc2a5824b077e 0xee40e082dd084a 0x7ec1b483670a86))) (q (q (w 0xdc00282b106be 0x16c423e82a68033 0xee400c84ab095a 0x90a00cc543000a) (w 0x8bc00c85350756 0x28c1af81fb06ca 0xdc00280030562 0x95c032849a8033)) (q (w 0x14d41d580bd0486 0xdc08c8019022a 0x6600182b10146 0x91c2ab833d03e1) (w 0xf041e1813d0992 0xd9c1b48015094e 0x8ac286807f0996 0x141dc81c105ba)))) (q (q (q (w 0x642a282210a86 0x17a00ac1e9006e 0x156c0c2824b0002 0x1444241849902b6) (w 0x7a411081c10a36 0x131404e819e8003 0x437181b90782 0xb741b3836906fa)) (q (w 0x611083b90382 0xb14147800b034d 0x154c15e81eb0416 0x143c250849902b6) (w 0x2e0f481c10a36 0x155c2cf82810411 0x139c25384a908de 0x7a4110815b08b6))) (q (q (w 0x8412482268043 0x1b8c1b181b90782 0xc14000847f0016 0x70416e80030186) (w 0x642a282210772 0x542a18037000a 0x1602387128003 0x1344043869d01b6)) (q (w 0x14fc192800b867e 0x5408a85350002 0xdc1bd80030232 0x98a000c0190a8a) (w 0x56110868f0376 0xcf404b8303063d 0x167c10585bb001e 0x5425384a90aa6))))) (q (q (q (q (w 0x88427484c508c6 0x10a2007c36906ce 0xf142508451027e 0x11042e5850109ee) (w 0x1f200ac2210682 0x11bc1364019809a 0x154c10585bb051e 0xe1428084f50932)) (q (w 0x5400c8535001e 0x30c182837304aa 0xdc11080010006 0xdc1dd8306801f) (w 0x13a427840158002 0x13dc37b8441078e 0xcfc268801509c2 0xdc007853f05f6))) (q (q (w 0x4f401a84e8801f 0xa2c26583410276 0xd9c11081e9037e 0x20423c401586d2) (w 0xaf40f5820b0b76 0x129c25485570b3e 0x6611081e90d6a 0x180c207824700c1)) (q (w 0x1404174806702b6 0x131414c8441052e 0xd9c1b480150a6a 0x641b9811906ca) (w 0x20c2a2800f060a 0xc06180370002 0x1542308242802b 0xb4414b834d015a)))) (q (q (q (w 0x8605181190576 0x13dc05d808108a1 0xd04220864508aa 0x42c29a8021098a) (w 0xdcc00c80150092 0x88400180c3060a 0x40418545001e 0x1406b4015806e)) (q (w 0xa2c043853501b6 0x14fc192833f09a2 0x88408c800f002a 0xdec00180830a8a) (w 0xd32002c0370002 0x135c11781d107a2 0x3e05180df0486 0xc023804f0155))) (q (q (w 0x10c08a8535021a 0x3ca00ac001006e 0x37438d805506ba 0x543898007001e) (w 0x400180a30666 0x1408a8535021a 0x2c1504001806e 0x14d4000853f064a)) (q (w 0xc002810d022a 0x1502000c37b006e 0xc52002c0010062 0x11406a871304fe) (w 0xc8c0988375045e 0x28c000854106aa 0xcf418f400b8006 0xbec1258249090e))))))) (q (q (q (q (q (q (w 0x170c0b2825c801f 0x12a41878275001e 0x50c2ab85530b4e 0x123c24b859f02f6) (w 0x21c067820b0de6 0x112a007c2a105f6 0x154c2cf850b0dee 0x97425384a90aae)) (q (w 0xfaa00ac22103d2 0x541238667058e 0x6440bd80e10022 0x8bc17d865b0de6) (w 0x1415083750732 0x1504098800b0a7e 0x5f200cc0030002 0x129c0fb86f7011a))) (q (q (w 0x127c2ab859f09ca 0xbec0f48209093a 0xa92010c2a10442 0x91c16382f50556) (w 0x2b438981470042 0x4c41cc800f0032 0x15041ba822f008a 0x2c29f80050002)) (q (w 0x14c41cd400f8006 0x8405d833d0cfa 0x66150822103d2 0x440d3817b033d) (w 0x13fc0588179015a 0xfa4165848d0212 0x25400c82470cce 0xd2422482bb011a)))) (q (q (q (w 0x7a400783350d7e 0xdd417d81310a86 0x88400085410006 0x2c29f80050542) (w 0x12a40e2825c801f 0x82c073859f0a6a 0xe4400180870c5e 0x1b52011c0010a82)) (q (w 0x5c034866100b2 0x5ec0f9818d02f2 0x6440708011002a 0x2b426b802308a6) (w 0x4c412c85430042 0x8bc1c882fb0562 0xc1ba800f071e 0x1415080010a82))) (q (q (w 0x16a008c00b0a7e 0x125c14b85a70bda 0x82c034803d00d6 0x27c31780cf01ca) (w 0xbec0018131010e 0x42a083750542 0x1b4c25285f0802b 0x15c0bd836d003a)) (q (w 0x1c0bc8009028e 0x88415d806b0cc2 0x26124824b048e 0x7602c805b00d1) (w 0x7c24383c7049d 0x9f4122800702f6 0xa5c00e8271002e 0x135c01e81090012))))) (q (q (q (q (w 0xdd4117804505f6 0x5422982490496 0xa841c88011048e 0xe3c00181310a7e) (w 0xac40008541001e 0x2600282590016 0xcec2a984850641 0x82c268848f0686)) (q (w 0xbbc270400f8542 0x7a4058831f078e 0x3c00ac2a105f6 0x88400085430576) (w 0x2c29f80050542 0xbec283820a801f 0x60424340178542 0xf1c27182d307ba))) (q (q (w 0xecc058831f002a 0x92400480ad002e 0x150c0f480110496 0x14150822105f6) (w 0xb12004c00b0a7e 0x7141fa825d0786 0x109c18d81170582 0xcf40d384eb08e6)) (q (w 0xc3c13a80170172 0x154c28a85a70952 0x125424b859f0676 0x82c268801f091e) (w 0x7a400080870c5e 0x30c150822105f6 0xad415240118006 0x1c4c0a3800f05ea)))) (q (q (q (w 0xb3c00880d5015a 0x150c1178395008a 0x150400183750262 0x2c29f80090002) (w 0xc7406a400f800a 0x740568014803b 0x23404a8019048e 0x1afc22482bb010e)) (q (w 0xdd4004800f066a 0x2c29f82a10442 0x150409880050a86 0xe9a002c0030002) (w 0x50c1e68157014e 0x135c0bc83bb02d2 0xdd4130823f0232 0x15040028003086a))) (q (q (w 0x5aa004c00b0002 0x1c4c05f81570776 0x10d41ba823f0012 0x1400085410006) (w 0xe340eb81788013 0x114068822f09ae 0xdd411f81190012 0x42a08003086a)) (q (w 0xa7435f4009800a 0x10d41ba8009026e 0x1400085410006 0x3ac0358102800b) (w 0x150415780028013 0x40d4400b8002 0xb4c19e86da801f 0x21c00884d1002e)))))) (q (q (q (q (w 0x7a400282fb03f2 0xb8429d40118542 0xb40e083b90a6a 0x3c29e801101a6) (w 0x14fc00281310a86 0xc00085410016 0x8bc13c8102802b 0x34c00a808901ba)) (q (w 0x3c29e83750022 0xc005853f0262 0x2e2a180010a82 0x42a083130005) (w 0x146c29882228023 0x5c40b781f509ce 0x5c04681a7033e 0xa840fc8221016a))) (q (q (w 0x704008853f05f6 0x2c056800f0a7a 0x400285430772 0x1c6414e400b83d2) (w 0x4c407783570d7e 0x5604780048023 0x6fc00bc3b70a75 0x14d416780198076)) (q (w 0xdd421a85990732 0x26004862e803b 0x7e123847b0009 0xb400f81b106a1) (w 0xfec1d8800901a6 0xdd411f84d702f2 0x102421a8011071a 0x14f400e86bf07c6)))) (w 0x140018131001e 0x600580010a82 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1228853),(6,13023815693936053395461),(9,103363288014900),(10,434198),(11,43983686672392),(12,43984827523089),(13,127557577244724),(21,68009752131199995640807559),(23,1261030437799796743),(28,1085487359648276489),(31,6979633177),(37,596752991886696863799912210484),(49,68010120926460533521055879),(56,132506252435601),(58,16174817468),(61,7674638256168252833927),(66,10067542163),(68,84122438606985),(69,4612194978517299503129),(72,1002816060207582238714305232900),(73,132506252460245),(77,999887088072663092),(80,10268876852),(82,117108257234996),(84,959356890315292805),(111,999887088273989773),(120,120406456541236),(144,936832844864520327),(150,8892253978218906919048),(162,11073388584),(164,11074052148),(167,16175079617),(170,3136207725500884525077),(179,1044931881714614312),(182,1044931881580167208),(187,8892267480221159063604),(191,10367633169960086642720),(193,68010268680573601973452945),(198,1564844),(217,1000352269387117550816654073881),(228,97318524297256),(240,132504104607784),(241,132503030603816),(243,131956496597185),(254,3320796782121629966342),(255,12953264180),(256,11007066164),(257,103365100077108),(258,117110941712436),(269,562985691508899862),(276,16980287540),(281,12953559092),(282,990887585466425396),(287,140753663410351),(288,1261043631469543441),(294,1711436584052072507),(318,119860593467525),(329,5313171257165210943513),(336,1015893),(340,936843839980765224),(354,222105711403052),(358,335897),(360,53331615809558),(370,8892344073302741254184),(371,123709689569425),(374,1013431976446238865),(382,12544200348022692020230),(389,15238163648441467002902),(390,106390084249001693230407705),(392,1085487370991141009),(393,15101239449),(412,11611045940),(414,26642407428),(421,99135754568068320207700044),(428,12952436776),(441,1794261),(447,508960090515800146),(459,6979526663),(462,6979657750),(468,495453139118833686),(477,16175145000),(517,508957341132652612),(541,27716468758),(544,1585335794821341216),(558,882795697186939013),(562,120960776314932),(565,120411020501140),(568,3547417),(571,1089588),(576,999919526551486606),(581,14295408692),(592,3547447),(600,3547457),(607,3481929),(617,132503030603828),(618,11678351412),(620,12617670708),(623,563003285842427926),(628,217709812637772),(654,80274080735272),(668,1477259850198876185),(685,3416445),(701,3416405),(708,7010550962617083674769),(712,3320765255823988736044),(717,972861642084851847),(751,1711498158918287452),(768,508960090515308566),(775,7674638264415596716168),(782,50583239311380),(808,114859759342597481028755488),(827,139104396050596),(850,1585320401322909713),(871,11806479219254303899693),(873,37782363340203724858834988),(905,10268893316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2595293,get4 s2595293 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2595293 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x600080ad0029 0x24a001c30b0875 0x724307400586ea 0x411485448013) (w 0x40a480a88017 0x40528200801f 0xc42008c001028a 0x1c0208177025a)) (q (w 0x134c0258713010a 0x41b98119014a 0x6616f8018802b 0x14f400c80150a69) (w 0x562a0800103fe 0xb4007871301a5 0x29400c80170a6a 0x7042a082dd0232))) (q (q (w 0x40ff853d0a86 0x3e0088313002a 0x26c11a851d0011 0x4a41ba848b06aa) (w 0x3c29b40098002 0x14f40008204801f 0x119419a817e8023 0x140412584410b22)) (q (w 0x32c23384710876 0xca4245846b0072 0xb4426f821b0186 0x42a080b70226) (w 0x56007800b0a86 0x12e427a84410695 0xecc30083650006 0x541f6843f05ba)))) (q (q (q (w 0x105418282590226 0x150400780b70016 0xe00081450022 0x122c1014005800a) (w 0xb9c004400b8002 0xdcc00582170526 0xecc0078003028a 0x4400080050a86)) (q (w 0x3a001c001028a 0x14f2001c003059a 0x6a002c53703fe 0x400181450776) (w 0x13540c685888013 0x1c38980dd0672 0x134c078859b0096 0x14d400081190142))) (q (q (w 0xdec00483250032 0x802004c0030a6e 0x13a419e861d010e 0x102c1bf827504e6) (w 0xcfc17d814505ba 0xc2a1853f0542 0xcc0fe400b8002 0xe74205836906ce)) (q (w 0xcfc17d837f002e 0x70416e83b90542 0x14fc00485430016 0x1600080050006) (w 0x8cc26c8013000d 0x59c0b680270002 0x40a283bb03c2 0x2e33b85448013))))) (q (q (q (q (w 0x514001853f067e 0xe82007c0010776 0x5da008c55b0bbe 0x1472009c0010236) (w 0x14d4009811b0136 0xe0c16783650d4a 0x3c001853f061a 0x5600081130a86)) (q (w 0x101c18482710745 0x5427b857b0022 0x150c00783bb028a 0x2c00080030a7e) (w 0x5141dd80090a7a 0xa82004c0010a86 0x2e001853f067e 0x93432882c50365))) (q (q (w 0x11c42ad802f0122 0x140427b800d0962 0x37c03d400d8226 0x1a007c11b004a) (w 0x46c04d800f08ee 0x1a9429a84d30026 0xc341c182cf06ca 0x44c001853f001a)) (q (w 0x142a180090016 0xc29f82a10002 0x411980748013 0x262a180090a7a) (w 0x2e00182a10a7d 0x22c29e800106b1 0x2c16680030a7e 0x522002c0050012)))) (q (q (q (w 0x419c40098002 0x3600084d48017 0x26a007c0010141 0x410040118002) (w 0x5600081448027 0xb9200cc00103fd 0x4078401b8002 0x7600285408003)) (q (w 0xdd411f800b0019 0x14dc00e800f086a 0x1c400d400b8a86 0x11c4120853503c6) (w 0x2dc17d831f09ce 0x2c16680030a7e 0x53c29e400b803a 0x2e2a1801d0016))) (q (q (w 0x4a00dc15505f9 0x6a009c015001e 0x8241ee81ef0da6 0xe5c15083a90d9e) (w 0x1284258803f02a6 0xc7c270857b09ce 0x3200ac0b705f6 0x18c14b82a90056)) (q (w 0x304014848105ce 0xbb400a82470306 0x12fc29c80110a3a 0xc7c2718375023e) (w 0x14dc05b82fb0766 0x4c19385410016 0x3600180050a7e 0xc9c00681e70a79)))))) (q (q (w 0xfb400285410026 0x5a001c0030016 0x1172006c03b05c2 0x1c033800904fa) (w 0x37c044812100f2 0x14d4000801105ce 0xe740568375001a 0xee400c853d0382)) (q (w 0x2c0018131001e 0x600285410a6e 0x82cd0005 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h64 h78 h79 h92 h100 h114 h122 h123 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u27 := (R (R (R Z4062 u60 60) u91 91) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u43 := (R (R (R Z4130 u60 60) u107 107) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u35 := (R u51 (R u43 (R u36 Z1773 36) 43) 51)
  have good : Claims4 f s2595293 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2910,(R u1 Z3 1)⟩,⟨(R u1 Z408 1),(R (R Z1760 u97 97) u100 100),Z3514,(R u1 Z408 1)⟩,⟨(R u79 Z771 79),(R u57 (R u43 Z2076 43) 57),Z3764,(R u79 Z771 79)⟩,⟨(R u21 Z1080 21),(R (R Z2456 u44 44) u64 64),(R u21 Z1080 21),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1513,(R (R Z3205 u122 122) u125 125),(R u1 Z91 1)⟩,⟨(R u78 Z497 78),(R u37 Z1911 37),Z3579,(R u78 Z497 78)⟩,⟨(R u79 Z808 79),(R (R (R u43 (R Z2195 u35 35) 43) u44 44) u59 59),Z3866,(R u79 Z808 79)⟩,⟨(R u21 Z1143 21),(R (R u114 (R Z2589 u113 113) 114) u122 122),(R u21 Z1143 21),(R u21 Z1143 21)⟩⟩,⟨⟨Z172,(R u78 Z1545 78),Z3317,Z172⟩,⟨(R (R Z562 u91 91) u107 107),(R u37 Z1972 37),Z3658,(R (R Z562 u91 91) u107 107)⟩,⟨Z921,Z2343,(R (R Z4138 u60 60) u124 124),Z921⟩,⟨Z1200,Z2767,Z1200,Z1200⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1631 u28 28) u64 64),Z3412,(R u79 Z331 79)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z2030 36),Z3718,(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z1014 u28 28),(R u78 Z2375 78),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1226,Z2816,Z1226,Z1226⟩⟩⟩,⟨⟨⟨Z35,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u57 Z2925 57),Z35⟩,⟨Z462,(R (R u36 (R Z1843 u35 35) 36) u44 44),Z3522,Z462⟩,⟨(R u79 Z775 79),(R (R Z2138 u44 44) u58 58),Z3792,(R u79 Z775 79)⟩,⟨(R u85 Z1103 85),Z2466,(R u85 Z1103 85),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u78 Z1529 78),(R Z3210 u122 122),(R u65 Z125 65)⟩,⟨(R u78 Z503 78),(R u101 Z1934 101),Z3615,(R u78 Z503 78)⟩,⟨(R u79 Z812 79),(R (R (R Z2274 u100 100) u107 107) u124 124),Z3875,(R u79 Z812 79)⟩,⟨(R u85 Z1159 85),(R (R u51 (R Z2615 u35 35) 51) u59 59),(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨Z179,(R u27 Z1554 27),Z3322,Z179⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1988 101),Z3665,(R (R Z589 u28 28) u44 44)⟩,⟨(R u114 Z929 114),(R u78 Z2359 78),(R u114 Z929 114),(R u114 Z929 114)⟩,⟨Z1214,(R u114 Z2790 114),Z1214,Z1214⟩⟩,⟨⟨(R u79 Z343 79),(R Z1655 u92 92),Z3433,(R u79 Z343 79)⟩,⟨(R u78 Z703 78),Z2047,Z3742,(R u78 Z703 78)⟩,⟨Z1038,(R u43 Z2387 43),Z1038,Z1038⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u127 Z2852 127),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1475 85),(R u57 Z3111 57),(R u1 Z44 1)⟩,⟨Z474,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3564,Z474⟩,⟨Z795,(R (R Z2143 u44 44) u58 58),Z3827,Z795⟩,⟨(R u85 Z1110 85),Z2478,(R u85 Z1110 85),(R u85 Z1110 85)⟩⟩,⟨⟨(R u36 Z150 36),(R u78 Z1536 78),(R u127 Z3293 127),(R u36 Z150 36)⟩,⟨(R u43 Z516 43),(R u101 Z1938 101),Z3619,(R u43 Z516 43)⟩,⟨(R u78 Z816 78),(R u101 Z2317 101),Z3879,(R u78 Z816 78)⟩,⟨Z1182,Z2647,Z1182,Z1182⟩⟩,⟨⟨Z285,(R u127 Z1588 127),Z3331,Z285⟩,⟨Z600,(R u36 Z2016 36),Z3683,Z600⟩,⟨(R u51 (R u27 Z945 27) 51),Z2366,(R u51 (R u27 Z945 27) 51),(R u51 (R u27 Z945 27) 51)⟩,⟨Z1218,Z2794,Z1218,Z1218⟩⟩,⟨⟨Z378,Z1712,Z3439,Z378⟩,⟨(R u78 Z718 78),Z2057,Z3755,(R u78 Z718 78)⟩,⟨(R u21 Z1046 21),(R u127 Z2416 127),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z2880 u64 64),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1501,(R (R Z3179 u58 58) u64 64),(R u65 Z69 65)⟩,⟨(R u78 Z486 78),Z1905,Z3570,(R u78 Z486 78)⟩,⟨(R u79 (R u78 Z804 78) 79),(R Z2169 u122 122),Z3831,(R u79 (R u78 Z804 78) 79)⟩,⟨(R u21 Z1130 21),Z2485,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨(R u36 Z159 36),Z1541,(R u127 Z3300 127),(R u36 Z159 36)⟩,⟨(R u43 (R u27 Z528 27) 43),Z1957,Z3652,(R u43 (R u27 Z528 27) 43)⟩,⟨Z883,Z2332,(R (R Z4031 u60 60) u124 124),Z883⟩,⟨Z1195,(R u36 Z2666 36),Z1195,Z1195⟩⟩,⟨⟨(R u78 Z291 78),Z1606,Z3339,(R u78 Z291 78)⟩,⟨(R Z616 u92 92),(R u36 Z2023 36),Z3712,(R Z616 u92 92)⟩,⟨Z989,(R u78 Z2371 78),Z989,Z989⟩,⟨Z1222,(R Z2803 u117 117),Z1222,Z1222⟩⟩,⟨⟨Z401,(R u114 Z1755 114),Z3495,Z401⟩,⟨(R u78 Z723 78),(R Z2063 u100 100),Z3760,(R u78 Z723 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u127 (R u79 Z2428 79) 127),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2885 u64 64),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1339 u89 89) u122 122),Z2911,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u65 Z443 65),(R (R (R (R Z1815 u97 97) u100 100) u107 107) u115 115),Z3515,(R u65 Z443 65)⟩,⟨(R u79 Z772 79),(R u57 (R u43 Z2080 43) 57),Z3784,(R u79 Z772 79)⟩,⟨(R u21 Z1081 21),(R (R Z2458 u44 44) u64 64),(R u21 Z1081 21),(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1515,(R (R Z3206 u122 122) u125 125),(R u1 Z102 1)⟩,⟨(R u78 Z498 78),(R u37 Z1913 37),Z3598,(R u78 Z498 78)⟩,⟨(R u79 Z809 79),Z2262,Z3868,(R u79 Z809 79)⟩,⟨(R u85 Z1156 85),(R (R u114 (R Z2591 u113 113) 114) u122 122),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z173,(R u78 Z1546 78),Z3318,Z173⟩,⟨Z565,(R Z1983 u35 35),Z3660,Z565⟩,⟨(R u114 Z922 114),Z2346,(R (R Z4162 u60 60) u124 124),(R u114 Z922 114)⟩,⟨Z1201,Z2768,Z1201,Z1201⟩⟩,⟨⟨Z333,(R (R Z1632 u28 28) u64 64),Z3415,Z333⟩,⟨(R u79 Z657 79),Z2031,Z3721,(R u79 Z657 79)⟩,⟨(R Z1015 u28 28),Z2376,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1227,(R u127 Z2840 127),Z1227,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R u27 Z1365 27) u28 28) u59 59),(R u57 Z2926 57),(R u1 Z37 1)⟩,⟨Z463,(R (R u36 Z1844 36) u44 44),Z3524,Z463⟩,⟨(R u79 Z776 79),(R Z2139 u44 44),Z3816,(R u79 Z776 79)⟩,⟨(R u85 Z1104 85),Z2467,(R u85 Z1104 85),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1530,(R u127 Z3247 127),(R u65 Z129 65)⟩,⟨(R u78 Z504 78),(R u101 Z1935 101),Z3616,(R u78 Z504 78)⟩,⟨(R u79 Z813 79),(R u37 Z2278 37),Z3876,(R u79 Z813 79)⟩,⟨(R u85 Z1169 85),(R (R u51 Z2616 51) u59 59),(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨Z181,(R u27 Z1558 27),Z3325,Z181⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z2000 101),Z3666,(R (R Z590 u28 28) u44 44)⟩,⟨Z936,Z2361,Z936,Z936⟩,⟨Z1215,(R u114 Z2791 114),Z1215,Z1215⟩⟩,⟨⟨(R u79 Z344 79),Z1656,Z3434,(R u79 Z344 79)⟩,⟨(R u78 Z704 78),Z2051,Z3746,(R u78 Z704 78)⟩,⟨(R Z1039 u92 92),(R (R Z2406 u15 15) u63 63),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u57 Z1242 57),(R (R Z2855 u115 115) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1481 85),(R u57 Z3112 57),(R u65 Z63 65)⟩,⟨Z475,(R u101 Z1889 101),Z3566,Z475⟩,⟨Z796,(R (R Z2166 u105 105) u122 122),Z3828,Z796⟩,⟨(R u85 Z1111 85),Z2479,(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨(R u36 Z151 36),(R u78 Z1538 78),(R u127 Z3294 127),(R u36 Z151 36)⟩,⟨(R u27 Z520 27),(R u101 Z1939 101),Z3620,(R u27 Z520 27)⟩,⟨(R u78 Z817 78),(R (R Z2325 u105 105) u125 125),Z3881,(R u78 Z817 78)⟩,⟨Z1187,(R u51 (R u36 Z2653 36) 51),Z1187,Z1187⟩⟩,⟨⟨(R u78 Z287 78),(R u127 (R u79 Z1589 79) 127),Z3333,(R u78 Z287 78)⟩,⟨(R Z612 u92 92),(R u36 Z2017 36),Z3707,(R Z612 u92 92)⟩,⟨(R u51 (R u27 Z954 27) 51),Z2367,(R u51 (R u27 Z954 27) 51),(R u51 (R u27 Z954 27) 51)⟩,⟨Z1219,(R u114 Z2796 114),Z1219,Z1219⟩⟩,⟨⟨Z380,(R u36 Z1723 36),Z3471,Z380⟩,⟨(R u78 Z719 78),(R Z2058 u100 100),Z3756,(R u78 Z719 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u79 Z2417 79),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1288,(R Z2881 u64 64),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1504,(R (R Z3180 u58 58) u64 64),(R u65 Z70 65)⟩,⟨(R u78 Z491 78),(R u37 Z1906 37),Z3572,(R u78 Z491 78)⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R (R u43 (R Z2191 u35 35) 43) u44 44) u59 59),Z3832,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1140 21),Z2486,(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨(R u36 Z160 36),(R u78 Z1542 78),Z3304,(R u36 Z160 36)⟩,⟨(R u43 (R u27 Z532 27) 43),Z1958,Z3653,(R u43 (R u27 Z532 27) 43)⟩,⟨Z894,Z2335,(R (R Z4047 u60 60) u124 124),Z894⟩,⟨Z1196,(R u114 Z2686 114),Z1196,Z1196⟩⟩,⟨⟨(R u78 Z293 78),Z1609,Z3341,(R u78 Z293 78)⟩,⟨(R Z617 u92 92),Z2025,Z3713,(R Z617 u92 92)⟩,⟨Z990,Z2372,Z990,Z990⟩,⟨Z1223,Z2806,Z1223,Z1223⟩⟩,⟨⟨Z403,Z1756,Z3508,Z403⟩,⟨(R u79 Z761 79),(R u57 (R u43 Z2067 43) 57),Z3761,(R u79 Z761 79)⟩,⟨Z1076,Z2435,Z1076,Z1076⟩,⟨(R (R Z1314 u28 28) u58 58),Z2906,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1340 u92 92) u122 122),(R u57 Z2923 57),(R u65 Z19 65)⟩,⟨(R (R Z455 u89 89) u105 105),(R (R u36 (R Z1839 u35 35) 36) u44 44),Z3517,(R (R Z455 u89 89) u105 105)⟩,⟨(R u79 Z773 79),Z2117,Z3786,(R u79 Z773 79)⟩,⟨(R u21 Z1083 21),(R (R Z2460 u44 44) u64 64),(R u21 Z1083 21),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1518,(R (R Z3207 u122 122) u125 125),(R u65 Z116 65)⟩,⟨Z501,(R u101 Z1932 101),Z3610,Z501⟩,⟨(R u79 Z810 79),(R (R (R Z2270 u100 100) u107 107) u124 124),Z3873,(R u79 Z810 79)⟩,⟨(R u85 Z1157 85),(R (R u114 (R Z2592 u113 113) 114) u122 122),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨Z175,Z1548,Z3319,Z175⟩,⟨Z576,(R u101 Z1986 101),Z3661,Z576⟩,⟨(R u114 Z924 114),(R Z2351 u14 14),(R (R Z4165 u60 60) u124 124),(R u114 Z924 114)⟩,⟨Z1202,Z2773,Z1202,Z1202⟩⟩,⟨⟨(R u79 Z334 79),(R Z1653 u92 92),Z3418,(R u79 Z334 79)⟩,⟨(R u78 Z698 78),Z2045,Z3722,(R u78 Z698 78)⟩,⟨(R Z1036 u92 92),Z2382,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1228,(R u127 Z2841 127),Z1228,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R u27 Z1366 27) u28 28) u59 59),(R u57 Z2927 57),(R u1 Z39 1)⟩,⟨Z469,(R u37 Z1873 37),Z3525,Z469⟩,⟨Z777,(R (R Z2140 u44 44) u58 58),Z3823,Z777⟩,⟨(R u85 Z1106 85),Z2472,(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨Z141,(R u78 Z1532 78),(R u127 (R Z3261 u125 125) 127),Z141⟩,⟨Z512,(R u101 Z1936 101),Z3617,Z512⟩,⟨(R u78 Z814 78),(R u37 Z2284 37),Z3877,(R u78 Z814 78)⟩,⟨(R u85 Z1171 85),(R (R u51 (R Z2618 u35 35) 51) u59 59),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨Z184,(R (R Z1577 u15 15) u63 63),Z3327,Z184⟩,⟨(R (R Z591 u28 28) u44 44),Z2009,Z3668,(R (R Z591 u28 28) u44 44)⟩,⟨(R u27 Z941 27),(R u78 Z2362 78),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1216,(R u114 Z2792 114),Z1216,Z1216⟩⟩,⟨⟨(R u79 Z346 79),(R Z1657 u92 92),Z3436,(R u79 Z346 79)⟩,⟨(R u78 Z705 78),Z2052,Z3749,(R u78 Z705 78)⟩,⟨(R Z1041 u92 92),(R u127 Z2411 127),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u57 Z1245 57),Z2859,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1496 u89 89) u125 125),Z3158,(R u65 Z64 65)⟩,⟨Z479,(R u101 Z1891 101),Z3568,Z479⟩,⟨Z797,(R (R Z2167 u105 105) u122 122),Z3829,Z797⟩,⟨(R u85 Z1112 85),Z2483,(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨(R u36 Z156 36),Z1539,(R u127 Z3298 127),(R u36 Z156 36)⟩,⟨(R u43 Z521 43),(R u101 Z1940 101),Z3635,(R u43 Z521 43)⟩,⟨(R u78 Z818 78),Z2329,(R (R Z3915 u60 60) u124 124),(R u78 Z818 78)⟩,⟨Z1191,(R u51 Z2654 51),Z1191,Z1191⟩⟩,⟨⟨(R u78 Z288 78),(R u127 (R u79 Z1595 79) 127),Z3335,(R u78 Z288 78)⟩,⟨Z613,Z2019,Z3708,Z613⟩,⟨(R u51 (R u27 Z956 27) 51),(R u78 Z2368 78),(R u51 (R u27 Z956 27) 51),(R u51 (R u27 Z956 27) 51)⟩,⟨Z1220,(R u114 Z2797 114),Z1220,Z1220⟩⟩,⟨⟨Z382,(R u36 Z1727 36),Z3488,Z382⟩,⟨(R u78 Z720 78),(R Z2060 u100 100),Z3758,(R u78 Z720 78)⟩,⟨(R u85 Z1060 85),(R u127 (R u79 Z2418 79) 127),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2883 u64 64),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z87,Z1507,(R (R Z3181 u58 58) u64 64),Z87⟩,⟨(R u78 Z492 78),(R u37 Z1907 37),Z3574,(R u78 Z492 78)⟩,⟨(R u79 (R u78 Z806 78) 79),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3854,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u21 Z1141 21),Z2487,(R u21 Z1141 21),(R u21 Z1141 21)⟩⟩,⟨⟨(R u36 Z161 36),(R u78 Z1543 78),Z3310,(R u36 Z161 36)⟩,⟨(R u79 Z539 79),(R u37 Z1960 37),Z3654,(R u79 Z539 79)⟩,⟨Z897,Z2340,(R (R Z4076 u60 60) u124 124),Z897⟩,⟨Z1197,(R (R (R Z2698 u100 100) u115 115) u124 124),Z1197,Z1197⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1628 u28 28) u64 64),Z3352,(R Z296 u69 69)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z2028 36),Z3715,(R u79 (R u78 Z645 78) 79)⟩,⟨(R Z1011 u28 28),(R u78 Z2373 78),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1224,(R u51 Z2812 51),Z1224,Z1224⟩⟩,⟨⟨Z404,(R u114 Z1757 114),Z3510,Z404⟩,⟨(R u79 Z765 79),(R u57 Z2070 57),Z3762,(R u79 Z765 79)⟩,⟨(R u21 Z1077 21),Z2439,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z2907,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R u27 Z1363 27) u28 28) u59 59),(R u57 Z2924 57),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z459,(R (R u36 (R Z1842 u35 35) 36) u44 44),Z3521,Z459⟩,⟨(R u79 Z774 79),Z2135,Z3789,(R u79 Z774 79)⟩,⟨(R u21 Z1085 21),(R (R Z2461 u44 44) u64 64),(R u21 Z1085 21),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1524 u14 14),(R (R Z3209 u122 122) u125 125),(R u65 Z117 65)⟩,⟨(R u78 Z502 78),(R u101 Z1933 101),Z3614,(R u78 Z502 78)⟩,⟨(R u79 Z811 79),(R (R (R Z2273 u100 100) u107 107) u124 124),Z3874,(R u79 Z811 79)⟩,⟨(R u85 Z1158 85),(R (R u114 Z2593 114) u122 122),(R u85 Z1158 85),(R u85 Z1158 85)⟩⟩,⟨⟨Z178,Z1553,Z3321,Z178⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1987 101),Z3663,(R (R Z588 u28 28) u44 44)⟩,⟨(R u114 Z925 114),(R Z2354 u14 14),(R u114 Z925 114),(R u114 Z925 114)⟩,⟨Z1213,(R (R Z2778 u50 50) u53 53),Z1213,Z1213⟩⟩,⟨⟨(R u79 Z335 79),(R Z1654 u92 92),Z3432,(R u79 Z335 79)⟩,⟨(R u78 Z702 78),Z2046,Z3724,(R u78 Z702 78)⟩,⟨(R Z1037 u92 92),(R u43 Z2383 43),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1231,Z2842,Z1231,Z1231⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1449 21),(R u57 Z2928 57),(R u1 Z43 1)⟩,⟨Z473,(R u37 Z1875 37),Z3563,Z473⟩,⟨Z794,(R (R Z2141 u44 44) u58 58),Z3826,Z794⟩,⟨(R u85 Z1107 85),Z2473,(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨Z149,Z1533,(R u127 Z3292 127),Z149⟩,⟨(R u27 Z515 27),(R u101 Z1937 101),Z3618,(R u27 Z515 27)⟩,⟨(R u78 Z815 78),(R u101 Z2311 101),Z3878,(R u78 Z815 78)⟩,⟨Z1180,(R (R u51 (R Z2619 u35 35) 51) u59 59),Z1180,Z1180⟩⟩,⟨⟨(R u78 Z284 78),(R u127 Z1583 127),Z3328,(R u78 Z284 78)⟩,⟨Z595,Z2011,Z3670,Z595⟩,⟨(R u27 Z944 27),(R u78 Z2365 78),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1217,Z2793,Z1217,Z1217⟩⟩,⟨⟨Z370,(R Z1658 u92 92),Z3437,Z370⟩,⟨(R u78 Z716 78),Z2053,Z3752,(R u78 Z716 78)⟩,⟨(R u21 Z1044 21),(R u79 Z2412 79),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2862,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1500,Z3178,(R u65 Z68 65)⟩,⟨(R Z481 u14 14),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3569,(R Z481 u14 14)⟩,⟨(R (R Z799 u14 14) u15 15),(R (R Z2168 u105 105) u122 122),Z3830,(R (R Z799 u14 14) u15 15)⟩,⟨Z1128,Z2484,Z1128,Z1128⟩⟩,⟨⟨(R u36 Z157 36),(R u78 Z1540 78),(R u127 Z3299 127),(R u36 Z157 36)⟩,⟨(R u43 (R u27 Z522 27) 43),(R u101 Z1941 101),Z3641,(R u43 (R u27 Z522 27) 43)⟩,⟨Z822,Z2330,(R (R Z3937 u60 60) u124 124),Z822⟩,⟨Z1193,(R u51 (R u36 Z2657 36) 51),Z1193,Z1193⟩⟩,⟨⟨(R u78 Z290 78),(R u127 (R u79 Z1599 79) 127),Z3337,(R u78 Z290 78)⟩,⟨(R Z614 u92 92),(R u36 Z2022 36),Z3710,(R Z614 u92 92)⟩,⟨(R (R (R Z988 u81 81) u91 91) u115 115),(R u78 Z2370 78),(R (R (R Z988 u81 81) u91 91) u115 115),(R (R (R Z988 u81 81) u91 91) u115 115)⟩,⟨Z1221,(R u114 Z2798 114),Z1221,Z1221⟩⟩,⟨⟨Z400,(R (R Z1737 u33 33) u50 50),Z3491,Z400⟩,⟨(R u78 Z721 78),(R Z2062 u100 100),Z3759,(R u78 Z721 78)⟩,⟨(R u85 Z1062 85),(R u127 (R u79 Z2424 79) 127),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2884 u64 64),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z88,Z1511,(R (R Z3184 u58 58) u64 64),Z88⟩,⟨(R u78 Z496 78),(R u37 Z1910 37),Z3578,(R u78 Z496 78)⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R (R u43 (R Z2194 u35 35) 43) u44 44) u59 59),Z3861,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 Z1142 21),(R (R u114 (R Z2588 u113 113) 114) u122 122),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨Z162,Z1544,(R Z3316 u124 124),Z162⟩,⟨(R u79 Z543 79),(R u37 Z1961 37),Z3656,(R u79 Z543 79)⟩,⟨(R (R Z906 u17 17) u50 50),Z2341,(R (R Z4121 u60 60) u124 124),(R (R Z906 u17 17) u50 50)⟩,⟨Z1199,Z2753,Z1199,Z1199⟩⟩,⟨⟨Z300,(R (R Z1629 u28 28) u64 64),Z3399,Z300⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z2029 36),Z3716,(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z1013 u28 28),(R u78 Z2374 78),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1225,(R u51 Z2813 51),Z1225,Z1225⟩⟩,⟨⟨Z405,(R u114 Z1758 114),Z3512,Z405⟩,⟨(R u79 Z767 79),(R u57 Z2074 57),Z3763,(R u79 Z767 79)⟩,⟨(R u21 Z1078 21),Z2444,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z2909,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
