import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15301640222) (lf 57349) (lf 57349)) (lf 837768498751226002) (lf 1540282755446358086) (lf 17249018073)) (node (node (lf 1171471) (lf 1925312) (lf 1171471) (lf 1171471)) (lf 12953575585) (lf 139103053766813) (lf 141304224751841)) (node (node (lf 119859250954395) (lf 17046683755) (lf 119859250954395) (lf 119859250954395)) (lf 12101532530700077023300) (lf 8634112179769926238370) (lf 3408183)) (node (lf 1925293) (lf 53331750412361) (lf 69826572574823) (lf 3359079))) (node (node (node (lf 4630585349) (lf 15436374118) (lf 4630585349) (lf 4630585349)) (lf 16711688373) (lf 136904298930391) (lf 68727732019261)) (node (node (lf 10109185075051814354963) (lf 17047249022) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 55530505183301) (lf 1826911) (lf 3260675)) (node (lf 1288063580369010702) (lf 972891882211803272) (lf 57731273252903) (lf 3342663)) (node (lf 12684992677) (lf 123709085573265) (lf 140203773452463) (lf 3424627))) (node (node (node (lf 4765048839) (lf 15302197348) (lf 4765048839) (lf 4765048839)) (lf 33539064504349) (lf 16846135515) (lf 1153060609606779068)) (node (node (lf 3556941829) (lf 16644735060) (lf 3556941829) (lf 3556941829)) (lf 125908377182341) (lf 69825364353055) (lf 3408153)) (node (lf 1859747) (lf 100344827939109294114897932) (lf 62129454227529) (lf 3391829)) (node (lf 16040468655) (lf 6107603027) (lf 132507057660081) (lf 3441023))) (node (node (node (lf 9740205138888510980100) (lf 126455917625396) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7084401006900703232156) (lf 53332555767837) (lf 9445881521099734106302)) (node (node (lf 10134634630) (lf 138553498501216) (lf 10134634630) (lf 10134634630)) (lf 127007486189767) (lf 1585320401457348688) (lf 3309863)) (node (lf 127005338443943) (lf 5302181903) (lf 68726792429613) (lf 3318163)) (node (lf 132503030849681) (lf 1531274456545771540) (lf 2023603) (lf 109961632350236)))) (node (node (node (node (lf 1204357) (lf 16912449566) (lf 1204357) (lf 1204357)) (lf 1387141674136125460) (lf 122609976533143) (lf 8389615707)) (node (node (lf 113809185431687) (lf 17047224446) (lf 113809185431687) (lf 113809185431687)) (lf 17248559265) (lf 139103322218701) (lf 141304224555201)) (node (node (lf 51131384569883) (lf 139654083887216) (lf 51131384569883) (lf 51131384569883)) (lf 12101532530700077006856) (lf 13134568226422340206660) (lf 3522871)) (node (lf 1532067) (lf 62127843418185) (lf 69826572574767) (lf 3539303))) (node (node (node (lf 10000343173) (lf 2031779) (lf 10000343173) (lf 10000343173)) (lf 16644571316) (lf 136903762026697) (lf 1711436586065690684)) (node (node (lf 10403111059) (lf 126457259802696) (lf 10403111059) (lf 10403111059)) (lf 55531042086981) (lf 53332690001999) (lf 3416479)) (node (lf 1288081174635470862) (lf 1679555) (lf 13208364209916567371814) (lf 3457353)) (node (lf 15906218125) (lf 132506252353741) (lf 9372026984762366017710) (lf 3187075))) (node (node (node (lf 13355786375) (lf 16107503728) (lf 13355786375) (lf 13355786375)) (lf 68723570810909) (lf 14967070875) (lf 69827243532351)) (node (node (lf 46732801187861) (lf 125358687682646) (lf 46732801187861) (lf 46732801187861)) (lf 1630279) (lf 123710025162959) (lf 3522841)) (node (lf 10773348923200854310916) (lf 14027432077) (lf 1007723) (lf 3539285)) (node (lf 12819226767) (lf 102157552558725185994768402) (lf 1153054011731607728) (lf 11275468816))) (node (node (node (lf 110512261111941) (lf 16644472884) (lf 110512261111941) (lf 110512261111941)) (lf 4228243487) (lf 68725718556749) (lf 9408965512754617893054)) (node (node (lf 18790645768) (lf 131956697071716) (lf 18790645768) (lf 18790645768)) (lf 127007083520135) (lf 123710025179345) (lf 3260715)) (node (lf 11342766245) (lf 14027448519) (lf 132507057823917) (lf 3473761)) (node (lf 132504104607917) (lf 119311307415701) (lf 1859795) (lf 126454307012636)))) (node (node (node (node (lf 1335431) (lf 12080930868) (lf 1335431) (lf 1335431)) (lf 12685058213) (lf 9076798002144061571222) (lf 17114833147)) (node (node (lf 10035389073414974177288) (lf 15033983072) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 680003) (lf 121510330736797) (lf 141303419248833)) (node (lf 103914654638235) (lf 114912455614601) (lf 130307497435301) (lf 3350935)) (node (lf 3288703013) (lf 62128917192777) (lf 110621361574202983892762670) (lf 3342703))) (node (node (node (lf 13221601413) (lf 12080971828) (lf 13221601413) (lf 13221601413)) (lf 12819341499) (lf 1117015867454570696) (lf 141304224768237)) (node (node (lf 7748434236364146507923) (lf 138551887888456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97926681115943859833552900) (lf 53332689936415) (lf 3547567)) (node (lf 123708011454609) (lf 1794255) (lf 1108016365720846534) (lf 3244363)) (node (lf 4228259887) (lf 123709085524113) (lf 1974385) (lf 3416479))) (node (node (node (lf 11208417415) (lf 12886376500) (lf 11208417415) (lf 11208417415)) (lf 139101174472891) (lf 1810525) (lf 1720444884026638398)) (node (node (lf 117108525670533) (lf 16644751446) (lf 117108525670533) (lf 117108525670533)) (lf 47833655336967) (lf 140202699579599) (lf 3440927)) (node (lf 125906229436549) (lf 15906611405) (lf 2056427) (lf 3473751)) (node (lf 1450033) (lf 14698602707) (lf 1007667) (lf 125353990062096))) (node (node (node (lf 42333143965709) (lf 1597632) (lf 42333143965709) (lf 42333143965709)) (lf 140200686117051) (lf 105180088500219139439820828) (lf 141304359002305)) (node (node (lf 18790645768) (lf 131956831289446) (lf 18790645768) (lf 18790645768)) (lf 8486430125394151096454) (lf 9445746397716005191840) (lf 3211569)) (node (lf 97318121808009) (lf 14966972615) (lf 139104127590605) (lf 3195235)) (node (lf 132504104607889) (lf 990909030104334484) (lf 17114800375) (lf 1335326)))) (node (node (node (node (lf 873787397950718084) (lf 14228414548) (lf 873787397950718084) (lf 873787397950718084)) (lf 20804255794) (lf 123709622509781) (lf 17114816699)) (node (node (lf 7674638256168252850316) (lf 2031683) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1728707) (lf 9298167940976811344028) (lf 3187075)) (node (lf 8117414157133615939732) (lf 7969930299079227113608) (lf 1062975421309026468) (lf 3342661)) (node (lf 7315234853) (lf 123709085573321) (lf 140203907735759) (lf 3457393))) (node (node (node (lf 7231862348606289805445) (lf 13423149128) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12550824091) (lf 8255152219) (lf 141304224653501)) (node (node (lf 5704425491) (lf 125358553464916) (lf 5704425491) (lf 5704425491)) (lf 117111478853765) (lf 69825364451359) (lf 3457297)) (node (lf 811043) (lf 6241787981) (lf 1108016365720617126) (lf 3391821)) (node (lf 7449468967) (lf 8265082710607389065360) (lf 13577312604388730732592) (lf 3539325))) (node (node (node (lf 4899020807) (lf 116560312827956) (lf 4899020807) (lf 4899020807)) (lf 106115557073053) (lf 68725718605909) (lf 141304358887647)) (node (node (lf 954848892909928580) (lf 15033262176) (lf 954848892909928580) (lf 954848892909928580)) (lf 98530627489893313900199942) (lf 1843297) (lf 3227941)) (node (lf 6912598055) (lf 5436465223) (lf 62129722662957) (lf 3178845)) (node (lf 97318524493969) (lf 1744981) (lf 1666398938913718322) (lf 11275567132))) (node (node (node (lf 112710479126669) (lf 15033958496) (lf 112710479126669) (lf 112710479126669)) (lf 139650863194286) (lf 139103322218715) (lf 141304358904033)) (node (node (lf 50029859676187) (lf 2031723) (lf 50029859676187) (lf 50029859676187)) (lf 44535120453641) (lf 1859683) (lf 3473717)) (node (lf 483375) (lf 14966972559) (lf 8855504637150434525356) (lf 3424613)) (node (lf 483379) (lf 1540282755446358086) (lf 17114783959) (lf 1597470))))) (node (node (node (node (node (lf 155655) (lf 876574) (lf 155655) (lf 155655)) (lf 1482805) (lf 119311441748167) (lf 140754200477912)) (node (node (lf 17043571204103) (lf 16107700336) (lf 17043571204103) (lf 17043571204103)) (lf 12953559217) (lf 123709890928845) (lf 141304224751809)) (node (node (lf 119859250946194) (lf 17047576702) (lf 119859250946194) (lf 119859250946194)) (lf 12101424440460528091144) (lf 1876069) (lf 3424567)) (node (lf 1433763) (lf 62127843434569) (lf 62129856897103) (lf 3424615))) (node (node (node (lf 2483200005) (lf 1335403) (lf 2483200005) (lf 2483200005)) (lf 16711590057) (lf 136903762043081) (lf 68727731888189)) (node (node (lf 10134659219) (lf 116561655005256) (lf 10134659219) (lf 10134659219)) (lf 55531042054213) (lf 53332690034775) (lf 3293443)) (node (lf 1288081172555055118) (lf 745551) (lf 61029808365607) (lf 3375433)) (node (lf 11611185293) (lf 123709085556937) (lf 131407143362735) (lf 3506547))) (node (node (node (lf 9597689991) (lf 15436415078) (lf 9597689991) (lf 9597689991)) (lf 68723570860085) (lf 14832853147) (lf 1139548160517701820)) (node (node (lf 5704425477) (lf 138552693194836) (lf 5704425477) (lf 5704425477)) (lf 7822338331541218279556) (lf 105785658228184424664121374) (lf 3424537)) (node (lf 1351717) (lf 14027432133) (lf 893035) (lf 3424597)) (node (lf 12819226791) (lf 5704933395) (lf 1153054011731837136) (lf 3506559))) (node (node (node (lf 92918464454791) (lf 12080472116) (lf 92918464454791) (lf 92918464454791)) (lf 1564735) (lf 68725987057741) (lf 9445881521099733975230)) (node (node (lf 14362534034) (lf 139653010145376) (lf 14362534034) (lf 14362534034)) (lf 113812943986823) (lf 193520556818512) (lf 3162411)) (node (lf 127004935774343) (lf 7449862223) (lf 110016382146554406048989228) (lf 3375457)) (node (lf 106114751766697) (lf 1531270608053633044) (lf 2056419) (lf 116558702215196)))) (node (node (node (node (lf 1335429) (lf 17046683678) (lf 1335429) (lf 1335429)) (lf 1387137825643986964) (lf 135804653068439) (lf 8389615675)) (node (node (lf 113811198713999) (lf 13422362691) (lf 113811198713999) (lf 113811198713999)) (lf 9445602264933595480224) (lf 123709890863261) (lf 141303956250849)) (node (node (lf 10478164998020038606868) (lf 16913465468) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 114912455614661) (lf 13134568226422340206628) (lf 3277117)) (node (lf 1925307) (lf 62128917192781) (lf 69826438291535) (lf 3309933))) (node (node (node (lf 11074084997) (lf 16912769148) (lf 11074084997) (lf 11074084997)) (lf 1531963) (lf 136904298930377) (lf 1711436586065559612)) (node (node (lf 12013723795) (lf 13422649416) (lf 12013723795) (lf 12013723795)) (lf 55531042021381) (lf 69825498701911) (lf 3449251)) (node (lf 106113677893777) (lf 1794253) (lf 13208337187768711561254) (lf 3490121)) (node (lf 8707709976289488437388) (lf 123709085556881) (lf 8855513644349823500462) (lf 3219847))) (node (node (node (lf 10134610055) (lf 2031784) (lf 10134610055) (lf 10134610055)) (lf 68723570745373) (lf 14698569883) (lf 1720444884832075870)) (node (node (lf 83418980840616371454885892) (lf 126458199326806) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 47834058006599) (lf 140202833862871) (lf 3244315)) (node (lf 125905692598437) (lf 14832738501) (lf 1941739) (lf 3359063)) (node (lf 16040583343) (lf 14430150867) (lf 1153054011597390000) (lf 12886081552))) (node (node (node (lf 110512261177481) (lf 138550545711156) (lf 110512261177481) (lf 110512261177481)) (lf 8523341871) (lf 51132995575837) (lf 141304359002361)) (node (node (lf 2293780) (lf 16644866148) (lf 2293780) (lf 2293780)) (lf 127008023109831) (lf 141302345441489) (lf 3309867)) (node (lf 11879653543) (lf 14966989007) (lf 139104396091597) (lf 3490145)) (node (lf 106114751733905) (lf 990910679573217476) (lf 1859763) (lf 131951865233436)))) (node (node (node (node (lf 1597575) (lf 1572899) (lf 1597575) (lf 1597575)) (lf 12148056213) (lf 9076770979996205891734) (lf 16980599003)) (node (node (lf 10035389090457605750792) (lf 15302418532) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 811075) (lf 139103053717661) (lf 9482770506747171700928)) (node (lf 103914654638229) (lf 119311039013061) (lf 129757741859012) (lf 3547567)) (node (lf 4094042157) (lf 53331750363153) (lf 140203907735783) (lf 3375473))) (node (node (node (lf 11074183301) (lf 1573032) (lf 11074183301) (lf 11074183301)) (lf 12685107355) (lf 1794139) (lf 141304224768221)) (node (node (lf 1220629) (lf 139651399532616) (lf 1220629) (lf 1220629)) (lf 117111747322053) (lf 69825498701855) (lf 3383707)) (node (lf 105563922071696) (lf 1794243) (lf 1108016365720846502) (lf 3260747)) (node (lf 7449485359) (lf 132505178546321) (lf 13577312605488510992464) (lf 3441021))) (node (node (node (lf 13355901063) (lf 12080144436) (lf 13355901063) (lf 13355901063)) (lf 139100906021021) (lf 53332555817045) (lf 14093884496544365527102)) (node (node (lf 117110136348821) (lf 138552827412566) (lf 117110136348821) (lf 117110136348821)) (lf 56630687948871) (lf 1008928926708973774) (lf 3490079)) (node (lf 6641602578041397330052) (lf 15906480269) (lf 1941613) (lf 3490135)) (node (lf 1369121227842879504) (lf 14430134419) (lf 811091) (lf 16644177936))) (node (node (node (lf 9887797121271134789636) (lf 13423345736) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 140200686117039) (lf 105181121531399715726917660) (lf 141304358969585)) (node (node (lf 1269787) (lf 16644882534) (lf 1269787) (lf 1269787)) (lf 8486466157489704943750) (lf 9445746397716005126304) (lf 3375413)) (node (lf 11342749833) (lf 16040714439) (lf 139104127590573) (lf 3228003)) (node (lf 434227) (lf 990910679573102740) (lf 16712130791) (lf 1376286)))) (node (node (node (node (lf 1089541) (lf 14362632278) (lf 1089541) (lf 1089541)) (lf 20804157478) (lf 119311441764553) (lf 16846119099)) (node (node (lf 7674638256168252850312) (lf 2031811) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1859779) (lf 9298167940976811278492) (lf 3195139)) (node (lf 8117414155484147122316) (lf 936859236700815496) (lf 129757741613220) (lf 3211591)) (node (lf 7315365933) (lf 132505178595529) (lf 140203907735727) (lf 3482023))) (node (node (node (lf 1105927) (lf 14228455508) (lf 1105927) (lf 1105927)) (lf 16845856923) (lf 6376087635) (lf 139104127525053)) (node (node (lf 1946329093) (lf 126458065109076) (lf 1946329093) (lf 1946329093)) (lf 125907571875973) (lf 69825364418639) (lf 3490067)) (node (lf 1351843) (lf 7315529805) (lf 62129454243941) (lf 3359055)) (node (lf 7449600047) (lf 8855378520966094717072) (lf 132507192107217) (lf 3359103))) (node (node (node (lf 1140924421) (lf 117659824472116) (lf 1140924421) (lf 1140924421)) (lf 139101174472877) (lf 68725718605853) (lf 140204578824415)) (node (node (lf 954862087519248530) (lf 15772418144) (lf 954862087519248530) (lf 954862087519248530)) (lf 98531217785703672605851654) (lf 1585320401457348688) (lf 3309861)) (node (lf 6912532487) (lf 7449747535) (lf 68727060930637) (lf 3277149)) (node (lf 132503030849705) (lf 51132995624981) (lf 2056439) (lf 98966515908636))) (node (node (node (lf 112711552868493) (lf 15302393956) (lf 112711552868493) (lf 112711552868493)) (lf 12953575613) (lf 123709890977949) (lf 141304358904001)) (node (node (lf 10404369013426366930962) (lf 2031851) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 57729259986953) (lf 6913040483) (lf 3506485)) (node (lf 10994736881380318609442) (lf 16040714383) (lf 9298240007368015970476) (lf 3457381)) (node (lf 417811) (lf 188022797295698) (lf 16577781975) (lf 14227767326))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107044894) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 33538661720085) (lf 122610110881991) (lf 2056315)) (node (node (lf 25840603766799) (lf 2031808) (lf 25840603766799) (lf 25840603766799)) (lf 12953559201) (lf 139103322218709) (lf 141304224686305)) (node (node (lf 1286173) (lf 16644964464) (lf 1286173) (lf 1286173)) (lf 12101532526851584983048) (lf 55531981545509) (lf 3473719)) (node (lf 1532079) (lf 62128917192783) (lf 62129856897071) (lf 3457383))) (node (node (node (lf 4630683653) (lf 1925283) (lf 4630683653) (lf 4630683653)) (lf 16711688361) (lf 123709622493385) (lf 68726792364093)) (node (node (lf 10403094675) (lf 117661166649416) (lf 10403094675) (lf 10403094675)) (lf 46734143692805) (lf 69825498701915) (lf 3326211)) (node (lf 1288081174635470874) (lf 12175328519692063703106) (lf 61029808136231) (lf 3408201)) (node (lf 15906218149) (lf 132505178579145) (lf 140203773255855) (lf 3252619))) (node (node (node (lf 10134560903) (lf 1376363) (lf 10134560903) (lf 10134560903)) (lf 33538661785629) (lf 14967070931) (lf 1153060608667254972)) (node (node (lf 5704687637) (lf 139652204838996) (lf 5704687637) (lf 5704687637)) (lf 8412634141899923931268) (lf 123710025195735) (lf 3473689)) (node (lf 55528894341157) (lf 14832771277) (lf 909419) (lf 3473749)) (node (lf 11745419407) (lf 6107619411) (lf 1153054011731837104) (lf 3539327))) (node (node (node (lf 110512261111943) (lf 15772057652) (lf 110512261111943) (lf 110512261111943)) (lf 4228341791) (lf 53332555702301) (lf 9445881521099197104318)) (node (node (lf 14362534022) (lf 126459138850916) (lf 14362534022) (lf 14362534022)) (lf 127008023060679) (lf 193520556802128) (lf 3195179)) (node (lf 127005338427527) (lf 7449731087) (lf 139104396091621) (lf 3408225)) (node (lf 132503030833321) (lf 1531274456545656852) (lf 2056403) (lf 117658213859356)))) (node (node (node (node (lf 1597573) (lf 1376291) (lf 1597573) (lf 1597573)) (lf 1387141674136010772) (lf 9076798002144061571270) (lf 8523833435)) (node (node (lf 113261375774854) (lf 14228676692) (lf 113261375774854) (lf 113261375774854)) (lf 565315) (lf 139103322218653) (lf 141303956250817)) (node (node (lf 10478164998020038557708) (lf 17047683198) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 119310502125765) (lf 13134568224772871192612) (lf 3211583)) (node (lf 1053944579064430754) (lf 53331750395921) (lf 69826438291503) (lf 3244399))) (node (node (node (lf 13221568645) (lf 17046683683) (lf 13221568645) (lf 13221568645)) (lf 4228358203) (lf 1008925627905638600) (lf 14020088513050138345532)) (node (node (lf 12013756563) (lf 131954818023496) (lf 12013756563) (lf 12013756563)) (lf 97926090784102505085681668) (lf 53332690001951) (lf 3482023)) (node (lf 123705863938193) (lf 1925325) (lf 127008828350631) (lf 3162443)) (node (lf 1433647) (lf 132505178579089) (lf 9372026984762365821102) (lf 3375485))) (node (node (node (lf 11208351879) (lf 16912810108) (lf 11208351879) (lf 11208351879)) (lf 11658900734477227884572) (lf 16846119067) (lf 1720444884832075838)) (node (node (lf 117108525670547) (lf 15772336214) (lf 117108525670547) (lf 117108525670547)) (lf 56630151028807) (lf 140202833862863) (lf 3277083)) (node (lf 125906229469349) (lf 15906480325) (lf 1958123) (lf 3408215)) (node (lf 16040452239) (lf 14698586323) (lf 1007715) (lf 13087408144))) (node (node (node (lf 756683911430455428) (lf 139650057355316) (lf 756683911430455428) (lf 756683911430455428)) (lf 8523341855) (lf 68725718556701) (lf 141304359002353)) (node (node (lf 18790645768) (lf 138553766936676) (lf 18790645768) (lf 18790645768)) (lf 127008023044231) (lf 9445746397716005191888) (lf 3326251)) (node (lf 11342766217) (lf 16040730831) (lf 139104396091565) (lf 3514795)) (node (lf 132504104607913) (lf 990910679573217428) (lf 1728691) (lf 16644276252)))) (node (node (node (node (lf 1335443) (lf 1573027) (lf 1335443) (lf 1335443)) (lf 846776247694688404) (lf 9076798002144061472918) (lf 16980598971)) (node (node (lf 6493974569610265067656) (lf 15436636262) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1614019) (lf 139103053652125) (lf 9482770506746634698944)) (node (lf 6936696433977169445004) (lf 119311039013001) (lf 129757741858980) (lf 3178821)) (node (lf 3288702989) (lf 62127843385361) (lf 132507192058063) (lf 3408241))) (node (node (node (lf 13221666949) (lf 1376323) (lf 13221666949) (lf 13221666949)) (lf 12819325107) (lf 6376104027) (lf 139105067180253)) (node (node (lf 1946329107) (lf 117661971955796) (lf 1946329107) (lf 1946329107)) (lf 125907840344261) (lf 69825364451415) (lf 3178761)) (node (lf 303139) (lf 1053962173398220994) (lf 1071983720075411622) (lf 3293515)) (node (lf 4228243495) (lf 132506252353681) (lf 13577312605488510992432) (lf 3473789))) (node (node (node (lf 13356032135) (lf 13087703092) (lf 13356032135) (lf 13356032135)) (lf 106115557138589) (lf 68725987057755) (lf 141304358985967)) (node (node (lf 117110136283269) (lf 139652339056726) (lf 117110136283269) (lf 117110136283269)) (lf 47834057990151) (lf 1144037465621479630) (lf 3522847)) (node (lf 8412526040113556504708) (lf 8707854109071898083468) (lf 68727060930661) (lf 3539287)) (node (lf 1369155862660497452) (lf 14698569875) (lf 811059) (lf 10469228572))) (node (node (node (lf 86321394720901) (lf 14228652116) (lf 86321394720901) (lf 86321394720901)) (lf 105565935583406) (lf 105181121517887267174711324) (lf 141304358969569)) (node (node (lf 17044376608787) (lf 138553901154406) (lf 17044376608787) (lf 17044376608787)) (lf 1646665) (lf 9445746397715736690848) (lf 3391797)) (node (lf 11879653513) (lf 13893165199) (lf 130307497500845) (lf 3375461)) (node (lf 3959857203) (lf 1761367) (lf 16712130775) (lf 12080021534)))) (node (node (node (node (lf 1409359877) (lf 15033720928) (lf 1409359877) (lf 1409359877)) (lf 20804255782) (lf 136903762043093) (lf 9372081034554964132026)) (node (node (lf 7674638256168252833928) (lf 16913031292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1613893) (lf 9298154428528259072156) (lf 3227907)) (node (lf 8117414157133615890572) (lf 972888033719779464) (lf 1892455) (lf 3227975)) (node (lf 11879686309) (lf 114912858284177) (lf 132507191861423) (lf 3506545))) (node (node (node (lf 2617319431) (lf 14362673238) (lf 2617319431) (lf 2617319431)) (lf 9224227824150620029082) (lf 104576584825608357357961242) (lf 1153060609606910172)) (node (node (lf 3557007381) (lf 15772319828) (lf 3557007381) (lf 3557007381)) (lf 125908377247941) (lf 52232641437727) (lf 3277077)) (node (lf 1368227) (lf 6241755205) (lf 57731273498697) (lf 3277139)) (node (lf 7449468943) (lf 1728595) (lf 141303419363537) (lf 3383707))) (node (node (node (lf 4899020805) (lf 123157382692916) (lf 4899020805) (lf 4899020805)) (lf 139101174472861) (lf 53332555767885) (lf 140203773386943)) (node (node (lf 954862087049461892) (lf 131956428636256) (lf 954862087049461892) (lf 954862087049461892)) (lf 98531217821735768159698950) (lf 1585320401457348688) (lf 3211559)) (node (lf 10847144907794593103878) (lf 6375989319) (lf 68727060930605) (lf 3342685)) (node (lf 106114751783057) (lf 51132995510293) (lf 2023651) (lf 12886179868))) (node (node (node (lf 918828891648401540) (lf 15436611686) (lf 918828891648401540) (lf 918828891648401540)) (lf 106115691421857) (lf 139103053766869) (lf 141304358772929)) (node (node (lf 120407060603027) (lf 16912449643) (lf 120407060603027) (lf 120407060603027)) (lf 44535120437257) (lf 106993846205060452603936802) (lf 3522869)) (node (lf 1433773) (lf 8781650092566125265038) (lf 9298226494919463764140) (lf 3506533)) (node (lf 12148170899) (lf 188022327492678) (lf 17249018103) (lf 14362001438))))) (node (node (node (node (node (lf 1106053) (lf 2031646) (lf 1106053) (lf 1106053)) (lf 1387141674136125476) (lf 122609976631495) (lf 8523849851)) (node (node (lf 43432789811215) (lf 16913006716) (lf 43432789811215) (lf 43432789811215)) (lf 106115557105825) (lf 123709890928797) (lf 141304224686273)) (node (node (lf 15944730714125) (lf 138554572243056) (lf 15944730714125) (lf 15944730714125)) (lf 12101532530700077023240) (lf 57731139018789) (lf 3506487)) (node (lf 1925295) (lf 53331750395977) (lf 69826572574799) (lf 3506535))) (node (node (node (lf 4630814725) (lf 2031651) (lf 4630814725) (lf 4630814725)) (lf 12886376616) (lf 136904298930389) (lf 1711436586065690716)) (node (node (lf 12013707411) (lf 123158724870216) (lf 12013707411) (lf 12013707411)) (lf 55530236715013) (lf 53332690034719) (lf 3350935)) (node (lf 10551960982613777399822) (lf 1695949) (lf 13208364209916567371846) (lf 3424585)) (node (lf 15906349229) (lf 114912724066449) (lf 9372026984762366017742) (lf 3449251))) (node (node (node (lf 11208302727) (lf 1925288) (lf 11208302727) (lf 11208302727)) (lf 68723570810925) (lf 16846151899) (lf 2089087)) (node (node (lf 29139004465157) (lf 123159664394326) (lf 29139004465157) (lf 29139004465157)) (lf 8412670172895966150788) (lf 140202833862875) (lf 3490073)) (node (lf 55528894275589) (lf 15906513101) (lf 876643) (lf 3490133)) (node (lf 16040452263) (lf 5839151123) (lf 1085498367919390896) (lf 10939924496))) (node (node (node (lf 92918464454789) (lf 131953475846196) (lf 92918464454789) (lf 92918464454789)) (lf 8523341883) (lf 68725987057693) (lf 9445881518900173848766)) (node (node (lf 18790645768) (lf 15772450916) (lf 18790645768) (lf 18790645768)) (lf 118210990497927) (lf 123710025212065) (lf 3244331)) (node (lf 783718705347707014) (lf 100949364644900102929432590) (lf 132507057823949) (lf 3440993)) (node (lf 106114751766673) (lf 121510599237829) (lf 2056371) (lf 123155772080156)))) (node (node (node (node (lf 1204359) (lf 1376419) (lf 1204359) (lf 1204359)) (lf 12148170901) (lf 8191327264458147414166) (lf 8523833403)) (node (node (lf 1187857) (lf 14362894422) (lf 1187857) (lf 1187857)) (lf 581699) (lf 139103053717709) (lf 141303956119745)) (node (node (lf 88521223397525) (lf 139654889193596) (lf 88521223397525) (lf 88521223397525)) (lf 110514274869385) (lf 13134568226422339960868) (lf 3277119)) (node (lf 1417261) (lf 62127843418129) (lf 110620845065368920025317422) (lf 3285391))) (node (node (node (lf 11074117765) (lf 17046986878) (lf 11074117765) (lf 11074117765)) (lf 4094124083) (lf 1117012018962530504) (lf 1711436585126035516)) (node (node (lf 14161240211) (lf 16644636744) (lf 14161240211) (lf 14161240211)) (lf 97926681079912863791333380) (lf 69825498701903) (lf 3514795)) (node (lf 123708011454621) (lf 1695939) (lf 131407143297191) (lf 3195211)) (node (lf 3288719399) (lf 132506252353737) (lf 9372022478413690945710) (lf 3391869))) (node (node (node (lf 13355835527) (lf 17047027838) (lf 13355835527) (lf 13355835527)) (lf 106115557187741) (lf 9224371956933029675162) (lf 1720444884831944766)) (node (node (lf 117110136283283) (lf 131955757547606) (lf 117110136283283) (lf 117110136283283)) (lf 56630687899719) (lf 140202699612375) (lf 3490077)) (node (lf 125905424130181) (lf 13758931085) (lf 1925347) (lf 3424599)) (node (lf 8781505959783715618958) (lf 14295916691) (lf 1007699) (lf 117657408552976))) (node (node (node (lf 24740957921293) (lf 1572931) (lf 24740957921293) (lf 24740957921293)) (lf 11732696719070832476190) (lf 68725718491165) (lf 141304359002337)) (node (node (lf 2293768) (lf 139653278580836) (lf 2293768) (lf 2293768)) (lf 7896134315035445444742) (lf 8302034753247350751392) (lf 3178801)) (node (lf 11879653541) (lf 14027448463) (lf 132507057627309) (lf 3539297)) (node (lf 132503030800529) (lf 972894631594852500) (lf 1126035161941164210) (lf 139648446742556)))) (node (node (node (node (lf 1597587) (lf 1597603) (lf 1597587) (lf 1597587)) (lf 170428463464486) (lf 9076798001593970114710) (lf 17114816731)) (node (node (lf 7674638247921714299016) (lf 1597547) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1630403) (lf 8265136760400524181660) (lf 3162371)) (node (lf 8117288054694580748428) (lf 972891882211819716) (lf 125909249589412) (lf 3227973)) (node (lf 4094009381) (lf 62128917192721) (lf 132507192058031) (lf 3441009))) (node (node (node (lf 13221798021) (lf 1597608) (lf 13221798021) (lf 13221798021)) (lf 16845889723) (lf 6241869907) (lf 141304224653533)) (node (node (lf 3556941843) (lf 123159530176596) (lf 3556941843) (lf 3556941843)) (lf 125908377215173) (lf 52232909938719) (lf 3326221)) (node (lf 319523) (lf 1679437) (lf 1108012517094375590) (lf 3342667)) (node (lf 3154436111) (lf 8855446076609906966728) (lf 13577312605488242360368) (lf 3506557))) (node (node (node (lf 1122313) (lf 109963242962996) (lf 1122313) (lf 1122313)) (lf 139101174472885) (lf 53332555816989) (lf 141304358953199)) (node (node (lf 810733704834072708) (lf 126458870415456) (lf 810733704834072708) (lf 810733704834072708)) (lf 56630687883271) (lf 1144036915530088654) (lf 3178789)) (node (lf 1368103) (lf 1695823) (lf 62129722662989) (lf 3391835)) (node (lf 106114751783081) (lf 8043744303020015894674) (lf 679987) (lf 10940022812))) (node (node (node (lf 95118293082253) (lf 14362869846) (lf 95118293082253) (lf 95118293082253)) (lf 139650863194298) (lf 123709890978005) (lf 141304358969537)) (node (node (lf 32437673631771) (lf 139653412798566) (lf 32437673631771) (lf 32437673631771)) (lf 40136939708425) (lf 9445746396616225063072) (lf 3424565)) (node (lf 792726454291169416) (lf 16040845519) (lf 139104127393965) (lf 3391845)) (node (lf 3557187603) (lf 52232641470535) (lf 17114783975) (lf 1572894)))) (node (node (node (node (lf 2483101701) (lf 15302156388) (lf 2483101701) (lf 2483101701)) (lf 12953493673) (lf 123709622509769) (lf 2072701)) (node (node (lf 5570207763) (lf 17046683715) (lf 5570207763) (lf 5570207763)) (lf 46734412161093) (lf 9298167940976408625308) (lf 3252619)) (node (lf 52231030431759) (lf 972891882211819656) (lf 57731273482279) (lf 3293511)) (node (lf 15906250925) (lf 132506252353743) (lf 140203773452495) (lf 3391859))) (node (node (node (lf 4764803079) (lf 15033761888) (lf 4764803079) (lf 4764803079)) (lf 1548349) (lf 14967087323) (lf 1153060609606910140)) (node (node (lf 5704491029) (lf 131955623329876) (lf 5704491029) (lf 5704491029)) (lf 125907840311429) (lf 69825364418591) (lf 3375385)) (node (lf 1466531) (lf 7315628109) (lf 62129454243913) (lf 3375445)) (node (lf 11879702695) (lf 5839167571) (lf 141303419347153) (lf 3408255))) (node (node (node (lf 4899086345) (lf 125356405981236) (lf 4899086345) (lf 4899086345)) (lf 139100905906333) (lf 68725987057749) (lf 9445881521099734106334)) (node (node (lf 954862087519248516) (lf 16644833376) (lf 954862087519248516) (lf 954862087519248516)) (lf 118211393167559) (lf 193520556818524) (lf 3227943)) (node (lf 96218610196615) (lf 7449731143) (lf 68726792429645) (lf 3211615)) (node (lf 132504104607919) (lf 1531274456545771588) (lf 2023635) (lf 13087506460))) (node (node (node (lf 918828892453707908) (lf 1572971) (lf 918828892453707908) (lf 918828892453707908)) (lf 12953575601) (lf 121510733455517) (lf 141304224751857)) (node (node (lf 102265051635858) (lf 16913358972) (lf 102265051635858) (lf 102265051635858)) (lf 57729259970569) (lf 15504023779) (lf 3359031)) (node (lf 1532077) (lf 1712209) (lf 1957999) (lf 3539301)) (node (lf 12550824083) (lf 188022797295686) (lf 16712130777) (lf 15033171998))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d9a488c2cf07f1 0x137c361c6c30f4e 0x31422f80eb1227 0x245e303864e922b) (w 0xefc1fd491984da 0x189c2e783de9237 0x9c4139818c923b 0x24862e7864e923f)) (q (w 0x1dda491c67d09ed 0x24963ca87778f62 0x1afc359874b07fd 0x12b4494c0ef124f) (w 0xd3e1a7807c9257 0x822496c4ad07fd 0x1032497c1f3018a 0x1d2a498c5f909a2))) (q (q (w 0x24d639189338f7a 0x1afc49bc7bd0dfd 0x3ac49dc2191273 0x24fe062893d83e6) (w 0x1eba4a0c4b31231 0x25163b289438f62 0x118c4a3c4df0c4e 0x1b5c0a449498abe)) (q (w 0x252e00286970d32 0x25a4a6c5810c99 0x1fe19a807f0112 0x25e2ef85e50cbd) (w 0xfb42b280350589 0xf34309863d07d6 0x43c05280fe929f 0x474119810292a3)))) (q (q (q (w 0x24cc35f4117822e 0x3bc4aac3fb12a7 0x174410c495780be 0x1abc3e087070c9e) (w 0x25663a787530d56 0x624adc5d707f5 0xfac1f68035019a 0x18f42f283ec92bb)) (q (w 0x25860f9821892bf 0xf824b1c6110c79 0x17e42084965877e 0x10442fd82f092cf) (w 0x1ef43dd4969881e 0x12fc4ac83fa92d7 0x177c20a496d877e 0x132416f840f881e))) (q (q (w 0x35415c83ee882b 0x25be05e820881ab 0x21e24b8c66b12c5 0x221a4b9c6830d02) (w 0x25d64b988e10d1e 0x21624bbc5db0c79 0x25e643488570852 0x2214439842910e9)) (q (w 0x1844338864092f7 0x25fe3de873e92fb 0x19ac44349818e96 0x1a0c44449838cee) (w 0x19024c2c983121e 0x95c4be49878c22 0x262e3de87629313 0x263e271898d8f76))))) (q (q (q (q (w 0x1bda4c8c66b0c05 0x1d9427049938f4e 0x265e3b184e2932b 0x242c48686711109) (w 0x1e6c3a84999930a 0x24dc379499b8f0a 0x267e3d88740933b 0x1bd410549a18eca)) (q (w 0x262c3a549a38d52 0x1aa43b284e49317 0x269e37f8216934b 0x26a6359876309c9) (w 0x14da4d2c9a50e81 0x1db43b549ab85ca 0x26b617284128ed7 0x1d0a4d7c6070c95))) (q (q (w 0x173c32547438f4e 0x269a4d9c3f91363 0x1ec43b249a78d66 0x26de15983ea936b) (w 0x261a4dcc6110c7d 0x78c0c649bb8cde 0x26fe15983f2937b 0x22ca4e0c1f30415)) (q (w 0x1e4a4e1c8b10cd6 0x159432249c58f7a 0x1b3e35786ce938f 0xc9437587610e69) (w 0x166c0c649c982f6 0xd841b289b29397 0xd96173801886c3 0x19024d9c2570c81)))) (q (q (q (w 0x1bb24e6c451047e 0xfb2376c17b0d4e 0x24841fc49cf8796 0x274e24983ec93a3) (w 0x275623f84910669 0x275e18e8343063d 0x624ecc7b10de9 0x191244dc8291136)) (q (w 0x1bea4edc4950ad6 0x277e3a389dd8eda 0x27863bd879b0e89 0xacc24880cd07e5) (w 0x27964d283e493c7 0xd924f3c76d0e8d 0x1ef43c04365852e 0x27a6309844e8f03))) (q (q (w 0xcd24f5c48909d9 0x175c1f149ed8902 0x1bae375817a93df 0x1eea4f8c4851375) (w 0xdcc2d749c5938a 0x27d61a685c293e7 0x27de21f834b0669 0x27e627a84f706e2)) (q (w 0x3f61ea80fd089d 0xfea4fdc57f0ca1 0x1fe400c49219242 0x61410047f18fe2) (w 0x4f4112822102ce 0x1acc37f821a8ff3 0x27fe10486f313fb 0x8244c9c9930f65)))))) (q (q (q (q (q (w 0x2f423382490c56 0x25764ea895c9403 0x18aa4eac7a70f65 0x89443b4a039326) (w 0x281e233862a940b 0x17ba504ca051079 0x3441f94a0b8882 0xcd400c84910566)) (q (w 0x28364ae83cd079e 0xfb2507c491137d 0x23124fbc3ef13ee 0x25a2508c8750cee) (w 0x18cc1f6496993ee 0xadc28b49f78bde 0x186e30d85ee9427 0x6250ac5d70411))) (q (q (w 0xfb420880350146 0xf2c220844707d6 0x2ac0538968942f 0x1fe61e582270ff2) (w 0x59c33b81850c39 0x25724b4c13d044e 0x4f414b82ef0796 0x1e9c3a74a1980aa)) (q (w 0xfe450dc7c10e9f 0x287e3d38726943b 0x138c1838a218ece 0x2896308865e9447) (w 0x1c0e3e087a70e05 0x1a72513c64f042e 0x6942bd4a298f4a 0x1cc2515c5130a2e)))) (q (q (q (w 0x28a619280051452 0x1394516c9450c55 0x28c61608a2a945f 0x1cc2519c1f3040d) (w 0x17342854a358f4a 0x28e625583f8946f 0xc043a087b10e49 0x28f62b885149477)) (q (w 0x28fe0ff86150bdd 0x63210bc1f3042d 0x27b212fc25304be 0x71404649ed892a) (w 0x29064c6864e838b 0x17ba352c6a70d49 0x5fc34a82010c2e 0xb0c004857b044a))) (q (q (w 0x88c19a8a2b07a2 0xd340b485168d4f 0x4f426c82970d4e 0x29162e985089487) (w 0x1c1c523c76d0ea5 0x292e3b184de9493 0xfe4526c74b0d66 0x117c527c3bf07f3)) (q (w 0x294e30985ee94a3 0x295623080c907c1 0x185419a85770319 0x97c32286410c26) (w 0x9b451349ed93da 0x1bd2513c6070966 0x26d610484e5136a 0x139252bc39109c5))))) (q (q (q (q (w 0x293c42d4a59928a 0xb2430184050446 0x59c2f984a108be 0x293e02a813d0386) (w 0x296e43d82a310e5 0x1acc37f8263042d 0xefc5024a5d8e7e 0x31422f8a5d07c2)) (q (w 0x297e202860294bb 0x70c0b38a4f14ba 0x1540ab813d0be6 0x2976112883c949f) (w 0x134a530c23f0515 0x198430b8603080a 0x13642f98371149e 0x1bfc10b4a4f8a5e))) (q (q (w 0x1392531c7ad0d66 0xb9442b8a658722 0x1aa43b28a6310b6 0x145443d4a638f5e) (w 0x298c31385530aaa 0x15bc19a4a6388be 0xa5c2e485c506d2 0x1acc37f821c94cf)) (q (w 0x155443d4a698f5a 0x145c534862714d7 0x298c1fa842d061a 0x5a40b58a671106) (w 0x59c0c68223044a 0x186413181c30c06 0x199c2a886050c2e 0x13642f98a4f0cbe)))) (q (q (q (w 0x14bc02a8157027a 0xc3622f83d90a5a 0x170a516ca2d09bd 0x24b2527c5c9033e) (w 0x89413a4a63949a 0x199c30c81c302ce 0x10a417783710cbe 0x4f414b88b50c06)) (q (w 0x297c3334a6980aa 0x297e52f865e94db 0x59c1128275046e 0x4f45348a6d0386) (w 0x10743014a6980aa 0x29c652483fe94df 0xdc4539c61709a5 0x134a53ac6670cc2))) (q (q (w 0x197c2f78371088a 0x89413a8237046a 0xfd453a81c302ce 0x4f426c85f314d2) (w 0x8de296852f00aa 0x11162e18a4f0af9 0x6fe0df816b02cd 0x63211bc30d046d)) (q (w 0x28140b3430d8c32 0x58441e4a05827a 0x86a502c055140a 0x7cc1ff8a4f9492) (w 0xb2453ac4ab14d3 0x88453bc831109e 0x29e6502883302ae 0x2142395c76d0e55))))))) (q (q (q (q (q (q (w 0x29f62558a7b94d2 0x29a453fc4ad1015 0x89453eca7d10da 0xb245028a790446) (w 0x89443a4a0582ae 0x2a06059811a94f3 0x20ea364c6b10d91 0x28145378a8394f2)) (q (w 0x1fea502c2370be6 0xe5c2714a85944e 0x2a2615183de950f 0x88c545c22510a1) (w 0x1d0e3a187b2951b 0x154c14e862707ca 0x1eb2547c5150a2e 0x220a548c15713fa))) (q (q (w 0x189c2a985550b8a 0x181c547887b1522 0x31422f852d0a5e 0x173c1f04a9183e6) (w 0x1abc3d987470c56 0x1d1e37b86fb0d56 0x2a444444a93925e 0x5a411282231516)) (q (w 0x1a740024a9182d6 0x8fc497469d8d3e 0x8dc548884e8d3f 0x70c0b34a95940a) (w 0x7cc51387f2952f 0x28145488157152a 0xd1c2be4a95846e 0x172254cc5c50b92)))) (q (q (q (w 0x8844194a9b86fe 0x2a4454a8831153b 0x1ff211bc237140a 0x217a502c4ab0966) (w 0x171a548c8570546 0x1afc0754a958aa6 0x2a8637f86b3153f 0x632384c6b10e11)) (q (w 0x1a344334aa382c2 0x2a9642f88510aaa 0x2702553c68d1065 0x175c10d4aa9818a) (w 0x1ac635886fc9557 0x1bf60f989fd0e7d 0xe4435487250601 0x189c43387af0a82))) (q (q (w 0x21445528a910d1a 0xf92552c45f10ae 0x31422f81570dfa 0x20e237ec607154a) (w 0x296c1518aa5844a 0x1bf616482370dfa 0x21ec556c2251081 0x2aa237ec2e50dfa)) (q (w 0x189c3d986ab0dee 0x54c01b85130aa6 0x50c09e816702fa 0x181c0628a8f02d2) (w 0x1bde11288308d57 0x1bf43558aaf90a2 0x1aae22f852d00aa 0x17bc30e818502cd))))) (q (q (q (q (w 0xb0c1e981fd0656 0x144c28a80370032 0x1bf602a813d052e 0x28ac34689410fed) (w 0x59c0c2861d0656 0x17bc323861f027a 0x54400c83d303fa 0x7f609e85f30a2e)) (q (w 0x59c0be8aa70af5 0x1acc3dd81fd069a 0x154c11186270f5a 0x15409e82970a96) (w 0x8dc22f861f0a5a 0x1bf20fec6ab0c0e 0xdc0a682c3065a 0x1aac0fe85130a2a))) (q (q (w 0x14b42f982970c8e 0x7f630f82e507b2 0x20ca30ec7470411 0x145237ec84f0cee) (w 0x17ba3a3c3d91486 0x6341e9861903fe 0x1d1c0a7814b0032 0x4f426c82970d2a)) (q (w 0x22223a3c88100aa 0x187c3a38a438ce6 0x1bf40b082250dfa 0xb9429685f303fa) (w 0xf920fec23705d6 0x15041c882a31476 0x1bf6459890911de 0x15043a3c3910601)))) (q (q (q (w 0x1d14356872910e6 0x21ec52d888307ca 0x290a37ec6fd0cee 0x31435586fd0d1a) (w 0x117c17282c90406 0x5ea37ec1fd046e 0x1d0c1f046e78dce 0x173c31347458c4e)) (q (w 0x1cfc3d683e11477 0x2ac62e685089487 0x1a52398c7310649 0x191c30f84d90442) (w 0x2acc1118aa69567 0x1e62355c2370d56 0x2a9e3b487998f36 0x15042728a210601))) (q (q (w 0x2ace1c882a31443 0x19cc41c88491082 0xb24111884f08be 0xe445104ab585ca) (w 0x217c548867310ce 0x1aac55a885710da 0x8dc22f81fd0dfa 0x27920fec2e50592)) (q (w 0x23b443582a3018a 0xa8c2a083008d57 0x23b433588ee8dfb 0x19ac33989069443) (w 0x243c33f89089523 0x2acc4e14ab59522 0x297a55bca21156a 0x22cc4588a5f8c22)))))) (q (q (q (q (q (w 0x1aac54d89069163 0x5ac52f88ed1566 0x29b40e181670446 0x1aae02a813d0592) (w 0x6fe09e81bf0b91 0x2a6e4368223109d 0x2ae615189e5018a 0x2ae4484837f037d)) (q (w 0x22c435588ef1566 0x6fe02a82c9156e 0x1fbc4f68161109d 0x4f414b890f1206) (w 0x269c39146ab88c2 0x269e0bf827491df 0xe4437e4ab39532 0x7cc4778ab3120e))) (q (q (w 0x88c112816b10d6 0x70c47f88ed02ce 0x1aac5368a5f04c6 0x4f42f982c91162) (w 0xb94297805502ae 0x88c42646ab85d6 0x3ac062886b11db 0x1bf439486ad0d8a)) (q (w 0x23be1648ab50722 0x241e062822310d9 0x23bc335884f01d6 0x1bf439486ad0d8a) (w 0x270c55a82c90722 0x17cc0df86ab1442 0x14520dfc2e50a5e 0xcd40c686ab8aea)))) (q (q (q (w 0x59c30b861902d2 0x29b420281c30cbe 0x15409e82970c06 0x145c1a686a68d5b) (w 0x213409e81690a2a 0x23fc48786ad0ce6 0x14bc26c85f3052e 0x1a9e17582e50a5a)) (q (w 0x640c683d3147d 0x2792356c14f0296 0x8e408d87ef08c2 0xf4401a80310bde) (w 0x241c0c683350586 0x18c42b98571053a 0x145428b86390c6e 0xe4442781610d5a))) (q (q (w 0x2ad433589031166 0x15409e85f3052e 0x1a9c17582e50a5a 0x2792318c3d9037e) (w 0xa7423089090722 0x145c3f780c50aca 0x5a44f6886d0a2a 0x240c09e81610446)) (q (w 0x1bd43d886c082d3 0x297c0b4884e8c6f 0x6fc35386311162 0x14b429785f3052e) (w 0x5a617582e507b2 0x82a0dfc4b30fe5 0x9b449f4631818a 0x1ca2353c7f70c73))))) (q (q (q (q (w 0x1bf636286ad8f36 0x802353c6a710a1 0x1bf407840ad815a 0x22c613687f68e53) (w 0x5a411282230d4d 0x23be41986a783fa 0x20c4483c6390fe5 0x23bc4e1c221121f)) (q (w 0x5a635381fd02d2 0x7f607886c309c9 0xf8a353c5730a29 0x3c2477c517053a) (w 0x267c36049ed9272 0x1a6434b80049443 0x1a6631c88088d2f 0x213251fc26d0439))) (q (q (w 0x1d041f04a5f844a 0x24cc37947418d52 0x3ac4a983fc9567 0x3141648ab5877e) (w 0x5a446988ed10d6 0x297e52f888691db 0x7cc55bca4f07f9 0x29462558a509573)) (q (w 0x298a55dc3bf1571 0x15441864a63895a 0x154651080ea861b 0x19dc3fb4abd87c2) (w 0xb2422f8a631016 0x1ff2528c2c914a2 0x23540f98a27944e 0x29440ab88770cee)))) (q (q (q (w 0x216a531c169046e 0x8dc5288a630446 0x294441e816911da 0x23b60b488ed046e) (w 0x15409e822302cd 0x1acc3a583fc94a3 0x2afe1f08a638e7e 0x2944560c1611065)) (q (w 0xb24255815714f6 0x2b0e111883294a3 0x21dc30f8a511309 0x2946476868302d2) (w 0x2af2562c0c51569 0x18443304ac7877e 0x2b2e1df8a389593 0x8741318ac91535))) (q (q (w 0xff43a986af0e0e 0x2b22357c3bf1572 0x21dc46a8225152e 0x1abe0ab813d0d5e) (w 0x29a44ac826d0fe9 0x20f40ab8acb0956 0x29ea3a9c2250442 0x1d4c43b84ab1586)) (q (w 0x5a44768a510d5e 0x1540ab85f30592 0x10a417741698a5e 0x30402e80f08d5f) (w 0x4f456081668ea7 0x289453e48ed80aa 0xb2414b82ef06e2 0xbd44bd4a5187ea)))))))) (q (q (q (q (q (q (q (w 0x23b41118a5114fb 0x5a4297805502ae 0x21d2476c5f30c06 0x107443b4a5182d2) (w 0x17cc30188ed14a2 0x107453b883c91db 0x70c41d8ac90c06 0x23b4112822102ce)) (q (w 0x1540ab813d0be6 0x21d2476c1690a5e 0x5a44768a518d06 0x2a5e02b80ee94ef) (w 0x62e100818b0669 0xfb41a580ab08fa 0x17ba4fbc3ef13ee 0x18cc247847d0316))) (q (q (w 0x28c00c803507d6 0x10741e5841113ee 0x4f42f9829705d6 0x1284502852d00aa) (w 0xfc414e83028317 0x27de49687f28c67 0xb9450482c914f5 0x2816341818b02ae)) (q (w 0xe4427189fd0ec5 0x2144441887303e6 0x1a0c0c5867f02ae 0x26144768a77140a) (w 0x1a0c56188ed0c3e 0x2aac1fe418b91da 0x28161118a9c91db 0x23b253bc2c10a2d)))) (q (q (q (w 0x3c237fc6ff0e96 0x2a14508474b8182 0x230c42c823703e6 0x28140c5816902ae) (w 0x22044ae87dc82d3 0x61c4ae87d891db 0xa5c476822502ce 0x297a0c3c055027a)) (q (w 0x61e0f981871402 0x1fe42f78a1712d1 0x10740c3495d844a 0x89444341878796) (w 0x181c2f788ff0ff2 0x10741e581870c0a 0x17cc14b82e505d6 0x28140c5852d00aa))) (q (q (w 0x29d4469418782d2 0x7cc53a8a268ff3 0x55c0c581870ff2 0x10a450641878592) (w 0x15409e829705de 0x23fe03b80988ff3 0x25a610485d10c55 0x1ebe35486f50f5e)) (q (w 0x1fe4172841d1431 0x1b1c4ee82088ff3 0x283605e89dd81d6 0x29a4508c4ad1011) (w 0x1642318a28942f 0x3ac07784e50182 0xb8443983911433 0x1f7435f87630ff2))))) (q (q (q (q (w 0x12a437f8a010d66 0x29a425185cf078e 0x5a40ab82c91572 0x21fc437881303e6) (w 0x289e0c588871102 0x2f423382491369 0xf2c43988ed0722 0x21dc17282eb083a)) (q (w 0x221c3398883144e 0x15409e82971112 0x7cc0c381690316 0x13941c888b291db) (w 0x1aa446a876505ca 0x8242e786f51572 0xb2405e82491402 0x26a437f46a983e6))) (q (q (w 0xb8446a88b30722 0x1aa43f787f905d6 0x240c0b481570592 0x1afc3b18a188d53) (w 0xe441e386ff0d66 0xb8446a88b31572 0x1fbc3fc835705d6 0xb24354846708aa)) (q (w 0x20b4480816902ae 0x26144848903113e 0x61c47686770d1a 0xffc4c584e2830f) (w 0x3ba359c4ab0d53 0x28043ec46f58dfa 0x20b616083f28dfb 0x227e41e84ab109d)))) (q (q (q (w 0x21b443383910d65 0x214442d86770d1a 0x2814164818710ae 0x285a359c2e105d6) (w 0x8dc43588d302ae 0x62c16482eb0d66 0x29bc3574237940a 0x2142357c2970c06)) (q (w 0x10740c3886512ba 0xa5c09e82ef0796 0x1abc502818b0a5a 0x17cc02a8169046e) (w 0x21b433b88508a5b 0x119c3b184df0956 0x1fe437f87db0f7a 0x61c42d886b10ca))) (q (q (w 0x28140c582c902ae 0xb9402a82370d5e 0x5a60b485f30a5a 0x61e3db86fb12d1) (w 0xeda0c5c3910d51 0x8de04d80950692 0x25b2296c67f0b91 0x32430e46b384da)) (q (w 0x1554313461d8492 0x1fe61e584108dff 0x216e2ae82470c51 0x20fa432c4ab14fd) (w 0x180c177886b8856 0x70c536866706e2 0x15414b813d02ce 0x21d455d885091db)))))) (q (q (q (q (q (w 0xb2443c842710ee 0x822481c1570c06 0x10ac301495d933a 0x88c112890292d3) (w 0x14bc2f9816911da 0x180c21088789207 0x17cc47682251206 0x180a297c1690a5e)) (q (w 0x2aec46248ed8be6 0x23b4210842711aa 0x55c4718a9b0592 0x2222297c1690a5e) (w 0x14bc0b488e30d1e 0x25b61a685149207 0x18724c5c02b0641 0x19dc43c461d88da))) (q (q (w 0x5a429789030cea 0x1dd63de87748a5f 0x1712481c5d50a15 0x10b24d4c5c9068e) (w 0xffa4dac2eb05c2 0x149a50bc2cf097e 0xc1a50cc3fd0ba6 0x16043254a27872a)) (q (w 0x29b623683e09453 0x3de07b80f91391 0x1f023bac7750f75 0x13fc29b4a758f4e) (w 0x27543bc4a7b8be6 0x29fe264840c93ab 0x2a161e884c50819 0xf8254dc3d30825)))) (q (q (q (w 0x6324c0c91b1302 0xf8a127c24f04b2 0x1ca41834aab94b6 0x127624e84ec8e53) (w 0x47255cc3730b59 0x16344e441a38346 0x174c295458b8b16 0xc1649a83049577)) (q (w 0x2afa3cbc7a70f2d 0x246255fc3bf059e 0xe8c27b4ac1897e 0x1de2566c4891597) (w 0x1db43be47798f4e 0x27864f085088efb 0x1eea53aca750f05 0x1e6c3c247bb92fe))) (q (q (w 0xe7c26484f48f0b 0x131423d84f092ff 0x21604280f6959f 0x143a568c5550c51) (w 0x1e6c3bd4ad385fa 0x1c9e3cb87268ef7 0x1e5e0ab82c90a6d 0x246a55dcabb07f9)) (q (w 0x10643fc4a1b9436 0x2b562b2863e8ff3 0x233e46782cf1159 0x286e25f8a1b1581) (w 0x14da560c0490a6d 0xe541844ad78bee 0x2b6e1d785c895b3 0x3da352c6a50009))))) (q (q (q (q (w 0x1be085810d00de 0x103a085c5f70a65 0x132c2074add898a 0x2b8627d852895bf) (w 0x272571c2e9063d 0xc343304ae5876a 0x2ba61d7831e95cf 0x2523bec77d0d8d)) (q (w 0x38a575c047009a 0x1e0a071c0e5001e 0x12141f640e58f4e 0x96c128818c8f07) (w 0x2bbe0648a6c95db 0x2602578c4ff0a61 0x24d41834981877e 0x67e0cf851495e7))) (q (q (w 0xc3236ac7130da9 0x1c4e33386630b36 0x181410c82630cc5 0x28d438b4af58ba2) (w 0x1462157c2af064a 0x176c33347178bc6 0xc41a746658cca 0x13602681c4869f)) (q (w 0x16ba0e2c13f0401 0x15342d342018a9a 0xbce14b82f28b4f 0x16a22d5c54d0b55) (w 0xa5c17845a98a9a 0x140614d850085e3 0xf5a177c29705dd 0xa5416343d78532)))) (q (q (q (w 0xb0e14a82c2858f 0x1052162c2950589 0x4f40b34415883e 0x16b62a685ac82cf) (w 0x15ea2bcc54b0af1 0x152c2be457b8a96 0x54e09d81528a97 0x27ca0aac13b02a9)) (q (w 0x17d4537457d8a9a 0x2b611c80ac8b5f 0x158a11cc54d1571 0x4dc0ae454d8a86) (w 0x57614883c8826f 0xb62158c28d0561 0xa3c16e42d9851e 0xb6e14782da85bb))) (q (q (w 0x1642156c28d0559 0x15142c743c98a8a 0x13f62a384fc8ac7 0x27e20a4c1350291) (w 0x604533458f852a 0x1646199894e8303 0x162a1b0c4bb06c1 0x4c03f458b8a8a)) (q (w 0x4d609a894a80ff 0x12333c6a30009 0x1a84002469b8d36 0x28635d80a0800b) (w 0x5ea350c6e302f5 0x1ba40bd46a38dca 0x1aee396832482f7 0xc92371c72f0649))))))) (q (q (q (q (q (q (w 0x1cd419246e58e66 0xc9639b83248dd3 0xd9a1a0c7390681 0x1cf40ae43678e76) (w 0x10f63ab843c82bb 0x13f2396c77309f9 0x1e7c2ec44fd8ee2 0x1cce3d085d88e5f)) (q (w 0xd9a2ecc7a30bb1 0x1ec41a043678f7a 0x10f63d8843c8683 0x1ae2397c7b10e5d) (w 0x1e9c39946b98f36 0x1b1e3b686c68e67 0x282369c76d0da5 0x1ea435040a18eda))) (q (q (w 0x1aee3d486ba8d43 0x1a8a34dc7ab0d35 0x1eac37146a38f56 0x13f63d584fc8dc7) (w 0x1b7a36cc7a50db1 0x1e9438e46df8f4a 0x1cb63d2872c8e3b 0x5ea002c78f0009)) (q (w 0x1e3c372417b8f1e 0x1c7e3b0871e8dcb 0x1ba2333c7610ccd 0x1c4435b46e98ec2) (w 0xcbe19780188d6f 0x6214cc2990031 0x225c00c4295852a 0xa5e14b80188e23)))) (q (q (q (w 0x6214dc29b0031 0xccc00c43298652 0x1cd641b80188667 0x6239bc8930031) (w 0x21c400c4739911a 0x1cf644e80188e77 0x623abc8a10031 0x225400c4761911e)) (q (w 0x1dc644880188edb 0x623b9c8550031 0x1f7c00c478f8f9a 0x5e00b83348033) (w 0xcd23cdc8170669 0x4c19a400d801a 0xcd6412879a8027 0x2b2280c1410a01))) (q (q (w 0x208c38840ad827e 0xa6e0a0829a827f 0x1cb227ec13909f9 0x203c39a41398272) (w 0x1cb640f87368e23 0x1cea39ac8190e71 0x20ac39e4737902a 0x1cee41787568e73)) (q (w 0x1db239ec81b0ec1 0x20743b847579042 0x1db640887728ec3 0x623b8c7c70f1d) (w 0xcac2c840198fae 0x1fe003807e8b23 0x1dce1d782b70641 0x3400980171135))))) (q (q (q (q (w 0x1c2410c478f91f6 0x19023cfc7c50f37 0x1e8e2bc87a1834e 0xfb41f9834d0bca) (w 0x17123d2c48512be 0x72c13a47a78b26 0x9d63088a250cc6 0xffc1e382d10d39)) (q (w 0x12dc37447a987f6 0x1e8c31e47ab897a 0x1ec61cf84ec8f47 0x1ef61f5834d0f45) (w 0x21c09280850251 0x25744b040858252 0xe44184408783e6 0x1f3651083e48f8f))) (q (q (w 0x118405f87d781e2 0x267c4f782088fbf 0x1844331481793b2 0x79c0ee818c9037) (w 0xe141c5832483bb 0x207e2f2841283cf 0x197a411c4a709bd 0x1f4a412c57f0942)) (q (w 0x77641488fb03ba 0x137a415c1fb0431 0x17e440d4837894a 0x208e229882290ab) (w 0xddc438c4cf0f1d 0x22362fc8ac910aa 0xf84447c5d70431 0x1b0435f899f126e)))) (q (q (q (w 0x1435e489181d6 0x20de22b88368d7b 0x224e13684b30ca1 0x24c244ac3510c81) (w 0x11f43c7489785be 0x18444dc864106a2 0x228624789b6913b 0x23cc27d85810a4d)) (q (w 0x1cda4a5c2c905ca 0x253e0068013002e 0x2524aec6711035 0xe2c272495f80ee) (w 0x27ce259880693df 0x2b424fcc45f09c9 0x5ec3874a218c0e 0xfb2387c22d04de))) (q (q (w 0x182c3154a358836 0x17ec172840c94cf 0xab4352871894df 0x1042156c28d004a) (w 0x289238cc3cb0836 0x6bc10e4ab98cda 0x1af406541b18362 0x1af62c985c88197)) (q (w 0x49a57bc4fb0a11 0x2d423a412781f6 0x1b9434e875b0172 0xf2c51a4af98e62) (w 0x8542f38640946b 0x15143254afb84ae 0xf741564afd8a92 0xf761728530855b)))))) (q (q (q (q (q (w 0x192a57fc3cb07e1 0xd6e25784e306b6 0x2c062b081930c51 0x2c02581cab10c51) (w 0x1cb251bc561146e 0x1cb600680170026 0x2c061e5841b1359 0x253a582c6c701d5)) (q (w 0x183c326494f9102 0x2c262b689b8960f 0xa5a585c66d130d 0x1e2c2a64b0d802e) (w 0x1e442b1454d8dd2 0x2c3e36180ee8f17 0x5c00680130e79 0xacc18c473d919a))) (q (q (w 0x133c022878f074a 0x17e444b840d0826 0x105a466c2e70796 0x247c3894b118796) (w 0x1ab41844b138cf6 0x247c5734b158d8a 0x2b9e33d81e903be 0x164c57385931351)) (q (w 0xf2c5374b178cf6 0x15fc3254a6f8836 0x14c40e3818c9633 0x15b42f186150a6e) (w 0x1e3a58dc6450c82 0x250258ec39b074a 0xd2c16249418e06 0x18fa58fc3ed07de)))) (q (q (q (w 0x165c29c4b218c2a 0x2c963038a2c9647 0xd2c593c00d0589 0x14ca594c3ed07de) (w 0x19cc2c9865f0bc6 0x2cb62f185309657 0x2cac2c981690cbe 0x1c243c44b2b8ce6)) (q (w 0xf2c20e83ec965f 0x2cce33985ae9663 0x16e259ac66b1371 0xdcc3344b378aaa) (w 0x7a40ef818c9673 0x2cf636184e29677 0x2c3616f82e71619 0x189a59fc3cb01a9))) (q (q (w 0x1dbc2724b418c12 0x14c40e381669687 0x26841f24b458a6e 0x14062a785009343) (w 0x153e18f802d062d 0xfba5a3c2c7062d 0x72c2d54b49819e 0x2d3642a8a251697)) (q (w 0xa6244ac8951669 0x26343254b4f87a6 0x1e408e498d89be 0x15ac247896296a3) (w 0x17c4339860296a7 0x2d5e1b685ac96ab 0xb625acc34d0589 0x56c10d42d98082))))) (q (q (q (q (w 0x138a5adc6eb0cce 0x133c2064b5d8962 0xaac06183e496bf 0x14c4297853296c3) (w 0xa5a297c5f10c8e 0x120c23b80a3001a 0x2d8e02983eb07de 0x12625b2c39109b5)) (q (w 0x138224cc49f0656 0xe6427a449f871a 0x9dc0c2827896cf 0x9e61b882f284ef) (w 0xfca5b4c6850c79 0x159431e4b6b890a 0x17dc2c98ae696db 0x2b060238ac095cf))) (q (q (w 0xfea5b7c5670b95 0x13825b8c7631266 0x173c1fd4b73928a 0x2dc65b884de96eb) (w 0x246a5bbc6711591 0x12b45b84b799266 0x160c166852696f7 0x2dfe2e78b7096fb)) (q (w 0x29643174b81945a 0x14c40b4853294b3 0x2e0e25684e282d3 0x144a5c2c4ff0a29) (w 0x108c41c4b8789fe 0x2e2e16783fe9713 0x2e3612e849312f9 0x5a2520ca4109bd)))) (q (q (q (w 0x1cc25c7c5f309fe 0xd841b34b918f52 0x25ac49985870596 0xd9e4cd852686c3) (w 0xc5a2c3c99b0a55 0x2e4e211899b85ca 0x28a44e2c9c50b65 0xf2c1f54b958b02)) (q (w 0x2e662f8881a972f 0xfaa5cdc6770cc5 0x2e7e2128b9d856e 0x2b624e7c419139d) (w 0x1e0450c4ad980be 0x2de435f4a199266 0x2e86242864496f3 0x19325d1c3af0b95))) (q (q (w 0x128448d4a7594ea 0x2e9e15183e4974b 0x2ea627d853b0a15 0x128c5b8c3c516e1) (w 0x25143174bab88aa 0x2eb6231855b14ca 0xe64276828909dd 0xebc27a42898992)) (q (w 0xf825d8c41f175f 0x17ba5d9c4350876 0x7cc1044bb589fe 0x2ee658286fa976f) (w 0x2eee1f5803507d9 0x2ef643782251069 0x3aa3e6c7cd01d5 0x15fc5c74bbf817a))))))))) (q (q (q (q (q (q (q (q (w 0x2f0e4ef82089783 0x13b25e2c59b0cc9 0xfca5e3c3af083e 0x13ca5e4c0d10572) (w 0xb842984bcb876a 0x2f3e2fb859f179b 0x2f462fb85930cbd 0x2f4e264839909dd)) (q (w 0x16645eac4cd0cc9 0x2f660d2815297af 0x26b25edc25d0c89 0x97432049ad8bf6) (w 0x2f7e15b83ee97bb 0x2d1a5f0c2e50639 0x96c31f4b478a9e 0x1d525f1c5730c22))) (q (q (w 0x3143e6479b8f36 0x2f9e1d084f497cb 0x104a4a9c95301d5 0x10425f4c41106e2) (w 0x26425f5c5f5083a 0x108430149918be2 0x2e663358b9897db 0xfba5f7c4270f05)) (q (w 0x24c25f8c3ed0696 0xf4c0704bf385d6 0x2fde17289d697eb 0xa46148828f0801) (w 0x13ca200c26d12c1 0x120c1f94bf9825e 0x19d42f8860297f7 0x2ffe358820a97fb)))) (q (q (q (w 0x14e20680530821 0x14a600c34d0af1 0x300e2fa83cb083a 0x16b2602c6d30e0d) (w 0x14dc298816506ee 0x301e211860282cb 0x103c1b583d10025 0x108c18f89d70826)) (q (w 0x302602380510bea 0x17d4210868b0c05 0x2b7c20781651817 0xbb429b80510842) (w 0x159428a41658bea 0x303e0288412981b 0x249628489250b65 0x14ba608c57502a5))) (q (q (w 0x84428a4c138bc6 0x30562ef86028423 0x198a60bc05f01dd 0x17c45a5c65f1696) (w 0x306e0f785c89833 0x30761e5841b1141 0x2b5a60fc39b0641 0x2b5e17484ff02c6)) (q (w 0x30862ed85e500a5 0x30160928c050431 0xfca611c1f30e5d 0xf3c1f64c25856e) (w 0x2c862b28b20984f 0x2f7a614c1a90af5 0x13fc28b4c2b879e 0x30be26289e8985b))))) (q (q (q (q (w 0xf8a618c6891365 0xdb43324c339786 0x179431e4c3586d6 0xd0c1a383eb186f) (w 0x30ee2fa86029873 0x14a5decbbd1131 0x302429b4c3d87a2 0x302617285f5168a)) (q (w 0x302261fc4a109c5 0x1e404e4c4189fe 0x31161cd85c89887 0x311e2e5836d0b89) (w 0xc5a624c1f312dd 0xb7c1cd8c4b856e 0x313e1b58318989b 0x1032628c4ad09bd))) (q (q (w 0xadc5cb4c5385e2 0x31561e88410972f 0x144a62bc5e90a25 0x2f662f4851717b2) (w 0x18f262cc3af0641 0x316e30885650cda 0x135262ec48507d5 0xd341634c5f8656)) (q (w 0x3aa630c3170a9e 0x256c10d4c63818a 0x3400b873498cb 0x2d3a45ec8bd0026) (w 0x17ec207841105da 0x319e0e085ac969f 0x17124dec1d71379 0x191412f859703b6)))) (q (q (q (w 0xdcc02482f298d3 0x14c2635c3170642 0x17ec5804c6d8bee 0x164c2fb85389603) (w 0x99c13589c898df 0x31ce213860298e3 0x68463ac03702a5 0x18f42f185150a26)) (q (w 0x31de33f8565138e 0x2df263cc6071319 0xf446174b7d8a7e 0xe8c0094c2f88f2) (w 0x256c10c4c7b8732 0x63263ec933126e 0x190431e81a70462 0x29c10781c498ff))) (q (q (w 0x17e41e88b5e841f 0x181c1248a0696bf 0x26de24189b6940f 0x91c10381990c5d) (w 0x2482640c94313b2 0x291c48d4c838956 0xb241ff4c858e0e 0x2cfe20d8b3e990f)) (q (w 0xfea4d8c9b107f5 0x17d46034a4f949e 0xf2c20d8bde980f 0x322e2f48a129913) (w 0x32362c985f71591 0x5721eec4ff07b9 0x1284332415d8dca 0x1c0c3264c8f8afe)))))) (q (q (q (q (q (w 0x324e3a683fc9923 0x325630384ab0c95 0x2c8a4b2c45f12c9 0x164c54c4b2382c2) (w 0xdcc1774c978cf6 0xfc264dc5331933 0x8944134c9d856e 0x3112406c813101a)) (q (w 0xba429b48138b32 0x19dc301482782c6 0x10a464fc5f1188b 0x328e1a383209943) (w 0x14ba652c3470a25 0x6a42bc4ca78b26 0x11744f74ca986a6 0x32ae246864093df))) (q (q (w 0xfc21f3c3e7170d 0x166c5764cad8bca 0x32c61b584f6995f 0x13da23ac33908e9) (w 0x28e2659c3af084a 0x28e61ad83590b9e 0xb0a65ac45f1525 0xea42e54cb7806e)) (q (w 0x9744ed4cb98ad6 0x4e6149813893b7 0x30a2149c29309f9 0xf2c5f544fd86a6) (w 0x2f8e3388be297d7 0x2e5a614c66d1919 0x1a1c4ed4b978836 0x1dce212877293b7)))) (q (q (q (w 0x5a2595c5f71655 0x108c5fb41698be6 0x30e61a28c3897ef 0x2f4a5cdc5f11735) (w 0x17cc5da4bd3883e 0x313620d8c4c991b 0x22522c8c47d0b21 0x107c14448958c22)) (q (w 0x2c5e2fb8b168513 0x2d32466c41b1199 0x64451b4b4d8bf2 0xd8625d8360946f) (w 0x36e06d800901bd 0x37e29a85dd0a71 0x2c5a29ac66b1129 0xe0c1b0432d865a))) (q (q (w 0x212c03587d286c3 0x212c032889a8a73 0x2a6e0518a9a912b 0x2c5e3228ca90239) (w 0x2892654c1470415 0x19e45e54cbb8cde 0x32f61a686449797 0x319649b893318c9)) (q (w 0x145465fc34b196d 0x13cc1d7842e9983 0x2de40754cc389e2 0x18ac3a18a6c96f3) (w 0x149a536c5d10bae 0x239c3964cc5859e 0xebc21284ec8e5b 0x121c09784f691cf))))) (q (q (q (q (w 0x331e34883af084a 0x130e371875f0985 0x1422371c2cf07f9 0x1d7e2e982a10aae) (w 0x33262fc83d1082d 0x23520fdc1fb0435 0x202a46ac4b3095a 0x202e46a87fd0956)) (q (w 0x195e32b86550bdd 0x248246ac4670fd9 0x13c2665c4bf04da 0x19ac5124cb19962) (w 0xea424584f2999b 0x6bc0dc85b6999f 0x334620c8c5c835f 0x103a4c7c98f1451))) (q (q (w 0x2a12669c0450092 0x192a66ac5fb05ca 0xfea66bc60d096a 0x1c8416d4cd9896e) (w 0x12d425d89c88e43 0x17a41f84cdb901a 0x138c19c84de99bb 0x17d433f860299bf)) (q (w 0x3de40680f699c3 0x162a037c80d00dd 0x203434b458b901a 0x1640680048d2f) (w 0x1a9234dc80d0d35 0x203434e46a5901a 0x199e40686668d3b 0x212375c80d0dd5)))) (q (q (q (w 0x20343764085901a 0x1b9e40686e68ddb 0x1a8a350c80d0d41 0x20340bd46a3901a) (w 0x1ea640687a882f7 0xab24e4c80d1391 0x203457c42ad901a 0x32e40680ca95f3)) (q (w 0x2d6a387c80d0e1d 0x20345c84b5b901a 0x20364068c709723 0xc72638c3811391) (w 0x1b8409b4ce38572 0x1b943ad4ce58cce 0x40c08d447588ea 0x6940ce85c699cf))) (q (q (w 0x18434b86b499d3 0x1a5e2f88ccc80c3 0x5c00680130ec1 0x1a9419246b591b6) (w 0x236e095828a8ec3 0x16341358c91042d 0xd2c65e458d82b2 0x32be6578b769923)) (q (w 0x32f606280bd0fc5 0x69e0d481a70239 0x11c2551c13d1545 0x103a675c6bb0eb2) (w 0x4d2676cb4f05e2 0x8e10382090046 0x4d60be818504c1 0x17ec0b182ed0a6d))))))) (q (q (q (q (q (q (w 0x12a4251873099df 0x33ce14f876099e3 0xae41f980290631 0x33de65b851499eb) (w 0xb6a67cc2431391 0x253267dc7310e3a 0x12e42c5494d8c0e 0x3b267ec64d122e)) (q (w 0xf2c6294cff8d92 0x2722680c5f51806 0x17546624d038aba 0x19dc2f886609a0b) (w 0x34263638bbe9a0f 0x1c82685c5f70cc1 0x31d428947218d4a 0xf1c3974c758a2a))) (q (q (w 0x2dde2fb8b769a1b 0xd601a80a5052d 0xff2052c48709e5 0xf2c668488f911e) (w 0x12141e58bba99a3 0x1b740cb86a29a1f 0x5be0b785149a23 0x2aea689c0c516f1)) (q (w 0x1b643734abb85ae 0x303e02a8c0e9a2b 0x2ba268bc6ed0f21 0x16144e44d19884a) (w 0x220411288469a37 0x220649986e2908f 0x263a68ec391132d 0x286435f498f8966)))) (q (q (q (w 0x1e7e4ad879e9a3f 0x1d0c544495b92b2 0x287451447438c4e 0xe261c485b8943b) (w 0x1f042e980e51989 0xb3c2c08a29143a 0x2a260628a9281cb 0xf8a027c04f05e1)) (q (w 0x98c4b04d218546 0x349625583fe9a47 0x205e06282a3102d 0x349e30484350c4d) (w 0x137c271845503cd 0x182c12186289a53 0x34b63038a289a57 0x1b72697c45d09c9))) (q (q (w 0x19f43324d318d46 0x34c669881369a67 0x2f6a69ac6dd026d 0x20b269bc689091a) (w 0xc408e482d81a2 0x34e62e685288063 0x2aea2dbc1bb0b6d 0xdfc18c4abb82b6)) (q (w 0x66e0cd85b89a77 0x23ea0aac15502ed 0x1d6c2394847908e 0x1c3413744738dca) (w 0x1b96302864a84df 0xd7401082f7055d 0x246c5d983fd01da 0xefc1f083e3067a))))) (q (q (q (q (w 0x9340bd870a8e1b 0x9364fd80de82f7 0xd7e1ac835f0b65 0x31b2306c60d0649) (w 0x146a385c59309fe 0x8c44e5475b8aca 0x6842ee8713144a 0x15943ad85130276)) (q (w 0x1c4e423861115aa 0x14ca47dc5931a15 0x272e2fb84ff0b26 0x170a050c0f50141) (w 0x178c28940f586e6 0x34f62b9815293f7 0x63248fc847123d 0x211c03f418d908e))) (q (q (w 0x163e423858e80ff 0x2a62518c8471461 0x211c12f4a99908e 0x28ae4238a2a84bf) (w 0x1112127c847049d 0x211c5764445908e 0x36423800c95db 0x5a009c8470025)) (q (w 0x211c58d4017908e 0x2ca64238b289637 0x2c9a589c8471625 0x211c59d4b27908e) (w 0x2d8e4238b629677 0x2c32573c84715cd 0x211c63f4b0d908e 0x30264238c0898ff)))) (q (q (q (w 0x31a24dec8471379 0x211c6204c69908e 0x31ee4238c7a9883 0x2a8a64bc847192d) (w 0x211c6574aa3908e 0x32be006876c908f 0x20344e482650985 0x1ce600b87388987)) (q (w 0x3400b80130ead 0x5c0098cae8eaf 0x52c2b48514995f 0x3400b87109a7f) (w 0x350e2e882069a83 0x1ce600680130e71 0x1c4a6a2c2d107f9 0x15fc33247138cda))) (q (q (w 0x352612384c29a8f 0x352e0ed81e50319 0x4bc3fb4d4d82ee 0xdc41b9865e9a9f) (w 0xddc2694d5185e6 0x253a6a9c81b1592 0x6540394d558902 0xc6a039c0910126)) (q (w 0x182421e4091868e 0x10f60098d40832b 0x4da6a0c4bf0fe5 0x7ec4158d57836a) (w 0x7b46358ada83f7 0x356625f87fe98d7 0x1a92679c2a519e5 0x1c326adc0b90186)))))) (q (q (q (q (q (w 0x19326aec3e30546 0x6641034d5f8b12 0x35861cf84f28333 0x27ee5b6856513f5) (w 0xc026b1c1970291 0x326c29b4d658672 0x359e11c85329937 0x201a01cc4fd0071)) (q (w 0x35ae46f8d69895a 0x201a3eac0bf0fa9 0xcf42394d6d897e 0x261e335898688e7) (w 0x199a655c6811955 0x2f044304d6f8036 0x1a9a430ca290c96 0x165c29946a78296))) (q (q (w 0x2f0623d878e9453 0x35c61d083ab0f1d 0xf8a6b9ca190f25 0xff22a8c3bf0aa2) (w 0x291c38645878b0e 0x1c04383899f0d8e 0xa4e1498d349aeb 0x63269ac68516d9)) (q (w 0x2ac437f4d778ae6 0x35e62d0852e9563 0x1eca6bdc4d709d9 0x298c1f147338e66) (w 0xefc1518a63859e 0x33fe67f87549afb 0x3b26bfc1910b69 0xb4c3544d8180ae)))) (q (q (q (w 0x2af26c1c4a9070a 0x5642944d8588be 0x156c68145858b0a 0x11ec24580169a07) (w 0xf7e4f083de9b0f 0x201a0dcc1b90c99 0x2c5407749e196f6 0x36262cc878e962b)) (q (w 0x362e10f82231109 0xc166a282d10609 0x21a2579c05915e5 0x362e6c58a8b9516) (w 0x146a5e0c48b1781 0x1e3a6c6c567056a 0x125a6c7c4c7099a 0xa8c1ef4d91887e))) (q (q (w 0x9642cd8a9887bf 0x3cc0924d93849e 0x6345518a289b2b 0x36662f186151b2f) (w 0x1c243c28d050431 0x15fc37187550ea2 0x17c45cc8ccd04c6 0x333602c80ec8f0b)) (q (w 0xc74190836905e5 0x366e2bf80de9a0b 0x146a6cec59f05dd 0x5da6cfc14f0576) (w 0x1d820cfc14b033e 0xe46cf4da185a2 0x1c3201cc14f0576 0x1bec49986c713ce))))) (q (q (q (q (w 0x367e497870d8de6 0x367a6d1c1a70af5 0x177428b4d9f818a 0x29d653a8ae09b4b) (w 0xb44182803d156d 0x28465088b78860b 0x2de2570c1570435 0x286c3fb4da7895a)) (q (w 0x11a422c89c89437 0x36ae0da870e9b53 0x201a6d6c9610436 0x31443fb4daf98a2) (w 0xf844cf87651b63 0x24442e683669b67 0x13921b3c0e5059e 0xea427b4911872e))) (q (q (w 0x36de1d285ca9b6b 0x24ba6dcc0c5158d 0x9944ec86ed048e 0x318c49f86c104d2) (w 0x2de444c84bd064a 0x3146dc846908b2 0x36ee6c588071216 0x9b44b084bf1909)) (q (w 0x30cc151870c990b 0x10ac5d74c33925e 0x3141df8c32975f 0x18dc4974c3383e6) (w 0x12f46a48dbd98c6 0x2de4234845904d2 0x21bc3fb8abd127e 0x13646c583bf018a)))) (q (q (q (w 0x1c0422887409a93 0x35266a488868e83 0x36e26d5c2471b55 0x362c43c8dbf88be) (w 0x28444704dc19a92 0x37046c580c51a92 0x1b7e36f8cf091c3 0x2382508c5f31935)) (q (w 0x1d82470cdbb044a 0x366a3b0c2d705a6 0x1c9c2d94c9b8592 0x1e6e3cd891a9a93) (w 0x266434484ab11bd 0x201a6ddc61f110a 0x12243c74da79b4e 0xb5c55b4dc188f2))) (q (q (w 0x12f42394dc382b6 0x9144974473896e 0x29861318a609b8b 0x226408284730aa1) (w 0x27646e286ea88e7 0x1b043d5826504d2 0x1fb45df846b127e 0x187c4038db908e6)) (q (w 0x5ea235c0c51132 0x11ac5bc417b832e 0x369c6c580c511c2 0x25cc235cd8b018a) (w 0x19ac432447391c2 0x344c470846b08e6 0x97c58d44739b16 0x16041b345519646)))))))) (q (q (q (q (q (q (q (w 0xefc4a986e286cf 0x303465c82c690cb 0x153c18b817302ea 0x344a470c3af15d2) (w 0x31443249538956 0x303612f86409647 0x138a4e6c9cd0411 0x3552553c5b3154e)) (q (w 0x162c3724d55892a 0x2aa411f81970c82 0x291c35887c3125e 0x1144229845d0eaa) (w 0x1e6c4c083fb04ce 0x7cc06283bf0956 0x1904358869e88a7 0x26041fd84510eaa))) (q (q (w 0x24fa22ec0c5077e 0x1284331858b84c6 0x1b9630885f108ba 0x1f0c58ccb1902d1) (w 0x21f452385e30c0a 0x12ac22983fb08ba 0x2ef411286e51112 0x12fc3fb4da7877e)) (q (w 0x10ac30185db08ba 0x178c0a188ee9b8b 0x1d343208aa9133e 0x1b8c228887b0e1a) (w 0x3141df8abf1afa 0x37144398c33047e 0x21bc2398da710f2 0x4da477cd8b044a)))) (q (q (q (w 0x2aa4133826b1a22 0x1c2435889610436 0xa8c55583050e92 0x7cc06283bf0a06) (w 0x4de43788731866 0x28f450880070585 0x86c0a18157185a 0x35d427f83059552)) (q (w 0x21f409b887b0e1a 0xfd41ec8dc511de 0x11cc6d38879018a 0x362c11281f310de) (w 0x25843a08c7e826f 0x197c33182630396 0x18442f8845d0942 0x89440a81371112))) (q (q (w 0xefc6c58473018a 0x11ce4e68abe826f 0x82a3a0c25d1955 0x271a477c20902f6) (w 0x247a4e6c23f08a2 0x2f8e3318a3d97c6 0x184433083771035 0x30ce64c8b449037)) (q (w 0x2aa41f185051081 0x291c2ec86b1133e 0x246c30287550e9a 0x3141df81f308ba) (w 0x326611088308a0b 0x32ae09b895392a6 0x176267fccff1235 0x291c01e826b0526))))) (q (q (q (q (w 0x293c3cd85030c0a 0x141422e891b19fe 0x35040f980c5077e 0x141628e86830527) (w 0x20e22ecc68312d1 0x210c41f85d910ca 0x832282c505018a 0xa3467945d9847e)) (q (w 0x32ac2828c9890cb 0x350422e4505826e 0x14142ed8683026e 0x12fc136879a8a0b) (w 0x4dc2828c988f37 0x32ae372884e8a0b 0x32642828683026e 0x1a7c4dd4505826e))) (q (q (w 0x27641df83e108a2 0x2fc07586c1133e 0x20fc30887410fb2 0x5a234fc84f1932) (w 0x141441949bb8afe 0x8944224137826e 0x4de09b850590fe 0x254a64cc59501bd)) (q (w 0x15b448f4953844a 0x8944a98caa99e7 0x88411288310d06 0x2aa428383e292a7) (w 0x1d543a686b1133e 0xf8e06283bf1236 0x141e4a986b30fed 0x22243728ac310a1)))) (q (q (q (w 0x187c4a98507130a 0x3b417d83fc8a0f 0x1d2439f86c91266 0x884149883085f7) (w 0xa4e2838973044a 0x14f441f842b1071 0x181428f8c228d67 0x1b8c239821b0e9a)) (q (w 0x7cc41c8d750e1a 0x20fc418842b018a 0x180c1df82930d66 0x25cc5de82250442) (w 0x3b2149c1370a0e 0x89434f46b38c6e 0x2aaa149c2930a0e 0x88c42880c505f6))) (q (q (w 0x21cc1df85031066 0x35d4386830485f7 0x31427f83f507b2 0x20cc111885103e6) (w 0x10ac17d887b10de 0x141c4b9860310f2 0x2afa182c293026e 0x21440628d9f139a)) (q (w 0x14fc41988830446 0xbec43d830510fa 0x21bc43c842b10e6 0x141c4b986030526) (w 0x8944214293826e 0x35041f142fb8be6 0x884112884f1062 0xc1614981370be2)))))) (q (q (q (q (q (w 0x148428f8c231925 0x35d44b0821b0c92 0x20c406281f308ba 0xefc1108225109e) (w 0x1a0c5de85f10bb6 0xa4c09b830505f6 0xc160d0815285f7 0x21446e2845310f1)) (q (w 0x14f443988330446 0x17c44448bbd026e 0x17f417d85f310fa 0x371443941378526) (w 0x114c386887908e6 0x88c42880c503e6 0x176c2fe81371066 0x21f42f88889177a))) (q (q (w 0x141414982fb0be6 0x30a467989b8826f 0x144c69e85168527 0x30a467985c485f7) (w 0x24121f1cae70b26 0x145a229c8eb0a82 0x14da0a8c2bb02a2 0x87c425445d80a2)) (q (w 0x141e2d08b7688e7 0x30b228fc5a10a65 0x1ba15dc2bb029e 0x14da037c10d00e2) (w 0x11ac42540719ace 0x21a2086c13711f2 0x247c283413788e6 0x24ba235caed04b6)))) (q (q (q (w 0x1b5c239caa91ac6 0x17f661188628a0f 0x2cea106c6370419 0xb8464c46499642) (w 0x634551851e8d3f 0xcd40c6451f8bee 0x18540b485970b2a 0x15ac2b685e30c26)) (q (w 0x1b8e2b6818c8daf 0x2f320f0c1e10a59 0x6742e545958b2a 0x2e1c63a85150626) (w 0x2e1c4768cc109fe 0x67428a431389fe 0x55c64d46e598ea 0x14546488cb68e1b))) (q (q (w 0x19fc56a85e30a26 0x181458c491b8aca 0x16ac56449538bc6 0x261630a8d768b57) (w 0x26e62b884950c79 0x27362bf8b8f10bd 0x1e8a555cb830fe5 0x26143224ac3868e)) (q (w 0x16aa4c2c25f0c82 0x8c413045ab9036 0x986561863c8463 0x1c17dc2c305f5) (w 0x2b2624689849587 0xd5258cc5831a35 0xad424a83a700f2 0x112c1eb43a78ae2))))) (q (q (q (q (w 0x107c66a40af815e 0x112e2678cc887af 0x343a1eec5fb07b9 0xcf41564b218832) (w 0x1d7e2a0875e855b 0x2eba5bbc6851971 0xf1466c4baf8d16 0x308e20e8d00979b)) (q (w 0x282390c28f0e41 0x1a401c40a1878e 0xf8e33d83e28073 0xaba536c46d14d9) (w 0xa3c67d42af851a 0x32662a18d029927 0x2c62147c28f0ec1 0x14fc07247618a8a))) (q (q (w 0x7ee00181fa81cb 0x364a1b3c53f06cd 0x1a144704b198cf6 0x2c6612e8b1891c3) (w 0x1b8a1acc3590e41 0x1b8e32086450c2a 0x16742e4425f84be 0xb8c18d47218736)) (q (w 0x32de02f80f09957 0x3265ccbfd109d 0x14aa660c3a30732 0x27f435f452b965e) (w 0xf2668b83c89993 0x161e2c385d5156d 0x175607780570635 0x335627f859f0a5d)))) (q (q (q (w 0x147a66cc67f11d9 0x42a0c0cd4b0302 0x4f40a0882f0b26 0x1ae03581328217) (w 0x4c00b800d0535 0x20be2f186408a3f 0x3aa679c4290c05 0x43441d4cfb92aa)) (q (w 0x34065dc820a99ff 0xf1c67d4d0383ee 0x249e49380ea99f7 0x20fc687c68118e5) (w 0x1e8a688c84b1076 0xf9c2164d178c26 0xf9e66c856518ee 0x31dc1f38c730625))) (q (q (w 0xc4e2f9867f0aca 0xf9e23e848f0879 0x346e06683cf13a5 0x138c69ec6c301d5) (w 0x2f6a6a5c4ad1a83 0x11ac4be4bdb8926 0x29dc01983f29ac7 0x1e844b14d678582)) (q (w 0x1a940f347a18c22 0x28e651c84e29aef 0x35f603a80d10239 0x362e23c84891179) (w 0x24326c9c4ff1425 0x123c3c74c839906 0x1b5c3204d9f88fa 0x319c0be81548daf))))))) (q (q (q (q (q (q (w 0x319e17780de82ab 0x29da6d3c5f31a1d 0x1baa6e2c4ff029e 0x1cc26e3c241048a) (w 0xfec3d483c50ebe 0x24cc25583611b93 0x7d60fa820886c3 0x26c26e5c3c719c9)) (q (w 0x1c366928c650e1a 0x21d26e6c0cd1135 0x4346e7c8851b4e 0xfec1358dca9ba3) (w 0x2ef44998c7d18ca 0x349464d89b09b97 0x86c0ab88790956 0x1afc49b893312d6))) (q (q (w 0x326e0f98dd101d6 0x30a42508a571105 0x1dbc4b082630cc6 0x3ac35f86c9126e) (w 0x21e444485f30c22 0x326c6e888851332 0x25ac3864a578c3e 0x2a7c386c4ab1266)) (q (w 0x21e447689991853 0x295c4428dcf12f6 0x193a52bc10d0c3e 0x201a64dc7090f8a) (w 0x1afc499896b1996 0x24f26e7c22501d6 0x367c40d8dd184c6 0x266448685f71ac6)))) (q (q (q (w 0x89441488c11b9e 0x2a2c086861f14ae 0x212a545c22714af 0x332c3f94dcf94ae) (w 0x295c35f896b1266 0x213c2428d629997 0x434665880f1076 0x332e0758a8b14ae)) (q (w 0x1b0e07586c314c9 0x11ac22882931092 0x20fc614884f1ac6 0x2a2c52b8683101e) (w 0x20e2149cccb1b9e 0x30a62f9883b19e6 0x30a2665c5f319e5 0x1a0c52b810d0526))) (q (q (w 0xffa149ca8b1b9e 0x124c6064a578082 0x30366a787dc9517 0x14cc1b9801305dd) (w 0xfc455182bd0a6e 0x176c2f286150c26 0x10946124d4f89fe 0x17945cf8d4e984b)) (q (w 0x2c9c1f84d4f890a 0xa526e7c5e50c26 0xaf419a8013002e 0xa641f84dd38582) (w 0x4c0068b27002e 0xa846d04dd5866a 0x24a2184c309060e 0x353a6d0c05905a2))))) (q (q (q (q (w 0x4bc3208b170ae6 0x124c12e86891a6e 0x372c0208d24962f 0x34de255893318ca) (w 0x256438487c51905 0x320e255864712c2 0x237c641826d100d 0x43446083f5162e)) (q (w 0x8a405987ed1096 0xc258bc293017a 0x16542188b59025e 0x184c1f883ed0f1e) (w 0x20bc32085db0bca 0x124c4ed8bdb138e 0x1a1c46087ed04ba 0x4341fa80bd162e))) (q (q (w 0xc611482930166 0x24cc6328a571b95 0xc601888688453 0x1aba417c4ab1495) (w 0x33741b482c5000e 0x28a42b585650a5a 0xcd414b46af83b6 0xae415983cf079a)) (q (w 0xc841f682e105d2 0xa62514c429063e 0xf3c29b8ac1027a 0xfcc016830f0bd2) (w 0x17cc2148a2907da 0x28a61128878805b 0x369c0188a4b907e 0x34dc68e4a578062)))) (q (q (q (w 0x220c2558b178a3a 0x2d5a641c2250182 0xacc298894f0b46 0xfcc18585e9079a) (w 0x25ec249802d13a6 0x34762f987dd10e6 0x2cc08682251906 0x2c5a641c0bd0c8e)) (q (w 0x320c42484ab0182 0x34743418c28962f 0x43452b8c83162e 0x2f401886470166) (w 0x5843574a578526 0x10a42f98c690aa2 0x124c12f859719b2 0xda46e745518cfe))) (q (q (w 0x77c3208b1b0b92 0x89c18989db04ba 0x124c12f85970aa2 0x19fc2f987e7103a) (w 0xc4e66c8429084e 0x89440a85510fb9 0x97436b8bda8b2f 0x1f64357c67f0926)) (q (w 0x295c1898597044e 0x2f401880b307ea 0x89441d43138526 0xc4c54180308b2f) (w 0x15043e34313821a 0x2184012801d10be 0xb442e783c70196 0x24cc42986a907f6)))))) (q (q (q (q (q (w 0x1d9c50f876312d6 0x96255839109c6 0xacc0b4836d195d 0xfcc01685e9079a) (w 0x21744bc885713a6 0xb642c84931b4e 0x218c1b089cd1361 0x25ac49984ab10a6)) (q (w 0x1f6c012802c8197 0x43442c8da710ba 0x1ddc06540258166 0xe4427187650ec6) (w 0x1a0c428402d8956 0x2ec016885719e6 0x369c42e85f3004a 0x20c2012c10d10b2))) (q (q (w 0x219c05988110aa2 0x21640188293004a 0x2be2016c10d0626 0x137c66f88370702) (w 0x1c346d0876309c6 0x25e401687db0176 0x187c012886719b2 0x2174255885310c6)) (q (w 0xc408688591b4e 0x1e92012c3130526 0xb62428425184a 0x2432018c0fd002d) (w 0x2f43f640cb804a 0xc4c5c688848627 0x43446082930196 0xd862288c508197)))) (q (q (q (w 0x15463578551044d 0x1b5e4448225109d 0x3ba40ec0cb004a 0x8943ee4837967a) (w 0xcac26948618fb2 0x4450844d3864e 0x16841138a8b1546 0x2e3466584ff171e)) (q (w 0x124c32082530f42 0x15423d0c6110cd6 0x134c3d087a30216 0x1904129827510f2) (w 0x19ac4308493171a 0xfd46d3881d0c22 0xa4c05e80250166 0x21d2085c0cb0be6))) (q (q (w 0x9d6308810d0e82 0x21d46a984811ac5 0x20641fa896104c6 0xbe41ac44d3821a) (w 0x3bc49684e3007e 0x1c1c3638a470ed6 0x9d445b84ad09a6 0x23143f1866b0ff6)) (q (w 0x9428e810d0216 0xa4c05b80c1017a 0x21a4065c0cb0be6 0x20446b188508217) (w 0xbdc2ab834084eb 0x3e42a083090e62 0x1a74092885f020e 0x2d405d826319aa))))) (q (q (q (q (w 0x123c3ed8d53195e 0x9d4228849308fa 0x1d943b386d5143e 0x138c16882cb0ede) (w 0x218c1fa83910d52 0x332c42b85f710a6 0x1fd4256886d0cd6 0x42c6d3885d004a)) (q (w 0x32c149810d10b2 0x219c1f18850816b 0x32c408886d016a 0x176c5964025804a) (w 0x2ee1e283fa816b 0x272207cc3c707f5 0xdb4009410788ca 0x1bb43c5410b8686))) (q (q (w 0xa4e1628c5c84eb 0x159415b8c5717bd 0x31e0638ca885ef 0x11f417cc3cd07d5) (w 0x1614122870e8683 0x24dc3c0820912c2 0x3ac36086bf13b2 0x13ec29d80bd03e6)) (q (w 0x3ac31b8bb686b3 0xf8e0f98a0c878f 0x134e4b08d090e0d 0x15461368a7112c1) (w 0x155e3e9805f115d 0x1c3e12d891f108d 0x2cd23a0c3cd0bdd 0x17c4387891f0ada)))) (q (q (q (w 0x1e860048b588f17 0x1f6e10781c507e2 0x269a3fac3e30fb1 0x24cc496481182fa) (w 0x35c1f8481d8d7e 0x5c00680130532 0x211e2b88dd3066a 0x17bc1f880a70389)) (q (w 0x2eec5ac83ea90a7 0xb3c2a848578c7a 0x216642787f31072 0x1fd242ec80f1675) (w 0x134a3fac23f04ba 0x1fcc3ec885f84da 0x1c8442c4863909e 0x203c421843d04be))) (q (q (w 0x190430a861310ba 0x218c24986af13b6 0x97e1fa880b0fea 0x2f72106c20d01e1) (w 0x319454f46af8926 0x177c2ff885690b3 0x1bd418345ff8bb6 0x27ec3098dd2860f)) (q (w 0x174c29546f596da 0x14da295cab70436 0x20741ac485795c2 0x14aa1acc0bd01d6) (w 0x35a295c5870bae 0xea46ea800d002e 0x32cc27b8cb10b22 0x161e242825d050a)))))))))) (q (q (q (q (q (q (w 0x2f4240ec5e507d5 0x2bb4371485d898e 0x9ce1398bd48dc7 0x348a2a8c4bf0aa1) (w 0x2eec14948638e12 0x16941394293890a 0x16961cc84ec84e7 0x28c06b4867884a)) (q (w 0x10941d184ec90db 0x31dc2f1821092f3 0x8462b28b6d138e 0x15ac4d3c5e50525) (w 0x12142c38ba10c82 0x271e14284f68b0f 0x32424e6c64104c2 0xa4c1f58c39138e))) (q (q (w 0x12142c389cd0bca 0x98461c89a68b0f 0x176c68749c7890a 0x109c60a8bee939b) (w 0x211c61b8c5c941b 0xa62423c4851ba6 0x26e40098a57866a 0x317468d882d0bca)) (q (w 0x211e2428dd3108e 0x273624289cd0c81 0x212441c853f1085 0x7862cd81e094e3) (w 0x139254fc263191d 0x1e7c490446588ca 0xd9a3cfc26d12b2 0x1902072c0e50b9e)))) (q (q (q (w 0xe2c2324367903a 0x25ac4998a3888cb 0x240657e8900903b 0x192e32581bb0ac5) (w 0x138c26f845703cd 0x25662c08cd69243 0x215a51cc2cb1b91 0x2dc35248578592)) (q (w 0x1c7c3704ae18182 0xc6e15b831a8e3f 0xfde2e983f70a4d 0x2be61a383430a25) (w 0x14841ff43b7876e 0xa62290c93318ca 0x5045094afd801a 0x12418b4b178276))) (q (q (w 0x12fc3cf4b1b8642 0x2cb605b8cfa8f3f 0x2cd61cd83a50019 0x39259ec2d707fd) (w 0x322c5cf4bdd9ab2 0x30a60b9832097df 0x209a51cca3907fd 0x5da413c5e90bbe)) (q (w 0x1a1c4424c378426 0x3944414c578cfe 0x24146dd80e498d3 0x187c4cc88af11e6) (w 0x31a44394c8398ae 0x1a0c634c4ab10fa 0x187c4cc8c8312e6 0x3944274c8398ae))))) (q (q (q (q (w 0x20fc421889f1092 0x12845cd4c8b87ea 0x2f442489270f16 0x18445c687d906b2) (w 0x203c422884b0c8e 0x97c64543599066 0x20e441982cf06b2 0x20fc42588431082)) (q (w 0x212a12fc8311906 0x17fc68843598d02 0x43424284d91096 0x212a12fc25f06b2) (w 0x86212fc25f140a 0x98c2eb83f7165e 0x1a5c5cc87850afe 0xd661c886a90942))) (q (q (w 0x97c4258a9d0049 0x183c133864e804b 0x132c20f840c84bf 0x17fe2108bfc87ef) (w 0x1e161e584190819 0xf823c5c69117f1 0x9245164831942a 0x8046744a2d88ce)) (q (w 0x2a760be8327074a 0x320e37681e709c1 0x2e1a270c4b109c1 0x56453a4c8b856e) (w 0x1540b34a7584d6 0x18b2647c5330a62 0x32423682091326 0x291c6ae4caf8492)))) (q (q (q (w 0x335e1df86c713ce 0x2bbe0648bc315dd 0x3fa5e1c66f1699 0x342605482330222) (w 0x16441dd4d0f8c82 0x982688c32b0662 0x184c68883af173e 0x98646083cd08f2)) (q (w 0x14f457b877d196d 0x232c46480bf0546 0x33843f288a50f9e 0xcc41dd8cd91a6a) (w 0x11e431e85530656 0x17d443b477d8c26 0x344445a47cf92d2 0x1f3c1dd877d19c2))) (q (q (w 0x3fa3bec32b0662 0x3c17841898312 0x8cc68480ff081e 0x44432048c98c82) (w 0x11e430984f1185e 0x17ec6878c549197 0x13c430983311192 0x23264658c2f08f2)) (q (w 0x13c40888c15089d 0xed4142877c9197 0xed630984790c82 0xed41dd813110ed) (w 0x232446886411196 0x13c4309832b0662 0xed6086847909da 0x1f3c3bec2850c81)))))) (q (q (q (q (w 0x10044ce892e8f9f 0x44409989b310d2 0x2f0c4868641047e 0x201c4688c2f07ae) (w 0xed41d783b10f9e 0x13b427886130662 0x25421dac10d08f2 0xf343c1844f0466)) (q (w 0x27423c1c4790c26 0x1b44369874f0f86 0x9b425f82cf024a 0x113c46288bb01e6) (w 0x180c2ef85f10be6 0x1fec45a88a31182 0x184c46486410f06 0x4961da847909e2))) (q (q (w 0x113c08882850265 0x13b409283b109e2 0x44630984790c82 0x4442ef896904c1) (w 0x11e427681250762 0x540c44111876a 0x62612d8644824b 0x1a242c3425b8ada)) (q (w 0xed616f840c84c3 0x2bda23cc4c90b49 0x43441e456d8eee 0x132420f83b48b0f) (w 0x107c2648b66876b 0x1b462c3883a8b4b 0x32ea3c1c5e90819 0x4c17847cf8bf2)))) (q (q (w 0x13245f348c986d2 0x254626281109197 0x104a1fbc5f907ed 0xcbc3c785f501c2) (w 0x1a2420f8951161a 0x1324669831e9367 0x26cc4e8cc7b0026 0x1a2420f8951161a)) (q (w 0xcd407084149367 0x274414c4b678022 0x25445b38b0d1366 0x32424d9c689083e) (w 0xe8c0228319050a 0xb9c20f8689159a 0x13a3 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(17,6247229765882061438279230744051718),(18,9335079439123485098071),(22,77380587588825184137191572),(24,75566055071188231870718099),(26,7342691439533838475398),(28,76171182104311845520310405),(38,13825794191),(39,1035941177416278159),(41,9076798002144061571207),(48,21763099804354644795244548),(53,7416455901679233237129),(55,386578382959305066761281567924922548912145),(56,76775866424604137023193254),(57,5517478972235631742642921981149188),(63,4422080338314117699579800034803847),(66,47522051017484428944849675546907615249),(67,34088887427092),(72,8744680039376146169992),(75,1153061708313116883),(80,129660504112334830194294803),(82,77379554490085665703985309),(86,12081062043),(87,117661972979867),(90,138004683088070),(93,188022797328471),(99,11363649242107862032389),(101,1139537711398051893),(106,7969952822025367494789),(109,116560313417877),(111,130857387475110),(113,1753239),(114,4685981958111276752969),(122,9445818463005819134151),(123,2150128559605231334346751075393563),(124,188022797295635),(126,9224371956933029240979),(131,17614238568165740544017971682778382365),(133,1076480171736342663),(134,16979255381),(136,9445872500154973249752),(139,66498963579883003948712076),(146,10940022939),(147,47525620721578902731620967330032533518),(154,864795044384989340),(155,16644579380),(156,218259904036963),(159,80273342496875),(164,1315106069726666756),(168,1031448572972146821),(169,810742502202318980),(170,345766766479607484551960406334024570699908),(174,2150158273189152981948456065581074),(178,9187519004481194483847),(179,95668787273862),(180,1121527164602957921),(183,1062975421308870825),(189,37480611392548597034950684),(192,348491517758056674542501813002600841552034),(195,15790975927630359339028),(196,9445872506202152771757),(197,4169401061505099178054),(198,102266259734690),(202,126035128804232467466305562),(204,11363685274753373192237),(205,111225344837124888237309997),(207,8449626694393858932872),(209,66497856833789775383339156),(211,8744747577974843482260),(215,13577312602188096593959),(216,20804149295),(220,14093884496541143916583),(223,92367500353631),(226,102266662445202),(238,1116998822943662096),(240,77078356174462719247114385),(243,123314603042287727034376258),(250,1387141674538803220),(253,170444033146899),(254,436899746758688776),(256,1144045712428351662),(262,270245117116448776),(263,12483715221),(264,77380587629366377950445736),(267,170428463489062),(276,15237582618118167650308),(280,7084410015749225414812),(283,4868332964281059952614886513688712),(284,1144046262788087982),(294,115460939060763134205345854),(295,869298643609600157),(301,9445872508950931841197),(303,210015244501051),(304,626466576952128180762137075892),(311,14462814841979846115358),(313,9445881507353221144751),(314,277332120402588641210264829996),(315,17047224511),(316,1035950524204638342),(324,8302025743298712903873),(327,262474421489161483201370275844),(328,188022797295683),(329,626466576952128180762808254664),(330,887298196832829572),(331,896305396087570564),(332,950348591616016516),(333,124804368744580),(342,3431418694817707868166),(343,262473514794756239832910438404),(344,11953940565911115702276),(349,1040457421494231173),(353,954875284611965060),(354,1026932878649892996),(355,1026937276964839556),(364,12027664488512367419431),(365,12027736546106405347334),(366,12027736550504854511622),(375,963883583378350214),(376,1035941177416278150),(377,1035945575865442438),(379,76473450452711899523522708),(380,990912329042010308),(381,5132016674573996467982646822371460),(386,851279296895164548),(387,468418346611163144),(388,29961965646353279914391515904291907012083186728964),(390,1148555905367113890),(393,136349911261205),(397,8449568166842304348296),(402,15053020595190753755202),(404,923326993851793540),(406,9408924972109419520162),(407,932334193106534532),(409,986377388634980484),(410,119860593524899),(416,1139531116745236676),(423,108313439240333),(428,42374274431802212877336290300319572038),(429,14094897809210108289103),(431,13577312604388730724423),(432,1585388571379556383),(434,7933005284632488460420),(435,77380587498748243787415740),(452,111225344855152481960271920),(467,9335083938325132976273),(474,9076811512392852299977),(475,72543998803600184572494024),(483,4026966036),(484,311994441502579288907440308268),(491,1040455223679312073),(494,1071983720276877513),(495,267426484283635825972804730953),(497,4026966045),(499,1139532216055480488),(507,9408852905719624179910),(508,3579091739247999860806),(512,170432825565215),(519,999917878962077846),(522,1013428127551529110),(542,119860593524904),(546,77380550699847784177729740),(549,1148538315932745878),(553,1117024664284897353),(558,9076838540037124710535),(562,1585329197751574557),(565,9408979015304142626978),(569,11364509455477562056708),(570,20605184100368234344513846969725632540),(572,77379554481080116186833097),(588,1135030266232471708),(590,42540407589477549259031706479166587036),(591,12986944728738600427537),(609,17614218290707897049534109230584676396),(617,4161183773),(624,12986944727638283509791),(638,138554573168781),(640,15436906723),(642,2039915),(643,14316060564865128243204),(655,124809201172684),(656,1860044377377456215),(661,468430991934406694),(662,9335174030111373131952),(663,1148554810150936802),(666,1148557009912176828),(668,136352931848208),(677,1135037413527748780),(678,2271899778577775274351287710793772),(679,972891882211819653),(680,572004986129915935),(683,136352864796681),(689,13503521126143398363182),(694,15385071003415039746116),(700,1080994217999302828),(701,1135039063399170220),(702,1144045712428294318),(706,13208377720715449483311),(707,139102583586901),(709,12818489397),(710,572024229797994543),(711,77379554463061318557016224),(712,77380587593325485431103688),(714,9076883578784056991945),(715,136903426318420),(722,9445746393866841956512),(723,1144046262788341966),(724,1144046262788341934),(725,633902378470275652120437309614),(726,1144046262788145326),(727,140754200223957),(731,111225344837124888371527727),(746,1261122258363531460),(748,1387212592636002324),(766,15385395272484083482706),(767,140204444491991),(774,123315119627687931564097602),(781,9076816018191502762162),(782,562996686222671901),(792,1387155418031472676),(793,6653175107998081659942345816719368),(795,2531609),(796,69824693051423),(804,633901773564567400001813487778),(805,7748786679091591283086777245089855),(811,9482775003198496850098),(818,1153061708313116862),(819,1823994134176776196),(843,1148557009912447198),(844,1134976933407924277),(845,1769950938648330244),(846,1787965337157812228),(847,1085494517682479270),(848,1751958533056086060),(849,1769972931565568044),(850,1842008532686258180),(851,1139536614974136489),(852,436900846740570182),(853,1031448573240516772),(854,3481929),(855,9445872513898264404125),(856,3547445),(857,20736802824),(858,1008926177124515936),(859,3350797),(860,3481873),(861,14352044320389790793794),(862,9445881516150924902576),(865,508960090381426708),(867,3514649),(868,3547417),(871,3514653),(872,139102583947432),(873,3514655),(874,3547423),(875,17047691390),(876,3252517),(879,89162190343223924555874370),(881,77380587593326033643094178),(882,8707894651362471190696),(883,1783483730447679532),(884,14942340130748496445506),(885,1819512527466643500),(886,1842030525603495980),(890,77380587593330983257678030),(891,136902151143476),(894,50780640370982452858363954),(895,14020088513050473963612),(897,3137847),(900,3547447),(901,1148550411634647238),(902,1860113648220643415),(903,77078356160951919358484642),(904,92368775725188),(905,9408979020804116955332),(907,1130533264211607716),(908,9076798001594171465878),(910,3252551),(911,2679079),(912,9445818447062430515375),(915,3023177),(916,3837283095438648573960),(917,3514697),(918,1026940575633997924),(919,1878068121400131634),(920,14610298737421724516418),(921,1715938534814793778),(922,954843394345042004),(923,105562915258500),(924,1135026966690889852),(925,1143994578694602878),(926,981902380337037398),(928,9224480046622621474994),(929,309521886043794948981476966473),(930,37783433354950489835978772),(931,99136086640987943144570948),(933,153935184723973),(935,3449175),(937,153936527269893),(939,1035947774888738918),(941,1139543212245418148),(943,13134590742770001485897),(944,279808000370424893023302664236),(949,3514721),(950,810728206269186100),(952,657604719426961424),(953,8892362091552025682056),(954,3137893),(955,3416421),(956,3449189),(957,3481957),(958,9445872513898734166177),(960,3383655),(961,9076820523440800456902),(962,9076811516241478590662),(965,72846082666534654589804701),(967,136354073264332),(971,1108012517093335079),(972,3481969),(973,572004987136524319),(975,8523538463),(976,1067478469435760787),(977,77380587633869427754893516),(978,633901773527669425848832401556),(979,9445881516151260635312),(980,119998505593084561551015940),(981,122407650373614628820762655),(983,15385147558008749203476),(984,77380144799411771899838671),(989,3137877),(990,42540427933789595742189732397735125202),(995,99136086640987943144554504),(998,50583239688212),(999,9408979019154581078231),(1002,85767611465749),(1003,414377899525832712),(1005,4807495643222139361526742827565235),(1007,436895897662758920),(1016,80273342496798),(1018,1139516821281767477),(1020,9076811516241478590614),(1029,139652338819167),(1030,314468809833471633322033012780),(1032,12886466733),(1033,9445881516149314232496),(1035,15385039467770274086965),(1037,9445881522749001294014),(1038,124834577955048839111696463),(1039,9261373529272213880982),(1041,1585320401255964703),(1042,9445881521099733065823),(1043,1040447525889581191),(1045,20804255763),(1046,8449599696438547423365),(1047,1855552871975321687),(1048,102770058275970783923052564),(1051,53332622835720),(1059,5192923325414011220623765154676916),(1065,5071211535724672348083226269925556),(1066,9445881522747390746814),(1067,11438089338217015337010),(1068,51682885287956),(1069,14020088513050473570349),(1070,77380661420846272550281435),(1071,69822545387549),(1072,16711385116),(1073,29059702837),(1074,262470492295739760873408970758),(1075,77379554490089514330611913),(1077,1121515617717125216),(1078,810733704968315012),(1080,9408956492909435797708),(1088,1860043276791988297),(1094,77380661434360918649176254),(1095,1540401502702059582),(1096,50583239639060),(1097,1720444884026662943),(1098,1117003218305491076),(1099,9408812373322977894601),(1101,136349240836228),(1102,77380661434360918514974908),(1103,1144031964371361887),(1104,9335025395928628043977),(1112,12885942335),(1118,981901280825409620),(1124,8486484173537817460935),(1125,77379554463065167384281233),(1126,77078171670978891817230471),(1127,8855401035659521876039),(1130,1116978477884252253),(1133,77378373754336014173970577),(1136,5132046385135418986504954857439401),(1139,77380144799411771899814089),(1142,140754200355032),(1143,6247289199093131545702422945169428),(1149,9445881521099398504638),(1151,62870636653085369849487502),(1152,210023767433310),(1153,13134568226422339821604),(1155,92367500255285),(1159,98967321829461),(1160,1585329197751697425),(1161,154487894032476),(1162,563003286044188725),(1163,1720444885033271358),(1164,1720444885033271327),(1165,76473745654667421163258044),(1166,114860497212369227316109380),(1167,1148524020670759074),(1168,1010265461698437987236542169117),(1169,77077323026176458423279776),(1170,279807698323500494243930701892),(1171,51682885550100),(1172,51682885550088),(1173,436896997308620808),(1174,1540284404713701407),(1175,169330495422517),(1176,9408812373322977894598),(1177,3383639),(1178,2810185),(1179,3383607),(1180,2547993),(1181,18858098738),(1182,4161183764),(1183,5704761397),(1184,1400689311489990687),(1185,3416445),(1186,3121505),(1187,4612235516962065334364),(1188,4612235513113774637133),(1189,7261716721353962852079567725461605),(1190,14093884498193834369086),(1191,119860593524928),(1192,9445872500154771898583),(1193,115461677160245397711233118),(1194,154487692648530),(1195,423386199232159761),(1196,14093884491596093415511),(1197,1724948482580209726),(1198,9408979023552426025150),(1199,53199119357155448965939336),(1200,20804255797),(1201,1153061709319864540),(1202,12544348973408069525524),(1203,9408839395470833500310),(1204,1153058410315129033),(1205,3383679),(1206,1031448573240713380),(1207,1387141674136125469),(1208,1148557009912430812),(1209,141304224751712),(1210,141303955292256),(1211,1153060609405583580),(1212,77379554490089514330595529),(1213,119309897203784),(1214,1148557007965921468),(1215,77380144799408473029337248),(1216,423388948346871828),(1217,141304358969468),(1218,77380587539282836839481501),(1219,1148557009912299708),(1220,1148557007965921461),(1221,7969930299079092641925),(1222,4686022494356415168604),(1223,38387896287281850679427103),(1224,140204713124056),(1225,3121461),(1226,1873550777609060432),(1227,226505905651792),(1228,17248010364),(1229,8523368657784785150148),(1230,2548021),(1231,3416405),(1232,1589821251701473300),(1233,1878030185027371028),(1234,187473242849360),(1235,626473528386311963368935227592),(1236,1153054011731583152),(1237,9076838540038265970854),(1238,8523368657784919367830),(1239,1720444885033402462),(1240,14094852773213029253207),(1241,626465669888774538522996654212),(1242,8523404687681584226503),(1243,8302007727800893153481),(1244,9445872513899338244253),(1245,1121523315975774305),(1246,869296994543542434),(1247,8117540287063462060180),(1248,169328347742228),(1249,1121502421362663509),(1250,14130714927699797540944),(1251,5192923328738667936553635034046664),(1252,262470492037476332793191841836),(1253,1148550411634647206),(1254,9445872513349314060476),(1255,1013430876867567764),(1256,626465669888779042122624065671),(1257,9335025395928627650708),(1258,3121509),(1259,972890232944377992),(1260,3416373),(1261,1139543210634780829),(1262,32988906012692),(1263,2793781),(1264,1116946040076558418),(1265,7969952819276588228755),(1266,3579082728199984545812),(1267,3514709),(1268,9335052421375286984858),(1269,77380587521269540660576461),(1270,20871020552),(1271,1585329197751640141),(1272,1148557008301629628),(1273,136347965464671),(1274,9445818464105330745541),(1275,1540323438047715398),(1276,1585335794821406800),(1277,9445872508951536042180),(1278,27716370470),(1279,270245118056120340),(1280,4612235510911798231069),(1281,1391681012522254396),(1282,2039989),(1283,14020097521897922011165),(1284,16711860310),(1285,9076816019291618558130),(1286,9445872513349314060436),(1287,7969952819276588228756),(1288,75264155684703896891342982),(1289,1031448573777617060),(1290,1387154318989631508),(1291,12618144960200697258015),(1292,15237506058024617959494),(1293,864760955832819797),(1294,314473646385412919117069566022),(1295,3449161),(1296,14020097521898996146236),(1297,31435650401713008532832264),(1298,9445881522749001547998),(1299,99136086640974748803276808),(1300,136904231428192),(1301,9298240002969432588484),(1302,4612235510914549719069),(1303,4612235510914415722556),(1304,76171182104325592368906373),(1305,169328817643556),(1306,990910129817329812),(1307,114861087508177387602190381),(1308,59157582676319694354885823030704488452),(1309,1711436585126035539),(1310,9408979014204631015586),(1311,170432825442335),(1312,4686022487209388245054),(1313,15200680126069894455316),(1314,13134568226422340083780),(1315,3514711),(1316,2810167),(1317,16711942240),(1318,188572754493532),(1319,423386199231971366),(1320,1157564209166975060),(1321,9335160511064878760114),(1322,12544222866021097578525),(1323,65894242622850078675615876),(1324,4612172460519632535612),(1325,1026930679088848965),(1326,136903560536150),(1327,16913473660),(1328,9445602257235134111805),(1329,31133049971396579913400340),(1330,1585329197751697481),(1331,1711436584052031547),(1332,423386198426689574),(1333,1026926276546273389),(1334,4612068857384486019092),(1335,1040453574143418569),(1336,1080990367829262441),(1337,9408970004258610659534),(1338,38387896273771601955954735),(1339,1031448573777313925),(1340,136903426121812),(1341,1121523316177813670),(1342,119310502068308),(1343,74357239914028594649227462),(1344,8117414155484147056661),(1345,16711843924),(1346,9076811514592278274246),(1347,1585329197751713809),(1348,563000536660934709),(1349,77380587633854580723564701),(1350,16711491636),(1351,567044848352607465658708041748),(1352,1157565308677881968),(1353,4612100396326377136148),(1354,1085498366040080493),(1355,2293897),(1356,77380550699847784177467564),(1357,9076770979995400183955),(1358,76775681912113108325081253),(1359,1153061699789250623),(1360,2547732),(1361,1040433780048076967),(1362,136902621012040),(1363,34156213174255431157792848),(1364,169330495365156),(1365,1585359434321420368),(1366,136904500060260),(1367,16711581748),(1368,7708197100478707265419444872773700),(1369,2810165),(1370,47834460635156),(1371,391858252256002086),(1372,9408979023553701462238),(1373,13209409045030117236743),(1374,50583239802900),(1375,3800443658184346378260),(1376,1108012517093875847),(1377,5132016674573996467982646822371463),(1378,47834460635189),(1379,50583374045204),(1380,77380587539285585618550941),(1381,77379554481080115515695264),(1382,77380587521266241387438240),(1383,77379554476576516559077533),(1384,14020088513050473963580),(1385,881445952805698026144964837385),(1386,9445872513900143747260),(1387,9408879935013365555335),(1388,12101573076290862874641),(1389,9445818464106471563440),(1390,8302021240249378193558),(1391,9408852906269715513494),(1392,1842008535035191302),(1393,8523368653936024158343),(1394,72846082459336082153635976),(1395,9408924972108614082722),(1396,8892344072204908544136),(1397,6494006103054195196039),(1398,1139516821281816738),(1399,37782068178777850683736093),(1400,1108016365720871110),(1401,12654934852911363571719),(1402,11438134387408771989627),(1403,13134568226422474448964),(1404,125909249695949),(1405,77380587498735597255950484),(1406,65894242622850079749456006),(1407,990910129817288852),(1408,1040449725718405270),(1409,940942028867007175288410374204),(1410,3514388),(1411,1720444884026376251),(1412,9445881522748665594029),(1413,1148557009375428796),(1414,65894390187793823386845316),(1415,2891784),(1416,9076798001594171441302),(1417,77078097884006443927306402),(1418,468418346611146760),(1419,125908377215139),(1420,631422266228760317861628756125),(1421,972891882211803271),(1422,1117025213370474697),(1423,68916741670855888258367620),(1424,1139534415213011077),(1425,463918596079820853),(1426,4686035998008270356540),(1427,8412697195593711812805),(1428,564566552341255224669725327508),(1429,9408961006405741690977),(1430,51682885410835),(1431,2941239),(1432,1121517267924459668),(1433,1148554810352132309),(1434,1085487370991116421),(1435,111225787599528250737033264),(1436,77078245480477032680317118),(1437,1085473625552068770),(1438,1540287703718486023),(1439,968391031363379333),(1440,1711436585126035547),(1441,237501021913168),(1442,9076838540037124849798),(1443,68916741666351189388239046),(1444,7969952822025031950483),(1445,633902378359595187678180262094),(1446,633902378470248625024578281678),(1447,69823657410009289765077124),(1448,66498484090639526938181777),(1449,9445881522748665798861),(1450,140204444623064),(1451,1144046262788169902),(1452,1067478469435760772),(1453,51509735027119074660946957828498800644),(1454,1585320400517718047),(1455,1148538315999994054),(1456,1531279404817883141),(1457,4564077015301645584507787325751447),(1458,12987016787982040137801),(1460,9335178533710866424028),(1461,9335065929974743072916),(1462,9445872513900143747292),(1463,9445818459157528420528),(1464,436900847076204631),(1465,1715924790651093072),(1466,188024743510103),(1467,1139543211977056432),(1468,51682885672980),(1469,436899747228958751),(1470,13208377720165357969481),(1471,553996086789505111),(1472,4612122919274464075836),(1473,1585320400987488287),(1474,129757876101284),(1475,129757876101316),(1476,1121515618656649288),(1477,1540287703718486089),(1478,1148557007496159389),(1479,1121527164602982497),(1480,56826646987983072070380302455825514500),(1481,9187518998432739565764),(1482,314473646385435442613838397520),(1483,1031445275377049801),(1484,1148557009912316094),(1485,9408965514402811355326),(1486,8449599696438547857609),(1487,8449622216635707965641),(1488,9445872506202488479932),(1489,9445818463006959935664),(1490,188031454339157),(1491,12544240884268099248148),(1492,13134590746619634556964),(1493,68725987041367),(1494,4612194978516762697788),(1495,9187564039927510933664),(1496,77380144799411771564171424),(1497,1531276106215890964),(1498,9224480049372071608498),(1499,169328817643540),(1500,2531348),(1501,990910679573217413),(1502,67),(1503,18790916125),(1504,1117016417478754461),(1505,631425893449107672498691563726),(1506,9445881516150320775343),(1507,77380144799411771899830473),(1508,8117540287063193264261),(1509,77077913344508114605703313),(1510,188022595969055),(1511,1148544913740783817),(1512,9445881521099398504670),(1513,8302025743298712903840),(1514,9445881514501254799550),(1515,9445881516150522241214),(1516,8449559153044570308740),(1517,9445872506201683009693),(1518,67704531880377345194516553),(1519,8449581680390569533588),(1520,8523368657784315347080),(1521,5192928284428645743144262272819362),(1522,50583239688245),(1524,9076770979996205965462),(1525,1121518367436087446),(1526,1153058410315129047),(1527,8449622216635707891876),(1528,972894631594926228),(1529,9408879927867479834831),(1530,118211661193350),(1531,9187518998432538239112),(1532,77379554490089513994952861),(1533,8302007727800557535380),(1534,140204444491992),(1535,1950087779065298964),(1536,1080994217999245484),(1537,1121518367436087431),(1538,423372453188984858),(1539,140754200223945),(1540,9187519004480523280552),(1541,136905372737751),(1542,1013415480079400988),(1543,9076770979996205637767),(1544,71637304344289428509073540),(1545,1148555910400819431),(1547,18791079953),(1548,633902378359608698477062373582),(1549,9445818464105330450577),(1550,1139528917520589001),(1551,8892303534860459868296),(1552,1130525566757953671),(1553,75264118773201901591314632),(1554,8449622216635707891860),(1555,990910679572709523),(1556,7969930299079092674725),(1557,8449581680389965119635),(1558,127008962543780),(1560,9335178524913699397813),(1561,609138741169542762574323712134),(1562,1153061706366836926),(1563,6678514081137148731528),(1564,9445872495206566863053),(1565,140754200232151),(1566,9076798003793396162695),(1567,193529012559952),(1568,9187519006129790722216),(1569,62871706577752443885592712),(1570,1148554810687684801),(1571,1153054011597381808),(1572,169328817643549),(1573,8449581680390435315910),(1574,8892362086054467592393),(1575,67405584369311056089612424),(1576,1585320401323089951),(1577,4990042282019735149658621567631494),(1578,9076798003793396162710),(1579,17249050865),(1580,8892344072204908527752),(1581,1148557009375502556),(1582,9335065929974743187652),(1583,1144037465621381325),(1584,71637267500358471861739718),(1585,18791178293),(1586,227055460081702),(1587,71939609626716073085943942),(1588,72544035579977143990100055),(1589,348489191385925354324619846342153684394153),(1590,1148548762367180998),(1591,1148550411634393254),(1592,17614238560735380151456110419145769004),(1593,1153058410315129045),(1594,8707894651362471149736),(1595,76473745654667421699965096),(1596,4686036005155297280092),(1597,1013429776953188487),(1598,227055460081726),(1599,77380587633858430155210914),(1600,15385147558008279416877),(1601,479136350120297425260986009463997570859052),(1602,572004987136548895),(1603,188029843783767),(1604,1031442526463664276),(1605,1062976521022120137),(1606,9224493560170953719986),(1607,9076870067985174610088),(1608,1153060606586691772),(1609,262474119257666047147497807878),(1610,14093884498193632993367),(1611,631425591254550762235765325996),(1612,309519165997544756919495245870),(1613,1400689311288639550),(1614,8449599694789079015572),(1615,140204444418241),(1616,1148554808472969409),(1617,8744729581171271827592),(1618,1031448573509214404),(1619,1148554810352263394),(1620,11363649242107861958661),(1621,7674777890300112208007),(1622,1130524467044843668),(1623,37783433354946639397535773),(1624,9445746396616225054880),(1625,77380144799410671918325920),(1626,4612122914324513988628),(1627,153936526999569),(1628,1121520016770269310),(1630,116558701961237),(1631,995412079304810661),(1632,1013429776953188485),(1633,5192910949640395843681501287448736),(1634,108202919607636519910301769),(1635,8892344070555641061533),(1636,18858000422),(1637,1153058409308397769),(1638,153936526999559),(1639,77380144799411770892746909),(1640,1139534415213011140),(1641,999917878961578119),(1642,1148554809681158351),(1643,129661205255272507137081364),(1645,2576128491667288936085707345477676),(1646,1022438075987951764),(1647,193520556818509),(1648,1139547611097399511),(1649,7969952817077363474565),(1650,30830043577577798159613956),(1651,544759510679549845812714553484),(1652,1085498366040055973),(1653,2150173130585465956269840052797468),(1654,4503229787095005882048728666259588),(1655,1040455773166313607),(1656,119687567288493311217205314),(1657,1153058410315030729),(1658,66498890031625530464845957),(1659,71335072983978957992427717),(1660,20771337592410081520240228794185924652),(1661,51682885140499),(1662,519972560685230346670207241320874834755615),(1663,139102449369175),(1664,29140413874196),(1665,29139474219027),(1666,69521204585161854402232454),(1667,9408965514403885097150),(1669,9445881521099197178046),(1670,15385134050510213890067),(1673,51682885673013),(1674,1319612968828518444),(1675,77380587588826833874542796),(1676,8892344070555641102472),(1677,1139529467276009619),(1679,10367565622565296332870),(1680,12544240880419607224340),(1682,1540300898059345990),(1683,1711436585126060123),(1684,1010265462141191375150966882370),(1685,1711436585125765173),(1686,14093884498193834369118),(1687,1585320400853270605),(1688,32040297616812779986280454),(1689,9408911458013143376062),(1692,13208422760010325221414),(1693,7969898772232433369169),(1694,2891796),(1695,1085493419445690537),(1696,53332622835732),(1697,1387176309222187044),(1698,1540278906820042759),(1699,1153061707239112815),(1700,12138466567739165966416),(1701,436896997979709460),(1702,72844643581776435227148424),(1704,633902378359595182179548192902),(1706,1139532215585603741),(1707,1324114369768120326),(1709,1842018981268070406),(1711,14093884496544566591535),(1712,77380144799411771899764896),(1713,9408979015305954599074),(1714,99135754550044025355288644),(1715,8449626720235536687237),(1716,136345952182359),(1717,136354475008087),(1718,136347965448279),(1719,1824030971037630470),(1720,1117016417277452433),(1721,13614192579538177417286),(1722,93997893635188841955999764),(1723,2292174757820739162940198124306436),(1724,1148554809681133743),(1725,5192925800084979504328948749828302),(1726,66498779238544706290983045),(1727,111225344864161882049978405),(1728,18791604244),(1729,508963389251969103),(1730,563003285440184340),(1731,1013431426018943123),(1732,9408956502806651158732),(1733,9335065932723455115348),(1734,1085493418036633764),(1735,1148554259522642124),(1736,8265145769249046364316),(1737,1040457422299799716),(1738,1288114711887855647),(1739,609139345632452554493869236386),(1740,626473529050466815860102471842),(1741,127006881923183),(1742,77077839584549018143350918),(1743,1139547059999383758),(1744,51682885574663),(1745,623994324093756131316914692244),(1746,135805055565988),(1748,2535563671855448907461402672087084),(1749,311998672742772290377899892766),(1750,767560909431238123600568746014),(1751,1585403414786572375),(1752,1585372628460994647),(1753,58032018424231500217729044),(1754,77380144799410672119685280),(1755,9445818463005617758384),(1756,50583374045237),(1758,5704745013),(1759,563003285574426677),(1760,1139547060267884750),(1761,463918595878305799),(1762,1040457422299537541),(1763,14905446626656480772125),(1766,9150544413602230616196),(1768,12818227220),(1769,1031444175731146949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207e31e85db103d 0x207c60e857118c1 0xe8c20f86890912 0x21240fc9d105ce) (w 0x1b4c318892f032e 0x1004380870713b2 0x9b457d876d03e6 0x1fc43b880190276)) (q (w 0xca409f873b0e6a 0x4bc25080d9103e 0x2b341d184ed0262 0x26cc19b8489183a) (w 0x6620f8bbd0d12 0x382042c017001a 0x841f240d9800e 0x1dbc36480c301e2))) (q (q (w 0x146a010c765133e 0x9241f1413f856e 0x167c1758c6c832f 0x1cee1248c488e6b) (w 0x8e2ae85550045 0x1db6077801d01d5 0x1dc60ad82d70a55 0x272a3f8c5f315e1)) (q (w 0xfaa40fc70b00aa 0x273a4d9cdd30906 0x17b420649cb81a6 0xa6420649cf8bc2) (w 0x89438849d1852e 0x2bc625580e48e23 0x62a511c3931445 0x1d842d9418b859e)))) (q (q (q (w 0x286441283fe95f7 0x91c67c48259266 0x4f40a0853696cf 0x2f9e34588ec827b) (w 0x2e1260ac71d0dcd 0xcf46b24b858aca 0x1f3e26587ce985f 0x3126308866d15a9)) (q (w 0x1bfa65dc3c307c1 0xda41784cd988a2 0x2b2e2418aca99f3 0x4400a800b1135) (w 0x342616583fe8017 0x343e40a8225101d 0x2c1a4d0c9a109b5 0x9ac64c4b0784ce))) (q (q (w 0xa7c2ad891c9a23 0x14a416c8526923b 0x149e22a8b4085b3 0x27643bb89031951) (w 0x343c0054147828e 0x14a655983fc8017 0x8e2481c4cb0ff1 0x17cc53d853317fa)) (q (w 0x131423b84f09567 0x343e2fd89aa9683 0xcd24e5c4871395 0x103268ec48308ee) (w 0x2472691c5f50842 0x30c333491d88d2 0x71c2d640b98172 0x253a061c5370a62))))) (q (q (q (q (w 0x10641f547118e22 0xccc19787109a6b 0x1c4644d800b0652 0x350a69bc48707d5) (w 0x350e42d8247028a 0xfaa6a7c5f31689 0x6840d14d538852 0x2c0a0d0c1a70a32)) (q (w 0x250c690850f040a 0x68e151899f0eee 0x14a287c5811989 0x13140294d598992) (w 0x18640c08c6c9abb 0x2f442c985e30c2e 0x173c1fe41818cf2 0x1d0630b874098db))) (q (q (w 0x4426b2c79f1219 0x32945154da78cde 0xf7a6ddc317194b 0x1a6a1efc5cf0b9a) (w 0x14a4497469b816e 0xb845a34529877e 0x2bbe1248aee9b93 0x7ee0fd86df01f1)) (q (w 0x1b7e34e8cf107f5 0x2f626e5c46309c9 0xdbc04a4dcf856e 0x159c2894dd5813a) (w 0x373e6e78bde9baf 0x1aa26eccc6d0c4d 0x3ba6edc4a90702 0x1640ad8ddd9992)))) (q (q (q (w 0x81c2e88ad09bbf 0x1dfc3bd86b10f6a 0x3502103c5551752 0x5f42d645d18722) (w 0x2ea611288888eff 0x33926f0c84f121a 0x1db407c8de384d2 0x103a6f2cc7d18ca)) (q (w 0xdc46e94c4f989e 0xf2c5a78413087e 0xddc2064de78bf6 0x103a6f4c5fb0a62) (w 0x2d126f5c37306ee 0x11fc006445d88ba 0xbac53f4ded8922 0x120c6da4a7f8bf6))) (q (q (w 0x28c05481149b6b 0x40e22181028153 0x324a221c3cf1691 0x15743174b4986ba) (w 0x1094277424b8496 0x37be2628c5489df 0x37c61cf868b09d9 0xfb26f9c5bf0641)) (q (w 0x121c2774df588fe 0xf3c06783ec89df 0x37e62118ce09bef 0x37ee01980a7052d) (w 0x126a2b7c56f1b6d 0x2c926dbc3270662 0x2dfc4c64b258956 0x2c3416f800c96ff)))))) (q (q (q (q (q (w 0xc9c1b68dc8961b 0xffa6e4c5310186 0x1e5e4998c650f2e 0x2fea66cc94319b1) (w 0x7340464bfb857a 0xf7e1ef8742839b 0x37a3a1c7751299 0x1a0430147758b3e)) (q (w 0x37fe00380d69bfb 0x2f6a700c86d163d 0x124c1f58bbb16b2 0x380e341841d0796) (w 0x2c525f6c5f517d9 0x1a3c1134e05872a 0x170c0ef82009c0f 0x2bde29d8af69c13))) (q (q (w 0x117c5bd4e0b8aaa 0x1bdc4344e0d877e 0x383e127828a8def 0x172a708c42316a9) (w 0x256c48b4e099c12 0xe945b7495b8956 0x77c576864896df 0x104422385ee8c93)) (q (w 0x17ba208c0a3014e 0xfbc2208de70156 0x17ec1e5841107da 0x159c5c3441189fe) (w 0x13926f3cdd3088f 0x30f41784e139a7a 0xdec0e64c3d96be 0x17402c869c839b)))) (q (q (q (w 0x38560a78a1286f7 0x207e385881f05dd 0x86c10c86dd1aad 0x386633d8bd09c2f) (w 0x25a204bc0971261 0xda404b4e1b8be2 0xf2c2064e1d86da 0x28aa70fc5f5083a)) (q (w 0x2f7c15b8e218bd2 0x1a1c3244e238852 0x17e451e881a8c93 0x19c42fc8be2947b) (w 0x28f63388a3c97c7 0x14da712c4b309c5 0x17ec17284ff038e 0x2f0a2d3c5a70b5a))) (q (q (w 0xc9c62f4bc38996 0x2ae62fc8ab898bf 0x2ae246dc1f111b5 0x193a55cc59909a2) (w 0xe0426d464b8c96 0x13fc677464f895e 0x10ec04f815c99df 0x5762fc8b12813f)) (q (w 0x17e40ae870f1611 0xb8c18d4b098d0e 0x3341f84e2780ca 0x2722714c2b7079e) (w 0x28c14b4e2b894e 0x2fae70f8c0317d6 0x37fa601c6911b69 0xd42274dff801e))))) (q (q (q (q (w 0x185c5a5403587d6 0x38be1608afe9c5b 0x2d4a37bc6f710a1 0x72c51248518cda) (w 0x72e308866318fe 0x10745dd8beb1661 0xe045ae4b538796 0x38c633681ca98ff)) (q (w 0x28b2046c1c90119 0x285452a41c98c0e 0x267c3b786b10192 0x250c5814a158eca) (w 0x13fc3534a558eee 0x15545228d208d4f 0x29163bb899f0546 0x5cc29b830f1859))) (q (q (w 0xc3e2f984ff02da 0x207234dc0c10d35 0x2fd456f481d8956 0x2c0e2fc84cb081a) (w 0xbbe17783711671 0x186a505c3d51415 0xf44529461b87aa 0x167c3a0801294a7)) (q (w 0x18740648a6c8e83 0x29b66e985128193 0x1fb259cc3bf15dd 0x2304434890b0c3a) (w 0x230408688d08c3b 0xfac23f8dfe90d3 0x30b25fac3cd07de 0x13fc6e98a6d1822)))) (q (q (q (w 0xa5c14a831c9823 0xb6c38f8d569a43 0x38ce3cf87fa8e3f 0x4c44654e35918a) (w 0x38de05e80f09197 0x2e120c4c5770311 0x2e162b28b87197e 0x240a5e5c12d1795)) (q (w 0x115463849038bf2 0x31c666f84df09c6 0x32fe10c8d570435 0x355e23b84830f1d) (w 0x9ca6c5c4851b15 0x19cc47642738cfa 0x369e2638da69c73 0x25e209dc13b1bf5))) (q (q (w 0x1a0450649798906 0x273634089cc941b 0x11e24dbc425136d 0x17cc2984479883e) (w 0xf461e88d5c9bf7 0x312a69bc4271a6d 0x134470e4c4b8852 0x1b8e34386e29abb)) (q (w 0x37a26ccc5db1b31 0x14fc2874de985d6 0x25e26880968a1f 0x1c7a064c2490191) (w 0x151413a471f8082 0x2ace27f8ab284eb 0x1ea26edc2cb1bb5 0x2dc68147a98522))))))) (q (q (q (q (q (q (w 0x11d619c84749a07 0x3722702c05f1c09 0xa4451c4dc98be6 0x28e606689be8523) (w 0x2b5e56b82bb1a41 0x151e2a485470bf9 0x2172223c2b5088d 0x1fca2a4c6790c2e)) (q (w 0x27d422245fd8f3e 0x27d633e8bf890bb 0x192a5fcc00d0e21 0x18343c88325096a) (w 0x132c33781ca8c1b 0x12ac2c0898c8c97 0x38761bd80ee8f23 0x3aa1c3c3871a5d))) (q (q (w 0x34be07780591ab6 0x25ba37fc6070dfd 0x8b410c496f8492 0x13fc4d5422d845e) (w 0x132c029422f8bf6 0x33461349ab8bf2 0xd740da84c2984f 0xff44b0821b07f6)) (q (w 0x130e0f989371266 0x2d261fe8b4907f5 0x22bc6adc22510e5 0xe8c1784e3b9072) (w 0xc9c2768c21081a 0x145a610c5e50bb6 0x38f60a782c119ba 0x80271fc16d063d)))) (q (q (q (w 0x2e8c1bb854b02fa 0x34646258175088a 0x26dc1d7842711da 0x3aa720cc730bbe) (w 0x31440b8e438d82 0x39166ae84f4902f 0x2aba531c3bf14c5 0x121c5e44aaf8442)) (q (w 0xf3423b8b9e9c8f 0x392e29289b09c93 0x1afc364876f1039 0x393652f890a903b) (w 0x215e6ba88571569 0x144a35ec67b0d79 0x2192048c2b50122 0xf941f083c10786))) (q (q (w 0x2ad6171831e90cb 0x35d64be85351b21 0x128c19281e71b95 0x152a694cd290952) (w 0x223a6c8c1a906a6 0x146a447c9371266 0xc5c0b98dcb868e 0x2c7a4ebc2b513ae)) (q (w 0x284a727c3cb17d6 0x39462f48bd90056 0x17ba729ccd5103d 0xc92057c0af015a) (w 0xd445154d2f9a5e 0x15d45364e558a26 0xe1c63f8d2e9caf 0x1db414743879046))))) (q (q (q (q (w 0x136c19d86269047 0x3e4411433b88c6 0x38b2411c4ad125a 0xdd40274e2d8662) (w 0xdd619a8b0c809f 0x1aba6b0c4cd1ac1 0x87c37b4cad995a 0x31ae1d78c6a843f)) (q (w 0x35661e88d590025 0x198a5a0c4191681 0x27aa72cc5f70c2e 0x357c2a646858d0a) (w 0x245c32683631392 0x21c6268887086c7 0x349248bc2251091 0x133c71645258a4a))) (q (q (w 0x396e22f83e093d7 0x397606880cd0e21 0x32d2402c79f1009 0x36fc41e4cb5818a) (w 0x1b447264e5f844a 0x89441d82251cbe 0x32842fe884e9cbf 0x20f455782251cbe)) (q (w 0x91c5ad4e5f844a 0x1afc4ec8937125e 0x9941e182ab0d82 0x2af43e68c6304d2) (w 0x117c06281f31122 0x1a346038e5e8557 0x18dc71b4e5f922e 0x397c41c4e6192de)))) (q (q (q (w 0x16bc41e4e5f844a 0x12462c4e639076 0x163e1d7858f04f2 0x21ac1128cb9107d) (w 0x21ae72f8aa5044a 0x312c42e83770879 0x332c242858f062e 0x10ac1d784f7087e)) (q (w 0x3144c04c4b975e 0x1b4c6ca823c9973 0x25a438385db0bc2 0x100413f82831676) (w 0xddc3fd85c904da 0x128465c8819117a 0xebc27b843f08a2 0x312c5d7842b0d1a))) (q (q (w 0x1f8a13fc2250d1a 0x316402b8cb91cc2 0x120c245834b14be 0x12840f9827f159a) (w 0xebc27b8451175e 0x382213fc42b0d1a 0x13dc193835111da 0xa0e215868d075e)) (q (w 0x314200805713d9 0xdc445a87fd063e 0x9fc141873d1896 0x13dc21f82250c8e) (w 0x2ebc215868d075e 0x397c112883f1816 0x2a944358aaf122e 0xa0e4a0840084ff)))))) (q (q (q (q (q (w 0x2efa2c3cdf90b0d 0x20fc44f87d91226 0x19043578451090a 0x33cc65082850bb6) (w 0x37e434685871076 0x20f46df883a8b0f 0x9b4043473d907e 0x2bbc09787d89033)) (q (w 0x20ec41e83bf0e7a 0x1a344268c0703e6 0x9fe13f8aa50b0e 0x361436085d71345) (w 0x20f22c3c0c518c6 0x16bc650884f0bfa 0x894552827f0d1a 0x17f648b827f955e))) (q (q (w 0x185c26780fd06c9 0x4bc24384f090d7 0x10043818918913f 0x8b40da817a9227) (w 0x24120bdc21b0432 0x120c4df422d8bfa 0x24661718316922f 0x3432087c10f0479)) (q (w 0x13241be41f783ee 0x7a42b7437d85be 0x13d421f84f683d3 0x25062628bc68adf) (w 0x272248bc425122d 0x1e8467349bf9a56 0x1794226823b07e2 0x19dc2d6411b8236)))) (q (q (q (w 0xaf42bd423b8d1a 0x54c27f8c2d0a2a 0x1e860e28a52889b 0x1a9c6cc8b8516d9) (w 0x2cee5c2821093db 0xd0c11d85cb0b59 0xdc0be82c3064e 0xde28986e518ea)) (q (w 0x2e1a30dc61b002d 0x359c51882c106a2 0x15ec63a42c189fe 0x1b962118be08af7) (w 0x253a518c0c512c9 0xc3618686171cae 0x396215fc2bf0019 0x29341ff4b85898e))) (q (q (w 0x15542a083de949b 0x51c39287c687bf 0x150402e82a70182 0x2ebe6138710854f) (w 0xbac04b4bc79792 0xeac27b40978b3e 0x27164e28c9497c3 0x1f8e3f1810d0fc9)) (q (w 0x2dc1bd8ddb0e61 0x1a963528d288fcb 0x1fca603c4931661 0x40c08a4c4b9c1a) (w 0x164c2f18d0a8207 0x16f406f4115994e 0x32e60328163063e 0x21dc4b287bb1929))))) (q (q (q (q (w 0x2eea3ddc0c51112 0x33458f49659bda 0x1fda665c9650e6e 0x36fc7264ce79c1a) (w 0x16f45ab4d0b821a 0x353c0e38047063e 0x1e82023c4ff14f6 0xc9c56141c78012)) (q (w 0x13fc11c85ad168a 0xacc1a283168f43 0x343636381869587 0x23b205dc4a30175) (w 0x3845f44d298d1a 0x1ddc4a18ab09a9f 0x10741f54ab18aaa 0x7ec1844d958796))) (q (q (w 0xa8449b89330d5a 0x3bc58a86bf0d8a 0x7ee5de8ddb1756 0x19a2184c03f1691) (w 0x98c250857f1826 0x1e544b084db0b66 0x19a62f987010eca 0x32fa5a4cd091721)) (q (w 0x1f9437080eb1272 0x376c0f98bbd0dd2 0x2ac433446e180b2 0x7ec37084630542) (w 0x14742aa8541054e 0x3792153cbab0722 0x1dbc3b186c91266 0x164c60d4669977a)))) (q (q (q (w 0xdfc1c888830ce6 0x20464088a989273 0x3684334893909c5 0x14743e587f7095a) (w 0xc32334c8730dae 0x13fc66a86631af2 0xa9c4b0887b04c6 0x88c0e586f7110e)) (q (w 0x220c43f800b0be6 0x128422886011656 0x24dc3b784e309ca 0x305c1c986bf0d92) (w 0x1364439842d0cd2 0x3932153c6d707ea 0xbd44bd810d19ce 0x24443e542a7854e))) (q (q (w 0xc7c383839d0ed6 0x37c0ab816d0436 0x12444a782e10b3e 0x1fda186c45108fe) (w 0xfb4059839d9a96 0x19418f882706fe 0xc361868bc705d2 0x2f41248d0d177d)) (q (w 0xe72216c7dd08ce 0xc3444188730722 0x221c6df8875085a 0x264411186f703e6) (w 0x1b5c1538e391106 0x86c6d5820889cb 0x7cc38386fb12c2 0xef46a286de8cd3)))))))) (q (q (q (q (q (q (q (w 0x2ef4228846307da 0x291c3b58db10166 0x221c6df887510fe 0x1bdc06080b71322) (w 0xbbc3ba8cca8dbf 0x28442f185e909fe 0x55c0da8ce50076 0x1c1c4b0821b04c6)) (q (w 0x139405b80c10dbe 0x21d4216830d10e6 0x221c37b81f31b7e 0x38e44c882231106) (w 0x2ef42f9851d054e 0x894153c6d707ea 0xc3616883fe85df 0xc7406f810b063d))) (q (q (w 0xba403281630217 0x216c4df44e5978e 0x1dd66438a7a8dbf 0x2e62413c10d0ff9) (w 0x8d62678a53046a 0x244630a81ff1919 0x68a06cc00901b1 0x15545588a4507b6)) (q (w 0x275437f41a38a82 0x323c11c804687b7 0x11e47684ff0be6 0x2f5211cc5ad191d) (w 0x271c27b49398b3e 0x174c1ef49bf890a 0xf7e3d987790a12 0x3042284c79f0fed)))) (q (q (q (w 0x26ea3a0c7410656 0x168c3d049c789f2 0x11322d1c5f319aa 0x108c47647a182fa) (w 0x2a661e68df493ab 0x2b8a4b6c96d1859 0x31dc3bf4ae39582 0xa8c41d477f98ea)) (q (w 0x19ac0e54b2b9072 0x281650286f68397 0x253a5c8ccc10a9d 0x2bf25eac3a30732) (w 0x2bf61d1839918f6 0x30461748ac10639 0x20ba52bc00d14ad 0x144085482f8e1a))) (q (q (w 0xbb406f410b808a 0x2fe60098bf89827 0x11ee2458d8708f6 0x2f82245c01717f1) (w 0xf7c37f4be1825a 0xd7c18043df8aaa 0x1e563ca87250706 0x37aa5fcc45d081d)) (q (w 0x2fe2175c2eb08ba 0x13fc4b6445d8f06 0x21d408688768f07 0x21e4210887692db) (w 0x167c2688a2497f3 0xa8c2a083de9837 0xa6c0b18c1287bf 0x4c52b4c1382d2))))) (q (q (q (q (w 0x128c22b8b7094af 0x30b615187cc96e3 0x19325c4cb891079 0x1edc3e186271a22) (w 0x1b5a63bc607177a 0x8ac583818d0b42 0x32c5c4422b8afe 0x122a643ca050406)) (q (w 0x14d43208cc1887e 0x21da665c6110cd6 0x339e50282030196 0x894673842310e5) (w 0x240e24c87990e 0x71e0e382fa9a13 0x80c0658a5d19cd 0x33dc5c34ce7940a))) (q (q (w 0x2a8c53d4cf789fe 0x33dc17d84050ae6 0x321c17a832b13d2 0x17b427f8ce7083a) (w 0x80c0e28009015a 0x180431e40ad940a 0x179c056848b0ae2 0x101631c8874815b)) (q (w 0x1b5c11286018fee 0x15c44b8877f13d3 0x17cc0568a530916 0x2e3c20e8a050406) (w 0x3452056cce709fe 0x1ac423982450482 0x29943b78021142a 0x355443a88830fba)))) (q (q (q (w 0x2192010c45110fe 0x1254245477f933e 0x6b401044818902 0x321c11286a7031a) (w 0x2814056800b0a06 0x89a010cce7083a 0x323224aca050406 0x15c431a82fb1a12)) (q (w 0x30c0be840318ea 0x281410185f30b5a 0x339c20e8c8705ea 0x11ac6ba42fb89fe) (w 0x125417d861117c6 0x108405684810042 0x2e3c0058ce7083a 0x19fc4f68b3a8043))) (q (q (w 0x339c20e8c8705ea 0x8451440ad8016 0x866738421015a 0x8e20e3c1c70915) (w 0x31d41a5817d12e2 0x840e38571170e 0xbd450282030be6 0x13fc673841d190e)) (q (w 0x8d42454021815a 0x31d464785710b5a 0x13fc50282030be6 0x21e20e3c18502fe) (w 0x17cc11a85ad171e 0x8940c284ff0842 0x339c0568021038e 0xa541e98910830b)))))) (q (q (q (q (q (w 0x15c43c18b87029e 0x71c67781850916 0x2b40058ce70042 0x14c44f485a28043) (w 0x13fc2f98421136a 0x339c20e8c8705ea 0x8466a8a050406 0x107453c4021815a)) (q (w 0x339c20e883b19ce 0x2b61128a05120e 0x339c0c2c41d0c01 0x32a2056ca05015a) (w 0x71e02e874b0c6e 0x339c11ac4211495 0x321c40b8a048473 0x190422887cc85f7))) (q (q (w 0x19ac30882fb047e 0x281406280ad0dae 0x24ba17dcc870546 0x1844320823f1772) (w 0x7bc3d3434b818a 0x29943e888e91082 0x1bec363876b196e 0x31411f863b125e)) (q (w 0x98c448440388a2 0x1cb42678b9908d7 0xd2c22884030a6a 0x2814062823905f6) (w 0x19ac60d8021190e 0x17cc67380ad0dae 0x86673841d1506 0x23b2056c0c1038d)))) (q (q (q (w 0x366a0e3c02114a2 0xa543288c0f05da 0x2d4c6ca8bbb0942 0x8400585f30796) (w 0x8447642398dae 0x1c243e2823885f7 0x21dc3fb840104da 0x32c17d866b0dae)) (q (w 0x8468d8a050406 0x1a0c47642398926 0x71c11c834b8042 0x11f4247848a838f) (w 0x2812201cd630473 0x1b5c3ee88b109a6 0x71c1a582fb0cd6 0xbee3848400838f))) (q (q (w 0x2a94439434b8f8a 0x23b434186008903 0x71c1ec8021140a 0x8601089910dae) (w 0x122a0e3caa10801 0x16f41b68b5716be 0x275c1878161063e 0xb9462083dd045e)) (q (w 0xa9c45a416191da 0x113c2288be5116e 0xa7415b83d5015e 0x842f98a2b0916) (w 0x19545e7864702c2 0x2b5c27f852f0cb2 0x23b433b8227061e 0x2be0058a050406))))) (q (q (q (q (w 0x2bc15a8ca3170d 0x80c33b8227061e 0x54a057c8ed140a 0xad43c183471316) (w 0x11c0be857b18ea 0x80c0578695044a 0x23b427f8021140a 0x23b46f98b86808f)) (q (w 0x80c6948227061e 0x16f43f840af940a 0x7fc30d422f8616 0x1cdc00a8d9703ff) (w 0x34fc057822f15c6 0x111c2ca82270576 0x13fc47680471a52 0x11e50282030be6))) (q (q (w 0x114443c882f10ed 0x1b5c69483ed015f 0x12ac493422f9c72 0x2cc43c82bb90ee) (w 0xf5416482e5045e 0x8be71c86d71a52 0x14dc0b685bd063d 0x34a4113822f1bf6)) (q (w 0x17cc4768a050406 0xa9e1538876845f 0x19dc5af830b90f2 0x17cc0618b450c8e) (w 0x30e117800f11da 0xc3e34a86470615 0x28141018495844e 0x33454c45318042)))) (q (q (q (w 0x100469287fc8af7 0x1f143e087090e9e 0x83c2f7880b12a6 0x168e36b8a050be6) (w 0x20bc46989130ff9 0x168c1f684511016 0x89433b86d7107e 0x30c16482e50a62)) (q (w 0x8450282c7045e 0x7fc00488ed008e 0x30e00b83d50be6 0x354c1f7820f1415) (w 0x21d2107c3d50be6 0x28140108e4d0f76 0xa9e32382a6845f 0x5b4372422f845e))) (q (q (w 0x26ec11743d59a1e 0x89c1ea853190f2 0x1fca1eaca050406 0x28142d1c80b1226) (w 0x8472686770dae 0x186e1128c09107e 0x7fc061820f07aa 0x30e47685f3002e)) (q (w 0x21e20ffc61b11d9 0xb945af420f845e 0x83e297857f041e 0x8be6fd85bd168d) (w 0x1a5411782e50a61 0xf54163800d041e 0x89c47680470042 0x83e502820303fe))))))) (q (q (q (q (q (q (w 0x8be01085bd061d 0xc84117816910f1 0xba439b80690572 0x89c06188ed05ca) (w 0x83c502820303fe 0x5b46718d20845f 0x8bc09e853702c6 0x30c0ff8227041e)) (q (w 0x30e2f98a050406 0x8941b68ae31689 0x2f3c17086951bf6 0x17cc47680c30b2a) (w 0xf469840c38042 0x1b244b080ed036a 0x91c12187550e12 0xefc29483fd156e))) (q (q (w 0x231c46c88b7018a 0x89439e413d83e6 0x2814107c87703ff 0x2812117c0211c9a) (w 0xae60108e4d03fe 0xae443c8dbf10e9 0x8bc0108e4d140a 0x1b5c48987fe845f)) (q (w 0x281452f86b516be 0x1fea15cc4a10042 0x22f45af86d71226 0x12840108a051186) (w 0x1b246c0831c861f 0x136c4d0876f053a 0x2d7c34c86d687ab 0x3141ea845f0e72)))) (q (q (q (w 0xdfc1b582b9061e 0xb942068b470942 0x8450285f3045e 0xae606185e9008e) (w 0x1c2460787c50499 0x100413680a3052a 0x20245988d951776 0x28145af843f0dae)) (q (w 0x17cc20684a10042 0xc7c0b6884c849b 0x1ce41bb836b01be 0x10344d68021049a) (w 0x17f2126c5f305ca 0x89c1f6870119b2 0x5b454d88010436 0x384303891302ae))) (q (q (w 0x42c36b80df063e 0xcc45f9837706d6 0xbd450281f30406 0xb9420684a1135a) (w 0x8943f9430f8be6 0x244c26dc7f707ab 0xc3c28f8b5f0dae 0xb9420684a1049a)) (q (w 0x17a40a08a050be6 0x19dc1858226849b 0x93447686470a5f 0x281410182b9008e) (w 0x32e434a45958186 0x20fa2dec2e9044e 0x16f411285a38b46 0x23b401085950dae))))) (q (q (q (q (w 0x80c15c8047049a 0x1b5a2cac0c3140a 0x14be50282030a5e 0x15ec502842d10f1) (w 0x2bc1f58bbb052a 0x7cc37e40af8a5e 0x20fc216c607140a 0x165405782250a5e)) (q (w 0x23b415c824d0a3e 0x11c06181410bd2 0x2bc23f8bc6815f 0x30c15c851f0b2a) (w 0x1ffc25f8912815f 0x168c5024141918e 0x11c06182b9049a 0x14be1128ca10dae))) (q (q (w 0xb8434f839b1c7d 0x80c2fe82271106 0x2be05782f5140a 0x11c126849511d9) (w 0x30c01080af0b62 0x14bc50282030572 0x11e0108a5f0572 0x2fda057c0211c99)) (q (w 0x2e4a061cd0f02da 0x9361598d95068a 0x29c15d86570dad 0xb241e78bf10166) (w 0x5b403485370e6e 0xacc608816911da 0x11c11280c30a62 0xa9c34a40a78be6)))) (q (q (q (w 0xacc0538321074a 0x11c01080c30a62 0xc2a053c8ed044a 0x2cc56182c90576) (w 0xacc1268bf11aa6 0x1352061c225008e 0x10340b680df0cb2 0x30c11782e517ee)) (q (w 0xcac19385f30bd2 0x21e405388ed008e 0x17a460840a7844a 0xacc24883eb178e) (w 0x5a6053883e8187 0x3284061842d0dad 0x29c02385f3045e 0x1352061c0af02d2))) (q (q (w 0xb944ea845d0cee 0xcac19385f30186 0x80c11380a7008e 0x1b5a023c0a7140a) (w 0x21d40108a5f1436 0x29e43b804717fa 0x392406f81550b59 0xba40b180650662)) (q (w 0x121c7238bc709ca 0x21ec2a98c8a8187 0x1ac43dc8ad10c52 0x30c3ee896f0492) (w 0x89c5f381f31106 0x1b5c3038a050406 0x840238a5f17fa 0xc3c24540a7814e)))))) (q (q (q (q (q (w 0x8452f824d0796 0x30e02383d702c2 0x12840aac9130fed 0x372436b85e91a46) (w 0x297c5028be717fa 0x11c0b080c30042 0x122a053c0a705ca 0x14a441e40c38746)) (q (w 0x1a3c47641619076 0x11e02380a702d3 0x188c52181ff12f5 0x1a6c39780870c42) (w 0x86438d8701126e 0x14dc38f82db09f2 0xff41fd82c906ba 0x7cc5de85f30a3a))) (q (q (w 0x393421184290856 0x281417a8021008e 0x90c69840a782ae 0x1a6c1058bb7028a) (w 0x258465f81b50dba 0x29c3aa87090d62 0x39340f98bbd0a3a 0x1cba0b6ca050042)) (q (w 0xbbc3038c95138e 0x1d34523883b0f86 0x147409e83fd1b7e 0x108c214842b03e6) (w 0x281401080471c9a 0x5b42a3874c827b 0x80c09e8041014e 0x10ac10740a7940a)))) (q (q (q (w 0x11c72684230852 0xc220b6ca050042 0x2ecc2a380ed08d2 0x267c10180c507c2) (w 0x20ec25582ee83ff 0x1b1c52381ff116e 0x86c52787010e0e 0x14740b6813d014e)) (q (w 0x10a42158a0503e6 0xbd401080471c9a 0x20ec71982ee814f 0x29c0b683bf116e) (w 0x29e02384290856 0x1d3c10d81570ee9 0x32543e287c10e12 0x2e3c177857f0956))) (q (q (w 0x7cc45b88b91076 0x3934214842b140a 0x29e0538021008e 0x10ac0538dbf1495) (w 0x281401080471c9a 0x10a42158a05041e 0x840238e4d0846 0x29e5dc896e808f)) (q (w 0x65c502413d83e6 0x120c6e98b2682db 0x1fe45a98b6308ee 0x2c02385f30f0a) (w 0x297a0ffc3cb14fe 0x304a0b6c02102da 0x10740238b1f019a 0x353c4b2420f8796))))) (q (q (q (q (w 0x10742f98009000e 0x34f44fc40098796 0x9361c880c5045f 0xa9e0238a0510e6) (w 0x193c21d829f1019 0x26bc3268e5b07ca 0x1bec4b589e70ed6 0x2a3c0a1820b0de6)) (q (w 0x220c65386d70c0e 0x15fc65a8247054e 0x7cc5de84ff171e 0x11c439845f018a) (w 0x1fda153ca0510fe 0x1b2443f8bbd070e 0x2e9c3a4899f0eca 0x117c062804710e6))) (q (q (w 0x2bc153887b140a 0x83c32c85ae854f 0x1fdc48986d71066 0x20545028e4f0942) (w 0x83e20e80470012 0x10446138491129d 0x37a41138cef0e6e 0xf2c004820f09fe)) (q (w 0x21d43ee8815083a 0xa9c0578a050406 0x34a4424420f82da 0x20e2153c41d044a) (w 0x2c7c25080b30ba2 0xf2c20e80471c9e 0x243ec42b98016 0x2611282a70572)))) (q (q (q (w 0xb0417587a10475 0x17cc27f8b8f11da 0x34a40108a050406 0x26004841d044a) (w 0x30b211dc2830fe5 0x2bc50280c508be 0x2a940048597155a 0xdc28a42a7808e)) (q (w 0x13fc0238a050406 0x50c5ff87b8806f 0x181c2a98a8f0c4e 0x13fc0f986d7006e) (w 0x117c50280c5171e 0x21241c8822e806f 0x281406280af044a 0xaee14187fa8573))) (q (q (w 0xae600482b90b2d 0x329c11280371075 0x13fc00480af0572 0x11c1078aa5054e) (w 0x89441f400982da 0xdc2108168806f 0x5a62108be6806f 0x1b0423484591a5d)) (q (w 0x15540d183df0f2a 0x21d44418a5b0a82 0x2ef4439887f10f6 0x8452f804702d2) (w 0x1b5a0b4c037140a 0x5a6210816917fa 0x128426581550dad 0x2814210816903fe))))))))) (q (q (q (q (q (q (q (q (w 0x21e401b802114be 0xdc43c4155806e 0x68e6e28bae82d3 0x357c12183630dbd) (w 0x1f14497891d10b6 0x12e44ec899f1286 0x244c38087090982 0x21d43fb840104da)) (q (w 0x181c2818a05177a 0x11c43985ff0dae 0x10845f3888310fe 0x7fc24381a283ff) (w 0x10840b282270fba 0xdc0aa84ff02d2 0x2814101800914be 0x26504816d0042))) (q (q (w 0xde3148993176d 0xc1c35f804113f9 0x1baa0aac05901de 0x34ac2d985b90366) (w 0x27644a187991a86 0x5962aa87010e0a 0x7cc05686e103f5 0x271417741699756)) (q (w 0x5b60048545108a 0xa845328ab10ec9 0x5a20d1c54108c6 0x24502851d02da) (w 0x68c1c885410aaa 0x59417e8a5482d3 0x199c36e8cbf0e02 0x3bc07580590d36)))) (q (q (q (w 0x2b42a08555177a 0x1824261416d83e6 0x350c56882a10b9e 0x1afc4ec894314aa) (w 0x15042aa8bbd0d82 0x3ac05b816c8347 0x6d4698416d8346 0x3ac35f89370436)) (q (w 0x7cc00180b7127a 0x1d7c1c186de8007 0xb446a2815518da 0xa440da8d2719ca) (w 0x24dc49989610436 0x1b0435f87771286 0x2b42a08555177a 0x1ddc569415583e6))) (q (q (w 0x1b7465f870102ca 0x164102869b0cce 0xc0aa80ef01d6 0x14140b682470486) (w 0x14742a080ad02d2 0x281400481f3177a 0x11c71d41558aaa 0x31ca0aac15502cb)) (q (w 0x281410185f31c0e 0x1c41b9874082d3 0x5fc0e2817d14f6 0x80c0108007089a) (w 0x11c619800f140a 0x17cc27f800907ea 0x1c34255899680e3 0x1f920b6c00905de))))) (q (q (q (q (w 0x3bc0758a6508c6 0x86c38386c70ed6 0x20ec5c7807102ae 0x36fc0b68841108a) (w 0x7cc5de83911756 0x5940aa85b1140a 0x31442b40718012 0x13fc0b4883b02db)) (q (w 0x17cc4208845107e 0x2450281f3177a 0x7cc5de816c82d3 0x8ac12386a282db) (w 0x1afc4ec896b176e 0x1b7434d80eb0d82 0xec5608cbf033e 0x55c0da8a110a66))) (q (q (w 0x17cc28e89610436 0x11c50281f3177a 0x68e27f800907ea 0x21e443a84271565) (w 0x216c37381ad044a 0x67c164822b18da 0x13fc0b68a7b0a66 0x291c38089430be6)) (q (w 0x1a7402b87090f8a 0x3bc02c80eb016e 0x1c1c363876d177a 0x55403881690346) (w 0x59450285b10016 0x121c3ee41658012 0x67e213822507da 0x37140cf83cf0e21)))) (q (q (q (w 0x5940b18a2914f2 0x1b1c4b780eb0166 0x68c380870713b2 0x2c0f985f302da) (w 0x55403881690012 0x21ea0b2c4ff140a 0x5a42828165044a 0xda038c15500e2)) (q (w 0x131c24540378492 0x2f842788cb102ab 0xde05e803682cb 0x1c6010807114bd) (w 0x1643d48a49197d 0xd5c633416980ba 0x325430681570afe 0xec16887c314d2))) (q (q (w 0x1b9c3d4869d148e 0xfd45de851d0dda 0xcec4ad826b04ce 0x1d8c25586070f5a) (w 0x5b606080b70e1a 0x66612381990c51 0x14740b6816901d9 0x1b7437386bf0956)) (q (w 0x1eb437981990d46 0x9ac0f986070e1a 0x1fda0b4c95b04ce 0x5b643a81f30f36) (w 0x17cc3458c730b2e 0x67e50280090dae 0x5b40cf879b07a9 0x7cc2f9868b18e6)))))) (q (q (q (q (q (w 0x5b636b8a050012 0x504141880302d1 0x241fa8047140a 0x5b405786d700e2) (w 0x2bc2fe8872815f 0x244028071008e 0x2042057c6d700e2 0x394c010822502d6)) (q (w 0x31bc2c9804707ea 0x1c1c52383ff0592 0x281408a826312c2 0x329c2f18bd10942) (w 0x50605780090ce6 0xdac1dc8d9115d5 0x17244d485c509d2 0x89c0b38ae70502))) (q (q (w 0xb2463781c30282 0x25843838a4707fe 0x4545e882630942 0x38e42c986730bc6) (w 0x28141018e53194e 0x2c1fa80470042 0x220a004c009015e 0x24010c849044a)) (q (w 0x98c043400980e2 0x1c64b48872808f 0x356c057c6751c35 0xc9c1b6849c822b) (w 0x5067168b4b0cbe 0xadc5f78bd51851 0x114423688751c92 0x250c510862b10f6)))) (q (q (q (w 0x1f7469682490f7e 0x89400486f710fa 0x59e52f86070856 0x1fda0b4c5fd1105) (w 0x34b43e287090802 0x2443e81151112 0x5a42508a5f044a 0x22843d14169951a)) (q (w 0x43443a8485173e 0x176c2ef85f510ee 0x356c112842b0c06 0x34620b4c1690d02) (w 0x44c6ff827900d6 0x12141f686411966 0x31642b582c680d7 0x1c0328b6916da))) (q (q (w 0xdc42c782f309ce 0x17742ef806b11c2 0x2467086030bb6 0x1ae345842b0446) (w 0x8fc43a852910ed 0x1bdc2888d4d047a 0x17842ed8c0b0446 0xb2462c80110c06)) (q (w 0x9dc0328ae900aa 0x17f408a842b0d16 0x172a008c1690b62 0x4c224801102de) (w 0x180c2ee83af058e 0x19462c80070d16 0x15f2008c1690856 0xd3442e85cb0382))))) (q (q (q (q (w 0x31645748011056a 0x10ac345800900ca 0x16c42fe806b075e 0x21d2008c11502d2) (w 0x2c4059887716f2 0xa5400b844901c6 0x2e8c100834d0306 0xc5c2a7817515b6)) (q (w 0x24008827915d2 0x16c42fe84a1022a 0x17842ef8c0b075e 0x10ac0b4868b0c06) (w 0x2ba40ba8ada8023 0x10ac008837106ee 0x2e8a008c1690d16 0x38e0e0817d0a96))) (q (q (w 0x172442e817518b1 0x38c100416b875e 0x26dc032877302d6 0x39042ef827906e2) (w 0x1ac0088cf30b5e 0x1a2c08a80090856 0x21cc0b485b10bfa 0x460b485b10bfa)) (q (w 0x442035c47705f1 0x11dc58640e38d02 0x4545d4411196a6 0x1a0461d896c822b) (w 0x5ae535803682d3 0x9b438487c51299 0x5be3fb816d8802 0x10ac0b48a5f1106)))) (q (q (q (w 0x5a6112800910fa 0x302c2288ac710ed 0x5a434583af09da 0x10ac1128011018a) (w 0x21d454681151ab6 0x2c0884169844a 0x4461e58e1f136e 0x21c2ae855b1019)) (q (w 0x92405e8037096a 0x21dc44187dd02ce 0x4445de86f710fe 0x454303861f0022) (w 0xd5c2438d5b044a 0x5a424184770916 0x5ac3ee41118446 0x1bdc5cf81679106))) (q (q (w 0x1943888df7079e 0x2bf20b5c60700d2 0x39245cf8321079e 0x59c5464175856e) (w 0x181c215816b02ea 0x1aa0b3c2250016 0xdfc5ea8925053a 0x14ec0b68c0d09de)) (q (w 0x21ec2c0855509f6 0x10ac004887d1106 0x5d411186f7020a 0x391c613871100ca) (w 0x894005811102ce 0x356c0b4842b022a 0x3d4574406b8022 0x39c31680570aa6))))))) (q (q (q (q (q (q (w 0x1bec35886c70f72 0x7cc12480bd12de 0x11dc37b87dd129e 0x88c4bc8451090e) (w 0x1ac34583af11ce 0x10ac08a82250c0e 0x1ae0088d5b02d2 0x38c4bc88670915)) (q (w 0x1ac52f8681090a 0x356c215801102d2 0x122c63d8ab48023 0xad46148d8c80d7) (w 0x117c3c840e3874a 0xa7457b40f58c0e 0x1efc1bf87770642 0x181c29d8d2d172a))) (q (q (w 0x17d454241118aaa 0x59e2fc8e2c822b 0x1baa0b4c2550ded 0x9941e18667048e) (w 0xf1c3e6802704d2 0x161c49f8d851bbe 0x211441a845f0fe6 0x16c413f80091086)) (q (w 0x88437b80c503e6 0x5ae1fa868d1cc6 0x2c2429a84cf0879 0x17c44078ab90e1e) (w 0x60c0b5884c8307 0x141a0b5c5ff107e 0x2cac15286fb0d42 0x2adc5318cd702b2)))) (q (q (q (w 0x39340628243048e 0x20ec3688161077e 0x7cc17a8845106a 0x29ca0b0c83d059e) (w 0x166c0e78d070116 0x236c12c824f1626 0x258410d826302ae 0x7c42f8868d03e6)) (q (w 0x1b2460b87c9155e 0x203c4fb87550e12 0x9fc0048843059e 0x22e41f883d0b62) (w 0x98c5cc86691099 0x24f436384a1095a 0x1bdc05e8bbf124e 0x20fc04587d90442))) (q (q (w 0x210c1678647108a 0x20f42d8827f0012 0x210c63981608117 0x9fc2f8868d0012) (w 0x5ac557808b0b62 0x10f462f8c228117 0x5ae012883d0012 0x5ac5f480d91c01)) (q (w 0xf2c20e82210b22 0x9441e85f51c06 0x213404582f50d1a 0x962d8827f0a06) (w 0x5ae04589c3109d 0x243a012c0251076 0xf9c41d891b04ae 0x19242e585c506da))))) (q (q (q (q (w 0x9442082110aca 0xbd4346880f109a 0x22c42785b104fe 0x60e11d86f6804b) (w 0x20fc045884f0442 0x8441304025804a 0xbd43468427090a 0x67e11085b104fe)) (q (w 0x940cf8c0b0da1 0x25fc601843c8347 0x1f6441e812f159e 0x2764523896f142e) (w 0x1fcc20087010e0e 0x21340b5883b084e 0x88437b81f30346 0x9fc34680091086))) (q (q (w 0x94045884f0b62 0x22e6e983ea804b 0xed20b5cd5119e9 0x345a0d1c5f50796) (w 0x131c71641ad8656 0x398a0e1c0090be2 0x1fcc347884f0f3e 0x7ee2138bfd07b2)) (q (w 0x88437b85ff02c1 0x20e40fd80091086 0x58634785f112d2 0x213c0fd89c31075) (w 0xe444c7416182c2 0x20ea0fdc0091086 0x20e45c4842901ea 0x1fca07ac0091086)))) (q (q (q (w 0x181c07a81fb83f6 0x944248161107e 0x5840fd883e81eb 0xf820ffc0251092) (w 0x88437b80c5134a 0x20ec1c881ff0b9e 0x20fc578883d083a 0x2124004884302c2)) (q (w 0x18140fd41ff804a 0x11843ec825d0c82 0x213434181ff08a2 0x20f420e883b01ea) (w 0x210c0b0883f15e2 0x7ee01288490012 0x20e45c4842919fd 0x3d607a884d03f6))) (q (q (w 0x20f4167874f13ed 0x20ec2148839083a 0x244218161107e 0x20f41c88aaa83f7) (w 0x20ec2148839083a 0x944248161107e 0x21320fdc1fb0ece 0x58441f810d1896)) (q (w 0x8fc66541ff83f6 0x27645cc881b0412 0x318c49e86c104c6 0x3d442785f10cee) (w 0x1bdc0f981fb018a 0x1b6c23940f58442 0x93442642018cce 0x2e2411086f701ea)))))) (q (q (q (q (q (w 0x9442481fb03fe 0x263207ac161107e 0x1dac4f741bf837e 0x12bc25289c918ee) (w 0x1604303898d0b1a 0x311442741fb88be 0x17d4123824303f6 0x88437b873d196a)) (q (w 0x210c422883507b2 0x58441f80f50012 0x86a0fdc0251092 0x7fe0ac8585165e) (w 0x2102107c0f5193d 0x283c71187771c16 0x2bc464a88390f7e 0x2cc41f9883d053a))) (q (q (w 0x2442185810c3e 0x119c0df42119092 0x210c2c0883f0fb2 0x88e42786070012) (w 0x160441f8451037d 0x213c30380091086 0x944248161041e 0x8440698182837f)) (q (w 0x83c4278223037e 0x20fc07a81fb1076 0x60e012884902c2 0x224a0dfc47d0359) (w 0x3d461d41fb8696 0x83e0c1884d0d06 0x20e44c88af1109d 0x210c1a081ad056e)))) (q (q (q (w 0xf8a0d6c8490012 0x25f43ec8211847e 0x1b4411086f7171a 0x88e0c1884d041e) (w 0x20e415987f506cd 0x10f4111884f15e2 0x244218239035a 0x58441f80251092)) (q (w 0x3d434182210dee 0x213410786d1107a 0x2e743d141ad8306 0x180c2ed85df0447) (w 0x210c5788839109a 0x2dfa113c8490012 0x160411384510956 0x58441f80251092))) (q (q (w 0x2442180f50d06 0x2134107883d0da2 0x960d683270306 0x206c3ec826309a5) (w 0x9442785f1171a 0x1bdc10786d1035a 0x60c42686830442 0x310a07ac84b004b)) (q (w 0x28e20b0c12b03e2 0x16da0c1c4910836 0x267439d41ad8362 0x35fc28541b192c2) (w 0x12467c41f18ab2 0x13c03b88ff012a 0x83e2bf8a94809f 0x1bda110c0f51065))))) (q (q (q (q (w 0x34c37b42279396 0x8ae34a860281a7 0x119c05e87af1c85 0xcc42678c3c8477) (w 0x936343825a847b 0x1bda0e2c2030389 0x80c06b4215842a 0x37610180dc81af)) (q (w 0x1bda067c0cf0ded 0x53437b42138426 0x54e1018152829b 0x1bda06ac0d50ded) (w 0x30c437b42559312 0x96e1018bd884af 0x36a13bcb3f0ded 0x80c09a40db8406))) (q (q (w 0x5460a886f6826b 0x214a065c2030195 0x80c11842a18406 0xa9e10187da8463) (w 0x211a130c20304c1 0x80c43642b98406 0xb1e6fb86f68583 0x1bda16dc2030609)) (q (w 0x80c30e42eb8886 0xbe6101854685df 0x37fa17ec20317e9 0x80c72843058406) (w 0x80e1018dce8613 0x22ea185cc370ded 0xb62187c8c10012 0x122a16cc4fb0b02)))) (q (q (q (w 0xd2e23f833b8922 0x1fea1aec6071401 0x37043254363904e 0xe1e3e785f90b3e) (w 0x132c5818cd300d5 0x2f0c1b9832712a2 0x1ae3e7866f083e 0xb40058869070e)) (q (w 0xb6057890b0cde 0x2f7a1c3c0bd010d 0x23c29c43d59c42 0x1e3c1e683ec87cf) (w 0x104648b84251aae 0x9a437d86cf00dd 0x92405e8087176e 0xd5c44c88f9026e))) (q (q (w 0x11443f681310fa6 0x10441cc84f510ce 0x245c6c78425113e 0xb444288070cfa) (w 0x19d42f88c72805b 0xe64061402d805a 0x50c11f821480df 0x4bc3f640c38c5a)) (q (w 0x1bc1eb8166842b 0x59e26584f51762 0x22e20c83cb0115 0x81a208c5f91621) (w 0xd72103c247028a 0x2dcc503435d83e6 0x2f246e6442d88ce 0xf2c20d88968877)))))))) (q (q (q (q (q (q (w 0xc140148296887b 0x30941e78afd062e 0x39245cf82b702ea 0x2f24066832882eb) (w 0x20845a988f28887 0x23ca226c3d7098a 0xf2c20f81a314fe 0x1174226848a88bb)) (q (w 0x382226c3cb136e 0x1004403445d8146 0x12761e589b6892b 0x5a22ec45d0ff1) (w 0x10542078015006a 0x176c5dd82c101ae 0xd624e83cb083e 0x107c1738cd315d1))) (q (q (w 0x1284605889b094b 0x12be20f82c704ee 0x6448587431c15 0x2434403826d110a) (w 0x2d4c4d588eb120a 0xa74257800b0e22 0x107c13b83eb058e 0x12842268b970796)) (q (w 0xc1401a845c84ef 0x104a13bc4a104ee 0x35640708def06ea 0x113a1bac41f076a) (w 0x10540928335098a 0xdd42ed80e1052a 0x105456e8012824b 0x4ca209c2e7083e)))) (q (q (q (w 0x1a4c27684f10762 0x2434088890a8763 0xec417a822d11d6 0x5fc1198c010c86) (w 0xa2409940ff81fe 0x16a40be81c100fe 0x122c0378bd306fa 0x12c25280ff089e)) (q (w 0x494209840b008a 0x17d42fc8bbb07d6 0xf2c20f83750bb6 0x1274226851d172e) (w 0xd462a407f84ee 0x28c20a8017098a 0x127420f800f058e 0x64442403580fe))) (q (q (w 0x2434403816d1216 0x17e40668bc9120a 0x113401a82270bea 0x104c0228ae9083e) (w 0x1c4424e841f05ce 0xd4066841f1792 0xf2c01a80cd06ea 0xf2c20f83ed093a)) (q (w 0x242c13681b0806b 0x1fe3f6890d100e 0x1b1c073805715d1 0x6f407b40ff8e0e) (w 0x27c60281290ca6 0x9b430385610abe 0x1ddc061850c813f 0x27c39740c39286))))) (q (q (q (q (w 0x181c67e409f8c0e 0x1f1407f809f03f2 0xfd438387090da6 0x13ec47c841f06ae) (w 0x27e2af856104da 0x3dc4e484b90329 0x28fc2eb81f902b2 0x15842af809f0432)) (q (w 0xd5c5de83d90186 0xfbc14e807f139e 0x114458684c90796 0x121c3f688f9083e) (w 0x28c64488eb09f6 0x9b4242890b0c0e 0x10f44868415100e 0x120c23b80170346))) (q (q (w 0x2ba203fc015006a 0x107c03f86c1152e 0xd42418477161a 0x29fc0d188f3002a) (w 0x120c23b8017083e 0x382a00ac3cb006a 0x2414486890b07b6 0xa7400a88f311d6)) (q (w 0x29fc0518c8907de 0x5c0d1843d082a 0x121422883cb083e 0x5601a848308ee) (w 0xb6458381f11829 0x1e044b587790f32 0x29d43d687b30f6a 0x160427d853b0dfe)))) (q (q (q (w 0xadc6dd407f8c0e 0x2434485807f11d6 0xbd41fa88f9120a 0x220a03fc43d06ae) (w 0x1fc479409f845a 0x68c53f83b50bba 0x107c005848b161a 0x11dc24284510796)) (q (w 0x2ba203fc0350906 0x1fc00a80e1008a 0x11620f82df082a 0x3414b8295062d) (w 0xebc02280131a3a 0x11dc241801500fe 0xf9200ac41f006a 0x87a01ac7fb0faa))) (q (q (w 0x22d445d883b0196 0x185c267865e808b 0x434726407f8bf2 0x38600488848187) (w 0x391207fc5a707b9 0x7744af41118996 0x472092c17f0fa6 0x40e0bf82590206)) (q (w 0x4ce4ec899f1061 0x1f20bfc2b51bad 0x6940a9402f805e 0x369428983ef0066) (w 0x146a03ec5dd0bbe 0x2cd41904195829a 0x69652e88d08347 0x1eba0d8c3450935)))))) (q (q (q (q (q (w 0x41a0e0c24908ce 0x1594536410788ae 0x8320eec49b0a3e 0x5cc50941f18492) (w 0x1fb425581c883f3 0x197c679890d1216 0x4fa0e4c5bb0b7e 0x23420e4c1c902e6)) (q (w 0x9fc43c420d9412 0xbd410681c911be 0x7e42ee83af0b62 0xa403682c1081e) (w 0x10fc23e844117be 0xecc1cd81dd079a 0xc7418b8345075e 0xd040ee41c9856e))) (q (q (w 0x7e662682b7183a 0x1b2106c69118d5 0xc240988bdf0052 0xadc13c820d09ea) (w 0x8363488773075e 0x1a4014830917bd 0x5c40a94227856e 0x24344f9842c82e3)) (q (w 0x1fc48588df0fda 0xdfc2dd85bf0b5e 0xcc0d183210a36 0x5464482b70052) (w 0x1fb41ae890c845b 0x2fac4b3890b11be 0x322458b822d0582 0x7c2116c3cb002a)))) (q (q (q (w 0x36340a18c890166 0x6c419080570936 0xadc00a81f9087e 0x2a74071815283e3) (w 0x1fb2071cd8d16aa 0xac071890b03e2 0x126c0d88d8d0642 0xb940fc822d087e)) (q (w 0x38e0e482b7002a 0x6c6193844705e5 0xbcc6db820d1109 0x7e607181c903e3) (w 0x4ec6f085f71769 0xf342208bdf164a 0xb846ab81dd11be 0x1144485824903f2))) (q (q (w 0x23443f681c90362 0x5c42e3413b81c6 0xcc1b98d0519d2 0x15946cf80cb163a) (w 0xadc09d834105ee 0xce07188d10392 0xcc6c9875b03e1 0xce07181c9056e)) (q (w 0x44345807d19e5 0x170a03ec2b705ea 0x1f46db85650cfe 0x3414179831106e6) (w 0x72407180330012 0x1dcc24d4033856e 0x80c2f4806502fe 0xc1417e8bdf05ee))))) (q (q (q (q (w 0x1e15b8033000e 0x17a41e78d6701ad 0xadc00383eb07e6 0x19460f8012800f) (w 0xf3412d829902fe 0xfac4168c270bd2 0xce00382b7162e 0x96c14c839b1c4d)) (q (w 0xadc58b83cf14ae 0x4c1cd891880fb 0xecc0b9806c81af 0xa6c18e83171426) (w 0x1f45ef80cd052e 0x124423f80d7162e 0x38e15b80070066 0x11fc07182270345))) (q (q (w 0x1e15b80070066 0x295c06b8151065d 0x283c5ef8a990bd2 0x1c1758b1701a6) (w 0xebc0ee4033856e 0xcbc14c831707d6 0xbac58b82970652 0xce01982b7000e)) (q (w 0x34e06b83a51635 0x3560a885e901a9 0x35415b80d30065 0x84c28d4033800e) (w 0xc2a069c6030b7e 0x15442581950b82 0x2c6c2ee80d30092 0xbac58b80d50666)))) (q (q (w 0x1c01983cd17be 0x2d0c41f4049856e 0x1941bf80f10d92 0x3924024831d00ae) (w 0xfac2288bdf0166 0xcc1998b1b079a 0x1c1758b1701aa 0x84c5094049856e)) (q (w 0xcc1e68bdf0092 0x11f40ee4007800e 0xf3452b40338926 0x1946554049879e) (w 0x19ec5b74055865e 0x392c11440d383da 0x24cc2558c651a4a 0xd592d6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,3911169142677811068947),(2,1805979735667294212),(3,1085493418774929609),(4,2040039),(5,163),(6,119860593524869),(8,136904298537032),(9,119860593524871),(10,123709488275657),(11,119860593524883),(12,628950012817067022547109953668),(16,16712073328),(17,51177813418727112107920468847133605894),(18,16711688360),(22,9408920465211794202772),(23,918828893057712269),(24,75566055071188231870718099),(25,626470506108651914092569280716),(26,12544740819011579183134),(27,563017030878797853),(28,76171182104311845520310405),(34,9335016388178475794516),(35,105007387418644),(36,117112150016204),(38,13825794191),(39,569512871704852527901645709457),(41,9076798002144061571207),(42,515045625670357167495636467844),(48,21763099804354644795244548),(53,77078356133924276428005577),(55,123709689569481),(56,9445854497301536964680),(57,5517478972235631742642921981149188),(62,4888627756912361708681566700470325),(63,1153061708313092311),(66,5152358504997523792227912499404993),(67,34088887427092),(69,69219305198682468769243342),(70,113262516625542),(72,8449626711988192723080),(75,9445881510652360188111),(79,16107044936),(80,129660504112334830194294803),(82,77379554490085665703985309),(83,562979093835128852),(84,6936696433976968110220),(86,454903698096013317),(87,140204444491977),(90,138004683088070),(92,1824004582758588422),(93,188022998655063),(97,8322211925),(99,11363649242107862032389),(100,68725181423645),(101,139103723774005),(103,117107988783156),(105,77077913362513165991551145),(106,1860056471602651140),(108,1237125),(109,116558702747701),(110,954845044417790005),(111,130857387475110),(112,1892544),(114,4685981958111276752969),(122,1581224),(123,2150128559605231334346751075393563),(124,188022797295635),(126,9224371956933029240979),(127,76775645023141755612676297),(129,58337054090517623159799948),(131,2150175606465101724096830399414301),(133,69823509836049005923197063),(134,16979255381),(135,619027450555939875047811031189),(136,77380661308242536896782496),(138,9187491979034535583942),(139,66498963579883003948712076),(141,41709335863394957651673430663833485452),(146,614076596539639133972722679824),(147,47525620721578902731620967330032533518),(153,15384998935372755279892),(154,864795044049289269),(155,16644579380),(156,218259904036963),(158,68723033743380),(159,1062975420436652196),(160,2854842515301932198114110859174158771685064860),(163,126034501659974902866935813),(164,1315106069726666756),(166,125905424130100),(169,774711505958502453),(170,1148541615004565708),(174,77077913330993465621053602),(176,72845455400660107969831048),(178,633902377437140877203553362065),(179,77380661308242536896733344),(180,106115556941876),(181,23386869882630504693017320501066880342888627093637),(182,4686036006804967039007),(183,7084121750184204754997),(186,4645228938752800979829304706957365),(189,93696326290079139970195484),(192,77077913371531361771659426),(193,7933059331129169125523),(194,9187455948036882030645),(195,15790975927630359339028),(196,9445872497405053116589),(197,4169428084752600719433),(198,102266259734690),(203,8389042205),(204,114859316620756203868667949),(205,111225344837124888237309997),(207,76473745654665222207053992),(208,567044850418962585529831628948),(210,14362878038),(211,8744747577974843482260),(214,111232612894835521861705775),(215,13577312602188096593959),(220,14093884496541143916583),(223,9445872508401713111253),(224,15385147560757058314260),(225,9445881520549575532763),(226,102266595065909),(227,69822545387540),(229,77078356174465468966076578),(230,16040190086),(240,77078356174462719247114385),(243,123314603042287727034376258),(244,9445818445962919026861),(250,1387141674538803220),(251,15385134050510213914643),(253,572017632325574687),(254,436899746758688776),(255,4169432591651031105583),(256,762601290481528374311524548612),(259,4612194981816908029997),(263,1085481871217647725),(264,12684009501),(266,1117016415599337500),(267,170428463489062),(271,12953395252),(272,168),(273,42540427933789595114946386847388500169),(277,628949711471195467458880929984),(279,563003285440167956),(280,7084410015748688412725),(282,136903762042976),(283,4868332964281059952614886513688712),(284,139103053717710),(285,563003283762225181),(286,77078097834465200302645448),(293,14020088508101261893661),(294,1139543211641413805),(295,869298643609600157),(298,1148557007965921332),(299,9335178524913699397684),(303,210015244501051),(304,626466576952128180762137075765),(311,14462814841979846115358),(313,1148541613930717359),(314,33854018585804027250196524),(321,572025878662783007),(327,262474421489161483201370275844),(328,7221384604042931439805398319177732),(329,626466576952128180762808254664),(332,950348591616016516),(336,5071211535724672348083226269925429),(339,4807495643222139361526742827556917),(341,2535563674878353837887173131935775),(342,3431418694817707868166),(343,262473514794756239832910438404),(344,11953940565911115702276),(348,5192923325414011220623765154676789),(349,7821991513131512922165),(351,1031444175261311109),(352,702644564997996597),(353,954875284611965060),(354,1026932878649892996),(365,851272699623800885),(366,12027736550504854511622),(373,972894630654926900),(375,9298276022415903858738),(376,1035941177416278150),(380,229255355711541),(381,238052790673439),(386,85771907293237),(387,468418346611163144),(390,1540282755446284295),(391,14227914836),(393,136349911261205),(397,8449568166842304348296),(402,15053020595190753755202),(406,9408924972109419520162),(410,119860593524899),(413,995415378712182941),(421,121510330744989),(423,108313439240333),(428,42374274431802212877336290300319572038),(429,14094897809210108289103),(431,13577312604388730724423),(432,1585388571379556383),(433,139102583947294),(434,7933005284632488460420),(435,77380587498748243787415740),(445,1787969188669833225),(451,34088887427101),(452,111225344855152481960271920),(462,864744460608208916),(467,9335083938325132976273),(475,72543998803600184572494024),(483,4026966036),(484,311994441502579288907440308268),(488,9076811514592278274183),(490,5111761500558051055122905988366484),(491,1040455223679312073),(495,38388006967745193089605705),(497,4026966045),(499,136352931913865),(507,9408852905719624179910),(508,3579091739247999860806),(512,170432825565215),(513,77078356093382532657586338),(514,954868682642071583),(520,9408839394920943370390),(522,1013428127551529110),(541,614084758375580238029186572422),(542,1148536116775346377),(545,4462664967283202742408972254486662),(546,77380550699847784177729740),(549,1148538315932745878),(553,1117024664284897353),(562,1585329197751574557),(565,105009535164436),(569,11364509455477562056708),(570,2515281262251981731508037960089628),(572,9445746396616157946057),(573,123709890871453),(576,16711745608),(581,14631420108),(586,170440946343989),(588,1135030266232471708),(591,12986944728738600427537),(617,4161183773),(621,2039838),(624,12986944727638283509791),(638,138554573168781),(640,15436906723),(644,12885942359),(647,108203546837467422681391177),(656,1860044377377456215),(658,103367843550001706660716583),(659,1711436585126076507),(660,391859901523525685),(661,468430991934406694),(662,9335174030111373131952),(668,136352931848208),(676,1148550411634614491),(678,2271899778577775274351287710793772),(680,572004986129915935),(683,136352864796681),(689,13503521126143398363182),(694,15385071003415039746116),(695,9445746396066469249184),(700,1080994217999302828),(707,563003285439946788),(709,12818489397),(710,572024229797994543),(722,9445746393866841956512),(725,633902378470275652120437309614),(727,140754200223957),(746,1261122258363531460),(748,1387212592636002324),(766,136902150586440),(767,140204444491991),(768,116561118486581),(792,1387155418031472676),(793,6653175107998081659942345816719368),(796,69824693051423),(804,9335137994714264248482),(818,1153061708313116862),(819,1823994134176776196),(820,129359711841280127595167764),(834,76473450434700799750308045),(843,1148557009912447198),(845,1769950940997263366),(846,1787965337157812228),(848,1751958533056086060),(849,1769972931565568044),(850,58488567395543243858346433611403673604),(852,436900846740570182),(853,1031448573240516772),(854,3481929),(855,9445872513898264404125),(856,3547445),(857,20736802824),(859,3350797),(860,3481873),(861,14352044320389790793794),(862,9408924972109620846768),(865,508960090381426708),(867,3514649),(868,3547417),(873,3514655),(874,3547423),(875,17047691390),(876,3252517),(881,9335137989766461898914),(883,1783483730447679532),(884,14942340130748496445506),(885,1819512527466643500),(886,1842030525603495980),(890,77380587593330983257678030),(895,14020097521898996146268),(897,3137847),(900,3547447),(901,1148550411634647238),(903,77078356160951919358484642),(904,9798992004),(905,9408979020804116955332),(907,1130533264211607716),(908,9076798001594171465878),(910,3252551),(912,9445818447062430515375),(915,3023177),(916,3837283095438648573960),(917,3514697),(919,1878068121400131634),(920,14610298737421724516418),(921,1715938534814793778),(922,1148544913740849359),(930,37783433354950489835978772),(931,99136086640987943144570948),(937,153936527269893),(939,1035947774888738918),(941,1139543212245418148),(944,279808000370424893023302664236),(949,3514721),(950,2293765),(952,57181517570055),(955,3416421),(956,3449189),(957,3481957),(958,9445872513898734166177),(959,1032474032692810695355735900166),(960,3383655),(962,9076811516241478590662),(965,72846082666534654589804701),(967,136354073264332),(971,15238118617401183158359),(972,3481969),(975,8523538463),(977,77380587633869427754893516),(978,633901773527669425848832401556),(980,14648255077280830267396),(981,122407650373614628820762655),(983,15385147558008749203476),(984,77380144799411771899838671),(990,42540427933789595742189732397735125202),(995,99136086640987943144554504),(998,50583239688212),(999,1148557009174143191),(1003,414377899525832712),(1007,436895897662758920),(1009,1139528367697264668),(1029,139652338819167),(1030,314468809833471633322033012780),(1033,9445881516149314232496),(1036,571990141581910036),(1038,1265581320789745743),(1039,77077913371533560258347208),(1041,6937277362911205783909408464011295),(1042,8377269068686499480203117646766150),(1045,20804255763),(1051,53332622835720),(1064,1148557009375371469),(1066,9445881522747390746814),(1068,51682885287956),(1069,14020088513050473570349),(1071,69822545387549),(1072,16711385116),(1073,29059702837),(1075,77379554490089514330611913),(1076,139104865665236),(1077,5172559208745083154613084496306308),(1080,1148554259388358860),(1088,1860043276791988297),(1094,77380661434360918649176254),(1095,227054990180414),(1096,50583239639060),(1098,1117003218305491076),(1099,9408812373322977894601),(1101,136349240836228),(1102,77380661434360918514974908),(1103,77379554490087315307241629),(1104,9335025395928628043977),(1124,8486484173537817460935),(1125,77379554463065167384551569),(1126,77078171670978891817230471),(1127,8855401035659521876039),(1130,1116978477884252253),(1133,77380144655278989489971345),(1139,77380144799411771899814089),(1143,6247289199093131545702422945169428),(1149,9445881521099398504638),(1152,210023767433310),(1153,1148541614467752086),(1161,572025878461456415),(1162,563003286044188725),(1163,1013427027905683604),(1167,1148524020670759074),(1168,1010265461698437987236542169117),(1169,77077323026176458423279776),(1170,279807698323500494243930701892),(1171,51682885550100),(1172,51682885550088),(1173,436896997308620808),(1174,1540284404713701407),(1175,169330495422517),(1176,9408812373322977894598),(1177,3383639),(1178,2810185),(1179,3383607),(1180,9445881510652964102334),(1181,18858098738),(1182,4161183764),(1183,5704761397),(1184,77380144799410672321093833),(1185,3416445),(1186,3121505),(1187,4612235516962065334364),(1188,4612235513113774637133),(1189,7261716721353962852079567725461605),(1192,9445872500154771898583),(1194,154487692648530),(1195,423386199232159761),(1196,14093884491596093415511),(1197,572025878663061566),(1198,9408979023552426025150),(1200,20804255797),(1201,1153061709319864540),(1205,3383679),(1207,1387177408264028189),(1208,1148557009912430812),(1209,141304224751712),(1210,141303955292256),(1211,1153060609405583580),(1212,9445746397715535339721),(1213,119309897203784),(1214,1148557007965921468),(1215,77380144799408473029337248),(1216,423388948346871828),(1217,141304358969468),(1218,77380587539282836839481501),(1219,1148557009912299708),(1222,4686022494356415168604),(1224,140204713124056),(1225,3121461),(1226,1873550777609060432),(1228,17248010364),(1229,8523368657784785150148),(1231,3416405),(1233,1878030185027371028),(1235,626473528386311963368935227592),(1236,1153054011731583152),(1237,9408852906269715611783),(1239,1720444885033402462),(1240,14094852773213029253207),(1241,567044548113810799563835556045),(1243,1013427028241260745),(1244,9445872513899338244253),(1246,869296994543542434),(1247,5192923328738667936553635033972896),(1248,169328347742228),(1252,262470492037476332793191841836),(1254,1139547610023633084),(1256,609133602681357510002217107588),(1257,9335025395928627650708),(1260,3416373),(1261,1139543210634780829),(1262,32988906012692),(1263,2793781),(1264,1116946040076558418),(1265,7969952819276588228755),(1266,3579082728199984545812),(1269,77380661402831324217827543),(1272,1148557008301629628),(1273,136347965464671),(1274,77077323035185856701276317),(1277,9445872508951536042180),(1279,270245118056120340),(1280,4612235510911798231069),(1281,1391681012522254396),(1282,2039860),(1283,14020097521897922011165),(1284,16711860310),(1286,1139547610023633044),(1287,7969952819276588228756),(1289,1031448573777617060),(1291,12618144960200697258015),(1292,15237506058024617959494),(1294,314473646385412919117069566022),(1295,3449161),(1297,31435650401709160040374280),(1298,9445881522749001547998),(1299,99136086640974748803276808),(1301,9298240002969432588484),(1302,4612235510914549719069),(1303,4612235510914415722556),(1304,12544348973408069525557),(1305,169328817643556),(1306,990910129817329812),(1307,114861087508177387602190381),(1309,1711436585126035539),(1310,77078356084376432981581986),(1312,4686022487209388245054),(1314,1032479775865302696978226421780),(1315,3514711),(1317,16711942240),(1318,436900847076171846),(1319,423386199231971366),(1324,4612172460519632535612),(1326,136903560536150),(1327,16913473660),(1328,9445602257235134111805),(1330,1585329197751697481),(1331,1711436584052031547),(1332,423386198426689574),(1334,8707894651365021622478),(1335,1040453574143418569),(1336,1080990367829262441),(1339,1031448573777313925),(1342,119310502068308),(1344,8117414155484147056661),(1345,16711843924),(1347,1585329197751713809),(1348,563000536660934709),(1349,77380587633854580723564701),(1352,1157565308677881968),(1353,4612100396326377136148),(1359,1153061699789250623),(1363,34156213174255431157792848),(1364,169330495365156),(1371,391858252256002086),(1372,1148557009375387855),(1373,13209409045030117236743),(1374,50583239802900),(1375,3800443658184346378260),(1376,1108012517093875847),(1378,47834460635189),(1380,77380587539285585618550941),(1381,77379554463064067738771616),(1382,77380587521266241387438240),(1384,14020088513050473963580),(1386,9445872513900143747260),(1388,12101573076290862874641),(1389,9445818464106471563440),(1391,9408852906269715513494),(1392,1842008535035191302),(1394,72846082459336082153635976),(1395,9408924972108614082722),(1398,1139516821281816738),(1399,4612068869479248314397),(1400,4685981958111478079561),(1401,12654934852911363571719),(1402,11438134387408771989627),(1404,125909249695949),(1405,500914421643819640010504582637496452988972),(1407,990910129817288852),(1408,1040449725718405270),(1410,3514388),(1411,210015244632123),(1413,1148557009375428796),(1414,8043748802220925706402),(1415,2891784),(1417,77078097884006443927306402),(1418,468418346611146760),(1419,125908377215139),(1420,631422266228760317861628756125),(1422,1117025213370474697),(1424,1139534415213011077),(1425,463918596079820853),(1426,4686035998008136097852),(1428,564566552341255224669725327508),(1430,51682885410835),(1431,2941239),(1432,1121517267924459668),(1433,1148554810352132309),(1435,111225787599528250737033264),(1436,4612077878327770497053),(1438,1540287703718486023),(1440,9445746396066402181280),(1444,6936846556150277352340245801615364),(1445,633902378359595187678180262094),(1446,633902378470248625024578281678),(1447,69823657410009289765077124),(1448,66498484090639526938181777),(1449,9187478468785342161058),(1450,140204444623064),(1452,1067478469435760772),(1453,51509735027119074660946957828498800644),(1454,1585320400517718047),(1455,1148538315999994054),(1456,1531279404817883141),(1458,12987016787982040137801),(1459,2535563670948496279326199803977774),(1461,9335065929974743072916),(1462,9445872513900143747292),(1463,9445818459157327061168),(1464,53332421566493),(1466,188024743510103),(1467,1139543211977056432),(1468,51682885672980),(1469,436899747228958751),(1470,13208377720165357969481),(1472,4612122919274464075836),(1473,1585320400987488287),(1474,9445881510652964200638),(1477,1540287703718486089),(1478,1148557007496159389),(1480,8302016736648811298949),(1482,314473646385435442613838397520),(1483,1031445275377049801),(1484,1148557009912316094),(1485,9408965514402811355326),(1488,9445872506202488479932),(1489,9445818463006959935664),(1490,188031454339157),(1493,68725987041367),(1494,4612194978516762697788),(1499,169328817643540),(1501,990910679573217413),(1502,67),(1503,18790916125),(1504,1117016417478754461),(1506,9445881516150320775343),(1507,8117540287063193264262),(1508,8117540287063193264261),(1509,77077913344508114605678737),(1510,188022595969055),(1512,9445881521099398504670),(1515,9445881516150522241214),(1517,9445872506201683009693),(1518,67704531880377345194516553),(1521,631425893818038048723517841570),(1524,9076770979996205965462),(1526,140754200305879),(1532,1121515617112555606),(1533,8449622214436684669076),(1534,140204444491992),(1537,72846082639509208333557920),(1538,423372453188984858),(1539,9335174015816043831444),(1541,136905372737751),(1547,18791079953),(1548,633902378359608698477062373582),(1549,77380661434359820211380431),(1552,5192918373956085552022920585994445),(1555,990910679572783251),(1557,8449581680389965119635),(1559,12101532537847171063878),(1562,1153061706366836926),(1564,9445872495206566863053),(1567,193529012559952),(1571,1153054011597381808),(1572,1148557009375502524),(1575,534855084371945943980223676552),(1576,1585320401323089951),(1577,4990042282019735149658621567631494),(1579,17249050865),(1581,1148557009375502556),(1582,9335065929974743187652),(1584,71637267500358471861739718),(1585,18791178293),(1586,227055460081702),(1588,72544035579977143990100055),(1592,58488567378209363114513462012817031212),(1593,1153058410315129045),(1596,4686036005155297280092),(1598,227055460081726),(1599,1585320400450560031),(1600,15385147558008279416877),(1601,479136350120297425260986009463997570859052),(1602,572004987136548895),(1604,1031442526463664276),(1608,1153060606586691772),(1609,262474119257666047147497807878),(1611,631425591254550762235765325996),(1612,309519165997544756919495245870),(1613,1400689311288639550),(1614,8449599694789079015572),(1618,9298240002969432629444),(1620,11363649242107861958661),(1622,633901772789732092961577214100),(1623,37783433354946639397535773),(1624,9445746396616225054880),(1625,77380144799410671918325920),(1626,563003285440004149),(1629,1531274456545263635),(1630,116558701961237),(1631,1396277519539650566),(1632,122610379243724),(1633,5192910949640395843681501287448736),(1634,108202919607636519910301769),(1635,8892344070555641061533),(1636,18858000422),(1638,153936526999559),(1639,77380144799411770892746909),(1640,1139534415213011140),(1643,129661205255272507137081364),(1645,2576128491667288936085707345477676),(1646,1022438075987951764),(1647,193520556818509),(1648,1139547611097399511),(1650,30830043577577798159613956),(1653,2150173130585465956269840052797468),(1654,4503229787095005882048728666259588),(1656,119687567288493311217205314),(1657,1153058410315030729),(1661,51682885140499),(1664,29140413874196),(1665,3557064723),(1666,69521204585161854402232454),(1669,53332153114677),(1673,51682885673013),(1677,1139529467276009619),(1679,10367565622565296332870),(1682,1540300898059345990),(1685,1711436585125765173),(1686,14093884498193834369118),(1688,32040297616812779986280454),(1689,9408911458013143376062),(1690,8302025743299115630788),(1691,9187491975735597891741),(1692,13208422760010325221414),(1693,7969898772232433369169),(1694,2891796),(1696,53332622835732),(1697,114859316620751259287593005),(1699,1153061707239112815),(1700,12138466567739165966416),(1701,436896997979709460),(1705,9187469457737461080260),(1706,1139532215585603741),(1707,1117016417478811854),(1709,136902620815432),(1710,9445881502405955821775),(1711,14093884496544566591535),(1712,77380661380305079072579744),(1713,9408979015305954599074),(1714,139654620438559),(1716,136345952182359),(1717,136354475008087),(1718,136347965448279),(1719,1824030971037630470),(1720,1117016417277452433),(1721,13614192579538177417286),(1723,2292174757820739162940198124306436),(1725,5192925800084979504328948749828302),(1726,66498779238544706290983045),(1729,508963389251969103),(1730,563003285440184340),(1732,9408956502806651158732),(1733,1139534415615606868),(1734,1085493418036633764),(1735,1148554259522642124),(1738,1121517267924459716),(1740,76473819441644812828483746),(1742,77077839584549018143350918),(1743,1139547059999383758),(1744,51682885574663),(1745,623994324093756131316914692244),(1746,135805055565988),(1747,1148557008301678808),(1748,2535563671855448907461402672087084),(1750,767560909431238123600568746014),(1751,1585403414786572375),(1753,58032018424231500217729044),(1754,77380144799408472895103136),(1756,50583374045237),(1758,5704745013),(1760,1139547060267884750),(1761,463918595878305799),(1763,14905446626656480772125),(1765,1031439227391869092),(1768,12818227220),(1769,1031444175731146949),(1770,7637744768020833730696),(1772,114860570999345522154332230),(1773,53332153065545),(1774,3355754504),(1775,56629748187143),(1777,252559717614706628177313185796),(1779,72846304058987637320040653),(1782,995412629462950021),(1784,75264524615086170844102863),(1788,1139547611097391305),(1790,1139547611433017560),(1794,508963937397014545),(1799,633883637795466583818462560413),(1800,1148554810352132297),(1801,53332488618004),(1802,8449626716386238996613),(1803,1765581485077053446),(1804,9408965510005369061569),(1806,1788082988593463314),(1807,1121518367436087494),(1810,1585336894332993567),(1812,8449599694788474675347),(1813,17614238573113873849913672600012554271),(1814,77380661402831324217852123),(1815,8449599695888791535749),(1816,77078356160951921304895650),(1818,139652204519508),(1819,153935184896008),(1822,8449599694786327117957),(1828,1031448024424554697),(1834,9298240002969432727748),(1836,9445881510652762874046),(1838,117108525670534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x316c2e183770065 0x159442887130cda 0xce0038425056e 0x251a03ec3cd00f9) (w 0x35e303898d041e 0x25ec0038429026d 0x38e00383d905ea 0x4ee00383d914f9)) (q (w 0x175209bc1371109 0x29343b782c90d92 0x315c56a415189be 0x137c3b786b10bb2) (w 0xcc05e890d0956 0x50c1cd87ed0bc6 0x1d6c6cf84930a26 0x109446f82b70aca))) (q (q (w 0x1c20d842911a2 0x3622019c45101c6 0x19ec5898661087e 0x12ac4a34171923e) (w 0x22140b8890d0c0e 0x146c2f185530ad2 0x2c5c6d28d8d1426 0x234421288df056e)) (q (w 0xcc48584510836 0x35ba0b8c0070852 0x54c4998b3d1a06 0x1d8c0dd82750dd6) (w 0x2634121824703da 0x2c9406b84df1482 0x50c47c88990b62 0xd5c58e84ab0c0e)))) (q (q (q (w 0x67406b41538f1e 0x11fc2488b1d02a6 0x181c2558a2d0fda 0x1fb206bc451121a) (w 0x54e485847f032e 0x34e24d80d31095 0x1e3c40981ed1095 0x19ec0a980d30922)) (q (w 0x234421288df01ae 0xcc48580e30836 0x25ec0b880070852 0xce00383d905ea) (w 0x27ea069cd6911a1 0x7cc68040d78d0e 0x1f464e80b302a7 0x38c019814316de))) (q (q (w 0x1f609d81ed029e 0x5c6486879f100d 0x106c468807d0cf6 0x212c00384290276) (w 0x198203ec0070852 0x10a4425417f923e 0x55c6644195800e 0x22540bb819d81d6)) (q (w 0x9243f68e2901a2 0x4ec0f681f3078e 0x10a43ad890b01c6 0x284c66e80b3000e) (w 0x65401982b700fa 0xce0668c2a800f 0x1f6499896b1361 0x322446884ad02a1))))) (q (q (q (q (w 0x237c22882b7019a 0x2c3c62840e3890e 0x237c2288c8911a2 0x34444a413b890e) (w 0x15c071813b02a3 0x6561cb8d4a81c7 0x68e0718e2902a1 0x45c0d0802f1425)) (q (w 0x38c71481a319ba 0xcc419383e7056e 0x4ec1f9402f900e 0xc540198151056e) (w 0xbe02b8807005e 0x5a2071c0cd02a1 0x226c08e806505b6 0x284c289802b06a6))) (q (q (w 0xadc64e8cdd0092 0x544017834b1c52 0xae017834b1c52 0x322446884ad106d) (w 0x24141cb880700ae 0x237c09587d3000e 0x38c442802b025e 0x201c0ca85388057)) (q (w 0x241401587ed017a 0x87c07a402f800e 0xbe017813681c7 0xd4438c8be91981) (w 0x2e5c15b813f1b4a 0x28c0b9841b0796 0x3224014884b112a 0x2252017c02f11a2)))) (q (q (q (w 0x2dac1ea40298052 0x109415b802917f6 0xa601788df000e 0x2f40c386c71c6d) (w 0xfac22880570492 0x1fb41e78c5d1216 0xadc01482eb0056 0xa601788df084a)) (q (w 0xae47984ff1ca9 0xbe255858118f1 0x1094724806f0641 0x28e01482b711be) (w 0x242c051823b026d 0x242c6b48b8081eb 0xd2c21e88d10146 0x3d622880f50fda))) (q (q (w 0x201c09dcbcd1045 0xadc51584ff11e6 0x24cc3b786c911f2 0x10f44688daf0ec6) (w 0x278209fc0070146 0x4fc2ad86270b9e 0x23446d787651286 0x1fb41a58491087a)) (q (w 0x1c48280f50492 0x114409b890b0146 0x4fe16f831c81eb 0x23cc01788d10836) (w 0x241415b8a2b09fe 0x114448580a30052 0x1c1a580f5121a 0x27cc696402f8922)))))) (q (q (q (q (q (w 0x281c3d6896b0056 0x3d4486802f0fda 0x4dc0038905056e 0xfe2015c90b0146) (w 0x242c6b489470b9e 0x38f4425402f8592 0x1fb4714871101a2 0x154c174802f08ce)) (q (w 0x13fc51585130122 0x242c0038029056e 0x28c0158b9711a2 0x1dac3b686a4805f) (w 0xe442540918d8e 0x1c01d889b01a2 0x35da01cc02b1c52 0x24ac49386a9003a))) (q (q (w 0x28ec5bd401d895a 0x24207ac4630ab6 0x2932048ca47167a 0x242c16b803911aa) (w 0x201c256802f11e6 0xac5cb88d10146 0x352c1bf831a8073 0x7434e82c90182)) (q (w 0x1edc07a87310072 0xa447c88990122 0x360c5d584ad026e 0x1c482890b100e) (w 0x28c0158b9711a2 0x4dc596802f11e6 0x23440518807095a 0x3d200ec02b172e)))) (q (q (q (w 0xae2568cdf128a 0x3502017c0c1124d 0xbc164831b06fe 0x4dc05180c10052) (w 0xe63768920805f 0xbe0518d69005d 0x124c16f82c1189d 0x32245cb841b1b3e)) (q (w 0xadc00d802f11a2 0x6e00e81370052 0x2e5c20d813f1b3d 0xbe00e8029056e) (w 0x2461648d691499 0x114404880290635 0xa6051802f11a2 0x2f4014837f1c25))) (q (q (w 0x28c22884930fda 0x26c2014c01d026e 0x2464b589330956 0xadc58b8e1500a9) (w 0xdfc1d3848b1096 0x28c54384e30fa6 0x1d8c00e8007120a 0x2cc23a8cdd0866)) (q (w 0x3ac6288b831b06 0x124c7148807095a 0x226415b83d9020a 0x2414051861f11f2) (w 0x7406588f3000e 0x1d8c35f802f11a2 0x2efc3f64055826e 0x15635f813700aa))))) (q (q (q (q (w 0x1f6255858100f9 0xe2c64e80b31a95 0x3e41fd828f077a 0x2ec40384ad125a) (w 0x28c00d88f90052 0x32c4798007120a 0x24cc01788d1003a 0x2f5a00dc13700aa)) (q (w 0x12445a840298cf2 0x15603784ec805f 0x16ca051c5f10395 0xf4417840bb8706) (w 0x3d62fa8421022a 0x232208ac1af1a71 0x179420684ed1842 0x2419880f4826f))) (q (q (w 0x19bc6d3805481eb 0x122a02ac41f0996 0x1f3c03584890b3e 0x37e4486405580aa) (w 0x4c00689d080d7 0x2ae43428017066a 0xebc03585f90996 0x36344841f12a2)) (q (w 0x2434009c0110049 0x3402a801785ea 0x36344841f12a2 0x12144f882851245) (w 0x10ac6d3806f1076 0xa62012c2f50022 0xc142ef83cf02d6 0x1e3c61c8917136e)))) (q (q (q (w 0x358c5768da704e6 0x27c42128b8d04aa 0x1a244348829090a 0x43452e40558c22) (w 0x3400b8055004a 0x1794273840c801b 0x5e31f86450bb6 0x107c1a683a31335)) (q (w 0xe8c00a8c60804b 0x87a02ac571083e 0x1a400c80b101b6 0xc8400a800d0c8e) (w 0x25442f386150202 0x1024566812f069a 0x12242768055080e 0x1ae34483a3083e))) (q (q (w 0x86429d8b2f1295 0x201c47588f304da 0x44035825703e6 0x15ac04f8571001a) (w 0x154012848905ea 0x254404240258442 0xd202ac689083e 0x1afc4cf89370802)) (q (w 0xa7402b80e70d82 0x87c65e8317063e 0xd4036831e806b 0x114406c8019001e) (w 0x169423c88cb025e 0x15416f8399082a 0x343238689004a 0x5a007c41f002a))))))) (q (q (q (q (q (q (w 0x1a2416f85a5050a 0x191200bc00f083e 0x1542448acd050a 0x1a2420f800f002e) (w 0x21a2007c00d0c8e 0x4e17a800f0026 0x3da00bc1ed15b5 0x14ec2c68b95071e)) (q (w 0x1f4c479826d180a 0x23e440387ed11d6 0x154c2bc818f016a 0x7cc0068bbd1742) (w 0x12841ab801101c6 0x32c4098812f06e2 0x1e8c30282f5013e 0xc9c4338377002e))) (q (q (w 0x4c21284850d12 0x73c0ab89fe8023 0x4411f827d15da 0x1e8c0598615137a) (w 0xc9c07181f30f4a 0x2c21283791962 0x12144338377002e 0x2c0ba86890026)) (q (w 0x12143448cb1025e 0x460718013084a 0x5e2128e490571 0x1a240df806f1af5) (w 0x1df200cc425090a 0x239c65984d70c26 0x1a2400880170032 0x1214007800d0c8e)))) (q (q (q (w 0x3611080e30026 0x882007c23f078d 0x86c0ab81cf03ae 0x24f435f8263126e) (w 0x2c008c18d01d6 0x2e8432085730c2a 0x7cc1bc8377001e 0x42009c689090a)) (q (w 0x2e8432085730c2a 0x2c24281f30d12 0x2bb40ce81ce8023 0x7cc008827d050e) (w 0x13b41b7836d0016 0x1a242428cb10026 0x3c32040118166 0x2cc00882930bca))) (q (q (w 0x1a242428327001a 0xfb42f2877c8023 0x1a242428cb10022 0x9cc57689f08023) (w 0x20a4403826d121a 0x109c0978313127a 0x30d427940138022 0x134c4868263099a)) (q (w 0x12143f6880710be 0x4c00884270d12 0x5e0b888d08027 0x109c20c8013171a) (w 0x2e2c46840118022 0x8941104013915e 0x9631c88068033 0x374442a40359182))))) (q (q (q (q (w 0x201c31c890d00ab 0x21a446084c9018a 0x4600c80110d12 0x246058d5b14e1) (w 0x3408688a5115e 0x356c0cf8a7080d7 0x228a036c8af0012 0x1ae006806d00d6)) (q (w 0x24144798d990441 0x6242a0853d0c7a 0xae43c788eb16b2 0x10642d789511052) (w 0x1a242428cd11642 0x1e3c004875680db 0x96012890c810b 0x3d430988f317a2))) (q (q (w 0x14f41878085098a 0x44035806d0d12 0x2c60f68b77001a 0x88205acc0b11d5) (w 0xb0a058c0b50162 0x35c3098b77057e 0x20a46e0863d0c92 0x1a240588c0b0aca)) (q (w 0x34008806b00da 0x23cc6b180248163 0x23046e089050a7e 0x34008806b00da) (w 0x29c2012c0b10016 0x94036c009044a 0x1b2012c00d0162 0x32c479406d801a)))) (q (q (q (w 0x2414468853f0163 0x1b6012806b00da 0x1a244348dc10de9 0x14f405840b58032) (w 0x2d411288d111d6 0x44035802500da 0x363c5e240258442 0x20a4344891f10a2)) (q (w 0x21a441486e302e2 0x362c1268221044a 0x1ae0d28011021a 0x1a24265891f10a9) (w 0x1b401a890c80db 0x20a40088dc1049a 0x2ddc3c7406d80d6 0x1064371895103be))) (q (q (w 0x1a244148dc100da 0x1ac605806b0022 0xd9c213801680d7 0x1a2424289f11922) (w 0xa1415c89be80db 0x2772058c689084e 0x97411f81f30626 0x1ac195806d0162)) (q (w 0x16ca036c00d0022 0x19941bf857f1ae6 0x201a058cd8f09e6 0x35e48680b590be) (w 0x2414142827b0162 0x1fb447988af059e 0x6940658025001a 0x190431e85530d5e)))))) (q (q (q (q (q (w 0x44036848b0c26 0x640358689090a 0x254415c826080d7 0x34344806b0832) (w 0x18e4486406b8022 0x132c02a406d9182 0x1ac46080c50d12 0x2fb4035880700da)) (q (w 0x4340d240558d12 0x17c4412406d80aa 0x21a446286bf0c22 0x1f8c1b1879f177e) (w 0xb3c012868904ba 0x22d400688a3008a 0x3602a806b00da 0x3471a89871181))) (q (q (w 0x1540368d8b116a 0x36071801100d6 0x269a008c5710915 0x12141b386411922) (w 0x16ac09a8640804b 0x9944b040458c22 0x25ac0dc821680ab 0x882035c26b126e)) (q (w 0x31fc715406d8296 0x60411040b198e2 0x117c18740db8996 0x39e28e80091216) (w 0x3de2998d9d0a6d 0x125a080c2e507ed 0x277209ac3270662 0x3964716413f818a)))) (q (q (q (w 0x8820a5c5f902ba 0x534110415182c6 0x58e4de8220829b 0x235a00dc01b11d5) (w 0x1ef431e416997ba 0x2164d9808482d7 0x5c612484670c5d 0x207c57383690b91)) (q (w 0x5ce33d870b0b26 0x134439a85e31c31 0x19ec48f828a82eb 0x61e64d89608303) (w 0x122a0c4c53f11e5 0x8820cac4cf09a2 0x124c656417782ee 0x12e025808c833b))) (q (q (w 0x27aa046c6750385 0x19e46b0419f8bf2 0x68e51880c28343 0x2b2a0d2c3271bcd) (w 0x17dc60d41af884a 0x6e62fc823c8363 0x59a0b0c3ad02c1 0x2460c4167883e)) (q (w 0x6fe3088be28377 0x15320e1c5450791 0x4b40b241c98a86 0x3de2fb80f682cb) (w 0xa9a0a5c91f0295 0x176c09b41cb8bda 0x73e0f18220826f 0x8820ebc1e50441))))) (q (q (q (q (w 0x7b411041dd83d6 0x78e0f7822083bf 0x8820edc1db0441 0x19c11041d983b2) (w 0x18e031822080cf 0x882032c0650441 0x53c110415f82be 0x1a60348220829f)) (q (w 0x7960f1812d15c9 0x104167875319c9 0x3b400f820a83d7 0x32ec333401f8182) (w 0x37e443940b98172 0x27c2fe888710ee 0x31c4ef8b6083db 0x1dbc1ad40c783e6))) (q (q (w 0x91440685cf12d6 0x2af415486bf0d92 0x1f34631813f127e 0x63205fc0bf03e6) (w 0x13820f7c1d703b6 0xaf428d41f1870a 0xf2c69a41f98ace 0x77c34885ca8407)) (q (w 0xf3c0978116841b 0x2cc05e83f10fda 0x144c2b884fd0906 0xaf427f8517029a) (w 0x54c213832b034a 0x13fc28b814d0286 0x221208bc0e1057a 0x24141d48567041a)))) (q (q (q (w 0x109445781170312 0x15fc0bf414d884e 0x20a42878cc5121a 0x1ac405989c082a7) (w 0x177446881530f12 0x3920bfc4f90bc6 0x23cc33e890d1ada 0x1f4c2ab8a2681cb)) (q (w 0x1b4072817e834b 0xc9c536851b19ba 0x2344479814d0656 0x22bc24182bd0406) (w 0xd241068905084a 0x1ca20bfc42706a6 0x1ec3e98557072a 0x22ba03dc0b3115e))) (q (q (w 0x128400941a5834a 0x291c0d2813109e6 0x3940a987870e56 0x177427c8cdd00f6) (w 0x5fc0a185190e2e 0xd4c1a4820d120a 0x234447982cf029a 0x22bc24182bd0406)) (q (w 0x1fb203dc427084a 0x2cc06680e5827a 0x1c4448583cf07e2 0xd5403380630ae2) (w 0x4c40ee83ab013a 0x4f62138483057a 0x12842bf891f1a65 0x285c1ff8a19121a)))))))) (q (q (q (q (q (q (q (w 0x201c49982cf1052 0x24320bfc8f302a7 0x177427c8b4b0a1e 0x146438b84eb09d2) (w 0x5fc2ba806d06aa 0x16c40d287230f02 0x22bc47982cf064e 0xea42b3820c82ff)) (q (w 0xd5403d80e2841b 0x5fa03dc2bd0906 0xcac03d8d710692 0xaf410188d1029a) (w 0x83448284250906 0x54c391407b884e 0x22bc47982cf034a 0xf3c06783f082a7))) (q (q (w 0x27403380630e22 0x54c09881dd027a 0xd1c2b884fd0aea 0x1094106890500f6) (w 0xaf410188d1029a 0x24a203dc4270906 0x109c44240cf8942 0x160c05d407b80f6)) (q (w 0x27402180988177 0x1ee08b807a8087 0x11c40e9855b0711 0x1bb4350875d0dde) (w 0x386070887c822f 0x21aa09ecded1791 0x10f409e8b5f08fe 0x1a40328710829b)))) (q (q (q (w 0x54e52588de80cb 0x5fe24882bd07e5 0x53e27f814f14ed 0x2d6a101cbbb0581) (w 0x50c0bb420d8786 0x84e351826e841f 0x142a0fac24303e9 0x18b210bc561028a)) (q (w 0x1ddc4a1850b040a 0x1722102c5d30b9e 0x258a10fc5991aba 0x6fc11c84cf0022) (w 0x9441504011947a 0x1e8c4b18641069a 0x100a0dfc61104aa 0x13243d841b18362))) (q (q (w 0x89600688748443 0x75e2b481d70b95 0x17e426589ab18a5 0x25e20c8096844f) (w 0x18642d081cf0319 0x8a633186650516 0x16840c6806d0d55 0x396433286190916)) (q (w 0x8b627f800b0cc6 0x1e143328373044d 0x8ce26583cb0832 0x7ae07c81eb07fd) (w 0x8ee49c8b850915 0x122a11ec12f199d 0x132c01486630c2e 0x4bc70740298bf2))))) (q (q (q (q (w 0x26a41cf848a84a3 0x164c2a481df0d7a 0x2d046da848a84ab 0x1ba12bc41912fe) (w 0x109427a84f108ee 0x96c266815484b7 0xd442454155835e 0x107c2d2856f09ee)) (q (w 0x7a41408028835f 0xa600584cb02ba 0x15bc222837709ad 0x66a0f4cc0309ea) (w 0x22424541938326 0x10e021809b00f2 0x10c1d583a10915 0x2262b5848a8087))) (q (q (w 0x198c145861902c5 0x118c3128afa8137 0xe145ae416388aa 0x48425380fa8337) (w 0x7740bb41218252 0xa601481668253 0x73212dc21716b5 0x134299853705da)) (q (w 0xf4c0858298809b 0xb940808adf1722 0x122a080c41f07ae 0x5d424541cd8752) (w 0x1fe2c9867b00fe 0x19c30b80fd01b9 0x1dc04a848b023a 0x1fa04ac47b0756)))) (q (q (q (w 0x77c33d85931352 0xc3407c8ce480ff 0x90c53340dd84d2 0x18c033871081fb) (w 0x19e3cc816280c7 0x8da0b1c6711699 0x2ac0e241758256 0x9c41b985ef082e)) (q (w 0x19c44ae8a250a02 0xf2c2fc8611147a 0x19c40d840ab8016 0x278c58641b18016) (w 0x106c09e814d06ca 0x38ba0e2c00b087a 0x7bc10f40d181a2 0x89c2cc865f0c32))) (q (q (w 0x17e420c80150796 0x36a0f7c00b0cf2 0x58a06dc1ef0016 0x19f444f40ab8156) (w 0x4428081be82c7 0x214424786710362 0x6fe00583cb0bf2 0xb020f7cdd315fd)) (q (w 0x1a41a283ed0886 0x2c0418e83170216 0xacc20d83cb05ca 0x2be424540698016) (w 0x172c2e285e30b3a 0x38c442888708217 0x22ba10fc00b0bf2 0x23cc0c4853b0036)))))) (q (q (q (q (q (w 0x28c2678088844f 0x2260058ab912e2 0x65402285770461 0x25c405189870cd6) (w 0x22400585f50012 0x10ec507878e808b 0x106c4668897029a 0x1a52118c00b0796)) (q (w 0x17d467982b3032a 0x19ac4dc8194846f 0x5ac00586110146 0x10741e586110cd6) (w 0x1a2c4a080f48147 0x4dc0dd40f5839a 0x132c276806f1aba 0x10840048675011a))) (q (q (w 0x13b46f880f4811b 0x108433a84cb011a 0x3d66fe8a5e811b 0x375402180750e21) (w 0x122a021c063025a 0x35c4021809d00f2 0xfb2021c063025a 0xa0c3fb409d8406)) (q (w 0x21e409bc887025b 0x5ac34685ae82d7 0x230c15d88b682d7 0x221a0b5cce102d6) (w 0x640cac87908be 0x18020b5cce102d6 0x5ae0b5841d0032 0x42a0ddc19510e9)))) (q (q (q (w 0x1fda085cb6d0aca 0x21f40e6c58103f6 0x6400488791106 0x91c4e4416b82d6) (w 0x1b5a0facbb703ea 0x36f443a42038112 0x1144c380a3047e 0x114400c82031112)) (q (w 0x18942b686c0808b 0x21cc29e83c701d6 0x374c245887b0566 0x133c268829d0166) (w 0x6ec5a98d951662 0x1144444888710fa 0x1b12051c00b0012 0xf1c075824300ce))) (q (q (w 0x11400c80a280cf 0x9b40c3404582d6 0x1abc30288070966 0xbec3b740a3910a) (w 0x241445783911c4a 0x183c477416b900e 0x1c040c3858913b2 0x7cc200826d03f6)) (q (w 0x12cc0b58a350166 0x187c47c8451100e 0x28c62b8905020a 0x184c08540a391be) (w 0x315c37181df16da 0x9c158410b8016 0x2764084820882d7 0x10041368701180a))))) (q (q (q (q (w 0x12cc084c0bd03e6 0x28c3f688df100e 0x6fc3d140a3808a 0x184410f80118022) (w 0x1144051890d1332 0x2c30f8045110a 0x24dc0bd8aa88147 0x4fc36086bf13b2)) (q (w 0x5ee47c81f318c6 0x28c46084610c3e 0x201a051c04511be 0x28c0c3c90b0506) (w 0x288a0ddc04511be 0x6fe45787d30aae 0x35f2101c41b1791 0x155c570812b001e))) (q (q (w 0x1044164830700b2 0x114c17a889901b2 0x1284258832501a2 0x22bc1c8889911f2) (w 0x3e40389050406 0xd7c0e9808f037d 0x28dc35089c90dde 0x1e646958b370366)) (q (w 0x1d943b487771286 0x22140078aa709c6 0x1154231889911f2 0x23ac2aa81bb121a) (w 0x22bc22989050722 0x119c3f680d10406 0x28c485845f1182 0x3e228804511be)))) (q (q (q (w 0xac40b580c10415 0x40418072811f 0x1f1c181853f05ba 0x276435c86ad011e) (w 0x155c60b86c10d8a 0x60f982f50fa6 0x1b0458a89d9011d 0x268a039c75300ba)) (q (w 0x3ac12386c10292 0x2c5402c8ae1078e 0x1ce0f980730562 0x1e453686170061) (w 0x5d404c806309fa 0x13fc39a804d076e 0x4ac0ee8073044e 0x242c44c83f50002))) (q (q (w 0x201c48285f90fda 0x140c17a86b711be 0x1b6c38a871d1182 0x1ba419286bb0e62) (w 0x226447c84a10962 0x237c4828391100e 0x20407981228003 0x1e3c0ba8617089e)) (q (w 0xc9415e835710e2 0x2cc0ee8ae115fe 0x3ac3e9805700b2 0x1b2436a8c1701de) (w 0x23e400084e30ede 0x23041e587ed1132 0x24141c882f5100e 0x6cc058400191be))))))) (q (q (q (q (q (q (w 0x350c6958b370b66 0x27644a187990ede 0xe4436086c50d92 0x34ac07d40318aaa) (w 0x20436a89430246 0x66c0ba876f0eca 0xc9436683570962 0x2dc0ee8ae1000a)) (q (w 0x3ac3e9805700b2 0x2b40188c1701de 0x447584530aaa 0x1fb444c88f905ea) (w 0x7cc46f890b120a 0xdfc0334001900e 0x225405982070632 0x283c15988f3044e))) (q (q (w 0x23ac3c780690306 0x106c0e2843d029a 0x114400088af003a 0x241422a84631132) (w 0x1fb40dd890d001e 0x242c22f88c108ce 0x11444288df0146 0x1dc1dc40018016)) (q (w 0x17140d581f906da 0x9642b4806d03ae 0x43c0c0400583be 0x196c2f5824f031a) (w 0x26a40f78a6d0b36 0x21c426784d10ace 0x8c4002815d123e 0x1600581df0cf6)))) (q (q (q (w 0x24f412182691391 0x3e1928ae1078e 0x4943c7804b0895 0x4ac0b0804f11b6) (w 0xc1c02b805f0aae 0x3c1ab8381059a 0x63c12c81f31bbe 0x77c33d889911f2)) (q (w 0x201c03f88f3115e 0x2b8412383c68063 0x155a007c325001e 0xc1a033c05702c2) (w 0x377c00782cd0702 0x574438806703e6 0x118c44c88f90062 0x23ac29e880708aa))) (q (q (w 0x1fb411888af000a 0x242c22f88c108ce 0x23cc22888df0146 0x6ec486800100fe) (w 0x60058045110a 0x16479816d100d 0x11445dd809d169e 0x11b446084190796)) (q (w 0x2214006890b0fda 0x22a018c00b0002 0x201a022c4c50992 0x1fb401884a10212) (w 0x17ec0024031920a 0x24141f68e5d00a6 0x1144002c4190796 0x14e442800d1216))))) (q (q (q (q (w 0x1ce2508913100d 0x2214006890b00a6 0x1e636c847280a7 0x27643e28d5f03e9) (w 0x9b426087010e12 0x201c30389130802 0x314482889911f2 0x14c460846908b2)) (q (w 0x2214006890b121a 0xc6000890d0062 0xf2c20c809d1205 0x11443f6846d1182) (w 0x4442800d1216 0x1ca4166800e80a7 0x201c2ab81f31bbe 0x23cc0cf81891ae2))) (q (q (w 0x34485889911f2 0x59c457837f120a 0xd0c6e540818cfa 0x1b402680950776) (w 0x8b448f81cf04b2 0x132c04084ff0e6a 0x31433e812f02ce 0x13600585f91182)) (q (w 0x52c02582590129 0xe840cf8e590896 0x1f4c16481dd1ae2 0x29143928ad90602) (w 0x13447584530546 0x2304062845908d2 0x13c41bf88af0832 0x14c09789f502ce)))) (q (q (q (w 0x114401884cb0cfa 0x4442800d1216 0x33b2018c00b120a 0x2eec1f6809d060a) (w 0x1064110800b0796 0x11443f6846d1182 0x4348800d1216 0xd2025c031110a)) (q (w 0x1a44025812f04ae 0xbd401888850002 0x242c4868073121a 0x1360008885001a) (w 0x5f4460858b04a1 0x132c0ae80db0096 0x434882f5009a 0x2c018888503be))) (q (q (w 0x13dc23682148097 0x5420f83af1182 0x1a44006890b08a2 0x13402588ae809b) (w 0xc600088850062 0x17d407a404b8032 0x13600080310842 0x234029c16f1111)) (q (w 0x1144441800910fa 0x4018804b009a 0x1fdc2d78404809b 0x134345804b1112) (w 0x11440008031011a 0xc605a87ec8003 0xc40058d631219 0x2fc1e08abc8097)))))) (q (q (q (q (q (w 0x2f469e404d817a 0x15545cb88ea80e7 0x1ee45328171115e 0x32d435887651182) (w 0x9244b780818382 0x40f9804b1216 0x1fb405e88df120a 0x16040fd88068097)) (q (w 0x266430880108107 0x24144608083121a 0x46005861f11e6 0x24dc5ad80271551) (w 0x1afc1e1824513b2 0x2af409f87cd0d82 0x22445df826904ca 0x7cc008808b900e))) (q (q (w 0x2f444c88f90002 0x12c3f688df11e6 0x40408bb68023 0x2722025c249017a) (w 0x1e645be8761022a 0x1824305855d0f02 0x29643b187690b9a 0xe445328bad145e)) (q (w 0x20644c88f9115e 0x44485804b1209 0x2aa008c7ed11be 0x20c486404b89a2) (w 0x8e448288f30096 0x40f9808a8097 0x23cc05e889911f2 0x1fb446f804b1182)))) (q (q (q (w 0x6c406b404b8022 0x23ac07f88ae8117 0x191c039804d14ca 0x241444c88f90002) (w 0x1dbc2508c82809b 0x1b244ae83c1048a 0x9a41328abd027e 0x201c4488c6304c6)) (q (w 0x40f9804d121a 0x2f4482889911f2 0x22c46081350bf6 0x443f688df0096) (w 0x22bc2aa801a8097 0x1d943dc8a6502e2 0x2f45db87af0d62 0x12c24c890b0492))) (q (q (w 0x237c00087ed0022 0x20c4794011920a 0x237c5c6890d120a 0x12e38484948037) (w 0x24140008a650ede 0x1364578b8d121a 0x14406f857f03f5 0x2c041728bc7100e)) (q (w 0x124c00d804d0836 0x6e46f8b8d121a 0x230430f810502f5 0x61c00dc0110036) (w 0x56410d404d91be 0x30405b870916b6 0x90c1238e130ede 0x22bc040839114ca))))) (q (q (q (q (w 0x1460f9889911f2 0x2cc44a8d3b1c25 0x1e3c50782b313c6 0x225c0e2814d027a) (w 0x241400080510836 0x2414113800b0796 0x24dc5ad405191e6 0x1afc13483c3004e)) (q (w 0x224455e87cd0b0e 0x23e4000880718c6 0x31447981f31132 0x230465a82470486) (w 0x6c485801100a2 0x146026890d11be 0x9a410e81b70241 0x3f41bd86cb0dce))) (q (q (w 0x1b544a18c8101de 0x1d9405b87090d92 0xe445328e130ede 0x1a4438408383e6) (w 0x22bc20d8a6f029a 0x23e400088070106 0x2c08289051132 0x12c41c589c880d3)) (q (w 0x245411782690782 0x91c4038891157a 0x23040628cb50486 0x226447c800100d2) (w 0x134028890d120a 0x237c00d890b0022 0x15946238d9e8023 0x6e62b81df0216)))) (q (q (q (w 0x136152805d0fbd 0x91449b820d1579 0x1afc063826904ca 0x23ac460893d027e) (w 0x201c56a889d177e 0x17e4308870f1572 0x462b8031121a 0x1fb405e889911f2)) (q (w 0x242a028c00b03e6 0x1fb405e8051014e 0x14600888f303e6 0x14403f80311219) (w 0x98c44640318022 0x1460e3893d121a 0x46c1628075069d 0x6c0ce824d146a))) (q (q (w 0x230424986af17b6 0x315c12e80b3018a 0x315c028401b93b6 0xc400d89db100e) (w 0x280c5db401b8022 0x90c12386e680a3 0x24c08f84dc80bb 0x1f4c45785570726)) (q (w 0x10f40a6833a80d3 0x1d6005841b0462 0x23043eb80270171 0x1a40bb807500ae) (w 0x50c0ab815b03aa 0x1a84105821b0dde 0x1ae43b788db0dd6 0x9a44ec899f126e))))))))) (q (q (q (q (q (q (q (q (w 0x1afc36286c904c6 0x8fc12182470d82 0x41e380eb127a 0x77c2d8889911f2) (w 0x1fc479867b03e6 0x28ca041c283121a 0x9a40ea819100ba 0x1ae43b7896100d2)) (q (w 0x1b1436489d9126e 0x1f4c60b86c10d7e 0x21c2034c8af11f2 0x93c5e2859b1352) (w 0x2c33d81df11b6 0x21c405484108117 0x1dc027802f0206 0x4ac045891f04b2))) (q (q (w 0x1a6c34e86f100d2 0x230403a88af1bbe 0x2cc06280c1016e 0x16c444c80010106) (w 0x1fc47981f303be 0x2c4038283121a 0x242c018801111be 0x722008c8850036)) (q (w 0xf9431383c1053e 0x6e4cf894307c2 0x4486860700a1 0x344858249017a) (w 0xa0411940318022 0x2746ab80970222 0xc42fc867d1206 0x4420c83cb0fda)))) (q (q (q (w 0x2f43598bb68063 0x3243f6404f8492 0x2304008800d1216 0x11400240318062) (w 0x1bfc02587b8800b 0x44243800511d6 0x344858001120a 0x58a002c0310022)) (q (w 0x1064002890d0996 0x1e2002c0310022 0x1ac1f2805d054a 0x1b0435f89d9133e) (w 0x11630380c500a2 0x1004260877f0e01 0x11466688071226 0x242c1ef80c511f2))) (q (q (w 0x23040088885001a 0x3c2022c001115e 0x114486404b8aae 0x1164428005120a) (w 0x2a4c11f846b0135 0x1142fc84cb0cfa 0x400288c1018a 0xc4097800d1216)) (q (w 0x160058011110a 0x8fc04d82631275 0x3140f986c10266 0x5401a40318016) (w 0xd64868011000a 0x504124860500a1 0x4040b3812f0fda 0x42fc84cb0cfa))))) (q (q (q (q (w 0x31420f800d1216 0x2c00880151182 0x160028885006a 0x93a01ac00b123d) (w 0x2c19640458016 0x1d60058b1880d3 0x261203cc00b1591 0x2c545407f8016)) (q (w 0x22e0058e308107 0x5ca046c00b0301 0x2c114408f8016 0x2e00582508127) (w 0x243426580db05dd 0x2f412480510c0e 0x3448580010fda 0x7cc0028011110a))) (q (q (w 0x32a434e805c812b 0x1ac4035882b199a 0x1d2439f87090d92 0x2a4c0f982a307ca) (w 0x6a035c607018a 0x100448987010982 0x23e4303806b100e 0x2a4c12385b11132)) (q (w 0x98c46080c5115e 0x3b402b81e48037 0x234018804b00ee 0x6c48685f90996) (w 0x314549823f0516 0x25409782571182 0x1a44006890b0002 0x221400281df0022)))) (q (q (q (w 0x24343038cae8037 0x34485802903e6 0x1fb42a980151182 0x77c5d181af025e) (w 0x1400d83af0d22 0x1b0a002c011110a 0x1b0c45f4011818a 0x1b6c0a48630802b)) (q (w 0xf8405c81930bae 0x1ac44cf81330f32 0x1d943b4805905fe 0xa3415182a50ede) (w 0xe444f28a6503fa 0xa8c1e182008037 0x1b043e68abd13b2 0x6c00a402998c6))) (q (q (w 0x10740108001002b 0x314541401b800a 0x1420e801b0063 0x12e00c80048037) (w 0x8d400d805990e6 0x4361401b800a 0x1f74603887480d7 0x1403580b3017a)) (q (w 0x220c00080110096 0x142fa822b0096 0x4602584d90036 0x12e3a382c91261) (w 0x2cc1f7829d1ba6 0x29943b38a1f0d86 0x6443e853f0796 0xc4361406b8012)))))) (q (q (q (q (q (w 0x440dc800100d6 0x1ae00280090036 0x23629f854111c9 0xfbc594829d0095) (w 0x1d9c50f86c30166 0x2340dc83cb14ca 0xc400a404b8012 0x14000806b0096)) (q (w 0x1401080110036 0x25cc301401180b2 0x2443e40158bea 0x52025c0190063) (w 0x56002801b0022 0x297c00c805301c1 0x2ff40a940598042 0x4400a8059000a))) (q (q (w 0x21e2008c0050036 0x64444887d039a 0x5bc43e40158012 0x17d46fe8a5f0012) (w 0x6444480190846 0x27c0088005002a 0x84a00ac01105ea 0x92c0da8c9903e2)) (q (w 0x1ee410c821b02e2 0x182430587010eca 0x25bc50081c10d62 0x2e5c059834b0fba) (w 0x21fc5de81f31912 0x25bc4c981708037 0x387c11b83ea80b3 0x1643ee81c50696)))) (q (q (q (w 0x221c00d887b0aaa 0x10f41e5801910f2 0x26442ff86470002 0x140088423002a) (w 0xe2c157401b83e6 0x384c1e084b1004e 0x361448a87cd0b0e 0x644c1887f0fee)) (q (w 0xbd42fa85030c06 0x297a02cc0c50846 0x1fda035c4231322 0x21e402c887b0556) (w 0x2a0c035887d10fe 0x17fc00480010036 0x1400880150032 0x1400c8883177a))) (q (q (w 0x640c28ce08023 0x644448019026e 0x56605801910f2 0x6e00c812d1111) (w 0x5600280150021 0x7cc6ef804d0051 0x2240628d550fba 0x21bc44388751572)) (q (w 0xfd40f6804b0032 0xa2026cb330b62 0x377c2c387cd004e 0x21bc43981f3018a) (w 0x13400c887d10ea 0x2d52013cb330012 0x54013801917f2 0x44002800107ea))))) (q (q (q (q (w 0x470880148003 0x5c000c0050022 0xce46a48c2e800b 0x1ec3c74011867e) (w 0x8444be4015810a 0x21a45c687ed08a2 0x24b440340178002 0x5c53287631266)) (q (w 0x3447988df059e 0x2414468890b0196 0x44578885000a 0xdec1688306802f) (w 0xf1c19280b715c2 0x9e1c88ddb19e2 0x24c33285a10089 0xa62fb867d025e))) (q (q (w 0x2b8427f803b01ed 0x9c1e3832508a6 0x241447c88991bb6 0xee00088d1115e) (w 0x155401b80290fd9 0x2bd42f2801511d6 0x19f449c8b850cc6 0x55c131803b11be)) (q (w 0x17dc482821b12c2 0x5625081f311e6 0x226467584bd100d 0x3874678403791f2) (w 0x25bc05b80370077 0x1c1c4ec86c7176e 0x23e444c80150e02 0x23440f983d9115e)))) (q (q (q (w 0x155c07740158002 0x2cc08e86c700ee 0x258404382590e0e 0x4bc022c263006a) (w 0x237c026c7ed0052 0x128400a846308de 0x7aa00ac45111e6 0x31943cc86c7035a)) (q (w 0x1be437d89371266 0x1665db80870de6 0xb4418689350e8d 0x2b846ed832480d7) (w 0x2cc1f9829d00d6 0x4a2035c39100b2 0x54456087d30286 0x1bcc3888c171466))) (q (q (w 0x53c3cb8c270d7e 0x1fb4035845309fe 0x226426c84670862 0x17dc457890511f2) (w 0x44688451000a 0x1645798ae080d7 0xb2c1c1875d07fe 0x22641f18ceb08e2)) (q (w 0x16600088d111f2 0x145409782bd1b45 0x2cc0a187ed0a2e 0x1bcc5db8a3312de) (w 0x16422984ff0f2e 0x2414468806b11be 0x17dc30f8001115e 0x7cc1ec8451000a))))))) (q (q (q (q (q (q (w 0x2dd2035c017110a 0x1eb43838629148e 0x8ec1318c7d12c2 0xcfc23188df0cfa) (w 0x1400a806b066e 0x23444798017110a 0x7cc6d640158002 0x1b1c001803a80d7)) (q (w 0x118c256806b0e0e 0x45a001c2470486 0x38142d985b90366 0x14541f481a68077) (w 0x114c27f806d194a 0x1c143cc806d8076 0xcf4131803512c2 0x241447c80370126))) (q (q (w 0xf6422885f70c3e 0xdfc44f800111a2 0x237c33e812f014a 0xc25087ed110a) (w 0x191c46888f91132 0x447988af000a 0x18941238243047e 0xe00b80150492)) (q (w 0x1b1c523801f1691 0xde380870713b2 0x1ac1348da11a61 0x118c01b821b12c2) (w 0x216123824303e6 0x258403582690d41 0x7cc23880370eb2 0x31f43c9806c806f)))) (q (q (q (w 0x98c01a80a5113e 0xcf419c823b1b1e 0x19f40978037066e 0x1fb4001808511be) (w 0x92412182470c4a 0x234447c8899002a 0x22140028647120a 0x5c30f8001115e)) (q (w 0xe1ec845111e6 0x5fa00ac00101a5 0x2b4405988eb00f6 0x15042da4037976e) (w 0xa2c0e1813903a2 0x8fc121862500ba 0x98c0da823b006e 0x1cbc3cc896110b6))) (q (q (w 0x1d4438486b11286 0x293c1fd87550e9a 0x446888f903e6 0x19f44798647120a) (w 0x10dc46f87ed025e 0x115422d8609086a 0x22bc44280030646 0x3a2001c005002e)) (q (w 0x13c42ab84a112aa 0x1fb433e812f02ca 0x3141df846d11be 0xc460842f01ce) (w 0x187c000888511a2 0x114400288f3002e 0xde1f1804c8007 0x2e02026c07b17f5))))) (q (q (q (q (w 0xc00b88df002a 0xe1a036c00111a2 0x121c49c87ed04c6 0x1d345ba407b9aae) (w 0xa42028c7af00a2 0x1eb43d989330ef2 0x13447585550c5e 0x363c02880b30182)) (q (w 0x19f403d80370942 0x1448288f900da 0x23cc00b88af110a 0xde00088d10006) (w 0x5c01b8a891181 0x35ac46840378006 0x3744014404d8002 0x155c36380ee8053))) (q (q (w 0xd44b080770e0e 0x4741a4823b04c6 0x4bc4fa80290166 0x1284026867d090e) (w 0x1fb411f8885000a 0x37201ac0170492 0x31f4632806b0ea6 0x1d8c38486c91266)) (q (w 0x3a026c2470ede 0x368406783c50596 0x22643e9855712ae 0x446888af11f2) (w 0x1466c78337100e 0xbc06681dd0085 0x142638d8f00a2 0x3014403402f825e)))) (q (q (q (w 0x3cc1a4823b04c6 0x27d40598119023a 0x121c097802f0052 0x1345b288df0cfa) (w 0x241447c8899006a 0x22bc44280050c8e 0x23440f9800311e6 0x9243f6823f0002)) (q (w 0x2302014c017006e 0x2344014802f9b72 0x9a001c0030002 0x12a4251846316ce) (w 0x22bc29f8080804f 0xd65238dd88053 0x326438087071286 0xa4121824700d6))) (q (q (w 0x128c25484ad004e 0x14ac0ac88f91132 0x14fc00088d1059e 0x351c0084027915e) (w 0x1fb4675812f008a 0x22bc47c889907c6 0x4622888df0cfa 0xce461787270075)) (q (w 0x91c3128ceb067a 0x12f400882490486 0x23e444c8435100e 0x22bc29f82cf110a) (w 0x9c250800111a2 0x1432380170006 0x32643174011920a 0x15fc50c87ad01fa)))))) (q (q (q (q (q (w 0x121c09780450cca 0x12dc25e83e30fda 0x14ac0ac8899100e 0x14fc00088d1059e) (w 0x237c33e84a1115e 0x191c00b8003004e 0x444428005120a 0x7741dd402987b2)) (q (w 0xd201bcc350516 0x258444787070f5a 0x326419b803704c6 0x201c25b84bd0f56) (w 0x1fb4375812f014a 0x8fc1248243048e 0x237c33e80110052 0x23e444c84a1004e))) (q (q (w 0x5c44280050c8e 0x2344167852b02b2 0x22bc482853f0002 0x162008c3d90006) (w 0x18bc3148c2f0872 0x8fc5db80b70046 0x62c46f867d0516 0x98c3f681dd0256)) (q (w 0x1ab44b0896f034a 0x1d4438486b11286 0x4400987550e9a 0x5c44280051132) (w 0x23443b881f3059e 0x2414001853f0002 0x36a2008c3d9115e 0x90c12386250176)))) (q (q (q (w 0x335c2948abf0f3a 0x56400888c1018a 0x5c47c88990a56 0x14fc00088d1059e) (w 0xe45789050006 0x324c01f80411bb9 0x1a6c3848e168023 0xe1416a876f1a96)) (q (w 0x460f980110336 0x1aa401e8385001d 0x201c0088a691256 0x23e444c845508c6) (w 0x5e00088d105ea 0xac5d580111499 0x226400a8017100e 0x242c17a890511f2))) (q (q (w 0x11a008c00111a2 0x2cc3f6823b0492 0xb4212889f12f2 0x2344065890b0006) (w 0x2214002867d0002 0xe8c2c5823a802b 0x1433e800313ea 0x32c4858aef0fda)) (q (w 0x5446083bf03e6 0x5e442800111a2 0xf8449c88630e91 0x1fb400b845108f6) (w 0x230406283bf15de 0x2344065890b002a 0x1433e81f30002 0x15c1904015910a))))) (q (q (q (q (w 0xacc09787ed009e 0x5e33e8155084a 0x1bc00b8d131181 0x5425084c71b1e) (w 0x2214002801111be 0x23cc065890b0006 0x1aa008c00111a2 0x24dc3b7897d06c2)) (q (w 0x1afc364823f048a 0x237c05e80eb13ba 0x21a45c6800d0fda 0x221432388f91216) (w 0x5600088d103e6 0x3a00bcb050cd1 0x160c49240239b06 0x2b8415681e7064a))) (q (q (w 0x1dc40118017016e 0x13ec2aa845508c6 0x1dec050825a802f 0x1be437d8265126e) (w 0x25bc043805b0de6 0x1fb43e98249009e 0x4bc09880b303fe 0x19f40aa802d100e)) (q (w 0x23ac27d801711be 0x23e444c801d044e 0xbd44428647120a 0x5430f81f30a3a) (w 0xc00088d10022 0x12f40074017800a 0x23e444c880716f2 0x7cc1df8dc3018a)))) (q (q (q (w 0x11a422c800111a2 0x4400a80171182 0x2eac0114017800a 0x23e444c88070056) (w 0x44688771002a 0x39200ec51d044e 0x554016812f0166 0x241400e88df0cfa)) (q (w 0xc0088015110a 0x234400b802f000a 0x175c44040038002 0x2d6a002c9dd0d7e) (w 0x66400f852303ee 0x181c0f9821b04be 0x2eda008c9af1286 0x1afc4ec888f14c2))) (q (q (w 0x272200bc0ed0d82 0x2eac4a48247103a 0x12ac30383c701d6 0x764ad826704d6) (w 0x199c3838a471679 0x1bcc0cc86eb16b6 0x30405b80d50f5a 0x9ac255860703e6)) (q (w 0x7a200fc95b04ce 0xebc003842502aa 0x24cc5d240278d22 0x24bc5e086f31986) (w 0xa2c005823f0e42 0x2ce43f681df0d22 0xc01388c103e6 0x34485800111a2)))))))) (q (q (q (q (w 0x91c1078a328017 0x2dc5c68b5b1216 0x24340ab815900ae 0x29a449580eb0ea6) (w 0x22640f9855100aa 0xb3c40384ad11f2 0x22140ef800111a2 0x23045df87ed0006)) (q (w 0x1b24358899f0346 0x4c3aa874d0e12 0x234440384ad11e6 0x378a009c001115e) (w 0x12b449e885919f6 0xb2c231800e804f 0x1dac4968bcd09ba 0x1b7465f8707148e))) (q (q (w 0xdfc05680270d36 0x243404786bd11d6 0x22640f982831b42 0x22bc40384ad11f2) (w 0x2344065890b0a3a 0xc44281df0002 0x546b240138026 0x51a00ac00111a2)) (q (w 0x3c5ad855f0182 0x3e40ac821705a6 0x1544968abb179a 0x24cc3c08c650a42) (w 0x1b0435f8777126e 0x3e27d81f3095a 0x184102838d1329 0x2aec1fd84630abe)))) (q (q (q (w 0x24cc3c085210276 0x2dc3b680ef095a 0x182013c00f01d6 0x4ec59e8463093e) (w 0xa63b680ef095a 0x2d6c12381451465 0x1c2402a896104d2 0x1bcc3b180290eaa)) (q (w 0x3ac3b680b7004e 0x1c4758015001e 0x22640f98d0b1182 0xbd4403800311f2) (w 0x446888f30026 0x1124540893c801f 0x185c47d8e1904c6 0x1e3c2e2834b0352))) (q (w 0x164c4098c9700ea 0x1fb4003867b00d2 0xa0c0cb88c1121a 0x77c00988071a16) (w 0x32c4858003110a 0x3e00088d1001e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(1,16644964405),(2,84930839249060187473354772),(3,132506520821961),(4,2040039),(5,74961702756269818855555125),(6,16980385985),(7,16643792949),(8,312071342385323152129180850633431070657176669870530606),(11,5192774756588631198315532179898376),(12,2040001),(13,1144051202939166773),(14,2576175536713844387897585193885716),(15,2576175536713918174873880032092181),(16,16712073328),(17,1393950400152372483058350937773073040396247046),(18,633901773084934052332917293244),(21,4612194978517433819167),(24,16711680102),(25,8449581680389965193363),(28,58488323989294119294436845049558171677),(36,117112150016204),(37,2039910),(41,9371810749299968237621),(46,14610384314609596538926),(49,9799082121),(50,13490077833),(51,74962293070098424562688009),(56,9445854497301536964680),(57,23689863197),(60,9445872502354197463197),(62,15237582624166085664855),(63,9445872502353861918877),(65,9445872513898264248477),(69,9408979023553701331164),(72,1860056472475148375),(79,16107044936),(82,77379554490085665703985309),(87,140204444491977),(93,111225344855152483705151561),(97,8322211925),(103,122601385541640),(113,1581108),(124,188022797295635),(131,2150175606465101724096830399414301),(134,16979255381),(147,47525620721578902731620967330032533518),(175,11745419399),(180,69521499341205480950915145),(187,96768164659336),(197,4169428084752600719433),(202,1135030264285339733),(203,8389042205),(208,9408924968811891384480),(229,586852495510515053281622253621),(230,7084121743586463850549),(236,11879702673),(237,16174686383),(239,16174817457),(240,77078356174462719247114385),(241,16174686353),(263,96768164429861),(273,42540427933789595114946386847388500169),(274,139103322144852),(286,77380144799411770893017245),(298,9445881516150925041857),(380,229255355711541),(421,121510330744989),(428,42374274431802212877336290300319572038),(445,1787969188669833225),(462,864744460608208916),(497,4026966045),(512,170432825565215),(546,77380550699847784177729740),(562,1585329197751574557),(576,16711745608),(621,2039838),(640,15436906723),(644,12885942359),(658,103367843550001706660716583),(659,1711436585126076507),(660,391859901523525685),(662,9335174030111373131952),(680,572004986129915935),(683,136352864796681),(689,13503521126143398363182),(710,572024229797994543),(766,136902150586440),(793,6653175107998081659942345816719368),(843,1148557009912447198),(854,3481929),(856,3547445),(868,3547417),(873,3514655),(875,17047691390),(884,14942340130748496445506),(897,3137847),(900,3547447),(921,1715938534814793778),(930,37783433354950489835978772),(937,153936527269893),(952,57181517570055),(965,72846082666534654589804701),(980,14648255077280830267396),(1029,139652338819167),(1033,9445881516149314232496),(1036,571990141581910036),(1042,8377269068686499480203117646766150),(1064,1148557009375371469),(1068,51682885287956),(1072,16711385116),(1104,9335025395928628043977),(1127,8855401035659521876039),(1152,210023767433310),(1171,51682885550100),(1173,436896997308620808),(1174,1540284404713701407),(1177,3383639),(1179,3383607),(1182,4161183764),(1196,14093884491596093415511),(1205,3383679),(1208,1148557009912430812),(1210,141303955292256),(1211,1153060609405583580),(1213,119309897203784),(1216,423388948346871828),(1219,1148557009912299708),(1224,140204713124056),(1243,1013427028241260745),(1244,9445872513899338244253),(1247,5192923328738667936553635033972896),(1252,262470492037476332793191841836),(1254,1139547610023633084),(1257,9335025395928627650708),(1282,2039860),(1284,16711860310),(1286,1139547610023633044),(1294,314473646385412919117069566022),(1305,169328817643556),(1315,3514711),(1317,16711942240),(1327,16913473660),(1332,423386198426689574),(1345,16711843924),(1352,1157565308677881968),(1359,1153061699789250623),(1371,391858252256002086),(1375,3800443658184346378260),(1378,47834460635189),(1400,4685981958111478079561),(1411,210015244632123),(1413,1148557009375428796),(1425,463918596079820853),(1464,53332421566493),(1478,1148557007496159389),(1484,1148557009912316094),(1485,9408965514402811355326),(1502,67),(1503,18790916125),(1504,1117016417478754461),(1509,77077913344508114605678737),(1510,188022595969055),(1534,140204444491992),(1567,193529012559952),(1572,1148557009375502524),(1581,1148557009375502556),(1586,227055460081702),(1588,72544035579977143990100055),(1593,1153058410315129045),(1598,227055460081726),(1602,572004987136548895),(1612,309519165997544756919495245870),(1618,9298240002969432629444),(1624,9445746396616225054880),(1635,8892344070555641061533),(1643,129661205255272507137081364),(1645,2576128491667288936085707345477676),(1657,1153058410315030729),(1666,69521204585161854402232454),(1669,53332153114677),(1677,1139529467276009619),(1679,10367565622565296332870),(1682,1540300898059345990),(1686,14093884498193834369118),(1691,9187491975735597891741),(1705,9187469457737461080260),(1729,508963389251969103),(1735,1148554259522642124),(1748,2535563671855448907461402672087084),(1753,58032018424231500217729044),(1763,14905446626656480772125),(1838,117108525670534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1b1405986ad0c65 0xdfc2ab80ef002e 0x8f40528bcb0092 0xc24381a10d22) (w 0x22bc1678551121a 0x23440cb87ed025e 0x3448588070002 0x4e00788df110a)) (q (w 0x566c78067019d 0x540098ac51181 0xb3c2a8890d0006 0x23440cb87ed115e) (w 0x3448588070002 0x23cc442800f11be 0x4e001888503be 0x158c0bc81bd024d))) (q (q (w 0x194c3d486cb0f1a 0x1f143a98bcd01f2 0x1c2435f86d3148e 0x10041658c7d0e0e) (w 0x181c2a8819704da 0x147412a890d097e 0x16c400088d10026 0x242c0018691100e)) (q (w 0x221400788df001a 0x2f043c54013915e 0x2c2e488130cba 0xc1d7869103be) (w 0x3c46f8885025e 0x331c4608c85121a 0x201c00181970fda 0x34485800111a2)))) (q (q (q (w 0x4c442800f11be 0x1600280ec8007 0x1fa43f78af10fc1 0x5a4471400b8fd6) (w 0x138a006c8dd114e 0x2824255839100e6 0x249a007c0030002 0x3c47888cf017a)) (q (w 0x450484ab0012 0x4504800b0006 0x2efa007c0030012 0x22b403e80138d7e) (w 0x2c00780091152 0xc00480011412 0x22cc405818a8017 0x2400588f71212))) (q (q (w 0x2e00180011412 0x32007cd1f177d 0x240008a090016 0x31a4444400b8006) (w 0x1dbc61f8b9a801b 0x2f449e86c904c6 0x3a00ac611177e 0x62c25086970afe)) (q (w 0x5200bc2cf0a7e 0x5600b80310722 0x98c2508b9b1105 0x233c05e893d124e) (w 0x2824004801511e2 0x2c00086110006 0x14fc1678358802b 0x243f487eb002f))))) (q (q (q (q (w 0x5400180011412 0x371c1f140158016 0x86c23281590dd2 0x2dc46c189370ede) (w 0x7cc5df86bf0d92 0x22ac45488ad0fc2 0x282400480151116 0x4a00ac0030002)) (q (w 0x184433585f1104a 0x4e00488d7059e 0x4a013c0190005 0x229c46b87e70a7e) (w 0x4504801511ba 0x2e00580030012 0x3c4938a9f1279 0x65c443400f817a))) (q (q (w 0x2e00580030032 0x2c009c8610005 0x5652580028017 0xa600180011411) (w 0xe2016c4ab0dad 0x6d44b5876f1202 0x216449e86bf0d92 0xf8c5df8241048a)) (q (w 0x2284111402f817a 0xc667985db0bbe 0xc0168bbd005d 0x2c17a809f0052) (w 0x98c5cc8a5e805b 0x128405e8003127a 0x261c47e8106805f 0x137c2718451070a)))) (q (q (q (w 0x24f436481b50ede 0x8fc120824510b2 0xbc05e83e3177e 0x22fa017c003177a) (w 0x30c0178a9119e6 0x2c01680030be2 0x5400981970052 0x17c428488888017)) (q (w 0x109c4ba80190c06 0x297c01480c3044a 0x65c001800b09b2 0x18a425d8c988017) (w 0x1ee46968959160e 0x82437986b112d6 0x181c2c081f30b1a 0x1e7405d89c8802b))) (q (q (w 0x1894121824702b2 0x2adc66b846908b2 0xefc0f98abf0a52 0x4a016c53f059e) (w 0x3443c400b8016 0x3650480090032 0x221a009cb8d14bd 0x4c43c8873002e)) (q (w 0x2824005804b001a 0xc2006c0010006 0x23d443e84930d06 0x2222009c4290012) (w 0x21e44438991039a 0x3421480130032 0x30c54180030016 0x8400080031412)))))) (q (q (q (q (q (w 0x7640bb400d8006 0x17a4652401380fe 0x10a415b83211aa6 0x9408989be802f) (w 0x14440318012804b 0x13dc4dc8d370776 0x176c2ef89771962 0x1e4301811302be)) (q (w 0x12340188025139a 0x39742138d1b0d02 0xc52f800b141a 0x89452f4013801a) (w 0x28240618013001a 0xa006c0010006 0x4e01484ad09b6 0x4c013818b10e5))) (q (q (w 0x4e00180290096 0xc7468282e30695 0xadc0198065002e 0x8a00bc4290012) (w 0x1dc443f87f70056 0x1ccc29340238a76 0x15540118609078a 0x6443d81f309f6)) (q (w 0x40098bbd002e 0x2c006804b0c3e 0xc52580290006 0x4e01080028017) (w 0x14c43e400b8016 0x642138bfd0012 0x8400680030016 0x342c43a400b8006)))) (q (q (q (w 0x2c001801910f2 0xb4c50e40178052 0xefc2348da919b6 0x156c66d40218c0e) (w 0x91c01089810e8a 0x181c00a858d0486 0x9c43a4015877e 0xbe4016400b8016)) (q (w 0xefc1fe8bbd0e9a 0xc02580c5059e 0x1204006800b0052 0x2bc44440218006) (w 0x21fc437800d002a 0x21dc062800910fa 0xc00b80210032 0x6009800b0002))) (q (q (w 0x136a005c04b0005 0xa416780030aa2 0x1a34443400b8016 0xf8c3ee400d8cfe) (w 0x7841bf839c8027 0x17c3e580130106 0x21f40148001000a 0x1630880030012)) (q (w 0x21ec3ee853d001d 0xb3c5858c490926 0x17bc1b58048801f 0x76c0e585010a5a) (w 0x316c04589710b36 0x1f74249808304a6 0x3c11f8005017a 0x222442885f10c22))))) (q (q (q (q (w 0x9c43c888710fa 0x2c0048029001a 0xc00082f51506 0x2442928c64800b) (w 0x1f72005c4ab1266 0x3ac05980bd13a6 0x177c444800b0d7e 0x21d443e8cf31322)) (q (w 0x21cc4bd8879110e 0x16c400480050bfa 0xc000800d0052 0x2cc40c87f6800b) (w 0x19041f68889047e 0x644c885db0bbe 0x8942138c73090a 0x4006800514be))) (q (q (w 0x1f0c00840058006 0x291c35f86f30e12 0x349400587550e9a 0x12ac167800b8b1a) (w 0x9c43c887d10fe 0x2ef401486070012 0x6c43c400d8006 0x16c4323800d0bfa)) (q (w 0x3600280030002 0x3e3fb84ad124d 0x17451981e3041d 0x55c0ac86b10f96) (w 0x1d5402b805f06f6 0x12b4496892b14d2 0xb3c00780b70fee 0x9c43c887d10fe)))) (q (q (q (w 0x40148009177a 0x33ca007c0050006 0x21cc43a88890be2 0xc006800f0bfa) (w 0x2a006c0010b62 0x21bc16786070956 0xc004887d10fe 0x2e43c80291112)) (q (w 0x1c43d801f0039 0x21fc444800b10e6 0x21e4437887510fa 0x2400686730d1a) (w 0x1401480010006 0xb3c2a887f68017 0x10043818652801b 0x15fc3fb84bf04da))) (q (q (w 0xebc00389b7088a 0x2224303800d10e6 0x109c6398bfd0bbe 0x1a2c013887510fa) (w 0x24002861f0016 0x1600180010052 0x4340ca8db310f1 0xa4003c0c5077e)) (q (w 0x1c2005c005004e 0x321444485f11646 0x2443e80290fee 0x2c00280270006) (w 0x1a2c34680068013 0x400180050012 0xe07180018052 0x2212000c0011409))))))) (q (w 0x10006 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h16 h20 h27 h28 h32 h44 h58 h59 h64 h79 h92 h116 h122 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3973 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1282 u91 91),(R (R Z2196 u11 11) u59 59),(R u92 Z3097 92)⟩,⟨⟨Z300,(R Z4074 u32 32),Z300,Z300⟩,(R u92 Z1638 92),Z2365,Z3302⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4160,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R Z1839 u44 44),Z2537,Z3574⟩,⟨(R u85 Z1064 85),Z2016,Z2811,Z3784⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4004,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1433 92),Z2255,Z3167⟩,⟨⟨(R Z429 u11 11),Z4102,(R Z429 u11 11),(R Z429 u11 11)⟩,Z1724,Z2382,Z3323⟩,⟨(R (R Z745 u11 11) u16 16),(R Z1870 u116 116),Z2604,Z3651⟩,⟨(R u85 Z1107 85),Z2046,Z2850,Z3837⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4026 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1506,(R u101 Z2310 101),(R Z3207 u122 122)⟩,⟨⟨(R u12 Z473 12),(R Z4121 u60 60),(R u12 Z473 12),(R u12 Z473 12)⟩,Z1758,Z2402,Z3433⟩,⟨(R u85 (R u65 Z875 65) 85),Z1931,Z2659,Z3708⟩,⟨(R u85 Z1159 85),(R u57 Z2070 57),Z2901,Z3883⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4043,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1547,Z2342,Z3259⟩,⟨⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z4139,(R (R (R Z559 u76 76) u79 79) u91 91),(R (R (R Z559 u76 76) u79 79) u91 91)⟩,Z1797,(R (R Z2459 u16 16) u64 64),Z3505⟩,⟨Z969,(R u37 Z1971 37),Z2771,Z3756⟩,⟨Z1218,(R (R Z2140 u44 44) u58 58),(R u121 Z2938 121),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3979 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1311 u28 28) u58 58),Z2214,(R u57 Z3111 57)⟩,⟨⟨Z333,(R Z4078 u32 32),Z333,Z333⟩,(R u92 Z1651 92),Z2369,Z3306⟩,⟨⟨Z681,Z4164,Z681,Z681⟩,(R Z1844 u44 44),(R Z2562 u58 58),Z3579⟩,⟨(R u85 Z1069 85),Z2023,Z2815,Z3792⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4012 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 (R (R Z1443 u76 76) u91 91) 92),Z2263,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4107,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1729,Z2387,Z3331⟩,⟨(R (R Z749 u11 11) u16 16),(R u101 Z1890 101),(R Z2616 u59 59),Z3656⟩,⟨(R u85 Z1112 85),Z2051,Z2854,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4030 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1519,(R u101 Z2317 101),Z3227⟩,⟨⟨Z478,Z4125,Z478,Z478⟩,Z1765,Z2413,Z3439⟩,⟨(R Z906 u20 20),(R u101 Z1935 101),(R u37 (R u21 Z2720 21) 37),Z3715⟩,⟨(R u85 Z1169 85),Z2086,(R Z2910 u116 116),(R Z3900 u20 20)⟩⟩,⟨⟨⟨Z183,(R Z4047 u60 60),Z183,Z183⟩,(R u27 Z1570 27),Z2346,Z3263⟩,⟨⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),Z4144,(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44)⟩,Z1801,Z2466,Z3522⟩,⟨(R u92 Z1017 92),(R u101 Z1985 101),Z2792,Z3761⟩,⟨Z1223,Z2158,(R u121 Z2942 121),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3984,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 Z1325 92),Z2219,(R u121 Z3132 121)⟩,⟨⟨(R Z375 u16 16),Z4086,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u37 (R u1 Z1677 1) 37),Z2373,Z3310⟩,⟨Z700,Z1851,Z2586,Z3613⟩,⟨(R u21 Z1077 21),Z2028,Z2832,Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4017 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1475 85),(R Z2274 u76 76),Z3186⟩,⟨⟨Z455,Z4112,Z455,Z455⟩,Z1737,Z2391,Z3339⟩,⟨Z823,(R u101 Z1895 101),(R Z2641 u116 116),Z3665⟩,⟨(R u21 Z1131 21),Z2055,Z2859,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4035 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1530,Z2329,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z503,(R Z4130 u60 60),Z503,Z503⟩,Z1774,Z2425,Z3463⟩,⟨Z929,(R u101 Z1939 101),(R u101 (R u85 Z2746 85) 101),Z3721⟩,⟨Z1182,(R u121 Z2102 121),(R u57 Z2925 57),Z3910⟩⟩,⟨⟨⟨Z262,(R Z4066 u32 32),Z262,Z262⟩,Z1583,Z2351,Z3294⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4150,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,Z1814,Z2484,Z3546⟩,⟨Z1027,(R u101 Z1995 101),Z2796,Z3767⟩,⟨Z1228,(R Z2168 u122 122),(R u121 Z3026 121),(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3996,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2250,(R u121 Z3144 121)⟩,⟨⟨Z403,(R Z4097 u60 60),Z403,Z403⟩,(R u101 (R u65 Z1703 65) 101),Z2378,Z3318⟩,⟨Z720,Z1866,(R Z2592 u122 122),Z3641⟩,⟨(R u21 Z1083 21),Z2042,Z2840,Z3829⟩⟩,⟨⟨⟨Z87,(R Z4022 u20 20),Z87,Z87⟩,(R u85 Z1490 85),(R u37 Z2284 37),Z3199⟩,⟨⟨(R u12 Z463 12),Z4116,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1753,Z2398,Z3395⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1907 37),(R Z2645 u116 116),Z3672⟩,⟨(R u21 Z1142 21),Z2059,(R Z2885 u64 64),Z3879⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4039,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1540,Z2335,Z3245⟩,⟨⟨(R Z507 u76 76),Z4135,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1787,Z2435,Z3491⟩,⟨(R u27 Z954 27),(R u37 Z1959 37),Z2766,Z3742⟩,⟨Z1214,Z2117,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3943 u20 20)⟩⟩,⟨⟨⟨Z288,(R Z4070 u32 32),Z288,Z288⟩,(R (R Z1604 u79 79) u91 91),Z2358,Z3298⟩,⟨⟨Z622,(R Z4156 u60 60),Z622,Z622⟩,Z1825,Z2488,Z3568⟩,⟨(R u21 Z1050 21),(R u101 Z1999 101),Z2802,Z3778⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z2191 u44 44) u59 59),(R u121 Z3037 121),(R Z3968 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3975 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1288,Z2198,(R (R Z3099 u116 116) u122 122)⟩,⟨⟨Z305,(R Z4075 u32 32),Z305,Z305⟩,(R u92 Z1643 92),Z2366,Z3303⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4161,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R Z1840 u44 44),Z2541,Z3575⟩,⟨(R u85 Z1065 85),Z2017,Z2812,Z3787⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4007,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u92 Z1435 92),Z2257,Z3168⟩,⟨⟨(R u65 Z434 65),Z4103,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1726,Z2383,Z3325⟩,⟨(R (R Z746 u11 11) u16 16),(R u37 Z1879 37),Z2607,Z3652⟩,⟨(R u85 Z1108 85),Z2048,Z2851,Z3840⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4027 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1507,(R u101 Z2311 101),(R Z3209 u122 122)⟩,⟨⟨(R u12 Z474 12),Z4122,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1760,Z2406,Z3434⟩,⟨Z883,(R u101 Z1932 101),(R u37 (R u21 Z2710 21) 37),Z3710⟩,⟨(R u85 Z1166 85),(R u57 Z2074 57),(R Z2906 u116 116),Z3885⟩⟩,⟨⟨⟨Z173,Z4044,Z173,Z173⟩,Z1553,Z2343,Z3260⟩,⟨⟨(R (R (R Z561 u76 76) u79 79) u91 91),Z4140,(R (R (R Z561 u76 76) u79 79) u91 91),(R (R (R Z561 u76 76) u79 79) u91 91)⟩,Z1798,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3517⟩,⟨Z972,(R u37 Z1972 37),Z2776,Z3758⟩,⟨Z1219,(R (R Z2141 u44 44) u58 58),(R u121 Z2939 121),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3980 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1312 u28 28) u58 58),Z2215,(R u57 Z3112 57)⟩,⟨⟨Z336,Z4079,Z336,Z336⟩,Z1656,Z2370,Z3307⟩,⟨⟨(R Z694 u16 16),(R Z4165 u60 60),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1845,(R Z2563 u58 58),Z3602⟩,⟨(R u85 Z1073 85),Z2025,Z2823,Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4014,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1447,Z2266,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4108,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1732,Z2388,Z3333⟩,⟨Z817,(R u101 Z1891 101),(R Z2618 u59 59),Z3658⟩,⟨Z1128,Z2052,Z2855,Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4031 u20 20) u60 60),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1520,(R u101 Z2320 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z484,Z4126,Z484,Z484⟩,Z1770,Z2414,Z3445⟩,⟨Z922,(R u101 Z1936 101),(R u101 (R u85 Z2736 85) 101),Z3716⟩,⟨(R u85 Z1170 85),(R u121 Z2093 121),(R Z2911 u116 116),(R Z3903 u32 32)⟩⟩,⟨⟨⟨Z186,Z4048,Z186,Z186⟩,(R u27 Z1571 27),Z2347,Z3291⟩,⟨⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R Z4145 u60 60),(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44)⟩,Z1808,Z2478,Z3524⟩,⟨(R u92 Z1020 92),(R u101 Z1986 101),Z2793,Z3762⟩,⟨Z1225,(R Z2164 u122 122),(R u121 Z2943 121),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3987 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 Z1328 92),Z2220,(R u121 Z3137 121)⟩,⟨⟨(R Z378 u16 16),Z4088,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u37 (R u1 Z1678 1) 37),Z2374,Z3312⟩,⟨Z709,Z1855,(R (R Z2588 u116 116) u122 122),Z3620⟩,⟨(R u21 Z1078 21),Z2029,Z2837,Z3826⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4019 u20 20) u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1481 85),Z2276,Z3187⟩,⟨⟨Z459,Z4113,Z459,Z459⟩,Z1749,Z2392,Z3341⟩,⟨(R (R Z824 u76 76) u79 79),(R u101 Z1898 101),(R Z2642 u116 116),Z3666⟩,⟨(R u21 Z1133 21),Z2056,(R Z2880 u64 64),Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1536,Z2330,(R Z3237 u59 59)⟩,⟨⟨Z504,Z4131,Z504,Z504⟩,Z1782,(R Z2430 u79 79),Z3465⟩,⟨Z930,(R u101 Z1941 101),Z2753,Z3722⟩,⟨(R (R Z1203 u20 20) u32 32),(R u121 Z2106 121),(R u57 Z2926 57),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4067 u32 32),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1588,Z2353,Z3295⟩,⟨⟨Z618,(R Z4151 u60 60),Z618,Z618⟩,Z1817,Z2485,Z3563⟩,⟨(R u92 Z1029 92),(R u101 Z1996 101),Z2797,Z3769⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2169 u122 122),(R u121 Z3027 121),(R (R Z3963 u20 20) u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3998,Z35,Z35⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2251,(R u121 Z3150 121)⟩,⟨⟨Z404,(R Z4098 u60 60),Z404,Z404⟩,(R u101 (R u65 Z1704 65) 101),Z2379,Z3319⟩,⟨Z722,(R Z1867 u116 116),(R (R Z2593 u116 116) u122 122),Z3644⟩,⟨(R u21 Z1085 21),Z2043,Z2841,Z3830⟩⟩,⟨⟨⟨Z88,(R Z4023 u20 20),Z88,Z88⟩,(R u85 Z1493 85),(R u37 Z2287 37),Z3204⟩,⟨⟨(R u12 Z470 12),Z4117,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1754,Z2399,Z3408⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1908 37),Z2648,Z3680⟩,⟨(R u21 Z1144 21),Z2060,Z2888,Z3880⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4040,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1541,Z2339,Z3251⟩,⟨⟨(R Z508 u76 76),Z4136,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1788,(R (R Z2456 u44 44) u64 64),Z3495⟩,⟨(R u27 Z956 27),(R u37 Z1961 37),Z2767,Z3746⟩,⟨Z1215,Z2124,(R u121 Z2935 121),Z3944⟩⟩,⟨⟨⟨Z289,(R Z4071 u32 32),Z289,Z289⟩,(R u92 Z1633 92),Z2359,Z3299⟩,⟨⟨(R Z643 u5 5),(R Z4157 u60 60),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1828,(R u57 Z2490 57),Z3569⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),Z2803,Z3780⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R (R Z2193 u11 11) u44 44) u59 59),(R u121 Z3039 121),(R Z3970 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3977 u79 79),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1305,Z2201,Z3105⟩,⟨⟨Z308,(R (R Z4076 u32 32) u60 60),Z308,Z308⟩,(R u92 Z1644 92),Z2367,Z3304⟩,⟨⟨Z671,(R Z4162 u60 60),Z671,Z671⟩,(R Z1842 u44 44),Z2551,Z3577⟩,⟨(R u85 Z1066 85),Z2019,Z2813,Z3789⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4008,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 Z1438 92),Z2260,Z3178⟩,⟨⟨(R u65 Z437 65),Z4104,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1727,Z2385,Z3327⟩,⟨(R (R Z747 u11 11) u16 16),(R u37 (R Z1888 u5 5) 37),Z2613,Z3653⟩,⟨(R u85 Z1109 85),Z2049,Z2852,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4028 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1517,(R u101 Z2313 101),(R Z3210 u122 122)⟩,⟨⟨(R u12 Z475 12),Z4123,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1761,Z2409,Z3436⟩,⟨Z901,(R u101 Z1933 101),(R u37 (R u21 Z2716 21) 37),Z3712⟩,⟨(R u85 Z1167 85),(R u57 Z2076 57),(R Z2907 u116 116),Z3886⟩⟩,⟨⟨⟨Z177,Z4045,Z177,Z177⟩,(R u27 Z1565 27),Z2344,Z3261⟩,⟨⟨(R (R (R Z563 u76 76) u79 79) u91 91),Z4141,(R (R (R Z563 u76 76) u79 79) u91 91),(R (R (R Z563 u76 76) u79 79) u91 91)⟩,Z1799,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3519⟩,⟨Z981,(R u37 Z1974 37),Z2790,Z3759⟩,⟨Z1221,(R (R Z2143 u44 44) u58 58),(R u121 Z2940 121),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3981 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1314 u28 28) u58 58),Z2217,(R u57 Z3117 57)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4082,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u37 (R u1 Z1666 1) 37),Z2371,Z3308⟩,⟨⟨(R Z697 u16 16),(R Z4166 u60 60),(R Z697 u16 16),(R Z697 u16 16)⟩,Z1846,(R Z2566 u58 58),Z3608⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2026,Z2824,Z3821⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4015,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1449 21),(R Z2271 u76 76),(R Z3183 u58 58)⟩,⟨⟨(R u65 Z449 65),Z4110,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1734,Z2389,Z3335⟩,⟨Z818,(R u101 Z1892 101),Z2636,Z3661⟩,⟨Z1129,Z2053,Z2856,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4032 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1524 u32 32),(R u101 Z2322 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z492,Z4128,Z492,Z492⟩,Z1771,Z2416,Z3446⟩,⟨Z924,(R u101 Z1937 101),(R u101 (R u85 Z2742 85) 101),Z3718⟩,⟨(R u85 Z1171 85),(R u121 Z2096 121),(R u57 Z2923 57),Z3905⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4049,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u27 Z1572 27),Z2348,Z3292⟩,⟨⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z4146,(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44)⟩,Z1811,Z2482,Z3525⟩,⟨(R u92 Z1023 92),(R u101 Z1987 101),Z2794,Z3763⟩,⟨Z1226,(R Z2166 u122 122),(R u121 Z2944 121),(R Z3958 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3988 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1339 u122 122),Z2221,(R u121 Z3138 121)⟩,⟨⟨Z400,Z4090,Z400,Z400⟩,(R u101 (R u65 Z1692 65) 101),Z2375,Z3314⟩,⟨Z718,Z1862,(R (R Z2589 u116 116) u122 122),Z3632⟩,⟨(R u21 Z1079 21),Z2030,Z2838,Z3827⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4020 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1484 85),(R u37 Z2278 37),Z3192⟩,⟨⟨(R u12 Z460 12),Z4114,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1750,Z2394,Z3351⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),(R Z2643 u116 116),Z3668⟩,⟨(R u21 Z1140 21),Z2057,(R Z2881 u64 64),Z3877⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4037,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1538,Z2332,Z3239⟩,⟨⟨Z505,Z4132,Z505,Z505⟩,Z1783,(R Z2432 u79 79),Z3467⟩,⟨Z934,Z1957,Z2764,Z3724⟩,⟨(R (R Z1204 u20 20) u32 32),(R u121 Z2109 121),(R u57 Z2927 57),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z284,(R Z4068 u32 32),Z284,Z284⟩,(R (R Z1600 u79 79) u91 91),Z2354,Z3296⟩,⟨⟨Z619,Z4152,Z619,Z619⟩,Z1818,Z2486,Z3564⟩,⟨(R u92 Z1032 92),(R u101 Z1997 101),Z2798,Z3775⟩,⟨(R u57 Z1242 57),Z2170,(R u121 Z3028 121),(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4000,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2252,Z3155⟩,⟨⟨Z405,Z4100,Z405,Z405⟩,Z1712,Z2380,Z3321⟩,⟨Z723,(R Z1868 u116 116),Z2594,Z3645⟩,⟨(R u85 Z1103 85),Z2044,Z2842,Z3831⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4024 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1496,Z2299,(R Z3205 u122 122)⟩,⟨⟨(R u12 Z471 12),Z4119,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1755,Z2400,Z3417⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1910 37),Z2650,Z3703⟩,⟨(R u21 Z1145 21),Z2064,Z2893,Z3881⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4041,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1542,Z2340,Z3257⟩,⟨⟨(R Z509 u76 76),Z4137,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1791,(R (R Z2457 u16 16) u44 44),Z3500⟩,⟨(R Z959 u20 20),(R u37 Z1969 37),Z2768,Z3749⟩,⟨Z1216,Z2135,(R u121 Z2936 121),(R Z3946 u32 32)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4072 u32 32),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1635,Z2361,Z3300⟩,⟨⟨Z651,Z4158,Z651,Z651⟩,Z1831,Z2511,Z3570⟩,⟨(R u85 Z1060 85),Z2009,Z2804,Z3782⟩,⟨(R u121 Z1271 121),(R (R (R Z2194 u11 11) u44 44) u59 59),(R u92 Z3085 92),(R Z3971 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3978 u60 60) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1310 u28 28) u58 58),Z2207,(R u57 Z3106 57)⟩,⟨⟨Z309,(R Z4077 u32 32),Z309,Z309⟩,Z1646,Z2368,Z3305⟩,⟨⟨Z676,Z4163,Z676,Z676⟩,(R Z1843 u44 44),Z2557,Z3578⟩,⟨(R u85 Z1068 85),Z2022,Z2814,Z3791⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4011 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 (R (R Z1441 u76 76) u91 91) 92),Z2261,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4105,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1728,Z2386,Z3328⟩,⟨(R Z748 u16 16),(R u101 Z1889 101),(R Z2615 u59 59),Z3654⟩,⟨(R u85 Z1111 85),Z2050,Z2853,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4029 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1518,(R u101 Z2316 101),Z3211⟩,⟨⟨Z476,Z4124,Z476,Z476⟩,Z1763,Z2411,Z3437⟩,⟨Z903,(R u101 Z1934 101),(R u37 (R u21 Z2719 21) 37),Z3713⟩,⟨(R u85 Z1168 85),(R u57 Z2080 57),(R Z2908 u116 116),Z3899⟩⟩,⟨⟨⟨Z179,Z4046,Z179,Z179⟩,(R u27 Z1566 27),Z2345,Z3262⟩,⟨⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),Z4143,(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28)⟩,Z1800,Z2465,Z3521⟩,⟨(R Z983 u91 91),Z1983,Z2791,Z3760⟩,⟨Z1222,Z2154,(R u121 Z2941 121),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3982 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1317 92),Z2218,(R u57 Z3118 57)⟩,⟨⟨Z353,Z4084,Z353,Z353⟩,(R u37 (R u1 Z1672 1) 37),Z2372,Z3309⟩,⟨⟨Z698,Z4167,Z698,Z698⟩,Z1848,(R Z2567 u58 58),Z3610⟩,⟨Z1076,Z2027,Z2829,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4016,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1452 21),(R Z2273 u76 76),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z450 65),(R Z4111 u60 60),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1735,Z2390,Z3337⟩,⟨Z819,(R u101 Z1894 101),Z2639,Z3663⟩,⟨(R u21 Z1130 21),Z2054,Z2858,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4033 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1529,Z2325,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z495,Z4129,Z495,Z495⟩,Z1773,Z2420,Z3456⟩,⟨Z925,(R u101 Z1938 101),(R u101 (R u85 Z2745 85) 101),Z3719⟩,⟨Z1180,(R u121 Z2100 121),(R u57 Z2924 57),Z3908⟩⟩,⟨⟨⟨Z261,(R Z4065 u32 32),Z261,Z261⟩,(R Z1577 u32 32),Z2349,Z3293⟩,⟨⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),Z4147,(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44)⟩,Z1813,Z2483,Z3545⟩,⟨(R u92 Z1026 92),(R u101 Z1988 101),Z2795,Z3764⟩,⟨Z1227,(R Z2167 u122 122),(R (R u121 Z2945 121) u122 122),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3992,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2222,(R u121 Z3143 121)⟩,⟨⟨Z402,Z4093,Z402,Z402⟩,(R u101 (R u65 Z1698 65) 101),Z2377,Z3317⟩,⟨Z719,(R Z1865 u116 116),(R (R Z2591 u116 116) u122 122),Z3635⟩,⟨(R u21 Z1081 21),Z2031,Z2839,Z3828⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4021 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1488 85),(R u37 Z2281 37),Z3198⟩,⟨⟨(R u12 Z462 12),Z4115,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1752,Z2395,Z3380⟩,⟨(R u21 (R u1 Z842 1) 21),Z1905,(R Z2644 u116 116),Z3670⟩,⟨(R u21 Z1141 21),Z2058,(R Z2884 u64 64),Z3878⟩⟩,⟨⟨⟨Z141,Z4038,Z141,Z141⟩,Z1539,Z2333,Z3242⟩,⟨⟨(R Z506 u76 76),Z4134,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1785,(R Z2434 u79 79),Z3488⟩,⟨Z936,Z1958,Z2765,Z3735⟩,⟨Z1213,Z2112,(R u57 Z2928 57),Z3942⟩⟩,⟨⟨⟨Z287,(R Z4069 u32 32),Z287,Z287⟩,(R (R Z1602 u79 79) u91 91),Z2356,Z3297⟩,⟨⟨Z621,Z4153,Z621,Z621⟩,Z1822,Z2487,Z3566⟩,⟨(R Z1038 u116 116),(R u101 Z1998 101),Z2799,Z3776⟩,⟨(R u57 Z1245 57),Z2181,(R u121 Z3036 121),(R (R Z3966 u32 32) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4002,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 Z1431 92),Z2254,Z3158⟩,⟨⟨(R u1 Z415 1),Z4101,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1723,Z2381,Z3322⟩,⟨Z744,(R Z1869 u116 116),Z2598,Z3649⟩,⟨(R u85 Z1106 85),Z2045,Z2849,Z3835⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4025 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1500,(R u101 Z2304 101),(R Z3206 u122 122)⟩,⟨⟨(R u12 Z472 12),Z4120,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1757,Z2401,Z3432⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1913 37),Z2653,Z3707⟩,⟨(R u85 Z1156 85),(R u57 Z2067 57),Z2899,Z3882⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4042,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1546,Z2341,Z3258⟩,⟨⟨(R Z511 u76 76),(R Z4138 u60 60),(R Z511 u76 76),(R Z511 u76 76)⟩,Z1796,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3501⟩,⟨Z968,(R u37 Z1970 37),Z2770,Z3752⟩,⟨Z1217,(R (R Z2138 u44 44) u58 58),(R u121 Z2937 121),Z3948⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4073 u32 32),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 Z1637 92),Z2362,Z3301⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4159,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1834,(R u121 Z2516 121),Z3572⟩,⟨(R u85 Z1062 85),Z2011,Z2806,Z3783⟩,⟨(R u121 Z1280 121),(R (R (R Z2195 u11 11) u44 44) u59 59),(R u92 Z3088 92),(R Z3972 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
