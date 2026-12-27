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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (lf 62126769446959) (lf 123709085556881) (lf 140203907735727)) (node (node (lf 112710479126669) (lf 1376286) (lf 112710479126669) (lf 112710479126669)) (lf 35738222026781) (lf 8255152219) (lf 68727731888189)) (node (node (lf 18790645768) (lf 116560312827956) (lf 18790645768) (lf 18790645768)) (lf 46734143692805) (lf 69825364451415) (lf 3227913)) (node (node (lf 125905692598437) (lf 131955623329876) (lf 125905692598437) (lf 125905692598437)) (lf 5436448837) (lf 16040911047) (lf 3162439))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (lf 106114751733905) (lf 14698602707) (lf 1657386792527724592)) (node (node (lf 6493974569610265067656) (lf 12080930868) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106115557187741) (lf 53332555816989) (lf 210015244730462)) (node (node (lf 15944730714125) (lf 123158187999296) (lf 15944730714125) (lf 15944730714125)) (lf 8412670172895966150788) (lf 140202699579599) (lf 3522845)) (node (node (lf 1384613) (lf 131956428636256) (lf 1384613) (lf 1384613)) (lf 8707854109071898083468) (lf 16712081609) (lf 3342667))) (node (node (node (lf 4764803079) (lf 98965710602256) (lf 4764803079) (lf 4764803079)) (lf 29140480991253) (lf 990910679573102740) (lf 2023603)) (node (node (lf 7748434236364146507923) (lf 15435874339) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9298023808193998979228) (lf 105181121531399715726917660) (lf 141304358904033)) (node (node (lf 8117288054694580748428) (lf 15033983072) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 127008023109831) (lf 123710025113761) (lf 3326251)) (node (node (lf 1925307) (lf 16107044971) (lf 1925307) (lf 1925307)) (lf 14966972615) (lf 62129722662989) (lf 3391835))) (node (node (node (lf 1140924421) (lf 98966515908636) (lf 1140924421) (lf 1140924421)) (lf 16711688361) (lf 119311441764553) (lf 2105593)) (node (node (lf 99516339626131) (lf 13423149128) (lf 99516339626131) (lf 99516339626131)) (lf 17248559265) (lf 121510330736797) (lf 3162371)) (node (node (lf 303139) (lf 116561655005256) (lf 303139) (lf 303139)) (lf 13490512069) (lf 1603336999258325028) (lf 3506487)) (node (lf 15906218125) (lf 62127843418129) (lf 8855504637150434525356) (lf 3424613)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (lf 11215908654132681342992) (lf 132506252353681) (lf 140203773255855)) (node (node (lf 918828892453707908) (lf 1597470) (lf 918828892453707908) (lf 918828892453707908)) (lf 35738221977645) (lf 14967087323) (lf 1711436586065559612)) (node (node (lf 17044376608787) (lf 126455917625396) (lf 17044376608787) (lf 17044376608787)) (lf 97926090784102505085681668) (lf 52232641437727) (lf 3227925)) (node (node (lf 8412526037914533249156) (lf 123159664394326) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7315628109) (lf 15504023721) (lf 3342663))) (node (node (node (lf 78582687194285503361908741) (lf 3473789) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8855301943827497320616) (lf 51132995510293) (lf 16175177905)) (node (node (lf 7674638256168252850312) (lf 1335363) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 139100906021021) (lf 53332555767885) (lf 9445881521099734106302)) (node (node (lf 51131384569877) (lf 15772155968) (lf 51131384569877) (lf 51131384569877)) (lf 56630687899719) (lf 1144037465621446862) (lf 3522847)) (node (node (lf 483373) (lf 126459138850916) (lf 483373) (lf 483373)) (lf 7449747535) (lf 1117024664420122792) (lf 3375445))) (node (node (node (lf 10134560903) (lf 109960827043856) (lf 10134560903) (lf 10134560903)) (lf 1387137825643986964) (lf 188022797295698) (lf 1859795)) (node (node (lf 5704425491) (lf 16107044899) (lf 5704425491) (lf 5704425491)) (lf 1581121) (lf 139103322218715) (lf 141304224751841)) (node (node (lf 8117414157133615890572) (lf 15436636262) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 8486466157489704943750) (lf 8302034753247350751392) (lf 3309873)) (node (node (lf 4094042157) (lf 16912449643) (lf 4094042157) (lf 4094042157)) (lf 14966972559) (lf 68726792429645) (lf 3342685))) (node (node (node (lf 92918464454791) (lf 109961632350236) (lf 92918464454791) (lf 92918464454791)) (lf 16644571304) (lf 136903762043081) (lf 8389615707)) (node (node (lf 117108525670533) (lf 15302197348) (lf 117108525670533) (lf 117108525670533)) (lf 581699) (lf 8265136760400524181660) (lf 3252619)) (node (node (lf 1351843) (lf 126457259802696) (lf 1351843) (lf 1351843)) (lf 647245) (lf 15906676933) (lf 3326269)) (node (lf 7449485359) (lf 62128917192721) (lf 69826572574823) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (lf 132503030849705) (lf 5839167571) (lf 9372026984762365821102)) (node (node (lf 25840603750407) (lf 15033171998) (lf 25840603750407) (lf 25840603750407)) (lf 68723839311917) (lf 16846151899) (lf 1153060609606910140)) (node (node (lf 120407060603027) (lf 16644472884) (lf 120407060603027) (lf 120407060603027)) (lf 125907840344261) (lf 105785658228184424664121374) (lf 3424537)) (node (node (lf 6912532487) (lf 15772336214) (lf 6912532487) (lf 6912532487)) (lf 15906513101) (lf 16711999689) (lf 3457353))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (lf 3557187603) (lf 12544200348022960848916) (lf 1007667)) (node (node (lf 10134659219) (lf 14227767331) (lf 10134659219) (lf 10134659219)) (lf 139101174472861) (lf 53332555702301) (lf 9408965512754617893054)) (node (node (lf 103914654638235) (lf 139650862661696) (lf 103914654638235) (lf 103914654638235)) (lf 56630687883271) (lf 1585320401457348688) (lf 3211559)) (node (node (lf 1433773) (lf 16644866148) (lf 1433773) (lf 1433773)) (lf 5302181903) (lf 876643) (lf 3490133))) (node (node (node (lf 11208351879) (lf 126453501706256) (lf 11208351879) (lf 11208351879)) (lf 846776247694688404) (lf 135804653068439) (lf 16712130791)) (node (node (lf 3557007381) (lf 16912449571) (lf 3557007381) (lf 3557007381)) (lf 21475369008) (lf 139103053766813) (lf 141304224555201)) (node (node (lf 1288081172555055118) (lf 16107044931) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 44535120453641) (lf 9445746396616225063072) (lf 3424565)) (node (node (lf 7315365933) (lf 16644964464) (lf 7315365933) (lf 7315365933)) (lf 53331750412361) (lf 110016824868412175078228012) (lf 3408225))) (node (node (node (lf 110510650499205) (lf 125354795368476) (lf 110510650499205) (lf 110510650499205)) (lf 12685107355) (lf 136904298930377) (lf 17114833147)) (node (node (lf 954848892909928580) (lf 16107503728) (lf 954848892909928580) (lf 954848892909928580)) (lf 1630403) (lf 69825498701915) (lf 3350935)) (node (node (lf 1351717) (lf 138551887888456) (lf 1351717) (lf 1351717)) (lf 1695949) (lf 1892455) (lf 3440961)) (node (lf 11879702671) (lf 114912858284177) (lf 69826572574767) (lf 3506535)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (lf 106114751766697) (lf 5839151123) (lf 62129722499121)) (node (node (lf 113259362508934) (lf 17046683678) (lf 113259362508934) (lf 113259362508934)) (lf 68723570810909) (lf 9224371956933029675162) (lf 2089087)) (node (node (lf 119859250954395) (lf 13087801408) (lf 119859250954395) (lf 119859250954395)) (lf 117111747289221) (lf 123710025162959) (lf 3244315)) (node (node (lf 1035923583082487970) (lf 139652339056726) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 13758931085) (lf 16175112361) (lf 3195211))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (lf 12148170899) (lf 990910679573217476) (lf 1666398938913718322)) (node (node (lf 10403111059) (lf 15033172003) (lf 10403111059) (lf 10403111059)) (lf 139100905906333) (lf 68725718556701) (lf 141304359002305)) (node (node (lf 103914654638229) (lf 14228676692) (lf 103914654638229) (lf 103914654638229)) (lf 118211393167559) (lf 193520556802128) (lf 3195179)) (node (node (lf 1433763) (lf 131956831289446) (lf 1433763) (lf 1433763)) (lf 14027448519) (lf 1925347) (lf 3424599))) (node (node (node (lf 13356032135) (lf 10469228572) (lf 13356032135) (lf 13356032135)) (lf 2539558) (lf 9076770979996205891734) (lf 16577781975)) (node (node (lf 5704687637) (lf 12080971828) (lf 5704687637) (lf 5704687637)) (lf 12953575585) (lf 139103322218701) (lf 141303419248833)) (node (node (lf 123708011454621) (lf 16912449603) (lf 123708011454621) (lf 123708011454621)) (lf 12101424440460528091144) (lf 1876069) (lf 3359031)) (node (node (lf 12684992677) (lf 17047683198) (lf 12684992677) (lf 12684992677)) (lf 53331750395977) (lf 139104127590605) (lf 3514795))) (node (node (node (lf 24740957921293) (lf 16644276252) (lf 24740957921293) (lf 24740957921293)) (lf 12550824091) (lf 1117015867454554312) (lf 17114816699)) (node (node (lf 14362534022) (lf 105565196386356) (lf 14362534022) (lf 14362534022)) (lf 46734412161093) (lf 53332690001951) (lf 3514795)) (node (node (lf 10773348927599370608674) (lf 125358553464916) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 1794255) (lf 1612349146651181094) (lf 3547567)) (node (lf 16040583343) (lf 123709085556937) (lf 110620845065368920025317422) (lf 3342701))))) (node (node (node (node (node (lf 155655) (lf 3375473) (lf 155655) (lf 155655)) (lf 35737416605713) (lf 132505178579089) (lf 140203773452495)) (node (node (lf 112711552868493) (lf 12080021534) (lf 112711552868493) (lf 112711552868493)) (lf 68723839311931) (lf 6241869851) (lf 68726792364093)) (node (node (lf 2293768) (lf 117659824472116) (lf 2293768) (lf 2293768)) (lf 55530236715013) (lf 52232909938719) (lf 3293455)) (node (node (lf 125906229469349) (lf 16644735060) (lf 125906229469349) (lf 125906229469349)) (lf 6241787981) (lf 9076870067985174806694) (lf 3211591))) (node (node (node (lf 2483200005) (lf 3391869) (lf 2483200005) (lf 2483200005)) (lf 132504104607913) (lf 14430134419) (lf 16175194349)) (node (node (lf 7674566190327676371080) (lf 12885426211) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 139101174472891) (lf 68725718605909) (lf 210015244632158)) (node (node (lf 51129237069845) (lf 125357211287616) (lf 51129237069845) (lf 51129237069845)) (lf 1630279) (lf 1008928926708973774) (lf 3359007)) (node (node (lf 1450153) (lf 16644833376) (lf 1450153) (lf 1450153)) (lf 1695823) (lf 16712081577) (lf 3391821))) (node (node (node (lf 2617368583) (lf 105562780467216) (lf 2617368583) (lf 2617368583)) (lf 33538661720085) (lf 1761367) (lf 2056419)) (node (node (lf 1220629) (lf 15436374118) (lf 1220629) (lf 1220629)) (lf 140200686117051) (lf 105181121517887267174711324) (lf 141304358904001)) (node (node (lf 8117414157133615939732) (lf 15301640259) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 127007486173319) (lf 141302345490593) (lf 3391789)) (node (node (lf 1053944579064430754) (lf 16108052592) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 16040714439) (lf 62129722662957) (lf 3178845))) (node (node (node (lf 4899020805) (lf 105563585773596) (lf 4899020805) (lf 4899020805)) (lf 12886376616) (lf 136903762043093) (lf 17249018073)) (node (node (lf 117108525670547) (lf 14228455508) (lf 117108525670547) (lf 117108525670547)) (lf 9445602264933595480224) (lf 139103053717661) (lf 3187075)) (node (node (lf 319523) (lf 117661166649416) (lf 319523) (lf 319523)) (lf 14027399365) (lf 13134568224772871192612) (lf 3522871)) (node (lf 1433647) (lf 62128917192777) (lf 9298240007368015970476) (lf 3457381)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (lf 11216124826914795126800) (lf 8855446076609906966728) (lf 9372026984762366017742)) (node (node (lf 1171471) (lf 13422362654) (lf 1171471) (lf 1171471)) (lf 35738221977629) (lf 16846135515) (lf 14020088513050138345532)) (node (node (lf 32437673631771) (lf 12080472116) (lf 32437673631771) (lf 32437673631771)) (lf 97926681079912863791333380) (lf 69825364418591) (lf 3277077)) (node (node (lf 1368103) (lf 125358687682646) (lf 1368103) (lf 1368103)) (lf 100344827939109294114897932) (lf 16712081639) (lf 3375433))) (node (node (node (lf 10000343173) (lf 3506557) (lf 10000343173) (lf 10000343173)) (lf 1466419) (lf 1531274456545771588) (lf 9445818464107209818288)) (node (node (lf 7674638256168252833928) (lf 1597603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 139101174472885) (lf 68725987057749) (lf 9445881521099733975230)) (node (node (lf 10478164998020038606868) (lf 131954281152576) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 47833655336967) (lf 1144036915530088654) (lf 3178789)) (node (node (lf 483375) (lf 15301697636) (lf 483375) (lf 483375)) (lf 5436465167) (lf 1080990369708572840) (lf 3391829))) (node (node (node (lf 11208302727) (lf 116557896908816) (lf 11208302727) (lf 11208302727)) (lf 1387141674136010772) (lf 188022327492678) (lf 1728691)) (node (node (lf 29139004465171) (lf 16107462768) (lf 29139004465171) (lf 29139004465171)) (lf 175926223011888) (lf 123709890977949) (lf 141304224751809)) (node (node (lf 157232243359758) (lf 876611) (lf 157232243359758) (lf 157232243359758)) (lf 1646665) (lf 9445746397716005191840) (lf 3326257)) (node (node (lf 7315267629) (lf 16913358972) (lf 7315267629) (lf 7315267629)) (lf 16040714383) (lf 68726792429613) (lf 3211615))) (node (node (node (lf 110510650499207) (lf 116558702215196) (lf 110510650499207) (lf 110510650499207)) (lf 4094124083) (lf 123709622493385) (lf 8389615675)) (node (node (lf 117110136348821) (lf 15436415078) (lf 117110136348821) (lf 117110136348821)) (lf 680003) (lf 9298167940976811278492) (lf 3260675)) (node (node (lf 1368227) (lf 13422649416) (lf 1368227) (lf 1368227)) (lf 745549) (lf 15369543845) (lf 3350935)) (node (lf 3154436111) (lf 101553310987325458780586000) (lf 62129856897103) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3391859) (lf 1335431) (lf 1335431)) (lf 106114751783057) (lf 6107603027) (lf 1974385)) (node (node (lf 9961593105863934074886) (lf 16107044894) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 68723839311901) (lf 14967070875) (lf 1153060609606779068)) (node (node (lf 120409073885339) (lf 138550545711156) (lf 120409073885339) (lf 120409073885339)) (lf 125908377215173) (lf 105785658223678075989245982) (lf 3473689)) (node (node (lf 10847144907794593103878) (lf 131955757547606) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14027432077) (lf 16711999657) (lf 3490121))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (lf 483379) (lf 1531274456545656852) (lf 811091)) (node (node (lf 10403094675) (lf 14228414548) (lf 10403094675) (lf 10403094675)) (lf 103915996946589) (lf 68725987057693) (lf 141304359002361)) (node (node (lf 121506840682651) (lf 13422362691) (lf 121506840682651) (lf 121506840682651)) (lf 98530627489893313900199942) (lf 193520556818524) (lf 3227943)) (node (node (lf 1417379) (lf 139653278580836) (lf 1417379) (lf 1417379)) (lf 7449862223) (lf 1007723) (lf 3539285))) (node (node (node (lf 13355835527) (lf 9664552976) (lf 13355835527) (lf 13355835527)) (lf 20804157478) (lf 9076798002144061571270) (lf 16712130775)) (node (node (lf 5704491029) (lf 16912769148) (lf 5704491029) (lf 5704491029)) (lf 175926223011888) (lf 123709890928845) (lf 141303956250849)) (node (node (lf 157236471259150) (lf 16107724912) (lf 157236471259150) (lf 157236471259150)) (lf 44535120437257) (lf 1859683) (lf 3473717)) (node (node (lf 90673421238059478307602444) (lf 138554572243056) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 62127843434569) (lf 139104396091621) (lf 3440993))) (node (node (node (lf 110512261177481) (lf 126454307012636) (lf 110512261177481) (lf 110512261177481)) (lf 12819325107) (lf 1008925627905638600) (lf 16980599003)) (node (node (lf 954862087049461892) (lf 2031784) (lf 954862087049461892) (lf 954862087049461892)) (lf 1728707) (lf 53332690034719) (lf 3375365)) (node (node (lf 55528894341157) (lf 139651399532616) (lf 55528894341157) (lf 55528894341157)) (lf 1679555) (lf 56631493189671) (lf 3473729)) (node (lf 16040468655) (lf 132506252353743) (lf 69826438291535) (lf 3539303)))) (node (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318390276241) (lf 14430150867) (lf 1657386792662171728)) (node (node (lf 113261375774854) (lf 1376291) (lf 113261375774854) (lf 113261375774854)) (lf 68723570745373) (lf 1810525) (lf 69827243663455)) (node (node (lf 981886983818403986) (lf 109964048269376) (lf 981886983818403986) (lf 981886983818403986)) (lf 125908377182341) (lf 140202833862871) (lf 3277083)) (node (node (lf 1035920284480454790) (lf 125359358771296) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 15906611405) (lf 16711983305) (lf 3244363))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (lf 837768498751226002) (lf 990910679573217428) (lf 2056439)) (node (node (lf 12013723795) (lf 15033720928) (lf 12013723795) (lf 12013723795)) (lf 7084401006900703232156) (lf 68725718491165) (lf 141304358969585)) (node (node (lf 121506840682645) (lf 14362001475) (lf 121506840682645) (lf 121506840682645)) (lf 113812943986823) (lf 141302345490653) (lf 3244331)) (node (node (lf 1532079) (lf 16644882534) (lf 1532079) (lf 1532079)) (lf 14966989007) (lf 2056427) (lf 3473751))) (node (node (node (lf 7305658333200028598407) (lf 10469269532) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12953493673) (lf 9076798002144061472918) (lf 17249018103)) (node (node (lf 46732801187861) (lf 12886278208) (lf 46732801187861) (lf 46732801187861)) (lf 17248559295) (lf 123709890863261) (lf 9482770506747171700928)) (node (node (lf 123708011454609) (lf 16913031292) (lf 123708011454609) (lf 123708011454609)) (lf 1477220814650114056) (lf 59930162274341) (lf 3408183)) (node (node (lf 11611185293) (lf 139654889193596) (lf 11611185293) (lf 11611185293)) (lf 62127843418185) (lf 139104127590573) (lf 3539297))) (node (node (node (lf 42333143965709) (lf 138548935098396) (lf 42333143965709) (lf 42333143965709)) (lf 16845856923) (lf 1794139) (lf 9372081034554964132026)) (node (node (lf 18790645768) (lf 12080144436) (lf 18790645768) (lf 18790645768)) (lf 55530505183301) (lf 69825498701903) (lf 3547567)) (node (node (lf 10773348923200854310916) (lf 126458065109076) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1794243) (lf 1612345298024710182) (lf 3178821)) (node (lf 8781505959783715618958) (lf 132505178579145) (lf 110621361578709332567638062) (lf 3211631))))) (node (node (node (node (node (lf 548871) (lf 3408241) (lf 548871) (lf 548871)) (lf 62126769446957) (lf 132506252353737) (lf 140203773452463)) (node (node (lf 112711552966797) (lf 12885426206) (lf 112711552966797) (lf 112711552966797)) (lf 33539064504349) (lf 6376087635) (lf 1711436586065690716)) (node (node (lf 18790645768) (lf 123157382692916) (lf 18790645768) (lf 18790645768)) (lf 55531042086981) (lf 69825364451359) (lf 3326223)) (node (node (lf 6641602578041397330052) (lf 138552693194836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6241755205) (lf 16175128805) (lf 3227975))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (lf 132503030800529) (lf 14698569875) (lf 17248952559)) (node (node (lf 7674638247921714299016) (lf 12886237248) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103916399665309) (lf 51133398294557) (lf 140203773386943)) (node (node (lf 51131384569883) (lf 126456722931776) (lf 51131384569883) (lf 51131384569883)) (lf 47834058006599) (lf 1144037465621479638) (lf 3440927)) (node (node (lf 1384585) (lf 138553498501216) (lf 1384585) (lf 1384585)) (lf 5436465223) (lf 16174882985) (lf 3359055))) (node (node (node (lf 4765048839) (lf 9664225296) (lf 4765048839) (lf 4765048839)) (lf 1387141674136125476) (lf 52232641470535) (lf 2056403)) (node (node (lf 1946329107) (lf 1335403) (lf 1946329107) (lf 1946329107)) (lf 140200686117039) (lf 105181121531399715324264476) (lf 141304358772929)) (node (node (lf 8117414157133615939724) (lf 15302418532) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 127008023044231) (lf 141302345441489) (lf 3178801)) (node (node (lf 1417261) (lf 2031723) (lf 1417261) (lf 1417261)) (lf 13893165199) (lf 68727060930637) (lf 3277149))) (node (node (node (lf 4899086345) (lf 10469531676) (lf 4899086345) (lf 4899086345)) (lf 16644571316) (lf 123709622509769) (lf 2056315)) (node (node (lf 117110136283283) (lf 14362673238) (lf 117110136283283) (lf 117110136283283)) (lf 1597507) (lf 139103053652125) (lf 3195139)) (node (node (lf 417827) (lf 123158724870216) (lf 417827) (lf 417827)) (lf 13490495625) (lf 1603340847750348836) (lf 3277117)) (node (lf 3288719399) (lf 53331750363153) (lf 9298226494919463764140) (lf 3506533)))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 1335429) (lf 1335429)) (lf 106114751783081) (lf 8855378520966094717072) (lf 9372026984762366017710)) (node (node (lf 25840603766799) (lf 14227767326) (lf 25840603766799) (lf 25840603766799)) (lf 68723839311925) (lf 14832853147) (lf 1711436585126035516)) (node (node (lf 50029859676187) (lf 15772057652) (lf 50029859676187) (lf 50029859676187)) (lf 97926681115943859833552900) (lf 69825364353055) (lf 3375385)) (node (node (lf 3154436103) (lf 126458199326806) (lf 3154436103) (lf 3154436103)) (lf 14027432133) (lf 16175128777) (lf 3408201))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (lf 434227) (lf 1531274456545771540) (lf 1007715)) (node (node (lf 1812111379) (lf 13422362659) (lf 1812111379) (lf 1812111379)) (lf 106115557073053) (lf 53332555767837) (lf 9445881521099197104318)) (node (node (lf 10478164998020038557708) (lf 16644571200) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 56629748359175) (lf 1843297) (lf 3227941)) (node (node (lf 876591) (lf 15772450916) (lf 876591) (lf 876591)) (lf 6375989319) (lf 893035) (lf 3424597))) (node (node (node (lf 13355786375) (lf 117657408552976) (lf 13355786375) (lf 13355786375)) (lf 12148170901) (lf 188022797295686) (lf 1126035161941164210)) (node (node (lf 46732801122323) (lf 2031651) (lf 46732801122323) (lf 46732801122323)) (lf 175926223011888) (lf 139103053766869) (lf 141304224686305)) (node (node (lf 1288081172555055118) (lf 1925187) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 44535120453701) (lf 9445746397716005126304) (lf 3375413)) (node (node (lf 4094009381) (lf 17046683755) (lf 4094009381) (lf 4094009381)) (lf 8781650092566125265038) (lf 110016382146554406048989228) (lf 3318163))) (node (node (node (lf 110512261111943) (lf 117658213859356) (lf 110512261111943) (lf 110512261111943)) (lf 4094124059) (lf 136904298930389) (lf 8523833435)) (node (node (lf 117110136283269) (lf 1376363) (lf 117110136283269) (lf 117110136283269)) (lf 811075) (lf 1826911) (lf 3293443)) (node (node (lf 1466531) (lf 131954818023496) (lf 1466531) (lf 1466531)) (lf 745551) (lf 130307497435301) (lf 3375425)) (node (lf 7449468967) (lf 101553901283135817486237712) (lf 62129856897071) (lf 3424615)))) (node (node (node (node (lf 1597575) (lf 3473779) (lf 1597575) (lf 1597575)) (lf 132504104607919) (lf 5704933395) (lf 62129856946225)) (node (node (lf 96216999387271) (lf 2031646) (lf 96216999387271) (lf 96216999387271)) (lf 33538661785629) (lf 14698569883) (lf 1139548160517701820)) (node (node (lf 102265051635858) (lf 139650057355316) (lf 102265051635858) (lf 102265051635858)) (lf 117111478853765) (lf 123710025195735) (lf 3490073)) (node (node (lf 127005338427527) (lf 16644751446) (lf 127005338427527) (lf 127005338427527)) (lf 14832738501) (lf 15503794345) (lf 3539273))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (lf 417811) (lf 121510330785989) (lf 811059)) (node (node (lf 12013707411) (lf 14362001443) (lf 12013707411) (lf 12013707411)) (lf 139100905971885) (lf 68725718556749) (lf 141304359002353)) (node (node (lf 121506572230797) (lf 13423370312) (lf 121506572230797) (lf 121506572230797)) (lf 98531217785703672605851654) (lf 1585320401457348688) (lf 3309863)) (node (node (lf 1532077) (lf 15435915366) (lf 1532077) (lf 1532077)) (lf 7449731087) (lf 1941739) (lf 3359063))) (node (node (node (lf 11208417415) (lf 16644177936) (lf 11208417415) (lf 11208417415)) (lf 2539570) (lf 8191327264458147414166) (lf 17114783975)) (node (node (lf 3556941829) (lf 17046683683) (lf 3556941829) (lf 3556941829)) (lf 12953575613) (lf 139103322218709) (lf 141303956250817)) (node (node (lf 106113677893777) (lf 2031683) (lf 106113677893777) (lf 106113677893777)) (lf 1477224663142154308) (lf 6913040483) (lf 3506485)) (node (node (lf 11879686285) (lf 139654083887216) (lf 11879686285) (lf 11879686285)) (lf 44535523123217) (lf 139104396091597) (lf 3473761))) (node (node (node (lf 756683911430455428) (lf 10469859356) (lf 756683911430455428) (lf 756683911430455428)) (lf 12819325083) (lf 1117012018962530504) (lf 16980598971)) (node (node (lf 10134634630) (lf 16912810108) (lf 10134634630) (lf 10134634630)) (lf 1859779) (lf 53332690001999) (lf 3416479)) (node (node (lf 55528894275589) (lf 117661971955796) (lf 55528894275589) (lf 55528894275589)) (lf 1794253) (lf 61029808136231) (lf 3506497)) (node (lf 12819226791) (lf 123709085573265) (lf 69826438291503) (lf 3178861)))) (node (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (lf 106114751766673) (lf 14698586323) (lf 1657386792662171696)) (node (node (lf 1187857) (lf 1376419) (lf 1187857) (lf 1187857)) (lf 95509714830349899919622172) (lf 53332555817045) (lf 1720444884832075870)) (node (node (lf 119859250946194) (lf 116561118134336) (lf 119859250946194) (lf 119859250946194)) (lf 7822338331541218279556) (lf 140202833862863) (lf 3326235)) (node (node (lf 1384615) (lf 126458870415456) (lf 1384615) (lf 1384615)) (lf 14832738445) (lf 16711983273) (lf 3260747))) (node (node (node (lf 1006706695) (lf 10939924496) (lf 1006706695) (lf 1006706695)) (lf 1482805) (lf 972894631594852500) (lf 2023651)) (node (node (lf 12013756563) (lf 15301640227) (lf 12013756563) (lf 12013756563)) (lf 9298023808194401697948) (lf 105180088500219139439820828) (lf 141304358969569)) (node (node (lf 121506572181645) (lf 14362894422) (lf 121506572181645) (lf 121506572181645)) (lf 127008023060679) (lf 123710025212065) (lf 3260715)) (node (node (lf 1925295) (lf 138553901154406) (lf 1925295) (lf 1925295)) (lf 16040730831) (lf 1941613) (lf 3490135))) (node (node (node (lf 1122313) (lf 10940022812) (lf 1122313) (lf 1122313)) (lf 16711688373) (lf 9076798001593970114710) (lf 2040055)) (node (node (lf 46732801122309) (lf 1376323) (lf 46732801122309) (lf 46732801122309)) (lf 12953559201) (lf 139103322218653) (lf 9482770506746634698944)) (node (node (lf 105563922071696) (lf 17046683715) (lf 105563922071696) (lf 105563922071696)) (lf 1477224663142154248) (lf 1603340847750594628) (lf 3424567)) (node (lf 15906218149) (lf 62128917192781) (lf 130307497500845) (lf 3375461))) (node (node (node (lf 86321394720901) (lf 139648446742556) (lf 86321394720901) (lf 86321394720901)) (lf 1548349) (lf 6376104027) (lf 2072701)) (node (node (lf 18790645768) (lf 13087703092) (lf 18790645768) (lf 18790645768)) (lf 42336097181701) (lf 53332689936415) (lf 3383707)) (node (node (lf 10773348927598900822020) (lf 14227955796) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1053962173398220994) (lf 1612349146650951718) (lf 3227973)) (node (lf 1450033) (lf 114912724066449) (lf 140203907735783) (lf 3285391))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3441009) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62126769446929) (lf 123709085524113) (lf 131407143362735)) (node (node (lf 918828891648401540) (lf 548894) (lf 918828891648401540) (lf 918828891648401540)) (lf 68723570860085) (lf 104576584825608357357961242) (lf 1711436586065690684)) (node (node (lf 1269787) (lf 125356405981236) (lf 1269787) (lf 1269787)) (lf 55531042021381) (lf 69825364418639) (lf 3358995)) (node (node (lf 8412490009117514285188) (lf 139652204838996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7315497029) (lf 16711999717) (lf 3293511))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (lf 132504104607889) (lf 1744981) (lf 16175177937)) (node (node (lf 7674638256168252850316) (lf 548899) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 139100906021045) (lf 68725718605853) (lf 9445881521099734106334)) (node (node (lf 51129237020685) (lf 12885778496) (lf 51129237020685) (lf 51129237020685)) (lf 56630151028807) (lf 1144037465621479630) (lf 3490079)) (node (node (lf 385069) (lf 139653010145376) (lf 385069) (lf 385069)) (lf 6376005711) (lf 16711753897) (lf 3178833))) (node (node (node (lf 9597689991) (lf 13087408144) (lf 9597689991) (lf 9597689991)) (lf 1387141674136125460) (lf 1540282755446358086) (lf 2056371)) (node (node (lf 3556941843) (lf 1925283) (lf 3556941843) (lf 3556941843)) (lf 105565935583406) (lf 123709890978005) (lf 141304224751857)) (node (node (lf 8117414155484147122316) (lf 15435874371) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8486430125394151096454) (lf 9445746397716005191888) (lf 3211569)) (node (node (lf 3288703013) (lf 2031851) (lf 3288703013) (lf 3288703013)) (lf 16040845519) (lf 68727060930605) (lf 3293533))) (node (node (node (lf 9740205138888510980100) (lf 13087506460) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16644473000) (lf 136904298930391) (lf 8523849851)) (node (node (lf 99516339626117) (lf 15033761888) (lf 99516339626117) (lf 99516339626117)) (lf 565315) (lf 9298167940976811344076) (lf 3227907)) (node (node (lf 811043) (lf 125357748158536) (lf 811043) (lf 811043)) (lf 7969930299079227113608) (lf 15906676963) (lf 3309885)) (node (lf 3288719375) (lf 62127843385361) (lf 1957999) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 1597573) (lf 1597573)) (lf 97318524493969) (lf 1728595) (lf 8855513644349823500462)) (node (node (lf 43432789811215) (lf 14362001438) (lf 43432789811215) (lf 43432789811215)) (lf 35738221912093) (lf 14967070931) (lf 1153060609606910172)) (node (node (lf 10404369013426366930962) (lf 131953475846196) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 117111747322053) (lf 105784551419033653416149022) (lf 3408153)) (node (node (lf 6912598055) (lf 14362173526) (lf 6912598055) (lf 6912598055)) (lf 14832771277) (lf 16175128745) (lf 3424585))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (lf 3959857203) (lf 1531270608053633044) (lf 1007699)) (node (node (lf 10109185075051814354963) (lf 13423108168) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 139101174472877) (lf 68725987057741) (lf 9445881518900173848766)) (node (node (lf 88521223397525) (lf 138551351017536) (lf 88521223397525) (lf 88521223397525)) (lf 56630687948871) (lf 53332690051153) (lf 3309861)) (node (node (lf 10994736881380318609442) (lf 131956697071716) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 7449731143) (lf 909419) (lf 3473749))) (node (node (node (lf 10134610055) (lf 125353990062096) (lf 10134610055) (lf 10134610055)) (lf 12685058197) (lf 1540282755446358086) (lf 17114800375)) (node (node (lf 1946329093) (lf 2031779) (lf 1946329093) (lf 1946329093)) (lf 21475369020) (lf 121510733455517) (lf 141304224686273)) (node (node (lf 157236471259162) (lf 1597547) (lf 157236471259162) (lf 157236471259162)) (lf 40136939708425) (lf 9445746397715736690848) (lf 3391797)) (node (node (lf 7315234853) (lf 17047576702) (lf 7315234853) (lf 7315234853)) (lf 1712209) (lf 110016824881924623630434348) (lf 3375457))) (node (node (node (lf 92918464454789) (lf 123155772080156) (lf 92918464454789) (lf 92918464454789)) (lf 12819341499) (lf 136903762026697) (lf 8523833403)) (node (node (lf 810733704834072708) (lf 1925288) (lf 810733704834072708) (lf 810733704834072708)) (lf 1614019) (lf 53332690034775) (lf 3326211)) (node (node (lf 1859747) (lf 16644636744) (lf 1859747) (lf 1859747)) (lf 12175328519692063703106) (lf 1062975421309026468) (lf 3408193)) (node (lf 12819243183) (lf 123709085573321) (lf 69826572574799) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 3539315) (lf 1335443) (lf 1335443)) (lf 132503030849681) (lf 6107619411) (lf 62129856716849)) (node (node (lf 113809185431687) (lf 16912449566) (lf 113809185431687) (lf 113809185431687)) (lf 68723570810925) (lf 16846119067) (lf 1153060608667254972)) (node (node (lf 119857237680274) (lf 12885450816) (lf 119857237680274) (lf 119857237680274)) (lf 125908377247941) (lf 140202833862875) (lf 3522841)) (node (node (lf 783718705347707014) (lf 138552827412566) (lf 783718705347707014) (lf 783718705347707014)) (lf 15906480325) (lf 16712081637) (lf 3162443))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (lf 12550840499) (lf 121510330671253) (lf 679987)) (node (node (lf 14161191059) (lf 14362632278) (lf 14161191059) (lf 14161191059)) (lf 139100905971869) (lf 51132995575837) (lf 141304359002337)) (node (node (lf 121508719730843) (lf 14227767363) (lf 121508719730843) (lf 121508719730843)) (lf 98531217821735768159698950) (lf 193520556818512) (lf 3162411)) (node (node (lf 1925293) (lf 15772467302) (lf 1925293) (lf 1925293)) (lf 100949364644900102929432590) (lf 1958123) (lf 3408215))) (node (node (node (lf 13355901063) (lf 138548129792016) (lf 13355901063) (lf 13355901063)) (lf 20804157478) (lf 9076798002144061571222) (lf 17114783959)) (node (node (lf 5704425477) (lf 17046986878) (lf 5704425477) (lf 5704425477)) (lf 106115691421857) (lf 123709890928797) (lf 141303956119745)) (node (node (lf 123705863938193) (lf 2031811) (lf 123705863938193) (lf 123705863938193)) (lf 12101424440460528091144) (lf 8634112179769926238370) (lf 3522869)) (node (node (lf 15906250925) (lf 16913465468) (lf 15906250925) (lf 15906250925)) (lf 62128917192783) (lf 139104396091565) (lf 3490145))) (node (node (node (lf 1155085) (lf 131951865233436) (lf 1155085) (lf 1155085)) (lf 16845889723) (lf 1117015867454570696) (lf 17114816731)) (node (node (lf 14362534034) (lf 17047027838) (lf 14362534034) (lf 14362534034)) (lf 1613893) (lf 69825498701911) (lf 3449251)) (node (node (lf 10773132750418740527108) (lf 123159530176596) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1695939) (lf 1612349146651181126) (lf 3522881)) (node (lf 12819226767) (lf 132505178595473) (lf 69826438094895) (lf 3309933)))) (node (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (lf 132503030833297) (lf 14295916691) (lf 1657386792661942320)) (node (node (lf 44533509398537) (lf 12080021539) (lf 44533509398537) (lf 44533509398537)) (lf 95509714816837451367415836) (lf 68725987057755) (lf 210015244730478)) (node (node (lf 1286173) (lf 117660629778496) (lf 1286173) (lf 1286173)) (lf 8412634141899923931268) (lf 140202699612375) (lf 3440925)) (node (node (lf 11879653541) (lf 15772418144) (lf 11879653541) (lf 11879653541)) (lf 15906480269) (lf 15369576617) (lf 3293515))) (node (node (node (lf 2617319431) (lf 11275468816) (lf 2617319431) (lf 2617319431)) (lf 33538661834773) (lf 990909030104334484) (lf 2023635)) (node (node (lf 14161240211) (lf 15302156388) (lf 14161240211) (lf 14161240211)) (lf 9298023808194401632412) (lf 105181121531399715726983196) (lf 141304358969537)) (node (node (lf 6936696433977169445004) (lf 15033172035) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 118210990497927) (lf 123710025179345) (lf 3309867)) (node (node (lf 1532067) (lf 139653412798566) (lf 1532067) (lf 1532067)) (lf 14027448463) (lf 68727060930661) (lf 3539287))) (node (node (node (lf 4899020807) (lf 11275567132) (lf 4899020807) (lf 4899020807)) (lf 16711590057) (lf 123709622509781) (lf 16712130777)) (node (node (lf 83418980840616371454885892) (lf 1597608) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12953460897) (lf 139103053717709) (lf 9482770504547611443392)) (node (node (lf 123158188531868) (lf 17047249022) (lf 123158188531868) (lf 123158188531868)) (lf 1477224663142137864) (lf 1603340847750594596) (lf 3473719)) (node (lf 15906349229) (lf 53331750395921) (lf 139104127393965) (lf 3391845))) (node (node (node (lf 95118293082253) (lf 1335326) (lf 95118293082253) (lf 95118293082253)) (lf 35738222026805) (lf 6241869907) (lf 68727732019293)) (node (node (lf 2293780) (lf 109963242962996) (lf 2293780) (lf 2293780)) (lf 55531042054213) (lf 69825498701855) (lf 3178761)) (node (node (lf 99517413531813) (lf 15772319828) (lf 99517413531813) (lf 99517413531813)) (lf 1679437) (lf 13208364209366475784230) (lf 3342661)) (node (lf 35737416622097) (lf 132506252353741) (lf 140203907735759) (lf 3309935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f4a4eec329088d 0x1a824efc7111036 0x104422449e18cce 0x1a14317842a93c7) (w 0xb0c16281c293cb 0x279e31786a08587 0x1f7a4f4c6c50aa1 0x27b640289eb904a)) (q (w 0x1c3437e87b50899 0x21a4f8c10313df 0x13e422640878732 0x8b406c824693e7) (w 0x195c290845293eb 0x27e641887b493ef 0x20c43ac49fb8f16 0x9544ffc70d13fb))) (q (q (w 0x364500c22d01fe 0x281627f89e09407 0x1f44503c8251045 0x14cc505c6851413) (w 0x1b8c395817a941b 0x1a7a507c0070dc2 0x25c0524a118bd2 0x1a9a509c37d0112)) (q (w 0xc7a50ac63f0c8a 0x10e421d85d3006e 0x285e20e86730d1e 0x286609780b30229) (w 0x52450dc2710239 0x27e43864a1d8282 0x40c510c449143f 0x18c412a4a2380ca)))) (q (q (q (w 0x1d84513c6a1144b 0x1ef437b86f9106a 0x18dc2244a298f72 0x1a3c322843a9457) (w 0x28be1168254945b 0x115a518c6710d1d 0x20c44174a338cae 0x112a51bc821146b)) (q (w 0x28a42244a398822 0x28f6208850b1477 0x115622a863f08b5 0x10f222dc5190672) (w 0x201251fc0ed062a 0x290630d8685140e 0xa2c521c0d1048d 0x1acc5184a458c6e))) (q (q (w 0x24444898915148f 0x1b2c36489209493 0x269436b892e9497 0x18ec3474a4d9496) (w 0x29462aa8576949f 0x24b448d846f1239 0x19c435c869294a7 0x1ed441887a894ab)) (q (w 0x1d4440d871e94af 0x1bf4408863894b3 0x296e412876e9023 0x297635f86b3125d) (w 0x29744ed86cb1261 0x297e40f879894bb 0x2952530c6710d25 0x20c43e74a638556))))) (q (q (q (q (w 0x14dc533c82f14cb 0x19c415a869294d3 0x206c3a84a6b8d6e 0x29be3e8853494db) (w 0x14da538c7cf0a6d 0x1dd4539c6f90fae 0x276435c892c94eb 0x1eea52eca5d13ae)) (q (w 0x1d3253bc7ef1016 0x18cc2b04a7993fa 0x29f641287aa94f7 0x16744914a7f8fa2) (w 0x922540c8db125a 0x1ed2541c6f50e9e 0x1f4429c4a6594ca 0x1f5a542c7ab0dea))) (q (q (w 0x2a1e3ba87d78fb2 0x14d2544ca5b0e9d 0x1a7241cc8390fae 0x206c3d64a8b8cce) (w 0x1be43aa8248951b 0x18bc34e4a8f8f62 0x1a82549c4471523 0xc3c21c4a9594d2)) (q (w 0x2a66333869e952f 0x1a4254dc77505a1 0x20c43b64a9d8ce2 0x2a8635b8a60953f) (w 0x1bf4551c76d05a1 0x27f43b64aa5905e 0x2aa610c81c2954f 0x922555c30f0881)))) (q (q (q (w 0x20c44014aad845a 0x2ac62e98696955f 0x1e7a559caa705a1 0x6bc1b7873f0f9a) (w 0xec41da8a92956b 0x2a4e19f801a876b 0x1d0255bc2ab0d25 0x10ea3a0c1af0de2)) (q (w 0xadc3494ab98836 0x2af62f486a29577 0x1d3a55fc4e30875 0x255c00d4ac1904a) (w 0x175434b4957919e 0x1f643aa4ac389ca 0x10ba563c7b1158b 0x202c3d74a8f951e))) (q (q (w 0x15842178ac98fc6 0x138407184409597 0x2a7c4174acd861e 0x2b3e55286a2953f) (w 0x1ec2568ca850865 0xbc45494ad38fb2 0x1fa641887e89527 0x126256ac66d0d41)) (q (w 0x13642a34ad78ce6 0x2b6e31b842e95b3 0x2a8239fc73f035d 0x2abc4174add89aa) (w 0x2aea56fc69f155f 0x44424c4ae189ba 0x2a945084111884a 0x2b964f3844895c7)))))) (q (q (q (q (q (w 0x222643f88890035 0x95a573caa7059d 0x1d34574c6fd0eb2 0x29b44134aeb848e) (w 0x2bb640d882694db 0x1a22577ca6d0d11 0x122c3264af18966 0x2bce2708aaa8917)) (q (w 0x208a57ac76d059d 0x2bde1678a5b94b6 0x2be634486fb1059 0x1fea57dc637048d) (w 0x2bf62fc836f14be 0x20d43dcc81b0f71 0x1e3a580c44715ff 0x2c163e98b039036))) (q (q (w 0x2c2629b8b0786ba 0x1d72585c6710d4d 0x2c3641a875d9036 0x1b9a587c6a104a6) (w 0x1c39d8b119032 0xa9c15a81c29627 0x1c588879a962b 0x208c3444b1186de)) (q (w 0x28243444b178dea 0x1e6a58dc5391633 0x18b42af4b1d9032 0x2c8627b8446963f) (w 0x2c8e3d588250f19 0x94a592c63504a5 0xae40e14b27845a 0x299c3504b298552)))) (q (q (q (w 0x2cb627f8a949657 0x302377c6f10ddd 0x18cc2ae46f18472 0x1eac3ef842b165f) (w 0x1f643de47df8dea 0x111c599c7611663 0x1bf43e78532966b 0x2ce62238b378f6a)) (q (w 0x10b259dc6730c99 0x2c3a59ec4ad01b6 0x14da59fc66709fe 0x282429c4b4187c6) (w 0x1a225a2c6851687 0x2a1c1674b479042 0x246a5a5c5331693 0x23925a6c92305fe))) (q (q (w 0x2bdc3444b4f84c2 0x91c54482ce95ef 0x2d4e116828d16a3 0xf8c29c4b5581b2) (w 0x2c6658c853296af 0x70a5accb330899 0x296c3434b5b8cf2 0x2d7e599825696bb)) (q (w 0x1a1a5b0c46f11c1 0x1f643c94b638b8e 0x2d9e30a868696cb 0x10aa38bc6fb0e2d) (w 0x34c4304b6985fe 0x2a36546882696d7 0x2db6344862f0859 0x1bdc37c88270f62))))) (q (q (q (q (w 0x27d437cc7510eaa 0x1ba437380068ea3 0x1bdc3d6842c8dcf 0x1a2412388270c6e) (w 0x16fc5a246e98df2 0x9f434446f787c6 0x23fc17f89068f5b 0x36414686e88f63)) (q (w 0x2dbe38680fe968b 0x1a125b8c7590dfa 0x1bec3b14b73870e 0xd5a5bac2530ec7) (w 0x2ab25bbc539160a 0x18dc12b4b7981b2 0x1bee37d875696f7 0x23823abcb13035d))) (q (q (w 0x98446c4b1384c2 0x23c25bfc8f916fb 0xf945bb4b8187c6 0x1be637c824696ef) (w 0x2d1414680d90c62 0x2e0e1f18354968b 0x10b239dc73b035d 0x1a125c2c685151a)) (q (w 0x20842168b878c5e 0x18dc5c24b898f52 0x18b42ae4b8b8c62 0x1e6e3cd836e971b) (w 0x2e3e15982a50385 0x1a2252dca5b0d19 0x208c2158b918c5e 0x20223d5c6f50f56)))) (q (q (q (w 0x2e4e3ea88099016 0xd525cac5390c42 0x2e6629c8b97960a 0xd525cdc3e305fe) (w 0x191c1284b9d85fe 0x2e860da82c6973f 0x1c3a5d1c3e315a1 0x1e325d2c74f104a)) (q (w 0x13fc4404ba793d6 0x2eae06c82489753 0x94a5d6c66308ad 0x202c3c84ab39566) (w 0x2daa5d7c7130f23 0x2ebc0824b6b81b2 0x2ece31886a09763 0x1bf43ac882f04a6))) (q (q (w 0x2ed6032883e8eb3 0x2ede12e8a0311b1 0x4145dcc9df0a71 0x27fe4ff81029777) (w 0x10aa5deca7d0e1d 0x1b840034bbf8952 0x27e43a646e18dc6 0x2f0650f844a8dc7)) (q (w 0x2f162088bc381fe 0x2d6a5afcb5f0895 0x2ef407f4b5b8b76 0x2eaa5e4c42d178f) (w 0x14ca5e5c16102ca 0x1ed42254bcd89da 0x1ed63d486fd8dfa 0x97c46d4bcf885a))))))) (q (q (q (q (q (q (w 0x2f4e06c8bc497a3 0x1dc4388c81b0e21 0xb445ebc0ff17ab 0x2f6e06180fe97b3) (w 0x2f7627b8b371641 0x23925efc4111791 0x19c43544be184be 0x2f9623788e297c7)) (q (w 0x2f9e06a80630209 0xd5e21f82f706ad 0x40a5f4c9f31101 0x185c29b4beb943e) (w 0x2dee5bd844a97db 0x40a5f7c6370895 0x2be43bb4bf197aa 0x2fce3338af695f3))) (q (q (w 0x4125fac25f11c5 0x1fc0534bf781aa 0x91c318868897f3 0x1bd43a7882317f7) (w 0x1c5456282468deb 0x208e068874f81fe 0x13e444b4ac58516 0x1134532853697fb)) (q (w 0x2ebe5d7810297ff 0x23da600c31b0881 0x2ffa601c8e509ee 0xe4c2054c0587c6) (w 0x2cf2205c0a90142 0x2a1620884ad150a 0x1be614c80db0df1 0x115a59ec5bf0d09)))) (q (q (q (w 0x9e43264c078836 0xa5c343427984f6 0x29942984c098b8e 0x302e30c82d294cb) (w 0x297e1b78a5f0f95 0xa6443145138a26 0x303e599844a981b 0xb02608c82b1679)) (q (w 0x187215ec2bd036a 0x962160c69d155e 0x30561688c13954e 0x11025b8cb7104b1) (w 0x34c5e24c1785ee 0x306e20d843c9833 0x241260ec29305a5 0x12e437c4c1f84be))) (q (q (w 0x308612f88e68df3 0x1a82611c8310fb9 0x12e43744c258a16 0x18d42af46e98532) (w 0x27fe4ff8258984f 0x113256fcadf0c39 0x15da614c3290a16 0xd72615c44b0c66)) (q (w 0x17a434e4c2d87ce 0x30c625c842c985f 0x42e085810d1569 0x187a417cc23105d) (w 0x206c41a4c23955e 0x30d630281c29867 0x1f82591cb2306bd 0x14642294aed95da))))) (q (q (q (q (w 0x108428a8452986f 0x30ee21184589873 0x30f64f18a570859 0x70a61fc7d90fe1) (w 0x15ba150c2a1055a 0x30fc3c94c4185ee 0x30fe5d8835c8f27 0x310e2f985f51569)) (q (w 0x201a622c9fb06b5 0xca45e74c479036 0x142c4f04bcf8822 0x312e4f6861c9893) (w 0x18d43ec87f10af5 0x18b42bb47bd8f7a 0x112c3de8b5e989b 0x313e1fc85508f7b))) (q (q (w 0x2a343454c5189b2 0x1f8640d87e098a7 0x157262ac7d90fc9 0x30cc3f64c579592) (w 0x1fbe40587ee9867 0xd2c20887b1085d 0xfcc28c854e98b3 0x1454265854a98b7)) (q (w 0x236046810a98bb 0x1a9a62fc5bf0d0d 0xd4c2b24c618bce 0x3196563843098c7) (w 0x1e3a3f1c80b0fc5 0x2bfc4f1478f988e 0x301e22f8c069017 0x65e0fa8055032d)))) (q (q (q (w 0x25ea0fac5d30d21 0x25b2623c9810bd2 0x3122633c9930652 0xd7a405c50b1016) (w 0xe442a84c6987ce 0x1bbe377800698d7 0x4ac09680790215 0x31b628a845480f3)) (q (w 0x15e2637c51b08a9 0x1de43bb4c718aaa 0x31ce1f386208eef 0x15ea63ac4090155) (w 0x1a4263bc3290aaa 0x2bfc2244c798cca 0x2bfe333850b184a 0x3da612cc550e29))) (q (q (w 0x1a8a07bc0f90022 0x206c3f640f99866 0x206e26a843a8fdb 0x315615782a30385) (w 0x30f263dc0db1861 0x27ec1ae4c3d8822 0x1ca63bc872898fb 0x2d6a63fc5690d1d)) (q (w 0x320635786ab0c02 0x2c761b78b1d0ef9 0x2a94624430b8616 0x320e321856e954b) (w 0x18ec3574c858d1e 0x76c0c346ad8d5a 0xcc04341db8062 0x65e0b58196810f)))))) (q (q (q (q (q (w 0x66a0edc16903b5 0x5ac0cc419b82d6 0x6660b6823a82d7 0x182a11dc5bb0cf5) (w 0xbc41a4460b8b6e 0x183e2db860e8693 0xd1a306c5b70c19 0xbd42ab434785e2)) (q (w 0xc8617783208aaf 0xc7a18ec2ef0639 0x119422d431f85de 0x18462db861088b7) (w 0x178a2f0c5b50bc1 0x16d42f245e38b6a 0x61e0b481868bcb 0x6220c2c1690309))) (q (q (w 0x16b42e8418982d2 0x173e2d685ce8ba3 0x64a2e6c5ad0b99 0xb9c186419382c6) (w 0xcce1748332861b 0xcd219bc2e9066d 0x5840bb433585d2 0x17ee2d785fa82ef)) (q (w 0x17e2184c2e70611 0x5840bd45f98b5e 0x5f60b0817c82f7 0x1ba20bcc16102f1) (w 0xdec50b467b81b6 0xed628383b48d5f 0x284a374c5af1885 0x5845074a13802a)))) (q (q (q (w 0x1bb63768006941f 0x1a372c6e5000d 0x1bcc01440078dd6 0x2be38380ae8053) (w 0x6ba375c737035d 0x1cf40d746f38e72 0x74e3a181d2835f 0xdba383c79706dd)) (q (w 0x1e741b747378f32 0x1cf63cf836e8e73 0xe2a1b7c7a106dd 0x1e941db438b8f46) (w 0x121e3e08486876f 0x18e23a1c8130c71 0x205431c4797902e 0x1c8e41887228c73))) (q (q (w 0xeda057c831015d 0x20940e943b79062 0xe2e412838a83a7 0x1d0a243c825090d) (w 0x1f6438a4743904a 0x1c9e3ec87268e2b 0x1e02390c7790e41 0x20743754779903a)) (q (w 0x1c1e40e87068dd7 0x1bca372c81f0dc9 0x207c39b46f3903e 0x1c0640c87008e6f) (w 0x1cb2384c8190e11 0x2064399472d9032 0x1df640c877c8e67 0x1a3c0c8190f09))))) (q (q (q (q (w 0x1ff40d740078ffa 0x1ce63fe8738835f 0x1e1a381c7cd0e05 0x1f343e347858f9a) (w 0x1bb63e686ec8f0f 0x1c1239ec7cd0e79 0x1dac38e47058ed6 0x1da63b587688e3b)) (q (w 0x6a3a5c76b0e95 0xbcc00d437786ee 0xbbe177801a85e7 0x6a3b5c94f0035) (w 0xbc400d42e585ca 0xbd617a801a85e3 0x6a1b9c3730035 0x237c00d437b86f6))) (q (q (w 0x1e764a2801a8f33 0x6a3cfc9350035 0x246400d47a19272 0x1e964ad801a8f47) (w 0x6a3e0c95f0035 0x24f400d47c792a6 0x1f664a4801a8f9b 0x6a3fec9410035)) (q (w 0x211c00d481391fa 0x6e433801a902b 0xdf200cc01906f9 0x3c1be48179156) (w 0x5600a837c801f 0x155a1bec8c7102d 0x23143b5455782de 0xb9645482e48ed7)))) (q (q (q (w 0x1e6217ac16f05e9 0x22fc3ce4799913a 0x1e7e457879e8f3b 0x1e8a3d0c8b30f41) (w 0x234c3d247a3914a 0x1f0646b87c08f4b 0x1f323e3c8cb0f8d 0x230c3ec47cd916e)) (q (w 0x1ff645d87fc8fb3 0x2052409c8a11025 0x217400d4815907a 0x1abe1ba86ae8037) (w 0x15ba40bc0091425 0x126c324868d0b7a 0xbca40cc441087a 0x10ec220841f062a))) (q (q (w 0xa3443d481d89aa 0x8bc3ab481f8516 0x644ab48258462 0x20c64e3800f002a) (w 0x20ec41ec76304a9 0x145c28e8014908f 0x22ae0ef869290cf 0xe5c32288c78bc2)) (q (w 0x1354516843b0882 0x81c2df8c7291bf 0x23fc194890891fb 0x1aac0fc82c69233) (w 0x1b9a49ac6711616 0x112422684190656 0x1424281873c9273 0x243c2f48908927b)))))))) (q (q (q (q (q (q (q (w 0xa3414988609283 0x231e463868e928b 0x14744a4c3f30a8d 0x10e41cb88c6929f) (w 0x8c408480ae92a7 0x53c0468152815f 0x1d3a046c153011e 0x28a44f1408f845a)) (q (w 0x8c63bd83088213 0x281c2af862d0d09 0x104c588495b93d6 0x34c219495f882a) (w 0x285e1f1835e9427 0x2c4625680d315a1 0x414621cbbd0865 0x29f456d824698e7))) (q (q (w 0x19c43554c879582 0x87410981c29913 0x8762788ad48427 0x2b561eb83dd06dd) (w 0x1162645c5c10c35 0x13cc2994c8d8c8a 0x179c27686a6991f 0x1d5e11987569923)) (q (w 0x233c4e3821310a9 0x1cf43fb85d08427 0x325627d836e9927 0x13c410e8a670a65) (w 0x8d412a4c97893a 0x326e24e842a9933 0x327624e84f10a65 0x2a7264fc6571911)))) (q (q (q (w 0x250c4ae855d0b7a 0x323a650c2e705da 0x32407f4ca3893a 0x329e1cd85e0994b) (w 0x29f451a89e70859 0x279e29987d10f9e 0x952654c51f1061 0x27f42168cab8c6e)) (q (w 0x3fc387870d14fa 0xa7c0d78764995b 0x32c6003870a995f 0x1a8a659c3990111) (w 0xcec1b34cb589fe 0x32e61cd8692996f 0x2a5a65dc33913ed 0x3b45494cbd89be))) (q (q (w 0x126421d84530166 0x32f441884cd0a3e 0x106c46784611976 0xd7a65fc6570ce2) (w 0x3b421d4cc18f1e 0x331606286ec9987 0x1554663c5e90aed 0xc8c19e89bb1993)) (q (w 0x5400c87a29997 0x18c41294ccd801e 0x1f403880aa999f 0x2a742de861a99a3) (w 0x335603f80a099a7 0x22f266bc3dd0a71 0x33660b081670abe 0x53a66dc4ff1129))))) (q (q (q (q (w 0x337e41d8cdd8e52 0x1d8c670ca35144d 0x1572671c7db0f9e 0x250c4ac8ce58b7e) (w 0x14e2673c2e705da 0x1a1c4e44ce98956 0x317a4e4c5ad0b66 0x30c21d4ceb8cce)) (q (w 0xe64019831e99db 0x33be0758149087e 0x10ea678c5b30d09 0x33d60758cf388c2) (w 0x114a67bc66b0d11 0x7a434f4cf98cb2 0xbac173842a99f7 0x1c1c3fa85ce99fb))) (q (q (w 0x33fe0e587f58b5a 0x333e0f28ccf19f5 0xfb61f687070f4d 0x1dfa2e7c1cb0b9d) (w 0xb9c01283090dde 0x340635a8b0a8613 0x327a681c5b10abd 0x1d2c1b74d058d6a)) (q (w 0x341e0f282588e97 0x1a32678c5ad19e1 0xc143ef4d098392 0xa0c67b4d0b8b92) (w 0x32c665880de9a1b 0x343e0f481e518e1 0x34461d683b30aed 0x542689c5550ab9)))) (q (q (q (w 0x24c0a94151821e 0x32406284c29a2b 0x1e6c39c86e70f8a 0x33ce20d8cf29a2f) (w 0x346612886470d25 0x18d42ae4d1b8556 0x347e21483089a3b 0x10fa690c3890ab9)) (q (w 0x9f41674d238836 0x349e2de868e9a4b 0x1a1a681c5ad1a05 0x33d2694c5cb0392) (w 0x2e343434cf58836 0x34b634185649a57 0x542697c283059d 0x2c7c694415183ce))) (q (q (w 0x543ce41e78b96 0x3422694c00f0032 0x1c5407f4d098396 0x106c075843e9a63) (w 0x33364948ccc9a67 0x34d62d685b10ab9 0x13aa69bc66f0d3d 0x2c2a275c43d072a)) (q (w 0x1ad45304d398bfe 0x34f600c82f09a77 0x34fe39e87f70b99 0x1f326a0c9df0205) (w 0x264400c800f002a 0x14dc582835e9323 0xfec1878366960b 0x116428f80491062)))))) (q (q (q (q (q (w 0x106c32b8cbb08a6 0x106c22e4d43867e 0x2c1e58385389a8b 0xb3a6a3c4130855) (w 0x4126a4c7110ee2 0x27f46704bd597aa 0x1b0c1618c8099c3 0x1c4c3c8835e9903)) (q (w 0x353608183e51a97 0x15726a7ca350d41 0x2c345024d5195da 0x10f41ca831e9aa7) (w 0x2c0728d558876 0x114c02b80f49aaf 0xc7a6adc4571ab3 0x10f41ca8d5d801e))) (q (q (w 0x1d8c3f94d5f8876 0x2bda6b1c2531ac3 0xb3a6b2c4b30526 0x13c439e4d6796ba) (w 0x34c4f34d6989f6 0x104c64d4d6b895a 0x106c231843a9937 0x35be41d86a29adb)) (q (w 0x35c636382b71585 0x1f7a6b9c6b31539 0x35cc34985bd0936 0x16fc3104d758ce2) (w 0x35e60698cac9aef 0x14e26bdc4ab0a65 0x12cc29943df87be 0x200640085fa9afb)))) (q (q (q (w 0x14da6bfc4ad1af1 0x1f7a6c0c10513be 0x15726c1c4ab0b7e 0xcfc69e4d8593d6) (w 0x543e34d3d8672 0x14e26c3c9c30032 0x27f412a4d8995aa 0xbc26c6c76d1b17)) (q (w 0x106c51f4d8f81ca 0x36463348684947f 0xa442e38a5b05a5 0x16e62dc85569b27) (w 0x10f2551cce11545 0x7e43074d9581ca 0x366664f8b0b1b2f 0x28ca6cdccb91ae5))) (q (q (w 0x199c5714d599ab2 0x367621182f295c7 0x299e2998a670d39 0x5226cfc32106cd) (w 0x137c5184da18102 0x1c840954da38baa 0x369627f8ace8e43 0x40a6d3c789066d)) (q (w 0x7fc1684da980be 0x36b60698c309b57 0xb426d7c3510205 0x17242ae4db19a1e) (w 0xe5c18f45c985f6 0xd5402f83369b67 0x344429b4db586be 0x36de02283329a23))))) (q (q (q (q (w 0x36e63b686311b15 0x94a6b2c2cf1aca 0x64412b4253831e 0x36f639f86ed1b77) (w 0x36fe1d483a50aed 0x1fec2fd4d119a22 0xb9c1aa89328ff7 0x13f429b4dc185d2)) (q (w 0x371628f84529b87 0x10ca6e3c1cf02ed 0x1a1a6e4c30701ae 0xf0c1a34dcb851a) (w 0x3c1784dcd8b02 0x10f426984c70162 0x4726e7c0570872 0xf8c2984dd18172))) (q (q (w 0x375627c88809ba7 0x29026ebc3ef0a9d 0x20ca520c5e90cce 0x199c1604dd98e86) (w 0x281c62f42c18bd2 0x4f40444ddb9066 0x2a40ea802f073a 0x199c56f402f8146)) (q (w 0x135422040898b7e 0x7562b488c6827b 0x2b7e3dd88090c35 0x33061f38cc111f9) (w 0x1a9a6eec5bf1a55 0x27e42244ddf9b9a 0x37726f1c7cf1bc3 0x18bc2244ddd851a)))) (q (q (q (w 0x16fc6a8868c9bcb 0x378c2994de7851a 0x37ae2de855c9bd3 0x2f8a6f6c62f1631) (w 0x27e44f14def8d72 0x37ce1f486209be3 0x2e526fac4f91bd1 0x2ffa5cac20707d2)) (q (w 0x37de1f184f90652 0x37e622b83c1068d 0x37ee329842308b2 0x37f62f583270aed) (w 0x61a6ffc4ff1579 0x37a2700c0390ad6 0x381658c8e038c5e 0x14da5a1cb430d19))) (q (q (w 0x106c22c4e0789f2 0x38607087989c13 0x1e62705c46911c1 0x3782706c0ed01ca) (w 0x14dc59687cf0c5e 0x284e17f8a12965b 0x29526f0c3290899 0x14ca707c2b109c6)) (q (w 0x73c3fa4b2b9656 0x384e49c879a9c23 0x17bc19283b5076d 0x15da1daca3513f2) (w 0x385622683b794ee 0x1e6a672c55519c9 0x29dc2bd4e178e5a 0x386e1b884e89c33))))))) (q (q (q (q (q (q (w 0x30bc557caaf0c35 0x106c21c4e1d8bd2 0x38863278c889c3f 0x10e2711c6bf0d55) (w 0x2ae2712c46b0626 0x1946344ab988be 0x27e43f48c2a98d3 0x37c66f8870c9857)) (q (w 0x53a713c4d50d2d 0x30cc34f4e29824a 0x38b662b842e9c57 0x10ba717c0651859) (w 0xbfc2194e31965e 0x38d62aa855e9c67 0x37a2070c0e701c1 0x127c27780e7882e))) (q (q (w 0x2d5c504868c9c6f 0xb4a71cc4af0b8a 0x38ee1488d099a12 0x95464c818f0ead) (w 0xb842a4475784b2 0x14641f782e18a8e 0x38fe202854e9c7b 0x12142164e4188ca)) (q (w 0x1944224e4388fa 0x91a722c1570206 0x34c43aa4e47845a 0x124c07a84569c93) (w 0x2562725c653092a 0x27d413e828d0d26 0x36421787b30df6 0xbac2318663126e)))) (q (q (q (w 0x2e47254e4d85ce 0x125424b8e4d08ae 0x1256329848d0926 0x10ea725c6d70a95) (w 0x2372726c439006e 0x394648b8e4f84c2 0x97c46e4495892a 0x125472ac8fb1ca7)) (q (w 0x310e62180fe892b 0x337a72bc0d3095a 0x3d272cca0509fe 0x1c5c07f4e5b8172) (w 0x397e2558cfc9cbb 0x1c5c07f80d91ca9 0xba4175844b0f7e 0x97c47d4e619276))) (q (q (w 0x399646e8a2f1cc7 0x112c3df8e678ec6 0x3fa734c2e905d6 0x1d8c5174e6b81a2) (w 0x112c737c7bf1cdb 0x39a6734893a9ce3 0x113a37ec6fd0ed9 0x10ca739c50b1452)) (q (w 0x28a273ac0d3095a 0x1acc4ae8e7789ee 0x39e617482eb0896 0x39ee4a885a311b9) (w 0xb9c174835507c6 0x12547344e7d8f22 0xba43da8e5e892b 0x2d9c34f4e7f85d6))))) (q (q (q (q (w 0x1dbc4198821059a 0x8b414687431022 0x3a0633382ed05d6 0x3a0e17582e90895) (w 0x33f2742ccdd0f7d 0x2b1c1234cfd8972 0x3a2630086ac9d0f 0x3a2e20284650a8d)) (q (w 0x3a3607483150881 0x15323d6c7ad04a1 0x3a463668e8f8812 0x2574333881115e9) (w 0xbb417585470d82 0x2552749c28d045a 0x17f43534495892a 0x13e47424e958caa))) (q (q (w 0x20445a34e859d06 0xbb4175822d051a 0x3a5e28d895c968f 0x3a6628c83ef0a91) (w 0x39ce17582e91ce5 0xb9274dc51d0d59 0xfcc74ec019001e 0x319663282469d3f)) (q (w 0x2062750c0db048d 0xac434b48198626 0x3a9615886929d47 0x10fa74fc3ff1d3d) (w 0xc4c21e456d8ada 0x3aa613881189d4f 0x1a42755c4e30d29 0x3ab62ed8671055e)))) (q (q (q (w 0x3abe05980e905c9 0x1a4a758c83d0f7d 0x45c2718a1b9436 0x2c82759c6b30ce2) (w 0x2c8617582e91cee 0x106c72684e3022d 0xb94590893b08c6 0x286a590ceb312ba)) (q (w 0x11b426a8e4d0c8a 0x24fa50dc2e50d92 0x64a50dca1b1642 0x1a6c37987310aee) (w 0x19bc2998289199e 0x1f4416782d1164e 0x1d8c3f48a351022 0x1ecc3d48a7d0eee))) (q (q (w 0x229c17582e90856 0xbb417380051296 0x3646214005845a 0x1a6e1738e5311f6) (w 0xbb417586651021 0x229c3308692914f 0x1ea437d89f504fa 0xbac06c842f0f66)) (q (w 0x2554453c22d05ce 0x1a6c24d8e5311f6 0x12544aa8a1b126e 0x252e3648ae08d37) (w 0xb9c174806516ed 0x2c8613a811c9437 0x1f9a5bbc3f50a9d 0x287c07f4eb38df6)))))) (q (q (q (q (q (w 0x115c1e08458943f 0x194c23184569d6b 0x3ae667185329d6f 0x1464290893f12ba) (w 0x144ae4ebb89da 0x24dc49f86631616 0x117475b84670786 0x163298ebb08ae)) (q (w 0x126c6b688a7126d 0x2cc48b8e55000a 0x253400c80b9017e 0x1b243598526800b) (w 0x194c22b83710d26 0x39d275dc0b9017e 0x24dc432853314fe 0x136426f84e5127e))) (q (q (w 0x3aea53fc2e70936 0x2eb275dc6930cc6 0xe6c53f869109da 0x2fc32980051d76) (w 0x2f744ae40058172 0x13641cd893f1ae6 0xe6e17582e90936 0x1a4c3648e79127d)) (q (w 0x16e21cdc39b14ff 0x193435385670c06 0x257432786b31ae6 0xba459c8bdd09da) (w 0x126c05e80bf05d6 0x91c52c812a817b 0x219460c89368257 0x2f449f84dd09aa)))) (q (q (q (w 0x39cc44340bd85d2 0x6405e8a7e8acf 0x393c002893b0736 0x20bc2ae4005929a) (w 0x16f42ec89430d42 0x146400c84d90d2e 0x24ec233845709da 0xb9c4a686c90ace)) (q (w 0x2f605c80bf05da 0x221c27f8cdf0d41 0x41c05e893f12ba 0x137c6b640bd92ba) (w 0x199433880bc8737 0x3882002c0050c76 0x36c63240bd8d66 0x1d522b3c2e705d6))) (q (q (w 0x23ec4fa814f0e4e 0x24dc08c82b7110e 0x13b41e080190736 0x41c4a6845708b2) (w 0x9f405c80bf0166 0x23ea1cdc65304e2 0x20be15b8137114e 0x39d425687210f65)) (q (w 0x24dc417886501a6 0xe6c2338463127e 0xe6e13e810705ce 0x23ec15b8c1910c9) (w 0x3a0c3df86fb13ea 0x24fa390c27d05d2 0x221c21d846d1d0a 0x1c8449b8ea9026e))))) (q (q (q (q (w 0x2cc083839b1276 0x11b440d4137817e 0x1a6c09b80048737 0x4aa002c955092a) (w 0x4ae116829901a2 0x4de21d83950879 0x3952275c4eb0875 0x256425981070256)) (q (w 0x1582095c865127e 0x2aa34dc7530fc6 0x2d5c1e78951044a 0x1c8650d88450a72) (w 0x1c82417c777059d 0x8f414682631692 0x4cc09a8e550592 0x256421d849b005a))) (q (q (w 0x3abc21e83151266 0xb944aa80050256 0x39f43dd4133927e 0xba417581358896) (w 0x24cc2d388dc8e43 0x106c49d8721114f 0x4ce49f89550266 0x3942390c34113ed)) (q (w 0x24ca099c9550266 0x118c237893b026a 0x24fc17582e90266 0x3a1449d413392aa) (w 0x3ada09ac93f08c6 0x37d449d4a1b8a42 0xbac72c895d1436 0x10ec24d80b9020e)))) (q (q (q (w 0x4d409b8019017e 0x3abc09980bf110e 0x1254083894d0256 0x24fc002895912aa) (w 0x4ce5ab89508257 0x8b440841358d76 0x97c35388fb0cca 0x29f43e888dd026a)) (q (w 0xf0c72f89330f52 0x1484519845d08d2 0x194c25582ed05d6 0x20441168e549437) (w 0xbac52cce5f0f52 0x286c4ae866705da 0x256449f89551cb6 0x286e0958937000a))) (q (q (w 0xb3a52cc66714b1 0x108c07a4a7f9b1a 0x37025eeca1b175b 0x397c1f187af0f22) (w 0x285449986bb12a2 0x306629083c30672 0x1f4409a8b210d55 0x11a472f893314fa)) (q (w 0x12ac2908c1908aa 0x4d621186450ca6 0x2f7409a8a5912b9 0x125417682eb1436) (w 0x4ac49b893f12aa 0x4d649d800512b2 0x14e41f185911265 0x1ac435d89510c1e))))))))) (q (q (q (q (q (q (q (q (w 0x6ec13d82750d56 0x162c0994a1b8ca6 0x11742348933068e 0x4746e880bf1466) (w 0x221c502895d1436 0x28d449d86530956 0x397c53e87d10f52 0x2fe49b8959127e)) (q (w 0x397c53e87d11af5 0x2fc2768959127e 0x255424a8135126e 0x24dc73f80050256) (w 0x144ac893f0256 0x4ae4a68e9e817f 0x4ce13d82750d55 0x254424d812b1d25))) (q (q (w 0x4d63338e81168e 0x24ec502cb35145d 0x13b417582e90a36 0x199c6ec89e09437) (w 0xbac2768a1b12ba 0x15da519c22d05da 0xba42f48a111866 0x164c46e4a5985da)) (q (w 0x97c51988fa9643 0x202c4434b3591ba 0x119c236893b126e 0x2c844a3488792b2) (w 0x1f9c3bb82d0968f 0x4d472a4bdd99ce 0x2fc4438e4f122e 0x25540028959092a)))) (q (q (q (w 0x4d459a8958826b 0x4d600280bf12aa 0x125617582e9089d 0x1102443c1590a99) (w 0x3ac42254b3589a6 0x318260cc2eb05d2 0x1fa440885770cca 0x318617682eb05d2)) (q (w 0x339c632c59d11b9 0x146c3278c610fba 0x23ec1168c191276 0x25444a38c198d7a) (w 0x1446e85930b46 0x255405f813512ba 0x115a002c9551ca6 0x47205fc45300ae))) (q (q (w 0x47209ac55704f2 0x118c05f82790926 0x9e632980110836 0x119c35e851b0a9d) (w 0xf3c432893f1c8a 0x24dc5ce8cfd1cbe 0x2b4c664895d04f2 0x1f9438b87e916ca)) (q (w 0x254467387e70fba 0x250c49989470aae 0x16742d385930b46 0x144a682e911ba) (w 0x4409a427992b2 0x106c32980bf0926 0x31944a6800508c6 0x155e1cb85e0826b))))) (q (q (q (q (w 0x9ec2718eab0872 0x47408b81b504e2 0x124c09a858b0b0e 0x4420d8463017e) (w 0x4d613c8653000a 0x319617382e91705 0x45e00884dd022d 0x45c2a383cf1b81)) (q (w 0x1b2423380bf0842 0x398a08bcc65127e 0xb9c175842f01b2 0x3a5c49f4cdf8f5e) (w 0x1e443f78c651992 0x16744a182e919be 0x168c4a885a71266 0x1fac4f58ca099bf))) (q (q (w 0x70c08d85770572 0x1a9c0fc83790bce 0x19c464f81331b32 0x22a4174895d0d66) (w 0x251c32982ed129a 0x1fc45b281168237 0x254466f811b1992 0x169c2d189431266)) (q (w 0x2c844a388dd0b3a 0xba413c8135126e 0x1632980050022 0x2fa08bc0d9085d) (w 0x46e329841b08c6 0x2572099c28d13e9 0x1c9c3b0413598c2 0xae612a814f04f3)))) (q (q (q (w 0x186a590c05508b1 0x45a4f6c55d13da 0x339a08bc2e705d6 0x147344c618fc6) (w 0x25443338a58800b 0x1b24369895d12b2 0x13b42a34a598d7a 0x28b42b4813c99bf)) (q (w 0x174c2ea831e99cf 0x3636032810299fb 0x365e3538d970d55 0x5ac02d4dd18c9e) (w 0x106c2308cbc9c43 0x393e0d082509c8b 0x2fa002c00512a9 0x1a5a72cc63b0c8a))) (q (q (w 0x8b43a14c6b98d6 0x397e14982ce9cb7 0x4aa734c3f90a91 0xc4c220412b802a) (w 0x39d620f843a9ce7 0x4aa73cc0151d39 0x39e2095c3f3129a 0x7bc315494d929a)) (q (w 0x178e0f085e283df 0x2ada56bc51515ad 0x14644a64e798da2 0x146467c4e7d8a2a) (w 0x159a67cc3410836 0x136c4ac88650532 0x1a3a2b3c49b09b2 0xe4421c8e7f8c8a)))))) (q (q (q (q (q (w 0x3a0448b4e83871a 0x1b5c4ae895912a2 0x3a1635e86c90da6 0x25443af87ef1991) (w 0x168c51789471286 0x257417485930b3a 0x8f416482631436 0x151c7288a1b92aa)) (q (w 0x39464aa8e8509b2 0x24da519ca3312b1 0x151a2b3c4d30ace 0x3a1472885671466) (w 0x2d8a2b3c955045a 0x159c72a4a338522 0x332409a456792aa 0x250c1168a1b026b))) (q (q (w 0x167447d8917128e 0x237412f82610b26 0x2d8e3f4895505d2 0x19444ae8cc7128d) (w 0xbb41748b630c9e 0x1e5a5b1c7e912aa 0xbb417586671cce 0x27d449b4797845a)) (q (w 0x231c65084d504fa 0x23742ce8c190ce2 0x159c4ae8e5311f6 0x2d8c3ee874d0c26) (w 0x20f43f9456792aa 0x159c2f4857716c7 0x395411682ed05d2 0xf9c30f456792aa)))) (q (q (q (w 0x159c5a34c19840e 0xba4502456792aa 0x39ea502c4ed05d6 0x39522b3c9550ace) (w 0x159e4aa85671d0a 0x23ea5a3c421017d 0x24ec502c25f140a 0x168c4aa4ca19cfa)) (q (w 0x256426488c6998f 0xde46e8895d1d02 0x318431c4e5192a2 0x167472886650ce6) (w 0x23ec48b822d0b26 0xbb4175825f04c2 0x25546508cc712a2 0x3a14731463991ba))) (q (q (w 0x23744aa863918c3 0x1e2c3f481348c73 0x23ec116806506b2 0x250c17382e904be) (w 0x4d62c989470b3a 0x2544499884518c2 0x4ac1f783bb07ea 0xf3c4aa8639129a)) (q (w 0x37021acc8dd0ace 0x18e62bb87f116ca 0x17a417682e90696 0x19444a3864f12ba) (w 0x126426489589287 0xfbc47d894d0f2e 0x144a1893304be 0x18ec46e8567079e))))) (q (q (q (q (w 0xd64327895d0c7e 0x199c33d479792aa 0x256449b886511f6 0x132426384cb04be) (w 0x1e5c4a8812b0932 0x18ec46e8567000a 0xd64327895d0c7e 0x194c49d8a0512aa)) (q (w 0x164aa88dd06b2 0x98447d8a1b122d 0x4ae46e895504be 0x4d21accb030ee1) (w 0x4ac46e89511286 0xfe449983cf12aa 0x14200884507fe 0x161c5ee412b8ace))) (q (q (w 0x245c1038a59128e 0x211409586c90dae 0x141ff840112a2 0x3982002c9550ace) (w 0x14236893708ce 0x319449f400592aa 0x164538791000a 0x16002875f1cc9)) (q (w 0x912095c28d0489 0x1d8c6b741359582 0xba42f486388acf 0x29a435142ed85da) (w 0x19ee2558b448c73 0x4023cbc0810155 0xadc0fa4845977a 0x1473d41f58ce2)))) (q (q (q (w 0x229e6c287b6800b 0x114a49fc4f90a65 0xc4c70f4943868e 0x160028954929b) (w 0x1a3a4acc42108ad 0x174e33885d30d6a 0x28162ae849b1a4d 0x10e250dc2410e85)) (q (w 0x1adc5184a5989aa 0x149a5eec4d5177b 0x13e4223452786ea 0x34e2630c2eb05d2) (w 0xa341674c658a3a 0x1c603883669943 0x1e82663c0d901fd 0x25fc00a800f0032))) (q (q (w 0x115c1a28d9c9a4f 0x2aa269cc65908aa 0x11f41b7420d841a 0x3743774aa98712) (w 0x12ac3d54d6f819a 0x107c07286f08f57 0x13242108ad68de3 0xfbc1fc801495af)) (q (w 0x367651582549b0b 0x70a6e0c9f913fa 0x1a4c34781df04de 0x21dc27189809c3f) (w 0x361a728c0d101b2 0x91a6c3c9c3001e 0x10846e24825904a 0xa645784dc58cae))))))) (q (q (q (q (q (q (w 0x134c54b4af18cce 0x9140e7868c952f 0x394e5038ac1052e 0x226a72ac4f715c9) (w 0x5940954e6184be 0x186429a412b82c2 0x31dc53b844c8c33 0xa4c58c4a778652)) (q (w 0x352407f4e638966 0x28fe2308a3e9a93 0x3522732c2ff0ac1 0x2a442244e6784fa) (w 0x106c2308ea69523 0x5940b182569cf7 0x398673088cc9cfb 0x17f62fe865517c5))) (q (q (w 0x1a7a07cc0f90af1 0x13dc34e4e81961a 0x16fc4644e858cce 0x16742d188bd19b2) (w 0x3984095889e9d27 0x226c13088cc8257 0x3a5e560812b1146 0x3a5e74b875b1cf9)) (q (w 0x2de453cca791cf9 0x3a76730889f02c2 0x3a7e1cf81e10bc1 0x227a66bc4a919ad) (w 0x1a4a5e5ce611796 0x138c42d4ea989ba 0x3abe13e828b0d26 0x3aac75dc645087d)))) (q (q (q (w 0x16f417b885b09c6 0x158406180d104fa 0x27ac124824519b2 0x31dc3f987eb0df6) (w 0x164c45688bd1182 0x5940b185a70b3a 0x398444f816702c2 0x3a5c4688e9d1162)) (q (w 0x3abc44f485b9136 0x180462a4cd99cc2 0x3a761dd85509d2f 0x1542757c3830985) (w 0x233275ec40508d6 0x168c44d485b90b6 0x3b06061843c9d7f 0x3acc7494ec385ee))) (q (q (w 0x2344451812b8256 0x4d2759c6b30d7e 0x39f4338875b19b2 0x984451812b11a2) (w 0x226c0b081651d66 0x22e2095ce61113e 0x10e452c849b16ae 0x3a4c2b088d105ee)) (q (w 0x1fac3f889eb0fae 0x4ac46a85e90af2 0x164c45e88ad1182 0x58c44d859d0b4e) (w 0x3afc464816702c2 0x216c45a84630836 0x4ac5e588b08257 0x1364635412b94f2))))) (q (q (q (q (w 0x106c22f881a826b 0x58e1588ac282c3 0x3342095c12b1199 0x178a0b2c157080e) (w 0x106c75b4167873e 0x216e35c8eac8bc7 0x25322fec6b50bf9 0x1b3c0b1489b88c2)) (q (w 0x227e360894e82c7 0x388a451c38f1d05 0x119474c48ad8c9e 0x7d635a81f49163) (w 0x1aba45ac5ad1551 0x32c05746af899a 0x32e235881c815f 0x37ea40ec4b51a15))) (q (q (w 0x19c46cd48b98022 0x23062328e3c917b 0x350a464c5ad1925 0x195c6cc48cd88c2) (w 0x79e0e381e691a3 0xed246ac2051b25 0x13dc59643b58a0e 0x253e3598d74929b)) (q (w 0x149629283790a51 0x22f2294c41f1aad 0xf4c1da48bd8d66 0x23cc0398854876b) (w 0x23cc036895680e7 0x2aa60588c3a94f3 0x2cb624e84a906dd 0x2f2e09580cf1989)))) (q (q (q (w 0x1a5c68c86450ad9 0x3ac15b84e30d26 0xe40d081868adb 0x1a5c32281dd087e) (w 0x3ac15b8abb1a32 0x3a7c0a44c3b89c6 0x922649c69718d7 0x2c8c2154cc582ea)) (q (w 0x334635b8b0a9647 0x47266cc6c11d1d 0x76c0c381470016 0x19cc2688aba830f) (w 0x350e1cb86969a17 0x2cb26abc4070aa1 0x4ac5b4842f1ade 0xca420c844a9adf))) (q (q (w 0x1a6e34d82489aeb 0x30c26c9cdf101fd 0x18c431b8689151a 0x2c9659285789b33) (w 0x4dc01c856b063d 0xf8c2df8b429b37 0x37ee19485769be3 0x26b46944e238aaa)) (q (w 0x175c15a8696935b 0x101423585469a53 0x135c0ac85509c7b 0x398636c840508d6) (w 0x16fc5ab895b0fa1 0x1cdc3e585109cfb 0x1f2e194844a8a23 0x1572741c9fb0895)))))) (q (q (q (q (q (w 0x18cc17d8e8f8b82 0x363e0768d8e9d27 0x3a6632b842108b9 0x29f425a8b730855) (w 0x13e44cc4ead940e 0x13dc44c4eb389fe 0x2b92759ceb3111e 0x2c7c62f4eb78a16)) (q (w 0x160c2db8c34963f 0x3a742a54c358caa 0x3afe3598b0a9d3b 0x1532762c4dd0d29) (w 0x187a763c3ff09b6 0x2962764c1e503da 0x29a46174ecb88be 0x3b36148868894d3))) (q (q (w 0x3b3e024804d08a9 0x2ad2611cc230d45 0x15842af83870b86 0xcf461c43878256) (w 0xc540384ed18cb2 0x240358d9e80e3 0x19b4280869c9da7 0x3b5628184488d3b)) (q (w 0x2ad276bc7890669 0x3b6609585010a0e 0x3b6e20083f5001d 0x14ca76ec649087d) (w 0x42a76fc5370706 0x4ac03c410b8256 0x1ba609586e880f3 0x1a370c12b0dc1)))) (q (q (q (w 0x4ac37240078256 0x257e095895e8dcb 0x1b9a377c12b0ddd 0x4ac37646e78256) (w 0x1cfe095873e8ddb 0x1d02046c12b0119 0x4ac39d47418256 0x1bae09586ea8e77)) (q (w 0x6ba379c12b0de5 0x4ac49c41af8256 0x2ad60958ab49273 0x347a657c12b195d) (w 0x4ac68b4d1f8256 0x32c60958cb09a2f 0x36f2184c12b0611 0x4ac3ab4dbd8256))) (q (q (w 0x384e0958e128eaf 0x2ad2095c12b1049 0x38c3cc482587a2 0x13fc5d98b509dc3) (w 0x1bb439a81929dc7 0x3b9e39c87c49dcb 0x53a091c123029d 0x48c75780cd021e)) (q (w 0xdbc383871d0f86 0x14cc29b8edf0752 0x1f5c3b687230b5e 0xb3c4aa80cd8eea) (w 0x19bc10e89e10d46 0x48e77184ff0d42 0x2ad2757c6ed0e7d 0x35b2101c3ed0406))))) (q (q (q (q (w 0x14cc49d89370936 0x29f43eb8c61022e 0x1dbc3ba80cd13f2 0x30c09182cf0eda) (w 0x874350866f1dc6 0x33627f86a313c2 0x20ea08bc0d916a1 0x3360668123905e)) (q (w 0x3e2630c11d028d 0x1bfa771c5550bd2 0x1cba37fc0670dc2 0x1c640a84ee98dda) (w 0x54637686e70e7e 0x187a775c64f1d7d 0x543fe4eed87c6 0x1ff64cf8019001e))) (q (q (w 0xd524cfc6ef06dd 0xb8a777c3d1064a 0x1fa45924ef182aa 0x3a045934ef38ec6) (w 0x350a740c18f0bea 0x3a5c6f74d43872a 0x3bd61c783669d2f 0xc3c09b8e4d0056)) (q (w 0x364068886a9def 0x1c1c3e184bc9df3 0x34e41a384548f87 0x91c0118a0e9df7) (w 0x6ec15d4efd848a 0x13bc3cd4eff8362 0x36c5fd4f0189ea 0x2fee5038ac10972)))) (q (q (q (w 0x267a750c28b1d41 0xac1b34f0385f2 0x10fa782c3150882 0xa1c55a4f0781da) (w 0x1e6c3c083349e13 0x3c2e3338a10866b 0x1a42044c5e90111 0x1ba2786c5b50b76)) (q (w 0x3c3e34f89e10a0a 0x194c08d841b1285 0x3c4e2e38ab49e23 0xd5278ac6351bf5) (w 0x1bbc76b4f178652 0x37be32a8dee9daf 0xbc278cc27d04a1 0x2a8a01bc0370166))) (q (q (w 0x39dc22640b389ee 0x135c2a64aa389ee 0x3c76655844a9e37 0x3932765c41b1d95) (w 0x5da78fc4d50836 0x27f45174f218046 0x364a792c76d1e47 0xa243a04f2781b2)) (q (w 0x2a241664f2984fe 0x3cae1488ab49513 0x3cb633484a30d09 0x2ad202cc0591641) (w 0x9844774b218bda 0x3cc606980fe9e5f 0x1a8a799cae7145d 0x13dc73b8a2b108e)))))))) (q (q (q (q (q (q (q (w 0x3cde736883a9e6b 0x27e43e54f399e16 0x28ac2ba8b0e9e77 0x3cd427b8e771546) (w 0x29c61f18a708aeb 0x270e4e185a311dd 0x17a43338ddb0d3d 0x229e45389e2961f)) (q (w 0x199c3f788371421 0x15745d383549e7b 0x3cfe3348ab4974f 0x2ad27a0c7d116ad) (w 0xb427a1c5c30b82 0x28ac4234bf197e2 0x3d1e4f08a291e8b 0x1a147a4ca8d16d1))) (q (q (w 0x2c065808c2e9e97 0x37ea7a6c3db0c41 0x2c0441a86330fda 0x3d3e19485e9185e) (w 0x1aa40e081bd058d 0x16ec330865d139e 0x2d5a0decf2f0b6e 0x35842be45b78fae)) (q (w 0x1d422bec32904ae 0x45c4bf465d81b2 0x243415d822d09c6 0x24a40e081b704be) (w 0x16ec2da868f1e5e 0x23bc3308f0d04fa 0x26dc79c890c822f 0x270c0de859304be)))) (q (q (q (w 0xd1a08bc1171396 0x45c477405380a6 0x6de17f842e822f 0x15720dec0c71b79) (w 0x321a0e0c5611b8e 0x351a2dac0d905fe 0x1d1a2ddc2ff0946 0x82c031805f0dca)) (q (w 0x23be20385488e8f 0x2436334847d0d09 0x14cc29b849f15a9 0x19ac14386869253) (w 0x26de1eb8ab492ff 0xb324e1c667185d 0x14e24e5c291040a 0xfc5bd49cf8952))) (q (q (w 0x1143774b7b8082 0x371e0bb85649a8f 0x1ab2398c6f30e61 0xeb41aa4f0d8d8a) (w 0x1cc40c94f2f874e 0x30060748c008e63 0x15e27a8c0330291 0x13e46ce4f538c5a)) (q (w 0xf7e25783de9b3b 0x18827aac3cf06cd 0xbfc53d4f5783a2 0x3d6624d853894f7) (w 0x1bfa08bc117138d 0x1adc64449c78082 0x1bbc198844a9eb7 0x3d7e3668ae09ebb))))) (q (q (q (q (w 0x34861828d210855 0x1ce639c87c50981 0x1a1a3e2c5cb0d0d 0xd3c1854f618cd6) (w 0x112c08083ad0042 0x10bc1c289e31c86 0x1882185c411085a 0x6bc3b24f63840e)) (q (w 0xc941b7429d853a 0xa240b9824a8ecb 0x1f1614887c49ecb 0x267a7b3c2831ec1) (w 0x20427b4c301064a 0x186a7b5c5b30b62 0x1a8a7b6c3a5075e 0x128c3cd4f6f8be2))) (q (q (w 0x18c43424f71896a 0x244c2e9890e9ee7 0x3da27bac915120e 0x33427b4c2f90656) (w 0xb3a7bbc6550c0a 0x45c1614f798252 0x70e08b81c28587 0x2ca240bc117102d)) (q (w 0x45c5c74b29822e 0xa8608b82a0971f 0x2c5262ac11718a9 0x45c0074b15822e) (w 0x5608b8014801f 0x219a00cc1170031 0x45c6af4867822e 0x320608b8c809abf)))) (q (q (q (w 0x373a6aec1171ab9 0x45c69e4dcf822e 0x387e08b8e1e9a7b 0x3612106c1170419) (w 0x45c76d4d85822e 0x45e08b8e969db7 0x178274bc00f1025 0x151c347840507f2)) (q (w 0x29ae35b867114d6 0x1f627bdc0190f49 0x3df60078019002a 0x3a5a7bfca570f95) (w 0x224a74bc019002a 0x643cc4f8189f2 0x8dc49a4f83801e 0xa343464f858c82))) (q (q (w 0x3e2631882449f0f 0x96464c8d470895 0x547bd4d4786de 0xa2439f4f7b801e) (w 0xa4c42f4f8b84fe 0x3e3e06c89049f1b 0x351a7c8c32b0895 0x15827c9c5090a06)) (q (w 0x3644874f958aaa 0x3e662f386ac9f2f 0x15927cdc2831569 0xc1c4744f9d8b7e) (w 0x1adc5948a609f3f 0xf041e186a69f43 0x5400d43498692 0x121a7d1c00f0032)))))) (q (q (q (q (q (w 0x547c144878cd2 0x9c1448a0e9f07 0x3e962f6861e941f 0x204a7d3c50b1101) (w 0x142c4484fa98162 0x3c0e1808f029f57 0x3eb606480d70ddd 0x3ebe21782ff0615)) (q (w 0x28427d8c5f10d3d 0x34827d9cdfb0c5a 0x34864f58a7d0aaa 0x18727dac3f30a99) (w 0x7340bd4fb78be2 0x3eee1c183549f73 0x31ec25c829918a5 0x3ef6069887898a7))) (q (q (w 0x268c7dfc4f91129 0x3f0e57f88829f83 0x1ce27e2c50b1129 0x1946604fc7870a) (w 0x1acc5304cc185fe 0x3aa63648ea894c3 0xfcc7e4c4cb1061 0x1b042a7854b1d8e)) (q (w 0xfd420088309f97 0x10bc06b8f929f9b 0x29f440e89fd13f2 0x288c081870f0e1a) (w 0x3f3e17f841100ca 0x147428b84db1061 0x1b042048fcb0aa2 0x2f1c2174fd182ae)))) (q (q (q (w 0x2b7c2254fd38822 0x14441d683a70766 0x370440e8f928a23 0x1dbc06b89fd13f2) (w 0x10441678d490eda 0x112c6d7853895bf 0x3ef45e38c309b5f 0x15425e3c8790822)) (q (w 0x2f22618c6cd0812 0x39dc4f14f939f7a 0x3ef46a44fd589ee 0x2da27ebc27d056e) (w 0xc2a7bfc4111efe 0x1d8453e87151662 0x1f2c4dd430b8eb6 0x176e2ed81c29fb3))) (q (q (w 0x3f6e43c84ad1f25 0x2cf27a4cf490d11 0x13e44454b8d971a 0xd5479d878a9fbb) (w 0x151a7efc4110652 0x1ddc4074fe18a56 0x22f42f08d729fc7 0x347668e82549fcb)) (q (w 0x1ed619487b5085d 0x20f27f3c41105fe 0x3b5a7f4c7b30c6a 0x27e412c844b008a) (w 0x3fae3f387dd0ec6 0x18d44ad875b04a9 0x3fac7ce855f0852 0x256e20880c901ae))))) (q (q (q (q (w 0x1d027f5c0d31fa5 0x27e46a34fed831e 0x3fbe0e3861c9a8f 0x3fc619881910f79) (w 0x19bc1198dd91a6d 0x3fce6b08c709bb3 0x1bbc69887611931 0x10a428888a69a63)) (q (w 0x16fc20884b50946 0x3fd65bd8102914f 0x3d7419881911c31 0x10445968d171c33) (w 0x127425480d70192 0xf5c1978bfe9fef 0x12ac5e44ff989ea 0xc141c48e2c9ff7))) (q (q (w 0x17b40c785789c5b 0x3c4e2e28f129ffb 0x3ffe26584db0031 0x1efc78187631931) (w 0x400620887cb1fe2 0x304262bcc570855 0x10ac62b8ad30c5a 0x3f8c1684c118b7e)) (q (w 0x38662aa8e18a007 0x10aa802cdf51105 0x7c4224a05940a 0x34c41838acb085e) (w 0x155425a836f1f5a 0x1a7a422c4111fe2 0x1a0c6e34acb83da 0x3b247724d318522)))) (q (q (q (w 0x401e51e88949b8f 0x3f3c44a500984be 0x25bc23a8fd110aa 0x27644d18443084e) (w 0x30c6c94fcf978e 0x35c2e587569fa3 0x29f44f5842f0aba 0x112c3df87b70ec6)) (q (w 0x10447f88845065e 0x3f3a422c5550946 0x3f3e12f89b10b4a 0x3fac2d282ff12dd) (w 0x275c3388f5f10f2 0x27644d189b11f9e 0x17c4ff4f5f84be 0x3dc455a86e7031a))) (q (q (w 0x1e2a7e7c4a3096a 0xc942848b9d1b82 0xa0c1488fcf07a6 0x32406b889515be) (w 0x3f3e4b782ff1fa6 0x229c4f186351d61 0x12d42df84110a22 0x5dc4ad48a78946)) (q (w 0x16fc49e85090e5e 0xfc0a8493d81ae 0x1ca4168810304b2 0x1efc3b6870d0ec6) (w 0xa4449e89e31b82 0x21144538adf0506 0x12d406480d70852 0x80454d41518946))))))) (q (q (q (q (q (q (w 0x3fc3a08715114f 0x2b7c1b782830522 0x5446c985110a12 0x128c25a85bf0822) (w 0x2f1c08f8fcf0696 0x1143ab8ed682a3 0x27e44e582590896 0x20b441087770ec6)) (q (w 0x1446288836d121a 0x20843b18a251679 0x24364f18dc10f7e 0xdbc49e8e191f59) (w 0x2b7c28185090522 0x16fc20880c90a22 0x2e2c6c58b888a23 0xc142df890d0a22))) (q (q (w 0x1044608830705fe 0x96c496800502a2 0x1dd4167415184be 0x3fc550871504fa) (w 0x2b847de8f930936 0x5444eb86710d6e 0x40244ec8f5f13a2 0x24b400284111346)) (q (w 0x54612f89b104b6 0x10445b48a571f21 0x10ac7f48560921b 0x256e6fa8894927b) (w 0x54412f84110956 0x3e4402f8bea94af 0x10a43b18d1c9537 0x37046c987bf0fba)))) (q (q (q (w 0x1a542de8fbf13c6 0x275c33882b70936 0x3f6c52b8fd513b2 0x104412f89b102a2) (w 0x97c208815112b6 0x104457f889482a3 0x295e6a5810292b7 0x2b7e1928e831e5d)) (q (w 0x2b7c7b88a9b0dcd 0x167c4b74b898822 0x35c2148b891717 0x2f125c4c25f0192) (w 0x128c5f5cfd31ed2 0xcd41488fec9823 0x2f146a4836f008a 0x8cc60888950a12))) (q (q (w 0xc2c12c8c9904aa 0x24b42ac80051712 0x128c25a825f04b6 0x9f47e88250866b) (w 0x1ddc12a822b059e 0x2e264f187bf0ec6 0x96c4968183066a 0x16147ec433584be)) (q (w 0x194081870d13f2 0x1616208815710aa 0x16147e5895b13b1 0x110c1a58475178e) (w 0x9622c2c4ed084e 0x1d8c40487571b8e 0x2c8c3d987af00be 0x1d5e06b80c90856))))) (q (q (q (q (w 0x256e032820717e1 0x4004591c5891375 0x15241e7875717e3 0x23544ad885502ae) (w 0x104444a85030a12 0x274427689a3125a 0x6940d180a89823 0x352e12f88948347)) (q (w 0x1ea41ed87631a8d 0x104421587570f66 0x140c46a8bf101ae 0x136c41883a31a96) (w 0x96c4968c110996 0x1d5e12f89d11346 0x1d5c591cbcf1645 0x11d44d18bc70b0a))) (q (q (w 0x109c12f84430696 0x1eb22c2c335000a 0x281c12a822b0c62 0x1efc3db80c30ec6) (w 0x60c2c289e3187a 0xcd612f8b8b066a 0x1c5c4fc87d11b5d 0x16163d987a914fa)) (q (w 0x16142158a9b1e05 0x2e2c2088de909ea 0x12ac71b8ffb0192 0x97c0028411066a) (w 0x2a8480389d8866b 0x126c7de82b70b0b 0xc2c64c8bea8eaf 0x1d5c6c9847d0ab2)))) (q (q (q (w 0x1612185c9a313ae 0x2c8c7de82b709ba 0xc2e4d189d70616 0x2e2a2c2c20105a1) (w 0x3efc5c4430b8616 0x54419a830b0306 0x1412d825f125a 0x3e441958c4482a3)) (q (w 0xcd6622844a8617 0xc2c7d6836f064a 0x34c4167430b8822 0x2b7c6e0876d0fba) (w 0x3eb4376836f0e5e 0x12d4208830b00be 0x10a406b80c90946 0x243c40585108617))) (q (q (w 0x126c2a384051106 0x23fc23880d7096a 0x13b448889050616 0x1af47e189148617) (w 0x23e448284110616 0x544002891104c2 0x341c01f8ee48617 0x1d8c168810304b2)) (q (w 0x37043df876d0e1a 0x10a4422830b13c6 0x23e400280c901ae 0xc2e0a8891104c2) (w 0xeb418389fd1a8d 0x2f146c98fd30e1a 0x12d4251830b01fe 0x54448380050822)))))) (q (q (q (q (q (w 0x64c0d381768617 0x1cbc39a8259127a 0x1ebc37687630fc6 0x3dfc5b4890d0f66) (w 0x23fa288c41105fe 0x35c28887358b4e 0x244400285118192 0x10441858bc902a2)) (q (w 0x2422185c151120e 0xe0c7ef87578b26 0x104423e8adf0e72 0x5440698911000a) (w 0x16f468e47ad8852 0x1efc52487dd0ec6 0x4264f181091b82 0x10a408487ad0e69))) (q (q (w 0x544488830b120e 0x18d471647ad8936 0x2b7c3b1873904aa 0x3fac08487b308fa) (w 0x241c20882ff18b2 0x143d687350936 0x4260a889110616 0x4245e485111221)) (q (w 0x54448380050822 0xc2e3c8835c8213 0x422288c05f18f9 0x4260a889110b3a) (w 0x35242aa8ff91fed 0x9f44878909120e 0x1a4c2d185930b3a 0x12ac48986b30ce2)))) (q (q (q (w 0x3f5448a80050936 0x244413088f90212 0x424208900502a2 0x1954668410982a2) (w 0x136c7e441518c06 0x145c28e88308f5b 0x211617f8c569017 0x952486c107029d)) (q (w 0x1eec3b187ef1e2a 0x179c49ec7cb0f7e 0x158254dc64f1d7e 0x27ac3a1842f0482) (w 0x80439d4adf94fa 0x2e261008fb69647 0x20c25c5c05f0201 0x28ac1234bc787f2))) (q (q (w 0x2fc6195899e97d7 0x2e72608caff1115 0x38ac6384c458f1a 0x2ff65fe8d9298af) (w 0x364a62cc9fb06a9 0x128c55a4c7d89f2 0x24fc44a4d1d896a 0xf8c53289dc9a63)) (q (w 0x277431683b694cb 0x15421dbcf4f0652 0x142c6c94d4787fe 0x36be4ec88951a97) (w 0x2f7a6e3c4ed1b25 0x280c0844bdf81b2 0x2f565ea82ce9c33 0x27d2715c4711c7d))))) (q (q (q (q (w 0x1c32716ccc7174a 0x3ac451c4e3f9e46 0x3a0e17f8fd29473 0x12ac5ef4eb181b2) (w 0x2ff65fe89a49d7f 0x3c562d185931371 0x3cbe198832f133d 0x3bbc5ce832b1add)) (q (w 0x3bbe10382d09adf 0x186a7afc3db06dd 0x29d47774f698f1e 0x3f1c21643e987d2) (w 0x283c5d54fb7885e 0x2252507c0d9048e 0x13644184fc398fa 0xcc45af4fc78992))) (q (q (w 0x81c6f94fc98322 0x3e8626e8fa09be7 0xa727e5c27d0291 0x18c4508429d839a) (w 0x1ce61ed87389f9f 0x1f2a1dbc5e9076d 0x281250fc411143e 0x29f44f58adf0cca)) (q (w 0x2b7e06c8a1e940b 0x14da7e9cb290d25 0x24927ecc61b1726 0x3f9c5404fdb8b26) (w 0x9842d3891b01b2 0x3f6e1308fdb0212 0x9227efc2b11d51 0xb0a14ec247053a)))) (q (q (q (w 0x3f9e355885b90b6 0x19c435483c71911 0x3fa67d38f269913 0x3c0a7f6c4c91f05) (w 0x3f6c5db4f0385ce 0x76e0ed8b9e9fe3 0x2e7e7ed8ff111b5 0x2e7c493826111d9)) (q (w 0x3f6e2eb82c2973f 0x61263ecc7d1101 0x3f6c54e41d983b2 0x96c47945fd8bfa) (w 0x37be3028dee9fb7 0x1e6096807b00f1 0x2e7c4e28e1911e5 0x4b67ed891080f7))) (q (q (w 0x315415782c31bdd 0x37be01a8188973f 0x6400780150f3d 0x2de47dc89f49fb7) (w 0x396c4854fb98e56 0x3fc65d2824a9cb7 0x2eca7fbc5d70385 0x352c4404ffb953e)) (q (w 0x3fb66288fec9a97 0x23827f4cfe911ed 0x2a82800c8f30b42 0x3ac446c500589ba) (w 0x401e2cb88e89d63 0x3ac647990011d62 0x38d2800c60f17c5 0x371c2a34c4b9896)))))))))) (q (q (q (q (q (q (w 0x19c434788c70722 0x23da804c4dd08e2 0x3d72804d0091a96 0x28144fc836f060e) (w 0x140c28480af1a42 0x3fc6c9870f0e1a 0x237447684111102 0x217c2c888eb0aaa)) (q (w 0x31f447388e92012 0x2be75880d911c2 0x2ac05181f10451 0x2bc3598fe883e3) (w 0x176e33a85da815f 0x28162ec84e50d1d 0x2bc690c59b11c1 0x3d762c38906815f))) (q (q (w 0x3162057c0af11b1 0x299419489dd0852 0x2202214c3e30822 0xbfc6b74c599c0e) (w 0x1f4453e83e30822 0x23a26b7c7d31606 0x31646b78fe98b0e 0x35be1f188dd11da)) (q (w 0x8142f5822f1569 0x188430d824703c6 0x20242de827d1652 0x1eec34786930df6) (w 0x126c254849d0f7e 0x23ac53289dd0852 0x227447684111ade 0x2a1442f867111ba)))) (q (q (q (w 0x23dc6ea807b07c6 0xe44463442991e2 0x1a4c2ed8696950b 0x322480045db9652) (w 0x400624d8e1e9adf 0x400215dc26f0575 0x13b45e480bd1eee 0x19c444e84111e4e)) (q (w 0x2b7c4754f2791ce 0x10a647b84291e4e 0x10a2542ca850d1d 0x8b4750442981b2) (w 0x3646a5842895bf 0xa618080288853 0x2202793c2011f15 0xf8c35988f7129a))) (q (q (w 0x23c421486c911ce 0x25366e0870c8853 0x3ac4057842911b1 0x10a62f58b20815f) (w 0x23ca590cffb16a1 0x180c50a4eb1815e 0x2b045d982469ff7 0xb343b6876f146a)) (q (w 0x8b454482469767 0xce0198cb29513 0x3a62659c4651da1 0x117c78f4e998a3e) (w 0x347e1c28d1e9da3 0x38aa632c6b718c9 0xbac4af4e2b8da6 0x257e20b8ed485d7))))) (q (q (q (q (w 0x3b5a76ac4631e21 0x12e46cc4ed785d2 0x3c462d68f129b33 0x3cba789c5ad1e85) (w 0x16bc2144f1f85d2 0xe1e68183868853 0x2fea2b6c56d1875 0x126c5e44bfb8532)) (q (w 0x340e2c888e09877 0x3a0e6818e831fd1 0x30ec2388dc714d5 0x238463e88e70b36) (w 0x29ae05788f70822 0x23aa61dcdf51101 0x287e7418a6b143e 0x2dd2535c3a51dad))) (q (q (w 0x2af407c883b0c6a 0x28f444040f98bd2 0x287e6a58a1e947b 0x38625bac3f51f05) (w 0x242c0844c7d92d6 0x31f2741ca031a97 0x19d47fb4c7d8b4e 0x287a797c6930d2e)) (q (w 0x1940824e839d06 0x287c12f8e829e87 0x3a0e2858abc943f 0x24426d7ca1f1b5d) (w 0x18727fbca1f1406 0x35842bd500183a2 0x32e665c8a9c8af7 0x1c327e1ca1f1f85)))) (q (q (q (w 0x3f5c5504ae995d2 0x2b842088f930936 0x268c35b8ff70ce2 0x1ec50f8fc31b5e) (w 0x287e28e8dd680f7 0x217a590cb21059d 0x3f5447b4daf81a6 0x126c61d4f9391ce)) (q (w 0x1044069885f1576 0x1acc758867100f6 0x3ac647388f31f26 0x346433a81dd030d) (w 0x23da0c3cd0b0d2e 0x252c6d74a3d947a 0x1ec0578a3d0ce2 0x9bc16340af9d62))) (q (q (w 0x2b3a4a5ceff1ade 0x61c55d4a3d8be2 0x3b120c3c2b709ba 0x1374635814903b6) (w 0x61e0c386cd056e 0x3fd2057c0af11e5 0x76e4fe89f90e22 0x94a635c76d0ee2)) (q (w 0x352a2b3c5f50ace 0x97c057807b01b2 0x8043a0407b815e 0x38640574d4b840a) (w 0x3e0a03dc07b138a 0x7b477240af8a2e 0x6a413f8efc9d63 0x3bf636388f28353)))))) (q (q (q (q (q (w 0x1cfa7c9ca2101fd 0x10647c94a3d947a 0x9fc1448a3c9f87 0x27be4f780fe947b) (w 0x3d9412581750255 0x28f67938a3c9ecb 0x3e0a7eac673118d 0x2afa7ebc4cd09be)) (q (w 0x2d5a7fac0e3083e 0x277c07f4ff78936 0x3a8a805c5372013 0x2e7c52a4ea389c6) (w 0xd601a8440a01b 0x22ae33888ab1461 0x403e36686b5134d 0x3c9e1678f2705a1))) (q (q (w 0x5226abc46b1aad 0x349a808c07d01d2 0x2762809c4c909b2 0x137c4184e559caa) (w 0xf6c30d5015899a 0xf9c1858712a02f 0x21aa185cf4300ca 0x3d9280cc4d509ba)) (q (w 0xa3c39f4f659f16 0x170480b4f8b8502 0x1cfa80bc69d06de 0x1e6a142c285052a) (w 0x112449c84171d26 0x27e427b83b5052b 0x406e1c6831e9273 0x255a80ec22f048d)))) (q (q (q (w 0x20ec350501f81c6 0x164c48850218ec6 0x409613190239402 0x2202813d02311e5) (w 0x1c3451a89f91d6e 0x13548065029a046 0x227447188f72057 0x4094811807b2052)) (q (w 0x253407f502981fe 0x2d5a816c4f7129b 0x23c44efc0ff13be 0x40345cf849b0bfa) (w 0x2274473902d11ee 0x409c81290230d96 0x409c8118d032052 0xa241028a888bfb))) (q (q (w 0x3f4e2718fd29513 0x3a42739c46b1ce5 0x641774e9182ae 0xc6c18b837d002a) (w 0x64179843ea047 0xdf400a800f1aba 0xd7417d8bf0a04b 0xcac4f84bf186be)) (q (w 0x1624649502780be 0x138c15886d102b2 0x40a627b8dc09927 0x28a43b1883b1ca9) (w 0x268c27b8699145e 0x23cc03d89831926 0x34413280c310f2 0x5647a84e558bfa))))) (q (q (q (q (w 0x10ec2c684771b66 0x2ac43498645087e 0x21e415884e31d46 0x34472a86cf1306) (w 0x17f4061807b0886 0x237a558c91104ca 0x3956364846d0b0e 0x2cc441d8eb71121)) (q (w 0x395451787610ec6 0x22462fe80c31562 0x2b92538d02914e1 0x13dc5384f51961a) (w 0x29c6681859311e2 0x162c55888910b26 0x3adc44648919562 0x1d843b18b311076))) (q (q (w 0x2246448807b145e 0x2474681c26111c5 0x39562c58e549d6f 0x32c4012801d142d) (w 0x2ffc224832b0832 0x2c0c3e789f911f6 0x13dc1f185370fa6 0x40be2c888fea05b)) (q (w 0x23ec48589391eb9 0x2414816902e9273 0x30c03d89011caa 0x1f3c4f589389ebb) (w 0x13dc1f185370fa2 0x24147ae80cf205e 0x30c03d89011caa 0x3d762c5890e9273)))) (q (q (w 0x22442fe8ab11272 0x2174815886e9123 0x17c772493990fa 0x9f4799892c9563) (w 0x21e44d189d9200a 0x40ae2fe80d11122 0x383c4d38c9304cd 0x2244061902b1272)) (q (w 0x1ec4c185fd01a2 0x11ac73988de84cf 0x145c7d1493989aa 0x2f7474a8c650baa) (w 0x21f443786710caa 0xc93a01e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(20,1020088284738206932730942390277),(23,66800826099900788803485832),(25,108313439338637),(26,8117540287062857785477),(27,7342691439533838475398),(41,1035941177416278159),(44,9076770979996205637767),(56,65289853509024612403519621),(57,136352931848208),(60,386578382959305066761281567924922548912145),(61,16979255381),(67,108313439240333),(68,4686036006804967432240),(70,5801031618345267205171948682453009),(71,4026966036),(87,9408852910117402280104),(89,572010484829003824),(94,1148557009912316094),(95,9076798002144061571207),(101,76472860084835697019748486),(102,4685909879624235917343),(112,815243902068105350),(115,436900847076204631),(123,1753239),(124,572019281996005414),(132,761166616981053492),(133,2150128559605231334346751075393563),(136,9224371956933029240979),(139,631425893670518123384773517474),(141,1121518367436087431),(145,25703227452),(149,51177427936563469212387987540404125700),(150,16644579380),(153,1387177410411634741),(154,77380587521266241387331744),(155,972894631594926228),(158,9335065929974743072916),(168,9408979015306290381007),(176,1139534415213011092),(177,1139543210634780829),(178,8301940153461960220805),(179,138554573168781),(181,126455515512999),(187,1315079681447600132),(188,1315106070263595045),(189,1315106069726666756),(190,1315106070263537668),(194,810742502202318980),(195,626466576951970530033482834068),(196,1026919682362613892),(201,1324114368627269638),(203,105014636109975),(204,102266662445202),(205,126455112851590),(209,936841641964216462),(212,6247229765882245932743215273885702),(215,1806001728584532012),(219,12544240880419607224340),(222,421967749342159459622588177011004198264836),(224,107605171299158485925003268),(225,102266259734690),(233,126034501461787381667758092),(234,633901773896658357115890008261),(236,851279296895164548),(237,231474914320391),(243,14021128846212858257453),(247,77380144857966262831538351),(248,4868293345967529398097962876371080),(250,9408979020804116619421),(257,1248986025796747394734326425294449235749904430),(262,869296994543542434),(265,1116998822943662096),(270,210015244525659),(280,14315051745353585434628),(285,1144052860663316666),(297,170431214927919),(307,626472622134696111964785664053),(316,2547999),(322,14905446626656480772125),(330,484618917284410936155224662270280418738180),(334,51177793118972747195604624446798921748),(336,869298643609600157),(348,51680402202650),(349,7084410015749225414812),(350,1135012671898681500),(352,38388006967749042118574128),(353,1148524020670759074),(368,8302034753247350751425),(370,80273342496835),(373,32039670540121858879045636),(374,7379269648765816537155),(375,887298196832829572),(376,896305396087570564),(377,950348591616016516),(378,124804368744580),(388,25390246441303524251942918),(389,508946894765064209),(390,11953940565911115702276),(398,954875284611965060),(399,1026932878649892996),(400,1026937276964839556),(409,12027664488512367419398),(410,3210102804131778953224),(411,12027736550504854511622),(419,1035941177416278150),(420,633902378359595182179548192902),(427,6653175107998081659942345816719368),(428,2695489),(439,15053020595190753755202),(441,923326993851793540),(443,932334193106534532),(445,986377388634980484),(446,119860593524899),(451,59152937974807478921969944492704645156),(453,126034501605920164077404172),(461,9335174021313602404500),(474,15237582624165011775561),(475,38387564200847579160395849),(495,1585335794821341201),(500,508960090515578897),(502,2271892346101135253292025345753104),(517,4868332964281059952614886513688712),(532,279808000370424893023302664236),(554,999917878962077846),(557,1013428127551529110),(579,126035128804232467466305562),(581,9076816019291618558130),(586,188022797295683),(629,623989487689483388551901184148),(648,1544778657552711687),(649,2555846082063747991168796903096350),(658,139653010940118),(659,1144037465621381325),(660,8412688192242479177875),(683,1080994217999245484),(691,572013783833526319),(694,1153060607123431581),(698,572024229798355031),(701,1400676115538296870),(702,4058747614811375681574),(706,175929444278319),(730,15385039467770274086965),(731,1932106369059225673),(732,15436906723),(733,12544348975607361216585),(740,13134644785966536564809),(742,13429734148748914294828),(743,13429788193594314162225),(744,13429788191944442740780),(745,1148557009375502556),(749,77380587539282836839481501),(752,1080994217999302828),(753,1121518367436087446),(754,1135037413527748780),(764,13503521126143398363182),(765,13503584177088541343790),(766,1139537711398051860),(773,1144046262788341966),(774,1144046262788341934),(775,1080995317645164718),(776,1144046262788145326),(780,106389641581193717739126833),(796,572017632325910608),(814,563000536660934709),(829,563003285440045109),(845,30528992813381748808515604),(846,1720444884026613847),(854,1153061708313116862),(855,77380587593325485431103688),(880,1751936540138848260),(881,2810165),(882,1769950938648330244),(883,1787965337157812228),(884,314470321470415540720478142508),(885,1751958533056086060),(886,1823994134176776196),(887,1842008532686258180),(888,959366236768223379),(889,1769972931565568044),(890,15385147558008749203476),(891,37783433377473436580544585),(892,562996686222671901),(893,3547445),(894,176477455401030),(895,21763099804354644795244548),(896,3252489),(897,3318031),(898,3350799),(899,14352044320389790793794),(900,3252501),(904,3449113),(906,3514649),(907,3547417),(910,3350811),(912,9408879927867479834831),(913,3383583),(915,3514655),(916,3547423),(918,3252517),(920,32040297616812779986280454),(921,3252519),(922,1121495274603741236),(923,14499618272979467206722),(924,168798831488399070400004514319924462108700),(925,1783483730447679532),(926,14942340130748496445506),(927,1819512527466643500),(928,1842030525603495980),(929,1878068121400131634),(931,2271810634803806764752605657825289),(933,11252991316006586122306),(935,32988906012692),(936,4612100396326377136148),(939,1121495274603986996),(940,227057674731558),(942,3449143),(945,3547447),(946,1010191111911895880212456988738),(948,3350845),(949,80273342496875),(955,3547457),(956,3187015),(958,3252549),(960,3252551),(962,3318087),(963,3318109),(967,3023177),(968,3481929),(969,2941257),(971,62871706577752443885592712),(972,92368775725188),(973,14610298737421724516418),(974,1026900988382969956),(975,900800198816596040),(976,954843394345042004),(977,864771401797632064),(978,1134987379439861884),(981,15385147560759206117436),(982,1117016417478754461),(984,8412616116498780954676),(986,31133049971396579913400340),(988,3449175),(990,463918595878469670),(992,1143994578694602878),(993,2150173130585465956269840052797468),(994,14020088513049668362285),(995,1080944183911415920),(997,1540287703248683081),(998,963850593599782998),(1003,3514721),(1004,1035908187637710950),(1007,15385071001765033975876),(1008,3449189),(1009,3481957),(1012,3383655),(1014,3449191),(1015,3481959),(1018,307042983687519092713074475052),(1021,14462814868921438027822),(1022,1008926177124515936),(1024,15053110679280143679534),(1028,3481969),(1029,1148554259522642124),(1032,1860053722890649650),(1033,810728206269186100),(1034,657604719426961424),(1035,4422080338314117699579800034803847),(1036,7707882691215480942744929978785852),(1037,9335065929974743187604),(1038,1878069770868924493),(1039,1134992872366907445),(1041,32988906012701),(1042,17614238560735380151456110419145769004),(1047,29058670652),(1048,136354073264332),(1052,1724931989905834064),(1054,3547186),(1058,32644723813301223768604745),(1059,3137586),(1069,9408979014204631015586),(1075,1148541615004549255),(1091,77379554490089513994952861),(1092,80273342496798),(1096,1139537711398379607),(1101,1031445275377049801),(1103,9408924968811891458255),(1105,9445872495206566863053),(1107,235303072178223),(1109,1153061709319733421),(1110,9408965514402811355326),(1112,8302025743298712903840),(1114,15053034108739421585474),(1116,75264118746180302954217619),(1118,1148557009912176828),(1120,8302025743298712903873),(1123,77380587633869427754893516),(1124,307042076661112988414421516332),(1126,77078171670978891817230471),(1128,633902378470248625024578281678),(1130,563012082002829357),(1135,633901773527669425848832401556),(1143,68010268698602296885641361),(1150,111225787599526599590420497),(1158,157240565415967),(1164,8486403092793753395252),(1172,1010265462141191375150966882370),(1178,77380661434359819607212218),(1180,77380587588825184137191572),(1182,495452589698728009),(1183,1585320401323089951),(1184,8855473082259450224692),(1185,4990042282019735149658621567631494),(1186,810733703222796349),(1188,77380144799411771899838671),(1189,42540468506038256780661740131931553948),(1190,6308945940),(1191,1032519071120181582840877195332),(1193,42540427933789595742189732397735125202),(1195,136349240836228),(1196,9076798003793396162710),(1197,62127306448913),(1199,188022595969055),(1215,1711436585125765173),(1224,981902380337037398),(1231,262470492037476332790507159556),(1238,1026940575633997924),(1243,18777495616067495222851165422361100332),(1249,14093884498193834369118),(1251,21763284487969263985958916),(1252,208924121587772),(1253,1441220607819128877),(1255,1585320400853270605),(1262,12618036868861838114889),(1263,508960090381426708),(1264,210015244755038),(1265,188022797295701),(1266,114860497212369227316109380),(1267,4685909895569302265876),(1268,77077323026176458423279776),(1269,3416421),(1270,34156213174253781957345348),(1271,51682885550100),(1272,51682885550088),(1273,1540284404713701407),(1274,169330495422517),(1275,9408812373322977894598),(1276,3383639),(1277,2810185),(1278,3383607),(1279,311304),(1280,434196),(1281,696373),(1282,9445872513899338244253),(1283,3416445),(1284,3121505),(1285,1589839396126687324),(1286,4612235516962065334364),(1287,51177306289150289358004946477890289670),(1288,1720444884832100455),(1289,12544240884268099248157),(1290,1153061708313116883),(1291,12101573072442572177416),(1292,102265387180181),(1293,126035018141776923609833493),(1294,66498963579883003948712076),(1295,77380661308242536359862432),(1296,154487692648530),(1297,423386199232159761),(1298,2539643),(1299,210027525693534),(1300,23019380830),(1301,188022797295667),(1302,77380587570808037050065044),(1303,2539573),(1304,1153061709319864540),(1305,14020088513050473668653),(1306,3383679),(1307,3137917),(1308,47834460635186),(1309,69825297309778),(1310,1000293939306801620495058313269),(1311,968391031363379333),(1312,38388006967749042118557776),(1313,1387141674136125469),(1314,1387154319325175837),(1315,1148557009912430812),(1316,8707854093673433104436),(1317,1157564209166024768),(1318,1157562001754161216),(1319,1153060609405583580),(1320,1612349146651205702),(1321,977386677893398592),(1322,1148557007965921468),(1323,43985364615176),(1324,9335065929974743187652),(1325,1445724207111176252),(1326,141295700901952),(1327,12950091770787864870978),(1328,1148557009912299708),(1329,1148557007965921461),(1330,279805582297442758076450619465),(1331,4686022494356415168604),(1332,38387896287281850679541840),(1333,30830597097011191943839748),(1334,3121461),(1335,1873550777609060432),(1336,75264487748589928133173335),(1337,235851754487888),(1338,176478126587984),(1339,3800484194429417627686),(1340,1117003218305491076),(1341,13134536690778379984932),(1342,3416405),(1343,4362567730),(1344,12885721152),(1345,1878030185027371028),(1346,77380587633869427754893521),(1347,2892097),(1348,508942495577907220),(1349,1720444885033402462),(1350,3121493),(1351,25692699239112873404039188),(1352,14094852773213029253207),(1353,7933005284632488460420),(1354,572024229395677264),(1355,8302007727800893153481),(1356,210015244755054),(1357,631425893781112969949174448201),(1358,1153061709319864508),(1359,3137857),(1360,1148557008301686972),(1361,69825498636358),(1362,4686035992508765700127),(1363,2629943),(1364,9076770979995400183955),(1365,8117540287063462060180),(1366,169328347742228),(1367,1724940787072729168),(1368,252561833345602947816064360452),(1369,35737483739174),(1370,262470492037476332793191841836),(1371,9445872513898734166197),(1372,1013430876867567764),(1373,9445872513898734067869),(1374,1720444884228038750),(1375,9335025395928627650708),(1376,3416373),(1377,9445872508949925167261),(1378,35737685082141),(1379,2793781),(1380,2924885),(1381,1720444884831559719),(1382,7969952819276588228755),(1383,572017632124346416),(1384,3579082728199984545812),(1385,3514709),(1386,123314603042287727034376258),(1387,1139534415481462938),(1388,77380587521269540660576461),(1389,1531270607113969684),(1390,1148557008301629628),(1391,1387155418836803613),(1392,9445872513899069612189),(1393,4686036006804967137328),(1394,1720563082667475031),(1395,20871389244),(1396,18858000422),(1397,270245118056120340),(1398,3121509),(1399,1391681012522254396),(1400,14020097521897922011165),(1401,7969952819276588228756),(1402,27649384508),(1403,563017029805154364),(1404,1445724208050700348),(1405,1387154318989631508),(1406,2271904730338006202848682145497134),(1407,572025877991931935),(1408,314473646385412919117069566022),(1409,3449161),(1410,3579091732649990455304),(1411,3579082725450735730696),(1412,3579091732649990471688),(1413,9445881522749001547998),(1414,3137847),(1415,4686036006804967432252),(1416,436895898468384797),(1417,136902621012040),(1418,1139514621721690274),(1419,1878069772278267964),(1420,4612235510914550038588),(1421,4612235510914415722556),(1422,11990861078954968186946),(1423,940942028867029695485570416676),(1424,4685896368825353805844),(1425,119687825583426245176467500),(1426,1612459098283761702),(1427,20804182054),(1428,1139514621251829917),(1429,572024229395677276),(1430,123314344747336099095494722),(1431,1603340847750471748),(1432,3514711),(1433,2810167),(1434,8302007727800557535380),(1435,188572754493532),(1436,3579091739247999860806),(1437,9335160511064878760114),(1438,14020088513050473963612),(1439,4686035998005317124127),(1440,1585329197751713865),(1441,4612172460519632535612),(1442,563000536660975669),(1443,9076798003793396162695),(1444,23689961532),(1445,436900847075991612),(1446,8412616123095850721344),(1447,136903560536150),(1448,292766964685094932),(1449,68723839246356),(1450,68725181521973),(1451,1585329197751697481),(1452,170980367065158),(1453,1148555905367113890),(1454,1445724208050831420),(1455,391858252256002086),(1456,1121515618522431560),(1457,2940978),(1458,3514697),(1459,114852565098909483380736049),(1460,12544240884268099321929),(1461,98966516178965),(1462,114860497212360430753120276),(1463,3375124),(1464,311316),(1465,14020088513049064480837),(1466,8302016732800721682577),(1467,77379554490087314904318097),(1468,169330495365156),(1469,1540401502701559815),(1470,136902151143476),(1471,136901277777972),(1472,1080956276055875657),(1473,12101573072442572193860),(1474,37783433354950489835978772),(1475,1711436585126035539),(1476,13577375657532561301551),(1477,153936526999559),(1478,940942028867029695485570678852),(1479,851279847053607069),(1480,1711436584052219964),(1481,3023201),(1482,4169450602750603173905),(1483,1589814653826416708),(1484,3579082725450735730756),(1485,34155881083315910609543238),(1486,12101519022650443767878),(1487,9408979015304142626978),(1488,105565935485101),(1489,34155733486841473700233236),(1490,2531609),(1491,32644723813294625893433412),(1492,92367500353631),(1493,1387155418031472676),(1494,118211661193350),(1495,2695176),(1496,22078980104),(1497,38386863053417298377703444),(1498,92368641007625),(1499,136902151045205),(1500,154487894016080),(1501,436899746758688776),(1502,1148557009039925468),(1503,12544222866021097775172),(1504,154487222845510),(1505,47834259308564),(1506,47834460635156),(1507,9150598490336890831049),(1508,50583239802900),(1509,1823994134915096582),(1510,193529012559964),(1511,3800443658184346378260),(1512,136902084042816),(1513,47834460635189),(1514,35738154598408),(1515,2629652),(1516,4362469396),(1517,2293909),(1518,1148557009039925461),(1519,50583374045237),(1520,136903560437846),(1521,9445881522749001547966),(1522,1121515617717125204),(1523,153936527269893),(1524,1540323438047715398),(1525,103374521194786397276774420),(1526,12987016795678822875185),(1527,188022327394355),(1528,3657466509065925752195006043365936717879115780),(1529,572025878327337020),(1530,136903426220116),(1531,153935184723973),(1532,62870636653085369849487502),(1533,1878069769794920477),(1534,9298167887641705095188),(1535,436900846740570182),(1536,8449599696438547423365),(1537,1144031964371361887),(1538,4169401061505099178054),(1539,9076811516241478590614),(1540,14020088513050473570349),(1541,11806425173860825964604),(1542,7084252354570109820981),(1543,170979897262150),(1544,7379269655361812578376),(1545,2629670),(1546,4362469414),(1547,990910679572709445),(1548,13577312605486161862673),(1549,972895731307806868),(1550,1441220604597764125),(1551,1121519463859748916),(1552,136904231526496),(1553,4685981961959567392816),(1554,2924825),(1555,1603340847750209572),(1556,12618144960200697258015),(1557,1860047126156468294),(1558,12101573059248230899720),(1559,14093884496544566927454),(1560,76473450434699700238286993),(1561,3137895),(1562,631419243840446821342454792354),(1563,74357239914028594649227462),(1564,9076811514592278274246),(1565,756658069886918738),(1566,423388948346871828),(1567,360328107061837832),(1568,1062975421308764229),(1569,50583239688212),(1570,15348145979623324852294),(1571,8855473099851636269140),(1572,1720444885033213983),(1573,34156213174254881670037540),(1574,1612356293946564678),(1575,77379554481080115515695264),(1576,77380587521266241387438240),(1577,37783433354946641343717405),(1578,1139516821281816738),(1579,4686022494356817879078),(1580,1585359434321420368),(1581,77380144799408473029337248),(1582,77379554476576516559077533),(1583,14020088513050473963580),(1584,544759510679549845812714553484),(1585,107598382897330015296585737),(1586,9408979023553701355727),(1587,8855401035659521876039),(1588,1477242805083996177),(1589,21542658055),(1590,8302021240249378193558),(1591,9408852906269715513494),(1592,1612349146651205670),(1593,414377899525832712),(1594,72846082459336082153635976),(1595,13208332683068834390054),(1596,1153060608666992763),(1597,12544348966810663952413),(1598,1121489221786968136),(1599,9445872513899338367173),(1600,77078097884006443927306402),(1601,1130533264211607716),(1602,77380587570812985120686244),(1603,15384967400829514850324),(1604,9445881522749001294014),(1605,13577312605488041033805),(1606,9261373529272213880982),(1607,1585320401323122719),(1608,9445881521099733065823),(1609,626470506182389315051539136540),(1610,1010197459362789713817104908354),(1611,69825498669141),(1612,2539539),(1613,1531277205727518788),(1614,1585336894333083733),(1615,9445881522747390746814),(1616,175930249584693),(1617,1585320401255964703),(1618,18791178259),(1619,1080994217999442092),(1620,9408956492909435797708),(1621,2539603),(1622,6174711828),(1623,307041168527758110209454997532),(1624,207993875794555023565875363844),(1625,1040455223679312073),(1626,1720444884026662943),(1627,65289669037080275546341511),(1628,9445881522749269713084),(1629,9408812373322977894601),(1630,9335025395928628043977),(1631,77078356169944826304340149),(1632,37783101282028116576313361),(1633,8117540287063797440645),(1634,11363649242107861958661),(1635,18791178293),(1636,13208440776058035019846),(1637,886440029462153668466744107109),(1638,981897982156210240),(1639,1720545490481061935),(1640,9408979023553500029150),(1641,911201249575474210252209897552),(1642,53199119357155448965939336),(1643,1585329197751640141),(1644,77077913344508114605703313),(1645,136347965464671),(1646,238050575900698),(1647,9445746396616225063007),(1648,27717001310),(1649,23690469470),(1650,13134644792563942072388),(1651,633901773121827542679561085076),(1652,1585335794821406800),(1653,14020097521898996146236),(1654,990910679573217301),(1655,4624934147632914851794182187778205),(1656,208915598762076),(1657,990910129817329812),(1658,8117535783463566090397),(1659,1711436584052031547),(1660,8523409190731657158863),(1661,1720444884831576111),(1662,9335137999112780685444),(1663,307042983687519092713074475057),(1664,9408979023553701462238),(1665,136903426318420),(1666,9408979020803647135934),(1667,20804149295),(1668,114859759342597481028878381),(1669,1153060607526084765),(1670,1711436584052072507),(1671,1612345298225864751),(1672,13209454080476299665487),(1673,1603340847884836932),(1674,708183308432400696630770270214),(1675,20605184100368234123130393486312914948),(1676,77380587498732848476881044),(1677,77380587498735597255950484),(1678,2535563671855448907461402672087084),(1679,3431418694817707868166),(1680,136904566964296),(1681,990910129817288852),(1682,21476384833),(1683,981901280825409620),(1684,9445872508950931742893),(1685,114861087508179586625601596),(1686,107599010086635118155767844),(1687,175930249584699),(1688,1585403414786572375),(1689,8117535783463230546077),(1690,195720251220036),(1691,210015244632123),(1692,69823657410009289765077124),(1693,1148557009375428796),(1694,65894390187793823386845316),(1695,2271899778577775274351287710793772),(1696,2891784),(1697,1153060606586691772),(1698,9076798001594171441302),(1699,77380144799410672119685280),(1700,4362567700),(1701,15089945617330784911409),(1702,436889300592893960),(1703,227057674960990),(1704,1715930838434857028),(1705,1400689311489990687),(1706,68916741670855888258367620),(1707,77379554481078465979482257),(1708,77078097798434753949089938),(1709,9076798002144061571218),(1710,8412697195593711812805),(1711,564566552341255224669725327508),(1712,2941239),(1713,24092491814),(1714,563003284097826845),(1715,563017030878896188),(1716,122408425186410819356295234),(1717,572010485298929693),(1718,1121517267924459668),(1719,633902378470275652120437309614),(1720,9335174030109158318237),(1721,1148557009912430780),(1722,1540287703248609299),(1723,13577366650332836921392),(1724,6174711837),(1725,1585335794821480533),(1726,1585335794821480477),(1727,6510256157),(1728,436900846270316552),(1729,126035128889805808591347780),(1730,1013429776953188487),(1731,1080983771162443888),(1732,1010265461698437987236408148034),(1733,3383346),(1734,18791079953),(1735,7859209291242790887558),(1736,1711436585126035547),(1737,51682885672980),(1738,7969952822025031950483),(1739,633902378359595187678180262094),(1740,4612068857384486019092),(1741,65289853518031261835501716),(1742,1540401503373287455),(1743,4624924243810295344893577338617988),(1744,66498484090639526938181777),(1745,9445881522748665798861),(1746,4685968444011913281567),(1747,15053002578593220976646),(1748,18791079943),(1749,175926222905361),(1750,1531292598487629853),(1751,92369446412309),(1752,13209309965288424874031),(1753,1067478469435760772),(1754,812187196989031197201966637124),(1755,12027664488512367419431),(1756,2629755),(1757,170431214927879),(1758,51509735027119074660946957828498800644),(1759,1612345298024800335),(1760,27716730967),(1761,1585320400517718047),(1762,1148538315999994054),(1763,122601385664532),(1764,1531279404817883141),(1765,14020088513050138124341),(1766,131405062922374),(1767,4564077015301645584507787325751447),(1768,633902378359608698477062373582),(1769,12987016787982040137801),(1770,92365487071319),(1771,77379554490087314904653984),(1772,572017632392921147),(1773,14130768977492731273276),(1774,940942028867029691635065167925),(1775,633902378359595177780562157702),(1776,1540287703718486089),(1777,194070111248466),(1778,188024743510103),(1779,309519165702432888233877053493),(1780,436900847076171858),(1781,1603411766250586180),(1782,4612122919274464043068),(1783,1026919682362613909),(1784,37783101282034714921214012),(1785,13577312604388260847633),(1786,436899747228958751),(1787,4169428084752130842655),(1788,4990042280206309504225034221305990),(1789,13208364209366475923529),(1790,13208377720165357969481),(1791,14093884491596093464607),(1792,108313439436965),(1793,553996086789505111),(1794,4612122919274464075836),(1795,1585320400987488287),(1796,9076770979996407218326),(1797,1121515618656649288),(1798,959366237707739270),(1799,1148557007496159389),(1800,307042983687519092713074475045),(1801,56826646987983072070380302455825514500),(1802,4058747620860099223622),(1803,10810269458237556883522),(1804,92915846799445),(1805,8265136760400524206236),(1806,38387896287284599861264464),(1807,77380587633858430155210914),(1808,569512266319569475458969960583),(1809,13208364209366677250121),(1810,8449622216635707965641),(1811,9445872506202488479932),(1812,10551960999658220937245),(1813,9187564039927510933664),(1814,5704745013),(1815,1477242805084012561),(1816,107606942218116409841975316),(1817,12544240884268099248148),(1818,1603340847884836900),(1819,68725987041367),(1820,4612194978516762697788),(1821,14020966716625669070893),(1822,77380144799411771899814089),(1823,2302005),(1824,77380144799411771564171424),(1825,1531276106215890964),(1826,1139528917520589001),(1827,169328817643540),(1828,2531348),(1829,75263934305763913476087968),(1830,990910679573217413),(1831,846776247694729364),(1832,9335133486711153532949),(1833,15385147558008279416877),(1834,9335174024612942618772),(1835,53332018757661),(1836,1130525566757953671),(1837,15385395272484083482706),(1838,3547156),(1839,175930249584669),(1840,8892344070555641061533),(1841,4612235510914549817373),(1842,13134536697925339783204),(1843,12684107796),(1844,68010268698602297154412704),(1845,18790916125),(1846,3547189),(1847,2809909),(1848,47834259308597),(1850,990910679572709523),(1851,188574767784023),(1852,9335178524913699397813),(1853,1031442526463664276),(1854,37783101282034714921213988),(1855,1153060608667254995),(1856,572024229797994543),(1857,14093884491596093382687),(1858,14093884498193632993367),(1859,1535760461839351828),(1860,9445881516150320775343),(1861,77380144799411771899830473),(1862,8117540287063193264261),(1863,13134590742771008118852),(1864,76473450434700800018325649),(1865,13134590742770001485897),(1866,9445881521099398504670),(1867,981897982156111924),(1868,1148538315932745878),(1869,9445881514501254799550),(1870,9445746396616225054880),(1871,131957302001805),(1872,11363577191111095369757),(1873,9445872506201683009693),(1874,9445872513898734166173),(1875,8449581680390569533588),(1876,9335178538108174434461),(1877,9335178530960543547549),(1878,15385147574503101579341),(1879,262463237744553761983627837444),(1880,33551454927356013437829124),(1881,139652338819167),(1882,9076770979996205965462),(1883,136903425425472),(1884,69825498693724),(1885,1130524467044843668),(1886,77380144799410671918325920),(1887,563003285574426677),(1888,972894631594852373),(1889,972894631593811989),(1890,9335178530961348853917),(1891,77380144799411770892746909),(1892,1657386790648406055),(1893,1139534415213011140),(1894,14020088513049064382509),(1895,999917878961578119),(1896,1139534415213011077),(1897,4624924243810295344893577338691719),(1898,75264118773201901591314632),(1899,30830486416546749686530052),(1900,2576128491667288936085707345477676),(1901,1013429776952729733),(1902,1022438075987951764),(1903,193520556818509),(1904,7859069666459330330756),(1905,4685981958111746572326),(1906,30830043577577798159613956),(1907,12876304794493026664514),(1908,1319590975911280644),(1909,1148557009912447198),(1910,13577312605487772540976),(1911,175929444278289),(1912,77378373754336014173970577),(1913,1950285695185379366),(1914,66801121450496542247518344),(1915,65289853518034010883276933),(1916,116558701961237),(1917,4503229787095005882048728666259588),(1918,141304224686248),(1919,864795044384989340),(1920,119687567288493311217205314),(1921,262470492295739760873408970758),(1922,66498890031625530464845957),(1923,8117526774614708363397),(1924,20771337592410081520240228794185924652),(1925,1720444885033427047),(1926,9408911458013143376062),(1927,63473212974271282552515532387533553695),(1928,309519165997544756919495245870),(1929,279807395833728110513388732462),(1930,136900539973734),(1931,12101528030949210136644),(1932,815249400095998013),(1933,77379554490085665703985309),(1934,188037292810310),(1935,262474421489161483201370275844),(1936,1315079681447600149),(1937,3383349),(1938,2629685),(1939,14906410425567597305909),(1940,15089914069593136472110),(1941,20771337592410081520240230993746149422),(1942,1711436585126027349),(1943,77380587593326033307549858),(1944,18791178269),(1945,4362567733),(1946,69826371133527),(1947,3137589),(1948,572025879736934453),(1949,1860043276791988297),(1950,1616862093603905639),(1951,2535605765745535260714062871642156),(1952,1873559573903409225),(1953,153936526999569),(1954,210579428720727),(1955,69827377741911),(1956,309521885785499995704404811836),(1957,309521886043794948981476966473),(1958,13577312604386918735920),(1959,38387896287281850478157897),(1960,1540402055142424663),(1961,1612356293946564646),(1962,7969898772232433369169),(1963,13577312588992682000429),(1964,193528878342224),(1965,9408979023552627589310),(1966,1121523312888774708),(1967,1010193228122389529720215117890),(1968,1711436585125773371),(1969,13577312604387119996945),(1970,67132261031769992436841700808414363654),(1971,1711436585125814331),(1972,1481746407194722384),(1973,227056332455986),(1974,1657386792527716423),(1975,1720444884227964975),(1976,119688268305299409180672066),(1977,1711436585126035507),(1978,66497561474192870334038068),(1979,9408979015306290380975),(1980,1441203012411564053),(1981,1135026966690889852),(1982,1035947774888738918),(1983,3800484193329906098249),(1984,1080925489730412631),(1985,119860593524904),(1986,77380661434346623454322867),(1987,14020088505352482988085),(1988,1387176309222187044),(1989,14905446628856040898589),(1990,756690507694350397),(1991,1008905279020638229),(1992,1540278906820042759),(1993,51682885648404),(1994,1603338098971279396),(1995,1080962874132307989),(1996,1153061707239112815),(1997,20771337592410081520240230993746051116),(1998,13134644792563807584292),(1999,1026913079722024965),(2000,9408979012004332454045),(2002,13577312601638340788271),(2003,92367500337239),(2004,6641507992001781465140),(2005,1008876141962584151),(2006,1842018981268070406),(2007,56831393532348856878730955387725955092),(2008,1720444884832100399),(2009,945894393560868001294238539849),(2010,77380144799411771899764896),(2011,462804624196584106184806590227570263031828),(2012,14316060564865128243204),(2013,12101482989454908506180),(2014,136349911523349),(2015,136345952182359),(2016,136354475008087),(2017,51682885140499),(2018,136347965448279),(2019,1139547060267884750),(2020,463918595878305799),(2021,8117288054694178029629),(2022,1117016417277452433),(2023,1720444884228038707),(2024,81919925215317),(2025,77380587633854580723564701),(2026,77380587588826833874542796),(2027,1139532216055480488),(2028,4169459615997507649616),(2029,981897982156275784),(2030,900773258164101192),(2031,9335178538108174475421),(2032,5192925800084979504328948749828302),(2033,3023169),(2034,77078356174462170833584300),(2035,5192928284428645743144262272819362),(2036,136904701182052),(2037,47834460618781),(2038,5192923324204937818043848685060256),(2039,13577312605488510509093),(2040,1265544484197007380),(2041,1400679964164792358),(2042,1139529467276009619),(2043,1585388572453380169),(2044,508963389251969103),(2045,9445881510652762808527),(2046,1612350795918622767),(2047,1013431426018943123),(2048,13577312605485356417069),(2049,24763703344),(2050,1148557008301424797),(2051,136905372270692),(2052,2891796),(2053,53332622835732),(2054,9408979015305954599074),(2055,1157564208629399648),(2056,66498779238544706290983045),(2057,9335065932723455115348),(2058,1139547059999383758),(2059,4549872033103966266778950729439387015143039042),(2060,1139534415614607388),(2061,1026935627428962436),(2062,1387141674538803220),(2063,9150544413602230616196),(2064,170982581944414),(2065,1031444175731146949),(2066,564567156877952006079993413780),(2067,51682885574663),(2068,227057674756183),(2071,1121523312888447028)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4092739c89113b1 0x31942e985d50a2e 0x19c432a8bdd1d2a 0x138c80780c31ce6) (w 0x17f406882671926 0x25ca7d1c34b1122 0xdf4065502b8b1a 0x175428b8015204a)) (q (w 0x2f7474a8c650ba6 0x3e8c81586710caa 0x30c64984e31346 0x99c80785fd01a2) (w 0x32e03d89831122 0x381a133c0d110f1 0xf8c44a84f91bc6 0x11dc55f840f13a2))) (q (q (w 0x30c29684430696 0x174e2fe80cb04ce 0x40c37f804113e5 0x37043b0870d1662) (w 0x225427c825507d2 0x25544e8892d045a 0x39cc1338e0f0ba6 0x32c2fe80c701aa)) (q (w 0x345a065c07b1306 0x14dc76f8041074a 0x27cc4af893f0206 0x27344ae8eb31132) (w 0x9f457a45d38886 0x13b4349892d1b82 0x1ad474a84e31c1e 0x22444ec88790ce2)))) (q (q (q (w 0x260c06585fd01a2 0x1f5c2e940cb80f6 0x23da2e9c7151662 0x9524aec93104c2) (w 0x269c11685d30ec2 0x395406a88910cfa 0x174e2fe80c30196 0xf8c29b883d0fb5)) (q (w 0x216427c886910ee 0x2f76437822d0b16 0x31961b883750a45 0x231a649c59304c5) (w 0x31942c38de38b16 0x383c34982a9126a 0x1acc2c88bdd09c6 0x110c72a85d30ce2))) (q (q (w 0x19442fe80d10186 0x3ccc48e45d38196 0x1ec8028fdf04fa 0xd445354bdd8ce2) (w 0x40c4f985370082 0x1d8438a8b310fae 0x2f744bb84f9145e 0x174c4c3886b111a)) (q (w 0x344448857100f6 0x32c2fe80c701aa 0xd4626f8e968197 0xd422e9c0cb1221) (w 0x349447c4351899a 0x19c4450900d0d26 0xe2a535c7770d66 0x2fc43cd834f0b82))))) (q (q (q (q (w 0x53c4838121021a 0x31406785870dce 0x29ac24d84e310c2 0x1f443e987291606) (w 0x14dc19583250fb6 0x23ec48583e317fe 0x13e448a859111fe 0x395448288911106)) (q (w 0x30c03d89010ba6 0x174c7ae80cb0bfa 0x6742c1410d8196 0x1122090c63b0c86) (w 0xe2e280819d882e 0x2ad22e9c4190891 0x319449a45fd8962 0x29ae103883e9123))) (q (q (w 0xc7c52c4bdd91e2 0x31062de8c4097e3 0x4d480c8e9d1a4d 0x10e2739c27d0516) (w 0x3d762668e95883a 0x29127d1c0d11401 0x39ac7c9870f1582 0x208a802c0d11fbf)) (q (w 0x27e45f54823845a 0x3fc387870d1582 0x2d665ac8a2e97d7 0x36764fe89f91b39) (w 0x403e42a806512dd 0x45e15782c3022d 0x35ca815c41d0c99 0x193c08b82c30bae)))) (q (q (q (w 0x40b60058db2822f 0x40c611a80ad0571 0x2e82819c82310bd 0xaec7f24ba18362) (w 0xbcc077843ea06b 0xdf400c800f002a 0x66281bc5d92046 0x40e6326843f016a)) (q (w 0x1a3c7268db30871 0x23841948b58a077 0x9f41589032a07b 0x23ac2d0903ca067) (w 0x40f62218eb30b16 0x3a927f8cff10209 0x197c81d4ea589c6 0xd7232fc63b0c7e))) (q (q (w 0x8b45624baf975e 0x95c319857a958b 0x40ac7c1457b96be 0x17ec12a83a30456) (w 0x7b45e587630ffe 0x38544f78a770f7e 0x143389027089a 0x15542b885b90652)) (q (w 0x217c6ea859711d2 0x15b46d1864f0c26 0x23aa2fdc5a111c2 0x15ea2fdc5fb0b16) (w 0x23da2bdc7bd0c6e 0x6407745fb8bf6 0x1abc1ff9025001e 0xb7475e85511d3a)))))) (q (q (q (q (q (w 0x10e23dec4d50562 0x31547974a778c8a 0xb161628e9a9e5f 0x4092815c50b16b1) (w 0x40963578a2d0baa 0x2fc626a8e4d17e1 0xb1281fc2331d5d 0xd0c2c142c58c12)) (q (w 0x151a303c607032a 0x410e235904187de 0x151a822c0b101dd 0x40d2823c46b07f2) (w 0x3e8c60f50359742 0x307e271886f11ce 0x1754824c64517e1 0x13543de8e270d26))) (q (q (w 0x412e16e85508f7b 0x350a826c693150a 0x2fc421c88a32096 0x13543de904d0c8a) (w 0x2962825c8db0f7b 0x1a4c6d9904f8c8a 0x93c07690519c4e 0x41561648262a0a7)) (q (w 0x57401683c90149 0x18a46d980330a8e 0x28b409e83f31d3a 0x414a019c4d5204a) (w 0x34a4019413d89aa 0x2a1445190488067 0x1354673462989aa 0x31fc7ae4ce788da)))) (q (q (q (w 0x15a48274c7f8ce6 0x34a626a8e270d26 0x408c81b8e7f14b1 0xdf41794e7f89aa) (w 0x191450280151ebb 0x39fc52c8ff51802 0x34a2600c4d52046 0x14740a84d2988da)) (q (w 0x95431b87ca82a3 0x3fd625885389cff 0x3d14572502587b2 0x36744404ae59452) (w 0x40de3e7893e9e8b 0x85c0e1504f9b3a 0x3d3c31783b6842f 0x29de53b8692876f))) (q (q (w 0x130a7a7c3dd1fe9 0xcbc5284ee79dce 0x17a434e4ff58bd6 0xb3c2c28f8a8d3b) (w 0xc9414a50578e7a 0x416601f86e6852b 0x416e2d78e231369 0x31dc39b81ed0ff5)) (q (w 0xb3a39bd05b1c46 0x8418647fb9f16 0x415a010c35d06aa 0x31c3774c779e9e) (w 0x3f4c430505781aa 0x11142bb4fd39142 0x9c2ae44458c66 0x417600782f2a0b7))))) (q (q (q (q (w 0x61282fc6ed1f15 0x2f2c7c540318062 0x2b962858ae4830b 0x1132830c02506b5) (w 0x2f2c3fd50638662 0x55c477506581fe 0x3eae7d583b691df 0x17a43f48a351f65)) (q (w 0x6a611781a89f67 0x1132833c9f91cfd 0x1b3c4964295852a 0xedc49550698d8e) (w 0x41ae27b89251236 0x300c47883b711ed 0x41b622188e711d6 0x41be7078fa310bd))) (q (q (w 0x40f4836507191b6 0x239c47988e120e2 0x1d1281ed05511b2 0x41b2838c20b0dd6) (w 0x23ca839c8f30d66 0x415482550758d92 0x40f436688f308da 0x2a8c2fd503d8b56)) (q (w 0x40f4479832911ce 0x18dc5b184448bf7 0x3bac54d85e7088b 0x2a6e1f18bff09da) (w 0xca447388f120da 0x3bf42fdc5fb11e6 0x17ee47585fb20e6 0x13dc2ba8e771bc9)))) (q (q (q (w 0x17ee2fd88e08aeb 0x97409e803311bd 0x40f42b688f308da 0x17ec83a85fb09aa) (w 0x17ee479858b0067 0x126c5ab8f450f9d 0x1a4c15388909547 0x19c455182a7918e)) (q (w 0x194422188f111ee 0xa9a448c10d0592 0x224447042a78ce2 0x224601985fb11e6) (w 0x22444d38c1f054d 0x23cc3288443021a 0xa9e2fd82c90066 0x224629b90290f9d))) (q (q (w 0x17ec1538a710065 0x2242153c8e711e6 0x110c5c088f71806 0x17ec47386b311c2) (w 0x236a153c8f3054e 0x23cc153810d04ba 0x4f408642a78066 0xcc364846d1caa)) (q (w 0x4f446f4033854e 0xa9e01988f2827b 0x359a2fdc2ff1b05 0x117c2294891851a) (w 0xbfc69a4a718836 0x29a61f18a689547 0x2c6257dcafb0859 0x37c25b1c4b30532))))))) (q (q (q (q (q (q (w 0x5cc2144b818966 0x27ac3f78e351c46 0x19a422587b70f76 0x16fc3438f610c5e) (w 0x20843ee85c90652 0x315e0c78c56983f 0x91c69aca6d0d15 0x360e14c80db0972)) (q (w 0x1c545698b311f5d 0x3a1c63d4e238822 0x1adc4684c7b81b6 0x9c409881149cab) (w 0x3bf63498e878172 0x2a127a2c6270819 0x3d147d7c4050b36 0x1324347837506f2))) (q (q (w 0x6fc08a4f458ce6 0x11540088346837f 0x1a4c1388e87022a 0x2b5c09886929d0f) (w 0x40a626486730a96 0x3a1c32c8efd12b1 0x13242a5867306f2 0x3d12743d02915ae)) (q (w 0x20bc4074efd8812 0x26344cc85e90c36 0x56c2c3891f1ba2 0x3bf420685e11326) (w 0x1a3c13e85bd03be 0xde474389950d26 0xf3c2a5867306ea 0x77e03d84c90a8e)))) (q (q (q (w 0x2442206c2dd0d25 0x4c40ae8ab71c5a 0x265456b869304fa 0x19cc0ef84071f5e) (w 0x1ec26485470a96 0x12641388a188263 0x1324339841d1036 0x2a142ce88e283bf)) (q (w 0x260c34785470c4e 0x152c339869303be 0x241a098c1310992 0x19320efc7b11c62) (w 0x6fa0b6c16d02de 0xabc34b41bf802e 0x240a2ebc5d70c4f 0x1ef2417c90100f6))) (q (q (w 0xce42294a198da2 0x3b44077881a950b 0xc255bc41b08be 0xe8434b8c85055e) (w 0x1b441fc83110bb2 0xabe28c90408063 0x1a5a188c9eb1a25 0xbfc6894ad78bb2)) (q (w 0x3a1e03d88e49c63 0x2a1628c84651509 0x9f462a81e300f1 0x10bc2de8b2e80f3) (w 0x3bf653e89eb0d2e 0x375a018c4d90061 0x3df26ebc4650a32 0x238a2c6cd870b1a))))) (q (q (q (q (w 0x1ec6934e879d0e 0x19242c14f459322 0x33427d7c65908a6 0x541a34cd18cae) (w 0xbbc76550298772 0x349c00a801906fa 0x2dda76dc4011db6 0x14540984b778a32)) (q (w 0x410607a8458a07b 0x34f41bb88310ca6 0x412e3688465207a 0x1e4517875d0e3d) (w 0x3ef443c88551222 0x144c189c5112a 0x137426a849b0556 0xc842b480798d22))) (q (q (w 0x3964767865306ce 0x146454284d502b6 0x541d182af1bae 0x40f469e904b1b0a) (w 0x116a38fc6d108ca 0x412e009837d01ea 0xc842b4859b00f1 0x14640ad8ecf06ce)) (q (w 0x541d182af1bae 0x191420d82f31b0a 0x40f48258d3d0e3e 0x350a03cc6d108ca) (w 0xfe4024836705ba 0xcfc23286d118a2 0x1164322904c8e3f 0xc447986530b42)))) (q (q (q (w 0xc623286d109b2 0x1d6c13e8ac113e9 0x24441b38a2f1a86 0xfe401885a700da) (w 0xc619f84650da2 0x238a036c63b1919 0x391401889830b4e 0x119419f806d1cf2)) (q (w 0x1b4347403189b2 0xc638f8030991b 0x2eac4fa81cd0119 0x1d6c3b08ac10e4e) (w 0x346c409822d145e 0x222440a801b02d2 0xc41b9876b0f42 0x56c0ac84ed01e2))) (q (q (w 0x391462883f90a8e 0x1b4403c837f09b2 0x3c018c465000a 0x2407a40798032) (w 0x13ec2f786a2811b 0x1c7e14c882281e3 0x76081801d01fd 0x20560c883310af5)) (q (w 0x1c4464c801d0ddd 0x22263b6877113fa 0xfc0a9827904b1 0x35ec6588279807a) (w 0x1f3c818801d0206 0x13e46ce894d0e1a 0x40c04f85369a37 0x412e6e0870d0f9e)))))) (q (q (q (q (q (w 0x96400e90590205 0x1f6c3b187171932 0x412c27a836f07be 0xa0c0ff873b0e82) (w 0x38dc16782d10522 0xf7c01f899ea097 0x96427a801d0206 0x370438887d71932)) (q (w 0x1db43b8877513fa 0x1cea1efce372096 0x3d6a4cfce3b1a1a 0x1b7a7adc6570a36) (w 0x412e34b86950ce2 0x413681184d30871 0xfb282acd8f0875 0x2ae20ffc1ff0402))) (q (q (w 0x192c2294ab981d6 0xbcc22950598c82 0x9843cc506d85e2 0x1e84699801aa0e7) (w 0x6e24d84ab0966 0x17463a087f90ba1 0x238a3fcc3dd1915 0x13dc1db4c8b8b26)) (q (w 0x353e6a7876ca0eb 0x2c2283bc28b0199 0x19a47884b0987ca 0xca460250798cd6) (w 0x41ee214861a980b 0x113260fc555183d 0x32464fc8c2b1922 0x17243e584850e6d)))) (q (q (q (w 0xe9c4f589f90fd2 0x40c5d7870f0e1a 0xca42aa857113e2 0x1cde14b8f08890b) (w 0x2b044fc8a450f95 0x34407f870f0e1a 0x148428f8e96948b 0x41f62c988d89e13)) (q (w 0x1e6283fc7810e75 0x16743cc50818b26 0x421670c8798a107 0x5b279fcf611e7d) (w 0xe147dd4f618836 0x3d863388f609f77 0x3342287ca5f0a1d 0x13fc43f4a5f8a36))) (q (q (w 0x110424d868c90ff 0xd522adc2f70ab6 0x36fe6df8cd1864e 0xdf27b0c6571ec1) (w 0x39a2843c51f0a42 0x10542164e6989b6 0x422e1dc8346a113 0x3e6a627c4d3189d)) (q (w 0x9f47f288d3095e 0x2d5c29b847d059e 0x22a40d9880d0fae 0x23161f18613118a) (w 0x16fc4698d251ae5 0x81410088c50c36 0x5c3ce83e305a2 0x952462c013001a))))) (q (q (q (q (w 0x11f47898f9b8466 0x3ff430d8b570a6e 0x27f43f488090fae 0x23143b687730eea) (w 0x15541b883a30bc2 0x1e743ec860f0c1a 0x5c0d9859d0b26 0x22a40dc8013001a)) (q (w 0x179c1f1889d0c26 0x23168018eec8367 0x4c00b800d12ad 0x235c0d98eea9ddb) (w 0x6ce43f88cf09da 0x4c00680172101 0x1e7424d8b6890ff 0x16f418e856f0d1e))) (q (q (w 0x179c307861b06e2 0x6e40b781690c26 0x4c00680170696 0x349445e41699166) (w 0x3d840b48eeb210e 0x5b420789dd0f9a 0x235c32786710d66 0x202443f87d9157a)) (q (w 0x1ddc53e89f9146a 0x1f6c3e887cf0faa 0x3400b81b30a6e 0x5a646783e30026) (w 0x5c0b7c25f0f31 0x32820d9c013001a 0x5a446981b99e4a 0x5a40b788a082d3)))) (q (q (q (w 0x233c0098017001a 0xc76192844c82d3 0x2294307c2611139 0x29ba0b4c8cf02d2) (w 0x1f361f184ab0bf6 0x2792452c0ef0879 0x11724eec2f90b8a 0x17a46d2445d81ea)) (q (w 0x15e46db857693cb 0x364624f8d9094df 0x2b044f58c271989 0x169c44e4c2782ea) (w 0x5a44578eed1b6f 0x22be6db88ae82d3 0x1102371c6e30895 0x30c068885d09ae))) (q (q (w 0x301e28d8c0690bb 0x36de6a181390aa1 0x5c43f8f390fb1 0x307a776c013001a) (w 0x106c45b83291922 0x1e7c14688a902da 0x1f645aa87a10b4e 0x235c35e864f10fe)) (q (w 0x22740b488bb1dda 0x4c006860f0f46 0xbdc42e416d802e 0x1bec3f082471a26) (w 0x199462f882d104e 0x2d543d0846d02da 0x1f640b488bb045a 0x1e8c14685bf10fe)))))))) (q (q (q (q (q (q (q (w 0x4c00680170c1e 0x5c46981b31026 0x22fa0b6c013001a 0x3400b816d2106) (w 0x93c694416d8026 0x11b4364813d19ce 0x154409c9050827b 0x135446f862901de)) (q (w 0x6cc2ce82628367 0x5c309834b027a 0x5b4364860f001a 0x22bc0b488bb08da) (w 0x4f450188b2827b 0x5c00680131026 0x4c006801702de 0x1454263854a827b))) (q (q (w 0x5b610382d282d3 0x402307c4d71571 0x117c0d9485d807e 0x3409e895690ff) (w 0x114a09ec013002e 0x1f62454c65308ce 0x255a457c18b0b06 0xbcc178851b1152)) (q (w 0x97c0cc48b3827a 0x186c2f386a904e6 0x126c5ab87d51012 0x1acc32685bd0d26) (w 0xbcc17a88311ae6 0x1ff41f186710cae 0xdec1b983771166 0x1e64167827d027a)))) (q (q (q (w 0x3f6c2d389568333 0xddc3cc819904e7 0x66609e837b06e6 0x95222ec4ed08b9) (w 0xbcc17a864d0456 0x27f43388657027a 0x41020ccc1990eda 0x420c4d648bb8cae)) (q (w 0x1e845ab87d10bf6 0xddc23484630f3e 0xbbc00d837b06e6 0xbc445d87a5027a) (w 0x66445987fd05e6 0xdcc1bd83771062 0x19ec3d0401b827a 0x3b043d0479f88c6))) (q (q (w 0x13b429984ab1a92 0x1dd43eb879f08a6 0x6c409828d059e 0x195c17982f105de) (w 0x6643d288b30ffa 0xdcc1bd83771062 0x328c6c4401b827a 0x1e7e1a6855c8333)) (q (w 0x1d6455e85e7115d 0x4f417882f5159e 0xbd6168876d146a 0x1d66081801d1561) (w 0x326412a805f207d 0x1c443ae8103003a 0xbcc178845c8ebb 0x1f6222ec653027a))))) (q (q (q (q (w 0x22ce55e88af8b26 0x20d43ae85a71fb5 0xbd410282011166 0x1dac329879908ba) (w 0xdcc1bb837b05ca 0x255c00d87c1027a 0xbd625a89dc8037 0x117606480d70dd9)) (q (w 0x10f2459cf110d09 0x1e0453748bb88c6 0x333246bc79b117f 0x10e24d6c01b20e6) (w 0xddc4d649dd88be 0x26b609e837306f6 0x255a558c51b1151 0x135c21c49ad935a))) (q (q (w 0xa5c0b98f889573 0xdec1394ccd9812 0x1e6409e837306ee 0x3626237843884e7) (w 0x31161f185fb1889 0x26b44c8876b2109 0x4f41bd837306ee 0x1f6479d8c1e9d83)) (q (w 0x26b44c882e50b26 0x1e74139837b06ee 0xa3409e83730b3a 0x5bc40982610f46) (w 0xca473888128f47 0x1e8c3d2810d0fb2 0x26b44c8827302de 0x4f41bd837306ee)))) (q (q (q (w 0x1ff42368a588f47 0x11b455c88a49027 0x1b9c02f8c3e914b 0xc0c17d84191e02) (w 0x16fc6028633174e 0x2c1a52cc3e30652 0x1bbc21f805f0936 0x3fe452c836f0186)) (q (w 0x1dac5d382fb0606 0x105c20c863305ca 0x26b44c883290b7e 0x1e7445287fd07c6) (w 0x1e843d187a50b3a 0xbbc179816f1d82 0x4f41bd837306ee 0x3012172c8af04e6))) (q (q (w 0x19c43598dd109da 0x1f6430990750f82 0x26440b782e5021a 0xdec1b98377135a) (w 0xb944098273027a 0xdcc1bb82ef06f6 0x3b043d0813d05e6 0x17a46fd416f8f32)) (q (w 0xb960b7895684e7 0x2fa181c519017d 0x18bc22543778a2a 0x1dae35b813086f7) (w 0x1e76317862d1089 0x28bc65847a18d0a 0x5ba3d1c0051932 0x361400c8d87001e)))))) (q (q (q (q (q (w 0x3a742a8851707f2 0x5be23886bd0a96 0x261c69386bd143d 0x11c426d84d70996) (w 0x104437189f48f4b 0x1f0614c8c7a8dc7 0x1f662368ce711bd 0x28b4322839703a9)) (q (w 0x10aa0eac43b0882 0x1ff653e89eb14f6 0xf64409c4af0a71 0x22966cd843c908b) (w 0x62601c856b0311 0x6242cd8def0881 0xd601c80348313 0xe605583bf0141))) (q (q (w 0x2ffa1dfc37b0d09 0x40a2b5c4f507a2 0x22be02f819115d2 0x20a4122863118bd) (w 0x38d43f387e30df6 0x106c45d49918b7e 0x26b61f1900a9177 0x1152516ca730fc9)) (q (w 0x3a52cc3c3078e 0x30da539c4e1099e 0x10e253dc6590682 0x134c6a34ae9863e) (w 0x2c405c813e960f 0x1236246811c983f 0x1a3261bc41f1b29 0xc3214dc29b0b8e)))) (q (q (q (w 0x18c457c4c7b8702 0x3a7460087bc95f3 0x1b440ac8031207a 0x2c4768904509aa) (w 0x6ca3dec41b1036 0x1b242d185931172 0x2864768826504c6 0x1ce61e987388367)) (q (w 0x151a6c3c51512b1 0x10ea6cac3f30da6 0x39421d4d9b899e 0x18dc6294def883e) (w 0x71c1254c538c62 0x3445a84e718392 0x299a760c293045a 0x13fc4414e039c06))) (q (q (w 0xce40074eed8c72 0x18c46b34d3d9a7a 0x2cd279dca7f1e4b 0x131c74b4b35862e) (w 0x3e262ce88d89ec3 0x400e20083f51d2d 0x3d2a52dca5b1839 0x28dc59e479d8f3a)) (q (w 0x2362805c66713c2 0x1af47fd503f8b4e 0x41061498bf29ff7 0x41462df89451e75) (w 0x199c4f089451bb5 0x41ce2f78d1c9bb7 0x332283ed07d1211 0x421648490839e7a))))) (q (q (q (q (w 0x3f4c0d88d251fc9 0x1db4386818f20ca 0x2464648857b102a 0x242c47d82630b4e) (w 0x19c432782c90c26 0x15642b889130d66 0x3f4c08689089fa7 0x3e244834fd39226)) (q (w 0x40d27e9cfd3210f 0x169c2d1903b09c6 0x244c359867104c6 0x42367c4841b08c6) (w 0x32ec4fb83410b55 0x22ac45e84cd1d2e 0x98408b82c305aa 0x244c35988a1211a))) (q (q (w 0x45e7c4841b08c6 0x3a5c72284df2075 0x45c05e8c890a3e 0x193c231841b1f12) (w 0x45e48986b30ce2 0x40ec6c486230aad 0x19c434c8a491156 0x242216ac9130d66)) (q (w 0x40fc47f810d127a 0x45c48182d5081e 0x32241a88be30bce 0xb5648986b30c9e) (w 0x242448c85551c29 0x179c16a846f021a 0x193c05e8be309da 0x45c48189130d66)))) (q (q (q (w 0x3f4c47c410d920e 0x236408b890304c2 0x244c1a885ff121e 0x220c6e0903685ab) (w 0x241416a8eeb09da 0x45c481849b09aa 0x168c01942d59226 0x23e47e9890f0b42)) (q (w 0x43416a88ab0586 0x240c48986b31142 0x3f4c5bf4033822e 0xcc2ac86991eea) (w 0x243a086c1171206 0x216c47c8fd30b2e 0x228408683511912 0x240c48986b30c9e))) (q (q (w 0x40d2019c033022e 0x98c0fc85a31f42 0xcc41788a114be 0x3d02086cf891226) (w 0x387c594849b129e 0xb3a08bc6b30ce2 0x9f427682d594ea 0x6c40dd8fe5126a)) (q (w 0xf8c5888861022e 0x193c45085a3121e 0x1ec447f89070d66 0x23e42d38f891202) (w 0x244c019810d120a 0x395a086cb7d11b2 0x24147c4890705fe 0x244c417810d1eb6))))))) (q (q (q (q (q (q (w 0x35ba08bc0331202 0x1acc32785a10b22 0x2ca408b886086a3 0x228405e8f09117a) (w 0x20bc086835111fe 0x38c208bc9130066 0x23fa1a8c3e3145a 0x16f41a88623a07e)) (q (w 0x243c48484e51492 0x45c30086051dfe 0x3c2448288bd16fa 0x2f45f18f5b09da) (w 0x20bc7c48907021a 0x193c35980331202 0x3132019c9130d32 0x28d422a8a110646))) (q (q (w 0x2b3c3b684ed0fd2 0x344446b410d85a2 0x22fc39d411799ae 0xcc776891486a3) (w 0x24544a0862307c6 0x168c48785710066 0x3fc02f8d169157 0x3d0a45fc01d0206)) (q (w 0x29fa46bc3e51772 0x34dc34f8631195e 0x1d5e4558756929f 0x3552455c00901dd) (w 0x36cc7514a2da08a 0x106c27184391c9a 0x2c92524c6cb08c6 0x2362592c7630fda)))) (q (q (q (w 0x38c82247578eae 0x3b440d987d910fe 0xb3a0d9c4670d92 0x1ddc3ae82d10392) (w 0x284462b883b106a 0x108c05d864d0cca 0x15642dc890b11f6 0x13b467044238ae2)) (q (w 0x3fc24d870d0a8e 0x68c0ab8b6b195a 0x400c21180f5009e 0x32b20d1c95b1082) (w 0x34c34984238936 0x1a7c4a7827d0cca 0x1d743b88835059e 0x68c08682050402))) (q (q (w 0x250447c81b31202 0x40f42d18261121e 0x242c47d865308ce 0x241448986c90696) (w 0xcc48a85710eae 0x43646c86230ab2 0x243c3148cdf076d 0x20bc23684d50b46)) (q (w 0x156446c810d1206 0x188c1a58033122a 0x1d5c48289130d92 0x3ad43de82628067) (w 0x43681e841b1802 0x1542019c033210d 0xcc83e41a382ae 0x154428a90028067))))) (q (q (q (q (w 0x136c74b47578a96 0x55c3ab84cb16ee 0x25145ae8c1c8eaf 0xbdc55c47bd90c2) (w 0x27ac60e8d1310c2 0x203c402841b0eee 0x330447e82071202 0x3072417c0330b7e)) (q (w 0x21842df87bd1b72 0x172479f8c5e8f7b 0x1fa44f58a071bfa 0x15542df876d0ede) (w 0x1ef41028201059e 0x20bc4208757128a 0x23ec46c85931212 0x241c47c80331216))) (q (q (w 0x168c46c45c99f12 0x17262e4890f0f7b 0x2ac2417c3e714ad 0x21fe3228e591b9a) (w 0xd6a47ec2d90a9d 0x1e7c528494f865a 0x208441387e90fc2 0x12ac6fa479f8aaa)) (q (w 0x2df44884ab98822 0x20b4779882096bb 0x17ee2fd8f4096fb 0x1a7c41d8b251069) (w 0x2cf43198d50964b 0x241c3d885bf16d2 0x413474b47b18696 0x115c248864c96ff)))) (q (q (q (w 0x193205ac0b1016a 0x402429c44578176 0x10ec7268fa88923 0x2dfc2638d8706ee) (w 0x117c32c841b14f6 0x37145a383469773 0x18c02f86e697c7 0x337e50a89f6989b)) (q (w 0x37421dec3bd0772 0x114a6a8c5870b2e 0x362632984630836 0xe3c1bc83b909ce) (w 0x1ba431b8eac8773 0x139e333869f04aa 0x195c374c85b1911 0x1ae432b8fe690b7))) (q (q (w 0x36e635c885a9913 0x1a7a70ac4ff0a6d 0x1d8c12c4ead944a 0x395628d8e549ddb) (w 0x149a08bcc9d022d 0x195c680452786e2 0x3bc61138ef09a03 0x34062ff85211a01)) (q (w 0x14c25dfc2f9177d 0x402a779c4fb07a2 0xbac2154f3f8a16 0x195c6404f4181ae) (w 0x3dd62798ab49903 0x3ea65ae85c90c45 0x16742c99085120d 0xc8c019890f11b2)))))) (q (q (q (q (q (w 0x188a7e9c7bd1b12 0x41f4019866714d2 0x3f4c27687bd121e 0x2432311cfa9120a) (w 0x9f441d81450e52 0xe646b389e11bb6 0x150c74b88830872 0x199c27685150a76)) (q (w 0x16fc20d8a7b11f2 0x2d7436e8bb9120e 0x243c34c867d0c46 0x2c41b941458066) (w 0x106c7268d6d063e 0xdcc1ca8f6086e7 0x22a408d85e31b9e 0x2ee453d834b028a))) (q (q (w 0x1b7420d88a1205e 0xcc33e862316ba 0x3cf452841458d32 0x95431a857686e7) (w 0x20ec41a87630fda 0x106c45483230d3e 0x188c5ae86dd0cce 0x250434c80330cfa)) (q (w 0x33921cac1451212 0x20cc48382f713d6 0x14ec4e18b7f0872 0xe5427685150a32) (w 0x243c36e81451212 0x19f45ae86990836 0x17920a2c6230066 0x2c417841e183c2)))) (q (q (q (w 0xbc66c4811b0bc6 0x220c1cac4ff1d71 0x51436989050936 0x397441d41458c46) (w 0x30c27686a10aef 0x5147268d6d05e2 0xcc333841b1142 0x179627f8532828b)) (q (w 0x22aa311c6d9160d 0xdc24c48ab8022 0x146474b40378872 0x514488490d8a2a) (w 0x5142318910828b 0x25060328bae828b 0x348a528c6771b2d 0xeac55a431b8636))) (q (q (w 0x54c12c853703d6 0x1c5c39189fd0fb6 0x3fc14882830e1a 0x35b424f80c31a92) (w 0x242c47d89110066 0x3c241bf84ed0936 0x2454441851b120a 0x29a65ae88f9028a)) (q (w 0x2c2a5bfc6b51b45 0x19c43558e1f03f2 0x39341788d6c9773 0x15226d1c41b08c6) (w 0x368c4884dcf82ae 0x2286450849b14d2 0x2ee2534c3d11b85 0x7dc04d4ddb8d6a))))) (q (q (q (q (w 0x7de35e85c88137 0x168c48386f7121d 0x1a9c33282630b3a 0xcc47f8dcd0cc2) (w 0x362408d81f7120a 0x195c4888b5d08c6 0x23fc4508145122a 0x1bde3338b628b93)) (q (w 0x2d8e4f58a071a55 0x29f448385bf03bd 0x2cbc0db41df93d6 0x27ac53e82ff0b7e) (w 0x2af46198cc8965f 0xccc3bc87a69a57 0x1141d2820707d6 0x15e41b98e1d0582))) (q (q (w 0x199c2aa85e91e7a 0x2eb463743738b7e 0xfae32b851b08a6 0x355a2bcc0d110d9) (w 0x1a6a3bcc15709ae 0xdac25f47a78c66 0x1094245436b898a 0x122e17287c6884b)) (q (w 0x2cea09ec13d1195 0x161c47944bf8842 0x142c56744c58b12 0x1be406d8d988a17) (w 0x275c37c88788b13 0x265237cc9831222 0x121a3e3c98300f6 0x3e0a243c4130946)))) (q (q (q (w 0x2232465c4c709a6 0x2dda59dc98715ca 0x177c3134bad82b6 0x31be0ab8cd88c4f) (w 0x96266cc1e30e75 0x1c2437380df10ba 0x217632b8c068e13 0x14cc29b849f1049)) (q (w 0x10540db48259dbe 0x1cac39786e108ba 0x10ca603c05f00c6 0x35c3734d579e82) (w 0x3e926cccf710192 0x20c270fc99f0402 0x96274bc4c709a6 0x404a607c411181e))) (q (q (w 0x1b141624eb989aa 0x1dae28b876a858b 0x3a42784c4d3208d 0x1b246734e9189ba) (w 0x34a63648d2899cf 0xaba54bc46b152d 0x10841bb42af88ca 0x1f6636487d886ef)) (q (w 0xef27a0c51d1ff5 0x1b3c79743bd8a42 0x31fe2668c7e9e5f 0x174276dc3f51db5) (w 0x11bc0c445d18b5a 0x337e2908cde8313 0x16221dcc3bb0771 0x196c32f45898532))))))))) (q (q (q (q (q (q (q (q (w 0x15ae192856a8cb7 0x7fa32fc2ff0ff9 0xa4c52d41ff835a 0x20be032882e8ffb) (w 0xaf2507c2e7141d 0x7fc10142bd9296 0x80e678899e83ff 0x43214ac4950529)) (q (w 0x38c555410d88be 0x16cc2d88e5a892b 0x267e62987c09297 0x221a52dc3f30799) (w 0x3c24548878d8a 0x19a423e868898a7 0x146c35b8bb899e3 0x3d860918c489cb7))) (q (q (w 0x273a7d2cc4d0205 0x12ac45f49cf87b2 0x3fa45fc4a9093a 0x3ea6081805f1f5a) (w 0x3f4e25584111bd1 0x2cf20e3c1c70abd 0xa645214fe78cce 0x9ae13582549487)) (q (w 0x3fee1fa84011fb5 0x402e28d86b70a95 0x404e32b851b017d 0x1a7a817c6cd1c4d) (w 0x38c73a50358246 0x40de130891a9ceb 0x3b6a81dc4011ef9 0x55c26e855118ba)))) (q (q (q (w 0x411e36489ba9db7 0x55c03d898d18ba 0x40ee1fa903aa09b 0x413481d90470aa1) (w 0x186a823c15709ba 0x119c4dd45d18ba2 0x411e03d898d208e 0x30c481d8c7f0c51)) (q (w 0x1b2423685510ef2 0x55c823897b1376 0x30c590477989ba 0x26fc1cd892504fa) (w 0x1dac2478ea50d26 0x152c7be84ed0ce6 0x242423684dd1d3a 0x25ec4dd86c90ada))) (q (q (w 0x34a2247c98d00f6 0xfcc31487d90272 0x15040988f7d07de 0x11b436488a3091e) (w 0x263403d897b1376 0xc7c2d388ea891f 0x4e453b8d291a86 0x1b24247855101d2)) (q (w 0x25ec4dd846d09ba 0xa9a247c98d00f6 0x339c30985a11e2a 0x25ec4dd848f0fb2) (w 0x36da247c98d00f6 0x35b428c8f7d1146 0x13744618ecb1b46 0x123c23386c9207a))))) (q (q (q (q (w 0x13b46a782d09863 0xe444dc8547040e 0x22a26dbc6c90baa 0x146415785472052) (w 0x26fc6db8f159efa 0x1a5c55086450cca 0x56409c89251d52 0x40f43bc885109ba)) (q (w 0x40ee364848f08ce 0x249448482071765 0x9f415882b71372 0x13b44df813507fe) (w 0x3a742a5900b1efa 0x1374061903b0aa2 0x1b2481e877910a2 0x22e25d9c48f08ce))) (q (q (w 0x150450e81410172 0xd1c45440b988ce 0x1a3c32280b91cb2 0x13741c8839307f2) (w 0xdc423386c9207a 0x36459089be8173 0x13742a384ed0a36 0x9f424786c908ce)) (q (w 0xadc48482b1124a 0x26e20a0cc3112f6 0xabc6ca896912b6 0x50405c8f7d0a32) (w 0x214426e82b1124a 0x119c364903d0ef2 0x3c5205ccbb3091e 0x36dc492414188ce)))) (q (q (q (w 0x26fc0a0813502b2 0x1a5c55086450cca 0x119c81e80b91d52 0x1de442884dd0d92) (w 0xfe41a340b9891e 0xdc42a38e5908a6 0x26ea0a0c6450c76 0x6ec11440b98172)) (q (w 0x31ec1ad4229836a 0x13b47a842af86ba 0x244c51787611662 0x207c0ab80a2891f) (w 0x174032824710ae 0xe34061897101f6 0x10e421d8a970732 0x28e233841b09a6))) (q (q (w 0x28c2a0ca031309 0x1c5439381530116 0x3dec3ad87611582 0x145428c8a2f112e) (w 0x3fa051c22d09da 0xef42a747798e1e 0x22a61de88fc90a3 0x23f62a5838f0a9d)) (q (w 0x28761fc83ff0b55 0x1e6c1758c4d129d 0x253e20984151b7e 0x6da3dac4110f69) (w 0x20543774aa18822 0x111449e4bb386de 0x1d8c41b8eac888b 0x1a7a618c7f30fde)))))) (q (q (q (q (q (w 0x211e31b862f108e 0x368c26b881f14fd 0x244c051822d11a6 0x23d4130892f04be) (w 0x23d412f89130a82 0x107467680fe8147 0x152420083f51ef6 0x261426b815708da)) (q (w 0x24bc53f8cc7103e 0x97c489822d04c2 0x1db4777885711ea 0x28bc3b0871513fa) (w 0x265c12f848f1226 0x23d4130892f0146 0x97c5018912891f 0x19442b481f91ea))) (q (q (w 0x1c542a5810302ae 0x28bc5ac876109da 0xca4522887b09ae 0x169c4b88593137a) (w 0x1af440f898508da 0x984497848f13b6 0x28c4cb825f1226 0x168c4e940a391ea)) (q (w 0xca051c8f50146 0x3264370448f84ba 0x3e5401181c10e56 0x389240fc9eb0aaa) (w 0x275a42bc41d098e 0x41d44b848d38146 0x234c5fe4913937a 0x97c01948d381b2)))) (q (q (q (w 0x2d6647a88d313ae 0x3c0a44bcdf7112d 0x10cc2168413082a 0x2ff62718d32882b) (w 0x369a39cc4130e71 0x2b544094c7b9f5a 0x24a427a84ef06de 0x24a61038c1c9027)) (q (w 0x2402118c7070461 0x303a450c4ab1142 0x35024e3c9ff138e 0x1d043738813007e) (w 0x8cc53f4c1d8e76 0x3b5c37e4ced8506 0x8040c7818d05a2 0x32406b89c7183a))) (q (q (w 0x3f4c5e488d509ea 0x33b41ef84ab0822 0x1f5c44488128dfb 0x30543ba818d138f) (w 0x1dd20c6c20105a2 0x1bf438449c7938e 0x1c5c3ae8c99003a 0x204c3ed87d30ec6)) (q (w 0xb3c39d87410526 0x23e40c68ced1396 0x242c47d803316ba 0x1dc40ed89c68dfb) (w 0x242c37e81db8eda 0x37a37ec03311f6 0x3fc01f8041181e 0x600080030206))))) (q (q (q (q (w 0x96412a804517dd 0x438689fd13f2 0x80414981af0e16 0x31ac4e582d1059e) (w 0x1e940b7400199da 0x284448c89150212 0x55c39981930ae2 0x251422588410e76)) (q (w 0x18c431b82070402 0x9544e582d1059e 0x27e451a877504b2 0x242c386871513fa) (w 0x23e467688d90c26 0x64a001c03316ba 0x1c0439980670652 0xfe10382010e76))) (q (q (w 0x1db44fe81090f45 0x33b446c803f05a2 0xc00e80ff0206 0x1bf4482890b0002) (w 0x2d7447c82910526 0x27e478e403f8066 0x2ccc64c404193fa 0x1b9c03381931aea)) (q (w 0x80439d87010e66 0x1043b682d1040e 0x40c67688fb007e 0x242c0008003003a) (w 0x23e414886fd120a 0x400a01fc03316ba 0x135c21d8549083a 0x174c48084ed08da)))) (q (q (q (w 0x2cc40ab86e708ba 0x1d84420873b0e7e 0x305412c82070402 0x23ec4a28291007e) (w 0x3fc061801d19da 0x241448580010006 0x2d7447c80330dfa 0xeb4678836e8007)) (q (w 0x37040208a070b8a 0x1db43b788891ace 0xc53f82cf0c62 0xcc47d890b0002) (w 0x1102001cb5d11f2 0x1af42a8403f8632 0xdc41ba84010a56 0x37e1f38bae80cf))) (q (q (w 0x243a0c9cd1d1165 0xe00181af8b46 0x40a10bc21f042d 0xc46c421f9782) (w 0x81c3ab88408633 0x241c48a8ae320a2 0x164c2ce81f71212 0xc6448184670066)) (q (w 0x2d7447c87bd121e 0x1cfa0fbc8d90e6a 0x12e45f946fd88ba 0x1ec45468fe68e03) (w 0x3472384c9070cce 0x3d9c7d889e10a1a 0x1e2c5038a351466 0x30e41918b9d0f1a))))))) (q (q (q (q (q (q (w 0x23ec48583cf2006 0x1c2444185bf0cce 0x3e244838cc11082 0x243c0a2890111fe) (w 0x240c32984670f7a 0x2d7447c80330632 0x1c2e0fb86bd122a 0x77c62f80c31f95)) (q (w 0x27820efc907140e 0x243404081df1066 0x55c385854909da 0x1c2424d84b910c2) (w 0x3e244838cc11082 0x119c5ae88f911fe 0xcc33387bd121e 0x1af448a81451202))) (q (q (w 0x40fc18c890303ee 0x77e00580f4828b 0x28343ed86311079 0x139a0fbc4ab1af6) (w 0x13fc5954319946a 0x1c263308dde89cf 0x32462685850405 0x1c5c50380ff0206)) (q (w 0x2d5c3ed87d10eee 0x241445080328407 0xbc46aa470b828a 0x23ec10147338836) (w 0x51448288ff0e16 0x17244808b5d11f2 0x6be0d780330b4e 0x36a40f580ad1d5d)))) (q (q (q (w 0x53c4e580ff003a 0x220c12c8d2f02a6 0x1c5c39485a3121e 0x14cc3ed87770ec6) (w 0x23ec48581af09da 0x1c2c5ae88f90066 0x51448285a711fe 0xc481403391b2)) (q (w 0x2e02001c8d90066 0x18bc58b40338526 0x1f444e740ad8fa2 0x6be7d4836e828b) (w 0x2e620a2c81d0289 0x2ce22e4c3d1064e 0x2eba385c4ef082e 0x12cc68d47358a5e))) (q (q (w 0x301c31981c08eaf 0x1e9608281b700c6 0x1e6a3d8c4b30a71 0xf4429b47bd9f4a) (w 0x273c53481ae907b 0x7478f48419946 0x18c1af4861889a 0x228660381769107)) (q (w 0x1cea459c37914a1 0x236664c8c4d04d6 0x14a001c0031221 0xdf469e4053878a) (w 0x23ee1e2805311f3 0x3a9247fc51d1f69 0x96c00149019d76 0xaae155800284b7))))) (q (q (q (q (w 0x52481c38516e5 0x8c2482c3770606 0x117c0b44025804a 0x195433b86aa82d3) (w 0x24263668ad8920f 0x39dc27b8a2b14fd 0x2ad41008d3e9217 0x243e5a48b56921b)) (q (w 0xfa488c5211951 0x984478403f89a6 0x265c5ac8984922b 0x251612e80029233) (w 0x122a4e3c51f1165 0x32b2515c0e901c6 0x2b662558a5181b2 0x98447085a11229))) (q (q (w 0x279e27f89e6922b 0x238a58bcd53145d 0x2d7647388e51d7e 0x2d743e0815910bd) (w 0x8b447188e50822 0x37a43178b2a8f83 0x4445494b2b89ee 0x152a5aec6770a3e)) (q (w 0x27825b9c15909ae 0x27425c0ca2f161a 0x147c4ac4b99922a 0x134c5554bc18cae) (w 0xce428c83cc9557 0x153c244855097df 0x32a628a8e8a983b 0x2ad2555c46b1555)))) (q (q (q (w 0x40b46304d4192fe 0x191424b827b087e 0x73c125427b828e 0x31862688f82892f) (w 0x40f26a9c46711cd 0x217a6d3c6c908ce 0x26924cfc8e3133e 0x145c48349a58146)) (q (w 0x224633388909b6f 0x1e8259bcb370899 0x16fc3ce47a1951a 0x2a361468df08f3b) (w 0x377e25584110f39 0x114a712cd691e4d 0x1e7419184ed081e 0x1f362558c450f9a))) (q (q (w 0xb967468e7505c9 0x3116301834119bd 0x3bf273ac4010aa1 0x414639870f0936) (w 0x19a42778a0c98e7 0x3aa614887409cef 0x16fc25c87a11425 0x21ac03d886c8f43)) (q (w 0x1d967d687649d5b 0x278c3178e631961 0x1c5c6f4801d01fe 0x1f3c4fc85d30fb6) (w 0x15ac3cd4e638a66 0x204a757c0c7189a 0x138c6b64ebb8dde 0x3b5e2de8d729d7f)))))) (q (q (q (q (q (w 0x17ea019c03310bd 0x3c419b45fb8956 0x32945ce86e50f06 0x17c38b8a351606) (w 0x1f6c3e787d300c6 0xf8c27f8e15160a 0x29d4168433785fe 0x281c58f46e589fe)) (q (w 0x4fa53ac5bf13d6 0x1394693413f891a 0x13740d1448d89a2 0x2c7e12f80028347) (w 0x2e7611c80e504a1 0x672693c59311ed 0x281c5c6419d89de 0x10e25c6c5bf13d6))) (q (q (w 0x384a77ec41b08c6 0x22d4344431d863a 0x3c561468e469c27 0x14409818d0e81) (w 0x281c3ba8d089e3b 0x3426148870f0e2a 0x1bfa0edc00503b5 0xf7c1678c9911b2)) (q (w 0x740ed8005031a 0x1d8c38b810316f6 0x3c743e789f90fb6 0x1f3c703418d99da) (w 0xcac22641db9b3a 0x23666048d4087bf 0x1a8a447c07b111d 0x114c2768b7b9e6e)))) (q (q (q (w 0x2e005808c9813 0x98a6a0caed1fcd 0x13543ec858720a6 0x11b42c586c90b22) (w 0x3a6e3018e9a9c0f 0x3c762df82ff16c5 0x25e64bc8ea110e1 0x3a8626a86290aa1)) (q (w 0x5400c801b1e89 0x6e26c84d5001e 0x1f842ae86330f39 0x2cfc4424f45904e) (w 0x366e20e8d9a967f 0x16fc5b1855b14e9 0xf8c0ed455b940e 0x147c5a3870883b7))) (q (q (w 0x13945234a759b8a 0x6560ca8c349ea3 0x30d647082ff11c5 0x23927bdc6b31771) (w 0x338c5f64f7d854e 0x2f765ee8c149f13 0x24ac48f8f3f1245 0x361482e4f3f910a)) (q (w 0x3d726c2c3f907de 0x3e3447a4f5d801e 0x3ed682788809f1b 0x76c4404fcb8936) (w 0x239c47088e511e2 0x97c661841b0b16 0x3e4a7e9cdef2102 0x28ea7c9c8e509ee))))) (q (q (q (q (w 0x106c47388e51806 0x28ee693825f081e 0x2f7431b8b3f125d 0x14447380a51f26) (w 0x160c0c580590096 0x8ec0dd82290c22 0x19341b883751a86 0x93c18f838d0732)) (q (w 0x355421c80c3049a 0x2412f8d271476 0x9742c3858b1fa6 0xcc478404b8ca2) (w 0x236c47a88e111d2 0x22f402cc8e70067 0x10e412780eb063e 0x3f4c004825f1aaa))) (q (q (w 0x12c12e85870b16 0xacc15281948377 0x4720cac013171e 0x51c1288e01036a) (w 0x110418f8399032a 0x4760048def01d6 0x2394478818d11e9 0x3df4019414791da)) (q (w 0x106c610811d0067 0x12c0dd864b083a 0x162c7e9825f04ba 0x162025c6610b0e) (w 0xe5c330868f04ba 0x355421c80eb063e 0x161c02586430c92 0x3f4c004825f0b16)))) (q (q (q (w 0x28ec2918a148097 0x10741a285810cc2 0x4767e9804b0686 0x162c12e803311cd) (w 0x3f4c025834504be 0x161c08e843b01d6 0xe343308fe08067 0x11046cd831f06e2)) (q (w 0xcc2c380eb0c1e 0x397c42f404b8012 0x4764f0883b0eee 0x23a45038c5f11e1) (w 0xa4c0c6c2cf0ede 0x6ee42f81958cce 0x381c4d281951a4d 0x236c42f858b0a5a))) (q (q (w 0x97c12e85870096 0x12e00185910066 0x1a7c1c48f1115f9 0x281c4e48d6719e2) (w 0x1db43b78a3519c2 0x141678bf319da 0x9f45c781e30cce 0x97c2b881bb0746)) (q (w 0x14b44d2858b027a 0x9447ae88db1a4e 0xd4325841d007e 0x12c2458cc301da) (w 0x381c2c3858b1bde 0x1644019825f04ba 0x393457440358006 0x161c01983711e82)))))))) (q (q (q (q (q (q (q (w 0x65628d87328097 0x162c09e858717c2 0x10040ae41bb8066 0x3a54220801501d6) (w 0x161c2a3854b2036 0x122c02586bd04ba 0x8a6019858b1bde 0xb3c03381571f19)) (q (w 0x37044ad876d107e 0x161c0ca825f11c2 0x219c27681bb027a 0xcc2c58def0916) (w 0x381c2c5822911e2 0x9745e8803304be 0x110401f8d5c80cf 0x19c66180ed083a))) (q (q (w 0x161c01980350096 0x236a019c0030b22 0x3e3446d4035831a 0x97c01ac035007f) (w 0x349c33384d70b16 0x14b426a89a50d7a 0x199c01a404b8b0e 0x269430180359a4e)) (q (w 0x572033c5870a5a 0x6362a783cd012e 0x269208ec11d1e7d 0x6ee2c3852d006a) (w 0x9dc3218607058d 0x6ec4338e9b0d4e 0x236a0ddc0670ca2 0x1994128827d15ee)))) (q (q (q (w 0x3d0435388a50c8e 0x19c29689a50ca2 0x14a424580ed04be 0x97c01a858b0b0e) (w 0x161c29689a50b16 0x147408e8d26806b 0x126c0dd803509da 0x135c269858b04be)) (q (w 0x161c29684d5134a 0x5462940358096 0x12c67c80348097 0x131c2c585870a52) (w 0x2f6201ac25d09a6 0x30c46d88f114d6 0x240248d55005e 0xeec1e4815f01ea))) (q (q (w 0x106c1a08eb51b12 0x133426f88e50096 0x19442948059054e 0x161c12f825d006a) (w 0xc2c880330b16 0x23947da88e6805f 0x14a402584350e42 0x1b7412f85870936)) (q (w 0x133c270858b04ba 0x239a02cc03509c6 0x10f4472840f1876 0x3ac12f80591836) (w 0x239202cc49b006a 0x12c02c8c451f96 0x13842c585870a52 0x94202cc25f099e))))) (q (q (q (q (w 0x1a9c50a8647114a 0x97c02c88e680cf 0x2cac4734059806a 0x2346aa411d91ca) (w 0x349c08e841b1d6a 0x161c294804b00b2 0x3ac26784e10b16 0xcc24d8035005e)) (q (w 0x1644001825f0ca2 0x23d43e688f0805f 0xce47088e311d2 0x23a447883371101) (w 0x15c447388e111c6 0x110c2c3825f000a 0xd6001802f0b22 0x217c7c182b71179))) (q (q (w 0x19c45888c4514ea 0x30d401983e30d66 0x239c47088e311e2 0x194447480351a4e) (w 0xc12f802f0b22 0x377c47a40338b0e 0x238c47488f11d0e 0xcc47288e711c2)) (q (w 0xbc2c8800304be 0x3fec2a740338b0e 0x12a01ac15718ba 0x16626d8fff0996) (w 0x39d2025c0190095 0x2ddc025408d82ae 0x4760ab808d18ba 0x3f9a0ddc4011b9d)))) (q (q (q (w 0x1a5a114c5bf1e8a 0x15743ba85bd1a4a 0x126c31987150d92 0x10cc21787a5134a) (w 0x1453e89eb165e 0x238446d80330a5a 0x23a42c88c3511e2 0xc12f88e30b0e)) (q (w 0x36bc3bc823b805e 0x97c01788e3049b 0x20bc41f42a58006 0x238401982a502ae) (w 0x16440178c3511e2 0xc12f858711d2 0x61c061823a854b 0x330463489a50f1a))) (q (q (w 0x238446d80330a5a 0xbc61a88f111c6 0x97c2c388e90b22 0x472159c2a50006) (w 0x28c5c6849b0cc2 0xcc11d80c3030e 0x16440178c3511e2 0x20fc152858711d2)) (q (w 0x61e001825f0566 0x1e341e98f6d06a9 0x104c3ce423b900a 0xf6c1b784a3054b) (w 0x1e342df823b1b6a 0x137408e43378f12 0xcdc4d283418d92 0x20fc0c3870f1f52)))))) (q (q (q (q (q (w 0x14b400285710566 0x238c47088ed0066 0x16440178c3511e2 0xc12f858711d2) (w 0xbc471824d0886 0x152a0c3c00304be 0x349c7a384ed0cc2 0x55c208879d0936)) (q (w 0x3fac42f8cc1107e 0x93612f858711d2 0x3a742a5808d015d 0x126c0ab824d0d7a) (w 0x33043ce885f107e 0x3a1c47a84111fd6 0x23c461a818711ca 0x236c47088e311d2))) (q (q (w 0xbc2c885870066 0x80a017c00304be 0x97c47040338956 0xc12e802e815f) (w 0x1ec48f402f8b16 0x2c7c4734187923a 0x97c6a9802e8407 0x2bc001424d8006)) (q (w 0x1d92057c02f08e2 0x16ec550844b1f22 0x1c3453e881d13f2 0xace20880050e1e) (w 0x10445508d9916d1 0x70219bc32b064a 0x117439782550c6a 0x1d8c19582ff01ae)))) (q (q (q (w 0xcdc3d787e30f66 0x2bc15980ff000a 0xcd40e688a08567 0x27ac0028f9d1e3a) (w 0x29f455080d705fe 0x736208844b0f6e 0x162c001825f11e1 0x73605782b3039a)) (q (w 0x8ac06181711e31 0x1d0c55085631392 0x104453e89eb140e 0x16c42d985ad05fe) (w 0x27041e7861a8567 0x55c35e8c6f0a9a 0x1a7c42984ed1a4e 0x20144198d8d13c6))) (q (q (w 0x126c159870f0f6e 0x16cc2d788751e96 0xbfc7f581cd0b5a 0x104433e8003015e) (w 0x2f82057c00317c2 0xc05789a500f6 0x2bc58f88e8815f 0x2fd412685870406)) (q (w 0x148458540af8006 0xc9470941cd8c06 0x1046e08a071ace 0x1db43b788890c62) (w 0xa4c00082cf14fe 0x36a48324001800a 0x80e002876f0e1e 0xc057846d1841))))) (q (q (q (q (w 0xbfc11440af805e 0x13ec278836e8453 0x28d47d482f513c2 0x1f3c38b8a7d140e) (w 0x1467487db0fa2 0x346c440424d87c6 0x47c00288f50567 0x110c23980030ada)) (q (w 0xd2c057852d005e 0xcde4a288da866b 0xcd601786630669 0xcd21a1c6630ad9) (w 0x2c0c6da4335963e 0xdbc3e982f9068b 0x22fc7d48b570f12 0x3c41f18c97000a))) (q (q (w 0x8141358ab48777 0xb4416789cf0402 0x1c5438b87750fb6 0x27f451a80f10776) (w 0x14da1ddcc97000a 0x1f3c7d489cf192a 0x325c1f183bb0e1a 0x1447688e311e2)) (q (w 0xd0c46d80af0ae2 0xd0e4a2802f0006 0x23c4231824d11c5 0xd0c47288ed11ea) (w 0xcd4057802f0b16 0xce0028032849b 0xadc68588bd1f05 0xcc47a86b3039a)))) (q (q (q (w 0x2394478846311c6 0x2bc01780030ca2 0x236c1268d27066a 0x93658f858b128a) (w 0x23c219ac0151eb9 0x23b446d800518ee 0x1c5c3ed87150eea 0x3134081858b0687)) (q (w 0x2bc00289fd1932 0xeee126885f128a 0x3fc08180c51899 0x143cd83bb0e1a) (w 0xeee126885f11da 0x39e27784a101cd 0x112c1a781c11fd1 0x1cac12a86350c6e))) (q (q (w 0x74062805f0dc2 0x27ac4fc80ff0206 0x1f443e787630e2e 0x39c1dd90250fb6) (w 0x934002885f0ad6 0x395a1a7c8e5015e 0xd2c2c388e9186a 0x238c057824d10be)) (q (w 0x936017834f08c6 0x9321a7c2ff1885 0x382c472424d963e 0x148e126802f0777) (w 0x158e48c846912e1 0x16062c9858b11e1 0x12ac19b88d5028d 0x2bc2c0867d0c26))))))) (q (q (w 0xbc5b088e30886 0x51e001825f049a 0xcde237846312c5 0x51e0a38b1f0a45) (w 0xcdc4b0846912e9 0x158c03d8522866f 0xbc1268147084e 0x2f922d7c00304be)) (w 0x222c01785af0b26 0x16bc19b80af209e 0x2d7c02f049a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,309519165886850778929509597213),(1,1474612),(2,67),(3,1805979735667294212),(5,1237125),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,76472860120873842840051777),(14,2293765),(16,812186592452325406393152118854),(18,2150158272584468679683760567369749),(20,1020088284738206932730942390277),(23,136904701575220),(24,76472860093842898354847876),(25,4612194978517299568705),(26,5192853998655859000089844242325576),(27,340319257460493890709275695937201821098118),(28,7637744768020833730696),(31,1135012670489198653),(32,27716673606),(37,131956026753228),(41,126457260597391),(44,1080987620459790493),(51,348491517859468719840308113590499017138324),(54,1130522268155822230),(56,65289853509024612403519621),(57,136352931848208),(60,626465669999504545310672756929),(61,16979255381),(67,108313439240333),(68,4686036006804967432240),(70,77379554481080115515334801),(71,4026966036),(77,113262516625542),(81,138555177050236),(86,1589839394113216572),(87,136904700592180),(89,572010484829003824),(90,609134811717862121814629720211),(92,1139537164662710374),(94,1148557009912316094),(95,9076798002144061571207),(101,1139537711398051893),(102,4685909879624235917343),(111,508946894765039624),(112,815243902068105350),(115,53332421566493),(120,1720444884227989583),(123,1753239),(124,572019281996005414),(132,761166616981053492),(133,2150128559605231334346751075393563),(134,5192923330552093559463176459157672),(136,9224371956933029240979),(139,32705024239316114157085090618009986590564390862914),(141,1121518367436087431),(142,633897843965317322347839201425),(144,1130534363857469609),(145,25703227452),(149,51177427936563469212387987540404125700),(150,16644579380),(152,9445872500154973249752),(153,1387177410411634741),(154,77380587521266241387331744),(155,972894631594926228),(158,1966243),(159,547226323740569426758552666252),(160,5192918373956085552022920585994445),(162,4612140935321771155529),(163,136904700829748),(168,1148557008704381135),(176,1139534415213011092),(177,1139543210634780829),(178,8301940153461960220805),(179,138554573168781),(180,9445746396066402181280),(181,126455515512999),(182,1441214007528095761),(183,77078208559968937636864160),(187,1315079681447600132),(188,1315106070263595045),(189,1315106069726666756),(190,1315106070263537668),(194,262463238002875734110222065670),(195,1139528367697559616),(196,75263749797780331957649573),(198,348488692824007459322452077578986749919367),(201,4237311749177297976599190155387625303292887084),(202,42374193250204170676192972030906482820),(203,105014636109975),(204,8276094662233603991440655213150239),(205,126455112851590),(206,188022998655063),(209,77380587521266241588404369),(212,762601289780547599211818008582),(215,693278461854829523738739417154),(217,5132066196407398642239044331307188),(219,12544240880419607224340),(220,8389140533),(221,68010268698602297154052241),(222,421967749342159459622588177011004198264836),(223,10940022939),(224,107605171299158485925003268),(225,102266259734690),(227,13134568224772871036973),(230,77380661434359820211380431),(233,126034501461787381667758092),(234,77380587588822435559547028),(236,851279296895164548),(237,508960090045882399),(239,10134536325),(240,1135037413527748749),(243,14021128846212858257453),(247,77380144857966262831538351),(248,4868293345967529398097962876371080),(250,9408979020804116619421),(251,563009333559541845),(255,152464114477142015958780081212701322723377),(257,15348168491023385083933),(262,869296994543542434),(265,1116998822943662096),(267,1085469776657268881),(270,210015244525659),(271,47834259308552),(276,38388006967745193089605705),(280,2150158272584468679683760567369732),(285,15348200035463169908804),(294,136904700403764),(297,170431214927919),(301,12953395252),(307,136349911261205),(309,20804247611),(313,108203546837467422681391177),(316,51679126953991),(317,41709335863394957651673430663833485452),(322,14905446626656480772125),(330,7221384604042931439805398319177732),(333,14020088508101261893661),(334,51177793118972747195604624446798921748),(336,869298643609600157),(338,37783101282031966075134025),(339,9335079439123485098071),(341,139101174472756),(343,812186592452325402544458235908),(345,50779496546729849765920796),(348,51680402202650),(349,7084410015749225414812),(350,5192928282312656551859249808310428),(352,38388006967749042118574128),(353,1148524020670759074),(354,1148541613930717359),(362,436900846270685244),(368,8302034753247350751425),(370,66498890031621679220834417),(373,32039670540121858879045636),(374,7379269648765816537155),(375,887298196832829572),(376,75263823593770421912248452),(377,950348591616016516),(378,114860497212371975625351241),(385,74357239914028594649227399),(388,25390246441303524251942918),(389,508946894765064209),(390,11953940565911115702276),(392,1878060425154437188),(396,567659615707269205023576119856194640101420),(397,8449599695888791535749),(398,6936846556150277352340245801615364),(399,1026932878649892996),(400,1026937276964839556),(409,12027664488512367419398),(410,981900731069595794),(411,1121515609998917704),(416,626472924366124013823510945937),(417,695794844711866974618010632221),(418,1042444044296111928333203742788),(419,1035941177416278150),(420,633902378359595182179548192902),(423,454914145604149268),(424,487302628465916385529830490323858858819628),(427,6653175107998081659942345816719368),(428,2695489),(437,12839492374438441811996),(439,15053020595190753755202),(441,172884213875438210139559112320511715639361),(443,9076811514592278274183),(445,188024743452742),(446,119860593524899),(451,59152937974807478921969944492704645156),(453,188025011920983),(458,69825498677279),(461,9335174021313602404500),(474,15237582624165011775561),(475,4685981958111276752969),(476,76171514123198172359172303),(477,1121515615501860936),(478,9445881502405955821775),(479,114860570999345522154332230),(495,1540282755446284295),(500,508960090515578897),(501,9408852906269715513478),(502,2271892346101135253292025345753104),(517,4868332964281059952614886513688712),(518,9445872513898734166177),(522,841831266642862133021270769670),(529,14831755284),(530,9076816019291618295955),(532,279808000370424893023302664236),(546,495452590235639881),(554,999917878962077846),(555,9224480046622016987283),(557,1013428127551529110),(558,1824004582758588422),(578,2555893128923655251886275522215944),(579,15385147559110341468186),(581,131951194325124),(582,9335047913376740253780),(583,136902150684724),(584,53332488618004),(586,66498890031623881197068435),(587,11363685274753373151252),(607,9335160511064878801074),(610,1892581),(627,572024229395660831),(629,623989487689483388551901184148),(645,4685968438514355142687),(647,2150173131189928875084353894891550),(648,1544778657552711687),(649,2555846082063747991168796903096350),(657,1121523312083255348),(658,139653010940118),(659,139653010940109),(660,8412688192242479177875),(672,138552693194805),(683,1080994217999245484),(685,1032507282617245916113484423228),(689,9298280528768068976712),(691,572013783833526319),(693,53332153065545),(694,1153060607123431581),(698,69825901371479),(699,3137556),(700,963856087936049173),(701,56630687875110),(702,4058747614811375681574),(704,16711999600),(706,175929444278319),(708,68725181423645),(710,8043708269824278659174),(727,136904700559412),(730,15385039467770274086965),(731,1932106369059225673),(732,15436906723),(733,12544348975607361216585),(740,3800466178930859647044),(742,13429734148748914294828),(743,13429788193594314162225),(744,61147003104704680988952183158996320300),(745,188022797295635),(747,9445872508950931841197),(749,77380587539282836839481501),(752,1080994217999302828),(753,1121518367436087446),(754,1585336894333091871),(764,13503521126143398363182),(765,4612194980717128228937),(766,17614238568165740544017971682778382365),(773,1144046262788341966),(774,1144046262788341934),(775,1013428127954018461),(780,106389641581193717739126833),(785,72846082639509208333557920),(787,9445872497405053116589),(788,5192923328738667936553635034046664),(796,572017632325910608),(813,76473745681688469708644552),(814,563000536660934709),(815,15385039471619370197028),(829,563003285440045109),(845,30528992813381748808515604),(846,14093884491596093415511),(854,1153061708313116862),(855,77380587593325485431103688),(881,391859901523525685),(882,4685909887870908629023),(883,1787965337157812228),(884,633902378470275646071579877538),(885,1751958533056086060),(886,1823994134176776196),(887,1842008532686258180),(888,959366236768223379),(889,1769972931565568044),(890,15385147558008749203476),(891,4686035998008270037021),(892,9298276022417515315250),(893,3547445),(894,262468980437398880948345544710),(895,21763099804354644795244548),(896,4686035991409254170653),(897,3318031),(898,3350799),(899,14352044320389790793794),(900,631424987086856410796876423302),(901,436899747497435206),(904,3449113),(906,3514649),(907,3547417),(910,3350811),(911,8389042205),(913,3383583),(915,3514655),(916,3547423),(918,3252517),(920,32040297616812779986280454),(921,5050884559070533019411012589469828),(922,3579096243396443422728),(923,2535563670948496279326199803977774),(924,168798831488399070399820055888035888775196),(925,1783483730447679532),(926,14942340130748496445506),(927,1819512527466643500),(928,1842030525603495980),(929,1878068121400131634),(931,2271810634803806764752605657825289),(933,11252991316006586122306),(935,32988906012692),(936,4612100396326377136148),(939,37782510950190059893456927),(940,84628570837614138747052050),(942,15532635931760547708972),(945,3547447),(948,3350845),(949,1148557008301678808),(955,3547457),(956,3407892),(958,3252549),(960,3252551),(962,3318087),(963,3318109),(967,3023177),(968,3481929),(969,2941257),(971,62871706577752443885592712),(972,92368775725188),(973,14610298737421724516418),(974,37783101282031965672456265),(975,115154243088435036375621705),(976,4612194980716322824221),(977,11437359643463193247748),(978,59157542524970948425197072269330251796),(979,30528439411059537521967124),(981,15385147560759206117436),(982,1117016417478754461),(984,1585335794821365789),(986,3800421139085892550676),(988,3449175),(990,693278461854797997441634811922),(992,64685353638157011561455669),(993,2150173130585465956269840052797468),(994,14020088513049668362285),(995,139104865665236),(997,1540287703248683081),(1003,3514721),(1004,9335174029560744943764),(1007,15385071001765033975876),(1008,3449189),(1009,3481957),(1012,3383655),(1014,3449191),(1015,3481959),(1018,307042983687519092713074475052),(1020,13577312605488041173069),(1021,14906410421716554989597),(1022,4612172457769041264669),(1024,15053110679280143679534),(1028,3481969),(1029,1148554259522642124),(1032,1860053722890649650),(1033,1010265462141191375150966825026),(1034,6912925703),(1035,4422080338314117699579800034803847),(1036,7707882691215480942744929978785852),(1037,9335065929974743187604),(1038,1878069770868924493),(1039,8458532358680669906217093856141318),(1041,4026966045),(1042,58488567378209363114513462012817031212),(1047,62127306473489),(1048,136354073264332),(1052,1724931989905834064),(1054,1585320401457242185),(1056,871594416375427377095636434975),(1058,1585335794821341257),(1059,8523726931),(1064,633902377437149884406499500192),(1067,1031448024424554697),(1069,633902378470199077181333184674),(1070,1148541614467752086),(1072,6937277362911205770398609581899794),(1087,5172635970095348047114424175747272),(1089,1477224663142137861),(1091,77077323035185856701276317),(1092,224871670366214),(1095,139102582906910),(1096,572025879401078837),(1099,76166901937215307227258953),(1101,1031445275377049801),(1103,9408924968811891458255),(1105,9445872495206566863053),(1107,235303072178223),(1108,5192928275965131853058043905843391),(1109,98966516703367),(1110,9408965514402811355326),(1111,56629748187143),(1112,8302025743298712903840),(1113,77380661402831324217852123),(1114,15053034108739421585474),(1116,75264118746180302954217619),(1117,1121514519011033236),(1118,1148557009912176828),(1120,8302025743298712903873),(1122,4169459609948582846512),(1123,77380587633869427754893516),(1124,307042076661112988414421516332),(1125,1013431426489106600),(1126,77078171670978891817230471),(1128,633902378470248625024578281678),(1129,1134975281657454645),(1130,563012082002829357),(1131,436899746288926737),(1132,4237311749177297981555786200275051154778791982),(1135,633901773527669425848832401556),(1143,68010268698602296885616785),(1148,8043748803320638677191),(1149,8486484176836352336015),(1150,9445746397715736666272),(1151,77380661380305079072579744),(1152,633901772789732092961577214100),(1153,1711436586065436741),(1154,74357239914028594649202823),(1155,9445881510652762874046),(1156,76473450434700799750308045),(1157,572010484829003836),(1158,148380726276937133354443399985792811409452),(1159,4169401060404647960636),(1160,1148554259388358860),(1161,623991300413729154540505931863),(1162,136902150586440),(1164,138552828133500),(1172,11806479219254303629329),(1178,77380661434359819607212218),(1180,77380587588825184137191572),(1182,495452589698728009),(1183,1585320401323089951),(1184,43985364631569),(1185,4990042282019735149658621567631494),(1186,16711688244),(1188,77380144799411771899838671),(1189,229260254863442),(1190,6308945940),(1191,3992279858616742088600209392421291999455887364),(1193,42540427933789595742189732397735125202),(1195,136349240836228),(1196,9076798003793396162710),(1197,62127306448913),(1198,139654687866944),(1199,188022595969055),(1212,762639980793634386975482355762),(1215,1711436585125765173),(1224,37783101291044111051563044),(1231,64079267248214381263732789),(1234,138555176222816),(1238,508960090515644436),(1243,18777495616067495222851165422361100332),(1249,14093884498193834369118),(1251,77380661402831324217827543),(1252,208924121587772),(1253,1441220607819128877),(1255,1585320400853246025),(1262,8302025743299115630788),(1263,508960090381426708),(1264,210015244755038),(1266,38387564200849226951163935),(1267,4685909894469320433684),(1268,77077323026176458423279776),(1269,3416421),(1270,34156213174253781957345348),(1271,51682885550100),(1272,51682885550088),(1273,1540284404713701407),(1274,169330495422517),(1275,9408812373322977894598),(1276,3383639),(1277,2810185),(1278,3383607),(1279,311304),(1280,434196),(1281,696373),(1282,9445872513899338244253),(1283,3416445),(1284,3121505),(1285,1589839396126687324),(1286,4612235516962065334364),(1287,6247229771624791176886891294375942),(1288,1720444884832100455),(1289,12544240884268099248157),(1290,1153061708313116883),(1291,12101573072442572177416),(1292,626466576952128180762137075892),(1293,126035018141776923609833493),(1294,8486529218330519773352),(1295,77380661308242536359862432),(1296,154487692648530),(1297,423386199232159761),(1298,2539643),(1299,210027525693534),(1300,23019380830),(1301,1080981019094589574),(1302,4624924244112600568747583270477956),(1303,2539573),(1304,1153061709319864540),(1305,14020088513050473668653),(1306,3383679),(1307,3137917),(1308,47834460635186),(1310,1000293939306801620495058313269),(1311,968391031363379333),(1312,38388006967749042118557776),(1313,1387177408264028189),(1314,3800421132488285790237),(1315,1148557009912430812),(1316,626472923923357118407934222493),(1317,1157564209166024768),(1318,1157562001754161216),(1319,1153060609405583580),(1320,6174711861),(1321,977386677893398592),(1322,1148557007965921468),(1323,43985364615176),(1324,1076479072627450006),(1325,72846562295392469364818062),(1326,141295700901952),(1327,1148557009174143191),(1328,1148557009912299708),(1329,1148557007965921461),(1330,279805582297442758076450619465),(1331,4686022494356415168604),(1332,1585320400450560031),(1333,756683909819277361),(1334,3121461),(1335,886463599641378489965073776712),(1336,9076811516241478590662),(1337,995412629462950021),(1339,77380587498748243787415740),(1340,1117003218305491076),(1341,8523409190731657134287),(1342,3416405),(1343,4362567730),(1344,12885721152),(1345,1878030185027371028),(1346,9076811512392852299977),(1347,2892097),(1348,508942495577907220),(1349,1720444885033402462),(1350,309519165702428384634585227317),(1351,25692699239112873404039188),(1352,14094852773213029253207),(1353,7933005284632488460420),(1354,572024229395677264),(1355,1013427028241260745),(1356,210015244755054),(1357,5172640921850856059621066291093574),(1358,1153061709319864508),(1359,3137857),(1360,12544240881519320178708),(1361,1603340297994674249),(1362,4686035992508765700127),(1363,2629943),(1364,9076770979995400183955),(1365,1013427027905683604),(1366,169328347742228),(1367,1724940787072729168),(1368,9408960997608574828742),(1369,35737483739174),(1370,262470492037476332793191841836),(1371,76472860093849494552281234),(1372,563003285574426655),(1373,9445872513898734067869),(1374,1720444884228038750),(1375,9335025395928627650708),(1376,3416373),(1377,9445872508949925167261),(1378,4362510365),(1379,2793781),(1380,2924885),(1381,1720444884831559719),(1382,7969952819276588228755),(1383,572017632124346416),(1384,3579082728199984545812),(1385,3514709),(1386,123314603042287727034376258),(1387,9445872502353862172860),(1388,68725986992181),(1389,1531270607113969684),(1390,1148557008301629628),(1391,1387155418836803613),(1392,9445872513899069612189),(1393,4686036006804967137328),(1394,8523538463),(1395,20871389244),(1397,270245118056120340),(1398,3121509),(1399,1391681012522254396),(1400,14020097521897922011165),(1401,7969952819276588228756),(1402,27649384508),(1404,1445724206037172275),(1405,102770058275970783923052564),(1407,572025877991931935),(1408,314473646385412919117069566022),(1409,3449161),(1410,3579091732649990455304),(1411,77380144799408472895103136),(1412,3579091728801498013704),(1413,9445881522749001547998),(1414,3137847),(1415,4686036006804967432252),(1417,136902621012040),(1418,1139514621721690274),(1419,572025878662783007),(1420,4612235510914550038588),(1421,4612235510914415722556),(1422,11990861078954968186946),(1423,16711491636),(1424,4685896368825353805844),(1425,119687825583426245176467500),(1426,572024230268166182),(1427,20804182054),(1428,1139514621251829917),(1430,123314344747336099095494722),(1431,126035128889805807785943060),(1432,3514711),(1433,2810167),(1434,8449622214436684669076),(1435,436900847076171846),(1436,3579091739247999860806),(1437,139652204519508),(1438,14020088513050473963612),(1440,1585329197751713865),(1441,4612172460519632535612),(1442,563000536660975669),(1443,9076798003793396162695),(1444,23689961532),(1445,436900847075991612),(1446,8412616123095850721344),(1447,136903560536150),(1448,292766964685094932),(1449,68723839246356),(1450,68725181521973),(1451,1585329197751697481),(1452,138546787311701),(1453,1148555905367113890),(1454,5172559208745083154613084496306308),(1455,391858252256002086),(1457,15385147566807593812028),(1458,3514697),(1459,114852565098909483380736049),(1460,12544240884268099321929),(1461,98966516178965),(1462,114860497212360430753120276),(1463,3375124),(1464,311316),(1465,77379554490087315307241629),(1466,8302016732800721682577),(1467,77379554463065167384281233),(1468,169330495365156),(1469,69826371108917),(1470,209464347910182),(1471,1148557009375371469),(1472,69827377741877),(1473,12101573072442572193860),(1474,37783433354950489835978772),(1475,1711436585126035539),(1476,13577375657532561301551),(1477,153936526999559),(1478,15385147569556373078084),(1480,1711436584052219964),(1481,3023201),(1482,4169450602750603173905),(1483,1589814653826416708),(1484,131954348261448),(1485,34155881083315910609543238),(1486,959370086870974611),(1487,9408979015304142626978),(1488,12886466733),(1489,34155733486841473700233236),(1490,2531609),(1491,32644723813294625893433412),(1492,92367500353631),(1493,1387155418031472676),(1494,77379554463065167384551569),(1495,43985364631560),(1496,22078980104),(1497,2150190460839210879395576554864644),(1498,92368641007625),(1499,136902151045205),(1500,77380661434359819607441570),(1501,436899746758688776),(1502,1148557009039925468),(1503,12544222866021097775177),(1504,1148538315999994006),(1505,47834259308564),(1506,47834460635156),(1507,9150598490336890831049),(1508,50583239802900),(1509,1823994134915096582),(1510,193529012559964),(1511,3800443658184346378260),(1513,47834460635189),(1514,35738154598408),(1515,2629652),(1516,4362469396),(1517,2293909),(1519,50583374045237),(1521,5172623584951930333818784113606856),(1523,153936527269893),(1524,1540323438047715398),(1525,423386197755600916),(1526,12987016795678822875185),(1527,71939388270291888180371598),(1528,626466576952128180762808254664),(1529,572025878327337020),(1531,153935184723973),(1532,62870636653085369849487502),(1533,1878069769794920477),(1534,9335020892328060952733),(1535,436900846740570182),(1536,5192923325414011220623765154676916),(1538,4169428084752600719433),(1539,102769504914180970155360265),(1540,609131789255712101702833127477),(1541,11806425173860825964604),(1542,7084252354570109820981),(1543,47834460635174),(1544,7379269655361812578376),(1545,2629670),(1546,4362469414),(1547,990910679572709445),(1548,13577312605486161862673),(1550,9445746396066469249184),(1551,6936696433976968110220),(1553,4685981961959567392816),(1554,2924825),(1555,15385071001762416197637),(1556,12618144960200697258015),(1557,1860047126156468294),(1558,12101573059248230899720),(1559,14093884496544566927454),(1560,24093122670),(1561,3137895),(1562,954873083440439365),(1563,972894630655205523),(1564,9076811514592278274246),(1566,423388948346871828),(1567,360328107061837832),(1568,1031448570488528965),(1569,50583239688212),(1570,9445881510652360188111),(1571,8855473099851636269140),(1572,1720444885033213983),(1573,34156213174254881670037540),(1574,1787969188669833225),(1575,77379554463064067738771616),(1576,77380587521266241387438240),(1578,1139516821281816738),(1579,4686022494356817879087),(1580,1585359434321420368),(1581,77380144799408473029337248),(1582,77379554476576516559077533),(1584,9335047910078071242909),(1585,107598382897330015296585737),(1586,123160269340877),(1587,8855401035659521876039),(1588,1477242805083996177),(1589,21542658055),(1590,8302021240249378193558),(1591,77077913344508114605678737),(1592,1612349146651205670),(1593,633901771608636008054615343112),(1594,72846082459336082153635976),(1596,1153060608666992763),(1597,252565763055637102945328340998),(1598,1121489221786968136),(1599,9445872502353795154133),(1600,77077913330993465621053602),(1601,1130533264211607716),(1602,77380587570812985120686244),(1603,15384967400829514850324),(1604,631425893818038048723517841570),(1605,136904701542484),(1606,633901773380059439514267467926),(1607,1585320401323122719),(1608,1022615853111144956079414894662),(1609,136904701378740),(1611,69825498669141),(1612,2539539),(1613,1531277205727518788),(1614,1585336894333083733),(1615,9445881522747390746814),(1616,175930249584693),(1617,1585320401255964703),(1618,18791178259),(1619,1080994217999442092),(1620,77380144799410672321093833),(1621,2539603),(1622,6174711828),(1623,307041168527758110209454997532),(1624,207993875794555023565875363844),(1625,1040455223679312073),(1626,1720444884026662943),(1627,65289669037080275546341511),(1628,9445881522749269713084),(1629,9408812373322977894601),(1630,9335025395928628043977),(1631,77078356169944826304340149),(1632,37783101282028116576313361),(1634,11363649242107861958661),(1635,18791178293),(1636,13208440776058035019846),(1637,886440029462153668466744107109),(1638,114859316620751259287593005),(1639,1720545490481061935),(1640,12101528027100852330564),(1641,911201249575474210252209897552),(1642,53199119357155448965939336),(1643,1585329197751640141),(1644,1783521666820161580),(1645,136347965464671),(1646,238050575900698),(1647,77380661366789332052598982),(1648,27717001310),(1649,23690469470),(1650,13134644792563942072388),(1651,9335174023513430990996),(1652,1585335794821406800),(1653,14020097521898996146236),(1654,8389140539),(1655,4624934147632914851794182187778205),(1656,1711436584253612092),(1657,990910129817329812),(1658,8117535783463566090397),(1659,1711436584052031547),(1661,1720444884831576111),(1662,9335137999112780685444),(1663,307042983687519092713074475057),(1664,1148557009375387855),(1665,136903426318420),(1666,9408979020803647135934),(1667,20804149295),(1668,1265580220942393389),(1669,1153060607526084765),(1670,1711436584052072507),(1671,1612345298225864751),(1672,13209454080476299665487),(1673,1603340847884836932),(1674,708183308432400696630770270214),(1675,20605184100368234123130393486312914948),(1676,77380587498732848476881044),(1678,2535563671855448907461402672087084),(1679,3431418694817707868166),(1680,136904566964296),(1681,990910129817288852),(1682,21476384833),(1683,139654688727166),(1684,9335174023513430991036),(1685,4685981958111746572358),(1686,107599010086635118155767844),(1687,175930249584699),(1688,1585403414786572375),(1689,8117535783463230546077),(1690,11400650854583382016060),(1691,210015244632123),(1692,69823657410009289765077124),(1693,1148557009375428796),(1694,8043748802220925706402),(1695,2271899778577775274351287710793772),(1696,13171547294508356771932),(1697,1153060606586691772),(1698,9076798001594171441302),(1699,77380144799410672119685280),(1700,4362567700),(1701,15089945617330784911409),(1702,436889300592893960),(1703,176480140083294),(1704,77380661420850670462550222),(1706,68916741670855888258367620),(1707,841831266642862133021472489478),(1708,77078097798434753949089938),(1709,9076798002144061571218),(1711,564566552341255224669725327508),(1712,2941239),(1713,24092491814),(1714,563003284097826845),(1715,563017030878896188),(1716,122408425186410819356295234),(1717,572010485298929693),(1718,1121517267924459668),(1719,633902378470275652120437309614),(1720,9335174030109158318237),(1721,1148557009912430780),(1722,1540287703248609299),(1723,13577366650332836921392),(1724,6174711837),(1725,1585335794821480533),(1726,1585335794821480477),(1727,6510256157),(1728,436900846270316552),(1729,37783433354946639397535773),(1730,68010121084113462272213138),(1731,9076811514592278274198),(1732,1121518367436087494),(1733,3383346),(1734,18791079953),(1735,7859209291242790887558),(1736,1711436585126076507),(1737,51682885672980),(1738,75264524615086170844102863),(1739,633902378359595187678180262094),(1741,986407079945412756),(1742,227055661408287),(1743,4624924243810295344893577338617988),(1744,66498484090639526938181777),(1745,9187478468785342161058),(1746,4685968444011913281567),(1747,1139547610023682263),(1748,18791079943),(1749,175926222905361),(1750,1531292598487629853),(1751,92369446412309),(1752,13209309965288424874031),(1753,1067478469435760772),(1754,812187196989031197201966637124),(1755,9445881510652964200638),(1756,77078356084376432981581986),(1757,170431214927879),(1758,51509735027119074660946957828498800644),(1759,108210962383546307593183300),(1760,27716730967),(1761,1585320400517718047),(1762,1148538315999994054),(1763,122601385664532),(1764,1531279404817883141),(1765,14020088513050138124341),(1766,131405062922374),(1768,633902378359608698477062373582),(1769,12987016787982040137801),(1770,92365487071319),(1771,9445746393866841956512),(1772,572017632392921147),(1773,77078356160951921304895650),(1774,940942028867029691635065167925),(1776,1540287703718486089),(1777,633901773896698886214538461388),(1778,188024743510103),(1779,309519165702432888233877053493),(1780,436900847076171858),(1781,1603411766250586180),(1782,4612122919274464043068),(1783,990910679572979859),(1784,37783101282034714921214012),(1785,13577312604388260847633),(1786,436899747228958751),(1787,4169428084752130842655),(1788,4990042280206309504225034221305990),(1789,13208364209366475923529),(1790,13208377720165357969481),(1791,14093884491596093464607),(1793,4685968444013859799127),(1794,4612122919274464075836),(1796,9076770979996407218326),(1798,959366237707739270),(1799,1148557007496159389),(1800,307042983687519092713074475045),(1802,1585336894332993567),(1803,10810269458237556883522),(1804,92915846799445),(1805,8265136760400524206236),(1806,38387896287284599861264464),(1807,539070414997285363182006972951819669078081),(1808,569512266319569475458969960583),(1809,129661205255272507137081364),(1810,53171695977222787670108087562583679029),(1811,9445872506202488479932),(1812,10551960999658220937245),(1813,9187564039927510933664),(1814,5704745013),(1815,1477242805084012561),(1816,13134568225872584286281),(1817,12544240884268099248148),(1818,1603340847884836900),(1819,68725987041367),(1820,4612194978516762697788),(1821,14020966716625669070893),(1822,77380144799411771899814089),(1823,2302005),(1824,77380144799411771564171424),(1825,1531276106215890964),(1826,1139528917520589001),(1827,169328817643540),(1828,2531348),(1829,75263934305763913476087968),(1830,990910679573217413),(1831,846776247694729364),(1832,9335133486711153532949),(1833,15385147558008279416877),(1834,77078356133924276428005582),(1835,53332018757661),(1836,1130525566757953671),(1837,77078356160943125077614754),(1838,3547156),(1839,175930249584669),(1840,8892344070555641061533),(1841,2535541389237231520469540831395846),(1842,13134536697925339783204),(1843,12684107796),(1844,68010268680581851062206621),(1845,18790916125),(1846,3547189),(1847,2809909),(1848,1387137825576951828),(1849,348491185126489652519546851395752086183989),(1851,4612172460519632625751),(1852,9335178524913699397813),(1853,1031442526463664276),(1854,37783101282034714921213988),(1855,1540401503775940681),(1856,572024229797994543),(1857,14093884491596093382687),(1858,14093884498193632993367),(1859,139102583947432),(1860,9445881516150320775343),(1861,77380144799411771899830473),(1862,8117540287063193264261),(1863,13134590742771008118852),(1864,9335137992517186986129),(1865,13134590742770001485897),(1866,990912329042010308),(1867,1117016417478811854),(1868,1148538315932745878),(1869,9445881510652964102334),(1870,9445746396616225054880),(1871,131957302001805),(1872,5192923328738667936553635033972896),(1873,9445872506201683009693),(1874,9445872513898264404125),(1875,8449581680390569533588),(1876,123617277219031559224901678),(1877,9335178530960543547549),(1878,1139528367697264668),(1879,17614238560737193540185532362572079113),(1880,33551454927356013437829124),(1881,139652338819167),(1882,9076770979996205965462),(1883,136903425425472),(1884,1139534415615606868),(1885,58488567395543243858346433611403673604),(1886,77380144799410671918325920),(1887,9335174015816043831444),(1888,68723839246365),(1889,972894631593811989),(1890,9335178530961348853917),(1891,77380144799411770892746909),(1892,1657386790648406055),(1893,1139534415213011140),(1894,14020088513049064382509),(1895,999917878961578119),(1896,1139534415213011077),(1897,4624924243810295344893577338691719),(1898,75264118773201901591314632),(1899,1148557009912037485),(1900,2576128491667288936085707345477676),(1901,633901772974213054940499288148),(1902,1022438075987951764),(1903,193520556818509),(1904,7859069666459330330756),(1905,4685981958111746572326),(1906,30830043577577798159613956),(1907,2515281262251981731506388558430236),(1908,1319590975911280644),(1909,1148557009912447198),(1910,3547174),(1911,175929444278289),(1912,77380144655278989489971345),(1913,12987079838376689000521),(1914,66801121450496542247518344),(1915,65289853518034010883276933),(1916,116558701961237),(1917,4503229787095005882048728666259588),(1918,1121517267924459716),(1919,864795044384989340),(1920,119687567288493311217205314),(1921,262470492295739760873408970758),(1922,66498890031625530464845957),(1923,8117526774614708363397),(1924,9445746397715535339721),(1925,1720444885033427047),(1926,9408911458013143376062),(1927,63473212974271282552515532387533553695),(1928,309519165997544756919495245870),(1929,279807395833728110513388732462),(1930,1387177409069359124),(1931,12101528030949210136644),(1933,77379554490085665703985309),(1934,126035128889805807785943100),(1935,262474421489161483201370275844),(1936,1315079681447600149),(1937,3383349),(1938,563009331411779635),(1939,14906410425567597305909),(1940,15089914069593136472110),(1941,20771337592410081520240230993746149422),(1942,1711436585126027349),(1943,9335137989766461898914),(1944,18791178269),(1945,4362567733),(1946,69826371133527),(1947,3137589),(1948,572025879736934453),(1949,68726725025852),(1950,1616862093603905639),(1953,153936526999569),(1955,69827377741911),(1956,309521885785499995704404811836),(1958,13577312604386918735920),(1959,1585329197751574557),(1960,9408979025202633089181),(1961,1612356293946564646),(1962,7969898772232433369169),(1963,13577312588992682000429),(1964,193528878342224),(1965,1148557008301646014),(1967,1010193228122389529720215117890),(1968,4686035992508765798431),(1969,13577312604387119996945),(1970,67132261031769992436841700808414363654),(1971,1711436585125814331),(1972,1481746407194722384),(1973,227056332455986),(1974,1657386792527716423),(1975,1720444884227964975),(1976,119688268305299409180672066),(1977,1711436585126035507),(1978,17614238573113873849913672600012554271),(1979,9408979015306290380975),(1980,1441203012411564053),(1981,77078356174465468966076578),(1983,3800484193329906098249),(1984,1080925489730412631),(1985,119860593524904),(1986,77380661434346623454322867),(1987,14020088505352482988085),(1988,4685981962509524647985),(1989,14905446628856040898589),(1991,1008905279020638229),(1994,1603338098971279396),(1995,1080962874132307989),(1996,1153061707239112815),(1997,2539579),(1999,1026913079722024965),(2000,9408979012004332454045),(2001,434205),(2002,1788082988593463314),(2003,92367500337239),(2004,1842126184927273026),(2005,67704531880377345194516553),(2006,1842018981268070406),(2007,71939609662750368669941926),(2008,1720444884832100399),(2009,15237582624166085582921),(2011,462804624196584106184806590227570263031828),(2012,14316060564865128243204),(2013,1477231810236194886),(2014,136349911523349),(2015,136345952182359),(2016,136354475008087),(2017,51682885140499),(2018,136347965448279),(2019,1139547060267884750),(2020,463918595878305799),(2022,1117016417277452433),(2023,1720444884228038707),(2024,81919925215317),(2026,77380587588826833874542796),(2027,1139532216055480488),(2028,4169459615997507649616),(2029,981897982156275784),(2030,900773258164101192),(2031,3468379734762661847060),(2032,5192925800084979504328948749828302),(2033,3023169),(2034,77078356174462170833584300),(2035,14020097521898996146268),(2036,136904701182052),(2038,5192923324204937818043848685060256),(2039,13577312605488510509093),(2040,270245117116448776),(2041,1400679964164792358),(2042,13208377720165559361615),(2043,1585388572453380169),(2044,508963389251969103),(2045,8302016732800453058632),(2046,1612350795918622767),(2048,13577312605485356417069),(2050,423386198091145245),(2051,136905372270692),(2052,2891796),(2054,9408979015305954599074),(2055,136352864796681),(2056,66498779238544706290983045),(2057,9408852906269715611783),(2058,1139547059999383758),(2059,4549872033103966266778950729439387015143039042),(2060,1139534415614607388),(2061,1026935627428962436),(2062,1387141674538803220),(2063,9150544413602230616196),(2064,170982581944414),(2065,1031444175731146949),(2067,51682885574663),(2068,8486484173537817460935),(2069,572004986129915935),(2071,9335137998564702724284),(2072,51679127052307),(2073,1139516821281767477),(2074,572024230267854908),(2075,1121506269720019008),(2076,5071211535724672348083226269925556),(2078,9445872500154771898583),(2080,572025878327336989),(2081,77379554490089514330611913),(2082,810733704968315012),(2084,626473528386311963368935227592),(2085,626472622134718654160500687036),(2087,53332488675359),(2090,544758907139085351666620579974),(2091,1842008535035191302),(2092,999917878962077875),(2093,13134568224772870938629),(2095,2150098845719558013830938960642052),(2096,12101392913610580230149),(2097,1540287703718486023),(2098,792366253861023416916715479046),(2099,1860157077319245897),(2100,141304224686144),(2101,594280739471172763566899650624),(2102,609133602681357510002217107588),(2103,9408979005408537804853),(2104,33853833920188962826453008),(2105,172884213875458018691234231915361341915180),(2106,4685981958111478079561),(2107,4685909879623765975069),(2108,37783470270965980770877486),(2109,61146779985817524438604509915531132972),(2111,1472735356159115308),(2113,4686036006804967432262),(2116,1531274456545263635),(2117,1035942826683719814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fb22d8c46f12e1 0x294c67080b30f9e 0x148c03d84f71e6a 0x2bc2c0824d005e) (w 0x181e001825f128a 0x31922b1c5b10ac5 0x161c29188c70886 0x1acc338825f1772)) (q (w 0x126c2b186071a4e 0x184c09e81470b5e 0x2bc296824d0b02 0xbe3288003005e) (w 0x22f434984890095 0xcda057c6710d66 0xbc11e80cb1406 0x8f40658b4e828f))) (q (q (w 0x7b4462424d805e 0x28bc017433783ca 0x11b42c98e868913 0x8f406589890a47) (w 0xe146da4563805e 0x2d5c07887851dce 0x162c4c983e31e4e 0x15c448f8ac5043a)) (q (w 0x32c4c7867d000a 0x11cc213802f047a 0x2d3c0a3834b0a5a 0x1f5c3b6883b0ac6) (w 0x1d844fe87630f22 0x8f406584890ebe 0x2b1443640f1805e 0x8f4065824d123e)))) (q (q (q (w 0x31946f1424d805e 0x11b412684e31772 0x8f406588b70ca2 0x349c33886b3005e) (w 0x148c23940f181e2 0x161c0a3834b01e2 0x51e501891c81e3 0x93626884e50095)) (q (w 0x3312131c23d04c5 0x11ce0318bf7174a 0x12260ba87a7151d 0x322c291ca03005d) (w 0x11ca078c0f108c6 0x8f4649447381aa 0x9fc5a84563805e 0x133426f804a8b0f))) (q (q (w 0x31142d8d00d0b5f 0x338c70a4607827a 0xf8c440861189fe 0x23c43038d2711c2) (w 0x1b2c2c882610b16 0x32c13088e501e2 0x340c2b1802f047a 0x2864473458b8ac6)) (q (w 0xbc11e82610b22 0x322c2b1855901e2 0x9847f440f18b16 0x3c6078858b8ac6) (w 0x246a2b1c2c90ac5 0x3c22b1c5631626 0x98444040f18a46 0x1a642924523910a))))) (q (q (q (q (w 0x181e1fc804a8a4b 0x184c0ac805902dd 0x2392328c34b122a 0x290a330c8e30dc6) (w 0x23d2331c22d1c92 0x402467445938b26 0x40c0638c4c8dbb 0x1c8658b88808dc3)) (q (w 0x3d0a395c2ff105d 0x247a3b2c0d90e1e 0x29b472347a7969e 0x7a439f47cd8d0e) (w 0x33344bf861b0c42 0x1d7c5608a071012 0x249a402c5bf0eb6 0x214e017828d04c2))) (q (q (w 0x1c5c12b8da91dc9 0x1f3441680c70ec6 0x6b447688531392 0x8b400285710b66) (w 0x2d8a0d6c02f01e2 0x9543ad880506a6 0x14081805f0dda 0x31c11684730b7e)) (q (w 0x28021a9ce3f01fe 0x27ac63147cd818e 0x1bb412a875b100a 0x40c07f805f0486) (w 0x6b41a987cd1c7e 0xbc116800508e6 0x162c2c885630b7e 0x3a7428b804a805f)))) (q (q (q (w 0x164a0d6c08d0a96 0xbe2c080f1005e 0x27d43a68f6b1c31 0x1ec5ac822d051a) (w 0x287c02c40f18822 0xd4e23886bd02de 0x237c750813915b9 0x11b429681b9134a)) (q (w 0xa2c04745638d7a 0x158c56288688b03 0x31f44b0825f0006 0x158e2d3859d0b46) (w 0x193c355887f0d59 0x162e28d84670d7a 0x269449a826f1fc9 0x162c58f8ba10372))) (q (q (w 0xb242b189630a36 0x167435e864f0a5a 0x169c81b85a30b4e 0x270c51b8cea84df) (w 0x18841c184288ac7 0x2dec00145918c3a 0x25b44b985e904be 0x13b4137802f12d2)) (q (w 0x30422c9c5a30b4e 0x28c4b989610822 0x11b44b1896100f6 0x246a402c26f08ce) (w 0x97c130800301e2 0x28d478540f192c2 0x219e7f3882110a7 0xeb453787811ee1)))))) (q (q (q (q (q (w 0x17a443384b506e6 0x25b40518f3d2106 0x1b5c36986c91236 0x15544b589330a5a) (w 0x3bba1d6c02f12d2 0xd44248255154e 0x164c1168ac510d2 0x25cc1d68b1f12c6)) (q (w 0x40dc4b6880504de 0xd62d1896101e2 0xd601a859d12cd 0x25a479c85a312d9) (w 0x25cc12f8003005e 0x1db477740f184de 0x28bc1f989fd12da 0x228c7fd8fdb1092))) (q (q (w 0x1b2426a81310a8e 0xc48d80f1134a 0x164c296825f04c2 0x379a01ac035100a) (w 0x131c74a40f18aaa 0x4c6364813084bf 0x3c2a137c5a70069 0x29fa1d6c2cf153e)) (q (w 0xa345f9459384fa 0x20167f98b268f03 0x1af40b78a1f1195 0x21263298c3882df) (w 0x23243fc597054d 0x2ddc62e8f8309b6 0x14547c1408d88ce 0x11942a8854b07f2)))) (q (q (q (w 0x3ce400148a19bae 0xbc12e891511d6 0x146c47b88f3114b 0x3fb447a83f90a9e) (w 0x23842328dd71142 0x22ca45fc2db05b2 0x97447949678cae 0x3c2c4198bfb0006)) (q (w 0x23ac478896711ee 0x1454659885f080a 0x22fc7c184cb183a 0x232c7f688e311ea) (w 0xb6c2328dd71142 0x10ea16dc8e105b2 0x22fe33984cd006e 0x9ac657819120c9))) (q (q (w 0x28bc12c8201040a 0x1d8c38b82d1059e 0xd3c47449c98eee 0xd3e2d088e10b2e) (w 0x278e41f8bb51a99 0x287e12e8a030005 0x178c399811b03bd 0x227450f88e308c6)) (q (w 0x280208dc5a10b2e 0x357c0018a378186 0x118c28f852104ba 0x28ee2d085970836) (w 0x1d8c12e8a2f0005 0xca42268a538f7e 0x184c48a8a3b11ca 0x28ee276802f11d6))))) (q (q (q (q (w 0x238a536c51f1f05 0x2a3e51d8a75943e 0xc043aa86eb1f71 0x1ed4711818f186a) (w 0x364143829716be 0x3a1c330841111a6 0xd2c47688dd11c6 0x19864728329045a)) (q (w 0x23ac1948a5317d1 0x23943098915005e 0x198c47a48d391ce 0x34423685971432) (w 0xbc475823d0cc2 0x234c30989150696 0x28ec5b94945928a 0x974001866108da))) (q (q (w 0x23ac469894510be 0x184c48a86d5005e 0x234c547811a91a7 0x1a0c34b88f48237) (w 0x38c413e849b0b7a 0x29f44f585b50866 0x210444045b581b2 0x3e0c2938ed491a7)) (q (w 0x251615388e5005e 0x251475a800b1459 0x106c231825d0d5e 0xa9c47286531492) (w 0x23d408d834b0daa 0x29d430989150ab2 0x1c8400142a7a00e 0x46c47b825d0e43)))) (q (q (q (w 0x66a153c2a711ce 0x165c50c405580aa 0x184c48a834b08da 0x1d6c517419b84ba) (w 0x165c47482ff0b6a 0xbc475819b11c6 0xa9c30989150daa 0x3e0a0cdc25d0006)) (q (w 0x56462e8c5b0c46 0x290c614885f11ca 0x1d6c3b08ac11662 0x238c2368881145e) (w 0x8b40cd88f5176e 0xbc475825d0006 0x23dc30989150daa 0x10e208dc2a70236))) (q (q (w 0xa9e465819ba046 0x22ac1a4c3491e09 0x14ac0ac825d01de 0x18fc322841b016e) (w 0x2a5c7848c4f1556 0xbc4658f8307f2 0x2af2311c46d0dae 0x23dc12e80031e6e)) (q (w 0xbc47584ed0a3a 0x229236ac11b11e2 0x34d452148a58696 0x16fc11682990cca) (w 0xb644748003115a 0x229447b859b04ba 0x151c24d84d511ea 0x1b5c08d88f10daa))))))) (q (q (q (q (q (q (w 0x56442f83ef08da 0x194c20d8a848dab 0x135445288f4928b 0x1b540b7855111ee) (w 0x11b436b811b07de 0x1b561ba8fd482df 0xbc32785171165 0x229478588f6914b)) (q (w 0x16fc68987dd146a 0xbdc47486d511ea 0x232c311825f10ae 0x23c401788eb02de) (w 0x5be23686d70236 0xc0868f3911e9 0x2394329825d0b56 0xbc47588f715ca))) (q (q (w 0x220436b811b11e2 0x1ba4600410d82de 0x23942078a2284bf 0x13b428d883f054e) (w 0x135c5b981ad1d3a 0x23d438f885f02b2 0x9742d5800304be 0x2384086864f114a)) (q (w 0xbc44e846d02de 0x162086c6d70236 0x217c2a78e4b077a 0x146c2c5871f05b2) (w 0x974001866108ce 0x1b5c08d802f11d6 0x267a0b7c8e1021a 0x23a42df87c106a6)))) (q (q (q (w 0x46c478816f0b36 0x43447188e50822 0x360c328885e84bf 0x22b432286651976) (w 0x8b412f851b05b6 0x23a42df825d0006 0x5bc1a584710b36 0x434471811b11e2)) (q (w 0x146c4548c9e82df 0x23d474384671caa 0x1b5c08d802f02de 0x280c247416f821a) (w 0x23aa086c10d11c6 0x46c478802f1e72 0xc086816f11ee 0xedc470410d84ba))) (q (q (w 0x16fc2e2802082df 0xca43dc8be884bf 0x11bc470846311ca 0x23ac08688e711c6) (w 0xf8c62c42db805e 0x11bc470846311ca 0x23c408688e711c6 0x280c16d87d30236)) (q (w 0x299a16dc25d0006 0x2b64001448f9752 0x188e08688e704ba 0x13845ab8d3d11c1) (w 0x20ac6d18d890fae 0x2274506868509da 0x3e0c2708efc8ca3 0x97c19189f72046))))) (q (q (q (q (w 0xf8c5ab87d31606 0x16fc474859b11c2 0xbc20d89c70ca2 0x198632788e311e2) (w 0x38dc4098f111415 0x1dfc33088e51ff2 0x23c447688dd0e82 0x23a2330c02f11d6)) (q (w 0x238459e86d78b36 0xbc475857d16fa 0x1ba63b18b268afb 0x166c4708b570fb6) (w 0x271c32885bf11d2 0x17b40c7857d11ca 0x193c47188f10cc2 0xa5c116802f11d6))) (q (q (w 0x15f614c885f050e 0x17b60c78d631ff9 0x1c5c07f801d0379 0x2b5429c87db0ec6) (w 0x6f611685ed0e82 0xa1c2be862d0cd2 0x239c47688dd052e 0x1afc08d88f1021a)) (q (w 0x188c16d825d0006 0x22b22bec02f11d6 0x394c16187d1179a 0x19a433581bd038a) (w 0x23b446e86650c5a 0x239c01788eb113a 0x8b408d88f1021a 0xc220dec25d0006)))) (q (q (q (w 0x15542df855d1b76 0x166c12388e9018e 0x23843b186fb0fc2 0xf8c1ee882d104e) (w 0x15f40de8b1b0d12 0x434473802f11d6 0xc116811b11e2 0x2eca0dec62304ba)) (q (w 0x31c6b688e51ff2 0x91412380230186 0xbc47588ed11ba 0x30c0474023845a) (w 0x1d34408840f0876 0x2362122c22d0046 0x1fcc4168d111ffa 0x63c59343098fb6))) (q (q (w 0x13d46d188e48afb 0x2ad41eb8fd909da 0x10a418487630afa 0x9143418297050e) (w 0x23ac44e88ed11ba 0x12bc24f849b005e 0x368c3e588e4848b 0x200c27689f90613)) (q (w 0xa1c214861b1fb2 0x227446e8683052e 0x127c24d802f11d6 0xc222bec3e3095e) (w 0x27e43eb853709da 0x15f4011874d0eaa 0x23a42cd88e107c6 0x23ac44e86330aaa)))))) (q (q (q (q (q (w 0x12bc24f849b005e 0x79c36b88e08613 0x179c29b861d07c6 0xb0c45686a909da) (w 0x3ff46888ab5038a 0x1f8c40487d7105a 0x1d4c3aa86fb0fd2 0x19fc34080230e9a)) (q (w 0xc2412286650cd6 0x6f424d849f095e 0x239c44e88ed11ba 0x1afc08d88f1021a) (w 0xc01788eb0c9e 0xb6c31188e304ba 0x27ac67288e88047 0x3a1447088330b36))) (q (q (w 0x110447282f720ea 0xbc47585e91ada 0x12cc24741bd91e2 0x23ac2f488e710be) (w 0x91647b8667005e 0x17a4473849b091d 0x23dc333802f11d6 0x46c478810d0046)) (q (w 0x6f407587208613 0x8c47b82450612 0x239c16d862311c6 0x8e08d88f1021a) (w 0x1c5c3f487db022d 0x1a6a0dec5e90e1a 0x1b52122c30702ea 0x3cdc65a4309899a)))) (q (q (q (w 0x23dc2f48881091f 0xc247c18cbb099b 0x287c471841b1c8a 0x23c401788eb0b56) (w 0xc08688e70236 0x23d436582db04ba 0x408c77e457d8046 0x216c47186238b5e)) (q (w 0xbc44e89c7143e 0x8c47a86cb0236 0x23ac266857d0ca6 0x239c08d88f1005e) (w 0x133612e8003021a 0x208a2becc7f0da9 0x295442f865184fa 0x3a1c12e80031c1e))) (q (q (w 0x198601188f5099a 0x2384187903314ed 0x3e0c33088f720ea 0xbc47585af0afa) (w 0x434473811b11e2 0xb6c365825d0006 0x23d42668e8711ca 0x15dc617457d8046)) (q (w 0x13dc2cd88c70cca 0xbc475907511c2 0x23d40ea80c311e2 0x126c27b8e028aef) (w 0x46c47885e90aee 0xb6c365810d11ce 0x2394743802f11d6 0xdc401188f5099a))))) (q (q (q (q (w 0x41bc47b410d8afa 0xc2668e87021a 0x43601188f504ba 0x14844fb83c31615) (w 0x434479411b8cae 0x554113879684bb 0x13842308494844f 0x1256322843c85b7)) (q (w 0x153c2a8851d1195 0x3e0c28b854a899b 0x2c1c26683f31196 0x63c0c886fc87e7) (w 0x170c7f7855e8aef 0x284026908a8afb 0x14e029807f17f2 0x29b22e1c0e91dc1))) (q (q (w 0x22746808ddb16fe 0x165c0f046618cae 0x78610b862b014a 0x8cc2bb8d1d179d) (w 0x272c49e82550bd6 0x1efc3b1857b031e 0x85e19484110896 0x11b447588e111c6)) (q (w 0x1db4479802f08e2 0x1a0647888ed11ba 0x23ac34dc02f11e5 0x23ca365c8150d7f) (w 0x366c5ba46d588e2 0x3bdc55487988dfb 0x3bd2390c41b026e 0xc3c39084390092)))) (q (q (q (w 0x32ec32b8f831c12 0x11846e2841b08c2 0x1e0c1d183328e43 0x15f447a86f31fae) (w 0x1b5c24d88ed1fce 0x1142b9818f1bb2 0x200c41d876304b2 0x211c55e88210fba)) (q (w 0x13b4221834b19c2 0x1c8447b85e91b12 0xc8c479802f11d6 0x2b3c71486188ae7) (w 0xb3c44088e70aba 0x1ca442f89050aaa 0x383417b830f11d2 0x10e444d883b19ea))) (q (q (w 0x1db43ee80031ada 0x33846048573157a 0x1c8447b85e919c6 0x194c6c488eb09da) (w 0x236c19188f3005e 0x15ce20d846104ba 0x236c42f803f0e01 0x97446d46198cfa)) (q (w 0x128c4fe83188f2f 0x32b4148870f0e1a 0xc666a48ced01fe 0xc075803f1a91) (w 0xb24061867d0372 0x183c00147b991c6 0x1ee63dc87968c1f 0x23cc017831911d5)))))))) (q (q (q (q (q (q (q (w 0x236c3dc80c311ba 0x12ac656431984ba 0x3e0c6a88a1c8f83 0xc07083771cb2) (w 0x1af42a383bd1406 0x146c32b802f08ce 0x3c7c2cd8f9e81c3 0x10445e288e1085e)) (q (w 0x23ac4728e7f1932 0x27e4479802f01c2 0x128c25a8a7d13fa 0x32b4387870d0936) (w 0x239c47b88ed01fe 0x38606183190f82 0x32b2409c5bf1e75 0x30c070885f0972))) (q (q (w 0x236c40988f081c3 0x236601f82ce9153 0xa070c0e10f71 0xfc14687b981d6) (w 0x23aa49ec8db0cfa 0x23c436d85e9005e 0x55c046499f91ee 0x3e0c26c8d46811b)) (q (w 0x3b4c1f54a0b98b6 0x172c0e34a0d82ba 0x3fc5e587490416 0x1db438687dd0596) (w 0x55c42f803f0082 0x12140c78065176a 0x236c46e88150af6 0x155447a8329021a)))) (q (q (q (w 0x52a0e3c02f11d6 0x1a2c04584a3021e 0xb2c0fe81cb0152 0x31342bb87190522) (w 0x3294318823300ba 0x28e410f825901fe 0x1ca438b87630eee 0x29f46d68a070f7e)) (q (w 0x1044194844b0f6e 0x217c20481571102 0x29f46c68dad107e 0x112c3df87b70e2e) (w 0x43446d88ed11ba 0x104401788eb0652 0x242210fc8e511c6 0x7bc35442cb87fe))) (q (q (w 0x19a47a441ef8c02 0x19ec46d448586de 0x1212300c8e3021a 0x1e343f58fa9129e) (w 0x17242aa87ab0e1e 0x200463844858956 0x1c3c3f58db11f52 0x18dc457468b8ede)) (q (w 0x1a2c53e8b691aae 0x121414882830aee 0xd3c61a80d70b92 0x23b446e859711d2) (w 0x1a64309802f11d6 0x238c2d088e10956 0x7021a7c10d11b6 0x27ac2dd8dc91c2e))))) (q (q (q (q (w 0x1f4446941c194fa 0x15542e481c10e1e 0x23ac47688dd186a 0x180447084ab005e) (w 0x401c1bf88e30b42 0x106c07081368383 0x22020e0c1c108c6 0x70447a448589ce)) (q (w 0x387c6528fa48383 0x1ddc38b8a071012 0x2d5c3ed87d10faa 0x23ac47688dd07c6) (w 0x43425588db005e 0x32b42bb825889cf 0x1d8c5038d0d0b77 0x237429c87db0fa2))) (q (q (w 0x235401788eb11da 0x238c08688db0956 0x180647a81c111e2 0x1ecc4168b911b59) (w 0x217c01f8daf1cba 0x2ad2345c8f50956 0x3fc7218715114e 0x1d023a4c4ab11aa)) (q (w 0x1f6c46a81990b0a 0x1616255882d1a1a 0x43c04887230295 0x1c743a08fad0eda) (w 0x3240cc8ca30b0a 0x20b46bd8d0d0e92 0x12ac46a87b30fb6 0x1d8c69785ba8123)))) (q (q (q (w 0x2204048c0910eee 0x18041eb868b023e 0xbc47588ed11ba 0x70447888d506fe) (w 0x43447a84ab11b6 0x199c242419991c6 0x4aa2c2c4ab090b 0x1bec1698e710402)) (q (w 0x1f6c031805f0eee 0xf8c27685371b02 0x23b446e88e11daa 0x4ae08688db005e) (w 0x126c37a876f1941 0xdc4095830f1dfa 0x106c09b893d0186 0x4ae08688db08c6))) (q (q (w 0x180608682cf11b5 0x23dc470833f0e41 0x28d43eb89c316ae 0x12cc300876d0eea) (w 0x3834178885f09da 0x4ac00180ed01d6 0x118c20d8137127a 0x22740e088f10332)) (q (w 0x43401788eb11ea 0x4ae2378af281d7 0x23946be88dd0565 0x27e42e988608333) (w 0x6643ed87cf0e2e 0x23ac1bf8e3711da 0x23d46ea88e5005e 0x1cd20ccc0eb11ca)))))) (q (q (q (q (q (w 0xdec3cd8689189a 0x23b446e856b089a 0xa346ba832906fe 0x4ac470810d11b6) (w 0x1c2a0e0c02f11d6 0x13d441e42b3893e 0x20ac38b87d70f7a 0x23746ba81c1105a)) (q (w 0xca4159837f11da 0xbc475812b11c2 0x3fc75781028383 0xacc0e087bf0e2e) (w 0x237409588e10652 0xbc475837f11da 0x34437a87788257 0x30c5a941c18966))) (q (q (w 0x70442f812b05e3 0x239408688db051a 0x4ae07588f50332 0x32478086cb0dcd) (w 0x23745e48de901ae 0x12ac208837f11da 0x239409588e311ea 0x139c47840eb81d6)) (q (w 0x285469e86bb11c2 0x148452c8eb508aa 0x194c44e8bc11f06 0x23c41d387488257) (w 0x1f6c1a78d0d0a66 0x1c5c1c08a7d140e 0x310c07f86dd0e1e 0x43446d88ed11ba)))) (q (q (q (w 0x23d20ccc4ab084e 0x165c47841c181c2 0x29f450382f5069f 0x5144e788e90fa2) (w 0x1f4440e86d6828b 0x23c21c0c14511c2 0x23841c08cd70b42 0x16ea0a2c8f5028a)) (q (w 0x33b43868d0913fa 0x281c71d85ba8703 0x1f6c3e887770ec6 0x12ac67683811082) (w 0x23ac47688dd09cf 0x238c08688db005e 0x180647a88e11102 0x161647a858511c5))) (q (q (w 0x19343f785530afd 0x10a42bb80bb0ebe 0x235467680f50b76 0x19dc6e28b470646) (w 0x32ec7c1847b0a3e 0xbc47588ed11ba 0x23c4234865311b6 0xe8c04840bb821a)) (q (w 0x34c05d84211f06 0x23c446a812b0332 0x22042c288f70b42 0x12ac0a2860108d2) (w 0x23d447688dd11c6 0x43446d802f11d6 0x115c3cc409181d6 0x3e0c19f86771782))))) (q (q (q (q (w 0x32ec18a87210b72 0x2f8a05dc41b1cf6 0x2e5a095c3790a3e 0x23844788b5707c6) (w 0x22743998597028b 0x19e4353419988c6 0x5144f186bb03c2 0xf0c29683b9113a)) (q (w 0xc8c0cc802d078a 0x3e0c290841b13ee 0xbdc6b6849b0256 0x118c45d80bb11c2) (w 0x3ac0e086530122 0x121447a402d805e 0x7040488d6d0936 0xa016c02d11ee))) (q (q (w 0x37b459c40918472 0x2fac75789f08177 0x19a424f8b1881d7 0x2cdc1988e62828b) (w 0x23ac46e875709f2 0x66608688db005e 0x23c417b8ddd11d1 0x6242d084411032)) (q (w 0x23844f58a0708de 0x3c7c22680eb0f6e 0x23b446e849b095e 0x51411e802f11d6) (w 0xa345f580d5018e 0x37d2075c10d11b6 0x238c14680eb1bda 0x43446d84f91572)))) (q (q (q (w 0xb447288810332 0x23aa075c8f50382 0x1b3c2eb418995c6 0x1ecc4168b6c8333) (w 0x8e62cf88f283c3 0xa0bfc17f0005 0x8f4077425184a2 0x3ce11e80f281df)) (q (w 0xa072c0e50005 0x3b4001424f849e 0x8de11b800281db 0x9920c1c1830005) (w 0xadc0014265847a 0xad615a8002856f 0xa1dccabb0005 0x32fc00143c5962a))) (q (q (w 0x115e69980028843 0xa23dccef0005 0x14a400144859ae2 0x15fe53180028a53) (w 0xa2c2cd190005 0x2b8400145bb9c1a 0x180667a80028baf 0xa345ce790005)) (q (w 0x1bc400141f583ea 0x1b3e51f80028d97 0xa36bcd0b0005 0x363c001456d8ada) (w 0x1bc678380028dbb 0x3e3a385c23d1dfd 0x3e14001471d847a 0x1cd611e8b6a8e67))))))) (q (q (q (q (q (q (w 0xaf23a4c23d1f2d 0x8f406542bd847a 0x1d5e11e90388197 0xa15dc23d0575) (w 0x8f450c47799c9e 0x1ef611e8c008f57 0x4112400d0550005 0x8f455b4819847a)) (q (w 0x21866f78002907b 0xa0ecc23d03b1 0x8f451648a7986e 0x6ce11e81b29177) (w 0x252a37cc23d0df1 0x8f445548d3847a 0x22ae5fe8002847b 0xa4a5cb9d0005))) (q (q (w 0xbc4bd400380ce 0x17a453740679306 0xecc28749e38aaa 0x143e5d88a168767) (w 0x126c7188ac91425 0x284e34886930b7a 0x285e4b185a711c9 0x28660c782011565)) (q (w 0x203c17d87771c49 0xbee1f1861b13da 0x3c4c773827f121d 0x13ec27882fb0b82) (w 0x9fe56283e30c72 0x13b410383e71845 0x18a40d18547109a 0x9fc271898908da)))) (q (q (q (w 0x63c4368a0312ea 0x15642aa8805158a 0xd2c309893b131e 0x68e79c89970bd2) (w 0x30c13fc27d011d 0x3ce44cb8ce71a52 0x3eda17dc98b132a 0x1d543f48ad31bfa)) (q (w 0x1a4c13e89f50e9a 0x1994316862f0cda 0x1ce41af475581b2 0x36f400f8433085e) (w 0x32645bc81a9141e 0x1d8c37d8a7d1606 0x20ec41988350322 0x78c3aa8a11164a))) (q (q (w 0x2a2443684dd0bb6 0xbec4ba80d9158a 0x22dc4c781a31316 0x265c2f4822d1276) (w 0x1b244c4891f1e72 0x3ce44cb8989132a 0x18c17e850e8353 0x34dc6de8ab501aa)) (q (w 0x8b44fe8a351932 0xf8c31c84f109f6 0x3ca445a42fb8bd2 0x200c1678b570c36) (w 0x13ec17d876d0f9e 0x28644628639040a 0xbee11683e30bd2 0x223217ec2d91419))))) (q (q (q (q (w 0x1ec4c6450f911e 0x9bc74345db80ce 0xbf239cc0a30fb2 0xfbc6eb83c309ba) (w 0x395452f8bb906e2 0x1f6439c8f5b0a36 0x11c4327859b0146 0x4f41a5802f0d7a)) (q (w 0x180c7e38e5a85fb 0xf1239cca5f0cae 0x15a442d8a9d057a 0x2476783670642) (w 0xfbc1b8851b07d6 0x11947d08e550786 0x7e409e86b70cae 0x1ce41f5cf5b14be))) (q (q (w 0x1adc49c813d0f8e 0x255a17ec2fd13ae 0x8e239cc06b00e2 0x1dbc16747558b36) (w 0x2744235855b100b 0x21e414987551362 0x26ea2adc2fd125a 0x1dbc4f58d130b2a)) (q (w 0xbdc2df816d11e6 0x23bc42a892d0882 0x2aac405846b09ae 0x180c62589ba909b) (w 0x1de42d4485b8bce 0x216c1e680510b06 0x54128833b02e2 0x18fc32586491b0a)))) (q (q (q (w 0x218421d82e51b36 0x81c426827d051a 0x156c26b88ef10aa 0x202c235813d125a) (w 0x1d544d885bf1556 0x4b2028c2fd13a2 0x11ac5b988790e3e 0x1443628aab1016)) (q (w 0x16c245405185fa 0x46418a83650182 0x19e424a83c30796 0x22b435686450c8e) (w 0xbc16282d902d6 0xfbc2a7834b04de 0x147482184d708d6 0x1af455588a50096))) (q (q (w 0x19e411b864c80b7 0x25c3048e208183 0x464365848b031a 0x10d41b083650182) (w 0x410c26b815d062a 0x147423583ef0a9e 0xd9c035848a8233 0x229c50a83c300e2)) (q (w 0x98c0ae8119087a 0x9bc01780f700b6 0x153c4a2864f0696 0x410c26b846b07de) (w 0x2aac452804b0a3a 0x14401785b90d7a 0xfbc30340518eaa 0xfc45488e880b7)))))) (q (q (q (q (q (w 0xbf41a5826f0cfa 0xd2c13788da80e3 0x17ac5198d1c81ef 0x95430e86311ee6) (w 0x1dcc4fe8a071012 0xb440c7876d0ede 0x29ac2df8ced182a 0x23b447588f111d2)) (q (w 0x55c07b800511c6 0xbc137807106a6 0x1c617e80510696 0x347455a83051719) (w 0x3de2df8a071e5a 0x21e208cc07111e5 0x32cc4b3416b82b2 0x146c2a78e4100b6))) (q (q (w 0x31745e38550831b 0x8de6eb84650f5a 0x66e22f841b0335 0x41b217ec6571a89) (w 0x3b4440d80b1017e 0x217428d86570836 0xa0c754431588be 0x3ebc0cb86b08677)) (q (w 0x191422a86030b2a 0x65e19e865908a6 0xcf614b81731321 0x32ea1b0ce8d203d) (w 0x3f0a1e5c41b08c2 0x184c02543cd818a 0x368c4dd44358b1a 0x125665985151186)))) (q (q (q (w 0x11944a28a7b1375 0x125421a455b8836 0x10d620d8a970ab6 0x6224ac41b152d) (w 0x116c22a8017006e 0x18ec726881901de 0xde24a841b08ca 0x38f436c85a504d1)) (q (w 0x361c47c845884d3 0x1194542890501ea 0xdf428a849888ab 0x3d4177845b037e) (w 0x5207ac4550c76 0xcfc232845b18da 0x152c203815c837f 0xb82177c6db0a8e))) (q (q (w 0x155c34a82ef06c6 0x45608a81b504e2 0x7cc40b88c102b9 0x22c45f7860d0362) (w 0x45424c804b00b6 0x1144024804f04d2 0x393421c80f5037e 0x115431d86530cae)) (q (w 0x15c444d841b08ca 0x256207ac495086a 0x116c00c8515006e 0x119400888610162) (w 0x24b201bc0f5092a 0x27f4018876d1dde 0x215479c8a2f13ae 0x38c74689d113b2))))) (q (q (q (q (w 0x12540df845111de 0xdc30786530cae 0x5207ac465086a 0x4bc312849914b6) (w 0x3d42028e3d0a92 0xcfc0df8451009e 0xdc24a841b08ca 0x398413240f58c76)) (q (w 0x3a3432980f50916 0xdc071860f08ca 0x106c01b80e308aa 0x106c232843b092a) (w 0x3d62d288f2806f 0x3d208ac6671e1d 0x134c2638019128a 0x3504672412f806e))) (q (q (w 0x26c44e889d913ae 0x10f417b812f1376 0x116c53d80b11cf6 0x119400c89450796) (w 0x131c26a849b0836 0x41fa058c03709a6 0x20244f18d370afa 0x20a43f48a350fc2)) (q (w 0x3f9c62b8821104e 0x4be33385e90aaa 0x3b3c015873900e9 0xc4c75383670b3e) (w 0x27644eb812f1362 0xd2c22189c513a2 0xae1e583a30836 0x26ea097cb991255)))) (q (q (q (w 0x251428c8a7b0056 0x4f4025805b1a7a 0x135424d841b08ca 0x2c401b84d3098e) (w 0xde2d080f48057 0x32c12d402b8056 0x2c64ba897b11c6 0x195c33b851f0d4d)) (q (w 0x3b4467e8eca81eb 0x2d620d8c02b205e 0x146c42841bf80f6 0x9a627f8ee283e7) (w 0x6d442a821319a9 0xab409f81488427 0x29f457d413f836a 0x34b432f41b59582))) (q (q (w 0x32ba138c2ff13d6 0x1d8c1678a2f04d6 0x18c481a42e18eee 0x1fbc7a942ef94fe) (w 0x2c9c2f4875f164a 0x10d656f897486c7 0x1bd2228cb4f1329 0x17f222ac2990966)) (q (w 0xfc465b44598942 0x156e14c8ff0892b 0xcd22c1cac51259 0x34c219ac41f083a) (w 0x1636346882b0fae 0x2652096c12d1259 0x2b9444a45fd9f7e 0x1aa2304c9d90c0f))))))))) (q (q (q (q (q (q (q (q (w 0x1ac24a460d8586 0x27e451a8a9080d7 0x96e12d825c892b 0x1c543eb801d1d75) (w 0x17145c38df48c4b 0x418c3124649895e 0x282432446259662 0x1252324c4f91dbe)) (q (w 0x225224ac4f70bd2 0x3ac479465f92be 0x3452354c8e70d4f 0x113c394832f0662) (w 0x3a0c51488471076 0x166c2f0444f8bd2 0x2f46b988bd1742 0x1cfc381844f11ee))) (q (q (w 0xa3c103820111c2 0xb440ed827d0502 0x23b444084f9059e 0x43446d802f11d6) (w 0x1f0a227c61311e6 0x20fa365c5050a1a 0x3682381c1571b1a 0x34047eb473989c2)) (q (w 0x77c75a46618cc2 0x194c20d8d5f1aaa 0x118c36386af0b2e 0x41dc42f41df91e6) (w 0x43446d85c30b76 0x20e455e477991e6 0x126c47883e30f5b 0x13fc3bc8d6d03be)))) (q (q (q (w 0x2204479802f11d6 0x206445c41df91c2 0x3b442e185bb0f32 0x118c20d802f0736) (w 0x46c311439b91e6 0x1acc09585ab0b77 0x239c0ef88f70cc2 0x118c20d802f0736)) (q (w 0xc220efc8f30ca6 0x1c843598d3d0b36 0x118c65e85a1113a 0x23a21cdc41b11e6) (w 0x13fc3bc8d2b1d4e 0x239c2b9839b11ee 0x77c2d0802b11e2 0x118c20d802f11d6))) (q (q (w 0x3f5a0efc88111e6 0x29ac44d831300d6 0x17a46958da511d2 0x23c447388f70ae6) (w 0x23ac2d0802b0736 0x220408688db005e 0x118c0ef80bf09da 0x1ae20d88f30ca6)) (q (w 0x2384189c3e30c71 0x23ac47885e900d6 0x77c05f84ed005e 0x23cc20d865308c6) (w 0x369c18182a68737 0x118c20d839b11ce 0x16ac0ef88f30ca6 0xc0e03588f3005e))))) (q (q (q (q (w 0x10e424d8ce30bc9 0x242968527063e 0x194c0ef80bf09da 0x165c44086990836) (w 0xc0c03588f308c6 0x93c09c883c8737 0xe6c47381b11416 0x1b1c2cb86af1aaa)) (q (w 0x23cc231841b0606 0x1ac0ef80090022 0x148431185aa8607 0xc0c47b86610256) (w 0xbc0ef80bf00d6 0x23cc32984630836 0xafc070800280d7 0x135c13b8ba104c6))) (q (q (w 0x162c6d18dcd0e12 0x404c28d8ab10d7a 0x106c086889d11ee 0xac47a865308c6) (w 0x23cc035802d11ce 0x23d45f988da8007 0x135c01f849b0006 0xb4473889d1b46)) (q (w 0x77e03588f3021a 0x357c4f0893d0245 0x13b428c8515054e 0x106c08688db03be) (w 0x239c01588f508c6 0x23cc001806b005a 0x23841948e2e8007 0x16fc58188e90b36)))) (q (q (q (w 0x29ac49487fd0ee2 0x43446d802f11d6 0x20fc00188e511e6 0xca45da8bae805b) (w 0x3e0c47083f500d7 0x151c1e788a300b6 0xbc47586c90262 0xc47288f308da)) (q (w 0x20fc5da80de8247 0x217c522800081bf 0x238419480df02ae 0x236c01788eb11da) (w 0xc47288f3021a 0x23da000c8f511e2 0xfc2a383ad0d7a 0xbc47588ef080e))) (q (q (w 0x37e47a810d11b6 0x22cc098c05b0a8d 0x2a9447b864f0d7a 0x23d400080df14d6) (w 0x236c01788f10246 0x11b400188e5021a 0x1aa06fc88111e6 0x151c47083cf0812)) (q (w 0x23ac06f86d31c7a 0x11b400188e5005e 0x100437e406b91e6 0xb3c535893d007e) (w 0x20ec3bb846d0a16 0x23d400188e51892 0x23c4479810d11b6 0x1af4369899f11ee)))))) (q (q (q (q (q (w 0x1ac2a4854b0d92 0x2204479846d021a 0xfcc01688f080d7 0x232c24d854f07ea) (w 0x3d8447b86bd08da 0x217c00188e5007e 0x23cc08688db09ae 0x220403584d511ea)) (q (w 0x40708050805b 0xc4728f6111ee 0x23d4479810d11b6 0x23840e388e88003) (w 0x430985a10b2e 0x23d401f8f61005a 0x220403584d509ae 0x2394479810d11b6))) (q (q (w 0x2a1c49f40018006 0xc4728881089e 0x3f5c2ff88f10936 0x1acc44e864f1772) (w 0x447380eb1dd6 0x15d4475402d91e6 0x23cc035c8e5005e 0x239c001802d11ee)) (q (w 0x168443f402d8002 0x48e3278f7a81bf 0x48c47b800300d5 0x3ac016885f09c6) (w 0x2274479800111ce 0xb62cd88f28003 0xf2453583650149 0x75c7c185e9159e)))) (q (q (q (w 0x350c47b85571d3e 0x93c530869714ee 0x1f64184805b04c6 0xbc47586c909aa) (w 0x4276810d11b6 0xb4479846f0c26 0x4001852480d7 0x17045ca41d780d6)) (q (w 0x1bbc37f849b06de 0x2f6c081801d03aa 0x20541e680e70686 0x23b42b6885f1ff2) (w 0x239408688db11ba 0x184c00084ed0006 0xb4474846f0696 0x1ac473802f11d6))) (q (q (w 0x23cc0eb88f70d66 0x1ae479810d04c6 0x27bc47380c30fb1 0x184c00084ed180a) (w 0x23cc01788eb0652 0xc472806b11c2 0xc06f88e480d7 0x1ae479806b11e2)) (q (w 0x42768f4711ed 0x1ac47a800311ca 0x16ac30981c681bf 0x287455584cd11c2) (w 0x147428b8f8301c2 0x239401780df0d32 0x11b447a80010006 0x23cc03580eb11ce))))) (q (q (q (q (w 0x30c4f740e191d2 0x408c47084410652 0x147428b859b1196 0xbc47580e101be) (w 0x4276800311ca 0x1ac07588e708da 0x24f460b40df91e6 0x14ec236856319ca)) (q (w 0x2a2c41989eb11e2 0x23dc369810d133e 0x3ac47380df0d7a 0x1ac47a800109da) (w 0x386479802f11d6 0x384474802d02dd 0x1af436988f711e2 0x1ac07588e701be))) (q (q (w 0xc472800109da 0x6479802f11d6 0x64a001cc4d0051 0x23bc2498f830746) (w 0x1b9c0bc800311c2 0x15dc040873b0e5a 0x3e441f8191031e 0x41c2438c991dde)) (q (w 0x23b40a4814300ee 0x1ddc51a855911ba 0x281c519883b0ec6 0xa3414186671066) (w 0x239c1d6827d007e 0x236c479867d01d6 0xc6400088e31386 0x55c53582d08007)))) (q (q (q (w 0x11c40b788e48053 0xfc014800308ce 0x23cc07583ad11ce 0x20ec3bb867d11b6) (w 0x8c47940039386 0x28d455e40038006 0x18740e882cc8047 0x23b44e4406b840a)) (q (w 0x236c55e883b11ba 0x23ca001c00304ba 0xc03bc8f10b2e 0x147c2ec8f828007) (w 0x48c7438a470a42 0x444e88f301d6 0x38600180df91ee 0x1adc32b851b1771))) (q (q (w 0x3e6000889d1d0e 0xef46cb81411f05 0x165c23389c70a8e 0x23cc0b7c51b0cae) (w 0x1af447941798ae2 0xc47b81790327 0x20fa0bcc0e111ce 0x87c6c68681035a)) (q (w 0x29f46d6885f0e06 0x1efc3db89f90e2e 0x166c4708329088e 0x239420888f30d7a) (w 0x239c07c88f502f2 0x23dc12e88db01c2 0x1afc00088e30006 0x3861e9861a8007))))))) (q (q (q (q (q (q (w 0x239a07cc50d1101 0xddc1a341799752 0x71e32984671092 0x1b246d38b750a8d) (w 0x3c4455a88f506fe 0x20fc0e588810a0a 0x23b460c861f0c36 0x239c23384ed11ba)) (q (w 0x1a4a0e8c10d11b6 0x23d433286c91a4a 0x236c2f48f0b0d3e 0x28d44078777021a) (w 0xeb447a41d59006 0x151c0ab86c9007e 0x74441f83cf0a92 0x236c07c81d51832))) (q (q (w 0x239c479810d08ce 0x17a400184ed1752 0x236201fc69b11d6 0x15242a381570d92) (w 0x3e0a07cc10d11b6 0x3e420083f5038e 0x119c46d8c19107e 0x1ddc40488f3021a)) (q (w 0xd2c69b883b106e 0x13b40bc88eb0bd2 0x5e67648f5281f3 0x8045c48ae31191) (w 0x237408688db03aa 0x69c34d88eb0ab2 0x2ea447383db11e6 0xfc440850d0a0a)))) (q (q (q (w 0x69e001869b01f2 0x7540e8c2010c3d 0x69c479810d11b6 0x3e401f8ba911ce) (w 0x1a6c47580030bd2 0x151c0a09028807f 0x1da07cc64508a6 0x14341b7403f807e)) (q (w 0x1e0c53741418a0a 0x34dc34f86f30c5a 0x23cc01f8d20834f 0x5ba06fc0df007f) (w 0xfc47b869b0d7a 0xfe47980df11ce 0x44718daf1789 0x1a04381854a81bf))) (q (q (w 0x112c3df89f90e2e 0x238419480df043e 0xc27686bd0b36 0x238c4728411037e) (w 0x43446d802f11d6 0x3a1c47980eb11ce 0x62206fc001007e 0x23bc478883f040e)) (q (w 0x236c01784711c56 0x3e9c47b416f821a 0xc01f88e501be 0x23f40f98f828007) (w 0x119c01786bd138e 0xde40e3403f8ca6 0x39740f040df805e 0x46bc88e28313))))) (q (q (q (q (w 0x71e001849b10be 0x3cb476682170b99 0x10ac17c8f030cd2 0x1fdc3bb8a7d140e) (w 0x32422e87bf0f6e 0xca42088bcf0896 0x23dc57f888083af 0x239440a81d683bf)) (q (w 0xe8c2ac88dd11da 0x23ac26d84cb1f06 0x137447a88f3005e 0x2384001849b038e) (w 0x15da0ebc00111c6 0x272c0f0c4151a1a 0x6443bb8a7d140e 0x3c2c592883b1066))) (q (q (w 0x23b447b86670bd2 0x85e00088e311ba 0x55c5da83810205 0x23744768217007e) (w 0xbc475800111c6 0x75c28c859711e2 0x23d4470849b11e6 0x132c7c183a309ba)) (q (w 0x1e5c00181c709b6 0x239c33e86a6807f 0x2e4c5ab41c7807e 0x3bac2de85e70c36) (w 0x14841f188f31ae6 0x7d415b8f8311e2 0xc24d84d109ca 0x23d401f88e711c2)))) (q (q (q (w 0x238c0e381bf11ca 0x57c0f841d78002 0x22f408282b500ba 0x13a438b839d071e) (w 0x184c5ab89c70fb6 0x235c41f802f0cae 0x126c00088e31b5e 0xd3c12e88e70d66)) (q (w 0x23d401f88e10006 0x238c0e381bf11ca 0x57e47981d70002 0x36c14581b51009) (w 0x97446d800111c6 0x186c5948ed681b7 0x2f477585e703f2 0x3fdc3ea880911e6))) (q (q (w 0x148468088f107c6 0x217c26884e51f06 0x126c44e815f01b6 0x238401f88e70006) (w 0x71c0df88e511ea 0x220206dc00111c6 0x23cc01788eb1bfe 0x14c20afc7cf146a)) (q (w 0x126c1f1815f1752 0x23dc470803f11ce 0xb403b800301b6 0xb62d088f28007) (w 0x175456181ef1651 0x17fc66f403f87f6 0x4ec08c40779a7a 0x1640cb85a906a6)))))) (q (q (q (q (q (w 0x119412e802d0006 0x64c2a340db8a36 0x36e28d846501b6 0x16c65981931165) (w 0x195c016851b01b6 0x2bc13182b681b7 0x3ac12e802d0a42 0x94208cc0db11ce)) (q (w 0x98c5e481dd0186 0x41642078d731fca 0xf0c24d89f71652 0x3bac09188d103f2) (w 0xeec3598119017a 0xc44e802f01d6 0x974016834b0886 0x447180db11ce))) (q (q (w 0x34dc14f40bd91e6 0x20dc3b482cf0afa 0x36456a87771006 0x14e43f987e90fde) (w 0x17a464e811701fe 0x36e4f58555037a 0x13ec3fc857d1569 0x20246d88d3709e2)) (q (w 0x1ddc3f48a35157a 0x23b43ed87cf0faa 0xc474855511ba 0x74455a41198bd2) (w 0x14da0afc4fb0a5e 0x34dc0af8f6f136e 0x1fbc40188370afa 0x335c08b80db0fd2)))) (q (q (q (w 0x23b44f58119193a 0x155400088e311ba 0x36e2f4800311d2 0x36c3e887eb022d) (w 0x23ac33e85550bd2 0x23b4479802f01d6 0x47c00188e911ba 0xb4478834b0886)) (q (w 0x447180bd11ee 0xdcc35f40db8f2e 0x110c00188e909da 0x7542c8411791e2) (w 0x23cc46e802f11d6 0x12d408b88ef14d6 0x3f9c5198f2d1ece 0x11941a5800111c6))) (q (q (w 0x97446d80db11ce 0x23c400188e90b7e 0x2f447b8667005a 0x270c276816e822f) (w 0xa4479802f11d6 0x20b44108777146a 0x239c01688f1022e 0x23d412e88db01b6)) (q (w 0x1afa08bc0bd11ee 0x23d408b849b10ce 0xb4478800311d2 0x8a08bc0bd11ee) (w 0xa42a3876d09da 0x369c47588a100b6 0x23dc478802f0d92 0x97446d8465017a))))) (q (q (q (q (w 0x239c08b84dd005a 0x462011c8f301b6 0x16aa014c7d113d6 0x8c0018613005e) (w 0x2b0c63040bd91e6 0x17547a840db9a76 0xaa449a851f1f06 0x1aec0758d0101b6)) (q (w 0x97432b80bd11e2 0x37ac34a40db91e6 0x253a08bc6650c5a 0x273c0d74119939e) (w 0x1f5c6df8c9b02bf 0x1f9438b87e915a6 0x23b42b087e70fba 0x44718c3511ba))) (q (q (w 0x238400188e90aaa 0x23cc01788eb0046 0x1c5c3eb815e82df 0x2b420afc7e70fca) (w 0x191c1ec82510186 0x1a5c34887f50936 0x57c71885bd039e 0x1b5c7c183a3192e)) (q (w 0x23744768485056e 0x19f400088e3186a 0x1a9c05e88f10d8e 0x8c470800311d2) (w 0x23dc479802f11d6 0x1fd20afc17101b6 0x1fac6888c9d139e 0x238c46e85b50fa2)))) (q (q (q (w 0xc47485550002 0x23ac47886c70cfa 0x10ba0c9c8f7005e 0x2b4c3eb80d90232) (w 0x38c43ee87e50fd2 0x57c0ba81730326 0x30d446e88ed02de 0x2f4353800111c6)) (q (w 0x238400188e90aaa 0x23cc01788eb0046 0x16d40af40db81b6 0x36c3c689eb1f2a) (w 0x23cc01786c711d6 0x30d447088e30d4e 0xc47480010046 0x95206dc0bd11e2))) (q (q (w 0x29f44fe881f15b6 0x27fc387870d0322 0x16d43b241199b1a 0x461a88e111c6) (w 0x2ed408c800311d2 0x2374369808d107e 0x461a88e111c6 0x2f4478800311d2)) (q (w 0x23cc01180db11ce 0x1b3415b86968047 0x8e01186be811b 0x36fc0648c4d1ee1) (w 0x1fbc550842b06b6 0x1edc3dd8a7d0f22 0xca42aa8411037e 0x238461a83290896)))))))) (q (q (q (q (w 0x23ac20888dd11da 0x447188f3005e 0xc474802311ca 0x4ec4528130817b) (w 0x36e03883530d7a 0x43420884ed03be 0x2f401686d511e6 0x8c47281bf0006)) (q (w 0x3da08cc00111c6 0x20cc10082050506 0x2a2c16085631fea 0x6fc2df8f3d0bd2) (w 0x23dc7e880708277 0x237447681190276 0xbc475800311d2 0x238c479810d11b6))) (q (q (w 0x23c401188e50002 0x3a1c35480bd005a 0x2f22011c0010046 0x6fc25c841101a6) (w 0x217c00088e3005b 0x1e147c540bd8046 0x30c417789e31ffa 0x15542a3801b0746)) (q (w 0x42a00dc5e90696 0x1ca40a9814f0762 0x20ec1028d2b06fe 0x2b3c4408f83031e) (w 0x13b428c8ee3157a 0x1b246d3805b0036 0x23dc2f4861911ea 0xc47488dd11da)))) (q (q (q (w 0xbc475800111c6 0x2f4472846911e2 0x43446d802310be 0x1c41f581c08037) (w 0x239400180010036 0x6e086802f017a 0x271c4688e1b0245 0x1c6329802f0d66)) (q (w 0x1484057827d1695 0x239444e807109da 0x238c25680eb017a 0x43446d88e70002) (w 0x1fea038c02310be 0xf5c3bb83330f0a 0x14d4100883b008a 0x27946ff8d2b04d2))) (q (w 0x23dc014888109fe 0xc47488ed00e2 0xd2c478802f11d6 0x447184ad017a) (w 0x8c42f810d11b6 0xdc01b11ce 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1745064),(1,1876136),(2,67),(3,1805979735667294212),(5,1237125),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,136905305432232),(14,2293765),(16,812186592452325406393152118854),(17,1376413),(18,2150158272584468679683760567369749),(21,123709488275657),(22,5839167517),(23,2040039),(24,76472860093842898354847876),(25,4612194978517299568705),(26,1121520015696535624),(27,1974473),(28,7637744768020833730696),(31,42540468506039465927891830389152694429),(32,27716673606),(37,131956026753228),(40,9408920465211794202772),(41,569512871704852527901645709457),(42,126455112851607),(44,1080987620459790493),(45,1080987620258488521),(51,14227914836),(53,13578244852260778025005),(54,1130522268155822230),(57,136352931848208),(59,42540468476319232471564049845004607650),(60,626465669999504545310672756929),(61,16979255381),(67,108313439240333),(68,4686036006804967432240),(70,76473450484242045186842676),(71,4026966036),(72,12013690932),(77,113262516625542),(81,138555177050236),(86,1589839394113216572),(87,77078356174462170498187452),(88,9335016388178475794516),(89,572010484829003824),(90,609134811717862121814629720211),(92,1139537164662710374),(93,37782510954696409709330492),(94,1376343),(95,9076798002144061571207),(96,9408947487359112798260),(101,139103723774005),(102,4685909879624235917343),(109,42374193279915638645479729773864812701),(111,1121520016971981000),(112,13577312605488510787657),(114,117107988783156),(115,53332421566493),(117,138555176583265),(118,117107988668468),(119,702643465285042229),(120,309519165776233375327597371445),(121,954845044417790005),(122,1153061708313092311),(123,567611759503734255396903468784800263159852),(124,348490853245451021248658852777521762197704),(132,761166616981053492),(133,2150128559605231334346751075393563),(134,16711688360),(136,9224371956933029240979),(138,7748194943147648823083879702560799),(139,107603732989098573951705156),(141,77380661434343326463181007),(142,633897843965317322347839201425),(144,1130534363857469609),(145,9408979025201693687970),(149,77078097834465200302645448),(150,16643522612),(151,131948912115776),(152,633897843965326331746319007945),(153,1387177410411634741),(154,77380587521266241387331744),(155,972894631594926228),(158,1966243),(159,58337054090517623159799948),(160,123315119551120690450546719),(162,563003286044237884),(163,116561117970485),(168,1148557008704381135),(176,1139534415213011092),(177,1139543210634780829),(178,8301940153461960220805),(179,138554573168781),(180,9445746396066402181280),(181,1117016415599337500),(182,1441214007528095761),(187,1315079681447600132),(188,911232072313303401007386591279),(189,1315106069726666756),(190,1315106070263537668),(191,95119098552372),(193,125905424130100),(194,262463238002875734110222065670),(195,1139528367697559616),(196,563000536660934676),(198,77380661308242536896733344),(202,42374193250204170676192972030906482820),(204,1139543211641413805),(205,69219305198682468769243342),(206,188022998655063),(209,348490520289159918200430574622722643992629),(211,520010942184143745670088409442779130085420),(212,4340911062544107257598951643750453),(214,5192928280498714375092290679185553),(215,693278461854829523738739417154),(216,9335137992516717682876),(217,5132066196407398642239044331307061),(218,15384998935372755279892),(219,12544240880419607224340),(220,8389140533),(221,68010268698602297154052241),(223,8322211925),(225,102266259734690),(230,77380661434359820211380431),(233,126034501461787381667758092),(236,851272699623800885),(237,508960090045882399),(240,284380816862834625200135811498177351027058712041021446),(243,14021128846212858257453),(247,633902378359595188228338614447),(249,77380661308242536896782496),(251,563009333559541845),(255,152464114477142015958780081212701322723377),(257,15348168491023385083933),(262,869296994543542434),(265,614076596539639133972722679824),(270,210015244525659),(275,72845455400660107969831048),(276,38388006967745193089605705),(280,2150158272584468679683760567369732),(283,77380403053824954267336861),(284,16644874441),(285,15348200035463169908804),(286,85771907293237),(290,30528992889942942473682949),(294,1139542661952815261),(295,12684795956),(296,846774597487591476),(297,170431214927919),(301,1581108),(303,6653432572926306143529197363601478),(306,16644571189),(307,136349911261205),(309,20804247611),(311,136904298537032),(312,126035128835753815359070244),(313,108203546837467422681391177),(316,51679126953991),(317,41709335863394957651673430663833485452),(319,12684009492),(322,14905446626656480772125),(330,7221384604042931439805398319177732),(333,14020088508101261893661),(334,51177793118972747195604624446798921748),(336,869298643609600157),(338,37783101282031966075134025),(341,139101174472756),(343,812186592452325402544458235908),(345,563003285842878534),(347,139100905775156),(348,51680402202650),(349,7084410015748688412725),(350,5192928282312656551859249808113717),(353,1148524020670759074),(354,1148541613930717359),(357,9335137992517187469517),(362,436900846270685244),(365,7933059331129169125523),(368,130870795243231185847287836),(370,66498890031621679220834417),(373,32039670540121858879045636),(374,7379269648765816537155),(375,69826370871356),(376,81922005409845),(377,950348591616016516),(378,114860497212371975625351241),(381,2576145826152975325739585871814709),(382,9408839394920943370390),(388,9445872508401713111253),(389,508946894765064209),(390,11953940565911115702276),(392,1878060425154437188),(393,4685981961959768834121),(394,9408979012007084335266),(397,8449599695888791535749),(398,6936846556150277352340245801615364),(399,1026932878649892996),(400,1026937276964839556),(410,117112150016204),(411,4169401049958750478375),(413,15089999660526313381934),(414,4612194981816908029997),(416,626472924366124013823510945937),(418,1042444044296111928333203742788),(419,1035941177416278150),(420,23386869882630504693017320501066880342888627093637),(424,487302628465916385529830490323858858819628),(427,6653175107998081659942345816719368),(428,2695489),(432,614084758375580238029186572422),(433,572019281995669542),(437,12839492374438441811996),(439,15053020595190753755202),(445,188024743452742),(446,119860593524899),(451,59152937974807478921969944492704645156),(453,188025011920983),(458,69825498677279),(470,4686036006804967137340),(473,2251609938311388875172779078991902),(474,15237582624165011775561),(475,4685981958111276752969),(476,9445872513898733871156),(478,9445881502405955821775),(479,114860570999345522154332230),(482,1139514621251829812),(485,1148536116775346377),(495,1540282755446284295),(500,508960090515578897),(501,631425893449107672498221777097),(502,2271892346101135253292025345753104),(517,4868332964281059952614886513688712),(518,9445872513898734166177),(522,841831266642862133021270769670),(528,77078356169944826304340020),(529,14831755284),(530,9076816019291618295955),(532,279808000370424893023302664236),(538,93095184271600398505517085),(546,495452590235639881),(552,14362878038),(554,15385147560757058314260),(555,8117535783463230349364),(556,2150175606465101724096830399414301),(557,1013428127551529110),(558,1824004582758588422),(569,454903698096013317),(573,4624934147632914851794180778467380),(580,30528513198035832360042501),(581,131951194325124),(582,9335047913376740253780),(583,572017632325574687),(584,53332488618004),(586,15237582624166085664855),(587,11363685274753373151252),(607,9335160511064878801074),(610,1892581),(627,2535563674878206209884790857408543),(629,623989487689483388551901184148),(647,139102583947294),(648,1544778657552711687),(649,2555846082063747991168796903096350),(657,16710631454),(660,8412688192242478899252),(672,138552693194805),(683,1080994217999245484),(685,4611924729000794161160),(691,572013783833526319),(693,53332153065545),(694,1153060607123234868),(698,69825901371479),(699,262474421304599456974683562005),(700,963856087936049173),(701,56630687875110),(702,111234309995293603084910637),(703,1148557007965921332),(704,35737684910100),(705,136352327180317),(706,77380587498732847335899188),(707,292766414929281044),(708,68725181423645),(710,74958012988567528464375868),(713,12684107826),(727,1139542661952872654),(728,631425893449112169500175245474),(731,1932106369059225673),(732,15436906723),(733,348491518001472827187379911062721333469394),(740,3800466178930859647044),(743,13429788193594314162225),(744,61147003104704680988952183158996320300),(745,188022797295635),(747,9445872513899069415476),(749,1139537163924963430),(752,1080994217999302828),(753,1121518367436087446),(754,1585336894333091871),(758,508963389318774831),(764,13503521126143398363182),(765,4612194980717128228937),(766,136353803935839),(768,8117535783463565893684),(771,16644038743),(772,17047683159),(773,1144046262788341966),(774,633902378359595186576185196706),(775,1013428127953821748),(776,69825498578975),(786,71282386854973059356451556845184106514),(787,9445872497405053116589),(788,5192923328738667936553635034046664),(796,572017632325910608),(804,4612194978517433819167),(808,12684009501),(813,76473745681688469708644552),(814,563000536660934709),(815,188033132093527),(817,68723033743380),(829,563003285440045109),(837,9335178524913699397684),(846,14093884491596093415511),(854,1153061708313116862),(855,77380587593325485431103688),(869,21103644606216729521894477578664927260),(871,968391031362986036),(875,1153060607525888052),(878,7859209280796557885492),(880,14647975842557651755029),(881,391859901523525685),(882,4685909887870908629023),(883,1787965337157812228),(884,29058572326),(885,1751958533056086060),(886,1823994134176776196),(887,1842008532686258180),(888,8117526774614707970100),(890,15385147558008749203476),(891,4686035998008270037021),(892,9298276022415903858738),(893,3547445),(895,21763099804354644795244548),(896,4686035991409254170653),(898,3350799),(899,14352044320389790793794),(901,864795044049289269),(904,3449113),(906,3514649),(907,3547417),(910,1008859098793811989),(911,8389042205),(913,3383583),(915,3514655),(916,3547423),(917,508962288934920209),(920,32040297616812779986280454),(921,77380661434346623454306356),(922,85767611654165),(923,2535563670948496279326199803977774),(924,64382863906313925882445969),(925,1783483730447679532),(926,14942340130748496445506),(927,1819512527466643500),(928,1842030525603495980),(929,1878068121400131634),(931,2271810634803806764752605657825289),(932,1080925488924762133),(933,11252991316006586122306),(935,32988906012692),(936,4612100396326377136148),(938,1876169),(939,5071211535724672348083226269925429),(940,84628570837614138747052050),(942,15532635931760547708972),(945,3547447),(949,1148557008301678808),(955,3547457),(958,3252549),(960,572025878327337013),(962,3318087),(963,3318109),(967,3023177),(968,3481929),(969,2941257),(973,14610298737421724516418),(974,37783101282031965672456265),(975,115154243088435036375621705),(976,4612194980716322824221),(977,11437359643463193247748),(978,59157542524970948425197072269330251796),(979,136903559659584),(981,626466576952128180762137075765),(982,38387564200849228897681488),(984,1585335794821365789),(986,3800421139085892550676),(988,117108525670452),(990,5192923325414011220623765154676789),(992,68725986992148),(993,2150173130585465956269840052797468),(994,14020088513049668362285),(995,139104865665236),(997,1540287703248683081),(998,434195),(1003,3514721),(1004,9335174029560744943764),(1007,15385071001765033975876),(1008,3449189),(1009,3481957),(1012,3383655),(1014,3449191),(1018,307042983687519092713074475052),(1024,544758907139085351665345282100),(1028,3481969),(1029,1148554259522642124),(1032,1860053722890649650),(1033,563012082606809148),(1034,6912925703),(1036,702644564997996597),(1037,9335065929974743187604),(1038,1878069770868924493),(1041,4026966045),(1042,58488567378209363114513462012817031212),(1047,62127306473489),(1048,136354073264332),(1056,871594416375427377095636434975),(1058,1585335794821341257),(1059,8523726931),(1065,1860056473481912423),(1067,1031448024424554697),(1070,1148541614467752086),(1089,1477224663142137861),(1091,77077323035185856701276317),(1092,224871670366214),(1096,572025879401078837),(1099,76166901937215307227258953),(1101,1031445275377049801),(1103,9408924968811891458255),(1105,9445872495206566863053),(1106,9445881520549575532763),(1109,9335020892328060756020),(1111,56629748187143),(1113,77380661402831324217852123),(1117,4624924244112600568734388795244597),(1119,5131999341297973902823682334802054),(1123,77380587633869427754893516),(1126,77078171670978891817230471),(1129,229255355711541),(1130,563012082002829357),(1135,633901773527669425848832401556),(1143,68010268698602296885616785),(1149,8486484176836352336015),(1151,77380661380305079072579744),(1152,633901772789732092961577214100),(1153,1711436586065436741),(1154,74357239914028594649202823),(1155,9445881510652762874046),(1156,76473450434700799750308045),(1157,572010484829003836),(1158,148380726276937133354443399985792811409452),(1159,4169401060404647960636),(1160,1148554259388358860),(1161,623991300413729154540505931863),(1162,136902150586440),(1164,138552828133500),(1184,43985364631569),(1185,4990042282019735149658621567631494),(1188,77380144799411771899838671),(1189,959370085729984564),(1190,6308945940),(1193,42540427933789595742189732397735125202),(1195,136349240836228),(1197,62127306448913),(1198,139654687866944),(1199,188022595969055),(1212,762639980793634386975482355762),(1215,1711436585125765173),(1234,138555176222816),(1238,508960090515644436),(1249,14093884498193834369118),(1251,77380661402831324217827543),(1253,1441220607819128877),(1255,1585320400853246025),(1262,8302025743299115630788),(1263,508960090381426708),(1264,210015244755038),(1267,4685909894469320433684),(1268,77077323026176458423279776),(1269,3416421),(1270,34156213174253781957345348),(1271,51682885550100),(1272,51682885550088),(1273,1540284404713701407),(1274,169330495422517),(1275,9408812373322977894598),(1276,3383639),(1277,2810185),(1278,3383607),(1279,311304),(1280,434196),(1281,696373),(1282,9445872513899338244253),(1283,3416445),(1284,3121505),(1288,1720444884832100455),(1289,5192923331759506196561926157836317),(1291,136903559659592),(1292,508963387104182319),(1293,126035018141776923609833493),(1296,154487692648530),(1298,2539643),(1299,210027525693534),(1300,23019380830),(1301,1080981019094589574),(1303,2539573),(1304,1153061709319864540),(1305,14020088513050473668653),(1306,3383679),(1307,1220661),(1310,1000293939306801620495058313269),(1312,38388006967749042118557776),(1313,1387177408264028189),(1314,3800421132488285790237),(1315,1148557009912430812),(1317,1157564209166024768),(1318,1157562001754161216),(1319,1153060609405583580),(1320,6174711861),(1322,1148557007965921468),(1323,43985364615176),(1326,141295700901952),(1327,1148557009174143191),(1328,1148557009912299708),(1330,279805582297442758076450619465),(1332,1585320400450560031),(1336,9076811516241478590662),(1337,995412629462950021),(1339,77380587498748243787415740),(1340,1117003218305491076),(1341,8523409190731657134287),(1342,3416405),(1343,4362567730),(1344,12885721152),(1345,1878030185027371028),(1350,309519165702428384634585227317),(1353,7933005284632488460420),(1354,572024229395677264),(1355,1013427028241260745),(1356,210015244755054),(1357,5172640921850856059621066291093574),(1361,1603340297994674249),(1365,1013427027905683604),(1366,169328347742228),(1367,1724940787072729168),(1370,262470492037476332793191841836),(1372,563003285574426655),(1374,1720444884228038750),(1375,9335025395928627650708),(1376,3416373),(1377,9445872508949925167261),(1378,4362510365),(1379,2793781),(1380,2924885),(1381,1720444884831559719),(1382,7969952819276588228755),(1383,572017632124346416),(1384,3579082728199984545812),(1386,123314603042287727034376258),(1387,9445872502353862172860),(1390,1148557008301629628),(1394,8523538463),(1395,20871389244),(1397,270245118056120340),(1398,3121509),(1399,1391681012522254396),(1400,14020097521897922011165),(1401,7969952819276588228756),(1402,27649384508),(1404,1445724206037172275),(1408,314473646385412919117069566022),(1409,3449161),(1410,3579091732649990455304),(1411,77380144799408472895103136),(1412,3579091728801498013704),(1413,9445881522749001547998),(1414,3137847),(1415,4686036006804967432252),(1419,572025878662783007),(1421,4612235510914415722556),(1422,11990861078954968186946),(1423,16711491636),(1424,4685896368825353805844),(1425,119687825583426245176467500),(1426,572024230268166182),(1427,20804182054),(1430,123314344747336099095494722),(1431,126035128889805807785943060),(1432,3514711),(1433,2810167),(1434,8449622214436684669076),(1435,436900847076171846),(1437,139652204519508),(1440,1585329197751713865),(1441,4612172460519632535612),(1442,563000536660975669),(1444,23689961532),(1446,8412616123095850721344),(1447,136903560536150),(1450,68725181521973),(1451,1585329197751697481),(1453,1148555905367113890),(1454,5172559208745083154613084496306308),(1455,391858252256002086),(1457,15385147566807593812028),(1458,3514697),(1459,114852565098909483380736049),(1463,3375124),(1464,311316),(1465,77379554490087315307241629),(1471,1148557009375371469),(1472,69827377741877),(1473,12101573072442572193860),(1474,37783433354950489835978772),(1477,153936526999559),(1485,34155881083315910609543238),(1487,9408979015304142626978),(1489,34155733486841473700233236),(1491,32644723813294625893433412),(1493,1387155418031472676),(1494,77379554463065167384551569),(1495,43985364631560),(1498,92368641007625),(1500,77380661434359819607441570),(1501,436899746758688776),(1502,1148557009039925468),(1503,12544222866021097775177),(1505,47834259308564),(1506,47834460635156),(1508,50583239802900),(1509,1823994134915096582),(1511,3800443658184346378260),(1513,47834460635189),(1514,35738154598408),(1515,2629652),(1516,4362469396),(1519,50583374045237),(1523,153936527269893),(1525,423386197755600916),(1528,626466576952128180762808254664),(1529,572025878327337020),(1535,436900846740570182),(1538,4169428084752600719433),(1539,102769504914180970155360265),(1540,609131789255712101702833127477),(1541,11806425173860825964604),(1542,7084252354570109820981),(1543,47834460635174),(1545,2629670),(1546,4362469414),(1548,13577312605486161862673),(1551,6936696433976968110220),(1554,2924825),(1555,15385071001762416197637),(1556,12618144960200697258015),(1557,1860047126156468294),(1558,12101573059248230899720),(1560,24093122670),(1561,3137895),(1562,954873083440439365),(1566,423388948346871828),(1567,360328107061837832),(1568,1031448570488528965),(1569,50583239688212),(1570,9445881510652360188111),(1571,8855473099851636269140),(1574,1787969188669833225),(1575,77379554463064067738771616),(1576,77380587521266241387438240),(1578,1139516821281816738),(1579,4686022494356817879087),(1581,77380144799408473029337248),(1587,8855401035659521876039),(1588,1477242805083996177),(1589,21542658055),(1591,77077913344508114605678737),(1593,633901771608636008054615343112),(1594,72846082459336082153635976),(1596,1153060608666992763),(1597,252565763055637102945328340998),(1600,77077913330993465621053602),(1601,1130533264211607716),(1602,77380587570812985120686244),(1603,15384967400829514850324),(1604,631425893818038048723517841570),(1606,633901773380059439514267467926),(1607,1585320401323122719),(1608,1022615853111144956079414894662),(1611,69825498669141),(1612,2539539),(1613,1531277205727518788),(1614,1585336894333083733),(1616,175930249584693),(1617,1585320401255964703),(1618,18791178259),(1619,1080994217999442092),(1620,77380144799410672321093833),(1621,2539603),(1622,6174711828),(1623,307041168527758110209454997532),(1624,207993875794555023565875363844),(1628,9445881522749269713084),(1629,9408812373322977894601),(1632,37783101282028116576313361),(1634,11363649242107861958661),(1635,18791178293),(1636,13208440776058035019846),(1637,886440029462153668466744107109),(1638,114859316620751259287593005),(1639,1720545490481061935),(1640,12101528027100852330564),(1641,911201249575474210252209897552),(1643,1585329197751640141),(1644,1783521666820161580),(1645,136347965464671),(1646,238050575900698),(1648,27717001310),(1649,23690469470),(1650,13134644792563942072388),(1652,1585335794821406800),(1654,8389140539),(1656,1711436584253612092),(1657,990910129817329812),(1659,1711436584052031547),(1661,1720444884831576111),(1663,307042983687519092713074475057),(1664,1148557009375387855),(1666,9408979020803647135934),(1667,20804149295),(1668,1265580220942393389),(1671,1612345298225864751),(1672,13209454080476299665487),(1673,1603340847884836932),(1675,20605184100368234123130393486312914948),(1678,2535563671855448907461402672087084),(1679,3431418694817707868166),(1681,990910129817288852),(1685,4685981958111746572358),(1687,175930249584699),(1691,210015244632123),(1692,69823657410009289765077124),(1694,8043748802220925706402),(1695,2271899778577775274351287710793772),(1697,1153060606586691772),(1700,4362567700),(1701,15089945617330784911409),(1703,176480140083294),(1708,77078097798434753949089938),(1709,9076798002144061571218),(1711,564566552341255224669725327508),(1712,2941239),(1713,24092491814),(1714,563003284097826845),(1715,563017030878896188),(1716,122408425186410819356295234),(1717,572010485298929693),(1718,1121517267924459668),(1719,633902378470275652120437309614),(1722,1540287703248609299),(1723,13577366650332836921392),(1727,6510256157),(1733,3383346),(1734,18791079953),(1736,1711436585126076507),(1737,51682885672980),(1738,75264524615086170844102863),(1739,633902378359595187678180262094),(1742,227055661408287),(1743,4624924243810295344893577338617988),(1745,9187478468785342161058),(1747,1139547610023682263),(1748,18791079943),(1749,175926222905361),(1751,92369446412309),(1753,1067478469435760772),(1754,812187196989031197201966637124),(1755,9445881510652964200638),(1756,77078356084376432981581986),(1758,51509735027119074660946957828498800644),(1759,108210962383546307593183300),(1760,27716730967),(1761,1585320400517718047),(1762,1148538315999994054),(1763,122601385664532),(1765,14020088513050138124341),(1766,131405062922374),(1768,633902378359608698477062373582),(1769,12987016787982040137801),(1771,9445746393866841956512),(1772,572017632392921147),(1773,77078356160951921304895650),(1776,1540287703718486089),(1778,188024743510103),(1780,436900847076171858),(1784,37783101282034714921214012),(1785,13577312604388260847633),(1787,4169428084752130842655),(1788,4990042280206309504225034221305990),(1789,13208364209366475923529),(1790,13208377720165357969481),(1794,4612122919274464075836),(1796,9076770979996407218326),(1799,1148557007496159389),(1800,307042983687519092713074475045),(1802,1585336894332993567),(1806,38387896287284599861264464),(1809,129661205255272507137081364),(1811,9445872506202488479932),(1812,10551960999658220937245),(1814,5704745013),(1816,13134568225872584286281),(1817,12544240884268099248148),(1818,1603340847884836900),(1819,68725987041367),(1820,4612194978516762697788),(1822,77380144799411771899814089),(1823,2302005),(1826,1139528917520589001),(1827,169328817643540),(1828,2531348),(1830,990910679573217413),(1832,9335133486711153532949),(1833,15385147558008279416877),(1835,53332018757661),(1836,1130525566757953671),(1839,175930249584669),(1842,13134536697925339783204),(1843,12684107796),(1844,68010268680581851062206621),(1845,18790916125),(1846,3547189),(1847,2809909),(1849,348491185126489652519546851395752086183989),(1851,4612172460519632625751),(1854,37783101282034714921213988),(1855,1540401503775940681),(1856,572024229797994543),(1860,9445881516150320775343),(1861,77380144799411771899830473),(1862,8117540287063193264261),(1863,13134590742771008118852),(1864,9335137992517186986129),(1865,13134590742770001485897),(1867,1117016417478811854),(1868,1148538315932745878),(1869,9445881510652964102334),(1870,9445746396616225054880),(1871,131957302001805),(1872,5192923328738667936553635033972896),(1873,9445872506201683009693),(1874,9445872513898264404125),(1877,9335178530960543547549),(1878,1139528367697264668),(1880,33551454927356013437829124),(1881,139652338819167),(1882,9076770979996205965462),(1883,136903425425472),(1884,1139534415615606868),(1886,77380144799410671918325920),(1887,9335174015816043831444),(1888,68723839246365),(1889,972894631593811989),(1890,9335178530961348853917),(1891,77380144799411770892746909),(1893,1139534415213011140),(1896,1139534415213011077),(1900,2576128491667288936085707345477676),(1901,633901772974213054940499288148),(1902,1022438075987951764),(1903,193520556818509),(1906,30830043577577798159613956),(1907,2515281262251981731506388558430236),(1908,1319590975911280644),(1910,3547174),(1911,175929444278289),(1912,77380144655278989489971345),(1913,12987079838376689000521),(1916,116558701961237),(1917,4503229787095005882048728666259588),(1918,1121517267924459716),(1920,119687567288493311217205314),(1925,1720444885033427047),(1926,9408911458013143376062),(1928,309519165997544756919495245870),(1929,279807395833728110513388732462),(1930,1387177409069359124),(1931,12101528030949210136644),(1933,77379554490085665703985309),(1934,126035128889805807785943100),(1935,262474421489161483201370275844),(1936,1315079681447600149),(1937,3383349),(1938,563009331411779635),(1939,14906410425567597305909),(1940,15089914069593136472110),(1941,20771337592410081520240230993746149422),(1943,9335137989766461898914),(1944,18791178269),(1945,4362567733),(1946,69826371133527),(1948,572025879736934453),(1949,68726725025852),(1950,1616862093603905639),(1958,13577312604386918735920),(1959,1585329197751574557),(1961,1612356293946564646),(1962,7969898772232433369169),(1963,13577312588992682000429),(1964,193528878342224),(1965,1148557008301646014),(1967,1010193228122389529720215117890),(1968,4686035992508765798431),(1969,13577312604387119996945),(1970,67132261031769992436841700808414363654),(1971,1711436585125814331),(1972,1481746407194722384),(1974,1657386792527716423),(1977,1711436585126035507),(1978,17614238573113873849913672600012554271),(1979,9408979015306290380975),(1980,1441203012411564053),(1983,3800484193329906098249),(1984,1080925489730412631),(1985,119860593524904),(1987,14020088505352482988085),(1988,4685981962509524647985),(1994,1603338098971279396),(1996,1153061707239112815),(1997,2539579),(2001,434205),(2002,1788082988593463314),(2004,1842126184927273026),(2005,67704531880377345194516553),(2006,1842018981268070406),(2008,1720444884832100399),(2009,15237582624166085582921),(2011,462804624196584106184806590227570263031828),(2013,1477231810236194886),(2014,136349911523349),(2015,136345952182359),(2016,136354475008087),(2018,136347965448279),(2019,1139547060267884750),(2020,463918595878305799),(2022,1117016417277452433),(2023,1720444884228038707),(2028,4169459615997507649616),(2030,900773258164101192),(2031,3468379734762661847060),(2032,5192925800084979504328948749828302),(2033,3023169),(2035,14020097521898996146268),(2044,508963389251969103),(2046,1612350795918622767),(2048,13577312605485356417069),(2050,423386198091145245),(2052,2891796),(2054,9408979015305954599074),(2055,136352864796681),(2056,66498779238544706290983045),(2057,9408852906269715611783),(2058,1139547059999383758),(2059,4549872033103966266778950729439387015143039042),(2060,1139534415614607388),(2061,1026935627428962436),(2062,1387141674538803220),(2064,170982581944414),(2065,1031444175731146949),(2067,51682885574663),(2069,572004986129915935),(2072,51679127052307),(2074,572024230267854908),(2078,9445872500154771898583),(2080,572025878327336989),(2081,77379554490089514330611913),(2084,626473528386311963368935227592),(2085,626472622134718654160500687036),(2087,53332488675359),(2091,1842008535035191302),(2093,13134568224772870938629),(2095,2150098845719558013830938960642052),(2096,12101392913610580230149),(2098,792366253861023416916715479046),(2099,1860157077319245897),(2100,141304224686144),(2101,594280739471172763566899650624),(2102,609133602681357510002217107588),(2104,33853833920188962826453008),(2105,172884213875458018691234231915361341915180),(2106,4685981958111478079561),(2108,37783470270965980770877486),(2109,61146779985817524438604509915531132972),(2113,4686036006804967432262),(2116,1531274456545263635)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c0008daf11c5 0x1162568ba28053 0xbc001801b0b55 0x30d462188e28037) (w 0x1c600188e90002 0x38c46df8cff05a5 0x27ac3f487910eea 0x1c3c38687130e2a)) (q (w 0x1554639810504fa 0x175473386968233 0x10242a385191f06 0x236c46e8119176a) (w 0x30d44708613021a 0x129424d800311d2 0x12e447a86d3096e 0x217c00088e300e2))) (q (q (w 0x37c233801b0046 0xbc47580bd11ca 0x8c00088e31b5e 0x1fd4651888080e3) (w 0x1f447188e65039e 0x1ebc53e83d90fc6 0x17240148e3315a2 0x239c07584ad0cfa)) (q (w 0x23744708c3500e2 0x8c42f800111c6 0x23a401788eb0aaa 0x168400d86130006) (w 0x34c3d240018036 0x1adc3b581308007 0x23ca00dc4650a36 0x180c02540018002)))) (q (q (q (w 0x6c52f83eb09b2 0x16844ec401b8056 0x54007906c8047 0x3404484801906fa) (w 0x101401186570a36 0x8e3688465207a 0x2764014c26f0219 0x8c00d80718696)) (q (w 0x6e3688465207a 0x135456e82dd13d1 0x184c3b5805b11c6 0xd2c137891508e2) (w 0x107c1a482f28047 0x2aac54b823d0c7e 0x1dac16288311146 0x383c2bf900d18aa))) (q (q (w 0x233c26a8add08d6 0x2f633886d10f8e 0x2f4011807b169d 0x114a00dc01b00e2) (w 0x1a5c31d86450a7a 0x165400040238d22 0x12404c81fa80e3 0x19d403681c300aa)) (q (w 0xb7416f82d90d26 0x69409e815b0da2 0x13641cb862706ce 0x1b442328c5107f2) (w 0x6c34c83710c16 0x1a8202ac0710baa 0x19944d88ccb1866 0x175409785d90036))))) (q (q (q (q (w 0x151c02a84ed0592 0x1b441fc846509b2 0x332a036c34b04de 0x8b44d882551ac2) (w 0x6c137806d0d16 0xd2c2ea812f0bb2 0x402a84d90592 0x119481e807880ab)) (q (w 0x69403a406d8da2 0xc4190801106ce 0xfbc19c86d1175a 0x1e6015846500da) (w 0x167c03a856906cd 0x2c01880790022 0xce41f7845b175a 0x1194368805500da))) (q (q (w 0x375c16e80228023 0x4423286d10672 0x314416e86968047 0x44011806d09b2) (w 0x1f1a008c6d108ca 0x8e1a580110052 0x3a0470e83e10215 0x21e442a89bb0572)) (q (w 0x71409089c5112a 0x1471385bd0bc2 0x9bc12d822d0036 0x5641e084ed0746) (w 0xd2c0978e9d02b6 0x169446386650592 0x1b441b89043078e 0xa6011846b09aa)))) (q (q (q (w 0x31540fd818b15d5 0x834014827d05ae 0x237c46380c30cea 0x3a741b8825b045a) (w 0x169409e846b0792 0x8c26a9043078e 0x1ef2014c59f0da2 0x3f82018c46b10ae)) (q (w 0x1354368830900b6 0x19cc206405588d6 0x15471e8ebd0a56 0x1a6436880290062) (w 0x8c26a80110036 0x1032008c00104b6 0x3a7451b843b0c8a 0x280200dc6d109aa))) (q (q (w 0x6c236802384ce 0xc630489948053 0x11b422f80291c1e 0x37844ca401b8036) (w 0x984000402992de 0x1b6501898280ab 0x238200dc0550036 0x202c7444035806a)) (q (w 0x233c36882c316fe 0x1f1c4678f2f0c12 0x3ae40cc800104c2 0x1d6228801b00f6) (w 0x323203cc5151061 0x228c2ea862b1b9a 0x854418823d1032 0x3cbc81e881b0562)))))) (q (q (q (q (q (w 0x3b4420d845f0362 0x1b444678fc700da 0x1d603a801b0022 0x1d404cc5a30001) (w 0x25ac55189aa80eb 0x29dc2368030817b 0x1b4426a8add1a86 0xb743de8ea081d7)) (q (w 0x1d3a085c6d108da 0x9f4086c22d04ce 0xdd4075810b0562 0x3ae008801b00ea) (w 0x12c3398ea50045 0x1d4368801b01d6 0x1ef43d540eb80aa 0x1b44075845f207a))) (q (q (w 0x16aa075c01b0022 0xbc13082dd15ae 0x4403684d90da2 0x37c036410b80ea) (w 0x6c008810b0096 0x3ac036410b80ea 0x2c1a38c8c8233 0xe3464281d90012)) (q (w 0x136409a85d90aa2 0x369c130804b0b56 0x1b4408c802f08ce 0x42c03a801b0022) (w 0x1ec228407581d6 0x193c648410b80ea 0x1f1c4c3870d0ce2 0x3ab42878ae51cd6)))) (q (q (q (w 0x2c419486d10562 0x42c4ba801112c2 0x260a008c07501d6 0x4459d80b194c2) (w 0x1d40858eb912ea 0x4612d801b01d6 0x417a00dc5d90095 0x2f646a4803b1a0e)) (q (w 0x252c37880c312ae 0x5c401382f70b0a 0x95431a855f0aba 0x1a4c32280051932) (w 0xee2b68879138a 0xb4467d805f0309 0x20ec07f8103059e 0x27f43b187150eda))) (q (q (w 0x61203ac0050ec2 0xb4407f8da9199e 0x1ddc38b8a35059e 0xec00287e70fba) (w 0x26c44ec887900ea 0x19942b689c5125a 0x389c56e85bd0d26 0x1f1c58f801109aa)) (q (w 0x74758403b963e 0x202412c8c99202e 0x28d41da8fb30e22 0x1dcc635888913fa) (w 0x1d6002876d0ee2 0xec36486b70061 0x274403a82ce8077 0x271449689b113b2))))) (q (q (q (q (w 0x3ae58f87c680eb 0x26ea085cb1f13a1 0x2dfc4058f771cfe 0x17e208cc9f913fa) (w 0x33841778e7f0a0e 0xf140f1811913b2 0x42c13e8b1f119e 0x1ffc07589f913fa)) (q (w 0x31ac38880ff1796 0x14167876d0ee2 0x2c7c43c40eb84fa 0xa542768f768217) (w 0x1c44833801d1376 0x1db43b889fd13f2 0x80c4f582cf138a 0x2c7c4e289b100ea))) (q (q (w 0xf140f186130022 0x42c0758613027a 0xee01d82b704fa 0x4401d8b1f1259) (w 0xec58f89948077 0x151c27689ee8077 0xca446f86290186 0xbc36489250b46)) (q (w 0x24b448f84d508da 0x27ba03ac34b030e 0x21ca075c4ed0652 0x13b407580b91fbe) (w 0x237c31480c30a8e 0xbc364846d0b46 0x3cca075c4d50696 0x46656e810b84fa)))) (q (q (q (w 0xaf2075c0eb0c12 0x68c4cc8add0272 0x168c4c987d91d42 0x1b24236898d0cb6) (w 0x3ac4c58995005e 0x1d401d834b09aa 0x9f405840eb8022 0x40648158f33130e)) (q (w 0x1ec1948a45111a 0x2c450189748163 0x3ac3e3802f0bb6 0xee01d801100ea) (w 0x29dc3498d432091 0xec000407589aa 0x17a422283b68077 0x35bc38586928163))) (q (q (w 0x329c34940eb8ce2 0x2b2c59341218d22 0x255a098c9fd146a 0x4d6000806f00d2) (w 0x209dc1810001 0x1194477414f8b32 0x20945348f7482bf 0x5ce2c7800082df)) (q (w 0xbc4eb84ab00cd 0x1ec4cc41758ae2 0x18dc5e4407b930e 0x61e58f80008303) (w 0x2ba0c5c5a70001 0x2be11680990b26 0x2bc28e8b411311 0x258c04c899309da))))))) (q (q (q (q (q (q (w 0x28bc3b087d70316 0x135421a886c815f 0x126c5ab898909ba 0x2b043eb80af0246) (w 0x22dc517875b0ec2 0x62c4b180991326 0x2be0008b1f0f4e 0xc4a0c9caaf0d3d)) (q (w 0x17a450b89991d66 0x2bc017898d1332 0x26640d480991326 0x285c5a78187015e) (w 0x2644c9802f131a 0x65e1f38f62815f 0x22ca0d1c7291075 0x6a632b8c81120e))) (q (q (w 0x20bfc17f0001 0x60c00041bd8b3a 0x7067d5899c8307 0x254c34741c5805e) (w 0x73e22a87d0838f 0x106c72288bf1a79 0xb0c17141d1867e 0x12cc58d41d58d86)) (q (w 0x186c429880283af 0x7662f483e30b7e 0x26fa0eed021145d 0x276c4ea89b319ca) (w 0x7c63388cb883bf 0x7d628f85210095 0x122a0fdc4e30919 0x8564ab820d8132)))) (q (q (q (w 0x233a0a2ccf10289 0x138c480420d841a 0x13e027809a842f 0x83202dc40500b5) (w 0x1af44524017802e 0x83632b89c68137 0x313a10fc6c111fd 0x19540e6425d88d6)) (q (w 0x4ae32b812a839b 0x89a0ddc4db0375 0x11940c642278806 0x23626e808c831b) (w 0x3222130c02f1ba1 0x2ae40df42638ce2 0x9a62fa8c5684cf 0x31ea05ac0b70169))) (q (q (w 0x16b469f40b785d2 0x8c6173823084df 0x6b2012c2e70049 0x37412241ad82ae) (w 0x6a616181a881bb 0x6ca122c49f1ced 0x72c48641b38056 0x65601581948397)) (q (w 0x286a07cc63b01f1 0x15547bf8e310cfe 0x156405e80010212 0x27ac7ca87b50696) (w 0x6fc20887cb0f6e 0x86400040bd85fe 0x86610d80008213 0x210dc2210001))))) (q (q (q (q (w 0x89400042218446 0x84610880008447 0x2107c20f0001 0x1a4000406f80de) (w 0x6960d2800080d3 0x20d0c1a10001 0x127c6474001833e 0x88c0ab8c74833f)) (q (w 0x40400f82488447 0xa4c0c4401f81aa 0x89643c8fbd0313 0x9de22e90890dd9) (w 0xa9e1468f25048d 0x89203cc51900f1 0x24a112c8790972 0x106c4ee40438086))) (q (q (w 0xaa60dc89d68127 0x1832125ce490495 0x9cc6fd89d90bce 0x30c55642b5919e) (w 0x265415a87f30df6 0xaf62a986430c7a 0x276415fcfc5076d 0xb164dd86c50583)) (q (w 0xb3642a900f1859 0x20c43c900f0ab5 0x30c4eb82bd010a 0x24c3218edd0d1e) (w 0x11ac4b784d3062e 0x11b41cf814f13a2 0x2140d0856e810b 0x11b41cf83171376)))) (q (q (q (w 0x53c15f89d0810b 0x2654235896f1376 0x276426983170126 0x21623680850d8a) (w 0x215480783e7187d 0x20e061896f0106 0xa20d0c2cd12dd 0x6840ad854d09da)) (q (w 0xad43f88b651662 0x154c76e8083058a 0x5c42b78c830c7a 0xe4c0a789d1010a) (w 0x26544dd8329073e 0x25bc26983170126 0x21e2041c46d08d6 0x30c07180858cc6))) (q (q (w 0x8544eb841f087e 0xe8403780690bb2 0x56c10d84010156 0x38e23684d3062e) (w 0x13b42f382c31e19 0x30a42268c2b13b2 0x22544fc8329119e 0x276215ec9bb056b)) (q (w 0x18f42a98d9704e6 0x15bc64185450a7e 0xaf42ee813b0742 0x184c0d0878b0fd2) (w 0x25bc4dd832906e2 0xe84041825a8277 0x4ea041c31709a6 0xdd40418fcd0726)))))) (q (q (q (q (q (w 0x134c18b8093132a 0x11b40a789d108d6 0x68415a878a8107 0x4ee4b789bb0652) (w 0x85420f80e5087d 0x38c055806f00d2 0x177409d815b0436 0x20c1c885d902ce)) (q (w 0x2654235814f13a2 0x11b426983170126 0x20e27689f080d3 0x21540d0835902d9) (w 0x92c06888790102 0xca40b88183051a 0xdec5b340e392de 0x1c3450389f91856))) (q (q (w 0x2f5c16980ff0e1e 0x21e414980c30652 0x30c18588550102 0xca4071856f1dba) (w 0x11ac4b789951376 0x24c0a789d1125a 0x275c03484d3062e 0x403c5d740e388da)) (q (w 0x4ee4b783cf1f9a 0xe840718bbd0581 0xca40a789d10276 0x24c4ca896f1376) (w 0x11ac23684d3062e 0x1d8c83340e386ea 0x21e209dc82d1042 0x56e4eb892d1cbe)))) (q (q (q (w 0xaba070c5eb01c1 0x1df46268105019e 0x20246ba80e10f36 0x1dcc4fc8b030e22) (w 0x15640ad876d0ee2 0x21e41948955138a 0xa4c09d868d094e 0x4ee4eb892d10f2)) (q (w 0x192c128827d1e75 0x372c0c187b9087e 0x27e432f415b8cd2 0x24c4ca815b1042) (w 0x4184157415b88da 0x1e6c3be8c4d020a 0x2c0c4048d7501c2 0x209c414871713f2))) (q (q (w 0x5b6194882d1042 0x1e6c3bf83d30041 0x18c02f8c4d0dde 0x9f43dc81488043) (w 0x1f0c0b8c68d1f0e 0x55c010835d07a6 0x2714213852d0342 0x8608f896f12aa)) (q (w 0x21543e1815702e1 0x109c296819701c2 0x5c608f8955138a 0x27e45818d750041) (w 0x5b40b88803100e 0x1564213813b02b6 0x26541948955138a 0x24b4235896f0126))))) (q (q (q (q (w 0x17640b3846d13ae 0x26ec1bf80e30b7a 0xc5c236814f13a2 0x86262806909a6) (w 0x11e0558047014d 0x12f410485c51e99 0x1d0437587c90e8a 0x24e263804a80d3)) (q (w 0x2d72053ca731d19 0xf2c0538dc5099e 0x38e02a89208157 0x4ee4d181870372) (w 0x38220adc41b0b75 0x393440c41679bf2 0x5c6149870082db 0x34aa0cbcfe31831))) (q (q (w 0x38242f1832309da 0x106c0b341a18ca6 0x15e02b8c0882cf 0x126024804d1c11) (w 0x3132026c2872039 0xe3c0f7424b9aea 0x17540f8868f078a 0x13445dc41ef8ce2)) (q (w 0x5a139c6570a3e 0x3842006c00d0026 0x15547188f951b7e 0x147c00d8a308027) (w 0x5e6dc82630b5e 0x1a4c1cb82a30ead 0x19c42bf88c71462 0xa8e0e685b08037)))) (q (q (q (w 0x3c00a80190429 0x5626c84c9001f 0x38c200cc5191291 0x64420a42af93d6) (w 0x146c8098942856b 0x117c62242bd8cae 0x181408481c2857f 0x1aac35682e30cf2)) (q (w 0x1ab41e182bc8213 0x146c20d845f14e2 0x10ec09b80928583 0x36dc02540938dba) (w 0x56476341379d36 0xb36583800e858b 0xb5e1b781911f59 0x117c62d81690599))) (q (q (w 0x152c263805a82d3 0xb7628e800e859b 0xb3623582cd0a9d 0xb3428e8517001d) (w 0x1bb4793425d84ba 0xb7e6a5836e859b 0x3ca41b742e385a2 0xbce0e48f5685d3)) (q (w 0x2a404080970095 0xfd40254097808e 0x3c4204bc0970802 0x175400743039bfa) (w 0x5600a8bb88613 0x127c257868320f5 0x9cc01f800e8617 0x195c33886b51a02)))))))) (q (q (q (q (q (q (q (w 0x9ce1eb8dc2807f 0x54c0a584f3021d 0xc861828e8e8633 0x136c2658077001d) (w 0x1b047458465001a 0x19c42eb40778a36 0xce628f800e8667 0x36e410681f1001d)) (q (w 0x3a19fc13d0d72 0x934274434387fe 0x98c80681f10a3e 0x1ae40e6800d173e) (w 0x19dc08880f2839b 0x284025814900de 0x12e02c840100fe 0x1ad40f780f5001d))) (q (q (w 0x1adc00a40599a02 0x10a42e840158a36 0x2862ec8bbc80df 0x5ba079c6b70665) (w 0x73419f40f5908a 0x34040f783388223 0x73632b86b51a0a 0x1d1a0f8c28719ed)) (q (w 0x744229424d80ca 0x106c32b8e4503ea 0xc2a09ec461027a 0x34bc17141d19012) (w 0xb8e0aa840a84c7 0xa8e00686b90545 0x404c5388a7b0125 0x3420d865708be)))) (q (q (q (w 0x2a4c5668d3c8127 0xf2c23080a70156 0x3a418d4333801a 0x53c00588ba81d3) (w 0x106c15e889f09ae 0x5cc22f885d0056 0xc560068314857b 0x6a18dc6c516e5)) (q (w 0x1ae415180170b72 0x106c32b8b7f09be 0xa34606401b801a 0x8be11785868547) (w 0x1dd438887d71081 0x17bc18943398ee2 0x1c5c663433f89f6 0xb7c5ec43478fb6))) (q (q (w 0x12221a4c0d9045e 0x7943744307860e 0x17dc3518acf1076 0x17cc31c434f89f6) (w 0x4a1a9c4fb07a2 0x1d4c3c687eb0fc6 0x4e17f8247190e 0x195c6ed8b7f1221)) (q (w 0xae444a4359801a 0x8b4278848306b7 0xa24818824c86cb 0x33450086e5160a) (w 0x3ca45a4428989fe 0xf441a787c90a6e 0xd3e77384c309f6 0x123c37281e90511))))) (q (q (q (q (w 0xd3c1c283d9112a 0x271408f867d06ca 0xd644ec861312aa 0x280c4c1896f0936) (w 0xd3e30888948513 0x3c9a144c0370511 0x225413987db0eee 0x19f477384c30f0e)) (q (w 0x27444aa89c5023e 0xb321b2ca030512 0x28044fe80c70eda 0x17c031822d04aa) (w 0x27444aa89c514ae 0xd941c2813d12de 0x276409e896f07c6 0xa244e88a031306))) (q (q (w 0xd9673687da859b 0x27444b783e30a6e 0x11f44ec8983027a 0xb361448a03059a) (w 0x17a44b78cdb0625 0x1e141a243139376 0x33470a8a3d0fa6 0xe1444a83e309fe)) (q (w 0x47c221833f1dce 0x15c44b78955138a 0x280c33e89d10626 0x2a52066c2cd0512) (w 0xf8c06684f10cda 0xb3414489d112de 0x396427681dc819b 0x118417281c70cca)))) (q (q (q (w 0xb964e8841b0472 0xb3434c86df019a 0xb2424d89830512 0x264066ca030a5a) (w 0x25841f182d48513 0x13b413e818b1302 0x344c3812314c2 0x311c247888c859b)) (q (w 0x334144802f059a 0x35b2144c49b1406 0x123c44542d5946e 0xa22189c9690bd2) (w 0x33624d80cd05aa 0x334144cac510f1 0x48c28f830885ab 0xc260068d01148e))) (q (q (w 0x21ac1458ef91a91 0xaea1a2ca03067f 0x1acc0fa80eb0bbe 0xbc523812314c2) (w 0xd12075c00d0ca6 0xc2407542bb819a 0x3c2dc80b481d7 0x3ad4722889b016b)) (q (w 0x206411e80ef02ce 0x118c6b68e4d0836 0x194c15d83458836 0x126c06682d5005e) (w 0x352215dc2a9019b 0x1f5c534879b0dc2 0x32843b887750e22 0x2bcc41842d5851a)))))) (q (q (q (q (q (w 0x233465d80ab06c2 0xd86006841b08c2 0xbc624d82f11ad9 0xbc44b889ad13a5) (w 0x35b427680c30316 0xbc6006849b1b46 0x15021b8c7771941 0xaec06681b905e2)) (q (w 0xfa066c2bb0132 0x28140fa403f801a 0x3433881230d66 0x106c33886b3038e) (w 0xf5c1a442bb88c6 0x194c017834485e3 0xd2605c899c868b 0x6821b9c1b31335))) (q (q (w 0x269c4d085e900ae 0xaec0de81b306e6 0x106c2318d6d1456 0x15e01783490ca6) (w 0x260462381971ddd 0x261c28d8122832f 0x212c0c58961032e 0x25dc23386c91db6)) (q (w 0x264006802f00ae 0x37a02bc0cd0936 0x65e1a186d31952 0x2c820d0c13b1349) (w 0xa9a1a1c4ed051a 0x77c2df87e70df6 0x408c1a189d51366 0x68428c85150a36)))) (q (q (q (w 0x3bf46b682f70186 0x344d2802f1b46 0x77e14683ac8343 0x16c1de80f904c1) (w 0x1af404d851b0a8e 0x119c0ef898700b7 0x684033898112ee 0x15c4d28099005e)) (q (w 0x1bb202bc0cd0936 0x20ec7b287631932 0x159c55e81910e9a 0x8b41b18f2301ba) (w 0x1e1c26040dd8aaa 0x1d343ee8f650642 0xd8c7918191031e 0x280c02b40f98aaa))) (q (q (w 0x6866a782ce80af 0x28d456084970229 0xb3c117876d0ede 0x25443a488931122) (w 0x16a08acf39051a 0xcfa02dc467005e 0x2d20efc9a5068a 0x59c75a889b061e)) (q (w 0x393411e881901de 0x106c77e84631ada 0x21aa05ac653005e 0x3be05a81df1d82) (w 0x59e39a858110dd 0x16c2a38d95032d 0x16e23386bd0a36 0x12dc145822d0025))))) (q (q (q (q (w 0x21dc4d7896d094a 0x3e2009c0051372 0x21d443880dd08fa 0x4c2c0800510e6) (w 0x160443e40138e6a 0x2640de818b0026 0x59c02d8735005e 0x26408a40138936)) (q (w 0x12e425a887310fa 0x3bc0b3805b0026 0x15c01780cd0936 0x1b3409c81688027) (w 0x1b2a02bc1610362 0x225444881a10712 0x199c1468955138a 0x3c8c3b68f2681bb))) (q (q (w 0x15c1b589d10f0e 0x260c08f89c50cfa 0x15e00980cd1346 0x275c066811f01b9) (w 0x10ea02bc01300ae 0x276480982bd1456 0x260c20d845f00ae 0x4c06689a30936)) (q (w 0x25c03e821480af 0x15a01cc1570072 0x6400740579406 0x25e36682cb207a) (w 0xa22066c16d0875 0x24ba009c01300ae 0x15e48e89210956 0x24942f4848f1109)))) (q (q (q (w 0x15401789211256 0x64a06ec0990026 0xa5c55a40ef8bd2 0x2572026ce47009a) (w 0x38b448e40f98612 0x3ac53082bb04fa 0x126c02a80f91262 0xc4438740eb8026)) (q (w 0x248c04780ff0d06 0x148417b80c32046 0x368c77e8d6d0a3e 0x24c4497892500ae) (w 0x15e006802f0936 0x3fc14381d10e25 0x15402b40f9811e 0x15e06e801301d6))) (q (q (w 0x199444a84ff03b9 0x376009892d1d4a 0x25bc1f183651c29 0xa72075c89513a2) (w 0x7742f88ac10cde 0x8b4517848f0eb6 0x13fc0758cf30186 0x19f44e2849b112a)) (q (w 0x37483489d1023e 0xc3206ec0131346 0x4941234027804e 0x28bc3ad82b91582) (w 0x13fc075c0d1045a 0x37443c89a3112a 0x6c46340dd80ae 0x29743388359002e))))))) (q (q (q (q (q (q (w 0x24b424d80dd13b2 0x3433e80570026 0x225200bc05700da 0x5c00dc9d7162e) (w 0x2c2206ec0571346 0x4564b78855201e 0x40420b3c4611d19 0x403c82b815504fe)) (q (w 0xbf41918baf00be 0xdbc1a589550016 0x25544e284ed09fa 0x27440b3896f07c6) (w 0x27408a416d912a 0x2ad43a28f6d0412 0x35dc0f481e70dd6 0x27ac503880912fe))) (q (q (w 0x3f6429b87d10faa 0x2714009892d02da 0x276424f84af12aa 0xf8c4d885bf01ba) (w 0x3a40b3896f13a2 0x12ac4c184b310f2 0x15c4d1801713ae 0x354124409d8936)) (q (w 0x295c560830d004e 0x9e5f380630e1e 0xa5c387817b1505 0x17c82b808f01fe) (w 0x8b4013830d14ae 0x1dec2ac89d712aa 0x1cf41b787070e5e 0x22544aa89c509fa)))) (q (q (q (w 0x9e4d189d107c6 0x126404581070299 0x244441882e30cee 0x348c1b783170746) (w 0x17c061821b20ae 0x40c07f885500ba 0x1f6c38b87291b1a 0x25544e280270a6e)) (q (w 0x22544c1841b10f2 0x268c4e883e30696 0x186c0f4816e804f 0x1f6c666897f1aee) (w 0x1c5c5608a071012 0x16fc1f1870f0e26 0x5344bf810e81d3 0x1f440458729140e))) (q (q (w 0x13f413982e30fb6 0x1c1b7871b0746 0x17c063821b20ae 0x40c07f885500ba) (w 0x16fc23980e91b1a 0x27141a580271362 0x275c4e8887912aa 0x1e44a822d1346)) (q (w 0xcf41b383cf01f1 0xc3c4dd8a790186 0x20c403882db15e6 0xccc1e580ab1362) (w 0x1c4b7823908c2 0x127c25789550936 0x3744ec809d13a2 0x12ac4c184b310f2))))) (q (q (q (q (w 0x24b44d1801713ae 0x1e00680570026 0x9e1b790571401 0x84c418804f1d31) (w 0x55411380531de2 0x2ebc02e8065201e 0x9c1d183d1064e 0x2714156822d115e)) (q (w 0x25bc11086c312aa 0x403a04ec1731376 0x2eba074c05d044e 0x22bc013832707a2) (w 0x320448880e9045a 0x12bc4aa89c5013a 0x21e41b0896f093e 0x275c25589830966))) (q (q (w 0x26ec24d89a3002e 0x3744ec800702e6 0x3402b8013125a 0x5e79c89ba800f) (w 0x126c72680cd1a72 0x12e44c1845f0836 0x24b400889d710f2 0x15e00680070026)) (q (w 0x27628a85190335 0x15c27680eb1129 0x5a02bc9d110f2 0x10ec51580bf0cb2) (w 0x5e22f841b13a2 0x24b400889d70936 0x13b45c040bf8026 0x444eb80bf01bb)))) (q (q (q (w 0x13205fc013125a 0x1d8c560883b1f62 0x2e04517850d0eb6 0x25544e288950cce) (w 0x12d425180d913a2 0x275c4ec80bf1306 0x15c009892d0022 0x220a026c00713b2)) (q (w 0x33442e40578602 0x12e44c1841b08be 0x444eb849b10f2 0x2fe0038013125a) (w 0x22bc61f8327004d 0x8347e6900f045a 0xf3c4aa89c51376 0x1314362818d12de))) (q (q (w 0x3ae4c180d902b2 0x6a402782ad0095 0xfd410689071d32 0x2154191821b1f9a) (w 0x2cbc3c68c6906aa 0x12d407589b105fe 0x117c4c180d90946 0x6342a583cf12de)) (q (w 0x1b1405f8159110e 0x275c24d804d0a36 0x1c009892d0022 0x2ad2025c00d13a2) (w 0x17c4839404d8a1a 0x33411e8efa809f 0x3420d8e4d0876 0x12e44c1845f0032)))))) (q (q (q (q (q (w 0x444eb849b10f2 0x4c49680070db2 0x5a403640198096 0x1c36c801902b2) (w 0xd2c0258013125a 0x444eb89d901ba 0x660038013125a 0x1c00c82bd00d9)) (q (w 0x12e40b540198096 0x119420289830aa2 0x444eb849b0056 0x644b740bf8db2) (w 0x4c496804b017e 0x12e02a8019800e 0x2d624d80b5028d 0x6cc48d872b1239))) (q (q (w 0x6f4540818b1086 0x14b44d28a4d023a 0x2d4495849b08ce 0x4c00380190096) (w 0x16c79c8930816b 0x126c495802f124a 0x64009804b016a 0x1e00c8099000e)) (q (w 0x2252009c0d12011 0x2ad200cc5e9091e 0x20246fe842902f2 0x19a433585c70fd2) (w 0x2d0c3e787d50c5a 0xf8c5ab8e391636 0x12e4aa89c512de 0x32b202dcffd06a1)))) (q (q (q (w 0x644dd40b5800e 0x268c70789d913a2 0x2fe1b28b568033 0x1c44b789d1000e) (w 0x8c03689a30032 0x6e4d1801b0033 0x36f206ec32305f9 0x354063876304a6)) (q (w 0xa1c14b84910fb6 0x25bc02583e316ae 0x3ae1168955138a 0x30c53c8f550921) (w 0x20c4579830f159a 0x32ec19980ab014e 0x274400380eb08c2 0x29e4dd800d0836))) (q (q (w 0x29c4c180d90169 0x268c00c89d70046 0xc6200dc01b13b2 0x1c6439d825903d6) (w 0x394c08181f1189a 0x1d8c38b8729140e 0x12443ed87d1018e 0x29e11683e316ae)) (q (w 0x29c05ac07112dd 0x25544e28007112a 0x8c00d811f13a2 0x664d1801913ae) (w 0x9ec18f807d010d 0x53c10b819919e6 0x260c2718ea51d46 0x41a415880c301b2))))) (q (q (q (q (w 0x8c50081630592 0x2bbc723401b8032 0x1384267800e80fb 0x29e0d28226810f) (w 0x3ae14382970e75 0xf2c05584e1001d 0x2ae006846106c2 0x25bc42a8e3f1b19)) (q (w 0x3a24053891081f3 0x343618ef10542 0x244460f82fc814f 0x1fc0298739027e) (w 0x55405382c3055a 0x3644c180ab01f2 0x5cc1108a010186 0x3444a8b1713b2))) (q (q (w 0x275c01180191346 0x2fc4b740198036 0x6e00389a313a2 0x4f44ec86df05c9) (w 0x1c44dd405389c6 0x3e1c1b8882c814f 0x26c402989d70b7e 0x24b44e880070472)) (q (w 0x29444c140538032 0x21e400d8053017f 0x644968007158a 0x14e06884908037) (w 0x335c29c8ca305e1 0x160c43c40f9868e 0x340480a8358821f 0x43e00c810e822b)))) (q (q (q (w 0x3bcc0f283d905d1 0x87416782d10a72 0x28d43ba87db164e 0x1c3438a871713fa) (w 0x4f61ca8894823b 0x138c1ac413f800e 0x225427982d4828f 0x27140038533108a)) (q (w 0x2d240a389d712aa 0x27640a389d7051a 0x1b44d1892d027e 0x40242f2414792de) (w 0x6c0a3810e829b 0x4fc4ec410f8032 0x2ae2c188790156 0xfc4ec89e71129))) (q (q (w 0x260c06c867b13ae 0x21e449680070156 0x268c00d810f0b06 0xbe413740198032) (w 0x10b421986850826 0x1f200dca7d140e 0x34400389d90cce 0x6400889d70532)) (q (w 0x7cc16c82c0807f 0x21740668e97057e 0x21e401f86570d8a 0xfe00c845f0836) (w 0x444eb858910f1 0xfe01f89830032 0x20b200bc09d002d 0x5c4d88fe71cda))))))))) (q (q (q (q (q (q (q (q (w 0x1c4e8801909ae 0xfc00c801113ae 0x276428d831a802f 0xfc00c845f002e) (w 0xfe8078104802f 0x24b40038017017d 0x5c015806c802f 0x3416140178032)) (q (w 0x2ae00681c280db 0xa8205fc00d16b5 0x341e240cd801a 0x43e0068800820b) (w 0x65209fc00d1771 0x340914147801a 0x55600681d48247 0x4220b1c00d03dd))) (q (q (w 0x3402c4109801a 0x56006801480b3 0x1be2006c00d0399 0x1f433389d9057a) (w 0x1c43c80d10532 0x64496801113ae 0x3aa0b3c22d002e 0x32645c58cc50dce)) (q (w 0x1d8c38b86fb0262 0xbfc21987b30f52 0x199c06c8751045a 0x1d6c286801a81d7) (w 0x3ac44a8a2f1702 0x184c4aa89c50cce 0x3644b78751052e 0x174111401b9306)))) (q (q (q (w 0x38fc01f807f0202 0x9f400d89d902aa 0x5a44c180d90ea2 0x275c003816702b2) (w 0x88400c86d90022 0x5c01b892d002e 0x135404e8096802f 0xb24132401988be)) (q (w 0x16ba00bc0170037 0x334201fc1c70236 0x13fc3d6405d87a2 0xd4c06c82b4812f) (w 0x181405540eb964e 0xf8c04b888c8237 0x1c4bd898112c2 0x25e00b8463005e))) (q (q (w 0x3aa098c0d913bd 0x1f6c3e8876314fa 0x325c1b740eb8a72 0x25a08ec11d1f52) (w 0x280c4bb40979406 0x119c231809702ab 0x4c44c34097802e 0x25c4d389d512e6)) (q (w 0x5c2338463000e 0x59e14c81d6812f 0x2eaa0b5c9df1301 0xbcc31b872f02f6) (w 0x6d4404842d04ee 0x1f5402f86fb14fa 0xbfc18087db0fa2 0x2b445ab8bbb05ce))))) (q (q (q (q (w 0x5aa0b6c16b07c6 0x118c003816b9406 0x9f4669416f802e 0x148458582cf0bce) (w 0x1f540fd87771012 0x24745ab82cd0fb6 0x1a6432986b300aa 0x37c20bcc98107c6)) (q (w 0xb4a0bdce7d0486 0x5143168dfd0396 0xa347c38e391636 0x7c40bd8055123a) (w 0x1f3c3bb8a070fd2 0x25ec5ab87db0fa2 0x3644be8937005e 0x5ee4c2814587c6))) (q (q (w 0x3be406c898102f2 0x5c231800702de 0x15400b4097812e 0x246c07c888a82df) (w 0x25ac499800702de 0x5c231896112da 0x118c0aa4097812e 0x2b2467240f988ce)) (q (w 0x3e20aac2ff0866 0x20aa04bc017012e 0x26f44d48fe70b6e 0x3e601789b9137e) (w 0x106c55f80c313bd 0x26e41f1805310e6 0x6f407c4053805e 0x26e4098897b00a6)))) (q (q (q (w 0x1c4ef4053805e 0x218c17d887c81f3 0xbec48e418d800a 0x140c68ebf130e) (w 0x16cc07789cc831b 0x3440c641938b5a 0xf8c0c980f90186 0x1c00b809700a6)) (q (w 0x3e6003813102de 0x536003814d1125 0x5340618e511ad9 0xf4408e414d802e) (w 0x5344c080eb07b2 0x27544a889c11256 0x25c0b7805301f2 0x248a075c007002e))) (q (q (w 0xbb417d892f03b2 0x24c207cc3e30326 0x3e44ed89b3151a 0x4763c0892a81f3) (w 0x6f407c89d513a6 0x5c003805301d6 0xfa029c16f012e 0x5e201fc6710836)) (q (w 0xfc0b58ef901b2 0x5c00386b3037a 0x27da075c053012e 0x408c07ccb830646) (w 0x277c061843d05ee 0x106c5ab87d31606 0x26140a289de829b 0x4ac003814d0262)))))) (q (q (q (q (q (w 0x5c017809700a6 0xbdc07c413181d6 0x277c061843d1abe 0x106c5ab87d31606) (w 0x5ea07cc02f0256 0x4c407c816d01b2 0x14c04b8017000e 0x6e4495405381d6)) (q (w 0x14c4e980f980aa 0x56a029c01701d6 0xbc18940eb8d66 0x25cc029801712da) (w 0x280c4b0413180a6 0x51635981bd007e 0x25c402a81b91235 0x5c04b8131028a))) (q (q (w 0x30c4664405380a6 0x106c3298c090646 0x266c4ce89a70bd2 0x4c601781bd0366) (w 0x26820a2c1bd0365 0xfa098c1450262 0x4c409586b301d6 0x1604439403f805e)) (q (w 0x24944ce80b91df2 0x204205cc055005e 0xbac13e85bd18f2 0x27d46fe83211c62) (w 0x1bec3f487e31716 0x1ecc3d487af0e2e 0x3642aa8433060e 0x24744938923169a)))) (q (q (q (w 0x213a075c22d1496 0x4ae4cd89790682 0x4c64bb871d1c65 0x212c43581571ce5) (w 0x5161238e330516 0x36477c8edb1095 0x4c406f86c9028a 0x1d343d48eef0256)) (q (w 0x3ac1168f230eda 0xfc0de80b900aa 0x5c04b8053000e 0xfc50189808173) (w 0x14c04b80170172 0x37f483c8f86807f 0x1d6c3f5882d04a6 0x1f437a86fb0c5a))) (q (q (w 0x2e6146822d1e2a 0x16fc7f3879f1481 0x248c49889250bd2 0x2e476180f081bf) (w 0x37c3c089bf1366 0x106c017800500aa 0x47205cc9a5037a 0x269405c89d500aa)) (q (w 0x6f400581468173 0x269400b813b10ba 0x25c029803f0172 0x55204bc017000e) (w 0x2d144bd40b981b2 0x2e449140df924a 0x15406f81b9123a 0x4ca05cc02f037a))))) (q (q (q (q (w 0xbfc4958433158e 0x6f406c89af00aa 0x269404b80b91302 0x14c00b8007007e) (w 0x1c01a8964800f 0x2492003c053002e 0x1a01fc02f00aa 0x5a003c0170316)) (q (w 0xc4003c0070132 0xe0c7b48fba802f 0x2c3454c40318712 0xa1c76c85f1145e) (w 0x194452a4053852e 0x1f1c70788790936 0x27cc44a4097800e 0x25c5ab87cf13f2))) (q (q (w 0x444dd89a30652 0x27444ca89d70196 0x1c4b7892d002e 0x31341958bae812f) (w 0x23c1b780c720ae 0x2e61f1856b1e02 0x42435686050199 0x33632a86c502b2)) (q (w 0x25543e185091129 0x3e9478040df938a 0x290c06380df01d7 0x1d8456087151c8e) (w 0x27144aa8a2f0eb6 0x2654116842712de 0x403c08140f1800e 0x30c0a4871500fe)))) (q (q (q (w 0x28bc04782ad0ec2 0x3340ac810980da 0x12ec4d180cd90f2 0x26ec27680f1095e) (w 0x27ec5c140f18936 0xdba08ec32b07be 0xbdc08e90570ad6 0x11dc04780c30882)) (q (w 0x27444e289550a5a 0x1c4ca849b12de 0x23c2889056823b 0xc941e987c9089a) (w 0x255441187c3097a 0x4740038995138a 0x23e213896f13a2 0x1d843438b311bc9))) (q (q (w 0xe246e08a2f1042 0x24b400b80f1011e 0x23e0038995012e 0x1d8438a87cd01d5) (w 0x1a2075c4af145e 0x20bc30d862103d2 0x28bc3af880900d3 0x27444e280df070a)) (q (w 0xf3c0038995084e 0x268c36281591e36 0x3ac2768879125a 0x5c4ca89c512aa) (w 0xa5c143800712de 0x25c04782990d06 0x2cc400f831c81bf 0x1d6c3b08ac10e2a))))))) (q (q (q (q (q (q (w 0x8b425780eb945e 0x3ae11680ea81e3 0xe0c6e0880300d1 0x37c07880eb070a) (w 0xa6414382970d06 0x26544e28955011e 0x25c003896f13a2 0x1c2fe408f884e)) (q (w 0x2654737844881bf 0x23c23e847f000e 0x13b451080fc811f 0x5640d6854b201e) (w 0x12e44d188790d8a 0x11d40ba80d90822 0x24b44ca808f1306 0x26ec04b867d000e))) (q (q (w 0x332047c49b002e 0x8459a40cd9046 0x268c06f8e048043 0x1c4ca808f012e) (w 0x3c626b810c81d7 0x1bd403e87b71bc9 0x27e43f0829480fb 0x16fc3468821104e)) (q (w 0x30c06a80211362 0x334276880b00fa 0x27444e280eb01e2 0x25c4b7892d002e) (w 0x1c4ca808f1376 0x8432e89828043 0x2652010c08f012e 0x40a03ec0071f82)))) (q (q (q (w 0x1fc3b0900f0e2a 0xe4c09b806d145e 0x221c50080c30292 0x1f436284d702b2) (w 0x9f4496801709da 0x1b604b829910f2 0xd6a03ecdc10f9d 0x28040618143020e)) (q (w 0x374c4d184d702b2 0x24b44e8806d00fa 0x8b404789bb12de 0x21e413e8007132a) (w 0x8604b80210532 0x84036cbdf1305 0x860478007132a 0x13bc25787370171))) (q (q (w 0x2cc41df407d89ea 0x3c443ad8761140e 0x12c143808f945e 0x255427784f500fa) (w 0xca42bd818f138a 0x1f64b78007132a 0x5640848f990061 0x255441188790f86)) (q (w 0x268c362896f138a 0x1e3c03440318936 0x1f0c1c283831f76 0xa6414382970d06) (w 0x11f444a85090062 0xca449689c512aa 0x13b4003899512de 0x5c04b802100fa))))) (q (q (q (q (w 0x3c44346403193a2 0x179c615882103e2 0x135c0ac81090d5a 0x140c284882310f2) (w 0x15ec0c78955112a 0x25bc00389950652 0x1f44d186c509da 0x5c4e880970042)) (q (w 0x1a62138031125a 0x22542818509011d 0x25540188069050e 0xca42bd818f012e) (w 0x25bc4e88007132a 0xa2018c4270042 0x1c01880299cde 0x38468e40318042))) (q (q (w 0x203414382970d06 0x36471186e3179e 0x15ec0c780311306 0xca404b89c512aa) (w 0x27440108007132a 0x26ec038802192de 0x1f1c70780228063 0x8e003892d13ae)) (q (w 0x27b2034cff9004d 0x347c56a836f0bd6 0x205450080c720ae 0x15542df849f095e) (w 0x564061808480fb 0x268c362825d00a2 0x8e44d8807d010b 0x24b44e889c512aa)))) (q (q (q (w 0x265401880230696 0x1f600b8021000e 0x22546c98509004d 0x3f2406c89c512aa) (w 0x1c4ca822d0822 0x1f44c184b50946 0x9e00b80310046 0x22543248e3700d1)) (q (w 0x205401189c512aa 0x27440428007132a 0x840188023125a 0x2654013806d002e) (w 0x8c46724021800e 0x3fc38789eb184e 0x344a011cff90b7e 0x31c01286250fca))) (q (q (w 0x8e7fc85bf0046 0x2faa013cdf71129 0x409c2b5836f20ae 0x255424f8fbf0063) (w 0x38e40038995138a 0x26c2034c28d13a2 0x25bc0348a8d098a 0x265406589d713a2)) (q (w 0x98a034c021000e 0x16fc0128b630ede 0x2ffc1d78fd8804b 0x2fac2df802507ae) (w 0x9141a589c512aa 0x19ec11c89b10b7e 0x1c4ca89d7051a 0x275c25785fd13a2)))))) (q (q (q (q (q (w 0x8400389950196 0x16fc2c689bb00d2 0xa3403482391362 0x27444dd80cb13ae) (w 0x960108007132a 0x274400380271329 0x302c71a402792de 0x3fc120823f0a6e)) (q (w 0x1c5c4f587430f9e 0x1efc3db89f90eee 0x3b9c240847f033a 0x1a68028ff90aaa) (w 0x3c7c38b86fb003d 0x18dc20b84190fb6 0x1a459b8de90a66 0x174c6f986fe803f))) (q (q (w 0x27e44048103003a 0x1f3c3ea83310e2e 0xf7476f8bff0fb6 0x255406f801f0b82) (w 0x109c0038995138a 0x8e44d8834b13a2 0x12bc011401f804e 0x27144aa80df1c0a)) (q (w 0x26542df8245051a 0x8e44d8801f000e 0x274421380270696 0x260c33d81be803f) (w 0x1c4ca8025003e 0x464154401f8042 0x7c4d180170042 0x260c5aa81be802f)))) (q (q (q (w 0x1c4ca8021002e 0x404020870c802f 0x13e401489ba803f 0x860038995112a) (w 0xdc0108173002d 0x1e441ab4021802e 0x40c00f87130186 0x31bc19a83cf201e)) (q (w 0x87c36c82c51e36 0x40ac4ec801709ae 0x21e40ac896f0652 0x225400389950e3e) (w 0x268c496801113ae 0x3a4041401f8042 0x2f4c4c140239016 0x276400b8023003e))) (q (q (w 0x21e44b783292056 0x225400389950e3e 0x844d1801113ae 0x5c0b989bb125a) (w 0x7c01b8016803f 0x7e2578030802f 0x374a00bc01b002d 0x6e2598af11412)) (q (w 0xf8c29880ad14c9 0x1ac40f180be8043 0x19541d18603156a 0x44c08d86b08047) (w 0x255401188310cee 0x2252011c655138a 0x41d4434402583b6 0x9e43b887310fa))))) (q (q (q (q (w 0x2664436801b12c5 0x7044d3401b9326 0x25ca014c9a112ca 0x1bdc4df89d50042) (w 0x6c01382990966 0x8600b802f000e 0x21b44b183e302cd 0x6c27b86671326)) (q (w 0x274a00dc999132e 0xbc27b80211226 0x86003801b002e 0x9c010871f13b5) (w 0x5c01780070036 0xf8c00985368037 0x5c00380af09ee 0x319c06889ee8027))) (q (q (w 0x13dc01780131372 0x9c00b8007015e 0x5c0178007015e 0x863868e6a8027) (w 0xbc4b4896d092a 0x1c05780270026 0x3012009c017005e 0x26fc4ea89731d66)) (q (w 0x1c057802f0026 0x1c0578029002e 0x4e00d8017005e 0x25944d381c51311) (w 0x5c00380131342 0x6e83589308027 0x21dc013c3291535 0x1c057802f10e6)))) (q (q (q (w 0xa60098fa3002e 0x63c39e82851045 0x27f43ed82571e9e 0x1c3438b80e71ff2) (w 0x25b4434822d1cd6 0xa4499896b12d2 0x5c00380af005e 0x193c64880208053)) (q (w 0x267419486710d66 0x15400b4021805e 0x2594010886e8063 0x5c00380af0052) (w 0x73c3d840138026 0x264c2bc899707c6 0x1c7c4de4021800e 0x1c7c522892e8053))) (q (q (w 0x5c017802900aa 0x2162010c0130042 0x218c1518e3905aa 0x21d443282b300aa) (w 0x21b401788730652 0x21ec43b8017000e 0x3812010c0130042 0xa6400389631fba)) (q (w 0x844b888690966 0x291407140138026 0x2624437802f133a 0x4c00b800712ca) (w 0x860c580168027 0x1c3d340138026 0x6f401d4029802e 0x1c02a891b00d3)))))))) (q (q (q (q (q (w 0x5c009852d134a 0x1f602a892a80db 0x30aa036c71f00d9 0x141c78840838bd2) (w 0x270c34e8d370d0e 0x1d3437d8a35105a 0x17a41168e81048e 0x2b1403640858cce)) (q (w 0x38455a40218042 0xa1c14b818f101a 0x388c25a84a30d06 0x8b45e786e316be) (w 0x21a2036c3290822 0x14b44d280690316 0x840098017000e 0xc40dc88628027))) (q (q (w 0x265a009c0210026 0x6c4904021815e 0x6e010802f00aa 0x383c4d2889712e1) (w 0x246c013892e80d3 0xfc00d80691242 0x1c00b80210026 0x6fc75b80170316)) (q (w 0x1f400380170042 0x2f9c376401b802e 0x1c5c4fc8f270ba6 0x14dc3ed87cf0eee) (w 0x1a61f184f7204e 0x26fc047c10b14c1 0xbc4da894700d2 0x1a40c5896880d3)))) (q (q (q (w 0x26744de84e3005e 0x2c44b24069805e 0x226204bc0690aea 0x1a404b81db004e) (w 0x4c00380210036 0x23c4b94027802e 0x4c04b84e3004e 0x6c00380170042)) (q (w 0x9c04789a6804f 0x4c00d84e3012e 0x9e00380170042 0x8400d889700d1) (w 0x26944b88013000e 0x3a013c017004e 0x62c013406987e2 0x413c4464027802e))) (q (q (w 0x15d403d808f0936 0x6fc4c2802f0bb6 0x6c00380170042 0x840df802712ee) (w 0x2752013c007002e 0xbc4dc8575011e 0x26044e984e313a6 0x6c4d08013037e)) (q (w 0x5c01380070042 0x1d409c8ea08037 0x11b4364818b037a 0x5c05180130fb2) (w 0x28416e40278036 0xec03d809b0246 0x62c4c089610162 0xbc296834909ba))))) (q (q (q (q (w 0x9c00d80a30026 0x1c00b8021037e 0x97c4818b1c8037 0x17a43338f170c36) (w 0xedc28385010652 0x9e401878b1042 0xf6c02987c30d11 0x199c0418821004e)) (q (w 0xedc28385010652 0x13e42918016804f 0x301448d40538052 0xa401f80530062) (w 0x38c00b818b002e 0x14e00d81b9002e 0x1ee0038f811325 0xacc03d801f0175))) (q (q (w 0x319c4b6807d051a 0x26e44e089510036 0x1c4c98017005e 0x4ba00fc0531342) (w 0x14c00f834b0372 0xf9c4a0401f8036 0x24c435e81ad1086 0x249c48d80270652)) (q (w 0x6c08f803f00aa 0x5c236852d084e 0x14009801f09ae 0x6e400d40278052) (w 0x9e00b818b004e 0x3e2029cf611125 0x9e00d8017004e 0x347476c832f1601)))) (q (q (q (w 0x1ee3338411096a 0x30f45c285c51db1 0x3a04143829700f6 0x1ee2088667010a) (w 0xc601380311239 0x143db88d300d9 0x36419484110896 0xc40148017007e)) (q (w 0x7c00b80350036 0x166c6e380da8053 0x4c03d8931006b 0x249c48b84710036) (w 0x247c06c802f124a 0x5c00f802900aa 0x6c0dc8031000e 0x1f414680528053))) (q (w 0x5c00d80071326 0x319c37140318052 0x1f4146802f1372 0x1c4c980271302) (w 0x6e00b80290036 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1450149),(1,59157542524970948425197072269330251805),(2,67),(3,1761333),(5,1237125),(6,9408979020803177168948),(7,14631420108),(8,16980385985),(9,16107405365),(10,9408979023552627531982),(11,2031669),(12,9335137994716412043477),(13,16107765813),(14,2293765),(15,16107962421),(16,136903559970902),(17,23295447951823680306052977455585217100795380973612),(18,1116954836505124937),(19,16107872309),(20,16107053109),(21,123709488275657),(22,5839167517),(23,2040039),(24,16107167797),(25,4612194978517299568705),(26,347129391349061481422676268531252346920980),(27,1974473),(28,4868335443788174236634706569470088),(29,1139536065151549513),(32,27716673606),(33,9961593105865477586959),(34,34155733455309678903009300),(35,7674638256168252833927),(36,9076770979996406718599),(37,614078710388724329625340837948),(38,21103644603739337658778825546034151455),(39,21104030014093996422269803700605632556),(40,9408920465211794202772),(43,1477227412391010309),(44,77078356160951922378596404),(45,487303127007551872439725255637096854929452),(46,12101528036446701166660),(51,14227914836),(52,981899631423725713),(53,13578244852260778025005),(55,4103505915361062219786774462631271756716163116),(56,1892553),(57,136352931848208),(58,633901773084934052332917293244),(59,9408924968811555791005),(60,1117016417613045964),(62,136905304703040),(67,121510330744989),(68,4686036006804967432240),(70,9335137998564702265396),(72,12013690932),(73,631421964108130011979227766836),(76,2040049),(78,8449622218285445210325),(80,9408979014206778736845),(83,16644644966),(85,12483674284),(89,572010484829003824),(90,16644890696),(91,30830781623002576042762246),(94,463926292795531337),(96,9408947487359112798260),(110,9408839394920942977095),(112,13577312604388663615561),(114,117107988783156),(118,117107988668468),(119,4686022496006420881488),(121,1148557008301170740),(122,58488567378209362339718681320772435999),(123,567611759503734255396903468784800263159852),(130,139100905914420),(135,66498890031626629841731636),(136,5172640919135053155113685751439548),(138,9408979024653212901589),(139,107603732989098573951705156),(144,77380587633869427754631340),(150,16643522612),(154,136349240926345),(158,136347965464668),(159,9445881522749001416924),(160,123315119551120690450546719),(167,1974501),(168,1148557008704381135),(175,68010268698601747129802897),(176,1139534415213011092),(177,77380661434359820882386996),(178,8301940153461960220805),(180,9445818456958974992544),(184,572025877857574941),(185,1974503),(187,1315079681447600132),(190,1315106070263537668),(191,11611185204),(192,50583239548948),(193,15369281588),(194,262463238002875734110222065670),(195,2039860),(196,4612100396326712483860),(207,1585335794821455903),(208,572024229194113084),(209,3137823),(211,520010942184143745670088409442779130085420),(215,693278461854829523738739417154),(216,9335137992516717682876),(219,12544240880419607224340),(221,8302034751047588880529),(223,8322211925),(233,126034501461787381667758092),(240,284380816862834625200135811498177351027058712041021446),(250,1148549861341847756),(251,563009333559541845),(255,152464114477142015958780081212701322723377),(257,15348168491023385083933),(263,11879702673),(264,16174686383),(266,9798992004),(268,11879686289),(274,1116978477884153921),(276,38388006967745193089605705),(283,77380403053824954267336861),(284,16644874441),(285,15348200035463169908804),(293,119998505633616958197350409),(294,277320634131324067962964557833),(295,12684795956),(296,846774597487591476),(301,1581108),(307,53332153114655),(308,572024229798387759),(309,20804247611),(312,126035128835753815359070244),(313,1585329197751590943),(316,51679126953991),(333,14020088508101261893661),(338,37783101282031966075134025),(341,139101174472756),(343,15385071002865149583433),(347,139100905775156),(348,51680402202650),(363,2150190460839137092419281716830229),(367,2292174755704676234238833057022001),(368,130870795243231185847287836),(375,69826370871356),(378,114860497212371975625351241),(385,487305120910400206264725352912827751809070),(389,500916415587222887709215670744273933254700),(394,1148557008301646037),(399,1026932878649892996),(400,13134590742771008184397),(410,117112150016204),(411,4169401049958750478375),(412,97020208170713515693719583),(413,15089999660526313381934),(423,136347965464656),(439,15053020595190753755202),(451,59152937974807478921969944492704645156),(453,188025011920983),(458,69825498677279),(473,2251609938311388875172779078991902),(476,9445872513898733871156),(485,1148536116775346377),(500,508960090515578897),(501,631425893449107672498221777097),(502,2271892346101135253292025345753104),(528,77078356169944826304340020),(529,14831755284),(530,9076816019291618295955),(555,8117535783463230349364),(556,2150175606465101724096830399414301),(573,4624934147632914851794180778467380),(584,53332488618004),(607,9335160511064878801074),(610,1892581),(627,2535563674878206209884790857408543),(629,623989487689483388551901184148),(649,2555846082063747991168796903096350),(660,8412688192242478899252),(683,1080994217999245484),(694,1153060607123234868),(699,262474421304599456974683562005),(701,56630687875110),(702,111234309995293603084910637),(732,15436906723),(743,13429788193594314162225),(758,508963389318774831),(764,13503521126143398363182),(765,4612194980717128228937),(768,8117535783463565893684),(771,16644038743),(775,1013428127953821748),(776,69825498578975),(855,77380587593325485431103688),(871,968391031362986036),(875,1153060607525888052),(886,1823994134176776196),(898,3350799),(904,3449113),(906,3514649),(907,3547417),(913,3383583),(915,3514655),(916,3547423),(920,32040297616812779986280454),(921,77380661434346623454306356),(924,64382863906313925882445969),(925,1783483730447679532),(927,1819512527466643500),(928,1842030525603495980),(933,11252991316006586122306),(938,1876169),(940,84628570837614138747052050),(942,15532635931760547708972),(945,3547447),(955,3547457),(968,3481929),(969,2941257),(974,37783101282031965672456265),(976,4612194980716322824221),(977,11437359643463193247748),(988,117108525670452),(992,68725986992148),(994,14020088513049668362285),(995,139104865665236),(1003,3514721),(1007,15385071001765033975876),(1012,3383655),(1014,3449191),(1028,3481969),(1029,1148554259522642124),(1033,563012082606809148),(1034,6912925703),(1038,1878069770868924493),(1047,62127306473489),(1056,871594416375427377095636434975),(1058,1585335794821341257),(1059,8523726931),(1109,9335020892328060756020),(1111,56629748187143),(1126,77078171670978891817230471),(1130,563012082002829357),(1149,8486484176836352336015),(1154,74357239914028594649202823),(1157,572010484829003836),(1159,4169401060404647960636),(1164,138552828133500),(1190,6308945940),(1195,136349240836228),(1197,62127306448913),(1199,188022595969055),(1234,138555176222816),(1253,1441220607819128877),(1255,1585320400853246025),(1264,210015244755038),(1269,3416421),(1278,3383607),(1279,311304),(1283,3416445),(1288,1720444884832100455),(1289,5192923331759506196561926157836317),(1292,508963387104182319),(1298,2539643),(1299,210027525693534),(1300,23019380830),(1305,14020088513050473668653),(1306,3383679),(1319,1153060609405583580),(1323,43985364615176),(1327,1148557009174143191),(1332,1585320400450560031),(1336,9076811516241478590662),(1342,3416405),(1343,4362567730),(1356,210015244755054),(1370,262470492037476332793191841836),(1374,1720444884228038750),(1377,9445872508949925167261),(1384,3579082728199984545812),(1390,1148557008301629628),(1394,8523538463),(1395,20871389244),(1398,3121509),(1402,27649384508),(1404,1445724206037172275),(1409,3449161),(1415,4686036006804967432252),(1425,119687825583426245176467500),(1426,572024230268166182),(1430,123314344747336099095494722),(1431,126035128889805807785943060),(1432,3514711),(1433,2810167),(1451,1585329197751697481),(1463,3375124),(1464,311316),(1485,34155881083315910609543238),(1491,32644723813294625893433412),(1503,12544222866021097775177),(1505,47834259308564),(1506,47834460635156),(1508,50583239802900),(1509,1823994134915096582),(1514,35738154598408),(1516,4362469396),(1528,626466576952128180762808254664),(1529,572025878327337020),(1539,102769504914180970155360265),(1543,47834460635174),(1545,2629670),(1546,4362469414),(1554,2924825),(1560,24093122670),(1568,1031448570488528965),(1574,1787969188669833225),(1611,69825498669141),(1612,2539539),(1613,1531277205727518788),(1614,1585336894333083733),(1617,1585320401255964703),(1618,18791178259),(1621,2539603),(1622,6174711828),(1623,307041168527758110209454997532),(1624,207993875794555023565875363844),(1632,37783101282028116576313361),(1637,886440029462153668466744107109),(1639,1720545490481061935),(1643,1585329197751640141),(1644,1783521666820161580),(1645,136347965464671),(1646,238050575900698),(1648,27717001310),(1649,23690469470),(1650,13134644792563942072388),(1652,1585335794821406800),(1654,8389140539),(1657,990910129817329812),(1664,1148557009375387855),(1667,20804149295),(1668,1265580220942393389),(1671,1612345298225864751),(1672,13209454080476299665487),(1675,20605184100368234123130393486312914948),(1678,2535563671855448907461402672087084),(1687,175930249584699),(1691,210015244632123),(1700,4362567700),(1708,77078097798434753949089938),(1709,9076798002144061571218),(1712,2941239),(1713,24092491814),(1714,563003284097826845),(1715,563017030878896188),(1716,122408425186410819356295234),(1717,572010485298929693),(1723,13577366650332836921392),(1727,6510256157),(1733,3383346),(1734,18791079953),(1736,1711436585126076507),(1742,227055661408287),(1743,4624924243810295344893577338617988),(1748,18791079943),(1749,175926222905361),(1753,1067478469435760772),(1754,812187196989031197201966637124),(1758,51509735027119074660946957828498800644),(1759,108210962383546307593183300),(1772,572017632392921147),(1790,13208377720165357969481),(1812,10551960999658220937245),(1816,13134568225872584286281),(1835,53332018757661),(1836,1130525566757953671),(1844,68010268680581851062206621),(1864,9335137992517186986129),(1865,13134590742770001485897),(1871,131957302001805),(1877,9335178530960543547549),(1890,9335178530961348853917),(1893,1139534415213011140),(1896,1139534415213011077),(1903,193520556818509),(1906,30830043577577798159613956),(1908,1319590975911280644),(1910,3547174),(1911,175929444278289),(1925,1720444885033427047),(1929,279807395833728110513388732462),(1934,126035128889805807785943100),(1935,262474421489161483201370275844),(1936,1315079681447600149),(1941,20771337592410081520240230993746149422),(1944,18791178269),(1946,69826371133527),(1949,68726725025852),(1950,1616862093603905639),(1961,1612356293946564646),(1964,193528878342224),(1965,1148557008301646014),(1967,1010193228122389529720215117890),(1971,1711436585125814331),(1977,1711436585126035507),(1979,9408979015306290380975),(1980,1441203012411564053),(1988,4685981962509524647985),(1997,2539579),(2002,1788082988593463314),(2004,1842126184927273026),(2006,1842018981268070406),(2008,1720444884832100399),(2011,462804624196584106184806590227570263031828),(2014,136349911523349),(2023,1720444884228038707),(2035,14020097521898996146268),(2048,13577312605485356417069),(2057,9408852906269715611783),(2061,1026935627428962436),(2072,51679127052307),(2074,572024230267854908),(2080,572025878327336989),(2085,626472622134718654160500687036),(2087,53332488675359),(2093,13134568224772870938629),(2098,792366253861023416916715479046),(2104,33853833920188962826453008),(2113,4686036006804967432262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x36400d84710069 0x9c4c0807d0592 0x275400980071326 0x7c00b80290062) (w 0x3a003c0170132 0x72480040138806 0xcb402f835c802f 0x18741e982de8037)) (q (w 0x126c679401f8c36 0x9e07f85330186 0x3aaa014c3fd00d1 0x96a018c007056e) (w 0x10dc1284035800e 0x61a01fc0070d2a 0x1564eb8053800e 0x14c034c14f13a1))) (q (q (w 0x1ee1f1834e80db 0x1d54029896f00da 0x22ac2b4803080fb 0x3de45ab4083800e) (w 0x1c543eb876d01fe 0x21612a876113fa 0x21e40c182510456 0x1b44b786710106)) (q (w 0x1c0298755125a 0x1c4c404806e811f 0x81410084b10942 0x2f6424880ff0466) (w 0x30c037c3e3010a 0x15640418879011e 0x2764338892d000a 0x15403689bb00fa)))) (q (q (q (w 0x1f63aa805312de 0x2c0c6fe801b1a2d 0x1dc425884a10fd2 0x243c31a80cf0eda) (w 0xf8c042806f059e 0x1f413e82b710f2 0x271400285591376 0x24b4036875512de)) (q (w 0x1314003805500a6 0xbba00dc00704b6 0x17a42b4803f04fa 0x396432086591376) (w 0x274449689d9120a 0x3944ab809d062e 0x3b2c00c8011062a 0x58476884d508be))) (q (q (w 0x60c029801b1346 0x6600380550836 0x6e00c86071329 0x25bc0a7802513a1) (w 0x9600c89950472 0x1043b6870d20c9 0x3ddc4dd8329102a 0x41443c880b03c6)) (q (w 0x135456e80f30142 0x6c4ec80251346 0x8e44b78955138a 0x24b44eb8019132a) (w 0x1c0c38035000e 0x6e01a892c8033 0x67c534818f1e55 0x21140028259059e))))) (q (q (q (q (w 0x27f43ba87db112a 0x9638687150e2e 0x2d5a01fcae704b1 0xa4440487d70616) (w 0x95453f875f0ec2 0x8d402ac3e3000a 0x3fc00e805f1962 0x25bc00284270206)) (q (w 0x268c0348ced0472 0x9400389bb0032 0x25bc4e289bb19da 0x9600c89a30472) (w 0x9425982930095 0x1a400c84c51376 0x1c09689a30472 0x17a426289ba804b))) (q (q (w 0x641498667206a 0x12e003860f10f2 0x126c53f8af9059d 0x146c8098a71021e) (w 0xa4c02589d90cae 0x21e422f841b0032 0x1a44ca80250c1e 0x96003812d000e)) (q (w 0x92a025c04115e9 0x3fc39d87a31666 0x1c341488103003a 0x33b400280410096) (w 0x64213806f8652 0x15ec0c78815138a 0x8e44b780250652 0xc0c343407d9376)))) (q (q (q (w 0x18bc31984170fd2 0x1407f8bc30e1a 0x20e149832919da 0xa6c2e3812703a5) (w 0x1cbc39f817d040a 0x281c04180cf1796 0x63c03e82930406 0x26ec40a83290af6)) (q (w 0x25bc4e280050ab2 0x53c67689d10472 0x131400380250032 0x115a00cc007025a) (w 0x1c5c17b87db1eb2 0x96003810314ae 0x6ba00cc0530031 0x64460a407d993a))) (q (q (w 0x32b41b781ff1f5a 0x33a41d38ca319da 0x1c1459640838a66 0x1f6c0a582730086) (w 0x2dc438687170e46 0x2446ac404381fe 0x10c06182510c96 0x126c82585d903ea)) (q (w 0x275c29684790c26 0xce4168820112b6 0x195c49689c5000a 0xf8c44a861113b2) (w 0x2654034875512de 0x1c00c8983037e 0x2d5c3ae87d2811f 0x804657826d011e)))))) (q (q (q (q (q (w 0xce416782d1040a 0x644c18005112a 0x1a43aa896f138a 0xadc08f892d0306) (w 0x1242047c00713ae 0x23c43c8fbd095a 0x25bc1f180191306 0x2762047c0690eaa)) (q (w 0x23c1558111069e 0x25bc1f1852d0c26 0x26544eb80690eaa 0x1c00c8983037e) (w 0x25bc019801a811f 0x1d5404780191306 0x2102034c05300d2 0x23e6718ce10e1a))) (q (q (w 0x1c443eb89cf00f9 0x8203ec7710eea 0x171c3ae4097837e 0x26e1678f3b0ee2) (w 0x94204ec339059d 0x1c3dc40a1800e 0x2b600380e48147 0x3b2057c007049d)) (q (w 0x1c04840b1800e 0x2e6003829e8123 0xada05dc00702ed 0x1c1dc40bf800e) (w 0x32e0038104818f 0x11ea066c0070841 0x1c29440cf800e 0x3560038cae81a3)))) (q (q (q (w 0x180206cc0071961 0x1c36740db800e 0x38e00386d681bf 0x1cca072c0070ad9) (w 0x1c30740e7800e 0x3ae00388aa81d3 0x60a060c0070181 0x1c04640ed800e)) (q (w 0x3c6003817e811b 0x58a001c0070005 0x1c79040f9800e 0x36003800c81fb) (w 0x24a02cc00700b1 0x1c0794093800e 0x3ce0f180aa800f 0x1a4080c0531345))) (q (q (w 0x9640c7875c820b 0x9342bb89fe820f 0xb4469782910192 0x21e2084cbf3195a) (w 0x34242bb410b82e2 0x271465681031a5e 0x15dc68e8bc8821b 0x14c496410f831e)) (q (w 0x44e02989d08223 0x69c3af8809002d 0x143412a8a7f1432 0x30c45088abd0c62) (w 0x3d7c30d40178bd2 0x3b147db85bd1f5a 0x21e208cc11f017e 0x1c543b6811920ca))))) (q (q (q (q (w 0x1d844fe8a7d1012 0x17b4457875b0ebe 0x17a44e282550a1a 0x18b43328631157a) (w 0x24b4508866d0c5e 0x225408cc9d70022 0x260c4dd875512de 0x14034806d0032)) (q (w 0x41a08dc10500a6 0x1ddc3b1880900d6 0x46c41d8835106e 0x144eb8011125a) (w 0x25bc4dd85e9138a 0x414029806d0eaa 0x46e7cd8ab4820b 0x3841aa85531881))) (q (q (w 0x2c0c1e983271bfa 0x20dc40488350fda 0x46c25181e081c3 0x202403582f501c2) (w 0x1ddc3b18a7d140e 0x20cc41b818f0322 0x145088b251076 0x1b433385e9138a)) (q (w 0x41400d80191306 0x3b43aa89bb12de 0x275a035c4c500a6 0x358c7a940e1934a) (w 0x1f1a076cb250c62 0x3ea04bc919012e 0x1cfc2bb86ed00c2 0x95464c86311466)))) (q (q (q (w 0x6444fe8a070e22 0x1db43b78771031e 0x33b410382d1182a 0x3ee3aa896e80c3) (w 0x15dc087832f1789 0x7a082c411037e 0xdb42f588070d06 0x43c3ae818106d2)) (q (w 0x18dc04d82910aee 0x33b412c8255031e 0xb446268b22803f 0x1db465281031396) (w 0x7c3b089fd0e2a 0x271400fc9bb19da 0x1b400284c50137 0x38400c80fb1306))) (q (q (w 0x1ac4d189d9000e 0x4fa08dc01b00d2 0x62208ec6b70846 0x1a408e80e10972) (w 0x260c7de887913b2 0x46c00d801900d6 0x26544ec86570a36 0x1a603580691346)) (q (w 0x27140df8005003d 0x260c07d806d098a 0x14c00d80690032 0x2941fb80128033) (w 0x25bc02f80d88027 0x3fc01381292062 0xb3c1ca8103003a 0x338c670876d0e1a))))))) (q (q (q (q (q (q (w 0x260c002889509fe 0x7e4d1892d132a 0x9e05680b10429 0x83c09086750155) (w 0x54a034c0190432 0x27c081406b8346 0x1db4386853705a2 0x1a8a036cce119c6)) (q (w 0xfb41d483ab00d6 0x271444a861100da 0x325c00284a919b6 0x54a035c9a3027a) (w 0x1ca405288950116 0x1cc41d80690052 0x184c1f486a110aa 0x199466d80e3017e))) (q (q (w 0x2fc34b80c71d3e 0x184c24d84ab13ae 0x184c36f813d0032 0x1a644d1896f00d6) (w 0x271404788948053 0x34dc71885f880d3 0x2e44f58a350356 0x173c0e4870f0e1a)) (q (w 0x1ffc16882cf1f52 0x1f459687670fee 0x12a403484fb1ad2 0x47c4d889c50956) (w 0x1ec002813d0032 0x395a014c9a30052 0xa3c1408ab5060a 0x1dc43888f3080d3)))) (q (q (q (w 0xb44667806880d7 0x27f451a8d4900d6 0x3ef46b584fb16de 0x268c64b802910f2) (w 0x1400f89c51362 0x7e01a892d0032 0xc7c80d8399008d 0x2efa004c0190012)) (q (w 0x17043ef40299d26 0x1a0c1574047860a 0x199c4f081a11066 0xc9c1d38ba680d3) (w 0xa0c14886831a3a 0x41a035c2ff0aaa 0x1db43b885cb13fa 0x1a403582cf1ace))) (q (q (w 0x7a034c66704d2 0x3eb45ea401f80a6 0x128c68e836f0506 0x644d8406b896a) (w 0xe2c1d4874a80f7 0x28a429b820b1dbe 0x1b40e481e919c6 0x24b40598f351216)) (q (w 0x7c00284f7138a 0x2252036c03500a6 0x3e2479a407d84ce 0x1b400f84f70166) (w 0x7e01a8053125a 0x1c340c7818501fd 0x1042bd804b102a 0x7c08040418652))))) (q (q (q (q (w 0x12e02989b0803f 0x12a036c4ed144d 0x2bb4718404b8032 0x3446ad408b8d0a) (w 0x4a047c0190836 0x84404a8a4f0092 0x36cc1cc802702ba 0x5a45f886af0196)) (q (w 0x3b44765816109aa 0x106c22f80e90362 0x4e00c80370d9a 0x21547188c251b19) (w 0x1e40b98e911376 0x2fc0468ac30b7a 0x14c01b896f0d9a 0x6da024c52d01c2))) (q (q (w 0x1c3453e89fd1956 0x1247de80ff0e1e 0x25bc00880131306 0x14b40708053006e) (w 0x2652008c01f0096 0x46008801380a6 0x4242e5875d0ee1 0x12c03482690116)) (q (w 0x26ea024c0050cce 0x260c024806982e6 0x25bc4e2801f01d2 0x132024c011006e) (w 0x12ec25385cb03da 0x359c01f90350342 0x21e41498bf3007f 0x199c44a8ced0092)))) (q (q (q (w 0x444e280050096 0xfa008c0990036 0x199c149904119da 0x12ec25383b2807f) (w 0xa4c5f990350342 0x2714333801f0a5a 0x4a024c87912aa 0x25ba008c1130022)) (q (w 0x4e00c803b006e 0x4602986070021 0xbdc2868e290861 0x29f41b3805b0aee) (w 0x332c6ec872905c2 0x30c4423883b1066 0xb3c00b8407040a 0x225442a807305a2))) (q (q (w 0x11941a589c51dde 0x155400f802b1306 0x17a4076818f1362 0x362a00bc0190022) (w 0x5c3b68a351f9e 0x5e00280a70022 0x2434a85431cb1 0x117c0138db300ea)) (q (w 0x58426a8ed11d96 0x1d7441a40098032 0x244c181190097 0xb3c0fe820504fa) (w 0x3844e2800505a2 0x63c4b7801f0a5a 0x3bbc42a85e901da 0x36f2026c8950022)))))) (q (q (q (q (q (w 0x15f41c38f1320b6 0x284469b86310cda 0x27ac4048c991bfa 0x1dcc4fe87e9146a) (w 0x63c026876d0ede 0x442f4855501da 0x25bc4e289b1000a 0x301c05d404d8032)) (q (w 0x18541af80570aca 0x1e543d987e70c2e 0xbfc06a82e11a6e 0x814100875d106a) (w 0x50471440578022 0x34c6568741096e 0x1d7439280570502 0x81413e80091306))) (q (q (w 0xb4416781fd0402 0x3844e289b1000a 0x21544b7801f0a5a 0x225400c80111dde) (w 0x1b40474009802e 0x15e32c801f08be 0x45c7d8875904b1 0xc43c80bf09ba)) (q (w 0x326402b898305fe 0x28d453e89eb0e22 0x1db43b7877113fa 0x25bc02689bb0012) (w 0x26c40028011002e 0x6400f852d01c2 0x42c0ab82368007 0x1b6c00f802b1306)))) (q (q (q (w 0xb2400886130cfa 0xfc02440098d32 0x26c44e2800510f2 0x12c54c40178032) (w 0x34bc168804f0402 0x25bc11480111396 0x271477788550012 0x3a44c180111362)) (q (w 0x13a004c019003e 0x2a645198fe71ece 0x1db43b78a35140e 0x2400885bf0cce) (w 0x271400b80e91306 0x7c00280031362 0x2652001c0530032 0x2652004c0030042))) (q (q (w 0xd3467240178006 0xa0c1d289eb00b6 0x2c3c07782051066 0x420c79e80891e16) (w 0xbc4c685e90aaa 0x2433385bf002e 0xc4c7898b0022 0x2b9401a81110032)) (q (w 0x367a001c053112a 0x12fa004c0191cd2 0x3e4352800f01ce 0x16400686b51a02) (w 0x2c06e400d8cae 0xbdc6d984ed06aa 0x1f5c07580310a6e 0x1d7c3b088790f22))))) (q (q (q (q (w 0xf8c3388255010a 0x4544e880cd12de 0x8ac001801913b2 0xc5432689a30017) (w 0x19c42b885b90836 0x27644ca865713ae 0x3eb2007c0190006 0x3fc0a5836f007a)) (q (w 0x13f427983210206 0xae44f587150e4e 0x9ac136875b0ec2 0x81406a40118466) (w 0xb3c16880110402 0x328c16b40119afe 0x964688832101fe 0x1fa44f587110fae))) (q (q (w 0x1dbc3b8877513fa 0xfac4d180110eda 0xb2444a800d13a2 0x155400285710b72) (w 0x26544eb89d9138a 0x1ec00c80031306 0xce40084017801e 0x14dc24e85128023)) (q (w 0xc1f18b57139e 0xa464d836e803f 0x1c5c53e89eb1f52 0xbfc00f87db0fa2) (w 0x37f43c9805c803f 0xbfc2aa8011003e 0x21e40658a128023 0x297c35b800703f2)))) (q (q (q (w 0x274400889a31eb6 0x260c00b896f001a 0x16e41648995001e 0x271403d80050ae2) (w 0xc4eb89d90ce2 0x1db47bc400d8032 0x13e48278d9d129a 0x3c00989a2801f)) (q (w 0x1ad4072889510f2 0xc22187c713b2 0x40c400e80d88023 0x3c6ce894d0e1a) (w 0x4e44a800f89f2 0x1400681bf102a 0x2b740578050802f 0x276400880171346))) (q (q (w 0x275c00684430f8e 0x4c4d140118006 0x25bc01d8013902a 0x3422181bf0022) (w 0x3600c800513ae 0x1092008c08701b5 0x85421d84eb0122 0x204c4e84017804e)) (q (w 0xa4c00b88cd003f 0x106c1e5801110f2 0x19f4015846101be 0xc4ec89950cae) (w 0x20743eb8082802f 0x86255875b0ec2 0x9e2e582911e75 0x33b401082590aee)))))))) (q (q (q (q (q (q (w 0x1444a84ab195a 0x5c4c1834b138a 0x15c42dc807b001a 0x3dc3ad40218032) (w 0x15dc27e820104b2 0x16fc3e081f705a2 0xa669784ab11aa 0xa467685771825)) (q (w 0x8446a88950f82 0x260c4e280050956 0x16e403d800d002e 0x23ea010c0190ae2) (w 0x57c05480090996 0x5940ab84070376 0x1840fe885500e6 0x260c4e2800505a2))) (q (q (w 0x15c42dc807b002e 0x1dc4e884650a36 0x26544ec80211346 0x2600c8003001a) (w 0x57c12a849b1ee5 0x1dbc42a89fd140e 0x16fc00480610eda 0x268c03b851b13a2)) (q (w 0x27644e280050042 0x3400b8983132a 0xc2b885b900f6 0x5c4c182250032) (w 0x1ec00685710b72 0xf9401240098032 0x3584683401780ca 0x5c010d0711a1e)))) (q (q (q (w 0x34bc16782d10522 0x25bc4ca89c5001a 0x36200bc00900f6 0x3fc00e8c990322) (w 0x1dc44fe871104b2 0x1421380170eda 0x139c44a4017823e 0x271400280171306)) (q (w 0x5e004800d12de 0x313407880f30e75 0xa4411582350142 0x33b479d805504fa) (w 0x30405183e3004a 0x16fc01989830836 0x142b885b9002e 0x265432b89c5001a))) (q (q (w 0x2403d896f13b2 0x359200bc0190006 0xae43c80298526 0x23a00bc00d002e) (w 0x146c004865708be 0x27644ca80171346 0xf5403540178006 0x27fc52b8191021a)) (q (w 0xa444e280651b56 0xb3c1488021059e 0xbfc4e2800505a2 0x25bc03d80171306) (w 0x860068ced0012 0x36fc31b87c5021d 0x2c0c12a8259144a 0x1dc44fe87e9140e))))) (q (q (q (q (w 0x33b4010876d0ede 0x27140068555000a 0x1ec00b898305fe 0x3404d800912de) (w 0x260c004896f0ae2 0x142004c005002e 0x7a00bc0a3006e 0x5c43c8293006e)) (q (w 0x4a010c00313b2 0x244ec8005002e 0x268a009c003084e 0x4c43c80290042) (w 0x3c7a009c00d00f6 0x2cc400e8ca512be 0x1d6c3b0881d0e2a 0x9c0828259181e))) (q (q (w 0x260c4e2800519da 0x1ec00680090026 0x1040374013912a 0x15ec0c78815017a) (w 0x271400680050652 0x1ec009896f0012 0x361e580108013 0x282008c00900d1)) (q (w 0x2fc2ab80f10016 0x28c33880eb0062 0x27644ca80e91346 0x2e00180190022) (w 0x3d43988eed0fb5 0x34bc16889cb0402 0x211453482de8027 0x1f5c7b38d911aee)))) (q (q (q (w 0x1dcc3ba8a071012 0x9402f80130ede 0x275c44a85bf07c6 0x344d1896f0016) (w 0x26c44e2800501d2 0x27444ca800913b2 0x2e00180190022 0x1f42006c009014d)) (q (w 0x4e2548cd7008e 0x9cc27e8cdd0fb5 0x127468b8042802f 0x2dc5684021802e) (w 0x9b400b80211736 0x18c02f820101aa 0x20bc52b82d10392 0xbfc2fd809d0672))) (q (q (w 0x25bc44a801307c6 0x26c44e28005001a 0x19c08f801113a2 0x4e00c80090016) (w 0x20741ed878d1b69 0xb7a010c2ff06d2 0x961008d1d054a 0x295c59780c91899)) (q (w 0x8401283d30476 0x80419d873b0f12 0x34bc16782d11396 0x3ba2010c2ff0b7e) (w 0x35c06480fd1b52 0x2cbc13887110522 0x843b787711e3a 0x1c03889d712de)))))) (q (q (q (q (w 0x2c03380131346 0x27644d889c5000a 0x444e880091376 0x5a003c0030032) (w 0x3e92005c459024a 0x12443ed80c50e2e 0x80439d800b16ae 0xb3c168828f0502)) (q (w 0x314772400b87c6 0x3fc00e8da9066e 0x1dc44fe871104b2 0x268c44a800b0eda) (w 0x244e28005062a 0x44003887913a2 0x26544eb800d12de 0x52005c00313b2))) (q (q (w 0xbfc02289a302a2 0x25bc00580671f7a 0x19544d889d7001a 0x26544ec80091376) (w 0x1c43c801113a2 0x19a005c0190006 0x1c4049896f0f42 0x2c01589a30a36)) (q (w 0x444e8800710f2 0x26ec4ec89b1132a 0x1e00c80030012 0x367438682790205) (w 0x109c44a84f9001e 0x19a005c005000e 0x1c004800b00fa 0x4d400080388017)))) (q (q (q (w 0x107c20e83350142 0x55c39c80cf0c96 0x7c4ad827d10aa 0x275c00889d11362) (w 0x110c006896f0076 0x268c26b80a3000e 0x3cea000c0190016 0x16fc00088790526)) (q (w 0x344b7803b13ae 0x2c4d180070886 0x644d8801113a2 0x2405a89ba8003) (w 0x3fc597870e801b 0xb1c6268cd8801f 0x8c1e7827514ae 0x1fc040880b0a92))) (q (q (w 0x30c06481490286 0x12d442a8157001e 0x330423a849b0946 0x341a582ff0f3a) (w 0x7c676802704fa 0x27644e280050592 0x25c00589a31376 0xb443c84110886)) (q (w 0x26c4004800100ce 0x6400889d1000e 0x14c00d80530006 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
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
  intro h11 h12 h16 h20 h27 h28 h31 h44 h58 h59 h64 h79 h92 h116 h122 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1191,Z2052,Z2841⟩,⟨⟨Z288,(R (R Z3963 u20 20) u79 79),Z288,Z288⟩,Z1503,(R u37 Z2284 37),Z3168⟩,⟨⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z4039,(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44)⟩,Z1727,Z2394,Z3353⟩,⟨⟨Z922,Z4120,Z922,Z922⟩,(R u37 Z1906 37),(R u116 Z2626 116),Z3642⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1225,(R u121 Z2102 121),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z400,Z3984,Z400,Z400⟩,Z1529,Z2333,(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨⟨Z676,Z4070,Z676,Z676⟩,Z1763,Z2425,Z3458⟩,⟨⟨(R u116 (R u92 Z1030 92) 116),Z4137,(R u116 (R u92 Z1030 92) 116),(R u116 (R u92 Z1030 92) 116)⟩,Z1957,(R u116 Z2690 116),Z3670⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3901,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1296,(R Z2169 u122 122),(R u121 Z2938 121)⟩,⟨⟨Z455,Z4003,Z455,Z455⟩,Z1552,Z2353,Z3298⟩,⟨⟨Z719,Z4086,Z719,Z719⟩,Z1808,Z2470,Z3525⟩,⟨⟨(R u85 Z1073 85),Z4154,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u101 Z1995 101),Z2765,Z3735⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3944,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u92 Z1438 92),Z2251,(R u116 (R u92 Z3096 92) 116)⟩,⟨⟨Z491,(R Z4022 u20 20),Z491,Z491⟩,(R u92 Z1651 92),Z2373,Z3317⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4103,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u116 Z1847 116),(R (R Z2565 u52 52) u58 58),Z3578⟩,⟨(R u85 Z1112 85),Z2027,Z2802,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1203 u20 20),Z2057,Z2852⟩,⟨⟨(R Z298 u69 69),(R Z3968 u79 79),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1511,(R u101 Z2304 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z619,Z4043,Z619,Z619⟩,Z1734,Z2400,Z3415⟩,⟨⟨Z933,Z4124,Z933,Z933⟩,(R u37 Z1913 37),(R u116 Z2677 116),Z3651⟩⟩,⟨⟨⟨Z61,Z3877,Z61,Z61⟩,Z1230,Z2135,(R u116 Z2898 116)⟩,⟨⟨Z404,Z3991,Z404,Z404⟩,Z1536,Z2340,Z3259⟩,⟨⟨Z690,Z4074,Z690,Z690⟩,Z1773,(R Z2433 u79 79),Z3467⟩,⟨⟨(R u21 Z1046 21),Z4141,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u37 Z1961 37),(R u116 Z2695 116),Z3707⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3906,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1312 u28 28) u58 58),(R (R (R Z2193 u11 11) u44 44) u59 59),(R u121 Z2942 121)⟩,⟨⟨(R u12 Z463 12),Z4009,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1606,Z2358,Z3302⟩,⟨⟨Z723,Z4090,Z723,Z723⟩,Z1817,Z2483,Z3550⟩,⟨⟨(R u21 Z1078 21),Z4158,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u101 Z1999 101),Z2770,Z3749⟩⟩,⟨⟨⟨Z173,Z3949,Z173,Z173⟩,(R u92 (R (R Z1445 u76 76) u91 91) 92),Z2257,(R u57 Z3111 57)⟩,⟨⟨Z503,(R Z4026 u20 20),Z503,Z503⟩,(R u37 (R u1 Z1672 1) 37),Z2377,Z3322⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4107,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 Z1873 37),(R u116 Z2579 116),Z3604⟩,⟨(R u21 Z1133 21),Z2031,Z2811,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1215,(R u57 Z2067 57),Z2856⟩,⟨⟨Z317,(R Z3972 u79 79),Z317,Z317⟩,Z1515,(R u101 Z2316 101),(R Z3206 u122 122)⟩,⟨⟨Z651,(R Z4047 u60 60),Z651,Z651⟩,Z1750,Z2406,Z3434⟩,⟨⟨(R u27 Z956 27),Z4128,(R u27 Z956 27),(R u27 Z956 27)⟩,(R u101 Z1934 101),(R u116 Z2681 116),Z3656⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u57 Z1245 57),(R Z2142 u58 58),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z434 65),Z3995,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1542,Z2344,Z3263⟩,⟨⟨Z700,Z4078,Z700,Z700⟩,Z1785,(R (R Z2456 u44 44) u64 64),Z3500⟩,⟨⟨(R u85 Z1060 85),(R Z4145 u60 60),(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u37 Z1971 37),(R u37 (R u21 Z2719 21) 37),Z3713⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3911,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1339 u122 122),Z2215,(R u121 Z3027 121)⟩,⟨⟨(R u12 Z471 12),Z4013,(R u12 Z471 12),(R u12 Z471 12)⟩,(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),Z2365,Z3306⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z4095,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,Z1825,Z2487,Z3566⟩,⟨⟨(R u21 Z1085 21),(R Z4162 u60 60),(R u21 Z1085 21),(R u21 Z1085 21)⟩,Z2016,Z2778,Z3759⟩⟩,⟨⟨⟨Z180,Z3953,Z180,Z180⟩,(R u85 Z1481 85),Z2266,(R u121 Z3132 121)⟩,⟨⟨(R Z507 u76 76),(R Z4030 u20 20),(R Z507 u76 76),(R Z507 u76 76)⟩,(R u101 (R u65 Z1698 65) 101),Z2385,Z3328⟩,⟨⟨Z883,Z4112,Z883,Z883⟩,(R u101 Z1889 101),Z2594,Z3616⟩,⟨(R u85 Z1158 85),Z2044,Z2815,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1219,(R u57 Z2080 57),Z2875⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R Z3980 u79 79),(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,Z1519,Z2325,Z3211⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4066,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1756,Z2413,Z3445⟩,⟨⟨(R Z984 u91 91),Z4132,(R Z984 u91 91),(R Z984 u91 91)⟩,(R u101 Z1938 101),(R u116 Z2686 116),Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1271 121),(R Z2164 u122 122),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z443 65),Z3999,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1546,Z2348,Z3294⟩,⟨⟨Z709,Z4082,Z709,Z709⟩,Z1796,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3519⟩,⟨⟨(R u85 Z1065 85),Z4150,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u101 Z1985 101),(R u101 (R u85 Z2745 85) 101),Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3940 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u31 31) u59 59),Z2220,(R u121 Z3039 121)⟩,⟨⟨(R u12 Z475 12),(R Z4017 u20 20),(R u12 Z475 12),(R u12 Z475 12)⟩,(R u92 Z1638 92),Z2369,Z3310⟩,⟨⟨Z819,Z4099,Z819,Z819⟩,(R Z1841 u52 52),Z2541,Z3572⟩,⟨⟨(R u85 Z1107 85),(R Z4166 u60 60),(R u85 Z1107 85),(R u85 Z1107 85)⟩,Z2022,Z2796,Z3763⟩⟩,⟨⟨⟨Z261,(R Z3958 u60 60),Z261,Z261⟩,(R u85 Z1490 85),(R Z2275 u76 76),(R u121 Z3144 121)⟩,⟨⟨(R (R (R Z563 u76 76) u79 79) u91 91),Z4035,(R (R (R Z563 u76 76) u79 79) u91 91),(R (R (R Z563 u76 76) u79 79) u91 91)⟩,Z1723,Z2389,Z3337⟩,⟨⟨(R Z905 u20 20),Z4116,(R Z905 u20 20),(R Z905 u20 20)⟩,(R u101 Z1895 101),(R (R Z2616 u52 52) u59 59),Z3620⟩,⟨(R u85 Z1170 85),Z2048,Z2829,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1196,Z2053,Z2849⟩,⟨⟨Z289,(R Z3964 u79 79),Z289,Z289⟩,Z1504,(R u37 Z2285 37),Z3178⟩,⟨⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),Z4040,(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44)⟩,Z1728,Z2395,Z3388⟩,⟨⟨Z924,(R Z4121 u60 60),Z924,Z924⟩,(R u37 Z1907 37),Z2646,Z3644⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1226,(R u121 Z2106 121),(R u116 Z2886 116)⟩,⟨⟨Z401,Z3987,Z401,Z401⟩,Z1530,Z2335,(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨Z678,Z4071,Z678,Z678⟩,Z1765,(R Z2430 u79 79),Z3460⟩,⟨⟨(R u116 (R u92 Z1033 92) 116),(R Z4138 u60 60),(R u116 (R u92 Z1033 92) 116),(R u116 (R u92 Z1033 92) 116)⟩,Z1958,(R u116 Z2691 116),Z3672⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3903,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1305,Z2170,(R u121 Z2939 121)⟩,⟨⟨Z459,Z4004,Z459,Z459⟩,Z1583,Z2354,Z3299⟩,⟨⟨Z720,Z4087,Z720,Z720⟩,Z1810,Z2471,Z3528⟩,⟨⟨(R u85 (R Z1075 u69 69) 85),Z4155,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 Z1996 101),Z2766,Z3742⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3946,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u92 (R (R Z1441 u76 76) u91 91) 92),Z2252,(R u92 Z3097 92)⟩,⟨⟨Z492,(R Z4023 u20 20),Z492,Z492⟩,Z1656,Z2374,Z3318⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4104,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u116 Z1856 116),(R Z2566 u58 58),Z3579⟩,⟨Z1129,Z2028,Z2803,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1205 u20 20),Z2058,Z2853⟩,⟨⟨Z300,(R Z3969 u79 79),Z300,Z300⟩,Z1512,(R u101 Z2310 101),(R Z3183 u58 58)⟩,⟨⟨Z621,Z4044,Z621,Z621⟩,Z1735,Z2401,Z3417⟩,⟨⟨Z936,Z4125,Z936,Z936⟩,Z1931,(R u116 Z2678 116),Z3652⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1235,(R (R Z2138 u44 44) u58 58),Z2909⟩,⟨⟨Z405,Z3992,Z405,Z405⟩,Z1539,Z2341,Z3260⟩,⟨⟨(R Z694 u16 16),Z4075,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1774,(R Z2434 u79 79),Z3488⟩,⟨⟨(R u21 Z1050 21),Z4142,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u37 Z1962 37),(R u116 Z2696 116),Z3708⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3907,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1314 u28 28) u58 58),(R (R (R Z2194 u11 11) u44 44) u59 59),(R u121 Z2944 121)⟩,⟨⟨Z465,Z4010,Z465,Z465⟩,(R (R (R Z1627 u16 16) u28 28) u31 31),Z2359,Z3303⟩,⟨⟨(R (R (R Z745 u11 11) u16 16) u31 31),Z4091,(R (R (R Z745 u11 11) u16 16) u31 31),(R (R (R Z745 u11 11) u16 16) u31 31)⟩,Z1818,Z2484,Z3551⟩,⟨⟨(R u21 Z1080 21),Z4159,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 Z2000 101),Z2771,Z3752⟩⟩,⟨⟨⟨Z174,Z3950,Z174,Z174⟩,(R u21 Z1452 21),Z2260,(R u57 Z3112 57)⟩,⟨⟨Z504,(R Z4027 u20 20),Z504,Z504⟩,(R u37 (R u1 Z1677 1) 37),Z2379,Z3323⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4108,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 Z1875 37),(R u116 Z2583 116),Z3613⟩,⟨(R u21 Z1141 21),Z2033,Z2812,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3835,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1216,(R u57 Z2070 57),Z2859⟩,⟨⟨(R Z323 u5 5),(R Z3977 u79 79),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1516,(R u101 Z2317 101),(R Z3207 u122 122)⟩,⟨⟨Z654,Z4048,Z654,Z654⟩,Z1752,Z2408,Z3436⟩,⟨⟨(R Z959 u20 20),Z4129,(R Z959 u20 20),(R Z959 u20 20)⟩,(R u101 Z1935 101),(R u116 Z2682 116),Z3658⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 (R u27 Z1248 27) 57),(R (R Z2143 u44 44) u58 58),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z437 65),Z3996,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1543,Z2345,Z3291⟩,⟨⟨Z701,Z4079,Z701,Z701⟩,Z1787,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3501⟩,⟨⟨(R u85 Z1061 85),Z4147,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u37 Z1972 37),(R u37 (R u21 Z2720 21) 37),Z3715⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3912,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2217,(R u121 Z3028 121)⟩,⟨⟨(R u12 Z472 12),Z4014,(R u12 Z472 12),(R u12 Z472 12)⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2366,Z3307⟩,⟨⟨(R (R (R Z749 u11 11) u16 16) u31 31),Z4096,(R (R (R Z749 u11 11) u16 16) u31 31),(R (R (R Z749 u11 11) u16 16) u31 31)⟩,Z1831,Z2488,Z3568⟩,⟨⟨Z1102,Z4163,Z1102,Z1102⟩,Z2017,Z2790,Z3760⟩⟩,⟨⟨⟨Z186,Z3954,Z186,Z186⟩,(R u85 Z1484 85),(R Z2271 u76 76),(R u121 Z3137 121)⟩,⟨⟨(R Z509 u76 76),(R (R Z4031 u20 20) u60 60),(R Z509 u76 76),(R Z509 u76 76)⟩,(R u101 (R u65 Z1703 65) 101),Z2386,Z3329⟩,⟨⟨Z901,Z4113,Z901,Z901⟩,(R u101 Z1890 101),Z2610,Z3617⟩,⟨(R u85 Z1159 85),Z2045,Z2823,Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3861,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1220,(R u121 Z2093 121),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z3981 u20 20),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1520,Z2329,Z3225⟩,⟨⟨(R Z669 u69 69),Z4067,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1758,Z2414,Z3446⟩,⟨⟨(R Z986 u91 91),Z4133,(R Z986 u91 91),(R Z986 u91 91)⟩,(R u101 Z1939 101),(R u116 Z2687 116),Z3665⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,(R Z1282 u91 91),(R Z2166 u122 122),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z446 65),Z4000,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1547,Z2349,Z3295⟩,⟨⟨Z710,Z4083,Z710,Z710⟩,Z1798,Z2464,Z3521⟩,⟨⟨(R u85 Z1066 85),(R Z4151 u60 60),(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u101 Z1986 101),(R u101 (R u85 Z2746 85) 101),Z3721⟩⟩,⟨⟨⟨Z139,Z3941,Z139,Z139⟩,(R u92 Z1431 92),Z2221,(R u92 Z3085 92)⟩,⟨⟨Z478,(R Z4019 u20 20),Z478,Z478⟩,(R u92 Z1639 92),Z2370,Z3312⟩,⟨⟨Z823,Z4100,Z823,Z823⟩,(R (R Z1842 u44 44) u52 52),Z2560,Z3574⟩,⟨⟨(R u85 Z1108 85),Z4167,(R u85 Z1108 85),(R u85 Z1108 85)⟩,Z2023,Z2797,Z3764⟩⟩,⟨⟨⟨Z262,Z3959,Z262,Z262⟩,(R u85 Z1493 85),Z2276,Z3155⟩,⟨⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),Z4036,(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28)⟩,Z1724,Z2390,Z3339⟩,⟨⟨(R Z906 u20 20),Z4117,(R Z906 u20 20),(R Z906 u20 20)⟩,(R u101 Z1898 101),(R (R Z2618 u52 52) u59 59),Z3632⟩,⟨Z1180,Z2049,Z2830,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3827,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1197,Z2054,Z2850⟩,⟨⟨Z293,(R Z3966 u79 79),Z293,Z293⟩,Z1506,(R u37 Z2287 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4041,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,Z1729,Z2398,Z3390⟩,⟨⟨Z930,Z4122,Z930,Z930⟩,(R u37 Z1910 37),(R u116 Z2674 116),Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1227,(R u121 Z2109 121),(R u116 Z2890 116)⟩,⟨⟨Z402,Z3988,Z402,Z402⟩,Z1532,Z2336,Z3257⟩,⟨⟨Z681,Z4072,Z681,Z681⟩,Z1770,(R Z2431 u79 79),Z3463⟩,⟨⟨(R u116 (R u92 Z1035 92) 116),Z4139,(R u116 (R u92 Z1035 92) 116),(R u116 (R u92 Z1035 92) 116)⟩,(R u37 Z1959 37),(R u116 Z2692 116),Z3680⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3904,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1310 u28 28) u58 58),Z2181,(R u121 Z2940 121)⟩,⟨⟨(R u12 Z460 12),Z4007,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1588,Z2355,Z3300⟩,⟨⟨Z721,Z4088,Z721,Z721⟩,Z1811,Z2478,Z3545⟩,⟨⟨Z1076,(R Z4156 u60 60),Z1076,Z1076⟩,(R u101 Z1997 101),Z2767,Z3746⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3947,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u92 (R (R Z1443 u76 76) u91 91) 92),Z2254,Z3105⟩,⟨⟨Z495,(R Z4024 u20 20),Z495,Z495⟩,Z1659,Z2375,Z3319⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4105,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u116 Z1860 116),(R (R Z2567 u52 52) u58 58),Z3602⟩,⟨(R u21 Z1130 21),Z2029,Z2804,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1213,Z2060,Z2854⟩,⟨⟨Z308,(R Z3970 u79 79),Z308,Z308⟩,Z1513,(R u101 Z2311 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z622,Z4045,Z622,Z622⟩,Z1737,Z2402,Z3432⟩,⟨⟨(R u27 Z953 27),Z4126,(R u27 Z953 27),(R u27 Z953 27)⟩,(R u101 Z1932 101),(R u116 Z2679 116),Z3653⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u57 (R u27 Z1239 27) 57),(R (R Z2140 u44 44) u58 58),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z411 1),Z3993,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1540,Z2342,Z3261⟩,⟨⟨(R Z697 u16 16),(R Z4076 u60 60),(R Z697 u16 16),(R Z697 u16 16)⟩,Z1775,Z2435,Z3491⟩,⟨⟨(R u21 Z1052 21),Z4143,(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R u37 Z1969 37),(R u37 (R u21 Z2710 21) 37),Z3710⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3908,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u92 Z1317 92),(R (R (R Z2195 u11 11) u44 44) u59 59),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z469,(R Z4011 u60 60),Z469,Z469⟩,(R (R (R Z1628 u28 28) u31 31) u64 64),Z2361,Z3304⟩,⟨⟨(R (R Z746 u11 11) u16 16),Z4092,(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,Z1819,Z2485,Z3563⟩,⟨⟨(R u21 Z1081 21),Z4160,(R u21 Z1081 21),(R u21 Z1081 21)⟩,Z2009,Z2776,Z3756⟩⟩,⟨⟨⟨Z177,Z3951,Z177,Z177⟩,(R u21 Z1455 21),Z2261,(R u57 Z3117 57)⟩,⟨⟨Z505,(R Z4028 u20 20),Z505,Z505⟩,(R u37 (R u1 Z1678 1) 37),Z2382,Z3325⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4110,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u37 Z1879 37),Z2586,Z3614⟩,⟨(R u21 Z1142 21),Z2034,Z2813,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3839,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1217,(R u57 Z2074 57),Z2863⟩,⟨⟨Z332,(R (R Z3978 u60 60) u79 79),Z332,Z332⟩,Z1517,(R u101 Z2320 101),(R Z3209 u122 122)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4049,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1753,Z2409,Z3437⟩,⟨⟨Z981,(R Z4130 u60 60),Z981,Z981⟩,(R u101 Z1936 101),(R u116 Z2683 116),Z3660⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2148,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z440 65),Z3997,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1544,Z2346,Z3292⟩,⟨⟨Z706,Z4080,Z706,Z706⟩,Z1788,(R (R Z2459 u16 16) u64 64),Z3505⟩,⟨⟨(R u85 Z1062 85),Z4148,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u37 Z1974 37),(R u101 (R u85 Z2736 85) 101),Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3915 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u31 31) u59 59),Z2218,(R u121 Z3036 121)⟩,⟨⟨(R u12 Z473 12),Z4015,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u92 Z1633 92),Z2367,Z3308⟩,⟨⟨Z817,(R Z4097 u60 60),Z817,Z817⟩,(R (R Z1839 u44 44) u52 52),(R u57 Z2490 57),Z3569⟩,⟨⟨(R u85 Z1105 85),Z4164,(R u85 Z1105 85),(R u85 Z1105 85)⟩,Z2018,Z2793,Z3761⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3955,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1487 85),(R Z2273 u76 76),(R u121 Z3138 121)⟩,⟨⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R Z4032 u20 20),(R (R (R Z559 u76 76) u79 79) u91 91),(R (R (R Z559 u76 76) u79 79) u91 91)⟩,(R u101 (R u65 Z1704 65) 101),Z2387,Z3331⟩,⟨⟨Z903,Z4114,Z903,Z903⟩,(R u101 Z1891 101),Z2613,Z3618⟩,⟨(R u85 Z1166 85),Z2046,Z2824,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1222,(R u121 Z2096 121),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z353,(R Z3982 u20 20),Z353,Z353⟩,Z1524,Z2330,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4068,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1760,Z2416,Z3449⟩,⟨⟨(R u116 (R u92 Z1024 92) 116),Z4134,(R u116 (R u92 Z1024 92) 116),(R u116 (R u92 Z1024 92) 116)⟩,(R u101 Z1940 101),(R u116 Z2688 116),Z3666⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3899,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1288,(R Z2167 u122 122),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z449 65),Z4001,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1549,Z2351,Z3296⟩,⟨⟨Z715,Z4084,Z715,Z715⟩,Z1799,Z2465,Z3522⟩,⟨⟨(R u85 Z1068 85),Z4152,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u101 Z1987 101),Z2753,Z3722⟩⟩,⟨⟨⟨Z141,Z3942,Z141,Z141⟩,(R u92 Z1433 92),Z2222,(R u116 (R u92 Z3087 92) 116)⟩,⟨⟨Z479,(R Z4020 u20 20),Z479,Z479⟩,(R u92 Z1644 92),Z2371,Z3314⟩,⟨⟨(R (R Z824 u76 76) u79 79),Z4101,(R (R Z824 u76 76) u79 79),(R (R Z824 u76 76) u79 79)⟩,(R (R Z1843 u44 44) u52 52),(R (R Z2562 u52 52) u58 58),Z3575⟩,⟨(R u85 Z1109 85),Z2025,Z2798,Z3775⟩⟩,⟨⟨⟨Z284,Z3960,Z284,Z284⟩,Z1500,(R u37 Z2278 37),Z3158⟩,⟨⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),Z4037,(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44)⟩,Z1725,Z2391,Z3341⟩,⟨⟨(R Z907 u20 20),Z4118,(R Z907 u20 20),(R Z907 u20 20)⟩,(R u101 (R Z1904 u69 69) 101),(R (R Z2619 u52 52) u59 59),Z3635⟩,⟨Z1182,Z2050,Z2837,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3828,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1202,Z2055,Z2851⟩,⟨⟨(R Z296 u69 69),(R Z3967 u79 79),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1507,Z2299,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z618,Z4042,Z618,Z618⟩,Z1732,Z2399,Z3401⟩,⟨⟨Z932,Z4123,Z932,Z932⟩,(R u37 Z1911 37),(R u116 Z2675 116),Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1228,Z2117,(R u116 Z2897 116)⟩,⟨⟨Z403,Z3989,Z403,Z403⟩,Z1533,Z2339,Z3258⟩,⟨⟨Z689,Z4073,Z689,Z689⟩,Z1771,(R Z2432 u79 79),Z3465⟩,⟨⟨(R u21 Z1044 21),Z4140,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u37 Z1960 37),(R u116 Z2693 116),Z3689⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3905,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2191 u44 44) u59 59),(R u121 Z2941 121)⟩,⟨⟨(R u12 Z462 12),Z4008,(R u12 Z462 12),(R u12 Z462 12)⟩,(R (R Z1600 u79 79) u91 91),Z2356,Z3301⟩,⟨⟨Z722,Z4089,Z722,Z722⟩,Z1814,Z2482,Z3546⟩,⟨⟨(R u21 Z1077 21),(R Z4157 u60 60),(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 Z1998 101),Z2768,Z3747⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3948,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u92 (R (R Z1444 u76 76) u91 91) 92),Z2255,(R u57 Z3106 57)⟩,⟨⟨Z502,(R Z4025 u20 20),Z502,Z502⟩,(R u37 (R u1 Z1666 1) 37),Z2376,Z3321⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4106,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1866,(R u116 Z2568 116),Z3603⟩,⟨(R u21 Z1132 21),Z2030,Z2806,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1214,Z2064,Z2855⟩,⟨⟨Z309,(R Z3971 u79 79),Z309,Z309⟩,Z1514,(R u101 Z2313 101),(R Z3205 u122 122)⟩,⟨⟨(R Z643 u5 5),Z4046,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1749,Z2404,Z3433⟩,⟨⟨(R u27 Z954 27),Z4127,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1933 101),(R u116 Z2680 116),Z3654⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u57 Z1242 57),(R (R Z2141 u44 44) u58 58),(R u57 Z2924 57)⟩,⟨⟨(R Z429 u11 11),Z3994,(R Z429 u11 11),(R Z429 u11 11)⟩,Z1541,Z2343,Z3262⟩,⟨⟨Z698,Z4077,Z698,Z698⟩,Z1782,Z2437,Z3495⟩,⟨⟨(R u21 (R Z1059 u5 5) 21),Z4144,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u37 Z1970 37),(R u37 (R u21 Z2716 21) 37),Z3712⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3910,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u92 Z1326 92),(R (R Z2196 u11 11) u59 59),(R u121 Z3026 121)⟩,⟨⟨(R u12 Z470 12),(R Z4012 u60 60),(R u12 Z470 12),(R u12 Z470 12)⟩,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),Z2362,Z3305⟩,⟨⟨(R (R (R Z747 u11 11) u16 16) u31 31),Z4093,(R (R (R Z747 u11 11) u16 16) u31 31),(R (R (R Z747 u11 11) u16 16) u31 31)⟩,Z1822,Z2486,Z3564⟩,⟨⟨(R u21 Z1083 21),Z4161,(R u21 Z1083 21),(R u21 Z1083 21)⟩,Z2011,Z2777,Z3758⟩⟩,⟨⟨⟨Z179,Z3952,Z179,Z179⟩,(R u85 Z1475 85),Z2263,(R u57 Z3118 57)⟩,⟨⟨(R Z506 u76 76),(R Z4029 u20 20),(R Z506 u76 76),(R Z506 u76 76)⟩,(R u101 (R u65 Z1692 65) 101),Z2383,Z3327⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4111 u60 60),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u37 (R Z1888 u5 5) 37),(R Z2592 u122 122),Z3615⟩,⟨(R u85 Z1157 85),Z2042,Z2814,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3841,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1218,(R u57 Z2076 57),Z2869⟩,⟨⟨Z333,(R Z3979 u79 79),Z333,Z333⟩,Z1518,(R u101 Z2322 101),(R Z3210 u122 122)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4065,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1755,Z2411,Z3439⟩,⟨⟨(R Z983 u91 91),Z4131,(R Z983 u91 91),(R Z983 u91 91)⟩,(R u101 Z1937 101),(R u116 Z2684 116),Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 Z1268 121),Z2161,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z441 65),Z3998,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1545,Z2347,Z3293⟩,⟨⟨Z707,Z4081,Z707,Z707⟩,Z1791,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3517⟩,⟨⟨(R u85 Z1064 85),Z4149,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1983,(R u101 (R u85 Z2742 85) 101),Z3718⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3916,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2219,(R u121 Z3037 121)⟩,⟨⟨(R u12 Z474 12),Z4016,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1635,Z2368,Z3309⟩,⟨⟨Z818,(R Z4098 u60 60),Z818,Z818⟩,(R Z1840 u44 44),Z2537,Z3570⟩,⟨⟨(R u85 Z1106 85),(R Z4165 u60 60),(R u85 Z1106 85),(R u85 Z1106 85)⟩,Z2019,Z2794,Z3762⟩⟩,⟨⟨⟨Z247,Z3957,Z247,Z247⟩,(R u85 Z1488 85),(R Z2274 u76 76),(R u121 Z3143 121)⟩,⟨⟨(R (R (R Z561 u76 76) u79 79) u91 91),(R Z4033 u20 20),(R (R (R Z561 u76 76) u79 79) u91 91),(R (R (R Z561 u76 76) u79 79) u91 91)⟩,Z1712,Z2388,Z3333⟩,⟨⟨(R Z904 u20 20),Z4115,(R Z904 u20 20),(R Z904 u20 20)⟩,(R u101 Z1894 101),(R (R Z2615 u52 52) u59 59),Z3619⟩,⟨(R u85 Z1169 85),Z2047,Z2826,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1224,(R u121 Z2100 121),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z372,Z3983,Z372,Z372⟩,Z1525,Z2332,(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨⟨Z671,Z4069,Z671,Z671⟩,Z1761,Z2420,Z3454⟩,⟨⟨(R u92 Z1026 92),Z4136,(R u92 Z1026 92),(R u92 Z1026 92)⟩,(R u101 Z1941 101),(R u116 Z2689 116),Z3668⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3900 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1294,(R Z2168 u122 122),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z450 65),Z4002,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1550,Z2352,Z3297⟩,⟨⟨Z718,Z4085,Z718,Z718⟩,Z1800,Z2466,Z3524⟩,⟨⟨(R u85 Z1069 85),Z4153,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z1988 101),Z2764,Z3724⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z3943 u20 20),(R u12 Z150 12),(R u12 Z150 12)⟩,(R u92 Z1435 92),Z2250,(R u92 Z3088 92)⟩,⟨⟨Z484,(R Z4021 u20 20),Z484,Z484⟩,(R u92 Z1649 92),Z2372,Z3315⟩,⟨⟨(R (R Z826 u76 76) u79 79),Z4102,(R (R Z826 u76 76) u79 79),(R (R Z826 u76 76) u79 79)⟩,(R (R Z1844 u44 44) u52 52),(R (R Z2563 u52 52) u58 58),Z3577⟩,⟨(R u85 Z1111 85),Z2026,Z2799,Z3776⟩⟩,⟨⟨⟨Z287,(R Z3962 u79 79),Z287,Z287⟩,Z1501,(R u37 Z2281 37),Z3166⟩,⟨⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),Z4038,(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44)⟩,Z1726,Z2392,Z3351⟩,⟨⟨Z920,Z4119,Z920,Z920⟩,Z1905,(R Z2620 u59 59),Z3641⟩,⟨Z1190,Z2051,Z2840,Z3824⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
