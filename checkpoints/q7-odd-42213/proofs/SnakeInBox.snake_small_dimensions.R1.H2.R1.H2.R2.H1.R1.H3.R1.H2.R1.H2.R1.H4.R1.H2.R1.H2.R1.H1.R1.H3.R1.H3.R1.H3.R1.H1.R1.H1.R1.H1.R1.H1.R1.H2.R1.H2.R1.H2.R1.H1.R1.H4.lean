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
private def s2513485 : Store4 := (node (node (node (node (node (lf 155655) (lf 97926681115943859833552900) (lf 16711999689) (lf 3506547)) (node (lf 3556941843) (lf 7449731143) (lf 811059) (lf 2031779)) (node (lf 6912532487) (lf 188022797295698) (lf 141304224751809) (lf 14227955796)) (node (lf 499771) (lf 139103053652125) (lf 3178821) (lf 499771))) (node (node (lf 10000343173) (lf 127008023060679) (lf 1007723) (lf 11275468816)) (node (lf 810733704834072708) (lf 53331750412361) (lf 16577781975) (lf 17047027838)) (node (lf 4094009381) (lf 136903762043081) (lf 3416479) (lf 131956428636256)) (node (lf 139100906021021) (lf 123710025195735) (lf 3375445) (lf 139100906021021))) (node (node (lf 1140924421) (lf 14027399365) (lf 139104396091565) (lf 16644276252)) (node (lf 119859250954395) (lf 132506252353737) (lf 68727732019293) (lf 123158187999296)) (node (lf 62126769446959) (lf 53332555817045) (lf 3522847) (lf 2031723)) (node (lf 1040449) (lf 193520556802128) (lf 3318163) (lf 1040449))) (node (node (lf 113811198713999) (lf 7315628109) (lf 140203773452463) (lf 876574)) (node (lf 105563922071696) (lf 14698569875) (lf 1153061709118619886) (lf 15436636262)) (node (lf 1482805) (lf 105181121531399715726917660) (lf 3424565) (lf 1482805)) (node (lf 581699) (lf 1603336999258325028) (lf 3457383) (lf 581699)))) (node (node (node (lf 1597573) (lf 125908377247941) (lf 16175112361) (lf 3219847)) (node (lf 5704491029) (lf 100949364644900102929432590) (lf 2023651) (lf 1597608)) (node (lf 1384585) (lf 135804653068439) (lf 141303956119745) (lf 138552693194836)) (node (lf 33539064504349) (lf 53332690001999) (lf 3375433) (lf 33539064504349))) (node (node (lf 13221798021) (lf 8486430125394151096454) (lf 2056427) (lf 10469228572)) (node (lf 18790645768) (lf 62128917192781) (lf 2105593) (lf 116560312827956)) (node (lf 15906218149) (lf 136904298930377) (lf 3383707) (lf 126459138850916)) (node (lf 139101174472877) (lf 140202833862863) (lf 3490133) (lf 139101174472877))) (node (node (lf 110510650499207) (lf 12175328519692063703106) (lf 9298240007368015970476) (lf 1335326)) (node (lf 10478164998020038557708) (lf 8855378520966094717072) (lf 1711436586065690684) (lf 15772155968)) (node (lf 106114751783081) (lf 68725718605853) (lf 3227943) (lf 17047576702)) (node (lf 1040443) (lf 9445746397716005191840) (lf 3473761) (lf 1040443))) (node (node (lf 7674638247921714299016) (lf 14027432077) (lf 1974385) (lf 17046683678)) (node (lf 1351843) (lf 1531274456545771588) (lf 141304359002361) (lf 116561655005256)) (node (lf 1387137825643986964) (lf 139103053766869) (lf 3359031) (lf 1387137825643986964)) (node (lf 1630403) (lf 1062975421309026468) (lf 3211631) (lf 1630403)))) (node (node (node (lf 1597587) (lf 47834058006599) (lf 16712081609) (lf 3441021)) (node (lf 29139004465157) (lf 14027448463) (lf 2056371) (lf 15033761888)) (node (lf 1532077) (lf 9076770979996205891734) (lf 3187075) (lf 14362173526)) (node (lf 68723839311925) (lf 53332689936415) (lf 3490121) (lf 68723839311925))) (node (node (lf 9597689991) (lf 40136939708425) (lf 62129722662957) (lf 109961632350236)) (node (lf 18790645768) (lf 123709085573321) (lf 8389615707) (lf 131953475846196)) (node (lf 401455) (lf 6376104027) (lf 3375385) (lf 16644866148)) (node (lf 139100905906333) (lf 1144037465621479630) (lf 3424599) (lf 139100905906333))) (node (node (lf 756683911430455428) (lf 1695939) (lf 62129856897071) (lf 548894)) (node (lf 8117288054694580748428) (lf 5704933395) (lf 1153060609606910172) (lf 139650862661696)) (node (lf 132504104607889) (lf 68725987057741) (lf 3244331) (lf 16913465468)) (node (lf 11732696719620588290078) (lf 1859683) (lf 3195235) (lf 11732696719620588290078))) (node (node (lf 10109185075051814354963) (lf 15906611405) (lf 1657386792661942320) (lf 12885426211)) (node (lf 1351717) (lf 121510330785989) (lf 141304358969585) (lf 13422649416)) (node (lf 20804157478) (lf 139103322218709) (lf 3522871) (lf 20804157478)) (node (lf 55530505183301) (lf 1612345298024710182) (lf 3408241) (lf 55530505183301)))) (node (node (node (lf 4630585349) (lf 56630687948871) (lf 1080990369708572840) (lf 3359103)) (node (lf 117110136283283) (lf 14966972559) (lf 16712130791) (lf 1925288)) (node (lf 1417261) (lf 119311441764553) (lf 3260675) (lf 139652339056726)) (node (lf 68723570810909) (lf 69825364418639) (lf 3260747) (lf 68723570810909))) (node (node (lf 13355901063) (lf 1477220814650114056) (lf 68726792429613) (lf 125354795368476)) (node (lf 50029859676187) (lf 132505178579145) (lf 16980598971) (lf 13087801408)) (node (lf 909359) (lf 14967087323) (lf 3490073) (lf 16644882534)) (node (lf 532539) (lf 1585320401457348688) (lf 3178845) (lf 532539))) (node (node (lf 112710479126669) (lf 1679437) (lf 140203907735783) (lf 14362001438)) (node (lf 106113677893777) (lf 14698586323) (lf 1153060608667254972) (lf 14362001475)) (node (lf 417811) (lf 51132995575837) (lf 3178801) (lf 417811)) (node (lf 106115557105825) (lf 1876069) (lf 3539301) (lf 106115557105825))) (node (node (lf 14161191059) (lf 5436465223) (lf 1007715) (lf 15302156388)) (node (lf 6641602578041397330052) (lf 990909030104334484) (lf 141304358904001) (lf 139651399532616)) (node (lf 16711688361) (lf 139103322218653) (lf 3440961) (lf 16711688361)) (node (lf 55531042086981) (lf 15504023753) (lf 3506545) (lf 55531042086981))))) (node (node (node (node (lf 9518817198302440767492) (lf 117111747322053) (lf 16711999657) (lf 3252619)) (node (lf 5704425491) (lf 5302181903) (lf 679987) (lf 12080971828)) (node (lf 10847144907794593103878) (lf 188022327492678) (lf 141304224686273) (lf 15772319828)) (node (lf 12685107355) (lf 1826911) (lf 3227973) (lf 12685107355))) (node (node (lf 13221568645) (lf 118210990497927) (lf 1941739) (lf 105562780467216)) (node (lf 10134634630) (lf 62127843434569) (lf 17249018103) (lf 105565196386356)) (node (lf 7315234853) (lf 123709622493385) (lf 3449251) (lf 16644833376)) (node (lf 106115557138589) (lf 140202833862875) (lf 3391829) (lf 106115557138589))) (node (node (lf 4899020805) (lf 13490495625) (lf 139104127590605) (lf 138548935098396)) (node (lf 119859250946194) (lf 123709085524113) (lf 68727731888189) (lf 125357211287616)) (node (lf 62126769446957) (lf 68725987057755) (lf 3178789) (lf 2031851)) (node (lf 4362461215) (lf 123710025113761) (lf 3375457) (lf 4362461215))) (node (node (lf 1187857) (lf 14027432133) (lf 140203773255855) (lf 16107044894)) (node (lf 303139) (lf 1744981) (lf 1153061709118619870) (lf 16107044931)) (node (lf 33538661720085) (lf 123709890978005) (lf 3473717) (lf 33538661720085)) (node (lf 680003) (lf 1603340847750348836) (lf 3506535) (lf 680003)))) (node (node (node (lf 1204359) (lf 125908377182341) (lf 16711983305) (lf 3375485)) (node (lf 3556941829) (lf 14027448519) (lf 2023635) (lf 13423149128)) (node (lf 876591) (lf 9076798002144061571270) (lf 141303419248833) (lf 139652204838996)) (node (lf 68723570860085) (lf 69825498701911) (lf 3408201) (lf 68723570860085))) (node (node (lf 2617319431) (lf 8486466157489704943750) (lf 1941613) (lf 11275567132)) (node (lf 2293780) (lf 62128917192777) (lf 2040025) (lf 123157382692916)) (node (lf 15906349229) (lf 1008925627905638600) (lf 3457297) (lf 15301697636)) (node (lf 139101174472861) (lf 140202699612375) (lf 3539285) (lf 139101174472861))) (node (node (lf 110512261111943) (lf 1695949) (lf 1957999) (lf 1376286)) (node (lf 88521223397525) (lf 1728595) (lf 1711436586065559612) (lf 131954281152576)) (node (lf 106114751766697) (lf 53332555767885) (lf 3309863) (lf 16644964464)) (node (lf 385055) (lf 9445746397716005126304) (lf 3490145) (lf 385055))) (node (node (lf 7674638256168252850316) (lf 14832738501) (lf 62129722499121) (lf 1376291)) (node (lf 1368227) (lf 1531274456545771540) (lf 141304359002353) (lf 117661166649416)) (node (lf 1387141674136010772) (lf 121510733455517) (lf 3408183) (lf 1387141674136010772)) (node (lf 1728707) (lf 1892455) (lf 3285391) (lf 1728707)))) (node (node (node (lf 873787397950718084) (lf 56630151028807) (lf 16712081577) (lf 3473789)) (node (lf 46732801187861) (lf 14966972615) (lf 1859795) (lf 15302197348)) (node (lf 1532079) (lf 9076798002144061472918) (lf 3195139) (lf 131955757547606)) (node (lf 68723839311917) (lf 69825498701855) (lf 3162443) (lf 68723839311917))) (node (node (lf 10134560903) (lf 44535120437257) (lf 68727060930637) (lf 116558702215196)) (node (lf 1269787) (lf 132506252353743) (lf 8389615675) (lf 16644472884)) (node (lf 7449485359) (lf 6241869907) (lf 3408153) (lf 139653278580836)) (node (lf 7084401006900703232156) (lf 1144036915530088654) (lf 3473751) (lf 7084401006900703232156))) (node (node (lf 24740957921293) (lf 1794255) (lf 69826572574799) (lf 1597470)) (node (lf 8117414157133615890572) (lf 6107619411) (lf 1153060609606910140) (lf 13422362691)) (node (lf 434227) (lf 53332555702301) (lf 3260715) (lf 17047683198)) (node (lf 1581121) (lf 6913040483) (lf 3391845) (lf 1581121))) (node (node (lf 10134659219) (lf 15906480269) (lf 1657386792527724592) (lf 12886237248)) (node (lf 55528894341157) (lf 990910679573217476) (lf 141304358969569) (lf 131954818023496)) (node (lf 12953493673) (lf 123709890928797) (lf 3277117) (lf 12953493673)) (node (lf 55531042054213) (lf 1612349146650951718) (lf 3441009) (lf 55531042054213)))) (node (node (node (lf 2483200005) (lf 56630687883271) (lf 893035) (lf 3383707)) (node (lf 117108525670533) (lf 16040714383) (lf 16712130775) (lf 16107503728)) (node (lf 3288703013) (lf 136903762043093) (lf 3293443) (lf 125359358771296)) (node (lf 95509714830349899919622172) (lf 52232641437727) (lf 3293515) (lf 95509714830349899919622172))) (node (node (lf 7305658333200028598407) (lf 1477224663142154248) (lf 110016382146554406048989228) (lf 126454307012636)) (node (lf 10404369013426366930962) (lf 132506252353741) (lf 17114816731) (lf 109964048269376)) (node (lf 16040468655) (lf 16846151899) (lf 3522841) (lf 138553901154406)) (node (lf 4362559519) (lf 193520556818524) (lf 3277149) (lf 4362559519))) (node (node (lf 918828892453707908) (lf 6241787981) (lf 140203907735759) (lf 15033171998)) (node (lf 123705863938193) (lf 14295916691) (lf 2089087) (lf 15033172035)) (node (lf 12550840499) (lf 68725718556701) (lf 3211569) (lf 12550840499)) (node (lf 17248559265) (lf 55531981545509) (lf 3359079) (lf 17248559265))) (node (node (lf 10403111059) (lf 6376005711) (lf 1007699) (lf 15436374118)) (node (lf 8412490009117514285188) (lf 990910679573102740) (lf 141304358772929) (lf 117661971955796)) (node (lf 12886376616) (lf 139103053717709) (lf 3506497) (lf 12886376616)) (node (lf 55531042021381) (lf 15504023721) (lf 3539313) (lf 55531042021381))))) (node (node (node (node (lf 1106053) (lf 125908377215173) (lf 15503794345) (lf 3449251)) (node (lf 1946329093) (lf 7449862223) (lf 1666398938913718322) (lf 12886278208)) (node (lf 1035923583082487970) (lf 188022797295686) (lf 141304224555201) (lf 131955623329876)) (node (lf 1548349) (lf 53332690034775) (lf 3342661) (lf 1548349))) (node (node (lf 13221601413) (lf 127008023109831) (lf 1958123) (lf 131951059927056)) (node (lf 14362534034) (lf 62128917192783) (lf 2040055) (lf 12080144436)) (node (lf 7315365933) (lf 136904298930389) (lf 3514795) (lf 138553498501216)) (node (lf 139101174472885) (lf 123710025162959) (lf 3424597) (lf 139101174472885))) (node (node (lf 4899086345) (lf 7969930299079227113608) (lf 139104127590573) (lf 139648446742556)) (node (lf 1286173) (lf 132506252353681) (lf 68726792364093) (lf 126456722931776)) (node (lf 11215908654132681342992) (lf 53332555816989) (lf 3309861) (lf 16912449643)) (node (lf 8523358239) (lf 9445746397716005191888) (lf 3408225) (lf 8523358239))) (node (node (lf 10035389090457605750792) (lf 14832771277) (lf 9372026984762366017710) (lf 2031646)) (node (lf 319523) (lf 51132995624981) (lf 1153061709118554334) (lf 2031683)) (node (lf 1387141674136125476) (lf 139103322218715) (lf 3506485) (lf 1387141674136125476)) (node (lf 811075) (lf 15906676933) (lf 3539303) (lf 811075)))) (node (node (node (lf 1597575) (lf 8412634141899923931268) (lf 16711983273) (lf 3391869)) (node (lf 5704425477) (lf 14966989007) (lf 2056419) (lf 14228455508)) (node (lf 10994736881380318609442) (lf 8191327264458147414166) (lf 9482770506747171700928) (lf 123159664394326)) (node (lf 35738221977645) (lf 53332690001951) (lf 3424585) (lf 35738221977645))) (node (node (lf 4764803079) (lf 1646665) (lf 68727060930661) (lf 105563585773596)) (node (lf 18790645768) (lf 53331750363153) (lf 2056315) (lf 125356405981236)) (node (lf 15906218125) (lf 1117012018962530504) (lf 3490067) (lf 15772450916)) (node (lf 139100905971885) (lf 140202699579599) (lf 3359063) (lf 139100905971885))) (node (node (lf 92918464454789) (lf 1679555) (lf 69826572574823) (lf 12080021534)) (node (lf 103914654638235) (lf 5839167571) (lf 14020088513050138345532) (lf 16644571200)) (node (lf 106114751733905) (lf 68725987057749) (lf 3162411) (lf 138554572243056)) (node (lf 1040431) (lf 9445746397715736690848) (lf 3514795) (lf 1040431))) (node (node (lf 7674638256168252850312) (lf 15906480325) (lf 1657386792662171728) (lf 1376419)) (node (lf 1466531) (lf 1531270608053633044) (lf 141304359002337) (lf 123158724870216)) (node (lf 12685058197) (lf 139103053766813) (lf 3473719) (lf 12685058197)) (node (lf 1859779) (lf 1612349146651181126) (lf 3342703) (lf 1859779)))) (node (node (node (lf 1409359877) (lf 56630687899719) (lf 16174882985) (lf 3506557)) (node (lf 83418980840616371454885892) (lf 16040714439) (lf 1126035161941164210) (lf 15436415078)) (node (lf 1532067) (lf 9076798001593970114710) (lf 3227907) (lf 16644751446)) (node (lf 33538661785629) (lf 69825364451415) (lf 3195211) (lf 33538661785629))) (node (node (lf 13355786375) (lf 1477224663142154308) (lf 68727060930605) (lf 117658213859356)) (node (lf 17044376608787) (lf 123709085573265) (lf 17114833147) (lf 139650057355316)) (node (lf 385063) (lf 8255152219) (lf 3424537) (lf 15435915366)) (node (lf 9298023808194401697948) (lf 1843297) (lf 3490135) (lf 9298023808194401697948))) (node (node (lf 42333143965709) (lf 1794243) (lf 110621361578709332567638062) (lf 13422362654)) (node (lf 6375596047) (lf 5839151123) (lf 1153060609606779068) (lf 14227767363)) (node (lf 3959857203) (lf 68725987057693) (lf 3309867) (lf 139654889193596)) (node (lf 175926223011888) (lf 106993846205060452603936802) (lf 3424613) (lf 175926223011888))) (node (node (lf 10403094675) (lf 8707854109071898083468) (lf 16175177937) (lf 1597603)) (node (lf 55528894275589) (lf 990910679573217428) (lf 141304358969537) (lf 16644636744)) (node (lf 16711688373) (lf 139103322218701) (lf 3277119) (lf 16711688373)) (node (lf 46734143692805) (lf 16040911047) (lf 3457393) (lf 46734143692805)))) (node (node (node (lf 4630683653) (lf 98530627489893313900199942) (lf 909419) (lf 3441023)) (node (lf 117110136348821) (lf 8781650092566125265038) (lf 17114783975) (lf 2031784)) (node (lf 4094042157) (lf 123709622509769) (lf 3326211) (lf 126458870415456)) (node (lf 106115557187741) (lf 69825364418591) (lf 3342667) (lf 106115557187741))) (node (node (lf 1122313) (lf 1477224663142137864) (lf 139104396091621) (lf 10469859356)) (node (lf 120407060603027) (lf 123709085556881) (lf 17114816699) (lf 116561118134336)) (node (lf 1071953480082833550) (lf 9224371956933029675162) (lf 3277083) (lf 139653412798566)) (node (lf 532527) (lf 1585320401457348688) (lf 3342685) (lf 532527))) (node (node (lf 1171471) (lf 6241755205) (lf 140203907735727) (lf 15301640222)) (node (lf 123708011454621) (lf 14698602707) (lf 1720444884832075870) (lf 15302418532)) (node (lf 12148170899) (lf 68725718491165) (lf 3375413) (lf 12148170899)) (node (lf 1153027620096835744) (lf 1603340847750594628) (lf 3408231) (lf 1153027620096835744))) (node (node (lf 7748434236364146507923) (lf 7449747535) (lf 1007667) (lf 1925283)) (node (lf 1368103) (lf 1761367) (lf 141304224751857) (lf 123159530176596)) (node (lf 16644571316) (lf 121510330736797) (lf 3522881) (lf 16644571316)) (node (lf 97926090784102505085681668) (lf 16712081639) (lf 3359091) (lf 97926090784102505085681668))))) (node (node (node (node (lf 1204357) (lf 117111478853765) (lf 16712081637) (lf 3187075)) (node (lf 3557007381) (lf 7449731087) (lf 2056439) (lf 1376323)) (node (lf 1384613) (lf 1540282755446358086) (lf 141303956250817) (lf 16644735060)) (node (lf 35738222026805) (lf 53332690034719) (lf 3227975) (lf 35738222026805))) (node (node (lf 13221666949) (lf 127008023044231) (lf 1925347) (lf 16644177936)) (node (lf 14362534022) (lf 62127843418185) (lf 16712130777) (lf 109963242962996)) (node (lf 12684992677) (lf 136903762026697) (lf 3547567) (lf 139653010145376)) (node (lf 106115557073053) (lf 140202833862871) (lf 3473749) (lf 106115557073053))) (node (node (lf 92918464454791) (lf 745551) (lf 8855504637150434525356) (lf 286750)) (node (lf 10478164998020038606868) (lf 8855446076609906966728) (lf 1711436586065690716) (lf 12885778496)) (node (lf 11216124835161333678124) (lf 68725718605909) (lf 3211559) (lf 17046683755)) (node (lf 483359) (lf 8302034753247350751392) (lf 3440993) (lf 483359))) (node (node (lf 6493974569610265067656) (lf 15906513101) (lf 8855513644349823500462) (lf 16912449566)) (node (lf 811043) (lf 51132995510293) (lf 1153061708850118878) (lf 2031811)) (node (lf 1387141674136125460) (lf 123709890977949) (lf 3522869) (lf 1387141674136125460)) (node (lf 1614019) (lf 130307497435301) (lf 3309933) (lf 1614019)))) (node (node (node (lf 1335443) (lf 1630279) (lf 15369576617) (lf 3416479)) (node (lf 5704687637) (lf 16040730831) (lf 2056403) (lf 14362673238)) (node (lf 1433773) (lf 9076798002144061571222) (lf 3162371) (lf 126458199326806)) (node (lf 35738221977629) (lf 69825498701903) (lf 3457353) (lf 35738221977629))) (node (node (lf 4765048839) (lf 44535120453701) (lf 62129722662989) (lf 10469531676)) (node (lf 2293768) (lf 62127843385361) (lf 8523849851) (lf 12080472116)) (node (lf 3288719399) (lf 1117015867454570696) (lf 3277077) (lf 131956697071716)) (node (lf 139100905971869) (lf 1008928926708973774) (lf 3408215) (lf 139100905971869))) (node (node (lf 110510650499205) (lf 1794253) (lf 62129856897103) (lf 12885426206)) (node (lf 103914654638229) (lf 6107603027) (lf 1711436585126035516) (lf 138551351017536)) (node (lf 132504104607913) (lf 53332555767837) (lf 3195179) (lf 139654083887216)) (node (lf 1040415) (lf 9445746396616225063072) (lf 3539297) (lf 1040415))) (node (node (lf 7674638256168252833928) (lf 13758931085) (lf 1657386792662171696) (lf 12080930868)) (node (lf 1859747) (lf 1531274456545656852) (lf 141304359002305) (lf 126457259802696)) (node (lf 846776247694688404) (lf 123709890928845) (lf 3506487) (lf 846776247694688404)) (node (lf 1613893) (lf 1612349146651181094) (lf 3375473) (lf 1613893)))) (node (node (node (lf 2483101701) (lf 47833655336967) (lf 16711753897) (lf 3539325)) (node (lf 117108525670547) (lf 16040845519) (lf 17114800375) (lf 1376363)) (node (lf 1053944579064430754) (lf 123709622509781) (lf 3252619) (lf 138552827412566)) (node (lf 68723570810925) (lf 52232909938719) (lf 3244363) (lf 68723570810925))) (node (node (lf 10134610055) (lf 12101424440460528091144) (lf 68726792429645) (lf 123155772080156)) (node (lf 32437673631771) (lf 123709085556937) (lf 16980599003) (lf 12885450816)) (node (lf 7449468967) (lf 6376087635) (lf 3473689) (lf 131956831289446)) (node (lf 9298023808193998979228) (lf 1585320401457348688) (lf 3539287) (lf 9298023808193998979228))) (node (node (lf 86321394720901) (lf 1053962173398220994) (lf 110621361574202983892762670) (lf 14227767326)) (node (lf 1288081172555055118) (lf 14430150867) (lf 1139548160517701820) (lf 14228676692)) (node (lf 3557187603) (lf 68725718556749) (lf 3326251) (lf 3557187603)) (node (lf 12953559201) (lf 8634112179769926238370) (lf 3457381) (lf 12953559201))) (node (node (lf 12013707411) (lf 1695823) (lf 16175177905) (lf 14228414548)) (node (lf 10773348923200854310916) (lf 972894631594852500) (lf 141304358904033) (lf 138551887888456)) (node (lf 16711590057) (lf 123709890863261) (lf 3375425) (lf 16711590057)) (node (lf 55530236715013) (lf 16711999717) (lf 3482023) (lf 55530236715013)))) (node (node (node (lf 4630814725) (lf 118211393167559) (lf 876643) (lf 3539327)) (node (lf 117110136283269) (lf 1712209) (lf 17114783959) (lf 16912810108)) (node (lf 7315267629) (lf 136904298930391) (lf 3350935) (lf 15033262176)) (node (lf 139101174472891) (lf 105785658228184424664121374) (lf 3359055) (lf 139101174472891))) (node (node (lf 4899020807) (lf 13490512069) (lf 139104396091597) (lf 131951865233436)) (node (lf 102265051635858) (lf 132505178579089) (lf 2072701) (lf 117660629778496)) (node (lf 1450033) (lf 1810525) (lf 3490077) (lf 16107044971)) (node (lf 532511) (lf 193520556818512) (lf 3211615) (lf 532511))) (node (node (lf 113809185431687) (lf 7315497029) (lf 140203773452495) (lf 15435874334)) (node (lf 123708011454609) (lf 14430134419) (lf 9445881521099734106334) (lf 15435874371)) (node (lf 837768498751226002) (lf 105180088500219139439820828) (lf 3391797) (lf 837768498751226002)) (node (lf 565315) (lf 1603340847750594596) (lf 3424615) (lf 565315))) (node (node (lf 1220629) (lf 6375989319) (lf 811091) (lf 2031651)) (node (lf 6912598055) (lf 1540282755446358086) (lf 141304224751841) (lf 126458065109076)) (node (lf 16644571304) (lf 139103053717661) (lf 3547567) (lf 16644571304)) (node (lf 97926681079912863791333380) (lf 16175128745) (lf 3391859) (lf 97926681079912863791333380))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbfa3abc21505fd 0x171a3acc2190712 0xc023adc5350c0a 0x13ec1e7475d859a) (w 0x174e30785d28ebf 0x16b418247618be2 0x2bc3b1c5310a52 0x1d9e1c683048ecb)) (q (w 0x1da60a9808f02cd 0x1dae24f83ad0615 0x16243b6c61b0b59 0x1dc630d85688edf) (w 0x183c30647738a62 0x131c3bbc5c50eeb 0x3da3bdc3bb0ef3 0xc28785110a86))) (q (q (w 0x16c02f80688a1f 0x123c26f451184ae 0x9c106477d8916 0x134417982f5087a) (w 0x2fa3bfc2d9096e 0x30a065c0cb00ea 0x30e06880d30306 0xc043c0c76d0a61)) (q (w 0x1e1602280af0f07 0xbd23c3c4830601 0x13423c4c4d1091e 0xb34175478b896a) (w 0x1e3e30d86188f1b 0xc36186848b0625 0x17c2189c3a5043e 0x11b426387918eea)))) (q (q (q (w 0x1e5604381668f27 0x1e2a3cbc483031e 0x13fc360479989d2 0x1424367479b8a02) (w 0xfb23cec79b0e4a 0x13bc26a479f87a6 0x186c2d047a1896a 0x17f424247a38b5a)) (q (w 0x13a436745fd8a52 0x140436847a589ea 0x13523d2c7a50eaa 0x6943d047a7896a) (w 0x1ea630d85c2834b 0x1eae1df86198c32 0x13b425a81ad09a9 0x1bb420087228f5b))) (q (q (w 0x18142b047af8e3a 0x1ece2e183be8f63 0x1d443a984ef0d99 0x17dc2d947a58f4a) (w 0x183c2d147b58bc2 0x1b0a3dcc5c50f6f 0x1eee34286cd081a 0x1ef6290855f02d1)) (q (w 0xf023d4c7a90b59 0x168e2d185210b8a 0x16922e5c5cd0b95 0x15940b447bf8c0a) (w 0x13723e0c5a90a4a 0x1f1617f87c388f6 0x134a3e3c20305e5 0x13b43d347c9896a))))) (q (q (q (q (w 0x1f360a581168f97 0x5a23e7c20305f5 0x186c2f747d182a6 0x149429f47d38bb6) (w 0x15542e0859a8a7f 0x1f123eac10d0492 0x4a141c283050e 0x147c2ab42878446)) (q (w 0x12041f04557821a 0x1f5e0d784d48f8b 0x157a3ecc37f05e9 0x1b9c00947db8c1e) (w 0x10fc26c46e78d02 0x17342b247dd8702 0xbb23f0c5a90fbf 0x17dc2d347c18f82))) (q (q (w 0x25c17d47e38bae 0xbba3f2c20306fa 0x17342d447e78b46 0xa1e0f482868fd3) (w 0xcf22edc61b0bb5 0x120c17647eb896e 0x15562aa810c8fdb 0x1f5a3f7c3710f95)) (q (w 0x2f419e47f186f2 0x194c00940bd85c2 0x15a40b842e18c92 0x1ec430845698a52) (w 0x1ec630286108ca7 0x1f3a3f9c6530995 0x120c0b347f586fa 0x16c630285b08fef)))) (q (q (q (w 0x16323fcc2ff0c3a 0x8ec2e387fb8c0a 0x12d426f47fd877e 0x165c30185148fff) (w 0x132a400c2490006 0x20161e088038eee 0x165a403c15302c9 0x11e41ef48098c06)) (q (w 0x6840d881169017 0x6c628f851c8343 0xf720aec15d00f9 0x1db4305451d88fe) (w 0x16d62e685b48a3f 0x170c1dd480d8ade 0xbfe17f85ad0a52 0x203e1a7809305d5))) (q (q (w 0x1aea408c7770781 0x1a3a409c6c303e6 0x6140ee481582f2 0x206615583c0902f) (w 0xeba401c8030775 0x12f408b481b8976 0x20364068170903b 0x164240fc153060a)) (q (w 0xe3433445918b9a 0x14ee293853a9043 0x1842411c1f305d1 0x11ec17547bf8f7e) (w 0x149430885a90996 0x14962b085650a46 0x16a60c885618ed2 0x145628b85150005)))))) (q (q (q (q (q (w 0xbaa28bc1850ed1 0x184424185230b4a 0x64429284cb02ce 0x97c2634523811e) (w 0x15c6293857084bf 0x5c22d2c08f0fa1 0x149c2b348258906 0x209e0bc868a8acf)) (q (w 0x1a0a414c1790d25 0x59a415c6a302f2 0x23c23e85258a4a 0x8d2291c5230322) (w 0x1544086482d8556 0x20be23d84c68aa3 0x922418c47907b9 0x17dc2fa45978b2e))) (q (q (w 0x1d32419c5c90beb 0x1d3a278c4e909e2 0x13c6278875509fa 0x20d62af860f0a65) (w 0x17ea41bc7ed02d1 0x149e2be84730a4e 0x163a41cc08f02d1 0x20ee29b858f8bee)) (q (w 0x114310483d8162 0x21060e7864a907f 0x210e058875b0781 0x1572422c7b70a65) (w 0x1e0418148478eda 0xc0a424c2cd0156 0x10a440e484b901a 0x213642280aa903b)))) (q (q (q (w 0x2114175484f85d6 0x214e1c183ba90a3 0x168429485ad0605 0x1a122d6c2eb0a53) (w 0x23c424485582ee 0x14d630285349093 0x213a42bc0ab0af2 0x12d42704859859a)) (q (w 0x203e3cb880e90b7 0x217604580430161 0x8de17c81ef046d 0xc0a42fc7670c95) (w 0x22c0584825904a 0x59c23e84ca90c3 0x1486290855f0c1a 0x2ac29c87df02cd))) (q (q (w 0x63c306c0870abf 0x218e1c686668fbf 0x1ea618287a9077d 0xbea41dc83b015d) (w 0xe2c35048658416 0x6fc32648678d1e 0x21ae15587a890d3 0x1b40338269058d)) (q (w 0x6640498524858f 0x21b621684c68a4b 0x1322437c2d7061d 0x18b2438c435032e) (w 0xe2c41048738332 0x6d408881b69043 0x6de42b81d4836b 0xc12292c35b0a49))))) (q (q (q (q (w 0xfb242bc215073a 0x8ea43ac30308fe 0x113426e4877855e 0x21ee1ad82ea90f3) (w 0x2de05b80b90fa9 0xc2a05cc7b10ba9 0xe8418547b1874a 0x1e8c175487d85ba)) (q (w 0x69c08b47a38eba 0x20f411d419d833a 0x17ce30285f2907b 0x21fe1f785df08de) (w 0x16b616682150b59 0x1332440c2b7079d 0x18142ea48838f7e 0x22163f183dc8bab))) (q (q (w 0xf222f0c5f70bc1 0x1322443c3a106ce 0x8cc1f14889885a 0x175e2fb85d69117) (w 0x21ba2c6c5f30b19 0x10f426945f3862e 0x1c4c10a86f2887b 0x2236157823c90df)) (q (w 0xa447c267079d 0x14c05b41b18362 0xc32029c0c70192 0x15fc2be40b78742) (w 0x8541e983f0818f 0x134e25684d28afb 0x296053800b0149 0xbd2053c6050bbd)))) (q (q (q (w 0x67c08b45df86e2 0x24c43d41a98352 0x1e8e16687a28c0b 0x1502448c76f0475) (w 0xf9426845418afe 0x138c22e881c8aff 0x12b4271481d89ce 0x92440485829127)) (q (w 0xfa20ffc1ff1013 0x225e2688895891a 0x1396272848709cd 0x57a075c0eb0209) (w 0x7a411540ed81da 0x57e2128466820b 0x8a2115c42508c9 0x7b41eb422983d2))) (q (q (w 0x8360f3820c83db 0x111a189c31d0625 0x108c22443d78846 0x3ee07480fa8847) (w 0x10ea074c0e901f1 0x39408140f98836 0x40e0ef820081cb 0x1152100c1e10439)) (q (w 0x77c0fe421d883a 0x10ee20e845683fb 0x3da1eac41f07a9 0x9543bf40f781c6) (w 0xa0e1cc8282888f 0x143a224c00d0a21 0x146c00140e381c6 0x115e289800288ab))))))) (q (q (q (q (q (q (w 0x1c2001c5190005 0x153408640718a5a 0x119e2a7810c88cb 0x922086c5530219) (w 0x165412444e78b26 0x14462cc82488a1f 0x922289c59b0491 0x167c14442498b3a)) (q (w 0xf562e883d48513 0x121228cc5ff0909 0x186c14444858c02 0x146630785188513) (w 0x14e228dc5f70a55 0x1734038452b8b9a 0x1196303846480e3 0x115a273c60709cd))) (q (q (w 0x182423344578c12 0x143e304850e88cf 0x15221eac60907a9 0x180c2c1452d8c06) (w 0x152630185868a73 0x432001c5eb0005 0x17ac288410d8bd6 0x11562e084548a23)) (q (w 0x4a289c5c10a25 0x7ac009425184a2 0x79e0f3801283d7 0x4a0f4c1e90025) (w 0x954009424d849a 0x1536344801284ab 0x4a2a7c6dd0025 0x1ae400945538dae)))) (q (q (q (w 0x4e37080128b07 0x95a008c01104ad 0x2412b45878cea 0x3600682568013) (w 0x7b212bc67d0b0d 0x39c1ea40ef81de 0x7b6336854c81cf 0x154a1eac6790a9d)) (q (w 0x19cc2c1454d8cee 0x4e33d80128a9f 0x1122223c24f088d 0x443734449800a) (w 0x154e3a18009001a 0x4ae1eb812b09a9 0xbd417d826d091e 0x138a2c1c3710f12))) (q (q (w 0x85c28a4587896a 0x164e180830505aa 0x16561cd83970a25 0xf12095c12b09a1) (w 0x6fc32a45998566 0xbcc136812a8b37 0xf7c23c84c68b3b 0x20022cfc5d30eea)) (q (w 0x8f22e0c2d1059e 0x211417745cd8556 0x1edc3f681668ba3 0xaa412445eb8fb6) (w 0x123c18845f7854a 0x18061c383ba8bff 0x180e225838309bd 0x1802303c49f0b0d))))) (q (q (q (q (w 0xeac2a946018682 0x216c30382970c13 0xc297460f893e 0x16e137805a8a5f) (w 0x1daa137c27109a9 0xda42a9461b843e 0x12d43e484d504e2 0x19d61bd87c684e3)) (q (w 0x2400680110a9d 0x19e627785868a9f 0xf7233ec2a90781 0xd341e04689885a) (w 0x108426487448d73 0x4342ba46d78836 0x132a0e8c18103a2 0x6c42c245758966))) (q (q (w 0x7f60ef801d03fa 0x25236ec4eb0ffd 0xa141f640958a5e 0xf4c1ee428584fe) (w 0x5bc24884d48a5f 0xb9e17381fc82df 0x1372370c2d705f1 0xe3e1c783bf04fa)) (q (w 0x1d1621c811d0991 0x1d123bfc8310991 0xf523a2c4391016 0xf560048011001a) (w 0x153a3f6c52b0155 0x107c1ee454f8d92 0x11043e448018836 0x211600881e89017)))) (q (q (q (w 0x3e628985e701f1 0x154c15c82030489 0xc2c18883ab0066 0x88c16b849f0c36) (w 0xc5616b83148573 0x8f22f3c4f91039 0xab440ec5370b1e 0x7dc11c4899815e)) (q (w 0x226e05c83dc8473 0xbd417b826b0419 0x227e004820c913b 0x228617a82f704d6) (w 0xbd2451c5710bc9 0x1f22452c2d70636 0x10b423947c989d2 0x2c43ad83be914f))) (q (q (w 0x87c11188448163 0x3be21380ee908b 0xbaa213c09905ed 0x1f223dcc3bb0f72) (w 0xb7c0f5426f84de 0xeec30c84dc8f93 0x186602c80d289bb 0x22a621f837b0f15)) (q (w 0x1992455c03f015d 0x10dc1ee48ad837e 0x9b4106443783e2 0xa1614283be915f) (w 0x5c2100c02f0401 0x155422a88b18202 0x9f413c83ec9167 0x872142c28504fb)))))) (q (q (q (q (q (w 0x8d4369421d8bd2 0xefa2f4c1e103be 0xeac18548b58722 0x7ec04682ee916f) (w 0x22ee0c884c89173 0x22f61fa82950451 0xd8c039800903d1 0xe417982f706de)) (q (w 0xede15583b6917f 0xf32460c38d0c95 0x12bc3c948c38562 0xdc417d4793889a) (w 0x231e1f2812a918b 0xc02464c8bd09bd 0xc02465c5c30eda 0x226c26748cd88f6))) (q (q (w 0xeea44dc191085a 0x11ec40148cb9196 0x2346277885a919f 0x57a469c76d0eb9) (w 0x232a1fac29507ea 0xa4c11448d5871a 0xb7c18888d7861e 0x84c1f642df8936)) (q (w 0x20cc1e048d9889e 0x11ec46548db88e2 0x133a46fc80311bb 0xe341df48119022) (w 0x238e16b831091c3 0xc12472c3210d15 0xdfc3d048e7842a 0x164c2cb48e98356)))) (q (q (q (w 0x844141828891d7 0xa0e3c7876d08a6 0xc14144c7b507d9 0x1a261e9868891db) (w 0xbca3dac7b507e1 0x125c2c348ef85ae 0x23ce27a84e291e3 0x21d2446c0451119)) (q (w 0x14c243ac76d0bb6 0xdc426c48d391a6 0x23de1e983de91eb 0xe14465c2d31195) (w 0x1ddc26748f98686 0x23ee1a884331032 0x76e1e281db078d 0xbaa47ec3a50562))) (q (q (w 0x59a47fc331066e 0x1fb42b2490182a6 0xbcc01382f49207 0x241e0bc8686920b) (w 0xd3c2e8c5d10155 0x14ec05549098112 0x24360df86509217 0x1ada487c0870155)) (q (w 0x1f840b3490d921a 0x244e22e84e49223 0x245604d820705f5 0xf1a48bc2c50795) (w 0x13921e3c3a50562 0x24c0b349198752 0x24760d584d49237 0xbda1f3c3e705f1))))) (q (q (q (q (w 0x13fc3f8491f840a 0x248615a83cc8fe3 0xc423c0c7810155 0xc3a491c30f0526) (w 0x2432492c49b0636 0x13a44784907920e 0x241e48386e4921b 0xf862b185d707c1)) (q (w 0xc1e0f181e1060d 0xbea493c0dd0795 0xe4187492986de 0x9b41eb40398616) (w 0xb5c18d80389257 0x6443b4492d8936 0xf743b0846c925f 0x1e241f288c48ec3))) (q (q (w 0x24ce02280ae9263 0xea49ac49709c5 0xc6433a493781d6 0x123c01c467585ae) (w 0x223c26c4939890e 0x24ee0a98518911f 0x108a49ec20505f5 0xe843f5412d825a)) (q (w 0xa3414784e48847 0x24fe24784d08fd7 0x2506131826705e6 0x17a24a1c2dd0071) (w 0x25161f685e30b22 0x17a24a3c44b10b5 0x1b4c15587570ede 0x11344a245e983c6)))) (q (q (q (w 0xefa0f0c1e503c2 0xd3429149458706 0x252e02c806e9293 0xc2a4a6c38d0775) (w 0x814477494f8452 0x254616e830e91df 0x1e2a4a9c37105e5 0x93c1d8495589da)) (q (w 0x13e02782448763 0x5c24abc08f0155 0x442a649598f0e 0x1536381800d0012) (w 0xc3418782270f91 0x5243e642278942 0x7240e687d48e07 0xb6c04c815c8f93))) (q (q (w 0xd9416e842282bb 0xac415b800c8847 0x127c16e88b68f9b 0x1f1e1b787c6916f) (w 0x65c0b28123099d 0xc02091c7750fb6 0x203418047c38f86 0xb5c18c891e901b)) (q (w 0x116424e885a92b7 0x1e361a6878c88b3 0x135233ec34b0cf9 0x11740d4495d86f2) (w 0xa3614683ce92bf 0x25861608323079d 0x19c2323c1bf0c8d 0x1fc17b467182f2)))))))) (q (q (q (q (q (q (q (w 0xd342b0496383de 0x19ac323867092cb 0x19ae1ba888e8c8f 0x19fa338c1ab0fb9) (w 0x79407346478c8e 0x4b6139812c81cf 0x11620f2c2d71249 0xc64477445989d6)) (q (w 0x19c628186708cff 0x23ca132c2651281 0xc741e347dd892e 0x111e1b48446878f) (w 0x9ba16fc00b05bd 0xc7447e426f896a 0xae618c82b8911f 0xa0a3a2c11b0e89))) (q (q (w 0x13a413742838732 0xa0e151828284df 0x12e34e804b0dcd 0x23be1a0834b0491) (w 0x13640b7848f07cd 0x2740d7837f09aa 0xa408380fa87cf 0x1364247812905f2)) (q (w 0x2740d787d702de 0x3d40b4402986fe 0x3ee27b8916813b 0x2562094c26d09b1) (w 0x5a20b7c7710eda 0x234c05541af87c2 0x132c3df887a87c3 0x204243dc47d0906)))) (q (q (q (w 0xfb2469c2ab085a 0x23f61e988f3842a 0x13621eac72d07a9 0xf120d6c441035a) (w 0x1712396c2c10646 0x167e21688190b3e 0x245e28785bf073d 0xf72492c2150605)) (q (w 0x11fc0f8842f885e 0x5660ac81709283 0x25661c9838d0e31 0x256432c838b0cd1) (w 0xa3614683c892b3 0xf2a4b3c4e90ffd 0x11c24b4c2bb06ee 0x21e2097c12f026e))) (q (q (w 0xd418647ab8f56 0x88443e40358066 0x81c02742218942 0x124e24982f8809f) (w 0x25ae1df825b0775 0xa029c64700a5 0x191c22b40038c8e 0x170632385c088af)) (q (w 0x14520d8c6470361 0x191c22a45158c8e 0x1556323855488ab 0x15422abc6470aad) (w 0x191c23245518c8e 0x119e323846688cb 0x164a086c6470219 0x191c3ea45938c8e))))) (q (q (q (q (w 0xb9e32382e68fab 0x7f204ac6470129 0x191c0e841fd8c8e 0x22ce32388b283a3) (w 0x1f22475c64711d5 0xa843ea46478c8e 0x11542a580e48f93 0x259e24b896692db)) (q (w 0x7724b7c1b10491 0x12041f7497181b2 0x25ce2b885db02e2 0x2342094c26b0251) (w 0x21c319426b92be 0x16e41af495f811e 0x8a4186497589ce 0x6c0714227844e))) (q (q (w 0x6ca071c16502ce 0x165a089c10f0226 0x246a0d9c389070a 0x84122418f831e) (w 0x1f5248dc20705f6 0x14ec05649778316 0x25ee21a87d492f3 0x25f627a849709c1)) (q (w 0x14624bfc2150469 0x1274468498185aa 0x9c03a81e891a3 0x1d61b983ca804f) (w 0x260e1b882d71209 0x155a4c2c08f07c1 0x1f520c3c187031a 0x155c2f641938326)))) (q (q (q (w 0x261e22887d48bdb 0x1f5234cc1790d31 0xaac3d949898286 0x1eae1c987aa8f67) (w 0x208a4c5c8750a61 0x21e23dfc4c70f7e 0xa9c23947f98ff2 0x11fc05388f29047)) (q (w 0x113443c87f90c3a 0x13843a440a7842a 0x109421484a9094a 0x10a62e58818884b) (w 0x8540b888a307e5 0x1296047856087e7 0x1a6436481c10849 0x18760f982ec884b))) (q (q (w 0xc1234cc0811165 0x7cc2f546c98716 0xcc426345eb811e 0xd0c2fb47498962) (w 0x13223fcc3bb077e 0x20924c6c4b30316 0x151a016c02d0056 0x13ec272446788ce)) (q (w 0x119e23380e4904b 0x21924c7c54701c9 0x11e41f748658136 0x11c609c84709323) (w 0x4e609a813907dd 0x11ca4c9c29f0489 0x1edc4074125824a 0x10943a1480f8ace)))))) (q (q (q (q (q (w 0x1d0e2768586884b 0xd8628885bb06c1 0x7fa288c46d0e7d 0x2b413f80190462) (w 0x9743ae88ff0606 0x7fe16682eb05da 0x4360cd810d0ae5 0x66e210841f0bf9)) (q (w 0x8c613c828108d9 0x9e638d83790c71 0xa060dd81c30aa1 0x45a038c0b500e1) (w 0x109422440b5884a 0x68621281a0822f 0x6a20cec4250339 0x109400441a9884a))) (q (q (w 0x36212800c8013 0x2282008c4250021 0x109444f4449884a 0x16ee21288be8ae7) (w 0x1c0a31cc4251089 0x10943e64703884a 0x9ae212826a8f9b 0x245a212c1bd0aa9)) (q (w 0x211632387d5038e 0x134416082b707ad 0x13b425a87ad078a 0x44006801287af) (w 0xe3433140138012 0x2400881ec8f5b 0x22860c884ce913f 0xc0a45fc47d02c9)))) (q (q (q (w 0x112c27248ff842e 0x265e0cb8844932b 0x414149829509bd 0x216c14b83ae820b) (w 0x3444f42938b0e 0x227e1ce864a89bf 0x564072c13501c9 0x26661ce865a82b3)) (q (w 0x266e041808d0361 0x267617681f303fd 0x3da4cfc2b30795 0x96c11a49a18242) (w 0xd6c0cc88829347 0xe3433248838c0a 0x19924d3c723134b 0x9741b049a9873a))) (q (q (w 0x1e9e27487a686c3 0x154a4aec4ff12b9 0x17ba4d5c2b5057a 0x213417649ad90ea) (w 0x1ed4181484d859a 0x39e073898e8f6b 0x1952418c83110d9 0x14a4176498f871a)) (q (w 0xb340f98529842a 0x25e64bc85b6935f 0x2ba4d8c11b08dd 0x8643d4402d805a) (w 0x213a4d9c389054a 0x3fc1f749b5869a 0x10cc4bd49b788a2 0xd9c1bb801092f7))))) (q (q (q (q (w 0xba644282e89373 0x5cc442c8ad0d99 0x207405749bb82ee 0x224601f8890903b) (w 0x1acc0bc88690d45 0xea42a949bb9376 0x7cc17449bd8746 0x26fe01f80ac85d3)) (q (w 0x59a4e0c08f1375 0x85c4b747878f0e 0x14ac3f481fe92df 0x1da42ae85650eda) (w 0x218c1f041ff811e 0x270e1c683e090c7 0x27161ab83470fa9 0x5c40e8c13503a1))) (q (q (w 0x1d5c23c8288938f 0xf82144c0a7042a 0xe0c1f0439d873a 0x216604788588eaf) (w 0x1f6c2ab81970ed1 0x255c29981cb038e 0xf84372839b0492 0x23c42c8357068e)) (q (w 0x27264dd86650ea2 0x272e4ab88350ed1 0x272a4e6c9bb0322 0xd1c0e5839b132e) (w 0x193c42783e106ae 0xb3404789cd0d6e 0x199a35bc3b51376 0x265e3678667837e)))) (q (q (q (w 0x7cc42646b78d6e 0x7424e8c08f139f 0xd3442c41d1832e 0x26ec4e686c113a7) (w 0x218c39249cd8d6e 0x27344dd808f0d6e 0x104c20187368d6f 0x218e29681b28e4b)) (q (w 0x1ade4e481790d6d 0x19924e4c58d08d9 0x86c42549cd9386 0x6e421249d58202) (w 0xe5c1cd8360884b 0x63c41a895686c3 0x6343b4418f82a6 0x6e40de87db0aae))) (q (q (w 0xe24427853311de 0x6543b448ef8156 0x3141b0884c93af 0x275c2aa43618dca) (w 0x16540e381cb0fb6 0x190448783590a66 0x12fc332885906c2 0x4321acc08f0dca)) (q (w 0xd641f0410d8242 0x27344dd808f0d6e 0x1e72090c9bb011e 0x13a439384bf0382) (w 0xd6635b812109fe 0x4841ac84e91041 0xd664dd89850d6e 0x2492144c44d0511))))))) (q (q (q (q (q (q (w 0xefa1b0c2cd0f02 0x19a23c0c46d1066 0xb34477479d837e 0x20864c2808f120e) (w 0x26141c188f10f39 0x48435b89bb0382 0x159c28b435986b2 0xc0419f85b709aa)) (q (w 0x1ade04782cd0f46 0x125c35b838309c5 0x100c36247a3896a 0x23c4d787ba9067) (w 0x26ec0bc84170d76 0x25723ddc1791066 0xa5c2c348338356 0x1a4a426c4b509c2))) (q (q (w 0x1edc2d282ed07b6 0x16bc2da84850ace 0x1adc3ae84ad0b6e 0xbb604782cd02a6) (w 0x1d721edc1750d05 0x39c24248ef92f2 0x12b42da802b039a 0x1d74477880d07b2)) (q (w 0x23c16682ed0d6e 0xfac280889f02a6 0x102c44f82ec8057 0xd8434540e78a02) (w 0xac047869501ce 0x1a82015c7bb07b6 0xac28087bb0f46 0x1eec34287bb07b6)))) (q (q (q (w 0x39e41a80ac8057 0x3a2176c9c30c95 0x5cc34e40e9824e 0xf6e23088d0824f) (w 0x14e064805500a5 0xac3a081210d39 0x15609386b28057 0x1da2064c3db0351)) (q (w 0x4862a185a51342 0x1ab2093c93b0d5d 0x7fe483872b03fe 0x192a1edc4410169) (w 0x2104350439d873a 0x57e0af885a8883 0x1216221838109a1 0x192a2a1c3f70d59))) (q (q (w 0xfdc34946b791c2 0x1e8e133812a8e57 0x24320afc84d02bd 0x1a844c287bb8706) (w 0x1e8e3d184d0913f 0x227e047839d113d 0x1a8401581c50c95 0x227e44f868291a3)) (q (w 0x1a72470c44f130d 0x9402d48ef913e 0x16e18e8220804b 0xb9a110c3171305) (w 0x78c2e042e784ba 0x1c616a807083c7 0x25ea2e0c35b10f5 0x1074470487b8836))))) (q (q (q (q (w 0x566000815891c3 0x213a014c3e70051 0x100434543e7867e 0x23c44e7872a91e3) (w 0xca43ab83d69277 0xbb4348840b07ce 0x227c35082cd0d16 0xf5e46a864a85db)) (q (w 0x24ec17683610d29 0x1bc41ac42ed873a 0x54c0cd882086c3 0xe760df865a8337) (w 0x14c44dd82cd0335 0xd820cdc02b0156 0xd86176802b082e 0x135426c84b907b5))) (q (q (w 0xf9e0e0802a87b7 0x1c6e35589d10e35 0x169c2eb880106b1 0xd6616681f30c3a) (w 0x63c0c282790f95 0x1c6c39986ad03fe 0xd640cd840d0056 0xf9c17683610056)) (q (w 0xaa0c7c2ed02ee 0xfc2015c18f115a 0x15a4298418f9146 0x7fe2f6843a8337) (w 0x18aa13cc3a91185 0x120442542ed8112 0xcfc1eb43598f6a 0xb34044862b0fae)))) (q (q (q (w 0x13a447784b50056 0xd86348869d11a2 0x110425a87f105d9 0xbb61b0802b113e) (w 0x1a721b0c11302bd 0x14d401642ed85da 0x15dc2bc87710eda 0xbb44e0802a805b)) (q (w 0x50c0a085568057 0xf5e27e869c85db 0x1a321f3c7830155 0x1d8c05543f18056) (w 0x120625b812a8877 0x14d604b82db0fb1 0xefc2bbc75b0155 0x17b606487a08af3))) (q (q (w 0x34e02b809b01a5 0x1ab61b283750a99 0x1c6e1b4837b0aa5 0x6260c481950aa9) (w 0x3d404e81f70f89 0xb4c4a0859683ef 0xa0c2c9c3010b26 0x832141c76d0716)) (q (w 0xb544b6475784c6 0x1ed620186648ec7 0x1b323e2c0970dcd 0x7343b147d78806) (w 0x241c3b6816f0602 0x1f5c0df87b48ec7 0x5ac08d81d48f6b 0x73c332416b831a)))))) (q (q (q (q (q (w 0x1c6a3f8c179031b 0x1d4c24e85ed109a 0x1a0438387f10f4a 0x12fc3da81d302f2) (w 0x1ed60bd871b8056 0x21023f8c71b0d39 0xdc42f648018e36 0x2004336868d0d42)) (q (w 0x20063da871b0056 0xbc34981f70ec5 0x1db40b786c907ee 0x14cc29887db0ba6) (w 0x7de1f5838b0156 0x1d6e055875b1031 0x17b419f84590d36 0x19b434881f70d42))) (q (q (w 0x20043f887b50e36 0x1a0c3f8871b11e2 0xc8c49e41f78e36 0x3400881e688b3) (w 0x1c6e105820904ae 0x15cc00881eb05f1 0x1ed612b800d0012 0x8f411d81f112dd)) (q (w 0xfc10b8764847b 0x1d8c01786c88fe3 0x1b261c5876d02de 0x13fc19283f70b05) (w 0x20060e7865a8ec7 0x1a440bc81c10d81 0x6343b188009043 0x1eca400c1f700fe)))) (q (q (q (w 0xe2c04583eb0d92 0x100c47884030d36 0xff40fb818d1002 0x73c32b46c9831a) (w 0x5e40e087d68f67 0x1b24015818d0d1a 0x1f5e0bc868c8d93 0xff43b148018d7a)) (q (w 0x7400a85cc8ec7 0xc0410b82d5012a 0x170c3b686a50f52 0xaac1df85c70ff6) (w 0x1004353401d8716 0x1abc1418542812b 0x7404a42838d4a 0xac35487630d56))) (q (q (w 0x174c141401d80fe 0xaac1df85c50b86 0x7404280950716 0xac35487630d56) (w 0xff4358401d80fe 0x1b240fb818d003a 0xc8c22c8582803b 0x743a9408586e2)) (q (w 0xa0e0438640812b 0x25414188e91109 0x256015870703ee 0x1a8222cc33f1299) (w 0x6fc2a1c6d102f2 0x173604a801d0cd2 0x18ac0bc81bf0c59 0x93c1d746a58c52))))) (q (q (q (q (w 0x100c0bd43af8496 0x1aae1fe812a8d4f 0xdfc2c383af07ee 0x173425a84e90d4a) (w 0x21c03f82fd0ec6 0x173604a849903ee 0xac41981bf0d79 0xdb42f646a5896a)) (q (w 0xbf40df86bd0526 0x1a9401586570cee 0x1c2c31984e90cae 0x21c00e802b0b9a) (w 0x25604a849903ee 0x6fc35145cd8d66 0xa4a337c66f0bda 0x127417e866f06d2))) (q (q (w 0x7432686b509d2 0xac35485cd0ec6 0x7604a81f700fe 0x254a0fbc2d50601) (w 0x24404e4293841a 0xda416c82f28123 0x14cc3ed879685ab 0x24021f3c90f07ce)) (q (w 0x18322e6c0ab106a 0x1db43c3460d82a6 0x2ac29985310fb6 0x189c02286f48c9b) (w 0x19de306862a8cdf 0x340f580a105f1 0x1c6c12b80110012 0x1dc07646a38886)))) (q (q (q (w 0xbca076c49505f2 0x1a962688905115e 0x19de0c281ab0ced 0x1a92354c37f1239) (w 0x129e243848b094e 0x1f7a352c83b0475 0x11fc0c746b182a6 0x23b20c7c84b02e2)) (q (w 0x1a4c1e98215128e 0x1a2c24b88c1080e 0xff434a46b58822 0x120c0c746b58d6a) (w 0x1ad4350418f86b2 0x1ad60ba885486b3 0x1ed400480110141 0xf3c14684470576))) (q (q (w 0xdc40d581d712c2 0x1b2624782f28577 0x1ed21edc1a907b5 0x111e2238789087e) (w 0xa4e1b889050525 0xf123b1c4631231 0x1ed619187878562 0xf123efc0730141)) (q (w 0x1b02419c323056e 0x123c149483b873a 0x23d426a843f10ab 0xf3a15dc3710576) (w 0x13543d1889f83ae 0x99444f81289183 0x2304247829305e6 0x254a15dc3710576))))))))) (q (q (q (q (q (q (q (q (w 0x1354457889f891e 0x5b404f88c191ea 0x5b60e9817a813f 0x384011829900d1) (w 0x11dc4578025078a 0x1e2446282b3051a 0x27a011c371088e 0x6b4011402586e2)) (q (w 0x1e8c13288548047 0xdc4498406986e2 0x15fc16a409f864a 0xf9444f41ad896e) (w 0xb561b888f509aa 0x1c6c351893f12a5 0x95c0f543e586e2 0x123c242800d088f))) (q (q (w 0xf944a9853510ca 0xb521f2c3710e36 0xd4c1e042d5864a 0x11de0df864a86a7) (w 0x29e053847b0511 0x1092144c6c909a9 0xd4a29ac1d50286 0x8643cf43538552)) (q (w 0x8442c9457f889e 0x107447e87348b27 0x106c20e85108d47 0x143c09b821c8a23) (w 0x4de35188fd0afa 0x8ec11a80190205 0x22c04081b08033 0x8e60218238843b)))) (q (q (q (w 0x29a11dc21b0609 0x164c182450f9332 0x13f428186cc8afb 0x1aec05386ca8b27) (w 0x1a82351c38b0d8a 0x1a54433869b014e 0x1f72364c2fd0d22 0x18ac043843b0706)) (q (w 0x1a1434e84b511d2 0x1a5434582150882 0x1b220b6c16d0d06 0x1a72341c69d09d2) (w 0x7041ac486589fe 0x5b434e86b50d22 0xaac3dd87a886b3 0x854348869b0d92))) (q (q (w 0xf5c1acc3590d3a 0x1a2c34a83590d06 0x94011858286b3 0xa434e832502ea) (w 0x21941ac837102da 0x5d4342402386b2 0x8c34e8477003a 0x1cfc15585108047)) (q (w 0xb5c18b830a804b 0x1abc45d86c68053 0xd663fb82ea82db 0xef62ab85f70779) (w 0x59c1ebc6530999 0x13360cc809306b6 0x14ac3f485b51339 0x24443024511859a))))) (q (q (q (q (w 0x13b430346058126 0x60c06680be8d07 0x1ad626a86af80f6 0x1e8a364c4750591) (w 0x1b243ddc2c10816 0xd94268824f04a6 0x45405f46c9896e 0xc340058228822b)) (q (w 0x13540c186af017e 0x108c06684d48d5f 0x3361b284b70792 0x1abc25086b512a1) (w 0xd941e484b704a6 0x1b22066c0cd0846 0x71438c42c5858a 0xb2406f86bf126a))) (q (q (w 0x33438a8659058a 0xf2425b824f04a6 0x3360158365078a 0x1d4a162c1d709a9) (w 0x199438a8683039e 0xf1425b80cd0f76 0x32a066c02b06ca 0xb642ef833d0306)) (q (w 0x1a32065c365096e 0xf1423a87a3081a 0x1354065870709a2 0x3341b283c9096e) (w 0x33600781148197 0xc2a08ac5050575 0xe943c342bb843e 0x108e2e9852e86cb)))) (q (q (q (w 0x14ba23ac44309b1 0xac34744d983e6 0xe9418e82ba8a5f 0x177e41f868a8577) (w 0x8a2297c52f0d19 0x2482341c28b001a 0xe8406546af874a 0x1b260c687528d6b)) (q (w 0x17fe26884870bfd 0x18323c3c0050145 0x10b407147a38332 0x5405540e3886a) (w 0x86c0c74015815e 0xe9c3a1421b8202 0xdbc1794743893e 0x5e40f647bb8e36))) (q (q (w 0x1fa6201868c83db 0x1ff23fbc38b014d 0x12c443d47fd855a 0x85443548658966) (w 0x21ae470846c90cf 0x1db443a86030609 0x249419b81368c07 0x174c3b685db086e)) (q (w 0x1a94299853104f6 0xf4c1f58765015e 0x65c4bb4137842a 0x1db43cb892484f7) (w 0x2ac29985310fb6 0x15242a84337810e 0x19260df86488a93 0x623cbc25d1345)))))) (q (q (q (q (q (w 0x8d2235c42d08d6 0xbaa13ec27d0426 0xdbc440489f85a2 0x22be10883049103) (w 0x192433981790cd9 0x8041f646498d02 0x211c181420187de 0xfbe1d385f287db)) (q (w 0x2841e780cf1181 0x19ce1b8858300d2 0xc7c1854847862e 0x6fc17048c18936) (w 0x8be11783dc85c3 0x1152461c8d90fa9 0x153a041c083011a 0xbca046c2e103da))) (q (q (w 0x94404641ed862e 0x236324824d04aa 0x1b9a126c3a71181 0xdcc179408d811a) (w 0x65c07988be84a3 0x58c3bf425590e2 0x174c3ba861d07c6 0x219a170c1f30f6e)) (q (w 0x12d427489350706 0x153e22688f287c7 0xe245fc3a50071 0x11ec18148c58742) (w 0x23be27680ca91a3 0xba623d847905d1 0x23222bc08108ad 0x1f3400888f18012)))) (q (q (q (w 0xf3c1d187cd856e 0xca427983c9051a 0xb341f6876891fb 0x2446047864c87db) (w 0x7da302c1990c09 0x160a0acc15910c6 0x231a431c325013e 0xbec3c4848f04da)) (q (w 0xd441e0478985ea 0x1bc1488066918f 0x247646884c680cf 0x1ea61c482a10f51) (w 0xfc080819b015d 0x59423e88888203 0x17642eb85670c26 0x15e22ecc42d11ee))) (q (q (w 0x23de37c85798556 0x24861be836b0011 0x1ec625082250f61 0x19ca213c2db084d) (w 0x13fc209840305be 0x454110817d02f6 0x24c61d089508ce7 0x24ee16d809905e9)) (q (w 0x220e23e84831105 0x203e2e7880f0b89 0x2246ec8dd09b9 0x24a231cc639043e) (w 0xba43df49298412 0x1efe434882a85d3 0x1f7a415c0050141 0x19cc4318847012e))))) (q (q (q (q (w 0x88618f84ff0442 0x932339c2af1039 0x9362478939117a 0x176c2ea822f0f3d) (w 0x8be1e9860b0c22 0x1e7e166834d11a9 0x182a423c19d03b9 0xc2a434c61712e6)) (q (w 0x125c271848f07ea 0xc3c19d849487eb 0xf0203bc07300ee 0x250c114430f8aee) (w 0xfc28a433b916e 0x1df43b548bd8086 0xa2e147828b127b 0x126c18d82d70615))) (q (q (w 0x1d663ac87d4927f 0x138a4a6c49f1099 0x25324a9c4ef093e 0x92c1d8496189de) (w 0x1b7624f86dc8763 0x1b724b7c15112e1 0x179a22dc45b075a 0x9ac40546dd893e)) (q (w 0x202e281849f0dba 0x7a24b8c3870fa9 0x24fc49681e500e6 0x187e485861e83d3) (w 0xcf2415c00b1055 0x1aca013c2f3004e 0x11435246b38f7e 0x25ce25d84e29217)))) (q (q (q (w 0x64a105c20b0dc1 0x64e0dd81d50386 0x2292454c4eb1151 0xb5c18d890503d2) (w 0x25e615088b492ef 0x1dfa275c4eb0b0d 0x18723bfc5d30eea 0x1edc0f9842d0a3a)) (q (w 0x22c22b451d8ba6 0x177e2ef80ac88af 0x6ba30ec0870c69 0xfdc34e41af88fe) (w 0x24c2e043fb87f6 0xac38a40938a4a 0xdbc26f45258e0e 0x1ecc38545c186c6))) (q (q (w 0x1abe06f86ae92f7 0xfba07dc0db01f5 0xd0c3e443ef893e 0x1f264b583bb077e) (w 0x154a072c0e502e1 0x1ab24c1c36306de 0x13ec3b146ad86e2 0x23be1d188ee8ec7)) (q (w 0x27a419c36f1065 0x13fc16a409f89fe 0x1f1e19187c685ab 0x23121b2c31d06c9) (w 0xc9412842dd85ba 0x218e27f886284a3 0xf6a145c3ad0515 0xda40d643db8a06))))))) (q (q (q (q (q (q (w 0x140e1d6893c835b 0x129a049c1990125 0x8443d444a38946 0x19ce0228672894f) (w 0x15f20dac3610369 0x25c3e74307860e 0x108420f812686c3 0x5b620d816c824f)) (q (w 0x249a20dc8830c09 0xcc4265441f89f6 0x113426e457d8962 0x22f405747a98716) (w 0xfc4cd80aa9107 0x12bc43648c5815e 0x1e560cc8794924f 0x24f61d384ed0791))) (q (q (w 0xe624f83a70071 0xc0413f81351089 0x1dc43b6830302e2 0x5e435d427f82a6) (w 0x26160e286c4908b 0x266639e89878cbe 0x4c25b88ef0d52 0x13fc1928379051a)) (q (w 0x1c3c01586ff0e72 0x218c06782d48d53 0x4c15882b300d2 0x99435483c30196) (w 0x1bfc39c832509fe 0x1a52065c70f0056 0xb54094820d082e 0xf3c04d80cf0512)))) (q (q (q (w 0xc941bc84ff0196 0x1c3c01586ff0e72 0x104439280228197 0x32c431809f08d2) (w 0x1c3c01586ff0e72 0xf1434188c0813f 0x32e00983a506ca 0x1f2c0e2c1c50e79)) (q (w 0x37406786c50cbe 0x6ac4c2420d86f2 0x4c39e866b0cbe 0xde4106828d127a) (w 0x27c18f84ff0d6a 0x34403d82de841b 0x1ee18f83c30186 0x1ec49c82291181))) (q (q (w 0x9a415b84d1091e 0x13fc35a837904ce 0x197a03dc24b063e 0xf141d380c3838a) (w 0x27c27f831f06f2 0x30a068c1ab0d8a 0x34403d80130516 0x13fc35a81ab0d8a)) (q (w 0x1ee106809f063e 0x261a061c31f0195 0x1cf4061866b01ba 0x1ec4ae87cb091e) (w 0xde427f831f0d6a 0xadc114407b813e 0x92c1e289390616 0x1ce204fc48f090e))))) (q (q (q (q (w 0x14cc055407b80f6 0x14a2061c08f0bd6 0x86c0d840cb859a 0x5e44cb40d18492) (w 0x8363a881c58d3e 0x231a145c1770f7d 0xe241c282490bee 0x1c05142b38ff2)) (q (w 0xb7e25488c885ab 0x7a616b81e91139 0xbfa1b2c8c50491 0xf021e1c38505a6) (w 0x95c31c44a986aa 0x17ae1d4899e8a53 0x97a0b9c1730d65 0x22fc006425f84ba))) (q (q (w 0x12744b946a985ba 0x1f540a080f88e4b 0x5061d6860881f3 0x1aca304c1790d35) (w 0xeac4b947bf82ea 0x1fe604789648f97 0x1dc43b481971165 0x7ec29985310fb6)) (q (w 0x255c0e581c705a2 0x23c0a9884f0ba2 0x182245fc64b069a 0x18260bc868b0822) (w 0x1a4434789d30d19 0x181406e862a9183 0x1a3434782cd1182 0x120c3de460582a6)))) (q (q (q (w 0x23c4ab89b50a66 0xeac05e82869183 0xdcc1e440bd8976 0x4d408648c581ba) (w 0x1f3a086c1710302 0x55c4c0418186de 0x87c1d2829c82af 0x6061918180843f)) (q (w 0x1c123e7c98d0fa9 0x20da3a6c74d1292 0x17ec2f885670f6e 0x1e36047878c8bf7) (w 0x20de27f831f0d69 0x106e346841b0c55 0x1c9223ec47d1175 0x10b417447258746))) (q (q (w 0x22ee0c888d285d3 0x89622f82250a05 0x59a281c2bd079d 0xac31a447d88fa) (w 0x129c2cb48c78c66 0xaca464c081117a 0xdfc45249398362 0x1e7e3cf864a927b)) (q (w 0xdb61b683810a99 0x7637b801d0dd5 0x8321c0c9211209 0x1a822a6c02b13a6) (w 0x28c491495d8806 0x174c3ba883092cb 0xc6c1794831885a 0x56411e498185ae)))))) (q (q (q (q (q (w 0x7c43b8876d0b1e 0x2bc40e85310a6e 0x56648384a711f2 0x39211ec8af11d5) (w 0x23242a580ab0ee6 0x129c0a989070a26 0x7440b3454b807e 0x54c2b7856502e2)) (q (w 0x1dce0c8890083a3 0x195a457c2170609 0x21c43e748c9837e 0x23ae01586588f9f) (w 0xb823c3c0070f0d 0x10b4418851d05ca 0x2e605c892685c3 0xf3a172c45f1231))) (q (q (w 0xba248cc37100d2 0x18442ea83dd08fe 0x26160e7864e85d3 0x22dc1d5894305bd) (w 0x1a2c0f9868c85bf 0x2600484469287 0x5d4223c4770d09 0x7044c2417782ee)) (q (w 0x5dc359447792ba 0x261e1d381e882ef 0xf3414e805f01c1 0x23c600688f0853b) (w 0xfd6272846107e9 0xddc4dc836711e1 0x23c600888f086cf 0x249a281c0db0a05)))) (q (q (q (w 0x8d2174c42d05d2 0x17c42c582a30462 0x1af401586be846b 0x117c1d687fe932f) (w 0xba60f982e89337 0x232a004c00d0011 0x17421a2c385068a 0x239434748cb83e6)) (q (w 0x26761fe869a91cb 0xc6c375499f8806 0xc8437d49a1864e 0x23924d1c9a10dd2) (w 0x26be0bb8161012a 0x23c24dac26f11e1 0x13a413784d50672 0x203c1dd4339896a))) (q (q (w 0xce40d088c7069e 0x118422f890d0706 0x1afc42d864902ee 0x5dc0b080950932) (w 0x166c35d41a189d2 0x5e40d083218642 0x2544d189a1135e 0x6864ae817702c2)) (q (w 0x12fc00e83290e19 0x760bb8161012a 0x68400e831f0f5d 0x5e4472401d87d6) (w 0x5dc0b080950642 0xc860e786588343 0x58404a801d0342 0x25440a401d82ee))))) (q (q (q (q (w 0xc820d0c17702c2 0xc860bb8161012a 0xeee19284030a5d 0x68435f86b10c69) (w 0x6860bb8161012a 0xdfc2c383af0d55 0x13a424c83250342 0x686190895d096a)) (q (w 0x8b40d083bb0655 0x5ea0d0c3f7003a 0x5e441d417b82c2 0xcae0e086bc8643) (w 0x1a340d0831b02f2 0x2721d7c1a10636 0x2760218861106a 0x10c407985fb08d9))) (q (q (w 0xeee2cb855108a6 0x14ac01f856f01c9 0xeec2968957103a 0xd2c1a081c9039a) (w 0x23c0a989071196 0x6bc3e043418556 0x204c1a086ca835f 0x70411686c70d86)) (q (w 0x3d607a81ae8697 0x1a6c34989430681 0xd2c0bc822d0d2e 0xc6c1fb83af07fa) (w 0xfac0bb801d0342 0x6be0d0831f1042 0xc7c190c3210d21 0x5da1a5c1a10683)))) (q (q (q (w 0x1742061c01d0186 0x30c0c284d5067e 0x6bc4ae84e9096a 0x740f98177011e) (w 0x61448187688187 0xebe04784b509aa 0x206439783ff0d25 0x6143b485650b96)) (q (w 0xeac48643bb867e 0xebc1dd826f07aa 0x740bb834b0186 0x2574274899b07ee) (w 0x1fa424c81a1035e 0x27200ec1a10636 0x100c347409d8116 0x5dc0b086a68187))) (q (q (w 0xda41bd88f08343 0x8941a5c5ed035f 0x21044ae43af8c92 0x742808179075e) (w 0x58404a81790d1e 0x6843eb81a102ee 0x6840bc872a875f 0xf560e981a08777)) (q (w 0xf561ea88270d75 0x3244cd82df1369 0x12d420181a10a5e 0x74324849909d2) (w 0x177a00ec3af05c6 0x2102064c33f10a2 0x68400e895d02f2 0x252437d401d8802)))))))) (q (q (q (q (q (q (q (w 0x193c0bc864a85bf 0x3741b388fc875f 0x1a341f6868e88a7 0x14b6481879488bf) (w 0x1e8c0bb459782a6 0xdbc38d85728bbf 0x17cc4bb85bb06c6 0x192420084990052)) (q (w 0x1b3a2b9c2d70f62 0x5dc34f81790d62 0xe022ddc01d0bbe 0x1264003800512ca) (w 0x1a7a003c2d70636 0x126600e83818806 0xaac04785770d71 0x17ce0bc899c8bbf))) (q (q (w 0xe0c03f85790d15 0xc6c20081e9113a 0x18aa2fdc64905ae 0x5e42f985fb000e) (w 0xd342e845f387ee 0x17ee3468943011e 0x5dc047834d1195 0x17cc3eb88290932)) (q (w 0x6841fb8401104e 0x100441341a18b76 0xa3416580c88933 0x2072064c7b10d5e) (w 0x140c1e7883f053e 0xdde34981f306ee 0x221c1bb80c909bd 0x5dc047840101ba)))) (q (q (q (w 0x1a443158509063e 0x1a42064c1790932 0xfdc064437782f2 0x1c3ab83ce8193) (w 0x100416b837304a2 0x142406e87d7063e 0x18a40e7895c800f 0x1c3198573074e)) (q (w 0x3241fb8377063e 0xd5c1a38364800f 0xb8417482350a66 0x1af43658813085a) (w 0x241c35d86c70d86 0x71420083fd0382 0x3260038177003a 0x13cc1d383fd07e9))) (q (q (w 0x32618f80c912ba 0x3242b983a708ed 0x1a42003c007063e 0x6841fb80070806) (w 0x205435f40078b76 0x1e00380c28193 0x30e26486531201 0x1a94298802f0ad1)) (q (w 0x15520d0c03f015e 0x263423684730266 0x1f6c3ba85f504aa 0x8d6216856b0ada) (w 0x54c04e854b02b1 0x100c34b415991f2 0x206441885c484a3 0x562170c35103e2))))) (q (q (q (q (w 0x1c0bb83eb04a2 0x1b1a0acc2e10556 0x9460bb819102f2 0x14ec0b888ab12d9) (w 0x30c30b80810ae2 0x42c34b82510dae 0x54c48383eb0842 0x1dfa085c177003a)) (q (w 0x3942b582350466 0xfc22b84550a8e 0x10b448380af0156 0x9fa119c153013a) (w 0x22240f8847b0962 0x1f6c3ba877f04aa 0x10b448385330a62 0x2ac040823283e3))) (q (q (w 0x4d423341f183e2 0x2ac298877102e2 0x60a980010102 0x23444a082a30f9d) (w 0x25b410b88ff0342 0x5c418381350e92 0x174c3ba87710eda 0x10b448385330a62)) (q (w 0x222a0d0c153013a 0x3942b582350ba6 0x58c22b84550a8e 0x68405780ab007e) (w 0x7c40cb818b0002 0xfac04e81590216 0x5dc0038153120e 0xeec20083d5085a)))) (q (q (q (w 0x30e0cc80c2800f 0xa34072c3a311e1 0x30a085c5030792 0x1c1c040c3810e) (w 0xd9a003c99f003a 0xca427988fd04f2 0x56620b859a803b 0x125c271824d09c9)) (q (w 0x6861d3831f09e6 0x56620b81591089 0x197a0f8c3d31135 0xd343d44233800e) (w 0x9e42e04235895e 0x21f2126c4f311fa 0x127c4b942518936 0x188441f889884f3))) (q (q (w 0x18ac0d3896f04ff 0xb8623486091212 0x7cc17081a10d21 0x1a4c23486090822) (w 0x126c33685e7080e 0x7a449682d485c3 0xb84346831b03ca 0x79620884070cda)) (q (w 0x14ec0cb85cf0f91 0x2ac0e581c70b9a 0x1acc454807f0d3e 0x192c34884df0892) (w 0xe9c1d583ad02ea 0x1a5c34382d70636 0x11a43048411080e 0xdf417941e98706)))))) (q (q (q (q (q (w 0x9dc13e84df03de 0x55c16981b10492 0x123c25684bb0a32 0x54c3ca862b12fa) (w 0x1a5c34381750d66 0x12ac00386950436 0x163c2f084370472 0x16bc2d985670ba6)) (q (w 0x23b4182844b0b6e 0x1a3c01182150d3e 0x11a4304841103d2 0x1a54203869307a6) (w 0x137a011c383000e 0x9ac405826f0756 0x55e24b866d08b6 0x1acc31581a312dd))) (q (q (w 0x250c2fd890904fe 0x101c34980230d1a 0x11a4304822d0a0e 0xe9c34881570d3e) (w 0x1594232812082af 0x144407f894303ea 0x62c0cb884b0196 0x117c166820d011e)) (q (w 0x1a5c343868d0a5e 0x1a3c10a8153045a 0x25f4030881a8197 0x6742f3845d027a) (w 0x5c407e896f034e 0x54424b850702a6 0x14ec49986210f7e 0x19b442f85b70ae2)))) (q (q (q (w 0x18240038695042a 0x186348868f08d2 0xe3448681d10d3d 0x243c21d852b0706) (w 0x18ac0ba86b3010e 0x74c34b869100c2 0x1c34a821509b6 0x18634784690c12)) (q (w 0x101c08a85970d3d 0x5840658087064a 0x182411680070d2a 0x4863df806108d2) (w 0x32c19280231189 0x48431581750d66 0x141c003869500c2 0x792011c4690c12))) (q (q (w 0x1104283802302ae 0x170438d82f28047 0x416082891a80c3 0x3740ba80a11056) (w 0x123c16b80790766 0x20cc44081810916 0x170426f82b70f8e 0x4861928509000e)) (q (w 0xea40abc1cf0d41 0xf5c3ca41a38c96 0x10b40a98199095a 0x5d434986b30fba) (w 0x1a7c42086a10816 0x68c1e2833f06e2 0xc9428480230d36 0x68e06e862b0562))))) (q (q (q (q (w 0x6c624d82d70575 0xc940d1824d0881 0x79612784808347 0x7a624b83a312e5) (w 0x14240d1812102ae 0x21341f241218c96 0x1a3c165878482af 0xe0c1d3862100c2)) (q (w 0xdcc462810b051a 0x1a7c3d1862b01ba 0x5d420c86b302ae 0x1a2c220849703d2) (w 0x8c00383250242 0x68406540618a12 0x1c34a81750d66 0x106a065c68b00c2))) (q (q (w 0x1a4c2168605003a 0x8c34d80cb0816 0x184346868f059a 0x1334229862a803b) (w 0x1f7424784ad0c36 0x1acc0a9801d074e 0x102c349842d02ea 0x8c34d80cb0652)) (q (w 0x181a00ec0610d1a 0x1d0c29740cb874e 0x1104030801d0d3e 0x1a5415587aa803b) (w 0x8d43464061800e 0x1a5434588e5064e 0x1843254121800e 0x1a44257812100c3)))) (q (q (q (w 0x486011869b003a 0x1a6c00e80610d21 0x168c17541578046 0x11ec0ba86b3011e) (w 0xc6c34682ab02ae 0x7434887f70d1e 0x8c34d80070d2a 0x1354256806082af)) (q (w 0xcfc1a7862b0356 0x48434f850102ae 0x1fdc347831b0d1a 0x1c34a801d0d22) (w 0xfc2030c0230d36 0x18434588e5064e 0x62030c1210d3e 0x217a00cc42d0866))) (q (q (w 0xc6c34782150b62 0x1a4434683270d16 0x4860038695003a 0xc6c34782ab0d6d) (w 0x1a4434683270d16 0x171c011869b003a 0x1e7c34f41218242 0x48400e86910056)) (q (w 0x59c0c2833882af 0x14cc3ed890d109a 0x1a8424b84f512ae 0x54c090808f00c2) (w 0x1a7a030c1750d66 0x5d435980610bbe 0x1a6c090815711ca 0x18600e86910046))))))) (q (q (q (q (q (q (w 0x1a2c20588bf0d25 0x1a1c0ba86b30bbe 0x1a4400386950d2e 0x486011869b003a) (w 0xdf440c86390d15 0x18544bb893f0b96 0x19b43bd84c70706 0x137c1be898082af)) (q (w 0x64107876b0e36 0xaac40c85c70ff6 0x10b4349840b0d16 0x1a6c16b87cb02ae) (w 0x1de20d0c4970d1a 0x26cc47c82b310f6 0x155c2c281a10d1e 0x1a5434d86970d0e))) (q (q (w 0x102c34941a1800e 0x21a4345886d0347 0x8d6003869507e6 0x1a2c155813111b5) (w 0x55c21686930816 0x3fc11a868f0f96 0x1a3434d81a108a2 0x54c0038695092e)) (q (w 0x664315818b032e 0x26dc451817082af 0x5434c41a181fe 0x173c2b8853b0156) (w 0x6842ab85f70782 0x11e4258801582a6 0x1a1c0cb818b02ae 0x1a6c00e86910d2e)))) (q (q (q (w 0x5d435984f50046 0x1c34a812100c2 0x171442987dc82af 0x12c425980150246) (w 0x1a5c34384ad08f2 0x7434880070d2a 0x1acc0a980230d36 0x22c40fe401582ea)) (q (w 0x2041e9842d07ba 0x175420581670d26 0x184434585710ace 0x132c15582a90c2e) (w 0x1a540ab8015100a 0x1a6c00e8691000e 0x5d435981530046 0x26cc06840158242))) (q (q (w 0x1fc04088a50d1e 0x1a1c0b281670036 0x54c00386950d2e 0xbd403f85cc81a3) (w 0x3442ae85fd0596 0x4c443f415782a6 0x25dc347416581fe 0xa943c083830712)) (q (w 0x62c47081650faa 0x1a1c0ab84c5032e 0x1c34a866d0d2e 0x55e1a88343067e) (w 0x5964bb89250d1d 0x1e042f783830eda 0x65c0c588e108da 0x1a543368687098a))))) (q (q (q (q (w 0xd441a1833f000e 0xe0c0b241fd8556 0x15943b685cb077e 0xaac0fe80d10aba) (w 0xf4c349840b0d16 0x1c34a866d08fe 0x5961a88343067e 0xaac3a281a30d15)) (q (w 0xe0c22583bf08de 0xa143ea87dd09c2 0x17d42e58617136e 0x15942b385db0bae) (w 0x130c068855d0ac6 0x55c25684b30982 0xcfc1a1835102ca 0x1a4434b8687002a))) (q (q (w 0x13d4011869b003a 0x1acc0038695092e 0x184090868d02ea 0x145c19c40158882) (w 0x14cc486884d0fb6 0x5d4359849b12ae 0x34600a869f0a02 0xda40f241218882)) (q (w 0x137c30d844082af 0x1a3416b867502ae 0x8c00384190242 0x5434f850100c2) (w 0x6bc38d89808243 0x3444a6868d02af 0x5434f85010f96 0x34622081210936)))) (q (q (q (w 0x1832090c1ad03c9 0x1e843158165830a 0x14bc0ba86b311d2 0x68e00a869f01a2) (w 0x1a2c10186770511 0x137c0d186a10fee 0x1c34a81af0242 0x7434880230d36)) (q (w 0x18428081750d66 0x1a7c068852f0d1e 0x187c43c4121802a 0xe2c205812b095a) (w 0x1c34a87f70d16 0x1a7c3c4807f0d36 0x68e23d84dc82eb 0x5d419f838b11b9))) (q (q (w 0x1a44011869b089a 0x1a540308501003a 0x344347852f000e 0x48412580150d3e) (w 0x1a8424b884c803b 0x1a7c2808121003a 0xa543ff4015802a 0x7624f83ad0ed6)) (q (w 0x252a011c0150d39 0xd82030c0d902a2 0x11c2068c37d0632 0x123c17b41218262) (w 0x10c44d883de82a3 0x8c0df868482eb 0xd0c1e141ad8c96 0x554098875883cb)))))) (q (q (q (q (q (w 0x5ac1a181d50906 0x14843b6857b02ce 0x14cc298852b0fb6 0xd4429041318322) (w 0x2042098c5330262 0xcea0b3c2a90866 0xbfa0fec2530756 0xd0c4014235919e)) (q (w 0x103c34e42398962 0x2860b080a0849b 0x1aca04cc0990d65 0x5840be415b82b6) (w 0x6960d286b282fb 0x44a0aec15d0d65 0x5840da411382c2 0x2560b08094836b))) (q (q (w 0x452076c16101d9 0x5841f2411582c2 0x9f60b087de84df 0x3a213fc93b0d65) (w 0x109c35940e982c2 0x8860b08220850b 0x49a0b6c16102d9 0x584415412782c2)) (q (w 0x1c1c00386fe82c3 0xf4c22682008553 0xace47586568403 0x71443181590a5d) (w 0xade11681c50e86 0x13b404287430a49 0x1b9a042c2b70ea2 0x93215bc049009e)))) (q (q (q (w 0xb6417a42cb8816 0x60419189830aa6 0x159429f805285ab 0x66404389010396) (w 0x9dc372874100aa 0xcfc32080df0c4e 0xb5415883cd0f6a 0x6044de8323118a)) (q (w 0x214442866509f6 0x1f401d808c80a7 0xa6c06082070486 0x124425e8151052a) (w 0x3ac3ee84e5091e 0x8b40ac80070ec6 0xea43da83730646 0x13cc0c081e911e2))) (q (q (w 0x12f40ad84948077 0x17c231893680ab 0x3040ae808d053a 0xbc411f824300aa) (w 0x1ed41b980e1040e 0xea419182b1079a 0x914024808c80ab 0xa143be8295009e)) (q (w 0x5ec070805505ee 0x56400380a50076 0xf340d88497045a 0x1ed41b983230562) (w 0x6040f488f10752 0x14c00380ef09e6 0xac43e6403b8596 0x8b40ac84468093))))) (q (q (q (q (w 0x14e06e8640809f 0xe9c1e682790091 0x1f624f831480ab 0x2160cb80f30bb1) (w 0x1f12052c35102cd 0xc6430d40c1922a 0x1dd423e40eb85ae 0x25dc39c41518fb6)) (q (w 0x16e02d83a10cf6 0xc740d887b10e71 0x16c478415b85ae 0x16e16b87c702b6) (w 0x420adc2d70f8d 0xc4c186800f004e 0x121c482827d0142 0x3e0ad82d7063a))) (q (q (w 0x1cb4285841502fd 0x24c42948310804f 0xc7415d86a90146 0x95c1d0833c82bb) (w 0x28c0f38313019a 0x32051c15d090e 0x88c18e8313016e 0xf2416180e0801b)) (q (w 0x76a05bc50d078a 0x24ac26b80b70482 0x2de05f81110306 0x4ec08b888f01c1) (w 0xf1c10f822b021e 0x2dc19e88f10092 0xc240198037004e 0x241417980a3001a)))) (q (q (q (w 0x574243849b093e 0xfac33f82d7063a 0x2542006c15b00b6 0xc4c00883a1001e) (w 0xc74005827f00e6 0x1b22005c00d02b6 0x25c0ae849b093e 0xbd40ad82d70016)) (q (w 0x1a72005c2d7063a 0x440d8800d882a 0x3e005836f06c6 0x1d4c3a880b90d11) (w 0x3c39c87310e96 0x1cc4ad82f703de 0x6c407583130f62 0xcfc16b831d0022))) (q (q (w 0x2c1b7836306e2 0x7240ba8548801f 0x176c2ea85f50402 0x73430586110c26) (w 0x4622683d3124e 0xd401082b700a1 0x81448f8245081e 0x1d4c3a880110e62)) (q (w 0x8b417e87410e96 0x1ce4075827705ae 0x18e40d883a50f62 0xc7432488f10092) (w 0xd8c1b8833f05ae 0x2e007800b06de 0x2c006c4110019 0x1a3404a81728017)))))))))) (q (q (q (q (q (w 0x832007c6fb0dfe 0x1edc1ac40118056 0x205438a40218fb6 0x6641aa8520804f) (w 0xb6c16c80088067 0xd64d287148013 0xde05580fd0335 0x1463b6878f0f85)) (q (w 0x2352011c1730045 0x1ddc1a88433105e 0x14202dc38d12d6 0x1862028c38b089a) (w 0x740ab407386fa 0x2de151846c8147 0xc7c12882dd0451 0x4bc4c840b98936))) (q (q (w 0xf1404f8682817f 0x2e204fc48f0616 0x230a05cc00704a6 0x56400a40cd8272) (w 0x1d0c00ac22d0ea6 0x1fbc0eb875e81c3 0x23bc024868d06e2 0x44611681590652)) (q (w 0x122c16d810503d5 0x9940c087c702c2 0x6a447787630aa6 0xc8c47481a50bda) (w 0x149434083710fde 0x2052082c4b50a0a 0x5408281110056 0x10140d6401581c2)))) (q (q (q (w 0x5640c6801481c3 0x173200ac1ad045a 0x5240d64105830a 0x1dc40b880fd027a) (w 0x3f605a80ab0a62 0x135422284b90c92 0xa6414b810511ea 0x446282837102a6)) (q (w 0x135422284b901f9 0xdc40a9850511ea 0xdc09e40fd8c92 0x54c07e81d90352) (w 0xf14148828f0c92 0x14141b8828d0222 0x41426a403780fe 0x1fc01b8293091e))) (q (q (w 0x14141b8824b002a 0xbd424782c4806f 0x14141b8828d006e 0x1d8c0d487ee806f) (w 0x1a0433281cf0ea6 0x1b2201bc037064a 0x239c38a40fd91d2 0x5e40d641118dea)) (q (w 0x73c3038752822f 0x141429283a50cca 0x1a2a01bc117006e 0x1c009412f82b2) (w 0x26f448940138aa6 0xf6c36485051152 0x6b40bc85250d02 0x9c01b802b0d5a))))) (q (q (q (w 0x32e28280ca8273 0x4e609c813b8d92 0x4e409ec4130359 0xa2419286c88273) (w 0x14141b887ef0252 0x75c13789188293 0x157a0abc505064a 0x6ac0c281530506)) (q (w 0x4e4127814902ae 0x11b20a4c015006e 0x139414f844b135a 0x75c36489bd0796) (w 0x1ce437a82150e96 0x10ac0138095002a 0x23c425b84d509a2 0x14141b880370292))) (q (q (w 0x4520a4c1170272 0x52418b86b504de 0x45601b80150a0a 0x5e40eb84750831) (w 0x1b241ba8505000e 0x32e09c80150196 0x2e425b89530d91 0x5406588f10742)) (w 0xb9806e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3911169142677811068947),(1,1805979735667294212),(3,2040039),(4,117112150016204),(5,123709488275657),(6,1974473),(7,9335016388178475794516),(8,8322211925),(9,119860593524838),(10,139103322054849),(12,6653432572926306143529197363601478),(14,77380661434343326463181007),(16,15384998935372755279892),(17,1581108),(18,1657456611449118793),(19,14362878038),(20,9076811516241478590662),(21,16979255381),(22,21542658055),(25,15385147560757058314260),(26,136353803935839),(27,1139534414675976245),(28,9408852906269715611783),(29,9408920465211794202772),(36,123709689569481),(37,1117003218305491076),(39,16711753920),(40,15237582624166085664855),(41,1117016415599337500),(42,77380661308242536896733344),(45,4612194978517433819167),(48,72845455400660107969831048),(51,7637744768020833730696),(52,5192923328738667936553635034046664),(56,129660504112334830194294803),(57,64382863906313925882445969),(58,77379554490085665703985309),(59,609134811717862121814629720211),(61,1139537164662710374),(62,9408839394920943370390),(65,1824004582758588422),(66,4612194981816908029997),(70,9798992004),(72,11363649242107862032389),(73,68725181423645),(74,139103723774005),(76,117107988783156),(78,454903698096013317),(79,348490853245451021248658852777521762197704),(80,702643465285042229),(81,42540468506039163069144051482558636242),(82,563012082338471996),(83,4685981958111276752969),(88,436900846270316552),(90,102266259734690),(91,13577312605488510787657),(92,9335065929423644794933),(94,5172559208745083154613084496306308),(95,911232072313303401007386591279),(96,614084758375580238029186572422),(97,563017030878797853),(99,3547457),(100,136903559659584),(102,487303126926414804873430394197447178403884),(104,7933059331129169125523),(105,66498779238544706290983045),(112,1892553),(113,51177813418727112107920468847133605894),(114,1148541615004565708),(115,20736802824),(116,851272699623800885),(117,1148536116775346377),(118,5071211535724672348083226269925429),(119,15436906723),(122,30528513198035832360042501),(123,1315106069726666756),(124,148380726276937133354443399985792811409452),(125,77077913344508114605678737),(126,1139547059462348957),(128,56629748187143),(129,11953940565911115702276),(130,12684009492),(133,633902377437140877203553362065),(134,767560304968341831482909958172),(136,12618689956786087977054),(137,864795044049289269),(138,1139534415078629429),(139,2040001),(144,202317723467823),(145,15385147558008279416877),(146,13577312588992682000429),(147,229255355711541),(148,1153060606586691772),(149,77380587633869427754893516),(150,138554573168781),(151,16711745608),(152,382498151756759435198178190410558715895828),(155,2555893128923655251886275522215944),(156,1139543211976958005),(157,1139547060267835585),(158,2040049),(160,1148554259388358860),(168,126035128867268016761905172),(175,77380661434359820815483054),(176,85771907293237),(178,12684009501),(181,11807303351597028188180),(182,14020390255875379257397),(183,227055460081702),(187,2039860),(190,16644571189),(195,15089914069593136472110),(196,14905446626656480772125),(198,2031743),(199,56630687875110),(201,53171655395067583412431608611286155295),(206,869298643609600157),(208,508963389318774831),(209,4685968444013859799123),(210,1148557007965921332),(214,168),(215,139103053717710),(217,119687567288493311217205314),(218,5192928282312656551859249808113717),(219,35738154827796),(226,16913473660),(232,1059714759403766811308471861268),(240,7379269648765816537155),(241,32039670540121858879045636),(242,563003285842878534),(244,1153061709051338971),(246,8302025743299115630788),(248,309519165776233375327597371445),(251,188022797295635),(254,77078097834465200302645448),(255,311994441502579288907440308268),(261,8449599695888791535749),(269,6912925703),(270,1842008535035191302),(272,5132066196407398642239044331307061),(274,9445881510652360188111),(275,4503229787095005882048728666259588),(276,1035941177416278150),(279,115154243088435036375621705),(280,1657386792527716423),(281,16710942750),(282,37782510954696409709330492),(283,6653175107998081659942345816719368),(284,563003286044237884),(285,1540287703718486023),(286,6936846556150277352340245801615364),(292,15053020595190753755202),(294,16644874441),(298,114859316620751259287593005),(303,1711436586065436741),(309,77078356160951919358484642),(312,77380661434360918514974908),(317,2535563670948496279326199803977774),(318,702644564997996597),(320,1783483730917425183),(323,7933005284632488460420),(324,77380587498748243787415740),(325,16711491636),(340,14227914836),(345,139102583947294),(348,77078171670978891817230471),(355,4868332964281059952614886513688712),(367,64685353331873199203819573),(370,1153061707843379407),(371,3431418694817707868166),(374,15089945617330784911409),(387,7221384604042931439805398319177732),(391,53332488618004),(400,16711942240),(405,116561118486612),(411,3800421132488285790237),(416,136903762042976),(418,53332421566493),(421,77078356093382532657586338),(425,1585329197751574557),(438,9335047913376740253780),(455,14094897809210108289103),(462,15033172033),(471,16710631454),(472,139653010940109),(475,12987016787982040137801),(478,479136350120297425260986009463997570859052),(496,51682885672980),(497,631425893780622077590462193737),(499,3468379734762661847060),(502,391859901523525685),(503,1148541614467752086),(509,1892581),(527,77077323035185856701276317),(529,1878060425154437188),(530,222108462882860),(532,1932106369059225673),(535,13134590742771008118852),(541,51682885550100),(542,9445872513900143747260),(548,564566552341255224669725327508),(554,1823994134176776196),(555,1769950940997263366),(556,1585388571379556383),(557,1148557009375387855),(562,1751958533056086060),(563,32040297616812779986280454),(565,54504919637412299927791182603600052273),(578,9445872513899338244253),(585,1022438075987951764),(593,76473745681688469708644552),(594,563000536660934709),(595,53332153065545),(596,1585335794821365789),(617,1153060608666992763),(620,13134568225872584286281),(626,140754603065566),(627,14352044320389790793794),(629,1148557009711145182),(632,1157562001888608368),(647,67704531880377345194516553),(648,129661205255272507137081364),(649,14942340130748496445506),(650,1787965337157812228),(653,3481873),(654,126035128889805807785943060),(655,3121495),(656,15385147558008749203476),(657,563000536660975669),(658,139104865665236),(659,1445717610041311280),(661,3514649),(662,562979093835128852),(666,14906410425567597305916),(668,3252549),(669,3547417),(672,3547423),(673,139654687866944),(678,53332153114677),(679,108203546837467422681391177),(680,1783483730447679532),(681,136354073264332),(682,1819512527466643500),(683,1842030525603495980),(687,32988906012692),(688,4612100396326377136148),(691,3547445),(696,3547447),(698,1711436584052031547),(699,2891796),(700,508960090515644436),(702,1711436584253612092),(703,13208377720165559361615),(705,633901773527669425848832401556),(707,1153061709319946462),(710,3023177),(711,3481929),(712,3514697),(713,141304224686144),(714,122407650373614628820762655),(715,68723033743380),(716,77380144799411771899838671),(717,13422362689),(718,42540427933789595742189732397735125202),(719,37783101282034714921213988),(722,169330495365156),(724,4612100396326712680468),(726,3800443658184346378260),(730,3514711),(742,4026966036),(744,50583239688212),(745,3416421),(746,3449189),(747,3481957),(749,3383655),(756,60450460408816211336028227),(757,77380661380305079072579744),(758,9408979015305954599074),(762,3481969),(763,123314603042287727034376258),(766,1860053722890649650),(767,633901773380059439514267467926),(768,1585320401255964703),(769,1022615853111144956079414894662),(774,4026966045),(775,9445881522749135577292),(781,9408812373322977894601),(782,963856087936049173),(796,8043748802220925706402),(803,38387305887874955239505964),(804,163),(806,423386197755600916),(819,16912449601),(821,77380587521266241387331744),(823,136352864796681),(824,1139543210634780829),(825,62127306473489),(826,1139528917520589001),(828,1148557009710989505),(830,1585329197751640141),(831,1031445275377049801),(836,13134644792563942072388),(844,421967749342159459622588177011004198264836),(849,594280739471172763566899650624),(850,43985364631560),(854,1139534415615606868),(856,4362510365),(868,2081016),(878,77077913330993465621053602),(880,990910129817288852),(897,869296994543542434),(909,1031444175731146949),(914,1153061707843379419),(929,140204712927447),(930,14021128846212858257453),(934,76171182027701718755057717),(941,508960090381426708),(942,188022797295701),(944,34156213174253781957345348),(946,51682885550088),(947,1540284404713701407),(948,169330495422517),(949,9408812373322977894598),(950,3383639),(951,2810185),(952,3383607),(953,1387177409069359124),(954,3416445),(960,4169459615997507649616),(961,154487692648530),(962,423386199232159761),(963,1237125),(965,1153061709319864540),(966,12544348973408069525557),(967,3383679),(968,3121521),(969,38388006967749042118557776),(970,1387177408264028189),(971,1477231810236194886),(972,1148557009912430812),(973,1157564209166024768),(974,17046683713),(976,1148557007965921468),(977,8389042205),(978,141295700901952),(979,1148557009912299708),(982,1080925489730412631),(985,14228119636),(987,3416405),(988,3579091739247865643028),(989,567044548113810799563835556045),(990,1878030185027371028),(996,58488567378209363114513462012817031212),(997,1153061708849963223),(1000,169328347742228),(1001,3023207),(1002,262470492037476332793191841836),(1004,9335025395928627650708),(1005,3416373),(1006,1148555360644874433),(1008,2793781),(1009,2924885),(1010,7969952819276588228755),(1011,3579082728199984545812),(1013,140754602827983),(1014,3514388),(1015,1148557008301629628),(1016,51682885574663),(1017,1391681012522254396),(1018,7969952819276588228756),(1019,4685981958111478079561),(1020,563003285440004149),(1021,3449161),(1022,3579091728801498013704),(1024,136903425425472),(1026,4612235510914415722556),(1027,169328817643556),(1028,11990861078954968186946),(1030,423386199231971366),(1032,4612172460519632535612),(1033,8412616123095850721344),(1034,136903560536150),(1035,1153027619291398205),(1036,1585329197751697481),(1038,43985364615176),(1039,423386198426689574),(1041,13577312604386918735920),(1042,1148548761964495041),(1046,12101573072442572193860),(1051,1139547610023682263),(1052,1387155418031472676),(1053,15033958496),(1054,360328107061837832),(1057,436899746758688776),(1059,77378373691277921869889693),(1060,47834460635189),(1061,391858252256002086),(1062,1153061709319946447),(1063,50583239802900),(1066,626473528386311963368935227592),(1067,12618144960200697258015),(1068,50583374045237),(1070,153936527269893),(1073,9335174029560744943764),(1074,37783470270965980770877486),(1075,4169428084752600719433),(1077,61146779985817524438604509915531132972),(1079,8855401035659521876039),(1080,14020088513050473570349),(1081,7084252354570109820981),(1082,1860047126156468294),(1083,12101573059248230899720),(1085,309519165997544756919495245870),(1088,77379554463064067738771616),(1089,1788082988593463314),(1090,2031808),(1092,14020088513050473963580),(1094,1477242805083996177),(1096,1544778657552711687),(1097,1153061708849987707),(1098,1130533264211607716),(1099,77380587570812985120686244),(1103,1531274456545263635),(1104,14020088505352482988085),(1106,1121517267924459668),(1107,13577366650332836921392),(1108,1148557009375371469),(1110,2031681),(1111,1540282755446284295),(1113,51509735027119074660946957828498800644),(1114,1585320400517718047),(1115,1148538315999994054),(1116,1531279404817883141),(1117,309519165702428384634585227317),(1118,1787969188669833225),(1120,563003285439946788),(1122,77379554490087315307241629),(1123,1139528367697264668),(1124,14227767361),(1126,188024743510103),(1129,37783101282034714921214012),(1131,4990042280206309504225034221305990),(1132,13208377720165357969481),(1135,4612122919274464075836),(1136,279808000370424893023302664236),(1137,9076770979996407218326),(1140,1148557007496159389),(1144,14631420108),(1145,13208364209366475923529),(1147,76774168810674118380470292),(1148,68725987041367),(1149,4612194978516762697788),(1152,169328817643540),(1154,990910679573217413),(1155,67),(1157,43985364631569),(1158,140204713124062),(1159,18790916125),(1160,423386199433379893),(1161,1153061708514443439),(1162,8117540287063193264261),(1163,2555846082366163931527589801771038),(1164,5192923328738667936553635033972896),(1166,114860570999345522154332230),(1168,995412629462950021),(1169,9076770979996205965462),(1170,1540287703248683081),(1171,14020097521898996146268),(1172,8449622214436684669076),(1175,1387177410411634741),(1177,18791079953),(1178,1153061709118644446),(1180,58488567395543243858346433611403673604),(1182,9335174015816043831444),(1186,193529012559952),(1187,1153061709319946351),(1188,563003285440045109),(1191,4990042282019735149658621567631494),(1193,9408979025751449460929),(1194,1148557009039925468),(1195,18791178293),(1196,139652338819167),(1199,116558701961237),(1200,1148557007630491841),(1201,972894631593811989),(1203,1148557009912447198),(1204,77380144799411770892746909),(1206,30830043577577798159613956),(1207,9445818439364976550033),(1208,17614238573113873849913672600012554271),(1210,2150173130585465956269840052797468),(1211,9187478468785342161058),(1212,1585320400450560031),(1213,17047388244),(1215,12101528030949210136644),(1216,1121517267924459716),(1217,1117016417478811854),(1218,12885942336),(1219,42374193250204170676192972030906482820),(1220,18777495598732707710884520403124232238),(1221,1265571975343562822),(1222,1711436585125765173),(1223,900773258164101192),(1225,7969898772232433369169),(1226,140754602934383),(1227,1139528367697559616),(1228,139653413339238),(1229,77380661434359820211380431),(1235,136354475008087),(1236,136347965448279),(1237,1117016417277452433),(1241,508963389251969103),(1246,1148554259522642124),(1247,153936526999559),(1250,2535563671855448907461402672087084),(1251,767560909431251638797497368606),(1252,1481746407194722384),(1253,5704745013),(1258,463918595878305799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2513485,get4 s2513485 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2513485 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143c382290bfd 0xf3c131889701d2 0x10641ba866b0886 0xc7c41b817911e2) (w 0x54282813b000e 0x1605c8139006e 0x9e002802b004d 0x14c425a84970c05)) (q (w 0x73c48785250e16 0x14140d588c70566 0x54374800f042a 0x1408a80270df6) (w 0x25ec3d38706800b 0x45401386ad000a 0x23c2002c023006e 0xa2c332400f8886))) (q (q (w 0xa2c3664015837e 0x10ea00ac005002a 0x1a403f83c50706 0x1b1420982150b06) (w 0xdc4192800709fe 0x8b44cb86cd0d7e 0xe0c10a843a804f 0x1ec1f3863a806f)) (q (w 0x1fc1e28383006e 0xc94209858300d2 0xdc4116800709fe 0x33c0da4037915a) (w 0x24640e087190fde 0xc94251841310c6 0xdc38a800709fe 0x9c00a822d06e2)))) (q (q (q (w 0x6fc32c4015800a 0xdc01588c8806f 0x560028027002a 0xa2426a812910a9) (w 0x540d6402786e2 0x57c08984d4802b 0x10240d64069896a 0x1f244bc897080f7)) (q (w 0x32e1ff81ac8173 0x1c3a8834d0551 0xac38c40e987d6 0x68c3dc402b8e16) (w 0x45620b81ac8227 0x196440a81bf0d7d 0x4e6047855e8253 0x6b209dc40d0359))) (q (q (w 0x93439841498e06 0x566287871c82af 0x4a0adc59d09a1 0xd5426740138f76) (w 0xcc2e2415d8332 0x263443880cc82bf 0x17c42f787750bb6 0x1e4c23683510686)) (q (w 0xaac257842d07a6 0xeb447840cd889a 0xdfc1b641678756 0x5d62be823882e7) (w 0x5b20bcc4f303d1 0x127c3e5416d8842 0x5fe27b85ea82f7 0x22020c0c78d0021))))) (q (q (q (q (w 0x12744cd41838646 0x68e24f81fc8337 0x152030c2bf00c1 0x12d44a94055863a) (w 0x6ae20e81fe8353 0x42a03bc07900ed 0x6440a8407981b6 0x546219846a8217)) (q (w 0x3e20d8c00b0441 0x2c4c340f9823e 0x27e243809e823f 0x6b20a5c14b0359) (w 0x53c0d6414d829a 0x13602681ac829f 0x6b2023c0470359 0x41c0d641098212))) (q (q (w 0x4c60c88130820f 0xbc10a885d12d9 0x2b400b8168805f 0x227c22a40178116) (w 0x1f8445c41ad8106 0xe3a048c1530122 0x191c23d878f0b9e 0x7e4298853b032a)) (q (w 0x17444ab8139109e 0x7b2044c08902a6 0x112c27041b585ae 0x7262a788f30ea6) (w 0x17942b3807f0fa1 0x123424487150392 0x26a405341cd87a2 0x1ce427d875303af)))) (q (q (q (w 0x189c337887683b3 0x6d40e6849283b7 0xc8c37a836f0412 0x736192807b0e96) (w 0x1ce40e6810707d1 0x41e19282730412 0x1ce403d81d70e95 0x6d438a83230dea)) (q (w 0x13ec3a9836f0412 0x1bd2083c325020e 0xe0c08841cd83b6 0x16d40e680df0796) (w 0x7640e485e30b22 0xfa444a848907a2 0x1ec3a5810701e2 0x1ce410a827304d2))) (q (q (w 0xdbc10481b50e2a 0x3c619283230dea 0x25c083c5970c81 0x1d4416d82f900fe) (w 0x1340238443011a 0x53415e806f04ea 0xc941b7820901be 0xe0c22588248393)) (q (w 0x215c18288750ea6 0x1ce4332876d042a 0x1ce410a81cd0b12 0x3c401141d78dea) (w 0x3c6104836f04ea 0x93c07889ab03ad 0xdbc10481b50e2a 0xc9403d874b0646)))))) (q (q (q (q (q (w 0xb6c04c82f881e3 0x1bc0268047011a 0x75c06f814d0392 0x3c41338443025a) (w 0x1c54191807b0e96 0xc941b78209036a 0x3c61c187648133 0x22b205bc44f016d)) (q (w 0x26419286cd064a 0xc4035409987f6 0x10cc411403180de 0x16f42ac835f028a) (w 0x2452035c55708ca 0xdac05e412d9242 0x2f6075812d116e 0x1c8a0dac1170d81))) (q (q (w 0x82417d41c98642 0xb5c05141d786fa 0x76646b88e28147 0x22ca0edc90504f9) (w 0xb5c0ec41e785a2 0xd5c0e1898883b3 0xe6c1cb8155036e 0x244409c808f0b52)) (q (w 0x3cc1ef41558322 0xeac2c341e98872 0x3c3c541eb893e 0x25840d481af0756) (w 0x9b40cf80ec801f 0x694095878b09aa 0x66c1a540ed896a 0x67e1d285988337)))) (q (q (q (w 0x253a0d2c0050d79 0xe624f83a70072 0x2d20d4c3170449 0x77425e84610296) (w 0xe205ac4e309ca 0xc5c01484e5052a 0xc12014c3a705ae 0x23c2017c1f7005e)) (q (w 0x25a201cc2e50e4a 0x374423414b81ba 0xf241b1804883db 0x7fe1d488f083fb) (w 0x7f619181fd0799 0x60c0fe83a901c9 0x9601286f081cb 0x4920c1c2ed0491))) (q (q (w 0x17c478411d823a 0xc6018806d00b2 0xc415e82b511e1 0x7ac21f88f08063) (w 0x77425e814880bf 0x1314435406d89c6 0x22d2092c34306a2 0x7e42174149854a)) (q (w 0x7a60f488b283d7 0x25b20fcc1bf0cc5 0x7de0e588af03ee 0x15d20fec44312a9) (w 0x20c05542018316 0x1340464083920e 0x17d40924047808e 0x49606c82c6809b))))) (q (q (q (q (w 0x66e32484ef0335 0x2f414387e50c71 0x19240758319025a 0x26e04d820a840b) (w 0x3b2103c4fb1189 0x13bc0cd800f01de 0xb5c24f88a906f6 0x82e0c8887281db)) (q (w 0x255a106c34d0cad 0x6da10fc5cf0a76 0xa942fb8183030e 0x5ac2124187811e) (w 0x31c29d85670106 0xefc05885cf007e 0x24343344083811e 0x6fc15580830706))) (q (q (w 0x70445681bf0cc2 0x45432a408383f2 0x20e04188ad037e 0x1e62058c1150e95) (w 0x17e27e845b00be 0x17c0b5c1c10f39 0x3d60fd80f4836f 0xcfc04181b71159)) (q (w 0x1ee03d87308107 0x127c27588a90281 0x7ee09e88ac836f 0x1ba415589470f01) (w 0xe0c08a84e90e0a 0x1c2c3cc890d0856 0x7ec3d982218936 0x20e19f8083115a)))) (q (q (q (w 0x12d40b3848502b5 0xb5c25f874f09e2 0x88e324831b12ee 0x88e11181cf0cc5) (w 0xed413687990761 0x8940b388f6844b 0x1fc4bb83831302 0x89608a8649114a)) (q (w 0xe0c2bc81cf0ca9 0x1fc1118225022a 0x7ec0418977114a 0x7ee324833f115a) (w 0x1a2111c1bf0c51 0x17c24d800709d2 0x23c4077807680d3 0x76449186750cfe))) (q (q (w 0xb5c13e81610142 0xb5c18d88a5120a 0x22b4003849b0106 0x154a03bc33f03f6) (w 0x186c05e80c10fea 0x192416b83190572 0x2dc29c81508107 0x50c0c182810426)) (q (w 0x31c3fd85f503aa 0x6ec2e785c70b92 0x198c2bc86548143 0x1fc4bb8383037e) (w 0xcfc08a8649114a 0x64405083be8183 0x149c0c940a18556 0x70c0dd818310f6))))))) (q (q (q (q (q (q (w 0x28615580a10722 0x6e40a1801b0d31 0x7540de88070ee6 0x64406385710ace) (w 0x304106401b82a6 0x1dc33388ad037e 0x59a03bc8ad027a 0x12d448684e9090a)) (q (w 0xb5c25a84e902b6 0x6ec0c340c18636 0x27c49a40ef8386 0x5e41d383c50092) (w 0x1dc1ce404989e6 0xc7c003804880ef 0x1dc0e0879d0093 0x7043934077867e))) (q (q (w 0x50e0e08644813f 0x19c01880570119 0x23c2018c04701b6 0x26ac018806f00b2) (w 0x22b2018c04701b6 0x76c17a404780ee 0x1b041a686ce80af 0x45c4c240598d7a)) (q (w 0x17c2a14067808e 0x6144e586bc80bf 0x1b4403487a70182 0x11c19f811700be) (w 0x1314211853280bf 0x1c6c36185cd0156 0xeac1d681ef00fe 0x1644bb8981114a)))) (q (q (q (w 0xcfc36886cf0d8a 0x14da02cc649000e 0x1734055818b009a 0x17c08b8058809b) (w 0x40a02cc067008e 0x1640c6405f803e 0x3c076812a80cf 0x1e9425a81b7001f)) (q (w 0x1b3419f80670ea6 0x1a625f8059008e 0x1f6c3b8810d0b49 0x255c09c85330a62) (w 0x12fc037c74102a6 0x1c8c0348707069e 0x1ff2034c059008e 0x1de37a86270cde))) (q (q (w 0x34a046c3191229 0x19bc10e80d9020a 0x1f410786a5007e 0x92411686e50f0e) (w 0x1b943a083830722 0x1d2c04686f50556 0x18c03b407d8cca 0x1f542ac8231028a)) (q (w 0x229c099874508ca 0x174c3ba85f5131a 0x1e041df85c50b92 0x1d0402386cd00fa) (w 0x1d4c1a183510dca 0xaac398842d00ce 0x26c04686f50e96 0xd3438383550c82))))) (q (q (q (q (w 0x16439180690ea2 0x22c0b44063867e 0x20743ed810300be 0x10e42e80430a66) (w 0x65c29980f70f79 0xfc10e85cd0156 0x54c0218103103a 0x16041ec87510dca)) (q (w 0x144c12484e70a8a 0x199437287410722 0x10e391874b0556 0xcf402e80b301ad) (w 0x5042a981250976 0x1b84124820904ee 0xfc03f814d043a 0x2bc0558627007a))) (q (q (w 0x173c29d85411266 0x1b943a08043077e 0x199438382d70c82 0x1c8c3a582ab045a) (w 0x11b409980b88087 0x173c12a898d114e 0x14ec3ed87750bea 0x10b415585330a6e)) (q (w 0x35c4c680ba80bf 0x171402e85410eea 0xe440a481250b9e 0xc124853d04ee) (w 0xfc040814d043a 0x2bc0558627007a 0x10b404e805f1266 0x1d0411680430e62)))) (q (q (q (w 0x1d443a586410dca 0xe33281530e46 0x214122829f0099 0x80c39c804b00fe) (w 0x154c07080d10fea 0x81407580bd0e62 0xc37a824d0632 0xd0c1a886e5067e)) (q (w 0x19c3a980630e96 0xd3438383550c82 0x1b3439180690ea2 0xe3248059008e) (w 0x17340c581cb0fa9 0x19ba021c249043a 0xa8410986a512de 0x69c0a981010086))) (q (q (w 0x13e437287410232 0x199406587390dea 0x8740cb85cc809b 0x19ba021c2490086) (w 0x1a9201ec03d00c2 0x40402182130542 0x1b740a0803d02a6 0xd443728741009a)) (q (w 0x20c37a86650686 0xd3438383550c82 0xcfc39180690ea2 0x1d4c00180cb0e72) (w 0x16402386cd00ce 0x15c1f740038c92 0xd6c38382d7062e 0x143a8833f0c82)))))) (q (q (q (q (q (w 0x13600180470d9a 0x40441e82130085 0x26ac332866f02a6 0x1b943a0873902f6) (w 0x1bd414f80050ea2 0x3741fd84fb00aa 0x26aa02cc707011e 0x162c446862702f6)) (q (w 0x16439881f30a3a 0x1c1c047834706ae 0x1541e486f5062e 0x13ec02680dd083e) (w 0x1d4419f86c9074e 0xc02386cd000a 0x584113404d8e96 0xb5c48282f500ae))) (q (q (w 0x1c1c18b819f0c92 0x1d4419f864106b6 0x1b34001850b000a 0x7b202cc04d008e) (w 0xe9c36e8059021e 0xc285822d0d92 0x13402386cd029e 0xd6c02940598c92)) (q (w 0xc741608707079e 0x143a8833f0016 0x16437a40538a16 0x11c366804d00a6) (w 0x14e08b804d8006 0xcfc02489850da1 0x11c001804d00a6 0x19242f687528007)))) (q (q (q (w 0xb3c4274047831a 0x15da024c0870112 0x19fc398404d810e 0x20640ae86f5085a) (w 0x159c2e287070c2e 0x1e54019c0330ff2 0x54c02387510332 0x21c391874b0006)) (q (w 0x12d400740478c82 0x1c1c0c687530f4a 0x1692007c4bf03a6 0x1f6c3b888b3003e) (w 0x14cc29882d1032a 0x71c42781390ba2 0x14e332890f0396 0x1d040018153001e))) (q (q (w 0x190439c80870dca 0xcc480400f808e 0xce0cc80870006 0x236447080bf0fa9) (w 0x12cc21a85db0bea 0x170c2e484790962 0x206447d88051022 0x1b943a086f50556)) (q (w 0x1d44019874a808f 0x3e3208723001e 0xce0d789610d91 0x1d04001815300a5) (w 0x1c1c39c80870dca 0x3e00786410066 0x1bd2019c19b0d91 0x12440c873107f2))))) (q (q (q (q (w 0x1b943a08003009a 0xe0c1de40498e96 0x19e416781950b9e 0x71c42781390a76) (w 0x1d4c33289570396 0x1d0400181530092 0x1284043874b0dca 0x1c8c00780330e0e)) (q (w 0x10b40ab400f8c82 0x185c40c815d0dea 0x240429085670b8a 0x3c3a88199010e) (w 0x1d2c39180030c82 0x3140e9806e801f 0x3c07e8707097e 0x22cc07f81708067))) (q (q (w 0x173c04580810ae2 0x20640c58197061e 0x1d0437a80470556 0xc3a024c1530dca) (w 0x1f9403f804b1326 0x4b42a987f50406 0xc6430d8205017a 0xb5c3a580030092)) (q (w 0x22ca024c7390c92 0x72c168801f0ee2 0x213c2e888c10a62 0x1d04001866512ae) (w 0x23c39c81530dca 0x1c1c3fc81970316 0xcc3a8800f0092 0x3e0c687530e46)))) (q (q (q (w 0x80445e81cb0aa1 0x14ec3ba8123015e 0xc3c2e785c50102 0x7e0a982ab1032) (w 0x199400f80e10de9 0x1d2c37287410006 0x1c8c0198751001e 0x1dc40f3884e801f)) (q (w 0x2440e581c7032a 0x1cc438381390a62 0x199421e8271121e 0x127c25a826b08b6) (w 0xc2c9818d0ea6 0x21c0e986e50e82 0x7e32481530c82 0x21c00f852d0ea1))) (q (q (w 0x3c39c81530c82 0x1d4a00fc00f0196 0x74c2c981cf0c1e 0x3c00f86710cca) (w 0x1263f989008067 0x1542025c10900c1 0xee2029c18b032e 0x19bc156806501aa)) (q (w 0x23c202cc6270dea 0x20c07580bd06fa 0x16202ec6490632 0x11942ac8147001a) (w 0x72c28d85cf12de 0x62c0cb85370a76 0xc2e680ab030a 0x13e423481d30e82)))))))) (q (q (q (q (q (q (q (w 0x201a02fc1cf0ea6 0x72c0a3811b00a6 0x1f6c28d85cf00b2 0x24cc29985370a76) (w 0x14e37a87410c4e 0x674489804b0281 0x14c32484f912de 0x40422b85150ab6)) (q (w 0x204383805d0dea 0xc02f808f0116 0x54c23481d30dca 0x73c3a980cb0e72) (w 0x7c00787230cca 0x3e44280330ea2 0x3ba00fc087061d 0x87c33e83c10c02))) (q (q (w 0x1d4c25780488067 0x1d440cc80870006 0xa2025c00f000a 0xfbc02b89830352) (w 0x1904025849f09f6 0xa6007831705ae 0x66404380e71201 0x1d4404986408097)) (q (w 0xa4383800f000a 0x1d4c1d382068053 0xa40078317031a 0x15840c2806c80a7) (w 0x1b2424f83a709f6 0xc0298707011e 0xa406e80050ea2 0xa6324800f0d9a)))) (q (q (q (w 0x138c0cc84ad0091 0x13ec02a80dd0c82 0x1d44001849f074e 0x2c383808f000a) (w 0xa436686c9001e 0x3e324819c8017 0x2d2014c649023d 0x74c0be40538c92)) (q (w 0x6ba005c00b00ab 0x44a00ec15b003a 0x1b14226864f0726 0x1af4365808f000e) (w 0xc7c0da831b022e 0x23c3ad40578a86 0x1d3c37c870b00b3 0xc02b81c10e4e))) (q (q (w 0x15e005831f0636 0x20e202ec75b0e09 0x474241854501ee 0x842fa82eb035a) (w 0x172401f85670f6e 0x7cc0fa85cf0b8a 0x1f9c40c884303be 0xc010c05d0556)) (q (w 0x45c0fc86ca80bb 0xc6c02ec05d00bf 0x21340b940618016 0x136c24d84e90442) (w 0x167c0b188d280c7 0x236407c81d480cb 0x23ec402817508f2 0x45c35e81911142))))) (q (q (q (q (w 0x1dd42ed820100ca 0x173c2e285c3018e 0x1b5400386ff1032 0x196155808f0e02) (w 0x1c1403180678e12 0xc030895f011e 0x15e02b800b0636 0x1952030c1170015)) (q (w 0xc03086bb0066 0x1ba437986f10da6 0xce02b800b0636 0x7cc17787e30d11) (w 0x2c019834080af 0x249c21486148067 0x1cdc39e873b0e52 0x1fc3ad4069800e))) (q (q (w 0x7c31d82d70fb2 0x7e00387370556 0x1bfc00f813b00d1 0x7e003873700b2) (w 0x18b2034c0030eb5 0xcac385406d8286 0x1b1a036c06d127a 0x1b2037c7470382)) (q (w 0x2c034807f010e 0x1a6001805900c2 0x1d3c036c1c10d95 0x1a6030806900ef) (w 0x70436780cd0d85 0x1be155806f03c2 0x1d5439988bb0da1 0x1a409d807700de)))) (q (q (q (w 0xcc0058003003e 0xb5c00e401f80c2 0x23c031401d896a 0x4ec00e805d12be) (w 0x7c019800b09d2 0x20b4107876a80bb 0xbdc0f7871b00c3 0x171c3fd875b00fe)) (q (w 0x1d6a031c2d71032 0x18c02c870900ca 0xcc00f81a30006 0x16602e800b000e) (w 0xbdc22481ef00c1 0x171c3fd875b00fe 0x1c0d182d71032 0x84047806680c3))) (q (q (w 0x2c001805900c2 0x17c02e801f0066 0x13a4051401f8016 0x7c097800a8043) (w 0x6c404f86c0803f 0x7202cc1170276 0x1640d184e90042 0x1c4cc401d800e)) (q (w 0x134c2fe4021822e 0x13640f181850856 0x26fc3b488d903d6 0x14ec2b385db0bae) (w 0x3d42d585a10b4e 0x204c04783d305de 0x1e6c35e86c70d86 0x8408b816b02a6)))))) (q (q (q (q (q (w 0x7c001801d0276 0x20ea00ec00b0066 0x45c02f801d0e86 0x228200ec01f0016) (w 0x185c0de88d910ca 0x14842b384790bba 0x860c887730092 0x10b4493822f0f25)) (q (w 0x1b0c36886c5089a 0x844b181f080b3 0x1640e0873d0e66 0xb5c0038907022e) (w 0x1b202cc1c50276 0x16602c874f022e 0xfbc09d87870051 0x7402c800b0392))) (q (q (w 0x2c0018033003e 0xa60478056803f 0xce36285230dfd 0xa635e80290d85) (w 0xa4010808f1191 0x4ec08b89070066 0x1f844974029800e 0x45c0f986cb05de)) (q (w 0x1c1409d808f0e5e 0x740e2801f0052 0x2c097800b0006 0x1c08b86c48007) (w 0x2c08a8002803b 0xc09e800a8007 0x1bfc4a4873a8007 0x96c4e487968017)))) (q (q (q (w 0x2642a9401f84c2 0xe6432340138026 0x5943d04029832e 0x14944748641067e) (w 0x1d9c33240338006 0xcc40c85c30eda 0x1439c8723042a 0x1d2c38a8751012a)) (q (w 0xc37a86cd0d92 0x22f410b86a48067 0x17341248081043a 0x15e15584a70366) (w 0x14c2728461001d 0x3e24e84fb01ba 0x1d2c3a086e500ad 0x16600187150dea))) (q (q (w 0x30c02ec00f0c81 0x123c0098731085a 0xb9439284e31126 0x1d2c02c872309f6) (w 0x4e1c18739093a 0x1c8a02cc8830365 0x4c1a8835d00ba 0xba009c7390706)) (q (w 0x5bc2fa852b0242 0x15742b185650eda 0x1dbc416402f9202 0x92202fc217115e) (w 0x7bc02f821d094e 0xaac017807f05f6 0x1d0437283b5065e 0x1c5419f86f50e96))))) (q (q (q (q (w 0x224410e405f8006 0xa8c2de8305005e 0x18344ba835f0422 0xc38a87410dca) (w 0x1bd43a5805f005f 0x13ec01c405f85c6 0x17c12c83510e46 0xcc36686c90026)) (q (w 0x54c4e340138e72 0x14ac000805880bf 0xd441c6805f0ade 0x1aa000c1970316) (w 0x19cc23684730266 0x37424e805280b3 0x1904366872309f6 0x1d0437280010706))) (q (q (w 0x1bd436484db0e2a 0x6640c280030e72 0x8f2000c0330026 0x1f6c29585b5002e) (w 0x119a00bc56b0ade 0x5c402f81cb0fe2 0x62c0a98351002e 0x72c2324053832e)) (q (w 0xd7c00b85b900be 0x96401c401782a6 0x14c39184fb002e 0x6640c581970002) (w 0x1c543a086e50026 0x1bd436686c909b6 0xb8c39c80330006 0x4e00180348003)))) (q (q (q (w 0x1fc398809903ad 0x11ba00bc9011112 0x13140ee81ab027e 0xe400b81850316) (w 0x1dd42fa8871026a 0x16dc2d785b30ace 0x1c540a9880d0602 0x1ce426d874b0006)) (q (w 0x1c8c32080dd09f6 0xd2425883310666 0x1b3400082470686 0x2a2000c6c90066) (w 0xf2433783830f06 0x190427d80dd00f2 0x23c166835b0e46 0x4383832d01d2))) (q (q (w 0x12fc00186cd0e2a 0xcfc36487390066 0x5e306805c8003 0x237a01ac0991251) (w 0x401987230026 0x2332009c0030e2a 0xe629080490b5e 0x18443b685d5060d)) (q (w 0x1cc421684cf0c16 0xe403f808b006a 0x4c00b8383137a 0x1b34364874b0e82) (w 0x439c80330dea 0x1c1a009c0030e2a 0x40198013094a 0xc4d387148027))))))) (q (q (q (q (q (q (w 0x1b343648383001e 0x5e01981990c82 0x5bc02f885d03ed 0x170c2b8853b0eda) (w 0x10a01ac1970b9e 0x1fc407882d30422 0x1b94313866f0f0a 0xc38a86f50e82)) (q (w 0xe64de82590cca 0x1cc04b814d0061 0x1b241d189bd0072 0xedc391800f01ba) (w 0x1d043728017006a 0x1b3436484db0e96 0x1c5400087390dea 0x66432081850006))) (q (q (w 0x1c1a007c0330026 0x1c54007801390b2 0x15a000c0010006 0xe241c2835104f6) (w 0x1dd42da891c801f 0x17c43d856b0ade 0x3c023818b032e 0x1b941c28389071a)) (q (w 0x8540c780ff0e82 0x3e37a80030e2a 0x18344ba8995003d 0x13ec37a87410dca) (w 0x163402c40178e46 0x25d412e825b0f2e 0x6640c58197098a 0xcc4332839b002e)))) (q (q (q (w 0x85436687410dca 0xe0c00187150dea 0x136c0198001001e 0x133a00bc74b0d92) (w 0x21d4305820110f6 0xe5c1cd84e50896 0x63c07f86e50cca 0x1bd40018715042a)) (q (w 0x3c39184fb0706 0x1d2c26d80330002 0xb8c00b86cd0d92 0x7740a682c8802f) (w 0x19942ca82590fd6 0x19042aa80dd00ea 0x6140cc818b032e 0x3c39184fb002e))) (q (q (w 0x136c3a086e50706 0x3fc01986cd0d92 0xc38a8215031e 0x3e00086f50e96) (w 0x13243cb8335005d 0x240404080e3099e 0x1c8c27d81dd030a 0x19040a680d910ce)) (q (w 0x1dd42c78795039a 0x16dc2d785b30ace 0x1b24372800f0222 0x54c10a80330d9a) (w 0x400187150436 0x3e17186f50e96 0x65c26280b71389 0xfb42d685f90316))))) (q (q (q (q (w 0x3c383808f0a22 0x1d04372818f01fe 0xc38a82150066 0x637a874b0002) (w 0x17a007c73901c2 0x1dc42e787a108b2 0x14c429d8185032a 0x1c8c04380ab0abe)) (q (w 0x149447480050c82 0x1b3426d87410ea2 0x5e001871502a6 0x10a00fc7ed03a1) (w 0x113c3b0402f9366 0x87417385f70492 0x86c017801f0102 0xf4c216834306a2))) (q (q (w 0x175c03881e8803f 0x158c2b281c70ee2 0x12c3ca80410aba 0x1fc0d086410c4e) (w 0xec33280dd01be 0x7c39184fb01ca 0x1b94126873107a6 0x1b3426d874b0e82)) (q (w 0x3c00b8153045a 0x1b2400080030e2a 0xf841cd8042803f 0x23c3a086e50cca) (w 0x1c540a982cd13aa 0x1c1c1ab83470006 0x1b240078017003e 0x16c47c802e803f)))) (q (q (q (w 0x5c3a086e50cca 0xbe00187150436 0xec06e807f020d 0xbc39184fb01ca) (w 0x3c00b86cd0e96 0x7c00986c90002 0x1932000c0030e2a 0x1fc42538249043a)) (q (w 0x87409880aa801f 0x129c3528249007e 0x14d2009c21503ca 0x5e22a85b7018e) (w 0xb4c2be851f1249 0x42c2c58796803f 0x16fc21984570042 0x6fc00f839f122e))) (q (q (w 0x7e10a821b0322 0x1d72000c8ad0001 0x157410c876d122e 0x440c8892f07da) (w 0x1f6c40b89008043 0x1ea017c0ad0a66 0x1d440cb880701e6 0x3fc04088e91166)) (q (w 0x207c055885d0ea6 0x1b940a981cf038e 0x854332838d0e82 0x436680030e2a) (w 0x604383890f0c82 0x15c429d85670f6e 0x1ce408885b70b5e 0x1bd438a8665071a)))))) (q (q (q (q (q (w 0x32c00040318006 0xc6000800d0062 0x14dc03f858f046d 0xa7c33780af005e) (w 0x52c03a80fb0012 0x41b9817f0a16 0x1bd410a81cf0ea6 0x1c543d1864101ba)) (q (w 0x143a886650006 0x2601887230d9a 0xbe4de803d01e1 0xbc00488490e0d) (w 0x8540e787530002 0x1c543d186410dea 0x143a886650006 0x1ce436680310e46))) (q (q (w 0x32c00086cd029e 0x3400040058002 0xd440074001800a 0x602a8000800b) (w 0x18ec32287f70c61 0x56439340098c7e 0xefa006c7210dda 0x4a41c582ab009a)) (q (w 0x10ea017c0010006 0xbc39b886f010e 0xc094838b000e 0xc09480090002) (w 0x243a017c001000e 0x1bcc02880318a62 0x2401780070dde 0x400380030252)))) (q (q (q (w 0x1be44ac88668013 0x1c004873d0e9e 0x2600080030252 0x32017c98b121d) (w 0x1c00181290012 0x1a8c36840098002 0x173c4a287dc801b 0xce25a890f0a76)) (q (w 0xe0c4b3844b005d 0xca017c21510ce 0x6fc32f40338556 0xcc00386c5006b) (w 0x1f74365402f805e 0x21c21d83370706 0x1c017873710de 0xc25a80010252))) (q (q (w 0xf8c31f402f8012 0xc09480070c76 0xbe004802f0002 0x3fc28981890c19) (w 0x1dc42e7817106a6 0x14c429d83451366 0x1bcc3188153121e 0xbc36986f10dde)) (q (w 0x40018129000e 0x125c3018030805f 0x1c7410a84b509d2 0x45c0004031800e) (w 0x1bb401886368067 0x40018129005e 0x57c25440098012 0x1c4c30e87170556))))) (q (q (q (q (w 0x1e8c39d402f8006 0x1e8c19b86ce8063 0x40038031022e 0x18a2017c009005e) (w 0x82c4a488fb0142 0x18bc0f281170c5a 0x1c31d82150c7a 0x18fc00080030c6a)) (q (w 0xbe004802f0c86 0xc375898f11bd 0x1bdc31883550332 0x6d2004c009005e) (w 0x18dc003871d066e 0x400186ed0e1a 0x45400040098012 0x322004c009005f))) (q (q (w 0x52018c0010006 0xc08b86bb0276 0x260008009038a 0x2201cc1170d95) (w 0x113443a40098f46 0xbc35880088077 0x17e405b87d48013 0x13140c5819701fe)) (q (w 0x212c2888357068e 0xb340a985ad07da 0x88c316402f842a 0x1b02004c0090066) (w 0x4a40038117001a 0xf647481c4801b 0x1b0435d83e30d9d 0x2400e800d007a)))) (q (q (q (w 0x45400180010252 0x4a400888010002 0x401c80030002 0xd60038034801b) (w 0x7040df83e30cd1 0xc094800d006a 0xe74006859b0002 0x45400081c5001a)) (q (w 0x7e400640358002 0x33c48c400d806a 0x13fc08a813b004e 0x7140048863064a) (w 0x7fa013c00d0002 0xac0bc890d03fa 0x69437481c1002a 0x7140048379022a))) (q (q (w 0x4a40088027001a 0x2022006c0030002 0x25fc236801904be 0xe5410a844d095e) (w 0x162430580a70732 0x25d426540118bde 0x182c00882a70052 0xe5410a84af0076)) (q (w 0x2008c0a70732 0x56018838d075e 0x5401988670d75 0x4540008031003a) (w 0x5600081b50002 0x28200cc0030cb1 0x1b641718019070e 0x4003870f0e22))))))))) (q (q (q (q (q (w 0x64400186eb11f6 0x196200cc015001a 0x23ec00c82390142 0x1b64388870f0dd6) (w 0x6441718001000e 0x660018015001a 0x173429a802d0439 0x8cc00040278322)) (q (w 0x92014c019071a 0x4a012c16d0f22 0xaac47d80250ca2 0xe34006819103a6) (w 0x64014838d0caa 0x3c3774013802a 0x400386df0e6a 0x4c11c80a50032))) (q (q (w 0x3e00680150322 0x22c040823b1271 0x6c2e685b70b9e 0x219c378801b8322) (w 0x64009800f0bd2 0x922007c015001a 0x2944838513004e 0x6c1c483850322)) (q (w 0x408a800e8027 0x15fc3e980b6801f 0x22c04080168033 0xe7200bc5cd060a) (w 0x1c4a007c015001e 0x8d200ac0030f5a 0x6440f28015000a 0x3443786f30072)))) (q (q (q (w 0x1c39b873f0dc6 0x1c8400187130002 0x1600780b1001e 0x1e431182af1215) (w 0x4410a86d109e6 0x7408b86c70d76 0xed4171800d018a 0x141b98001064a)) (q (w 0x3e01889070012 0x1972008c003006d 0x182a00ac1bf0276 0x6e20e816d10ea) (w 0x5400f842d0031 0x6c0e08907076a 0x5c0df8233042a 0x241c10a821b0036))) (q (q (w 0x19540c881bf0466 0x1400881bf022e 0x454006800f0002 0x11409b400f8002) (w 0x1e409d86250e5e 0xc940e0874f09e6 0x1c39b86e306e6 0xc38980390de6)) (q (w 0x40048005001e 0x160008115001a 0x45c360854d0d79 0x2601880050002) (w 0x1c72007c2df0e19 0x1b54009400b8016 0x1c25f800b0e02 0x25240028003001e))))) (q (q (q (w 0x2e000800d0012 0xd5c0e081bf0041 0x196a008c523068e 0x1b6c38f86fd02aa) (w 0x14001800f0016 0x22005c00d0012 0x3425f87210e9a 0x1af2004c00b000a)) (q (w 0xba005c0050066 0xc0c48385af024e 0x3e0478215059a 0x2c0188001003a) (w 0x454000812f001a 0xc01b800b8002 0x2c00288c88027 0x1cd40aa865e802b))) (q (q (w 0x1bc200bc0070dbe 0xed44838011001e 0x240008015002e 0x26009800d0016) (w 0x400481d3009d 0x21bc1f640098016 0xe40c880070e6e 0xc38980050e0a)) (q (w 0x13c0008009001a 0x4004803903a6 0x5dc000c001027a 0x8023110a) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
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
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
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
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2513485 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1737,(R u116 Z2681 116),Z3840⟩,⟨(R u12 Z462 12),(R u37 Z1970 37),(R u57 Z2927 57),(R Z4012 u60 60)⟩,⟨(R u27 Z956 27),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3303,Z4118⟩,⟨(R u31 (R u21 Z1449 21) 31),Z2375,Z3632,(R u31 (R u21 Z1449 21) 31)⟩⟩,⟨⟨(R u65 Z63 65),Z1799,(R u37 (R u21 Z2720 21) 37),(R Z3900 u20 20)⟩,⟨(R Z506 u76 76),Z2016,(R u121 Z3039 121),(R Z4033 u20 20)⟩,⟨(R u21 Z1081 21),Z2257,Z3331,Z4137⟩,⟨Z1536,Z2409,Z3707,Z1536⟩⟩,⟨⟨(R u12 Z152 12),(R u116 Z1856 116),Z2794,(R Z3958 u60 60)⟩,⟨(R (R Z668 u69 69) u79 79),Z2054,Z3166,Z4070⟩,⟨Z1191,Z2330,Z3467,(R Z4156 u60 60)⟩,⟨(R u31 (R u27 Z1560 27) 31),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3756,(R u31 (R u27 Z1560 27) 31)⟩⟩,⟨⟨Z336,(R u37 Z1913 37),Z2850,(R Z3975 u79 79)⟩,⟨(R (R Z824 u76 76) u79 79),(R u121 Z2109 121),(R Z3259 u95 95),Z4090⟩,⟨Z1288,Z2353,Z3566,Z1288⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z2565 u52 52) u58 58),Z3789,(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1755,(R u116 Z2686 116),Z3868⟩,⟨(R u12 Z472 12),Z1983,(R u121 Z2936 121),(R Z4021 u20 20)⟩,⟨(R u116 (R u92 Z1035 92) 116),Z2215,Z3309,Z4122⟩,⟨Z1506,Z2387,Z3652,Z1506⟩⟩,⟨⟨(R u65 Z71 65),Z1814,(R u101 (R u85 Z2746 85) 101),(R Z3940 u79 79)⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),Z2025,(R u116 (R u92 Z3096 92) 116),Z4039⟩,⟨(R u85 Z1109 85),Z2266,Z3341,Z4141⟩,⟨Z1541,Z2416,Z3713,Z1541⟩⟩,⟨⟨Z174,(R u37 (R Z1888 u5 5) 37),Z2803,(R Z3962 u79 79)⟩,⟨(R Z697 u16 16),Z2060,(R (R Z3180 u58 58) u64 64),Z4074⟩,⟨Z1213,Z2339,Z3501,Z4161⟩,⟨(R u31 (R u27 Z1566 27) 31),Z2484,Z3761,(R u31 (R u27 Z1566 27) 31)⟩⟩,⟨⟨Z402,(R u101 Z1935 101),Z2859,(R Z3980 u79 79)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2138 u44 44) u58 58),Z3291,Z4103⟩,⟨(R (R Z1312 u28 28) u58 58),Z2361,Z3572,(R (R Z1312 u28 28) u58 58)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z2592 u122 122),Z3820,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1770,(R u116 Z2690 116),Z3876⟩,⟨Z476,(R u101 Z1988 101),(R u121 Z2941 121),(R Z4025 u20 20)⟩,⟨(R u85 Z1062 85),Z2220,Z3318,Z4127⟩,⟨Z1513,Z2391,Z3658,Z1513⟩⟩,⟨⟨(R u65 Z115 65),Z1822,Z2766,Z3949⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z2042,(R u57 Z3111 57),Z4046⟩,⟨(R u31 (R u21 Z1131 21) 31),(R u37 Z2278 37),Z3432,(R Z4145 u60 60)⟩,⟨Z1546,(R Z2432 u79 79),Z3719,Z1546⟩⟩,⟨⟨(R Z188 u76 76),(R u101 Z1894 101),Z2813,(R Z3967 u79 79)⟩,⟨Z719,(R u57 Z2074 57),(R Z3205 u122 122),Z4078⟩,⟨Z1228,Z2343,Z3521,(R Z4165 u60 60)⟩,⟨(R u31 Z1577 31),Z2488,Z3767,(R u31 Z1577 31)⟩⟩,⟨⟨(R Z429 u11 11),(R u101 Z1939 101),(R (R Z2884 u52 52) u64 64),Z3987⟩,⟨Z883,Z2148,Z3295,Z4108⟩,⟨(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2367,Z3579,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59)⟩,⟨Z1724,(R (R Z2618 u52 52) u59 59),Z3827,Z1724⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1782,(R u116 Z2696 116),Z3880⟩,⟨Z495,(R u101 Z1999 101),(R u121 Z3027 121),(R Z4029 u20 20)⟩,⟨Z1076,Z2251,Z3323,Z4132⟩,⟨Z1519,Z2399,Z3666,Z1519⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1842 u44 44) u52 52),Z2771,Z3953⟩,⟨Z622,Z2049,(R u121 Z3138 121),Z4066⟩,⟨(R u31 (R u21 Z1144 21) 31),(R u101 Z2304 101),Z3437,(R Z4151 u60 60)⟩,⟨(R u31 (R u27 Z1554 27) 31),(R (R Z2457 u16 16) u44 44),Z3742,(R u31 (R u27 Z1554 27) 31)⟩⟩,⟨⟨Z288,Z1905,Z2837,(R Z3971 u79 79)⟩,⟨Z817,(R u121 Z2096 121),(R Z3210 u122 122),Z4083⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2347,Z3545,(R u57 (R u27 Z1251 27) 57)⟩,⟨Z1646,Z2541,Z3783,Z1646⟩⟩,⟨⟨(R u65 Z441 65),(R u37 Z1959 37),(R u57 Z2923 57),Z4002⟩,⟨Z930,(R Z2168 u122 122),Z3299,Z4113⟩,⟨(R u92 Z1438 92),Z2371,Z3616,(R u92 Z1438 92)⟩,⟨Z1729,(R u116 Z2676 116),Z3831,Z1729⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1749,(R u116 Z2682 116),Z3854⟩,⟨(R u12 Z463 12),(R u37 Z1971 37),(R u57 Z2928 57),(R Z4017 u20 20)⟩,⟨(R Z959 u20 20),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3305,Z4119⟩,⟨(R u85 Z1481 85),Z2382,Z3635,(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1800,(R u101 (R u85 Z2736 85) 101),Z3903⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z2017,(R u92 Z3085 92),Z4035⟩,⟨(R u21 Z1083 21),Z2260,Z3333,(R Z4138 u60 60)⟩,⟨Z1538,Z2411,Z3708,Z1538⟩⟩,⟨⟨(R u12 Z156 12),(R u116 Z1860 116),Z2796,Z3959⟩,⟨(R (R Z670 u69 69) u79 79),Z2055,Z3168,Z4071⟩,⟨Z1197,Z2332,Z3488,(R Z4157 u60 60)⟩,⟨(R u31 Z1561 31),Z2470,Z3758,(R u31 Z1561 31)⟩⟩,⟨⟨Z353,(R u101 Z1932 101),Z2852,(R Z3977 u79 79)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2117,(R Z3260 u95 95),Z4095⟩,⟨Z1305,Z2356,Z3568,Z1305⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z2567 u52 52) u58 58),Z3791,(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1758,(R u116 Z2687 116),Z3873⟩,⟨(R u12 Z473 12),(R u101 Z1985 101),(R u121 Z2937 121),(R Z4022 u20 20)⟩,⟨(R u21 Z1052 21),Z2217,Z3310,Z4123⟩,⟨Z1507,Z2388,Z3653,Z1507⟩⟩,⟨⟨(R u1 Z91 1),Z1817,Z2753,(R Z3943 u20 20)⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),Z2028,(R u116 (R u92 Z3098 92) 116),Z4041⟩,⟨(R u85 Z1111 85),(R Z2271 u76 76),Z3395,Z4142⟩,⟨Z1542,Z2420,Z3715,Z1542⟩⟩,⟨⟨Z177,(R u101 Z1889 101),Z2806,(R (R Z3963 u20 20) u79 79)⟩,⟨Z698,Z2064,(R (R Z3181 u58 58) u64 64),Z4075⟩,⟨Z1219,Z2340,Z3505,(R Z4162 u60 60)⟩,⟨(R u31 (R u27 Z1570 27) 31),Z2485,Z3762,(R u31 (R u27 Z1570 27) 31)⟩⟩,⟨⟨Z403,(R u101 Z1936 101),Z2875,(R Z3981 u20 20)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2140 u44 44) u58 58),Z3292,Z4104⟩,⟨(R (R Z1314 u28 28) u58 58),Z2362,Z3574,(R (R Z1314 u28 28) u58 58)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z2594,Z3823,(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1771,(R u116 Z2691 116),Z3877⟩,⟨Z478,(R u101 Z1995 101),(R u121 Z2942 121),(R Z4026 u20 20)⟩,⟨(R u85 Z1066 85),Z2221,Z3319,Z4129⟩,⟨Z1515,Z2392,Z3661,Z1515⟩⟩,⟨⟨(R u65 Z116 65),Z1831,Z2767,Z3950⟩,⟨Z618,Z2045,(R u57 Z3112 57),(R Z4047 u60 60)⟩,⟨(R u21 Z1133 21),(R u37 Z2281 37),Z3433,Z4147⟩,⟨Z1547,(R Z2434 u79 79),Z3721,Z1547⟩⟩,⟨⟨Z261,(R u101 Z1895 101),Z2814,(R Z3968 u79 79)⟩,⟨Z723,(R u57 Z2076 57),(R Z3206 u122 122),Z4079⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2344,Z3522,(R Z4166 u60 60)⟩,⟨Z1606,(R u57 Z2490 57),Z3776,Z1606⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1941 101),(R (R Z2885 u52 52) u64 64),Z3988⟩,⟨Z901,(R Z2164 u122 122),Z3296,Z4110⟩,⟨(R u92 Z1431 92),Z2368,Z3602,(R u92 Z1431 92)⟩,⟨Z1726,(R (R Z2619 u52 52) u59 59),Z3828,Z1726⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1785,(R u37 (R u21 Z2710 21) 37),Z3881⟩,⟨Z503,(R u101 Z2000 101),(R u121 Z3028 121),(R Z4030 u20 20)⟩,⟨(R u21 Z1077 21),Z2252,Z3325,Z4133⟩,⟨Z1524,Z2400,Z3668,Z1524⟩⟩,⟨⟨Z139,(R (R Z1843 u44 44) u52 52),Z2776,Z3954⟩,⟨(R Z643 u5 5),Z2051,(R u121 Z3143 121),Z4067⟩,⟨(R u85 Z1159 85),(R u101 Z2316 101),Z3439,Z4152⟩,⟨(R u31 Z1556 31),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3746,(R u31 Z1556 31)⟩⟩,⟨⟨(R Z298 u69 69),(R u37 Z1907 37),Z2840,(R Z3972 u79 79)⟩,⟨Z818,(R u121 Z2100 121),Z3211,Z4085⟩,⟨(R u121 Z1268 121),Z2348,Z3546,(R u121 Z1268 121)⟩,⟨(R u92 Z1651 92),Z2551,Z3784,(R u92 Z1651 92)⟩⟩,⟨⟨(R u65 Z443 65),(R u37 Z1960 37),(R u57 Z2924 57),Z4004⟩,⟨Z932,(R Z2169 u122 122),Z3300,Z4114⟩,⟨(R u92 (R (R Z1441 u76 76) u91 91) 92),Z2372,Z3618,(R u92 (R (R Z1441 u76 76) u91 91) 92)⟩,⟨Z1732,(R u116 Z2677 116),Z3832,Z1732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1752,(R u116 Z2683 116),Z3861⟩,⟨(R u12 Z470 12),(R u37 Z1972 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4019 u20 20)⟩,⟨(R Z984 u91 91),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3306,Z4120⟩,⟨Z1500,Z2383,Z3641,Z1500⟩⟩,⟨⟨(R u65 Z68 65),Z1808,(R u101 (R u85 Z2742 85) 101),Z3914⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),Z2019,(R u116 (R u92 Z3087 92) 116),Z4036⟩,⟨(R u21 Z1085 21),Z2261,Z3337,Z4139⟩,⟨Z1539,Z2413,Z3710,Z1539⟩⟩,⟨⟨(R u12 Z159 12),Z1866,Z2797,Z3960⟩,⟨Z671,Z2057,Z3178,Z4072⟩,⟨(R Z1203 u20 20),Z2333,Z3495,Z4158⟩,⟨(R u31 Z1563 31),Z2482,Z3759,(R u31 Z1563 31)⟩⟩,⟨⟨(R Z378 u16 16),(R u101 Z1933 101),Z2854,(R (R Z3978 u60 60) u79 79)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2124,(R Z3261 u95 95),(R Z4097 u60 60)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2358,Z3569,(R (R Z1310 u28 28) u58 58)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u116 Z2579 116),Z3792,(R u37 (R u1 Z1678 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1761,(R u116 Z2688 116),Z3874⟩,⟨(R u12 Z474 12),(R u101 Z1986 101),(R u121 Z2939 121),(R Z4023 u20 20)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2218,Z3312,Z4124⟩,⟨Z1511,Z2389,Z3654,Z1511⟩⟩,⟨⟨(R u1 Z92 1),Z1818,Z2764,Z3946⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z2029,Z3105,Z4042⟩,⟨(R u85 Z1112 85),(R Z2273 u76 76),Z3408,Z4143⟩,⟨Z1544,Z2425,Z3716,Z1544⟩⟩,⟨⟨Z179,(R u101 Z1890 101),Z2811,(R Z3964 u79 79)⟩,⟨Z700,(R u57 Z2067 57),(R Z3183 u58 58),(R Z4076 u60 60)⟩,⟨Z1225,Z2341,Z3517,Z4163⟩,⟨(R u31 (R u27 Z1571 27) 31),Z2486,Z3763,(R u31 (R u27 Z1571 27) 31)⟩⟩,⟨⟨Z404,(R u101 Z1937 101),(R (R Z2880 u52 52) u64 64),(R Z3982 u20 20)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z2141 u44 44) u58 58),Z3293,Z4105⟩,⟨(R u92 Z1326 92),Z2365,Z3577,(R u92 Z1326 92)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z2615 u52 52) u59 59),Z3825,(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1773,(R u116 Z2692 116),Z3878⟩,⟨Z484,(R u101 Z1996 101),(R (R u121 Z2945 121) u122 122),(R Z4027 u20 20)⟩,⟨(R u85 Z1069 85),Z2222,Z3321,(R Z4130 u60 60)⟩,⟨Z1517,Z2394,Z3663,Z1517⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1839 u44 44) u52 52),Z2768,Z3951⟩,⟨Z619,Z2046,(R u121 Z3132 121),Z4049⟩,⟨(R u31 (R u21 Z1140 21) 31),(R u37 Z2284 37),Z3434,Z4148⟩,⟨Z1549,Z2435,Z3722,Z1549⟩⟩,⟨⟨Z262,(R u101 Z1898 101),Z2830,(R Z3969 u79 79)⟩,⟨(R u31 Z744 31),(R u57 Z2080 57),(R Z3207 u122 122),Z4081⟩,⟨(R u57 Z1242 57),Z2345,Z3524,Z4167⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z2511,Z3778,(R (R (R Z1632 u16 16) u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z437 65),Z1957,(R u116 Z2897 116),Z3992⟩,⟨Z903,(R Z2166 u122 122),Z3297,(R Z4111 u60 60)⟩,⟨(R u92 Z1433 92),Z2369,Z3610,(R u92 Z1433 92)⟩,⟨Z1727,(R u116 Z2626 116),Z3829,Z1727⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1787,(R u37 (R u21 Z2716 21) 37),Z3883⟩,⟨Z504,Z2009,(R u121 Z3036 121),(R (R Z4031 u20 20) u60 60)⟩,⟨(R u21 Z1078 21),Z2254,Z3327,Z4134⟩,⟨Z1529,Z2401,Z3670,Z1529⟩⟩,⟨⟨Z141,(R (R Z1844 u44 44) u52 52),Z2790,Z3955⟩,⟨Z651,Z2052,(R u121 Z3144 121),Z4068⟩,⟨(R Z1180 u95 95),Z2325,Z3446,Z4153⟩,⟨(R u31 (R u27 Z1558 27) 31),(R (R Z2459 u16 16) u64 64),Z3749,(R u31 (R u27 Z1558 27) 31)⟩⟩,⟨⟨Z300,(R u37 Z1910 37),Z2841,(R Z3973 u79 79)⟩,⟨Z819,(R u121 Z2102 121),(R (R Z3232 u59 59) u64 64),Z4088⟩,⟨(R u121 Z1271 121),Z2349,Z3563,(R u121 Z1271 121)⟩,⟨(R Z1656 u95 95),(R (R Z2562 u52 52) u58 58),Z3786,(R Z1656 u95 95)⟩⟩,⟨⟨Z455,(R u37 Z1961 37),(R u57 Z2925 57),Z4008⟩,⟨Z936,Z2170,Z3301,Z4115⟩,⟨(R u92 (R (R Z1443 u76 76) u91 91) 92),Z2373,Z3619,(R u92 (R (R Z1443 u76 76) u91 91) 92)⟩,⟨Z1734,(R u116 Z2678 116),Z3833,Z1734⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1753,(R u116 Z2684 116),Z3866⟩,⟨(R u12 Z471 12),(R u37 Z1974 37),(R u121 Z2935 121),(R Z4020 u20 20)⟩,⟨(R u116 (R u92 Z1030 92) 116),(R (R Z2196 u11 11) u59 59),Z3308,(R Z4121 u60 60)⟩,⟨Z1501,Z2386,Z3645,Z1501⟩⟩,⟨⟨(R u65 Z70 65),Z1811,(R u101 (R u85 Z2745 85) 101),(R Z3915 u60 60)⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),Z2023,(R u92 Z3088 92),Z4038⟩,⟨(R u85 Z1107 85),Z2263,Z3339,Z4140⟩,⟨Z1540,Z2414,Z3712,Z1540⟩⟩,⟨⟨Z173,(R u37 Z1879 37),Z2802,(R Z3961 u79 79)⟩,⟨(R Z694 u16 16),Z2058,(R (R Z3179 u58 58) u64 64),Z4073⟩,⟨(R Z1204 u20 20),Z2335,Z3500,Z4160⟩,⟨(R u31 (R u27 Z1565 27) 31),Z2483,Z3760,(R u31 (R u27 Z1565 27) 31)⟩⟩,⟨⟨Z400,(R u101 Z1934 101),Z2855,(R Z3979 u79 79)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2135,(R Z3262 u95 95),(R Z4098 u60 60)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2359,Z3570,(R (R Z1311 u28 28) u58 58)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z2586,Z3816,(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1765,(R u116 Z2689 116),Z3875⟩,⟨(R u12 Z475 12),(R u101 Z1987 101),(R u121 Z2940 121),(R Z4024 u20 20)⟩,⟨(R u85 Z1060 85),Z2219,Z3317,Z4126⟩,⟨Z1512,Z2390,Z3656,Z1512⟩⟩,⟨⟨(R u1 Z104 1),Z1819,Z2765,Z3947⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),Z2030,(R u57 Z3106 57),Z4044⟩,⟨(R u21 Z1130 21),(R Z2274 u76 76),Z3417,Z4144⟩,⟨Z1545,(R Z2430 u79 79),Z3718,Z1545⟩⟩,⟨⟨Z180,(R u101 Z1891 101),Z2812,(R Z3966 u79 79)⟩,⟨Z709,(R u57 Z2070 57),(R (R Z3184 u58 58) u64 64),Z4077⟩,⟨Z1226,Z2342,Z3519,Z4164⟩,⟨(R u31 (R u27 Z1572 27) 31),Z2487,Z3764,(R u31 (R u27 Z1572 27) 31)⟩⟩,⟨⟨Z405,(R u101 Z1938 101),(R (R Z2881 u52 52) u64 64),Z3984⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z2143 u44 44) u58 58),Z3294,Z4107⟩,⟨(R Z1339 u122 122),Z2366,Z3578,(R Z1339 u122 122)⟩,⟨Z1712,(R (R Z2616 u52 52) u59 59),Z3826,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1774,(R u116 Z2693 116),Z3879⟩,⟨Z492,(R u101 Z1998 101),(R u121 Z3026 121),(R Z4028 u20 20)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2250,Z3322,Z4131⟩,⟨Z1518,Z2395,Z3665,Z1518⟩⟩,⟨⟨(R u65 Z125 65),(R Z1840 u44 44),Z2770,Z3952⟩,⟨Z621,Z2048,(R u121 Z3137 121),Z4065⟩,⟨(R u21 Z1142 21),(R u37 Z2287 37),Z3436,Z4150⟩,⟨Z1552,(R (R Z2456 u44 44) u64 64),Z3724,Z1552⟩⟩,⟨⟨Z284,(R u101 (R Z1904 u69 69) 101),Z2832,(R Z3970 u79 79)⟩,⟨(R (R Z746 u11 11) u16 16),(R u121 Z2093 121),(R Z3209 u122 122),Z4082⟩,⟨(R u57 Z1245 57),Z2346,Z3525,(R u57 Z1245 57)⟩,⟨(R u92 Z1644 92),Z2537,Z3780,(R u92 Z1644 92)⟩⟩,⟨⟨(R u65 Z440 65),Z1958,(R u116 Z2898 116),Z3996⟩,⟨(R Z906 u20 20),(R Z2167 u122 122),Z3298,Z4112⟩,⟨(R u92 Z1435 92),Z2370,Z3614,(R u92 Z1435 92)⟩,⟨Z1728,(R u116 Z2675 116),Z3830,Z1728⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1796,(R u37 (R u21 Z2719 21) 37),Z3886⟩,⟨Z505,Z2011,(R u121 Z3037 121),(R Z4032 u20 20)⟩,⟨(R u21 Z1080 21),Z2255,Z3328,Z4135⟩,⟨Z1530,Z2406,Z3680,Z1530⟩⟩,⟨⟨(R u12 Z150 12),(R u116 Z1847 116),Z2793,Z3957⟩,⟨(R (R Z665 u69 69) u79 79),Z2053,Z3158,Z4069⟩,⟨Z1182,Z2329,Z3456,Z4154⟩,⟨(R u31 (R u27 Z1559 27) 31),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3752,(R u31 (R u27 Z1559 27) 31)⟩⟩,⟨⟨Z333,(R u37 Z1911 37),Z2849,(R Z3974 u79 79)⟩,⟨Z823,(R u121 Z2106 121),Z3258,Z4089⟩,⟨(R Z1282 u91 91),Z2351,Z3564,(R Z1282 u91 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z2563 u52 52) u58 58),Z3787,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z459,(R u37 Z1969 37),(R u57 Z2926 57),(R Z4011 u60 60)⟩,⟨(R u27 Z954 27),(R (R Z2191 u44 44) u59 59),Z3302,Z4117⟩,⟨(R u92 (R (R Z1445 u76 76) u91 91) 92),Z2374,Z3620,(R u92 (R (R Z1445 u76 76) u91 91) 92)⟩,⟨Z1735,(R u116 Z2680 116),Z3835,Z1735⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
